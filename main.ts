// Nonogram solver: exact line solving (forward/backward DP intersection) to a
// fixed point, single-cell probing on the most constrained line, and
// depth-first search with a deterministic work budget (counted line solves,
// never the wall clock, so two runs are byte-identical).
// Node 22, stdlib only, erasable TypeScript (plain JavaScript here).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const EMPTY = 0;
const FILLED = 1;
const UNKNOWN = 2;

// Work budget per puzzle, in counted line solves. Kept small on purpose:
// the loose 40-70 puzzles do not yield to exact search at any budget we
// tried (i005 unsolved at 9000/cell, 17M line solves), while every puzzle
// this solver does crack needs only a few line solves per cell (i006: 4.3).
// A small budget bounds the whole set's worst case to ~15 s locally, far
// inside the 60 s wall, instead of letting one hard puzzle eat the run.
const WORK_PER_CELL = 20;


function parsePuzzle(text) {
  const lines = text.split('\n').filter((l) => l.length > 0);
  const parts = lines[0].trim().split(/\s+/);
  const w = Number(parts[0]);
  const h = Number(parts[1]);
  const readClue = (s) => {
    const t = s.trim();
    return t === '0' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = [];
  for (let r = 0; r < h; r++) rows.push(readClue(lines[1 + r]));
  const cols = [];
  for (let c = 0; c < w; c++) cols.push(readClue(lines[1 + h + c]));
  return { w, h, rows, cols };
}

class Puzzle {
  constructor(w, h, rows, cols) {
    this.w = w;
    this.h = h;
    this.rows = rows;
    this.cols = cols;
    this.maxN = Math.max(w, h);
    let maxK = 0;
    for (const c of rows) if (c.length > maxK) maxK = c.length;
    for (const c of cols) if (c.length > maxK) maxK = c.length;
    this.maxK = maxK;
    // Scratch reused by every line solve (single-threaded, no reentrancy).
    this.pref = new Uint8Array((this.maxN + 1) * (this.maxK + 1));
    this.suff = new Uint8Array((this.maxN + 1) * (this.maxK + 1));
    this.line = new Uint8Array(this.maxN);
    this.badFill = new Uint8Array(this.maxN + 1);
    this.q = []; // plain array: a line can be re-queued after processing, so a fixed (w+h) ring overflows
    this.inQ = new Uint8Array(w + h);
    this.work = 0;
    this.budget = 0;
    this.budgetHit = false;
    this.nodes = 0;
    this.nodeCap = 0;
    this.aborted = false;
    this.solution = null;
  }

  // Solve one line in this.line (length n) against clue; returns -1 on
  // contradiction, 0 when nothing new is forced, 1 when cells were forced.
  // Forced cells are reported through onForce(pos, value).
  solveLine(n, clue, onForce) {
    const k = clue.length;
    const line = this.line;
    // Fully known line: verify against the clue in O(n), no DP needed.
    let unknowns = 0;
    for (let i = 0; i < n; i++) if (line[i] === UNKNOWN) unknowns++;
    if (unknowns === 0) {
      let bi = 0;
      let run = 0;
      for (let i = 0; i <= n; i++) {
        const filled = i < n && line[i] === FILLED;
        if (filled) {
          run++;
        } else if (run > 0) {
          if (bi >= k || clue[bi] !== run) return -1;
          bi++;
          run = 0;
        }
      }
      return bi === k ? 0 : -1;
    }
    this.work++;
    const W = k + 1;
    const pref = this.pref;
    const suff = this.suff;
    const bad = this.badFill;
    bad[0] = 0;
    for (let i = 0; i < n; i++) bad[i + 1] = bad[i] + (line[i] === EMPTY ? 1 : 0);
    // pref[i][j]: first j blocks fit in cells [0..i), tail empty.
    pref.fill(0, 0, (n + 1) * W);
    pref[0] = 1;
    for (let i = 1; i <= n; i++) {
      for (let j = 0; j <= k; j++) {
        let v = 0;
        if (pref[(i - 1) * W + j] && line[i - 1] !== FILLED) v = 1;
        if (j > 0) {
          const b = clue[j - 1];
          if (i >= b && bad[i] - bad[i - b] === 0) {
            if (i - b === 0) {
              if (j - 1 === 0) v = 1;
            } else if (line[i - b - 1] !== FILLED && pref[(i - b - 1) * W + j - 1]) {
              v = 1;
            }
          }
        }
        pref[i * W + j] = v;
      }
    }
    // suff[i][j]: blocks j.. fit in cells [i..n), head empty.
    suff.fill(0, 0, (n + 1) * W);
    suff[n * W + k] = 1;
    for (let i = n - 1; i >= 0; i--) {
      for (let j = k; j >= 0; j--) {
        let v = 0;
        if (suff[(i + 1) * W + j] && line[i] !== FILLED) v = 1;
        if (j < k) {
          const b = clue[j];
          if (i + b <= n && bad[i + b] - bad[i] === 0) {
            if (i + b === n) {
              if (j + 1 === k) v = 1;
            } else if (line[i + b] !== FILLED && suff[(i + b + 1) * W + j + 1]) {
              v = 1;
            }
          }
        }
        suff[i * W + j] = v;
      }
    }
    let changed = 0;
    for (let p = 0; p < n; p++) {
      let canEmpty = false;
      if (line[p] !== FILLED) {
        for (let j = 0; j <= k; j++) {
          if (pref[p * W + j] && suff[(p + 1) * W + j]) { canEmpty = true; break; }
        }
      }
      let canFill = false;
      if (line[p] !== EMPTY) {
        for (let j = 0; j < k && !canFill; j++) {
          const b = clue[j];
          const sMin = Math.max(0, p - b + 1);
          const sMax = Math.min(p, n - b);
          for (let s = sMin; s <= sMax; s++) {
            if (bad[s + b] - bad[s] !== 0) continue;
            if (s > 0 && line[s - 1] === FILLED) continue;
            if (s + b < n && line[s + b] === FILLED) continue;
            // The blocks before this one must fit strictly before the
            // separator cell s-1: pref[s][j] would also allow the previous
            // block to end exactly at s, occupying the separator.
            if (s === 0) {
              if (j !== 0) continue;
            } else if (!pref[(s - 1) * W + j]) {
              continue;
            }
            if (s + b === n) {
              if (j + 1 !== k) continue;
            } else if (!suff[(s + b + 1) * W + j + 1]) {
              continue;
            }
            canFill = true;
            break;
          }
        }
      }
      if (!canEmpty && !canFill) return -1;
      if (canFill && !canEmpty) {
        if (line[p] === UNKNOWN) { onForce(p, FILLED); changed = 1; }
      } else if (canEmpty && !canFill) {
        if (line[p] === UNKNOWN) { onForce(p, EMPTY); changed = 1; }
      }
    }
    return changed;
  }

  // Propagate to a fixed point. seeds: line ids to start from (null = all
  // lines, used once per puzzle; later calls seed only the lines crossing
  // the cell that changed, so a probe test costs a cascade, not a rescan).
  // Returns 0 ok, 1 contradiction, 2 budget out.
  propagate(grid, seeds) {
    const { w, h } = this;
    let head = 0;
    this.q.length = 0;
    this.inQ.fill(0); // a previous call may have returned early with flags set
    const seedList = seeds ?? null;
    if (seedList) {
      for (const id of seedList) {
        if (!this.inQ[id]) { this.inQ[id] = 1; this.q.push(id); }
      }
    } else {
      for (let i = 0; i < w + h; i++) {
        this.q.push(i);
        this.inQ[i] = 1;
      }
    }
    const enqueue = (id) => {
      if (!this.inQ[id]) { this.inQ[id] = 1; this.q.push(id); }
    };
    while (head < this.q.length) {
      if (this.work >= this.budget) return 2;
      const id = this.q[head++];
      this.inQ[id] = 0;
      let n;
      let isRow;
      let idx;
      if (id < h) {
        isRow = true;
        idx = id;
        n = w;
        for (let i = 0; i < w; i++) this.line[i] = grid[id * w + i];
      } else {
        isRow = false;
        idx = id - h;
        n = h;
        for (let i = 0; i < h; i++) this.line[i] = grid[i * w + idx];
      }
      const clue = isRow ? this.rows[idx] : this.cols[idx];
      let bad = false;
      const r = this.solveLine(n, clue, (p, val) => {
        const gi = isRow ? idx * w + p : p * w + idx;
        if (grid[gi] === UNKNOWN) {
          grid[gi] = val;
          enqueue(isRow ? h + p : p);
        } else if (grid[gi] !== val) {
          bad = true;
        }
      });
      if (bad || r === -1) return 1;
    }
    return 0;
  }

  isSolved(grid) {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
    return true;
  }

  // Most constrained line with unknowns: [isRow, idx, unknownCount].
  // A line with a single unknown is the most constrained possible, so
  // return it at once instead of scanning the rest of the grid.
  pickLine(grid) {
    const { w, h } = this;
    let best = null;
    let bestCount = Infinity;
    for (let r = 0; r < h; r++) {
      let c = 0;
      for (let i = 0; i < w; i++) if (grid[r * w + i] === UNKNOWN) c++;
      if (c === 1) return [true, r, 1];
      if (c > 0 && c < bestCount) { bestCount = c; best = [true, r, c]; }
    }
    for (let c = 0; c < w; c++) {
      let n = 0;
      for (let i = 0; i < h; i++) if (grid[i * w + c] === UNKNOWN) n++;
      if (n === 1) return [false, c, 1];
      if (n > 0 && n < bestCount) { bestCount = n; best = [false, c, n]; }
    }
    return best;
  }

  // Full probing on the most constrained line's unknown cells: each cell is
  // tried both ways with propagation seeded at its two lines. A value that
  // contradicts adopts the other trial's whole grid (it is already at a
  // fixed point); when both trials are consistent, every cell the two
  // trials agree on is forced (the intersection), and its lines go into
  // this.probeSeeds for the caller's propagation. A trial that solves the
  // puzzle ends the search at once.
  // Returns 0 none forced, 1 forced (propagate probeSeeds), 2 budget out,
  // 3 solved (this.solution set), -1 contradiction.
  probe(grid) {
    const pick = this.pickLine(grid);
    if (!pick) return 0;
    const [isRow, idx] = pick;
    const { w, h } = this;
    const cells = [];
    const n = isRow ? w : h;
    for (let p = 0; p < n && cells.length < 20; p++) {
      const gi = isRow ? idx * w + p : p * w + idx;
      if (grid[gi] === UNKNOWN) cells.push(gi);
    }
    this.probeSeeds = [];
    let forcedAny = 0;
    for (const gi of cells) {
      if (grid[gi] !== UNKNOWN) continue; // an earlier adoption may have set it
      if (this.work >= this.budget) return 2;
      const row = (gi / w) | 0;
      const col = gi % w;
      const seeds = [row, h + col];
      const g1 = grid.slice();
      g1[gi] = FILLED;
      const r1 = this.propagate(g1, seeds);
      if (r1 === 2) return 2;
      if (r1 === 1) {
        const g2 = grid.slice();
        g2[gi] = EMPTY;
        const r2 = this.propagate(g2, seeds);
        if (r2 === 2) return 2;
        if (r2 === 1) return -1;
        if (this.isSolved(g2)) { this.solution = g2; return 3; }
        grid.set(g2); // empty trial's whole fixed point is forced
        forcedAny = 1;
        continue;
      }
      if (this.isSolved(g1)) { this.solution = g1; return 3; }
      const g2 = grid.slice();
      g2[gi] = EMPTY;
      const r2 = this.propagate(g2, seeds);
      if (r2 === 2) return 2;
      if (r2 === 1) {
        grid.set(g1); // filled trial's whole fixed point is forced
        forcedAny = 1;
        continue;
      }
      if (this.isSolved(g2)) { this.solution = g2; return 3; }
      // Both consistent: force the cells both trials agree on, then
      // propagate them at once so the grid stays at a fixed point for
      // the next trial cell.
      const seeds2 = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && g1[i] !== UNKNOWN && g1[i] === g2[i]) {
          grid[i] = g1[i];
          forcedAny = 1;
          seeds2.push((i / w) | 0, h + (i % w));
        }
      }
      if (seeds2.length > 0) {
        const r3 = this.propagate(grid, seeds2);
        if (r3 === 1) return -1;
        if (r3 === 2) return 2;
        if (this.isSolved(grid)) { this.solution = grid.slice(); return 3; }
      }
    }
    return forcedAny;
  }

  search(grid, seeds, depth) {
    this.nodes++;
    if (this.nodes > this.nodeCap) { this.aborted = true; return false; }
    const r = this.propagate(grid, seeds ?? null);
    if (r === 1) return false;
    if (r === 2) { this.budgetHit = true; return false; }
    if (this.isSolved(grid)) { this.solution = grid.slice(); return true; }
    // Probe only near the root, where it prunes the most; deeper nodes
    // rely on propagation and branching, since probing costs a cascade
    // per trial cell and dominates the budget down the tree.
    if (depth <= 2) {
      // Probe a few rounds; each forced cell restarts propagation, seeded
      // with only the forced cells' lines.
      for (let round = 0; round < 3; round++) {
        const pr = this.probe(grid);
        if (pr === 3) return true;
        if (pr === -1) return false;
        if (pr === 2) { this.budgetHit = true; return false; }
        if (pr === 0) break;
        const r2 = this.propagate(grid, this.probeSeeds);
        if (r2 === 1) return false;
        if (r2 === 2) { this.budgetHit = true; return false; }
        if (this.isSolved(grid)) { this.solution = grid.slice(); return true; }
      }
    }
    const pick = this.pickLine(grid);
    if (!pick) { this.solution = grid.slice(); return true; }
    const [isRow, idx] = pick;
    const w = this.w;
    const n = isRow ? w : this.h;
    let gi = -1;
    for (let p = 0; p < n; p++) {
      const g = isRow ? idx * w + p : p * w + idx;
      if (grid[g] === UNKNOWN) { gi = g; break; }
    }
    if (gi < 0) { this.solution = grid.slice(); return true; }
    const row = (gi / w) | 0;
    const col = gi % w;
    for (const val of [FILLED, EMPTY]) {
      if (this.work >= this.budget) { this.budgetHit = true; return false; }
      const g2 = grid.slice();
      g2[gi] = val;
      if (this.search(g2, [row, this.h + col], depth + 1)) return true;
      if (this.budgetHit || this.aborted) return false;
    }
    return false;
  }

  solve() {
    this.budget = WORK_PER_CELL * this.w * this.h;
    this.budgetHit = false;
    this.solution = null;
    this.nodes = 0;
    this.nodeCap = 1e9; // no node cap: the work budget is the throttle
    this.aborted = false;
    const grid = new Uint8Array(this.w * this.h).fill(UNKNOWN);
    const ok = this.search(grid, null, 0);
    if (ok && this.solution) return { grid: this.solution, solved: true, work: this.work, budgetHit: false };
    const out = new Uint8Array(this.w * this.h).fill(UNKNOWN);
    this.budgetHit = false;
    this.propagate(out, null);
    return { grid: out, solved: false, work: this.work, budgetHit: this.budgetHit };
  }
}

function gridText(puzzle, grid) {
  const lines = [];
  for (let r = 0; r < puzzle.h; r++) {
    let s = '';
    for (let c = 0; c < puzzle.w; c++) {
      const v = grid[r * puzzle.w + c];
      s += v === FILLED ? '#' : '.';
    }
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
for (const id of ids) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Puzzle(puzzle.w, puzzle.h, puzzle.rows, puzzle.cols);
  const { grid, solved, work } = solver.solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
  console.error(`${id}: ${puzzle.w}x${puzzle.h} solved=${solved} work=${work}`);
}
