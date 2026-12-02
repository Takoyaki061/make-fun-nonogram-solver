[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Takoyaki061/make-fun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Takoyaki061/make-fun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram solver

A nonogram solver for make.fun's [Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty ($150).

`main.ts` (Node 22, stdlib only) answers a whole set of 10 puzzles in one
run, inside the 60 s wall budget, deterministically: it budgets work by
counted line solves, never by the wall clock, so two runs write identical
bytes.

## Approach

- **Exact line solving.** Each row and column is solved exactly with a
  forward/backward dynamic program over its block placements: a cell is
  forced only when every consistent placement agrees on it. The
  separator-aware prefix check (a block's predecessors must fit strictly
  before its separator cell) keeps the deduction exact — verified against
  the kit's reference line solver on thousands of random lines.
- **Propagation to a fixed point**, seeded incrementally: only the lines
  crossing a changed cell are re-solved, so a probe trial costs a cascade,
  not a rescan.
- **Full probing near the root**: each unknown cell of the most
  constrained line is tried both ways; a contradicting value adopts the
  other trial's whole fixed point, and when both trials agree, every cell
  they agree on is forced.
- **Depth-first search** on the first unknown cell of the most
  constrained line (filled first), inside a deterministic per-puzzle work
  budget. Unsolved instances are still answered in the stated format
  (unknown cells left empty), so every instance counts as answered.

## Practice score

`grade-local` on the kit's practice set: **500,000** (i001–i004 and i006
solved; i005, i007–i010 unanswered by the search within budget), slowest
execution 15.5 s of the 60 s wall. The house baseline (line-guess 1.0.0)
scores 200,000 on the same set.

## Run

```sh
node main.ts   # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```
