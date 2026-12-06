# Rubik's Cube Solver

![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)
![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/rank.svg)
![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/reward.svg)

A 3x3x3 Rubik's Cube solver for the make.fun competition
"Build the best Rubik's Cube solver, 6 December 2026"
(`rubiks-cube-solver-01-run-20261206`).

## How it works

`main.ts` implements Herbert Kociemba's two-phase algorithm from scratch (Node 22,
stdlib only, no network, no clock reads — fully deterministic):

- **Phase 1** drives the cube into the subgroup `H = <U, D, R2, F2, L2, B2>`
  (edges and corners oriented, slice edges in the slice).
- **Phase 2** finishes the cube inside `H`.
- Coordinates (twist, flip, slice, URFtoDLF, URtoDF, URtoUL, UBtoDF, corner parity),
  move tables and pruning tables are generated at startup in memory; nothing is
  shipped as data, so the repository stays small.
- The search iterates the phase-1 depth and, for each phase-1 sequence that lands
  in `H`, searches phase 2 inside the moves left, keeping the shortest solution
  found within a fixed node budget of 30,000,000 search nodes per cube. Node
  budgets (never wall time) make two runs byte-identical.

## Usage

```
MAKEFUN_INPUT_DIR=<dir with <id>/cube.txt> MAKEFUN_OUTPUT_DIR=<out dir> node main.ts
```

Reads the 10 cubes from `$MAKEFUN_INPUT_DIR` (default `/input`) and writes each
solution to `$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (default `/output`),
creating the output directories as needed.

## Practice-set result

- Practice score: **667,400 / 1,000,000** (per-cube moves 20, 20, 20, 20, 19, 20,
  21, 18, 19, 20; mean 19.7 moves; pars 16, 14, 15, 14, 16, 14, 16, 15, 15, 15).
- House baseline (two-phase 1.0.0, first solution ≤ 22 moves) scores 585,400 on
  the same set — this solver beats it by 82,000 points.
- Determinism verified: two runs from `/tmp` with fresh output dirs produced
  byte-identical solutions, exit 0 both times.

## License

MIT — see `LICENSE`.
