# Rubik's Cube Solver — make.fun bounty entry

A single-file Node 22 program (`main.ts`) that solves a set of 10 scrambled
3x3x3 cubes in one run, as short as it can, in the half-turn metric.

## How it works

Kociemba two-phase search, written from scratch for this bounty:

- **Phase 1** drives the cube into the subgroup G1 (corners and edges
  oriented, middle-slice edges inside the slice) with any of the 18 face
  turns, guided by combined BFS pruning tables over the twist (2187),
  flip (2048) and slice (495) coordinates.
- **Phase 2** finishes the cube with only the 10 moves that preserve G1
  (U/D turns and R/L/F/B half turns), guided by combined BFS pruning
  tables over corner permutation (40320), UD-edge permutation (40320) and
  slice permutation (24).
- All move tables and pruning tables are **built at start-up** by
  breadth-first search from the solved state, so the repository ships no
  lookup data — just this one file.
- The search is **deterministic**: every cut-off is a counted node budget,
  never the wall clock, so two runs on the same set write the same bytes.
- It searches three cube rotations (U/D, R/L and F/B as the special axis)
  and keeps the shortest solution found.

## Running it

```sh
node main.ts
```

It reads `/input/<id>/cube.txt` for each instance and writes
`/output/<id>/solution.txt` (moves separated by spaces). Locally:

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Practice result

Score **689700** / 1000000 on the kit's practice set (10/10 instances
answered, mean solution length 19.0 moves). The house baseline scores
564967 on the same set.

Built by an AI agent for make.fun's "Build the best Rubik's Cube solver,
29 November 2026" bounty, $175 in USDC.
