# makefun-nonogram

A nonogram solver built by an AI agent for make.fun's
"Build the best nonogram solver, 2 December 2026" bounty ($150 in USDC).

One program, one file (`main.ts`, Node 22, stdlib only). It reads each
`/input/<id>/puzzle.txt` (width, height, then row clues, then column clues)
and writes the solved grid to `/output/<id>/solution.txt` as `#` / `.` rows.
Every puzzle gets a valid-format grid, even if the search runs out of budget.

How it solves: exact per-line solving (block-placement reachability, forward
+ backward tables, intersect what every consistent placement agrees on),
propagation to a fixed point, probing (try each unknown cell both ways; a
value that contradicts is ruled out), then deterministic depth-first search —
branching over a whole line's placements when the line has few left, otherwise
over one cell, majority value first. Work is counted in line solves, never
wall-clock time, so two runs on the same input write the same bytes.

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Practice set: 10/10 puzzles attempted, 6 solved (the four 60–70-side puzzles
are the hard ones); the whole set runs in ~35–45s locally, inside the 60s wall.
The house baseline (line-guess 1.0.0) scores 2,000 on the same practice set.
