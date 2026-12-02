// Nonogram solver — single file, Node 22, stdlib only.
// Reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt.
// Method: exact per-line solving (block-placement reachability, forward + backward
// tables, intersect what every consistent placement agrees on), propagation to a
// fixed point, then deterministic depth-first search. Work is counted in line
// solves; the search never reads the clock and never rolls dice, so two runs on
// the same input write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Total line solves allowed for the whole set of 10 puzzles. At ~30-40us a
// solve locally this is roughly 30-40s of work — inside the 60s wall with
// margin for a slower grading CPU. The per-puzzle shares below keep the run
// inside the wall.
const TOTAL_WORK = 1_000_000;

// ---------------------------------------------------------------- puzzle I/O

type Clues = { width: number; height: number; rows: number[][]; cols: number[][] };

function parsePuzzle(text: string): Clues {
  const lines = text.trim().split("\n");
  const [width, height] = lines[0]!.split(" ").map(Number);
  const clue = (l: string) => (l.trim() === "0" ? [] : l.trim().split(" ").map(Number));
  return {
    width: width!,
    height: height!,
    rows: lines.slice(1, 1 + height!).map(clue),
    cols: lines.slice(1 + height!, 1 + height! + width!).map(clue),
  };
}

// ------------------------------------------------------- one line, solved exact
//
// Scratch tables, reused across calls (calls are strictly sequential).
// before[j][i]: first j blocks can be placed inside cells [0, i).
// after[j][i]: blocks j..k-1 can be placed inside cells [i, n).
// A cell is fillable when some block covers it in a feasible placement, and
// emptiable when some split leaves it outside every block.
const scratch = {
  before: new Uint8Array(0),
  after: new Uint8Array(0),
  filledBefore: new Int32Array(0),
  emptyBefore: new Int32Array(0),
  fillMark: new Int32Array(0),
  ways: new Int32Array(0),
};

function growScratch(n: number, k: number) {
  const need = (k + 1) * (n + 2);
  if (scratch.before.length < need) {
    scratch.before = new Uint8Array(need);
    scratch.after = new Uint8Array(need);
  }
  if (scratch.filledBefore.length < n + 1) {
    scratch.filledBefore = new Int32Array(n + 1);
    scratch.emptyBefore = new Int32Array(n + 1);
  }
  if (scratch.fillMark.length < n + 1) scratch.fillMark = new Int32Array(n + 1);
}

// Solve one line exactly. `cells` holds UNKNOWN/FILLED/EMPTY; `out` receives the
// forced values (same length). Returns false when no placement fits the clue.
function solveLine(cells: Int8Array, clue: number[], out: Int8Array): boolean {
  const n = cells.length;
  const k = clue.length;
  growScratch(n, k);
  const { before, after, filledBefore, emptyBefore, fillMark } = scratch;
  const W = n + 2; // stride of the `after` table (index j*W + i)
  const Wb = n + 1; // stride of the `before` table

  for (let i = 0; i < n; i++) {
    filledBefore[i + 1] = filledBefore[i] + (cells[i] === FILLED ? 1 : 0);
    emptyBefore[i + 1] = emptyBefore[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  const hasFilled = (a: number, b: number) => filledBefore[b] - filledBefore[a] > 0;
  const hasEmpty = (a: number, b: number) => emptyBefore[b] - emptyBefore[a] > 0;

  // before[0][i]: cells [0, i) hold no filled cell.
  for (let i = 0; i <= n; i++) before[i] = hasFilled(0, i) ? 0 : 1;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    const row = j * Wb;
    const prev = (j - 1) * Wb;
    before[row] = 0;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      // cell i-1 left empty: first j blocks already fit in [0, i-1).
      if (cells[i - 1] !== FILLED && before[row + i - 1]) ok = 1;
      // block j-1 ends at i (occupies [s, i)).
      const s = i - len;
      if (!ok && s >= 0 && !hasEmpty(s, i)) {
        if (j === 1) {
          if (before[s]) ok = 1;
        } else if (s >= 1 && cells[s - 1] !== FILLED && before[prev + s - 1]) {
          ok = 1;
        }
      }
      before[row + i] = ok;
    }
  }
  if (!before[k * Wb + n]) return false;

  // after[k][i]: cells [i, n) hold no filled cell.
  for (let i = 0; i <= n; i++) after[k * W + i] = hasFilled(i, n) ? 0 : 1;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    const row = j * W;
    const next = (j + 1) * W;
    after[row + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      // cell i left empty: blocks j.. fit from i+1.
      if (cells[i] !== FILLED && after[row + i + 1]) ok = 1;
      // block j starts at i (occupies [i, e)).
      const e = i + len;
      if (!ok && e <= n && !hasEmpty(i, e)) {
        if (j === k - 1) {
          if (after[k * W + e]) ok = 1;
        } else if (e < n && cells[e] !== FILLED && after[next + e + 1]) {
          ok = 1;
        }
      }
      after[row + i] = ok;
    }
  }

  // A cell can be empty when some split of the blocks leaves it uncovered.
  // A cell can be filled when some block covers it in a feasible placement:
  // sweep every feasible (block, start) once and mark the cells it covers.
  for (let c = 0; c <= n; c++) fillMark[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    for (let s = 0; s + len <= n; s++) {
      if (hasEmpty(s, s + len)) continue;
      const e = s + len;
      const left = j === 0 ? before[s] === 1 : s >= 1 && cells[s - 1] !== FILLED && before[j * Wb + s - 1] === 1;
      if (!left) continue;
      const right =
        j === k - 1 ? after[k * W + e] === 1 : e < n && cells[e] !== FILLED && after[(j + 1) * W + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let covered = 0;
  for (let c = 0; c < n; c++) {
    // Accumulate first: filled cells also carry the sweep's marks.
    covered += fillMark[c];
    if (cells[c] === FILLED) {
      out[c] = FILLED;
      continue;
    }
    const canFill = covered > 0;
    let canEmpty = 0;
    for (let j = 0; j <= k; j++) {
      if (before[j * Wb + c] && after[j * W + c + 1]) {
        canEmpty = 1;
        break;
      }
    }
    if (!canEmpty && !canFill) return false;
    out[c] = canFill && !canEmpty ? FILLED : !canFill && canEmpty ? EMPTY : UNKNOWN;
  }
  return true;
}

// How many placements of `clue` still fit `cells` (capped at `cap`). A line
// with few placements is the most constrained place to branch: every value
// tried there cuts the tree the most.
function countPlacements(cells: Int8Array, clue: number[], cap: number): number {
  const n = cells.length;
  const k = clue.length;
  const need = (k + 1) * (n + 1);
  if (scratch.ways.length < need) scratch.ways = new Int32Array(need);
  const ways = scratch.ways;
  const W = n + 1;
  // Prefix counts of known cells, for O(1) range questions.
  growScratch(n, k);
  const { filledBefore, emptyBefore } = scratch;
  for (let i = 0; i < n; i++) {
    filledBefore[i + 1] = filledBefore[i] + (cells[i] === FILLED ? 1 : 0);
    emptyBefore[i + 1] = emptyBefore[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  const hasFilled = (a: number, b: number) => filledBefore[b] - filledBefore[a] > 0;
  const hasEmpty = (a: number, b: number) => emptyBefore[b] - emptyBefore[a] > 0;
  // ways[0][i]: zero blocks fit in [0, i) exactly when nothing there is filled.
  for (let i = 0; i <= n; i++) ways[i] = hasFilled(0, i) ? 0 : 1;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    const row = j * W;
    const prev = (j - 1) * W;
    ways[row] = 0;
    for (let i = 1; i <= n; i++) {
      let total = 0;
      // cell i-1 left empty.
      if (cells[i - 1] !== FILLED) total += ways[row + i - 1];
      // block j-1 ends at i.
      const s = i - len;
      if (s >= 0 && !hasEmpty(s, i)) {
        if (j === 1) total += ways[s];
        else if (s >= 1 && cells[s - 1] !== FILLED) total += ways[prev + s - 1];
      }
      ways[row + i] = total > cap ? cap : total;
    }
  }
  return ways[k * W + n]!;
}

// Every full placement of `clue` that still fits `cells` (at most `cap` of
// them). A placement fixes the whole line at once, so branching over a
// line's placements — instead of over one cell — cuts the tree far faster
// when the line has few placements left.
function listPlacements(cells: Int8Array, clue: number[], cap: number): Int8Array[] {
  const n = cells.length;
  const k = clue.length;
  const out: Int8Array[] = [];
  const cur = new Int8Array(n).fill(EMPTY);
  const place = (j: number, pos: number): void => {
    if (out.length >= cap) return;
    // The separator before this block must be empty, not filled.
    if (j > 0 && cells[pos - 1] === FILLED) return;
    if (j === k) {
      for (let i = pos; i < n; i++) if (cells[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j]!;
    const rest = clue.slice(j).reduce((a, b) => a + b, 0) + (k - j - 1);
    for (let s = pos; s + rest <= n; s++) {
      if (out.length >= cap) return;
      // The gap [pos, s) must hold no filled cell; a filled cell there only
      // grows with a later start, so stop.
      let gapOk = true;
      for (let i = pos; i < s; i++) {
        if (cells[i] === FILLED) {
          gapOk = false;
          break;
        }
      }
      if (!gapOk) break;
      // The block [s, s+len) must hold no empty cell.
      let blockOk = true;
      for (let i = s; i < s + len; i++) {
        if (cells[i] === EMPTY) {
          blockOk = false;
          break;
        }
      }
      if (!blockOk) {
        // Cell s must be covered by this block; if it cannot start here, no
        // later start covers it either.
        if (cells[s] === FILLED) break;
        continue;
      }
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      place(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      // A later start would leave the filled cell s empty.
      if (cells[s] === FILLED) break;
    }
  };
  place(0, 0);
  return out;
}

// ------------------------------------------------------------ propagate + search

type Board = {
  puzzle: Clues;
  cells: Int8Array;
  work: number; // line solves spent on this puzzle
  budget: number;
  spent: boolean; // budget exhausted
};

function propagate(
  b: Board,
  firstRows?: Uint8Array,
  firstCols?: Uint8Array,
): "solved" | "stuck" | "contradiction" | "spent" {
  const { width: W, height: H, rows, cols } = b.puzzle;
  // A child node only needs the branch cell's row and column re-solved first;
  // everything else is already at the parent's fixed point.
  const rowDirty = firstRows ?? new Uint8Array(H).fill(1);
  const colDirty = firstCols ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let moved = true; moved; ) {
    moved = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = b.cells[y * W + x]!;
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++b.work > b.budget) {
        b.spent = true;
        return "spent";
      }
      if (!solveLine(rowBuf, rows[y]!, rowOut)) return "contradiction";
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          b.cells[y * W + x] = rowOut[x]!;
          colDirty[x] = 1;
          moved = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = b.cells[y * W + x]!;
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++b.work > b.budget) {
        b.spent = true;
        return "spent";
      }
      if (!solveLine(colBuf, cols[x]!, colOut)) return "contradiction";
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          b.cells[y * W + x] = colOut[y]!;
          rowDirty[y] = 1;
          moved = true;
        }
      }
    }
  }
  for (let i = 0; i < b.cells.length; i++) if (b.cells[i] === UNKNOWN) return "stuck";
  return verify(b.puzzle, b.cells) ? "solved" : "contradiction";
}

function verify(p: Clues, cells: Int8Array): boolean {
  const { width: W, height: H } = p;
  const same = (a: number[], b: number[]) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    const line: number[] = [];
    let run = 0;
    for (let x = 0; x < W; x++) {
      if (cells[y * W + x] === FILLED) run++;
      else if (run > 0) {
        line.push(run);
        run = 0;
      }
    }
    if (run > 0) line.push(run);
    if (!same(line, p.rows[y]!)) return false;
  }
  for (let x = 0; x < W; x++) {
    const line: number[] = [];
    let run = 0;
    for (let y = 0; y < H; y++) {
      if (cells[y * W + x] === FILLED) run++;
      else if (run > 0) {
        line.push(run);
        run = 0;
      }
    }
    if (run > 0) line.push(run);
    if (!same(line, p.cols[x]!)) return false;
  }
  return true;
}

// Branch choice: the first unknown cell of the most constrained line — the
// line with the fewest unknown cells, and among those the fewest placements.
// Returns the cell plus which value to try first (the one most of the line's
// placements use), and the chosen line itself, so the search can branch over
// the line's placements when there are few of them.
function pickBranch(
  puzzle: Clues,
  cells: Int8Array,
): { cell: number; filledFirst: boolean; lineIsRow: boolean; lineIdx: number; lineCount: number } {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  // Fewest unknowns among lines that still have any: a fully known line must
  // not drag the minimum to zero and disqualify every other line.
  let minUnknowns = Infinity;
  const unknowns = (line: Int8Array) => {
    let n = 0;
    for (let i = 0; i < line.length; i++) if (line[i] === UNKNOWN) n++;
    return n;
  };
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) rowBuf[x] = cells[y * W + x]!;
    const n = unknowns(rowBuf);
    if (n > 0) minUnknowns = Math.min(minUnknowns, n);
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) colBuf[y] = cells[y * W + x]!;
    const n = unknowns(colBuf);
    if (n > 0) minUnknowns = Math.min(minUnknowns, n);
  }
  let best = -1;
  let bestCount = Infinity;
  let bestLine: Int8Array | null = null;
  let bestClue: number[] = [];
  let bestPos = -1;
  let bestIsRow = true;
  let bestIdx = -1;
  const consider = (isRow: boolean, idx: number, line: Int8Array, clue: number[]) => {
    let n = 0;
    let first = -1;
    for (let i = 0; i < line.length; i++) {
      if (line[i] === UNKNOWN) {
        n++;
        if (first < 0) first = i;
      }
    }
    if (n === 0 || n > minUnknowns) return;
    const count = countPlacements(line, clue, 256);
    if (count < bestCount) {
      bestCount = count;
      best = isRow ? idx * W + first : first * W + idx;
      bestLine = line.slice();
      bestClue = clue;
      bestPos = first;
      bestIsRow = isRow;
      bestIdx = idx;
    }
  };
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) rowBuf[x] = cells[y * W + x]!;
    consider(true, y, rowBuf, rows[y]!);
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) colBuf[y] = cells[y * W + x]!;
    consider(false, x, colBuf, cols[x]!);
  }
  // Majority first: count the line's placements with the branch cell filled
  // vs empty; the majority value is the better first guess.
  let filledFirst = true;
  if (bestLine && bestPos >= 0) {
    const filledLine = bestLine.slice();
    filledLine[bestPos] = FILLED;
    const emptyLine = bestLine.slice();
    emptyLine[bestPos] = EMPTY;
    filledFirst = countPlacements(filledLine, bestClue, 256) >= countPlacements(emptyLine, bestClue, 256);
  }
  return { cell: best, filledFirst, lineIsRow: bestIsRow, lineIdx: bestIdx, lineCount: bestCount };
}

// Probing: at a stuck board, try every unknown cell both ways with propagation
// only. A value that contradicts is ruled out; cells both trials agree on get
// fixed. One probing pass often cracks what plain propagation cannot, and it
// is sound: propagation only ever forces cells every solution must have.
// `dr`/`dc` say which lines changed since the parent's fixed point (a child
// node passes only those); without them the whole board is re-solved.
function probeBoard(b: Board, dr?: Uint8Array, dc?: Uint8Array): "solved" | "stuck" | "contradiction" | "spent" {
  let status: "solved" | "stuck" | "contradiction" | "spent";
  if (dr && dc) {
    status = propagate(b, dr, dc);
  } else {
    status = propagate(b);
  }
  if (status !== "stuck") return status;
  const { width: W, height: H } = b.puzzle;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < b.cells.length; cell++) {
      if (b.cells[cell] !== UNKNOWN) continue;
      const row = (cell / W) | 0;
      const col = cell % W;
      const trials: { status: string; grid: Int8Array }[] = [];
      let solved: Int8Array | null = null;
      for (const value of [FILLED, EMPTY]) {
        const child: Board = {
          puzzle: b.puzzle,
          cells: b.cells.slice(),
          work: b.work,
          budget: b.budget,
          spent: false,
        };
        child.cells[cell] = value;
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        dr[row] = 1;
        dc[col] = 1;
        const st = propagate(child, dr, dc);
        b.work = child.work;
        if (child.spent || st === "spent") {
          b.spent = true;
          return "spent";
        }
        trials.push({ status: st, grid: child.cells });
        if (st === "solved") {
          solved = child.cells;
          break;
        }
      }
      if (solved) {
        b.cells.set(solved);
        return "solved";
      }
      const [filled, empty] = trials as [{ status: string; grid: Int8Array }, { status: string; grid: Int8Array }];
      if (filled.status === "contradiction" && empty.status === "contradiction") return "contradiction";
      // A contradicted trial rules its value out: adopt the other trial's
      // whole propagated grid — it is already at the fixed point, so no
      // re-propagation is needed. Keep scanning: the board changed, but the
      // later cells' trials just run against the newer board.
      if (filled.status === "contradiction") {
        b.cells.set(empty.grid);
        moved = true;
      } else if (empty.status === "contradiction") {
        b.cells.set(filled.grid);
        moved = true;
      } else {
        let changed = false;
        for (let i = 0; i < b.cells.length; i++) {
          if (b.cells[i] === UNKNOWN && filled.grid[i] !== UNKNOWN && filled.grid[i] === empty.grid[i]) {
            b.cells[i] = filled.grid[i]!;
            changed = true;
          }
        }
        if (changed) {
          moved = true;
          const st = propagate(b);
          if (b.spent || st === "spent") return "spent";
          if (st !== "stuck") return st;
        }
      }
    }
  }
  return "stuck";
}

// Depth-first search on an explicit stack: the branch depth can run into the
// thousands, far past the call stack, so recursion is not an option.
// Returns the solved grid, or null when the budget ran out (or the puzzle is
// contradictory, which cannot happen for a generated set).
// Probing runs while the board is small enough for it to pay: on the big
// puzzles a probe pass fixes almost nothing and costs tens of thousands of
// line solves, so there plain propagation + placement branching does the work.
// When the most constrained line has few placements, the search branches over
// the whole line at once; otherwise it branches over one cell, majority value
// first.
const PROBE_MAX_UNKNOWN = 2500;
const PLACEMENT_BRANCH_MAX = 24;

function search(b: Board): Int8Array | null {
  const ctx = { work: b.work, budget: b.budget, spent: false };
  type Frame = {
    cells: Int8Array;
    depth: number;
    // Lines that changed since the parent's fixed point; the child only
    // re-solves those first. Undefined means re-solve the whole board.
    dirty?: { dr: Uint8Array; dc: Uint8Array };
    settled: boolean;
    options: { grid: Int8Array; dirty?: { dr: Uint8Array; dc: Uint8Array } }[];
    tried: number;
  };
  const settle = (f: Frame): "solved" | "stuck" | "contradiction" | "spent" => {
    const board: Board = { puzzle: b.puzzle, cells: f.cells, work: ctx.work, budget: ctx.budget, spent: false };
    let unknowns = 0;
    for (let i = 0; i < f.cells.length; i++) if (f.cells[i] === UNKNOWN) unknowns++;
    let status: "solved" | "stuck" | "contradiction" | "spent";
    if (unknowns <= PROBE_MAX_UNKNOWN) {
      status = f.dirty ? probeBoard(board, f.dirty.dr, f.dirty.dc) : probeBoard(board);
    } else if (f.dirty) {
      status = propagate(board, f.dirty.dr, f.dirty.dc);
    } else {
      status = propagate(board);
    }
    ctx.work = board.work;
    ctx.spent = board.spent;
    return status;
  };
  const stack: Frame[] = [{ cells: b.cells, depth: 0, settled: false, options: [], tried: 0 }];
  while (stack.length > 0) {
    const f = stack[stack.length - 1]!;
    if (!f.settled) {
      f.settled = true;
      const status = settle(f);
      if (ctx.spent || status === "spent") {
        b.work = ctx.work;
        b.spent = true;
        return null;
      }
      if (status === "solved") {
        b.work = ctx.work;
        return f.cells;
      }
      if (status === "contradiction") {
        stack.pop();
        continue;
      }
      const pick = pickBranch(b.puzzle, f.cells);
      if (pick.cell < 0) {
        // Stuck with no unknown cell to branch on: cannot happen on a sound
        // board, but never descend on an invalid branch — backtrack instead.
        stack.pop();
        continue;
      }
      const { width: W, height: H } = b.puzzle;
      if (pick.lineCount <= PLACEMENT_BRANCH_MAX) {
        // Branch over the line's placements: each child fixes the whole line.
        const line = new Int8Array(pick.lineIsRow ? W : H);
        if (pick.lineIsRow) {
          for (let x = 0; x < W; x++) line[x] = f.cells[pick.lineIdx * W + x]!;
        } else {
          for (let y = 0; y < H; y++) line[y] = f.cells[y * W + pick.lineIdx]!;
        }
        const clue = pick.lineIsRow ? b.puzzle.rows[pick.lineIdx]! : b.puzzle.cols[pick.lineIdx]!;
        const placements = listPlacements(line, clue, PLACEMENT_BRANCH_MAX + 1);
        if (placements.length === 0) {
          // No placement fits: contradiction, backtrack.
          stack.pop();
          continue;
        }
        f.options = placements.map((pl) => {
          const g = f.cells.slice();
          const dr = new Uint8Array(H);
          const dc = new Uint8Array(W);
          if (pick.lineIsRow) {
            dr[pick.lineIdx] = 1;
            for (let x = 0; x < W; x++) {
              g[pick.lineIdx * W + x] = pl[x]!;
              if (pl[x] !== line[x]) dc[x] = 1;
            }
          } else {
            dc[pick.lineIdx] = 1;
            for (let y = 0; y < H; y++) {
              g[y * W + pick.lineIdx] = pl[y]!;
              if (pl[y] !== line[y]) dr[y] = 1;
            }
          }
          return { grid: g, dirty: { dr, dc } };
        });
      } else {
        // Branch over one cell, majority value first. Only its row and
        // column can move, so the child re-solves just those two lines.
        const filledFirst = pick.filledFirst;
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        dr[(pick.cell / W) | 0] = 1;
        dc[pick.cell % W] = 1;
        f.options = [0, 1].map((k) => {
          const g = f.cells.slice();
          g[pick.cell] = k === 0 ? (filledFirst ? FILLED : EMPTY) : filledFirst ? EMPTY : FILLED;
          return { grid: g, dirty: { dr, dc } };
        });
      }
      f.tried = 0;
    }
    if (f.tried < f.options.length) {
      const child = f.options[f.tried++]!;
      stack.push({
        cells: child.grid,
        depth: f.depth + 1,
        dirty: child.dirty,
        settled: false,
        options: [],
        tried: 0,
      });
    } else {
      stack.pop();
    }
  }
  b.work = ctx.work;
  return null;
}

// One puzzle: propagate + search inside its share of the work budget. Always
// returns a full grid; unsolved cells come out empty so the format stays valid.
function solvePuzzle(p: Clues, budget: number): { cells: Int8Array; work: number; solved: boolean } {
  const b: Board = { puzzle: p, cells: new Int8Array(p.width * p.height), work: 0, budget, spent: false };
  // Keep the root propagation's partial grid: it is the fallback if the search
  // runs out of budget (unknowns emptied, format still valid).
  const rootCells = new Int8Array(p.width * p.height);
  const root: Board = { puzzle: p, cells: rootCells, work: 0, budget, spent: false };
  propagate(root);
  b.work = root.work; // the root pass counts against the same share
  const found = search(b);
  if (found) return { cells: found, work: b.work, solved: true };
  const fallback = new Int8Array(p.width * p.height);
  for (let i = 0; i < fallback.length; i++) fallback[i] = rootCells[i] === FILLED ? FILLED : EMPTY;
  return { cells: fallback, work: b.work, solved: false };
}

// --------------------------------------------------------------------- driver

const inputDir = process.env.MAKEFUN_INPUT_DIR ?? "/input";
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? "/output";

const ids = readdirSync(inputDir).sort();
const puzzles = ids.map((id) => ({ id, puzzle: parsePuzzle(readFileSync(join(inputDir, id, "puzzle.txt"), "utf8")) }));
// Hand out the budget by puzzle size (bigger puzzles need more line solves),
// and roll unspent budget forward: each puzzle's share is a cap, not a spend.
const sizes = puzzles.map((p) => p.puzzle.width * p.puzzle.height);
const totalSize = sizes.reduce((a, b) => a + b, 0);
let remainingWork = TOTAL_WORK;
let remainingSize = totalSize;
for (let i = 0; i < puzzles.length; i++) {
  const { id, puzzle } = puzzles[i]!;
  const share =
    i === puzzles.length - 1
      ? remainingWork
      : Math.max(20_000, Math.floor((remainingWork * sizes[i]!) / remainingSize));
  const { cells, work } = solvePuzzle(puzzle, share);
  remainingWork -= Math.min(work, share);
  remainingSize -= sizes[i]!;
  const rows: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let line = "";
    for (let x = 0; x < puzzle.width; x++) line += cells[y * puzzle.width + x] === FILLED ? "#" : ".";
    rows.push(line);
  }
  mkdirSync(join(outputDir, id), { recursive: true });
  writeFileSync(join(outputDir, id, "solution.txt"), rows.join("\n") + "\n");
  // stderr only: the grading harness reads /output, not our logs.
  console.error(`${id}: ${puzzle.width}x${puzzle.height} work=${work}/${share}`);
}
