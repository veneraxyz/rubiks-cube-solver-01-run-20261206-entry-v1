// A 3x3x3 Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, written from
// scratch in this session (no third-party code). Node 22, stdlib only, deterministic:
// the search counts nodes, never the clock, so two runs produce byte-identical output.
//
// v2: a portfolio of four deterministic searches sharing one fixed node budget
// (22M nodes/cube, 5.5M each) — the cube, its inverse, the cube rotated so the F/B
// axis becomes U/D, and the rotated inverse — keeping the shortest verified
// solution; plus a flip-twist pattern database as a third phase-1 bound (~0.5 s
// to build in memory), and a precomputed slice move table for the hot loop.
//
// Phase 1 drives the cube into the subgroup H = <U, D, R2, F2, L2, B2> (all edges
// oriented, all corners oriented, slice edges in the slice); phase 2 finishes inside H.
// Coordinates, move tables and pruning tables are generated at startup in memory.
// Search: iterative deepening on the phase-1 depth, phase 2 inside the moves left,
// keeping the shortest solution found within a fixed node budget per cube.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- combinatorics
function Cnk(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1);
  return Math.round(s);
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
// Co-lexicographic rank of a sorted k-subset of {0..n-1}: sum of C(p[i], i+1).
function combRank(pos: number[]): number {
  let r = 0;
  for (let i = 0; i < pos.length; i++) r += Cnk(pos[i], i + 1);
  return r;
}
function combUnrank(rank: number, n: number, k: number): number[] {
  const pos = new Array<number>(k);
  let x = k - 1;
  for (let j = n - 1; j >= 0 && x >= 0; j--) {
    const c = Cnk(j, x + 1);
    if (rank >= c) { pos[x] = j; rank -= c; x--; }
  }
  return pos;
}
// Lehmer-code rank of `order` as a permutation of `items`.
function permRank(order: number[], items: number[]): number {
  const rest = items.slice();
  let r = 0;
  for (let i = 0; i < order.length; i++) {
    const idx = rest.indexOf(order[i]);
    r = r * (order.length - i) + idx;
    rest.splice(idx, 1);
  }
  return r;
}
function permUnrank(rank: number, items: number[]): number[] {
  const rest = items.slice();
  const out = new Array<number>(items.length);
  for (let i = 0; i < items.length; i++) {
    const f = FACT[items.length - 1 - i];
    const idx = Math.floor(rank / f);
    rank %= f;
    out[i] = rest[idx];
    rest.splice(idx, 1);
  }
  return out;
}

// ---------------------------------------------------------------- cubie model
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
// BASIC[face] is the quarter turn; newCp[to] = oldCp[move.cp[to]] (Kociemba's convention).
type Move = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const BASIC: Move[] = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

class Cube {
  cp: number[] = [0, 1, 2, 3, 4, 5, 6, 7];
  co: number[] = [0, 0, 0, 0, 0, 0, 0, 0];
  ep: number[] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  eo: number[] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  turnFace(f: number): this {
    const m = BASIC[f];
    const cp = new Array<number>(8), co = new Array<number>(8);
    const ep = new Array<number>(12), eo = new Array<number>(12);
    for (let to = 0; to < 8; to++) { const from = m.cp[to]; cp[to] = this.cp[from]; co[to] = (this.co[from] + m.co[to]) % 3; }
    for (let to = 0; to < 12; to++) { const from = m.ep[to]; ep[to] = this.ep[from]; eo[to] = (this.eo[from] + m.eo[to]) % 2; }
    this.cp = cp; this.co = co; this.ep = ep; this.eo = eo;
    return this;
  }
  // Move number m = face*3 + power (0 quarter, 1 half, 2 counter-quarter).
  turn(m: number): this {
    const f = (m / 3) | 0;
    const n = (m % 3) + 1;
    for (let k = 0; k < n; k++) this.turnFace(f);
    return this;
  }
  isSolved(): boolean {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
}

// Facelet string: Kociemba order, faces U, R, F, D, L, B, nine facelets each.
const FACES = 'URFDLB';
const fl = (face: string, n: number): number => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET: number[][] = [
  [fl('U', 9), fl('R', 1), fl('F', 3)], [fl('U', 7), fl('F', 1), fl('L', 3)],
  [fl('U', 1), fl('L', 1), fl('B', 3)], [fl('U', 3), fl('B', 1), fl('R', 3)],
  [fl('D', 3), fl('F', 9), fl('R', 7)], [fl('D', 1), fl('L', 9), fl('F', 7)],
  [fl('D', 7), fl('B', 9), fl('L', 7)], [fl('D', 9), fl('R', 9), fl('B', 7)],
];
const EDGE_FACELET: number[][] = [
  [fl('U', 6), fl('R', 2)], [fl('U', 8), fl('F', 2)], [fl('U', 4), fl('L', 2)], [fl('U', 2), fl('B', 2)],
  [fl('D', 6), fl('R', 8)], [fl('D', 2), fl('F', 8)], [fl('D', 4), fl('L', 8)], [fl('D', 8), fl('B', 8)],
  [fl('F', 6), fl('R', 4)], [fl('F', 4), fl('L', 6)], [fl('B', 6), fl('L', 4)], [fl('B', 4), fl('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s: string): Cube | null {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = new Cube();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}
const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

/** The inverse state: cp/co/ep/eo inverted (corner twist negated mod 3, edge flip kept). */
function invertCube(c: Cube): Cube {
  const inv = new Cube();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}
/** Invert a move sequence: reverse order, invert each move's power. */
function invertMoves(moves: number[]): number[] {
  return moves.slice().reverse().map((m) => {
    const f = (m / 3) | 0, p = m % 3;
    return f * 3 + (p === 1 ? 1 : 2 - p);
  });
}
/** A copy of `cube` with `moves` applied. */
function applyMoves(cube: Cube, moves: number[]): Cube {
  const c = new Cube();
  c.cp = cube.cp.slice(); c.co = cube.co.slice(); c.ep = cube.ep.slice(); c.eo = cube.eo.slice();
  for (const m of moves) c.turn(m);
  return c;
}
/** Facelet string of a cubie state (inverse of fromFacelets). */
function toFacelets(c: Cube): string {
  const s = new Array<string>(54).fill('?');
  for (let i = 0; i < 6; i++) s[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    const j = c.cp[i], o = c.co[i];
    for (let k = 0; k < 3; k++) s[CORNER_FACELET[i][(o + k) % 3]] = CORNER_COLOR[j][k];
  }
  for (let i = 0; i < 12; i++) {
    const j = c.ep[i], o = c.eo[i];
    s[EDGE_FACELET[i][0]] = EDGE_COLOR[j][o];
    s[EDGE_FACELET[i][1]] = EDGE_COLOR[j][1 - o];
  }
  return s.join('');
}
// Whole-cube rotations: facelet position permutations (facelet at p moves to P[p])
// derived in-session from 3D facelet coordinates; faceMap[f] = face that face f moves to.
const ROT_X_P = [18, 19, 20, 21, 22, 23, 24, 25, 26, 15, 12, 9, 16, 13, 10, 17, 14, 11, 27, 28, 29, 30, 31, 32, 33, 34, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 38, 41, 44, 37, 40, 43, 36, 39, 42, 8, 7, 6, 5, 4, 3, 2, 1, 0];
const ROT_X_F = [2, 1, 3, 5, 4, 0];
const ROT_Z_P = [11, 14, 17, 10, 13, 16, 9, 12, 15, 29, 32, 35, 28, 31, 34, 27, 30, 33, 20, 23, 26, 19, 22, 25, 18, 21, 24, 38, 41, 44, 37, 40, 43, 36, 39, 42, 2, 5, 8, 1, 4, 7, 0, 3, 6, 51, 48, 45, 52, 49, 46, 53, 50, 47];
const ROT_Z_F = [1, 3, 2, 4, 0, 5];
/** Rotate the whole cube by R and rename colors so the standard scheme holds again. */
function rotateCube(cube: Cube, P: number[], faceMap: number[]): Cube {
  const s = toFacelets(cube);
  const out = new Array<string>(54);
  for (let p = 0; p < 54; p++) out[P[p]] = FACES[faceMap[FACES.indexOf(s[p])]];
  const c = fromFacelets(out.join(''));
  if (c === null) throw new Error('rotated cube failed to parse');
  return c;
}
/** Map each move's face through `faceMap` (power unchanged). */
function mapMovesByFace(moves: number[], faceMap: number[]): number[] {
  return moves.map((m) => faceMap[(m / 3) | 0] * 3 + (m % 3));
}
function invertFaceMap(faceMap: number[]): number[] {
  const inv = new Array<number>(6);
  for (let f = 0; f < 6; f++) inv[faceMap[f]] = f;
  return inv;
}

// ---------------------------------------------------------------- coordinates
function getTwist(c: Cube): number { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + c.co[i]; return v; }
function setTwist(c: Cube, v: number): void {
  let parity = 0;
  for (let i = 6; i >= 0; i--) { const o = v % 3; v = (v / 3) | 0; c.co[i] = o; parity += o; }
  c.co[7] = (3 - (parity % 3)) % 3;
}
function getFlip(c: Cube): number { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + c.eo[i]; return v; }
function setFlip(c: Cube, v: number): void {
  let parity = 0;
  for (let i = 10; i >= 0; i--) { const o = v % 2; v = (v / 2) | 0; c.eo[i] = o; parity += o; }
  c.eo[11] = (2 - (parity % 2)) % 2;
}
// Positions (ascending) and cubie order of the tracked cubies in `perm`.
function tracked(c: Cube, perm: number[], lo: number, hi: number): { pos: number[]; order: number[] } {
  const pos: number[] = [], order: number[] = [];
  for (let i = 0; i < perm.length; i++) {
    const cubie = perm[i];
    if (cubie >= lo && cubie <= hi) { pos.push(i); order.push(cubie); }
  }
  return { pos, order };
}
// FRtoBR = slice-edge combination x 24 + slice-edge permutation. The combination is
// ranked from the END of the slot list, so slice == 0 (frtobr < 24) means exactly
// "the slice edges occupy slots 8..11" — the subgroup H condition.
function getFRtoBR(c: Cube): number {
  const { pos, order } = tracked(c, c.ep, 8, 11);
  const rev = pos.map((p) => 11 - p).sort((a, b) => a - b);
  return combRank(rev) * 24 + permRank(order, [8, 9, 10, 11]);
}
function setFRtoBR(c: Cube, v: number): void {
  const comb = (v / 24) | 0, perm = v % 24;
  const rev = combUnrank(comb, 12, 4);
  const pos = rev.map((p) => 11 - p).sort((a, b) => a - b);
  const order = permUnrank(perm, [8, 9, 10, 11]);
  const rest = [0, 1, 2, 3, 4, 5, 6, 7];
  c.ep = new Array<number>(12).fill(-1);
  for (let i = 0; i < 4; i++) c.ep[pos[i]] = order[i];
  let r = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] === -1) c.ep[i] = rest[r++];
  c.eo = new Array<number>(12).fill(0);
}
// Corners URF..DLF: positions among the 8 corner slots x 720 + their order.
function getURFtoDLF(c: Cube): number {
  const { pos, order } = tracked(c, c.cp, 0, 5);
  return combRank(pos) * 720 + permRank(order, [0, 1, 2, 3, 4, 5]);
}
function setURFtoDLF(c: Cube, v: number): void {
  const comb = (v / 720) | 0, perm = v % 720;
  const pos = combUnrank(comb, 8, 6);
  const order = permUnrank(perm, [0, 1, 2, 3, 4, 5]);
  c.cp = new Array<number>(8).fill(-1);
  for (let i = 0; i < 6; i++) c.cp[pos[i]] = order[i];
  const rest = [6, 7];
  let r = 0;
  for (let i = 0; i < 8; i++) if (c.cp[i] === -1) c.cp[i] = rest[r++];
  c.co = new Array<number>(8).fill(0);
}
// Edges UR..DF: valid only inside H (those edges stay in slots 0..7 there).
function getURtoDF(c: Cube): number {
  const { pos, order } = tracked(c, c.ep, 0, 5);
  return combRank(pos) * 720 + permRank(order, [0, 1, 2, 3, 4, 5]);
}
function setURtoDF(c: Cube, v: number): void {
  const comb = (v / 720) | 0, perm = v % 720;
  const pos = combUnrank(comb, 8, 6);
  const order = permUnrank(perm, [0, 1, 2, 3, 4, 5]);
  c.ep = new Array<number>(12).fill(-1);
  for (let i = 0; i < 6; i++) c.ep[pos[i]] = order[i];
  const rest = [6, 7, 8, 9, 10, 11];
  let r = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] === -1) c.ep[i] = rest[r++];
  c.eo = new Array<number>(12).fill(0);
}
function getURtoUL(c: Cube): number {
  const { pos, order } = tracked(c, c.ep, 0, 2);
  return combRank(pos) * 6 + permRank(order, [0, 1, 2]);
}
function setURtoUL(c: Cube, v: number): void {
  const comb = (v / 6) | 0, perm = v % 6;
  const pos = combUnrank(comb, 12, 3);
  const order = permUnrank(perm, [0, 1, 2]);
  c.ep = new Array<number>(12).fill(-1);
  for (let i = 0; i < 3; i++) c.ep[pos[i]] = order[i];
  const rest = [3, 4, 5, 6, 7, 8, 9, 10, 11];
  let r = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] === -1) c.ep[i] = rest[r++];
  c.eo = new Array<number>(12).fill(0);
}
function getUBtoDF(c: Cube): number {
  const { pos, order } = tracked(c, c.ep, 3, 5);
  return combRank(pos) * 6 + permRank(order, [3, 4, 5]);
}
function setUBtoDF(c: Cube, v: number): void {
  const comb = (v / 6) | 0, perm = v % 6;
  const pos = combUnrank(comb, 12, 3);
  const order = permUnrank(perm, [3, 4, 5]);
  c.ep = new Array<number>(12).fill(-1);
  for (let i = 0; i < 3; i++) c.ep[pos[i]] = order[i];
  const rest = [0, 1, 2, 6, 7, 8, 9, 10, 11];
  let r = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] === -1) c.ep[i] = rest[r++];
  c.eo = new Array<number>(12).fill(0);
}
function cornerParity(c: Cube): number {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
}

// ---------------------------------------------------------------- tables
const N_TWIST = 2187, N_FLIP = 2048, N_FRtoBR = 11880, N_SLICE = 495;
const N_URFtoDLF = 20160, N_URtoDF = 20160, N_URtoUL = 1320, N_UBtoDF = 1320;
/** Phase 2 moves: U, U2, U', R2, F2, D, D2, D', L2, B2. */
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const T: Record<string, Int32Array | Uint8Array> = {};

function moveTable(get: (c: Cube) => number, set: (c: Cube, v: number) => void, size: number, moves: Set<number>): Int32Array {
  const table = new Int32Array(size * 18);
  const c = new Cube();
  for (let i = 0; i < size; i++) {
    set(c, i);
    for (let f = 0; f < 6; f++) {
      for (let k = 0; k < 3; k++) { c.turnFace(f); if (moves.has(f * 3 + k)) table[i * 18 + f * 3 + k] = get(c); }
      c.turnFace(f);
    }
  }
  return table;
}
function pruningTable(size: number, moves: number[], next: (i: number, m: number) => number): Uint8Array {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (const m of moves) {
        const j = next(i, m);
        if (table[j] === 255) { table[j] = depth + 1; done++; }
      }
    }
  }
  return table;
}
function initTables(): void {
  if (T.ready) return;
  const all18 = new Set<number>(Array.from({ length: 18 }, (_, i) => i));
  const m2set = new Set<number>(MOVES2);
  T.twist = moveTable(getTwist, setTwist, N_TWIST, all18);
  T.flip = moveTable(getFlip, setFlip, N_FLIP, all18);
  T.frtobr = moveTable(getFRtoBR, setFRtoBR, N_FRtoBR, all18);
  T.urftodlf = moveTable(getURFtoDLF, setURFtoDLF, N_URFtoDLF, all18);
  T.urtodf = moveTable(getURtoDF, setURtoDF, N_URtoDF, m2set);
  T.urtoul = moveTable(getURtoUL, setURtoUL, N_URtoUL, all18);
  T.ubtodf = moveTable(getUBtoDF, setUBtoDF, N_UBtoDF, all18);
  // merge: URtoUL x UBtoDF (both < 336 inside H) -> URtoDF, or -1 on slot collision.
  T.merge = new Int32Array(336 * 336);
  const a = new Cube(), b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      setURtoUL(a, x);
      setUBtoDF(b, y);
      const used = new Set<number>();
      for (let i = 0; i < 12; i++) if (a.ep[i] >= 0 && a.ep[i] <= 2) used.add(i);
      let ok = true;
      for (let i = 0; i < 12; i++) if (b.ep[i] >= 3 && b.ep[i] <= 5 && used.has(i)) ok = false;
      if (!ok) { (T.merge as Int32Array)[x * 336 + y] = -1; continue; }
      const ep = new Array<number>(12).fill(-1);
      for (let i = 0; i < 12; i++) {
        if (a.ep[i] >= 0 && a.ep[i] <= 2) ep[i] = a.ep[i];
        else if (b.ep[i] >= 3 && b.ep[i] <= 5) ep[i] = b.ep[i];
      }
      const rest = [6, 7, 8, 9, 10, 11];
      let r = 0;
      for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = rest[r++];
      b.ep = ep; b.eo = new Array<number>(12).fill(0);
      (T.merge as Int32Array)[x * 336 + y] = getURtoDF(b);
    }
  }
  const all = Array.from({ length: 18 }, (_, m) => m);
  const frtobr = T.frtobr as Int32Array, flip = T.flip as Int32Array, twist = T.twist as Int32Array;
  // Slice-only move table: sliceMove[slice*18+m] = new slice after move m (avoids a
  // multiply + float divide in the hot phase-1 loop).
  T.sliceMove = new Int32Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) for (let m = 0; m < 18; m++) (T.sliceMove as Int32Array)[s * 18 + m] = ((frtobr[(s * 24) * 18 + m] / 24) | 0);
  // Flip-twist pattern database (2048 x 2187 entries, ~4.48 MB in memory): a third
  // phase-1 bound, combined admissibly with the slice bounds. Builds in ~0.5 s.
  T.flipTwist = pruningTable(N_FLIP * N_TWIST, all, (i, m) => {
    const tw = i % N_TWIST, fl = (i / N_TWIST) | 0;
    return flip[fl * 18 + m] * N_TWIST + twist[tw * 18 + m];
  });
  T.sliceFlip = pruningTable(N_FLIP * N_SLICE, all, (i, m) => {
    const slice = i % N_SLICE, fl = (i / N_SLICE) | 0;
    return flip[fl * 18 + m] * N_SLICE + ((frtobr[(slice * 24) * 18 + m] / 24) | 0);
  });
  T.sliceTwist = pruningTable(N_TWIST * N_SLICE, all, (i, m) => {
    const slice = i % N_SLICE, tw = (i / N_SLICE) | 0;
    return twist[tw * 18 + m] * N_SLICE + ((frtobr[(slice * 24) * 18 + m] / 24) | 0);
  });
  // Phase-2 pruning: index (coord*24 + slicePerm)*2 + parity; slicePerm = frtobr % 24.
  const urftodlf = T.urftodlf as Int32Array, urtodf = T.urtodf as Int32Array;
  const parityAfter = (parity: number, m: number): number => (m % 3 === 1) ? parity : 1 - parity;
  T.pURF = pruningTable(N_URFtoDLF * 24 * 2, MOVES2, (i, m) => {
    const parity = i % 2, slice = ((i / 2) | 0) % 24, c = ((i / 48) | 0);
    return (urftodlf[c * 18 + m] * 24 + frtobr[slice * 18 + m]) * 2 + parityAfter(parity, m);
  });
  T.pUR = pruningTable(N_URtoDF * 24 * 2, MOVES2, (i, m) => {
    const parity = i % 2, slice = ((i / 2) | 0) % 24, c = ((i / 48) | 0);
    return (urtodf[c * 18 + m] * 24 + frtobr[slice * 18 + m]) * 2 + parityAfter(parity, m);
  });
  T.ready = new Uint8Array([1]);
}

// ---------------------------------------------------------------- search
// Moves allowed after a move of face `last` (6 = none): no face twice running,
// opposite faces only in the canonical order U D, R L, F B (avoids duplicate paths).
function buildNext(faceOrder: number[]): { next1: number[][]; next2: number[][] } {
  const next1 = Array.from({ length: 7 }, (_, last) => {
    const out: number[] = [];
    for (const face of faceOrder) if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
    return out;
  });
  const next2 = Array.from({ length: 7 }, (_, last) => {
    const ordered = faceOrder.flatMap((f) => MOVES2.filter((m) => ((m / 3) | 0) === f));
    return ordered.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3));
  });
  return { next1, next2 };
}

/**
 * Shortest solution found within `maxLength` moves and `nodes` search nodes.
 * Phase 1 iterates the subgroup depth d1 = 0, 1, 2, ...; for each phase-1 sequence
 * that lands in H, phase 2 searches the moves left. Keeps improving until the node
 * budget is spent. {moves, nodes}; moves is null when none fits maxLength.
 */
function solve(cube: Cube, opts: { maxLength?: number; nodes?: number } = {}): { moves: number[] | null; nodes: number } {
  initTables();
  const maxLength = opts.maxLength ?? 22;
  const nodeBudget = opts.nodes ?? 30000000;
  const flip = T.flip as Int32Array, twist = T.twist as Int32Array;
  const frtobr = T.frtobr as Int32Array, urftodlf = T.urftodlf as Int32Array;
  const urtodf = T.urtodf as Int32Array, urtoul = T.urtoul as Int32Array, ubtodf = T.ubtodf as Int32Array;
  const merge = T.merge as Int32Array;
  const flipTwist = T.flipTwist as Uint8Array | undefined;
  const sliceMove = T.sliceMove as Int32Array;
  const sliceFlip = T.sliceFlip as Uint8Array, sliceTwist = T.sliceTwist as Uint8Array;
  const pUR = T.pUR as Uint8Array, pURF = T.pURF as Uint8Array;
  const { next1: NEXT1, next2: NEXT2 } = buildNext([0, 1, 2, 3, 4, 5]);

  const flip0 = getFlip(cube), twist0 = getTwist(cube);
  const frtobr0 = getFRtoBR(cube);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = getURFtoDLF(cube);
  const urtoul0 = getURtoUL(cube);
  const ubtodf0 = getUBtoDF(cube);

  const path = new Int8Array(64);
  let best: number[] | null = null, bestLen = maxLength + 1;
  let spent = 0, stop = false;

  const dist1 = (fl: number, tw: number, slice: number): number => {
    let d = Math.max(sliceFlip[fl * N_SLICE + slice], sliceTwist[tw * N_SLICE + slice]);
    if (flipTwist !== undefined) d = Math.max(d, flipTwist[fl * N_TWIST + tw]);
    return d;
  };
  const dist2 = (ud: number, uf: number, sp: number, parity: number): number =>
    Math.max(pUR[(ud * 24 + sp) * 2 + parity], pURF[(uf * 24 + sp) * 2 + parity]);

  function phase2(depth: number, togo: number, ud: number, uf: number, sp: number, parity: number, last: number): boolean {
    if (++spent > nodeBudget) { stop = true; return false; }
    if (togo === 0) return dist2(ud, uf, sp, parity) === 0;
    if (dist2(ud, uf, sp, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, urtodf[ud * 18 + m], urftodlf[uf * 18 + m], frtobr[sp * 18 + m], (m % 3 === 1) ? parity : 1 - parity, (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1: number): void {
    let uf = urftodlf0, fb = frtobr0, parity = parity0, ul = urtoul0, ub = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      uf = urftodlf[uf * 18 + m];
      fb = frtobr[fb * 18 + m];
      parity = (m % 3 === 1) ? parity : 1 - parity;
      ul = urtoul[ul * 18 + m];
      ub = ubtodf[ub * 18 + m];
    }
    const ud = merge[ul * 336 + ub];
    if (ud < 0) return;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const slicePerm = fb % 24;
    const d2min = dist2(ud, uf, slicePerm, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, ud, uf, slicePerm, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth: number, togo: number, fl: number, tw: number, slice: number, last: number): void {
    if (++spent > nodeBudget) { stop = true; return; }
    if (togo === 0) {
      if (dist1(fl, tw, slice) === 0 && (depth === 0 || !MOVES2.includes(path[depth - 1]))) startPhase2(depth);
      return;
    }
    if (dist1(fl, tw, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, flip[fl * 18 + m], twist[tw * 18 + m], sliceMove[slice * 18 + m], (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: Math.min(spent, nodeBudget) };
}

// ---------------------------------------------------------------- driver
// Portfolio of four deterministic searches sharing one fixed node budget
// (22M nodes/cube, 5.5M each): the cube itself, its inverse, the cube rotated
// so the F/B axis becomes U/D, and the rotated inverse. Each variant's solution
// is mapped back to the original frame and verified by applying it to the cube;
// the shortest verified solution wins. Later variants only search for strictly
// shorter solutions than the best so far.
const NODES_PER_CUBE = 22000000;
const VARIANTS: string[][] = [[], ['inv'], ['rotx'], ['rotx', 'inv']];
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
/** A variant is a list of ops applied in order to the cube; the solution is mapped
 *  back through the inverse ops in reverse order. Ops: 'inv', 'rotx', 'rotz'. */
function applyVariant(cube: Cube, ops: string[]): { target: Cube; mapBack: (m: number[]) => number[] } {
  let target = cube;
  const backs: ((m: number[]) => number[])[] = [];
  for (const op of ops) {
    if (op === 'inv') { target = invertCube(target); backs.push(invertMoves); }
    else if (op === 'rotx' || op === 'rotz') {
      const P = op === 'rotx' ? ROT_X_P : ROT_Z_P;
      const F = op === 'rotx' ? ROT_X_F : ROT_Z_F;
      target = rotateCube(target, P, F);
      const back = invertFaceMap(F);
      backs.push((m: number[]) => mapMovesByFace(m, back));
    } else throw new Error(`unknown op ${op}`);
  }
  return { target, mapBack: (m: number[]) => backs.reduceRight((acc, f) => f(acc), m) };
}
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const perVariant = Math.floor(NODES_PER_CUBE / VARIANTS.length);
  let best: number[] | null = null;
  for (const ops of VARIANTS) {
    const { target, mapBack } = applyVariant(cube, ops);
    const cap = best === null ? 22 : best.length - 1;
    const { moves } = solve(target, { maxLength: cap, nodes: perVariant });
    if (moves === null) continue;
    const cand = mapBack(moves);
    // Never trust a mapped solution: accept only if it really solves the cube.
    if (!applyMoves(cube, cand).isSolved()) throw new Error(`${id}: variant ${ops.join(',') || 'identity'} produced a non-solving candidate`);
    if (best === null || cand.length < best.length) best = cand;
  }
  let moves = best;
  if (moves === null) {
    // Practically unreachable (a first solution is found in <3M nodes on the
    // practice set); a larger fixed budget keeps the run deterministic.
    moves = solve(cube, { maxLength: 22, nodes: 150000000 }).moves;
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
