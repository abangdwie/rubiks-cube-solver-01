// Rubik's Cube solver: Kociemba two-phase search, written from scratch.
// One run answers a whole set of 10 cubes (see /input/<id>/cube.txt) and
// writes /output/<id>/solution.txt for each. Deterministic by construction:
// every search is cut off by a counted node budget, never by the clock, so
// two runs on the same set write the same bytes. No network, no files
// outside /bot, /input, /output and /tmp, no clock reads.
//
// Idea. Phase 1 drives the cube into the subgroup G1 (all corners and
// edges oriented, middle-slice edges inside the slice) with any of the 18
// face turns. Phase 2 finishes it with only the 10 moves that preserve G1
// (U, D quarter/half turns and R, L, F, B half turns). Both phases are
// IDA* searches guided by pruning tables that are built at start-up by
// breadth-first search from the solved state, so the repository ships no
// lookup data at all: everything the program runs is this one file.
//
// Coordinates. twist (corner orientation, 2187), flip (edge orientation,
// 2048) and slice (which 4 of the 12 edge slots hold a middle-slice edge,
// 495) describe phase 1; corner permutation (40320), UD-edge permutation
// (40320) and middle-slice permutation (24) describe phase 2. The phase-1
// heuristic is max(sliceFlip, sliceTwist) over two combined pruning
// tables; the phase-2 heuristic is max(corner, edge, slice) over three
// single-coordinate tables. All are admissible, so a search that exhausts
// a depth bound proves no shorter solution exists at that bound.
//
// The solver first finds any solution of at most 22 moves, then tries
// shorter and shorter totals (21, 20, ...) while its node budget lasts,
// keeping the best solution found. Scrambles are 16-18 moves, so par is
// 14-16 and a 17-19 move answer already scores well above a plain
// two-phase run.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
const FACES = 'URFDLB';
const URF = 0, UFL = 1, ULB = 2, UBR = 3, DFR = 4, DLF = 5, DBL = 6, DRB = 7;
const UR = 0, UF = 1, UL = 2, UB = 3, DR = 4, DF = 5, DL = 6, DB = 7, FR = 8, FL = 9, BL = 10, BR = 11;
const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// The six quarter turns as cubie permutations + orientation deltas.
const BASIC = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// A cubie cube, kept in module-level arrays during phase-1 search.
const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
const tCp = new Array(8), tCo = new Array(8), tEp = new Array(12), tEo = new Array(12);

// Parse a 54-letter Kociemba facelet string into cubie form, or null.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// ---------------------------------------------------------------- combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM[n] = []; for (let k = 0; k <= 4; k++) BINOM[n][k] = (k < 0 || k > n) ? 0 : (k === 0 || k === n) ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]; }

function encodePerm(a, n) {
  let idx = 0;
  for (let i = 0; i < n - 1; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    idx += smaller * FACT[n - 1 - i];
  }
  return idx;
}
function decodePerm(idx, n, out) {
  const vals = [];
  for (let i = 0; i < n; i++) vals.push(i);
  for (let i = 0; i < n; i++) { const q = FACT[n - 1 - i]; const k = (idx / q) | 0; idx -= k * q; out[i] = vals.splice(k, 1)[0]; }
  return out;
}
function encodeTwist(coA) { let v = 0, p = 1; for (let i = 0; i < 7; i++) { v += coA[i] * p; p *= 3; } return v; }
function decodeTwist(v, out) { let s = 0; for (let i = 0; i < 7; i++) { out[i] = v % 3; s += out[i]; v = (v / 3) | 0; } out[7] = (3 - (s % 3)) % 3; return out; }
function encodeFlip(eoA) { let v = 0, p = 1; for (let i = 0; i < 11; i++) { v += eoA[i] * p; p *= 2; } return v; }
function decodeFlip(v, out) { let s = 0; for (let i = 0; i < 11; i++) { out[i] = v & 1; s += out[i]; v >>= 1; } out[11] = s % 2; return out; }
// Combination rank of the 4 positions holding a middle-slice edge, ranked
// so the solved cube (middle edges in slots 8..11) is 0: count the
// positions from the end of the edge list, smallest first.
function encodeSlice(epA) {
  const pos = [];
  for (let p = 0; p < 12; p++) if (epA[p] >= 8) pos.push(p);
  let idx = 0;
  for (let i = 0; i < 4; i++) idx += BINOM[11 - pos[3 - i]][i + 1];
  return idx;
}
function decodeSlice(idx, out) {
  // out: 12 slots, 1 where a middle edge sits. Recover the end-counted
  // positions q3 >= q2 >= q1 >= q0, then the real positions are 11 - q.
  for (let i = 0; i < 12; i++) out[i] = 0;
  let rem = idx;
  const q = [0, 0, 0, 0];
  for (let k = 4; k >= 1; k--) {
    let v = k - 1;
    while (BINOM[v + 1][k] <= rem) v++;
    q[k - 1] = v; rem -= BINOM[v][k];
  }
  for (let i = 0; i < 4; i++) out[11 - q[3 - i]] = 1;
  return out;
}

// ------------------------------------------------------- full-move cubie tables
// MOVE_CP[m][to] etc: applying move m (0..17) to a cubie cube.
const MOVE_CP = [], MOVE_CO = [], MOVE_EP = [], MOVE_EO = [], INV = [];
{
  for (let m = 0; m < 18; m++) {
    const face = BASIC[(m / 3) | 0];
    const reps = (m % 3) + 1;
    let c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
    for (let r = 0; r < reps; r++) {
      const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
      for (let to = 0; to < 8; to++) { const from = face.cp[to]; ncp[to] = c.cp[from]; nco[to] = (c.co[from] + face.co[to]) % 3; }
      for (let to = 0; to < 12; to++) { const from = face.ep[to]; nep[to] = c.ep[from]; neo[to] = (c.eo[from] + face.eo[to]) % 2; }
      c = { cp: ncp, co: nco, ep: nep, eo: neo };
    }
    MOVE_CP.push(c.cp); MOVE_CO.push(c.co); MOVE_EP.push(c.ep); MOVE_EO.push(c.eo);
    INV.push(((m / 3) | 0) * 3 + (m % 3 === 0 ? 2 : m % 3 === 1 ? 1 : 0));
  }
}
// Apply move m to the module-level cubie arrays, in place.
function applyMove(m) {
  const mcp = MOVE_CP[m], mco = MOVE_CO[m], mep = MOVE_EP[m], meo = MOVE_EO[m];
  for (let to = 0; to < 8; to++) { const from = mcp[to]; tCp[to] = cp[from]; tCo[to] = (co[from] + mco[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = mep[to]; tEp[to] = ep[from]; tEo[to] = (eo[from] + meo[to]) % 2; }
  for (let i = 0; i < 8; i++) { cp[i] = tCp[i]; co[i] = tCo[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = tEp[i]; eo[i] = tEo[i]; }
}

// ---------------------------------------------------------------- move tables
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
let twistMove, flipMove, sliceMove, cpMove2, epMove2, spMove2;
let sliceFlipPrun, sliceTwistPrun, twistFlipPrun, cpPrun, epPrun, spPrun, cornSlicePrun, edgeSlicePrun;

function buildMoveTables() {
  twistMove = new Uint16Array(2187 * 18);
  flipMove = new Uint16Array(2048 * 18);
  sliceMove = new Uint16Array(495 * 18);
  const coA = new Array(8), eoA = new Array(12), epA = new Array(12), isMid = new Array(12);
  for (let t = 0; t < 2187; t++) {
    decodeTwist(t, coA);
    for (let m = 0; m < 18; m++) {
      const mcp = MOVE_CP[m], mco = MOVE_CO[m];
      const nco = new Array(8);
      for (let to = 0; to < 8; to++) nco[to] = (coA[mcp[to]] + mco[to]) % 3;
      twistMove[t * 18 + m] = encodeTwist(nco);
    }
  }
  for (let fl = 0; fl < 2048; fl++) {
    decodeFlip(fl, eoA);
    for (let m = 0; m < 18; m++) {
      const mep = MOVE_EP[m], meo = MOVE_EO[m];
      const neo = new Array(12);
      for (let to = 0; to < 12; to++) neo[to] = (eoA[mep[to]] + meo[to]) % 2;
      flipMove[fl * 18 + m] = encodeFlip(neo);
    }
  }
  for (let s = 0; s < 495; s++) {
    decodeSlice(s, isMid);
    // Place middle edges 8..11 on the marked slots (in order), UD edges elsewhere.
    let mi = 8, ui = 0;
    for (let pos = 0; pos < 12; pos++) epA[pos] = isMid[pos] ? mi++ : ui++;
    for (let m = 0; m < 18; m++) {
      const mep = MOVE_EP[m];
      const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = epA[mep[to]];
      sliceMove[s * 18 + m] = encodeSlice(nep);
    }
  }
  cpMove2 = new Uint16Array(40320 * 10);
  epMove2 = new Uint16Array(40320 * 10);
  spMove2 = new Uint16Array(24 * 10);
  const perm = new Array(8), nperm = new Array(8);
  for (let p = 0; p < 40320; p++) {
    decodePerm(p, 8, perm);
    for (let pi = 0; pi < 10; pi++) {
      const m = P2[pi], mcp = MOVE_CP[m], mep = MOVE_EP[m];
      for (let to = 0; to < 8; to++) nperm[to] = perm[mcp[to]];
      cpMove2[p * 10 + pi] = encodePerm(nperm, 8);
      for (let to = 0; to < 8; to++) nperm[to] = perm[mep[to]];
      epMove2[p * 10 + pi] = encodePerm(nperm, 8);
    }
  }
  const perm4 = new Array(4), nperm4 = new Array(4);
  for (let p = 0; p < 24; p++) {
    decodePerm(p, 4, perm4);
    for (let pi = 0; pi < 10; pi++) {
      const mep = MOVE_EP[P2[pi]];
      for (let to = 0; to < 4; to++) nperm4[to] = perm4[mep[8 + to] - 8];
      spMove2[p * 10 + pi] = encodePerm(nperm4, 4);
    }
  }
}

// Breadth-first distances from 0 over a move table (flat [state * nMoves + m]).
function bfsPrun(size, nMoves, table) {
  const dist = new Uint8Array(size);
  dist.fill(255);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const s = q[head++], d = dist[s] + 1, base = s * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = table[base + m];
      if (dist[ns] === 255) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
}

function buildPrunTables() {
  // Combined phase-1 tables: index flip * 495 + slice / twist * 495 + slice.
  sliceFlipPrun = new Uint8Array(2048 * 495);
  sliceFlipPrun.fill(255);
  sliceTwistPrun = new Uint8Array(2187 * 495);
  sliceTwistPrun.fill(255);
  {
    const q = new Int32Array(2048 * 495);
    let head = 0, tail = 0;
    sliceFlipPrun[0] = 0; q[tail++] = 0;
    while (head < tail) {
      const s = q[head++], d = sliceFlipPrun[s] + 1;
      const fl = (s / 495) | 0, sl = s % 495;
      const fb = fl * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        const ns = flipMove[fb + m] * 495 + sliceMove[sb + m];
        if (sliceFlipPrun[ns] === 255) { sliceFlipPrun[ns] = d; q[tail++] = ns; }
      }
    }
  }
  {
    const q = new Int32Array(2187 * 495);
    let head = 0, tail = 0;
    sliceTwistPrun[0] = 0; q[tail++] = 0;
    while (head < tail) {
      const s = q[head++], d = sliceTwistPrun[s] + 1;
      const tw = (s / 495) | 0, sl = s % 495;
      const tb = tw * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        const ns = twistMove[tb + m] * 495 + sliceMove[sb + m];
        if (sliceTwistPrun[ns] === 255) { sliceTwistPrun[ns] = d; q[tail++] = ns; }
      }
    }
  }
  {
    // Third combined phase-1 table: twist x flip. Together the three
    // combined tables bound the phase-1 distance much tighter than any
    // one of them: a random cube's heuristic rises from ~7 to ~9-10.
    twistFlipPrun = new Uint8Array(2187 * 2048);
    twistFlipPrun.fill(255);
    const q = new Int32Array(2187 * 2048);
    let head = 0, tail = 0;
    twistFlipPrun[0] = 0; q[tail++] = 0;
    while (head < tail) {
      const s = q[head++], d = twistFlipPrun[s] + 1;
      const tw = (s / 2048) | 0, fl = s % 2048;
      const tb = tw * 18, fb = fl * 18;
      for (let m = 0; m < 18; m++) {
        const ns = twistMove[tb + m] * 2048 + flipMove[fb + m];
        if (twistFlipPrun[ns] === 255) { twistFlipPrun[ns] = d; q[tail++] = ns; }
      }
    }
  }
  cpPrun = bfsPrun(40320, 10, cpMove2);
  epPrun = bfsPrun(40320, 10, epMove2);
  spPrun = bfsPrun(24, 10, spMove2);
  // Combined phase-2 tables: corner perm x slice perm and UD-edge perm x
  // slice perm. Each dominates its single-coordinate tables, so the
  // phase-2 heuristic gets much tighter for the same move count.
  cornSlicePrun = new Uint8Array(40320 * 24);
  cornSlicePrun.fill(255);
  edgeSlicePrun = new Uint8Array(40320 * 24);
  edgeSlicePrun.fill(255);
  for (const [tab, moveTab] of [[cornSlicePrun, cpMove2], [edgeSlicePrun, epMove2]]) {
    const q = new Int32Array(40320 * 24);
    let head = 0, tail = 0;
    tab[0] = 0; q[tail++] = 0;
    while (head < tail) {
      const s = q[head++], d = tab[s] + 1;
      const perm = (s / 24) | 0, sp = s % 24;
      const pb = perm * 10, sb = sp * 10;
      for (let pi = 0; pi < 10; pi++) {
        const ns = moveTab[pb + pi] * 24 + spMove2[sb + pi];
        if (tab[ns] === 255) { tab[ns] = d; q[tail++] = ns; }
      }
    }
  }
}

// ------------------------------------------------------------------- search
let nodes = 0, nodeLimit = 0, aborted = false;
const path1 = new Array(24), path2 = new Array(24);
let foundLen2 = 0;

function h1(tw, fl, sl) {
  const a = sliceFlipPrun[fl * 495 + sl], b = sliceTwistPrun[tw * 495 + sl], c = twistFlipPrun[tw * 2048 + fl];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
// Faces opposite each other (U-D, R-L, F-B) commute, so a solution never
// holds X Y X with Y opposite X: it equals Y followed by one X move.
const OPP = [3, 4, 5, 0, 1, 2];
function h2(cpi, epi, spi) {
  const a = cornSlicePrun[cpi * 24 + spi], b = edgeSlicePrun[epi * 24 + spi];
  return a > b ? a : b;
}

function dfs2(cpi, epi, spi, depth, maxDepth, prevFace) {
  if (++nodes > nodeLimit) { aborted = true; return false; }
  const h = h2(cpi, epi, spi);
  if (h === 0) { foundLen2 = depth; return true; }
  if (depth + h > maxDepth) return false;
  // Candidate phase-2 moves, best heuristic first.
  const cand = [];
  for (let pi = 0; pi < 10; pi++) {
    const m = P2[pi], face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (depth >= 2 && face === ((path2[depth - 2] / 3) | 0) && OPP[face] === prevFace) continue;
    const nc = cpMove2[cpi * 10 + pi], ne = epMove2[epi * 10 + pi], ns = spMove2[spi * 10 + pi];
    const nh = h2(nc, ne, ns);
    if (depth + 1 + nh > maxDepth) continue;
    cand.push([nh, m, nc, ne, ns]);
  }
  cand.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  for (const c of cand) {
    path2[depth] = c[1];
    if (dfs2(c[2], c[3], c[4], depth + 1, maxDepth, (c[1] / 3) | 0)) return true;
    if (aborted) return false;
  }
  return false;
}

function dfs1(tw, fl, sl, depth, maxDepth, prevFace, totalLimit) {
  if (++nodes > nodeLimit) { aborted = true; return false; }
  const h = h1(tw, fl, sl);
  if (h === 0) {
    // Phase 2 is attempted only at the phase-1 frontier (depth == maxDepth):
    // a G1 state reached earlier was already tried as the frontier of a
    // shallower phase-1 iteration with the same phase-2 limit, so calling
    // it again here would only burn nodes on a duplicate search.
    if (depth === maxDepth) {
      path1Len = depth;
      const cpi = encodePerm(cp, 8);
      const ud = ep.slice(0, 8), mid = ep.slice(8).map((v) => v - 8);
      const epi = encodePerm(ud, 8), spi = encodePerm(mid, 4);
      if (dfs2(cpi, epi, spi, 0, totalLimit - depth, -1)) return true;
    }
    if (depth >= maxDepth) return false;
  } else if (depth + h > maxDepth) return false;
  const cand = [];
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (depth >= 2 && face === ((path1[depth - 2] / 3) | 0) && OPP[face] === prevFace) continue;
    const ntw = twistMove[tw * 18 + m], nfl = flipMove[fl * 18 + m], nsl = sliceMove[sl * 18 + m];
    const nh = h1(ntw, nfl, nsl);
    if (depth + 1 + nh > maxDepth) continue;
    cand.push([nh, m, ntw, nfl, nsl]);
  }
  cand.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  for (const c of cand) {
    applyMove(c[1]);
    path1[depth] = c[1];
    if (dfs1(c[2], c[3], c[4], depth + 1, maxDepth, (c[1] / 3) | 0, totalLimit)) return true;
    applyMove(INV[c[1]]);
    if (aborted) return false;
  }
  return false;
}

// Try to solve the cube currently in cp/co/ep/eo with total length <=
// totalLimit and phase-1 depth <= maxD1. Returns the move list or null.
// Exhaustion (no abort) means no such solution exists.
function trySolve(totalLimit, maxD1) {
  const tw0 = encodeTwist(co), fl0 = encodeFlip(eo), sl0 = encodeSlice(ep);
  const h0 = h1(tw0, fl0, sl0);
  for (let d1 = h0; d1 <= maxD1; d1++) {
    // Save the cubie state: dfs1 mutates and restores it, but keep a copy
    // so a successful phase-2 call leaves us in the solved-orientation state.
    const saveCp = cp.slice(), saveCo = co.slice(), saveEp = ep.slice(), saveEo = eo.slice();
    if (dfs1(tw0, fl0, sl0, 0, d1, -1, totalLimit)) {
      const moves = [];
      for (let i = 0; i < path1Len; i++) moves.push(path1[i]);
      for (let i = 0; i < foundLen2; i++) moves.push(path2[i]);
      for (let i = 0; i < 8; i++) { cp[i] = saveCp[i]; co[i] = saveCo[i]; }
      for (let i = 0; i < 12; i++) { ep[i] = saveEp[i]; eo[i] = saveEo[i]; }
      return moves;
    }
    for (let i = 0; i < 8; i++) { cp[i] = saveCp[i]; co[i] = saveCo[i]; }
    for (let i = 0; i < 12; i++) { ep[i] = saveEp[i]; eo[i] = saveEo[i]; }
    if (aborted) return null;
  }
  return null;
}
let path1Len = 0;

// ------------------------------------------------------------ cube rotations
// A whole-cube rotation relabels the faces the solver sees, so the same
// two-phase search runs with a different pair of faces as its special
// axis (U/D, R/L or F/B). The best of the three axes is often 1-2 moves
// shorter than any one of them: each axis's two-phase optimum is a
// different detour, and the shortest detour wins.
//
// A rotation is a 3D turn of the cube: it permutes the 54 facelet slots
// (position + normal) and relabels each sticker's colour by where its
// face's normal goes. slotCoord gives each slot's (x, y, z) under the
// kit's net layout (U up, F at the bottom of U's picture and the top of
// D's, R/F/L/B seen from outside with U up).
const NORM3 = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function slotCoord(fi, r, c) {
  if (fi === 0) return [c - 1, 1, r - 1];
  if (fi === 3) return [c - 1, -1, 1 - r];
  if (fi === 2) return [c - 1, 1 - r, 1];
  if (fi === 5) return [1 - c, 1 - r, -1];
  if (fi === 1) return [1, 1 - r, 1 - c];
  return [-1, 1 - r, c - 1];
}
function makeRot(rotFn, faceMapArr) {
  const key = new Map();
  for (let fi = 0; fi < 6; fi++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    const p = slotCoord(fi, r, c), n = NORM3[fi];
    key.set(p.join(',') + '|' + n.join(','), fi * 9 + r * 3 + c);
  }
  const perm = new Array(54);
  for (let fi = 0; fi < 6; fi++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    const p = slotCoord(fi, r, c), n = NORM3[fi];
    const p2 = rotFn(p), n2 = rotFn(n);
    perm[fi * 9 + r * 3 + c] = key.get(p2.join(',') + '|' + n2.join(','));
  }
  const invFace = new Array(6);
  for (let i = 0; i < 6; i++) invFace[FACES.indexOf(faceMapArr[i])] = FACES[i];
  return { perm, faceMap: faceMapArr, invFace };
}
// rotF: quarter turn about the F axis, U->R, R->D, D->L, L->U (solver's
// U/D become the cube's R/L). rotR: quarter turn about the R axis,
// U->F, F->D, D->B, B->U (solver's U/D become the cube's F/B).
const ROT_F = makeRot(([x, y, z]) => [y, -x, z], ['R', 'D', 'F', 'L', 'U', 'B']);
const ROT_R = makeRot(([x, y, z]) => [x, -z, y], ['F', 'R', 'D', 'B', 'L', 'U']);
function transformStr(S, rot) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[rot.perm[i]] = rot.faceMap[FACES.indexOf(S[i])];
  return out.join('');
}
function translateMoves(moves, rot) {
  return moves.map((m) => FACES.indexOf(rot.invFace[(m / 3) | 0]) * 3 + (m % 3));
}

function loadCube(S) {
  const c = fromFacelets(S);
  if (!c) return false;
  for (let k = 0; k < 8; k++) { cp[k] = c.cp[k]; co[k] = c.co[k]; }
  for (let k = 0; k < 12; k++) { ep[k] = c.ep[k]; eo[k] = c.eo[k]; }
  return true;
}
// One bounded attempt: a solution of at most `total` moves for the cube
// currently loaded, or null. `cap` is a node budget; an aborted attempt
// (budget spent) and an exhausted one (proved none exists) both return
// null, told apart by the `aborted` flag.
function attemptSolve(total, cap) {
  nodes = 0; aborted = false; nodeLimit = cap;
  return trySolve(total, 12);
}

function main() {
  buildMoveTables();
  buildPrunTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const cubes = [];
  for (const id of ids) {
    const S = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    if (!fromFacelets(S)) { mkdirSync(join(O, id), { recursive: true }); writeFileSync(join(O, id, 'solution.txt'), '\n'); continue; }
    cubes.push({ id, S, TF: transformStr(S, ROT_F), TR: transformStr(S, ROT_R) });
  }
  const sols = new Array(cubes.length).fill(null);
  // Pass 1: every cube gets a solution first, on the U/D axis.
  for (let i = 0; i < cubes.length; i++) {
    loadCube(cubes[i].S);
    let best = attemptSolve(22, 250000);
    if (!best) { loadCube(cubes[i].S); best = attemptSolve(24, 750000); }
    sols[i] = best;
  }
  // Pass 2: spend the remaining node budget improving, longest first,
  // on all three axes. Node counts only: no clock is read anywhere, so
  // two runs on the same set write the same bytes. Two tiers: a cheap
  // sweep (350k nodes an attempt) finds most improvements, then a dear
  // sweep (1.5M) retries the totals the cheap one could not finish.
  // A total proved impossible on an axis is remembered and never retried.
  const exhausted = new Set();
  let spent = 0;
  const improve = (perAttempt, budget, perCubeCap) => {
    // Longest solutions first, recomputed from the current bests, so a
    // tier never spends its budget on cubes that are already short while
    // long ones are still waiting.
    const order = cubes.map((_, i) => i).sort((a, b) => (sols[b] ? sols[b].length : 99) - (sols[a] ? sols[a].length : 99));
    for (const i of order) {
      if (!sols[i] || spent >= budget) break;
      let cubeSpent = 0;
      const axes = [[cubes[i].S, null, 0], [cubes[i].TF, ROT_F, 1], [cubes[i].TR, ROT_R, 2]];
      for (const [str, rot, ax] of axes) {
        if (spent >= budget || cubeSpent >= perCubeCap) break;
        for (let total = sols[i].length - 1; total >= 16; total--) {
          if (spent >= budget || cubeSpent >= perCubeCap) break;
          const key = i + ':' + ax + ':' + total;
          if (exhausted.has(key)) continue;
          loadCube(str);
          const attempt = attemptSolve(total, perAttempt);
          spent += nodes; cubeSpent += nodes;
          if (!attempt) { if (!aborted) exhausted.add(key); break; }
          sols[i] = rot ? translateMoves(attempt, rot) : attempt;
        }
      }
    }
  };
  improve(350000, 7000000, 900000);
  improve(1500000, 14000000, 1200000);
  for (let i = 0; i < cubes.length; i++) {
    const { id } = cubes[i];
    mkdirSync(join(O, id), { recursive: true });
    const moves = sols[i];
    writeFileSync(join(O, id, 'solution.txt'), moves ? moves.map(moveName).join(' ') + '\n' : '\n');
  }
}

main();
