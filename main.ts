// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, written from scratch.
// One program answers 10 scrambled cubes (Kociemba facelet strings) with short move
// strings in the half-turn metric. Phase 1 drives the cube into the subgroup
// <U, D, R2, F2, L2, B2>; phase 2 finishes inside it. The search is run from all six
// orientations of the cube and keeps the shortest solution found, under a fixed node
// budget per cube (no clock, so two runs write identical bytes). Node 22, stdlib only.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';

// Corner and edge slots, Kociemba's numbering.
// Corners: URF UFL ULB UBR DFR DLF DBL DRB. Edges: UR UF UL UB DR DF DL DB FR FL BL BR.
const [URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB] = [0, 1, 2, 3, 4, 5, 6, 7];
const [UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];

// The six quarter turns as cubie permutations plus orientation deltas.
// cp[i] is the corner that moves into slot i; co[i] the twist added there (mod 3).
// ep[i] is the edge that moves into slot i; eo[i] the flip added there (mod 2).
const TURN = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Facelet positions (index into the 54-letter string) of each corner and edge.
// Faces are laid out U, R, F, D, L, B, nine facelets each, row by row as seen from
// outside with U up; F at the bottom of U's picture and at the top of D's.
const fl = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_AT = [
  [fl('U', 9), fl('R', 1), fl('F', 3)], [fl('U', 7), fl('F', 1), fl('L', 3)],
  [fl('U', 1), fl('L', 1), fl('B', 3)], [fl('U', 3), fl('B', 1), fl('R', 3)],
  [fl('D', 3), fl('F', 9), fl('R', 7)], [fl('D', 1), fl('L', 9), fl('F', 7)],
  [fl('D', 7), fl('B', 9), fl('L', 7)], [fl('D', 9), fl('R', 9), fl('B', 7)],
];
const EDGE_AT = [
  [fl('U', 6), fl('R', 2)], [fl('U', 8), fl('F', 2)], [fl('U', 4), fl('L', 2)], [fl('U', 2), fl('B', 2)],
  [fl('D', 6), fl('R', 8)], [fl('D', 2), fl('F', 8)], [fl('D', 4), fl('L', 8)], [fl('D', 8), fl('B', 8)],
  [fl('F', 6), fl('R', 4)], [fl('F', 4), fl('L', 6)], [fl('B', 6), fl('L', 4)], [fl('B', 4), fl('R', 6)],
];
const CORNER_NAME = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_NAME = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

/** A cube in cubie form. */
class Cube {
  constructor(o) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  clone() { return new Cube(this); }
  cornerTimes(m) {
    const cp = new Array(8), co = new Array(8);
    for (let to = 0; to < 8; to++) {
      const from = m.cp[to];
      cp[to] = this.cp[from];
      co[to] = (this.co[from] + m.co[to]) % 3;
    }
    this.cp = cp; this.co = co;
    return this;
  }
  edgeTimes(m) {
    const ep = new Array(12), eo = new Array(12);
    for (let to = 0; to < 12; to++) {
      const from = m.ep[to];
      ep[to] = this.ep[from];
      eo[to] = (this.eo[from] + m.eo[to]) % 2;
    }
    this.ep = ep; this.eo = eo;
    return this;
  }
  /** Applies move number m (face*3 + power: 0 quarter, 1 half, 2 counter-quarter). */
  turn(m) {
    const face = TURN[(m / 3) | 0];
    for (let k = 0; k <= m % 3; k++) this.cornerTimes(face).edgeTimes(face);
    return this;
  }
  apply(moves) { for (const m of moves) this.turn(m); return this; }
  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_AT[i][(n + this.co[i]) % 3]] = CORNER_NAME[this.cp[i]][n];
    for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_AT[i][(n + this.eo[i]) % 2]] = EDGE_NAME[this.ep[i]][n];
    return out.join('');
  }
  /** The cube a facelet string names, or null when it names none a cube can be in. */
  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_AT[i][ori]] !== 'U' && s[CORNER_AT[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_AT[i][(ori + 1) % 3]];
      const col2 = s[CORNER_AT[i][(ori + 2) % 3]];
      const j = CORNER_NAME.findIndex((cc) => cc[0] === s[CORNER_AT[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j);
      c.cp[i] = j;
      c.co[i] = ori;
    }
    const seenE = new Set();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_AT[i][0]];
      const b = s[EDGE_AT[i][1]];
      let j = EDGE_NAME.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) {
        j = EDGE_NAME.findIndex((ec) => ec[0] === b && ec[1] === a);
        o = 1;
      }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j);
      c.ep[i] = j;
      c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];


// ---------------------------------------------------------------- coordinates
// A coordinate packs one aspect of the cube into a single number, so the search
// can move by table lookup instead of turning cubies. Twist (corner orientation)
// runs 0..2186, flip (edge orientation) 0..2047; the others are permutation
// indexes of a chosen set of cubies among their slots: the index is the
// combination rank (which slots they sit in) times the factorial, plus the
// Lehmer code (their order).

const binom = (n, k) => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
};
const fact = (n) => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
const rotL = (a, l, r) => { const t = a[l]; for (let i = l; i < r; i++) a[i] = a[i + 1]; a[r] = t; };
const rotR = (a, l, r) => { const t = a[r]; for (let i = r; i > l; i--) a[i] = a[i - 1]; a[l] = t; };

/** Index of the cubies start..end of the corners (or edges) among their slots. */
function permIndex(isCorner, start, end, fromEnd = false) {
  const n = end - start;                 // cubies in the set, minus one
  const perms = fact(n + 1);             // orders of the set
  const slots = isCorner ? 7 : 11;       // last slot index
  const key = isCorner ? 'cp' : 'ep';
  const our = new Array(n + 1).fill(0);
  return {
    set(cube, index) {
      for (let i = 0; i <= n; i++) our[i] = i + start;
      let b = index % perms;
      let a = (index / perms) | 0;
      const perm = cube[key];
      for (let i = 0; i <= slots; i++) perm[i] = -1;
      for (let j = 1; j <= n; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) { rotR(our, 0, j); k--; }
      }
      let x = n;
      if (fromEnd) {
        for (let j = 0; j <= slots; j++) {
          const c = binom(slots - j, x + 1);
          if (a - c >= 0) { perm[j] = our[n - x]; a -= c; x--; }
        }
      } else {
        for (let j = slots; j >= 0; j--) {
          const c = binom(j, x + 1);
          if (a - c >= 0) { perm[j] = our[x]; a -= c; x--; }
        }
      }
      return cube;
    },
    get(cube) {
      const perm = cube[key];
      for (let i = 0; i <= n; i++) our[i] = -1;
      let a = 0, b = 0, x = 0;
      if (fromEnd) {
        for (let j = slots; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) {
            a += binom(slots - j, x + 1);
            our[n - x] = perm[j];
            x++;
          }
        }
      } else {
        for (let j = 0; j <= slots; j++) {
          if (start <= perm[j] && perm[j] <= end) {
            a += binom(j, x + 1);
            our[x] = perm[j];
            x++;
          }
        }
      }
      for (let j = n; j >= 0; j--) {
        let k = 0;
        while (our[j] !== start + j) { rotL(our, 0, j); k++; }
        b = (j + 1) * b + k;
      }
      return a * perms + b;
    },
  };
}

const COORD = {
  twist: {
    set(cube, v) {
      let parity = 0;
      for (let i = 6; i >= 0; i--) { const o = v % 3; v = (v / 3) | 0; cube.co[i] = o; parity += o; }
      cube.co[7] = (3 - (parity % 3)) % 3;
      return cube;
    },
    get(cube) { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i]; return v; },
  },
  flip: {
    set(cube, v) {
      let parity = 0;
      for (let i = 10; i >= 0; i--) { const o = v % 2; v = (v / 2) | 0; cube.eo[i] = o; parity += o; }
      cube.eo[11] = (2 - (parity % 2)) % 2;
      return cube;
    },
    get(cube) { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i]; return v; },
  },
  URFtoDLF: permIndex(true, 0, 5),
  URtoUL: permIndex(false, 0, 2),
  UBtoDF: permIndex(false, 3, 5),
  URtoDF: permIndex(false, 0, 5),
  FRtoBR: permIndex(false, 8, 11, true),
};

const cornerParity = (cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

// ---------------------------------------------------------------- tables
// Sizes of the coordinates.
const N_TWIST = 2187, N_FLIP = 2048, N_FRtoBR = 11880, N_SLICE = 495, N_MID = 24;
const N_URFtoDLF = 20160, N_URtoDF = 20160, N_URtoUL = 1320, N_UBtoDF = 1320, N_PARITY = 2;

/** Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2. */
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];

/** Moves allowed after a move of face f: no face twice running, opposite faces
 *  only in the order U D, R L, F B (so no U D U either). last 6 means "none yet". */
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let face = 0; face < 6; face++)
    if (last === 6 || (face !== last && face !== last - 3))
      for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return Int8Array.from(out);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) =>
  Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));

const T = {};

/** A move table: for each coordinate value and each of the 18 moves, the value after it. */
function moveTable(isCorner, coord, size) {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  const apply = isCorner ? 'cornerTimes' : 'edgeTimes';
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        cube[apply](TURN[j]);
        table[i * 18 + j * 3 + k] = COORD[coord].get(cube);
      }
      cube[apply](TURN[j]);
    }
  }
  return table;
}

/** A pruning table: for each coordinate value, the fewest moves to the solved
 *  value, found by breadth-first search from 0 over the given moves. */
function pruningTable(size, moves, next) {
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

function initTables() {
  if (T.ready) return;
  T.twist = moveTable(true, 'twist', N_TWIST);
  T.flip = moveTable(false, 'flip', N_FLIP);
  T.FRtoBR = moveTable(false, 'FRtoBR', N_FRtoBR);
  T.URFtoDLF = moveTable(true, 'URFtoDLF', N_URFtoDLF);
  T.URtoDF = moveTable(false, 'URtoDF', N_URtoDF);
  T.URtoUL = moveTable(false, 'URtoUL', N_URtoUL);
  T.UBtoDF = moveTable(false, 'UBtoDF', N_UBtoDF);
  // Merge: the two 3-edge coordinates (UR,UF,UL) and (UB,DR,DF) combine into the
  // 6-edge coordinate (UR..DF). Inside the subgroup the three edges sit in the
  // eight U/D slots, so each side runs 0..335 (C(8,3) x 3!); outside it the
  // table is unused. -1 where the two sides claim the same slot.
  T.merge = new Int32Array(336 * 336);
  const a = new Cube(), b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let v = 0;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) { v = -1; break; }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = v === -1 ? -1 : COORD.URtoDF.get(b);
    }
  }
  const all = Array.from({ length: 18 }, (_, m) => m);
  // Phase 1 distances: (slice, twist) and (slice, flip). The slice part of an
  // FRtoBR value is its quotient by 24 (the middle-slice permutation).
  T.sliceTwist = pruningTable(N_SLICE * N_TWIST, all, (i, m) => {
    const slice = i % N_SLICE;
    const twist = (i / N_SLICE) | 0;
    return T.twist[twist * 18 + m] * N_SLICE + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = pruningTable(N_SLICE * N_FLIP, all, (i, m) => {
    const slice = i % N_SLICE;
    const flip = (i / N_SLICE) | 0;
    return T.flip[flip * 18 + m] * N_SLICE + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  // Phase 2 distances: (slice, corner permutation, parity) and (slice, edge
  // permutation, parity). The FRtoBR value doubles as the slice coordinate here
  // (its middle-slice part is the slice, 0..23).
  T.sliceURFtoDLFParity = pruningTable(N_MID * N_URFtoDLF * N_PARITY, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_MID;
    const c = ((i / 2 / N_MID) | 0);
    return (T.URFtoDLF[c * 18 + m] * N_MID + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = pruningTable(N_MID * N_URtoDF * N_PARITY, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_MID;
    const c = ((i / 2 / N_MID) | 0);
    return (T.URtoDF[c * 18 + m] * N_MID + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.ready = true;
}


// ---------------------------------------------------------------- the search
// Iterative-deepening two-phase search. Phase 1 walks the cube into the
// subgroup by increasing depth; every time it lands in the subgroup, phase 2
// searches inside it for the shortest finish. The best total found wins, and
// the search keeps going for shorter ones until its node budget is spent, so
// the answer depends only on the budget, never on the clock.

function solve(cube, { maxLength = 22, nodes = Infinity } = {}) {
  initTables();
  const flip0 = COORD.flip.get(cube);
  const twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = COORD.URFtoDLF.get(cube);
  const urtoul0 = COORD.URtoUL.get(cube);
  const ubtodf0 = COORD.UBtoDF.get(cube);

  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLength + 1;
  let spent = 0;
  let stop = false;

  // Fewest phase-1 moves left, from the (slice, flip) and (slice, twist) tables.
  const dist1 = (flip, twist, slice) =>
    Math.max(T.sliceFlip[N_SLICE * flip + slice], T.sliceTwist[N_SLICE * twist + slice]);
  // Fewest phase-2 moves left, from the (slice, corner) and (slice, edge) tables.
  const dist2 = (urtodf, urftodlf, frtobr, parity) =>
    Math.max(
      T.sliceURtoDFParity[(N_MID * urtodf + frtobr) * 2 + parity],
      T.sliceURFtoDLFParity[(N_MID * urftodlf + frtobr) * 2 + parity],
    );

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (++spent > nodes) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, frtobr, parity) === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1,
        T.URtoDF[urtodf * 18 + m], T.URFtoDLF[urftodlf * 18 + m],
        T.FRtoBR[frtobr * 18 + m], PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    // Replay the phase-1 path through the coordinates to reach the subgroup.
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.URFtoDLF[urftodlf * 18 + m];
      frtobr = T.FRtoBR[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urtoul = T.URtoUL[urtoul * 18 + m];
      ubtodf = T.UBtoDF[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    if (urtodf < 0) return;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodes) { stop = true; return; }
    if (togo === 0) {
      // In the subgroup, and not a split a phase-2 move could have made shorter.
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1,
        T.flip[flip * 18 + m], T.twist[twist * 18 + m],
        (T.FRtoBR[slice * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: Math.min(spent, nodes) };
}


// ---------------------------------------------------------------- six views
// The search runs from six orientations of the cube (each face brought to U),
// because the two-phase split depends on the orientation and different views
// find different lengths. A view is a whole-cube rotation: the facelets are
// permuted by a 3D rotation, then the colours are relabelled so the centres
// read standard again (the cubie model keeps centres fixed). A solution found
// in a view maps back by the inverse relabelling. The rotations are the six
// that bring each face to U, written as (x, y, z) maps with U=+y, F=+z, R=+x.

function posNorm(face, row, col) {
  switch (face) {
    case 0: return { p: [col - 1, 1, row - 1], n: [0, 1, 0] };   // U
    case 1: return { p: [1, 1 - row, 1 - col], n: [1, 0, 0] };   // R
    case 2: return { p: [col - 1, 1 - row, 1], n: [0, 0, 1] };   // F
    case 3: return { p: [col - 1, -1, 1 - row], n: [0, -1, 0] }; // D
    case 4: return { p: [-1, 1 - row, col - 1], n: [-1, 0, 0] }; // L
    case 5: return { p: [1 - col, 1 - row, -1], n: [0, 0, -1] }; // B
  }
}
function faceFromNorm(n) {
  if (n[1] === 1) return 0; if (n[0] === 1) return 1; if (n[2] === 1) return 2;
  if (n[1] === -1) return 3; if (n[0] === -1) return 4; return 5;
}
function rcFromPos(face, p) {
  switch (face) {
    case 0: return [p[2] + 1, p[0] + 1];
    case 1: return [1 - p[1], 1 - p[2]];
    case 2: return [1 - p[1], p[0] + 1];
    case 3: return [1 - p[2], p[0] + 1];
    case 4: return [1 - p[1], p[2] + 1];
    case 5: return [1 - p[1], 1 - p[0]];
  }
}
const ROT = [
  ([x, y, z]) => [x, y, z],    // U stays U
  ([x, y, z]) => [-x, -y, z],  // D to U
  ([x, y, z]) => [x, z, -y],   // F to U
  ([x, y, z]) => [x, -z, y],   // B to U
  ([x, y, z]) => [-y, x, z],   // R to U
  ([x, y, z]) => [y, -x, z],   // L to U
];
function buildView(r) {
  const R = ROT[r];
  const perm = new Array(54);
  const faceMap = new Array(6);
  for (let i = 0; i < 54; i++) {
    const face = (i / 9) | 0, idx = i % 9, row = (idx / 3) | 0, col = idx % 3;
    const { p, n } = posNorm(face, row, col);
    const np = R(p), nn = R(n);
    const nf = faceFromNorm(nn);
    const [nr, nc] = rcFromPos(nf, np);
    perm[i] = nf * 9 + nr * 3 + nc;
    faceMap[face] = nf;
  }
  return { perm, faceMap };
}
const VIEWS = ROT.map((_, r) => buildView(r));

/** The cube as seen from view r: facelets rotated, then colours relabelled. */
function viewFacelets(facelets, r) {
  const { perm, faceMap } = VIEWS[r];
  const rot = new Array(54);
  for (let i = 0; i < 54; i++) rot[perm[i]] = facelets[i];
  return rot.map((ch) => FACES[faceMap[FACES.indexOf(ch)]]).join('');
}
/** A move found in view r, back in the original frame. */
function unviewMove(m, r) {
  const { faceMap } = VIEWS[r];
  const f = (m / 3) | 0, p = m % 3;
  return faceMap.indexOf(f) * 3 + p;
}

// ---------------------------------------------------------------- driver
// Fixed work per cube: six views, five million search nodes each. No clock,
// no randomness, so two runs write the same bytes. A cube the search somehow
// misses gets one retry at four times the budget on the first view.
const NODES_PER_VIEW = 5000000;

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
const ids = readdirSync(IN, { withFileTypes: true }).filter((d) => d.isDirectory()).map((d) => d.name).sort();
for (const id of ids) {
  const facelets = readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim();
  const cube = Cube.fromFacelets(facelets);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  let best = null;
  for (let v = 0; v < 6; v++) {
    const vc = Cube.fromFacelets(viewFacelets(facelets, v));
    const { moves } = solve(vc, { maxLength: 22, nodes: NODES_PER_VIEW });
    if (moves && (best === null || moves.length < best.length)) best = moves.map((m) => unviewMove(m, v));
  }
  if (best === null) {
    const { moves } = solve(cube, { maxLength: 22, nodes: NODES_PER_VIEW * 4 });
    if (moves) best = moves;
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), (best ?? []).map(moveName).join(' ') + '\n');
}
