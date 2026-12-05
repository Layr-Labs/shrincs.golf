/-!
# EXT-2: pure-`Nat` `Vec12` clamped coverage evaluator (`m_cut = 10`, `9L5` butterfly `T=32, O0=16, Omid=128`)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.ConvOcc

def SCALE : Nat := 2 ^ 160
def divCeil (a b : Nat) : Nat := (a + b - 1) / b

structure BinomRaw11 where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  n8 : Nat
  n9 : Nat
  n10 : Nat
  denom : Nat

def binomRawInit : BinomRaw11 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

/-- One step of `Bin(·, 1/32)` (`T = 32`, active within owner). -/
def binomRawStep32 (r : BinomRaw11) : BinomRaw11 :=
  ⟨31 * r.n0, 31 * r.n1 + r.n0, 31 * r.n2 + r.n1, 31 * r.n3 + r.n2, 31 * r.n4 + r.n3, 31 * r.n5 + r.n4,
   31 * r.n6 + r.n5, 31 * r.n7 + r.n6, 31 * r.n8 + r.n7, 31 * r.n9 + r.n8, 31 * r.n10 + r.n9, 32 * r.denom⟩

def binomRawIter32 : Nat → BinomRaw11
  | 0 => binomRawInit
  | d + 1 => binomRawStep32 (binomRawIter32 d)

/-- One step of `Bin(·, 1/128)` (`O_mid = 128`, outsiders in layers 1..8). -/
def binomRawStep128 (r : BinomRaw11) : BinomRaw11 :=
  ⟨127 * r.n0, 127 * r.n1 + r.n0, 127 * r.n2 + r.n1, 127 * r.n3 + r.n2, 127 * r.n4 + r.n3, 127 * r.n5 + r.n4,
   127 * r.n6 + r.n5, 127 * r.n7 + r.n6, 127 * r.n8 + r.n7, 127 * r.n9 + r.n8, 127 * r.n10 + r.n9, 128 * r.denom⟩

def binomRawIter128 : Nat → BinomRaw11
  | 0 => binomRawInit
  | d + 1 => binomRawStep128 (binomRawIter128 d)

/-- One step of `Bin(·, 1/16)` (`O_0 = 16`, top `uIdx` row). -/
def binomRawStep16 (r : BinomRaw11) : BinomRaw11 :=
  ⟨15 * r.n0, 15 * r.n1 + r.n0, 15 * r.n2 + r.n1, 15 * r.n3 + r.n2, 15 * r.n4 + r.n3, 15 * r.n5 + r.n4,
   15 * r.n6 + r.n5, 15 * r.n7 + r.n6, 15 * r.n8 + r.n7, 15 * r.n9 + r.n8, 15 * r.n10 + r.n9, 16 * r.denom⟩

def binomRawIter16 : Nat → BinomRaw11
  | 0 => binomRawInit
  | d + 1 => binomRawStep16 (binomRawIter16 d)

structure BinomUb11 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat
  p8 : Nat
  p9 : Nat
  p10 : Nat
  t0 : Nat
  t1 : Nat
  t2 : Nat
  t3 : Nat
  t4 : Nat
  t5 : Nat
  t6 : Nat
  t7 : Nat
  t8 : Nat
  t9 : Nat
  t10 : Nat

def BinomUb11.getP (u : BinomUb11) : Nat → Nat
  | 0 => u.p0 | 1 => u.p1 | 2 => u.p2 | 3 => u.p3 | 4 => u.p4 | 5 => u.p5 | 6 => u.p6 | 7 => u.p7 | 8 => u.p8
  | 9 => u.p9 | _ + 10 => u.p10

def binomRowToUb (r : BinomRaw11) : BinomUb11 :=
  let s0 := r.n0; let s1 := s0 + r.n1; let s2 := s1 + r.n2; let s3 := s2 + r.n3; let s4 := s3 + r.n4
  let s5 := s4 + r.n5; let s6 := s5 + r.n6; let s7 := s6 + r.n7; let s8 := s7 + r.n8; let s9 := s8 + r.n9
  let s10 := s9 + r.n10
  ⟨divCeil (r.n0 * SCALE) r.denom, divCeil (r.n1 * SCALE) r.denom, divCeil (r.n2 * SCALE) r.denom,
   divCeil (r.n3 * SCALE) r.denom, divCeil (r.n4 * SCALE) r.denom, divCeil (r.n5 * SCALE) r.denom,
   divCeil (r.n6 * SCALE) r.denom, divCeil (r.n7 * SCALE) r.denom, divCeil (r.n8 * SCALE) r.denom,
   divCeil (r.n9 * SCALE) r.denom, divCeil (r.n10 * SCALE) r.denom,
   divCeil ((r.denom - s0) * SCALE) r.denom, divCeil ((r.denom - s1) * SCALE) r.denom,
   divCeil ((r.denom - s2) * SCALE) r.denom, divCeil ((r.denom - s3) * SCALE) r.denom,
   divCeil ((r.denom - s4) * SCALE) r.denom, divCeil ((r.denom - s5) * SCALE) r.denom,
   divCeil ((r.denom - s6) * SCALE) r.denom, divCeil ((r.denom - s7) * SCALE) r.denom,
   divCeil ((r.denom - s8) * SCALE) r.denom, divCeil ((r.denom - s9) * SCALE) r.denom,
   divCeil ((r.denom - s10) * SCALE) r.denom⟩

def binomRowUb (d : Nat) : BinomUb11 := binomRowToUb (binomRawIter32 d)
def binomRowUb128 (d : Nat) : BinomUb11 := binomRowToUb (binomRawIter128 d)
def binomRowUb16 (d : Nat) : BinomUb11 := binomRowToUb (binomRawIter16 d)

structure Vec12 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat

def vec12Init : Vec12 := ⟨0, SCALE, SCALE, SCALE, SCALE, SCALE, SCALE, SCALE, SCALE, SCALE, SCALE, SCALE⟩

def expShifted (row : BinomUb11) (vec : Vec12) : Nat → Nat
  | 0 => divCeil (row.t10 * vec.v11 + row.p0 * vec.v0 + row.p1 * vec.v1 + row.p2 * vec.v2 + row.p3 * vec.v3 + row.p4 * vec.v4 + row.p5 * vec.v5 + row.p6 * vec.v6 + row.p7 * vec.v7 + row.p8 * vec.v8 + row.p9 * vec.v9 + row.p10 * vec.v10) SCALE
  | 1 => divCeil (row.t9 * vec.v11 + row.p0 * vec.v1 + row.p1 * vec.v2 + row.p2 * vec.v3 + row.p3 * vec.v4 + row.p4 * vec.v5 + row.p5 * vec.v6 + row.p6 * vec.v7 + row.p7 * vec.v8 + row.p8 * vec.v9 + row.p9 * vec.v10) SCALE
  | 2 => divCeil (row.t8 * vec.v11 + row.p0 * vec.v2 + row.p1 * vec.v3 + row.p2 * vec.v4 + row.p3 * vec.v5 + row.p4 * vec.v6 + row.p5 * vec.v7 + row.p6 * vec.v8 + row.p7 * vec.v9 + row.p8 * vec.v10) SCALE
  | 3 => divCeil (row.t7 * vec.v11 + row.p0 * vec.v3 + row.p1 * vec.v4 + row.p2 * vec.v5 + row.p3 * vec.v6 + row.p4 * vec.v7 + row.p5 * vec.v8 + row.p6 * vec.v9 + row.p7 * vec.v10) SCALE
  | 4 => divCeil (row.t6 * vec.v11 + row.p0 * vec.v4 + row.p1 * vec.v5 + row.p2 * vec.v6 + row.p3 * vec.v7 + row.p4 * vec.v8 + row.p5 * vec.v9 + row.p6 * vec.v10) SCALE
  | 5 => divCeil (row.t5 * vec.v11 + row.p0 * vec.v5 + row.p1 * vec.v6 + row.p2 * vec.v7 + row.p3 * vec.v8 + row.p4 * vec.v9 + row.p5 * vec.v10) SCALE
  | 6 => divCeil (row.t4 * vec.v11 + row.p0 * vec.v6 + row.p1 * vec.v7 + row.p2 * vec.v8 + row.p3 * vec.v9 + row.p4 * vec.v10) SCALE
  | 7 => divCeil (row.t3 * vec.v11 + row.p0 * vec.v7 + row.p1 * vec.v8 + row.p2 * vec.v9 + row.p3 * vec.v10) SCALE
  | 8 => divCeil (row.t2 * vec.v11 + row.p0 * vec.v8 + row.p1 * vec.v9 + row.p2 * vec.v10) SCALE
  | 9 => divCeil (row.t1 * vec.v11 + row.p0 * vec.v9 + row.p1 * vec.v10) SCALE
  | _ + 10 => divCeil (row.t0 * vec.v11 + row.p0 * vec.v10) SCALE

structure WfTable where
  w1_1 : Nat
  w2_1 : Nat
  w2_2 : Nat
  w3_1 : Nat
  w3_2 : Nat
  w3_3 : Nat
  w4_1 : Nat
  w4_2 : Nat
  w4_3 : Nat
  w4_4 : Nat
  w5_1 : Nat
  w5_2 : Nat
  w5_3 : Nat
  w5_4 : Nat
  w5_5 : Nat
  w6_1 : Nat
  w6_2 : Nat
  w6_3 : Nat
  w6_4 : Nat
  w6_5 : Nat
  w6_6 : Nat
  w7_1 : Nat
  w7_2 : Nat
  w7_3 : Nat
  w7_4 : Nat
  w7_5 : Nat
  w7_6 : Nat
  w7_7 : Nat
  w8_1 : Nat
  w8_2 : Nat
  w8_3 : Nat
  w8_4 : Nat
  w8_5 : Nat
  w8_6 : Nat
  w8_7 : Nat
  w8_8 : Nat
  w9_1 : Nat
  w9_2 : Nat
  w9_3 : Nat
  w9_4 : Nat
  w9_5 : Nat
  w9_6 : Nat
  w9_7 : Nat
  w9_8 : Nat
  w9_9 : Nat
  w10_1 : Nat
  w10_2 : Nat
  w10_3 : Nat
  w10_4 : Nat
  w10_5 : Nat
  w10_6 : Nat
  w10_7 : Nat
  w10_8 : Nat
  w10_9 : Nat
  w10_10 : Nat

def wfEntry (fu : Nat → Nat → Nat) (j v : Nat) : Nat :=
  divCeil ((binomRowUb j).getP v * fu j v) SCALE

def mkWfTable (fu : Nat → Nat → Nat) : WfTable :=
  ⟨wfEntry fu 1 1,
   wfEntry fu 2 1, wfEntry fu 2 2,
   wfEntry fu 3 1, wfEntry fu 3 2, wfEntry fu 3 3,
   wfEntry fu 4 1, wfEntry fu 4 2, wfEntry fu 4 3, wfEntry fu 4 4,
   wfEntry fu 5 1, wfEntry fu 5 2, wfEntry fu 5 3, wfEntry fu 5 4, wfEntry fu 5 5,
   wfEntry fu 6 1, wfEntry fu 6 2, wfEntry fu 6 3, wfEntry fu 6 4, wfEntry fu 6 5, wfEntry fu 6 6,
   wfEntry fu 7 1, wfEntry fu 7 2, wfEntry fu 7 3, wfEntry fu 7 4, wfEntry fu 7 5, wfEntry fu 7 6, wfEntry fu 7 7,
   wfEntry fu 8 1, wfEntry fu 8 2, wfEntry fu 8 3, wfEntry fu 8 4, wfEntry fu 8 5, wfEntry fu 8 6, wfEntry fu 8 7, wfEntry fu 8 8,
   wfEntry fu 9 1, wfEntry fu 9 2, wfEntry fu 9 3, wfEntry fu 9 4, wfEntry fu 9 5, wfEntry fu 9 6, wfEntry fu 9 7, wfEntry fu 9 8, wfEntry fu 9 9,
   wfEntry fu 10 1, wfEntry fu 10 2, wfEntry fu 10 3, wfEntry fu 10 4, wfEntry fu 10 5, wfEntry fu 10 6, wfEntry fu 10 7, wfEntry fu 10 8, wfEntry fu 10 9, wfEntry fu 10 10⟩

structure Win11 where
  r0 : BinomUb11
  r1 : BinomUb11
  r2 : BinomUb11
  r3 : BinomUb11
  r4 : BinomUb11
  r5 : BinomUb11
  r6 : BinomUb11
  r7 : BinomUb11
  r8 : BinomUb11
  r9 : BinomUb11
  r10 : BinomUb11

def win11Init : Win11 := let z := binomRowToUb binomRawInit; ⟨z, z, z, z, z, z, z, z, z, z, z⟩
def win11Shift (w : Win11) (rNew : BinomUb11) : Win11 := ⟨rNew, w.r0, w.r1, w.r2, w.r3, w.r4, w.r5, w.r6, w.r7, w.r8, w.r9⟩

def win11Iter128 : Nat → BinomRaw11 × Win11
  | 0 => (binomRawInit, win11Init)
  | q + 1 => let (raw, w) := win11Iter128 q; let raw' := binomRawStep128 raw; (raw', win11Shift w (binomRowToUb raw'))

def clampedStepWin (wf : WfTable) (w : Win11) (vec : Vec12) : Vec12 :=
  let n1 := divCeil (wf.w1_1 * expShifted w.r1 vec 1) SCALE
  let n2 := divCeil (wf.w2_1 * expShifted w.r2 vec 1 + wf.w2_2 * expShifted w.r2 vec 2) SCALE
  let n3 := divCeil (wf.w3_1 * expShifted w.r3 vec 1 + wf.w3_2 * expShifted w.r3 vec 2 + wf.w3_3 * expShifted w.r3 vec 3) SCALE
  let n4 := divCeil (wf.w4_1 * expShifted w.r4 vec 1 + wf.w4_2 * expShifted w.r4 vec 2 + wf.w4_3 * expShifted w.r4 vec 3 + wf.w4_4 * expShifted w.r4 vec 4) SCALE
  let n5 := divCeil (wf.w5_1 * expShifted w.r5 vec 1 + wf.w5_2 * expShifted w.r5 vec 2 + wf.w5_3 * expShifted w.r5 vec 3 + wf.w5_4 * expShifted w.r5 vec 4 + wf.w5_5 * expShifted w.r5 vec 5) SCALE
  let n6 := divCeil (wf.w6_1 * expShifted w.r6 vec 1 + wf.w6_2 * expShifted w.r6 vec 2 + wf.w6_3 * expShifted w.r6 vec 3 + wf.w6_4 * expShifted w.r6 vec 4 + wf.w6_5 * expShifted w.r6 vec 5 + wf.w6_6 * expShifted w.r6 vec 6) SCALE
  let n7 := divCeil (wf.w7_1 * expShifted w.r7 vec 1 + wf.w7_2 * expShifted w.r7 vec 2 + wf.w7_3 * expShifted w.r7 vec 3 + wf.w7_4 * expShifted w.r7 vec 4 + wf.w7_5 * expShifted w.r7 vec 5 + wf.w7_6 * expShifted w.r7 vec 6 + wf.w7_7 * expShifted w.r7 vec 7) SCALE
  let n8 := divCeil (wf.w8_1 * expShifted w.r8 vec 1 + wf.w8_2 * expShifted w.r8 vec 2 + wf.w8_3 * expShifted w.r8 vec 3 + wf.w8_4 * expShifted w.r8 vec 4 + wf.w8_5 * expShifted w.r8 vec 5 + wf.w8_6 * expShifted w.r8 vec 6 + wf.w8_7 * expShifted w.r8 vec 7 + wf.w8_8 * expShifted w.r8 vec 8) SCALE
  let n9 := divCeil (wf.w9_1 * expShifted w.r9 vec 1 + wf.w9_2 * expShifted w.r9 vec 2 + wf.w9_3 * expShifted w.r9 vec 3 + wf.w9_4 * expShifted w.r9 vec 4 + wf.w9_5 * expShifted w.r9 vec 5 + wf.w9_6 * expShifted w.r9 vec 6 + wf.w9_7 * expShifted w.r9 vec 7 + wf.w9_8 * expShifted w.r9 vec 8 + wf.w9_9 * expShifted w.r9 vec 9) SCALE
  let n10 := divCeil (wf.w10_1 * expShifted w.r10 vec 1 + wf.w10_2 * expShifted w.r10 vec 2 + wf.w10_3 * expShifted w.r10 vec 3 + wf.w10_4 * expShifted w.r10 vec 4 + wf.w10_5 * expShifted w.r10 vec 5 + wf.w10_6 * expShifted w.r10 vec 6 + wf.w10_7 * expShifted w.r10 vec 7 + wf.w10_8 * expShifted w.r10 vec 8 + wf.w10_9 * expShifted w.r10 vec 9 + wf.w10_10 * expShifted w.r10 vec 10) SCALE
  let n11 := expShifted w.r0 vec 0
  ⟨0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩

def clampedVecW (wf : WfTable) (q : Nat) : Nat → Vec12
  | 0 => vec12Init
  | s + 1 => clampedStepWin wf (win11Iter128 q).2 (clampedVecW wf q s)

/-- Clamped `2^160` upper bound after `r = 9` BGS layers + top `uIdx` (`O = 16`). -/
def clampedC160 (fu : Nat → Nat → Nat) (q : Nat) : Nat :=
  expShifted (binomRowUb16 q) (clampedVecW (mkWfTable fu) q 9) 0

def fuRowsD180 : List (List Nat) := [
   [],
   [0, 635435494491696920958123840311427399850405454],
   [0, 19283047600521691571096236044113118056134122330, 78839061741578675530105121620161108193482617043],
   [0, 55070876338790298569240613854188230889970669021, 187891538873809427025075221856331708609865632932, 246576132413363763896886739701475119942223978062],
   [0, 93836745893574505401865768673386143120315445705, 274355072850392224766521274376105471104565889542, 392736222036768315652030486779195843844257405007, 1461501637330902918203684832716283019655932542976],
   [0, 131496880582820103032623770954052327790850157648, 342663242021890148365112861143451685509656361395, 491550988345282766125665557684256076160417596583, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976],
   [0, 167268356686463896909978615781377456305982159873, 398888376247150878733389721004550081370123707106, 563471774437389640142959145082036184546859446962, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976],
   [0, 201021883701677911085070483060800568229882860662, 446792492254125814047655441339784043621907218705, 619555048879123856645555280426129701663531662303, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976],
   [0, 232776325089805883637787614651181815932030081075, 488568949127374585421977515164063776245617801621, 665493727127305160211195917479178195452582655385, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976],
   [0, 262600648183490632101206912033273412153501841185, 525567786308902949218199718750158688115046801493, 704367843517785486675879359492393410702440664475, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976],
   [0, 290588872697671918838670472462103727971265054395, 558688165171717892580177345196426623616410856707, 737984168828765237113136220991795975094798591959, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976]
]
def fuD180 (j v : Nat) : Nat := (fuRowsD180.getD j []).getD v SCALE
def CsListD180 : List Nat := [0, 1442, 526007145, 5691882146, 33719712186, 145471051251, 511180434903, 1551250675588, 4211279610978, 10467867937519, 24214610813141, 52752579680164, 109213533069157, 216385690402360, 412601741616769, 760599700256034, 1360594727665902, 2369222693762902, 4026556024125112, 6694075339578918, 10907337099618966, 17448143652816909, 27442339346754336, 42490972799030378, 64844536603710352, 97632385441621024, 145162314829377919, 213308738967079433, 310012032244740162, 445916502716430244, 635180269358263139, 896497156292927996, 1254378752344922440, 1740754189202860132, 2396956164375632460, 3276174499382801394, 4446473330756794008, 5994485164765924018, 8029914805479636724, 10691008949672559870, 14151173436903522019, 18626950206961123043, 24387600467185255572, 31766579993973575498, 41175237547990867294, 53119118820677854076, 68217316999648292498, 87225377904715524747, 111062343795380619219, 140842606621140084876, 177913340079329612819, 223898391949031682384, 280749645581273397972, 350807004178560507295, 436868315888260751878, 542270744357382687982, 670985301172991628205, 827726496830675194144, 1018079339225974535864, 1248646217290571048706, 1527216556928411501308, 1862962532018815267367, 2266664560706056636540, 2750970822893201792807, 3330695605905882393509, 4023161929549190472120, 4848594627923920100365, 5830570882950426225515, 6996536124063547156692, 8378394241489511431854, 10013182219465018939318, 11943840594415406609856, 14220092596380772305109, 16899446456041764164340, 20048337172058895211966, 23743426053005795948876, 28073078595311652801245, 33139043755213923837293, 39058360442218283165447, 45965520129058262012293, 54014917865413288114283, 63383627728180021178898, 74274542870167768136899, 86919924873781955898134, 101585412110487779928224, 118574542286393386814650, 138233850356829495765044, 160958609557902797152584, 187199290472145607862630, 217468820861966435501407, 252350737513922664324531, 292508330586077685328646, 338694890988934431089210, 391765182208567595799305, 452688269751335996987077, 522561854107450333496416, 602628266851938965732192, 694292304284117416511741, 799141088910076202711713, 918966166158074704343509, 1055788062046688753905048]
def CsD180 (q : Nat) : Nat := CsListD180.getD q 0

end ShrincsGolfCandidate.Bgs4.Ext2899.ConvOcc
