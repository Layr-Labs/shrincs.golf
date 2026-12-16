-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKPrg2
import ShrincsGolfCandidate.S2795.PairChain
/-! # Programs for rounds 0 and 1 of the pair table, part 4: the whole check for one load (`PairKRun.lean`) -/
namespace P512K
open P512G P512S PD0
set_option exponentiation.threshold 100000
/-- Local tables of round 1. -/
structure Lc where
  KO : T2
  KV : T2
  KH : List (ℕ × T2)
  KD : List (ℕ × T2)
  J : P512K.T3
  T : T2
  T8 : T2
  S : T2
  S8 : T2
  K1 : P512K.T3
/-- `a`, then `b`. -/
infixr:35 " &. " => fun a b => cond a b false
/-- Weights of a merge family of round 2: `u = U1 / 2 ^ 19`, `v = V1 / 2 ^ 19`. -/
def fU (f : FamL) : ℕ := mx (7 *. f.e0 +. f.e1) (cl ((7 *. f.e0 +. f.be) *. 1024) 1229)
def fV (f : FamL) : ℕ := 7 *. f.e0 +. f.be
def fG (f : FamL) : ℕ := 12 *. fU f +. 2 *. fV f
def fC (f : FamL) : ℕ := 12 *. fU f +. 4 *. fV f
/-- The table of one family, after a check of its sizes. -/
def fam {β : Type} (q : ℕ) (K1 : P512K.T3) (f : FamL) (z : β) (k : P512K.T3 → List ℕ → List ℕ → β) : β := fL (tab (Nat.succ q) fun k => cl (f.e0 ^. k *. 2 ^. 24) (2 ^. (16 *. k))) fun p => fL3 (kE q K1 p) fun K => fL (tab (Nat.succ q) fun j => cl (2 ^. 48) (fct j)) fun w => fL (eL q (fG f) (2 ^. 19)) fun e =>
  cond (bd3 (2 ^. 80) K &. bd (2 ^. 120) e &. bd2 (2 ^. 116) f.E) (fLL (qT q K w) fun Q => fN (pk B9 e) fun e => fL3 (fF2 q f.E Q e) fun F => fL (pwL q (fU f) (2 ^. 19)) fun u => fL (pwL q (fC f) (2 ^. 23)) fun c => k F u c) z
/-- Round 1: `D`, `D8` the sums over the other leaves. -/
structure Mid where
  bX : P512K.T3
  bO : P512K.T3
  bH : P512K.T3
  bD : P512K.T3
  T : P512K.T3
  S : P512K.T3
  S8 : P512K.T3
def run0 (q : ℕ) (S : St) (L : Lc) (eD : ℕ) (W G VX VO Y : P512K.T3) (k : Mid → Bool) : Bool :=
  fL3 (bT 272 1 14 16 q W) fun bW => fL3 (bT 272 1 14 16 q G) fun bG =>
  fam q L.K1 S.f1 false fun F1 u1 c1 => fam q L.K1 S.f2 false fun F2 u2 c2 =>
  fL3 (tab (Nat.succ q) fun s => tab (Nat.succ (q -. s)) fun H => dL q S.eW S.eG eD bW bG F1 F2 u1 c1 u2 c2 (2 *. S.g1 +. 180) (2 *. S.g2 +. 180) s H) fun d => bd3 (2 ^. 67) d &.
  bd2 (2 ^. 112) S.n1.E &. bd2 (2 ^. 112) S.n2.E &.
  fLL (mp (fun R => mp (fun l => rk B7 l 0) R) d) fun d =>
  fL (e8 q S.n1.E) fun E1 => fL (e8 q S.n2.E) fun E2 => fL (pwL q (14 *. S.n1.e0 +. 2 *. S.n1.be) (2 ^. 20)) fun A1 => fL (pwL q (14 *. S.n1.e0 +. 2 *. S.n1.e1) (2 ^. 20)) fun B1 =>
  fL (pwL q (14 *. S.n2.e0 +. 2 *. S.n2.be) (2 ^. 20)) fun A2 => fL (pwL q (14 *. S.n2.e0 +. 2 *. S.n2.e1) (2 ^. 20)) fun B2 =>
  fLL (t8 q L.T8 E1) fun t1 => fLL (t8 q L.T8 E2) fun t2 => fLL (t8 q L.S8 E1) fun s1 => fLL (t8 q L.S8 E2) fun s2 =>
  fL3 (t3b q fun c b H => d14 L.T d c b H +. k8 q eD t1 t2 A1 B1 A2 B2 (2 *. S.h1 -. 48) (2 *. S.h2 -. 48) c b H) fun DT => fL3 (t3b q fun c b H => d14 L.S d c b H) fun DS =>
  fL3 (t3b q fun c b H => k8 q eD s1 s2 A1 B1 A2 B2 (2 *. S.h1 -. 48) (2 *. S.h2 -. 48) c b H) fun D8 =>
  fL3 (bT 272 1 14 16 q VX) fun bX => fL3 (bT 272 1 14 16 q VO) fun bO => fL3 (bT 272 1 14 16 q Y) fun bH => fL3 (bT 544 1024 14746 16384 q Y) fun bD => k ⟨bX, bO, bH, bD, DT, DS, D8⟩
/-- What round 1 hands on. -/
structure Out where
  MO : P512K.T3
  MT : P512K.T3
  U : List P512K.T3
  PH : P512K.T3
  PD : P512K.T3
def run1 (q : ℕ) (S : St) (L : Lc) (k : Out → Bool) : Bool :=
  fL3 (rzY 1229 (2 ^. 200) S.W) fun W => fL3 (rzY 1229 (2 ^. 200) S.X) fun G => fL3 (rzH 1382 S.V) fun VX => fL3 (rzH 1536 S.O) fun VO => fL3 (rzY 1229 3994 S.Y) fun Y => fN (2 *. S.eW -. 82) fun eD =>
  bd3 (2 ^. 64) W &. bd3 (2 ^. 64) G &. bd3 (2 ^. 64) VX &. bd3 (2 ^. 64) VO &. bd3 (2 ^. 64) Y &.
  ckG q S.W W &. ckG q S.X G &. ckG q S.V VX &. ckG q S.O VO &. ckG q S.Y Y &. ckM q W &. ckM q G &. ckM q Y &. ckB q 3994 Y &. ckH q 1229 W &. ckH q 1229 G &. ckH q 1382 VX &. ckH q 1536 VO &. ckH q 1229 Y &.
  run0 q S L eD W G VX VO Y fun m => bd3 (2 ^. 74) m.bX &. bd3 (2 ^. 74) m.bO &. bd3 (2 ^. 74) m.bH &. bd3 (2 ^. 74) m.bD &.
  fLL (rb q m.bX) fun rX => fLL (rb q m.bO) fun rO => fLL (rb q m.bH) fun rH => fLL (rb q m.bD) fun rD =>
  fL3 (t3b q fun c b H => rs eD S.eO (g3 m.T c b H) +. dr L.KO rO c b H) fun MO' => fL3 (rzH 1382 MO') fun MO => ckG q MO' MO &. ckH q 1382 MO &.
  fL3 (t3b q fun c b H => rs eD S.eV (g3 m.T c b H) +. dr L.KV rX c b H) fun MT' => fL3 (rzH 1434 MT') fun MT => ckG q MT' MT &. ckH q 1434 MT &.
  fL3 (pR q L.KH rH) fun PH' => fL3 (rzY 1229 4096 PH') fun PH => ckG q PH' PH &. ckM q PH &. ckB q 4096 PH &. ckH q 1229 PH &. bd3 (2 ^. 70) PH &.
  fL3 (pR q L.KD rD) fun PD' => fL3 (rzY 1229 4096 PD') fun PD => ckG q PD' PD &. ckM q PD &. ckB q 4096 PD &. ckH q 1229 PD &. bd3 (2 ^. 70) PD &.
  fL4 (uT q eD S.eV L.J rX m.S m.S8) fun U => k ⟨MO, MT, U, PH, PD⟩
/-- Local tables of round 0: series for `g` owners in a group. Forms 0 to 4 by class of leaves, with multiplicities. -/
structure Lg0 where
  K2 : List ℕ
  KU : List ℕ
  FP : List (List (ℕ × List ℕ))
  FQ : List (List (ℕ × List ℕ))
  PPH : List (ℕ × List ℕ)
  PPD : List (ℕ × List ℕ)
  PQH : List (ℕ × List ℕ)
  PQD : List (ℕ × List ℕ)
structure Ls0 where
  J : List ℕ
  K : List P512K.T3
  S : List T2
  SH : T2
  SD : T2
/-- Final scale. -/
def XS : ℕ := 700
/-- Common class `h`, class `h` of each target, other cells (`w` own groups, `b` cells of each next group). -/
structure CeN where
  b : ℕ
  cc : ℕ
  h : ℕ
  o : ℕ
def mkC (go w b cc h : ℕ) : CeN := ⟨b, cc, h, 32 *. go -. 16 *. w -. 2 *. b -. cc -. 2 *. h⟩
/-- One form: values for one group (cell numbers `cS`) and, for each `g`, for two groups of the same and of the other parity. `t`, `v`: weights over 1024; `m`, `s`: factor and scale of `E`. -/
def frm (q go R : ℕ) (K : P512K.T3) (E S : T2) (t v m s : ℕ) (cS cP cQ : CeN) (Gs : List (List (ℕ × List ℕ) × List (ℕ × List ℕ))) (k : ℕ → List ℕ → Bool) : Bool :=
  fL (tab (Nat.succ q) fun j => cl ((go -. 1) ^. j *. 2 ^. 48) (16 ^. j *. fct j)) fun w1 => fL (tab (Nat.succ q) fun j => cl ((go -. 2) ^. j *. 2 ^. 48) (16 ^. j *. fct j)) fun w2 => bd (2 ^. 48) w1 &. bd (2 ^. 48) w2 &.
  fLL (qT q K w1) fun Q1 => fLL (qT q K w2) fun Q2 =>
  (fun eC k => fL (eL q ((eC.cc +. 2 *. eC.h) *. t +. eC.o *. v) 16384) fun e => bd (2 ^. 100) e &. fN (pk B9 e) k : CeN → (ℕ → Bool) → Bool) cS fun eS' =>
  (fun eC k => fL (eL q ((eC.cc +. 2 *. eC.h) *. t +. eC.o *. v) 16384) fun e => bd (2 ^. 100) e &. fN (pk B9 e) k : CeN → (ℕ → Bool) → Bool) cP fun eP =>
  (fun eC k => fL (eL q ((eC.cc +. 2 *. eC.h) *. t +. eC.o *. v) 16384) fun e => bd (2 ^. 100) e &. fN (pk B9 e) k : CeN → (ℕ → Bool) → Bool) cQ fun eQ =>
  fN (rs (288 +. s) XS (m *. fS q R eS' E S Q1)) fun vS =>
  fL (mp (fun G => rs (344 +. s) XS (m *. ((go -. 1) *. an (fun a => a.1 *. fP q R eP E a.2 Q2) G.1 0 +. go *. an (fun a => a.1 *. fP q R eQ E a.2 Q1) G.2 0))) Gs) fun vG => k vS vG
/-- Go on with `a` as it is. -/
def wi {α β : Type} (a : α) (k : α → β) : β := k a
/-- Closure of a merge form in the other signatures of the group: `L[b + 1][z] ≤ k / 1024 * L[b][z]`, `L = ∑ y, K y E y z`. -/
def ckL (q k : ℕ) (K : P512K.T3) (E : T2) : Bool := al (fun c => ev (get [] K c) fun R => fLL (tab (Nat.succ (q -. c)) fun b => ev (get [] R b) fun r => tab (Nat.succ (q -. c -. b)) fun z => an (fun y => get 0 r y *. get 0 (get [] E z) y) (List.range (Nat.succ (q -. z))) 0) fun L =>
  al (fun b => ev (get [] L b) fun r => ev (get [] L (Nat.succ b)) fun r' => al (fun z => Nat.ble (get 0 r' z *. 1024) (k *. get 0 r z)) (List.range (q -. c -. b))) (List.range (q -. c))) (List.range (Nat.succ (mn q 8)))
/-- `E` is symmetric on `x + y ≤ q`. -/
def ckS (q : ℕ) (E : T2) : Bool := al (fun x => al (fun y => Nat.beq (get 0 (get [] E x) y) (get 0 (get [] E y) x)) (List.range (Nat.succ (q -. x)))) (List.range (Nat.succ q))
/-- Product tables: one group; for each `g` two groups. -/
def prd (q go C eY : ℕ) (P : P512K.T3) (S : T2) (cS cP cQ : CeN) (Gs : List (List (ℕ × List ℕ) × List (ℕ × List ℕ))) (k : ℕ → List ℕ → Bool) : Bool :=
  (fun eC (k : T2 → P512K.T3 → Bool) => fN (2 *. eC.b +. 2 *. eC.h +. eC.o) fun m => fLL (w2 q m eC.cc) fun w => fL3 (cond (Nat.beq C 0) (vT0 320 eC.b eC.h m q P) (vT 320 eC.b eC.h m q P)) fun V => bd3 (2 ^. 72) V &. k w V : CeN → (T2 → P512K.T3 → Bool) → Bool) cS fun wS VS =>
  (fun eC (k : T2 → P512K.T3 → Bool) => fN (2 *. eC.b +. 2 *. eC.h +. eC.o) fun m => fLL (w2 q m eC.cc) fun w => fL3 (cond (Nat.beq C 0) (vT0 320 eC.b eC.h m q P) (vT 320 eC.b eC.h m q P)) fun V => bd3 (2 ^. 72) V &. k w V : CeN → (T2 → P512K.T3 → Bool) → Bool) cP fun wP VP =>
  (fun eC (k : T2 → P512K.T3 → Bool) => fN (2 *. eC.b +. 2 *. eC.h +. eC.o) fun m => fLL (w2 q m eC.cc) fun w => fL3 (cond (Nat.beq C 0) (vT0 320 eC.b eC.h m q P) (vT 320 eC.b eC.h m q P)) fun V => bd3 (2 ^. 72) V &. k w V : CeN → (T2 → P512K.T3 → Bool) → Bool) cQ fun wQ VQ =>
  fN (rs (96 +. 2 *. eY) XS (pS q C wS VS S)) fun vS =>
  fL (mp (fun G => rs (168 +. 2 *. eY) XS ((go -. 1) *. an (fun a => a.1 *. pP q C wP VP a.2) G.1 0 +. go *. an (fun a => a.1 *. pP q C wQ VQ a.2) G.2 0)) Gs) fun vG => k vS vG
/-- Round 0 for `go` pairs of groups; `Gs`: `g`, tables, number to reach. -/
def run2 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) : Bool :=
  fN (w9 *. Nat.succ q) fun R => wi (fun i => get [] L0.K i) fun K => wi (fun i => get [] L0.S i) fun T =>
  fN (pk B9 (eL q (24 *. go -. 12) 16)) fun eM => fN (pk B9 (eL q (24 *. go -. 24) 16)) fun eU => fLL (w2 q (go -. 1) (7 *. go -. 3)) fun wM => fLL (w2 q (go -. 2) (7 *. go -. 6)) fun wU =>
  fLL (tab (Nat.succ q) fun x => gM q wM o.MO x) fun GO => fLL (tab (Nat.succ q) fun x => gM q wM o.MT x) fun GT => fL3 (tab (Nat.succ q) fun x => tab (Nat.succ (q -. x)) fun z => gU q wU o.U x z) fun GU =>
  bd2 (2 ^. 200) GO &. bd2 (2 ^. 200) GT &. bd3 (2 ^. 200) GU &.
  wi (mkC go 1 (go -. 1) (6 *. go -. 2) 0) fun hS => wi (mkC go 2 (go -. 2) (6 *. go -. 4) 0) fun hP => wi (mkC go 2 (go -. 1) (6 *. go -. 6) 0) fun hQ =>
  wi (mkC go 1 (go -. 1) 0 (7 *. go -. 3)) fun dS => wi (mkC go 2 (go -. 2) 0 (7 *. go -. 6)) fun dP => wi (mkC go 2 (go -. 1) 0 (7 *. go -. 7)) fun dQ =>
  wi (fun i => mp (fun G : ℕ × Lg0 × ℕ => (get [] G.2.1.FP i, get [] G.2.1.FQ i)) Gs) fun F =>
  frm q go R (K 0) S.E (T 0) 1233 1058 1048577 (S.eE +. 20) hS hP hQ (F 0) fun s0 v0 =>
  frm q go R (K 1) S.n1.E (T 1) 1256 1102 1 (2 *. S.h1) hS hP hQ (F 1) fun s1 v1 =>
  frm q go R (K 2) S.n2.E (T 2) 1353 1073 1 (2 *. S.h2) hS hP hQ (F 2) fun s2 v2 =>
  frm q go R (K 3) S.n1.E (T 3) 1179 1102 2 (2 *. S.h1) dS dP dQ (F 3) fun s3 v3 =>
  frm q go R (K 4) S.n2.E (T 4) 1213 1073 2 (2 *. S.h2) dS dP dQ (F 4) fun s4 v4 =>
  prd q go 28 S.eY o.PH L0.SH hS hP hQ (mp (fun G => (G.2.1.PPH, G.2.1.PQH)) Gs) fun s5 v5 =>
  prd q go 0 S.eY o.PD L0.SD dS dP dQ (mp (fun G => (G.2.1.PPD, G.2.1.PQD)) Gs) fun s6 v6 =>
  al (fun i => wi (get (0, ⟨[], [], [], [], [], [], [], []⟩, 0) Gs i) fun G => Nat.ble ((rs (208 +. S.eO) XS (mP q R eM G.2.1.K2 GO) +. (G.1 -. 1) *. rs (208 +. S.eV) XS (mP q R eM L0.J GT) +. G.1 *. ((go -. 1) *. rs (264 +. S.eV) XS (uP q R eU G.2.1.KU GU) +.
    (s0 +. s1 +. s2 +. s3 +. s4 +. s5 +. s6 +. get 0 v0 i +. get 0 v1 i +. get 0 v2 i +. get 0 v3 i +. get 0 v4 i +. get 0 v5 i +. get 0 v6 i))) *. fct q *. 2 ^. 320) (G.2.2 *. (2 *. go) ^. q *. 2 ^. XS)) (List.range Gs.length)
/-- Forms closed, with the factors of `Dt1.X`. -/
def ckV (q : ℕ) (S : St) (L0 : Ls0) : Bool := ckS q S.E &. ckS q S.n1.E &. ckS q S.n2.E &. ckS q S.f1.E &. ckS q S.f2.E &.
  ckL q 3431 (get [] L0.K 0) S.E &. ckL q 4096 (get [] L0.K 1) S.n1.E &. ckL q 4096 (get [] L0.K 2) S.n2.E &. ckL q 4096 (get [] L0.K 3) S.n1.E &. ckL q 4096 (get [] L0.K 4) S.n2.E
end P512K
