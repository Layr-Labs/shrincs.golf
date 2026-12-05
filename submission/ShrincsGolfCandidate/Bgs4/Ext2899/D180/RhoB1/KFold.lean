import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Sem

/-!
# RHO-B1 · kernel fold for `9L5` Butterfly (`K = 2300`, `mc2 = 7`, `Kc = 8`) and its monotonicity

`bS1_1 … bXAd` mirror `bench_4state_pairdp.build_k96_v3443` over an abstract operation record
`Ops R` (`zero, add, mul, cst`), so one definition is evaluated by `decide +kernel` over `Nat`
(`KFoldEval*.lean`) and transported to the semantic fold over `ℚ` (`KernelFoldD180.lean`) via
`OpsRel qOps natOps QL`. Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

/-- Operations used by the fold. -/
structure Ops (R : Type) where
  zero : R
  add : R → R → R
  mul : R → R → R
  cst : Nat → R

/-- Local tables (`2^96` scale): `f n v`, `f2 n v`, `j n v1 v2 d`, `f3 n v x d`. -/
structure Tab (R : Type) where
  f : Nat → Nat → R
  f2 : Nat → Nat → R
  j : Nat → Nat → Nat → Nat → R
  f3 : Nat → Nat → Nat → Nat → R

section build
variable {R : Type} (o : Ops R)

def osum (l : List R) : R := l.foldr o.add o.zero

/-- Multinomial `n! / (a! b! (n-a-b)!)`. -/
def mult3 (n a b : Nat) : Nat :=
  Nat.factorial n / (Nat.factorial a * Nat.factorial b * Nat.factorial (n - a - b))

/-- Butterfly TD depth weight: `3` for `d < 3` (`3/4`), `4` for `d ∈ {3, 4}` (`1`). -/
def wTd (d : Nat) : Nat := if d < 3 then 3 else 4

/-- `cF[n][v] = C(n,v) 31^(n-v) g n v` for `1 ≤ v ≤ n`, else `0`. -/
def cF (g : Nat → Nat → R) (n v : Nat) : R :=
  if 1 ≤ v ∧ v ≤ n then o.mul (o.cst (Nat.choose n v * 31 ^ (n - v))) (g n v) else o.zero

/-- `kJ_ts = n!/(v1! v2! r!) 30^r Σ_{d<3} 2^(4-d) J n v1 v2 d`. -/
def kJts (T : Tab R) (n v1 v2 : Nat) : R :=
  o.mul (o.cst (mult3 n v1 v2 * 30 ^ (n - v1 - v2)))
    (osum o ((List.range 3).map fun d => o.mul (o.cst (2 ^ (4 - d))) (T.j n v1 v2 d)))

/-- `kJ_td = n!/(v1! v2! r!) 30^r Σ_{d<5} wTd(d)·2^(4-d) J n v1 v2 d`. -/
def kJtd (T : Tab R) (n v1 v2 : Nat) : R :=
  o.mul (o.cst (mult3 n v1 v2 * 30 ^ (n - v1 - v2)))
    (osum o ((List.range 5).map fun d => o.mul (o.cst (wTd d * 2 ^ (4 - d))) (T.j n v1 v2 d)))

/-- `kX[d] = n!/(v! x! r!) 30^r F3 n v x d`. -/
def kX (T : Tab R) (d n v x : Nat) : R :=
  o.mul (o.cst (mult3 n v x * 30 ^ (n - v - x))) (T.f3 n v x d)

def jPairsN (n : Nat) : List (Nat × Nat) :=
  (List.range' 1 (n - 1)).flatMap fun v1 => (List.range' 1 (n - v1)).map fun v2 => (v1, v2)

def xPairsN (n : Nat) : List (Nat × Nat) :=
  (List.range' 1 n).flatMap fun v => (List.range (n - v + 1)).map fun x => (v, x)

def addAt : Nat → R → List R → List R
  | _, _, [] => []
  | 0, a, y :: ys => o.add y a :: ys
  | i + 1, a, y :: ys => y :: addAt i a ys

def addAt2 : Nat → Nat → R → List (List R) → List (List R)
  | _, _, _, [] => []
  | 0, r, a, y :: ys => addAt o r a y :: ys
  | p + 1, r, a, y :: ys => y :: addAt2 p r a ys

def scat2 (m : List (List R)) : List (Nat × Nat × R) → List (List R)
  | [] => m
  | e :: es => scat2 (addAt2 o e.1 e.2.1 e.2.2 m) es

def scat1 (t : List R) : List (Nat × R) → List R
  | [] => t
  | e :: es => scat1 (addAt o e.1 e.2 t) es

def zrow (k : Nat) : List R := List.replicate k o.zero
def zmat (k : Nat) : List (List R) := List.replicate k (zrow o k)

/-- `S1_1[n]` (`n = 1..7`, length `n`, `0` empty). -/
def bS1_1 (T : Tab R) : List (List R) :=
  [] :: (List.range' 1 7).map fun n => (List.range' 1 n).map fun v => cF o T.f n v

/-- `S1a_1[n] = 4 * S1_1[n]` (`n = 1..7`). -/
def bS1a_1 (T : Tab R) : List (List R) :=
  [] :: (List.range' 1 7).map fun n => (List.range' 1 n).map fun v => o.mul (o.cst 4) (cF o T.f n v)

/-- `S2_4[n] = 4 * cF(f2)[n]` (`n = 1..10`). -/
def bS2_4 (T : Tab R) : List (List R) :=
  [] :: (List.range' 1 10).map fun n => (List.range' 1 n).map fun v => o.mul (o.cst 4) (cF o T.f2 n v)

/-- `SJts[n]` (`n = 2..10`, matrix `lim × lim`, `lim = min(n-1, 8)`). -/
def bSJts (T : Tab R) : List (List (List R)) :=
  [] :: [] :: (List.range' 2 9).map fun n =>
    scat2 o (zmat o (min (n - 1) 8))
      ((jPairsN n).map fun p => (min p.1 8 - 1, min p.2 8 - 1, kJts o T n p.1 p.2))

/-- `SJtd[n]` (`n = 2..10`, matrix `lim × lim`, `lim = min(n-1, 8)`). -/
def bSJtd (T : Tab R) : List (List (List R)) :=
  [] :: [] :: (List.range' 2 9).map fun n =>
    scat2 o (zmat o (min (n - 1) 8))
      ((jPairsN n).map fun p => (min p.1 8 - 1, min p.2 8 - 1, kJtd o T n p.1 p.2))

def bMcell (T : Tab R) (n1 n2 : Nat) : List R :=
  scat1 o (zrow o (min (n1 + n2) 11))
    ((List.range' 1 n1).flatMap fun v1 => (List.range' 1 n2).map fun v2 =>
      (min (v1 + v2) 11 - 1, o.mul (o.cst 4) (o.mul (cF o T.f n1 v1) (cF o T.f n2 v2))))

def bMtri (T : Tab R) : List (List (List R)) :=
  (List.range' 1 7).map fun n1 => (List.range' n1 (8 - n1)).map fun n2 => bMcell o T n1 n2

def bP11cell (T : Tab R) (n1 n2 : Nat) : List (List R) :=
  (List.range' 1 n1).map fun v1 => (List.range' 1 n2).map fun v2 =>
    o.mul (cF o T.f n1 v1) (cF o T.f n2 v2)

def bP11tri (T : Tab R) : List (List (List (List R))) :=
  (List.range' 1 7).map fun n1 => (List.range' n1 (8 - n1)).map fun n2 => bP11cell o T n1 n2

def kXL (T : Tab R) (d n : Nat) : List (Nat × Nat × R) :=
  (xPairsN n).map fun a => (a.1, a.2, kX o T d n a.1 a.2)

def xprod (w : Nat) (A B : List (Nat × Nat × R)) : List (Nat × Nat × R) :=
  A.flatMap fun a => B.map fun b =>
    (min (a.1 + b.2.1) 8 - 1, min (b.1 + a.2.1) 8 - 1, o.mul (o.mul (o.cst w) a.2.2) b.2.2)

def xtermsGen (ds : List Nat) (w : Nat → Nat) (K : Nat → Nat → List (Nat × Nat × R)) (n1 n2 : Nat) :
    List (Nat × Nat × R) :=
  ds.flatMap fun d => xprod o (w d) (K d n1) (K d n2)

def selv (p r : Nat) (e : Nat × Nat × R) : R :=
  if e.1 = p ∧ e.2.1 = r then e.2.2 else o.zero

def bXcellGenL (ds : List Nat) (w : Nat → Nat) (K : Nat → Nat → List (Nat × Nat × R)) (n1 n2 : Nat) :
    List (List R) :=
  let lim := min (n1 + n2 - 1) 8
  (List.range lim).map fun p => (List.range lim).map fun r =>
    osum o ((xtermsGen o ds w K n1 n2).map (selv o p r))

def bXrowGenL (ds : List Nat) (w : Nat → Nat) (K : Nat → Nat → List (Nat × Nat × R)) (n1 : Nat) :
    List (List (List R)) :=
  (List.range' n1 (8 - n1)).map fun n2 => bXcellGenL o ds w K n1 n2

def bXtsRowL (K : Nat → Nat → List (Nat × Nat × R)) (n1 : Nat) : List (List (List R)) :=
  bXrowGenL o (List.range 3) (fun d => 2 ^ (4 - d)) K n1

def bXtdRowL (K : Nat → Nat → List (Nat × Nat × R)) (n1 : Nat) : List (List (List R)) :=
  bXrowGenL o (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) K n1

def bXtsTri (T : Tab R) : List (List (List (List R))) :=
  (List.range' 1 7).map fun n1 => bXtsRowL o (kXL o T) n1

def bXtdTri (T : Tab R) : List (List (List (List R))) :=
  (List.range' 1 7).map fun n1 => bXtdRowL o (kXL o T) n1

theorem bXrowGenL_congr (ds : List Nat) (w : Nat → Nat) (K K' : Nat → Nat → List (Nat × Nat × R))
    (h : ∀ d ∈ ds, ∀ n, 1 ≤ n → n ≤ 7 → K d n = K' d n) (n1 : Nat) (h1 : 1 ≤ n1) (h1' : n1 ≤ 7) :
    bXrowGenL o ds w K n1 = bXrowGenL o ds w K' n1 := by
  unfold bXrowGenL
  refine List.map_congr_left fun n2 hn2 => ?_
  rw [List.mem_range'_1] at hn2
  have hx : xtermsGen o ds w K n1 n2 = xtermsGen o ds w K' n1 n2 := by
    unfold xtermsGen
    refine List.flatMap_congr fun d hd => ?_
    rw [h d hd n1 h1 h1', h d hd n2 (by omega) (by omega)]
  unfold bXcellGenL
  rw [hx]

def bXAs (T : Tab R) : List (List (List R)) :=
  [] :: (List.range' 1 7).map fun n => scat2 o (zmat o n)
    ((List.range 3).flatMap fun d => (xPairsN n).map fun a =>
      (min a.1 8 - 1, min a.2 8, o.mul (o.cst (2 ^ (4 - d))) (kX o T d n a.1 a.2)))

def bXAd (T : Tab R) : List (List (List R)) :=
  [] :: (List.range' 1 7).map fun n => scat2 o (zmat o n)
    ((List.range 5).flatMap fun d => (xPairsN n).map fun a =>
      (min a.1 8 - 1, min a.2 8, o.mul (o.cst (wTd d * 2 ^ (4 - d))) (kX o T d n a.1 a.2)))

end build

/-! ### Free relational / monotonicity theorem -/

section rel
variable {R S : Type} (o : Ops R) (o' : Ops S) (Rl : R → S → Prop)

structure OpsRel : Prop where
  zero : Rl o.zero o'.zero
  add : ∀ {a a' b b'}, Rl a a' → Rl b b' → Rl (o.add a b) (o'.add a' b')
  mul : ∀ {a a' b b'}, Rl a a' → Rl b b' → Rl (o.mul a b) (o'.mul a' b')
  cst : ∀ c, Rl (o.cst c) (o'.cst c)

structure TabRel (T : Tab R) (T' : Tab S) : Prop where
  f : ∀ n v, Rl (T.f n v) (T'.f n v)
  f2 : ∀ n v, Rl (T.f2 n v) (T'.f2 n v)
  j : ∀ n v1 v2 d, Rl (T.j n v1 v2 d) (T'.j n v1 v2 d)
  f3 : ∀ n v x d, Rl (T.f3 n v x d) (T'.f3 n v x d)

variable {o o' Rl}

theorem f2_map {α β γ : Type} {Q : β → γ → Prop} (l : List α) {f : α → β} {g : α → γ}
    (h : ∀ x ∈ l, Q (f x) (g x)) : List.Forall₂ Q (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons x l ih =>
    exact List.Forall₂.cons (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem f2_append {β γ : Type} {Q : β → γ → Prop} {a : List β} {a' : List γ} {b : List β} {b' : List γ}
    (ha : List.Forall₂ Q a a') (hb : List.Forall₂ Q b b') : List.Forall₂ Q (a ++ b) (a' ++ b') := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem f2_flatMap {α β γ : Type} {Q : β → γ → Prop} (l : List α) {f : α → List β} {g : α → List γ}
    (h : ∀ x ∈ l, List.Forall₂ Q (f x) (g x)) : List.Forall₂ Q (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons x l ih =>
    simp only [List.flatMap_cons]
    exact f2_append (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem rep_rel {β γ : Type} {Q : β → γ → Prop} (k : Nat) {a : β} {b : γ} (h : Q a b) :
    List.Forall₂ Q (List.replicate k a) (List.replicate k b) := by
  induction k with
  | zero => exact List.Forall₂.nil
  | succ k ih => exact List.Forall₂.cons h ih

theorem f2_map2 {α α' β γ : Type} {P : α → α' → Prop} {Q : β → γ → Prop} {A : List α} {A' : List α'}
    (hA : List.Forall₂ P A A') {f : α → β} {g : α' → γ} (h : ∀ a a', P a a' → Q (f a) (g a')) :
    List.Forall₂ Q (A.map f) (A'.map g) := by
  induction hA with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (h _ _ hab) ih

theorem f2_flatMap2 {α α' β γ : Type} {P : α → α' → Prop} {Q : β → γ → Prop} {A : List α} {A' : List α'}
    (hA : List.Forall₂ P A A') {f : α → List β} {g : α' → List γ}
    (h : ∀ a a', P a a' → List.Forall₂ Q (f a) (g a')) :
    List.Forall₂ Q (A.flatMap f) (A'.flatMap g) := by
  induction hA with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => simp only [List.flatMap_cons]; exact f2_append (h _ _ hab) ih

variable (hO : OpsRel o o' Rl)
include hO

theorem osum_rel {l : List R} {l' : List S} (h : List.Forall₂ Rl l l') : Rl (osum o l) (osum o' l') := by
  induction h with
  | nil => exact hO.zero
  | cons hab _ ih => exact hO.add hab ih

theorem addAt_rel (i : Nat) {a : R} {a' : S} (ha : Rl a a') {l : List R} {l' : List S}
    (h : List.Forall₂ Rl l l') : List.Forall₂ Rl (addAt o i a l) (addAt o' i a' l') := by
  induction h generalizing i with
  | nil => cases i <;> exact List.Forall₂.nil
  | cons hy hys ih =>
    cases i with
    | zero => exact List.Forall₂.cons (hO.add hy ha) hys
    | succ i => exact List.Forall₂.cons hy (ih i)

theorem addAt2_rel (p r : Nat) {a : R} {a' : S} (ha : Rl a a') {m : List (List R)} {m' : List (List S)}
    (h : List.Forall₂ (List.Forall₂ Rl) m m') :
    List.Forall₂ (List.Forall₂ Rl) (addAt2 o p r a m) (addAt2 o' p r a' m') := by
  induction h generalizing p with
  | nil => cases p <;> exact List.Forall₂.nil
  | cons hy hys ih =>
    cases p with
    | zero => exact List.Forall₂.cons (addAt_rel hO r ha hy) hys
    | succ p => exact List.Forall₂.cons hy (ih p)

theorem scat2_rel {l : List (Nat × Nat × R)} {l' : List (Nat × Nat × S)}
    (hl : List.Forall₂ (fun e e' => e.1 = e'.1 ∧ e.2.1 = e'.2.1 ∧ Rl e.2.2 e'.2.2) l l')
    {m : List (List R)} {m' : List (List S)} (h : List.Forall₂ (List.Forall₂ Rl) m m') :
    List.Forall₂ (List.Forall₂ Rl) (scat2 o m l) (scat2 o' m' l') := by
  induction hl generalizing m m' with
  | nil => exact h
  | @cons e e' es es' he _ ih =>
    exact ih (he.1 ▸ he.2.1 ▸ addAt2_rel hO e.1 e.2.1 he.2.2 h)

theorem scat1_rel {l : List (Nat × R)} {l' : List (Nat × S)}
    (hl : List.Forall₂ (fun e e' => e.1 = e'.1 ∧ Rl e.2 e'.2) l l')
    {t : List R} {t' : List S} (h : List.Forall₂ Rl t t') :
    List.Forall₂ Rl (scat1 o t l) (scat1 o' t' l') := by
  induction hl generalizing t t' with
  | nil => exact h
  | @cons e e' es es' he _ ih =>
    exact ih (he.1 ▸ addAt_rel hO e.1 he.2 h)

theorem zrow_rel (k : Nat) : List.Forall₂ Rl (zrow o k) (zrow o' k) := rep_rel k hO.zero
theorem zmat_rel (k : Nat) : List.Forall₂ (List.Forall₂ Rl) (zmat o k) (zmat o' k) := rep_rel k (zrow_rel hO k)

variable {T : Tab R} {T' : Tab S} (hT : TabRel Rl T T')
include hT

theorem cF_rel_f (n v : Nat) : Rl (cF o T.f n v) (cF o' T'.f n v) := by
  unfold cF; split_ifs
  · exact hO.mul (hO.cst _) (hT.f n v)
  · exact hO.zero

theorem cF_rel_f2 (n v : Nat) : Rl (cF o T.f2 n v) (cF o' T'.f2 n v) := by
  unfold cF; split_ifs
  · exact hO.mul (hO.cst _) (hT.f2 n v)
  · exact hO.zero

theorem kJts_rel (n v1 v2 : Nat) : Rl (kJts o T n v1 v2) (kJts o' T' n v1 v2) :=
  hO.mul (hO.cst _) (osum_rel hO (f2_map _ fun d _ => hO.mul (hO.cst _) (hT.j n v1 v2 d)))

theorem kJtd_rel (n v1 v2 : Nat) : Rl (kJtd o T n v1 v2) (kJtd o' T' n v1 v2) :=
  hO.mul (hO.cst _) (osum_rel hO (f2_map _ fun d _ => hO.mul (hO.cst _) (hT.j n v1 v2 d)))

theorem kX_rel (d n v x : Nat) : Rl (kX o T d n v x) (kX o' T' d n v x) :=
  hO.mul (hO.cst _) (hT.f3 n v x d)

theorem bS1_1_rel : List.Forall₂ (List.Forall₂ Rl) (bS1_1 o T) (bS1_1 o' T') :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ => f2_map _ fun v _ => cF_rel_f hO hT n v)

theorem bS1a_1_rel : List.Forall₂ (List.Forall₂ Rl) (bS1a_1 o T) (bS1a_1 o' T') :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ => f2_map _ fun v _ =>
    hO.mul (hO.cst _) (cF_rel_f hO hT n v))

theorem bS2_4_rel : List.Forall₂ (List.Forall₂ Rl) (bS2_4 o T) (bS2_4 o' T') :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ => f2_map _ fun v _ =>
    hO.mul (hO.cst _) (cF_rel_f2 hO hT n v))

theorem bSJts_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ Rl)) (bSJts o T) (bSJts o' T') :=
  List.Forall₂.cons List.Forall₂.nil (List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ =>
    scat2_rel hO (f2_map _ fun p _ => ⟨rfl, rfl, kJts_rel hO hT n p.1 p.2⟩) (zmat_rel hO (min (n - 1) 8))))

theorem bSJtd_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ Rl)) (bSJtd o T) (bSJtd o' T') :=
  List.Forall₂.cons List.Forall₂.nil (List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ =>
    scat2_rel hO (f2_map _ fun p _ => ⟨rfl, rfl, kJtd_rel hO hT n p.1 p.2⟩) (zmat_rel hO (min (n - 1) 8))))

theorem bMtri_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ Rl)) (bMtri o T) (bMtri o' T') :=
  f2_map _ fun n1 _ => f2_map _ fun n2 _ =>
    scat1_rel hO (f2_flatMap _ fun v1 _ => f2_map _ fun v2 _ =>
      ⟨rfl, hO.mul (hO.cst _) (hO.mul (cF_rel_f hO hT n1 v1) (cF_rel_f hO hT n2 v2))⟩)
      (zrow_rel hO (min (n1 + n2) 11))

theorem bP11tri_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ (List.Forall₂ Rl))) (bP11tri o T) (bP11tri o' T') :=
  f2_map _ fun n1 _ => f2_map _ fun n2 _ => f2_map _ fun v1 _ => f2_map _ fun v2 _ =>
    hO.mul (cF_rel_f hO hT n1 v1) (cF_rel_f hO hT n2 v2)

theorem kXL_rel (d n : Nat) :
    List.Forall₂ (fun e e' => e.1 = e'.1 ∧ e.2.1 = e'.2.1 ∧ Rl e.2.2 e'.2.2) (kXL o T d n) (kXL o' T' d n) :=
  f2_map _ fun a _ => ⟨rfl, rfl, kX_rel hO hT d n a.1 a.2⟩

theorem xtermsGen_rel (ds : List Nat) (w : Nat → Nat) (n1 n2 : Nat) :
    List.Forall₂ (fun e e' => e.1 = e'.1 ∧ e.2.1 = e'.2.1 ∧ Rl e.2.2 e'.2.2)
      (xtermsGen o ds w (kXL o T) n1 n2) (xtermsGen o' ds w (kXL o' T') n1 n2) :=
  f2_flatMap _ fun d _ => f2_flatMap2 (kXL_rel hO hT d n1) fun a a' ha =>
    f2_map2 (kXL_rel hO hT d n2) fun b b' hb => by
      obtain ⟨ha1, ha2, ha3⟩ := ha
      obtain ⟨hb1, hb2, hb3⟩ := hb
      exact ⟨by rw [ha1, hb2], by rw [hb1, ha2], hO.mul (hO.mul (hO.cst _) ha3) hb3⟩

theorem bXrowGen_rel (ds : List Nat) (w : Nat → Nat) (n1 : Nat) :
    List.Forall₂ (List.Forall₂ (List.Forall₂ Rl))
      (bXrowGenL o ds w (kXL o T) n1) (bXrowGenL o' ds w (kXL o' T') n1) :=
  f2_map _ fun n2 _ => f2_map _ fun _ _ => f2_map _ fun _ _ =>
    osum_rel hO (f2_map2 (xtermsGen_rel hO hT ds w n1 n2) fun e e' he => by
      obtain ⟨h1, h2, h3⟩ := he
      unfold selv
      rw [h1, h2]
      split_ifs
      · exact h3
      · exact hO.zero)

theorem bXtsTri_rel :
    List.Forall₂ (List.Forall₂ (List.Forall₂ (List.Forall₂ Rl))) (bXtsTri o T) (bXtsTri o' T') :=
  f2_map _ fun n1 _ => bXrowGen_rel hO hT (List.range 3) (fun d => 2 ^ (4 - d)) n1

theorem bXtdTri_rel :
    List.Forall₂ (List.Forall₂ (List.Forall₂ (List.Forall₂ Rl))) (bXtdTri o T) (bXtdTri o' T') :=
  f2_map _ fun n1 _ => bXrowGen_rel hO hT (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) n1

theorem bXAs_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ Rl)) (bXAs o T) (bXAs o' T') :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ =>
    scat2_rel hO (f2_flatMap _ fun d _ => f2_map _ fun a _ =>
      ⟨rfl, rfl, hO.mul (hO.cst _) (kX_rel hO hT d n a.1 a.2)⟩) (zmat_rel hO n))

theorem bXAd_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ Rl)) (bXAd o T) (bXAd o' T') :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ =>
    scat2_rel hO (f2_flatMap _ fun d _ => f2_map _ fun a _ =>
      ⟨rfl, rfl, hO.mul (hO.cst _) (kX_rel hO hT d n a.1 a.2)⟩) (zmat_rel hO n))

end rel

def natOps : Ops Nat := ⟨0, Nat.add, Nat.mul, id⟩
def qOps : Ops ℚ := ⟨0, (· + ·), (· * ·), fun c => (c : ℚ)⟩
def QL (x : ℚ) (y : Nat) : Prop := 0 ≤ x ∧ x ≤ (y : ℚ)

theorem qnat_rel : OpsRel qOps natOps QL where
  zero := ⟨le_refl _, by simp [qOps, natOps]⟩
  add := by
    intro a a' b b' ha hb
    refine ⟨add_nonneg ha.1 hb.1, ?_⟩
    show a + b ≤ ((Nat.add a' b' : Nat) : ℚ)
    rw [show Nat.add a' b' = a' + b' from rfl]; push_cast; linarith [ha.2, hb.2]
  mul := by
    intro a a' b b' ha hb
    refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
    show a * b ≤ ((Nat.mul a' b' : Nat) : ℚ)
    rw [show Nat.mul a' b' = a' * b' from rfl]; push_cast
    exact mul_le_mul ha.2 hb.2 hb.1 (le_trans ha.1 ha.2)
  cst := fun c => ⟨by simp [qOps], by simp [qOps, natOps]⟩

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
