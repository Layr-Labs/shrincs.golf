import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Sem

/-!
# RHO-B1 · the kernel fold (`pair_exact.build_kernels` + `build_tkernels`) and its monotonicity

`bS1 … bXB` mirror `py/pair_exact.py` (`build_kernels`, then `build_tkernels`, `MC = 10`, `mc2 = 6`) over an
abstract operation record `Ops R` (zero, `+`, `·`, natural constants), so that one definition is evaluated
by the kernel over `Nat` (`KFoldEval*.lean`) and read as the semantic fold over `ℚ` (`KernelFoldD180.lean`).

`fold_rel`: any relation `Rl : R → S → Prop` that is preserved by the operations and holds between the
two tables entrywise holds between every pair of kernel entries (a free theorem of the fold).  With
`Rl x y := 0 ≤ x ∧ x ≤ (y : ℚ)` this is monotonicity of the fold in nonnegative table entries.
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

/-- The operations the fold uses. -/
structure Ops (R : Type) where
  zero : R
  add : R → R → R
  mul : R → R → R
  cst : Nat → R

/-- Local tables (scale `2^96`): `f n v`, `f2 n v`, `j n v1 v2 d`, `f3 n v x d`. -/
structure Tab (R : Type) where
  f : Nat → Nat → R
  f2 : Nat → Nat → R
  j : Nat → Nat → Nat → Nat → R
  f3 : Nat → Nat → Nat → Nat → R

section build
variable {R : Type} (o : Ops R)

def osum (l : List R) : R := l.foldr o.add o.zero

/-- Multinomial `n! / (a! b! (n-a-b)!)`. -/
def mult3 (n a b : Nat) : Nat := Nat.factorial n / (Nat.factorial a * Nat.factorial b * Nat.factorial (n - a - b))

/-- `cF[n][v] = C(n,v) 63^(n-v) g n v` for `1 ≤ v ≤ n`, else `0`. -/
def cF (g : Nat → Nat → R) (n v : Nat) : R :=
  if 1 ≤ v ∧ v ≤ n then o.mul (o.cst (Nat.choose n v * 63 ^ (n - v))) (g n v) else o.zero

/-- `kJ = n!/(v1! v2! r!) 62^r Σ_d 2^(5-d) J n v1 v2 d`, `r = n - v1 - v2`. -/
def kJ (T : Tab R) (n v1 v2 : Nat) : R :=
  o.mul (o.cst (mult3 n v1 v2 * 62 ^ (n - v1 - v2)))
    (osum o ((List.range 6).map fun d => o.mul (o.cst (2 ^ (5 - d))) (T.j n v1 v2 d)))

/-- `kX[d] = n!/(v! x! r!) 62^r F3 n v x d`, `r = n - v - x`. -/
def kX (T : Tab R) (d n v x : Nat) : R := o.mul (o.cst (mult3 n v x * 62 ^ (n - v - x))) (T.f3 n v x d)

/-- `(v1, v2)`, `v1 ∈ [1, n-1]`, `v2 ∈ [1, n-v1]` (the `kJ[n]` order). -/
def jPairsN (n : Nat) : List (Nat × Nat) :=
  (List.range' 1 (n - 1)).flatMap fun v1 => (List.range' 1 (n - v1)).map fun v2 => (v1, v2)

/-- `(v, x)`, `v ∈ [1, n]`, `x ∈ [0, n-v]` (the `kX[d][n]` order). -/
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

/-- `m[p][r] += a` for every `(p, r, a)` of the list. -/
def scat2 (m : List (List R)) : List (Nat × Nat × R) → List (List R)
  | [] => m
  | e :: es => scat2 (addAt2 o e.1 e.2.1 e.2.2 m) es

/-- `t[i] += a` for every `(i, a)` of the list. -/
def scat1 (t : List R) : List (Nat × R) → List R
  | [] => t
  | e :: es => scat1 (addAt o e.1 e.2 t) es

def zrow (k : Nat) : List R := List.replicate k o.zero
def zmat (k : Nat) : List (List R) := List.replicate k (zrow o k)

/-- `S1[n][v] = cF[n][v]` (`n = 1..10`, `v < 12`; row `0` empty). -/
def bS1 (T : Tab R) : List (List R) := [] :: (List.range' 1 10).map fun n => (List.range 12).map fun v => cF o T.f n v

def bS2 (T : Tab R) : List (List R) := [] :: (List.range' 1 10).map fun n => (List.range 12).map fun v => cF o T.f2 n v

/-- `SJ[n][p][r] = Σ kJ[n](v1, v2)` over `(min v1 7, min v2 7) = (p, r)`. -/
def bSJ (T : Tab R) : List (List (List R)) :=
  [] :: (List.range' 1 10).map fun n =>
    scat2 o (zmat o 8) ((jPairsN n).map fun p => (min p.1 7, min p.2 7, kJ o T n p.1 p.2))

/-- `M[n1][n2][t] = Σ cF[n1][v1] cF[n2][v2]` over `min(v1+v2, 11) = t`. -/
def bMrow (T : Tab R) (n1 : Nat) : List (List R) :=
  [] :: (List.range' 1 10).map fun n2 => scat1 o (zrow o 12)
    ((List.range (n1 + 1)).flatMap fun v1 => (List.range (n2 + 1)).map fun v2 =>
      (min (v1 + v2) 11, o.mul (cF o T.f n1 v1) (cF o T.f n2 v2)))

/-- `kX[d][n]` as the list `[(v, x, kX d n v x)]` (the `xPairsN` order). -/
def kXL (T : Tab R) (d n : Nat) : List (Nat × Nat × R) := (xPairsN n).map fun a => (a.1, a.2, kX o T d n a.1 a.2)

/-- All products of `kX[d][n1] × kX[d][n2]`, keyed by `(min(v1+x2,7), min(v2+x1,7))`, weight `2^(5-d)`. -/
def xprod (d : Nat) (A B : List (Nat × Nat × R)) : List (Nat × Nat × R) :=
  A.flatMap fun a => B.map fun b => (min (a.1 + b.2.1) 7, min (b.1 + a.2.1) 7, o.mul (o.mul (o.cst (2 ^ (5 - d))) a.2.2) b.2.2)

/-- All weighted products of a cell `(n1, n2)`, keyed: `[(p, r, 2^(5-d) kX[d][n1](v1,x1) kX[d][n2](v2,x2))]`. -/
def xterms (K : Nat → Nat → List (Nat × Nat × R)) (n1 n2 : Nat) : List (Nat × Nat × R) :=
  (List.range 6).flatMap fun d => xprod o d (K d n1) (K d n2)

/-- The value of a keyed term if its key is `(p, r)`, else `0`. -/
def selv (p r : Nat) (e : Nat × Nat × R) : R := if e.1 = p ∧ e.2.1 = r then e.2.2 else o.zero

/-- `X[n1][n2][p][r] = Σ_d 2^(5-d) Σ kX[d][n1](v1,x1) kX[d][n2](v2,x2)` over `(min(v1+x2,7), min(v2+x1,7)) = (p, r)`,
from the `kX` lists `K d n` (the sum `build_tkernels` accumulates, written as a filtered sum). -/
def bXcellL (K : Nat → Nat → List (Nat × Nat × R)) (n1 n2 : Nat) : List (List R) :=
  (List.range 8).map fun p => (List.range 8).map fun r => osum o ((xterms o K n1 n2).map (selv o p r))

def bXrowL (K : Nat → Nat → List (Nat × Nat × R)) (n1 : Nat) : List (List (List R)) :=
  [] :: (List.range' 1 10).map fun n2 => bXcellL o K n1 n2

def bXrow (T : Tab R) (n1 : Nat) : List (List (List R)) := bXrowL o (kXL o T) n1

/-- The whole `M` field: `[[], M1, …, M10]`. -/
def bM (T : Tab R) : List (List (List R)) :=
  [[], bMrow o T 1, bMrow o T 2, bMrow o T 3, bMrow o T 4, bMrow o T 5, bMrow o T 6, bMrow o T 7, bMrow o T 8,
    bMrow o T 9, bMrow o T 10]

/-- The whole `X` field: `[[], X1, …, X10]`. -/
def bX (T : Tab R) : List (List (List (List R))) :=
  [[], bXrow o T 1, bXrow o T 2, bXrow o T 3, bXrow o T 4, bXrow o T 5, bXrow o T 6, bXrow o T 7, bXrow o T 8,
    bXrow o T 9, bXrow o T 10]

theorem bXrowL_congr (K K' : Nat → Nat → List (Nat × Nat × R))
    (h : ∀ d, d < 6 → ∀ n, 1 ≤ n → n ≤ 10 → K d n = K' d n) (n1 : Nat) (h1 : 1 ≤ n1) (h1' : n1 ≤ 10) :
    bXrowL o K n1 = bXrowL o K' n1 := by
  unfold bXrowL
  refine congrArg (List.cons []) (List.map_congr_left fun n2 hn2 => ?_)
  rw [List.mem_range'_1] at hn2
  have hx : xterms o K n1 n2 = xterms o K' n1 n2 := by
    unfold xterms
    refine List.flatMap_congr fun d hd => ?_
    rw [List.mem_range] at hd
    rw [h d hd n1 h1 h1', h d hd n2 (by omega) (by omega)]
  unfold bXcellL
  rw [hx]

/-- `XA[n][p][r] = Σ_d 2^(5-d) Σ kX[d][n](v, x)` over `(min v 7, min x 7) = (p, r)`. -/
def bXA (T : Tab R) : List (List (List R)) :=
  [] :: (List.range' 1 10).map fun n => scat2 o (zmat o 8)
    ((List.range 6).flatMap fun d => (xPairsN n).map fun a => (min a.1 7, min a.2 7, o.mul (o.cst (2 ^ (5 - d))) (kX o T d n a.1 a.2)))

/-- `XB[n]` = transpose of `XA[n]`. -/
def bXB (T : Tab R) : List (List (List R)) :=
  [] :: (List.range' 1 10).map fun n => scat2 o (zmat o 8)
    ((List.range 6).flatMap fun d => (xPairsN n).map fun a => (min a.2 7, min a.1 7, o.mul (o.cst (2 ^ (5 - d))) (kX o T d n a.1 a.2)))

end build

/-! ### The free theorem -/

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
  | cons x l ih => exact List.Forall₂.cons (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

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
    (hA : List.Forall₂ P A A') {f : α → List β} {g : α' → List γ} (h : ∀ a a', P a a' → List.Forall₂ Q (f a) (g a')) :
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
    (h : List.Forall₂ (List.Forall₂ Rl) m m') : List.Forall₂ (List.Forall₂ Rl) (addAt2 o p r a m) (addAt2 o' p r a' m') := by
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
    obtain ⟨h1, h2, h3⟩ := he
    show List.Forall₂ (List.Forall₂ Rl) (scat2 o (addAt2 o e.1 e.2.1 e.2.2 m) es)
      (scat2 o' (addAt2 o' e'.1 e'.2.1 e'.2.2 m') es')
    rw [← h1, ← h2]
    exact ih (addAt2_rel hO _ _ h3 h)

theorem scat1_rel {l : List (Nat × R)} {l' : List (Nat × S)}
    (hl : List.Forall₂ (fun e e' => e.1 = e'.1 ∧ Rl e.2 e'.2) l l')
    {t : List R} {t' : List S} (h : List.Forall₂ Rl t t') :
    List.Forall₂ Rl (scat1 o t l) (scat1 o' t' l') := by
  induction hl generalizing t t' with
  | nil => exact h
  | @cons e e' es es' he _ ih =>
    obtain ⟨h1, h2⟩ := he
    show List.Forall₂ Rl (scat1 o (addAt o e.1 e.2 t) es) (scat1 o' (addAt o' e'.1 e'.2 t') es')
    rw [← h1]
    exact ih (addAt_rel hO _ h2 h)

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

theorem kJ_rel (n v1 v2 : Nat) : Rl (kJ o T n v1 v2) (kJ o' T' n v1 v2) :=
  hO.mul (hO.cst _) (osum_rel hO (f2_map _ fun d _ => hO.mul (hO.cst _) (hT.j n v1 v2 d)))

theorem kX_rel (d n v x : Nat) : Rl (kX o T d n v x) (kX o' T' d n v x) := hO.mul (hO.cst _) (hT.f3 n v x d)

theorem bS1_rel : List.Forall₂ (List.Forall₂ Rl) (bS1 o T) (bS1 o' T') :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ => f2_map _ fun v _ => cF_rel_f hO hT n v)

theorem bS2_rel : List.Forall₂ (List.Forall₂ Rl) (bS2 o T) (bS2 o' T') :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ => f2_map _ fun v _ => cF_rel_f2 hO hT n v)

theorem bSJ_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ Rl)) (bSJ o T) (bSJ o' T') :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ =>
    scat2_rel hO (f2_map _ fun p _ => ⟨rfl, rfl, kJ_rel hO hT n p.1 p.2⟩) (zmat_rel hO 8))

theorem bMrow_rel (n1 : Nat) : List.Forall₂ (List.Forall₂ Rl) (bMrow o T n1) (bMrow o' T' n1) :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n2 _ =>
    scat1_rel hO (f2_flatMap _ fun v1 _ => f2_map _ fun v2 _ =>
      ⟨rfl, hO.mul (cF_rel_f hO hT n1 v1) (cF_rel_f hO hT n2 v2)⟩) (zrow_rel hO 12))

theorem kXL_rel (d n : Nat) : List.Forall₂ (fun e e' => e.1 = e'.1 ∧ e.2.1 = e'.2.1 ∧ Rl e.2.2 e'.2.2)
    (kXL o T d n) (kXL o' T' d n) :=
  f2_map _ fun a _ => ⟨rfl, rfl, kX_rel hO hT d n a.1 a.2⟩

theorem xterms_rel (n1 n2 : Nat) : List.Forall₂ (fun e e' => e.1 = e'.1 ∧ e.2.1 = e'.2.1 ∧ Rl e.2.2 e'.2.2)
    (xterms o (kXL o T) n1 n2) (xterms o' (kXL o' T') n1 n2) :=
  f2_flatMap _ fun d _ => f2_flatMap2 (kXL_rel hO hT d n1) fun a a' ha =>
    f2_map2 (kXL_rel hO hT d n2) fun b b' hb => by
      obtain ⟨ha1, ha2, ha3⟩ := ha
      obtain ⟨hb1, hb2, hb3⟩ := hb
      exact ⟨by rw [ha1, hb2], by rw [hb1, ha2], hO.mul (hO.mul (hO.cst _) ha3) hb3⟩

theorem bXrow_rel (n1 : Nat) : List.Forall₂ (List.Forall₂ (List.Forall₂ Rl)) (bXrow o T n1) (bXrow o' T' n1) :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n2 _ => f2_map _ fun p _ => f2_map _ fun r _ =>
    osum_rel hO (f2_map2 (xterms_rel hO hT n1 n2) fun e e' he => by
      obtain ⟨h1, h2, h3⟩ := he
      unfold selv
      rw [h1, h2]
      split_ifs
      · exact h3
      · exact hO.zero))

theorem bM_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ Rl)) (bM o T) (bM o' T') :=
  List.Forall₂.cons List.Forall₂.nil (List.Forall₂.cons (bMrow_rel hO hT 1) (List.Forall₂.cons (bMrow_rel hO hT 2) (List.Forall₂.cons (bMrow_rel hO hT 3) (List.Forall₂.cons (bMrow_rel hO hT 4) (List.Forall₂.cons (bMrow_rel hO hT 5) (List.Forall₂.cons (bMrow_rel hO hT 6) (List.Forall₂.cons (bMrow_rel hO hT 7) (List.Forall₂.cons (bMrow_rel hO hT 8) (List.Forall₂.cons (bMrow_rel hO hT 9) (List.Forall₂.cons (bMrow_rel hO hT 10) List.Forall₂.nil))))))))))

theorem bX_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ (List.Forall₂ Rl))) (bX o T) (bX o' T') :=
  List.Forall₂.cons List.Forall₂.nil (List.Forall₂.cons (bXrow_rel hO hT 1) (List.Forall₂.cons (bXrow_rel hO hT 2) (List.Forall₂.cons (bXrow_rel hO hT 3) (List.Forall₂.cons (bXrow_rel hO hT 4) (List.Forall₂.cons (bXrow_rel hO hT 5) (List.Forall₂.cons (bXrow_rel hO hT 6) (List.Forall₂.cons (bXrow_rel hO hT 7) (List.Forall₂.cons (bXrow_rel hO hT 8) (List.Forall₂.cons (bXrow_rel hO hT 9) (List.Forall₂.cons (bXrow_rel hO hT 10) List.Forall₂.nil))))))))))

theorem bXA_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ Rl)) (bXA o T) (bXA o' T') :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ =>
    scat2_rel hO (f2_flatMap _ fun d _ => f2_map _ fun a _ =>
      ⟨rfl, rfl, hO.mul (hO.cst _) (kX_rel hO hT d n a.1 a.2)⟩) (zmat_rel hO 8))

theorem bXB_rel : List.Forall₂ (List.Forall₂ (List.Forall₂ Rl)) (bXB o T) (bXB o' T') :=
  List.Forall₂.cons List.Forall₂.nil (f2_map _ fun n _ =>
    scat2_rel hO (f2_flatMap _ fun d _ => f2_map _ fun a _ =>
      ⟨rfl, rfl, hO.mul (hO.cst _) (kX_rel hO hT d n a.1 a.2)⟩) (zmat_rel hO 8))

end rel

/-- The kernel instance: plain `Nat` arithmetic (GMP in the kernel). -/
def natOps : Ops Nat := ⟨0, Nat.add, Nat.mul, id⟩

/-- The semantic instance. -/
def qOps : Ops ℚ := ⟨0, (· + ·), (· * ·), fun c => (c : ℚ)⟩

/-- `x` is a nonnegative rational dominated by the natural `y`. -/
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
