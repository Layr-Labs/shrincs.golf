import ShrincsGolfCandidate.S2795.PairD0Sound
import ShrincsGolfCandidate.S2795.PairM2Sound
import ShrincsGolfCandidate.S2795.PairM1Sound
import ShrincsGolfCandidate.S2795.PairMFin

/-!
# Chaining the four steps of one middle round (`Chain.lean`)

`St` holds the integer tables after some round. `InvP` says that they bound all four relations at once. `Chk` lists the kernel checks of one round, and
`inv_step` turns the bounds after the round into the bounds before it. Nothing about the closures of the new tables is assumed: each new table only has to be
at least what the program computed, and the next round checks its own side conditions (increasing, closed, small) on the stored integers.
-/
set_option exponentiation.threshold 4000
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open Finset

abbrev T3 := List (List (List ℕ))
/-- Integer tables that bound the value of the later rounds. Table `W` has scale `2 ^ eW`, and so on; `X` and `G` share `eG`. -/
structure St where
  /-- Different last leaves: `W W' + X X' + merge terms of f1, f2`, and `W W' + G G'`, and `Y Y'`. `Yc` is `Y` closed in `b` with a factor `K` (step M1). -/
  W : T3
  X : T3
  G : T3
  Y : T3
  Yc : T3
  eW : ℕ
  eG : ℕ
  eY : ℕ
  f1 : FamL
  f2 : FamL
  g1 : ℕ
  g2 : ℕ
  /-- Same owner: whole value, and the part with `t'` different from `t`. -/
  V : T3
  O : T3
  eV : ℕ
  eO : ℕ
  /-- Same group, different owners. -/
  E : List (List ℕ)
  eE : ℕ
  e2 : ℕ
  e1 : ℕ
  /-- Same last leaf, different groups. -/
  n1 : FamL
  n2 : FamL
  h1 : ℕ
  h2 : ℕ

/-- **The invariant**: the integers `S` bound the pair value `Φ` in all four relations, and the part `Ψ` of the first. -/
structure InvP (q : ℕ) (KT : T3) (S : St) {I : Type} [Fintype I] [DecidableEq I] (Φ : (I → Owner) → Owner → Owner → ℚ) (Ψ : (I → Owner) → Owner → ℚ) : Prop where
  dM : D0OK q Φ (d0B (k1Q KT) [tabQ S.W S.eW, tabQ S.X S.eG] [famQ S.f1 S.g1, famQ S.f2 S.g2])
  dG : D0OK q Φ (d0B (k1Q KT) [tabQ S.W S.eW, tabQ S.G S.eG] [])
  dY : D0OK q Φ fun a b h a' b' h' _ => tabQ S.Y S.eY a b h * tabQ S.Y S.eY a' b' h'
  mV : MOK Φ (tabQ S.V S.eV)
  mO : OwnOK Ψ (tabQ S.O S.eO)
  m2 : M2OK Φ (m2E S.E S.eE S.e2 S.e1)
  m1 : M1OK q Φ (m1B [famQ S.n1 S.h1, famQ S.n2 S.h2])

/-- The local literals, their static checks and their laws at load `q`. -/
structure Loc (Q q : ℕ) (KT TS SQ : T3) (TJ K2 : List (List ℕ)) : Prop where
  kt : KTchk Q KT = true
  sq : SQchk Q TJ SQ = true
  mt : mtC Q K2 TS = true
  lD : KDOK q (kdQ KT)
  lJ : TJOK q (tjQ TJ)
  lS : ∃ KS, KSOK q KS ∧ SQOK q KS SQ
  l2 : K2OKm q (k2Q K2)
  lT : TSlit q TS

/-- Hints and shifts of one round. -/
structure Par where
  /-- D0 -/
  kW : ℕ
  tW : ℕ
  kX : ℕ
  tX : ℕ
  kW' : ℕ
  kG' : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  /-- M -/
  z : MSc
  T : ℕ
  cV : ℕ
  tV : ℕ
  cO : ℕ
  tO : ℕ
  /-- M2 -/
  R : List ℕ
  pe : List ℕ
  np : List ℕ
  g : ℕ
  t : ℕ
  /-- M1 -/
  p : ℕ
  v : ℕ
  K : ℕ
  tN : ℕ
  w : ℕ
  ga : ℕ
  tE : ℕ
  t1 : ℕ
  u : ℕ
  eN : ℕ

/-- `(W * 2 ^ i) ^ 2 + (G * 2 ^ j) ^ 2 ≤ (Y * 2 ^ k) ^ 2`, entry by entry. -/
noncomputable def sqC (q i j k : ℕ) (W G Y : T3) : Bool := fn (Nat.pow 2 i) fun A => fn (Nat.pow 2 j) fun B => fn (Nat.pow 2 k) fun C =>
  allL (fun c => allL (fun b => fn1 (nth [] (nth [] W c) b) fun w => fn1 (nth [] (nth [] G c) b) fun g => fn1 (nth [] (nth [] Y c) b) fun y =>
    allL (fun h => fn (Nat.mul (nth 0 w h) A) fun w => fn (Nat.mul (nth 0 g h) B) fun g => fn (Nat.mul (nth 0 y h) C) fun y =>
      Nat.ble (Nat.add (Nat.mul w w) (Nat.mul g g)) (Nat.mul y y)) (List.range (Nat.succ (Nat.sub (Nat.sub q c) b)))) (List.range (Nat.succ (Nat.sub q c)))) (List.range 9)

/-- **Closure step**: the tables computed by step D0 are at most the stored ones. -/
noncomputable def dEnd (q i j k : ℕ) (W X G Y W' X' G' : T3) : ℕ :=
  cond (domC q W' W) (cond (domC q X' X) (cond (domC q G' G) (cond (sqC q i j k W' G' Y) 1 0) 0) 0) 0
noncomputable def mEnd (q : ℕ) (V O V' O' : T3) : ℕ := cond (domC q V' V) (cond (domC q O' O) 1 0) 0

/-- Linear relations between the scales. -/
abbrev scl (S' S : St) (P : Par) : Prop :=
  (S.eW + P.tW = S'.eW + 57 ∧ S.eG + P.tX = S'.eG + 57 ∧ S.eG + S'.n1.t = S'.h1 + 104 ∧ S.eG + S'.n2.t = S'.h2 + 104 ∧ 0 < S'.n1.e0 ∧ 0 < S'.n2.e0 ∧
    S.eW + P.i = S.eY + P.k ∧ S.eG + P.j = S.eY + P.k) ∧
  (P.T = 2 * S'.eW + P.z.A ∧ P.T = 2 * S'.eG + P.z.B ∧ P.T + P.z.d1 = 48 + 2 * S'.g1 + P.z.c1 ∧ P.T + P.z.d2 = 48 + 2 * S'.g2 + P.z.c2 ∧
    P.T = S'.eV + P.cV ∧ P.T = S'.eO + P.cO ∧ 40 + P.T = S.eV + P.tV ∧ 40 + P.T = S.eO + P.tO ∧ 0 < S'.f1.e0 ∧ 0 < S'.f2.e0) ∧
  (P.t ≤ 60 ∧ 2 * S'.eY = P.t + S'.eV ∧ 40 + 2 * S'.eY = S.eE + 20 + P.g + 30) ∧
  2 * S.h1 + 40 + P.t1 + P.tE = 148 + S'.eE + P.u ∧ P.eN + P.tN + P.v = S'.eY + 33 + P.p ∧ P.eN + P.w = S.h2 + 80

/-- Step D0 and the closure of its tables. -/
noncomputable def bD0 (q : ℕ) (KT : T3) (S' S : St) (P : Par) : Bool :=
  fn P.kW fun kW => fn P.tW fun tW => fn P.kX fun kX => fn P.tX fun tX => fn P.kW' fun kW' => fn P.kG' fun kG' =>
  Nat.beq (sliceR q KT kW tW kX tX kW' kG' S'.n1 S'.n2 S'.W S'.G (dEnd q P.i P.j P.k S.W S.X S.G S.Y)) 1
/-- Step M. -/
noncomputable def bM (q : ℕ) (KT TS : T3) (K2 : List (List ℕ)) (S' S : St) (P : Par) : Bool :=
  fn P.cV fun cV => fn P.tV fun tV => fn P.cO fun cO => fn P.tO fun tO =>
  Nat.beq (mR q P.z cV tV cO tO KT TS K2 S'.f1 S'.f2 S'.W S'.X S'.V S'.O (mEnd q S.V S.O)) 1
/-- Step M2. -/
noncomputable def bM2 (q : ℕ) (SQ : T3) (TJ : List (List ℕ)) (S' S : St) (P : Par) : Bool :=
  cond (m2C q P.R P.pe P.np S'.Y S'.V) (cond (fitC q P.g P.R P.pe S.E S.e2 S.e1)
    (fn3 SQ fun SQ => fn2 TJ fun TJ => fn3 S'.Y fun Y => fn3 S'.V fun V => fn2 (binL q) fun bins => fn1 P.R fun R => fn1 P.pe fun pe => fn1 P.np fun np => fn P.t fun t =>
      m2R q bins TJ SQ R pe np (Nat.pow 2 t) Y V) false) false
/-- Step M1, same next leaf. -/
noncomputable def bM1S (q : ℕ) (KT : T3) (S' S : St) (P : Par) : Bool :=
  fn P.tE fun tE => fn P.t1 fun t1 => fn P.u fun u => m1S q tE t1 u KT S'.E S.n1
/-- Step M1, different next leaves, with the side conditions on `Yc` and on the families. -/
noncomputable def bM1D (q : ℕ) (KT : T3) (S' S : St) (P : Par) : Bool :=
  fn P.K fun K => cond (shpC q S'.Yc) (cond (monC q S'.Yc) (cond (cloC q K S'.Yc) (cond (domC q S'.Y S'.Yc) (cond (prdC q S.n2) (cond (cstC K S'.e2 S'.e1 P.ga S.n1 S.n2)
    (fn P.p fun p => fn P.v fun v => fn P.tN fun tN => fn P.w fun w => fn P.ga fun ga => Nat.beq (m1D q p v K tN w ga KT S'.Yc S.n2) 1) false) false) false) false) false) false

/-- **The kernel checks of one round** from `S'` (after it) to `S` (before it). -/
structure Chk (q : ℕ) (KT TS SQ : T3) (TJ K2 : List (List ℕ)) (S' S : St) (P : Par) : Prop where
  /-- The merge terms of step D0 are the families of step M1 one round later. -/
  fam : S.f1 = S'.n1 ∧ S.f2 = S'.n2 ∧ S.g1 = S'.h1 ∧ S.g2 = S'.h2
  sc : scl S' S P
  d0 : bD0 q KT S' S P = true
  mm : bM q KT TS K2 S' S P = true
  m2 : bM2 q SQ TJ S' S P = true
  m1S : bM1S q KT S' S P = true
  m1D : bM1D q KT S' S P = true

theorem dom_le {q : ℕ} {U V : T3} (h : domC q U V = true) (e : ℕ) {a b c : ℕ} (hq : a + b + c ≤ q) : tabQ U e a b c ≤ tabQ V e a b c := by
  have := Nat.le_of_ble_eq_true (allL_ok (allL_ok (allL_ok h (min a 8) (List.mem_range.mpr (by omega))) (a + b - min a 8)
    (List.mem_range.mpr (show a + b - min a 8 < q - min a 8 + 1 by omega))) c (List.mem_range.mpr (show c < q - min a 8 - (a + b - min a 8) + 1 by omega)))
  unfold tabQ at3'
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr this) (by positivity)

theorem sq_le {q i j k : ℕ} {W G Y : T3} (h : sqC q i j k W G Y = true) {eW eG eY : ℕ} (hW : eW + i = eY + k) (hG : eG + j = eY + k) {a b c : ℕ} (hq : a + b + c ≤ q) :
    tabQ W eW a b c ^ 2 + tabQ G eG a b c ^ 2 ≤ tabQ Y eY a b c ^ 2 := by
  unfold sqC at h
  simp only [fn_eq, fn1_eq] at h
  have := Nat.le_of_ble_eq_true (allL_ok (allL_ok (allL_ok h (min a 8) (List.mem_range.mpr (by omega))) (a + b - min a 8)
    (List.mem_range.mpr (show a + b - min a 8 < q - min a 8 + 1 by omega))) c (List.mem_range.mpr (show c < q - min a 8 - (a + b - min a 8) + 1 by omega)))
  change at3' W (min a 8) (a + b - min a 8) c * 2 ^ i * (at3' W (min a 8) (a + b - min a 8) c * 2 ^ i) + at3' G (min a 8) (a + b - min a 8) c * 2 ^ j *
    (at3' G (min a 8) (a + b - min a 8) c * 2 ^ j) ≤ at3' Y (min a 8) (a + b - min a 8) c * 2 ^ k * (at3' Y (min a 8) (a + b - min a 8) c * 2 ^ k) at this
  unfold tabQ
  generalize at3' W (min a 8) (a + b - min a 8) c = x at *
  generalize at3' G (min a 8) (a + b - min a 8) c = y at *
  generalize at3' Y (min a 8) (a + b - min a 8) c = z at *
  have t : ((x : ℚ) * 2 ^ i) ^ 2 + (y * 2 ^ j) ^ 2 ≤ (z * 2 ^ k) ^ 2 := by simp only [sq]; exact_mod_cast this
  have e : ∀ (x : ℚ) {e i : ℕ}, e + i = eY + k → x / 2 ^ e = x * 2 ^ i / 2 ^ (eY + k) := fun x e i h => by rw [← h, pow_add]; field_simp
  rw [e x hW, e y hG, e z rfl, div_pow, div_pow, div_pow, ← add_div]
  exact div_le_div_of_nonneg_right t (by positivity)

variable {I : Type} [Fintype I] [DecidableEq I]
theorem lqI {q : ℕ} (hI : Fintype.card I = q) (p : I → Owner) (t : Owner) : sA p t + sB p t + sH p t ≤ q := by rw [← card_L, ← hI]; exact card_le_univ _

/-- **One round of the whole certificate**: bounds after the round and the checks give the bounds before it, over the same integers. -/
theorem inv_step {Q q : ℕ} (hQ : q ≤ Q) (h28 : Q ≤ 28) {KT TS SQ : T3} {TJ K2 : List (List ℕ)} (L : Loc Q q KT TS SQ TJ K2) {S' S : St} {P : Par}
    (c : Chk q KT TS SQ TJ K2 S' S P) (hI : Fintype.card I = q) {Φ : (I → Owner) → Owner → Owner → ℚ} {Ψ : (I → Owner) → Owner → ℚ} (h : InvP q KT S' Φ Ψ) :
    InvP q KT S (pairRound Φ) (ownRound Φ Ψ) := by
  have hq := hQ.trans h28
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩, ⟨d1, d2, d3⟩, u1, u2, u3⟩ := c.sc
  have ne : ∀ {n : ℕ}, Nat.beq n 1 = true → n ≠ 0 := fun h => by rw [Nat.eq_of_beq_eq_true h]; exact one_ne_zero
  have nn : ∀ (V : T3) (e a b h : ℕ), 0 ≤ tabQ V e a b h := fun V e a b h => tabN_nn V e a b h
  have cd := c.d0
  have cm := c.mm
  have c2 := c.m2
  have cs := c.m1S
  have c1 := c.m1D
  unfold bD0 at cd
  unfold bM at cm
  unfold bM2 at c2
  unfold bM1S at cs
  unfold bM1D at c1
  simp only [fn_eq, fn1_eq, fn2_eq, fn3_eq] at cd cm c2 cs c1
  obtain ⟨W', X', G', e0, -, -, D⟩ := sliceR_sound hQ h28 L.kt L.lD a1 a2 a3 a4 a5 a6 (ne cd)
  have r0 := ne cd
  rw [e0] at r0
  obtain ⟨dW, r0⟩ := cond_ne r0
  obtain ⟨dX, r0⟩ := cond_ne r0
  obtain ⟨dG, r0⟩ := cond_ne r0
  obtain ⟨dY, -⟩ := cond_ne r0
  obtain ⟨D1, D2⟩ := D hI Φ h.dG h.m1
  obtain ⟨V', O', e1, M⟩ := mR_sound hQ hq L.kt L.mt L.l2 L.lT b9 b10 b1 b2 b3 b4 b5 b6 b7 b8 (ne cm)
  have r1 := ne cm
  rw [e1] at r1
  obtain ⟨dV, r1⟩ := cond_ne r1
  obtain ⟨dO, -⟩ := cond_ne r1
  obtain ⟨M1, M2⟩ := M hI Φ h.dM
  obtain ⟨t2, c2⟩ := cond_tt c2
  obtain ⟨fit, r2⟩ := cond_tt c2
  obtain ⟨KS, lS, lR⟩ := L.lS
  obtain ⟨sY, c1⟩ := cond_tt c1
  obtain ⟨mY, c1⟩ := cond_tt c1
  obtain ⟨cY, c1⟩ := cond_tt c1
  obtain ⟨oY, c1⟩ := cond_tt c1
  obtain ⟨cP, c1⟩ := cond_tt c1
  obtain ⟨cK, rD⟩ := cond_tt c1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c.fam.1, c.fam.2.1, c.fam.2.2.1, c.fam.2.2.2]
    exact d0_up hI (nn _ _) (nn _ _) (fun _ _ _ => dom_le dW _) (fun _ _ _ => dom_le dX _) D1
  · exact d0_up hI (nn _ _) (nn _ _) (fun _ _ _ => dom_le dW _) (fun _ _ _ => dom_le dG _) D2
  · intro p t t' ht
    refine (D2 p t t' ht).trans ?_
    have s := sq_le dY a7 a8 (lqI hI p t)
    have s' := sq_le dY a7 a8 (lqI hI p t')
    have := cs_list [()] (fun _ => tabQ G' S.eG (sA p t) (sB p t) (sH p t)) (fun _ => tabQ G' S.eG (sA p t') (sB p t') (sH p t')) (nn S.Y S.eY _ _ _) (nn S.Y S.eY _ _ _)
      (by simpa using s) (by simpa using s')
    simpa [d0B] using this
  · exact fun p t => (M1 h.mV p t).trans (dom_le dV _ (lqI hI p t))
  · exact fun p t => (M2 Ψ h.mO p t).trans (dom_le dO _ (lqI hI p t))
  · exact m2R_sound hQ hq L.sq L.lJ lS lR t2 fit d1 d2 d3 r2 hI h.dY h.mV
  · exact m1R_sound hQ hq L.kt L.lD sY mY cY oY cP cK cs (ne rD) u1 u2 u3 hI h.dY h.m2

/-- The invariant at round `r`, for a sequence of tables and the values `Φ r`, `Ψ r` before round `r`. -/
def Inv (q : ℕ) (KT : T3) (S : ℕ → St) (Φ : ℕ → (I → Owner) → Owner → Owner → ℚ) (Ψ : ℕ → (I → Owner) → Owner → ℚ) (r : ℕ) : Prop := InvP q KT (S r) (Φ r) (Ψ r)

theorem inv_r {Q q : ℕ} (hQ : q ≤ Q) (h28 : Q ≤ 28) {KT TS SQ : T3} {TJ K2 : List (List ℕ)} (L : Loc Q q KT TS SQ TJ K2) (hI : Fintype.card I = q)
    {S : ℕ → St} {P : ℕ → Par} {Φ : ℕ → (I → Owner) → Owner → Owner → ℚ} {Ψ : ℕ → (I → Owner) → Owner → ℚ} {r : ℕ}
    (eΦ : Φ r = pairRound (Φ (r + 1))) (eΨ : Ψ r = ownRound (Φ (r + 1)) (Ψ (r + 1))) (h : Inv q KT S Φ Ψ (r + 1)) (c : Chk q KT TS SQ TJ K2 (S (r + 1)) (S r) (P r)) :
    Inv q KT S Φ Ψ r := by
  unfold Inv
  rw [eΦ, eΨ]
  exact inv_step hQ h28 L c hI h
end P512S
