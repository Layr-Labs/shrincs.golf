import Mathlib.Tactic.LinearCombination
import ShrincsGolfCandidate.S2795.PairEC
import ShrincsGolfCandidate.S2795.PairR0Def
set_option debug.skipKernelTC true
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open P512S (hs agree1 dx L16 Wd0 Wd1 dig0 dig1 covZ0 covZ1 frZ0 frZ1 pz pz2 pz0 pz02)
open Finset
theorem lv_eq4 : ∀ x y : Lf, lv x y = 4 ↔ x = y := by decide
theorem xr_lv : ∀ l x y : Lf, lv (dx l x) (dx l y) = lv x y := by decide +kernel
noncomputable def prm (f : Lf → Lf) (h : ∀ x y, lv (f x) (f y) = lv x y) : Equiv.Perm Lf := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun x y e => (lv_eq4 x y).mp ((h x y).symm.trans ((lv_eq4 _ _).mpr e)))
def lk (T : List (List (Fin 16))) (e x : Lf) : Lf := (T.getD e.val []).getD x.val 0
def tA : List (List (Fin 16)) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15], [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 14, 15, 12, 13], [0, 1, 2, 3, 7, 6, 4, 5, 8, 9, 10, 11, 15, 14, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15], [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 14, 15, 12, 13], [0, 1, 2, 3, 7, 6, 4, 5, 8, 9, 10, 11, 15, 14, 12, 13]]
def rA (e : Lf) : Lf := [0, 1, 2, 2, 4, 4, 4, 4, 8, 9, 10, 10, 12, 12, 12, 12].getD e.val 0
theorem tA_ok : (∀ e x y, lv (lk tA e x) (lk tA e y) = lv x y) ∧ ∀ e, lk tA e 0 = 0 ∧ lk tA e (rA e) = e ∧ ∀ x, ((lk tA e x = 8 ∨ lk tA e x = dx e 8) ↔ (x = 8 ∨ x = dx (rA e) 8)) ∧ (lk tA e x = e ↔ x = rA e) := by decide +kernel
def tZ : List (List (Fin 16)) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11], [0, 1, 3, 2, 4, 5, 7, 6, 12, 13, 15, 14, 8, 9, 11, 10]]
def rZ (e : Lf) : Lf := [0, 1, 2, 2, 4, 5, 6, 6, 8, 9, 10, 10, 8, 9, 10, 10].getD e.val 0
theorem tZ_ok : (∀ e x y, lv (lk tZ e x) (lk tZ e y) = lv x y) ∧ ∀ e, lk tZ e 0 = 0 ∧ lk tZ e (rZ e) = e ∧
    ∀ x, (((lk tZ e x).val % 4 = 0 ∨ (lk tZ e x).val % 4 = e.val % 4) ↔ (x.val % 4 = 0 ∨ x.val % 4 = (rZ e).val % 4)) ∧ (lk tZ e x = e ↔ x = rZ e) ∧ (lk tZ e x = 0 ↔ x = 0) := by decide +kernel
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] [Nonempty V] {dg : V → ℕ → ℕ}
variable {Z : Type} [Fintype Z] [DecidableEq Z]
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open P512S (hs agree1 dx L16 Wd0 Wd1 dig0 dig1 covZ0 covZ1 frZ0 frZ1 pz pz2 pz0 pz02 Tb3 Tb4 wt)
open Finset
def D0 (v : Wd0) (k : ℕ) : ℕ := let t := P512S.WL0.getD v.val (0, 0, 0, 0); if k = 0 then t.1 else if k = 1 then t.2.1 else if k = 2 then t.2.2.1 else if k = 3 then t.2.2.2 else 0
def D1 (v : Wd1) (k : ℕ) : ℕ := let t := P512S.WL1.getD v.val (0, 0, 0, 0); if k = 0 then t.1 else if k = 1 then t.2.1 else if k = 2 then t.2.2.1 else if k = 3 then t.2.2.2 else 0
theorem dig0_eq (v : Wd0) (j : Fin 4) : dig0 v j = D0 v j.val := by fin_cases j <;> rfl
theorem dig1_eq (v : Wd1) (j : Fin 4) : dig1 v j = D1 v j.val := by fin_cases j <;> rfl
theorem card0 : Fintype.card Wd0 = 255 := Fintype.card_fin 255
theorem card1 : Fintype.card Wd1 = 255 := Fintype.card_fin 255
private theorem cd0_le : ∀ v : Wd0, ∀ k : Fin 4, D0 v k.val ≤ get 0 [5, 6, 8, 8] k.val := by decide +kernel
private theorem cd1_le : ∀ v : Wd1, ∀ k : Fin 4, D1 v k.val ≤ get 0 [6, 7, 7, 4] k.val := by decide +kernel
private def delta4 (NT : T4) (a b c d : ℕ) : ℤ :=
  (g4 NT (a+1) (b+1) (c+1) (d+1) : ℤ) - g4 NT (a+1) (b+1) (c+1) d
  - g4 NT (a+1) (b+1) c (d+1) + g4 NT (a+1) (b+1) c d
  - g4 NT (a+1) b (c+1) (d+1) + g4 NT (a+1) b (c+1) d
  + g4 NT (a+1) b c (d+1) - g4 NT (a+1) b c d
  - g4 NT a (b+1) (c+1) (d+1) + g4 NT a (b+1) (c+1) d
  + g4 NT a (b+1) c (d+1) - g4 NT a (b+1) c d
  + g4 NT a b (c+1) (d+1) - g4 NT a b (c+1) d
  - g4 NT a b c (d+1) + g4 NT a b c d
private def checkD (NT : T4) (a b c : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | d + 1 => checkD NT a b c L d && (delta4 NT a b c d == (L.countP (fun t => t.2.2.2 == d) : ℤ))
private def checkC (NT : T4) (a b D : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | c + 1 => checkC NT a b D L c && checkD NT a b c (L.filter (fun t => t.2.2.1 == c)) D
private def checkB (NT : T4) (a C D : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | b + 1 => checkB NT a C D L b && checkC NT a b D (L.filter (fun t => t.2.1 == b)) C
private def checkA (NT : T4) (B C D : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | a + 1 => checkA NT B C D L a && checkB NT a C D (L.filter (fun t => t.1 == a)) B
private def zeroFaces (NT : T4) (A B C D : ℕ) : Bool :=
  (List.range (B + 1)).all (fun b => (List.range (C + 1)).all (fun c => (List.range (D + 1)).all (fun d => g4 NT 0 b c d == 0))) &&
  (List.range (A + 1)).all (fun a => (List.range (C + 1)).all (fun c => (List.range (D + 1)).all (fun d => g4 NT a 0 c d == 0))) &&
  (List.range (A + 1)).all (fun a => (List.range (B + 1)).all (fun b => (List.range (D + 1)).all (fun d => g4 NT a b 0 d == 0))) &&
  (List.range (A + 1)).all (fun a => (List.range (B + 1)).all (fun b => (List.range (C + 1)).all (fun c => g4 NT a b c 0 == 0)))
private theorem checkD_ok {NT : T4} {a b c : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)} :
    ∀ {D}, checkD NT a b c L D = true → ∀ d < D, delta4 NT a b c d = (L.countP (fun t => t.2.2.2 == d) : ℤ)
  | 0, _, _, hd => absurd hd (Nat.not_lt_zero _)
  | D + 1, h, d, hd => by
    simp only [checkD, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
    · exact checkD_ok h.1 d hlt
    · exact h.2
private theorem checkC_ok {NT : T4} {a b D : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)} :
    ∀ {C}, checkC NT a b D L C = true → ∀ c < C, ∀ d < D,
      delta4 NT a b c d = (L.countP (fun t => (t.2.2.1 == c) && (t.2.2.2 == d)) : ℤ)
  | 0, _, _, hc, _, _ => absurd hc (Nat.not_lt_zero _)
  | C + 1, h, c, hc, d, hd => by
    simp only [checkC, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
    · exact checkC_ok h.1 c hlt d hd
    · rw [checkD_ok h.2 d hd, List.countP_filter]
      congr 2; ext t; exact Bool.and_comm _ _
private theorem checkB_ok {NT : T4} {a C D : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)} :
    ∀ {B}, checkB NT a C D L B = true → ∀ b < B, ∀ c < C, ∀ d < D,
      delta4 NT a b c d = (L.countP (fun t => (t.2.1 == b) && (t.2.2.1 == c) && (t.2.2.2 == d)) : ℤ)
  | 0, _, _, hb, _, _, _, _ => absurd hb (Nat.not_lt_zero _)
  | B + 1, h, b, hb, c, hc, d, hd => by
    simp only [checkB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact checkB_ok h.1 b hlt c hc d hd
    · rw [checkC_ok h.2 c hc d hd, List.countP_filter]
      congr 2; ext t; cases (t.2.1 == b) <;> cases (t.2.2.1 == c) <;> cases (t.2.2.2 == d) <;> rfl
private theorem checkA_ok {NT : T4} {B C D : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)} :
    ∀ {A}, checkA NT B C D L A = true → ∀ a < A, ∀ b < B, ∀ c < C, ∀ d < D,
      delta4 NT a b c d = (L.countP (fun t => (t.1 == a) && (t.2.1 == b) && (t.2.2.1 == c) && (t.2.2.2 == d)) : ℤ)
  | 0, _, _, ha, _, _, _, _, _, _ => absurd ha (Nat.not_lt_zero _)
  | A + 1, h, a, ha, b, hb, c, hc, d, hd => by
    simp only [checkA, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
    · exact checkA_ok h.1 a hlt b hb c hc d hd
    · rw [checkB_ok h.2 b hb c hc d hd, List.countP_filter]
      congr 2; ext t; cases (t.1 == a) <;> cases (t.2.1 == b) <;> cases (t.2.2.1 == c) <;> cases (t.2.2.2 == d) <;> rfl
private def cntBox (L : List (ℕ × ℕ × ℕ × ℕ)) (a b c d : ℕ) : ℕ :=
  L.countP (fun t => decide (t.1 < a ∧ t.2.1 < b ∧ t.2.2.1 < c ∧ t.2.2.2 < d))
private theorem delta4_cntBox (L : List (ℕ × ℕ × ℕ × ℕ)) (a b c d : ℕ) :
    (cntBox L (a+1) (b+1) (c+1) (d+1) : ℤ) - cntBox L (a+1) (b+1) (c+1) d
    - cntBox L (a+1) (b+1) c (d+1) + cntBox L (a+1) (b+1) c d
    - cntBox L (a+1) b (c+1) (d+1) + cntBox L (a+1) b (c+1) d
    + cntBox L (a+1) b c (d+1) - cntBox L (a+1) b c d
    - cntBox L a (b+1) (c+1) (d+1) + cntBox L a (b+1) (c+1) d
    + cntBox L a (b+1) c (d+1) - cntBox L a (b+1) c d
    + cntBox L a b (c+1) (d+1) - cntBox L a b (c+1) d
    - cntBox L a b c (d+1) + cntBox L a b c d =
    (L.countP (fun t => (t.1 == a) && (t.2.1 == b) && (t.2.2.1 == c) && (t.2.2.2 == d)) : ℤ) := by
  induction L with
  | nil => simp [cntBox]
  | cons t ts ih =>
    simp only [cntBox, List.countP_cons, decide_eq_true_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at ih ⊢
    have h1 : ∀ (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s],
        (if p ∧ q ∧ r ∧ s then (1 : ℤ) else 0) =
        (if p then (1 : ℤ) else 0) * (if q then 1 else 0) * (if r then 1 else 0) * (if s then 1 else 0) :=
      fun p q r s _ _ _ _ => by by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;> simp [hp, hq, hr, hs]
    have hstep : ∀ x y : ℕ, ((if x < y + 1 then (1 : ℤ) else 0) - (if x < y then 1 else 0)) = if x = y then 1 else 0 := fun x y => by
      split_ifs <;> omega
    have hfac :
      ((if t.1 < a+1 then (1:ℤ) else 0) - (if t.1 < a then 1 else 0)) *
      ((if t.2.1 < b+1 then (1:ℤ) else 0) - (if t.2.1 < b then 1 else 0)) *
      ((if t.2.2.1 < c+1 then (1:ℤ) else 0) - (if t.2.2.1 < c then 1 else 0)) *
      ((if t.2.2.2 < d+1 then (1:ℤ) else 0) - (if t.2.2.2 < d then 1 else 0)) =
      (if ((t.1 == a) && (t.2.1 == b) && (t.2.2.1 == c) && (t.2.2.2 == d)) = true then (1 : ℤ) else 0) := by
      rw [hstep, hstep, hstep, hstep]
      simp only [Bool.and_eq_true, beq_iff_eq]
      by_cases h1 : t.1 = a <;> by_cases h2 : t.2.1 = b <;> by_cases h3 : t.2.2.1 = c <;> by_cases h4 : t.2.2.2 = d <;> simp [h1, h2, h3, h4]
    simp only [h1]
    linarith [hfac]
private theorem g4_eq_cntBox {NT : T4} {A B C D : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)}
    (hz : zeroFaces NT A B C D = true) (hA : checkA NT B C D L A = true) :
    ∀ a ≤ A, ∀ b ≤ B, ∀ c ≤ C, ∀ d ≤ D, g4 NT a b c d = cntBox L a b c d := by
  simp only [zeroFaces, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hz
  obtain ⟨⟨⟨hz0, hz1⟩, hz2⟩, hz3⟩ := hz
  have hD := checkA_ok hA
  intro a ha
  induction a with
  | zero =>
    intro b hb c hc d hd
    rw [hz0 b (Nat.lt_succ_of_le hb) c (Nat.lt_succ_of_le hc) d (Nat.lt_succ_of_le hd)]
    simp [cntBox]
  | succ a iha =>
    intro b hb
    induction b with
    | zero =>
      intro c hc d hd
      rw [hz1 (a+1) (Nat.lt_succ_of_le ha) c (Nat.lt_succ_of_le hc) d (Nat.lt_succ_of_le hd)]
      simp [cntBox]
    | succ b ihb =>
      intro c hc
      induction c with
      | zero =>
        intro d hd
        rw [hz2 (a+1) (Nat.lt_succ_of_le ha) (b+1) (Nat.lt_succ_of_le hb) d (Nat.lt_succ_of_le hd)]
        simp [cntBox]
      | succ c ihc =>
        intro d hd
        induction d with
        | zero =>
          rw [hz3 (a+1) (Nat.lt_succ_of_le ha) (b+1) (Nat.lt_succ_of_le hb) (c+1) (Nat.lt_succ_of_le hc)]
          simp [cntBox]
        | succ d ihd =>
          have e0 := iha (Nat.le_of_succ_le ha) (b+1) hb (c+1) hc (d+1) hd
          have e1 := iha (Nat.le_of_succ_le ha) (b+1) hb (c+1) hc d (Nat.le_of_succ_le hd)
          have e2 := iha (Nat.le_of_succ_le ha) (b+1) hb c (Nat.le_of_succ_le hc) (d+1) hd
          have e3 := iha (Nat.le_of_succ_le ha) (b+1) hb c (Nat.le_of_succ_le hc) d (Nat.le_of_succ_le hd)
          have e4 := iha (Nat.le_of_succ_le ha) b (Nat.le_of_succ_le hb) (c+1) hc (d+1) hd
          have e5 := iha (Nat.le_of_succ_le ha) b (Nat.le_of_succ_le hb) (c+1) hc d (Nat.le_of_succ_le hd)
          have e6 := iha (Nat.le_of_succ_le ha) b (Nat.le_of_succ_le hb) c (Nat.le_of_succ_le hc) (d+1) hd
          have e7 := iha (Nat.le_of_succ_le ha) b (Nat.le_of_succ_le hb) c (Nat.le_of_succ_le hc) d (Nat.le_of_succ_le hd)
          have e8 := ihb (Nat.le_of_succ_le hb) (c+1) hc (d+1) hd
          have e9 := ihb (Nat.le_of_succ_le hb) (c+1) hc d (Nat.le_of_succ_le hd)
          have e10 := ihb (Nat.le_of_succ_le hb) c (Nat.le_of_succ_le hc) (d+1) hd
          have e11 := ihb (Nat.le_of_succ_le hb) c (Nat.le_of_succ_le hc) d (Nat.le_of_succ_le hd)
          have e12 := ihc (Nat.le_of_succ_le hc) (d+1) hd
          have e13 := ihc (Nat.le_of_succ_le hc) d (Nat.le_of_succ_le hd)
          have e14 := ihd (Nat.le_of_succ_le hd)
          have hdel := hD a ha b hb c hc d hd
          have hbox := delta4_cntBox L a b c d
          unfold delta4 at hdel
          omega
private theorem card_filter_eq_cntBox {L : List (ℕ × ℕ × ℕ × ℕ)} (hL : L.length = 255) (a b c d : ℕ) :
    (Finset.univ.filter fun w : Fin 255 =>
      let t := L.getD w.val (0, 0, 0, 0); t.1 < a ∧ t.2.1 < b ∧ t.2.2.1 < c ∧ t.2.2.2 < d).card =
    cntBox L a b c d := by
  unfold cntBox
  rw [Finset.card_filter, Fin.sum_univ_def, List.countP_eq_length_filter]
  have h1 : ∀ l : List (ℕ × ℕ × ℕ × ℕ),
      (List.finRange l.length |>.map (fun w => if (l.getD w.val (0,0,0,0)).1 < a ∧ (l.getD w.val (0,0,0,0)).2.1 < b ∧ (l.getD w.val (0,0,0,0)).2.2.1 < c ∧ (l.getD w.val (0,0,0,0)).2.2.2 < d then 1 else 0)).sum =
      (l.filter fun t => decide (t.1 < a ∧ t.2.1 < b ∧ t.2.2.1 < c ∧ t.2.2.2 < d)).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      simp only [Function.comp_def, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, List.filter_cons]
      rw [ih]
      by_cases h : x.1 < a ∧ x.2.1 < b ∧ x.2.2.1 < c ∧ x.2.2.2 < d <;> simp [h, Nat.add_comm]
  have h2 := h1 L
  generalize hn : L.length = n at h2
  rw [hL] at hn; subst hn
  exact h2
private theorem cd0_zero : zeroFaces N0 6 7 9 9 = true := by decide +kernel
private theorem cd0_chk : checkA N0 7 9 9 P512S.WL0 6 = true := by decide +kernel
private theorem cd1_zero : zeroFaces N1 7 8 8 5 = true := by decide +kernel
private theorem cd1_chk : checkA N1 8 8 5 P512S.WL1 7 = true := by decide +kernel
private theorem wl0_len : P512S.WL0.length = 255 := by decide
private theorem wl1_len : P512S.WL1.length = 255 := by decide
private theorem cd0_N : ∀ a : Fin 7, ∀ b : Fin 8, ∀ c : Fin 10, ∀ d : Fin 10,
    g4 N0 a.val b.val c.val d.val = (Finset.univ.filter fun w : Wd0 => D0 w 0 < a.val ∧ D0 w 1 < b.val ∧ D0 w 2 < c.val ∧ D0 w 3 < d.val).card := fun a b c d => by
  rw [g4_eq_cntBox cd0_zero cd0_chk a.val (by omega) b.val (by omega) c.val (by omega) d.val (by omega)]
  exact (card_filter_eq_cntBox wl0_len a.val b.val c.val d.val).symm
private theorem cd1_N : ∀ a : Fin 8, ∀ b : Fin 9, ∀ c : Fin 9, ∀ d : Fin 6,
    g4 N1 a.val b.val c.val d.val = (Finset.univ.filter fun w : Wd1 => D1 w 0 < a.val ∧ D1 w 1 < b.val ∧ D1 w 2 < c.val ∧ D1 w 3 < d.val).card := fun a b c d => by
  rw [g4_eq_cntBox cd1_zero cd1_chk a.val (by omega) b.val (by omega) c.val (by omega) d.val (by omega)]
  exact (card_filter_eq_cntBox wl1_len a.val b.val c.val d.val).symm
private theorem nn_card {V : Type} [Fintype V] (dg : V → ℕ → ℕ) (t : ℕ → ℕ) :
    ((Finset.univ.filter fun w : V => dg w 0 < t 0 ∧ dg w 1 < t 1 ∧ dg w 2 < t 2 ∧ dg w 3 < t 3).card : ℤ) = NN dg t := by
  unfold NN; rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  have hiff : (dg w 0 < t 0 ∧ dg w 1 < t 1 ∧ dg w 2 < t 2 ∧ dg w 3 < t 3) ↔ ∀ k < 4, dg w k < t k := by
    constructor
    · intro h k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
    · intro h; exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)⟩
  by_cases h : dg w 0 < t 0 ∧ dg w 1 < t 1 ∧ dg w 2 < t 2 ∧ dg w 3 < t 3
  · rw [if_pos h, ind_t (hiff.mp h)]
  · rw [if_neg h, ind_f (fun h' => h (hiff.mpr h'))]
theorem cd0 : CdOk D0 [5, 6, 8, 8] N0 where
  le v k hk := cd0_le v ⟨k, hk⟩
  N t ht := by
    have h0 : t 0 < 7 := Nat.lt_succ_of_le (ht 0 (by norm_num))
    have h1 : t 1 < 8 := Nat.lt_succ_of_le (ht 1 (by norm_num))
    have h2 : t 2 < 10 := Nat.lt_succ_of_le (ht 2 (by norm_num))
    have h3 : t 3 < 10 := Nat.lt_succ_of_le (ht 3 (by norm_num))
    rw [cd0_N ⟨t 0, h0⟩ ⟨t 1, h1⟩ ⟨t 2, h2⟩ ⟨t 3, h3⟩]; exact nn_card D0 t
theorem cd1 : CdOk D1 [6, 7, 7, 4] N1 where
  le v k hk := cd1_le v ⟨k, hk⟩
  N t ht := by
    have h0 : t 0 < 8 := Nat.lt_succ_of_le (ht 0 (by norm_num))
    have h1 : t 1 < 9 := Nat.lt_succ_of_le (ht 1 (by norm_num))
    have h2 : t 2 < 9 := Nat.lt_succ_of_le (ht 2 (by norm_num))
    have h3 : t 3 < 6 := Nat.lt_succ_of_le (ht 3 (by norm_num))
    rw [cd1_N ⟨t 0, h0⟩ ⟨t 1, h1⟩ ⟨t 2, h2⟩ ⟨t 3, h3⟩]; exact nn_card D1 t
instance : Nonempty Wd0 := Fintype.card_pos_iff.mp (by rw [card0]; norm_num)
instance : Nonempty Wd1 := Fintype.card_pos_iff.mp (by rw [card1]; norm_num)
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]
variable {V : Type} [Fintype V] [Nonempty V] {dg : V → ℕ → ℕ}
noncomputable def sg (f : Lf → Lf) (h : ∀ x y, lv (f x) (f y) = lv x y) (l : Lf) : Equiv.Perm Lf := prm (fun x => dx l (f x)) fun x y => by rw [xr_lv, h]
noncomputable def sA (e l : Lf) : Equiv.Perm Lf := sg (lk tA e) (tA_ok.1 e) l
noncomputable def sZ (e l : Lf) : Equiv.Perm Lf := sg (lk tZ e) (tZ_ok.1 e) l
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
noncomputable def c1 (dg : V → ℕ → ℕ) (M : Finset Z) (l : Lf) (r : Z → Lf) : ℤ := ∑ w, ∑ v : M → V, ind (cov dg M (dg w) l r v)
def nfl (U : Finset ℕ) (r : Z → Lf) : Prop := ∀ j ∈ U, ¬ ∀ x ∈ Dk 0 j, ∃ i, r i = x
noncomputable def bt (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (M : Finset Z) (K : Finset ℕ) (r : Z → Lf) : ℤ := ∑ w, ∏ i : M, nv dg c (thr c K (dg w)) (lv 0 (r i))
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
local notation "vf" => get (0 : ℕ)
def mulL (k : ℕ) : ℕ → List (List ℕ) := Nat.rec (motive := fun _ => ℕ → List (List ℕ)) (fun a => cond (Nat.beq a 0) [[1]] [])
  (fun _ ih a => fm (fun i => mp (fun r => Nat.mul (ch a i) (get 0 r 0) :: i :: List.tail r) (ih (Nat.sub a i))) (List.range (Nat.succ a))) k
def pwL (x : List ℕ) : List ℕ → ℕ := List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 1) (fun x _ ih p => Nat.mul (Nat.pow x (get 0 p 0)) (ih (List.tail p))) x
def sI (i : ℕ) : List ℕ := get [] (sbs (List.range 4)) i
def bet (G : List (List (List ℕ))) (p : List ℕ) (i : ℕ) : ℕ := cond (Nat.beq (an (fun k => get 0 p k) (sI i) 0) 0) (an (fun g => Nat.mul (get 0 g 0) (pwL (List.tail g) p)) (get [] G i) 0) 0
def uix (i j : ℕ) : ℕ := Nat.add (Nat.mul 16 (Nat.mod (Nat.add (lnL (sI i)) (lnL (sI j))) 2)) (Nat.lor i j)
def PRg : List (List (List ℕ)) := tab 32 fun u => fm (fun i => fm (fun j => cond (Nat.beq (uix i j) u) [[i, j]] []) (List.range 16)) (List.range 16)
def BEg (G : List (List (List ℕ))) (a : ℕ) : List (List (List ℕ)) := mp (fun r => [r, fL (List.tail r) fun p => tab 16 (bet G p)]) (mulL 5 a)
def prB (b : List ℕ) (l : List (List ℕ)) : ℕ := an (fun ij => Nat.mul (get 0 b (get 0 ij 0)) (get 0 b (get 0 ij 1))) l 0
def DLa (PR be : List (List (List ℕ))) : List (List (List ℕ)) := tab 32 fun u => fm (fun t => fN (Nat.mul (get 0 (get [] t 0) 0) (prB (get [] t 1) (get [] PR u))) fun n => cond (Nat.beq n 0) [] [n :: List.tail (get [] t 0)]) be
def DLg (A : ℕ) (PR G : List (List (List ℕ))) : T4 := tab A fun a => fL3 (BEg G a) (DLa PR)
def oS (A : ℕ) (S : List ℕ) (D : T4) (u : ℕ) : List ℕ := tab A fun a => an (fun g => Nat.mul (get 0 g 0) (pwL S (List.tail g))) (get [] (get [] D a) u) 0
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
local notation "vf" => get (0 : ℕ)
def uE (n : ℕ) (U : List ℕ) (d : ℕ) : List ℕ := prL n (mp (fun x => fN (get 0 U x) fun w => cond (Nat.beq w 0) (onL n) (u1 n w)) (dkL 0 d))
def olv (d : ℕ) : List ℕ := fm (fun k => cond (Nat.beq k d) [] [k]) (List.range 4)
def rL (n : ℕ) (U : List ℕ) (d : ℕ) (As : List ℕ) : List ℕ := prL n (mp (fun k => cL n U As 0 k) (olv d))
def kyS (A n : ℕ) (W U : List ℕ) (d : ℕ) (D : T4) : List (List (List ℕ)) := fL (swL W 0) fun S => fL (aL n U 0 d) fun a' => fL (uE n U d) fun u' => fL (sbL n a' u') fun v' =>
  fm (fun i => fL (sI i) fun As => fL (rL n U d As) fun R => fm (fun s => fL (oS A S D (Nat.add (Nat.mul 16 s) i)) fun o =>
    cond (memb As d) [kyC s 0 o (bcP n R v'), kyC s 1 o (bcP n R u')] [kyC s 0 o (bcP n R a')]) (List.range 2)) (List.range 16)
section
attribute [local instance 10] Classical.propDecidable
variable {W U : List ℕ} {e : Lf} (he : e ≠ 0) (hU : ∀ x : Lf, x ≠ 0 → x ≠ e → wf U x = wf W x) (Ue : wf U e = 0) (pU : ∀ x : Lf, x ≠ 0 → x ≠ e → wf U x ≠ 0)
noncomputable def uQ (U : List ℕ) (e : Lf) : ℤ[X] := uP (wf U) ((Dk 0 (lv 0 e)).erase e)
include he hU Ue pU
noncomputable def rQ (U : List ℕ) (d : ℕ) (K : Finset ℕ) : ℤ[X] := ∏ k ∈ (range 4).erase d, if k ∈ K then aP (wf U) (Dk 0 k) - uP (wf U) (Dk 0 k) else aP (wf U) (Dk 0 k)
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
end
def chS (A n q c B P Q : ℕ) (W : List ℕ) (e d : ℕ) (D : T4) (T : List (List ℕ)) : Bool := fN (Nat.pow B 29) fun R => fN (Nat.pow P 29) fun S => fL (mk W e R B) fun W' => fL (mk W e 0 0) fun U =>
  cond (cond (al (fun x => Nat.ble 1 (get 0 W x)) (List.range 16)) (ok0 (Nat.mul 2 A) c q B e W) false) (cond (fL3 (kyS A n W' U d D) fun K => fL (msW W' e) fun ms => al (fun a => fL (rowT (cc n q a) a ms K) fun l => al (fun b => fN (Nat.mul (Nat.pow c (Nat.add (Nat.mul 2 a) 2)) (Nat.pow 16384 (Nat.add a b))) fun D => fN (get 0 l b) fun N =>
    ck2 B P D R S (Nat.add a b) Q N (get 0 (get [] T a) b)) (cols n q a)) (List.range A))
    (al (fun s => fN (Nat.pow 16384 s) fun D => fN (Nat.pow (sm W') s) fun N => ck2 B P D R S s Q N (get 0 (get [] T A) s)) (List.range (Nat.succ q))) false) false
def gnS (A n q c B P Q : ℕ) (W : List ℕ) (e d : ℕ) (D : T4) : List (List ℕ) :=
  let R := B ^ 29; let S := P ^ 29; let W' := mk W e R B; let K := kyS A n W' (mk W e 0 0) d D; let ms := msW W' e
  ((List.range A).map fun a => let l := rowT (cc n q a) a ms K; (cols n q a).map fun b => pk2 B P (c ^ (2 * a + 2) * 16384 ^ (a + b)) R S (a + b + 1) Q (get 0 l b)) ++ [(List.range (q + 1)).map fun s => pk2 B P (16384 ^ s) R S (s + 1) Q (sm W' ^ s)]
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
def av (B : Finset Lf) (r : Z → Lf) : Prop := ∀ i, r i ∉ B
noncomputable def PB (U : Finset ℕ) (j : ℕ) : Finset (Finset Lf) := if j ∈ U then (Dk 0 j).powerset.erase ∅ else {∅}
noncomputable def sgB (U : Finset ℕ) (j : ℕ) (B : Finset Lf) : ℤ := if j ∈ U then (-1) ^ (B.card + 1) else 1
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
local notation "vf" => get (0 : ℕ)
def insJ (p n w : ℕ) (L : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [[p, n, w]]
  (fun r l ih => cond (cond (Nat.beq (get 0 r 0) p) (Nat.beq (get 0 r 2) w) false) ([p, Nat.add (get 0 r 1) n, w] :: l) (r :: ih)) L
def stJ (w : ℕ) (L : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) (insJ 0 1 w L)
  (fun r _ ih => fLL ih fun h => fN (Nat.sub 1 (get 0 r 0)) fun p => fN (Nat.add (get 0 r 2) w) fun s => insJ p (get 0 r 1) s h) L
def lvJ (W : List ℕ) (j : ℕ) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [] (fun x _ ih => fLL ih fun h => fN (get 0 W x) fun w => stJ w h) (dkL 0 j)
noncomputable def vlJ (L : List (List ℕ)) (φ : ℕ → ℤ) : ℤ := (L.map fun r => (-1) ^ vf r 0 * ((vf r 1 : ℤ) * φ (vf r 2))).sum
def p2J (L : List (List ℕ)) : Prop := ∀ r ∈ L, vf r 0 < 2
section
attribute [local instance 10] Classical.propDecidable
def LXJ (W As : List ℕ) (j : ℕ) : List (List ℕ) := cond (memb As j) (lvJ W j) [[0, 1, 0]]
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
local notation "vf" => get (0 : ℕ)
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
def xS (S s : List ℕ) (k : ℕ) : ℤ := ((vf S k - vf s k : ℕ) : ℤ)
noncomputable def gS (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (S s : List ℕ) (a : ℕ) (K : Finset ℕ) : ℤ := ∑ w, (∑ k ∈ range 5, nv dg c (thr c K (dg w)) k * xS S s k) ^ a
noncomputable def psJ (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (S : List ℕ) (a a' b : ℕ) (K L : Finset ℕ) (s : List ℕ) : ℤ := gS dg c S s a K * gS dg c S s a' L * (∑ k ∈ range 5, xS S s k) ^ b
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
local notation "vf" => get (0 : ℕ)
def CBJ (W As : List ℕ) : List (List ℕ) := fLL (LXJ W As 0) fun l0 => fLL (LXJ W As 1) fun l1 => fLL (LXJ W As 2) fun l2 => fLL (LXJ W As 3) fun l3 =>
  fm (fun r0 => fm (fun r1 => fm (fun r2 => mp (fun r3 => [Nat.add (Nat.add (Nat.add (get 0 r0 0) (get 0 r1 0)) (get 0 r2 0)) (get 0 r3 0),
    Nat.mul (Nat.mul (Nat.mul (get 0 r0 1) (get 0 r1 1)) (get 0 r2 1)) (get 0 r3 1), get 0 r0 2, get 0 r1 2, get 0 r2 2, get 0 r3 2]) l3) l2) l1) l0
def adP (φ : ℕ) (acc : List ℕ) : ℕ → List ℕ := List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun x _ ih p => Nat.add x p :: fN (Nat.mul p φ) ih) acc
def dtF (s : List ℕ) : List ℕ → ℕ := List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0) (fun x _ ih l => Nat.add (Nat.mul (get 0 l 0) x) (ih (List.tail l))) s
def owF (A : ℕ) (s : List ℕ) (g : List (List ℕ)) : List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc) (fun c _ ih acc => fN (dtF s (List.tail c)) fun φ => fN (get 0 c 0) fun n => fL (adP φ acc n) ih) g (tab A fun _ => 0)
def gJ (A : ℕ) (G : List (List (List ℕ))) (S : List ℕ) (U : ℕ) (r : List ℕ) (i : ℕ) : List ℕ := cond (Nat.beq (Nat.lor i U) U)
  (fL (tab 5 fun k => cond (memb (sI i) k) 0 (Nat.sub (get 0 S k) (get 0 (List.tail (List.tail r)) k))) fun s => owF A s (get [] G i)) []
def tJ (A : ℕ) (G : List (List (List ℕ))) (S : List ℕ) (U : ℕ) (r : List ℕ) : List (List ℕ) := fL r fun r =>
  [get 0 r 0, get 0 r 1, an (fun k => Nat.sub (get 0 S k) (get 0 (List.tail (List.tail r)) k)) (List.range 5) 0, U] :: tab 16 (gJ A G S U r)
def KJ (A : ℕ) (G : List (List (List ℕ))) (W : List ℕ) : List (List (List ℕ)) := fL (swL W 0) fun S => fm (fun U => mp (tJ A G S U) (fL (sI U) fun As => CBJ W As)) (List.range 16)
def lJ (PR K : List (List (List ℕ))) (a a' s : ℕ) : List (List ℕ) := mp (fun t => fL (get [] t 0) fun h =>
  [Nat.mul (get 0 h 1) (an (fun ij => Nat.mul (get 0 (get [] t (Nat.succ (get 0 ij 0))) a) (get 0 (get [] t (Nat.succ (get 0 ij 1))) a')) (get [] PR (Nat.add (Nat.mul 16 (Nat.mod (Nat.add s (get 0 h 0)) 2)) (get 0 h 3))) 0), get 0 h 2]) K
def vJ (l : List (List ℕ)) (b : ℕ) : ℕ := an (fun t => Nat.mul (get 0 t 0) (Nat.pow (get 0 t 1) b)) l 0
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
end
def PIg : List (List (List ℕ)) := tab 32 fun u => tab 16 fun j => fm (fun i => cond (Nat.beq (uix i j) u) [i] []) (List.range 16)
def zdJ (q : List ℕ) : List ℕ → ℕ → ℕ := List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ acc => acc) (fun x _ ih g acc => fN (Nat.add acc (Nat.mul x (get 0 g 0))) (ih (List.tail g))) q
def sbU (U : ℕ) : List ℕ := fm (fun j => cond (Nat.beq (Nat.lor j U) U) [j] []) (List.range 16)
def prJ (A : ℕ) (PI : List (List (List ℕ))) (t : List (List ℕ)) : List (List ℕ) := fL (get [] t 0) fun h => fL (sbU (get 0 h 3)) fun J => [get 0 h 2] :: app
  (fm (fun s => fLL (get [] PI (Nat.add (Nat.mul 16 (Nat.mod (Nat.add s (get 0 h 0)) 2)) (get 0 h 3))) fun P => tab A fun a => fL (mp (fun l => get 0 l a) (List.tail t)) fun g => mp (fun j => Nat.mul (get 0 h 1) (an (get 0 g) (get [] P j) 0)) J) (List.range 2))
  (tab A fun a => mp (fun j => get 0 (get [] t (Nat.succ j)) a) J)
def inG (t : List (List ℕ)) (L : T4) : T4 := List.rec (motive := fun _ => T4) [[[get [] t 0], t]]
  (fun g l ih => cond (Nat.beq (get 0 (get [] (get [] g 0) 0) 0) (get 0 (get [] t 0) 0)) ((get [] g 0 :: t :: List.tail g) :: l) (g :: ih)) L
def GPJ (K : List (List (List ℕ))) : T4 := List.rec (motive := fun _ => T4) [] (fun t _ ih => inG t ih) K
def lF (A : ℕ) (Γ : T4) (a a' s : ℕ) : List (List ℕ) := mp (fun g => [an (fun t => zdJ (get [] t (Nat.succ (Nat.add (Nat.mul A s) a))) (get [] t (Nat.succ (Nat.add (Nat.mul A 2) a'))) 0) (List.tail g) 0, get 0 (get [] (get [] g 0) 0) 0]) Γ
noncomputable def gvJ (Γ : T4) (f : List (List ℕ) → ℕ) (b : ℕ) : ℕ := (Γ.map fun g => (g.tail.map f).sum * vf (get [] (get [] g 0) 0) 0 ^ b).sum
def f4 {β : Type} (l : T4) : (T4 → β) → β :=
  List.rec (motive := fun _ => (T4 → β) → β) (fun k => k []) (fun a _ ih k => fL3 a fun a => ih fun l => k (a :: l)) l
def chJ (As : List ℕ) (A n q c B P Q : ℕ) (W : List ℕ) (PI G : List (List (List ℕ))) (T : List (List (List ℕ))) : Bool := fL (mk W 16 B 1) fun W' => cond (ok0 (Nat.mul 2 A) c q B 0 W)
  (fL3 (KJ A G W') fun K => fL3 (mp (prJ A PI) K) fun K => f4 (GPJ K) fun Γ => al (fun a => al (fun a' => fLL (lF A Γ a a' 0) fun l0 => fLL (lF A Γ a a' 1) fun l1 => al (fun b => fN (Nat.sub (vJ l0 b) (vJ l1 b)) fun N => fN (Nat.mul (Nat.pow c (Nat.add (Nat.add a a') 2)) (Nat.pow 16384 (Nat.add (Nat.add a a') b))) fun D =>
    ck1 B P D (Nat.succ (Nat.add (Nat.add a a') b)) Q N (get 0 (get [] (get [] T a) a') b)) (cols n q (Nat.add a a'))) (List.range (Nat.succ a))) As) false
def gnJ (A n q c B P Q : ℕ) (W : List ℕ) (PI G : List (List (List ℕ))) : List (List (List ℕ)) :=
  let W' := mk W 16 B 1; let Γ := GPJ (mp (prJ A PI) (KJ A G W'))
  (List.range A).map fun a => (List.range (a + 1)).map fun a' => let l0 := lF A Γ a a' 0; let l1 := lF A Γ a a' 1; (cols n q (a + a')).map fun b => pk1 B P (c ^ (a + a' + 2) * 16384 ^ (a + a' + b)) (a + a' + b + 1) Q (vJ l0 b - vJ l1 b)
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
local notation "vf" => get (0 : ℕ)
def KU (A : ℕ) (G : List (List (List ℕ))) (W S : List ℕ) (U : ℕ) : List (List (List ℕ)) := mp (tJ A G S U) (fL (sI U) fun As => CBJ W As)
def exJ (A B : ℕ) (PI G : List (List (List ℕ))) (W : List ℕ) (U : ℕ) : T4 := fL (mk W 16 B 1) fun W => fL (swL W 0) fun S => fL3 (KU A G W S U) fun K => fL3 (mp (prJ A PI) K) fun K => f4 (GPJ K) fun Γ =>
  tab A fun a => tab (Nat.mul 2 (Nat.succ a)) fun m => lF A Γ a (Nat.div m 2) (Nat.mod m 2)
def vX (XX : List T4) (a a' s b : ℕ) : ℕ := an (fun X => vJ (get [] (get [] X a) (Nat.add (Nat.mul 2 a') s)) b) XX 0
def chX (A n q c B P Q : ℕ) (W : List ℕ) (XX : List T4) (T : List (List (List ℕ))) : Bool := cond (ok0 (Nat.mul 2 A) c q B 0 W)
  (al (fun a => al (fun a' => al (fun b => fN (Nat.sub (vX XX a a' 0 b) (vX XX a a' 1 b)) fun N => fN (Nat.mul (Nat.pow c (Nat.add (Nat.add a a') 2)) (Nat.pow 16384 (Nat.add (Nat.add a a') b))) fun D =>
    ck1 B P D (Nat.succ (Nat.add (Nat.add a a') b)) Q N (get 0 (get [] (get [] T a) a') b)) (cols n q (Nat.add a a'))) (List.range (Nat.succ a))) (List.range A)) false
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
end
end P512G
