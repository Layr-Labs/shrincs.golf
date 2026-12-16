-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairTSLaw

/-!
# The counting lemma for two target leaves of one owner (`TCnt.lean`)
-/
namespace P512S
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset

/-- A second leaf at distance `d` from leaf 0. -/
def m0 (d : ℕ) : Leaf := if d = 0 then 4 else if d = 1 then 2 else 1
/-- Sibling leaves of the levels `Q` at one leaf or `R` at the other, without the two leaves. -/
def nB (d : ℕ) (Q R : Finset (Fin 3)) : ℕ := (((DQ 0 Q ∪ DQ (m0 d) R).erase 0).erase (m0 d)).card
theorem nB_ok : ∀ l m : Leaf, l ≠ m → ∀ Q R, (((DQ l Q ∪ DQ m R).erase l).erase m).card = nB (dvl l m) Q R := by decide +kernel
/-- Level `d` is in `Q`. -/
def hsT (d : ℕ) (Q : Finset (Fin 3)) : Prop := ∃ e ∈ Q, e.val = d
instance (d : ℕ) (Q : Finset (Fin 3)) : Decidable (hsT d Q) := inferInstanceAs (Decidable (∃ e ∈ Q, e.val = d))

/-- Coefficient of the base `(i, j)`. -/
def cF (d : ℕ) (S T : Finset (Fin 3)) (i j : ℕ) : ℤ := ∑ Q ∈ S.powerset, ∑ R ∈ T.powerset, (-1) ^ Q.card * (-1) ^ R.card * ((nB d Q R).choose j * (-1) ^ j *
  if i = 0 then 1 else if i = 1 then (if hsT d R then -1 else 0) else if i = 2 then (if hsT d Q then -1 else 0) else if hsT d R ∧ hsT d Q then 1 else 0)
/-- Other signatures that leave the levels `S` open at `l` and `T` at `m`. -/
def FF (d : ℕ) (S T : Finset (Fin 3)) (b : ℕ) (Y V : ℤ) : ℤ := ∑ i ∈ range 4, ∑ j ∈ range 7, cF d S T i j * bF b Y V i j

section
attribute [local instance 10] Classical.propDecidable

theorem foreignF {F : Type} [Fintype F] [DecidableEq F] {l m : Leaf} (h : l ≠ m) (S T : Finset (Fin 3)) (Y V : ℤ) :
    ∑ r : F → Leaf, ind (∀ d ∈ S, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) * ind (∀ d ∈ T, ¬ ∀ x ∈ Dl m d, ∃ i, r i = x) * ∏ i, w2 l m Y V (r i) =
      FF (dvl l m) S T (Fintype.card F) Y V := by
  rw [foreignT]
  unfold FF cF
  simp only [sum_mul]
  have sq : ∀ (P : Finset (Finset (Fin 3))) (f : ℕ → ℕ → Finset (Fin 3) → ℤ), ∑ i ∈ range 4, ∑ j ∈ range 7, ∑ Q ∈ P, f i j Q = ∑ Q ∈ P, ∑ i ∈ range 4, ∑ j ∈ range 7, f i j Q := fun P f =>
    (sum_congr rfl fun i _ => sum_comm).trans sum_comm
  rw [sq]
  refine sum_congr rfl fun Q _ => ?_
  rw [sq]
  refine sum_congr rfl fun R _ => ?_
  have hl : l ∈ DQ l Q ∪ DQ m R ↔ hsT (dvl l m) R := by
    rw [mem_union, or_iff_right (not_mem_DQ l Q), mem_DQ2 m l h.symm, dvl_comm m l]; rfl
  have hm : m ∈ DQ l Q ∪ DQ m R ↔ hsT (dvl l m) Q := by
    rw [mem_union, or_iff_left (not_mem_DQ m R), mem_DQ2 l m h]; rfl
  rw [HB_eq h, nB_ok l m h, mul_sum, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [hl, hm, sum_range_succ, sum_range_zero]
  by_cases h1 : hsT (dvl l m) R <;> by_cases h2 : hsT (dvl l m) Q <;> simp [h1, h2] <;> ring

/-- The grid. -/
def Gd : Finset (ℕ × ℕ × ℕ) := range 10 ×ˢ range 10 ×ˢ range 8
def vc (t : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![t.1, t.2.1, t.2.2]
/-- Differences of the covered words. -/
def nG (t : ℕ × ℕ × ℕ) : ℤ := nu (fun a b c => (gT a b c : ℤ)) t.1 t.2.1 t.2.2
def fG (t : ℕ × ℕ × ℕ) : Finset (Fin 3) := fl t.1 t.2.1 t.2.2

variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem tw_mob (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : (tw M l r v : ℤ) = ∑ t ∈ Gd, nG t * ((∏ i : M, ind (okS (vc t) l (r i) (v i))) *
    ind (∀ j ∈ fG t, ¬ ∀ x ∈ Dl l j, ∃ i : {i : Z // i ∉ M}, r i = x)) := by
  have c0 : tau M l r v 0 ≤ 9 := tau_cap M l r v 0
  have c1 : tau M l r v 1 ≤ 9 := tau_cap M l r v 1
  have c2 : tau M l r v 2 ≤ 7 := tau_cap M l r v 2
  have e : (tw M l r v : ℤ) = (fun a b c => (gT a b c : ℤ)) (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) :=
    congrArg Nat.cast (if_pos ⟨Nat.lt_succ_of_le c0, Nat.lt_succ_of_le c1, Nat.lt_succ_of_le c2⟩ : gT _ _ _ = tw M l r v).symm
  refine (e.trans (mob (fun a b c => (gT a b c : ℤ)) (n0 := 10) (n1 := 10) (n2 := 8) (fun b c => by simp [gT]) (fun a c => by simp [gT])
    (fun a b => by simp [gT]) (by omega) (by omega) (by omega))).trans ?_
  unfold Gd
  rw [sum_product]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_product]
  refine sum_congr rfl fun b hb => sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hb hc
  have ht : ∀ j, vc (a, b, c) j ≤ cp j + 1 := fun j => by fin_cases j <;> simp [vc, cp] <;> omega
  have h := tau_le M l r v (vc (a, b, c)) ht
  unfold nG
  congr 1
  rw [← ind_and, ← ind_and, ind_iff (show _ ↔ ∀ j, tau M l r v j ≤ vc (a, b, c) j by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp [vc, and_assoc]), ind_iff h, ind_and, ind_all]
  rfl

/-- All outcomes with `a` own and `b` other signatures, as a double sum over the grid. -/
def ZT (d a b : ℕ) (Y V : ℤ) : ℤ := ∑ t ∈ Gd, ∑ u ∈ Gd, nG t * nG u * (UU d (vc t) (vc u) Y V ^ a * FF d (fG t) (fG u) b Y V)

/-- **Counting lemma for two target leaves of one owner.** -/
theorem countT (M : Finset Z) {l m : Leaf} (h : l ≠ m) (Y V : ℤ) : ∑ r : Z → Leaf, ∑ v : M → Wd, (tw M l r v : ℤ) * tw M m r v *
    (Y ^ (univ.filter fun i => r i = l).card * V ^ (univ.filter fun i => r i = m).card) = ZT (dvl l m) M.card (Fintype.card Z - M.card) Y V := by
  simp_rw [← w2_prod, tw_mob, sum_mul_sum, sum_mul]
  have sw : ∀ F : (Z → Leaf) → (M → Wd) → (ℕ × ℕ × ℕ) → ℤ, ∑ r, ∑ v, ∑ a ∈ Gd, F r v a = ∑ a ∈ Gd, ∑ r, ∑ v, F r v a := fun F => by
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
  unfold ZT
  rw [sw]
  refine sum_congr rfl fun t _ => ?_
  rw [sw]
  refine sum_congr rfl fun u _ => ?_
  let O : (M → Leaf × Wd) → ℤ := fun p => ∏ i, (ind (okS (vc t) l (p i).1 (p i).2) * ind (okS (vc u) m (p i).1 (p i).2) * w2 l m Y V (p i).1)
  let Fo : ({i // i ∉ M} → Leaf) → ℤ := fun r => ind (∀ d ∈ fG t, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) * ind (∀ d ∈ fG u, ¬ ∀ x ∈ Dl m d, ∃ i, r i = x) * ∏ i, w2 l m Y V (r i)
  refine (sum_congr rfl fun r _ => sum_congr rfl fun v _ => show _ = nG t * nG u * (O (fun i => (r i, v i)) * Fo fun i => r i) by
    rw [prod_split M]
    simp only [O, Fo, prod_mul_distrib]
    ring).trans ?_
  simp_rw [← mul_sum, ← sum_mul]
  congr 1
  have e2 := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) fun _ : Z => Leaf)
    (fun r => (∑ v : M → Wd, O fun i => (r i, v i)) * Fo fun i => r i)
    (fun q => (∑ v : M → Wd, O fun i => (q.1 i, v i)) * Fo q.2) fun r => rfl
  rw [e2, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul, foreignF h, Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  have e3 := Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow M (fun _ => Leaf) fun _ => Wd) O
    (fun q => O fun i => (q.1 i, q.2 i)) fun p => rfl
  rw [Fintype.sum_prod_type] at e3
  rw [← e3]
  have e4 := sum_fn (F := M) fun p : Leaf × Wd => ind (okS (vc t) l p.1 p.2) * ind (okS (vc u) m p.1 p.2) * w2 l m Y V p.1
  rw [Fintype.card_coe, ownT _ _ h] at e4
  exact e4
end
end P512S
