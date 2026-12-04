import ShrincsGolfCandidate.Wct5.Budgets

namespace ShrincsGolfCandidate.Wct5.BipPath
open ShrincsGolf Budgets
open scoped BigOperators ENNReal
private noncomputable def pick {α I : Type} (a : I → α) (v : α) (h : v ∈ Set.range a) : I :=
  h.choose
private theorem pick_eq {α I : Type} (a : I → α) (inj : Function.Injective a) (i : I)
    (h : a i ∈ Set.range a) : pick a (a i) h = i := inj h.choose_spec

open Classical in
private noncomputable def splitTable {α I γ : Type} (a : I → α) (inj : Function.Injective a)
    (p : I → γ → Prop) :
    {g : α → γ // ∀ i, p i (g (a i))} ≃
      ((i : I) → {u : γ // p i u}) × ({v : α // v ∉ Set.range a} → γ) where
  toFun g := ⟨fun i => ⟨g.1 (a i),g.2 i⟩, fun x => g.1 x.1⟩
  invFun t := ⟨fun v => if h : v ∈ Set.range a then (t.1 (pick a v h)).1 else t.2 ⟨v,h⟩, by
    intro i
    have h : a i ∈ Set.range a := ⟨i,rfl⟩
    dsimp only
    rw [dif_pos h,pick_eq a inj i h]
    exact (t.1 i).2⟩
  left_inv g := by
    apply Subtype.ext; funext v
    by_cases h : v ∈ Set.range a
    · simp [h,pick,h.choose_spec]
    · simp [h]
  right_inv t := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      have h : a i ∈ Set.range a := ⟨i,rfl⟩
      simp only [dif_pos h]
      exact congrArg (fun j => (t.1 j).val) (pick_eq a inj i h)
    · funext v
      simp [v.2]

noncomputable section
attribute [local instance] Classical.propDecidable

theorem ratio_at_injective {α I β : Type} [Fintype α] [Fintype I] [DecidableEq α] [DecidableEq I]
    (addr : I → α) (inj : Function.Injective addr) (decode : I → BitVec 256 → Option β)
    (upper : ENNReal) (le : ∀ i, failMass (decode i) ≤ upper) :
    (Fintype.card {g : α → BitVec 256 // ∀ i, decode i (g (addr i)) = none} : ENNReal) /
      (Fintype.card (α → BitVec 256) : ENNReal) ≤ upper ^ Fintype.card I := by
  classical
  let V := BitVec 256
  let C := {v : α // v ∉ Set.range addr} → V
  have hn : Fintype.card {g : α → V // ∀ i, decode i (g (addr i)) = none} =
      (∏ i, Fintype.card {v : V // decode i v = none}) * Fintype.card C := by
    rw [Fintype.card_congr (splitTable addr inj (fun i v => decode i v = none)),
      Fintype.card_prod,Fintype.card_pi]
  have univEq : (α → V) ≃ {g : α → V // ∀ _i : I, True} :=
    ⟨fun g => ⟨g, fun _ => trivial⟩,fun g => g.1,fun _ => rfl,fun _ => rfl⟩
  have eqv : {v : V // True} ≃ V := ⟨Subtype.val,fun v => ⟨v,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  have hd : Fintype.card (α → V) = (2^256)^Fintype.card I * Fintype.card C := by
    rw [Fintype.card_congr univEq, Fintype.card_congr (splitTable addr inj (fun _ (_ : V) => True)),
      Fintype.card_prod,Fintype.card_pi]
    simp only [Fintype.card_congr eqv, V, Fintype.card_bitVec, Finset.prod_const,Finset.card_univ]
    congr 1
  have h0 : (Fintype.card C : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [hn,hd,Nat.cast_mul,Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ENNReal.mul_div_mul_right _ _ h0 (by simp)]
  calc
    _ = ∏ i, failMass (decode i) := by
      simp only [failMass_eq_card_subtype,div_eq_mul_inv,Finset.prod_mul_distrib,
        Finset.prod_const,Finset.card_univ,ENNReal.inv_pow]
      apply congrArg (· * _)
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg (fun n : Nat => (n : ENNReal)) (Fintype.card_congr (Equiv.refl _))
    _ ≤ ∏ _i : I, upper := Finset.prod_le_prod' (fun i _ => le i)
    _ = _ := by simp

end
end ShrincsGolfCandidate.Wct5.BipPath
