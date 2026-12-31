import ShrincsGolfCandidate.S2795.CenPath
import Mathlib.Tactic.IntervalCases
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Cen
open scoped BigOperators
set_option maxRecDepth 100000
attribute [local instance 10] Classical.propDecidable
theorem choice_lt (t : Choice) : t.u.val < 64 ∧ t.leaf 0 < 16 ∧ t.leaf 1 < 16 ∧ (∀ r, 2 ≤ r → r < 14 → t.leaf r < 8) ∧ t.leaf 14 < 4 := by
  have h : ∀ r (hr : r < 15), t.leaf r < 2 ^ roundL r := fun r hr => by unfold Choice.leaf; rw [dif_pos hr]; exact (t.lf ⟨r, hr⟩).isLt
  refine ⟨t.u.isLt, h 0 (by decide), h 1 (by decide), fun r h1 h2 => ?_, h 14 (by decide)⟩
  have := h r (by omega)
  unfold roundL at this; rwa [if_neg (by omega), if_pos h2] at this
def tri (t : Choice) (r : Nat) : Nat := 64 * t.leaf r + 8 * t.leaf (r + 1) + t.leaf (r + 2)
def two (t : Choice) : Nat := 256 * (t.u.val % 2) + 16 * t.leaf 0 + t.leaf 1
abbrev F5 : Type := Fin 512 × Fin 512 × Fin 512 × Fin 512 × Fin 512 × (Fin 32 × Fin 4 × Wds)
def five (t : Choice) : F5 := (Fin.ofNat 512 (two t), Fin.ofNat 512 (tri t 2), Fin.ofNat 512 (tri t 5), Fin.ofNat 512 (tri t 8), Fin.ofNat 512 (tri t 11),
  (Fin.ofNat 32 (t.u.val / 2), Fin.ofNat 4 (t.leaf 14), t.wd))
theorem five_inj : Function.Injective five := by
  intro s t h
  have hs := choice_lt s
  have ht := choice_lt t
  simp only [five, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have v : ∀ {n a b : Nat} [NeZero n], Fin.ofNat n a = Fin.ofNat n b → a % n = b % n := fun h => congrArg Fin.val h
  replace h1 := v h1; replace h2 := v h2; replace h3 := v h3; replace h4 := v h4; replace h5 := v h5; replace h6 := v h6; replace h7 := v h7
  unfold two at h1
  unfold tri at h2 h3 h4 h5
  have key : ∀ r, 2 ≤ r → r + 2 < 14 → (64 * s.leaf r + 8 * s.leaf (r + 1) + s.leaf (r + 2)) % 512 = (64 * t.leaf r + 8 * t.leaf (r + 1) + t.leaf (r + 2)) % 512 →
      s.leaf r = t.leaf r ∧ s.leaf (r + 1) = t.leaf (r + 1) ∧ s.leaf (r + 2) = t.leaf (r + 2) := fun r h1 h2 h => by
    have a1 := hs.2.2.2.1 r h1 (by omega); have a2 := hs.2.2.2.1 (r + 1) (by omega) (by omega); have a3 := hs.2.2.2.1 (r + 2) (by omega) h2
    have b1 := ht.2.2.2.1 r h1 (by omega); have b2 := ht.2.2.2.1 (r + 1) (by omega) (by omega); have b3 := ht.2.2.2.1 (r + 2) (by omega) h2
    omega
  have k2 := key 2 (by decide) (by decide) h2
  have k5 := key 5 (by decide) (by decide) h3
  have k8 := key 8 (by decide) (by decide) h4
  have k11 := key 11 (by decide) (by decide) h5
  have hu : s.u.val = t.u.val ∧ s.leaf 0 = t.leaf 0 ∧ s.leaf 1 = t.leaf 1 ∧ s.leaf 14 = t.leaf 14 := by omega
  have hl : ∀ r < 15, s.leaf r = t.leaf r := fun r hr => by
    interval_cases r
    exacts [hu.2.1, hu.2.2.1, k2.1, k2.2.1, k2.2.2, k5.1, k5.2.1, k5.2.2, k8.1, k8.2.1, k8.2.2, k11.1, k11.2.1, k11.2.2, hu.2.2.2]
  rcases s with ⟨u, lf, wd⟩
  rcases t with ⟨u', lf', wd'⟩
  have e1 : u = u' := Fin.ext hu.1
  have e2 : lf = lf' := funext fun r => Fin.ext (by
    have := hl r.val r.isLt
    unfold Choice.leaf at this; rwa [dif_pos r.isLt, dif_pos r.isLt] at this)
  have e3 : wd = wd' := h8
  rw [e1, e2, e3]
noncomputable def fiveEquiv : Choice ≃ F5 := Equiv.ofBijective five ((Fintype.bijective_iff_injective_and_card _).mpr ⟨five_inj, by
  have h : Fintype.card Wds = 173 * 167 * 47 ^ 12 * 143 := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty]; decide +kernel
  rw [card_choice]
  simp only [Fintype.card_prod, Fintype.card_fin, h]
  decide +kernel⟩)
noncomputable def opn (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := (l.map fun h => owner U h r).toFinset
noncomputable def ful (U : Nat) (l : List Choice) (r : Nat) : Finset Nat :=
  @Finset.filter Nat (fun o => ∀ x < 8, (o * 8 + x) % 512 ∈ opn U l (r + 1)) (Classical.decPred _) (Finset.range 512)
noncomputable def use (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := opn U l r ∪ ful U l r
end ShrincsGolfCandidate.S2795.Cen
