-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenCount
import ShrincsGolfCandidate.S2795.FireF4

/-!
# Pointwise bound on true coverage (`CrossCount.lean`)

As `CenCount`, for true coverage. Without four full groups in one round at most 24 owners of a round are known but not opened. An unopened owner of a
covered target has 7 known siblings below it, so with `j` signatures at most `j + 8 ((j + 24) / 7)` owners of a round are usable.
In every case the owner of round 14 is opened: at most `j / 512`.
-/

namespace ShrincsGolfCandidate.S2795.Cross

open ShrincsGolfCandidate.S2795.Cen
open scoped BigOperators

set_option maxRecDepth 100000

attribute [local instance 10] Classical.propDecidable

/-! ### Usable owners -/

variable {U : Nat} {l : List Choice}

noncomputable def knw (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := (Finset.range 512).filter fun o => known U {c | c ∈ l} r o
/-- At least 7 owners of group `g` are known. -/
def Sev (U : Nat) (l : List Choice) (r g : Nat) : Prop := ∃ a < 8, ∀ x < 8, x ≠ a → known U {c | c ∈ l} r (8 * g + x)
noncomputable def sev (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := (Finset.range 64).filter (Sev U l r)

theorem low_card (G : Finset Nat) : ((Finset.range 512).filter fun o => o % 64 ∈ G).card ≤ 8 * G.card := by
  rw [mul_comm, ← Finset.card_range 8, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun o => (o % 64, o / 64)) (fun o ho => ?_) fun a _ b _ h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ho
    have := Finset.mem_range.mp h1
    exact Finset.mem_product.mpr ⟨h2, Finset.mem_range.mpr (by change o / 64 < 8; omega)⟩
  · simp only [Prod.mk.injEq] at h; omega

theorem knw_card (hF : ¬ Fire.F4 U {c | c ∈ l}) {r : Nat} (h1 : 2 ≤ r) (h2 : r < 14) : (knw U l r).card ≤ l.length + 24 := by
  have h3 : (Fire.fset U {c | c ∈ l} (r + 1)).card ≤ 3 := by
    by_contra h; exact hF ⟨r + 1, by omega, by omega, by omega⟩
  have h4 : knw U l r ⊆ opn U l r ∪ (Finset.range 512).filter fun o => o % 64 ∈ Fire.fset U {c | c ∈ l} (r + 1) := fun o ho => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp ho
    by_cases c : opened U {c | c ∈ l} r o
    · exact Finset.mem_union_left _ (mem_opn.mpr c)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨a, Fire.mem_fset.mpr ⟨Nat.mod_lt _ (by decide), Fire.full_of h1 h2 b c⟩⟩)
  have h5 := (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
  have h6 := low_card (Fire.fset U {c | c ∈ l} (r + 1))
  have h7 := opn_card U l r
  omega

theorem sev_card (U : Nat) (l : List Choice) (r : Nat) : 7 * (sev U l r).card ≤ (knw U l r).card := by
  have h : ∀ g ∈ sev U l r, 7 ≤ ((knw U l r).filter fun o => o / 8 = g).card := fun g hg => by
    obtain ⟨h1, a, ha, h2⟩ := Finset.mem_filter.mp hg
    have h1 := Finset.mem_range.mp h1
    have e : ((Finset.range 8).erase a).card = 7 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr ha), Finset.card_range]
    rw [← e]
    refine Finset.card_le_card_of_injOn (fun x => 8 * g + x) (fun x hx => ?_) fun x _ y _ h => by simpa using h
    obtain ⟨h3, h4⟩ := Finset.mem_erase.mp hx
    have h4 := Finset.mem_range.mp h4
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change 8 * g + x < 512; omega), h2 x h4 h3⟩, by change (8 * g + x) / 8 = g; omega⟩
  have h2 := Finset.card_nsmul_le_sum _ _ 7 h
  rw [smul_eq_mul, mul_comm] at h2
  refine h2.trans ?_
  rw [← Finset.card_biUnion fun a _ b _ hab => Finset.disjoint_left.mpr fun o h3 h4 => hab ((Finset.mem_filter.mp h3).2.symm.trans (Finset.mem_filter.mp h4).2)]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun g _ => Finset.filter_subset _ _)

noncomputable def usT (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := opn U l r ∪ (Finset.range 512).filter fun o => o % 64 ∈ sev U l (r + 1)

theorem usT_card (hF : ¬ Fire.F4 U {c | c ∈ l}) {r : Nat} (h1 : 2 ≤ r) (h2 : r < 13) : (usT U l r).card ≤ l.length + 8 * ((l.length + 24) / 7) := by
  have a := Finset.card_union_le (opn U l r) ((Finset.range 512).filter fun o => o % 64 ∈ sev U l (r + 1))
  have b := opn_card U l r
  have c := low_card (sev U l (r + 1))
  have d := sev_card U l (r + 1)
  have e := knw_card hF (r := r + 1) (by omega) (by omega)
  unfold usT
  omega

/-! ### The two bounds -/

def cT (q : Nat) : ℚ := (q * (q + 8 * ((q + 24) / 7)) ^ 4 : Nat) / 2 ^ 45

end ShrincsGolfCandidate.S2795.Cross
