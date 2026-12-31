import ShrincsGolfCandidate.S2795.Pos
import ShrincsGolfCandidate.S2795.FireAct
import ShrincsGolfCandidate.Bgs4.Ext2899.DetachedGameR97
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Half
open OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Fire
open scoped BigOperators ENNReal
theorem un {A I : Type} (σ : ProbComp A) (s : Finset I) (E : I → A → Prop) (k : Nat) (b : ℝ≥0∞) (hk : s.card ≤ k)
    (h : ∀ i ∈ s, Pr[E i | σ] ≤ b) : Pr[fun t => ∃ i ∈ s, E i t | σ] ≤ k * b := by
  refine (probEvent_exists_finset_le_sum _ σ _).trans ((Finset.sum_le_card_nsmul _ _ b h).trans ?_)
  rw [nsmul_eq_mul]; exact mul_le_mul_left (by exact_mod_cast hk) _
def ev (U : Nat) (s : Nat × Nat) (c : Choice) : Prop := if s.1 = 0 then owner U c 0 * 16 + c.leaf 0 = s.2 else owner U c s.1 = s.2
def K (s : Nat × Nat) : Nat := if s.1 = 0 then 1024 else 512
def okS (U : Nat) (s : Nat × Nat) : Prop := s.1 = 0 ∧ U = 64 ∨ 2 ≤ s.1 ∧ s.1 ≤ 14
def Draw (S : Finset HTPos) (D : ProbComp GoodDigest) : Prop := ∀ g : GoodDigest, Pr[= g | D] =
    if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Choice : Nat) : ℝ≥0∞) else 0
def gdE : GoodDigest ≃ HTPos × Choice := ⟨fun g => (g.pos, g.ch), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
def Hit (t : List GoodDigest) (p : HTPos) (T : Finset (Nat × Nat)) : Prop := ∀ s ∈ T, ∃ c, (⟨p, c⟩ : GoodDigest) ∈ t ∧ ev p.U s c
end ShrincsGolfCandidate.S2795.Half
