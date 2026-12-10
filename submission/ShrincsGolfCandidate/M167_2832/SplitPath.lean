import ShrincsGolfCandidate.M167_2832.SplitStep
import ShrincsGolfCandidate.M167_2832.PairDPLocalCert
import ShrincsGolfCandidate.M167_2832.PairDPKSplitCert

/-!
# Heavy-path split: recursion over the rounds (`SplitPath.lean`)

`GS k` is the mean of `cost k` over the signatures and the path. Round 11 uses only the certified first and second
moments `tvL1_256` and `tvL2_256`. The two certificate bundles are copied from contest entry #612.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitPath

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.OccDP (binom16Q)
open ShrincsGolfCandidate.M167_2832.PairDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPLocalCert
open ShrincsGolfCandidate.M167_2832.PairDPKSplitCert
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR tvL1_256 tvL2_256)
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.SplitLaw
open ShrincsGolfCandidate.M167_2832.SplitStep

/-- Weighted local fields at rank tapes (`rkWord0` / `rkWordM`, fibers `card_rkWord0_fiber` /
    `card_rkWordM_fiber`, row multiplicities `bgsW0` / `bgsWM`), including exact `K_split` (`Vs sne`). -/
theorem pairLocalCertHypR :
    PairDPBridge.PairLocalCertHypR OccFirewall.BgsRank0 OccFirewall.BgsRankM
      OccDPBridge.rkWord0 OccDPBridge.rkWordM
      PairDPLocalData.loc1GL256 PairDPLocalData.loc2GL256 PairDPKSplitData.locSplitGL256 :=
  ⟨fun l H O U _ _ _ => guardlessLocal1Bound256W0 bgsW0 BgsWOrder.bgsW0_hW l OccDPBridge.rkWord0
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWord0_fiber a) H O U,
   fun l H O U _ _ _ => guardlessLocal1Bound256WM bgsWM BgsWOrder.bgsWM_hW l OccDPBridge.rkWordM
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWordM_fiber a) H O U,
   fun l H O U _ _ _ => guardlessLocal2Bound256W0 bgsW0 BgsWOrder.bgsW0_hW l OccDPBridge.rkWord0
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWord0_fiber a) H O U,
   fun l H O U _ _ _ => guardlessLocal2Bound256WM bgsWM BgsWOrder.bgsWM_hW l OccDPBridge.rkWordM
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWordM_fiber a) H O U,
   fun V1 V2 O U _ _ _ _ a1z a2z => guardlessLocSplitBound256W0 bgsW0 BgsWOrder.bgsW0_hW OccDPBridge.rkWord0
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWord0_fiber a) V1 V2 O U a1z a2z,
   fun V1 V2 O U _ _ _ _ a1z a2z => guardlessLocSplitBound256WM bgsWM BgsWOrder.bgsWM_hW OccDPBridge.rkWordM
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWordM_fiber a) V1 V2 O U a1z a2z⟩

/-- Weighted terminal (round 11, `BGS_NL = 512`, `wtL`) local fields at rank tape `rkWordL`. -/
theorem pairTermCertHypR :
    PairDPBridge.PairTermCertHypR OccFirewall.BgsRankL OccDPBridge.rkWordL :=
  ⟨fun l I _ => lgtLocal1Bound256W bgsWL BgsWOrder.bgsWL_hW l OccDPBridge.rkWordL
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWordL_fiber a) I,
   fun I _ => lgtLocal2Bound256W bgsWL BgsWOrder.bgsWL_hW OccDPBridge.rkWordL
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWordL_fiber a) I⟩

section
attribute [local instance] Classical.propDecidable

private theorem covL_iff_sameOwner {I : Type} [Fintype I] [DecidableEq I]
    (p : I → Owner) (t : Owner) (x : Fin 4 × BgsRankL) (h : I → Fin 4 × BgsRankL) :
    covL p t x.1 (fun i => (h i).1) (rkWordL x.2) (fun i => rkWordL (h i).2) ↔
      ∀ j : Fin 3, ∃ i : sameOwner p t,
        priorMeetsLGT x.1 (fun k => ((rkWordL x.2).val k).val) (h i.val).1 (fun k => ((rkWordL (h i.val).2).val k).val) j := by
  apply forall_congr'; intro j; constructor
  · rintro ⟨i, hi, hme⟩; exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, hme⟩
  · rintro ⟨⟨i, hi⟩, hme⟩; exact ⟨i, (Finset.mem_filter.mp hi).2, hme⟩

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Mean cost of the last `k` middle rounds and round 11. -/
noncomputable def GS (k : Nat) (p : I → Owner) (t : Owner) (y : ℚ) : ℚ :=
  umean (I → SufTape k) fun h => umean (PathK k) fun l => cost k p t l h y

theorem cost_succ (k : Nat) (p : I → Owner) (t : Owner) (l : PathK (k + 1)) (h : I → SufTape (k + 1)) (y : ℚ) :
    cost (k + 1) p t l h y = frc false rkWordM p t l.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
      cost k (fun i => (p i).shift (h i).1.1) (t.shift l.1) l.2 (fun i => (h i).2)
        (y * frc false rkWordM p t l.1 (fun i => (h i).1.1) (fun i => (h i).1.2)) := by
  simp only [cost, pre, last, load11, mul_assoc]

/-- Split of a tape into leaves, ranks and the rest. -/
theorem umean_tape {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : (I → A) → (I → B) → (I → C) → ℚ) :
    umean (I → (A × B) × C) (fun h => f (fun i => (h i).1.1) (fun i => (h i).1.2) fun i => (h i).2) =
      umean (I → A) fun a => umean (I → B) fun b => umean (I → C) fun c => f a b c := by
  rw [← umean_equiv (funProdEquiv I (A × B) C).symm, umean_prod, ← umean_equiv (funProdEquiv I A B).symm, umean_prod]
  rfl

theorem GS_succ (k : Nat) (p : I → Owner) (t : Owner) (y : ℚ) :
    GS (k + 1) p t y = roundG false rkWordM (GS k) p t y := by
  unfold GS roundG
  simp_rw [cost_succ]
  have h1 := umean_tape (I := I) (A := Nibble) (B := BgsRankM) (C := SufTape k) fun a b c =>
    umean (PathK (k + 1)) fun l => frc false rkWordM p t l.1 a b *
      cost k (fun i => (p i).shift (a i)) (t.shift l.1) l.2 c (y * frc false rkWordM p t l.1 a b)
  refine Eq.trans h1 ?_
  rw [umean_comm (A := Nibble)]
  refine umean_congr fun a => ?_
  rw [umean_comm (A := Nibble)]
  refine umean_congr fun b => ?_
  have h2 : ∀ c, umean (PathK (k + 1)) (fun l => frc false rkWordM p t l.1 a b *
      cost k (fun i => (p i).shift (a i)) (t.shift l.1) l.2 c (y * frc false rkWordM p t l.1 a b)) =
      umean Nibble fun l => umean (PathK k) fun l2 => frc false rkWordM p t l a b *
        cost k (fun i => (p i).shift (a i)) (t.shift l) l2 c (y * frc false rkWordM p t l a b) := fun c =>
    umean_prod (A := Nibble) (B := PathK k) _
  simp_rw [h2]
  rw [umean_comm]
  exact umean_congr fun l => by simp_rw [umean_mul_left]

/-- First and second moment of round 11 given the owner load. -/
theorem frcL_moments (p : I → Owner) (t : Owner) :
    umean (I → Fin 4 × BgsRankL) (fun h => frcL p t h) ≤ (tvL1_256 (sameOwner p t).card : ℚ) / 2 ^ 256 ∧
    umean (I → Fin 4 × BgsRankL) (fun h => frcL p t h ^ 2) ≤ (tvL2_256 (sameOwner p t).card : ℚ) / 2 ^ 256 := by
  have : Nonempty (Fin 4 × BgsRankL) := ⟨(0, (⟨0, by decide⟩ : BgsRankL))⟩
  have hP : (PUNIT : ℚ) = 2 ^ 256 := by norm_num [PUNIT, PairDPLocalData.PBITS]
  constructor
  · have h := lgt_local1_umean256 rkWordL pairTermCertHypR (sameOwner p t)
    rw [Fintype.card_coe, hP] at h
    refine le_trans (le_of_eq ?_) h
    unfold frcL
    rw [umean_comm]
    refine umean_congr fun x => ?_
    refine Eq.trans ?_ ((umean_restrict_finset (A := Fin 4 × BgsRankL) (sameOwner p t) _).trans
      (umean_fintype_congr _ _ _))
    exact umean_congr fun h => if_congr (covL_iff_sameOwner p t x h) rfl rfl
  · have h := lgt_local2_umean256 rkWordL pairTermCertHypR (sameOwner p t)
    rw [Fintype.card_coe, hP] at h
    refine le_trans (le_of_eq ?_) h
    unfold frcL
    simp_rw [umean_sq_eq]
    rw [umean_comm]
    refine umean_congr fun x1 => ?_
    rw [umean_comm]
    refine umean_congr fun x2 => ?_
    refine Eq.trans ?_ ((umean_restrict_finset (A := Fin 4 × BgsRankL) (sameOwner p t) _).trans
      (umean_fintype_congr _ _ _))
    refine umean_congr fun h => ?_
    rw [if_congr (and_congr (covL_iff_sameOwner p t x1 h).symm (covL_iff_sameOwner p t x2 h).symm) rfl rfl]
    by_cases a : covL p t x1.1 (fun i => (h i).1) (rkWordL x1.2) (fun i => rkWordL (h i).2) <;>
      by_cases b : covL p t x2.1 (fun i => (h i).1) (rkWordL x2.2) (fun i => rkWordL (h i).2) <;> simp [a, b]

/-- **Round 11**: both bounds of the mean cost. -/
theorem GS_zero (p : I → Owner) (t : Owner) (y : ℚ) (hy : 0 ≤ y) :
    GS 0 p t y ≤ (tvL1_256 (sameOwner p t).card : ℚ) / 2 ^ 256 ∧
    GS 0 p t y ≤ (KAP : ℚ) * y * ((tvL2_256 (sameOwner p t).card : ℚ) / 2 ^ 256) := by
  have hc : ∀ (h : I → SufTape 0) (l : PathK 0), cost 0 p t l h y =
      if Lite y (sameOwner p t).card then (KAP : ℚ) * y * frcL p t h ^ 2 else frcL p t h := fun h l => by
    simp only [cost, pre, last, load11, one_mul, mul_one]
    split_ifs <;> ring
  have : Nonempty (PathK 0) := ⟨()⟩
  unfold GS
  simp_rw [hc, umean_const]
  obtain ⟨h1, h2⟩ := frcL_moments p t
  by_cases hL : Lite y (sameOwner p t).card
  · simp only [hL, if_true]
    have h3 : umean (I → Fin 4 × BgsRankL) (fun h => (KAP : ℚ) * y * frcL p t h ^ 2) ≤
        (KAP : ℚ) * y * ((tvL2_256 (sameOwner p t).card : ℚ) / 2 ^ 256) := by
      rw [umean_mul_left]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    refine ⟨h3.trans ?_, h3⟩
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hL (by positivity)
  · simp only [hL, if_false]
    refine ⟨h1, h1.trans ?_⟩
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_of_lt (not_le.mp hL)) (by positivity)

/-- **Root**: round 0 and the start nibble. -/
theorem meanCost_eq : meanCost I = umean Nibble fun u => umean (I → Nibble) fun ui =>
    roundG true rkWord0 (GS 10) (fun i => Owner.initial (ui i)) (Owner.initial u) 1 := by
  unfold meanCost roundG GS
  have hc : ∀ (h : I → FullTape) (l : FPath), costF l h =
      frc true rkWord0 (fun i => Owner.initial (h i).1) (Owner.initial l.1) l.2.1 (fun i => (h i).2.1.1)
        (fun i => (h i).2.1.2) *
      cost 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1) ((Owner.initial l.1).shift l.2.1) l.2.2
        (fun i => (h i).2.2) (1 * frc true rkWord0 (fun i => Owner.initial (h i).1) (Owner.initial l.1) l.2.1
          (fun i => (h i).2.1.1) (fun i => (h i).2.1.2)) := fun h l => by
    simp only [costF, XF, LiteF, preF, lastF, loadF, cost, one_mul, mul_assoc]
  simp_rw [hc]
  rw [← umean_equiv (funProdEquiv I Nibble ((Nibble × BgsRank0) × SufTape 10)).symm, umean_prod]
  rw [umean_comm (A := Nibble) (B := I → Nibble)]
  refine umean_congr fun ui => ?_
  refine (umean_tape (I := I) (A := Nibble) (B := BgsRank0) (C := SufTape 10) fun a b c =>
    umean FPath fun l => frc true rkWord0 (fun i => Owner.initial (ui i)) (Owner.initial l.1) l.2.1 a b *
      cost 10 (fun i => (Owner.initial (ui i)).shift (a i)) ((Owner.initial l.1).shift l.2.1) l.2.2 c
        (1 * frc true rkWord0 (fun i => Owner.initial (ui i)) (Owner.initial l.1) l.2.1 a b)).trans ?_
  simp_rw [umean_prod (A := Nibble) (B := Nibble × PathK 10), umean_prod (A := Nibble) (B := PathK 10)]
  conv_lhs => enter [2, a, 2, b]; rw [umean_comm]
  conv_lhs => enter [2, a]; rw [umean_comm]
  rw [umean_comm]
  refine umean_congr fun u => ?_
  conv_lhs => enter [2, a, 2, b]; rw [umean_comm]
  conv_lhs => enter [2, a]; rw [umean_comm]
  rw [umean_comm]
  refine umean_congr fun l => umean_congr fun a => umean_congr fun b => ?_
  simp_rw [umean_mul_left]

/-- Mean cost from the bound of round 0 in slot 0. -/
theorem meanCost_le {V : Nat → Nat} (hV : ∀ (p : I → Owner) (t : Owner), (∀ i, p i = t ↔ (p i).recent = t.recent) →
      roundG true rkWord0 (GS 10) p t 1 * 2 ^ 160 ≤ (V (sameRecent p t).card : ℚ)) :
    meanCost I * 2 ^ 160 ≤ (ESN (Fintype.card I) V 0 : ℚ) / 16 ^ Fintype.card I := by
  rw [meanCost_eq, ← ESQ_nat, ← umean_mul_right]
  refine (umean_mono fun u => ?_).trans_eq (umean_const Nibble _)
  rw [← umean_mul_right]
  refine (umean_mono fun ui => hV _ _ fun i => ?_).trans_eq ?_
  · simp [Owner.initial]
  · have h : ∀ ui : I → Nibble, sameRecent (fun i => Owner.initial (ui i)) (Owner.initial u) =
        Finset.univ.filter fun i => ui i = u := fun ui => by ext i; exact (Finset.mem_filter.trans (by simp [Owner.initial])).trans Finset.mem_filter.symm
    simp_rw [h]
    rw [umean_hit_count16 u fun n => (V n : ℚ)]
    unfold ESQ; simp

end
end ShrincsGolfCandidate.M167_2832.SplitPath
