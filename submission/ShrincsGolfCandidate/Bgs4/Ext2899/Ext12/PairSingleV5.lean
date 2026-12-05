import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairBridge2899

/-! Exact two-target coverage when there is one prior body. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (BgsBody sampleBgsBody)
open ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp
open scoped ENNReal BigOperators

theorem cov9_singleton_iff (p t : BgsBody) : cov9 [p] t ↔ t = p := by
  constructor
  · intro h
    have hc (s : Fin BGS_R) (i : Fin 6) : ownerOf p s = ownerOf t s ∧
        D180.BgsLocal.priorCoversReq (t.2.1 s, d180Unrank (t.2.2 s)) (p.2.1 s, d180Unrank (p.2.2 s)) i := by
      obtain ⟨prior, hm, ho, hp⟩ := h s i
      have he : prior = p := by simpa using hm
      subst prior
      exact ⟨ho, hp⟩
    have hu : t.1 = p.1 := by
      have ho := congrArg Fin.val (hc ⟨0, by decide⟩ 0).1
      exact Fin.ext ho.symm
    have hl (s : Fin BGS_R) : t.2.1 s = p.2.1 s := by
      have hh := (hc s ⟨5, by decide⟩).2
      exact (show p.2.1 s = t.2.1 s ∧ _ from hh).1.symm
    have hr (s : Fin BGS_R) : t.2.2 s = p.2.2 s := by
      apply d180Unrank_inj
      have hle (i : Fin 6) : (d180Unrank (t.2.2 s) i).val ≤ (d180Unrank (p.2.2 s) i).val := by
        have hh := (hc s i).2
        rw [hl s] at hh
        unfold D180.BgsLocal.priorCoversReq at hh
        split_ifs at hh
        · simpa [D180.BgsLocal.divergesAt, D180.BgsLocal.sharesPrefix] using hh
        · exact hh.2
      have hs : (∑ i : Fin 6, (d180Unrank (t.2.2 s) i).val) =
          ∑ i : Fin 6, (d180Unrank (p.2.2 s) i).val :=
        (d180Unrank_valid _).2.trans (d180Unrank_valid _).2.symm
      exact funext fun i => Fin.ext ((Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hs i (Finset.mem_univ _))
    exact Prod.ext hu (Prod.ext (funext hl) (funext hr))
  · rintro rfl s i
    refine ⟨t, by simp, rfl, ?_⟩
    unfold D180.BgsLocal.priorCoversReq
    split_ifs
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact ⟨rfl, le_rfl⟩

theorem pairCover_one_v5 : pairCover sampleBgsBody cov9 1 = wB ^ 2 := by
  classical
  have hc (p : BgsBody) : cfun sampleBgsBody cov9 [p] = wB := by
    unfold cfun
    rw [ev_bgsBody_eq_sum]
    simp only [ind, cov9_singleton_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change expectedValue (sampleList sampleBgsBody (0 + 1)) (fun l => cfun sampleBgsBody cov9 l ^ 2) = wB ^ 2
  rw [ev_sampleList_succ]
  simp only [ev_sampleList_zero, hc]
  exact ev_const' sampleBgsBody _

theorem pairCoverR_one_grid :
    pairCoverR sampleBgsBody cov9 1 ≤ (V5PairGrid.numerator 1 : ℝ) / Fable.T1.PairDP.V5.scale := by
  rw [pairCoverR, pairCover_one_v5, ENNReal.toReal_pow, wB_toReal, show V5PairGrid.numerator 1 = 1 by decide]
  norm_num [BGS_NK, BGS_NP, Fable.T1.PairDP.V5.scale]

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12
