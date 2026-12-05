import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.CoverGTOcc2899

/-!
# EXT-16 · `GTExcessId2899`: the flat excess identity `ExcessIdHyp` (closes the max-form path)

`cover1 covGT q ≤ cover1 cov9 q + exactExcess q`: i.i.d. body lists are `List.ofFn` of i.i.d. body vectors
(EXT-9's `sampleBgsBodyList`/`sampleVec` link), and a target that is guard-top covered but not EXT-9 covered satisfies
the flat excess predicate of `GTFlat2899` layer by layer.
No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

open ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp (sampleList cover1 cfun)
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899 (sampleBgsBodyList)
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (BgsBody sampleBgsBody sampleVec expectedValue_congr_fun)
open scoped ENNReal BigOperators

set_option maxHeartbeats 800000

theorem ev_list_vec (k : ℕ) (F : List BgsBody → ℝ≥0∞) :
    expectedValue (sampleList sampleBgsBody k) F =
      expectedValue (sampleVec sampleBgsBody k) (fun v => F (List.ofFn v)) := by
  rw [Ext12.sampleList_bgsBody]
  induction k generalizing F with
  | zero => simp [sampleBgsBodyList, sampleVec, expectedValue_pure]
  | succ m ih =>
    simp only [sampleBgsBodyList, sampleVec, expectedValue_bind, expectedValue_pure]
    apply expectedValue_congr_fun; intro x
    rw [ih (fun xs => F (x :: xs))]
    apply expectedValue_congr_fun; intro v
    rw [List.ofFn_succ, Fin.cons_zero]
    congr 2

theorem mem_act {q : ℕ} (v : Fin q → BgsBody) (b : BgsBody) (s : Fin BGS_R) (a : Fin q) :
    a ∈ actL (Finset.univ.filter fun a => (v a).1 = b.1) (fun s => (b.2.1 s, b.2.2 s))
      (fun s a => ((v a).2.1 s, (v a).2.2 s)) s ↔ Ext12.ownerOf (v a) s = Ext12.ownerOf b s := by
  unfold actL Ext12.ownerOf
  by_cases h0 : s.val = 0
  · simp only [h0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, Fin.mk.injEq, Fin.val_inj]
  · simp only [h0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl

theorem cv_eq (tl tr : Fin 64) (kl kr : Fin D180.BGS_NK) (i : Fin 7) :
    cv (tl, kl) (tr, kr) i ↔ D180.BgsLocal.priorCoversReq (tl, d180Unrank kl) (tr, d180Unrank kr) i := by
  unfold cv
  rw [Occ2899.d180Unrank_eq_kr9 kl, Occ2899.d180Unrank_eq_kr9 kr]

theorem ex_act {q : ℕ} (v : Fin q → BgsBody) (b : BgsBody) (s : Fin BGS_R) (i : Fin 7) :
    (∃ a ∈ actL (Finset.univ.filter fun a => (v a).1 = b.1) (fun s => (b.2.1 s, b.2.2 s))
        (fun s a => ((v a).2.1 s, (v a).2.2 s)) s, cv (b.2.1 s, b.2.2 s) ((v a).2.1 s, (v a).2.2 s) i) ↔
      (∃ h ∈ List.ofFn v, Ext12.ownerOf h s = Ext12.ownerOf b s ∧
        D180.BgsLocal.priorCoversReq (b.2.1 s, d180Unrank (b.2.2 s)) (h.2.1 s, d180Unrank (h.2.2 s)) i) := by
  constructor
  · rintro ⟨a, ha, hc⟩
    exact ⟨v a, List.mem_ofFn.mpr ⟨a, rfl⟩, (mem_act v b s a).mp ha, (cv_eq _ _ _ _ i).mp hc⟩
  · rintro ⟨h, hh, ho, hc⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hh
    exact ⟨a, (mem_act v b s a).mpr ho, (cv_eq _ _ _ _ i).mpr hc⟩

theorem dg_eq (k : Fin D180.BGS_NK) (i : Fin 7) : dg k i = (d180Unrank k i).val := by
  unfold dg; rw [Occ2899.d180Unrank_eq_kr9 k]

theorem flat_of {q : ℕ} (v : Fin q → BgsBody) (b : BgsBody) (hG : covGT (List.ofFn v) b)
    (h9 : ¬ Ext12.cov9 (List.ofFn v) b) :
    ∀ s : Fin BGS_R, layP (BGS_R - 1 - s.val)
      (actL (Finset.univ.filter fun a => (v a).1 = b.1) (fun s => (b.2.1 s, b.2.2 s))
        (fun s a => ((v a).2.1 s, (v a).2.2 s)) s)
      (b.2.1 s, b.2.2 s) (fun a => ((v a).2.1 s, (v a).2.2 s)) := by
  intro s
  unfold layP
  by_cases hs : s.val = 7
  · rw [if_pos (by unfold BGS_R; omega)]
    have hs7 : s = s7 := Fin.ext hs
    subst hs7
    refine ⟨fun i => ?_, fun hbase => h9 ?_⟩
    · rcases hG s7 i with hc | ⟨_, hi6, he6, h', hh', ho', hsib, h5⟩
      · exact Or.inl ((ex_act v b s7 i).mpr hc)
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hh'
        refine Or.inr ⟨hi6, ?_, a, (mem_act v b s7 a).mpr ho', hsib, ?_⟩
        · rw [dg_eq]; exact he6
        · rw [dg_eq]; exact h5
    · intro s' i
      by_cases hs' : s' = s7
      · subst hs'; exact (ex_act v b s7 i).mp (hbase i)
      · rcases hG s' i with hc | ⟨h7, _⟩
        · exact hc
        · exact absurd (Fin.ext h7) hs'
  · rw [if_neg (by have := s.isLt; unfold BGS_R at *; omega)]
    intro i
    rcases hG s i with hc | ⟨h7, _⟩
    · exact (ex_act v b s i).mpr hc
    · exact absurd h7 hs

/-- **`ExcessIdHyp` holds.** -/
theorem excessIdHyp_holds : ExcessIdHyp := by
  intro q
  unfold cover1 cfun exactExcess
  rw [ev_list_vec, ev_list_vec, ← expectedValue_add]
  apply expectedValue_mono; intro v
  rw [← expectedValue_add]
  apply expectedValue_mono; intro b
  unfold VarDecomp.ind
  by_cases hG : covGT (List.ofFn v) b
  · by_cases h9 : Ext12.cov9 (List.ofFn v) b
    · rw [if_pos hG, if_pos h9]; exact le_self_add
    · rw [if_pos hG, if_neg h9, if_pos (flat_of v b hG h9), zero_add]
  · rw [if_neg hG]; exact zero_le

variable {G Msg : Type} [DecidableEq G] [DecidableEq Msg]

/-- `MaxFormHyp` for `bgsDigestCoveredGT`, unconditional in the excess identity. -/
theorem maxFormHyp_2899_GT' (P : R97.Prm G GoodDigest) (hU : Ext12.UnifDigest P.dist Ext12.M_PR)
    (hacc : Ext12.aOf P ≤ ENNReal.ofReal Ext12.aAcc)
    (hT : RhoB2.TKSound Ext12.dig9 ShrincsGolfCandidate.Fable.T1.PairDP.tkD180) :
    R97.MaxFormHyp P BlindGame2899.bgsDigestCoveredGT (2 ^ 40) (2 ^ 31 + 2 ^ 20) (ENNReal.ofReal Ext12.c2899)
      (ENNReal.ofReal BGT_cap_pr) :=
  maxFormHyp_2899_GT P hU hacc hT excessIdHyp_holds

theorem ideal_secure_2899_keyavg_GT' {Ω : Type} (σ : ProbComp Ω) (F : Ω → Fin 4 → ℕ → Bool)
    (hPR : Ext12.PRTailHyp σ F)
    (P : Ω → R97.Prm G GoodDigest) (adv : Ω → R97.Adv G Msg GoodDigest) (Q : ℕ) (hQ : 1 ≤ Q) {q : ℝ≥0∞}
    (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31)
    (hdist : ∀ ω, Ext12.UnifDigest (P ω).dist (Ext12.survivors (F ω)).card)
    (hacc : ∀ ω, Ext12.aOf (P ω) ≤ ENNReal.ofReal Ext12.aAcc)
    (hoth : ∀ ω, expectedValue (P ω).oth (fun b => R97.ind (b = true)) ≤ ENNReal.ofReal Ext12.c2899)
    (hFM : ∀ ω, R97.DetFMHyp (P ω) (adv ω) Q (2 ^ 40) q)
    (hT : RhoB2.TKSound Ext12.dig9 ShrincsGolfCandidate.Fable.T1.PairDP.tkD180) :
    expectedValue σ (fun ω => Pr[R97.detBad BlindGame2899.bgsDigestCoveredGT | R97.detGame (P ω) (adv ω) Q (2 ^ 40)]) ≤
      (Q : ℝ≥0∞) / 2 ^ 127 :=
  ideal_secure_2899_keyavg_GT σ F hPR P adv Q hQ hq0 hQq hdist hacc hoth hFM hT excessIdHyp_holds

#print axioms excessIdHyp_holds
#print axioms maxFormHyp_2899_GT'
#print axioms ideal_secure_2899_keyavg_GT'

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16
