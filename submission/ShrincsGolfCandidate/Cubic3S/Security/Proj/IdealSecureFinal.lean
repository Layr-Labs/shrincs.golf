import ShrincsGolfCandidate.Cubic3S.Security.Proj.BlindProjHClose
import ShrincsGolfCandidate.Cubic3S.Security.Proj.BlindProjO2Main
import ShrincsGolfCandidate.Cubic3S.Security.Proj.BadExtRow0Bound
import ShrincsGolfCandidate.Cubic3S.Security.Proj.DetFMBridge
import ShrincsGolfCandidate.Cubic3S.Security.Sim.CapReduce
import ShrincsGolfCandidate.Cubic3S.Security.Sim.PRTail
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.MaxFormO5
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.OccEval
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.MaxForm3S

/-!
# `Cubic3S` Track S4 · Final `IdealSecure` Assembly (`Proj/IdealSecureFinal.lean`)

Assembles the full `IdealSecure (sizes := cubicSizes) idealProgram` proof for FROZEN `Cubic3S`
(`C2+`, `S = 2,851 B`) from:
1. `Sim.Trim.real_le_trimmed`: real game → trimmed game.
2. `Sim.CapReduce.trimmed_ideal_le_plain`: RV64IM memoized+capped signer → uncapped `signPlain`
   (`+ 2^-135`).
3. `Sim.BlindSimC.trimmed_le_detached` & `detachedWin_le_split`: trimmed `signPlain` →
   `Pr[finalBadO] + Pr[finalBadH]`.
4. `ProjO2Main.detached_finalBadO_le_add_badExt_plain`:
   `Pr[finalBadO] ≤ c2899 * E[otherCount] + Pr[BadExtRow0M st.sd]`.
5. `ProjHClose.detached_projH_explicit` & `detached_monotone_sd_le_explicit`:
   lifts `(Pr[finalBadH] + c2899 * E[otherCount])` to `E_E[r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899]`
   and `Pr[BadExtRow0M st.sd]` to `E_E[Pr[BadExtRow0M c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899]]`.
6. `Sim.PRTail` (`PR_BITS = 36`, all 4 layers): `Pr[¬ GoodKey (Fwots E.e.wotsRaw)] ≤ 4 * 2^-172`,
   and `GoodKey → M_PR_FLOOR (126,272,000,000) ≤ MIN_SURVIVORS (127,502,639,566) ≤ (survivors ...).card`.
7. `BadExtRow0Bound`: on good keys, `Pr[BadExtRow0M c.sd | detGame] ≤ 2^-144 + exp(-255)`.
8. `DetFMBridge.detFMHyp_2899` + `Occ3S` (`MaxFormO5` + `OccEval`): on good keys,
   `r97Cost ≤ Q * B_C2PLUS + exp(-255) + θ(Q) * (Q*2^-96 + (Q*2^-96)^2) + θ(Q)^-1 * m2Tot_C2PLUS`.
9. Combined `Q`-dependent `θ(Q)` `O5` closure (`o5_cubic3s_final_closed`): absorbs all additive
   terms (`2^-135 + 2^-144 + 12*2^-172 + 2*exp(-255)`) inside `OccEval`'s `1.22%` headroom to give
   `≤ Q / 2^127` for all `Q ≥ 1`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Proj.Final

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Cubic3S.Security.Sim
open ShrincsGolfCandidate.Cubic3S.Security.Proj.BB
open ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjH
open ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjO2
open ShrincsGolfCandidate.Cubic3S.Security.Proj.BadExt
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.MaxFormO5
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.OccEval
open ShrincsGolfCandidate.Lib.R97 (Prm Core Adv detGame ind ind_of ind_of_not)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
attribute [local irreducible] M_FTS M_WOTS

/-! ### 1. Survivor Identification: `accOK ω` ↔ `Sim.survivors (Fwots ω.wotsRaw)` -/

private theorem prLeaves_div_lt (l : Fin D_LAYERS) {x : ℕ} (hx : x < prLeaves l) :
    x / 2 ^ htHeight l.val < 2 ^ htTreeBits l.val := by
  fin_cases l <;>
    (simp only [prLeaves, HT_INST, htBitOffset, htHeight, htTreeBits] at hx ⊢; omega)

private theorem htSearchCap_eq_htRadix (l : Fin D_LAYERS) :
    htSearchCap M_WOTS l.val = htRadix l.val := by
  unfold htSearchCap M_WOTS
  fin_cases l <;> decide

/-- Map a layer-`l` prefix `x < prLeaves l` to its `WotsLeaf`. -/
def wLeafOf (l : Fin D_LAYERS) {x : ℕ} (hx : x < prLeaves l) : WotsLeaf :=
  ⟨l, ⟨x / 2 ^ htHeight l.val, prLeaves_div_lt l hx⟩,
    ⟨x % 2 ^ htHeight l.val, Nat.mod_lt _ (by positivity)⟩⟩

theorem wLeafOf_inj (l : Fin D_LAYERS) {x y : ℕ} (hx : x < prLeaves l) (hy : y < prLeaves l)
    (heq : wLeafOf l hx = wLeafOf l hy) : x = y := by
  have h1 : x / 2 ^ htHeight l.val = y / 2 ^ htHeight l.val :=
    congrArg (fun w : WotsLeaf => w.tree.val) heq
  have h2 : x % 2 ^ htHeight l.val = y % 2 ^ htHeight l.val :=
    congrArg (fun w : WotsLeaf => w.leaf.val) heq
  rw [← Nat.div_add_mod x (2 ^ htHeight l.val), ← Nat.div_add_mod y (2 ^ htHeight l.val), h1, h2]

theorem wLeafOf_pos (l : Fin D_LAYERS) (pos : Fin HT_INST) :
    wLeafOf l (div_htBitOffset_lt_prLeaves l pos.isLt) = wotsLeafOfPos l pos := by
  unfold wLeafOf wotsLeafOfPos
  congr 1
  apply Fin.ext; dsimp only
  unfold htTree; rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- Layer-`l` prefix failure indicator read directly from `wotsRaw`. -/
noncomputable def Fwots (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (l : Fin D_LAYERS) (x : ℕ) : Bool :=
  if h : x < prLeaves l then
    (firstSome (decodeHWots l.val) (htSearchCap M_WOTS l.val)
      (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val)
        (wotsRaw (wLeafOf l h)))).isNone
  else false

theorem accOK_iff_survivors (ω : Sec) (gd : HMsgOut) :
    accOK ω gd = true ↔ gd.pos ∈ survivors (Fwots ω.wotsRaw) := by
  classical
  unfold accOK survivors
  rw [decide_eq_true_eq, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h l
    have hlt := div_htBitOffset_lt_prLeaves l gd.pos.isLt
    unfold Fwots; rw [dif_pos hlt, wLeafOf_pos l gd.pos]
    have hsome := h l
    unfold plantedWots at hsome
    cases ht : firstSome (decodeHWots l.val) (htSearchCap M_WOTS l.val)
        (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val)
          (ω.wotsRaw (wotsLeafOfPos l gd.pos)))
    · rw [ht] at hsome; simp at hsome
    · rfl
  · intro h l
    have hlt := div_htBitOffset_lt_prLeaves l gd.pos.isLt
    have hF := h l
    unfold Fwots at hF; rw [dif_pos hlt, wLeafOf_pos l gd.pos] at hF
    unfold plantedWots
    cases ht : firstSome (decodeHWots l.val) (htSearchCap M_WOTS l.val)
        (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val)
          (ω.wotsRaw (wotsLeafOfPos l gd.pos)))
    · rw [ht] at hF; simp at hF
    · rfl

theorem card_accOK_eq (ω : Sec) :
    (Finset.univ.filter fun gd : HMsgOut => accOK ω gd = true).card =
      (survivors (Fwots ω.wotsRaw)).card * hmsgBodyCard := by
  have hf : (Finset.univ.filter fun gd : HMsgOut => accOK ω gd = true) =
      Finset.univ.filter fun gd : HMsgOut => gd.pos ∈ survivors (Fwots ω.wotsRaw) :=
    Finset.filter_congr fun gd _ => accOK_iff_survivors ω gd
  rw [hf, ← Fintype.card_subtype,
    Fintype.card_congr (hmsgSplitEquiv.subtypeEquiv
      (p := fun gd => gd.pos ∈ survivors (Fwots ω.wotsRaw))
      (q := fun x : Fin HT_INST × FtsBody => x.1 ∈ survivors (Fwots ω.wotsRaw)) fun _ => Iff.rfl),
    Fintype.card_subtype, ← card_ftsBody]
  have hp : (Finset.univ.filter fun x : Fin HT_INST × FtsBody => x.1 ∈ survivors (Fwots ω.wotsRaw)) =
      survivors (Fwots ω.wotsRaw) ×ˢ (Finset.univ : Finset FtsBody) := by
    ext x; simp
  rw [hp, Finset.card_product, Finset.card_univ]

/-! ### 2. `distF ω` ↔ `Sim.prDigest` + Marginals + `BadExtRow0M` & `MaxForm`/`Cov2` Transfer -/

theorem evalSPMF_eq_of_probOutput_eq {α : Type} {p q : ProbComp α}
    (h : ∀ x : α, Pr[= x | p] = Pr[= x | q]) : 𝒮[p] = 𝒮[q] := by
  apply PMF.ext
  intro o
  cases o with
  | none =>
    show Pr[⊥ | p] = Pr[⊥ | q]
    simp
  | some x => exact h x

theorem evalSPMF_distF_eq_prDigest (ω : Sec) (hS : (survivors (Fwots ω.wotsRaw)).Nonempty) :
    𝒮[distF ω] = 𝒮[prDigest (survivors (Fwots ω.wotsRaw))] := by
  apply evalSPMF_eq_of_probOutput_eq
  intro gd
  obtain ⟨p0, hp0⟩ := hS
  let b0 : FtsBody := (0, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩)
  let gd0 : HMsgOut := hmsgSplitEquiv.symm (p0, b0)
  have hgd0_pos : gd0.pos = p0 := rfl
  have hne : ∃ g : HMsgOut, accOK ω g = true :=
    ⟨gd0, (accOK_iff_survivors ω gd0).mpr (hgd0_pos ▸ hp0)⟩
  rw [probOutput_distF ω gd hne, card_accOK_eq ω]
  by_cases hok : accOK ω gd = true
  · have hmem : gd.pos ∈ survivors (Fwots ω.wotsRaw) := (accOK_iff_survivors ω gd).mp hok
    rw [if_pos hok, probOutput_prDigest_mem hmem, Nat.cast_mul, ENNReal.mul_inv]
    · left; exact_mod_cast (Finset.card_pos.mpr ⟨_, hmem⟩).ne'
    · left; exact ENNReal.natCast_ne_top _
  · have hnm : gd.pos ∉ survivors (Fwots ω.wotsRaw) := fun hm => hok ((accOK_iff_survivors ω gd).mpr hm)
    rw [if_neg hok, probOutput_prDigest_not_mem ⟨p0, hp0⟩ hnm]

theorem evalSPMF_sampleList_congr {D : Type} {d1 d2 : ProbComp D} (hd : 𝒮[d1] = 𝒮[d2]) :
    ∀ n : ℕ, 𝒮[Lib.R97.sampleList d1 n] = 𝒮[Lib.R97.sampleList d2 n]
  | 0 => rfl
  | n + 1 => by
    show 𝒮[d1 >>= fun x => Lib.R97.sampleList d1 n >>= fun xs => pure (x :: xs)] =
         𝒮[d2 >>= fun x => Lib.R97.sampleList d2 n >>= fun xs => pure (x :: xs)]
    rw [Lib.R97ProbBase.evalSPMF_bind_left hd]
    apply evalSPMF_bind_congr'; intro x
    exact Lib.R97ProbBase.evalSPMF_bind_left (evalSPMF_sampleList_congr hd n) _

theorem cov_congr_dist {G D : Type} {P1 P2 : Prm G D} (hd : 𝒮[P1.dist] = 𝒮[P2.dist])
    (covered : List D → D → Prop) (t : List D) :
    Lib.R97.cov P1 covered t = Lib.R97.cov P2 covered t :=
  Lib.R97.ev_congr_S hd _

theorem Ycov_congr_dist {G D : Type} {P1 P2 : Prm G D}
    (hacc : P1.acc = P2.acc) (hd : 𝒮[P1.dist] = 𝒮[P2.dist])
    (covered : List D → D → Prop) (t : List D) :
    Lib.R97.Ycov P1 covered t = Lib.R97.Ycov P2 covered t := by
  unfold Lib.R97.Ycov
  rw [hacc]
  congr 1; funext b
  cases b
  · rfl
  · simp only [ite_true]; exact Lib.R97.ev_congr_S hd _

theorem maxFormHyp_congr_dist {G D : Type} {P1 P2 : Prm G D}
    (hacc : P1.acc = P2.acc) (hdist : 𝒮[P1.dist] = 𝒮[P2.dist])
    {covered : List D → D → Prop} {L M : ℕ} {cc B : ℝ≥0∞}
    (h : Lib.R97.MaxFormHyp P2 covered L M cc B) : Lib.R97.MaxFormHyp P1 covered L M cc B := by
  unfold Lib.R97.MaxFormHyp at h ⊢
  rw [Lib.R97.ev_congr_S (evalSPMF_sampleList_congr hdist (L + M))]
  have hpt : ∀ t, max cc (Lib.R97.Ycov P1 covered t) = max cc (Lib.R97.Ycov P2 covered t) := fun t => by
    rw [Ycov_congr_dist hacc hdist covered t]
  simpa only [hpt] using h

theorem cov2Hyp_congr_dist {G D : Type} {P1 P2 : Prm G D}
    (hdist : 𝒮[P1.dist] = 𝒮[P2.dist])
    {covered : List D → D → Prop} {L M : ℕ} {m₂ : ℝ≥0∞}
    (h : Lib.R97.Cov2Hyp P2 covered L M m₂) : Lib.R97.Cov2Hyp P1 covered L M m₂ := by
  unfold Lib.R97.Cov2Hyp at h ⊢
  rw [Lib.R97.ev_congr_S (evalSPMF_sampleList_congr hdist (L + M))]
  have hpt : ∀ t, Lib.R97.cov P1 covered t ^ 2 = Lib.R97.cov P2 covered t ^ 2 := fun t => by
    rw [cov_congr_dist hdist covered t]
  simpa only [hpt] using h

/-- `Pr[= true | (Pfam ω).acc] ≤ pAcc_C2PLUS` (`4473972 / 2^38`). -/
theorem accProb_Pfam_le (ω : Sec) :
    (Pfam ω).accProb ≤ pAcc_C2PLUS := by
  unfold Lib.R97.Prm.accProb
  rw [Pfam_acc, ← probEvent_eq_eq_probOutput, probEvent_map, probEvent_uniformSample]
  have hcard256 : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  rw [hcard256]
  have hf : (Finset.univ.filter ((fun b => b = true) ∘ accF ω)) =
      Finset.univ.filter fun a : BitVec 256 => accF ω a = true := by ext a; simp
  rw [hf, card_accF_true ω, card_accOK_eq ω]
  have hS : (survivors (Fwots ω.wotsRaw)).card ≤ HT_INST := by
    have := Finset.card_le_univ (survivors (Fwots ω.wotsRaw))
    rwa [Fintype.card_fin] at this
  have hnum : HMSG_MULT * ((survivors (Fwots ω.wotsRaw)).card * hmsgBodyCard) ≤
      HMSG_MULT * (HT_INST * hmsgBodyCard) := by gcongr
  have h256 : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast ((2 ^ 256 : ℕ)),
    ← ENNReal.ofReal_div_of_pos h256]
  unfold pAcc_C2PLUS
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : ((HMSG_MULT * ((survivors (Fwots ω.wotsRaw)).card * hmsgBodyCard) : ℕ) : ℝ) /
      ((2 ^ 256 : ℕ) : ℝ) ≤
      ((HMSG_MULT * (HT_INST * hmsgBodyCard) : ℕ) : ℝ) / ((2 ^ 256 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnum) h256.le
  refine hle.trans ?_
  unfold HMSG_MULT T_GATE Q2_HMSG Q3_HMSG HT_INST hmsgBodyCard PATH_BITS N_MID R_MID N_TERM
  norm_num

/-- Marginal laws of `prDigest S` needed by `BadExtRow0Bound.probEvent_badExtRow0M_le`. -/
theorem prDigest_badExt_le {S : Finset (Fin HT_INST)} (hS : M_PR_FLOOR_BE ≤ S.card) :
    Pr[BadExtRow0M | Lib.R97.sampleList (prDigest S) N_LOAD_BE] ≤ ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
  have hSne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by unfold M_PR_FLOOR_BE; norm_num) hS)
  have hS0 : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hSne).ne'
  have hSt : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hB0 : (hmsgBodyCard : ℝ≥0∞) ≠ 0 := by unfold hmsgBodyCard PATH_BITS N_MID R_MID N_TERM; norm_num
  have hBt : (hmsgBodyCard : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine probEvent_badExtRow0M_le (prDigest S) (by simp) S hS ?_ ?_ ?_
  · intro gd hgd
    by_contra hnm
    have h0 := probOutput_prDigest_not_mem hSne hnm
    rw [mem_support_iff] at hgd; exact hgd h0
  · intro pos hpos b
    rw [probEvent_eq_tsum_ite, tsum_fintype]
    -- Count `gd : HMsgOut` with `gd.pos = pos ∧ gd.path53 = b` via `hmsgSplitEquiv`
    have hterm : ∀ gd : HMsgOut,
        (if gd.pos = pos ∧ gd.path53 = b then Pr[= gd | prDigest S] else 0) =
        if gd.pos = pos ∧ gd.path53 = b then (S.card : ℝ≥0∞)⁻¹ * (hmsgBodyCard : ℝ≥0∞)⁻¹ else 0 := by
      intro gd
      by_cases h : gd.pos = pos ∧ gd.path53 = b
      · rw [if_pos h, if_pos h, probOutput_prDigest_mem (h.1 ▸ hpos)]
      · rw [if_neg h, if_neg h]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (Finset.univ.filter fun gd : HMsgOut => gd.pos = pos ∧ gd.path53 = b).card =
        N_MID ^ R_MID * N_TERM := by
      let e : { gd : HMsgOut // gd.pos = pos ∧ gd.path53 = b } ≃ (Fin R_MID → Fin N_MID) × Fin N_TERM :=
        { toFun := fun g => (g.1.midRanks, g.1.termRank)
          invFun := fun p => ⟨⟨pos, b, p.1, p.2⟩, rfl, rfl⟩
          left_inv := fun ⟨⟨p, q, m, t⟩, hp, hq⟩ => by subst hp; subst hq; rfl
          right_inv := fun ⟨m, t⟩ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e]
      simp [Fintype.card_prod, Fintype.card_pi]
    rw [hcnt]
    have hbody_eq : (hmsgBodyCard : ℝ≥0∞) = ((2 ^ 53 : ℕ) : ℝ≥0∞) * ((N_MID ^ R_MID * N_TERM : ℕ) : ℝ≥0∞) := by
      unfold hmsgBodyCard PATH_BITS
      push_cast; ring
    have hrest0 : ((N_MID ^ R_MID * N_TERM : ℕ) : ℝ≥0∞) ≠ 0 := by unfold N_MID R_MID N_TERM; norm_num
    have hrestt : ((N_MID ^ R_MID * N_TERM : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have h253_0 : ((2 ^ 53 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
    have h253_t : ((2 ^ 53 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [hbody_eq, ENNReal.mul_inv (Or.inl h253_0) (Or.inl h253_t)]
    calc ((N_MID ^ R_MID * N_TERM : ℕ) : ℝ≥0∞) *
            ((S.card : ℝ≥0∞)⁻¹ * (((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ * ((N_MID ^ R_MID * N_TERM : ℕ) : ℝ≥0∞)⁻¹))
        = (S.card : ℝ≥0∞)⁻¹ * ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ *
            (((N_MID ^ R_MID * N_TERM : ℕ) : ℝ≥0∞) * ((N_MID ^ R_MID * N_TERM : ℕ) : ℝ≥0∞)⁻¹) := by ring
      _ = (S.card : ℝ≥0∞)⁻¹ * ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_inv_cancel hrest0 hrestt, mul_one]
  · intro pos hpos
    have hhit : Pr[fun gd : HMsgOut => gd.pos = pos | prDigest S] = (S.card : ℝ≥0∞)⁻¹ := by
      rw [probEvent_eq_tsum_ite, tsum_fintype]
      have hterm : ∀ gd : HMsgOut,
          (if gd.pos = pos then Pr[= gd | prDigest S] else 0) =
          if gd.pos = pos then (S.card : ℝ≥0∞)⁻¹ * (hmsgBodyCard : ℝ≥0∞)⁻¹ else 0 := by
        intro gd
        by_cases h : gd.pos = pos
        · rw [if_pos h, if_pos h, probOutput_prDigest_mem (h ▸ hpos)]
        · rw [if_neg h, if_neg h]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter fun gd : HMsgOut => gd.pos = pos).card = hmsgBodyCard := by
        let e : { gd : HMsgOut // gd.pos = pos } ≃ FtsBody :=
          { toFun := fun g => (hmsgSplitEquiv g.1).2
            invFun := fun b => ⟨hmsgSplitEquiv.symm (pos, b), by
              change (hmsgSplitEquiv (hmsgSplitEquiv.symm (pos, b))).1 = pos
              rw [Equiv.apply_symm_apply]⟩
            left_inv := fun ⟨g, hg⟩ => Subtype.ext (by
              dsimp only
              have hp : (pos, (hmsgSplitEquiv g).2) = hmsgSplitEquiv g := by
                apply Prod.ext
                · exact hg.symm
                · rfl
              rw [hp, Equiv.symm_apply_apply])
            right_inv := fun b => by simp }
        rw [← Fintype.card_subtype, Fintype.card_congr e, card_ftsBody]
      rw [hcnt, ← mul_assoc, mul_comm (hmsgBodyCard : ℝ≥0∞), mul_assoc,
        ENNReal.mul_inv_cancel hB0 hBt, mul_one]
    have hsum1 : Pr[fun gd : HMsgOut => gd.pos = pos | prDigest S] +
        Pr[fun gd : HMsgOut => gd.pos ≠ pos | prDigest S] = 1 := by
      rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
      have hall : ∀ gd : HMsgOut,
          (if gd.pos = pos then Pr[= gd | prDigest S] else 0) +
          (if gd.pos ≠ pos then Pr[= gd | prDigest S] else 0) = Pr[= gd | prDigest S] := by
        intro gd; by_cases h : gd.pos = pos <;> simp [h]
      simp_rw [hall]
      rw [tsum_probOutput_eq_sub, probFailure_eq_zero, tsub_zero]
    rw [hhit] at hsum1
    have hfin : (S.card : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hS0
    rw [add_comm] at hsum1; exact ENNReal.eq_sub_of_add_eq hfin hsum1

/-- Good-key `BadExtRow0M` bound directly on `detGame (Pfam E.e) (Aof E adv Q) Q L2899`. -/
theorem detGame_badExtRow0M_Pfam_le (E : ProjH.Env) (adv : Adversary cubicSizes)
    {Q : ℕ} (hQ : Q ≤ 2 ^ 127)
    (hgood : M_PR_FLOOR_BE ≤ (survivors (Fwots E.e.wotsRaw)).card) :
    Pr[fun c => BadExtRow0M c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899] ≤
      ((2 : ℝ≥0∞) ^ 144)⁻¹ + ENNReal.ofReal (Real.exp (-255)) := by
  have hS : (survivors (Fwots E.e.wotsRaw)).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by unfold M_PR_FLOOR_BE; norm_num) hgood)
  have hline : ∀ r i, (Pfam E.e).line r i = r + (i : ZMod (2 ^ 97)) := fun _ _ => rfl
  have hr0 : ∀ r, Pr[= r | (Pfam E.e).r0Dist] = ((2 : ℝ≥0∞) ^ 97)⁻¹ := by
    intro r
    rw [Pfam_r0Dist, P2899_r0Dist, probOutput_uniformSample]
    simp [G97]; norm_num
  obtain ⟨hFM, hqt, hQq⟩ := Lib.R97.detFMHyp_2899 (Pfam E.e) hline hr0 (Aof E adv Q) Q L2899 hQ
  have htr := detGame_monotone_bad_le (Pfam E.e) (Aof E adv Q) Q L2899 (2 ^ 31 + 2 ^ 20)
    BadExtRow0M (fun hsub => badExtRow0M_mono hsub)
  refine htr.trans (add_le_add ?_ (Lib.EarlyTail.tail_cap_le hFM hqt hQq))
  have hlen : L2899 + (2 ^ 31 + 2 ^ 20) = N_LOAD_BE := by unfold L2899 N_LOAD_BE; decide
  rw [hlen]
  have hdist : 𝒮[(Pfam E.e).dist] = 𝒮[prDigest (survivors (Fwots E.e.wotsRaw))] :=
    evalSPMF_distF_eq_prDigest E.e hS
  rw [Lib.R97.probEvent_eq_ev_ind, Lib.R97.ev_congr_S (evalSPMF_sampleList_congr hdist N_LOAD_BE),
    ← Lib.R97.probEvent_eq_ev_ind]
  exact prDigest_badExt_le hgood

/-! ### 3. PR-Tail Concentration on `sampleEnv` (`Pr[¬ GoodKey] ≤ 4 * 2^-172`) -/

private theorem ev_finset_sum' {ι α : Type} (mx : ProbComp α) (s : Finset ι)
    (f : ι → α → ℝ≥0∞) :
    expectedValue mx (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expectedValue mx (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact Lib.R97.ev_const mx 0
  | cons a s ha ih => simp only [Finset.sum_cons]; rw [expectedValue_add, ih]

private theorem expectedValue_const_mul {α : Type} (mx : ProbComp α) (c : ℝ≥0∞)
    (f : α → ℝ≥0∞) :
    expectedValue mx (fun x => c * f x) = c * expectedValue mx f := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  ring

private theorem probEvent_true_probComp {α : Type} (p : ProbComp α) :
    Pr[fun _ : α => True | p] = 1 := by
  rw [Lib.R97.probEvent_eq_ev_ind]
  have h1 : (fun _ : α => ind True) = fun _ => (1 : ℝ≥0∞) := by
    funext _; exact ind_of trivial
  rw [h1]; exact Lib.R97.ev_const p 1

private theorem probEvent_false_probComp {α : Type} (p : ProbComp α) :
    Pr[fun _ : α => False | p] = 0 := by
  rw [Lib.R97.probEvent_eq_ev_ind]
  have h0 : (fun _ : α => ind False) = fun _ => (0 : ℝ≥0∞) := by
    funext _; exact ind_of_not not_false
  rw [h0]; exact Lib.R97.ev_const p 0

private theorem tsum_probOutput_probComp {α : Type} (p : ProbComp α) :
    (∑' x : α, Pr[= x | p]) = 1 := by
  have h := Lib.R97.ev_const p 1
  simp only [expectedValue_def, mul_one] at h
  exact h

private theorem probEvent_mono_probComp {α : Type} (p : ProbComp α) {E1 E2 : α → Prop}
    (h : ∀ x, E1 x → E2 x) : Pr[E1 | p] ≤ Pr[E2 | p] :=
  probEvent_mono fun x _ hx => h x hx

theorem probEvent_sampleVec_prefix (P : BitVec 256 → Prop) [DecidablePred P] :
    ∀ (R M : ℕ) (hR : R ≤ M),
      Pr[fun v : Fin M → BitVec 256 => ∀ i : Fin R, P (v ⟨i.val, lt_of_lt_of_le i.isLt hR⟩) |
        sampleVec M] =
        (Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) ^ R
  | 0, M, _ => by
    simp only [pow_zero]
    rw [show (fun _ : Fin M → BitVec 256 => ∀ i : Fin 0, P _) = fun _ => True by
      funext _; exact propext ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩]
    exact probEvent_true_probComp _
  | R + 1, 0, hR => by omega
  | R + 1, M + 1, hR => by
    have hR' : R ≤ M := Nat.le_of_succ_le_succ hR
    have hsplit : ∀ (y : BitVec 256) (tail : Fin M → BitVec 256),
        (∀ i : Fin (R + 1), P (Fin.cons (α := fun _ => BitVec 256) y tail ⟨i.val, lt_of_lt_of_le i.isLt hR⟩)) ↔
          (P y ∧ ∀ j : Fin R, P (tail ⟨j.val, lt_of_lt_of_le j.isLt hR'⟩)) := by
      intro y tail
      constructor
      · intro h
        refine ⟨by simpa using h 0, fun j => ?_⟩
        have hj := h j.succ
        have heq : (⟨j.succ.val, lt_of_lt_of_le j.succ.isLt hR⟩ : Fin (M + 1)) =
            (⟨j.val, lt_of_lt_of_le j.isLt hR'⟩ : Fin M).succ := rfl
        rw [heq, Fin.cons_succ] at hj
        exact hj
      · rintro ⟨hy, ht⟩ i
        refine Fin.cases (by simpa using hy) (fun j => ?_) i
        have heq : (⟨j.succ.val, lt_of_lt_of_le j.succ.isLt hR⟩ : Fin (M + 1)) =
            (⟨j.val, lt_of_lt_of_le j.isLt hR'⟩ : Fin M).succ := rfl
        rw [heq, Fin.cons_succ]
        exact ht j
    show Pr[_ | ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail)] = _
    rw [probEvent_bind_eq_tsum]
    have hinner : ∀ y : BitVec 256,
        Pr[fun v : Fin (M + 1) → BitVec 256 => ∀ i : Fin (R + 1), P (v ⟨i.val, lt_of_lt_of_le i.isLt hR⟩) |
          sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail)] =
        (if P y then (Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) ^ R else 0) := by
      intro y
      rw [bind_pure_comp, probEvent_map]
      have heq : ((fun v : Fin (M + 1) → BitVec 256 =>
            ∀ i : Fin (R + 1), P (v ⟨i.val, lt_of_lt_of_le i.isLt hR⟩)) ∘ Fin.cons (α := fun _ => BitVec 256) y) =
          (fun tail => P y ∧ ∀ j : Fin R, P (tail ⟨j.val, lt_of_lt_of_le j.isLt hR'⟩)) :=
        funext fun tail => propext (hsplit y tail)
      rw [heq]
      by_cases hy : P y
      · rw [if_pos hy]
        simp only [hy, true_and]
        exact probEvent_sampleVec_prefix P R M hR'
      · rw [if_neg hy]
        rw [show (fun tail : Fin M → BitVec 256 => P y ∧ ∀ j : Fin R, P (tail ⟨j.val, lt_of_lt_of_le j.isLt hR'⟩)) =
            fun _ => False from funext fun _ => propext (by simp [hy])]
        exact probEvent_false_probComp _
    simp_rw [hinner]
    rw [pow_succ']
    calc ∑' y : BitVec 256, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
            (if P y then Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R else 0)
        = ∑' y : BitVec 256,
            (if P y then Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0) *
              Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R :=
            tsum_congr fun y => by split_ifs <;> ring
      _ = (∑' y : BitVec 256, if P y then Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0) *
            Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R := ENNReal.tsum_mul_right
      _ = Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
            Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R := by
            rw [probEvent_eq_tsum_ite]

theorem prob_wotsLeaf_fail (l : Fin D_LAYERS) :
    Pr[fun v : Fin M_WOTS → BitVec 256 =>
        (firstSome (decodeHWots l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v)).isNone = true |
        sampleVec M_WOTS] ≤ ENNReal.ofReal (((2 : ℝ) ^ PR_BITS)⁻¹) := by
  classical
  have hRM : htRadix l.val ≤ M_WOTS := by
    rw [← htSearchCap_eq_htRadix l]; exact htSearchCap_le M_WOTS l.val
  have hle : Pr[fun v : Fin M_WOTS → BitVec 256 =>
        (firstSome (decodeHWots l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v)).isNone = true |
        sampleVec M_WOTS] ≤
      Pr[fun v : Fin M_WOTS → BitVec 256 =>
        ∀ i : Fin (htRadix l.val), decodeHWots l.val (v ⟨i.val, lt_of_lt_of_le i.isLt hRM⟩) = none |
        sampleVec M_WOTS] := by
    refine probEvent_mono_probComp (sampleVec M_WOTS) fun v hv i => ?_
    have hnone : firstSome (decodeHWots l.val) (htSearchCap M_WOTS l.val)
        (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v) = none :=
      Option.isNone_iff_eq_none.mp hv
    have hspec := (firstSome_none_spec (decodeHWots l.val) (htSearchCap M_WOTS l.val) _ hnone).1
    have hi : i.val < htSearchCap M_WOTS l.val := by rw [htSearchCap_eq_htRadix l]; exact i.isLt
    exact hspec i.val hi
  refine hle.trans ?_
  rw [probEvent_sampleVec_prefix (fun a => decodeHWots l.val a = none) (htRadix l.val) M_WOTS hRM]
  have hcard256 : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  rw [probEvent_uniformSample, hcard256,
    show (Finset.univ.filter fun a : BitVec 256 => decodeHWots l.val a = none).card =
      rejCount l.val from card_decodeHWots_none l.val l.isLt]
  have h256 : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast ((2 ^ 256 : ℕ)),
    ← ENNReal.ofReal_div_of_pos h256, ← ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) h256.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 by norm_num]
  exact rej_ratio_pow_le l.val l.isLt

theorem probEvent_sampleFn_forall {ι α : Type} [DecidableEq ι]
    (dflt : α) (dist : ProbComp α) (P : ι → α → Prop) [∀ i, DecidablePred (P i)] :
    ∀ (xs : List ι), xs.Nodup →
      ∀ (T : Finset ι), (∀ w ∈ T, w ∈ xs) →
        Pr[fun f : ι → α => ∀ w ∈ T, P w (f w) | sampleFn xs dflt dist] =
          ∏ w ∈ T, Pr[P w | dist]
  | [], _, T, hT => by
    have hTe : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by simpa using hT w hw
    subst hTe
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    exact probEvent_true_probComp _
  | x :: xs, hnd, T, hT => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hnd_xs⟩ := hnd
    have hstep : sampleFn (x :: xs) dflt dist =
        (dist >>= fun v => sampleFn xs dflt dist >>= fun f => pure (Function.update f x v)) := rfl
    rw [hstep, probEvent_bind_eq_tsum]
    by_cases hxT : x ∈ T
    · set T' := T.erase x
      have hT' : ∀ w ∈ T', w ∈ xs := by
        intro w hw
        have hne : w ≠ x := (Finset.mem_erase.mp hw).1
        rcases List.mem_cons.mp (hT w (Finset.mem_erase.mp hw).2) with rfl | hm
        · exact absurd rfl hne
        · exact hm
      have hinner : ∀ v : α,
          Pr[fun f : ι → α => ∀ w ∈ T, P w (f w) |
            sampleFn xs dflt dist >>= fun f => pure (Function.update f x v)] =
          if P x v then ∏ w ∈ T', Pr[P w | dist] else 0 := by
        intro v
        rw [bind_pure_comp, probEvent_map]
        have hiff : ∀ f : ι → α,
            (∀ w ∈ T, P w (Function.update f x v w)) ↔ (P x v ∧ ∀ w ∈ T', P w (f w)) := by
          intro f
          constructor
          · intro h
            refine ⟨by simpa using h x hxT, fun w hw => ?_⟩
            have hne : w ≠ x := (Finset.mem_erase.mp hw).1
            simpa [Function.update_of_ne hne] using h w (Finset.mem_erase.mp hw).2
          · rintro ⟨hx, ht⟩ w hw
            by_cases hwx : w = x
            · subst hwx; simpa using hx
            · simpa [Function.update_of_ne hwx] using ht w (Finset.mem_erase.mpr ⟨hwx, hw⟩)
        rw [show ((fun f : ι → α => ∀ w ∈ T, P w (f w)) ∘ fun f => Function.update f x v) =
            (fun f => P x v ∧ ∀ w ∈ T', P w (f w)) from funext fun f => propext (hiff f)]
        by_cases hv : P x v
        · rw [if_pos hv]
          simp only [hv, true_and]
          exact probEvent_sampleFn_forall dflt dist P xs hnd_xs T' hT'
        · rw [if_neg hv]
          have hfeq : (fun f : ι → α => P x v ∧ ∀ w ∈ T', P w (f w)) = fun _ => False :=
            funext fun _ => propext (by simp [hv])
          rw [hfeq]
          exact probEvent_false_probComp _
      simp_rw [hinner]
      rw [← Finset.mul_prod_erase T (fun w => Pr[P w | dist]) hxT]
      calc ∑' v : α, Pr[= v | dist] * (if P x v then ∏ w ∈ T', Pr[P w | dist] else 0)
          = ∑' v : α, (if P x v then Pr[= v | dist] else 0) * ∏ w ∈ T', Pr[P w | dist] :=
              tsum_congr fun v => by split_ifs <;> ring
        _ = (∑' v : α, if P x v then Pr[= v | dist] else 0) * ∏ w ∈ T', Pr[P w | dist] :=
              ENNReal.tsum_mul_right
        _ = Pr[P x | dist] * ∏ w ∈ T', Pr[P w | dist] := by rw [probEvent_eq_tsum_ite]
    · have hT' : ∀ w ∈ T, w ∈ xs := by
        intro w hw
        have hne : w ≠ x := fun h => hxT (h ▸ hw)
        rcases List.mem_cons.mp (hT w hw) with rfl | hm
        · exact absurd rfl hne
        · exact hm
      have hinner : ∀ v : α,
          Pr[fun f : ι → α => ∀ w ∈ T, P w (f w) |
            sampleFn xs dflt dist >>= fun f => pure (Function.update f x v)] =
          ∏ w ∈ T, Pr[P w | dist] := by
        intro v
        rw [bind_pure_comp, probEvent_map]
        have hiff : ∀ f : ι → α,
            (∀ w ∈ T, P w (Function.update f x v w)) ↔ (∀ w ∈ T, P w (f w)) := by
          intro f
          refine forall₂_congr fun w hw => ?_
          have hne : w ≠ x := fun h => hxT (h ▸ hw)
          simp [Function.update_of_ne hne]
        rw [show ((fun f : ι → α => ∀ w ∈ T, P w (f w)) ∘ fun f => Function.update f x v) =
            (fun f => ∀ w ∈ T, P w (f w)) from funext fun f => propext (hiff f)]
        exact probEvent_sampleFn_forall dflt dist P xs hnd_xs T hT'
      simp_rw [hinner]
      rw [ENNReal.tsum_mul_right, tsum_probOutput_probComp dist, one_mul]

/-- Concentration tail on `sampleEnv`: `Pr[¬ GoodKey (Fwots E.e.wotsRaw)] ≤ 4 * 2^-172`. -/
theorem prob_not_goodKey_sampleEnv (Q : ℕ) (adv : Adversary cubicSizes) :
    Pr[fun E : ProjH.Env => ¬ GoodKey (Fwots E.e.wotsRaw) |
      sampleEnv (allDomain signPlain Q adv) adv] ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) := by
  classical
  set D := allDomain signPlain Q adv
  have hlayer : ∀ l : Fin D_LAYERS,
      Pr[fun E : ProjH.Env => kFail l ≤ failCount (Fwots E.e.wotsRaw) l | sampleEnv D adv] ≤
        ENNReal.ofReal (((2 : ℝ) ^ 172)⁻¹) := by
    intro l
    have hlaw : Pr[fun E : ProjH.Env => kFail l ≤ failCount (Fwots E.e.wotsRaw) l | sampleEnv D adv] =
        Pr[fun wotsRaw => kFail l ≤ failCount (Fwots wotsRaw) l |
          sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)] := by
      have hcomp : Pr[fun E : ProjH.Env => kFail l ≤ failCount (Fwots E.e.wotsRaw) l | sampleEnv D adv] =
          Pr[fun wotsRaw => kFail l ≤ failCount (Fwots wotsRaw) l |
            (fun E : ProjH.Env => E.e.wotsRaw) <$> sampleEnv D adv] :=
        (probEvent_map (mx := sampleEnv D adv) (f := fun E : ProjH.Env => E.e.wotsRaw)
          (q := fun wotsRaw => kFail l ≤ failCount (Fwots wotsRaw) l)).symm
      rw [hcomp, Lib.R97.probEvent_eq_ev_ind, Lib.R97.probEvent_eq_ev_ind]
      exact Lib.R97.ev_congr_S (sampleEnv_wotsRaw_law D adv) _
    rw [hlaw]
    set μ := sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)
    have hunion : Pr[fun wotsRaw => kFail l ≤ failCount (Fwots wotsRaw) l | μ] ≤
        ∑ S ∈ (Finset.range (prLeaves l)).powersetCard (kFail l),
          Pr[fun wotsRaw => ∀ x ∈ S, Fwots wotsRaw l x = true | μ] := by
      rw [Lib.R97.probEvent_eq_ev_ind]
      simp only [Lib.R97.probEvent_eq_ev_ind]
      rw [← ev_finset_sum']
      refine expectedValue_mono μ fun wotsRaw => ?_
      by_cases hk : kFail l ≤ failCount (Fwots wotsRaw) l
      · unfold failCount at hk
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hk
        have hSm : S ∈ (Finset.range (prLeaves l)).powersetCard (kFail l) :=
          Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩
        have hS : ∀ x ∈ S, Fwots wotsRaw l x = true := fun x hx => (Finset.mem_filter.mp (hSsub hx)).2
        calc ind (kFail l ≤ failCount (Fwots wotsRaw) l) ≤ 1 := by
                unfold ind; split_ifs <;> simp
          _ = ind (∀ x ∈ S, Fwots wotsRaw l x = true) := (ind_of hS).symm
          _ ≤ ∑ S' ∈ (Finset.range (prLeaves l)).powersetCard (kFail l),
                ind (∀ x ∈ S', Fwots wotsRaw l x = true) :=
              Finset.single_le_sum (f := fun S' => ind (∀ x ∈ S', Fwots wotsRaw l x = true))
                (fun _ _ => bot_le) hSm
      · rw [ind_of_not hk]; exact bot_le
    have hSterm : ∀ S ∈ (Finset.range (prLeaves l)).powersetCard (kFail l),
        Pr[fun wotsRaw => ∀ x ∈ S, Fwots wotsRaw l x = true | μ] ≤
          (ENNReal.ofReal (((2 : ℝ) ^ PR_BITS)⁻¹)) ^ (kFail l) := by
      intro S hSm
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSm
      let T : Finset WotsLeaf := S.attach.image fun x =>
        wLeafOf l (Finset.mem_range.mp (hSsub x.2))
      have hTcard : T.card = kFail l := by
        rw [Finset.card_image_of_injective]
        · simpa using hScard
        · intro a b hab; exact Subtype.ext (wLeafOf_inj l _ _ hab)
      let Pfail : WotsLeaf → (Fin M_WOTS → BitVec 256) → Prop := fun _ v =>
        (firstSome (decodeHWots l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v)).isNone = true
      have hev : (fun wotsRaw => ∀ x ∈ S, Fwots wotsRaw l x = true) =
          (fun wotsRaw => ∀ w ∈ T, Pfail w (wotsRaw w)) := by
        funext wotsRaw; apply propext
        constructor
        · intro h w hw
          obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hw
          have hxlt := Finset.mem_range.mp (hSsub hx)
          have hfx := h x hx
          unfold Fwots at hfx; rwa [dif_pos hxlt] at hfx
        · intro h x hx
          have hxlt := Finset.mem_range.mp (hSsub hx)
          have hwT : wLeafOf l hxlt ∈ T := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
          unfold Fwots; rw [dif_pos hxlt]; exact h _ hwT
      rw [hev]
      have hwMem : ∀ w ∈ T, w ∈ listWots D := by
        intro w hw
        apply mem_listWots_allDomain signPlain Q adv w
        obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hw
        have hxlt := Finset.mem_range.mp (hSsub hx)
        intro hl0
        have hlEq : l = ⟨0, by decide⟩ := Fin.ext hl0
        have h512 : 2 ^ htHeight l.val = 512 := by subst hlEq; decide
        have hpr : prLeaves l = HT_INST := by subst hlEq; unfold prLeaves htBitOffset; simp
        have hdiv : x / 2 ^ htHeight l.val * 512 + x % 2 ^ htHeight l.val = x := by
          rw [h512, mul_comm, Nat.div_add_mod]
        simpa [wLeafOf, hdiv, hpr] using hxlt
      rw [probEvent_sampleFn_forall (fun _ => 0) (sampleVec M_WOTS) Pfail (listWots D)
        (listWots_nodup D) T hwMem]
      calc ∏ w ∈ T, Pr[Pfail w | sampleVec M_WOTS]
          ≤ ∏ _w ∈ T, ENNReal.ofReal (((2 : ℝ) ^ PR_BITS)⁻¹) :=
            Finset.prod_le_prod' fun _ _ => prob_wotsLeaf_fail l
        _ = (ENNReal.ofReal (((2 : ℝ) ^ PR_BITS)⁻¹)) ^ T.card := by rw [Finset.prod_const]
        _ = (ENNReal.ofReal (((2 : ℝ) ^ PR_BITS)⁻¹)) ^ (kFail l) := by rw [hTcard]
    calc Pr[fun wotsRaw => kFail l ≤ failCount (Fwots wotsRaw) l | μ]
        ≤ ∑ S ∈ (Finset.range (prLeaves l)).powersetCard (kFail l),
            Pr[fun wotsRaw => ∀ x ∈ S, Fwots wotsRaw l x = true | μ] := hunion
      _ ≤ ∑ _S ∈ (Finset.range (prLeaves l)).powersetCard (kFail l),
            (ENNReal.ofReal (((2 : ℝ) ^ PR_BITS)⁻¹)) ^ (kFail l) := Finset.sum_le_sum hSterm
      _ = ENNReal.ofReal (((prLeaves l).choose (kFail l) : ℝ) * (((2 : ℝ) ^ PR_BITS)⁻¹) ^ (kFail l)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity)]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ 172)⁻¹) := ENNReal.ofReal_le_ofReal (conc_layer_bound l)
  -- Union bound over `l : Fin D_LAYERS`
  have hsub : ∀ E : ProjH.Env, ¬ GoodKey (Fwots E.e.wotsRaw) →
      ∃ l : Fin D_LAYERS, kFail l ≤ failCount (Fwots E.e.wotsRaw) l := by
    intro E hng; unfold GoodKey at hng; push Not at hng; exact hng
  calc Pr[fun E : ProjH.Env => ¬ GoodKey (Fwots E.e.wotsRaw) | sampleEnv D adv]
      ≤ Pr[fun E : ProjH.Env => ∃ l : Fin D_LAYERS, kFail l ≤ failCount (Fwots E.e.wotsRaw) l | sampleEnv D adv] :=
        probEvent_mono fun E _ h => hsub E h
    _ ≤ ∑ l : Fin D_LAYERS, Pr[fun E : ProjH.Env => kFail l ≤ failCount (Fwots E.e.wotsRaw) l | sampleEnv D adv] := by
        rw [Lib.R97.probEvent_eq_ev_ind]
        simp only [Lib.R97.probEvent_eq_ev_ind]
        rw [← ev_finset_sum']
        refine expectedValue_mono _ fun E => ?_
        by_cases h : ∃ l : Fin D_LAYERS, kFail l ≤ failCount (Fwots E.e.wotsRaw) l
        · obtain ⟨l, hl⟩ := h
          rw [ind_of ⟨l, hl⟩]
          calc (1 : ℝ≥0∞) = ind (kFail l ≤ failCount (Fwots E.e.wotsRaw) l) := (ind_of hl).symm
            _ ≤ ∑ l' : Fin D_LAYERS, ind (kFail l' ≤ failCount (Fwots E.e.wotsRaw) l') :=
                Finset.single_le_sum (f := fun l' : Fin D_LAYERS => ind (kFail l' ≤ failCount (Fwots E.e.wotsRaw) l'))
                  (fun _ _ => bot_le) (Finset.mem_univ l)
        · rw [ind_of_not h]; exact bot_le
    _ ≤ ∑ _l : Fin D_LAYERS, ENNReal.ofReal (((2 : ℝ) ^ 172)⁻¹) := Finset.sum_le_sum fun l _ => hlayer l
    _ = ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by norm_num)]
        simp [D_LAYERS]

/-! ### 4. Bad-Key (`r97Cost ≤ 2`) & Good-Key (`Occ3S` + `O5`) Assembly -/

theorem runO_snd_le {G Msg D : Type} [DecidableEq G] [DecidableEq Msg] (P : Prm G D) :
    ∀ (adv : Adv G Msg D) (rem srem : ℕ) (s : Lib.R97.St G Msg D)
      (p : Lib.R97.St G Msg D × ℕ), p ∈ support (Lib.R97.Refined.runO P adv rem srem s) → p.2 ≤ rem := by
  intro adv
  induction adv with
  | done =>
    intro rem srem s p hp
    simp only [Lib.R97.Refined.runO, support_pure, Set.mem_singleton_iff] at hp
    rw [hp]; exact Nat.zero_le _
  | hq r m k ih =>
    intro rem srem s p hp
    cases rem with
    | zero =>
      simp only [Lib.R97.Refined.runO, support_pure, Set.mem_singleton_iff] at hp; rw [hp]
    | succ rem =>
      simp only [Lib.R97.Refined.runO, mem_support_bind_iff] at hp
      obtain ⟨q, _, hq⟩ := hp
      exact Nat.le_succ_of_le (ih q.1 rem srem q.2 p hq)
  | sign m k ih =>
    intro rem srem s p hp
    cases rem with
    | zero =>
      simp only [Lib.R97.Refined.runO, support_pure, Set.mem_singleton_iff] at hp; rw [hp]
    | succ rem =>
      cases srem with
      | zero =>
        simp only [Lib.R97.Refined.runO, support_pure, Set.mem_singleton_iff] at hp
        rw [hp]; exact Nat.zero_le _
      | succ srem =>
        simp only [Lib.R97.Refined.runO, mem_support_bind_iff] at hp
        obtain ⟨q, _, hq⟩ := hp
        exact Nat.le_succ_of_le (ih q.1 rem srem q.2 p hq)
  | other k ih =>
    intro rem srem s p hp
    cases rem with
    | zero =>
      simp only [Lib.R97.Refined.runO, support_pure, Set.mem_singleton_iff] at hp; rw [hp]
    | succ rem =>
      simp only [Lib.R97.Refined.runO, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨s', _, q, hq, rfl⟩ := hp
      exact Nat.succ_le_succ (ih rem srem s' q hq)

theorem c2899_eq_c_C2PLUS : c2899 = c_C2PLUS := by
  unfold c2899 Lib.Kernel.fr SiteMass.cNum SiteMass.cDen c_C2PLUS
  rw [Rat.cast_div, Rat.cast_add, Rat.cast_pow, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, ENNReal.ofReal_div_of_pos (by positivity)]
  norm_num

theorem c2899_mul_le_one {Q : ℕ} (hQ : Q ≤ 2 ^ 127) : c2899 * (Q : ℝ≥0∞) ≤ 1 := by
  rw [c2899_eq_c_C2PLUS]
  unfold c_C2PLUS
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hQr : (Q : ℝ) ≤ (2 : ℝ) ^ 127 := by exact_mod_cast hQ
  have h1 : (((2 ^ 58 + 67 : ℚ) / (67 * 2 ^ 179 : ℚ) : ℚ) : ℝ) * (Q : ℝ) ≤
      (((2 ^ 58 + 67 : ℚ) / (67 * 2 ^ 179 : ℚ) : ℚ) : ℝ) * (2 : ℝ) ^ 127 :=
    mul_le_mul_of_nonneg_left hQr (by norm_num)
  refine h1.trans ?_
  norm_num

theorem r97Cost_le_two {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    (P : Prm G D) (covered : List D → D → Prop)
    (adv : Adv G Msg D) {Q L : ℕ} (hQ : Q ≤ 2 ^ 127) :
    Lib.R97.Refined.r97Cost P covered c2899 adv Q L ≤ 2 := by
  unfold Lib.R97.Refined.r97Cost
  have h1 : Pr[Lib.R97.Refined.detBadH covered | detGame P adv Q L] ≤ 1 := probEvent_le_one
  have h2 : expectedValue (Lib.R97.Refined.detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) ≤ (Q : ℝ≥0∞) := by
    have hsupp : ∀ p ∈ support (Lib.R97.Refined.detGameO P adv Q L), (p.2 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) := by
      intro p hp
      unfold Lib.R97.Refined.detGameO at hp
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact_mod_cast runO_snd_le P adv Q L (Lib.R97.initSt [] []) q hq
    calc expectedValue (Lib.R97.Refined.detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞))
        ≤ expectedValue (Lib.R97.Refined.detGameO P adv Q L) (fun _ => (Q : ℝ≥0∞)) :=
          expectedValue_mono_of_support hsupp
      _ = (Q : ℝ≥0∞) := Lib.R97.ev_const _ _
  have h3 : c2899 * expectedValue (Lib.R97.Refined.detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) ≤ 1 :=
    (mul_le_mul' le_rfl h2).trans (c2899_mul_le_one hQ)
  calc Pr[Lib.R97.Refined.detBadH covered | detGame P adv Q L] +
        c2899 * expectedValue (Lib.R97.Refined.detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞))
      ≤ 1 + 1 := add_le_add h1 h3
    _ = 2 := by norm_num

/-- Track S2 (`Occ3S`) coverage moment interface for `prDigest S` when `M_PR_FLOOR ≤ S.card`. -/
structure Occ3SCert : Prop where
  cov1 : ∀ (P : Prm G97 HMsgOut) (S : Finset (Fin HT_INST)),
    M_PR_FLOOR ≤ S.card → P.dist = prDigest S →
    expectedValue (Lib.R97.sampleList P.dist N_LOAD) (fun t => Lib.R97.cov P covGT t) ≤ muTot_C2PLUS
  cov2 : ∀ (P : Prm G97 HMsgOut) (S : Finset (Fin HT_INST)),
    M_PR_FLOOR ≤ S.card → P.dist = prDigest S →
    Lib.R97.Cov2Hyp P covGT (2 ^ 40) (2 ^ 31 + 2 ^ 20) m2Tot_C2PLUS

/-- From `Occ3SCert.cov1` + `P.accProb ≤ pAcc_C2PLUS` + `MaxFormO5.maxFormHyp_of_mean`, obtain
    the linear `MaxFormHyp` at `B_C2PLUS = c_C2PLUS + pAcc_C2PLUS * muTot_C2PLUS`. -/
theorem maxFormHyp_of_occ3s (hOcc : Occ3SCert) (P : Prm G97 HMsgOut) (S : Finset (Fin HT_INST))
    (hS : M_PR_FLOOR ≤ S.card) (hdist : P.dist = prDigest S)
    (hacc : P.accProb ≤ pAcc_C2PLUS) :
    Lib.R97.MaxFormHyp P covGT (2 ^ 40) (2 ^ 31 + 2 ^ 20) c_C2PLUS B_C2PLUS := by
  unfold B_C2PLUS
  apply maxFormHyp_of_mean
  have hY : ∀ t : List HMsgOut, Lib.R97.Ycov P covGT t = P.accProb * Lib.R97.cov P covGT t := by
    intro t
    unfold Lib.R97.Ycov Lib.R97.Prm.accProb Lib.R97.cov
    rw [expectedValue_def, tsum_fintype]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
  simp_rw [hY]
  rw [expectedValue_const_mul]
  exact mul_le_mul' hacc (hOcc.cov1 P S hS hdist)

/-- Combined `O5` arithmetic closure including ALL additive terms (`CapReduce` `2^-135`,
    `BadExtRow0M` `2^-144 + exp(-255)`, `PRTail` `12 * 2^-172`). -/
theorem o5_cubic3s_final_closed (Q : ℕ) (hQ1 : 1 ≤ Q) :
    ∃ θ : ℝ≥0∞, θ ≠ 0 ∧ θ ≠ ⊤ ∧
      (Q : ℝ≥0∞) * B_C2PLUS + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
          θ⁻¹ * m2Tot_C2PLUS) +
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) +
         ((2 : ℝ≥0∞) ^ 144)⁻¹ + ENNReal.ofReal (Real.exp (-255)) +
         3 * ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹)) ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  set extra : ℝ≥0∞ :=
    ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) +
    ((2 : ℝ≥0∞) ^ 144)⁻¹ + ENNReal.ofReal (Real.exp (-255)) +
    3 * ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹)
  set t0 : ℝ≥0∞ := ENNReal.ofReal ((597 : ℝ) / (2 ^ 47 : ℝ))
  have ht0_0 : t0 ≠ 0 := by dsimp only [t0]; rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have ht0_t : t0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_t : ((2 : ℝ≥0∞) ^ 96)⁻¹ ≠ ⊤ := by simp
  have hUni : (B_C2PLUS + extra) + ENNReal.ofReal (Real.exp (-255)) +
      (t0 * ((2 : ℝ≥0∞) ^ 96)⁻¹ + t0⁻¹ * (1 + ((2 : ℝ≥0∞) ^ 96)⁻¹) * m2Tot_C2PLUS) ≤
      ((2 : ℝ≥0∞) ^ 127)⁻¹ := by
    have hexp : ENNReal.ofReal (Real.exp (-255)) ≤ ENNReal.ofReal ((1 : ℝ) / (2 ^ 200 : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal (exp_neg255_le_inv_pow2_367.trans ?_)
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hq_eq : ((2 : ℝ≥0∞) ^ 96)⁻¹ = ENNReal.ofReal ((1 : ℝ) / (2 ^ 96 : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
    have ht0_inv : t0⁻¹ = ENNReal.ofReal ((2 ^ 47 : ℝ) / (597 : ℝ)) := by
      dsimp only [t0]; rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
    have hrhs_eq : ((2 : ℝ≥0∞) ^ 127)⁻¹ = ENNReal.ofReal ((1 : ℝ) / (2 ^ 127 : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
    have h144 : ((2 : ℝ≥0∞) ^ 144)⁻¹ = ENNReal.ofReal ((1 : ℝ) / (2 ^ 144 : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
    set bR : ℝ := ((2 ^ 58 + 67 : ℝ) / (67 * 2 ^ 179 : ℝ)) +
      ((4473972 : ℝ) / (2 ^ 38 : ℝ)) * (((MU_DIR_160 + MU_UC_160 : ℕ) : ℝ) / (2 ^ 160 : ℝ))
    set eR : ℝ := (1 / 2 : ℝ) ^ 135 + (1 : ℝ) / (2 ^ 144 : ℝ) + (1 : ℝ) / (2 ^ 200 : ℝ) +
      3 * (4 * ((2 : ℝ) ^ 172)⁻¹)
    set m2R : ℝ := (((M2_DIR_213 + M2_UC_213 : ℕ) : ℝ) / ((M_PR_FLOOR : ℝ) * (2 ^ 213 : ℝ))) +
      (((MU_DIR_160 + MU_UC_160 : ℕ) : ℝ) / (2 ^ 160 : ℝ)) ^ 2
    have hbR_nn : 0 ≤ bR := by dsimp only [bR]; positivity
    have heR_nn : 0 ≤ eR := by dsimp only [eR]; positivity
    have hm2R_nn : 0 ≤ m2R := by dsimp only [m2R]; positivity
    have hB_eq : B_C2PLUS = ENNReal.ofReal bR := by
      unfold B_C2PLUS c_C2PLUS pAcc_C2PLUS muTot_C2PLUS
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp only [bR]; push_cast; ring
    have hm2_eq : m2Tot_C2PLUS = ENNReal.ofReal m2R := rfl
    have hextra_le : extra ≤ ENNReal.ofReal eR := by
      dsimp only [extra, eR]
      rw [h144]
      have h3 : (3 : ℝ≥0∞) * ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) =
          ENNReal.ofReal (3 * (4 * ((2 : ℝ) ^ 172)⁻¹)) := by
        rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
      rw [h3]
      calc ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) + ENNReal.ofReal ((1 : ℝ) / (2 ^ 144 : ℝ)) +
              ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (3 * (4 * ((2 : ℝ) ^ 172)⁻¹))
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) + ENNReal.ofReal ((1 : ℝ) / (2 ^ 144 : ℝ)) +
              ENNReal.ofReal ((1 : ℝ) / (2 ^ 200 : ℝ)) + ENNReal.ofReal (3 * (4 * ((2 : ℝ) ^ 172)⁻¹)) := by
            gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have htail_eq : t0 * ((2 : ℝ≥0∞) ^ 96)⁻¹ + t0⁻¹ * (1 + ((2 : ℝ≥0∞) ^ 96)⁻¹) * m2Tot_C2PLUS =
        ENNReal.ofReal (((597 : ℝ) / (2 ^ 47 : ℝ)) * ((1 : ℝ) / (2 ^ 96 : ℝ)) +
          ((2 ^ 47 : ℝ) / (597 : ℝ)) * (1 + (1 : ℝ) / (2 ^ 96 : ℝ)) * m2R) := by
      rw [hq_eq, ht0_inv, hm2_eq]
      dsimp only [t0]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    calc (B_C2PLUS + extra) + ENNReal.ofReal (Real.exp (-255)) +
            (t0 * ((2 : ℝ≥0∞) ^ 96)⁻¹ + t0⁻¹ * (1 + ((2 : ℝ≥0∞) ^ 96)⁻¹) * m2Tot_C2PLUS)
        ≤ (ENNReal.ofReal bR + ENNReal.ofReal eR) + ENNReal.ofReal ((1 : ℝ) / (2 ^ 200 : ℝ)) +
            ENNReal.ofReal (((597 : ℝ) / (2 ^ 47 : ℝ)) * ((1 : ℝ) / (2 ^ 96 : ℝ)) +
              ((2 ^ 47 : ℝ) / (597 : ℝ)) * (1 + (1 : ℝ) / (2 ^ 96 : ℝ)) * m2R) := by
          rw [← hB_eq, ← htail_eq]; gcongr
      _ = ENNReal.ofReal ((bR + eR) + (1 : ℝ) / (2 ^ 200 : ℝ) +
            (((597 : ℝ) / (2 ^ 47 : ℝ)) * ((1 : ℝ) / (2 ^ 96 : ℝ)) +
              ((2 ^ 47 : ℝ) / (597 : ℝ)) * (1 + (1 : ℝ) / (2 ^ 96 : ℝ)) * m2R)) := by
          rw [← ENNReal.ofReal_add hbR_nn heR_nn,
            ← ENNReal.ofReal_add (add_nonneg hbR_nn heR_nn) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((1 : ℝ) / (2 ^ 127 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          dsimp only [bR, eR, m2R]
          unfold MU_DIR_160 MU_UC_160 M2_DIR_213 M2_UC_213 M_PR_FLOOR
          norm_num
      _ = ((2 : ℝ≥0∞) ^ 127)⁻¹ := hrhs_eq.symm
  obtain ⟨θ, hθ0, hθt, hθle⟩ := o5_of_qdep_theta hq_t ht0_0 ht0_t hUni Q hQ1
  refine ⟨θ, hθ0, hθt, ?_⟩
  have hQge : (1 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) := by exact_mod_cast hQ1
  have hex_le : extra ≤ (Q : ℝ≥0∞) * extra := by
    calc extra = 1 * extra := (one_mul _).symm
      _ ≤ (Q : ℝ≥0∞) * extra := by gcongr
  calc (Q : ℝ≥0∞) * B_C2PLUS + ENNReal.ofReal (Real.exp (-255)) +
          (θ * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
            θ⁻¹ * m2Tot_C2PLUS) + extra
      ≤ (Q : ℝ≥0∞) * B_C2PLUS + ENNReal.ofReal (Real.exp (-255)) +
          (θ * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
            θ⁻¹ * m2Tot_C2PLUS) + (Q : ℝ≥0∞) * extra := add_le_add le_rfl hex_le
    _ = (Q : ℝ≥0∞) * (B_C2PLUS + extra) + ENNReal.ofReal (Real.exp (-255)) +
          (θ * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
            θ⁻¹ * m2Tot_C2PLUS) := by ring
    _ ≤ (Q : ℝ≥0∞) / 2 ^ 127 := hθle

/-! ### 5. Master `IdealSecure` Theorem for FROZEN `Cubic3S` (`C2+`, `S = 2,851 B`) -/

private theorem m_pr_floor_le_min_survivors : M_PR_FLOOR ≤ MIN_SURVIVORS := by
  unfold M_PR_FLOOR MIN_SURVIVORS; norm_num

private theorem m_pr_floor_pos : 0 < M_PR_FLOOR := by
  unfold M_PR_FLOOR; norm_num

private theorem m_pr_floor_be_eq : M_PR_FLOOR_BE = M_PR_FLOOR := by
  unfold M_PR_FLOOR_BE M_PR_FLOOR; rfl

private theorem ideal_step_det (adv : Adversary cubicSizes) (Q : ℕ) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain signPlain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame signPlain ω Q adv)).run' ∅] ≤
      expectedValue (sampleEnv (allDomain signPlain Q adv) adv) (fun E =>
        Lib.R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899 +
          Pr[fun c => BadExtRow0M c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899]) := by
  have h4 := detachedWin_le_split signPlain Q adv
  have hO2 := detached_finalBadO_le_add_badExt_plain adv Q
  have ⟨hHle, hcnt⟩ := detached_projH_explicit signComplete_plain adv Q
  have hBadExt := detached_monotone_sd_le_explicit signComplete_plain adv Q BadExtRow0M
    (fun hsub => badExtRow0M_mono hsub)
  have hsum :
      expectedValue (sampleEnv (allDomain signPlain Q adv) adv) (fun E =>
        Lib.R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899 +
          Pr[fun c => BadExtRow0M c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899]) =
      (c2899 * expectedValue (sampleEnv (allDomain signPlain Q adv) adv) (fun E =>
          expectedValue (Lib.R97.Refined.detGameO (Pfam E.e) (Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞))) +
        expectedValue (sampleEnv (allDomain signPlain Q adv) adv) (fun E =>
          Pr[fun c => BadExtRow0M c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899])) +
      expectedValue (sampleEnv (allDomain signPlain Q adv) adv) (fun E =>
        Pr[Lib.R97.Refined.detBadH covGT | detGame (Pfam E.e) (Aof E adv Q) Q L2899]) := by
    unfold Lib.R97.Refined.r97Cost
    rw [expectedValue_add, expectedValue_add, expectedValue_const_mul]
    ring
  rw [hsum]
  refine h4.trans (add_le_add ?_ hHle)
  refine hO2.trans (add_le_add ?_ hBadExt)
  rw [hcnt]

private theorem ideal_step_goodPt (hOcc : Occ3SCert) (adv : Adversary cubicSizes)
    {Q : ℕ} (hQ : Q ≤ 2 ^ 127) {θ : ℝ≥0∞} (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    (E : ProjH.Env) (hG : GoodKey (Fwots E.e.wotsRaw)) :
    Lib.R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899 +
      Pr[fun c => BadExtRow0M c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899] ≤
    ((Q : ℝ≥0∞) * B_C2PLUS + ENNReal.ofReal (Real.exp (-255)) +
      (θ * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
        θ⁻¹ * m2Tot_C2PLUS)) +
      (((2 : ℝ≥0∞) ^ 144)⁻¹ + ENNReal.ofReal (Real.exp (-255))) := by
  have hmin : MIN_SURVIVORS ≤ (survivors (Fwots E.e.wotsRaw)).card :=
    card_survivors_of_goodKey hG
  have hfloor : M_PR_FLOOR ≤ (survivors (Fwots E.e.wotsRaw)).card :=
    le_trans m_pr_floor_le_min_survivors hmin
  have hfloorBE : M_PR_FLOOR_BE ≤ (survivors (Fwots E.e.wotsRaw)).card := by
    rw [m_pr_floor_be_eq]; exact hfloor
  have hSne : (survivors (Fwots E.e.wotsRaw)).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le m_pr_floor_pos hfloor)
  let P' : Prm G97 HMsgOut :=
    { r0Dist := (Pfam E.e).r0Dist
      line := (Pfam E.e).line
      T := (Pfam E.e).T
      acc := (Pfam E.e).acc
      oth := (Pfam E.e).oth
      dist := prDigest (survivors (Fwots E.e.wotsRaw)) }
  have hdist : 𝒮[(Pfam E.e).dist] = 𝒮[P'.dist] := evalSPMF_distF_eq_prDigest E.e hSne
  have haccEq : P'.acc = (Pfam E.e).acc := rfl
  have haccP' : P'.accProb ≤ pAcc_C2PLUS := by
    have hEq : P'.accProb = (Pfam E.e).accProb := by
      unfold Lib.R97.Prm.accProb; rw [haccEq]
    rw [hEq]
    exact accProb_Pfam_le E.e
  have hMF' := maxFormHyp_of_occ3s hOcc P' (survivors (Fwots E.e.wotsRaw)) hfloor rfl haccP'
  have hC2' := hOcc.cov2 P' (survivors (Fwots E.e.wotsRaw)) hfloor rfl
  have hMF : Lib.R97.MaxFormHyp (Pfam E.e) covGT L2899 (2 ^ 31 + 2 ^ 20) c2899 B_C2PLUS := by
    rw [c2899_eq_c_C2PLUS, L2899_eq]
    exact maxFormHyp_congr_dist (P1 := Pfam E.e) (P2 := P') haccEq.symm hdist hMF'
  have hC2 : Lib.R97.Cov2Hyp (Pfam E.e) covGT L2899 (2 ^ 31 + 2 ^ 20) m2Tot_C2PLUS := by
    rw [L2899_eq]
    exact cov2Hyp_congr_dist (P1 := Pfam E.e) (P2 := P') hdist hC2'
  have hline : ∀ r i, (Pfam E.e).line r i = r + (i : ZMod (2 ^ 97)) := fun _ _ => rfl
  have hr0 : ∀ r, Pr[= r | (Pfam E.e).r0Dist] = ((2 : ℝ≥0∞) ^ 97)⁻¹ := by
    intro r; rw [Pfam_r0Dist, P2899_r0Dist, probOutput_uniformSample]; simp [G97]; norm_num
  obtain ⟨hFM, hqt, hQq⟩ := Lib.R97.detFMHyp_2899 (Pfam E.e) hline hr0 (Aof E adv Q) Q L2899 hQ
  have hcost := Lib.R97.Refined.r97Cost_le (Pfam E.e) covGT covGT_mono (Aof E adv Q) Q L2899
    hMF hFM hqt hQq hC2 θ hθ0 hθt
  have hqle : (2 - (Pfam E.e).accProb) / 2 ^ 97 ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
    have hsub : 2 - (Pfam E.e).accProb ≤ (2 : ℝ≥0∞) := tsub_le_self
    calc (2 - (Pfam E.e).accProb) / 2 ^ 97
        ≤ 2 / 2 ^ 97 := ENNReal.div_le_div_right hsub _
      _ = ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
          rw [show (2 : ℝ≥0∞) ^ 97 = 2 * 2 ^ 96 by rw [← pow_succ'],
            ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_comm ((2 : ℝ≥0∞)⁻¹), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hr97_le : Lib.R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899 ≤
      (Q : ℝ≥0∞) * B_C2PLUS + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
          θ⁻¹ * m2Tot_C2PLUS) :=
    hcost.trans (by gcongr)
  exact add_le_add hr97_le (detGame_badExtRow0M_Pfam_le E adv hQ hfloorBE)

theorem ideal_secure_cubic3s_of_occ3s (hOcc : Occ3SCert) :
    IdealSecure (sizes := cubicSizes) idealProgram := by
  intro adv Q hQ1
  by_cases hQ : Q ≤ 2 ^ 127
  · set D := allDomain signPlain Q adv
    obtain ⟨θ, hθ0, hθt, hO5⟩ := o5_cubic3s_final_closed Q hQ1
    set beta : ℝ≥0∞ :=
      (Q : ℝ≥0∞) * B_C2PLUS + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
          θ⁻¹ * m2Tot_C2PLUS)
    have h1 := real_le_trimmed adv Q
    have h2 := trimmed_ideal_le_plain adv Q
    have h3 := trimmed_le_detached signIface_plain adv Q
    have hdet := ideal_step_det adv Q
    have hpt : ∀ E : ProjH.Env,
        Lib.R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899 +
          Pr[fun c => BadExtRow0M c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899] ≤
        (beta + (((2 : ℝ≥0∞) ^ 144)⁻¹ + ENNReal.ofReal (Real.exp (-255)))) +
          3 * ind (¬ GoodKey (Fwots E.e.wotsRaw)) := by
      intro E
      by_cases hG : GoodKey (Fwots E.e.wotsRaw)
      · exact (ideal_step_goodPt hOcc adv hQ hθ0 hθt E hG).trans le_self_add
      · rw [ind_of hG, mul_one]
        have h3le : Lib.R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899 +
            Pr[fun c => BadExtRow0M c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899] ≤ 3 := by
          calc _ ≤ 2 + 1 := add_le_add (r97Cost_le_two (Pfam E.e) covGT (Aof E adv Q) hQ) probEvent_le_one
            _ = 3 := by norm_num
        exact h3le.trans le_add_self
    have havg : expectedValue (sampleEnv D adv) (fun E =>
          Lib.R97.Refined.r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899 +
            Pr[fun c => BadExtRow0M c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899]) ≤
        (beta + (((2 : ℝ≥0∞) ^ 144)⁻¹ + ENNReal.ofReal (Real.exp (-255)))) +
          3 * ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) := by
      calc _ ≤ expectedValue (sampleEnv D adv) (fun E =>
              (beta + (((2 : ℝ≥0∞) ^ 144)⁻¹ + ENNReal.ofReal (Real.exp (-255)))) +
                3 * ind (¬ GoodKey (Fwots E.e.wotsRaw))) := expectedValue_mono _ hpt
        _ = (beta + (((2 : ℝ≥0∞) ^ 144)⁻¹ + ENNReal.ofReal (Real.exp (-255)))) +
              3 * Pr[fun E : ProjH.Env => ¬ GoodKey (Fwots E.e.wotsRaw) | sampleEnv D adv] := by
            rw [expectedValue_add, Lib.R97.ev_const, expectedValue_const_mul, ← Lib.R97.probEvent_eq_ev_ind]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl (prob_not_goodKey_sampleEnv Q adv))
    calc Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv]
        ≤ Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] := h1
      _ ≤ Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
            ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := h2
      _ ≤ Pr[= true | sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
            (simulateQ shared (detachedGame signPlain ω Q adv)).run' ∅] +
            ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := add_le_add h3 le_rfl
      _ ≤ ((beta + (((2 : ℝ≥0∞) ^ 144)⁻¹ + ENNReal.ofReal (Real.exp (-255)))) +
            3 * ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹)) +
            ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := add_le_add (hdet.trans havg) le_rfl
      _ = beta + (ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) +
            ((2 : ℝ≥0∞) ^ 144)⁻¹ + ENNReal.ofReal (Real.exp (-255)) +
            3 * ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹)) := by ring
      _ ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := hO5
  · -- Trivial case `Q > 2^127`: `Pr[...] ≤ 1 ≤ Q / 2^127`
    have h1 : (1 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
      unfold SECURITY_BITS
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
      exact_mod_cast (by omega : 2 ^ 127 ≤ Q)
    exact probEvent_le_one.trans h1


/-! ### 6. Unconditional `Occ3S` Closure (`MaxForm3S` → `Occ3SCert` → `ideal_secure_cubic3s`) -/

private theorem sampleList_r97_eq_vd {D : Type} (dist : ProbComp D) :
    ∀ n : ℕ, Lib.R97.sampleList dist n = Lib.VarDecomp.sampleList dist n
  | 0 => rfl
  | n + 1 => by
      simp only [Lib.R97.sampleList, Lib.VarDecomp.sampleList, sampleList_r97_eq_vd dist n]

private theorem nload_eq_add : 2 ^ 40 + (2 ^ 31 + 2 ^ 20) = N_LOAD := by
  unfold N_LOAD; omega

private theorem card_hmsgBody_eq :
    Fintype.card Occ3S.DirectBridge.HMsgBody = hmsgBodyCard := by
  have heq : HT_INST * Fintype.card Occ3S.DirectBridge.HMsgBody = HT_INST * hmsgBodyCard := by
    have h1 := Fintype.card_congr Occ3S.DirectBridge.hmsgOutEquiv
    have h2 := Fintype.card_congr hmsgSplitEquiv
    rw [Fintype.card_prod, Fintype.card_fin] at h1 h2
    rw [← h1, h2, card_ftsBody]
  exact Nat.eq_of_mul_eq_mul_left (by unfold HT_INST; norm_num) heq

private theorem evalSPMF_embedDigest_eq_prDigest (S : Finset (Fin HT_INST)) (hSne : S.Nonempty) :
    have : Nonempty {p : Fin HT_INST // p ∈ S} := hSne.to_subtype
    let posD : ProbComp {p : Fin HT_INST // p ∈ S} :=
      @uniformSample {p : Fin HT_INST // p ∈ S} (SampleableType.ofFintype _)
    let emb : {p : Fin HT_INST // p ∈ S} ↪ Fin HT_INST := Function.Embedding.subtype (· ∈ S)
    𝒮[Occ3S.MaxForm3S.embedDigest emb <$> Lib.VarDecomp.digestD posD Occ3S.DirectBridge.bodyDist] =
      𝒮[prDigest S] := by
  have : Nonempty {p : Fin HT_INST // p ∈ S} := hSne.to_subtype
  let posD : ProbComp {p : Fin HT_INST // p ∈ S} :=
    @uniformSample {p : Fin HT_INST // p ∈ S} (SampleableType.ofFintype _)
  let emb : {p : Fin HT_INST // p ∈ S} ↪ Fin HT_INST := Function.Embedding.subtype (· ∈ S)
  apply evalSPMF_eq_of_probOutput_eq
  intro gd
  have hinj : Function.Injective (Occ3S.MaxForm3S.embedDigest emb) := by
    intro a b hab
    unfold Occ3S.MaxForm3S.embedDigest at hab
    have h1 := Occ3S.DirectBridge.hmsgOutEquiv.symm.injective hab
    rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
    exact Prod.ext (emb.injective h1a) h1b
  by_cases hgd : gd.pos ∈ S
  · rw [probOutput_prDigest_mem hgd]
    let p0 : {p : Fin HT_INST // p ∈ S} := ⟨gd.pos, hgd⟩
    let b0 : Occ3S.DirectBridge.HMsgBody := (Occ3S.DirectBridge.hmsgOutEquiv gd).2
    have heq : Occ3S.MaxForm3S.embedDigest emb (p0, b0) = gd := by
      unfold Occ3S.MaxForm3S.embedDigest
      exact Occ3S.DirectBridge.hmsgOutEquiv.symm_apply_apply gd
    rw [← heq, probOutput_map_injective _ hinj]
    unfold Lib.VarDecomp.digestD
    rw [probOutput_bind_eq_tsum]
    have hts : (∑' p : {p : Fin HT_INST // p ∈ S},
        Pr[= p | posD] * Pr[= (p0, b0) | Occ3S.DirectBridge.bodyDist >>= fun b => pure (p, b)]) =
        Pr[= p0 | posD] * Pr[= b0 | Occ3S.DirectBridge.bodyDist] := by
      rw [tsum_eq_single p0]
      · refine congrArg (Pr[= p0 | posD] * ·) ?_
        rw [probOutput_bind_eq_tsum, tsum_eq_single b0]
        · rw [probOutput_pure, if_pos rfl, mul_one]
        · intro b hb
          have hne : (p0, b0) ≠ (p0, b) := fun h => hb (Prod.mk.inj h).2.symm
          rw [probOutput_pure, if_neg hne, mul_zero]
      · intro p hp
        have h0 : Pr[= (p0, b0) | Occ3S.DirectBridge.bodyDist >>= fun b => pure (p, b)] = 0 := by
          rw [probOutput_bind_eq_tsum]
          apply ENNReal.tsum_eq_zero.mpr; intro b
          have hne : (p0, b0) ≠ (p, b) := fun h => hp (Prod.mk.inj h).1.symm
          rw [probOutput_pure, if_neg hne, mul_zero]
        rw [h0, mul_zero]
    rw [hts]
    have hp0 : Pr[= p0 | posD] = (S.card : ℝ≥0∞)⁻¹ := by
      dsimp only [posD]; rw [probOutput_uniformSample]; simp [Fintype.card_coe]
    have hb0 : Pr[= b0 | Occ3S.DirectBridge.bodyDist] = (hmsgBodyCard : ℝ≥0∞)⁻¹ := by
      unfold Occ3S.DirectBridge.bodyDist
      rw [probOutput_uniformSample, card_hmsgBody_eq]
    rw [hp0, hb0]
  · rw [probOutput_prDigest_not_mem hSne hgd]
    rw [probOutput_map_eq_tsum]
    apply ENNReal.tsum_eq_zero.mpr; intro x
    have hne : gd ≠ Occ3S.MaxForm3S.embedDigest emb x := by
      intro heq; subst heq; exact hgd x.1.2
    rw [probOutput_pure, if_neg hne, mul_zero]

/-- Discharged `Occ3S` moment certificate for FROZEN `Cubic3S` (`C2+`, `S = 2,851 B`)
    from `Occ3S.MaxForm3S`. -/
theorem occ3sCert_cubic3s : Occ3SCert where
  cov1 := by
    intro P S hS hdist
    have hSne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le m_pr_floor_pos hS)
    have : Nonempty {p : Fin HT_INST // p ∈ S} := hSne.to_subtype
    let posD : ProbComp {p : Fin HT_INST // p ∈ S} :=
      @uniformSample {p : Fin HT_INST // p ∈ S} (SampleableType.ofFintype _)
    let emb : {p : Fin HT_INST // p ∈ S} ↪ Fin HT_INST := Function.Embedding.subtype (· ∈ S)
    have hpos : ∀ p : {p : Fin HT_INST // p ∈ S},
        Pr[= p | posD] = (Fintype.card {p : Fin HT_INST // p ∈ S} : ℝ≥0∞)⁻¹ := fun p => by
      dsimp only [posD]; rw [probOutput_uniformSample]
    have hinst : M_PR_FLOOR ≤ Fintype.card {p : Fin HT_INST // p ∈ S} := by
      simpa [Fintype.card_coe] using hS
    have hSdist : 𝒮[Occ3S.MaxForm3S.embedDigest emb <$>
        Lib.VarDecomp.digestD posD Occ3S.DirectBridge.bodyDist] = 𝒮[P.dist] := by
      rw [hdist]; exact evalSPMF_embedDigest_eq_prDigest S hSne
    have hmean := Occ3S.MaxForm3S.mean_hmsgOut_le_muTot posD emb hpos hinst (le_refl N_LOAD)
    dsimp only at hmean
    rw [← sampleList_r97_eq_vd] at hmean
    rw [Lib.R97.ev_congr_S (evalSPMF_sampleList_congr hSdist N_LOAD)] at hmean
    have hpt : ∀ sd : List HMsgOut,
        expectedValue (Occ3S.MaxForm3S.embedDigest emb <$>
          Lib.VarDecomp.digestD posD Occ3S.DirectBridge.bodyDist)
          (fun gd => Lib.VarDecomp.ind (ftsDigestCoveredGT sd gd)) = Lib.R97.cov P covGT sd := by
      intro sd
      rw [Lib.R97.ev_congr_S hSdist]; rfl
    simpa only [hpt] using hmean
  cov2 := by
    intro P S hS hdist
    unfold Lib.R97.Cov2Hyp
    rw [nload_eq_add]
    have hSne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le m_pr_floor_pos hS)
    have : Nonempty {p : Fin HT_INST // p ∈ S} := hSne.to_subtype
    let posD : ProbComp {p : Fin HT_INST // p ∈ S} :=
      @uniformSample {p : Fin HT_INST // p ∈ S} (SampleableType.ofFintype _)
    let emb : {p : Fin HT_INST // p ∈ S} ↪ Fin HT_INST := Function.Embedding.subtype (· ∈ S)
    have hpos : ∀ p : {p : Fin HT_INST // p ∈ S},
        Pr[= p | posD] = (Fintype.card {p : Fin HT_INST // p ∈ S} : ℝ≥0∞)⁻¹ := fun p => by
      dsimp only [posD]; rw [probOutput_uniformSample]
    have hinst : M_PR_FLOOR ≤ Fintype.card {p : Fin HT_INST // p ∈ S} := by
      simpa [Fintype.card_coe] using hS
    have hSdist : 𝒮[Occ3S.MaxForm3S.embedDigest emb <$>
        Lib.VarDecomp.digestD posD Occ3S.DirectBridge.bodyDist] = 𝒮[P.dist] := by
      rw [hdist]; exact evalSPMF_embedDigest_eq_prDigest S hSne
    have hm2 := Occ3S.MaxForm3S.secondMoment_hmsgOut_le_m2Tot posD emb hpos hinst (le_refl N_LOAD)
    dsimp only at hm2
    rw [← sampleList_r97_eq_vd] at hm2
    rw [Lib.R97.ev_congr_S (evalSPMF_sampleList_congr hSdist N_LOAD)] at hm2
    have hpt : ∀ sd : List HMsgOut,
        expectedValue (Occ3S.MaxForm3S.embedDigest emb <$>
          Lib.VarDecomp.digestD posD Occ3S.DirectBridge.bodyDist)
          (fun gd => Lib.VarDecomp.ind (ftsDigestCoveredGT sd gd)) ^ 2 = Lib.R97.cov P covGT sd ^ 2 := by
      intro sd
      rw [Lib.R97.ev_congr_S hSdist]; rfl
    simpa only [hpt] using hm2

/-- **Unconditional Master `IdealSecure` Theorem** for FROZEN `Cubic3S` (`C2+`, `S = 2,851 B`). -/
theorem ideal_secure_cubic3s : IdealSecure (sizes := cubicSizes) idealProgram :=
  ideal_secure_cubic3s_of_occ3s occ3sCert_cubic3s

end ShrincsGolfCandidate.Cubic3S.Security.Proj.Final
