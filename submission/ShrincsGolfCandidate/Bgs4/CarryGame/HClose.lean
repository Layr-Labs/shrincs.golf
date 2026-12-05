import ShrincsGolfCandidate.Bgs4.CarryGame.HEnvMap

/-!
# EXT-15C-H · `BlindProjHClose2899.lean`: closing `BlindProjHFam`

Completes the §5c `(H)` projection assembly from the seven building-block modules:
1. `footprint_detachedFinal_subset_allDomain`: `footprint (detachedFinal …) ⊆ allDomain …`.
2. `sampleSecNoPm` / `sampleEnv` / `sampleFullSecrets_split`: splits `sampleFullSecrets` into the outer mixture
   `E = (e, gN, fib, tp)` (independent of `prfMsg`) and the inner R97 draws `(pm, T)`.
3. `hdec_of_support`: on the support of `SF` and `ST`, every fiber value decodes back to `T`.
4. `detachedWinSt_eq_env`: chains `shared_eager_abs` (with `SH`), `detachedFinal_tape` (with `K = cb (adv pk)`),
   and `sampleFullSecrets_split`.
5. `detGame_detBadH_eq_eager` and `detGameO_other_eq_eager`: applies `runO_eager` (with `SR` and `ext_empty`)
   to convert the eager R97 run back to `detGame` / `detGameO`.
6. **`detached_projH_explicit`**, **`blindProjHFam_of_complete`**, **`blindProjHFam_plain`**,
   **`blindProjHFam_memo`**, and **`detached_le_family_of_complete`**: closes `BlindProjHFam sgn` for every
   `SignComplete` signer (`signPlain` and `Memo.signIdealMemo`).
7. **`Pfam` ↔ EXT-16B `prmPR` bridge**: exact field equalities, per-digest law `probOutput_distF`, and
   `sampleEnv_wotsRaw_law` (the `wotsRaw` marginal under `sampleEnv` is uniform iid on `listWots D`).
8. **`SignSubPlain` / `detachedFinal_eq_of_noDrop`**: pointwise reduction for a rejection-capped signer (`K = 14`)
   that returns `none ∨ signPlain` — identical to `signPlain` on any run where no sign call drops.
-/

namespace ShrincsGolfCandidate.Bgs4.CarryGame.ProjH

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (sampleVec)
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.CarryGame
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.ProjHGen
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
  (Prm Core Adv detGame ind ind_of ind_of_not probEvent_eq_ev_ind probEvent_bind_eq_ev' ev_congr_S ev_const)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Eager
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Refined (r97Cost detBadH detGameO)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend unifFiber
attribute [local irreducible] keygenIdeal CarryScheme.signIdeal CarryScheme.verifyIdeal M_FTS M_WOTS

/-! ### 4. Eager R97 bridge via `runO_eager` and `ext_empty` -/

theorem detBadH_otherBad (c : Core G97 Message GoodDigest) (b : Bool) :
    detBadH covGT { c with otherBad := b } ↔ detBadH covGT c := Iff.rfl

theorem SR_bind_ignore_Gd {β : Type} (D : Finset Query) (e : Sec)
    (k : (Message → BitVec 256) → (G97 × Message → Option GoodDigest) → ProbComp β) :
    𝒮[SR D e >>= fun t => k (fun m => ansOf (toR (t.r0 m))) t.T] =
      𝒮[innerDraw D e >>= fun p => k (fun m => ansOf (toR (r0Of p.1 m))) p.2] := by
  unfold SR innerDraw
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro pm
  apply evalSPMF_bind_congr'; intro T
  exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

theorem SR_bind_r0_T {β : Type} (D : Finset Query) (e : Sec)
    (k : (Message → G97) → (G97 × Message → Option GoodDigest) → ProbComp β) :
    𝒮[SR D e >>= fun t => k t.r0 t.T] =
      𝒮[innerDraw D e >>= fun p => k (r0Of p.1) p.2] := by
  unfold SR innerDraw
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro pm
  apply evalSPMF_bind_congr'; intro T
  exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

theorem detGame_detBadH_eq_eager (sgn : SignProg) (Q : ℕ) (adv : Adversary bgs4Sizes) (E : Env) :
    Pr[detBadH covGT | detGame (Pfam E.e) (Aof E adv Q) Q L2899] =
      expectedValue (innerDraw (allDomain sgn Q adv) E.e) (fun p =>
        ind (detBadH covGT (erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q L2899 R97.emptyCore).1)) := by
  classical
  set D := allDomain sgn Q adv
  set OUT : Core G97 Message GoodDigest × ℕ → Bool := fun p => decide (detBadH covGT p.1) with hOUT
  have hOUT_ob : ∀ c b n, OUT ({ c with otherBad := b }, n) = OUT (c, n) := fun _ _ _ => rfl
  have heag := runO_eager (absorbs_SR D E.e (mem_listMsg_allDomain sgn Q adv))
    (Aof E adv Q) Q L2899 R97.emptyCore OUT hOUT_ob
  have hLHS : Pr[detBadH covGT | detGame (Pfam E.e) (Aof E adv Q) Q L2899] =
      Pr[= true | R97.Refined.runO (Pfam E.e) (Aof E adv Q) Q L2899 ⟨R97.emptyCore, [], []⟩ >>=
        fun p => pure (OUT (p.1.core, p.2))] := by
    rw [R97.Refined.detGame_eq_detGameO]
    unfold detGameO
    simp only [bind_assoc, pure_bind, R97.initSt]
    rw [← probEvent_eq_eq_probOutput, probEvent_bind_eq_ev', probEvent_bind_eq_ev']
    refine congrArg (expectedValue _) (funext fun p => ?_)
    simp only [probEvent_pure, OUT, decide_eq_true_eq]
  rw [hLHS, ← probEvent_eq_eq_probOutput, probEvent_congr_S heag]
  simp_rw [ext_empty]
  rw [probEvent_congr_S (SR_bind_r0_T D E.e (fun r0 T =>
    pure (OUT (erun (Pfam E.e) r0 T (Aof E adv Q) Q L2899 R97.emptyCore))))]
  rw [probEvent_bind_eq_ev']
  refine congrArg (expectedValue _) (funext fun p => ?_)
  rw [probEvent_pure]
  by_cases h : detBadH covGT (erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q L2899 R97.emptyCore).1
  · rw [ind_of h]; simp only [OUT, decide_eq_true h, if_true]
  · rw [ind_of_not h]; simp only [OUT, decide_eq_false h, Bool.false_eq_true, if_false]

theorem detGameO_other_eq_eager (sgn : SignProg) (Q : ℕ) (adv : Adversary bgs4Sizes) (E : Env) :
    expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞)) =
      expectedValue (innerDraw (allDomain sgn Q adv) E.e) (fun p =>
        ((erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q L2899 R97.emptyCore).2 : ℝ≥0∞)) := by
  set D := allDomain sgn Q adv
  have heag := runO_eager (absorbs_SR D E.e (mem_listMsg_allDomain sgn Q adv))
    (Aof E adv Q) Q L2899 R97.emptyCore (fun p => p.2) (fun _ _ _ => rfl)
  have hLHS : expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞)) =
      expectedValue (R97.Refined.runO (Pfam E.e) (Aof E adv Q) Q L2899 ⟨R97.emptyCore, [], []⟩ >>=
        fun p => pure p.2) (fun n => (n : ℝ≥0∞)) := by
    unfold detGameO
    simp only [R97.initSt, ev_bind, expectedValue_pure]
  rw [hLHS, ev_congr_S heag]
  simp_rw [ext_empty]
  rw [ev_congr_S (SR_bind_r0_T D E.e (fun r0 T =>
    pure (erun (Pfam E.e) r0 T (Aof E adv Q) Q L2899 R97.emptyCore).2))]
  rw [ev_bind]
  simp only [expectedValue_pure]

/-! ### 5. Closing `BlindProjHFam` for every `SignComplete` signer -/

theorem good_badH_le {nodes : HMsgCarry.TopPair} {X : ProbComp DetState} {r : Core G97 Message GoodDigest × ℕ} (hG : Good nodes X r 0) :
    Pr[fun st => finalBadH nodes st = true | X] ≤ ind (detBadH covGT r.1) := by
  by_cases h : detBadH covGT r.1
  · rw [ind_of h]; exact probEvent_le_one
  · rw [ind_of_not h, probEvent_eq_ev_ind]
    have hz : expectedValue X (fun st => ind (finalBadH nodes st = true)) = expectedValue X (fun _ => 0) :=
      ev_congr_support X fun s hs => ind_of_not fun hb => h ((hG s hs).1 hb)
    rw [hz, ev_const]

theorem good_otherCount_eq {nodes : HMsgCarry.TopPair} {X : ProbComp DetState} {r : Core G97 Message GoodDigest × ℕ} (hG : Good nodes X r 0) :
    expectedValue X (fun st => (otherCount st : ℝ≥0∞)) = (r.2 : ℝ≥0∞) := by
  have hc : expectedValue X (fun st => (otherCount st : ℝ≥0∞)) = expectedValue X (fun _ => (r.2 : ℝ≥0∞)) :=
    ev_congr_support X fun s hs => by rw [(hG s hs).2, zero_add]
  rw [hc, ev_const]

/-- **Explicit `(H)` projection + shared-count theorem** (exposes `sampleEnv`, `Pfam`, `Aof` directly for
    downstream assembly with EXT-16 / EXT-16B / EXT-15A). -/
theorem detached_projH_explicit {sgn : SignProg} (hS : SignComplete sgn) (adv : Adversary bgs4Sizes) (Q : ℕ) :
    Pr[fun ns => finalBadH ns.1 ns.2 = true | detachedWinH sgn Q adv] ≤
      expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => Pr[detBadH covGT | detGame (Pfam E.e) (Aof E adv Q) Q L2899]) ∧
    expectedValue (detachedWinSt sgn Q adv) (fun st => (otherCount st : ℝ≥0∞)) =
      expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞))) := by
  set D := allDomain sgn Q adv with hD
  have hwin := detachedWinSt_eq_env sgn Q adv
  have hwinH := detachedWinH_eq_env sgn Q adv
  constructor
  · rw [probEvent_congr_S hwinH, probEvent_bind_eq_ev']
    refine ev_le_support (sampleEnv D adv) fun E hE => ?_
    rw [probEvent_bind_eq_ev', detGame_detBadH_eq_eager sgn Q adv E]
    refine ev_le_support (innerDraw D E.e) fun p hp => ?_
    have hdec := hdec_of_support E.e (mem_support_sampleEnv_fib D adv hE) (mem_support_innerDraw_T D E.e hp)
    rw [probEvent_map]
    exact good_badH_le (lock_final sgn hS E p.1 p.2 hdec adv Q)
  · rw [ev_congr_S hwin, ev_bind]
    refine ev_congr_support (sampleEnv D adv) fun E hE => ?_
    rw [ev_bind, detGameO_other_eq_eager sgn Q adv E]
    refine ev_congr_support (innerDraw D E.e) fun p hp => ?_
    have hdec := hdec_of_support E.e (mem_support_sampleEnv_fib D adv hE) (mem_support_innerDraw_T D E.e hp)
    exact good_otherCount_eq (lock_final sgn hS E p.1 p.2 hdec adv Q)

/-- **`BlindProjHFam` closed for every `SignComplete` signer.** -/
theorem blindProjHFam_of_complete {sgn : SignProg} (hS : SignComplete sgn) : BlindProjHFam sgn :=
  fun adv Q _ _ =>
    ⟨Env, sampleEnv (allDomain sgn Q adv) adv, fun E => Pfam E.e, fun E => Aof E adv Q,
      detached_projH_explicit hS adv Q⟩

/-- **`BlindProjHFam` for `signPlain`.** -/
theorem blindProjHFam_plain : BlindProjHFam signPlain :=
  blindProjHFam_of_complete signComplete_plain


/-- Composition with EXT-15C-O's `BlindProjOCount` into the explicit family R97-cost bound. -/
theorem detached_le_family_explicit {sgn : SignProg} (hS : SignComplete sgn) (hO : BlindProjOCount sgn)
    (adv : Adversary bgs4Sizes) (Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] ≤
      expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899) := by
  have ⟨hHle, hcnt⟩ := detached_projH_explicit hS adv Q
  refine (detachedWin_le_split sgn Q adv).trans ?_
  have hsum : expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899) =
      expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => Pr[detBadH covGT | detGame (Pfam E.e) (Aof E adv Q) Q L2899]) +
      c2899 * expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞))) := by
    rw [← expectedValue_const_mul', ← expectedValue_add]
    rfl
  rw [hsum, add_comm (expectedValue (sampleEnv _ _) _)]
  refine add_le_add ?_ hHle
  rw [← hcnt]
  exact hO adv Q h1 h2

/-! ### 6. `Pfam` ↔ EXT-16B `prmPR` bridge lemmas -/

theorem Pfam_line (ω : Sec) : (Pfam ω).line = P2899.line := rfl
theorem Pfam_T (ω : Sec) : (Pfam ω).T = P2899.T := rfl
theorem Pfam_r0Dist (ω : Sec) : (Pfam ω).r0Dist = P2899.r0Dist := rfl
theorem Pfam_oth (ω : Sec) : (Pfam ω).oth = P2899.oth := rfl
theorem Pfam_acc (ω : Sec) : (Pfam ω).acc = (accF ω <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) := rfl
theorem Pfam_dist (ω : Sec) : (Pfam ω).dist = distF ω := rfl

theorem card_accF_true (ω : Sec) :
    (Finset.univ.filter fun a : BitVec 256 => accF ω a = true).card =
      HMSG_MULT * (Finset.univ.filter fun gd : GoodDigest => accOK ω gd = true).card := by
  have h := HMsgCarry.sum_strict_eq (CarryCircuit.topPair ω.v) (fun gd => if accOK ω gd = true then (1 : ℕ) else 0)
  rw [Finset.card_filter, Finset.card_filter, ← smul_eq_mul, ← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold accF decFam
  cases hd : HMsgCarry.strict (CarryCircuit.topPair ω.v) a with
  | none => simp
  | some gd => cases accOK ω gd <;> simp

theorem tsum_ite_const {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℝ≥0∞) :
    (∑' a : α, if P a then c else 0) = ((Finset.univ.filter P).card : ℝ≥0∞) * c := by
  rw [tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Exact per-digest law of `(Pfam ω).dist` when at least one digest survives: uniform over `{gd | accOK ω gd}`.
    Identifies `distF ω` with EXT-16B's `prDigest (survivors …)` (uniform position on survivors × uniform body). -/
theorem probOutput_distF (ω : Sec) (gd : GoodDigest) (hne : ∃ gd0 : GoodDigest, accOK ω gd0 = true) :
    Pr[= gd | distF ω] =
      if accOK ω gd = true then
        ((Finset.univ.filter fun gd' : GoodDigest => accOK ω gd' = true).card : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  have ha0 : ∃ a0 : BitVec 256, accF ω a0 = true := by
    obtain ⟨gd0, hgd0⟩ := hne
    have hcard := HMsgCarry.card_strict_fiber (CarryCircuit.topPair ω.v) gd0
    have hpos : 0 < (Finset.univ.filter fun a : BitVec 256 => HMsgCarry.strict (CarryCircuit.topPair ω.v) a = some gd0).card := by
      rw [hcard]; unfold HMSG_MULT T_GATE BGS_Q4; decide
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha0
    exact ⟨a0, by simp [accF, decFam, ha0, hgd0]⟩
  unfold distF
  rw [probOutput_bind_eq_tsum]
  set N : ℕ := (Finset.univ.filter fun a' : BitVec 256 => accF ω a' = true).card with hNdef
  have hterm : ∀ a : BitVec 256,
      Pr[= a | unifFiber (accF ω) true] *
        Pr[= gd | match decFam ω a with | some g => pure g | none => distGD] =
      if HMsgCarry.strict (CarryCircuit.topPair ω.v) a = some gd ∧ accOK ω gd = true then (N : ℝ≥0∞)⁻¹ else 0 := by
    intro a
    by_cases hacc : accF ω a = true
    · have hpo : Pr[= a | unifFiber (accF ω) true] = (N : ℝ≥0∞)⁻¹ := by
        have hself := probOutput_unifFiber_self (accF ω) a
        rw [hacc] at hself
        exact hself
      rw [hpo]
      unfold accF decFam at hacc
      cases hd : HMsgCarry.strict (CarryCircuit.topPair ω.v) a with
      | none => simp only [hd, Option.isSome_none, Bool.false_eq_true] at hacc
      | some g =>
        simp only [hd] at hacc
        have hok : accOK ω g = true := by
          cases hg : accOK ω g
          · simp only [hg, Bool.false_eq_true, if_false, Option.isSome_none, Bool.false_eq_true] at hacc
          · rfl
        have hdec : decFam ω a = some g := by simp only [decFam, hd, hok, if_true]
        rw [hdec]
        by_cases hge : g = gd
        · subst hge
          rw [probOutput_pure_self, mul_one, if_pos ⟨rfl, hok⟩]
        · rw [probOutput_pure, if_neg (Ne.symm hge), mul_zero, if_neg]
          rintro ⟨hd', _⟩
          exact hge (Option.some.inj hd')
    · rw [probOutput_unifFiber_ne (accF ω) ha0 hacc, zero_mul]
      rw [if_neg]
      rintro ⟨hd, hok⟩
      exact hacc (by simp only [accF, decFam, hd, hok, if_true, Option.isSome_some])
  refine (tsum_congr hterm).trans ?_
  rw [tsum_ite_const (fun a : BitVec 256 => HMsgCarry.strict (CarryCircuit.topPair ω.v) a = some gd ∧ accOK ω gd = true)]
  by_cases hok : accOK ω gd = true
  · rw [if_pos hok]
    have hfilt : (Finset.univ.filter fun a : BitVec 256 => HMsgCarry.strict (CarryCircuit.topPair ω.v) a = some gd ∧ accOK ω gd = true) =
        Finset.univ.filter fun a : BitVec 256 => HMsgCarry.strict (CarryCircuit.topPair ω.v) a = some gd := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hok, and_true]
    rw [hfilt, HMsgCarry.card_strict_fiber (CarryCircuit.topPair ω.v) gd, hNdef, card_accF_true ω, Nat.cast_mul, ENNReal.mul_inv]
    · have hm0 : (HMSG_MULT : ℝ≥0∞) ≠ 0 := by unfold HMSG_MULT T_GATE BGS_Q4; norm_num
      rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top _), one_mul]
    · left; unfold HMSG_MULT T_GATE BGS_Q4; norm_num
    · left; exact ENNReal.natCast_ne_top _
  · rw [if_neg hok]
    have hemp : (Finset.univ.filter fun a : BitVec 256 => HMsgCarry.strict (CarryCircuit.topPair ω.v) a = some gd ∧ accOK ω gd = true) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, hok, Bool.false_eq_true, and_false,
        Finset.notMem_empty]
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- The marginal law of `E.e.wotsRaw` under `sampleEnv D adv` is the iid uniform WOTS table on `listWots D`. -/
theorem sampleEnv_wotsRaw_law (D : Finset Query) (adv : Adversary bgs4Sizes) :
    𝒮[(fun E : Env => E.e.wotsRaw) <$> sampleEnv D adv] =
      𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)] := by
  unfold sampleEnv sampleSecNoPm
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
  trans 𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun _ =>
      sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _ =>
        sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ =>
          sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw => pure wotsRaw]
  · apply evalSPMF_bind_congr'; intro sk
    apply evalSPMF_bind_congr'; intro sv
    apply evalSPMF_bind_congr'; intro av
    apply evalSPMF_bind_congr'; intro wotsRaw
    rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _
  · rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    simp

/-! ### 7. Reduction helper for rejection-capped signers (`SignSubPlain`, e.g. EXT-11B's `K = 14` cap) -/

/-- A signer that either returns `none` (e.g. hits the `K = 14` rejection cap) or agrees with `signPlain`. -/
def SignSubPlain (sgn : SignProg) : Prop :=
  ∀ (base : Hash) (ω : Sec) (msg : Message),
    evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)) = none ∨
    evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)) =
      (evalWithAnswerFn base (prSearch ω msg M_FTS 0)).bind (fun p => plantedSig ω msg p.1 p.2)

theorem signSubPlain_of_complete {sgn : SignProg} (hS : SignComplete sgn) : SignSubPlain sgn :=
  fun base ω msg => Or.inr (hS base ω msg)

/-- Pointwise agreement of `detachedInteract`: if `sgn` agrees with `signPlain` on every message under
    `(ω, H)`, then the detached interactions under `fixed H` are identical. -/
theorem detachedInteract_eq_of_agree (sgn : SignProg) (ω : Sec) (H : Hash)
    (hagree : ∀ msg, evalWithAnswerFn (fullOverlay H ω) (sgn (ω.sk, msg)) =
      evalWithAnswerFn (fullOverlay H ω) (signPlain (ω.sk, msg)))
    {α : Type} (p : OracleComp Spec α) :
    ∀ rem srem st,
      simulateQ (fixed H) (detachedInteract sgn ω p rem srem st) =
        simulateQ (fixed H) (detachedInteract signPlain ω p rem srem st) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem st; rfl
  | query_bind q k ih =>
    intro rem srem st
    rcases q with (n | hq) | msg
    · simp only [detachedInteract_query, simulateQ_bind, simulateQ_spec_query]
      congr 1; funext x; exact ih x rem srem st
    · simp only [detachedInteract_query]
      by_cases h0 : rem = 0
      · simp only [h0, if_true]
      · simp only [h0, if_false, simulateQ_bind, simulateQ_fixed_detachedQuery, pure_bind]
        exact ih _ (rem - 1) srem _
    · simp only [detachedInteract_query]
      by_cases h0 : rem = 0 ∨ srem = 0
      · simp only [h0, if_true]
      · simp only [h0, if_false, simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind]
        have hstep : signStepDetFixed sgn ω H st msg = signStepDetFixed signPlain ω H st msg := by
          unfold signStepDetFixed; rw [hagree msg]
        rw [hstep]
        exact ih _ (rem - 1) (srem - 1) _

theorem detachedFinal_eq_of_agree (sgn : SignProg) (ω : Sec) (H : Hash) (Q : ℕ) (adv : Adversary bgs4Sizes)
    (hagree : ∀ msg, evalWithAnswerFn (fullOverlay H ω) (sgn (ω.sk, msg)) =
      evalWithAnswerFn (fullOverlay H ω) (signPlain (ω.sk, msg))) :
    simulateQ (fixed H) (detachedFinal sgn ω Q adv) =
      simulateQ (fixed H) (detachedFinal signPlain ω Q adv) := by
  unfold detachedFinal
  simp only [simulateQ_bind]
  rw [detachedInteract_eq_of_agree sgn ω H hagree]

end ShrincsGolfCandidate.Bgs4.CarryGame.ProjH
