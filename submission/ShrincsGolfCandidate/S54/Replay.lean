-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54.Projection
import ShrincsGolfCandidate.Match.RedPkFReset
import ShrincsGolfCandidate.Match.CodeWCovTail
set_option debug.skipKernelTC true

/-! Bound the seed tail of the stride experiment by the rejection law and the signed digest tape. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899
open Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd advSeen isHonestSig)
open S2795.Eager (IsHon walkCore ehqFresh ehqLookup esignLookup Rel Mono ehqLookup_eq_fresh freshCore ehqFresh_upd const_bind IsSignedAt Grow)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

open R97 (ev_const ev_swap ev_congr_S sampleList_pop_law sampleList_length_of_mem ev_const_mul
  ind ind_le_one ind_of ind_of_not probEvent_eq_ev_ind inv_init Ycov)

open J3 (AdvY toAdv Fresh Inside HasTag tagFlag NewTag EarlyException hidden_observed)
open SpikeJ (play ev_play_node ev_play_stop)
open S2795.Cost (detBadH)
open S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape coinOf)
open J3 (FSpec checkFlag record_hMsg Recorded points Agrees agrees_record callT)
open J8 (priceR1 guessSumR1)
open J8.Shared (Opening checkMemo checkMemo_none checkMemo_some signDone_checks billed)
open S2795.Budgets (extend tableDraw tableSampler)
open S2769.Red.PkJ (dK firstV decKey decKey_iff addSig_mem addSig_rest cb cb_coin cb_hash cb_sign prog openAns_hMsg)
open S2795.Wire (wireHMsg)
open S2795.Transfer
open S2795.Red (simulateQ_fixed_congr)
open S2795.Security.Proj (TS TS_absorb coinOf_update coinLaw fixed_hash HashAbsorbs absorbs_unique absorbs_tableDraw swap2)
open S2795.Security (ofQ)
open S2769.Red.Disclosure (tape)
open J8 (GuessLaws guessChecks)
open J8.Extra (first disclosure reject)
open S2769.Red.Disclosure (crowded mono on_tape)
local notation "L" => ShrincsGolf.LIFETIME

theorem recorded (adv : Adversary Sizes69) (Q : ℕ) (e : Context) (g : Hash) (z : DigestTable) {R}
    (link : Link openAns e.w e.raw e.fib e.P z g (e.oracle g z) (e.sign g z) R)
    (h : first manyPoints (e.w,e.raw,e.finish openAns adv Q g z)) :
    crowded (erunY e.P z.r0 z.T g (priced openAns adv e) Q L emptyCore).1.sd := by
  obtain ⟨_,_,hr⟩ := checks_priced_R1 link e.tp (J8.Shared.billed e.w e.raw)
    (withVerify adv e.w.pk) 0 Q L ⟨[],[],[]⟩ emptyCore (fun _ h => nomatch h) link.init
  have kept : J4.Kept (0 + Q) (e.finish openAns adv Q g z) :=
    J4.Kept.run openAns e.w e.raw _ _ link.done e.tp
      (withVerify adv e.w.pk) 0 0 Q L _ ⟨le_rfl,fun _ h => nomatch h⟩
  obtain ⟨_,_,l,ch,r,he,_,_,p,_,_,_,_,_,_,hc⟩ := h
  have hm : ch ∈ (e.finish openAns adv Q g z).checks := by
    change (e.finish openAns adv Q g z).checks = _ at he
    rw [he]; exact List.mem_append_right _ List.mem_cons_self
  exact mono ch.1 _ (fun d hd => link.signed hr d (kept.2 ch hm d hd)) ⟨p,hc⟩

noncomputable def flag (x : CCore × Bool × ℝ≥0∞) := ind (crowded x.1.sd)

theorem crowded_game (adv : Adversary Sizes69) {Q : ℕ} (hQ : Q ≤ 2^127) (e : Context) (g : Hash) :
    expectedValue (detGameY e.P g (priced openAns adv e) Q L) flag ≤
      Pr[crowded | tape (coverageParams e.P)] + ofQ (1 / 2^367) := by
  have h := (signed_le_tape (P := e.P) crowded mono
    (J3.toAdv g (priced openAns adv e)) Q).trans
      (add_le_add le_rfl (early_tail e.key.key _ hQ))
  rw [probEvent_eq_ev_ind] at h
  unfold detGame at h
  rw [← runY_fst e.P g (priced openAns adv e) Q S2795.LIFETIME] at h
  simpa only [detGameY,flag,expectedValue_bind,expectedValue_pure] using! h


theorem crowded_mean {adv : Adversary Sizes69} {Q : ℕ} (hQ : Q ≤ 2^127)
    {D : Finset Query} (hD : ∀ w pm raw, footprint (strideGame w pm raw Q adv) ⊆ D) :
    Pr[first manyPoints | detExp Q adv] ≤
      expectedValue (contexts adv D) (fun e => Pr[crowded | tape (coverageParams e.P)]) + ofQ (1 / 2^367) := by
  rw [probEvent_eq_ev_ind,projection_law adv Q D hD,
    ← ev_const (contexts adv D) (ofQ (1 / 2^367)),← expectedValue_add]
  refine expectedValue_mono_of_support fun e he => ?_
  rw [← ev_const (tableDraw D) (Pr[crowded | tape (coverageParams e.P)] + ofQ (1 / 2^367))]
  refine expectedValue_mono _ fun t => le_trans ?_ (crowded_game adv hQ e (extend D ∅ t))
  have ha : Absorbs e.P e.tabs := absorbs_SR (dK e.w e.raw)
  rw [game_law_Y e.P ha _ _ _ _ _ (by intros; rfl)]
  refine expectedValue_mono_of_support fun z hz => ?_
  by_cases hit : first manyPoints (e.w,e.raw,e.finish openAns adv Q (extend D ∅ t) z)
  · unfold flag
    have link : ∃ R, Link openAns e.w e.raw e.fib e.P z (extend D ∅ t)
        (e.oracle (extend D ∅ t) z) (e.sign (extend D ∅ t) z) R := by
      simp only [contexts,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at he
      obtain ⟨w, -, raw, -, fib, hf, tp, -, spare, -, rfl⟩ := he
      simp only [Context.tabs,SR,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
      obtain ⟨pm, -, T, hT, Gd, -, rfl⟩ := hz
      exact ⟨_,real_link w pm raw hf (extend D ∅ t) (extend D ∅ spare) hT Gd⟩
    rw [ind_of (recorded adv Q e _ _ link.choose_spec hit)]; exact ind_le_one _
  · rw [ind_of_not hit]; exact bot_le

theorem disclosure_le (adv : Adversary Sizes69) (Q : ℕ) (hh : Q ≤ 2^127) :
    Pr[first manyPoints | detExp Q adv] ≤ ofQ disclosure + J7.tierTail := by
  have := finite_ctrTab
  have : Finite (BitVec 256) := S2795.Red.finite_bitVec256
  have : Finite Message := S2795.Red.finite_bitVec256
  obtain ⟨D,hd⟩ := S2795.Security.Proj.exists_union fun x : Plant × MsgTab × CtrTab =>
    footprint (strideGame x.1 x.2.1 x.2.2 Q adv)
  rw [J7.tierTail,← add_assoc]
  refine (crowded_mean hh (D := D) (fun w pm raw => hd (w,pm,raw))).trans (add_le_add ?_ le_rfl)
  let σ := contexts adv D
  refine le_trans ?_ (add_le_add le_rfl (KeyW.Security.alive_tail σ _ (failures adv D)).2)
  rw [probEvent_eq_ev_ind,← ev_const σ (ofQ disclosure),← expectedValue_add]
  refine expectedValue_mono _ fun e => ?_
  by_cases bad : wgt (PkJ.rowAlive e.key.fails) < Match2769.Zw
  · change _ ≤ ofQ disclosure + ind (wgt (PkJ.rowAlive e.key.fails) < Match2769.Zw)
    rw [ind_of bad]
    exact probEvent_le_one.trans le_add_self
  · exact (on_tape e.key.key.digest (le_of_not_gt bad)).trans le_self_add

abbrev strike := J6.strike
abbrev Replay := J8.Extra.Replay openAns

theorem full_replay {adv : Adversary Sizes69} {Q : ℕ} (hh : Q ≤ 2^127) (hp : PairReplay adv Q) :
    Replay adv Q J7.tierTail :=
  hp.full (disclosure_le adv Q hh)

section
variable {adv : Adversary Sizes69} {Q : ℕ} {tail : ℝ≥0∞}

theorem split_bill (view : J8.R1.ViewLaws openAns) (guesses : GuessLaws) (replay : Replay adv Q tail) :
    Pr[strike | detExp Q adv] ≤
      expectedValue (detExp Q adv) accounted + (J8.Extra.charge Q + tail) := by
  have h0 : Pr[strike | detExp Q adv] ≤
      Pr[fun x => billed x.1 x.2.1 x.2.2.checks ∨ CanonicalWin x.1 x.2.1 x.2.2 | detExp Q adv] +
      Pr[fun x => guessChecks x.1 x.2.2.checks ∧ ¬ billed x.1 x.2.1 x.2.2.checks | detExp Q adv] := by
    refine (probEvent_mono fun x _ h => ?_).trans (probEvent_or_le _ _ _)
    rcases h with hs|hh
    · by_cases hb : billed x.1 x.2.1 x.2.2.checks
      · exact .inl (.inl hb)
      exact .inr ⟨((J8.Shared.extracted _ _ _).mp hs).resolve_left hb,hb⟩
    · exact .inl (.inr hh)
  refine h0.trans ((add_le_add le_rfl (J8.guessChecks_le_split_R1 view guesses replay)).trans ?_)
  rw [probEvent_eq_ev_ind]
  unfold accounted
  simp only [expectedValue_add, add_assoc]
  exact le_rfl

end

theorem project_of_replay (adv : Adversary Sizes69) (Q : ℕ) (hh : Q ≤ 2^127)
    (hp : PairReplay adv Q) :
    ∃ D : Finset Query, ∀ cap : ℕ, Pr[strike | detExp Q adv] ≤
      projectedCost (contexts adv D) Context.key (tableDraw D) (observe adv D) Q cap +
        (J8.Extra.charge Q + J7.tierTail) := by
  obtain ⟨D,h⟩ := projects adv Q hh
  exact ⟨D, fun cap => (split_bill J8.R1.openView guess_laws
    (full_replay hh hp)).trans (add_le_add (h cap) le_rfl)⟩

end ShrincsGolfCandidate.S54
