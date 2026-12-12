import ShrincsGolfCandidate.Match.J3Outputs

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open PkG (tag_site tag_node tag_root tag_prf tag_wots)
open S2795.Wire (wirePrfMsg queryTag queryTag_wirePrfMsg)
open S2795.Red (decodeBy_spec prfMsgFrame prfMsgFrame_wirePrfMsg)
open S2769.Security (covL ofQ)
open scoped ENNReal

/-- At fixed secrets a correct PRF-key guess is a new closed query, and every answer
strikes. The adversary can make a constant guess; conditioning fixes whether it was correct. -/
theorem key_guess (w : Plant) (raw : CtrTab) :
    let q := wirePrfMsg (skPrfOf w.key) 0
    let st : DetSt := ⟨[],[],[]⟩
    hMsgFrameM q = none ∧ openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q = none ∧
      ∀ y, checkFlag w raw (struckChecks w raw) st q y = true := by
  classical
  let st : DetSt := ⟨[],[],[]⟩
  let q := wirePrfMsg (skPrfOf w.key) 0
  have tag : queryTag q = TAG_PRF_MSG := queryTag_wirePrfMsg _ _
  have f : frame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,tag_site] at tag; exact absurd tag (by decide)
  have n : nodeFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,tag_node] at tag; exact absurd tag (by decide)
  have r : rootFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,tag_root] at tag; exact absurd tag (by decide)
  have k : prfAny q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,tag_prf] at tag; exact absurd tag (by decide)
  have wt : wotsFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,tag_wots] at tag; exact absurd tag (by decide)
  have lf : leafFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [PkACD.leafFrame_spec ha,PkACD.queryTag_wireLeaf2] at tag; exact absurd tag (by decide)
  have msg : hMsgFrameM q = none := Option.eq_none_iff_forall_ne_some.2 fun ⟨r,m⟩ ha => by
    rw [queryTag_of_hMsgFrameM ha] at tag; exact absurd tag (by decide)
  have hr : rootRepFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    have he := (J8.rootRep_apart ha).2.2.2.2.2.2
    rw [show prfMsgFrame q = _ from prfMsgFrame_wirePrfMsg _ _] at he; cases he
  have closed : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q = none := by simp [openAns,f,n,r,wt,lf,hr]
  have yes (y) : checkFlag w raw (struckChecks w raw) st q y = true := by
    apply decide_eq_true
    refine ⟨struck_nil w raw,.inl ⟨_,List.mem_cons_self ..,?_⟩⟩
    simp only [Check.bad,queryBad,f,n,r,k,show prfMsgFrame q = _ from prfMsgFrame_wirePrfMsg _ _]
  exact ⟨msg,closed,yes⟩

theorem struck_rate_one (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (rate : TableRate w raw (struckChecks w raw) h) : 1 ≤ h := by
  obtain ⟨msg,closed,yes⟩ := key_guess w raw
  have bound := rate ⟨[],[],[]⟩ _ msg closed rfl
  rwa [probEvent_eq_one_iff.2 ⟨by simp,fun y _ => yes y⟩] at bound

/-- One public constant guess, independent of the sampled key. -/
noncomputable def guessPlayer (k : BitVec 128) : Adversary Sizes69 := fun _ => do
  let _ ← (liftM (PkJ.FSpec.query (.inl (.inr (wirePrfMsg k 0)))) : OracleComp PkJ.FSpec _)
  return none

theorem one_guess_strikes (k : BitVec 128) (w : Plant) (pm : MsgTab) (raw : CtrTab) (hk : k = skPrfOf w.key) :
    Pr[Struck w raw | (simulateQ S2795.Transfer.shared (detGame w pm raw 1 (guessPlayer k))).run' ∅] = 1 := by
  classical
  subst k
  let q := wirePrfMsg (skPrfOf w.key) 0
  let st : DetSt := ⟨[],[],[]⟩
  let game := detGame w pm raw 1 (guessPlayer (skPrfOf w.key))
  obtain ⟨msg,closed,yes⟩ := key_guess w raw
  have real (H : Hash) (tp : S2795.Security.Proj.Tape) :
      Struck w raw (PkJ.runV w pm raw H tp (PkJ.prog (guessPlayer (skPrfOf w.key)) w) 0 1 S2795.LIFETIME st) := by
    change Struck w raw (PkJ.callT w raw H st q).2
    unfold PkJ.callT
    rw [closed]
    change struckChecks w raw (st.record (wordsOf w.sr raw) q (H q)).checks
    unfold DetSt.record
    rw [msg]
    have first : ¬ ∃ ch ∈ st.checks, ch.2.2.1 = q := by simp [st]
    simp only [if_neg first]
    exact (of_decide_eq_true (yes (H q))).2
  rw [probEvent_eq_ev_ind,PkJ.det_law w pm raw 1 _ (S2795.Transfer.footprint game) (fun _ hx => hx)]
  have yesRun (H : Hash) (tp : S2795.Security.Proj.Tape) := ind_of (real H tp)
  dsimp only [st] at yesRun
  simp only [yesRun,ev_const]

theorem real_Ycov_lt_one (w : Plant) (raw : CtrTab) (C : List GoodDigest) :
    Ycov (PkJ.decPrm (PkJ.dK w raw)) covL C < 1 := by
  let env : PkJ.PEnv := ⟨w,raw,fun _ => 0,fun _ => 0,fun _ => 0⟩
  have key := PkJ.isKey_penv env
  have bound := S2769.Cen.Ycov_le key C
  have density : cov env.P covL C ≤ 1 := SpikeJ.ev_le_const _ fun _ => ind_le_one _
  refine (bound.trans (mul_le_of_le_one_right (by simp) density)).trans_lt ?_
  have number : Match2769.acc < 1 := by decide +kernel
  change ENNReal.ofReal (Match2769.acc : ℝ) < 1
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by exact_mod_cast number)

/-- The missing fixed-key table hypothesis cannot be discharged by item 5. -/
theorem no_Ycov_struck_rate (w : Plant) (raw : CtrTab) (C : List GoodDigest) :
    ¬ TableRate w raw (struckChecks w raw) (Ycov (PkJ.decPrm (PkJ.dK w raw)) covL C) :=
  fun hr => (real_Ycov_lt_one w raw C).not_ge (struck_rate_one w raw hr)

/-- The proposed survival inequality already fails on this fixed-key, one-query experiment. -/
theorem one_guess_breaks_fixed_survival (k : BitVec 128) (w : Plant) (pm : MsgTab) (raw : CtrTab)
    (hk : k = skPrfOf w.key) (C : List GoodDigest) :
    1 < Pr[Struck w raw | (simulateQ S2795.Transfer.shared (detGame w pm raw 1 (guessPlayer k))).run' ∅] +
      (1 - Ycov (PkJ.decPrm (PkJ.dK w raw)) covL C)^1 := by
  rw [one_guess_strikes k w pm raw hk,pow_one]
  exact (ENNReal.lt_add_right ENNReal.one_ne_top (ne_of_gt (tsub_pos_of_lt (real_Ycov_lt_one w raw C))))

end ShrincsGolfCandidate.J3
