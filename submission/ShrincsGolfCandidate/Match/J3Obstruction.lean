import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.SmPlayer

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open J8.Shared (Opening checkMemo gameWith runWith callWith)
open PkACD (queryTag_siteQuery queryTag_root queryTag_prfQuery)
open S2795.Wire (wirePrfMsg queryTag queryTag_wirePrfMsg)
open S2795.Red (decodeBy_spec prfMsgFrame prfMsgFrame_wirePrfMsg)
open S2769.Security (covL ofQ)
open scoped ENNReal

private theorem prf_frames {q : Query} (tag : queryTag q = TAG_PRF_MSG) :
    frame q = none ∧ nodeFrame q = none ∧ rootFrame q = none := by
  have f : frame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,queryTag_siteQuery] at tag; exact absurd tag (by decide)
  have n : nodeFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,show ∀ c : NodeCall, queryTag c.q = 0 from fun c => Red.Unsent4.tag (J8.node_inside c)] at tag; exact absurd tag (by decide)
  have r : rootFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,queryTag_root] at tag; exact absurd tag (by decide)
  exact ⟨f,n,r⟩

/-- At fixed secrets a correct PRF-key guess is a new closed query, and every answer
strikes. The adversary can make a constant guess; conditioning fixes whether it was correct. -/
theorem key_guess (w : Plant) (raw : CtrTab) :
    let q := wirePrfMsg (skPrfOf w.key) 0
    let st : DetSt := ⟨[],[],[]⟩
    hMsgFrameM q = none ∧
      ∀ y, checkFlag w raw (struckChecks w raw) st q y = true := by
  classical
  let st : DetSt := ⟨[],[],[]⟩
  let q := wirePrfMsg (skPrfOf w.key) 0
  have tag : queryTag q = TAG_PRF_MSG := queryTag_wirePrfMsg _ _
  obtain ⟨f,n,r⟩ := prf_frames tag
  have k : prfAny q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,queryTag_prfQuery] at tag; exact absurd tag (by decide)
  have msg : hMsgFrameM q = none := Option.eq_none_iff_forall_ne_some.2 fun ⟨r,m⟩ ha => by
    rw [queryTag_of_hMsgFrameM ha] at tag; exact absurd tag (by decide)
  have yes (y) : checkFlag w raw (struckChecks w raw) st q y = true := by
    apply decide_eq_true
    refine ⟨struck_nil w raw,⟨_,List.mem_cons_self ..,?_⟩⟩
    simp only [Check.bad,queryBad,f,n,r,k,show prfMsgFrame q = _ from prfMsgFrame_wirePrfMsg _ _]
  exact ⟨msg,yes⟩

def TableRate (ans : Opening) (w : Plant) (raw : CtrTab) (B : List Check → Prop) (h : ℝ≥0∞) : Prop :=
  ∀ st q, hMsgFrameM q = none → ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q = none →
    checkMemo st q = none → Pr[fun y => checkFlag w raw B st q y = true | ($ᵗ BitVec 256)] ≤ h

def PrfClosed (ans : Opening) : Prop :=
  ∀ w raw, ans w raw [] (signedWords (wordsOf w.vals w.sr raw).words []) (wirePrfMsg (skPrfOf w.key) 0) = none

theorem prfClosed : PrfClosed openAns := by
  intro w raw
  let q := wirePrfMsg (skPrfOf w.key) 0
  have tag : queryTag q = TAG_PRF_MSG := queryTag_wirePrfMsg _ _
  obtain ⟨f,n,r⟩ := prf_frames tag
  have u : wotsFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,wotsQuery,S2795.Wire.queryTag_wireHWots] at tag
    exact absurd tag (by decide)
  have b : rootRepFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,rootRepQuery,S2795.Wire.queryTag_wireHRep] at tag
    exact absurd tag (by decide)
  have g : guardFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (decodeBy_spec ha).2,a.physical,queryTag_siteQuery] at tag
    exact absurd tag (by decide)
  change openAns _ _ _ _ q = _
  simp only [openAns,f,n,r,u,b,g]

theorem gameWith_openAns (w : Plant) (pm : MsgTab) (raw : CtrTab) (Q : ℕ) (adv : Adversary Sizes69) :
    gameWith openAns w pm raw Q adv = detGame w pm raw Q adv := rfl

theorem expWith_openAns (Q : ℕ) (adv : Adversary Sizes69) :
    J8.Shared.expWith openAns Q adv = detExp Q adv := rfl


theorem struck_rate_one (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (rate : TableRate openAns w raw (struckChecks w raw) h) : 1 ≤ h := by
  obtain ⟨msg,yes⟩ := key_guess w raw
  have bound := rate ⟨[],[],[]⟩ _ msg (prfClosed w raw) rfl
  rwa [probEvent_eq_one_iff.2 ⟨by simp,fun y _ => yes y⟩] at bound

/-- One public constant guess, independent of the sampled key. -/
noncomputable def guessPlayer (k : BitVec 128) : Adversary Sizes69 := fun _ => do
  let _ ← (liftM (FSpec.query (.inl (.inr (wirePrfMsg k 0)))) : OracleComp FSpec _)
  return none

theorem one_guess_strikes (k : BitVec 128) (w : Plant) (pm : MsgTab) (raw : CtrTab) (hk : k = skPrfOf w.key) :
    Pr[Struck w raw | (simulateQ S2795.Transfer.shared (gameWith openAns w pm raw 1 (guessPlayer k))).run' ∅] = 1 := by
  classical
  subst k
  let q := wirePrfMsg (skPrfOf w.key) 0
  let st : DetSt := ⟨[],[],[]⟩
  obtain ⟨msg,yes⟩ := key_guess w raw
  have he : runWith openAns w pm raw (withVerify (guessPlayer (skPrfOf w.key)) w.pk) 1 S2795.LIFETIME st =
      callWith openAns w raw st q >>= fun a => pure (some ((),0,S2795.LIFETIME),a.2) := by
    unfold withVerify guessPlayer
    rw [bind_assoc]
    simp only [pure_bind]
    rfl
  have hc : openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q = none := prfClosed w raw
  rw [probEvent_eq_one_iff]
  refine ⟨by simp,?_⟩
  intro z hz
  unfold gameWith at hz
  rw [simulateQ_map,StateT.run'_eq,StateT.run_map,Functor.map_map,support_map] at hz
  obtain ⟨a,ha,rfl⟩ := hz
  rw [he,callWith,hc,bind_assoc] at ha
  simp only [pure_bind,simulateQ_bind,StateT.run_bind,mem_support_bind_iff,simulateQ_pure,
    StateT.run_pure,support_pure,Set.mem_singleton_iff] at ha
  obtain ⟨u,_,rfl⟩ := ha
  change struckChecks w raw (st.record (wordsOf w.vals w.sr raw) q u.1).checks
  rw [J8.Shared.record_fresh st _ msg (by rfl)]
  exact (of_decide_eq_true (yes u.1)).2

theorem real_Ycov_lt_one {S : Finset HTPos} {P : Prm Salt GoodDigest} (key : S2769.Security.IsKey S P)
    (C : List GoodDigest) : Ycov P covL C < 1 := by
  have bound := S2769.Cen.Ycov_le key C
  have density : cov P covL C ≤ 1 := SpikeJ.ev_le_const _ fun _ => ind_le_one _
  refine (bound.trans (mul_le_of_le_one_right (by simp) density)).trans_lt ?_
  have number : Match2769.acc < 1 := by decide +kernel
  change ENNReal.ofReal (Match2769.acc : ℝ) < 1
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by exact_mod_cast number)

section
variable {S : Finset HTPos} {P : Prm Salt GoodDigest} (key : S2769.Security.IsKey S P)
include key

theorem no_Ycov_struck_rate (w : Plant) (raw : CtrTab) (C : List GoodDigest) :
    ¬ TableRate openAns w raw (struckChecks w raw) (Ycov P covL C) :=
  fun hr => (real_Ycov_lt_one key C).not_ge (struck_rate_one w raw hr)

/-- The proposed survival inequality already fails on this fixed-key, one-query experiment. -/
theorem one_guess_breaks_fixed_survival (k : BitVec 128) (w : Plant) (pm : MsgTab) (raw : CtrTab)
    (hk : k = skPrfOf w.key) (C : List GoodDigest) :
    1 < Pr[Struck w raw | (simulateQ S2795.Transfer.shared (gameWith openAns w pm raw 1 (guessPlayer k))).run' ∅] +
      (1 - Ycov P covL C)^1 := by
  rw [one_guess_strikes k w pm raw hk,pow_one]
  exact (ENNReal.lt_add_right ENNReal.one_ne_top (ne_of_gt (tsub_pos_of_lt (real_Ycov_lt_one key C))))

end
end ShrincsGolfCandidate.J3
