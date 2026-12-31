-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
import ShrincsGolfCandidate.Match.SmRun
import ShrincsGolfCandidate.S2795.RedProjRun
import ShrincsGolfCandidate.Match.RedBillDet2
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.J3
open ShrincsGolf OracleSpec Bgs4.Ext2899.R97 S2769
open scoped ENNReal
inductive AdvY (G Msg D Qry : Type) where
  | done
  | hq (r : G) (m : Msg) (k : Option D → AdvY G Msg D Qry)
  | sign (m : Msg) (k : Option (G × D) → AdvY G Msg D Qry)
  | other (k : AdvY G Msg D Qry)
  | call (q : Qry) (hit : BitVec 256 → Bool) (g : ℝ≥0∞) (k : BitVec 256 → AdvY G Msg D Qry)
variable {G Msg D Qry : Type}
def toAdv (t : Qry → BitVec 256) : AdvY G Msg D Qry → Adv G Msg D
  | .done => .done
  | .hq r m k => .hq r m fun a => toAdv t (k a)
  | .sign m k => .sign m fun a => toAdv t (k a)
  | .other k => .other (toAdv t k)
  | .call q _ _ k => .other (toAdv t (k (t q)))
variable [DecidableEq Qry]
def Fresh : Finset Qry → AdvY G Msg D Qry → Prop
  | _, .done => True
  | S, .hq _ _ k => ∀ a, Fresh S (k a)
  | S, .sign _ k => ∀ a, Fresh S (k a)
  | S, .other k => Fresh S k
  | S, .call q _ _ k => q ∉ S ∧ ∀ y, Fresh (insert q S) (k y)
def Inside (domain : Finset Qry) : AdvY G Msg D Qry → Prop
  | .done => True
  | .hq _ _ k => ∀ a, Inside domain (k a)
  | .sign _ k => ∀ a, Inside domain (k a)
  | .other k => Inside domain k
  | .call q _ _ k => q ∈ domain ∧ ∀ y, Inside domain (k y)
abbrev FSpec : OracleSpec ((ℕ ⊕ Query) ⊕ Message) := World + SigningSpec Red.Sizes69
end ShrincsGolfCandidate.J3
namespace ShrincsGolfCandidate.J3
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open J8.Shared (Opening checkMemo gameWith runWith callWith)
open PkACD (queryTag_siteQuery queryTag_root queryTag_prfQuery)
open S2795.Wire (wirePrfMsg queryTag queryTag_wirePrfMsg)
open S2795.Red (decodeBy_spec prfMsgFrame prfMsgFrame_wirePrfMsg)
open scoped ENNReal
def TableRate (ans : Opening) (w : Plant) (raw : CtrTab) (B : List Check → Prop) (h : ℝ≥0∞) : Prop :=
  ∀ st q, hMsgFrameM q = none → ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q = none →
    checkMemo st q = none → Pr[fun y => checkFlag w raw B st q y = true | ($ᵗ BitVec 256)] ≤ h
def PrfClosed (ans : Opening) : Prop :=
  ∀ w raw, ans w raw [] (signedWords (wordsOf w.vals w.sr raw).words []) (wirePrfMsg (skPrfOf w.key) 0) = none
noncomputable def guessPlayer (k : BitVec 128) : Adversary Sizes69 := fun _ => do
  let _ ← (liftM (FSpec.query (.inl (.inr (wirePrfMsg k 0)))) : OracleComp FSpec _)
  return none
def rowCovered (sd : List PairedVerify.Item) (g : PairedVerify.Item) : Prop :=
  CodeW.View.Route.covered g.pos.U (Bind2.signedAt sd g.pos) g.c
theorem rowCovered_mono (a b : List PairedVerify.Item) (g : PairedVerify.Item)
    (h : ∀ y ∈ a, y ∈ b) (c : rowCovered a g) : rowCovered b g :=
  CodeW.View.Route.covered_mono (fun _ hc => h _ hc) c
section
variable {P : Prm Salt PairedVerify.Item} (acc : P.accProb < 1)
include acc
theorem real_Ycov_lt_one (C : List PairedVerify.Item) : Ycov P rowCovered C < 1 := by
  have density : cov P rowCovered C ≤ 1 := SpikeJ.ev_le_const _ fun _ => ind_le_one _
  have e : Ycov P rowCovered C = P.accProb * cov P rowCovered C := by
    unfold Ycov cov Prm.accProb
    rw [expectedValue_def, tsum_fintype, Fintype.sum_bool]
    simp
  rw [e]
  exact (mul_le_of_le_one_right (by simp) density).trans_lt acc
end
end ShrincsGolfCandidate.J3
