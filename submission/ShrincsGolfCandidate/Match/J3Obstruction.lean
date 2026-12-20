-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.SmRun
import ShrincsGolfCandidate.S2795.RedProjRun
import ShrincsGolfCandidate.Match.RedBillDet2

/-! The table observer carries a price on each fresh call. The private
stride game in S54.Hazard supplies its transitions. Erasing calls against
a fixed answer table gives an ordinary digest adversary. -/
namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleSpec Bgs4.Ext2899.R97 S2769
open scoped ENNReal

/-- An R97 adversary with a continuation that sees the raw answer of a table call. -/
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

def rowCovered (sd : List GoodDigest) (g : GoodDigest) : Prop :=
  CodeW.Route.covered g.pos.U (Bind2.signedAt sd g.pos) g.ch

theorem rowCovered_mono (a b : List GoodDigest) (g : GoodDigest)
    (h : ∀ y ∈ a, y ∈ b) (c : rowCovered a g) : rowCovered b g :=
  CodeW.Route.covered_mono (fun _ hc => h _ hc) c

section
variable {P : Prm Salt GoodDigest} (acc : P.accProb < 1)
include acc

theorem real_Ycov_lt_one (C : List GoodDigest) : Ycov P rowCovered C < 1 := by
  have density : cov P rowCovered C ≤ 1 := SpikeJ.ev_le_const _ fun _ => ind_le_one _
  have e : Ycov P rowCovered C = P.accProb * cov P rowCovered C := by
    unfold Ycov cov Prm.accProb
    rw [expectedValue_def, tsum_fintype, Fintype.sum_bool]
    simp
  rw [e]
  exact (mul_le_of_le_one_right (by simp) density).trans_lt acc

end
end ShrincsGolfCandidate.J3
