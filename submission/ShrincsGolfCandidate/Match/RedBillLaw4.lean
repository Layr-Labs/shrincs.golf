-- Modified 2026-12-18 by Kasimir to track the paired program and signer history.
import ShrincsGolfCandidate.Match.J6Floor
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentBill2
import ShrincsGolfCandidate.Match.RedPkELaw
import ShrincsGolfCandidate.Match.UnsentLeak4
import ShrincsGolfCandidate.Match.J8GuessR1
import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.RedPkKFloor
import ShrincsGolfCandidate.Match.RedPkI
import ShrincsGolfCandidate.Match.RedPkESite
set_option debug.skipKernelTC true

/-! Reveal the actual visible records. In a hidden HT the posterior
price follows from the fresh-bank price. At unpublished F tops the
corresponding calls are already included in the global replay event. -/

namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
local notation "cE" => PkE.circuitCharge
open scoped ENNReal

variable {sd : List PairedVerify.Item} {sw : Words} {w0 : Plant}

theorem rem_reveal {sd' : List PairedVerify.Item} {sw' : Words}
    (hd : ∀ g ∈ sd, g ∈ sd') (hw : ∀ w ds, sw w = some ds → sw' w = some ds)
    (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd' sw' a b → f a = f b) :
    expectedValue (rem sd sw w0) (fun w => expectedValue (rem sd' sw' w) (f w)) =
      expectedValue (rem sd sw w0) fun w => f w w :=
  Seen.reveal hd hw f hf

theorem plant_rem (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd sw a b → f a = f b) :
    expectedValue ($ᵗ Plant) (fun w => expectedValue (rem sd sw w) (f w)) =
      expectedValue ($ᵗ Plant) fun w => f w w :=
  PkE.plant_rem f hf

theorem merkle_sq : mM + 2 * mG ≤ cE := Leak.merkle_sq
theorem wots_sq : mW + 2 * mG ≤ cE := Leak.wots_sq
theorem dead_sq : 2 ^ 60 * mG ≤ cE := Leak.dead_sq

open S2795.BudF (pr)
open PkF.HT (Draw factor)
open Classical

section
variable [Fintype Site] {l : Fin 4} {tr : TreeN l.val}

theorem early_hidden (hc : SignedConsistent sd sw) {c : NodeCall} (he : c.t = .ht l tr)
    (fresh : ∀ v : CircuitVals, pr (fun x : Draw =>
      c.q ∈ callsOf (Leak.refresh v x.1) x.2 (.ht l tr)) ≤ mG) :
    Pr[EarlyNode sd sw c | rem sd sw w0] ≤ J4.nodeGuess w0 c := by
  by_cases hu : Pub sd sw c.t
  · rw [probEvent_eq_zero_iff.mpr fun w _ hw => ?_]
    · exact bot_le
    · have h := hw.2
      rw [he] at h hu
      exact h ⟨hu,fun _ e => nomatch e⟩
  rw [he] at hu
  refine (probEvent_mono (q := fun w => c.q ∈ callsOf w.vals (w.sr (.ht l tr)) (.ht l tr))
    (fun w _ hw => by rw [← he]; exact hw.1)).trans ?_
  refine (PkF.HT.hidden hc hu _ fresh).trans_eq ?_
  rw [J4.nodeGuess,he]
  simp only [factor,ite_mul]

theorem msg_hidden (hc : SignedConsistent sd sw) (f : WotsLeaf) (he : f.sub = .ht l tr)
    (q : Query) (p : Node × Node)
    (fresh : ∀ v : CircuitVals, pr (fun x : Draw =>
      q ∈ callsOf (Leak.refresh v x.1) x.2 (.ht l tr)) ≤ mG) :
    Pr[EarlyMsg sw f q p | rem sd sw w0] ≤ J4.wordGuess w0 f := by
  have hn : f.l.val ≠ 0 := by
    intro hz; rw [WotsLeaf.sub,dif_pos hz] at he; cases he
  by_cases hu : Pub sd sw f.sub
  · rw [probEvent_eq_zero_iff.mpr fun w _ hw => ?_]
    · exact bot_le
    · exact Option.isSome_iff_ne_none.mp ((pub_sub hc f).mp hu) hw.1
  rw [he] at hu
  refine (probEvent_mono (q := fun w => q ∈ callsOf w.vals (w.sr (.ht l tr)) (.ht l tr))
    (fun w _ hw => by rw [← he]; exact hw.2)).trans ?_
  refine (PkF.HT.hidden hc hu _ fresh).trans_eq ?_
  rw [← he,J4.wordGuess,if_neg hn]
  simp only [factor,sub_up,Option.isSome_some,true_and,ite_mul]

end

variable {q : Query} {y : BitVec 256} {w : Plant}

theorem regular_top_false (hm : J8.mergeFrameR1 q = none) (hr : J8.regular w (sd,sw,q,y))
    {c : NodeCall} (h : nodeFrame q = some c) {p : PosN} (ht : c.t = .fts p)
    (hk : 4 ≤ c.k) (he : EarlyNode sd sw c w) : False := by
  have hu : ¬ Pub sd sw (.fts p) := by
    have hu := he.2
    rw [ht] at hu
    obtain ⟨n,hn⟩ : ∃ n, c.k = n + 4 := ⟨c.k-4, by omega⟩
    rw [hn] at hu
    exact fun hp => hu ⟨hp,fun _ e => nomatch e⟩
  have ha := he.1
  have eq : c.q = q := (S2795.Red.decodeBy_spec h).2
  rw [eq,ht] at ha
  exact hr.2 hm (.inr (.inl ⟨p,hu,ha,.inl ⟨c,h,ht,hk⟩⟩))

theorem regular_zero_false (hc : SignedConsistent sd sw)
    (hm : J8.mergeFrameR1 q = none) (hr : J8.regular w (sd,sw,q,y))
    {f : WotsLeaf} {n : Nat} {a b : Node} (h : wotsFrame q = some (f,n,a,b))
    (h0 : f.l.val = 0) (he : EarlyMsg sw f q (a,b) w) : False := by
  have hu : ¬ Pub sd sw f.sub := fun hp =>
    Option.isSome_iff_ne_none.mp ((pub_sub hc f).mp hp) he.1
  obtain ⟨p,hp⟩ : ∃ p, f.sub = .fts p := by
    rw [WotsLeaf.sub,dif_pos h0]; exact ⟨_,rfl⟩
  have ha := he.2
  rw [hp] at hu ha
  exact hr.2 hm (.inr (.inl ⟨p,hu,ha,.inr ⟨f,n,a,b,h,hp⟩⟩))

end ShrincsGolfCandidate.S2769.Red

/-! # Package K in the words of the outline (`PkK.lean`): H2 of `BillDet.lean` -/

namespace ShrincsGolfCandidate.S2769.Red.PkK

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)
open scoped ENNReal

/-- H2. -/
theorem security_below_keygen (adv : Adversary Sizes69) (Q : Nat) (hQ : Q < Q_KEYGEN) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment pairedProgram adv] = 0 :=
  security_below_keygen_of pairedProgram Q_KEYGEN
    (fun h sk => by change Q_KEYGEN ≤ calls h (some <$> keygenIdeal sk); rw [calls_map]; exact calls_keygenIdeal_ge h sk) adv Q hQ

end ShrincsGolfCandidate.S2769.Red.PkK

namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN)
open ShrincsGolfCandidate.S2795.Security (ofQ)
open ShrincsGolfCandidate.S2795.Transfer
open scoped ENNReal

theorem trees_fail_tight :
    Pr[fun w : Plant => ¬ TreesOk w.vals w.sr | $ᵗ Plant] ≤ ofQ (1 / 2 ^ 136) :=
  PkI.trees_fail_tight

theorem trees_fail :
    Pr[fun w : Plant => ¬ TreesOk w.vals w.sr | $ᵗ Plant] ≤ ofQ (33 / 10 / 2 ^ 130) :=
  PkI.trees_fail

theorem security_below_keygen (adv : Adversary Sizes69) (Q : Nat) (hQ : Q < Q_KEYGEN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment pairedProgram adv] = 0 :=
  PkK.security_below_keygen adv Q hQ

end ShrincsGolfCandidate.S2769.Red

/-! Marginal and joint posterior laws for the two merge parents enter the
union potential together. The non-merge estimate is independent of the
argument that a repeat class is charged at most once. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open J8 J8.R1
open J4 (baseGuess halfBadCharge)
open scoped ENNReal

variable {sd : List PairedVerify.Item} {sw : Words} {w0 : Plant}

/-- The non-merge field of GuessLaws. -/
def OtherGuesses : Prop :=
  ∀ (sd : List PairedVerify.Item) (sw : Words) (w0 : Plant) (q : Query) (y : BitVec 256),
    SkipOk sw → SignedConsistent sd sw → mergeFrameR1 q = none →
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤
      baseGuess w0 q + halfBadCharge sd + seedExtra

/-- All the static sites, including the step-zero guard correction. -/
theorem regular_site_price (hk : SkipOk sw) {q : Query} (hm : mergeFrameR1 q = none)
    (y : BitVec 256) {s : Site} {xs : List Node} (hf : frame q = some (s,xs)) :
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤
      baseGuess w0 q + halfBadCharge sd + seedExtra :=
  (PkE.regular_site hk hm hf).trans (add_le_add_left le_self_add _)

theorem regular_guard {q : Query} (hm : mergeFrameR1 q = none) (y : BitVec 256)
    (g : GuardSeed) (xs : List Node)
    (hf : frame q = some (.bgsGuard g.pos g.owner g.leaf 0,xs)) :
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤
      baseGuess w0 q + halfBadCharge sd + seedExtra := by
  refine (PkE.at_zero hm hf).trans ?_
  rw [← seedExtra_add,baseGuess,hf]
  exact add_le_add_left le_self_add _

theorem pot_reveal (raw : CtrTab) {sd' : List PairedVerify.Item} (hd : ∀ g ∈ sd, g ∈ sd')
    (h0 : ∀ g ∈ sd', AliveAt (wordsOf w0.vals w0.sr raw) g.pos) (checks : List Check) :
    expectedValue (rem sd (swOf raw sd w0) w0) (fun w =>
      unionPot sd' (swOf raw sd' w) w checks) = unionPot sd (swOf raw sd w0) w0 checks :=
  reveal_pot openView raw hd h0 checks

section
variable (other : OtherGuesses)
include other

omit other in
private theorem outside_search (k : MergeKeyR1) (i : Fin 2) : ¬ PkE.Feeds (k.site i) := by
  simp [MergeKeyR1.site, PkE.Feeds]

theorem guesses : GuessLaws where
  one k ds ws _a i hi :=
    PkE.guess_one (s := k.site i) rfl (outside_search k i) ((k.hidden_iff ds ws i).mp hi) _
  two k ds ws _a hi :=
    PkE.guess_two rfl rfl k.site_ne (outside_search k 0) (outside_search k 1)
      ((k.hidden_iff ds ws 0).mp (hi 0)) ((k.hidden_iff ds ws 1).mp (hi 1)) _ _
  other := other

theorem pot_query (hk : SkipOk sw) (hc : SignedConsistent sd sw) (checks : List Check)
    (q : Query) (y : BitVec 256) :
    unionPot sd sw w0 ((sd,sw,q,y) :: checks) ≤
      unionPot sd sw w0 checks + cost w0 checks sd q :=
  unionPot_query (guesses other) hk hc checks q y

theorem regular_bill (adv : Adversary Sizes69) (Q : Nat) :
    Pr[fun x => regularChecks x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) fun x => bill x.1 x.2.2.checks :=
  regularChecks_le_bill openView (guesses other) adv Q

end
end ShrincsGolfCandidate.S2769.Red
