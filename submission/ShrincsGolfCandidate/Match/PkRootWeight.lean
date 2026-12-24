-- Modified 2026-12-18 by Kasimir to track the paired program and signer history.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.PkRoot
import ShrincsGolfCandidate.Match.UnsentLeak4
import ShrincsGolfCandidate.Match.SmWeight
set_option debug.skipKernelTC true

/-! The table-call factors are independent of the signer simulation. -/
namespace ShrincsGolfCandidate
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Scheme S2769.Red
open S2795.Red (prfMsgFrame)
open Bgs4.Security.WaveD.Kernel (fr)
open scoped ENNReal

namespace J3
/-- Single-answer output tests in the decoder order of queryBad. -/
noncomputable def Output (w : Plant) (raw : CtrTab) (q : Query) (y : BitVec 256) : Prop :=
  match frame q with
  | some (s,_) => s.output y w
  | none => match nodeFrame q with
    | some c => HitNode c y w
    | none => match rootFrame q with
      | some _ => False
      | none => match prfAny q, prfMsgFrame q with
        | none, none => match wotsFrame q with
          | some (f,_,_,_) => ∃ ds, (wordsOf w.vals w.sr raw).words f = some ds ∧
              decodeU f.l.val (parentCarry w.vals w.sr f) y = some ds
          | none => ∃ a : GuardRead, a.q = q ∧
              w.guardAt a.pos a.owner.val a.d.val a.i.val a.st.val ≠ some a.x ∧
              w.guardAt a.pos a.owner.val a.d.val a.i.val (a.st.val+1) = some (chainNodeOf y)
        | _, _ => False

def outputChecks (w : Plant) (raw : CtrTab) (xs : List Check) := ∃ ch ∈ xs, Output w raw ch.2.2.1 ch.2.2.2

end J3

namespace J4
open Classical
local notation "cE" => PkE.circuitCharge
open Bgs4.Security.WaveD.Kernel (fr_add fr_le_fr)

/-- Charge single-hidden quarters and halves here. Owner roots use the
half surcharge. Unpublished F tops and two-hidden pairs are paid globally. -/
noncomputable def nodeGuess (w : Plant) (c : NodeCall) : ℝ≥0∞ :=
  match c.t with
  | .fts _ => if c.k < 3 then PkE.nC else 0
  | .ht .. => if c.t.up.isSome ∧ ¬ (pairA w.vals (w.sr c.t) c.t).isSome then 2 ^ 60 * mG else 2 * mG

noncomputable def wordGuess (w : Plant) (f : WotsLeaf) : ℝ≥0∞ :=
  if f.l.val = 0 then 0 else
    if ¬ (pairA w.vals (w.sr f.sub) f.sub).isSome then 2 ^ 60 * mG else 2 * mG

/-- Step zero of a polynomial guard pays the excess over nS separately. -/
noncomputable def baseGuess (w : Plant) (q : Query) : ℝ≥0∞ :=
  match frame q with
  | some (s, _) => match s with
    | .bgsGuard _ _ _ st => if st.val = 0 then PkE.nS else PkE.nC
    | .bgsMerge .. | .bgsEdge .. | .bgsNode .. => PkE.nC
    | .htF _ _ _ _ st => if st.val = 0 then PkE.nP else PkE.nC
    | .htLeaf .. => PkE.nC * PkE.nC
  | none => match nodeFrame q with
    | some c => nodeGuess w c
    | none => match rootFrame q with
      | some _ => 0
      | none => match prfAny q with
        | some _ => PkE.nS
        | none => match prfMsgFrame q with
          | some _ => PkE.nS
          | none => match wotsFrame q with
            | some (f, _, _, _) => wordGuess w f
            | none => if ∃ a : GuardRead, a.q = q then PkE.nC else 0

theorem nS_le_cE : PkE.nS ≤ cE := by
  rw [PkE.cE_eq]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem dead_mG_le_nS : (2 : ℝ≥0∞) ^ 60 * mG ≤ PkE.nS := by
  refine (mul_le_mul_right Leak.mG_le _).trans ?_
  have e : (2 : ℝ≥0∞) ^ 60 * fr 1 (2 ^ 212) = fr (2 ^ 60) (2 ^ 212) := by
    unfold fr; rw [← mul_div_assoc]; norm_num
  rw [e]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem two_mG_le_dead : (2 : ℝ≥0∞) * mG ≤ (2 : ℝ≥0∞) ^ 60 * mG :=
  mul_le_mul' (by norm_num) le_rfl

theorem two_mG_le_nS : (2 : ℝ≥0∞) * mG ≤ PkE.nS :=
  two_mG_le_dead.trans dead_mG_le_nS

theorem nP_le_nS : PkE.nP ≤ PkE.nS := by
  unfold PkE.nP PkE.nS
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem baseGuess_le_nS (w : Plant) (q : Query) : baseGuess w q ≤ PkE.nS := by
  unfold baseGuess
  cases frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    cases s with
    | bgsGuard _ _ _ st => dsimp only; split_ifs; exacts [le_rfl, nC_le_nS]
    | bgsMerge | bgsEdge | bgsNode => exact nC_le_nS
    | htF _ _ _ _ st => dsimp only; split_ifs; exacts [nP_le_nS, nC_le_nS]
    | htLeaf => exact nC_sq_le_nS
  | none =>
    cases nodeFrame q with
    | some c =>
      change nodeGuess w c ≤ _
      unfold nodeGuess
      split
      · split_ifs; exacts [nC_le_nS, bot_le]
      · split_ifs; exacts [dead_mG_le_nS, two_mG_le_nS]
    | none =>
      cases rootFrame q with
      | some _ => exact bot_le
      | none =>
        cases prfAny q with
        | some _ => exact le_rfl
        | none =>
          cases prfMsgFrame q with
          | some _ => exact le_rfl
          | none =>
            cases wotsFrame q with
            | some p =>
              rcases p with ⟨f, n, a, b⟩
              change wordGuess w f ≤ _
              unfold wordGuess; split_ifs; exacts [bot_le, two_mG_le_nS, dead_mG_le_nS]
            | none => dsimp only; split_ifs; exacts [nC_le_nS, bot_le]

theorem baseGuess_ne_top (w : Plant) (q : Query) : baseGuess w q ≠ ⊤ :=
  ne_top_of_le_ne_top nS_ne_top (baseGuess_le_nS w q)

end J4

namespace J8
open Classical
open J4 (baseGuess)
open J3 (outputChecks)

/-- Each folded leaf is a single call. Its output needs no pending credit. -/
noncomputable def outputWeight (w : Plant) (raw : CtrTab) (xs : List Check) : ℝ≥0∞ :=
  if outputChecks w raw xs then 0 else 1

theorem outputWeight_le_one (w : Plant) (raw : CtrTab) (xs : List Check) : outputWeight w raw xs ≤ 1 := by
  unfold outputWeight; split <;> simp

theorem outputWeight_nil (w : Plant) (raw : CtrTab) : outputWeight w raw [] = 1 := by
  simp [outputWeight,outputChecks]

def outputOrPkChecks (w : Plant) (raw : CtrTab) (xs : List Check) :=
  outputChecks w raw xs ∨ RootHit w xs

noncomputable def outputPkWeight (w : Plant) (raw : CtrTab) (xs : List Check) : ℝ≥0∞ :=
  outputWeight w raw xs * rootWeight w xs

theorem outputPkWeight_le_one (w : Plant) (raw : CtrTab) (xs : List Check) :
    outputPkWeight w raw xs ≤ 1 :=
  (mul_le_mul' (outputWeight_le_one w raw xs) (rootWeight_le_one w xs)).trans (by simp)

theorem outputPkWeight_nil (w : Plant) (raw : CtrTab) : outputPkWeight w raw [] = 1 := by
  rw [outputPkWeight, outputWeight_nil, rootWeight_nil, mul_one]

theorem rootStage_price (w : Plant) (raw : CtrTab) {q : Query} {k : PkChain.ChainQuery}
    (hs : rootStage q = some k) :
    baseGuess w q = 0 ∧ frame q = none ∧ ∀ y, ¬ J3.Output w raw q y := by
  cases hr : rootRepFrame q with
  | some p =>
    obtain ⟨a,b,c,d,e,f,g⟩ := rootRep_apart hr
    simp [baseGuess, J3.Output, a,b,c,d,e,f,g]
  | none =>
    cases ht : rootFrame q with
    | none => simp [rootStage, hr, ht] at hs
    | some p =>
      obtain ⟨-, rfl⟩ := S2795.Red.decodeBy_spec ht
      have b : nodeFrame (rootQuery p.1 p.2) = none :=
        S2795.Red.decodeBy_none fun _ hc => node_ne_root hc _ _
      simp [baseGuess, J3.Output, frame_root,b,ht]

theorem rootStage_stable (w : Plant) (raw : CtrTab) (xs : List Check) (sd : List PairedVerify.Item)
    (sw : Words) {q : Query} {k : PkChain.ChainQuery} (hs : rootStage q = some k) (y : BitVec 256) :
    outputChecks w raw ((sd, sw, q, y) :: xs) = outputChecks w raw xs ∧
    outputWeight w raw ((sd, sw, q, y) :: xs) = outputWeight w raw xs := by
  have e : outputChecks w raw ((sd,sw,q,y)::xs) = outputChecks w raw xs := by
    simp [outputChecks, (rootStage_price w raw hs).2.2 y]
  exact ⟨e, by rw [outputWeight,outputWeight,e]⟩

open PkChain in
theorem outputPkWeight_step_cons (w : Plant) (raw : CtrTab) (xs : List Check) (sd : List PairedVerify.Item)
    (sw : Words) (q : Query) (hf : ¬ ∃ ch ∈ xs, ch.2.2.1 = q) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : PkE.circuitCharge ≤ PkE.nS + h) (hg : baseGuess w q ≤ PkE.nS)
    (other : ∀ sv ≤ 1, baseGuess w q + sv * (outputWeight w raw xs * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if decide (¬ outputChecks w raw xs ∧ outputChecks w raw ((sd,sw,q,y) :: xs))
        then 0 else outputWeight w raw ((sd,sw,q,y) :: xs)))
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (outputPkWeight w raw xs * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if decide (¬ outputOrPkChecks w raw xs ∧ outputOrPkChecks w raw ((sd,sw,q,y) :: xs))
        then 0 else outputPkWeight w raw ((sd,sw,q,y) :: xs)) := by
  cases hs : rootStage q with
  | none =>
    have H := prodWeight_step_other (outputWeight w raw) (outputChecks w raw) (rootSpec w)
      hg xs (chainStateOf xs) ($ᵗ BitVec 256) (fun y => (sd,sw,q,y) :: xs)
      _ (fun _ => rfl) other sv hsv
    simpa only [outputPkWeight, rootWeight, outputOrPkChecks, RootHit, chainStateOf, hs,
      decide_eq_true_eq] using H
  | some k =>
    have he := rootStage_stable w raw xs sd sw hs
    have H := prodWeight_step_pk (outputWeight w raw) (outputChecks w raw) (outputWeight_le_one w raw)
      (fun l hl => by rw [outputWeight, if_pos hl]) (rootSpec w) hh hc xs (chainStateOf xs)
      k (root_fresh hs hf) zero_le_gCap sv hsv
    rw [(rootStage_price w raw hs).1]
    simpa only [outputPkWeight, rootWeight, outputOrPkChecks, RootHit, chainStateOf, hs,
      decide_eq_true_eq, fun y => (he y).1, fun y => (he y).2] using H

theorem outputOrPkChecks_nil (w : Plant) (raw : CtrTab) : ¬ outputOrPkChecks w raw [] := by
  simp [outputOrPkChecks, J3.outputChecks, RootHit, PkChain.ChainHit, chainStateOf, PkChain.ChainState.init]

open S2769.SaltCore
open S2795.Red (Within within_bind within_hQuery)
open S2795.Wire (queryTag_wireHRep)

/- The only open root inputs are the planted pair and the two honest
repetitions. This is the interface needed from the detached game. -/
section
variable (ans : Plant → CtrTab → List PairedVerify.Item → Words → Query → Option (BitVec 256))
  (openRoot : ∀ w raw sd sw a b, (ans w raw sd sw (rootQuery a b)).isSome →
    (a,b) = rootPair w.vals w.sr)
  (openRep : ∀ w raw sd sw j x, (ans w raw sd sw (rootRepQuery j x)).isSome →
    x = w.rt.input j)
include openRoot openRep in
theorem rootHit_of_recorded_chain (w : Plant) (raw : CtrTab) (xs : List Check)
    (sd : List PairedVerify.Item) (sw : Words) (h : Hash) (p : Node × Node)
    (hc : ∀ ch ∈ xs, ch.2.2.2 = h ch.2.2.1)
    (hq : Within h (fun q => (ans w raw sd sw q).isSome ∨ (hMsgFrameM q).isSome ∨
      ∃ ch ∈ xs, ch.2.2.1 = q) (pkChainM p))
    (hit : evalWithAnswerFn h (pkChainM p) = w.pk) (hne : p ≠ rootPair w.vals w.sr) :
    RootHit w xs := by
  have rep (j : Fin 2) (x : BitVec 256)
      (hq' : (ans w raw sd sw (rootRepQuery j x)).isSome ∨ (hMsgFrameM (rootRepQuery j x)).isSome ∨
        ∃ ch ∈ xs, ch.2.2.1 = rootRepQuery j x) : RootKnown w xs (rootRepQuery j x) := by
    rcases hq' with ho | hm | hm
    · exact .inr (.inl ⟨j, by rw [openRep w raw sd sw j x ho]⟩)
    · obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp hm
      have t := queryTag_of_hMsgFrameM e
      rw [rootRepQuery, queryTag_wireHRep] at t
      exact absurd t (by decide)
    · exact .inr (.inr hm)
  refine rootHit_of_chain w xs h p hc ?_ hit hne
  simp only [pkChainM, within_bind, within_hQuery, S2795.Scheme.evalWithAnswerFn_hQuery] at hq ⊢
  refine ⟨?_, rep 0 _ hq.2.1, rep 1 _ hq.2.2.1, by simp [Within]⟩
  rcases hq.1 with ho | hm | hm
  · exact (hne (openRoot w raw sd sw p.1 p.2 ho)).elim
  · obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp hm
    have t := queryTag_of_hMsgFrameM e
    have tt := PkACD.queryTag_root p.1 p.2
    exact absurd (tt.symm.trans t) (by decide)
  · exact .inr (.inr hm)

end
end J8
end ShrincsGolfCandidate
