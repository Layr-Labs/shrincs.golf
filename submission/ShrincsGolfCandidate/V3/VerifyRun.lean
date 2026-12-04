import ShrincsGolfCandidate.V3.Selective2940Loader
import ShrincsGolfCandidate.V3.VerifyLayerTotals
import ShrincsGolfCandidate.V3.VerifyTrace

namespace ShrincsGolfCandidate.V3.VerifyRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon Requests Digits BgsCode Spec VerifyInput VerifyBgs VerifyHt VerifyUnrank

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private theorem countedLayer (h : Hash) (tree : Nat) (l : Fin 4) (sig : HtLayerSig l)
    (cur : Node) (cost : Nat) {a b : Node → Nat} (tail : ∀ v, a v ≤ b v) :
    (match layerRecCtr h tree l sig cur with
      | none => 1
      | some c => match v3VerifyHtLayerF h tree l (withCtr sig c) cur with
        | none => 1 | some v => (c-sig.ctr.toNat)+cost+a v) ≤
    (match v3VerifyHtLayerRecF h tree l sig cur with
      | none => 1 | some v => recoveredOffset h tree l sig cur+cost+b v) := by
  unfold v3VerifyHtLayerRecF recoveredOffset
  cases layerRecCtr h tree l sig cur with
  | none => rfl
  | some c =>
    dsimp only [Option.getD_some]
    cases v3VerifyHtLayerF h tree l (withCtr sig c) cur with
    | none => rfl
    | some v => exact Nat.add_le_add_left (tail v) _

private theorem countedLast (h : Hash) (tree : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node) (cost : Nat) :
    (match layerRecCtr h tree l sig cur with
      | none => 1
      | some c => match v3VerifyHtLayerF h tree l (withCtr sig c) cur with
        | none => 1 | some _ => (c-sig.ctr.toNat)+cost) ≤
    (match v3VerifyHtLayerRecF h tree l sig cur with
      | none => 1 | some _ => recoveredOffset h tree l sig cur+cost) := by
  unfold v3VerifyHtLayerRecF recoveredOffset
  cases layerRecCtr h tree l sig cur with
  | none => rfl
  | some c => cases v3VerifyHtLayerF h tree l (withCtr sig c) cur <;> rfl

theorem verifyOn_const (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    let out := verifyOn h msg pk sig
    out.accepted = v3VerifyRecF h msg pk sig ∧ verifyRecCallsF h msg sig ≤ out.calls := by
  let n := findCtrSteps (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat
  cases found : ftsRecCtr h msg sig with
  | none =>
    have lo : 1 ≤ n := by
      change 1 ≤ findCtrSteps _ (6+1) _
      rw [findCtrSteps]; split <;> omega
    simpa only [verifyOn, v3VerifyRecF, verifyRecCallsF, found, true_and] using lo
  | some c =>
    let dec := decodeHMsg (h (reqHMsg c sig.rand msg))
    let root := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    have correct := htOn_correct h sig dec.treeIdx 4 0 (n+490) root
    have shape := totalHt_spec h sig dec.treeIdx.val root pk
    have nEq : n = c - sig.ctrFts.toNat + 1 := (RetryTrace.steps_found _ found).1
    have rh : 1 + 490 = 491 := rfl
    simp only [verifyOn, found]
    constructor
    · change acceptRoot (htOn h sig dec.treeIdx.val 4 0 (n+490) root).node pk = _
      rw [correct.1, shape.1]
      unfold v3VerifyRecF
      rw [found]
      simp only [acceptRoot]
      repeat' first | rfl | split <;> simp only [*]
    · change verifyRecCallsF h msg sig ≤ n+490+(htOn h sig dec.treeIdx.val 4 0 (n+490) root).calls
      apply le_trans _ (Nat.add_le_add_left correct.2 (n+490))
      rw [shape.2, nEq, Nat.add_assoc (c - sig.ctrFts.toNat) 1 490, rh]
      unfold verifyRecCallsF
      rw [found]
      apply Nat.add_le_add_left
      apply countedLayer h dec.treeIdx.val 0 (sig.ht 0) root 474
      intro r0
      apply countedLayer h dec.treeIdx.val 1 (sig.ht 1) r0 428
      intro r1
      apply countedLayer h dec.treeIdx.val 2 (sig.ht 2) r1 553
      intro r2
      exact countedLast h dec.treeIdx.val 3 (sig.ht 3) r2 (if htLeafIdx dec.treeIdx.val 3 < 256 then 415 else 414)

private theorem verify_run_summary (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2940) :
    let p := Images.submission.run .verify (msg, pk, sig)
    (evalWithAnswerFn h p).output =
      (if v3VerifyRecF h msg pk (decodeSig (Selective2940.widen sig)) then some () else none) ∧
    (evalWithAnswerFn h p).cycles ≤ 588000 ∧
    (evalWithAnswerFn h p).compressions ≤ 2411 ∧
    verifyRecCallsF h msg (decodeSig (Selective2940.widen sig)) ≤ hashCalls h p := by
  intro p
  let out := verifyOn h msg pk (decodeSig (Selective2940.widen sig))
  obtain ⟨steps, cost, t, hsteps, hcost, suffix, done⟩ := verify_trace h msg pk (Selective2940.widen sig)
  let k := steps + 9
  let c := 9 + cost
  have hk : k < 150009 := Nat.add_lt_add_right hsteps 9
  have hc : c+1 ≤ 588000 := by dsimp [c];omega
  have path : Trace Images.verifyImage (fun _=>h) 0 (initialState Images.submission .verify (msg,pk,sig)) k c out.comps out.calls t :=
    Trace.ordinary (Selective2940Loader.run msg pk sig) suffix
  have model : out.accepted = v3VerifyRecF h msg pk (decodeSig (Selective2940.widen sig)) ∧
      verifyRecCallsF h msg (decodeSig (Selective2940.widen sig)) ≤ out.calls := verifyOn_const h msg pk (decodeSig (Selective2940.widen sig))
  have hb : out.comps ≤ 2411 := verifyOn_bound _ _ _ _
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have finish := execute_halt fuel done.ecall done.service
  have evaluated := path.evaluate (fuel + 1)
  rw [steps, finish] at evaluated
  unfold p Submission.run
  simp only [evalWithAnswerFn_bind, Spec.hashCalls_bind]
  change evalWithAnswerFn h (execute (Images.submission.image .verify) CYCLE_LIMIT
    (initialState Images.submission .verify (msg, pk, sig))) = _ ∧
    Spec.hashCalls h (execute (Images.submission.image .verify) CYCLE_LIMIT
      (initialState Images.submission .verify (msg, pk, sig))) = _ at evaluated
  rw [evaluated.1, evaluated.2]
  refine ⟨?_, hc, ?_, ?_⟩
  · rw [← model.1, done.code]
    cases out.accepted <;> rfl
  · change out.comps + 0 ≤ 2411
    simpa only [Nat.add_zero] using hb
  · simpa only [hashCalls_pure, Nat.add_zero] using model.2

theorem output_eq (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2940) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if v3VerifyRecF h msg pk (decodeSig (Selective2940.widen sig)) then some () else none :=
  (verify_run_summary h msg pk sig).1

theorem cycles_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2940) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).cycles ≤ 588000 :=
  (verify_run_summary h msg pk sig).2.1

theorem compressions_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2940) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).compressions ≤ 2411 :=
  (verify_run_summary h msg pk sig).2.2.1

theorem calls_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2940) :
    verifyRecCallsF h msg (decodeSig (Selective2940.widen sig)) ≤ hashCalls h (Images.submission.run .verify (msg, pk, sig)) :=
  (verify_run_summary h msg pk sig).2.2.2

end ShrincsGolfCandidate.V3.VerifyRun
