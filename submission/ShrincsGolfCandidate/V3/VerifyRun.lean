import ShrincsGolfCandidate.V3.Selective2940Loader
import ShrincsGolfCandidate.V3.VerifyLayerTotals
import ShrincsGolfCandidate.V3.VerifyTrace
import ShrincsGolfCandidate.V3.Security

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
        | none => 1 | some v => (c - sig.ctr.toNat) + cost + a v) ≤
    (match v3VerifyHtLayerRecF h tree l sig cur with
      | none => 1 | some v => recoveredOffset h tree l sig cur + cost + b v) := by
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
        | none => 1 | some _ => (c - sig.ctr.toNat) + cost) ≤
    (match v3VerifyHtLayerRecF h tree l sig cur with
      | none => 1 | some _ => recoveredOffset h tree l sig cur + cost) := by
  unfold v3VerifyHtLayerRecF recoveredOffset
  cases layerRecCtr h tree l sig cur with
  | none => rfl
  | some c => cases v3VerifyHtLayerF h tree l (withCtr sig c) cur <;> rfl

theorem verifyOn_const (h : Hash) (msg : Message) (pk : PublicKey) (w : Short) :
    let out := verifyOn h msg pk w
    out.accepted = v3VerifyShortF h msg pk w ∧ Security.verifyShortCallsF h msg w ≤ out.calls := by
  unfold verifyOn v3VerifyShortF Security.verifyShortCallsF
  by_cases hv : validShort w
  · rw [if_pos hv, if_pos hv, decide_eq_true hv, Bool.true_and]
    let sig := decodeSig w
    let n := findCtrSteps (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat
    cases found : ftsRecCtr h msg (decodeSig w) with
    | none =>
      dsimp only
      rw [found]
      have lo : 1 ≤ n := by
        change 1 ≤ findCtrSteps _ (9 + 1) _
        rw [findCtrSteps]; split <;> omega
      simpa only [v3VerifyRecF, verifyRecCallsF, found, true_and] using lo
    | some c =>
      dsimp only
      rw [found]
      dsimp only
      let dec := decodeHMsg (h (reqHMsg c sig.rand msg))
      let root := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
      have nEq : n = c - sig.ctrFts.toNat + 1 := (RetryTrace.steps_found _ found).1
      have rh : 1 + 482 = 483 := rfl
      by_cases hcan : bgsCanonical dec sig.bgs6 sig.bgs7 = true
      · rw [if_pos hcan]
        have correct := htOn_correct h sig dec.treeIdx 4 0 (n + 482) root
        have shape := totalHt_spec h sig dec.treeIdx.val root pk
        constructor
        · change acceptRoot (htOn h sig dec.treeIdx.val 4 0 (n + 482) root).node pk = _
          rw [correct.1, shape.1]
          unfold v3VerifyRecF
          rw [found]
          dsimp only
          rw [show (!bgsCanonical dec sig.bgs6 sig.bgs7) = false by simp [hcan], if_neg (by decide)]
          simp only [acceptRoot]
          repeat' first | rfl | split <;> simp only [*]
        · change verifyRecCallsF h msg sig ≤ n + 482 + (htOn h sig dec.treeIdx.val 4 0 (n + 482) root).calls
          apply le_trans _ (Nat.add_le_add_left correct.2 (n + 482))
          rw [shape.2, nEq, Nat.add_assoc (c - sig.ctrFts.toNat) 1 482, rh]
          unfold verifyRecCallsF
          rw [found]
          dsimp only
          rw [show (!bgsCanonical dec sig.bgs6 sig.bgs7) = false by simp [hcan], if_neg (by decide)]
          apply Nat.add_le_add_left
          apply countedLayer h dec.treeIdx.val 0 (sig.ht 0) root 464
          intro r0
          apply countedLayer h dec.treeIdx.val 1 (sig.ht 1) r0 429
          intro r1
          apply countedLayer h dec.treeIdx.val 2 (sig.ht 2) r1 545
          intro r2
          exact countedLast h dec.treeIdx.val 3 (sig.ht 3) r2 (419 + xmssMergeCount 3 (htLeafIdx dec.treeIdx.val 3))
      · rw [if_neg hcan]
        have hnot : (!bgsCanonical dec sig.bgs6 sig.bgs7) = true := by simp [hcan]
        constructor
        · unfold v3VerifyRecF; rw [found]; dsimp only; rw [hnot, if_pos rfl]
        · unfold verifyRecCallsF; rw [found]; dsimp only; rw [hnot, if_pos rfl]
          change c - sig.ctrFts.toNat + 483 ≤ n + 482
          rw [nEq]
  · rw [if_neg hv, if_neg hv, decide_eq_false hv, Bool.false_and]
    exact ⟨rfl, Nat.le_refl 0⟩

private theorem verify_run_summary (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    let p := Images.submission.run .verify (msg, pk, sig)
    (evalWithAnswerFn h p).output =
      (if v3VerifyShortF h msg pk (Selective2940.widen sig) then some () else none) ∧
    (evalWithAnswerFn h p).cycles ≤ 586600 ∧
    (evalWithAnswerFn h p).compressions ≤ 2405 ∧
    Security.verifyShortCallsF h msg (Selective2940.widen sig) ≤ hashCalls h p := by
  intro p
  let out := verifyOn h msg pk (Selective2940.widen sig)
  obtain ⟨steps, cost, t, hsteps, hcost, suffix, done⟩ := verify_trace h msg pk (Selective2940.widen sig)
  let k := steps + 7
  let c := 7 + cost
  have hk : k < 170007 := Nat.add_lt_add_right hsteps 7
  have hc : c + 1 ≤ 586600 := by dsimp [c]; omega
  have path : Trace Images.verifyImage (fun _ => h) 0
      (initialState Images.submission .verify (msg, pk, sig)) k c out.comps out.calls t :=
    (Trace.ordinary (Selective2940Loader.run msg pk sig) suffix).costs (by omega) rfl rfl rfl
  have model : out.accepted = v3VerifyShortF h msg pk (Selective2940.widen sig) ∧
      Security.verifyShortCallsF h msg (Selective2940.widen sig) ≤ out.calls :=
    verifyOn_const h msg pk (Selective2940.widen sig)
  have hb : out.comps ≤ 2405 := verifyOn_bound _ _ _ _
  let fuel := CYCLE_LIMIT - k - 1
  have hstepsEq : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have finish := execute_halt fuel done.ecall done.service
  have evaluated := path.evaluate (fuel + 1)
  rw [hstepsEq, finish] at evaluated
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
  · change out.comps + 0 ≤ 2405
    simpa only [Nat.add_zero] using hb
  · simpa only [hashCalls_pure, Nat.add_zero] using model.2

theorem output_eq (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if v3VerifyShortF h msg pk (Selective2940.widen sig) then some () else none :=
  (verify_run_summary h msg pk sig).1

theorem cycles_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).cycles ≤ 586600 :=
  (verify_run_summary h msg pk sig).2.1

theorem compressions_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).compressions ≤ 2405 :=
  (verify_run_summary h msg pk sig).2.2.1

theorem calls_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    Security.verifyShortCallsF h msg (Selective2940.widen sig) ≤
      hashCalls h (Images.submission.run .verify (msg, pk, sig)) :=
  (verify_run_summary h msg pk sig).2.2.2

end ShrincsGolfCandidate.V3.VerifyRun
