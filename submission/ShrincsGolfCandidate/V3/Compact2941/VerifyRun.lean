import ShrincsGolfCandidate.V3.Compact2941.VerifyLayerTotals
import ShrincsGolfCandidate.V3.Compact2941.VerifyTrace

namespace ShrincsGolfCandidate.V3.Compact2941.VerifyRun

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
      change 1 ≤ findCtrSteps _ (15+1) _
      rw [findCtrSteps]; split <;> omega
    simpa only [verifyOn, v3VerifyRecF, verifyRecCallsF, found, true_and] using lo
  | some c =>
    let dec := decodeHMsg (h (reqHMsg c sig.rand msg))
    let root := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    have correct := htOn_correct h sig dec.treeIdx 4 0 (n+473) root
    have shape := totalHt_spec h sig dec.treeIdx.val root pk
    have nEq : n = c - sig.ctrFts.toNat + 1 := (RetryTrace.steps_found _ found).1
    have rh : 1 + 473 = 474 := rfl
    simp only [verifyOn, found]
    constructor
    · change acceptRoot (htOn h sig dec.treeIdx.val 4 0 (n+473) root).node pk = _
      rw [correct.1, shape.1]
      unfold v3VerifyRecF
      rw [found]
      simp only [acceptRoot]
      repeat' first | rfl | split <;> simp only [*]
    · change verifyRecCallsF h msg sig ≤ n+473+(htOn h sig dec.treeIdx.val 4 0 (n+473) root).calls
      apply le_trans _ (Nat.add_le_add_left correct.2 (n+473))
      rw [shape.2, nEq, Nat.add_assoc (c - sig.ctrFts.toNat) 1 473, rh]
      unfold verifyRecCallsF
      rw [found]
      apply Nat.add_le_add_left
      apply countedLayer h dec.treeIdx.val 0 (sig.ht 0) root 470
      intro r0
      apply countedLayer h dec.treeIdx.val 1 (sig.ht 1) r0 418
      intro r1
      apply countedLayer h dec.treeIdx.val 2 (sig.ht 2) r1 541
      intro r2
      exact countedLast h dec.treeIdx.val 3 (sig.ht 3) r2 (if htLeafIdx dec.treeIdx.val 3 < 256 then 420 else 419)

theorem summary (entry : VerifierPrelude.Engine) (h : Hash) (m : Message) (pk : PublicKey) (b : Selective2940.Public) :
    let w:=Selective2940.widen b
    let p:=SaltImages.submission.run .verify (m,pk,b)
    (evalWithAnswerFn h p).output=(if ShortModel.accepts h m pk w then some () else none) ∧
    (evalWithAnswerFn h p).cycles≤587800 ∧ (evalWithAnswerFn h p).compressions≤2410 := by
  intro w p
  let out:=model h m pk w
  obtain ⟨k,c,t,hk,hc,path,done⟩:=verify_trace entry h m pk b
  have sem : out.accepted=ShortModel.accepts h m pk w ∧ out.comps≤2410 := by
    by_cases ok : Wire.usable (Wire.compactView w)
    · simp only [out,model,ShortModel.accepts,if_pos ok]
      exact ⟨(verifyOn_const h m pk _).1,verifyOn_bound h m pk _⟩
    · simp [out,model,ShortModel.accepts,ok]
  let fuel:=CYCLE_LIMIT-k-1
  have n : fuel+1+k=CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT;omega
  have ev:=(path.evaluate (fuel+1)).1
  rw [n,execute_halt fuel done.ecall done.service] at ev
  change evalWithAnswerFn h (execute (SaltImages.submission.image .verify) CYCLE_LIMIT
    (initialState SaltImages.submission .verify (m,pk,b))) = _ at ev
  unfold p Submission.run
  simp only [evalWithAnswerFn_bind]
  rw [ev]
  refine ⟨?_,hc,?_⟩
  · rw [← sem.1,done.code];cases h : out.accepted <;> rfl
  · exact (Nat.add_zero _).le.trans sem.2

end ShrincsGolfCandidate.V3.Compact2941.VerifyRun
