import ShrincsGolfCandidate.V3.CarryVerifyAuthBase
import ShrincsGolfCandidate.V3.CarryAuthFused

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon R2aMaps R2aVerifyCommon VerifyClimb VerifyDigits R2aHtLayout
open ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.Spec

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

theorem xmss_step (answer : Tape) (i : Nat) {s : MachineState} {layer : Fin 4}
    {height index ptr : Nat} {tree : Word} {node : Node}
    (head : XmssHead s layer height index ptr tree node) (hh : height ≤ htH layer)
    (heightPos : 0 < height) (available : (index ^^^ 1) < xmssLevelCount (htN layer) (height - 1))
    (hi : index < 1024) (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    let k := if index % 2 = 0 then 53 else 52
    ∃ t, Trace image answer i s k (135 + k) 1 1 t ∧
      XmssHead t layer (height + 1) (index / 2) (ptr + 16) tree
        (loNode (answer i (xmssQuery layer height index tree node (CarryAuth.read s height ptr)))) ∧
      RawAt t 0x2200 (answer i (xmssQuery layer height index tree node (CarryAuth.read s height ptr))) ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a := by
  let b := xmssBranch.res.toState s
  let read := CarryAuth.fused.res.toState b
  have read_eq : read = CarryAuth.state b := CarryAuth.fused_eq b
  let r := xmssRead.res.toState read
  let q := xmssQuery layer height index tree node (CarryAuth.read s height ptr)
  let call := (xmssPut (decide (index % 2 = 0))).toState r
  let after := writeHash call (answer i q)
  let t := xmssAnswer.res.toState after
  have go : b.pc = 0x1e6c := (xmssBranch_pc head (by omega)).trans (if_pos hh)
  have authPath : Steps image b 11 14 read := read_eq.symm ▸ CarryAuth.steps b go ptr head.ptrReg align bound
  have target : read.pc = 0x1e88 := by rw [read_eq]; exact (xmss_auth_pc head hi).trans (if_pos available)
  have readPath : Steps image read 12 12 r :=
    block_steps xmssRead (codeAt_drop image 0x1e88 930 rfl (by decide))
      trivial (hashBases_entry read _ target head.source head.dest)
  have choosePc : r.pc = if index % 2 = 0 then 0x1eb8 else 0x1ecc := by
    change (xmssRead.res.toState read).pc = _
    rw [read_eq]; exact xmss_read_pc s index head.indexReg hi
  have packet : hashInput call = q := by
    change hashInput ((xmssPut (decide (index % 2 = 0))).toState (xmssRead.res.toState read)) = q
    rw [read_eq]; exact xmss_request_packet head hh hi
  have nd : call.getReg .x12 = 0x2200 := by
    by_cases h : index % 2 = 0 <;> simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have digest (a : Word) := writeHash_words call (answer i q) 0x2200 nd a
  have callPc : call.pc = 0x1ef4 := by
    by_cases h : index % 2 = 0 <;> simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have fetchCall : fetch image call = some (.base .ECALL) :=
    (show fetch image call = fetch image (initialMachine.setPC call.pc) from rfl).trans
      (callPc.symm ▸ (rfl : fetch image (initialMachine.setPC 0x1ef4) = some (.base .ECALL)))
  have service : call.getReg .x5 = 0 := by
    by_cases h : index % 2 = 0 <;> simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have srcArg : call.getReg .x10 = 0x2000 := by
    by_cases h : index % 2 = 0 <;> simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have lenArg : call.getReg .x11 = 64 := by
    by_cases h : index % 2 = 0 <;> simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have hd : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash fetchCall service (hashArguments_fixed call srcArg lenArg nd)
      packet (by change 0 < 6; decide)
  have dstAfter : after.getReg .x3 = 0x2200 := by
    change (writeHash call (answer i q)).getReg .x3 = _
    rw [writeHash_reg]
    by_cases h : index % 2 = 0
    · have eq : call = xmssEven.res.toState r := by simp only [call, xmssPut, h, decide_true, if_true]
      rw [eq]
      rfl
    · have eq : call = xmssOdd.res.toState r := by simp only [call, xmssPut, h, decide_false, if_false, Bool.false_eq_true]
      rw [eq]
      rfl
  have finish : Steps image after 17 20 t := path_steps xmssAnswer trivial (pin_entry (init_entry after (by
    change call.pc + 4 = _
    rw [callPc]
    rfl)) dstAfter)
  have before := (xmssBranch_path s head.pc).trans (authPath.trans readPath)
  have full : ∃ k, (k = if index % 2 = 0 then 53 else 52) ∧ Trace image answer i s k (135 + k) 1 1 t := by
    by_cases parity : index % 2 = 0
    · have eq : call = xmssEven.res.toState r := by simp only [call, xmssPut, parity, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      have hpath : Steps image r 11 11 call := by
        rw [eq]
        exact path_steps xmssEven trivial (hashBases_entry r _ (choosePc.trans (if_pos parity)) rfl rfl)
      exact ⟨53, (if_pos parity).symm, Trace.ordinary (before.trans hpath) (hd.trans (.ofSteps finish))⟩
    · have eq : call = xmssOdd.res.toState r := by simp only [call, xmssPut, parity, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      have hpath : Steps image r 10 10 call := by
        rw [eq]
        exact path_steps xmssOdd trivial (hashBases_entry r _ (choosePc.trans (if_neg parity)) rfl rfl)
      exact ⟨52, (if_neg parity).symm, Trace.ordinary (before.trans hpath) (hd.trans (.ofSteps finish))⟩
  obtain ⟨k, hk, trace⟩ := full
  subst k
  have w0 : after.getMem 0x2200 = (answer i q).extractLsb' 0 64 := by rw [digest]; rfl
  have w1 : after.getMem 0x2208 = (answer i q).extractLsb' 64 64 := by rw [digest]; rfl
  have w2 : after.getMem 0x2210 = (answer i q).extractLsb' 128 64 := by rw [digest]; rfl
  have w3 : after.getMem 0x2218 = (answer i q).extractLsb' 192 64 := by rw [digest]; rfl
  refine ⟨t, trace, ?_, ⟨w0, w1, w2, w3⟩, ?_⟩
  · have reg (rg : Reg) (h : rg = .x8 ∨ rg = .x9 ∨ rg = .x18 ∨ rg = .x19 ∨ rg = .x21 ∨ rg = .x22 ∨ rg = .x26) :
        call.getReg rg = s.getReg rg := by
      by_cases parity : index % 2 = 0 <;> simp only [call, xmssPut, parity, decide_true, decide_false, if_true] <;>
        rcases h with h | h | h | h | h | h | h <;> subst rg <;> rfl
    have src : t.getReg .x31 = 0x2000 := by
      change (writeHash call (answer i q)).getReg .x31 = _
      rw [writeHash_reg]
      by_cases parity : index % 2 = 0 <;> simp only [call, xmssPut, parity, decide_true, decide_false,
        if_true, if_false, Bool.false_eq_true] <;> rfl
    have dst : t.getReg .x3 = 0x2200 := rfl
    refine ⟨rfl, src, dst,
      (writeHash_reg call (answer i q) .x8).trans ((reg .x8 (by decide)).trans head.layerReg), ?_, ?_,
      (writeHash_reg call (answer i q) .x18).trans ((reg .x18 (by decide)).trans head.heightLimit), ?_, ?_,
      (writeHash_reg call (answer i q) .x9).trans ((reg .x9 (by decide)).trans head.treeReg), ?_, ?_⟩
    · change after.getReg .x22 + BitVec.ofNat 64 1 = _
      rw [writeHash_reg, reg .x22 (by decide), head.heightReg, ofNat64_add]
    · change (after.getReg .x19 + BitVec.ofNat 64 1) >>> (1 : Nat) = _
      rw [writeHash_reg, reg .x19 (by decide), head.countReg]
      exact xmss_count_advance layer height heightPos
    · change after.getReg .x26 >>> (1 : Nat) = _
      rw [writeHash_reg, reg .x26 (by decide), head.indexReg, shr_one _ (by omega)]
    · change after.getReg .x21 + BitVec.ofNat 64 16 = _
      rw [writeHash_reg, reg .x21 (by decide), head.ptrReg, ofNat64_add]
    · change after.getMem 0x2200 = _
      rw [digest]
      rfl
    · change merkleHi (after.getMem 0x2208) (rv64_remu (after.getMem 0x2210) 5) = _
      rw [w1, w2, ← loNode_hi]
  · intro a ha
    change after.getMem a = s.getMem a
    have outside : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat := by omega
    have beforeCall : call.getMem a = r.getMem a := by
      by_cases parity : index % 2 = 0
      · simpa only [call, xmssPut, parity, decide_true, if_true] using
          result_frame_outside_constants xmssEven.res r 0x2000 0x2040 a outside (by decide)
      · simpa only [call, xmssPut, parity, decide_false, Bool.false_eq_true, if_false] using
          result_frame_outside_constants xmssOdd.res r 0x2000 0x2040 a outside (by decide)
    have beforeRead : r.getMem a = s.getMem a :=
      result_frame_outside_constants xmssRead.res read 0x2000 0x2040 a outside (by decide)
    rw [writeHash_frame_outside call (answer i q) a 0x2200 nd (by decide)
      (by change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat; omega), beforeCall, beforeRead]



end ShrincsGolfCandidate.V3.VerifyHt
