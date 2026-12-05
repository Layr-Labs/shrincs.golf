import ShrincsGolfCandidate.V3.CarryVerifyChains

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon R2aMaps R2aVerifyCommon VerifyClimb VerifyDigits R2aHtLayout
open ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.Spec

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block xmssBranch := symRunAux {} (Images.verifyCode.drop 786) 0x1c48 1 SymState.init
shrincs_block xmssRead := symRunAux {} (Images.verifyCode.drop 795) 0x1c6c 12 hashBases
shrincs_block xmssEven := pathRun {} image 0 12 0x1c9c hashBases
shrincs_block xmssOdd := pathRun {} image 0 11 0x1cb0 hashBases
shrincs_block xmssAnswer := pathRun {} image 0x1c48 18 0x1cd4 (pin SymState.init .x12 0x2200)
shrincs_block xmssExit := pathRun {} image 0x1cf4 2 0x1c4c SymState.init

structure XmssHead (s : MachineState) (layer : Fin 4) (height index ptr : Nat)
    (tree : Word) (node : Node) : Prop where
  pc : s.pc = 0x1c48
  source : s.getReg .x10 = 0x2000
  dest : s.getReg .x12 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 layer.val
  heightReg : s.getReg .x22 = BitVec.ofNat 64 height
  countReg : s.getReg .x19 = BitVec.ofNat 64 (xmssLevelCount (htN layer) (height - 1))
  heightLimit : s.getReg .x18 = BitVec.ofNat 64 (htH layer)
  indexReg : s.getReg .x26 = BitVec.ofNat 64 index
  ptrReg : s.getReg .x21 = BitVec.ofNat 64 ptr
  treeReg : s.getReg .x9 = tree
  low : s.getReg .x23 = node.1
  high : s.getReg .x24 = node.2

theorem htH_small (layer : Fin 4) : htH layer ≤ 10 := by fin_cases layer <;> decide

theorem xmssBranch_path (s : MachineState) (pc : s.pc = 0x1c48) :
    Steps image s 1 1 (xmssBranch.res.toState s) :=
  block_steps xmssBranch (codeAt_drop image 0x1c48 786 rfl (by decide)) trivial (init_entry s pc)

theorem xmssBranch_pc {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node)
    (small : height ≤ htH layer + 1) :
    (xmssBranch.res.toState s).pc = if height ≤ htH layer then 0x1c50 else 0x1c4c := by
  have hh := htH_small layer
  change (if !BitVec.ult (s.getReg .x18) (s.getReg .x22) then (0x1c50 : Word) else 0x1c4c) = _
  rw [head.heightLimit, head.heightReg, wordUlt (by omega) (by omega)]
  by_cases h : height ≤ htH layer
  · have hc : ¬ htH layer < height := by omega
    simp [hc, h]
  · have hc : htH layer < height := by omega
    simp [hc, h]

private theorem xmss_header (layer height p : Nat)
    (hl : layer < 4) (hh : height < 16) (hp : p < 1024) :
    (32 : Word) ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 height <<< 12) |||
        (BitVec.ofNat 64 p <<< 16) = w0XmssNode layer height p := by
  change ((BitVec.ofNat 64 32 ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0XmssNode
  rw [Nat.mod_eq_of_lt (by omega : layer < 16), Nat.mod_eq_of_lt hh,
    Nat.mod_eq_of_lt (by omega : p < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

def xmssPut (even : Bool) : Result := if even then xmssEven.res else xmssOdd.res

def xmssQuery (layer : Fin 4) (height index : Nat) (tree : Word)
    (node sibling : Node) : Query :=
  reqXmssNode layer.val height (index / 2) tree
    (if index % 2 = 0 then node else sibling) (if index % 2 = 0 then sibling else node)

private theorem htN_small (layer : Fin 4) : htN layer ≤ 1024 := by fin_cases layer <;> decide

private theorem xmssCount_le (cnt k : Nat) : xmssLevelCount cnt k ≤ cnt := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [xmssLevelCount_succ_right]; omega

theorem xmss_count_advance (layer : Fin 4) (height : Nat) (pos : 0 < height) :
    (BitVec.ofNat 64 (xmssLevelCount (htN layer) (height - 1)) + BitVec.ofNat 64 1) >>> (1 : Nat) =
      BitVec.ofNat 64 (xmssLevelCount (htN layer) (height + 1 - 1)) := by
  have h := (xmssCount_le (htN layer) (height - 1)).trans (htN_small layer)
  rw [ofNat64_add, shr_one _ (lt_trans (by omega : xmssLevelCount (htN layer) (height - 1) + 1 < 2048) (by decide)),
    show height + 1 - 1 = height - 1 + 1 by omega, xmssLevelCount_succ_right]

theorem xmss_auth_pc {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node) (hi : index < 1024) :
    (CarryAuth.state (xmssBranch.res.toState s)).pc =
      if (index ^^^ 1) < xmssLevelCount (htN layer) (height - 1) then 0x1c6c else 0x1c60 := by
  have count := (xmssCount_le (htN layer) (height - 1)).trans (htN_small layer)
  change (if BitVec.ult (s.getReg .x26 ^^^ (1 : Word)) (s.getReg .x19) then (0x1c6c : Word) else 0x1c60) = _
  rw [head.indexReg, head.countReg]
  change (if decide ((BitVec.ofNat 64 index ^^^ (1 : Word)).toNat <
      (BitVec.ofNat 64 (xmssLevelCount (htN layer) (height - 1))).toNat) then (0x1c6c : Word) else 0x1c60) = _
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hi (by decide)),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt count (by decide))]
  change (if decide ((index ^^^ 1) < _) then (0x1c6c : Word) else 0x1c60) = _
  split <;> simp_all

theorem xmss_read_pc (s : MachineState) (index : Nat)
    (reg : s.getReg .x26 = BitVec.ofNat 64 index) (bound : index < 1024) :
    (xmssRead.res.toState (CarryAuth.state (xmssBranch.res.toState s))).pc =
      if index % 2 = 0 then 0x1c9c else 0x1cb0 := by
  change (if (s.getReg .x26 &&& 1#64) != 0#64 then (0x1cb0 : Word) else 0x1c9c) = _
  rw [reg, mask_one _ (by omega)]
  have rem : index % 2 = 0 ∨ index % 2 = 1 := by omega
  rcases rem with rem | rem <;> simp [rem]

theorem xmss_request_packet {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node)
    (hh : height ≤ htH layer) (hi : index < 1024) :
    let b := CarryAuth.state (xmssBranch.res.toState s)
    let r := xmssRead.res.toState b
    let call := (xmssPut (decide (index % 2 = 0))).toState r
    hashInput call = xmssQuery layer height index tree node (CarryAuth.read s height ptr) := by
  intro b r call
  let addr := BitVec.ofNat 64 ptr
  let sib := CarryAuth.read s height ptr
  have hdr : r.getMem 0x2000 = w0XmssNode layer.val height (index / 2) := by
    change (32 : Word) ||| (s.getReg .x8 <<< 8) ||| (s.getReg .x22 <<< 12) |||
      ((s.getReg .x26 >>> (1 : Nat)) <<< 16) = _
    have ht := htH_small layer
    rw [head.layerReg, head.heightReg, head.indexReg, shr_one _ (by omega),
      xmss_header _ _ _ layer.isLt (by omega) (by omega)]
  have readLo : r.getReg .x28 = sib.1 := CarryAuth.low (xmssBranch.res.toState s) height ptr (hh.trans_lt (by fin_cases layer <;> decide)) head.heightReg head.ptrReg
  have readHi : r.getReg .x29 = sib.2 := CarryAuth.high (xmssBranch.res.toState s) height ptr head.ptrReg
  have valLo : r.getReg .x23 = node.1 := head.low
  have valHi : r.getReg .x24 = node.2 := head.high
  by_cases parity : index % 2 = 0
  · have ca : call = xmssEven.res.toState r := by simp only [call, xmssPut, parity, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    rw [ca, hashInput_block1 _ rfl rfl]
    change qBlock1 (r.getMem 0x2000) (r.getMem 0x2008) (r.getReg .x23) (r.getReg .x24)
      (r.getReg .x28) (r.getReg .x29) 0#64 0#64 = _
    rw [hdr, show r.getMem 0x2008 = tree from head.treeReg, valLo, valHi, readLo, readHi]
    simp only [xmssQuery, if_pos parity, reqXmssNode]
    rfl
  · have ca : call = xmssOdd.res.toState r := by simp only [call, xmssPut, parity, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    rw [ca, hashInput_block1 _ rfl rfl]
    change qBlock1 (r.getMem 0x2000) (r.getMem 0x2008) (r.getReg .x28) (r.getReg .x29)
      (r.getReg .x23) (r.getReg .x24) 0#64 0#64 = _
    rw [hdr, show r.getMem 0x2008 = tree from head.treeReg, valLo, valHi, readLo, readHi]
    simp only [xmssQuery, if_neg parity, reqXmssNode]
    rfl


end ShrincsGolfCandidate.V3.VerifyHt
