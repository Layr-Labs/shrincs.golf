import ShrincsGolfCandidate.V3.VerifyClimb
import ShrincsGolfCandidate.V3.VerifyUnrank

namespace ShrincsGolfCandidate.V3.VerifyBgs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests BgsCode Spec VerifyClimb VerifyUnrank

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block bgsLeafRequest := pathRun {} image 0 26 0x15a8 hashBases
shrincs_block bgsLeafAnswer := pathRun {} image 0x1630 16 0x15fc (pin SymState.init .x3 0x2200)

structure BgsLeafHead (s : MachineState) (ri ow leaf : Nat) (tree : Word)
    (guard child : Node129) : Prop where
  pc : s.pc = 0x15a8
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x8 = tree
  riReg : s.getReg .x20 = BitVec.ofNat 64 ri
  owReg : s.getReg .x21 = BitVec.ofNat 64 ow
  leafReg : s.getReg .x22 = BitVec.ofNat 64 leaf
  guardLo : s.getReg .x24 = guard.1
  guardHi : s.getReg .x25 = guard.2.1.zeroExtend 64
  childLo : s.getReg .x18 = child.1
  childHi : s.getReg .x19 = child.2.1.zeroExtend 64
  guardTop : s.getMem 0x24d8 = topBit64 guard.2.2
  childTop : s.getMem 0x24d0 = topBit64 child.2.2
  maxDepth : s.getMem 0x24b8 = BitVec.ofNat 64 (bgsDepth ri - 1)

private theorem bgsLeaf_header (ri ow leaf : Nat) (hr : ri < 8) (ho : ow < 64) (hl : leaf < 64) :
    (8 : Word) ||| (BitVec.ofNat 64 ri <<< 8) ||| (BitVec.ofNat 64 ow <<< 12) |||
      (BitVec.ofNat 64 leaf <<< 18) = w0BgsLeaf ri ow leaf := by
  change ((BitVec.ofNat 64 8 ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0BgsLeaf
  rw [Nat.mod_eq_of_lt (by omega : ri < 16), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hl]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private theorem writeHash_loNode129 (call : MachineState) (d : BitVec 256) (hc : call.getReg .x12 = 0x2200) :
    ((writeHash call d).getMem 0x2200, ((writeHash call d).getMem 0x2208 <<< (1 : Nat)) >>> (1 : Nat)) =
      node129To128 (loNode129 d) := by
  have w := writeHash_words call d 0x2200 hc
  have h0 : (writeHash call d).getMem 0x2200 = d.extractLsb' 0 64 := by rw [w]; rfl
  have h1 : (writeHash call d).getMem 0x2208 = d.extractLsb' 64 64 := by rw [w]; rfl
  rw [h0, h1, digest_lo63_shift]
  rfl

theorem bgs_leaf (answer : Tape) (i : Nat) {s : MachineState}
    {ri ow leaf : Nat} {tree : Word} {guard child : Node129}
    (head : BgsLeafHead s ri ow leaf tree guard child) (hr : ri < 8) (ho : ow < 64) (hl : leaf < 64) :
    ∃ t, Trace image answer i s 34 172 1 1 t ∧ t.pc = 0x1630 ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧ t.getReg .x8 = tree ∧
      t.getReg .x20 = BitVec.ofNat 64 ri ∧ t.getReg .x21 = BitVec.ofNat 64 ow ∧
      t.getReg .x22 = BitVec.ofNat 64 leaf ∧ t.getReg .x24 = BitVec.ofNat 64 (bgsDepth ri - 1) ∧
      (t.getReg .x18, t.getReg .x19) = node129To128 (loNode129 (answer i (reqBgsLeaf ri ow leaf tree guard child))) ∧
      t.getMem 0x24d0 = topBit64 (loNode129 (answer i (reqBgsLeaf ri ow leaf tree guard child))).2.2 ∧
      BgsChain.Frame s t := by
  let q := reqBgsLeaf ri ow leaf tree guard child
  let call := bgsLeafRequest.res.toState s
  let after := writeHash call (answer i q)
  let t := bgsLeafAnswer.res.toState after
  have req : Steps image s 20 20 call :=
    path_steps bgsLeafRequest trivial (hashBases_entry s _ head.pc head.src head.dst)
  have packet : hashInput call = q := by
    rw [hashInput_block1 call rfl rfl]
    change qBlock1 ((s.getReg .x20 <<< 8) ||| (8 : Word) ||| (s.getReg .x21 <<< 12) |||
      (s.getReg .x22 <<< 18)) (s.getReg .x8) (s.getReg .x24) (s.getReg .x25)
      (s.getReg .x18) (s.getReg .x19) (s.getMem 0x24d8) (s.getMem 0x24d0) = _
    rw [BitVec.or_comm (s.getReg .x20 <<< 8) (8 : Word)]
    rw [head.riReg, head.owReg, head.leafReg, bgsLeaf_header _ _ _ hr ho hl,
      head.treeReg, head.guardLo, head.guardHi, head.childLo, head.childHi, head.guardTop, head.childTop]
    rfl
  have hashCall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall bgsLeafRequest trivial rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 6; decide)
  have suffix : Steps image after 13 22 t := path_steps bgsLeafAnswer trivial (pin_entry (init_entry after rfl) rfl)
  refine ⟨t, Trace.ordinary req (hashCall.trans (.ofSteps suffix)),
    rfl, rfl, rfl, head.treeReg, head.riReg, head.owReg, head.leafReg, ?_, ?_, ?_, ?_⟩
  · change after.getMem 0x24b8 = _
    rw [writeHash_frame_outside call _ 0x24b8 0x2200 rfl (by decide) (by decide)]
    exact head.maxDepth
  · change ((writeHash call (answer i q)).getMem 0x2200,
      ((writeHash call (answer i q)).getMem 0x2208 <<< (1 : Nat)) >>> (1 : Nat)) = _
    exact writeHash_loNode129 call (answer i q) rfl
  · have word (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
    change rv64_remu (rv64_remu (after.getMem 0x2210) 3#64 + rv64_remu (after.getMem 0x2218) 3#64) 3#64 = _
    rw [word 0x2210, word 0x2218]
    exact digest_trit_remu _
  · refine ⟨rfl, rfl, rfl, ?_⟩
    intro a ha hb h₀ _
    change (if a = 0x24d0 then _ else after.getMem a) = s.getMem a
    rw [if_neg h₀]
    rw [writeHash_frame_outside call _ a 0x2200 rfl (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat
      omega)]
    exact result_frame_outside_constants bgsLeafRequest.res s 0x2000 0x2040 a ha (by decide)

shrincs_block bgsMergeHead := symRunAux {} (Images.verifyCode.drop 519) 0x181c 18 hashBases
shrincs_block bgsMergeEven := pathRun {} image 0 13 0x1864 hashBases
shrincs_block bgsMergeOdd := pathRun {} image 0 12 0x1880 hashBases
shrincs_block bgsMergeAnswer := pathRun {} image 0x18dc 15 0x18ac (pin SymState.init .x3 0x2200)
shrincs_block bgsDepthBranch := symRunAux {} (Images.verifyCode.drop 567) 0x18dc 1 SymState.init
shrincs_block bgsDepthNext := pathRun {} image 0x1630 3 0x18e0 SymState.init

structure BgsMergeHead (s : MachineState) (ri ow depth index : Nat) (tree : Word)
    (ours sibling : Node129) : Prop where
  pc : s.pc = 0x181c
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x8 = tree
  riReg : s.getReg .x20 = BitVec.ofNat 64 ri
  owReg : s.getReg .x21 = BitVec.ofNat 64 ow
  depthReg : s.getReg .x24 = BitVec.ofNat 64 depth
  siblingIndex : s.getReg .x26 = (BitVec.ofNat 64 index ^^^ 1)
  oursMem : nodeAt s 0x2240 = node129To128 ours
  siblingLo : s.getReg .x18 = sibling.1
  siblingHi : s.getReg .x19 = sibling.2.1.zeroExtend 64
  oursTop : s.getMem 0x2250 = topBit64 ours.2.2
  siblingTop : s.getMem 0x24d8 = topBit64 sibling.2.2

private theorem bgsMerge_header (ri ow depth p : Nat)
    (hr : ri < 8) (ho : ow < 64) (hd : depth < 6) (hp : p < 32) :
    (16 : Word) ||| (BitVec.ofNat 64 ri <<< 8) ||| (BitVec.ofNat 64 ow <<< 12) |||
      (BitVec.ofNat 64 depth <<< 18) ||| (BitVec.ofNat 64 p <<< 21) = w0BgsMerge ri ow depth p := by
  change (((BitVec.ofNat 64 16 ||| _) ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0BgsMerge
  rw [Nat.mod_eq_of_lt (by omega : ri < 16), Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt (by omega : depth < 8), Nat.mod_eq_of_lt (by omega : p < 64)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private def bgsMergePut (even : Bool) : Result := if even then bgsMergeEven.res else bgsMergeOdd.res

def bgsMergeQuery (ri ow depth index : Nat) (tree : Word) (ours sibling : Node129) : Query :=
  reqBgsMerge ri ow depth (index / 2) tree
    (if index % 2 = 0 then ours else sibling) (if index % 2 = 0 then sibling else ours)

private theorem bgs_merge_pc {s : MachineState} {ri ow depth index : Nat} {tree : Word}
    {ours sibling : Node129} (head : BgsMergeHead s ri ow depth index tree ours sibling) (hi : index < 64) :
    (bgsMergeHead.res.toState s).pc = if index % 2 = 0 then 0x1864 else 0x1880 := by
  change (if ((s.getReg .x26 ^^^ 1#64) &&& 1#64) != 0#64 then (0x1880 : Word) else 0x1864) = _
  rw [head.siblingIndex]
  change (if ((BitVec.ofNat 64 index ^^^ 1#64 ^^^ 1#64) &&& 1#64) != 0#64 then
    (0x1880 : Word) else 0x1864) = _
  rw [BitVec.xor_assoc]
  simp only [BitVec.xor_self, BitVec.xor_zero]
  rw [mask_one _ (by omega)]
  have rem : index % 2 = 0 ∨ index % 2 = 1 := by omega
  rcases rem with rem | rem <;> simp [rem]

private theorem bgs_merge_packet {s : MachineState} {ri ow depth index : Nat} {tree : Word}
    {ours sibling : Node129} (head : BgsMergeHead s ri ow depth index tree ours sibling)
    (hr : ri < 8) (ho : ow < 64) (hd : depth < 6) (hi : index < 64) :
    let b := bgsMergeHead.res.toState s
    let call := (bgsMergePut (decide (index % 2 = 0))).toState b
    hashInput call = bgsMergeQuery ri ow depth index tree ours sibling := by
  intro b call
  have hdr : b.getMem 0x2000 = w0BgsMerge ri ow depth (index / 2) := by
    change (s.getReg .x20 <<< 8) ||| (16 : Word) ||| (s.getReg .x21 <<< 12) |||
      (s.getReg .x24 <<< 18) ||| (((s.getReg .x26 ^^^ 1#64) >>> (1 : Nat)) <<< 21) = _
    rw [BitVec.or_comm (s.getReg .x20 <<< 8) (16 : Word)]
    rw [head.riReg, head.owReg, head.depthReg, head.siblingIndex]
    change (16 : Word) ||| (BitVec.ofNat 64 ri <<< 8) ||| (BitVec.ofNat 64 ow <<< 12) |||
      (BitVec.ofNat 64 depth <<< 18) ||| (((BitVec.ofNat 64 index ^^^ 1#64 ^^^ 1#64)
        >>> (1 : Nat)) <<< 21) = _
    rw [BitVec.xor_assoc]
    simp only [BitVec.xor_self, BitVec.xor_zero]
    rw [shr_one _ (by omega), bgsMerge_header _ _ _ _ hr ho hd (by omega)]
  have oursLo : b.getReg .x28 = ours.1 := congrArg Prod.fst head.oursMem
  have oursHi : b.getReg .x29 = ours.2.1.zeroExtend 64 := congrArg Prod.snd head.oursMem
  by_cases even : index % 2 = 0
  · have eq : call = bgsMergeEven.res.toState b := by simp only [call, bgsMergePut, even, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    rw [eq, hashInput_block1 _ rfl rfl]
    change qBlock1 (b.getMem 0x2000) (b.getMem 0x2008) (b.getReg .x28) (b.getReg .x29)
      (b.getReg .x18) (b.getReg .x19) (b.getReg .x10) (b.getReg .x11) = _
    rw [hdr, show b.getMem 0x2008 = tree from head.treeReg, oursLo, oursHi,
      show b.getReg .x18 = sibling.1 from head.siblingLo, show b.getReg .x19 = sibling.2.1.zeroExtend 64 from head.siblingHi,
      show b.getReg .x10 = _ from head.oursTop, show b.getReg .x11 = _ from head.siblingTop]
    simp only [bgsMergeQuery, if_pos even, reqBgsMerge]
  · have eq : call = bgsMergeOdd.res.toState b := by simp only [call, bgsMergePut, even, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    rw [eq, hashInput_block1 _ rfl rfl]
    change qBlock1 (b.getMem 0x2000) (b.getMem 0x2008) (b.getReg .x18) (b.getReg .x19)
      (b.getReg .x28) (b.getReg .x29) (b.getReg .x11) (b.getReg .x10) = _
    rw [hdr, show b.getMem 0x2008 = tree from head.treeReg, oursLo, oursHi,
      show b.getReg .x18 = sibling.1 from head.siblingLo, show b.getReg .x19 = sibling.2.1.zeroExtend 64 from head.siblingHi,
      show b.getReg .x10 = _ from head.oursTop, show b.getReg .x11 = _ from head.siblingTop]
    simp only [bgsMergeQuery, if_neg even, reqBgsMerge]

private def mergeLive (r : Reg) : Prop := r = .x3 ∨ r = .x8 ∨ r = .x9 ∨ r = .x20 ∨ r = .x21 ∨
  r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x31

private structure MergeCall (s t : MachineState) (q : Query) : Prop where
  pc : t.pc = 0x18a8
  ecall : fetch image t = some (.base .ECALL)
  service : t.getReg .x5 = 0
  src : t.getReg .x10 = 0x2000
  length : t.getReg .x11 = 64
  dst : t.getReg .x12 = 0x2200
  packet : hashInput t = q
  regs : ∀ r, mergeLive r → t.getReg r = s.getReg r
  mem : ∀ a : Word, a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat → t.getMem a = s.getMem a

private theorem prepare_merge {s : MachineState} {ri ow depth index : Nat} {tree : Word} {ours sibling : Node129}
    (head : BgsMergeHead s ri ow depth index tree ours sibling)
    (hr : ri < 8) (ho : ow < 64) (hd : depth < 6) (hi : index < 64) :
    ∃ k t, k ≤ 30 ∧ Steps image s k k t ∧ MergeCall s t (bgsMergeQuery ri ow depth index tree ours sibling) := by
  let b := bgsMergeHead.res.toState s
  let call := (bgsMergePut (decide (index % 2 = 0))).toState b
  have headPath : Steps image s 18 18 b := block_steps bgsMergeHead
    (codeAt_drop image 0x181c 519 rfl (by decide)) trivial (hashBases_entry s _ head.pc head.src head.dst)
  have parityPc := bgs_merge_pc head hi
  have reqPath : ∃ k, k ≤ 11 ∧ Steps image b k k call := by
    by_cases h : index % 2 = 0
    · have eq : call = bgsMergeEven.res.toState b := by simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      rw [eq]
      exact ⟨11, by decide, path_steps bgsMergeEven trivial (hashBases_entry b _ (parityPc.trans (if_pos h)) rfl rfl)⟩
    · have eq : call = bgsMergeOdd.res.toState b := by simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      rw [eq]
      exact ⟨10, by decide, path_steps bgsMergeOdd trivial (hashBases_entry b _ (parityPc.trans (if_neg h)) rfl rfl)⟩
  have callPc : call.pc = 0x18a8 := by
    by_cases h : index % 2 = 0 <;> simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have ec : fetch image call = some (.base .ECALL) :=
    (show fetch image call = fetch image (initialMachine.setPC call.pc) from rfl).trans
      (callPc.symm ▸ (rfl : fetch image (initialMachine.setPC 0x18a8) = some (.base .ECALL)))
  have service : call.getReg .x5 = 0 := by
    by_cases h : index % 2 = 0 <;> simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have srcArg : call.getReg .x10 = 0x2000 := by
    by_cases h : index % 2 = 0 <;> simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have lenArg : call.getReg .x11 = 64 := by
    by_cases h : index % 2 = 0 <;> simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have dstArg : call.getReg .x12 = 0x2200 := by
    by_cases h : index % 2 = 0 <;> simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have packet : hashInput call = bgsMergeQuery ri ow depth index tree ours sibling := bgs_merge_packet head hr ho hd hi
  obtain ⟨k, hk, path⟩ := reqPath
  refine ⟨_, call, by omega, headPath.trans path, ⟨callPc, ec, service, srcArg, lenArg, dstArg, packet, ?_, ?_⟩⟩
  · intro r hr
    unfold mergeLive at hr
    by_cases even : index % 2 = 0 <;>
      simp only [call, bgsMergePut, even, decide_true, decide_false, if_true, Bool.false_eq_true, if_false] <;>
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst r <;>
      first | rfl | exact head.src.symm | exact head.dst.symm
  · intro a ha
    have hb : call.getMem a = b.getMem a := by
      by_cases even : index % 2 = 0
      · simpa only [call, bgsMergePut, even, decide_true, if_true] using
          result_frame_outside_constants bgsMergeEven.res b 0x2000 0x2040 a ha (by decide)
      · simpa only [call, bgsMergePut, even, decide_false, Bool.false_eq_true, if_false] using
          result_frame_outside_constants bgsMergeOdd.res b 0x2000 0x2040 a ha (by decide)
    exact hb.trans (result_frame_outside_constants bgsMergeHead.res s 0x2000 0x2040 a ha (by decide))

theorem bgs_merge (answer : Tape) (i : Nat) {s : MachineState}
    {ri ow depth index : Nat} {tree : Word} {ours sibling : Node129}
    (head : BgsMergeHead s ri ow depth index tree ours sibling)
    (hr : ri < 8) (ho : ow < 64) (hd : depth < 6) (hi : index < 64) :
    ∃ k c t, k ≤ 46 ∧ c ≤ 184 ∧ Trace image answer i s k c 1 1 t ∧
      t.pc = (if depth = 0 then 0x18e8 else 0x1630) ∧ t.getReg .x24 = BitVec.ofNat 64 (depth - 1) ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧ t.getReg .x8 = tree ∧
      t.getReg .x20 = BitVec.ofNat 64 ri ∧ t.getReg .x21 = BitVec.ofNat 64 ow ∧
      (t.getReg .x18, t.getReg .x19) = node129To128 (loNode129 (answer i (bgsMergeQuery ri ow depth index tree ours sibling))) ∧
      t.getMem 0x24d0 = topBit64 (loNode129 (answer i (bgsMergeQuery ri ow depth index tree ours sibling))).2.2 ∧
      BgsChain.Frame s t := by
  obtain ⟨cost, call, hc, build, ready⟩ := prepare_merge head hr ho hd hi
  let q := bgsMergeQuery ri ow depth index tree ours sibling
  let after := writeHash call (answer i q)
  let m := bgsMergeAnswer.res.toState after
  let n := bgsDepthBranch.res.toState m
  have hashPath : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash ready.ecall ready.service (hashArguments_fixed call ready.src ready.length ready.dst)
      ready.packet (by change 0 < 6; decide)
  have dstAfter : after.getReg .x3 = 0x2200 := (writeHash_reg call _ _).trans ((ready.regs _ (by unfold mergeLive; decide)).trans head.dst)
  have post : Steps image after 12 21 m := path_steps bgsMergeAnswer trivial (pin_entry (init_entry after (by
    change call.pc + 4 = _
    rw [ready.pc]
    rfl)) dstAfter)
  have cond : Steps image m 1 1 n := block_steps bgsDepthBranch
    (codeAt_drop image 0x18dc 567 rfl (by decide)) trivial (init_entry m rfl)
  have reg (rg : Reg) (h : mergeLive rg) : n.getReg rg = s.getReg rg := by
    have keep : n.getReg rg = after.getReg rg := by
      unfold mergeLive at h
      rcases h with z | z | z | z | z | z | z | z | z <;> subst rg <;> first | rfl | exact dstAfter.symm
    exact keep.trans ((writeHash_reg call (answer i q) rg).trans (ready.regs rg h))
  have depthM : m.getReg .x24 = BitVec.ofNat 64 depth := (reg .x24 (by unfold mergeLive; decide)).trans head.depthReg
  have nPc : n.pc = if depth = 0 then 0x18e8 else 0x18e0 := by
    change (if m.getReg .x24 == 0 then (0x18e8 : Word) else 0x18e0) = _
    rw [depthM]
    by_cases zero : depth = 0
    · subst depth; rfl
    · have ne : BitVec.ofNat 64 depth ≠ 0#64 := ofNat64_ne (by omega) (by decide) zero
      simp [zero, ne]
  have main := Trace.ordinary build (hashPath.trans (.ofSteps (post.trans cond)))
  have word (a : Word) := writeHash_words call (answer i q) 0x2200 ready.dst a
  have node : (n.getReg .x18, n.getReg .x19) = node129To128 (loNode129 (answer i q)) := by
    change ((writeHash call (answer i q)).getMem 0x2200,
      ((writeHash call (answer i q)).getMem 0x2208 <<< (1 : Nat)) >>> (1 : Nat)) = _
    exact writeHash_loNode129 call (answer i q) ready.dst
  have top : n.getMem 0x24d0 = topBit64 (loNode129 (answer i q)).2.2 := by
    change rv64_remu (rv64_remu (after.getMem 0x2210) 3#64 + rv64_remu (after.getMem 0x2218) 3#64) 3#64 = _
    rw [word 0x2210, word 0x2218]
    exact digest_trit_remu _
  have frame : BgsChain.Frame s n := by
    refine ⟨reg .x9 (by unfold mergeLive; decide), reg .x22 (by unfold mergeLive; decide), reg .x23 (by unfold mergeLive; decide), ?_⟩
    intro a ha hb h₀ _
    change (if a = 0x24d0 then _ else after.getMem a) = s.getMem a
    rw [if_neg h₀]
    rw [writeHash_frame_outside call _ a 0x2200 ready.dst (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat
      omega)]
    exact ready.mem a ha
  by_cases zero : depth = 0
  · refine ⟨_, _, n, by omega, by omega, main, ?_, ?_, (reg .x31 (by unfold mergeLive; decide)).trans head.src,
      (reg .x3 (by unfold mergeLive; decide)).trans head.dst, (reg .x8 (by unfold mergeLive; decide)).trans head.treeReg,
      (reg .x20 (by unfold mergeLive; decide)).trans head.riReg, (reg .x21 (by unfold mergeLive; decide)).trans head.owReg, node, top, frame⟩
    · exact (nPc.trans (if_pos zero)).trans (if_pos zero).symm
    · change m.getReg .x24 = _
      rw [depthM, zero]
  · let t := bgsDepthNext.res.toState n
    have tail : Steps image n 2 2 t := path_steps bgsDepthNext trivial
      (init_entry n (nPc.trans (if_neg zero)))
    refine ⟨_, _, t, by omega, by omega, main.trans (.ofSteps tail), (if_neg zero).symm, ?_,
      (reg .x31 (by unfold mergeLive; decide)).trans head.src, (reg .x3 (by unfold mergeLive; decide)).trans head.dst,
      (reg .x8 (by unfold mergeLive; decide)).trans head.treeReg, (reg .x20 (by unfold mergeLive; decide)).trans head.riReg,
      (reg .x21 (by unfold mergeLive; decide)).trans head.owReg, node, top,
      ⟨frame.uIdx, frame.leaf, frame.sigPtr, frame.mem⟩⟩
    change n.getReg .x24 + (0xffffffffffffffff#64 : Word) = _
    have he : depth - 1 + 1 = depth := by omega
    calc
      _ = (BitVec.ofNat 64 (depth - 1) + 1#64) + 0xffffffffffffffff#64 := by
        have inc : BitVec.ofNat 64 (depth - 1) + 1#64 = BitVec.ofNat 64 depth := by
          rw [ofNat64_add, he]
        rw [show n.getReg .x24 = _ from depthM, inc]
      _ = _ := by rw [BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64) = 0#64 from rfl, BitVec.add_zero]

private def maxDepth (ri : Nat) : Nat := bgsDepth ri - 1
private def edgeLimit (ri d : Nat) : Nat := bgsCAt ri d
private def guardLimit (ri : Nat) : Nat := bgsCAt ri (bgsDepth ri)

private theorem depth_bounds (ri : Nat) : 5 ≤ bgsDepth ri ∧ bgsDepth ri ≤ 6 := by
  by_cases h : ri = 7 <;> simp [bgsDepth, h]

private theorem edgeLimit_lt (ri d : Nat) (hd : d < bgsDepth ri) : edgeLimit ri d < 16 := by
  have h := lt_of_lt_of_le hd (depth_bounds ri).2
  by_cases hr : ri = 7 <;> interval_cases d <;> simp [edgeLimit, bgsCAt, hr, bgsC5, bgsC6]

private theorem guardLimit_lt (ri : Nat) : guardLimit ri < 16 := by
  by_cases h : ri = 7 <;> simp [guardLimit, bgsCAt, bgsDepth, h, bgsC5, bgsC6]

private theorem word_lt_small (n : Nat) (h : n < 0x10000) : n < 2 ^ 64 := lt_trans h (by decide)

private theorem subOfNat (x y : Nat) (h : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  have eq : BitVec.ofNat 64 x = BitVec.ofNat 64 (x - y) + BitVec.ofNat 64 y := by
    rw [ofNat64_add, Nat.sub_add_cancel h]
  conv_lhs => rw [eq]
  simp

private theorem xor_index (idx : Nat) (hi : idx < 64) :
    BitVec.ofNat 64 idx ^^^ 1#64 = BitVec.ofNat 64 (idx ^^^ 1) ∧ idx ^^^ 1 < 64 := by
  have bound : idx ^^^ 1 < 64 := Nat.xor_lt_two_pow (n := 6) hi (by decide)
  refine ⟨BitVec.eq_of_toNat_eq ?_, bound⟩
  have l : (BitVec.ofNat 64 idx).toNat = idx := Nat.mod_eq_of_lt (word_lt_small _ (by omega))
  have r : (BitVec.ofNat 64 (idx ^^^ 1)).toNat = idx ^^^ 1 := Nat.mod_eq_of_lt (word_lt_small _ (by omega))
  rw [BitVec.toNat_xor, l, r]
  rfl

/-- Signature node at `a` with bit-63 carrier masked off on `w1`. -/
def sigNode128At (s : MachineState) (a : Word) : Node :=
  (s.getMem a, (s.getMem (a + 8) <<< (1 : Nat)) >>> (1 : Nat))

private def EdgeMem (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ 0x2260 ≤ a.toNat → a ≠ 0x24d0 → a ≠ 0x24d8 → t.getMem a = s.getMem a

private theorem EdgeMem.trans {s t u : MachineState} (first : EdgeMem s t) (last : EdgeMem t u) : EdgeMem s u :=
  fun a h h₀ h₁ => (last a h h₀ h₁).trans (first a h h₀ h₁)

private theorem frameEdge {s t : MachineState} (f : BgsChain.Frame s t) : EdgeMem s t :=
  fun a h h₀ h₁ => f.mem a (by omega) (by omega) h₀ h₁

def RoundMem (s t : MachineState) : Prop :=
  ∀ a : Word, (a.toNat < 0x2000 ∨ (0x2260 ≤ a.toNat ∧ a.toNat < 0x22e0) ∨ 0x2318 ≤ a.toNat) →
    a ≠ 0x24b8 → a ≠ 0x24c0 → a ≠ 0x24d0 → a ≠ 0x24d8 → t.getMem a = s.getMem a

private theorem RoundMem.trans {s t u : MachineState} (first : RoundMem s t) (last : RoundMem t u) : RoundMem s u :=
  fun a h h₀ h₁ h₂ h₃ => (last a h h₀ h₁ h₂ h₃).trans (first a h h₀ h₁ h₂ h₃)

private theorem frameRound {s t : MachineState} (f : EdgeMem s t) : RoundMem s t :=
  fun a h _ _ h₀ h₁ => f a (by omega) h₀ h₁

private theorem inputNe {a : Word} (h : a.toNat < 0x2000) (b : Word) (hb : 0x2000 ≤ b.toNat) : a ≠ b := by
  intro he
  rw [he] at h
  omega

private theorem EdgeMem.input {s t : MachineState} (f : EdgeMem s t) (a : Word) (h : a.toNat < 0x2000) :
    t.getMem a = s.getMem a := f a (Or.inl h) (inputNe h _ (by decide)) (inputNe h _ (by decide))

theorem RoundMem.input {s t : MachineState} (f : RoundMem s t) (a : Word) (h : a.toNat < 0x2000) :
    t.getMem a = s.getMem a := f a (Or.inl h) (inputNe h _ (by decide))
      (inputNe h _ (by decide)) (inputNe h _ (by decide)) (inputNe h _ (by decide))

structure EdgeHead (s : MachineState) (ri ow leaf d : Nat) (tree : Word) (ptr : Nat) (cur : Node129) : Prop where
  pc : s.pc = 0x1630
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x8 = tree
  riReg : s.getReg .x20 = BitVec.ofNat 64 ri
  owReg : s.getReg .x21 = BitVec.ofNat 64 ow
  leafReg : s.getReg .x22 = BitVec.ofNat 64 leaf
  sigReg : s.getReg .x23 = BitVec.ofNat 64 ptr
  depthReg : s.getReg .x24 = BitVec.ofNat 64 d
  maxReg : s.getMem 0x24b8 = BitVec.ofNat 64 (maxDepth ri)
  lo : s.getReg .x18 = cur.1
  hi : s.getReg .x19 = cur.2.1.zeroExtend 64
  top : s.getMem 0x24d0 = topBit64 cur.2.2

shrincs_block depthBranch := symRunAux {} (Images.verifyCode.drop 396) 0x1630 2 SymState.init
shrincs_block depth5_0 := pathRun {} image 0x1680 20 0x1638 (pin (pin SymState.init .x3 0x2200) .x24 0)
shrincs_block depth5_1 := pathRun {} image 0x1680 20 0x1638 (pin (pin SymState.init .x3 0x2200) .x24 1)
shrincs_block depth5_2 := pathRun {} image 0x1680 20 0x1638 (pin (pin SymState.init .x3 0x2200) .x24 2)
shrincs_block depth5_3 := pathRun {} image 0x1680 20 0x1638 (pin (pin SymState.init .x3 0x2200) .x24 3)
shrincs_block depth5_4 := pathRun {} image 0x1680 20 0x1638 (pin (pin SymState.init .x3 0x2200) .x24 4)
shrincs_block depth6_0 := pathRun {} image 0x1680 20 0x1650 (pin (pin SymState.init .x3 0x2200) .x24 0)
shrincs_block depth6_1 := pathRun {} image 0x1680 20 0x1650 (pin (pin SymState.init .x3 0x2200) .x24 1)
shrincs_block depth6_2 := pathRun {} image 0x1680 20 0x1650 (pin (pin SymState.init .x3 0x2200) .x24 2)
shrincs_block depth6_3 := pathRun {} image 0x1680 20 0x1650 (pin (pin SymState.init .x3 0x2200) .x24 3)
shrincs_block depth6_4 := pathRun {} image 0x1680 20 0x1650 (pin (pin SymState.init .x3 0x2200) .x24 4)
shrincs_block depth6_5 := pathRun {} image 0x1680 20 0x1650 (pin (pin SymState.init .x3 0x2200) .x24 5)

private def depthBlock (last : Bool) (d : Fin 6) : Result :=
  if last then match d with
    | ⟨0, _⟩ => depth5_0.res
    | ⟨1, _⟩ => depth5_1.res
    | ⟨2, _⟩ => depth5_2.res
    | ⟨3, _⟩ => depth5_3.res
    | ⟨4, _⟩ => depth5_4.res
    | ⟨5, _⟩ => depth5_4.res
  else match d with
    | ⟨0, _⟩ => depth6_0.res
    | ⟨1, _⟩ => depth6_1.res
    | ⟨2, _⟩ => depth6_2.res
    | ⟨3, _⟩ => depth6_3.res
    | ⟨4, _⟩ => depth6_4.res
    | ⟨5, _⟩ => depth6_5.res

private def depthBlockLimit (last : Bool) (d : Fin 6) : Nat :=
  if last then bgsC5 d else bgsC6 ⟨d.val, d.isLt.trans (by decide : 6 < 7)⟩

private structure DepthShape (s t : MachineState) (last : Bool) (d : Fin 6) : Prop where
  pc : t.pc = 0x1680
  src : t.getReg .x31 = s.getReg .x31
  dst : t.getReg .x3 = s.getReg .x3
  tree : t.getReg .x8 = s.getReg .x8
  ri : t.getReg .x20 = s.getReg .x20
  owner : t.getReg .x21 = s.getReg .x21
  depth : t.getReg .x24 = BitVec.ofNat 64 d.val
  index : t.getReg .x26 =
    BinOp.eval .srl (s.getReg .x22) (s.getMem 0x24b8 - BitVec.ofNat 64 d.val)
  step : t.getReg .x27 = 0
  limit : t.getReg .x25 = BitVec.ofNat 64 (depthBlockLimit last d)
  lo : t.getReg .x18 = s.getReg .x18
  hi : t.getReg .x19 = s.getReg .x19
  top : t.getMem 0x24d0 = s.getMem 0x24d0
  frame : BgsChain.Frame s t

private theorem depth_shape (s : MachineState) (hx3 : s.getReg .x3 = 0x2200) (last : Bool) (d : Fin 6)
    (h : last = true → d.val < 5) : DepthShape s ((depthBlock last d).toState s) last d := by
  rcases d with ⟨d, hd⟩
  cases last <;> interval_cases d
  all_goals
    try (exact False.elim ((by decide : ¬ 5 < 5) (h rfl)))
  all_goals
    refine ⟨rfl, rfl, hx3.symm, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩⟩
    dsimp only [depthBlock]
    simp only [if_false, Bool.false_eq_true]
    first
      | (rw [show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.sub_zero]; rfl)
      | (rw [BitVec.sub_eq_add_neg]
         first
           | (rw [show (-BitVec.ofNat 64 1 : Word) = 18446744073709551615#64 from rfl]; rfl)
           | (rw [show (-BitVec.ofNat 64 2 : Word) = 18446744073709551614#64 from rfl]; rfl)
           | (rw [show (-BitVec.ofNat 64 3 : Word) = 18446744073709551613#64 from rfl]; rfl)
           | (rw [show (-BitVec.ofNat 64 4 : Word) = 18446744073709551612#64 from rfl]; rfl)
           | (rw [show (-BitVec.ofNat 64 5 : Word) = 18446744073709551611#64 from rfl]; rfl))

private theorem dword_shift (x k : Nat) (hx : x < 0x10000) :
    BitVec.ofNat 64 x >>> k = BitVec.ofNat 64 (x / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ hx),
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (word_lt_small _ hx))]

private theorem depth_prep {s : MachineState} {ri ow leaf d : Nat} {tree : Word}
    {ptr : Nat} {cur : Node129} (head : EdgeHead s ri ow leaf d tree ptr cur)
    (hr : ri < 8) (hl : leaf < 64) (hd : d < bgsDepth ri) :
    ∃ k t, k ≤ 22 ∧ Steps image s k k t ∧
      BgsChain.Head .path t ri ow d (leaf / 2 ^ (maxDepth ri - d)) 0 (edgeLimit ri d) tree cur ∧
      BgsChain.Frame s t := by
  let b := depthBranch.res.toState s
  have dsmall : d < 6 := lt_of_lt_of_le hd (depth_bounds ri).2
  let n : Fin 6 := ⟨d, dsmall⟩
  let res := depthBlock (decide (ri = 7)) n
  let t := res.toState b
  have shape : DepthShape b t (decide (ri = 7)) n :=
    depth_shape b head.dst _ n (fun h => by simpa [n, bgsDepth, of_decide_eq_true h] using hd)
  have br : Steps image s 2 2 b := block_steps depthBranch
    (codeAt_drop image 0x1630 396 rfl (by decide)) trivial (init_entry s head.pc)
  have pc : b.pc = if ri = 7 then 0x1638 else 0x1650 := by
    change (if s.getReg .x20 != (7 : Word) then (0x1650 : Word) else 0x1638) = _
    rw [head.riReg]
    by_cases h : ri = 7
    · rw [h]; rfl
    · have ne := ofNat64_ne (word_lt_small ri (by omega)) (by decide : 7 < 2 ^ 64) h
      change (if BitVec.ofNat 64 ri != BitVec.ofNat 64 7 then (0x1650 : Word) else 0x1638) = _
      simp [ne, h]
  have run : Steps image b res.steps res.cycles t ∧ res.steps ≤ 20 ∧ res.cycles = res.steps := by
    by_cases h : ri = 7
    · have hd' : d < 5 := by simpa [bgsDepth, h] using hd
      have en := pin_entry (pin_entry (init_entry b (pc.trans (if_pos h))) (show b.getReg .x3 = 0x2200 from head.dst))
        (show b.getReg .x24 = _ from head.depthReg)
      interval_cases d <;> simp only [t, res, h, decide_true, depthBlock, n, if_true] <;>
        refine ⟨?_, by decide, by decide⟩
      · exact path_steps depth5_0 (by simp only [depth5_0.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
      · exact path_steps depth5_1 (by simp only [depth5_1.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
      · exact path_steps depth5_2 (by simp only [depth5_2.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
      · exact path_steps depth5_3 (by simp only [depth5_3.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
      · exact path_steps depth5_4 (by simp only [depth5_4.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
    · have hd' : d < 6 := n.isLt
      have en := pin_entry (pin_entry (init_entry b (pc.trans (if_neg h))) (show b.getReg .x3 = 0x2200 from head.dst))
        (show b.getReg .x24 = _ from head.depthReg)
      interval_cases d <;> simp only [t, res, h, decide_false, depthBlock, Bool.false_eq_true, if_false, n] <;>
        refine ⟨?_, by decide, by decide⟩
      · exact path_steps depth6_0 (by simp only [depth6_0.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
      · exact path_steps depth6_1 (by simp only [depth6_1.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
      · exact path_steps depth6_2 (by simp only [depth6_2.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
      · exact path_steps depth6_3 (by simp only [depth6_3.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
      · exact path_steps depth6_4 (by simp only [depth6_4.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
      · exact path_steps depth6_5 (by simp only [depth6_5.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]) en
  have hidx : t.getReg .x26 = BitVec.ofNat 64 (leaf / 2 ^ (maxDepth ri - d)) := by
    have eq : t.getReg .x26 = BinOp.eval .srl (s.getReg .x22) (s.getMem 0x24b8 - BitVec.ofNat 64 d) := shape.index
    have le : d ≤ maxDepth ri := by unfold maxDepth; omega
    rw [eq, head.leafReg, head.maxReg, subOfNat _ _ le]
    have hb : maxDepth ri - d < 64 := by have := (depth_bounds ri).2; unfold maxDepth; omega
    simp only [BinOp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans hb (by decide : 64 < 2 ^ 64)), Nat.mod_eq_of_lt hb]
    exact dword_shift _ _ (by omega)
  have path : Steps image b res.steps res.steps t := run.2.2 ▸ run.1
  have lim : depthBlockLimit (decide (ri = 7)) n = edgeLimit ri d := by
    by_cases h : ri = 7
    · simp only [h, decide_true, depthBlockLimit, if_true, edgeLimit, bgsCAt, n, dif_pos dsmall]
    · simp only [h, decide_false, depthBlockLimit, Bool.false_eq_true, if_false, edgeLimit, bgsCAt, n,
        dif_pos (dsmall.trans (by decide : 6 < 7))]
  have frame : BgsChain.Frame s b := ⟨rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  refine ⟨_, t, by have := run.2.1; omega, br.trans path, ?_, frame.trans shape.frame⟩
  exact ⟨shape.pc, shape.src.trans head.src, shape.dst.trans head.dst, shape.tree.trans head.treeReg,
    shape.ri.trans head.riReg, shape.owner.trans head.owReg, fun _ => shape.depth, hidx, shape.step,
    shape.limit.trans (congrArg (BitVec.ofNat 64) lim), shape.lo.trans head.lo, shape.hi.trans head.hi,
    shape.top.trans head.top⟩

shrincs_block savePath := pathRun {} image 0x172c 5 0x171c (pin SymState.init .x3 0x2200)
shrincs_block readSibling := pathRun {} image 0x176c 22 0x172c (pin SymState.init .x3 0x2200)
shrincs_block readExponent := pathRun {} image 0x1780 7 0x176c (pin SymState.init .x3 0x2200)

private theorem degreeAddr (d : Nat) :
    (BitVec.ofNat 64 d <<< (3 : Nat)) + 0x22e0 = BitVec.ofNat 64 (0x22e0 + 8 * d) := by
  change _ + BitVec.ofNat 64 0x22e0 = _
  rw [wordShl, ofNat64_add]
  congr 1
  omega

private theorem tritAddrEq (ri slot : Nat) (hr : ri < 8) (hs : slot ≤ 6) :
    0x2500#64 + ((((BitVec.ofNat 64 ri <<< (3 : Nat)) - BitVec.ofNat 64 ri) + BitVec.ofNat 64 slot) <<< (3 : Nat)) =
      BitVec.ofNat 64 (0x2500 + 8 * (7 * ri + slot)) := by
  rw [wordShl, show ri * 2 ^ 3 = 8 * ri by omega, subOfNat (8 * ri) ri (by omega),
    show 8 * ri - ri = 7 * ri by omega, ofNat64_add, wordShl, ofNat64_add]
  congr 1; omega

private theorem sibling_prep {s : MachineState} {ri ow depth index limit steps ptr : Nat}
    {tree : Word} {ours sib : Node129}
    (pc : s.pc = 0x171c)
    (src : s.getReg .x31 = 0x2000) (dst : s.getReg .x3 = 0x2200) (ht : s.getReg .x8 = tree)
    (rr : s.getReg .x20 = BitVec.ofNat 64 ri) (ro : s.getReg .x21 = BitVec.ofNat 64 ow)
    (rd : s.getReg .x24 = BitVec.ofNat 64 depth) (rx : s.getReg .x26 = BitVec.ofNat 64 index)
    (rl : s.getReg .x25 = BitVec.ofNat 64 limit)
    (rp : s.getReg .x23 = BitVec.ofNat 64 ptr) (nd : (s.getReg .x18, s.getReg .x19) = node129To128 ours)
    (top : s.getMem 0x24d0 = topBit64 ours.2.2)
    (hd : depth < bgsDepth ri) (hr : ri < 8) (hi : index < 64) (hs : steps ≤ limit)
    (addrAlign : ptr % 8 = 0) (bound : ptr + 112 ≤ 0x2000)
    (maxMem : s.getMem 0x24b8 = BitVec.ofNat 64 (maxDepth ri))
    (digit : s.getMem (BitVec.ofNat 64 (0x22e0 + 8 * depth)) = BitVec.ofNat 64 steps)
    (sig : sigNode128At s (BitVec.ofNat 64 (ptr + 16 * (bgsDepth ri - depth))) = node129To128 sib)
    (sigTop : s.getMem (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri + (bgsDepth ri - depth)))) = topBit64 sib.2.2) :
    ∃ t, Steps image s 25 25 t ∧
      BgsChain.Head .sibling t ri ow depth (index ^^^ 1) (limit - steps) limit tree sib ∧
      nodeAt t 0x2240 = node129To128 ours ∧ t.getMem 0x2250 = topBit64 ours.2.2 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧ EdgeMem s t := by
  let b := savePath.res.toState s
  let m := readSibling.res.toState b
  let t := readExponent.res.toState m
  have save : Steps image s 4 4 b := path_steps savePath trivial (pin_entry (init_entry s pc) dst)
  let slot := bgsDepth ri - depth
  let addr := BitVec.ofNat 64 (ptr + 16 * slot)
  let taddr := BitVec.ofNat 64 (0x2500 + 8 * (7 * ri + slot))
  have dep := depth_bounds ri
  have sb : slot ≤ 6 := by dsimp [slot]; omega
  have hsub : (s.getMem 0x24b8 + BitVec.ofNat 64 1) - s.getReg .x24 = BitVec.ofNat 64 slot := by
    rw [maxMem, rd, ofNat64_add, show maxDepth ri + 1 = bgsDepth ri by unfold maxDepth; omega,
      subOfNat _ _ (by omega)]
  have dest : b.getReg .x23 + (((b.getMem 0x24b8 + BitVec.ofNat 64 1) - b.getReg .x24) <<< (4 : Nat)) = addr := by
    change s.getReg .x23 + (((s.getMem 0x24b8 + BitVec.ofNat 64 1) - s.getReg .x24) <<< (4 : Nat)) = _
    rw [rp, hsub, wordShl, ofNat64_add, Nat.mul_comm slot]
    rfl
  have tritDest : 0x2500#64 + ((((b.getReg .x20 <<< (3 : Nat)) - b.getReg .x20) +
      ((b.getMem 0x24b8 + BitVec.ofNat 64 1) - b.getReg .x24)) <<< (3 : Nat)) = taddr := by
    change 0x2500#64 + ((((s.getReg .x20 <<< (3 : Nat)) - s.getReg .x20) +
      ((s.getMem 0x24b8 + BitVec.ofNat 64 1) - s.getReg .x24)) <<< (3 : Nat)) = _
    rw [rr, hsub]
    exact tritAddrEq ri slot hr sb
  have valid : readSibling.res.obligs b := by
    simp only [readSibling.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, BinOp.eval,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [show (0x24b8#64 : Word) = 0x24b8 from rfl, BitVec.add_comm _ 0x2500#64, tritDest, dest]
    have size : MEMORY_BYTES = 16777216 := rfl
    refine ⟨validDword _ (by omega) (by omega),
      by rw [ofNat64_add]; exact validDword _ (by omega) (by omega),
      validDword _ (by omega) (by omega)⟩
  have read : Steps image b 16 16 m := path_steps readSibling valid (pin_entry (init_entry b rfl) rfl)
  have expAddr : (m.getReg .x24 <<< 3) + 0x22e0 = BitVec.ofNat 64 (0x22e0 + 8 * depth) := by
    change (s.getReg .x24 <<< 3) + 0x22e0 = _
    rw [rd, degreeAddr]
  have expValid : readExponent.res.obligs m := by
    change accessValid ((m.getReg .x24 <<< 3) + 0x22e0) 8 = true
    rw [expAddr]
    have size : MEMORY_BYTES = 16777216 := rfl
    exact validDword _ (by omega) (by omega)
  have exp : Steps image m 5 5 t := path_steps readExponent expValid (pin_entry (init_entry m rfl) rfl)
  have memB (a : Word) (ha : a.toNat < 0x2240 ∨ 0x2258 ≤ a.toNat) : b.getMem a = s.getMem a :=
    result_frame_outside_constants savePath.res s 0x2240 0x2258 a ha (by decide)
  have memM (a : Word) (ha : a ≠ 0x24d8) : m.getMem a = b.getMem a := by
    change (if a = 0x24d8 then _ else b.getMem a) = _
    exact if_neg ha
  have addrLo : addr.toNat < 0x2240 := by
    change (BitVec.ofNat 64 (ptr + 16 * slot)).toNat < _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]
    omega
  have addrHi : (addr + 8).toNat < 0x2240 := by
    change (BitVec.ofNat 64 (ptr + 16 * slot) + BitVec.ofNat 64 8).toNat < _
    rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]
    omega
  have taddrHigh : 0x2258 ≤ taddr.toNat := by
    change 0x2258 ≤ (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri + slot))).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]
    omega
  have expRead : m.getMem (BitVec.ofNat 64 (0x22e0 + 8 * depth)) = BitVec.ofNat 64 steps := by
    have hb : (BitVec.ofNat 64 (0x22e0 + 8 * depth)).toNat = 0x22e0 + 8 * depth :=
      Nat.mod_eq_of_lt (word_lt_small _ (by omega))
    rw [memM _ (by intro h; rw [h] at hb; change 0x24d8 = _ at hb; omega),
      memB _ (Or.inr (by rw [hb]; omega)), digit]
  have flag : t.getMem 0x24d8 = topBit64 sib.2.2 := by
    have ht1 : t.getMem 0x24d8 = m.getMem 0x24d8 :=
      result_frame_outside_constants readExponent.res m 0 0 0x24d8 (Or.inr (by decide)) (by decide)
    have ht2 : m.getMem 0x24d8 = b.getMem (((b.getReg .x20 <<< ((3#64 : Word).toNat % 64) - b.getReg .x20 +
        (b.getMem 0x24b8 + 1#64 - b.getReg .x24)) <<< ((3#64 : Word).toNat % 64)) + 0x2500#64) := by
      dsimp only [m]
      rw [Result.toState_getMem]
      simp only [readSibling.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero,
        show ((0x24d8 : Word) = 0x24d8#64) = True by decide, if_true,
        show (0x24b8#64 : Word) = 0x24b8 from rfl]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ht2
    rw [ht1, ht2, BitVec.add_comm _ 0x2500#64, tritDest, memB _ (Or.inr taddrHigh)]
    exact sigTop
  refine ⟨t, save.trans (read.trans exp), ⟨rfl, src, rfl, ht, rr, ro, fun _ => rd, ?_, ?_, rl, ?_, ?_, flag⟩,
    nd, top, rfl, rfl, rfl, ?_⟩
  · change s.getReg .x26 ^^^ 1#64 = _
    rw [rx]
    exact (xor_index index hi).1
  · change m.getReg .x25 - m.getMem ((m.getReg .x24 <<< 3) + 0x22e0) = _
    rw [expAddr, expRead, show m.getReg .x25 = _ from rl, subOfNat _ _ hs]
  · change b.getMem (b.getReg .x23 + (((b.getMem 0x24b8 + BitVec.ofNat 64 1) - b.getReg .x24) <<< (4 : Nat))) = _
    rw [dest]
    exact (memB _ (Or.inl addrLo)).trans (congrArg Prod.fst sig)
  · change (b.getMem ((b.getReg .x23 + (((b.getMem 0x24b8 + BitVec.ofNat 64 1) - b.getReg .x24) <<< (4 : Nat))) + 8) <<< (1 : Nat)) >>> (1 : Nat) = _
    rw [dest]
    have hhi := (memB _ (Or.inl addrHi)).trans rfl
    change (b.getMem (addr + 8) <<< (1 : Nat)) >>> (1 : Nat) = _
    rw [memB _ (Or.inl addrHi)]
    exact congrArg Prod.snd sig
  · intro a ha _ hs
    exact (memM a hs).trans (memB a (by omega))

private theorem sigAddr_bounds (ptr j : Nat) (hj : j ≤ 6) (bound : ptr + 112 ≤ 0x2000) :
    let a := BitVec.ofNat 64 (ptr + 16 * j)
    a.toNat < 0x2000 ∧ (a + 8).toNat < 0x2000 := by
  intro a
  constructor
  · change (BitVec.ofNat 64 (ptr + 16 * j)).toNat < _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]
    omega
  · change (BitVec.ofNat 64 (ptr + 16 * j) + BitVec.ofNat 64 8).toNat < _
    rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]
    omega

private theorem edge_step (answer : Tape) (i : Nat) {s : MachineState}
    {ri ow leaf d ptr : Nat} {tree : Word} {cur sibling : Node129}
    (head : EdgeHead s ri ow leaf d tree ptr cur) (hr : ri < 8) (ho : ow < 64) (hl : leaf < 64)
    (hd : d < bgsDepth ri) (ptrAlign : ptr % 8 = 0) (ptrBound : ptr + 112 ≤ 0x2000)
    (ed : Nat) (ed_le : ed ≤ edgeLimit ri d)
    (digit : s.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d)) = BitVec.ofNat 64 ed)
    (auth : sigNode128At s (BitVec.ofNat 64 (ptr + 16 * (bgsDepth ri - d))) = node129To128 sibling)
    (authTop : s.getMem (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri + (bgsDepth ri - d)))) = topBit64 sibling.2.2) :
    let idx := leaf / 2 ^ (maxDepth ri - d)
    let cd := edgeLimit ri d
    let ours := BgsChain.chainOn .path answer ri ow d idx tree cd i 0 cur
    let sib := BgsChain.chainOn .sibling answer ri ow d (idx ^^^ 1) tree ed (i + cd) (cd - ed) sibling
    let out := loNode129 (answer (i + cd + ed) (bgsMergeQuery ri ow d idx tree ours sib))
    ∃ k c t, k ≤ 115 + 40 * (cd + ed) ∧ c ≤ 240 + 180 * (cd + ed) ∧
      Trace image answer i s k c (cd + ed + 1) (cd + ed + 1) t ∧
      t.pc = (if d = 0 then 0x18e8 else 0x1630) ∧
      t.getReg .x24 = BitVec.ofNat 64 (d - 1) ∧ t.getReg .x31 = 0x2000 ∧
      t.getReg .x3 = 0x2200 ∧ t.getReg .x8 = tree ∧ t.getReg .x20 = BitVec.ofNat 64 ri ∧
      t.getReg .x21 = BitVec.ofNat 64 ow ∧ (t.getReg .x18, t.getReg .x19) = node129To128 out ∧
      t.getMem 0x24d0 = topBit64 out.2.2 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧ EdgeMem s t := by
  intro idx cd ours sib out
  have dep := depth_bounds ri
  have dn : d < 6 := by omega
  have dc := edgeLimit_lt ri d hd
  have hi : idx < 64 := (Nat.div_le_self _ _).trans_lt hl
  obtain ⟨kp, start, kpB, prep, enter, keep⟩ := depth_prep head hr hl hd
  obtain ⟨p, path, ppc, ps, pd, pt, pr, po, pdepth, pidx, plim, pnode, ptop, pkeep, _⟩ :=
    BgsChain.loop .path answer ri ow d idx cd tree hr ho dn hi dc cd i 0 (Nat.zero_add _) start cur enter
  have mem := (frameEdge keep).trans (frameEdge pkeep)
  have da : (BitVec.ofNat 64 (0x22e0 + 8 * d)).toNat = 0x22e0 + 8 * d :=
    Nat.mod_eq_of_lt (word_lt_small _ (by omega))
  have ta : (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri + (bgsDepth ri - d)))).toNat = 0x2500 + 8 * (7 * ri + (bgsDepth ri - d)) :=
    Nat.mod_eq_of_lt (word_lt_small _ (by omega))
  let a := BitVec.ofNat 64 (ptr + 16 * (bgsDepth ri - d))
  have ha := sigAddr_bounds ptr (bgsDepth ri - d) (by omega) ptrBound
  have authM : sigNode128At p a = node129To128 sibling := by
    unfold sigNode128At
    rw [mem.input a ha.1, mem.input (a + 8) ha.2]
    exact auth
  have authTopM : p.getMem (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri + (bgsDepth ri - d)))) = topBit64 sibling.2.2 := by
    rw [mem _ (Or.inr (by rw [ta]; omega))
      (by intro he; rw [he] at ta; change 0x24d0 = _ at ta; omega)
      (by intro he; rw [he] at ta; change 0x24d8 = _ at ta; omega)]
    exact authTop
  obtain ⟨b, preSib, enterSib, saved, savedTop, br₀, br₁, br₂, bmem⟩ :=
    sibling_prep ppc ps pd pt pr po (pdepth (by decide)) pidx plim
      (pkeep.sigPtr.trans (keep.sigPtr.trans head.sigReg)) pnode ptop hd hr hi ed_le ptrAlign ptrBound
      ((mem _ (by decide) (by decide) (by decide)).trans head.maxReg)
      ((mem _ (Or.inr (by rw [da]; omega))
        (by intro he; rw [he] at da; change 0x24d0 = _ at da; omega)
        (by intro he; rw [he] at da; change 0x24d8 = _ at da; omega)).trans digit)
      authM authTopM
  obtain ⟨m, siblingPath, mpc, ms, md, mt, mr, mo, mdepth, mix, _, mnode, mtop, mkeep, _⟩ :=
    BgsChain.loop .sibling answer ri ow d (idx ^^^ 1) cd tree hr ho dn
      (xor_index idx hi).2 dc ed (i + cd) (cd - ed) (by dsimp [cd] at *; omega) b sibling enterSib
  have savedM : nodeAt m 0x2240 = node129To128 ours :=
    (Prod.ext (mkeep.mem 0x2240 (by decide) (by decide) (by decide) (by decide))
      (mkeep.mem 0x2248 (by decide) (by decide) (by decide) (by decide))).trans saved
  have savedT : m.getMem 0x2250 = topBit64 ours.2.2 :=
    (mkeep.mem 0x2250 (by decide) (by decide) (by decide) (by decide)).trans savedTop
  have hm : BgsMergeHead m ri ow d idx tree ours sib :=
    ⟨mpc, ms, md, mt, mr, mo, mdepth (by decide), mix.trans (xor_index idx hi).1.symm,
      savedM, congrArg Prod.fst mnode, congrArg Prod.snd mnode, savedT, mtop⟩
  obtain ⟨k, c, t, hk, hc, merge, pc, dep, src, dst, ta, rri, row, nd, nt, frame⟩ :=
    bgs_merge answer (i + cd + ed) hm hr ho dn hi
  have all := Trace.ordinary prep ((path.trans (Trace.ordinary preSib siblingPath)).trans
    (show Trace image answer (i + (cd + ed)) m k c 1 1 t from by rw [← Nat.add_assoc]; exact merge))
  refine ⟨_, _, t, ?_, ?_, all, pc, dep, src, dst, ta, rri, row, nd, nt,
    frame.uIdx.trans (mkeep.uIdx.trans (br₀.trans (pkeep.uIdx.trans keep.uIdx))),
    frame.leaf.trans (mkeep.leaf.trans (br₁.trans (pkeep.leaf.trans keep.leaf))),
    frame.sigPtr.trans (mkeep.sigPtr.trans (br₂.trans (pkeep.sigPtr.trans keep.sigPtr))),
    mem.trans (bmem.trans ((frameEdge mkeep).trans (frameEdge frame)))⟩
  · norm_num [BgsChain.steps, BgsChain.requestSteps] at *
    omega
  · norm_num [BgsChain.steps, BgsChain.requestSteps] at *
    omega

def edgeCalls (ri : Nat) (e : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => edgeCalls ri e n + if n < bgsDepth ri then
      edgeLimit ri (maxDepth ri - n) + e (maxDepth ri - n) + 1 else 0

def edgeOn (answer : Tape) (i : Nat) (tree : Word) (ri ow leaf : Nat)
    (e : Nat → Nat) (auth : Nat → Node129) (leafNode : Node129) : Nat → Node129
  | 0 => leafNode
  | n + 1 =>
    let cur := edgeOn answer i tree ri ow leaf e auth leafNode n
    if n < bgsDepth ri then
      let d := maxDepth ri - n
      let lim := edgeLimit ri d
      let ed := e d
      let idx := leaf / 2 ^ n
      let pos := i + edgeCalls ri e n
      let left := BgsChain.chainOn .path answer ri ow d idx tree lim pos 0 cur
      let right := BgsChain.chainOn .sibling answer ri ow d (idx ^^^ 1) tree ed
        (pos + lim) (lim - ed) (auth n)
      loNode129 (answer (pos + lim + ed) (bgsMergeQuery ri ow d idx tree left right))
    else cur

private structure EdgeCursor (s : MachineState) (ri ow leaf k : Nat) (tree : Word) (ptr : Nat)
    (node : Node129) : Prop where
  pc : s.pc = if k < bgsDepth ri then 0x1630 else 0x18e8
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x8 = tree
  riReg : s.getReg .x20 = BitVec.ofNat 64 ri
  owReg : s.getReg .x21 = BitVec.ofNat 64 ow
  leafReg : s.getReg .x22 = BitVec.ofNat 64 leaf
  sigReg : s.getReg .x23 = BitVec.ofNat 64 ptr
  depthReg : s.getReg .x24 = BitVec.ofNat 64 (maxDepth ri - k)
  nodeRegs : (s.getReg .x18, s.getReg .x19) = node129To128 node
  nodeTop : s.getMem 0x24d0 = topBit64 node.2.2

private theorem edge_loop (answer : Tape) (i ri ow leaf ptr : Nat) (tree : Word) (leafNode : Node129)
    (e : Nat → Nat) (auth : Nat → Node129) (s : MachineState)
    (head : EdgeCursor s ri ow leaf 0 tree ptr leafNode)
    (riBound : ri < 8) (owBound : ow < 64) (leafBound : leaf < 64)
    (ptrAlign : ptr % 8 = 0) (ptrBound : ptr + 112 ≤ 0x2000)
    (eBound : ∀ d < bgsDepth ri, e d ≤ edgeLimit ri d)
    (digits : ∀ d < bgsDepth ri, s.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d)) = BitVec.ofNat 64 (e d))
    (maxMem : s.getMem 0x24b8 = BitVec.ofNat 64 (maxDepth ri))
    (signature : ∀ j < bgsDepth ri, sigNode128At s (BitVec.ofNat 64 (ptr + 16 * (j + 1))) = node129To128 (auth j))
    (sigTop : ∀ j < bgsDepth ri, s.getMem (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri + (j + 1)))) = topBit64 (auth j).2.2)
    (n : Nat) (hn : n ≤ bgsDepth ri) :
    ∃ k c t, k ≤ 115 * n + 40 * edgeCalls ri e n ∧ c ≤ 240 * n + 180 * edgeCalls ri e n ∧
      Trace image answer i s k c (edgeCalls ri e n) (edgeCalls ri e n) t ∧
      EdgeCursor t ri ow leaf n tree ptr (edgeOn answer i tree ri ow leaf e auth leafNode n) ∧
      t.getReg .x9 = s.getReg .x9 ∧ EdgeMem s t := by
  have dep := depth_bounds ri
  induction n with
  | zero => exact ⟨0, 0, s, Nat.zero_le _, Nat.zero_le _, .empty _ _, head, rfl, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have hn' : n < bgsDepth ri := by omega
    let d := maxDepth ri - n
    have hd : d < bgsDepth ri := by unfold d maxDepth; omega
    have deq : bgsDepth ri - d = n + 1 := by unfold d maxDepth; omega
    have hv : maxDepth ri - d = n := by unfold d maxDepth; omega
    obtain ⟨sk, sc, m, hk, hc, part, ready, own, keep⟩ := ih (by omega)
    have mhead : EdgeHead m ri ow leaf d tree ptr (edgeOn answer i tree ri ow leaf e auth leafNode n) :=
      ⟨ready.pc.trans (if_pos hn'), ready.src, ready.dst, ready.treeReg, ready.riReg, ready.owReg,
        ready.leafReg, ready.sigReg, ready.depthReg, (keep _ (by decide) (by decide) (by decide)).trans maxMem,
        congrArg Prod.fst ready.nodeRegs, congrArg Prod.snd ready.nodeRegs, ready.nodeTop⟩
    have readDigit : m.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d)) = BitVec.ofNat 64 (e d) := by
      have da : (BitVec.ofNat 64 (0x22e0 + 8 * d)).toNat = 0x22e0 + 8 * d :=
        Nat.mod_eq_of_lt (word_lt_small _ (by omega))
      rw [keep _ (Or.inr (by rw [da]; omega))
        (by intro eq; rw [eq] at da; change 0x24d0 = _ at da; omega)
        (by intro eq; rw [eq] at da; change 0x24d8 = _ at da; omega)]
      exact digits d hd
    let a := BitVec.ofNat 64 (ptr + 16 * (n + 1))
    have addr := sigAddr_bounds ptr (n + 1) (by omega) ptrBound
    have readAuth : sigNode128At m (BitVec.ofNat 64 (ptr + 16 * (bgsDepth ri - d))) = node129To128 (auth n) := by
      rw [deq]
      unfold sigNode128At
      rw [keep.input a addr.1, keep.input (a + 8) addr.2]
      exact signature n hn'
    have readAuthTop : m.getMem (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri + (bgsDepth ri - d)))) = topBit64 (auth n).2.2 := by
      rw [deq]
      have ta : (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri + (n + 1)))).toNat = 0x2500 + 8 * (7 * ri + (n + 1)) :=
        Nat.mod_eq_of_lt (word_lt_small _ (by omega))
      rw [keep _ (Or.inr (by rw [ta]; omega))
        (by intro eq; rw [eq] at ta; change 0x24d0 = _ at ta; omega)
        (by intro eq; rw [eq] at ta; change 0x24d8 = _ at ta; omega)]
      exact sigTop n hn'
    obtain ⟨k, c, t, sk', sc', path, pc, depReg, src, dst, ta, rri, row, node, top, owner, leafReg, ptrReg, frame⟩ :=
      edge_step answer (i + edgeCalls ri e n) mhead riBound owBound leafBound hd ptrAlign ptrBound
        (e d) (eBound d hd) readDigit readAuth readAuthTop
    have calls : edgeCalls ri e (n + 1) = edgeCalls ri e n + (edgeLimit ri d + e d + 1) := by
      rw [edgeCalls, if_pos hn']
    refine ⟨_, _, t, ?_, ?_, (part.trans path).costs rfl rfl calls.symm calls.symm,
      ⟨?_, src, dst, ta, rri, row, leafReg.trans ready.leafReg, ptrReg.trans ready.sigReg, ?_, ?_, ?_⟩,
      owner.trans own, keep.trans frame⟩
    · rw [calls]; omega
    · rw [calls]; omega
    · rw [pc]
      have eq : d = 0 ↔ ¬n + 1 < bgsDepth ri := by dsimp [d, maxDepth]; omega
      by_cases last : d = 0
      · rw [if_pos last, if_neg (eq.mp last)]
      · rw [if_neg last, if_pos (by dsimp [d, maxDepth] at last; omega)]
    · rwa [show d - 1 = maxDepth ri - (n + 1) by dsimp [d]; omega] at depReg
    · rw [edgeOn, if_pos hn']
      rw [hv] at node
      exact node
    · rw [edgeOn, if_pos hn']
      rw [hv] at top
      exact top

private def exponent (dec : HMsgDecoded) (ri : Fin 8) (d : Nat) : Nat :=
  if hr : ri.val < 7 then
    if hd : d < 7 then unrankCw6 (dec.cws6 ⟨ri.val, hr⟩) ⟨d, hd⟩ else 0
  else if hd : d < 6 then unrankCw5 dec.cw7 ⟨d, hd⟩ else 0

private theorem exponent_le (dec : HMsgDecoded) (ri : Fin 8) (d : Nat) (hd : d ≤ bgsDepth ri.val) :
    exponent dec ri d ≤ bgsCAt ri.val d := by
  by_cases hr : ri.val < 7
  · have ne : ri.val ≠ 7 := by omega
    have h : d < 7 := by simp only [bgsDepth, if_neg ne] at hd; omega
    simpa only [exponent, dif_pos hr, dif_pos h, bgsCAt, if_neg ne] using
      unrankCw6_bounds (dec.cws6 ⟨ri.val, hr⟩) ⟨d, h⟩
  · have eq : ri.val = 7 := by have := ri.isLt; omega
    have h : d < 6 := by simp only [bgsDepth, if_pos eq] at hd; omega
    rw [exponent, dif_neg hr, dif_pos h, bgsCAt, if_pos eq, dif_pos h]
    exact unrankCw5_bounds dec.cw7 ⟨d, h⟩

private theorem edgeCalls_full (dec : HMsgDecoded) (ri : Fin 8) :
    edgeCalls ri.val (exponent dec ri) (bgsDepth ri.val) + exponent dec ri (bgsDepth ri.val) =
      if ri.val = 7 then 65 else 59 := by
  by_cases hr : ri.val < 7
  · have ne : ri.val ≠ 7 := by omega
    let e := unrankCw6 (dec.cws6 ⟨ri.val, hr⟩)
    have sum := unrankCw6_sum (dec.cws6 ⟨ri.val, hr⟩)
    rw [Fin.sum_univ_seven] at sum
    change e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 = 19 at sum
    have ex (j : Fin 7) : exponent dec ri j.val = e j := by unfold exponent; rw [dif_pos hr, dif_pos j.isLt]
    have ed : edgeCalls ri.val (exponent dec ri) 6 =
        0 + (7 + e 5 + 1) + (7 + e 4 + 1) + (6 + e 3 + 1) + (5 + e 2 + 1) + (5 + e 1 + 1) + (4 + e 0 + 1) := by
      simp only [edgeCalls, bgsDepth, ne, if_false, if_neg ne, maxDepth, edgeLimit, bgsCAt, Nat.reduceLT,
        Nat.reduceSub, if_pos, dite_true, ← ex (5 : Fin 7), ← ex (4 : Fin 7), ← ex (3 : Fin 7),
        ← ex (2 : Fin 7), ← ex (1 : Fin 7), ← ex (0 : Fin 7)]
      rfl
    rw [show bgsDepth ri.val = 6 by simp [bgsDepth, ne], ed, show exponent dec ri 6 = e 6 from ex 6, if_neg ne]
    omega
  · have eq : ri.val = 7 := by have := ri.isLt; omega
    let e := unrankCw5 dec.cw7
    have sum := unrankCw5_sum dec.cw7
    rw [Fin.sum_univ_six] at sum
    change e 0 + e 1 + e 2 + e 3 + e 4 + e 5 = 24 at sum
    have ex (j : Fin 6) : exponent dec ri j.val = e j := by unfold exponent; rw [dif_neg hr, dif_pos j.isLt]
    have ed : edgeCalls ri.val (exponent dec ri) 5 =
        0 + (10 + e 4 + 1) + (8 + e 3 + 1) + (7 + e 2 + 1) + (6 + e 1 + 1) + (5 + e 0 + 1) := by
      simp only [edgeCalls, bgsDepth, show (ri.val = 7) = True from propext (iff_true_intro eq), if_true,
        maxDepth, edgeLimit, bgsCAt, Nat.reduceLT, Nat.reduceSub, dite_true, ← ex (4 : Fin 6), ← ex (3 : Fin 6),
        ← ex (2 : Fin 6), ← ex (1 : Fin 6), ← ex (0 : Fin 6)]
      rfl
    rw [show bgsDepth ri.val = 5 by simp [bgsDepth, eq], ed, show exponent dec ri 5 = e 5 from ex 5, if_pos eq]
    omega

private def ownerOf (dec : HMsgDecoded) (ri : Fin 8) : Nat :=
  if ri.val = 0 then dec.uIdx.val else dec.leafAt ⟨ri.val - 1, by have := ri.isLt; omega⟩

def roundPtr (ri : Fin 8) : Nat := 0xd0 + 112 * ri.val

private theorem leaf_bound (dec : HMsgDecoded) (ri : Fin 8) : dec.leafAt ri < 64 := by
  unfold HMsgDecoded.leafAt
  split
  · exact (dec.leaves6 _).isLt
  · exact lt_trans dec.leaf7.isLt (by decide)

private theorem owner_bound (dec : HMsgDecoded) (ri : Fin 8) : ownerOf dec ri < 64 := by
  unfold ownerOf
  split
  · exact lt_trans dec.uIdx.isLt (by decide)
  · exact leaf_bound _ _

structure RoundHead (s : MachineState) (dec : HMsgDecoded) (ri : Fin 8) (child : Node129) : Prop where
  pc : s.pc = 0x1318
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  tree : s.getReg .x8 = BitVec.ofNat 64 dec.treeIdx.val
  owner : s.getReg .x9 = BitVec.ofNat 64 dec.uIdx.val
  roundReg : s.getReg .x20 = BitVec.ofNat 64 ri.val
  childReg : (s.getReg .x18, s.getReg .x19) = node129To128 child
  childTop : s.getMem 0x24d0 = topBit64 child.2.2
  leaves : ∀ j : Fin 8, s.getMem (BitVec.ofNat 64 (0x2260 + 8 * j.val)) = BitVec.ofNat 64 (dec.leafAt j)
  codewords : ∀ j : Fin 8, s.getMem (BitVec.ofNat 64 (0x22a0 + 8 * j.val)) = BitVec.ofNat 64 (codewordAt dec j)

private def baseDivisor (ri : Fin 8) : Nat := if ri.val = 7 then 90 else 382
private def rankPrefix (ri : Fin 8) : Word := if ri.val = 7 then 0x1420 else 0x135c
shrincs_block roundInput0 := pathRun {} image 0x135c 30 0x1318 (pin (pin SymState.init .x20 0) .x3 0x2200)
shrincs_block roundInput1 := pathRun {} image 0x135c 30 0x1318 (pin (pin SymState.init .x20 1) .x3 0x2200)
shrincs_block roundInput2 := pathRun {} image 0x135c 30 0x1318 (pin (pin SymState.init .x20 2) .x3 0x2200)
shrincs_block roundInput3 := pathRun {} image 0x135c 30 0x1318 (pin (pin SymState.init .x20 3) .x3 0x2200)
shrincs_block roundInput4 := pathRun {} image 0x135c 30 0x1318 (pin (pin SymState.init .x20 4) .x3 0x2200)
shrincs_block roundInput5 := pathRun {} image 0x135c 30 0x1318 (pin (pin SymState.init .x20 5) .x3 0x2200)
shrincs_block roundInput6 := pathRun {} image 0x135c 30 0x1318 (pin (pin SymState.init .x20 6) .x3 0x2200)
shrincs_block roundInput7 := pathRun {} image 0x1420 30 0x1318 (pin (pin SymState.init .x20 7) .x3 0x2200)

private def roundPrep : Fin 8 → Result
  | ⟨0, _⟩ => roundInput0.res
  | ⟨1, _⟩ => roundInput1.res
  | ⟨2, _⟩ => roundInput2.res
  | ⟨3, _⟩ => roundInput3.res
  | ⟨4, _⟩ => roundInput4.res
  | ⟨5, _⟩ => roundInput5.res
  | ⟨6, _⟩ => roundInput6.res
  | ⟨7, _⟩ => roundInput7.res

shrincs_block guardInput0 := pathRun {} image 0x1514 24 0x14d0 (pin (pin SymState.init .x20 0) .x3 0x2200)
shrincs_block guardInput1 := pathRun {} image 0x1514 24 0x14d0 (pin (pin SymState.init .x20 1) .x3 0x2200)
shrincs_block guardInput2 := pathRun {} image 0x1514 24 0x14d0 (pin (pin SymState.init .x20 2) .x3 0x2200)
shrincs_block guardInput3 := pathRun {} image 0x1514 24 0x14d0 (pin (pin SymState.init .x20 3) .x3 0x2200)
shrincs_block guardInput4 := pathRun {} image 0x1514 24 0x14d0 (pin (pin SymState.init .x20 4) .x3 0x2200)
shrincs_block guardInput5 := pathRun {} image 0x1514 24 0x14d0 (pin (pin SymState.init .x20 5) .x3 0x2200)
shrincs_block guardInput6 := pathRun {} image 0x1514 24 0x14d0 (pin (pin SymState.init .x20 6) .x3 0x2200)
shrincs_block guardInput7 := pathRun {} image 0x1514 24 0x14d0 (pin (pin SymState.init .x20 7) .x3 0x2200)

private def guardPrep : Fin 8 → Result
  | ⟨0, _⟩ => guardInput0.res
  | ⟨1, _⟩ => guardInput1.res
  | ⟨2, _⟩ => guardInput2.res
  | ⟨3, _⟩ => guardInput3.res
  | ⟨4, _⟩ => guardInput4.res
  | ⟨5, _⟩ => guardInput5.res
  | ⟨6, _⟩ => guardInput6.res
  | ⟨7, _⟩ => guardInput7.res

private def RoundRegs (s t : MachineState) : Prop :=
  ∀ r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x31] : List Reg), t.getReg r = s.getReg r

private theorem round_input {s : MachineState} {dec : HMsgDecoded} {ri : Fin 8} {child : Node129}
    (st : RoundHead s dec ri child) :
    let t := (roundPrep ri).toState s
    ∃ k c, k ≤ 35 ∧ c ≤ 35 ∧ Steps image s k c t ∧ t.pc = rankPrefix ri ∧
      t.getReg .x21 = BitVec.ofNat 64 (ownerOf dec ri) ∧
      t.getReg .x22 = BitVec.ofNat 64 (dec.leafAt ri) ∧
      t.getReg .x6 = BitVec.ofNat 64 (codewordAt dec ri / baseDivisor ri) ∧
      t.getReg .x7 = BitVec.ofNat 64 (codewordAt dec ri % baseDivisor ri) ∧
      t.getMem 0x24b8 = BitVec.ofNat 64 (maxDepth ri.val) ∧
      t.getMem 0x24c0 = BitVec.ofNat 64 (guardLimit ri.val) ∧
      (∀ r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x31] : List Reg), t.getReg r = s.getReg r) ∧
      ∀ a : Word, a ≠ 0x24b8 → a ≠ 0x24c0 → t.getMem a = s.getMem a := by
  intro t
  have en := pin_entry (pin_entry (init_entry s st.pc) st.roundReg) st.dst
  have prep : Steps image s (roundPrep ri).steps (roundPrep ri).cycles t := by
    fin_cases ri
    · exact path_steps roundInput0 trivial en
    · exact path_steps roundInput1 trivial en
    · exact path_steps roundInput2 trivial en
    · exact path_steps roundInput3 trivial en
    · exact path_steps roundInput4 trivial en
    · exact path_steps roundInput5 trivial en
    · exact path_steps roundInput6 trivial en
    · exact path_steps roundInput7 trivial en
  have owner : t.getReg .x21 = BitVec.ofNat 64 (ownerOf dec ri) := by
    fin_cases ri
    · exact st.owner
    · exact st.leaves 0
    · exact st.leaves 1
    · exact st.leaves 2
    · exact st.leaves 3
    · exact st.leaves 4
    · exact st.leaves 5
    · exact st.leaves 6
  have leaf : t.getReg .x22 = BitVec.ofNat 64 (dec.leafAt ri) := by
    fin_cases ri
    · exact st.leaves 0
    · exact st.leaves 1
    · exact st.leaves 2
    · exact st.leaves 3
    · exact st.leaves 4
    · exact st.leaves 5
    · exact st.leaves 6
    · exact st.leaves 7
  have div : t.getReg .x6 = rv64_divu (s.getMem (BitVec.ofNat 64 (0x22a0 + 8 * ri.val)))
      (BitVec.ofNat 64 (baseDivisor ri)) := by fin_cases ri <;> rfl
  have rem : t.getReg .x7 = rv64_remu (s.getMem (BitVec.ofNat 64 (0x22a0 + 8 * ri.val)))
      (BitVec.ofNat 64 (baseDivisor ri)) := by fin_cases ri <;> rfl
  have db : baseDivisor ri < 2 ^ 64 := by fin_cases ri <;> decide
  have dp : 0 < baseDivisor ri := by fin_cases ri <;> decide
  have cb : codewordAt dec ri < 7640 := by
    unfold codewordAt
    split
    · exact (dec.cws6 _).isLt
    · exact lt_trans dec.cw7.isLt (by decide)
  have cv : (BitVec.ofNat 64 (codewordAt dec ri)).toNat = codewordAt dec ri :=
    Nat.mod_eq_of_lt (word_lt_small _ (by omega))
  refine ⟨_, _, ?_, ?_, prep, ?_, owner, leaf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases ri <;> decide
  · fin_cases ri <;> decide
  · fin_cases ri <;> rfl
  · rw [div, st.codewords]
    apply BitVec.eq_of_toNat_eq
    rw [wordDiv_toNat _ _ dp db, cv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (word_lt_small _ (by omega)))]
  · rw [rem, st.codewords]
    apply BitVec.eq_of_toNat_eq
    rw [wordRem_toNat _ _ dp db, cv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.mod_lt _ dp).trans db)]
  · fin_cases ri <;> rfl
  · fin_cases ri <;> rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst r <;> fin_cases ri <;> first | rfl | exact st.roundReg.symm | exact st.dst.symm
  · intro a ha hb
    fin_cases ri <;> exact (show (if a = 0x24c0 then _ else if a = 0x24b8 then _ else s.getMem a) = _ by
      rw [if_neg hb, if_neg ha])

shrincs_block afterUnrank6 := pathRun {} image 0x14d0 2 0x1400 SymState.init

private theorem unrank_round (s : MachineState) (dec : HMsgDecoded) (ri : Fin 8)
    (pc : s.pc = rankPrefix ri)
    (rankA : s.getReg .x6 = BitVec.ofNat 64 (codewordAt dec ri / baseDivisor ri))
    (rankB : s.getReg .x7 = BitVec.ofNat 64 (codewordAt dec ri % baseDivisor ri)) :
    ∃ k c t, k ≤ c ∧ c ≤ 1200 ∧ Steps image s k c t ∧ t.pc = 0x14d0 ∧
      (∀ d < bgsDepth ri.val, t.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d)) = BitVec.ofNat 64 (exponent dec ri d)) ∧
      t.getMem 0x2310 = BitVec.ofNat 64 (exponent dec ri (bgsDepth ri.val)) ∧
      RoundRegs s t ∧
      ∀ a : Word, a.toNat < 0x22e0 ∨ 0x2318 ≤ a.toNat → t.getMem a = s.getMem a := by
  have cycles {a b : MachineState} {k c : Nat} (p : Steps image a k c b) : k ≤ c := by
    induction p with
    | refl => exact Nat.le_refl 0
    | @step a m b ins k c hf hstep rest ih =>
      have h : 1 ≤ instructionCycles ins := by
        cases ins with
        | base x => cases x <;> simp [instructionCycles]
        | word op => cases op <;> simp [instructionCycles]
        | sraiw => simp [instructionCycles]
      omega
  by_cases hr : ri.val < 7
  · have ne : ri.val ≠ 7 := by omega
    let cw := dec.cws6 ⟨ri.val, hr⟩
    let a : Fin 20 := ⟨cw.val / 382, by have := cw.isLt; omega⟩
    let b : Fin 382 := ⟨cw.val % 382, Nat.mod_lt _ (by decide)⟩
    have hp : s.pc = 0x135c := pc.trans (if_neg ne)
    have ra : s.getReg .x6 = BitVec.ofNat 64 a.val := by simpa only [codewordAt, dif_pos hr, baseDivisor, if_neg ne] using rankA
    have rb : s.getReg .x7 = BitVec.ofNat 64 b.val := by simpa only [codewordAt, dif_pos hr, baseDivisor, if_neg ne] using rankB
    obtain ⟨ka, ca, sa, ha, ap, apc, bas, ar, atbl, areg, amem⟩ := groupA_path s a hp ra
    obtain ⟨kb, cb, sb, hb, bp, bpc, btbl, bf⟩ := groupB_path sa b apc (ar.trans rb) bas
    let t := afterUnrank6.res.toState sb
    have exit : Steps image sb 1 1 t := path_steps afterUnrank6 trivial (init_entry sb bpc)
    have path := ap.trans (bp.trans exit)
    have regs : RoundRegs s t := by
      intro r h
      have live : r ∈ preserveRegs := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with q | q | q | q | q | q | q | q | q <;> subst r <;> decide
      have e : t.getReg r = sb.getReg r := by cases r <;> rfl
      exact e.trans ((bf.1 r live).trans (areg r live))
    have field (d : Nat) (hd : d < 7) : t.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d)) = BitVec.ofNat 64 (exponent dec ri d) := by
      rw [exponent, dif_pos hr, dif_pos hd]
      change _ = BitVec.ofNat 64 (if h : d < 3 then unrankA6 a ⟨d, h⟩ else unrankB6 b ⟨d - 3, by omega⟩)
      by_cases small : d < 3
      · rw [dif_pos small]
        let j : Fin 3 := ⟨d, small⟩
        have below : (BitVec.ofNat 64 (0x22e0 + 8 * d)).toNat < 0x22f8 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]; omega
        exact (bf.2 _ (Or.inl below)).trans (atbl j)
      · rw [dif_neg small]
        let j : Fin 4 := ⟨d - 3, by omega⟩
        rw [← show 0x22f8 + 8 * j.val = 0x22e0 + 8 * d by dsimp [j]; omega]
        exact btbl j
    refine ⟨_, _, t, cycles path, by omega, path, rfl,
      fun d hd => field d (by simpa [bgsDepth, ne] using Nat.lt_succ_of_lt hd), ?_, regs, ?_⟩
    · rw [show bgsDepth ri.val = 6 by simp [bgsDepth, ne]]
      exact field 6 (by decide)
    · intro addr ha
      exact (bf.2 _ (by omega)).trans (amem _ (by omega))
  · have eq : ri.val = 7 := by have := ri.isLt; omega
    let a : Fin 35 := ⟨dec.cw7.val / 90, by have := dec.cw7.isLt; omega⟩
    let b : Fin 90 := ⟨dec.cw7.val % 90, Nat.mod_lt _ (by decide)⟩
    have ra : s.getReg .x6 = BitVec.ofNat 64 a.val := by simpa only [codewordAt, dif_neg hr, baseDivisor, if_pos eq] using rankA
    have rb : s.getReg .x7 = BitVec.ofNat 64 b.val := by simpa only [codewordAt, dif_neg hr, baseDivisor, if_pos eq] using rankB
    obtain ⟨ka, ca, sa, ha, ap, apc, bas, ar, atbl, areg, amem⟩ := groupA5_path s a (pc.trans (if_pos eq)) ra
    obtain ⟨kb, cb, t, hb, bp, bpc, btbl, bf⟩ := groupB5_path sa b apc (ar.trans rb) bas
    have path := ap.trans bp
    have regs : RoundRegs s t := by
      intro r h
      have live : r ∈ preserveRegs := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with q | q | q | q | q | q | q | q | q <;> subst r <;> decide
      exact (bf.1 r live).trans (areg r live)
    have field (d : Nat) (hd : d < 6) : t.getMem (exponentAddr5 ⟨d, hd⟩) = BitVec.ofNat 64 (exponent dec ri d) := by
      rw [exponent, dif_neg hr, dif_pos hd]
      change _ = BitVec.ofNat 64 (if h : d < 3 then unrankA5 a ⟨d, h⟩ else unrankB5 b ⟨d - 3, by omega⟩)
      by_cases small : d < 3
      · rw [dif_pos small]
        let j : Fin 3 := ⟨d, small⟩
        rw [show exponentAddr5 ⟨d, hd⟩ = BitVec.ofNat 64 (0x22e0 + 8 * d) by
          unfold exponentAddr5; rw [if_neg (by omega : d ≠ 5)]]
        have below : (BitVec.ofNat 64 (0x22e0 + 8 * d)).toNat < 0x22f8 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]; omega
        exact (bf.2 _ (Or.inl below)).trans (atbl j)
      · rw [dif_neg small]
        let j : Fin 3 := ⟨d - 3, by omega⟩
        have e : (⟨d, hd⟩ : Fin 6) = ⟨j.val + 3, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [e]
        exact btbl j
    refine ⟨_, _, t, cycles path, by omega, path, bpc, ?_, ?_, regs, ?_⟩
    · intro d hd
      have h : d < 5 := by simpa [bgsDepth, eq] using hd
      have fd := field d (by omega)
      rw [exponentAddr5, if_neg (by omega : d ≠ 5)] at fd
      exact fd
    · rw [show bgsDepth ri.val = 5 by simp [bgsDepth, eq]]
      exact field 5 (by decide)
    · intro addr ha
      exact (bf.2 _ (by omega)).trans (amem _ (by omega))

def roundGuard (sig : Sig) (ri : Fin 8) : Node129 :=
  if h : ri.val < 7 then (sig.bgs6 ⟨ri.val, h⟩).guard else sig.bgs7.guard

def roundAuth (sig : Sig) (ri : Fin 8) (j : Nat) : Node129 :=
  if h : ri.val < 7 then
    if hj : j < 6 then (sig.bgs6 ⟨ri.val, h⟩).edges ⟨j, hj⟩ else (0, 0, 0)
  else if hj : j < 5 then sig.bgs7.edges ⟨j, hj⟩ else (0, 0, 0)

def roundOn (answer : Tape) (i : Nat) (dec : HMsgDecoded) (ri : Fin 8)
    (sig : Sig) (child : Node129) : Node129 :=
  let tree := BitVec.ofNat 64 dec.treeIdx.val
  let ow := ownerOf dec ri
  let leaf := dec.leafAt ri
  let e := exponent dec ri
  let ec := e (bgsDepth ri.val)
  let guard := BgsChain.chainOn .guard answer ri.val ow 0 leaf tree ec i (guardLimit ri.val - ec) (roundGuard sig ri)
  let root := loNode129 (answer (i + ec) (reqBgsLeaf ri.val ow leaf tree guard child))
  edgeOn answer (i + ec + 1) tree ri.val ow leaf e (roundAuth sig ri) root (bgsDepth ri.val)

private theorem guard_input (s : MachineState) (ri : Fin 8) (hp : s.pc = 0x14d0)
    (rr : s.getReg .x20 = BitVec.ofNat 64 ri.val) (gp : s.getReg .x3 = 0x2200) :
    let t := (guardPrep ri).toState s
    Steps image s 17 20 t := by
  intro t
  have en := pin_entry (pin_entry (init_entry s hp) rr) gp
  fin_cases ri
  · exact path_steps guardInput0 trivial en
  · exact path_steps guardInput1 trivial en
  · exact path_steps guardInput2 trivial en
  · exact path_steps guardInput3 trivial en
  · exact path_steps guardInput4 trivial en
  · exact path_steps guardInput5 trivial en
  · exact path_steps guardInput6 trivial en
  · exact path_steps guardInput7 trivial en

structure RoundDone (s : MachineState) (dec : HMsgDecoded) (ri : Fin 8) (node : Node129) : Prop where
  pc : s.pc = 0x18e8
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  tree : s.getReg .x8 = BitVec.ofNat 64 dec.treeIdx.val
  owner : s.getReg .x9 = BitVec.ofNat 64 dec.uIdx.val
  roundReg : s.getReg .x20 = BitVec.ofNat 64 ri.val
  nodeRegs : (s.getReg .x18, s.getReg .x19) = node129To128 node
  nodeTop : s.getMem 0x24d0 = topBit64 node.2.2

structure RoundSigMemory (s : MachineState) (sig : Sig) : Prop where
  guard : ∀ ri : Fin 8, sigNode128At s (BitVec.ofNat 64 (roundPtr ri)) = node129To128 (roundGuard sig ri)
  edge : ∀ (ri : Fin 8) (n : Nat), n < bgsDepth ri.val →
    sigNode128At s (BitVec.ofNat 64 (roundPtr ri + 16 * (n + 1))) = node129To128 (roundAuth sig ri n)
  guardTop : ∀ ri : Fin 8, s.getMem (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri.val))) =
    topBit64 (roundGuard sig ri).2.2
  edgeTop : ∀ (ri : Fin 8) (n : Nat), n < bgsDepth ri.val →
    s.getMem (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri.val + (n + 1)))) =
      topBit64 (roundAuth sig ri n).2.2

private theorem roundPtr_bound (ri : Fin 8) : roundPtr ri % 8 = 0 ∧ roundPtr ri + 112 ≤ 0x2000 := by
  fin_cases ri <;> decide

private theorem round_run (answer : Tape) (i : Nat) {s : MachineState} {dec : HMsgDecoded}
    {ri : Fin 8} {child : Node129} (st : RoundHead s dec ri child) (sig : Sig)
    (sigMem : RoundSigMemory s sig) :
    ∃ k c t, k ≤ 5000 ∧ c ≤ 15000 ∧
      Trace image answer i s k c (if ri.val = 7 then 66 else 60) (if ri.val = 7 then 66 else 60) t ∧
      RoundDone t dec ri (roundOn answer i dec ri sig child) ∧ RoundMem s t := by
  let p := (roundPrep ri).toState s
  let e := exponent dec ri
  let ec := e (bgsDepth ri.val)
  let cg := guardLimit ri.val
  let leaf := dec.leafAt ri
  let ow := ownerOf dec ri
  let tree := BitVec.ofNat 64 dec.treeIdx.val
  let ptr := roundPtr ri
  have depth := depth_bounds ri.val
  obtain ⟨kp, cp, kpB, cpB, pre, ppc, prow, pleaf, phia, plob, pmx, pcl, preg, pkeep⟩ := round_input st
  obtain ⟨ku, cu, u, kuB, cuB, unr, upc, udig, uguard, ureg, umem⟩ := unrank_round p dec ri ppc phia plob
  have ukeep : RoundMem s u := fun a ha h₀ h₁ _ _ => (umem a (by omega)).trans (pkeep a h₀ h₁)
  have ulive (r : Reg) (h : r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x31] : List Reg)) : u.getReg r = s.getReg r := by
    refine (ureg r ?_).trans (preg r h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with q | q | q | q | q | q | q <;> subst r <;> decide
  have urow : u.getReg .x21 = BitVec.ofNat 64 ow := (ureg _ (by decide)).trans prow
  have uleaf : u.getReg .x22 = BitVec.ofNat 64 leaf := (ureg _ (by decide)).trans pleaf
  have umax : u.getMem 0x24b8 = BitVec.ofNat 64 (maxDepth ri.val) := (umem _ (by decide)).trans pmx
  have ulim : u.getMem 0x24c0 = BitVec.ofNat 64 cg := (umem _ (by decide)).trans pcl
  have utop' : u.getMem 0x24d0 = topBit64 child.2.2 :=
    ((umem _ (by decide)).trans (pkeep _ (by decide) (by decide))).trans st.childTop
  let g := (guardPrep ri).toState u
  have rr : u.getReg .x20 = BitVec.ofNat 64 ri.val := (ulive _ (by decide)).trans st.roundReg
  have ugp : u.getReg .x3 = 0x2200 := (ulive _ (by decide)).trans st.dst
  have guardPath : Steps image u 17 20 g := guard_input u ri upc rr ugp
  have gKeep (r : Reg) (h : r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x31] : List Reg)) :
      g.getReg r = u.getReg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with q | q | q | q | q | q | q | q | q <;> subst r <;> fin_cases ri <;> first | rfl | exact rr.symm | exact ugp.symm
  have gMem (a : Word) (ha : a ≠ 0x24d8) : g.getMem a = u.getMem a := by
    fin_cases ri <;> exact if_neg ha
  have gb := exponent_le dec ri (bgsDepth ri.val) (Nat.le_refl _)
  have eb : ec ≤ cg := gb
  have loc := sigAddr_bounds ptr 0 (by decide) (roundPtr_bound ri).2
  have guardLo : g.getReg .x24 = (roundGuard sig ri).1 := by
    have h : g.getReg .x24 = u.getMem (BitVec.ofNat 64 ptr) := by
      fin_cases ri <;> exact congrArg (fun x => u.getMem x) rfl
    rw [h, show BitVec.ofNat 64 ptr = BitVec.ofNat 64 (ptr + 16 * 0) by simp, ukeep.input _ loc.1]
    exact congrArg Prod.fst (sigMem.guard ri)
  have guardHi : g.getReg .x25 = (roundGuard sig ri).2.1.zeroExtend 64 := by
    have h : g.getReg .x25 = (u.getMem (BitVec.ofNat 64 ptr + 8) <<< (1 : Nat)) >>> (1 : Nat) := by
      fin_cases ri <;> rfl
    rw [h, show BitVec.ofNat 64 ptr = BitVec.ofNat 64 (ptr + 16 * 0) by simp, ukeep.input _ loc.2]
    exact congrArg Prod.snd (sigMem.guard ri)
  have gt : g.getMem 0x24d8 = topBit64 (roundGuard sig ri).2.2 := by
    have read : g.getMem 0x24d8 = u.getMem (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri.val))) := by
      fin_cases ri <;> rfl
    have hri := ri.isLt
    have ta : (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri.val))).toNat = 0x2500 + 8 * (7 * ri.val) :=
      Nat.mod_eq_of_lt (word_lt_small _ (by omega))
    have ne (v : Word) (hv : 0x24b8 ≤ v.toNat ∧ v.toNat ≤ 0x24d8) :
        BitVec.ofNat 64 (0x2500 + 8 * (7 * ri.val)) ≠ v := by
      intro eq; rw [eq] at ta; omega
    rw [read, ukeep _ (Or.inr (Or.inr (by rw [ta]; omega)))
      (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))]
    exact sigMem.guardTop ri
  have start : g.getReg .x26 = BitVec.ofNat 64 (cg - ec) := by
    have read : g.getReg .x26 = u.getMem 0x24c0 - u.getMem 0x2310 := by fin_cases ri <;> rfl
    rw [read, ulim, uguard, subOfNat _ _ eb]
  have gl : g.getReg .x27 = BitVec.ofNat 64 cg := by fin_cases ri <;> exact ulim
  have gHead : BgsChain.Head .guard g ri.val ow 0 leaf (cg - ec) cg tree (roundGuard sig ri) :=
    ⟨by fin_cases ri <;> rfl, (gKeep _ (by decide)).trans ((ulive _ (by decide)).trans st.src),
      (gKeep _ (by decide)).trans ((ulive _ (by decide)).trans st.dst),
      (gKeep _ (by decide)).trans ((ulive _ (by decide)).trans st.tree),
      (gKeep _ (by decide)).trans rr, (gKeep _ (by decide)).trans urow, fun h => (h rfl).elim,
      (gKeep _ (by decide)).trans uleaf, start, gl, guardLo, guardHi, gt⟩
  have riB := ri.isLt
  have owB := owner_bound dec ri
  have lfB := leaf_bound dec ri
  obtain ⟨doneG, pathG, gpc, gs, gd, gtree, gri, gow, _, gidx, _, gnode, gflag, frameG, childKeep⟩ :=
    BgsChain.loop .guard answer ri.val ow 0 leaf cg tree riB owB (by decide) lfB (guardLimit_lt _)
      ec i (cg - ec) (by omega) g (roundGuard sig ri) gHead
  have childVal : (doneG.getReg .x18, doneG.getReg .x19) = node129To128 child :=
    (childKeep rfl).1.trans ((Prod.ext
      ((gKeep .x18 (by decide)).trans (ulive .x18 (by decide)))
      ((gKeep .x19 (by decide)).trans (ulive .x19 (by decide)))).trans st.childReg)
  have childFlag : doneG.getMem 0x24d0 = topBit64 child.2.2 :=
    (childKeep rfl).2.trans ((gMem _ (by decide)).trans utop')
  let guard := BgsChain.chainOn .guard answer ri.val ow 0 leaf tree ec i (cg - ec) (roundGuard sig ri)
  have gmax := ((frameEdge frameG) _ (by decide) (by decide) (by decide)).trans ((gMem _ (by decide)).trans umax)
  have leafHead : BgsLeafHead doneG ri.val ow leaf tree guard child :=
    ⟨gpc, gs, gd, gtree, gri, gow, gidx, congrArg Prod.fst gnode, congrArg Prod.snd gnode,
      congrArg Prod.fst childVal, congrArg Prod.snd childVal, gflag, childFlag, gmax⟩
  obtain ⟨m, pathL, mpc, ms, md, mt, mri, mow, mleaf, mdep, mnode, mtop, frameL⟩ :=
    bgs_leaf answer (i + ec) leafHead riB owB lfB
  have gm := (frameEdge frameG).trans (frameEdge frameL)
  have preMem : RoundMem s m := ukeep.trans (fun a h _ _ h₀ h₁ => (gm a (by omega) h₀ h₁).trans (gMem a h₁))
  let root := loNode129 (answer (i + ec) (reqBgsLeaf ri.val ow leaf tree guard child))
  have gpReg : g.getReg .x23 = BitVec.ofNat 64 ptr := by fin_cases ri <;> rfl
  have medge : EdgeCursor m ri.val ow leaf 0 tree ptr root :=
    ⟨mpc.trans (if_pos (by omega)).symm, ms, md, mt, mri, mow, mleaf,
      frameL.sigPtr.trans (frameG.sigPtr.trans gpReg), mdep, mnode, mtop⟩
  have eMem (j : Nat) (hj : j < bgsDepth ri.val) :
      m.getMem (BitVec.ofNat 64 (0x22e0 + 8 * j)) = BitVec.ofNat 64 (e j) := by
    have a : (BitVec.ofNat 64 (0x22e0 + 8 * j)).toNat = 0x22e0 + 8 * j := Nat.mod_eq_of_lt (word_lt_small _ (by omega))
    have ne (v : Word) (hv : 0x2318 ≤ v.toNat) : BitVec.ofNat 64 (0x22e0 + 8 * j) ≠ v := by
      intro h; rw [h] at a; omega
    rw [gm _ (Or.inr (by rw [a]; omega)) (ne _ (by decide)) (ne _ (by decide)), gMem _ (ne _ (by decide))]
    exact udig j hj
  have mg := (gm _ (by decide) (by decide) (by decide)).trans ((gMem _ (by decide)).trans umax)
  have mEdges (j : Nat) (hj : j < bgsDepth ri.val) :
      sigNode128At m (BitVec.ofNat 64 (ptr + 16 * (j + 1))) = node129To128 (roundAuth sig ri j) := by
    have h := sigAddr_bounds ptr (j + 1) (by omega) (roundPtr_bound ri).2
    unfold sigNode128At
    rw [preMem.input _ h.1, preMem.input _ h.2]
    exact sigMem.edge ri j hj
  have mEdgeTops (j : Nat) (hj : j < bgsDepth ri.val) :
      m.getMem (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri.val + (j + 1)))) = topBit64 (roundAuth sig ri j).2.2 := by
    have hri := ri.isLt
    have jb : j < 6 := by omega
    have ta : (BitVec.ofNat 64 (0x2500 + 8 * (7 * ri.val + (j + 1)))).toNat = 0x2500 + 8 * (7 * ri.val + (j + 1)) :=
      Nat.mod_eq_of_lt (word_lt_small _ (by omega))
    have ne (v : Word) (hv : 0x24b8 ≤ v.toNat ∧ v.toNat ≤ 0x24d8) :
        BitVec.ofNat 64 (0x2500 + 8 * (7 * ri.val + (j + 1))) ≠ v := by
      intro eq; rw [eq] at ta; omega
    rw [preMem _ (Or.inr (Or.inr (by rw [ta]; omega)))
      (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))]
    exact sigMem.edgeTop ri j hj
  obtain ⟨ke, ce, t, keB, ceB, pathE, last, own, lastFrame⟩ :=
    edge_loop answer (i + ec + 1) ri.val ow leaf ptr tree root e (roundAuth sig ri) m medge riB owB lfB
      (roundPtr_bound ri).1 (roundPtr_bound ri).2 (fun j hj => exponent_le dec ri j hj.le) eMem mg mEdges
      mEdgeTops (bgsDepth ri.val) (Nat.le_refl _)
  have ecalls := edgeCalls_full dec ri
  have callCount : ec + 1 + edgeCalls ri.val e (bgsDepth ri.val) = if ri.val = 7 then 66 else 60 := by
    change edgeCalls ri.val e (bgsDepth ri.val) + ec = _ at ecalls
    split_ifs at * <;> omega
  have tail := ((pathG.trans pathL).trans pathE).costs rfl rfl callCount callCount
  have all := Trace.ordinary (pre.trans (unr.trans guardPath)) tail
  refine ⟨_, _, t, ?_, ?_, all,
    ⟨last.pc.trans (if_neg (Nat.lt_irrefl _)), last.src, last.dst, last.treeReg, ?_, last.riReg, last.nodeRegs, last.nodeTop⟩,
    preMem.trans (frameRound lastFrame)⟩
  · change edgeCalls ri.val e (bgsDepth ri.val) + ec = _ at ecalls
    norm_num [BgsChain.steps, BgsChain.requestSteps] at *
    split_ifs at ecalls <;> omega
  · change edgeCalls ri.val e (bgsDepth ri.val) + ec = _ at ecalls
    norm_num [BgsChain.steps, BgsChain.requestSteps] at *
    split_ifs at ecalls <;> omega
  · exact own.trans (frameL.uIdx.trans (frameG.uIdx.trans
      ((gKeep .x9 (by decide)).trans ((ulive .x9 (by decide)).trans st.owner))))

private theorem edgeOn_const6 (h : Hash) (i : Nat) (dec : HMsgDecoded) (ri : Fin 8) (hr : ri.val < 7)
    (sig : Sig) (root : Node129) (n : Nat) :
    edgeOn (fun _ => h) i (BitVec.ofNat 64 dec.treeIdx.val) ri.val (ownerOf dec ri) (dec.leafAt ri)
      (exponent dec ri) (roundAuth sig ri) root n =
    bgsVerifyClimbEdge6F h (BitVec.ofNat 64 dec.treeIdx.val) ⟨ri.val, hr⟩ (ownerOf dec ri) (dec.leafAt ri)
      (unrankCw6 (dec.cws6 ⟨ri.val, hr⟩)) (sig.bgs6 ⟨ri.val, hr⟩) root n := by
  have ne : ri.val ≠ 7 := by omega
  have depth : bgsDepth ri.val = 6 := if_neg ne
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [edgeOn, bgsVerifyClimbEdge6F, depth]
    by_cases hn : n < 6
    · rw [if_pos hn, dif_pos hn]
      dsimp only
      rw [ih, BgsChain.edgeChainOn_const .path (by decide), BgsChain.edgeChainOn_const .sibling (by decide)]
      have num : maxDepth ri.val - n = 5 - n := by unfold maxDepth; rw [depth]
      have lim : edgeLimit ri.val (5 - n) = bgsC6 ⟨5 - n, by omega⟩ := by
        unfold edgeLimit bgsCAt
        rw [if_neg ne, dif_pos (by omega : 5 - n < 7)]
      have ed : exponent dec ri (5 - n) = unrankCw6 (dec.cws6 ⟨ri.val, hr⟩) ⟨5 - n, by omega⟩ := by
        unfold exponent
        rw [dif_pos hr, dif_pos (by omega : 5 - n < 7)]
      have read : roundAuth sig ri n = (sig.bgs6 ⟨ri.val, hr⟩).edges ⟨n, hn⟩ := by
        unfold roundAuth
        rw [dif_pos hr, dif_pos hn]
      rw [num, lim, ed, read]
      rfl
    · rw [if_neg hn, dif_neg hn, ih]

private theorem edgeOn_const5 (h : Hash) (i : Nat) (dec : HMsgDecoded) (ri : Fin 8) (hr : ri.val = 7)
    (sig : Sig) (root : Node129) (n : Nat) :
    edgeOn (fun _ => h) i (BitVec.ofNat 64 dec.treeIdx.val) ri.val (ownerOf dec ri) (dec.leafAt ri)
      (exponent dec ri) (roundAuth sig ri) root n =
    bgsVerifyClimbEdge5F h (BitVec.ofNat 64 dec.treeIdx.val) (ownerOf dec ri) (dec.leafAt ri)
      (unrankCw5 dec.cw7) sig.bgs7 root n := by
  have eq : ri = 7 := Fin.ext hr
  subst ri
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [edgeOn, bgsVerifyClimbEdge5F]
    by_cases hn : n < 5
    · rw [if_pos (show n < bgsDepth (7 : Fin 8).val from hn), dif_pos hn]
      dsimp only
      rw [ih, BgsChain.edgeChainOn_const .path (by decide), BgsChain.edgeChainOn_const .sibling (by decide)]
      have num : maxDepth (7 : Fin 8).val - n = 4 - n := rfl
      have lim : edgeLimit (7 : Fin 8).val (4 - n) = bgsC5 ⟨4 - n, by omega⟩ := by
        change (if h : 4 - n < 6 then bgsC5 ⟨4 - n, h⟩ else 0) = _
        rw [dif_pos (by omega : 4 - n < 6)]
      have ed : exponent dec 7 (4 - n) = unrankCw5 dec.cw7 ⟨4 - n, by omega⟩ := by
        change (if h : 4 - n < 6 then unrankCw5 dec.cw7 ⟨4 - n, h⟩ else 0) = _
        rw [dif_pos (by omega : 4 - n < 6)]
      have read : roundAuth sig 7 n = sig.bgs7.edges ⟨n, hn⟩ := by
        change (if h : n < 5 then sig.bgs7.edges ⟨n, h⟩ else (0, 0, 0)) = _
        rw [dif_pos hn]
      rw [num, lim, ed, read]
      rfl
    · rw [if_neg (show ¬ n < bgsDepth (7 : Fin 8).val from hn), dif_neg hn, ih]

private theorem roundOn_const6 (h : Hash) (i : Nat) (dec : HMsgDecoded) (ri : Fin 8) (hr : ri.val < 7)
    (sig : Sig) (child : Node129) :
    roundOn (fun _ => h) i dec ri sig child =
    bgsVerifyRound6F h (BitVec.ofNat 64 dec.treeIdx.val) ⟨ri.val, hr⟩ (ownerOf dec ri) (dec.leafAt ri)
      (dec.cws6 ⟨ri.val, hr⟩) (sig.bgs6 ⟨ri.val, hr⟩) child := by
  have ne : ri.val ≠ 7 := by omega
  unfold roundOn bgsVerifyRound6F
  dsimp only
  rw [edgeOn_const6 h _ dec ri hr, BgsChain.guardChainOn_const]
  have g : guardLimit ri.val = 11 := by unfold guardLimit; rw [show bgsDepth ri.val = 6 from if_neg ne]; unfold bgsCAt; rw [if_neg ne]; rfl
  have ed : exponent dec ri (bgsDepth ri.val) = unrankCw6 (dec.cws6 ⟨ri.val, hr⟩) ⟨6, by decide⟩ := by
    rw [show bgsDepth ri.val = 6 from if_neg ne]
    unfold exponent
    rw [dif_pos hr, dif_pos (by decide : 6 < 7)]
  have rd : roundGuard sig ri = (sig.bgs6 ⟨ri.val, hr⟩).guard := dif_pos hr
  rw [g, ed, rd, show bgsDepth ri.val = 6 from if_neg ne]

private theorem roundOn_const5 (h : Hash) (i : Nat) (dec : HMsgDecoded) (sig : Sig) (child : Node129) :
    roundOn (fun _ => h) i dec 7 sig child =
    bgsVerifyRound5F h (BitVec.ofNat 64 dec.treeIdx.val) (dec.leaves6 6).val dec.leaf7.val dec.cw7 sig.bgs7 child := by
  unfold roundOn bgsVerifyRound5F
  dsimp only
  rw [edgeOn_const5 h _ dec 7 rfl, BgsChain.guardChainOn_const]
  rfl

def roundsCalls (n : Nat) : Nat := if n = 0 then 0 else 66 + 60 * (n - 1)

def roundsOn (answer : Tape) (i : Nat) (dec : HMsgDecoded) (sig : Sig) : Nat → Node129
  | 0 => (0, 0, 0)
  | n + 1 =>
    let child := roundsOn answer i dec sig n
    if hn : n < 8 then roundOn answer (i + roundsCalls n) dec ⟨7 - n, by omega⟩ sig child else child

theorem roundsOn_const (h : Hash) (i : Nat) (dec : HMsgDecoded) (sig : Sig) (n : Nat) :
    roundsOn (fun _ => h) i dec sig n = bgsVerifyRoundsF h dec sig.bgs6 sig.bgs7 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [roundsOn, bgsVerifyRoundsF]
    by_cases hn : n < 8
    · rw [dif_pos hn, ih]
      by_cases zero : n = 0
      · subst n
        rw [dif_pos rfl]
        exact roundOn_const5 h _ dec sig _
      · rw [dif_neg zero, dif_pos hn]
        let ri : Fin 8 := ⟨7 - n, by omega⟩
        rw [roundOn_const6 h _ dec ri (by dsimp [ri]; omega)]
        have hr : ri.val < 7 := by dsimp [ri]; omega
        have leaf : dec.leafAt ri = (dec.leaves6 ⟨ri.val, hr⟩).val := dif_pos hr
        have prior : dec.leafAt ⟨ri.val - 1, by have := ri.isLt; omega⟩ =
            (dec.leaves6 ⟨ri.val - 1, by omega⟩).val := dif_pos (by omega : ri.val - 1 < 7)
        dsimp only
        rw [leaf]
        unfold ownerOf
        change bgsVerifyRound6F _ _ (⟨ri.val, hr⟩ : Fin 7) _ _ _ _ _ =
          bgsVerifyRound6F _ _ (⟨ri.val, hr⟩ : Fin 7) _ _ _ _ _
        by_cases h : ri.val = 0
        · rw [if_pos h, dif_pos h]
        · rw [if_neg h, dif_neg h, prior]
    · rw [dif_neg hn, dif_neg (by omega : n ≠ 0), dif_neg hn, ih]

shrincs_block roundBranch := symRunAux {} (Images.verifyCode.drop 570) 0x18e8 1 SymState.init
shrincs_block nextRound := pathRun {} image 0x1318 3 0x18ec SymState.init

structure RoundsCursor (s : MachineState) (dec : HMsgDecoded) (n : Nat) (node : Node129) : Prop where
  pc : s.pc = if n < 8 then 0x1318 else 0x18f4
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  tree : s.getReg .x8 = BitVec.ofNat 64 dec.treeIdx.val
  owner : s.getReg .x9 = BitVec.ofNat 64 dec.uIdx.val
  roundReg : s.getReg .x20 = BitVec.ofNat 64 (7 - n)
  nodeRegs : (s.getReg .x18, s.getReg .x19) = node129To128 node
  nodeTop : s.getMem 0x24d0 = topBit64 node.2.2

private theorem roundExit {s : MachineState} {dec : HMsgDecoded} {ri : Fin 8} {node : Node129}
    (st : RoundDone s dec ri node) (n : Nat) (hn : n < 8) (eq : ri.val = 7 - n) :
    ∃ k t, k ≤ 3 ∧ Steps image s k k t ∧ RoundsCursor t dec (n + 1) node ∧ ∀ a, t.getMem a = s.getMem a := by
  let b := roundBranch.res.toState s
  have br : Steps image s 1 1 b := block_steps roundBranch
    (codeAt_drop image 0x18e8 570 rfl (by decide)) trivial (init_entry s st.pc)
  have pc : b.pc = if ri.val = 0 then 0x18f4 else 0x18ec := by
    change (if s.getReg .x20 == 0 then (0x18f4 : Word) else 0x18ec) = _
    rw [st.roundReg]
    by_cases h : ri.val = 0
    · rw [h]; rfl
    · have ne := ofNat64_ne (word_lt_small _ (by have := ri.isLt; omega)) (by decide : 0 < 2 ^ 64) h
      simp [h, ne]
  by_cases done : ri.val = 0
  · refine ⟨1, b, by decide, br, ⟨(pc.trans (if_pos done)).trans (if_neg (by omega)).symm,
      st.src, st.dst, st.tree, st.owner, ?_, st.nodeRegs, st.nodeTop⟩, fun _ => rfl⟩
    rw [show b.getReg .x20 = _ from st.roundReg, show 7 - (n + 1) = ri.val by omega]
  · let t := nextRound.res.toState b
    have tail : Steps image b 2 2 t := path_steps nextRound trivial (init_entry b (pc.trans (if_neg done)))
    refine ⟨3, t, by decide, br.trans tail, ⟨(if_pos (by omega : n + 1 < 8)).symm,
      st.src, st.dst, st.tree, st.owner, ?_, st.nodeRegs, st.nodeTop⟩, fun _ => rfl⟩
    change s.getReg .x20 + (0xffffffffffffffff#64 : Word) = _
    have he : BitVec.ofNat 64 (7 - (n + 1)) + BitVec.ofNat 64 1 = BitVec.ofNat 64 ri.val := by
      rw [ofNat64_add, show 7 - (n + 1) + 1 = ri.val by omega]
    rw [st.roundReg, ← he, BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64) = 0#64 from rfl, BitVec.add_zero]

theorem rounds_run (answer : Tape) (i : Nat) (dec : HMsgDecoded) (sig : Sig)
    {s : MachineState} (st : RoundsCursor s dec 0 (0, 0, 0))
    (leaves : ∀ j : Fin 8, s.getMem (BitVec.ofNat 64 (0x2260 + 8 * j.val)) = BitVec.ofNat 64 (dec.leafAt j))
    (codewords : ∀ j : Fin 8, s.getMem (BitVec.ofNat 64 (0x22a0 + 8 * j.val)) = BitVec.ofNat 64 (codewordAt dec j))
    (sigMem : RoundSigMemory s sig) (n : Nat) (hn : n ≤ 8) :
    ∃ k c t, k ≤ 5003 * n ∧ c ≤ 15003 * n ∧ Trace image answer i s k c (roundsCalls n) (roundsCalls n) t ∧
      RoundsCursor t dec n (roundsOn answer i dec sig n) ∧ RoundMem s t := by
  induction n with
  | zero => exact ⟨0, 0, s, Nat.zero_le _, Nat.zero_le _, .empty _ _, st, fun _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    have hn' : n < 8 := by omega
    let ri : Fin 8 := ⟨7 - n, by omega⟩
    obtain ⟨kp, cp, p, kpb, cpb, before, head, frame⟩ := ih (by omega)
    have wordFrame (a : Nat) (ha : 0x2260 ≤ a ∧ a < 0x22e0) :
        p.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
      have ad : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (word_lt_small _ (by omega))
      have ne (v : Word) (hv : 0x22e0 ≤ v.toNat) : BitVec.ofNat 64 a ≠ v := by intro h; rw [h] at ad; omega
      exact frame _ (Or.inr (Or.inl (ad.symm ▸ ha))) (ne _ (by decide)) (ne _ (by decide))
        (ne _ (by decide)) (ne _ (by decide))
    have rh : RoundHead p dec ri (roundsOn answer i dec sig n) :=
      ⟨head.pc.trans (if_pos hn'), head.src, head.dst, head.tree, head.owner, head.roundReg, head.nodeRegs,
        head.nodeTop,
        fun j => (wordFrame _ (by have := j.isLt; omega)).trans (leaves j),
        fun j => (wordFrame _ (by have := j.isLt; omega)).trans (codewords j)⟩
    have rs : RoundSigMemory p sig := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j
        have ha := sigAddr_bounds (roundPtr j) 0 (by decide) (roundPtr_bound j).2
        unfold sigNode128At
        rw [show BitVec.ofNat 64 (roundPtr j) = BitVec.ofNat 64 (roundPtr j + 16 * 0) by simp,
          frame.input _ ha.1, frame.input _ ha.2]
        exact sigMem.guard j
      · intro j d hd
        have ha := sigAddr_bounds (roundPtr j) (d + 1) (by have := (depth_bounds j.val).2; omega) (roundPtr_bound j).2
        unfold sigNode128At
        rw [frame.input _ ha.1, frame.input _ ha.2]
        exact sigMem.edge j d hd
      · intro j
        have hj := j.isLt
        have ta : (BitVec.ofNat 64 (0x2500 + 8 * (7 * j.val))).toNat = 0x2500 + 8 * (7 * j.val) :=
          Nat.mod_eq_of_lt (word_lt_small _ (by omega))
        have ne (v : Word) (hv : 0x24b8 ≤ v.toNat ∧ v.toNat ≤ 0x24d8) :
            BitVec.ofNat 64 (0x2500 + 8 * (7 * j.val)) ≠ v := by
          intro eq; rw [eq] at ta; omega
        rw [frame _ (Or.inr (Or.inr (by rw [ta]; omega)))
          (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))]
        exact sigMem.guardTop j
      · intro j d hd
        have hj := j.isLt
        have db := (depth_bounds j.val).2
        have ta : (BitVec.ofNat 64 (0x2500 + 8 * (7 * j.val + (d + 1)))).toNat =
            0x2500 + 8 * (7 * j.val + (d + 1)) := Nat.mod_eq_of_lt (word_lt_small _ (by omega))
        have ne (v : Word) (hv : 0x24b8 ≤ v.toNat ∧ v.toNat ≤ 0x24d8) :
            BitVec.ofNat 64 (0x2500 + 8 * (7 * j.val + (d + 1))) ≠ v := by
          intro eq; rw [eq] at ta; omega
        rw [frame _ (Or.inr (Or.inr (by rw [ta]; omega)))
          (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))]
        exact sigMem.edgeTop j d hd
    obtain ⟨k, c, t, kh, ch, trace, done, keep⟩ := round_run answer (i + roundsCalls n) rh sig rs
    obtain ⟨kx, u, kb, tail, next, mem⟩ := roundExit done n hn' rfl
    have calls : roundsCalls n + (if ri.val = 7 then 66 else 60) = roundsCalls (n + 1) := by
      unfold roundsCalls
      dsimp [ri]
      split_ifs <;> omega
    refine ⟨_, _, u, by omega, by omega, (before.trans (trace.trans (.ofSteps tail))).costs rfl rfl ?_ ?_,
      ?_, frame.trans (keep.trans (fun a _ _ _ _ _ => mem a))⟩
    · exact calls
    · exact calls
    · rw [roundsOn, dif_pos hn']
      exact next

def topFrame (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ 0x2260 ≤ a.toNat → t.getMem a = s.getMem a

private theorem topFrame.trans {s t u : MachineState} (first : topFrame s t) (last : topFrame t u) : topFrame s u :=
  fun a h => (last a h).trans (first a h)

shrincs_block topStart := pathRun {} image 0x1918 10 0x18f4 (pin SymState.init .x3 0x2200)
shrincs_block topRead := symRunAux {} (Images.verifyCode.drop 582) 0x1918 11 hashBases
shrincs_block topEven := pathRun {} image 0 13 0x1944 hashBases
shrincs_block topOdd := pathRun {} image 0 12 0x1958 hashBases
shrincs_block topAnswer := pathRun {} image 0x1994 5 0x1984 (pin SymState.init .x3 0x2200)
shrincs_block topBranch := symRunAux {} (Images.verifyCode.drop 613) 0x1994 1 SymState.init
shrincs_block topAdvance := pathRun {} image 0x1918 3 0x1998 SymState.init
shrincs_block htStart := pathRun {} image 0x19b0 5 0x19a0 (pin SymState.init .x3 0x2200)

structure TopHead (s : MachineState) (tree : Word) (level index ptr : Nat) (node : Node) : Prop where
  pc : s.pc = 0x1918
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x8 = tree
  lvlReg : s.getReg .x20 = BitVec.ofNat 64 level
  idxReg : s.getReg .x21 = BitVec.ofNat 64 index
  ptrReg : s.getReg .x22 = BitVec.ofNat 64 ptr
  nodeRegs : (s.getReg .x18, s.getReg .x19) = node

private def topResult (even : Bool) : Result := if even then topEven.res else topOdd.res

private def topQuery (tree : Word) (level index : Nat) (node sibling : Node) : Query :=
  reqBgsTopMerge level (index / 2) tree
    (if index % 2 = 0 then node else sibling) (if index % 2 = 0 then sibling else node)

private theorem halfWord (idx : Nat) (hi : idx < 32) :
    BitVec.ofNat 64 idx >>> (1 : Nat) = BitVec.ofNat 64 (idx / 2) := by
  apply BitVec.eq_of_toNat_eq
  have one : idx < 2 ^ 64 := by omega
  have half : idx / 2 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt half,
    Nat.shiftRight_eq_div_pow]

private theorem parityWord (idx : Nat) (hi : idx < 32) :
    BitVec.ofNat 64 idx &&& 1#64 = BitVec.ofNat 64 (idx % 2) := by
  apply BitVec.eq_of_toNat_eq
  have one : idx < 2 ^ 64 := by omega
  have rem : idx % 2 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt rem]
  change idx &&& (2 ^ 1 - 1) = idx % 2
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem top_header (level parent : Nat) (hl : level < 4) (hp : parent < 16) :
    (20 : Word) ||| (BitVec.ofNat 64 level <<< 8) ||| (BitVec.ofNat 64 parent <<< 12) =
      w0BgsTopMerge level parent := by
  change (BitVec.ofNat 64 20 ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0BgsTopMerge
  rw [Nat.mod_eq_of_lt (by omega : level < 16), Nat.mod_eq_of_lt (by omega : parent < 64)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private theorem top_read_pc {s : MachineState} {tree : Word} {level index ptr : Nat} {n : Node}
    (st : TopHead s tree level index ptr n) (hi : index < 32) :
    (topRead.res.toState s).pc = if index % 2 = 0 then 0x1944 else 0x1958 := by
  change (if (s.getReg .x21 &&& 1#64) != 0#64 then (0x1958 : Word) else 0x1944) = _
  rw [st.idxReg, parityWord _ hi]
  have rem : index % 2 = 0 ∨ index % 2 = 1 := by omega
  rcases rem with rem | rem <;> simp [rem]

private theorem top_obl {s : MachineState} {tree : Word} {level index ptr : Nat} {n : Node}
    (st : TopHead s tree level index ptr n) (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    topRead.res.obligs s := by
  have size : MEMORY_BYTES = 16777216 := rfl
  simp only [topRead.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
  change accessValid (s.getReg .x22 + BitVec.ofNat 64 8) 8 = true ∧ accessValid (s.getReg .x22) 8 = true
  rw [st.ptrReg, ofNat64_add]
  exact ⟨validDword _ (by omega) (by omega), validDword _ (by omega) align⟩

private theorem top_packet {s : MachineState} {tree : Word} {level index ptr : Nat} {n : Node}
    (st : TopHead s tree level index ptr n) (hl : level < 4) (hi : index < 32) :
    let b := topRead.res.toState s
    let call := (topResult (decide (index % 2 = 0))).toState b
    hashInput call = topQuery tree level index n (nodeAt s (BitVec.ofNat 64 ptr)) := by
  intro b call
  let sib := nodeAt s (BitVec.ofNat 64 ptr)
  have hdr : b.getMem 0x2000 = w0BgsTopMerge level (index / 2) := by
    change (s.getReg .x20 <<< 8) ||| (20 : Word) ||| ((s.getReg .x21 >>> (1 : Nat)) <<< 12) = _
    rw [BitVec.or_comm (s.getReg .x20 <<< 8) (20 : Word)]
    rw [st.lvlReg, st.idxReg, halfWord _ hi, top_header _ _ hl (by omega)]
  have l : b.getReg .x28 = sib.1 := by change s.getMem (s.getReg .x22) = _; rw [st.ptrReg]; rfl
  have r : b.getReg .x29 = sib.2 := by change s.getMem (s.getReg .x22 + 8) = _; rw [st.ptrReg]; rfl
  have lo : b.getReg .x18 = n.1 := congrArg Prod.fst st.nodeRegs
  have high : b.getReg .x19 = n.2 := congrArg Prod.snd st.nodeRegs
  by_cases even : index % 2 = 0
  · have eq : call = topEven.res.toState b := by simp only [call, topResult, even, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    rw [eq, hashInput_block1 _ rfl rfl]
    change qBlock1 (b.getMem 0x2000) (b.getMem 0x2008) (b.getReg .x18) (b.getReg .x19)
      (b.getReg .x28) (b.getReg .x29) 0#64 0#64 = _
    rw [hdr, show b.getMem 0x2008 = tree from st.treeReg, l, r, lo, high]
    simp only [topQuery, if_pos even, reqBgsTopMerge]
    rfl
  · have eq : call = topOdd.res.toState b := by simp only [call, topResult, even, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    rw [eq, hashInput_block1 _ rfl rfl]
    change qBlock1 (b.getMem 0x2000) (b.getMem 0x2008) (b.getReg .x28) (b.getReg .x29)
      (b.getReg .x18) (b.getReg .x19) 0#64 0#64 = _
    rw [hdr, show b.getMem 0x2008 = tree from st.treeReg, l, r, lo, high]
    simp only [topQuery, if_neg even, reqBgsTopMerge]
    rfl

private def topLive (r : Reg) : Prop := r = .x8 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22

private structure TopCall (s t : MachineState) (q : Query) : Prop where
  pc : t.pc = 0x1980
  ecall : fetch image t = some (.base .ECALL)
  service : t.getReg .x5 = 0
  src : t.getReg .x10 = 0x2000
  length : t.getReg .x11 = 64
  dst : t.getReg .x12 = 0x2200
  packet : hashInput t = q
  srcReg : t.getReg .x31 = 0x2000
  dstReg : t.getReg .x3 = 0x2200
  regs : ∀ r, topLive r → t.getReg r = s.getReg r
  mem : topFrame s t

private theorem prepare_top {s : MachineState} {tree : Word} {level index ptr : Nat} {node : Node}
    (st : TopHead s tree level index ptr node)
    (hl : level < 4) (hi : index < 32) (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    ∃ k t, k ≤ 23 ∧ Steps image s k k t ∧
      TopCall s t (topQuery tree level index node (nodeAt s (BitVec.ofNat 64 ptr))) := by
  let b := topRead.res.toState s
  let call := (topResult (decide (index % 2 = 0))).toState b
  have read : Steps image s 11 11 b := block_steps topRead
    (codeAt_drop image 0x1918 582 rfl (by decide)) (top_obl st align bound)
    (hashBases_entry s _ st.pc st.src st.dst)
  have parity := top_read_pc st hi
  have go : ∃ k, k ≤ 11 ∧ Steps image b k k call := by
    by_cases h : index % 2 = 0
    · have eq : call = topEven.res.toState b := by simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      rw [eq]
      exact ⟨11, by decide, path_steps topEven trivial (hashBases_entry b _ (parity.trans (if_pos h)) rfl rfl)⟩
    · have eq : call = topOdd.res.toState b := by simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      rw [eq]
      exact ⟨10, by decide, path_steps topOdd trivial (hashBases_entry b _ (parity.trans (if_neg h)) rfl rfl)⟩
  have callPc : call.pc = 0x1980 := by
    by_cases h : index % 2 = 0 <;> simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have ec : fetch image call = some (.base .ECALL) :=
    (show fetch image call = fetch image (initialMachine.setPC call.pc) from rfl).trans
      (callPc.symm ▸ (rfl : fetch image (initialMachine.setPC 0x1980) = some (.base .ECALL)))
  have service : call.getReg .x5 = 0 := by
    by_cases h : index % 2 = 0 <;> simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have srcArg : call.getReg .x10 = 0x2000 := by
    by_cases h : index % 2 = 0 <;> simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have lenArg : call.getReg .x11 = 64 := by
    by_cases h : index % 2 = 0 <;> simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have dstArg : call.getReg .x12 = 0x2200 := by
    by_cases h : index % 2 = 0 <;> simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  obtain ⟨k, hk, path⟩ := go
  refine ⟨_, call, by omega, read.trans path, ⟨callPc, ec, service, srcArg, lenArg, dstArg, top_packet st hl hi,
    ?_, ?_, ?_, ?_⟩⟩
  · by_cases h : index % 2 = 0 <;>
      simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  · by_cases h : index % 2 = 0 <;>
      simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  · intro r hr
    unfold topLive at hr
    by_cases h : index % 2 = 0 <;>
      simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;>
      rcases hr with h | h | h | h <;> subst r <;> rfl
  · intro a ha
    have low : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat := by omega
    have callMem : call.getMem a = b.getMem a := by
      by_cases even : index % 2 = 0
      · simpa only [call, topResult, even, decide_true, if_true] using
          result_frame_outside_constants topEven.res b 0x2000 0x2040 a low (by decide)
      · simpa only [call, topResult, even, decide_false, Bool.false_eq_true, if_false] using
          result_frame_outside_constants topOdd.res b 0x2000 0x2040 a low (by decide)
    exact callMem.trans (result_frame_outside_constants topRead.res s 0x2000 0x2040 a low (by decide))

theorem top_step (answer : Tape) (i : Nat) {s : MachineState} {tree : Word}
    {level index ptr : Nat} {node : Node} (st : TopHead s tree level index ptr node)
    (hl : level < 4) (hi : index < 32) (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    let q := topQuery tree level index node (nodeAt s (BitVec.ofNat 64 ptr))
    ∃ k c t, k ≤ 33 ∧ c ≤ 162 ∧ Trace image answer i s k c 1 1 t ∧
      (if level = 0 then t.pc = 0x19a0 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
          t.getReg .x8 = tree ∧ (t.getReg .x18, t.getReg .x19) = loNode (answer i q)
       else TopHead t tree (level - 1) (index / 2) (ptr + 16) (loNode (answer i q))) ∧
      topFrame s t := by
  intro q
  obtain ⟨k, call, hk, pre, ready⟩ := prepare_top st hl hi align bound
  let after := writeHash call (answer i q)
  let m := topAnswer.res.toState after
  let t := topBranch.res.toState m
  have hashPath : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash ready.ecall ready.service (hashArguments_fixed call ready.src ready.length ready.dst)
      ready.packet (by change 0 < 6; decide)
  have topDst : after.getReg .x3 = 0x2200 := (writeHash_reg call _ _).trans ready.dstReg
  have reload : Steps image after 4 4 m := path_steps topAnswer trivial (pin_entry (init_entry after (by
    change call.pc + 4 = _
    rw [ready.pc]
    rfl)) topDst)
  have cond : Steps image m 1 1 t := block_steps topBranch
    (codeAt_drop image 0x1994 613 rfl (by decide)) trivial (init_entry m rfl)
  have frame : topFrame s t := by
    intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_outside call _ a 0x2200 ready.dst (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat
      omega)]
    exact ready.mem a ha
  have cr (r : Reg) (invariant : topLive r) : after.getReg r = s.getReg r :=
    (writeHash_reg call _ _).trans (ready.regs r invariant)
  have tSrc : t.getReg .x31 = 0x2000 := (writeHash_reg call (answer i q) .x31).trans ready.srcReg
  have tDst : t.getReg .x3 = 0x2200 := rfl
  have tTree : t.getReg .x8 = tree := (cr .x8 (by unfold topLive; decide)).trans st.treeReg
  have tIdx : t.getReg .x21 = BitVec.ofNat 64 (index / 2) := by
    change after.getReg .x21 >>> (1 : Nat) = _
    rw [cr .x21 (by unfold topLive; decide), st.idxReg, halfWord index hi]
  have tPtr : t.getReg .x22 = BitVec.ofNat 64 (ptr + 16) := by
    change after.getReg .x22 + BitVec.ofNat 64 16 = _
    rw [cr .x22 (by unfold topLive; decide), st.ptrReg, ofNat64_add]
  have tLevel : t.getReg .x20 = BitVec.ofNat 64 level := (cr .x20 (by unfold topLive; decide)).trans st.lvlReg
  have tNode : (t.getReg .x18, t.getReg .x19) = loNode (answer i q) := by
    change (after.getMem 0x2200, after.getMem 0x2208) = _
    rw [writeHash_words call (answer i q) 0x2200 ready.dst 0x2200,
      writeHash_words call (answer i q) 0x2200 ready.dst 0x2208]
    rfl
  have tPC : t.pc = if level = 0 then 0x19a0 else 0x1998 := by
    change (if m.getReg .x20 == 0 then (0x19a0 : Word) else 0x1998) = _
    rw [show m.getReg .x20 = _ from tLevel]
    by_cases h : level = 0
    · simp [h]
    · have ne : BitVec.ofNat 64 level ≠ 0#64 := ofNat64_ne (by omega) (by decide) h
      simp [h, ne]
  have path := Trace.ordinary pre (hashPath.trans (.ofSteps (reload.trans cond)))
  by_cases done : level = 0
  · simp only [if_pos done]
    exact ⟨_, _, t, by omega, by omega, path, ⟨tPC.trans (if_pos done), tSrc, tDst, tTree, tNode⟩, frame⟩
  · simp only [if_neg done]
    let u := topAdvance.res.toState t
    have tail : Steps image t 2 2 u := path_steps topAdvance trivial (init_entry t (tPC.trans (if_neg done)))
    refine ⟨_, _, u, by omega, by omega, path.trans (.ofSteps tail),
      ⟨rfl, tSrc, tDst, tTree, ?_, tIdx, tPtr, tNode⟩, fun a ha => frame a ha⟩
    change t.getReg .x20 + (0xffffffffffffffff#64 : Word) = _
    have pre : BitVec.ofNat 64 (level - 1) + 1#64 = BitVec.ofNat 64 level := by
      rw [ofNat64_add, show level - 1 + 1 = level by omega]
    rw [tLevel, ← pre, BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64) = 0#64 from rfl, BitVec.add_zero]

def topOn (answer : Tape) (i : Nat) (tree : Word) (owner : Nat) (path : Fin 4 → Node)
    (root : Node) : Nat → Node
  | 0 => root
  | n + 1 =>
    let cur := topOn answer i tree owner path root n
    if hn : n < 4 then
      loNode (answer (i + n) (topQuery tree (3 - n) (owner / 2 ^ n) cur (path ⟨n, hn⟩)))
    else cur

theorem topOn_const (h : Hash) (i : Nat) (tree : Word) (owner : Nat) (path : Fin 4 → Node)
    (root : Node) (n : Nat) :
    topOn (fun _ => h) i tree owner path root n =
      bgsVerifyTopClimbF h tree owner path root n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [topOn, bgsVerifyTopClimbF]
    by_cases hn : n < 4
    · rw [dif_pos hn, dif_pos hn]
      dsimp only
      rw [ih]
      rfl
    · rw [dif_neg hn, dif_neg hn, ih]

private theorem top_loop (answer : Tape) (i : Nat) (tree : Word) (owner : Nat)
    (auth : Fin 4 → Node) (root : Node) {s : MachineState}
    (st : TopHead s tree 3 owner 0x90 root) (oo : owner < 32)
    (memAuth : ∀ j : Fin 4, nodeAt s (BitVec.ofNat 64 (0x90 + 16 * j.val)) = auth j)
    (n : Nat) (hn : n ≤ 4) :
    let nd := topOn answer i tree owner auth root n
    ∃ k c t, k ≤ 33 * n ∧ c ≤ 162 * n ∧ Trace image answer i s k c n n t ∧
      (if n < 4 then TopHead t tree (3 - n) (owner / 2 ^ n) (0x90 + 16 * n) nd
       else t.pc = 0x19a0 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
           t.getReg .x8 = tree ∧ (t.getReg .x18, t.getReg .x19) = nd) ∧ topFrame s t := by
  intro nd
  induction n with
  | zero =>
    exact ⟨0, 0, s, by decide, by decide, .empty _ _,
      by simpa only [if_pos (by decide : 0 < 4), pow_zero, Nat.div_one, Nat.mul_zero,
        Nat.add_zero, nd, topOn] using st, fun _ _ => rfl⟩
  | succ n ih =>
    have hn' : n < 4 := by omega
    obtain ⟨kp, cp, p, kpb, cpb, before, head, frame⟩ := ih (by omega)
    rw [if_pos hn'] at head
    let a := BitVec.ofNat 64 (0x90 + 16 * n)
    have hLo : a.toNat < 0x2000 := by
      change (BitVec.ofNat 64 (0x90 + 16 * n)).toNat < _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hHi : (a + 8).toNat < 0x2000 := by
      change (BitVec.ofNat 64 (0x90 + 16 * n) + BitVec.ofNat 64 8).toNat < _
      rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨k, c, t, hk, hc, path, next, keep⟩ :=
      top_step answer (i + n) head (by omega) ((Nat.div_le_self _ _).trans_lt oo) (by omega) (by omega)
    have value : nodeAt p a = auth ⟨n, hn'⟩ :=
      (Prod.ext (frame a (Or.inl hLo)) (frame (a + 8) (Or.inl hHi))).trans (memAuth ⟨n, hn'⟩)
    have merge : nd = loNode (answer (i + n)
        (topQuery tree (3 - n) (owner / 2 ^ n) (topOn answer i tree owner auth root n) (nodeAt p a))) := by
      change topOn answer i tree owner auth root (n + 1) = _
      rw [topOn, dif_pos hn', value]
    refine ⟨_, _, t, by omega, by omega, (before.trans path).costs rfl rfl (by omega) (by omega),
      ?_, frame.trans keep⟩
    rw [merge]
    by_cases done : 3 - n = 0
    · rw [if_neg (by omega : ¬ n + 1 < 4)]
      rwa [if_pos done] at next
    · rw [if_pos (by omega : n + 1 < 4)]
      rw [if_neg done, show 3 - n - 1 = 3 - (n + 1) by omega,
        show (owner / 2 ^ n) / 2 = owner / 2 ^ (n + 1) by rw [Nat.div_div_eq_div_mul, pow_succ],
        show 0x90 + 16 * n + 16 = 0x90 + 16 * (n + 1) by omega] at next
      exact next

private theorem root128_eq (root : Node129) :
    ((root.2.1.zeroExtend 64 <<< (1 : Nat)) >>> (1 : Nat)) |||
      ((topBit64 root.2.2 &&& 1#64) <<< (63 : Nat)) = (node129RootTo128 root).2 := by
  have h1 : (root.2.1.zeroExtend 64 <<< (1 : Nat)) >>> (1 : Nat) = root.2.1.zeroExtend 64 := by
    rw [word_lo63_shift]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show i < 64 by omega,
      decide_true, Bool.true_and, Nat.zero_add]
  have h2 : topBit64 root.2.2 &&& 1#64 = BitVec.ofNat 64 (root.2.2.val % 2) := by
    unfold topBit64
    exact mask_one root.2.2.val (lt_trans root.2.2.isLt (by decide))
  rw [h1, h2]
  rfl

theorem top_run (answer : Tape) (i : Nat) (dec : HMsgDecoded) {s : MachineState} {root : Node129}
    (st : RoundsCursor s dec 8 root) (auth : Fin 4 → Node)
    (memAuth : ∀ j : Fin 4, nodeAt s (BitVec.ofNat 64 (0x90 + 16 * j.val)) = auth j) :
    ∃ k c t, k ≤ 174 ∧ c ≤ 819 ∧ Trace image answer i s k c 4 4 t ∧
      t.pc = 0x19b0 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      t.getReg .x8 = 0 ∧ t.getReg .x9 = BitVec.ofNat 64 dec.treeIdx.val ∧
      nodeAt t 0x2240 = topOn answer i (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val auth (node129RootTo128 root) 4 ∧
      topFrame s t := by
  let p := topStart.res.toState s
  have obl : topStart.res.obligs s := by
    simp only [topStart.res, Result.obligs, Oblig.all]
  have prep : Steps image s 9 9 p := path_steps topStart obl (pin_entry (init_entry s st.pc) st.dst)
  have pNode : (p.getReg .x18, p.getReg .x19) = node129RootTo128 root := by
    have p18 : s.getReg .x18 = (node129RootTo128 root).1 := congrArg Prod.fst st.nodeRegs
    have p19 : s.getReg .x19 = root.2.1.zeroExtend 64 := congrArg Prod.snd st.nodeRegs
    change (s.getReg .x18, ((s.getReg .x19 <<< (1 : Nat)) >>> (1 : Nat)) ||| ((s.getMem 0x24d0 &&& 1#64) <<< (63 : Nat))) = _
    rw [p19, st.nodeTop, root128_eq root]
    exact Prod.ext p18 rfl
  have head : TopHead p (BitVec.ofNat 64 dec.treeIdx.val) 3 dec.uIdx.val 0x90 (node129RootTo128 root) :=
    ⟨rfl, st.src, rfl, st.tree, rfl, st.owner, rfl, pNode⟩
  obtain ⟨k, c, u, hk, hc, path, ready, keep⟩ :=
    top_loop answer i (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val auth (node129RootTo128 root) head (dec.uIdx.isLt.trans (by decide))
      memAuth 4 (by decide)
  obtain ⟨pc, src, dst, tree, node⟩ := (show _ from ready)
  let t := htStart.res.toState u
  have tail : Steps image u 4 4 t := path_steps htStart trivial (pin_entry (init_entry u pc) dst)
  refine ⟨_, _, t, by omega, by omega, Trace.ordinary prep (path.trans (.ofSteps tail)),
    rfl, src, rfl, rfl, tree, node, ?_⟩
  intro a ha
  rw [result_frame_outside_constants htStart.res u 0x2240 0x2250 a (by omega) (by decide), keep a ha]
  rfl

end ShrincsGolfCandidate.V3.VerifyBgs
