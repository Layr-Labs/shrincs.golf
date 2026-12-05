import ShrincsGolfCandidate.V3.VerifyClimb
import ShrincsGolfCandidate.V3.VerifyUnrank

namespace ShrincsGolfCandidate.V3.VerifyBgs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests BgsCode Spec VerifyClimb VerifyUnrank

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

/-! ### Reusable Dense Wide-Bit Unpacking Lemmas -/

def widePrefix {n : Nat} (isWide : Fin n → Bool) (m : Nat) : Nat :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m), if isWide k then 1 else 0

theorem widePrefix_zero {n : Nat} (isWide : Fin n → Bool) : widePrefix isWide 0 = 0 := by
  simp [widePrefix]

theorem widePrefix_full {n : Nat} (isWide : Fin n → Bool) :
    widePrefix isWide n = wideTotal isWide := by
  unfold widePrefix wideTotal
  congr 1
  ext k
  simp

theorem widePrefix_rank {n : Nat} (isWide : Fin n → Bool) (i : Fin n) :
    widePrefix isWide i.val = wideRank isWide i := rfl

theorem widePrefix_succ {n : Nat} (isWide : Fin n → Bool) (i : Fin n) :
    widePrefix isWide (i.val + 1) = widePrefix isWide i.val + if isWide i then 1 else 0 := by
  unfold widePrefix
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n => k.val < i.val)) {i} := by
    simp [Finset.disjoint_singleton_right]
  have hunion : Finset.univ.filter (fun k : Fin n => k.val < i.val + 1) =
      Finset.univ.filter (fun k : Fin n => k.val < i.val) ∪ {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · intro h
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext heq)
    · rintro (hlt | rfl) <;> omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]

theorem widePrefix_le {n : Nat} (isWide : Fin n → Bool) (m : Nat) :
    widePrefix isWide m ≤ wideTotal isWide := by
  unfold widePrefix wideTotal
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem word_shr_add (w : Word) (a b : Nat) : (w >>> a) >>> b = w >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]

theorem zeroExtend_shr_bit0 {cap : Nat} (hcap : cap ≤ 64) (hi : BitVec cap) (k : Nat) :
    (hi.zeroExtend 64 >>> k) &&& 1#64 = topBit64 (hi.extractLsb' k 1) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : hi.toNat < 2 ^ 64 := lt_of_lt_of_le hi.isLt (Nat.pow_le_pow_right (by decide) hcap)
  unfold topBit64
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
  change (hi.toNat / 2 ^ k) &&& (2 ^ 1 - 1) = (BitVec.ofNat 64 (hi.extractLsb' k 1).toNat).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, pow_one,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 2)) (by decide : 2 < 2 ^ 64))]

theorem zeroExtend_shr_eq_zero_iff {cap : Nat} (hcap : cap ≤ 64) (hi : BitVec cap) (k : Nat) :
    hi.zeroExtend 64 >>> k = 0#64 ↔ hi.toNat < 2 ^ k := by
  have hlt : hi.toNat < 2 ^ 64 := lt_of_lt_of_le hi.isLt (Nat.pow_le_pow_right (by decide) hcap)
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt,
      Nat.shiftRight_eq_div_pow] at ht
    change hi.toNat / 2 ^ k = 0 at ht
    by_contra hge
    have : 1 ≤ hi.toNat / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt,
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
    rfl

theorem or_eq_zero_iff (a b : Word) : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun x : Word => x.getLsbD i) h
      simp [BitVec.getLsbD_or] at h'
      simp [h'.1]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun x : Word => x.getLsbD i) h
      simp [BitVec.getLsbD_or] at h'
      simp [h'.2]
  · rintro ⟨rfl, rfl⟩; rfl

private theorem subOne (n : Nat) (hn : 0 < n) :
    BitVec.ofNat 64 n + (-1 : Word) = BitVec.ofNat 64 (n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    change BitVec.ofNat 64 (n + 1) + _ = BitVec.ofNat 64 n
    rw [← ofNat64_add, BitVec.add_assoc]
    exact BitVec.add_zero _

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

/-! ### BGS Leaf (`0x162c..0x169c`) -/

shrincs_block bgsLeafRequest := pathRun {} image 0 24 0x162c hashBases
shrincs_block bgsLeafAnswer := pathRun {} image 0x169c 6 0x1688 (pin SymState.init .x3 0x2200)

structure BgsLeafHead (s : MachineState) (ri ow leaf : Nat) (tree : Word)
    (guard child : Node129) : Prop where
  pc : s.pc = 0x162c
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x8 = tree
  riReg : s.getReg .x20 = BitVec.ofNat 64 ri
  owReg : s.getReg .x21 = BitVec.ofNat 64 ow
  leafReg : s.getReg .x22 = BitVec.ofNat 64 leaf
  guardLo : s.getReg .x24 = guard.1
  guardHi : s.getReg .x25 = guard.2.1
  childLo : s.getReg .x18 = child.1
  childHi : s.getReg .x19 = child.2.1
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

theorem bgs_leaf (answer : Tape) (i : Nat) {s : MachineState}
    {ri ow leaf : Nat} {tree : Word} {guard child : Node129}
    (head : BgsLeafHead s ri ow leaf tree guard child) (hr : ri < 8) (ho : ow < 64) (hl : leaf < 64) :
    let out := node128To129 (loNode (answer i (reqBgsLeaf ri ow leaf tree guard child)))
    ∃ t, Trace image answer i s 28 157 1 1 t ∧ t.pc = 0x169c ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧ t.getReg .x8 = tree ∧
      t.getReg .x20 = BitVec.ofNat 64 ri ∧ t.getReg .x21 = BitVec.ofNat 64 ow ∧
      t.getReg .x22 = BitVec.ofNat 64 leaf ∧ t.getReg .x24 = BitVec.ofNat 64 (bgsDepth ri - 1) ∧
      (t.getReg .x18, t.getReg .x19) = node129To128 out ∧
      t.getMem 0x24d0 = topBit64 out.2.2 ∧
      BgsChain.Frame s t := by
  intro out
  let q := reqBgsLeaf ri ow leaf tree guard child
  let call := bgsLeafRequest.res.toState s
  let after := writeHash call (answer i q)
  let t := bgsLeafAnswer.res.toState after
  have req : Steps image s 22 22 call :=
    path_steps bgsLeafRequest trivial (hashBases_entry s _ head.pc head.src head.dst)
  have packet : hashInput call = q := by
    rw [hashInput_block1 call rfl rfl]
    change qBlock1 ((8 : Word) ||| (s.getReg .x20 <<< 8) ||| (s.getReg .x21 <<< 12) |||
      (s.getReg .x22 <<< 18)) (s.getReg .x8) (s.getReg .x24) (s.getReg .x25)
      (s.getReg .x18) (s.getReg .x19) (s.getMem 0x24d8) (s.getMem 0x24d0) = _
    rw [head.riReg, head.owReg, head.leafReg, bgsLeaf_header _ _ _ hr ho hl,
      head.treeReg, head.guardLo, head.guardHi, head.childLo, head.childHi, head.guardTop, head.childTop]
    rfl
  have hashCall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall bgsLeafRequest trivial rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 6; decide)
  have suffix : Steps image after 5 5 t :=
    path_steps bgsLeafAnswer trivial (pin_entry (init_entry after rfl) rfl)
  refine ⟨t, Trace.ordinary req (hashCall.trans (.ofSteps suffix)),
    rfl, rfl, rfl, head.treeReg, head.riReg, head.owReg, head.leafReg, ?_, ?_, rfl, ?_⟩
  · change after.getMem 0x24b8 = _
    rw [writeHash_frame_outside call _ 0x24b8 0x2200 rfl (by decide) (by decide)]
    exact head.maxDepth
  · have word (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
    change (after.getMem 0x2200, after.getMem 0x2208) = _
    rw [word, word]
    rfl
  · refine ⟨rfl, rfl, rfl, ?_⟩
    intro a ha hb h₀ _
    change (if a = 0x24d0 then _ else after.getMem a) = s.getMem a
    rw [if_neg h₀]
    rw [writeHash_frame_outside call _ a 0x2200 rfl (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat
      omega)]
    exact result_frame_outside_constants bgsLeafRequest.res s 0x2000 0x2040 a ha (by decide)

/-! ### BGS Merge (`0x1854..0x191c`) -/

shrincs_block bgsMergeHead := symRunAux {} (Images.verifyCode.drop 533) 0x1854 20 hashBases
shrincs_block bgsMergeEven := pathRun {} image 0 12 0x18a4 hashBases
shrincs_block bgsMergeOdd := pathRun {} image 0 11 0x18c0 hashBases
shrincs_block bgsMergeLoad := symRunAux {} (Images.verifyCode.drop 571) 0x18ec 4 (pin SymState.init .x3 0x2200)
shrincs_block bgsMergeDepChk := symRunAux {} (Images.verifyCode.drop 575) 0x18fc 1 SymState.init
shrincs_block bgsMergeWide := pathRun {} image 0x1908 3 0x1900 (pin SymState.init .x3 0x2200)
shrincs_block bgsMergeStore := symRunAux {} (Images.verifyCode.drop 578) 0x1908 3 SymState.init
shrincs_block bgsDepthNext := pathRun {} image 0x169c 3 0x1914 SymState.init

structure BgsMergeHead (s : MachineState) (ri ow depth index : Nat) (tree : Word)
    (ours sibling : Node129) : Prop where
  pc : s.pc = 0x1854
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x8 = tree
  riReg : s.getReg .x20 = BitVec.ofNat 64 ri
  owReg : s.getReg .x21 = BitVec.ofNat 64 ow
  depthReg : s.getReg .x24 = BitVec.ofNat 64 depth
  siblingIndex : s.getReg .x26 = (BitVec.ofNat 64 index ^^^ 1)
  oursMem : nodeAt s 0x2240 = node129To128 ours
  siblingLo : s.getReg .x18 = sibling.1
  siblingHi : s.getReg .x19 = sibling.2.1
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

def bgsMergeOut (ri depth : Nat) (ans : BitVec 256) : Node129 :=
  if ri ≠ 0 ∧ depth = 0 then loNode129 ans else node128To129 (loNode ans)

private theorem bgs_merge_pc {s : MachineState} {ri ow depth index : Nat} {tree : Word}
    {ours sibling : Node129} (head : BgsMergeHead s ri ow depth index tree ours sibling) (hi : index < 64) :
    (bgsMergeHead.res.toState s).pc = if index % 2 = 0 then 0x18a4 else 0x18c0 := by
  change (if ((s.getReg .x26 ^^^ 1#64) &&& 1#64) != 0#64 then (0x18c0 : Word) else 0x18a4) = _
  rw [head.siblingIndex]
  change (if ((BitVec.ofNat 64 index ^^^ 1#64 ^^^ 1#64) &&& 1#64) != 0#64 then
    (0x18c0 : Word) else 0x18a4) = _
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
    change (16 : Word) ||| (s.getReg .x20 <<< 8) ||| (s.getReg .x21 <<< 12) |||
      (s.getReg .x24 <<< 18) ||| (((s.getReg .x26 ^^^ 1#64) >>> (1 : Nat)) <<< 21) = _
    rw [head.riReg, head.owReg, head.depthReg, head.siblingIndex]
    change (16 : Word) ||| (BitVec.ofNat 64 ri <<< 8) ||| (BitVec.ofNat 64 ow <<< 12) |||
      (BitVec.ofNat 64 depth <<< 18) ||| (((BitVec.ofNat 64 index ^^^ 1#64 ^^^ 1#64)
        >>> (1 : Nat)) <<< 21) = _
    rw [BitVec.xor_assoc]
    simp only [BitVec.xor_self, BitVec.xor_zero]
    rw [shr_one _ (by omega), bgsMerge_header _ _ _ _ hr ho hd (by omega)]
  have oursLo : b.getReg .x28 = ours.1 := congrArg Prod.fst head.oursMem
  have oursHi : b.getReg .x29 = ours.2.1 := congrArg Prod.snd head.oursMem
  by_cases even : index % 2 = 0
  · have eq : call = bgsMergeEven.res.toState b := by
      simp only [call, bgsMergePut, even, decide_true, if_true]
    rw [eq, hashInput_block1 _ rfl rfl]
    change qBlock1 (b.getMem 0x2000) (b.getMem 0x2008) (b.getReg .x28) (b.getReg .x29)
      (b.getReg .x18) (b.getReg .x19) (b.getReg .x10) (b.getReg .x11) = _
    rw [hdr, show b.getMem 0x2008 = tree from head.treeReg, oursLo, oursHi,
      show b.getReg .x18 = sibling.1 from head.siblingLo,
      show b.getReg .x19 = sibling.2.1 from head.siblingHi,
      show b.getReg .x10 = _ from head.oursTop, show b.getReg .x11 = _ from head.siblingTop]
    simp only [bgsMergeQuery, if_pos even, reqBgsMerge]
  · have eq : call = bgsMergeOdd.res.toState b := by
      simp only [call, bgsMergePut, even, decide_false, Bool.false_eq_true, if_false]
    rw [eq, hashInput_block1 _ rfl rfl]
    change qBlock1 (b.getMem 0x2000) (b.getMem 0x2008) (b.getReg .x18) (b.getReg .x19)
      (b.getReg .x28) (b.getReg .x29) (b.getReg .x11) (b.getReg .x10) = _
    rw [hdr, show b.getMem 0x2008 = tree from head.treeReg, oursLo, oursHi,
      show b.getReg .x18 = sibling.1 from head.siblingLo,
      show b.getReg .x19 = sibling.2.1 from head.siblingHi,
      show b.getReg .x10 = _ from head.oursTop, show b.getReg .x11 = _ from head.siblingTop]
    simp only [bgsMergeQuery, if_neg even, reqBgsMerge]

private def mergeLive (r : Reg) : Prop := r = .x3 ∨ r = .x8 ∨ r = .x9 ∨ r = .x20 ∨ r = .x21 ∨
  r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x31

private structure MergeCall (s t : MachineState) (q : Query) : Prop where
  pc : t.pc = 0x18e8
  ecall : fetch image t = some (.base .ECALL)
  service : t.getReg .x5 = 0
  src : t.getReg .x10 = 0x2000
  length : t.getReg .x11 = 64
  dst : t.getReg .x12 = 0x2200
  packet : hashInput t = q
  regs : ∀ r, mergeLive r → t.getReg r = s.getReg r
  mem : ∀ a : Word, a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat → t.getMem a = s.getMem a

private theorem prepare_merge {s : MachineState} {ri ow depth index : Nat} {tree : Word}
    {ours sibling : Node129} (head : BgsMergeHead s ri ow depth index tree ours sibling)
    (hr : ri < 8) (ho : ow < 64) (hd : depth < 6) (hi : index < 64) :
    ∃ k t, k ≤ 31 ∧ Steps image s k k t ∧ MergeCall s t (bgsMergeQuery ri ow depth index tree ours sibling) := by
  let b := bgsMergeHead.res.toState s
  let call := (bgsMergePut (decide (index % 2 = 0))).toState b
  have headPath : Steps image s 20 20 b := block_steps bgsMergeHead
    (codeAt_drop image 0x1854 533 rfl (by decide)) trivial (hashBases_entry s _ head.pc head.src head.dst)
  have parityPc := bgs_merge_pc head hi
  have reqPath : ∃ k, k ≤ 11 ∧ Steps image b k k call := by
    by_cases h : index % 2 = 0
    · have eq : call = bgsMergeEven.res.toState b := by simp only [call, bgsMergePut, h, decide_true, if_true]
      rw [eq]
      exact ⟨11, by decide, path_steps bgsMergeEven trivial (hashBases_entry b _ (parityPc.trans (if_pos h)) rfl rfl)⟩
    · have eq : call = bgsMergeOdd.res.toState b := by
        simp only [call, bgsMergePut, h, decide_false, Bool.false_eq_true, if_false]
      rw [eq]
      exact ⟨10, by decide, path_steps bgsMergeOdd trivial (hashBases_entry b _ (parityPc.trans (if_neg h)) rfl rfl)⟩
  have callPc : call.pc = 0x18e8 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have ec : fetch image call = some (.base .ECALL) :=
    (show fetch image call = fetch image (initialMachine.setPC call.pc) from rfl).trans
      (callPc.symm ▸ (rfl : fetch image (initialMachine.setPC 0x18e8) = some (.base .ECALL)))
  have service : call.getReg .x5 = 0 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have srcArg : call.getReg .x10 = 0x2000 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have lenArg : call.getReg .x11 = 64 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have dstArg : call.getReg .x12 = 0x2200 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, bgsMergePut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  obtain ⟨k, hk, path⟩ := reqPath
  refine ⟨_, call, by omega, headPath.trans path, ⟨callPc, ec, service, srcArg, lenArg, dstArg,
    bgs_merge_packet head hr ho hd hi, ?_, ?_⟩⟩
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
    let out := bgsMergeOut ri depth (answer i (bgsMergeQuery ri ow depth index tree ours sibling))
    ∃ k c t, k ≤ 44 ∧ c ≤ 173 ∧ Trace image answer i s k c 1 1 t ∧
      t.pc = (if depth = 0 then 0x191c else 0x169c) ∧ t.getReg .x24 = BitVec.ofNat 64 (depth - 1) ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧ t.getReg .x8 = tree ∧
      t.getReg .x20 = BitVec.ofNat 64 ri ∧ t.getReg .x21 = BitVec.ofNat 64 ow ∧
      (t.getReg .x18, t.getReg .x19) = node129To128 out ∧
      t.getMem 0x24d0 = topBit64 out.2.2 ∧
      BgsChain.Frame s t := by
  intro out
  obtain ⟨cost, call, hc, build, ready⟩ := prepare_merge head hr ho hd hi
  let q := bgsMergeQuery ri ow depth index tree ours sibling
  let after := writeHash call (answer i q)
  let m0 := bgsMergeLoad.res.toState after
  have hashPath : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash ready.ecall ready.service (hashArguments_fixed call ready.src ready.length ready.dst)
      ready.packet (by change 0 < 6; decide)
  have dstAfter : after.getReg .x3 = 0x2200 :=
    (writeHash_reg call _ _).trans ((ready.regs _ (by unfold mergeLive; decide)).trans head.dst)
  have pcAfter : after.pc = 0x18ec := by change call.pc + 4 = _; rw [ready.pc]; rfl
  have stLoad : Steps image after 4 4 m0 :=
    block_steps bgsMergeLoad (codeAt_drop image 0x18ec 571 rfl (by decide)) trivial
      (pin_entry (init_entry after pcAfter) dstAfter)
  have reg0 (rg : Reg) (h : mergeLive rg) : m0.getReg rg = s.getReg rg := by
    have keep : m0.getReg rg = after.getReg rg := by
      unfold mergeLive at h
      rcases h with z | z | z | z | z | z | z | z | z <;> subst rg <;> first | rfl | exact dstAfter.symm
    exact keep.trans ((writeHash_reg call (answer i q) rg).trans (ready.regs rg h))
  have word (a : Word) := writeHash_words call (answer i q) 0x2200 ready.dst a
  have m0Node : (m0.getReg .x18, m0.getReg .x19) = loNode (answer i q) := by
    change (after.getMem 0x2200, after.getMem 0x2208) = _
    rw [word, word]; rfl
  have m0Ri : m0.getReg .x20 = BitVec.ofNat 64 ri := (reg0 .x20 (by unfold mergeLive; decide)).trans head.riReg
  have m0Dep : m0.getReg .x24 = BitVec.ofNat 64 depth := (reg0 .x24 (by unfold mergeLive; decide)).trans head.depthReg
  have m0Pc : m0.pc = if ri = 0 then 0x1908 else 0x18fc := by
    change (if after.getReg .x20 == 0 then (0x1908 : Word) else 0x18fc) = _
    rw [(writeHash_reg call _ .x20).trans ((ready.regs .x20 (by unfold mergeLive; decide)).trans head.riReg)]
    by_cases h0 : ri = 0
    · subst ri; rfl
    · have ne : BitVec.ofNat 64 ri ≠ 0#64 := ofNat64_ne (by omega) (by decide) h0
      simp [h0, ne]
  -- Reach 0x1908 with x7 = topBit64 out.2.2
  have reachStore : ∃ k1 m1, k1 ≤ 3 ∧ Steps image m0 k1 k1 m1 ∧ m1.pc = 0x1908 ∧
      m1.getReg .x7 = topBit64 out.2.2 ∧
      (m1.getReg .x18, m1.getReg .x19) = node129To128 out ∧
      (∀ rg, mergeLive rg → m1.getReg rg = s.getReg rg) ∧
      (∀ a, m1.getMem a = after.getMem a) := by
    have nodeOut : loNode (answer i q) = node129To128 out := by
      dsimp only [out, bgsMergeOut]; split_ifs <;> rfl
    by_cases hri0 : ri = 0
    · have htop : (0 : Word) = topBit64 out.2.2 := by
        dsimp only [out, bgsMergeOut]; rw [if_neg (by omega)]; rfl
      refine ⟨0, m0, by decide, .refl _, m0Pc.trans (if_pos hri0), htop, m0Node.trans nodeOut, reg0, fun _ => rfl⟩
    · let m1 := bgsMergeDepChk.res.toState m0
      have stDep : Steps image m0 1 1 m1 :=
        block_steps bgsMergeDepChk (codeAt_drop image 0x18fc 575 rfl (by decide)) trivial
          (init_entry m0 (m0Pc.trans (if_neg hri0)))
      have m1Pc : m1.pc = if depth = 0 then 0x1900 else 0x1908 := by
        change (if m0.getReg .x24 != 0 then (0x1908 : Word) else 0x1900) = _
        rw [m0Dep]
        by_cases hd0 : depth = 0
        · subst depth; rfl
        · have ne : BitVec.ofNat 64 depth ≠ 0#64 := ofNat64_ne (by omega) (by decide) hd0
          simp [hd0, ne]
      by_cases hd0 : depth = 0
      · let m2 := bgsMergeWide.res.toState m1
        have stW : Steps image m1 2 2 m2 :=
          path_steps bgsMergeWide trivial (pin_entry (init_entry m1 (m1Pc.trans (if_pos hd0))) rfl)
        have htop : m2.getReg .x7 = topBit64 out.2.2 := by
          have w2 : after.getMem 0x2210 = (answer i q).extractLsb' 128 64 := word 0x2210
          change after.getMem 0x2210 &&& 1 = _
          rw [w2]
          dsimp only [out, bgsMergeOut]
          rw [if_pos ⟨hri0, hd0⟩]
          exact digest_top_word _
        refine ⟨3, m2, by decide, stDep.trans stW, rfl, htop, m0Node.trans nodeOut, ?_, fun _ => rfl⟩
        intro rg hrg
        have eq : m2.getReg rg = m0.getReg rg := by
          unfold mergeLive at hrg
          rcases hrg with z | z | z | z | z | z | z | z | z <;> subst rg <;> rfl
        exact eq.trans (reg0 rg hrg)
      · have htop : m1.getReg .x7 = topBit64 out.2.2 := by
          dsimp only [out, bgsMergeOut]
          rw [if_neg (by omega)]
          rfl
        refine ⟨1, m1, by decide, stDep, m1Pc.trans (if_neg hd0), htop, m0Node.trans nodeOut, ?_, fun _ => rfl⟩
        intro rg hrg
        have eq : m1.getReg rg = m0.getReg rg := by
          unfold mergeLive at hrg
          rcases hrg with z | z | z | z | z | z | z | z | z <;> subst rg <;> rfl
        exact eq.trans (reg0 rg hrg)
  obtain ⟨k1, m1, hk1, st1, pc1, r7_1, node1, reg1, mem1⟩ := reachStore
  let n := bgsMergeStore.res.toState m1
  have stStore : Steps image m1 3 3 n :=
    block_steps bgsMergeStore (codeAt_drop image 0x1908 578 rfl (by decide)) trivial (init_entry m1 pc1)
  have regN (rg : Reg) (h : mergeLive rg) : n.getReg rg = s.getReg rg := by
    have keep : n.getReg rg = m1.getReg rg := by
      unfold mergeLive at h
      rcases h with z | z | z | z | z | z | z | z | z <;> subst rg <;> rfl
    exact keep.trans (reg1 rg h)
  have depthN : m1.getReg .x24 = BitVec.ofNat 64 depth := (reg1 .x24 (by unfold mergeLive; decide)).trans head.depthReg
  have nPc : n.pc = if depth = 0 then 0x191c else 0x1914 := by
    change (if m1.getReg .x24 == 0 then (0x191c : Word) else 0x1914) = _
    rw [depthN]
    by_cases zero : depth = 0
    · subst depth; rfl
    · have ne : BitVec.ofNat 64 depth ≠ 0#64 := ofNat64_ne (by omega) (by decide) zero
      simp [zero, ne]
  have main := Trace.ordinary build (hashPath.trans (.ofSteps ((stLoad.trans st1).trans stStore)))
  have frame : BgsChain.Frame s n := by
    refine ⟨regN .x9 (by unfold mergeLive; decide), regN .x22 (by unfold mergeLive; decide),
      regN .x23 (by unfold mergeLive; decide), ?_⟩
    intro a ha hb h₀ _
    change (if a = 0x24d0 then _ else m1.getMem a) = s.getMem a
    rw [if_neg h₀, mem1 a]
    rw [writeHash_frame_outside call _ a 0x2200 ready.dst (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat
      omega)]
    exact ready.mem a ha
  have topN : n.getMem 0x24d0 = topBit64 out.2.2 := r7_1
  by_cases zero : depth = 0
  · refine ⟨_, _, n, by omega, by omega, main, (nPc.trans (if_pos zero)).trans (if_pos zero).symm,
      ?_, (regN .x31 (by unfold mergeLive; decide)).trans head.src,
      (regN .x3 (by unfold mergeLive; decide)).trans head.dst,
      (regN .x8 (by unfold mergeLive; decide)).trans head.treeReg,
      (regN .x20 (by unfold mergeLive; decide)).trans head.riReg,
      (regN .x21 (by unfold mergeLive; decide)).trans head.owReg, node1, topN, frame⟩
    change m1.getReg .x24 = _
    rw [depthN, zero]
  · let t := bgsDepthNext.res.toState n
    have tail : Steps image n 2 2 t := path_steps bgsDepthNext trivial (init_entry n (nPc.trans (if_neg zero)))
    refine ⟨_, _, t, by omega, by omega, main.trans (.ofSteps tail), (if_neg zero).symm, ?_,
      (regN .x31 (by unfold mergeLive; decide)).trans head.src,
      (regN .x3 (by unfold mergeLive; decide)).trans head.dst,
      (regN .x8 (by unfold mergeLive; decide)).trans head.treeReg,
      (regN .x20 (by unfold mergeLive; decide)).trans head.riReg,
      (regN .x21 (by unfold mergeLive; decide)).trans head.owReg, node1, topN,
      ⟨frame.uIdx, frame.leaf, frame.sigPtr, frame.mem⟩⟩
    change m1.getReg .x24 + (-1 : Word) = _
    rw [depthN, subOne depth (by omega)]

/-! ### BGS Edge Climb (`0x169c..0x191c`) -/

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

private theorem edgeLimit_formula (ri d : Nat) (hd : d < bgsDepth ri) :
    edgeLimit ri d = (if ri = 7 then 7 else 5) + (if d < 4 then 0 else 2) := by
  by_cases hr : ri = 7
  · have h5 : d < 5 := by simpa [bgsDepth, hr] using hd
    interval_cases d <;> simp [edgeLimit, bgsCAt, hr, bgsC5]
  · have h6 : d < 6 := by simpa [bgsDepth, hr] using hd
    interval_cases d <;> simp [edgeLimit, bgsCAt, hr, bgsC6]

private def EdgeMem (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ 0x2260 ≤ a.toNat → a ≠ 0x2458 → a ≠ 0x24d0 → a ≠ 0x24d8 →
    t.getMem a = s.getMem a

private theorem EdgeMem.trans {s t u : MachineState} (first : EdgeMem s t) (last : EdgeMem t u) :
    EdgeMem s u :=
  fun a h hr h₀ h₁ => (last a h hr h₀ h₁).trans (first a h hr h₀ h₁)

private theorem frameEdge {s t : MachineState} (f : BgsChain.Frame s t) : EdgeMem s t :=
  fun a h _ h₀ h₁ => f.mem a (by omega) (by omega) h₀ h₁

def RoundMem (s t : MachineState) : Prop :=
  ∀ a : Word, (a.toNat < 0x2000 ∨ (0x2260 ≤ a.toNat ∧ a.toNat < 0x22e0) ∨ 0x2318 ≤ a.toNat) →
    a ≠ 0x2450 → a ≠ 0x2458 → a ≠ 0x24b0 → a ≠ 0x24b8 → a ≠ 0x24c0 → a ≠ 0x24d0 → a ≠ 0x24d8 →
    t.getMem a = s.getMem a

private theorem RoundMem.trans {s t u : MachineState} (first : RoundMem s t) (last : RoundMem t u) :
    RoundMem s u :=
  fun a h h0 h1 h2 h3 h4 h5 h6 => (last a h h0 h1 h2 h3 h4 h5 h6).trans (first a h h0 h1 h2 h3 h4 h5 h6)

private theorem frameRound {s t : MachineState} (f : EdgeMem s t) : RoundMem s t :=
  fun a h _ hr _ _ _ h₀ h₁ => f a (by omega) hr h₀ h₁

private theorem inputNe {a : Word} (h : a.toNat < 0x2000) (b : Word) (hb : 0x2000 ≤ b.toNat) : a ≠ b := by
  intro he; rw [he] at h; omega

private theorem EdgeMem.input {s t : MachineState} (f : EdgeMem s t) (a : Word) (h : a.toNat < 0x2000) :
    t.getMem a = s.getMem a :=
  f a (Or.inl h) (inputNe h _ (by decide)) (inputNe h _ (by decide)) (inputNe h _ (by decide))

theorem RoundMem.input {s t : MachineState} (f : RoundMem s t) (a : Word) (h : a.toNat < 0x2000) :
    t.getMem a = s.getMem a :=
  f a (Or.inl h) (inputNe h _ (by decide)) (inputNe h _ (by decide)) (inputNe h _ (by decide))
    (inputNe h _ (by decide)) (inputNe h _ (by decide)) (inputNe h _ (by decide)) (inputNe h _ (by decide))

structure EdgeHead (s : MachineState) (ri ow leaf d : Nat) (tree : Word) (ptr : Nat) (cur : Node129) : Prop where
  pc : s.pc = 0x169c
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
  hi : s.getReg .x19 = cur.2.1
  top : s.getMem 0x24d0 = topBit64 cur.2.2

shrincs_block depthStep1 := symRunAux {} (Images.verifyCode.drop 423) 0x169c 3 SymState.init
shrincs_block depthRi7 := pathRun {} image 0x16ac 2 0x16a8 SymState.init
shrincs_block depthStep2 := symRunAux {} (Images.verifyCode.drop 427) 0x16ac 2 SymState.init
shrincs_block depthHi := pathRun {} image 0x16b8 2 0x16b4 SymState.init
shrincs_block depthTail := pathRun {} image 0x16cc 6 0x16b8 SymState.init

private theorem dword_shift (x k : Nat) (hx : x < 0x10000) :
    BitVec.ofNat 64 x >>> k = BitVec.ofNat 64 (x / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ hx),
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (word_lt_small _ hx))]

private theorem depth_prep {s : MachineState} {ri ow leaf d : Nat} {tree : Word}
    {ptr : Nat} {cur : Node129} (head : EdgeHead s ri ow leaf d tree ptr cur)
    (hr : ri < 8) (hl : leaf < 64) (hd : d < bgsDepth ri) :
    ∃ k t, k ≤ 12 ∧ Steps image s k k t ∧
      BgsChain.Head .path t ri ow d (leaf / 2 ^ (maxDepth ri - d)) 0 (edgeLimit ri d) tree cur ∧
      BgsChain.Frame s t ∧ t.getMem 0x2458 = s.getMem 0x2458 := by
  let b1 := depthStep1.res.toState s
  have st1 : Steps image s 3 3 b1 :=
    block_steps depthStep1 (codeAt_drop image 0x169c 423 rfl (by decide)) trivial (init_entry s head.pc)
  have pc1 : b1.pc = if ri = 7 then 0x16a8 else 0x16ac := by
    change (if s.getReg .x20 != (7 : Word) then (0x16ac : Word) else 0x16a8) = _
    rw [head.riReg]
    by_cases h7 : ri = 7
    · rw [h7]; rfl
    · have ne := ofNat64_ne (word_lt_small ri (by omega)) (by decide : 7 < 2 ^ 64) h7
      simp [h7, ne]
  have reach2 : ∃ k1 m1, k1 ≤ 1 ∧ Steps image b1 k1 k1 m1 ∧ m1.pc = 0x16ac ∧
      m1.getReg .x25 = BitVec.ofNat 64 (if ri = 7 then 7 else 5) ∧
      (∀ r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x31] : List Reg),
        m1.getReg r = s.getReg r) ∧
      (∀ a, m1.getMem a = s.getMem a) := by
    by_cases h7 : ri = 7
    · let m1 := depthRi7.res.toState b1
      have st : Steps image b1 1 1 m1 := path_steps depthRi7 trivial (init_entry b1 (pc1.trans (if_pos h7)))
      refine ⟨1, m1, by decide, st, rfl, by simp [h7]; rfl, ?_, fun _ => rfl⟩
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with z|z|z|z|z|z|z|z|z|z|z <;> subst r <;> rfl
    · refine ⟨0, b1, by decide, .refl _, pc1.trans (if_neg h7), by simp [h7]; rfl, ?_, fun _ => rfl⟩
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with z|z|z|z|z|z|z|z|z|z|z <;> subst r <;> rfl
  obtain ⟨k1, m1, hk1, sm1, pcm1, r25_1, reg1, mem1⟩ := reach2
  let b2 := depthStep2.res.toState m1
  have st2 : Steps image m1 2 2 b2 :=
    block_steps depthStep2 (codeAt_drop image 0x16ac 427 rfl (by decide)) trivial (init_entry m1 pcm1)
  have dlt : d < 6 := lt_of_lt_of_le hd (depth_bounds ri).2
  have pc2 : b2.pc = if d < 4 then 0x16b8 else 0x16b4 := by
    change (if BitVec.ult (m1.getReg .x24) (BitVec.ofNat 64 4) then (0x16b8 : Word) else 0x16b4) = _
    rw [(reg1 .x24 (by decide)).trans head.depthReg, wordUlt (by omega) (by decide)]
    by_cases h4 : d < 4 <;> simp [h4]
  have reach3 : ∃ k2 m2, k2 ≤ 1 ∧ Steps image b2 k2 k2 m2 ∧ m2.pc = 0x16b8 ∧
      m2.getReg .x25 = BitVec.ofNat 64 (edgeLimit ri d) ∧
      (∀ r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x31] : List Reg),
        m2.getReg r = s.getReg r) ∧
      (∀ a, m2.getMem a = s.getMem a) := by
    by_cases h4 : d < 4
    · refine ⟨0, b2, by decide, .refl _, pc2.trans (if_pos h4), ?_, ?_, mem1⟩
      · rw [edgeLimit_formula ri d hd, if_pos h4, Nat.add_zero]
        exact r25_1
      · intro r hr
        have eq : b2.getReg r = m1.getReg r := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with z|z|z|z|z|z|z|z|z|z|z <;> subst r <;> rfl
        exact eq.trans (reg1 r hr)
    · let m2 := depthHi.res.toState b2
      have st : Steps image b2 1 1 m2 := path_steps depthHi trivial (init_entry b2 (pc2.trans (if_neg h4)))
      refine ⟨1, m2, by decide, st, rfl, ?_, ?_, mem1⟩
      · change m1.getReg .x25 + BitVec.ofNat 64 2 = _
        rw [r25_1, ofNat64_add, edgeLimit_formula ri d hd, if_neg h4]
      · intro r hr
        have eq : m2.getReg r = m1.getReg r := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with z|z|z|z|z|z|z|z|z|z|z <;> subst r <;> rfl
        exact eq.trans (reg1 r hr)
  obtain ⟨k2, m2, hk2, sm2, pcm2, r25_2, reg2, mem2⟩ := reach3
  let t := depthTail.res.toState m2
  have stTail : Steps image m2 5 5 t := path_steps depthTail trivial (init_entry m2 pcm2)
  have hidx : t.getReg .x26 = BitVec.ofNat 64 (leaf / 2 ^ (maxDepth ri - d)) := by
    change BinOp.eval .srl (m2.getReg .x22) (m2.getMem 0x24b8 - m2.getReg .x24) = _
    have le : d ≤ maxDepth ri := by unfold maxDepth; omega
    rw [(reg2 .x22 (by decide)).trans head.leafReg, (mem2 0x24b8).trans head.maxReg,
      (reg2 .x24 (by decide)).trans head.depthReg, subOfNat _ _ le]
    have hb : maxDepth ri - d < 64 := by have := (depth_bounds ri).2; unfold maxDepth; omega
    simp only [BinOp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans hb (by decide : 64 < 2 ^ 64)), Nat.mod_eq_of_lt hb]
    exact dword_shift _ _ (by omega)
  refine ⟨_, t, by omega, (((st1.trans sm1).trans st2).trans sm2).trans stTail,
    ⟨rfl, (reg2 .x31 (by decide)).trans head.src, (reg2 .x3 (by decide)).trans head.dst,
      (reg2 .x8 (by decide)).trans head.treeReg, (reg2 .x20 (by decide)).trans head.riReg,
      (reg2 .x21 (by decide)).trans head.owReg, fun _ => (reg2 .x24 (by decide)).trans head.depthReg,
      hidx, rfl, r25_2, (reg2 .x18 (by decide)).trans head.lo, (reg2 .x19 (by decide)).trans head.hi,
      (mem2 0x24d0).trans head.top⟩,
    ⟨reg2 .x9 (by decide), reg2 .x22 (by decide), reg2 .x23 (by decide), fun a _ _ _ _ => mem2 a⟩,
    mem2 0x2458⟩

/-! ### Sibling Prep & Dense `roundHi` Shift (`0x175c..0x17c4`) -/

shrincs_block savePath := pathRun {} image 0x1770 6 0x175c SymState.init
shrincs_block readSibling := pathRun {} image 0x178c 8 0x1770 (pin SymState.init .x6 0x2000)
shrincs_block readExponent := symRunAux {} (Images.verifyCode.drop 483) 0x178c 8 (pin SymState.init .x6 0x2000)
shrincs_block sibShiftHi := pathRun {} image 0x17bc 5 0x17ac (pin SymState.init .x6 0x2000)
shrincs_block sibFinish := pathRun {} image 0x17c4 3 0x17bc (pin SymState.init .x6 0x2000)

private theorem degreeAddr (d : Nat) :
    (BitVec.ofNat 64 d <<< (3 : Nat)) + 0x22e0 = BitVec.ofNat 64 (0x22e0 + 8 * d) := by
  change _ + BitVec.ofNat 64 0x22e0 = _
  rw [wordShl, ofNat64_add]
  congr 1; omega

private theorem sibling_prep {s : MachineState} {ri ow depth index limit steps ptr : Nat}
    {tree hiWord : Word} {ours : Node129} {sibLow : Node}
    (pc : s.pc = 0x175c)
    (src : s.getReg .x31 = 0x2000) (dst : s.getReg .x3 = 0x2200) (ht : s.getReg .x8 = tree)
    (rr : s.getReg .x20 = BitVec.ofNat 64 ri) (ro : s.getReg .x21 = BitVec.ofNat 64 ow)
    (rd : s.getReg .x24 = BitVec.ofNat 64 depth) (rx : s.getReg .x26 = BitVec.ofNat 64 index)
    (rl : s.getReg .x25 = BitVec.ofNat 64 limit)
    (rp : s.getReg .x23 = BitVec.ofNat 64 ptr) (nd : (s.getReg .x18, s.getReg .x19) = node129To128 ours)
    (top : s.getMem 0x24d0 = topBit64 ours.2.2)
    (hd : depth < bgsDepth ri) (hr : ri < 8) (hi : index < 64) (hl : limit < 16) (hs : steps ≤ limit)
    (addrAlign : ptr % 8 = 0) (bound : ptr + 112 ≤ 0x2000)
    (maxMem : s.getMem 0x24b8 = BitVec.ofNat 64 (maxDepth ri))
    (roundHiMem : s.getMem 0x2458 = hiWord)
    (digit : s.getMem (BitVec.ofNat 64 (0x22e0 + 8 * depth)) = BitVec.ofNat 64 steps)
    (sig : nodeAt s (BitVec.ofNat 64 (ptr + 16 * (bgsDepth ri - depth))) = sibLow) :
    let wide := stepWide (limit - steps)
    let sibTop : BitVec 1 := if wide then hiWord.extractLsb' 0 1 else 0#1
    let sib : Node129 := (sibLow.1, sibLow.2, sibTop)
    ∃ k t, k ≤ 26 ∧ Steps image s k k t ∧
      BgsChain.Head .sibling t ri ow depth (index ^^^ 1) (limit - steps) limit tree sib ∧
      t.getMem 0x2458 = (if wide then hiWord >>> (1 : Nat) else hiWord) ∧
      nodeAt t 0x2240 = node129To128 ours ∧ t.getMem 0x2250 = topBit64 ours.2.2 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧
      EdgeMem s t := by
  intro wide sibTop sib
  let b := savePath.res.toState s
  let m := readSibling.res.toState b
  let e := readExponent.res.toState m
  have save : Steps image s 5 5 b := path_steps savePath trivial (init_entry s pc)
  let slot := bgsDepth ri - depth
  let addr := BitVec.ofNat 64 (ptr + 16 * slot)
  have dep := depth_bounds ri
  have sb : slot ≤ 6 := by dsimp [slot]; omega
  have hsub : (s.getMem 0x24b8 + BitVec.ofNat 64 1) - s.getReg .x24 = BitVec.ofNat 64 slot := by
    rw [maxMem, rd, ofNat64_add, show maxDepth ri + 1 = bgsDepth ri by unfold maxDepth; omega,
      subOfNat _ _ (by omega)]
  have dest : b.getReg .x23 + (((b.getMem 0x24b8 + BitVec.ofNat 64 1) - b.getReg .x24) <<< (4 : Nat)) = addr := by
    change s.getReg .x23 + (((s.getMem 0x24b8 + BitVec.ofNat 64 1) - s.getReg .x24) <<< (4 : Nat)) = _
    rw [rp, hsub, wordShl, ofNat64_add, Nat.mul_comm slot]; rfl
  have valid : readSibling.res.obligs b := by
    simp only [readSibling.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    change accessValid ((b.getReg .x23 + (((b.getMem 0x24b8 + BitVec.ofNat 64 1) - b.getReg .x24) <<< (4 : Nat))) +
      BitVec.ofNat 64 8) 8 = true ∧ accessValid (b.getReg .x23 + (((b.getMem 0x24b8 + BitVec.ofNat 64 1) - b.getReg .x24) <<< (4 : Nat))) 8 = true
    rw [dest]
    change accessValid (BitVec.ofNat 64 (ptr + 16 * slot) + BitVec.ofNat 64 8) 8 = true ∧ _
    rw [ofNat64_add]
    have size : MEMORY_BYTES = 16777216 := rfl
    exact ⟨validDword _ (by omega) (by omega), validDword _ (by omega) (by omega)⟩
  have read : Steps image b 7 7 m := path_steps readSibling valid (pin_entry (init_entry b rfl) rfl)
  have expAddr : (m.getReg .x24 <<< 3) + 0x22e0 = BitVec.ofNat 64 (0x22e0 + 8 * depth) := by
    change (s.getReg .x24 <<< 3) + 0x22e0 = _
    rw [rd, degreeAddr]
  have expValid : readExponent.res.obligs m := by
    simp only [readExponent.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    change accessValid ((m.getReg .x24 <<< (3 : Nat)) + 0x22e0) 8 = true
    rw [expAddr]
    have size : MEMORY_BYTES = 16777216 := rfl
    exact validDword _ (by omega) (by omega)
  have stExp : Steps image m 8 8 e :=
    block_steps readExponent (codeAt_drop image 0x178c 483 rfl (by decide)) expValid
      (pin_entry (init_entry m rfl) rfl)
  have memB (a : Word) (ha : a.toNat < 0x2240 ∨ 0x2258 ≤ a.toNat) : b.getMem a = s.getMem a :=
    result_frame_outside_constants savePath.res s 0x2240 0x2258 a ha (by decide)
  have addrLo : addr.toNat < 0x2240 := by
    change (BitVec.ofNat 64 (ptr + 16 * slot)).toNat < _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]; omega
  have addrHi : (addr + 8).toNat < 0x2240 := by
    change (BitVec.ofNat 64 (ptr + 16 * slot) + BitVec.ofNat 64 8).toNat < _
    rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]; omega
  have expRead : m.getMem ((m.getReg .x24 <<< (3 : Nat)) + 0x22e0) = BitVec.ofNat 64 steps := by
    rw [expAddr]
    have hb : (BitVec.ofNat 64 (0x22e0 + 8 * depth)).toNat = 0x22e0 + 8 * depth :=
      Nat.mod_eq_of_lt (word_lt_small _ (by omega))
    exact (memB _ (Or.inr (by rw [hb]; omega))).trans digit
  have e27 : e.getReg .x27 = BitVec.ofNat 64 (limit - steps) := by
    change m.getReg .x25 - m.getMem ((m.getReg .x24 <<< (3 : Nat)) + 0x22e0) = _
    rw [expRead, show m.getReg .x25 = _ from rl, subOfNat _ _ hs]
  have ePc : e.pc = if wide then 0x17ac else 0x17bc := by
    change (if (e.getReg .x27 &&& 1#64) == 0#64 then (0x17bc : Word) else 0x17ac) = _
    rw [e27, mask_one _ (by omega)]
    dsimp only [wide, stepWide]
    by_cases ho : (limit - steps) % 2 = 1
    · simp [ho]
    · have hev : (limit - steps) % 2 = 0 := by omega
      simp [hev]
  have e18 : e.getReg .x18 = sibLow.1 := by
    change b.getMem (b.getReg .x23 + (((b.getMem 0x24b8 + BitVec.ofNat 64 1) - b.getReg .x24) <<< (4 : Nat))) = _
    rw [dest]; exact (memB _ (Or.inl addrLo)).trans (congrArg Prod.fst sig)
  have e19 : e.getReg .x19 = sibLow.2 := by
    change b.getMem ((b.getReg .x23 + (((b.getMem 0x24b8 + BitVec.ofNat 64 1) - b.getReg .x24) <<< (4 : Nat))) + 8) = _
    rw [dest]; exact (memB _ (Or.inl addrHi)).trans (congrArg Prod.snd sig)
  have eHiMem : e.getMem 0x2458 = hiWord := (memB 0x2458 (by decide)).trans roundHiMem
  have bit0Eq : hiWord &&& 1#64 = topBit64 (hiWord.extractLsb' 0 1) := by
    simpa only [BitVec.ushiftRight_zero, BitVec.zeroExtend, BitVec.setWidth_eq] using
      zeroExtend_shr_bit0 (by decide : 64 ≤ 64) hiWord 0
  have eKeep (r : Reg) (hr : r ∈ ([.x3, .x8, .x9, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x31] : List Reg)) :
      e.getReg r = s.getReg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with q|q|q|q|q|q|q|q|q|q|q <;> subst r <;> rfl
  have eNode : nodeAt e 0x2240 = node129To128 ours ∧ e.getMem 0x2250 = topBit64 ours.2.2 := ⟨nd, top⟩
  by_cases hw : wide = true
  · let u := sibShiftHi.res.toState e
    let t := sibFinish.res.toState u
    have stU : Steps image e 4 4 u :=
      path_steps sibShiftHi trivial (pin_entry (init_entry e (ePc.trans (if_pos hw))) rfl)
    have stT : Steps image u 2 2 t :=
      path_steps sibFinish trivial (pin_entry (init_entry u rfl) rfl)
    have tReg (r : Reg) (hr : r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x27, .x31] : List Reg)) :
        t.getReg r = e.getReg r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with q|q|q|q|q|q|q|q|q|q|q|q|q <;> subst r <;> rfl
    have tTop : t.getMem 0x24d8 = topBit64 sib.2.2 := by
      change e.getMem 0x2458 &&& 1#64 = topBit64 sibTop
      rw [eHiMem, bit0Eq]
      simp only [sibTop, hw, if_true]
    have tHi : t.getMem 0x2458 = (if wide then hiWord >>> (1 : Nat) else hiWord) := by
      rw [if_pos hw]
      change e.getMem 0x2458 >>> (1 : Nat) = _
      rw [eHiMem]
    have tMem (a : Word) (h58 : a ≠ 0x2458) (hd8 : a ≠ 0x24d8) : t.getMem a = e.getMem a := by
      change (if a = 0x24d8 then _ else if a = 0x2458 then _ else e.getMem a) = _
      rw [if_neg hd8, if_neg h58]
    refine ⟨26, t, by decide, ((save.trans read).trans stExp).trans (stU.trans stT),
      ⟨rfl, (tReg .x31 (by decide)).trans ((eKeep .x31 (by decide)).trans src),
        (tReg .x3 (by decide)).trans ((eKeep .x3 (by decide)).trans dst),
        (tReg .x8 (by decide)).trans ((eKeep .x8 (by decide)).trans ht),
        (tReg .x20 (by decide)).trans ((eKeep .x20 (by decide)).trans rr),
        (tReg .x21 (by decide)).trans ((eKeep .x21 (by decide)).trans ro),
        fun _ => (tReg .x24 (by decide)).trans ((eKeep .x24 (by decide)).trans rd),
        ?_, (tReg .x27 (by decide)).trans e27,
        (tReg .x25 (by decide)).trans ((eKeep .x25 (by decide)).trans rl),
        (tReg .x18 (by decide)).trans e18, (tReg .x19 (by decide)).trans e19, tTop⟩,
      tHi,
      Prod.ext ((tMem 0x2240 (by decide) (by decide)).trans (congrArg Prod.fst eNode.1))
        ((tMem 0x2248 (by decide) (by decide)).trans (congrArg Prod.snd eNode.1)),
      (tMem 0x2250 (by decide) (by decide)).trans eNode.2,
      (tReg .x9 (by decide)).trans (eKeep .x9 (by decide)),
      (tReg .x22 (by decide)).trans (eKeep .x22 (by decide)),
      (tReg .x23 (by decide)).trans (eKeep .x23 (by decide)), ?_⟩
    · change e.getReg .x26 ^^^ 1#64 = _
      rw [eKeep .x26 (by decide), rx]; exact (xor_index index hi).1
    · intro a ha h58 _ hd8
      exact (tMem a h58 hd8).trans (memB a (by omega))
  · let t := sibFinish.res.toState e
    have stT : Steps image e 2 2 t :=
      path_steps sibFinish trivial (pin_entry (init_entry e (ePc.trans (if_neg hw))) rfl)
    have tReg (r : Reg) (hr : r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x27, .x31] : List Reg)) :
        t.getReg r = e.getReg r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with q|q|q|q|q|q|q|q|q|q|q|q|q <;> subst r <;> rfl
    have tTop : t.getMem 0x24d8 = topBit64 sib.2.2 := by
      change (0 : Word) = topBit64 sibTop
      simp only [sibTop, hw]; rfl
    have tHi : t.getMem 0x2458 = (if wide then hiWord >>> (1 : Nat) else hiWord) := by
      rw [if_neg hw]; exact eHiMem
    have tMem (a : Word) (hd8 : a ≠ 0x24d8) : t.getMem a = e.getMem a := by
      change (if a = 0x24d8 then _ else e.getMem a) = _
      rw [if_neg hd8]
    refine ⟨22, t, by decide, ((save.trans read).trans stExp).trans stT,
      ⟨rfl, (tReg .x31 (by decide)).trans ((eKeep .x31 (by decide)).trans src),
        (tReg .x3 (by decide)).trans ((eKeep .x3 (by decide)).trans dst),
        (tReg .x8 (by decide)).trans ((eKeep .x8 (by decide)).trans ht),
        (tReg .x20 (by decide)).trans ((eKeep .x20 (by decide)).trans rr),
        (tReg .x21 (by decide)).trans ((eKeep .x21 (by decide)).trans ro),
        fun _ => (tReg .x24 (by decide)).trans ((eKeep .x24 (by decide)).trans rd),
        ?_, (tReg .x27 (by decide)).trans e27,
        (tReg .x25 (by decide)).trans ((eKeep .x25 (by decide)).trans rl),
        (tReg .x18 (by decide)).trans e18, (tReg .x19 (by decide)).trans e19, tTop⟩,
      tHi,
      Prod.ext ((tMem 0x2240 (by decide)).trans (congrArg Prod.fst eNode.1))
        ((tMem 0x2248 (by decide)).trans (congrArg Prod.snd eNode.1)),
      (tMem 0x2250 (by decide)).trans eNode.2,
      (tReg .x9 (by decide)).trans (eKeep .x9 (by decide)),
      (tReg .x22 (by decide)).trans (eKeep .x22 (by decide)),
      (tReg .x23 (by decide)).trans (eKeep .x23 (by decide)), ?_⟩
    · change e.getReg .x26 ^^^ 1#64 = _
      rw [eKeep .x26 (by decide), rx]; exact (xor_index index hi).1
    · intro a ha _ _ hd8
      exact (tMem a hd8).trans (memB a (by omega))

private theorem sigAddr_bounds (ptr j : Nat) (hj : j ≤ 6) (bound : ptr + 112 ≤ 0x2000) :
    let a := BitVec.ofNat 64 (ptr + 16 * j)
    a.toNat < 0x2000 ∧ (a + 8).toNat < 0x2000 := by
  intro a
  constructor
  · change (BitVec.ofNat 64 (ptr + 16 * j)).toNat < _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]; omega
  · change (BitVec.ofNat 64 (ptr + 16 * j) + BitVec.ofNat 64 8).toNat < _
    rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt_small _ (by omega))]; omega

private theorem edge_step (answer : Tape) (i : Nat) {s : MachineState}
    {ri ow leaf d ptr : Nat} {tree hiWord : Word} {cur : Node129} {sibLow : Node}
    (head : EdgeHead s ri ow leaf d tree ptr cur) (hr : ri < 8) (ho : ow < 64) (hl : leaf < 64)
    (hd : d < bgsDepth ri) (ptrAlign : ptr % 8 = 0) (ptrBound : ptr + 112 ≤ 0x2000)
    (ed : Nat) (ed_le : ed ≤ edgeLimit ri d)
    (digit : s.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d)) = BitVec.ofNat 64 ed)
    (auth : nodeAt s (BitVec.ofNat 64 (ptr + 16 * (bgsDepth ri - d))) = sibLow)
    (roundHiMem : s.getMem 0x2458 = hiWord) :
    let idx := leaf / 2 ^ (maxDepth ri - d)
    let cd := edgeLimit ri d
    let wide := stepWide (cd - ed)
    let sibling : Node129 := (sibLow.1, sibLow.2, if wide then hiWord.extractLsb' 0 1 else 0#1)
    let ours := BgsChain.chainOn .path answer ri ow d idx tree cd i 0 cur
    let sib := BgsChain.chainOn .sibling answer ri ow d (idx ^^^ 1) tree ed (i + cd) (cd - ed) sibling
    let out := bgsMergeOut ri d (answer (i + cd + ed) (bgsMergeQuery ri ow d idx tree ours sib))
    ∃ k c t, k ≤ 110 + 37 * (cd + ed) ∧ c ≤ 240 + 166 * (cd + ed) ∧
      Trace image answer i s k c (cd + ed + 1) (cd + ed + 1) t ∧
      t.pc = (if d = 0 then 0x191c else 0x169c) ∧
      t.getReg .x24 = BitVec.ofNat 64 (d - 1) ∧ t.getReg .x31 = 0x2000 ∧
      t.getReg .x3 = 0x2200 ∧ t.getReg .x8 = tree ∧ t.getReg .x20 = BitVec.ofNat 64 ri ∧
      t.getReg .x21 = BitVec.ofNat 64 ow ∧ (t.getReg .x18, t.getReg .x19) = node129To128 out ∧
      t.getMem 0x24d0 = topBit64 out.2.2 ∧
      t.getMem 0x2458 = (if wide then hiWord >>> (1 : Nat) else hiWord) ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧
      EdgeMem s t := by
  intro idx cd wide sibling ours sib out
  have dep := depth_bounds ri
  have dn : d < 6 := by omega
  have dc := edgeLimit_lt ri d hd
  have hi : idx < 64 := (Nat.div_le_self _ _).trans_lt hl
  obtain ⟨kp, start, kpB, prep, enter, keep, keepHi⟩ := depth_prep head hr hl hd
  obtain ⟨p, path, ppc, ps, pd, pt, pr, po, pdepth, pidx, plim, pnode, ptop, pkeep, _⟩ :=
    BgsChain.loop .path answer ri ow d idx cd tree hr ho dn hi dc cd i 0 (Nat.zero_add _) start cur enter
  have mem := (frameEdge keep).trans (frameEdge pkeep)
  have pHi : p.getMem 0x2458 = hiWord :=
    (pkeep.mem 0x2458 (by decide) (by decide) (by decide) (by decide)).trans (keepHi.trans roundHiMem)
  have da : (BitVec.ofNat 64 (0x22e0 + 8 * d)).toNat = 0x22e0 + 8 * d :=
    Nat.mod_eq_of_lt (word_lt_small _ (by omega))
  let a := BitVec.ofNat 64 (ptr + 16 * (bgsDepth ri - d))
  have ha := sigAddr_bounds ptr (bgsDepth ri - d) (by omega) ptrBound
  obtain ⟨ks, b, ksB, preSib, enterSib, bHi, saved, savedTop, br₀, br₁, br₂, bmem⟩ :=
    sibling_prep ppc ps pd pt pr po (pdepth (by decide)) pidx plim
      (pkeep.sigPtr.trans (keep.sigPtr.trans head.sigReg)) pnode ptop hd hr hi dc ed_le ptrAlign ptrBound
      ((mem _ (by decide) (by decide) (by decide) (by decide)).trans head.maxReg)
      pHi
      ((mem _ (Or.inr (by rw [da]; omega))
        (by intro he; rw [he] at da; change 0x2458 = _ at da; omega)
        (by intro he; rw [he] at da; change 0x24d0 = _ at da; omega)
        (by intro he; rw [he] at da; change 0x24d8 = _ at da; omega)).trans digit)
      ((Prod.ext (mem.input a ha.1) (mem.input (a + 8) ha.2)).trans auth)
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
  have tHi : t.getMem 0x2458 = (if wide then hiWord >>> (1 : Nat) else hiWord) :=
    (frame.mem 0x2458 (by decide) (by decide) (by decide) (by decide)).trans
      ((mkeep.mem 0x2458 (by decide) (by decide) (by decide) (by decide)).trans bHi)
  have all := Trace.ordinary prep ((path.trans (Trace.ordinary preSib siblingPath)).trans
    (show Trace image answer (i + (cd + ed)) m k c 1 1 t from by rw [← Nat.add_assoc]; exact merge))
  refine ⟨_, _, t, ?_, ?_, all, pc, dep, src, dst, ta, rri, row, nd, nt, tHi,
    frame.uIdx.trans (mkeep.uIdx.trans (br₀.trans (pkeep.uIdx.trans keep.uIdx))),
    frame.leaf.trans (mkeep.leaf.trans (br₁.trans (pkeep.leaf.trans keep.leaf))),
    frame.sigPtr.trans (mkeep.sigPtr.trans (br₂.trans (pkeep.sigPtr.trans keep.sigPtr))),
    mem.trans (bmem.trans ((frameEdge mkeep).trans (frameEdge frame)))⟩
  · norm_num [BgsChain.steps, BgsChain.requestSteps] at *; omega
  · norm_num [BgsChain.steps, BgsChain.requestSteps] at *; omega

/-! ### Round Slot-Width Helpers & Edge Loop -/

def roundCap (ri : Fin 8) : Nat := if ri.val = 7 then 4 else 5

def roundHiBits (sig : Sig) (ri : Fin 8) : BitVec (roundCap ri) :=
  if h : ri.val = 7 then cast (congrArg BitVec (show 4 = roundCap ri by simp [roundCap, h])) sig.bgs7.hi
  else cast (congrArg BitVec (show 5 = roundCap ri by simp [roundCap, h]))
    (sig.bgs6 ⟨ri.val, by have := ri.isLt; omega⟩).hi

def roundSlotWide (dec : HMsgDecoded) (ri : Fin 8) : Fin (bgsDepth ri.val + 1) → Bool :=
  if h : ri.val = 7 then
    fun j => bgs5SlotWide dec.cw7 ⟨j.val, by simpa [bgsDepth, h] using j.isLt⟩
  else
    fun j => bgs6SlotWide (dec.cws6 ⟨ri.val, by have := ri.isLt; omega⟩)
      ⟨j.val, by simpa [bgsDepth, h] using j.isLt⟩

def roundGuardLow (sig : Sig) (ri : Fin 8) : Node :=
  if h : ri.val < 7 then (sig.bgs6 ⟨ri.val, h⟩).guard else sig.bgs7.guard

def roundAuthLow (sig : Sig) (ri : Fin 8) (j : Nat) : Node :=
  if h : ri.val < 7 then
    if hj : j < 6 then (sig.bgs6 ⟨ri.val, h⟩).edges ⟨j, hj⟩ else (0, 0)
  else if hj : j < 5 then sig.bgs7.edges ⟨j, hj⟩ else (0, 0)

def roundGuard (dec : HMsgDecoded) (sig : Sig) (ri : Fin 8) : Node129 :=
  let low := roundGuardLow sig ri
  (low.1, low.2, unpackWideBit (roundSlotWide dec ri) (roundHiBits sig ri) ⟨0, by
    have := (depth_bounds ri.val).1; omega⟩)

def roundAuth (dec : HMsgDecoded) (sig : Sig) (ri : Fin 8) (j : Nat) : Node129 :=
  let low := roundAuthLow sig ri j
  if hj : j < bgsDepth ri.val then
    (low.1, low.2, unpackWideBit (roundSlotWide dec ri) (roundHiBits sig ri) ⟨j + 1, by omega⟩)
  else (0, 0, 0)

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
      bgsMergeOut ri d (answer (pos + lim + ed) (bgsMergeQuery ri ow d idx tree left right))
    else cur

private def exponent (dec : HMsgDecoded) (ri : Fin 8) (d : Nat) : Nat :=
  if hr : ri.val < 7 then
    if hd : d < 7 then unrankCw6 (dec.cws6 ⟨ri.val, hr⟩) ⟨d, hd⟩ else 0
  else if hd : d < 6 then unrankCw5 dec.cw7 ⟨d, hd⟩ else 0

private theorem roundSlotWide_guard (dec : HMsgDecoded) (ri : Fin 8) :
    roundSlotWide dec ri ⟨0, by have := (depth_bounds ri.val).1; omega⟩ =
      stepWide (guardLimit ri.val - exponent dec ri (bgsDepth ri.val)) := by
  by_cases h7 : ri.val = 7
  · simp [roundSlotWide, h7, bgs5SlotWide, guardLimit, bgsDepth, bgsCAt, bgsC5, exponent]
  · have hr : ri.val < 7 := by have := ri.isLt; omega
    simp [roundSlotWide, h7, hr, bgs6SlotWide, guardLimit, bgsDepth, bgsCAt, bgsC6, exponent]

private theorem roundSlotWide_edge (dec : HMsgDecoded) (ri : Fin 8) (n : Nat) (hn : n < bgsDepth ri.val) :
    roundSlotWide dec ri ⟨n + 1, by omega⟩ =
      stepWide (edgeLimit ri.val (maxDepth ri.val - n) - exponent dec ri (maxDepth ri.val - n)) := by
  by_cases h7 : ri.val = 7
  · have hn5 : n < 5 := by simpa [bgsDepth, h7] using hn
    simp [roundSlotWide, h7, bgs5SlotWide, edgeLimit, maxDepth, bgsDepth, bgsCAt, exponent,
      show 4 - n < 6 by omega]
  · have hr : ri.val < 7 := by have := ri.isLt; omega
    have hn6 : n < 6 := by simpa [bgsDepth, h7] using hn
    simp [roundSlotWide, h7, hr, bgs6SlotWide, edgeLimit, maxDepth, bgsDepth, bgsCAt, exponent,
      show 5 - n < 7 by omega]

private structure EdgeCursor (s : MachineState) (dec : HMsgDecoded) (sig : Sig)
    (ri : Fin 8) (ow leaf k : Nat) (tree : Word) (ptr : Nat) (node : Node129) : Prop where
  pc : s.pc = if k < bgsDepth ri.val then 0x169c else 0x191c
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x8 = tree
  riReg : s.getReg .x20 = BitVec.ofNat 64 ri.val
  owReg : s.getReg .x21 = BitVec.ofNat 64 ow
  leafReg : s.getReg .x22 = BitVec.ofNat 64 leaf
  sigReg : s.getReg .x23 = BitVec.ofNat 64 ptr
  depthReg : s.getReg .x24 = BitVec.ofNat 64 (maxDepth ri.val - k)
  nodeRegs : (s.getReg .x18, s.getReg .x19) = node129To128 node
  nodeTop : s.getMem 0x24d0 = topBit64 node.2.2
  roundHi : s.getMem 0x2458 =
    (roundHiBits sig ri).zeroExtend 64 >>> widePrefix (roundSlotWide dec ri) (k + 1)

private theorem edge_loop (answer : Tape) (i : Nat) (dec : HMsgDecoded) (sig : Sig)
    (ri : Fin 8) (ow leaf ptr : Nat) (tree : Word) (leafNode : Node129) (s : MachineState)
    (head : EdgeCursor s dec sig ri ow leaf 0 tree ptr leafNode)
    (owBound : ow < 64) (leafBound : leaf < 64)
    (ptrAlign : ptr % 8 = 0) (ptrBound : ptr + 112 ≤ 0x2000)
    (eBound : ∀ d < bgsDepth ri.val, exponent dec ri d ≤ edgeLimit ri.val d)
    (digits : ∀ d < bgsDepth ri.val, s.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d)) = BitVec.ofNat 64 (exponent dec ri d))
    (maxMem : s.getMem 0x24b8 = BitVec.ofNat 64 (maxDepth ri.val))
    (signature : ∀ j < bgsDepth ri.val, nodeAt s (BitVec.ofNat 64 (ptr + 16 * (j + 1))) = roundAuthLow sig ri j)
    (n : Nat) (hn : n ≤ bgsDepth ri.val) :
    ∃ k c t, k ≤ 110 * n + 37 * edgeCalls ri.val (exponent dec ri) n ∧
      c ≤ 240 * n + 166 * edgeCalls ri.val (exponent dec ri) n ∧
      Trace image answer i s k c (edgeCalls ri.val (exponent dec ri) n) (edgeCalls ri.val (exponent dec ri) n) t ∧
      EdgeCursor t dec sig ri ow leaf n tree ptr
        (edgeOn answer i tree ri.val ow leaf (exponent dec ri) (roundAuth dec sig ri) leafNode n) ∧
      t.getReg .x9 = s.getReg .x9 ∧ EdgeMem s t := by
  have dep := depth_bounds ri.val
  have hcap : roundCap ri ≤ 64 := by unfold roundCap; split_ifs <;> decide
  induction n with
  | zero => exact ⟨0, 0, s, Nat.zero_le _, Nat.zero_le _, .empty _ _, head, rfl, fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    have hn' : n < bgsDepth ri.val := by omega
    let d := maxDepth ri.val - n
    have hd : d < bgsDepth ri.val := by unfold d maxDepth; omega
    have deq : bgsDepth ri.val - d = n + 1 := by unfold d maxDepth; omega
    have hv : maxDepth ri.val - d = n := by unfold d maxDepth; omega
    obtain ⟨sk, sc, m, hk, hc, part, ready, own, keep⟩ := ih (by omega)
    have mhead : EdgeHead m ri.val ow leaf d tree ptr
        (edgeOn answer i tree ri.val ow leaf (exponent dec ri) (roundAuth dec sig ri) leafNode n) :=
      ⟨ready.pc.trans (if_pos hn'), ready.src, ready.dst, ready.treeReg, ready.riReg, ready.owReg,
        ready.leafReg, ready.sigReg, ready.depthReg,
        (keep _ (by decide) (by decide) (by decide) (by decide)).trans maxMem,
        congrArg Prod.fst ready.nodeRegs, congrArg Prod.snd ready.nodeRegs, ready.nodeTop⟩
    have readDigit : m.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d)) = BitVec.ofNat 64 (exponent dec ri d) := by
      have da : (BitVec.ofNat 64 (0x22e0 + 8 * d)).toNat = 0x22e0 + 8 * d :=
        Nat.mod_eq_of_lt (word_lt_small _ (by omega))
      rw [keep _ (Or.inr (by rw [da]; omega))
        (by intro eq; rw [eq] at da; change 0x2458 = _ at da; omega)
        (by intro eq; rw [eq] at da; change 0x24d0 = _ at da; omega)
        (by intro eq; rw [eq] at da; change 0x24d8 = _ at da; omega)]
      exact digits d hd
    let a := BitVec.ofNat 64 (ptr + 16 * (n + 1))
    have addr := sigAddr_bounds ptr (n + 1) (by omega) ptrBound
    have readAuth : nodeAt m (BitVec.ofNat 64 (ptr + 16 * (bgsDepth ri.val - d))) = roundAuthLow sig ri n := by
      rw [deq]
      exact (Prod.ext (keep.input a addr.1) (keep.input (a + 8) addr.2)).trans (signature n hn')
    let hiW := (roundHiBits sig ri).zeroExtend 64 >>> widePrefix (roundSlotWide dec ri) (n + 1)
    obtain ⟨k, c, t, sk', sc', path, pc, depReg, src, dst, ta, rri, row, node, top, tHi, owner, leafReg, ptrReg, frame⟩ :=
      edge_step answer (i + edgeCalls ri.val (exponent dec ri) n) mhead ri.isLt owBound leafBound hd ptrAlign ptrBound
        (exponent dec ri d) (eBound d hd) readDigit readAuth ready.roundHi
    have hwide : stepWide (edgeLimit ri.val d - exponent dec ri d) =
        roundSlotWide dec ri ⟨n + 1, by omega⟩ := (roundSlotWide_edge dec ri n hn').symm
    have hsibEq : (roundAuthLow sig ri n).1 = (roundAuth dec sig ri n).1 ∧
        (roundAuthLow sig ri n).2 = (roundAuth dec sig ri n).2.1 ∧
        (if stepWide (edgeLimit ri.val d - exponent dec ri d) then hiW.extractLsb' 0 1 else 0#1) =
          (roundAuth dec sig ri n).2.2 := by
      refine ⟨by unfold roundAuth; rw [dif_pos hn'], by unfold roundAuth; rw [dif_pos hn'], ?_⟩
      unfold roundAuth
      rw [dif_pos hn', hwide, unpackWideBit]
      by_cases hw : roundSlotWide dec ri ⟨n + 1, by omega⟩ = true
      · rw [if_pos hw, if_pos hw]
        apply BitVec.eq_of_toNat_eq
        have hlt : (roundHiBits sig ri).toNat < 2 ^ 64 :=
          lt_of_lt_of_le (roundHiBits sig ri).isLt (Nat.pow_le_pow_right (by decide) hcap)
        rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight,
          BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt,
          Nat.shiftRight_zero, widePrefix_rank (roundSlotWide dec ri) ⟨n + 1, by omega⟩,
          Nat.shiftRight_eq_div_pow]
      · rw [if_neg hw, if_neg hw]
    have hsibNode : ((roundAuthLow sig ri n).1, (roundAuthLow sig ri n).2,
        if stepWide (edgeLimit ri.val d - exponent dec ri d) then hiW.extractLsb' 0 1 else 0#1) =
        roundAuth dec sig ri n :=
      Prod.ext hsibEq.1 (Prod.ext hsibEq.2.1 hsibEq.2.2)
    have htHiEq : (if stepWide (edgeLimit ri.val d - exponent dec ri d) then hiW >>> (1 : Nat) else hiW) =
        (roundHiBits sig ri).zeroExtend 64 >>> widePrefix (roundSlotWide dec ri) (n + 2) := by
      rw [hwide, widePrefix_succ (roundSlotWide dec ri) ⟨n + 1, by omega⟩]
      by_cases hw : roundSlotWide dec ri ⟨n + 1, by omega⟩ = true
      · rw [if_pos hw, if_pos hw]; exact word_shr_add _ _ 1
      · rw [if_neg hw, if_neg hw, Nat.add_zero]
    have calls : edgeCalls ri.val (exponent dec ri) (n + 1) =
        edgeCalls ri.val (exponent dec ri) n + (edgeLimit ri.val d + exponent dec ri d + 1) := by
      rw [edgeCalls, if_pos hn']
    refine ⟨_, _, t, ?_, ?_, (part.trans path).costs rfl rfl calls.symm calls.symm,
      ⟨?_, src, dst, ta, rri, row, leafReg.trans ready.leafReg, ptrReg.trans ready.sigReg, ?_, ?_, ?_,
        tHi.trans htHiEq⟩,
      owner.trans own, keep.trans frame⟩
    · rw [calls]; omega
    · rw [calls]; omega
    · rw [pc]
      have eq : d = 0 ↔ ¬n + 1 < bgsDepth ri.val := by dsimp [d, maxDepth]; omega
      by_cases last : d = 0
      · rw [if_pos last, if_neg (eq.mp last)]
      · rw [if_neg last, if_pos (by dsimp [d, maxDepth] at last; omega)]
    · rwa [show d - 1 = maxDepth ri.val - (n + 1) by dsimp [d]; omega] at depReg
    · rw [edgeOn, if_pos hn']
      rw [hv, hsibNode] at node
      exact node
    · rw [edgeOn, if_pos hn']
      rw [hv, hsibNode] at top
      exact top

/-! ### Full Round (`0x135c..0x191c`) -/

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
      if ri.val = 7 then 64 else 58 := by
  by_cases hr : ri.val < 7
  · have ne : ri.val ≠ 7 := by omega
    let e := unrankCw6 (dec.cws6 ⟨ri.val, hr⟩)
    have sum := unrankCw6_sum (dec.cws6 ⟨ri.val, hr⟩)
    rw [Fin.sum_univ_seven] at sum
    change e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 = 18 at sum
    have ex (j : Fin 7) : exponent dec ri j.val = e j := by unfold exponent; rw [dif_pos hr, dif_pos j.isLt]
    have ed : edgeCalls ri.val (exponent dec ri) 6 =
        0 + (7 + e 5 + 1) + (7 + e 4 + 1) + (5 + e 3 + 1) + (5 + e 2 + 1) + (5 + e 1 + 1) + (5 + e 0 + 1) := by
      simp only [edgeCalls, bgsDepth, ne, if_false, maxDepth, edgeLimit, bgsCAt, Nat.reduceLT,
        Nat.reduceSub, if_pos, dite_true, ← ex (5 : Fin 7), ← ex (4 : Fin 7), ← ex (3 : Fin 7),
        ← ex (2 : Fin 7), ← ex (1 : Fin 7), ← ex (0 : Fin 7)]
      rfl
    rw [show bgsDepth ri.val = 6 by simp [bgsDepth, ne], ed, show exponent dec ri 6 = e 6 from ex 6, if_neg ne]
    omega
  · have eq : ri.val = 7 := by have := ri.isLt; omega
    let e := unrankCw5 dec.cw7
    have sum := unrankCw5_sum dec.cw7
    rw [Fin.sum_univ_six] at sum
    change e 0 + e 1 + e 2 + e 3 + e 4 + e 5 = 22 at sum
    have ex (j : Fin 6) : exponent dec ri j.val = e j := by unfold exponent; rw [dif_neg hr, dif_pos j.isLt]
    have ed : edgeCalls ri.val (exponent dec ri) 5 =
        0 + (9 + e 4 + 1) + (7 + e 3 + 1) + (7 + e 2 + 1) + (7 + e 1 + 1) + (7 + e 0 + 1) := by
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
  pc : s.pc = 0x135c
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  tree : s.getReg .x8 = BitVec.ofNat 64 dec.treeIdx.val
  owner : s.getReg .x9 = BitVec.ofNat 64 dec.uIdx.val
  roundReg : s.getReg .x20 = BitVec.ofNat 64 ri.val
  childReg : (s.getReg .x18, s.getReg .x19) = node129To128 child
  childTop : s.getMem 0x24d0 = topBit64 child.2.2
  leaves : ∀ j : Fin 8, s.getMem (BitVec.ofNat 64 (0x2260 + 8 * j.val)) = BitVec.ofNat 64 (dec.leafAt j)
  codewords : ∀ j : Fin 8, s.getMem (BitVec.ofNat 64 (0x22a0 + 8 * j.val)) = BitVec.ofNat 64 (codewordAt dec j)

private def baseDivisor (ri : Fin 8) : Nat := if ri.val = 7 then 74 else 324
private def rankPrefix (ri : Fin 8) : Word := if ri.val = 7 then 0x149c else 0x13c8

shrincs_block roundInput0 := pathRun {} image 0x13c8 30 0x135c (pin SymState.init .x20 0)
shrincs_block roundInput1 := pathRun {} image 0x13c8 30 0x135c (pin SymState.init .x20 1)
shrincs_block roundInput2 := pathRun {} image 0x13c8 30 0x135c (pin SymState.init .x20 2)
shrincs_block roundInput3 := pathRun {} image 0x13c8 30 0x135c (pin SymState.init .x20 3)
shrincs_block roundInput4 := pathRun {} image 0x13c8 30 0x135c (pin SymState.init .x20 4)
shrincs_block roundInput5 := pathRun {} image 0x13c8 30 0x135c (pin SymState.init .x20 5)
shrincs_block roundInput6 := pathRun {} image 0x13c8 30 0x135c (pin SymState.init .x20 6)
shrincs_block roundInput7 := pathRun {} image 0x149c 30 0x135c (pin SymState.init .x20 7)

private def roundPrep : Fin 8 → Result
  | ⟨0, _⟩ => roundInput0.res
  | ⟨1, _⟩ => roundInput1.res
  | ⟨2, _⟩ => roundInput2.res
  | ⟨3, _⟩ => roundInput3.res
  | ⟨4, _⟩ => roundInput4.res
  | ⟨5, _⟩ => roundInput5.res
  | ⟨6, _⟩ => roundInput6.res
  | ⟨7, _⟩ => roundInput7.res

shrincs_block guardPre0 := pathRun {} image 0x1584 22 0x1534 (pin SymState.init .x20 0)
shrincs_block guardPre1 := pathRun {} image 0x1584 22 0x1534 (pin SymState.init .x20 1)
shrincs_block guardPre2 := pathRun {} image 0x1584 22 0x1534 (pin SymState.init .x20 2)
shrincs_block guardPre3 := pathRun {} image 0x1584 22 0x1534 (pin SymState.init .x20 3)
shrincs_block guardPre4 := pathRun {} image 0x1584 22 0x1534 (pin SymState.init .x20 4)
shrincs_block guardPre5 := pathRun {} image 0x1584 22 0x1534 (pin SymState.init .x20 5)
shrincs_block guardPre6 := pathRun {} image 0x1584 22 0x1534 (pin SymState.init .x20 6)
shrincs_block guardPre7 := pathRun {} image 0x1584 22 0x1534 (pin SymState.init .x20 7)

private def guardPrep : Fin 8 → Result
  | ⟨0, _⟩ => guardPre0.res
  | ⟨1, _⟩ => guardPre1.res
  | ⟨2, _⟩ => guardPre2.res
  | ⟨3, _⟩ => guardPre3.res
  | ⟨4, _⟩ => guardPre4.res
  | ⟨5, _⟩ => guardPre5.res
  | ⟨6, _⟩ => guardPre6.res
  | ⟨7, _⟩ => guardPre7.res

shrincs_block guardOddChk := symRunAux {} (Images.verifyCode.drop 353) 0x1584 3 (pin SymState.init .x5 0x2000)
shrincs_block guardShiftHi := pathRun {} image 0x15a0 5 0x1590 (pin SymState.init .x5 0x2000)
shrincs_block guardFinish := pathRun {} image 0x15a4 2 0x15a0 (pin SymState.init .x5 0x2000)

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
      ∀ a : Word, a ≠ 0x24b0 → a ≠ 0x24b8 → a ≠ 0x24c0 → t.getMem a = s.getMem a := by
  intro t
  have en := pin_entry (init_entry s st.pc) st.roundReg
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
  have cb : codewordAt dec ri < 6804 := by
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
    rcases hr with h|h|h|h|h|h|h <;> subst r <;> fin_cases ri <;> first | rfl | exact st.roundReg.symm
  · intro a ha hb hc
    fin_cases ri <;> exact (show (if a = 0x24c0 then _ else if a = 0x24b8 then _ else
      if a = 0x24b0 then _ else s.getMem a) = _ by rw [if_neg hc, if_neg hb, if_neg ha])

private theorem unrank_round (s : MachineState) (dec : HMsgDecoded) (ri : Fin 8)
    (pc : s.pc = rankPrefix ri)
    (rankA : s.getReg .x6 = BitVec.ofNat 64 (codewordAt dec ri / baseDivisor ri))
    (rankB : s.getReg .x7 = BitVec.ofNat 64 (codewordAt dec ri % baseDivisor ri)) :
    ∃ k c t, k ≤ c ∧ c ≤ 1200 ∧ Steps image s k c t ∧ t.pc = 0x1534 ∧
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
    let a : Fin 21 := ⟨cw.val / 324, by have := cw.isLt; omega⟩
    let b : Fin 324 := ⟨cw.val % 324, Nat.mod_lt _ (by decide)⟩
    have hp : s.pc = 0x13c8 := pc.trans (if_neg ne)
    have ra : s.getReg .x6 = BitVec.ofNat 64 a.val := by
      simpa only [codewordAt, dif_pos hr, baseDivisor, if_neg ne] using rankA
    have rb : s.getReg .x7 = BitVec.ofNat 64 b.val := by
      simpa only [codewordAt, dif_pos hr, baseDivisor, if_neg ne] using rankB
    obtain ⟨ka, ca, sa, ha, ap, apc, bas, ar, atbl, areg, amem⟩ := groupA_path s a hp ra
    obtain ⟨kb, cb, t, hb, bp, bpc, btbl, bf⟩ := groupB_path sa b apc (ar.trans rb) bas
    have path := ap.trans bp
    have regs : RoundRegs s t := by
      intro r h
      have live : r ∈ preserveRegs := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with q|q|q|q|q|q|q|q|q <;> subst r <;> decide
      exact (bf.1 r live).trans (areg r live)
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
    refine ⟨_, _, t, cycles path, by omega, path, bpc,
      fun d hd => field d (by simpa [bgsDepth, ne] using Nat.lt_succ_of_lt hd), ?_, regs, ?_⟩
    · rw [show bgsDepth ri.val = 6 by simp [bgsDepth, ne]]
      exact field 6 (by decide)
    · intro addr ha
      exact (bf.2 _ (by omega)).trans (amem _ (by omega))
  · have eq : ri.val = 7 := by have := ri.isLt; omega
    let a : Fin 46 := ⟨dec.cw7.val / 74, by have := dec.cw7.isLt; omega⟩
    let b : Fin 74 := ⟨dec.cw7.val % 74, Nat.mod_lt _ (by decide)⟩
    have ra : s.getReg .x6 = BitVec.ofNat 64 a.val := by
      simpa only [codewordAt, dif_neg hr, baseDivisor, if_pos eq] using rankA
    have rb : s.getReg .x7 = BitVec.ofNat 64 b.val := by
      simpa only [codewordAt, dif_neg hr, baseDivisor, if_pos eq] using rankB
    obtain ⟨ka, ca, sa, ha, ap, apc, bas, ar, atbl, areg, amem⟩ := groupA5_path s a (pc.trans (if_pos eq)) ra
    obtain ⟨kb, cb, t, hb, bp, bpc, btbl, bf⟩ := groupB5_path sa b apc (ar.trans rb) bas
    have path := ap.trans bp
    have regs : RoundRegs s t := by
      intro r h
      have live : r ∈ preserveRegs := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with q|q|q|q|q|q|q|q|q <;> subst r <;> decide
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
        rw [e]; exact btbl j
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

def roundOn (answer : Tape) (i : Nat) (dec : HMsgDecoded) (ri : Fin 8)
    (sig : Sig) (child : Node129) : Node129 :=
  let tree := BitVec.ofNat 64 dec.treeIdx.val
  let ow := ownerOf dec ri
  let leaf := dec.leafAt ri
  let e := exponent dec ri
  let ec := e (bgsDepth ri.val)
  let guard := BgsChain.chainOn .guard answer ri.val ow 0 leaf tree ec i (guardLimit ri.val - ec) (roundGuard dec sig ri)
  let root := node128To129 (loNode (answer (i + ec) (reqBgsLeaf ri.val ow leaf tree guard child)))
  edgeOn answer (i + ec + 1) tree ri.val ow leaf e (roundAuth dec sig ri) root (bgsDepth ri.val)

private theorem guard_pre_run (s : MachineState) (ri : Fin 8) (hp : s.pc = 0x1534)
    (rr : s.getReg .x20 = BitVec.ofNat 64 ri.val) :
    let t := (guardPrep ri).toState s
    ∃ k c, k ≤ 22 ∧ c ≤ 28 ∧ Steps image s k c t := by
  intro t
  have en := pin_entry (init_entry s hp) rr
  refine ⟨(guardPrep ri).steps, (guardPrep ri).cycles, ?_, ?_, ?_⟩
  · fin_cases ri <;> decide
  · fin_cases ri <;> decide
  · fin_cases ri
    · exact path_steps guardPre0 trivial en
    · exact path_steps guardPre1 trivial en
    · exact path_steps guardPre2 trivial en
    · exact path_steps guardPre3 trivial en
    · exact path_steps guardPre4 trivial en
    · exact path_steps guardPre5 trivial en
    · exact path_steps guardPre6 trivial en
    · exact path_steps guardPre7 trivial en

structure RoundDone (s : MachineState) (dec : HMsgDecoded) (sig : Sig) (ri : Fin 8) (node : Node129) : Prop where
  pc : s.pc = 0x191c
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  tree : s.getReg .x8 = BitVec.ofNat 64 dec.treeIdx.val
  owner : s.getReg .x9 = BitVec.ofNat 64 dec.uIdx.val
  roundReg : s.getReg .x20 = BitVec.ofNat 64 ri.val
  nodeRegs : (s.getReg .x18, s.getReg .x19) = node129To128 node
  nodeTop : s.getMem 0x24d0 = topBit64 node.2.2
  roundHiLeft : s.getMem 0x2458 =
    (roundHiBits sig ri).zeroExtend 64 >>> wideTotal (roundSlotWide dec ri)

structure RoundSigMemory (s : MachineState) (sig : Sig) (mask : Word) : Prop where
  topMask : s.getMem 0x2408 = mask
  guard : ∀ ri : Fin 8, nodeAt s (BitVec.ofNat 64 (roundPtr ri)) = roundGuardLow sig ri
  edge : ∀ (ri : Fin 8) (n : Nat), n < bgsDepth ri.val →
    nodeAt s (BitVec.ofNat 64 (roundPtr ri + 16 * (n + 1))) = roundAuthLow sig ri n
  hiExtract : ∀ ri : Fin 8,
    (mask >>> (5 * ri.val)) &&& BitVec.ofNat 64 (if ri.val = 7 then 15 else 31) =
      (roundHiBits sig ri).zeroExtend 64

private theorem roundPtr_bound (ri : Fin 8) : roundPtr ri % 8 = 0 ∧ roundPtr ri + 112 ≤ 0x2000 := by
  fin_cases ri <;> decide

private theorem round_run (answer : Tape) (i : Nat) {s : MachineState} {dec : HMsgDecoded}
    {ri : Fin 8} {child : Node129} (st : RoundHead s dec ri child) (sig : Sig) (mask : Word)
    (sigMem : RoundSigMemory s sig mask) :
    ∃ k c t, k ≤ 5000 ∧ c ≤ 15000 ∧
      Trace image answer i s k c (if ri.val = 7 then 65 else 59) (if ri.val = 7 then 65 else 59) t ∧
      RoundDone t dec sig ri (roundOn answer i dec ri sig child) ∧ RoundMem s t ∧
      t.getMem 0x2450 = s.getMem 0x2450 := by
  let p := (roundPrep ri).toState s
  let e := exponent dec ri
  let ec := e (bgsDepth ri.val)
  let cg := guardLimit ri.val
  let leaf := dec.leafAt ri
  let ow := ownerOf dec ri
  let tree := BitVec.ofNat 64 dec.treeIdx.val
  let ptr := roundPtr ri
  have depth := depth_bounds ri.val
  have hcap : roundCap ri ≤ 64 := by unfold roundCap; split_ifs <;> decide
  obtain ⟨kp, cp, kpB, cpB, pre, ppc, prow, pleaf, phia, plob, pmx, pcl, preg, pkeep⟩ := round_input st
  obtain ⟨ku, cu, u, kuB, cuB, unr, upc, udig, uguard, ureg, umem⟩ := unrank_round p dec ri ppc phia plob
  have ukeep : RoundMem s u := fun a ha _ _ h2 h3 h4 _ _ => (umem a (by omega)).trans (pkeep a h2 h3 h4)
  have ulive (r : Reg) (h : r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x31] : List Reg)) : u.getReg r = s.getReg r := by
    refine (ureg r ?_).trans (preg r h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with q|q|q|q|q|q|q <;> subst r <;> decide
  have urow : u.getReg .x21 = BitVec.ofNat 64 ow := (ureg _ (by decide)).trans prow
  have uleaf : u.getReg .x22 = BitVec.ofNat 64 leaf := (ureg _ (by decide)).trans pleaf
  have umax : u.getMem 0x24b8 = BitVec.ofNat 64 (maxDepth ri.val) := (umem _ (by decide)).trans pmx
  have ulim : u.getMem 0x24c0 = BitVec.ofNat 64 cg := (umem _ (by decide)).trans pcl
  have utop' : u.getMem 0x24d0 = topBit64 child.2.2 :=
    ((umem _ (by decide)).trans (pkeep _ (by decide) (by decide) (by decide))).trans st.childTop
  have ufts : u.getMem 0x2408 = mask :=
    (ukeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sigMem.topMask
  let g0 := (guardPrep ri).toState u
  have rr : u.getReg .x20 = BitVec.ofNat 64 ri.val := (ulive _ (by decide)).trans st.roundReg
  obtain ⟨kg0, cg0, kg0B, cg0B, stG0⟩ := guard_pre_run u ri upc rr
  have g0Keep (r : Reg) (h : r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x31] : List Reg)) :
      g0.getReg r = u.getReg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with q|q|q|q|q|q|q|q|q <;> subst r <;> fin_cases ri <;> first | rfl | exact rr.symm
  have g0Mem (a : Word) (ha : a ≠ 0x2458) : g0.getMem a = u.getMem a := by
    fin_cases ri <;> exact if_neg ha
  have g0Pc : g0.pc = 0x1584 := by fin_cases ri <;> rfl
  have g0R5 : g0.getReg .x5 = 0x2000 := by fin_cases ri <;> rfl
  have g0Hi : g0.getMem 0x2458 = (roundHiBits sig ri).zeroExtend 64 := by
    have read : g0.getMem 0x2458 =
        (u.getMem 0x2408 >>> (5 * ri.val)) &&& BitVec.ofNat 64 (if ri.val = 7 then 15 else 31) := by
      fin_cases ri <;> rfl
    rw [read, ufts]
    exact sigMem.hiExtract ri
  have gb := exponent_le dec ri (bgsDepth ri.val) (Nat.le_refl _)
  have eb : ec ≤ cg := gb
  have g0Start : g0.getReg .x26 = BitVec.ofNat 64 (cg - ec) := by
    have read : g0.getReg .x26 = u.getMem 0x24c0 - u.getMem 0x2310 := by fin_cases ri <;> rfl
    rw [read, ulim, uguard, subOfNat _ _ eb]
  have g0Lim : g0.getReg .x27 = BitVec.ofNat 64 cg := by fin_cases ri <;> exact ulim
  have g0Ptr : g0.getReg .x23 = BitVec.ofNat 64 ptr := by fin_cases ri <;> rfl
  have loc := sigAddr_bounds ptr 0 (by decide) (roundPtr_bound ri).2
  have gp (j : Bool) :
      g0.getReg (if j then .x25 else .x24) = u.getMem (BitVec.ofNat 64 ptr + (if j then 8 else 0)) := by
    cases j <;> fin_cases ri <;> rfl
  have guardLo0 : g0.getReg .x24 = (roundGuardLow sig ri).1 := by
    have h : g0.getReg .x24 = u.getMem (BitVec.ofNat 64 ptr) := by
      have eq : g0.getReg .x24 = u.getMem (BitVec.ofNat 64 ptr + 0#64) := gp false
      simpa only [BitVec.add_zero] using eq
    rw [h]; exact (ukeep.input _ loc.1).trans (congrArg Prod.fst (sigMem.guard ri))
  have guardHi0 : g0.getReg .x25 = (roundGuardLow sig ri).2 := by
    have h := gp true
    change g0.getReg .x25 = u.getMem (BitVec.ofNat 64 ptr + 8) at h
    rw [h]; exact (ukeep.input _ loc.2).trans (congrArg Prod.snd (sigMem.guard ri))
  -- Now run guardOddChk -> optional guardShiftHi -> guardFinish
  let g1 := guardOddChk.res.toState g0
  have stG1 : Steps image g0 3 3 g1 :=
    block_steps guardOddChk (codeAt_drop image 0x1584 353 rfl (by decide)) trivial
      (pin_entry (init_entry g0 g0Pc) g0R5)
  have gWide : stepWide (cg - ec) = roundSlotWide dec ri ⟨0, by omega⟩ := (roundSlotWide_guard dec ri).symm
  have g1Pc : g1.pc = if roundSlotWide dec ri ⟨0, by omega⟩ then 0x1590 else 0x15a0 := by
    change (if (g0.getReg .x26 &&& 1#64) == 0#64 then (0x15a0 : Word) else 0x1590) = _
    rw [g0Start, mask_one _ (by have := guardLimit_lt ri.val; omega), ← gWide]
    unfold stepWide
    by_cases ho : (cg - ec) % 2 = 1
    · simp [ho]
    · have hev : (cg - ec) % 2 = 0 := by omega
      simp [hev]
  have reachG : ∃ kg g, kg ≤ 8 ∧ Steps image g0 kg kg g ∧
      BgsChain.Head .guard g ri.val ow 0 leaf (cg - ec) cg tree (roundGuard dec sig ri) ∧
      g.getMem 0x2458 = (roundHiBits sig ri).zeroExtend 64 >>> widePrefix (roundSlotWide dec ri) 1 ∧
      g.getReg .x23 = BitVec.ofNat 64 ptr ∧
      (∀ r ∈ ([.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x31] : List Reg), g.getReg r = u.getReg r) ∧
      (∀ a : Word, a ≠ 0x2458 → a ≠ 0x24d8 → g.getMem a = u.getMem a) := by
    have hpref1 : widePrefix (roundSlotWide dec ri) 1 = if roundSlotWide dec ri ⟨0, by omega⟩ then 1 else 0 := by
      have h := widePrefix_succ (roundSlotWide dec ri) ⟨0, by omega⟩
      simpa [widePrefix_zero] using h
    by_cases hw : roundSlotWide dec ri ⟨0, by omega⟩ = true
    · let g2 := guardShiftHi.res.toState g1
      let g := guardFinish.res.toState g2
      have st2 : Steps image g1 4 4 g2 :=
        path_steps guardShiftHi trivial (pin_entry (init_entry g1 (g1Pc.trans (if_pos hw))) rfl)
      have st3 : Steps image g2 1 1 g :=
        path_steps guardFinish trivial (pin_entry (init_entry g2 rfl) rfl)
      have gt : g.getMem 0x24d8 = topBit64 (roundGuard dec sig ri).2.2 := by
        change g0.getMem 0x2458 &&& 1#64 = _
        rw [g0Hi]
        have hz := zeroExtend_shr_bit0 hcap (roundHiBits sig ri) 0
        rw [BitVec.ushiftRight_zero] at hz
        rw [hz]
        unfold roundGuard unpackWideBit
        rw [if_pos hw, ← widePrefix_rank, widePrefix_zero]
      have ghi : g.getMem 0x2458 = (roundHiBits sig ri).zeroExtend 64 >>> widePrefix (roundSlotWide dec ri) 1 := by
        change g0.getMem 0x2458 >>> (1 : Nat) = _
        rw [g0Hi, hpref1, if_pos hw]
      refine ⟨8, g, by decide, (stG1.trans st2).trans st3,
        ⟨rfl, (g0Keep _ (by decide)).trans ((ulive _ (by decide)).trans st.src),
          (g0Keep _ (by decide)).trans ((ulive _ (by decide)).trans st.dst),
          (g0Keep _ (by decide)).trans ((ulive _ (by decide)).trans st.tree),
          (g0Keep _ (by decide)).trans rr, (g0Keep _ (by decide)).trans urow, fun h => (h rfl).elim,
          (g0Keep _ (by decide)).trans uleaf, g0Start, g0Lim, guardLo0, guardHi0, gt⟩,
        ghi, g0Ptr, ?_, ?_⟩
      · intro r hr
        have eq : g.getReg r = g0.getReg r := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with q|q|q|q|q|q|q|q|q <;> subst r <;> rfl
        exact eq.trans (g0Keep r hr)
      · intro a h58 hd8
        change (if a = 0x24d8 then _ else if a = 0x2458 then _ else g0.getMem a) = u.getMem a
        rw [if_neg hd8, if_neg h58]
        exact g0Mem a h58
    · let g := guardFinish.res.toState g1
      have st3 : Steps image g1 1 1 g :=
        path_steps guardFinish trivial (pin_entry (init_entry g1 (g1Pc.trans (if_neg hw))) rfl)
      have gt : g.getMem 0x24d8 = topBit64 (roundGuard dec sig ri).2.2 := by
        change (0 : Word) = _
        unfold roundGuard unpackWideBit
        rw [if_neg hw]; rfl
      have ghi : g.getMem 0x2458 = (roundHiBits sig ri).zeroExtend 64 >>> widePrefix (roundSlotWide dec ri) 1 := by
        rw [hpref1, if_neg hw, BitVec.ushiftRight_zero]
        exact g0Hi
      refine ⟨4, g, by decide, stG1.trans st3,
        ⟨rfl, (g0Keep _ (by decide)).trans ((ulive _ (by decide)).trans st.src),
          (g0Keep _ (by decide)).trans ((ulive _ (by decide)).trans st.dst),
          (g0Keep _ (by decide)).trans ((ulive _ (by decide)).trans st.tree),
          (g0Keep _ (by decide)).trans rr, (g0Keep _ (by decide)).trans urow, fun h => (h rfl).elim,
          (g0Keep _ (by decide)).trans uleaf, g0Start, g0Lim, guardLo0, guardHi0, gt⟩,
        ghi, g0Ptr, ?_, ?_⟩
      · intro r hr
        have eq : g.getReg r = g0.getReg r := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with q|q|q|q|q|q|q|q|q <;> subst r <;> rfl
        exact eq.trans (g0Keep r hr)
      · intro a h58 hd8
        change (if a = 0x24d8 then _ else g0.getMem a) = u.getMem a
        rw [if_neg hd8]
        exact g0Mem a h58
  obtain ⟨kg, g, kgB, stG, gHead, gHi, gPtr, gKeep, gMem⟩ := reachG
  have riB := ri.isLt
  have owB := owner_bound dec ri
  have lfB := leaf_bound dec ri
  obtain ⟨doneG, pathG, gpc, gs, gd, gtree, gri, gow, _, gidx, _, gnode, gflag, frameG, childKeep⟩ :=
    BgsChain.loop .guard answer ri.val ow 0 leaf cg tree riB owB (by decide) lfB (guardLimit_lt _)
      ec i (cg - ec) (by omega) g (roundGuard dec sig ri) gHead
  have childVal : (doneG.getReg .x18, doneG.getReg .x19) = node129To128 child :=
    (childKeep rfl).1.trans ((Prod.ext
      ((gKeep .x18 (by decide)).trans (ulive .x18 (by decide)))
      ((gKeep .x19 (by decide)).trans (ulive .x19 (by decide)))).trans st.childReg)
  have childFlag : doneG.getMem 0x24d0 = topBit64 child.2.2 :=
    (childKeep rfl).2.trans ((gMem _ (by decide) (by decide)).trans utop')
  let guard := BgsChain.chainOn .guard answer ri.val ow 0 leaf tree ec i (cg - ec) (roundGuard dec sig ri)
  have gmax := ((frameEdge frameG) _ (by decide) (by decide) (by decide) (by decide)).trans
    ((gMem _ (by decide) (by decide)).trans umax)
  have leafHead : BgsLeafHead doneG ri.val ow leaf tree guard child :=
    ⟨gpc, gs, gd, gtree, gri, gow, gidx, congrArg Prod.fst gnode, congrArg Prod.snd gnode,
      congrArg Prod.fst childVal, congrArg Prod.snd childVal, gflag, childFlag, gmax⟩
  obtain ⟨m, pathL, mpc, ms, md, mt, mri, mow, mleaf, mdep, mnode, mtop, frameL⟩ :=
    bgs_leaf answer (i + ec) leafHead riB owB lfB
  have gm := (frameEdge frameG).trans (frameEdge frameL)
  have preMem : RoundMem s m := ukeep.trans (fun a h _ hr _ _ _ h₀ h₁ => (gm a (by omega) hr h₀ h₁).trans (gMem a hr h₁))
  let root := node128To129 (loNode (answer (i + ec) (reqBgsLeaf ri.val ow leaf tree guard child)))
  have mHi : m.getMem 0x2458 = (roundHiBits sig ri).zeroExtend 64 >>> widePrefix (roundSlotWide dec ri) 1 :=
    (frameL.mem 0x2458 (by decide) (by decide) (by decide) (by decide)).trans
      ((frameG.mem 0x2458 (by decide) (by decide) (by decide) (by decide)).trans gHi)
  have medge : EdgeCursor m dec sig ri ow leaf 0 tree ptr root :=
    ⟨mpc.trans (if_pos (by omega)).symm, ms, md, mt, mri, mow, mleaf,
      frameL.sigPtr.trans (frameG.sigPtr.trans gPtr), mdep, mnode, mtop, mHi⟩
  have eMem (j : Nat) (hj : j < bgsDepth ri.val) :
      m.getMem (BitVec.ofNat 64 (0x22e0 + 8 * j)) = BitVec.ofNat 64 (e j) := by
    have a : (BitVec.ofNat 64 (0x22e0 + 8 * j)).toNat = 0x22e0 + 8 * j :=
      Nat.mod_eq_of_lt (word_lt_small _ (by omega))
    have ne (v : Word) (hv : 0x2318 ≤ v.toNat) : BitVec.ofNat 64 (0x22e0 + 8 * j) ≠ v := by
      intro h; rw [h] at a; omega
    rw [gm _ (Or.inr (by rw [a]; omega)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)),
      gMem _ (ne _ (by decide)) (ne _ (by decide))]
    exact udig j hj
  have mg := (gm _ (by decide) (by decide) (by decide) (by decide)).trans ((gMem _ (by decide) (by decide)).trans umax)
  have mEdges (j : Nat) (hj : j < bgsDepth ri.val) :
      nodeAt m (BitVec.ofNat 64 (ptr + 16 * (j + 1))) = roundAuthLow sig ri j := by
    have h := sigAddr_bounds ptr (j + 1) (by omega) (roundPtr_bound ri).2
    exact (Prod.ext (preMem.input _ h.1) (preMem.input _ h.2)).trans (sigMem.edge ri j hj)
  obtain ⟨ke, ce, t, keB, ceB, pathE, last, own, lastFrame⟩ :=
    edge_loop answer (i + ec + 1) dec sig ri ow leaf ptr tree root m medge owB lfB
      (roundPtr_bound ri).1 (roundPtr_bound ri).2 (fun j hj => exponent_le dec ri j hj.le) eMem mg mEdges
      (bgsDepth ri.val) (Nat.le_refl _)
  have ecalls := edgeCalls_full dec ri
  have callCount : ec + 1 + edgeCalls ri.val e (bgsDepth ri.val) = if ri.val = 7 then 65 else 59 := by
    change edgeCalls ri.val e (bgsDepth ri.val) + ec = _ at ecalls
    split_ifs at * <;> omega
  have tail := ((pathG.trans pathL).trans pathE).costs rfl rfl callCount callCount
  have all := Trace.ordinary (pre.trans (unr.trans (stG0.trans stG))) tail
  have tBad : t.getMem 0x2450 = s.getMem 0x2450 :=
    (lastFrame 0x2450 (by decide) (by decide) (by decide) (by decide)).trans
      ((gm 0x2450 (by decide) (by decide) (by decide) (by decide)).trans
        ((gMem 0x2450 (by decide) (by decide)).trans
          ((umem 0x2450 (by decide)).trans (pkeep 0x2450 (by decide) (by decide) (by decide)))))
  refine ⟨_, _, t, ?_, ?_, all,
    ⟨last.pc.trans (if_neg (Nat.lt_irrefl _)), last.src, last.dst, last.treeReg, ?_, last.riReg,
      last.nodeRegs, last.nodeTop, ?_⟩,
    preMem.trans (frameRound lastFrame), tBad⟩
  · have hsum : edgeCalls ri.val (exponent dec ri) (bgsDepth ri.val) + ec ≤ 64 := by
      change edgeCalls ri.val (exponent dec ri) (bgsDepth ri.val) + exponent dec ri (bgsDepth ri.val) ≤ 64
      rw [ecalls]; split_ifs <;> decide
    norm_num [BgsChain.steps, BgsChain.requestSteps] at *
    omega
  · have hsum : edgeCalls ri.val (exponent dec ri) (bgsDepth ri.val) + ec ≤ 64 := by
      change edgeCalls ri.val (exponent dec ri) (bgsDepth ri.val) + exponent dec ri (bgsDepth ri.val) ≤ 64
      rw [ecalls]; split_ifs <;> decide
    norm_num [BgsChain.steps, BgsChain.requestSteps] at *
    omega
  · exact own.trans (frameL.uIdx.trans (frameG.uIdx.trans
      ((gKeep .x9 (by decide)).trans ((ulive .x9 (by decide)).trans st.owner))))
  · rw [last.roundHi, widePrefix_full]

/-! ### Alignment with Functional Specification (`bgsVerifyRoundsF`) -/

private theorem bitVec_cast_toNat {a b : Nat} (h : a = b) (x : BitVec a) :
    (cast (congrArg BitVec h) x).toNat = x.toNat := by
  subst h; rfl

private theorem wideTotal_congr {n m : Nat} (h : n = m) {f : Fin n → Bool} {g : Fin m → Bool}
    (hfg : ∀ (k : Nat) (hk : k < n), f ⟨k, hk⟩ = g ⟨k, h ▸ hk⟩) :
    wideTotal f = wideTotal g := by
  subst h
  unfold wideTotal
  congr 1; ext k; exact congrArg (fun b => if b then 1 else 0) (hfg k.val k.isLt)

private theorem wideRank_congr {n m : Nat} (h : n = m) {f : Fin n → Bool} {g : Fin m → Bool}
    (hfg : ∀ (k : Nat) (hk : k < n), f ⟨k, hk⟩ = g ⟨k, h ▸ hk⟩)
    (i : Nat) (hi : i < n) :
    wideRank f ⟨i, hi⟩ = wideRank g ⟨i, h ▸ hi⟩ := by
  subst h
  have : f = g := funext (fun x => hfg x.val x.isLt)
  subst this; rfl

private theorem unpackWideBit_congr {n m cap1 cap2 : Nat} (hn : n = m)
    {f : Fin n → Bool} {g : Fin m → Bool}
    (hfg : ∀ (k : Nat) (hk : k < n), f ⟨k, hk⟩ = g ⟨k, hn ▸ hk⟩)
    {hi1 : BitVec cap1} {hi2 : BitVec cap2} (hhi : hi1.toNat = hi2.toNat)
    (i : Nat) (hi : i < n) :
    unpackWideBit f hi1 ⟨i, hi⟩ = unpackWideBit g hi2 ⟨i, hn ▸ hi⟩ := by
  unfold unpackWideBit
  rw [hfg i hi, wideRank_congr hn hfg i hi]
  by_cases hb : g ⟨i, hn ▸ hi⟩ = true
  · rw [if_pos hb, if_pos hb]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, hhi]
  · rw [if_neg hb, if_neg hb]

private theorem roundHiBits_toNat6 (sig : Sig) (ri : Fin 8) (hr : ri.val < 7) :
    (roundHiBits sig ri).toNat = (sig.bgs6 ⟨ri.val, hr⟩).hi.toNat := by
  have ne : ri.val ≠ 7 := by omega
  unfold roundHiBits
  rw [dif_neg ne]
  exact bitVec_cast_toNat (show 5 = roundCap ri by simp [roundCap, ne]) (sig.bgs6 ⟨ri.val, hr⟩).hi

private theorem roundHiBits_toNat5 (sig : Sig) :
    (roundHiBits sig 7).toNat = sig.bgs7.hi.toNat := by
  unfold roundHiBits
  rw [dif_pos (by decide : (7 : Fin 8).val = 7)]
  exact bitVec_cast_toNat (show 4 = roundCap 7 by decide) sig.bgs7.hi

private theorem roundSlotWide_eq6 (dec : HMsgDecoded) (ri : Fin 8) (hr : ri.val < 7)
    (k : Nat) (hk : k < bgsDepth ri.val + 1) :
    roundSlotWide dec ri ⟨k, hk⟩ = bgs6SlotWide (dec.cws6 ⟨ri.val, hr⟩) ⟨k, by
      have ne : ri.val ≠ 7 := by omega
      simpa [bgsDepth, ne] using hk⟩ := by
  have ne : ri.val ≠ 7 := by omega
  unfold roundSlotWide
  rw [dif_neg ne]

private theorem roundSlotWide_eq5 (dec : HMsgDecoded) (k : Nat) (hk : k < bgsDepth (7 : Fin 8).val + 1) :
    roundSlotWide dec 7 ⟨k, hk⟩ = bgs5SlotWide dec.cw7 ⟨k, by change k < 6 at hk; exact hk⟩ := by
  unfold roundSlotWide
  rw [dif_pos (by decide : (7 : Fin 8).val = 7)]

private theorem roundGuard_eq6 (dec : HMsgDecoded) (sig : Sig) (ri : Fin 8) (hr : ri.val < 7) :
    roundGuard dec sig ri = bgs6Guard129 (dec.cws6 ⟨ri.val, hr⟩) (sig.bgs6 ⟨ri.val, hr⟩) := by
  have ne : ri.val ≠ 7 := by omega
  unfold roundGuard roundGuardLow bgs6Guard129
  rw [dif_pos hr]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact unpackWideBit_congr (by simp [bgsDepth, ne]) (roundSlotWide_eq6 dec ri hr)
    (roundHiBits_toNat6 sig ri hr) 0 (by simp [bgsDepth, ne])

private theorem roundGuard_eq5 (dec : HMsgDecoded) (sig : Sig) :
    roundGuard dec sig 7 = bgs5Guard129 dec.cw7 sig.bgs7 := by
  unfold roundGuard roundGuardLow bgs5Guard129
  rw [dif_neg (by decide : ¬ (7 : Fin 8).val < 7)]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact unpackWideBit_congr rfl (roundSlotWide_eq5 dec) (roundHiBits_toNat5 sig) 0 (by decide)

private theorem roundAuth_eq6 (dec : HMsgDecoded) (sig : Sig) (ri : Fin 8) (hr : ri.val < 7)
    (n : Nat) (hn : n < 6) :
    roundAuth dec sig ri n = bgs6Edge129 (dec.cws6 ⟨ri.val, hr⟩) (sig.bgs6 ⟨ri.val, hr⟩) ⟨n, hn⟩ := by
  have ne : ri.val ≠ 7 := by omega
  unfold roundAuth roundAuthLow bgs6Edge129
  rw [dif_pos hr, dif_pos hn, dif_pos (by simp [bgsDepth, ne]; exact hn)]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact unpackWideBit_congr (by simp [bgsDepth, ne]) (roundSlotWide_eq6 dec ri hr)
    (roundHiBits_toNat6 sig ri hr) (n + 1) (by simp [bgsDepth, ne]; omega)

private theorem roundAuth_eq5 (dec : HMsgDecoded) (sig : Sig) (n : Nat) (hn : n < 5) :
    roundAuth dec sig 7 n = bgs5Edge129 dec.cw7 sig.bgs7 ⟨n, hn⟩ := by
  unfold roundAuth roundAuthLow bgs5Edge129
  rw [dif_neg (by decide : ¬ (7 : Fin 8).val < 7), dif_pos hn, dif_pos (show n < bgsDepth (7 : Fin 8).val from hn)]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact unpackWideBit_congr rfl (roundSlotWide_eq5 dec) (roundHiBits_toNat5 sig) (n + 1)
    (show n + 1 < bgsDepth (7 : Fin 8).val + 1 by change n + 1 < 6; omega)

private theorem edgeOn_const6 (h : Hash) (i : Nat) (dec : HMsgDecoded) (ri : Fin 8) (hr : ri.val < 7)
    (sig : Sig) (root : Node129) (n : Nat) :
    edgeOn (fun _ => h) i (BitVec.ofNat 64 dec.treeIdx.val) ri.val (ownerOf dec ri) (dec.leafAt ri)
      (exponent dec ri) (roundAuth dec sig ri) root n =
    bgsVerifyClimbEdge6F h (BitVec.ofNat 64 dec.treeIdx.val) ⟨ri.val, hr⟩ (ownerOf dec ri) (dec.leafAt ri)
      (dec.cws6 ⟨ri.val, hr⟩) (sig.bgs6 ⟨ri.val, hr⟩) root n := by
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
        unfold edgeLimit bgsCAt; rw [if_neg ne, dif_pos (by omega : 5 - n < 7)]
      have ed : exponent dec ri (5 - n) = unrankCw6 (dec.cws6 ⟨ri.val, hr⟩) ⟨5 - n, by omega⟩ := by
        unfold exponent; rw [dif_pos hr, dif_pos (by omega : 5 - n < 7)]
      have read := roundAuth_eq6 dec sig ri hr n hn
      rw [num, lim, ed, read]
      have hdiv0 : 5 - n = 0 → (dec.leafAt ri / 2 ^ n) / 2 = 0 := by
        intro hz
        have hn5 : n = 5 := by omega
        have hl : dec.leafAt ri < 64 := leaf_bound dec ri
        rw [hn5]; omega
      unfold bgsMergeOut
      by_cases hcond : ri.val ≠ 0 ∧ 5 - n = 0
      · rw [if_pos hcond, if_pos ⟨hcond.1, hcond.2, hdiv0 hcond.2⟩]; rfl
      · rw [if_neg hcond, if_neg (fun h' => hcond ⟨h'.1, h'.2.1⟩)]; rfl
    · rw [if_neg hn, dif_neg hn, ih]

private theorem edgeOn_const5 (h : Hash) (i : Nat) (dec : HMsgDecoded)
    (sig : Sig) (root : Node129) (n : Nat) :
    edgeOn (fun _ => h) i (BitVec.ofNat 64 dec.treeIdx.val) 7 (ownerOf dec 7) (dec.leafAt 7)
      (exponent dec 7) (roundAuth dec sig 7) root n =
    bgsVerifyClimbEdge5F h (BitVec.ofNat 64 dec.treeIdx.val) (ownerOf dec 7) (dec.leafAt 7)
      dec.cw7 sig.bgs7 root n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [edgeOn, bgsVerifyClimbEdge5F]
    by_cases hn : n < 5
    · rw [if_pos (show n < bgsDepth 7 from hn), dif_pos hn]
      dsimp only
      rw [ih, BgsChain.edgeChainOn_const .path (by decide), BgsChain.edgeChainOn_const .sibling (by decide)]
      have num : maxDepth 7 - n = 4 - n := rfl
      have lim : edgeLimit 7 (4 - n) = bgsC5 ⟨4 - n, by omega⟩ := by
        change (if h : 4 - n < 6 then bgsC5 ⟨4 - n, h⟩ else 0) = _
        rw [dif_pos (by omega : 4 - n < 6)]
      have ed : exponent dec 7 (4 - n) = unrankCw5 dec.cw7 ⟨4 - n, by omega⟩ := by
        change (if h : 4 - n < 6 then unrankCw5 dec.cw7 ⟨4 - n, h⟩ else 0) = _
        rw [dif_pos (by omega : 4 - n < 6)]
      have read := roundAuth_eq5 dec sig n hn
      rw [num, lim, ed, read]
      have hdiv0 : 4 - n = 0 → (dec.leafAt 7 / 2 ^ n) / 2 = 0 := by
        intro hz
        have hn4 : n = 4 := by omega
        have hl : dec.leafAt 7 < 32 := dec.leaf7.isLt
        rw [hn4]; omega
      unfold bgsMergeOut
      by_cases hcond : (7 : Nat) ≠ 0 ∧ 4 - n = 0
      · rw [if_pos hcond, if_pos ⟨hcond.1, hcond.2, hdiv0 hcond.2⟩]; rfl
      · rw [if_neg hcond, if_neg (fun h' => hcond ⟨h'.1, h'.2.1⟩)]; rfl
    · rw [if_neg (show ¬ n < bgsDepth 7 from hn), dif_neg hn, ih]

private theorem roundOn_const6 (h : Hash) (i : Nat) (dec : HMsgDecoded) (ri : Fin 8) (hr : ri.val < 7)
    (sig : Sig) (child : Node129) :
    roundOn (fun _ => h) i dec ri sig child =
    bgsVerifyRound6F h (BitVec.ofNat 64 dec.treeIdx.val) ⟨ri.val, hr⟩ (ownerOf dec ri) (dec.leafAt ri)
      (dec.cws6 ⟨ri.val, hr⟩) (sig.bgs6 ⟨ri.val, hr⟩) child := by
  have ne : ri.val ≠ 7 := by omega
  unfold roundOn bgsVerifyRound6F
  dsimp only
  rw [edgeOn_const6 h _ dec ri hr, BgsChain.guardChainOn_const, roundGuard_eq6 dec sig ri hr]
  have g : guardLimit ri.val = 11 := by
    unfold guardLimit; rw [show bgsDepth ri.val = 6 from if_neg ne]; unfold bgsCAt; rw [if_neg ne]; rfl
  have ed : exponent dec ri (bgsDepth ri.val) = unrankCw6 (dec.cws6 ⟨ri.val, hr⟩) ⟨6, by decide⟩ := by
    rw [show bgsDepth ri.val = 6 from if_neg ne]
    unfold exponent; rw [dif_pos hr, dif_pos (by decide : 6 < 7)]
  rw [g, ed, show bgsDepth ri.val = 6 from if_neg ne]

private theorem roundOn_const5 (h : Hash) (i : Nat) (dec : HMsgDecoded) (sig : Sig) (child : Node129) :
    roundOn (fun _ => h) i dec 7 sig child =
    bgsVerifyRound5F h (BitVec.ofNat 64 dec.treeIdx.val) (dec.leaves6 6).val dec.leaf7.val dec.cw7 sig.bgs7 child := by
  unfold roundOn bgsVerifyRound5F
  dsimp only
  change edgeOn (fun _ => h) _ (BitVec.ofNat 64 dec.treeIdx.val) 7 (ownerOf dec 7) (dec.leafAt 7)
      (exponent dec 7) (roundAuth dec sig 7) _ 5 = _
  rw [edgeOn_const5 h _ dec sig, BgsChain.guardChainOn_const, roundGuard_eq5 dec sig]
  rfl

/-! ### All 8 Rounds (`0x135c..0x193c`) with `bgsBad` Tracking -/

def roundsCalls (n : Nat) : Nat := if n = 0 then 0 else 65 + 59 * (n - 1)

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

def roundCanonProp (dec : HMsgDecoded) (sig : Sig) (ri : Fin 8) : Prop :=
  (roundHiBits sig ri).toNat < 2 ^ wideTotal (roundSlotWide dec ri)

def roundsCanonProp (dec : HMsgDecoded) (sig : Sig) (n : Nat) : Prop :=
  ∀ j, (hj : j < n) → (h8 : j < 8) → roundCanonProp dec sig ⟨7 - j, by omega⟩

theorem roundsCanon_iff_bgsCanonical (dec : HMsgDecoded) (sig : Sig) :
    roundsCanonProp dec sig 8 ↔ bgsCanonical dec sig.bgs6 sig.bgs7 = true := by
  unfold roundsCanonProp roundCanonProp bgsCanonical
  rw [decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun ri => ?_, ?_⟩
    · have hri := h (7 - ri.val) (by omega) (by omega)
      have hidx : (⟨7 - (7 - ri.val), by omega⟩ : Fin 8) = ⟨ri.val, by omega⟩ := Fin.ext (by simp; omega)
      rw [hidx] at hri
      have hhi := roundHiBits_toNat6 sig ⟨ri.val, by omega⟩ ri.isLt
      have htot := wideTotal_congr (by simp [bgsDepth, show ri.val ≠ 7 by omega])
        (roundSlotWide_eq6 dec ⟨ri.val, by omega⟩ ri.isLt)
      rw [hhi, htot] at hri
      exact hri
    · have h7 := h 0 (by decide) (by decide)
      have hhi := roundHiBits_toNat5 sig
      have htot := wideTotal_congr rfl (roundSlotWide_eq5 dec)
      change (roundHiBits sig 7).toNat < 2 ^ wideTotal (roundSlotWide dec 7) at h7
      rw [hhi, htot] at h7
      exact h7
  · rintro ⟨h6, h7⟩ j hj _
    by_cases hz : j = 0
    · subst hz
      change (roundHiBits sig 7).toNat < 2 ^ wideTotal (roundSlotWide dec 7)
      rw [roundHiBits_toNat5 sig, wideTotal_congr rfl (roundSlotWide_eq5 dec)]
      exact h7
    · have hlt : 7 - j < 7 := by omega
      have ne : 7 - j ≠ 7 := by omega
      rw [roundHiBits_toNat6 sig ⟨7 - j, by omega⟩ hlt,
        wideTotal_congr (by simp [bgsDepth, ne]) (roundSlotWide_eq6 dec ⟨7 - j, by omega⟩ hlt)]
      exact h6 ⟨7 - j, hlt⟩

shrincs_block roundBadAccum := symRunAux {} (Images.verifyCode.drop 583) 0x191c 6 SymState.init
shrincs_block nextRound := pathRun {} image 0x135c 3 0x1934 SymState.init

structure RoundsCursor (s : MachineState) (dec : HMsgDecoded) (sig : Sig) (n : Nat) (node : Node129) : Prop where
  pc : s.pc = if n < 8 then 0x135c else 0x193c
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  tree : s.getReg .x8 = BitVec.ofNat 64 dec.treeIdx.val
  owner : s.getReg .x9 = BitVec.ofNat 64 dec.uIdx.val
  roundReg : s.getReg .x20 = BitVec.ofNat 64 (7 - n)
  nodeRegs : (s.getReg .x18, s.getReg .x19) = node129To128 node
  nodeTop : s.getMem 0x24d0 = topBit64 node.2.2
  badOk : s.getMem 0x2450 = 0#64 ↔ roundsCanonProp dec sig n

private theorem roundExit {s : MachineState} {dec : HMsgDecoded} {sig : Sig} {ri : Fin 8} {node : Node129}
    (st : RoundDone s dec sig ri node) (n : Nat) (hn : n < 8) (eq : ri.val = 7 - n)
    (prevBad : s.getMem 0x2450 = 0#64 ↔ roundsCanonProp dec sig n) :
    ∃ k t, k ≤ 8 ∧ Steps image s k k t ∧ RoundsCursor t dec sig (n + 1) node ∧
      ∀ a : Word, a ≠ 0x2450 → t.getMem a = s.getMem a := by
  let b := roundBadAccum.res.toState s
  have br : Steps image s 6 6 b :=
    block_steps roundBadAccum (codeAt_drop image 0x191c 583 rfl (by decide)) trivial (init_entry s st.pc)
  have hcap : roundCap ri ≤ 64 := by unfold roundCap; split_ifs <;> decide
  have bBad : b.getMem 0x2450 = 0#64 ↔ roundsCanonProp dec sig (n + 1) := by
    change s.getMem 0x2450 ||| s.getMem 0x2458 = 0#64 ↔ _
    rw [or_eq_zero_iff, prevBad, st.roundHiLeft, zeroExtend_shr_eq_zero_iff hcap]
    constructor
    · rintro ⟨hp, hc⟩ j hj h8
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
      · exact hp j hlt h8
      · have heq' : (⟨7 - j, by omega⟩ : Fin 8) = ri := Fin.ext (by simp; omega)
        rw [heq']; exact hc
    · intro h
      refine ⟨fun j hj h8 => h j (by omega) h8, ?_⟩
      have hn' := h n (by omega) hn
      have heq : (⟨7 - n, by omega⟩ : Fin 8) = ri := Fin.ext eq.symm
      rw [heq] at hn'
      exact hn'
  have bMem (a : Word) (ha : a ≠ 0x2450) : b.getMem a = s.getMem a := by
    change (if a = 0x2450 then _ else s.getMem a) = _; exact if_neg ha
  have pc : b.pc = if ri.val = 0 then 0x193c else 0x1934 := by
    change (if s.getReg .x20 == 0 then (0x193c : Word) else 0x1934) = _
    rw [st.roundReg]
    by_cases h : ri.val = 0
    · rw [h]; rfl
    · have ne := ofNat64_ne (word_lt_small _ (by have := ri.isLt; omega)) (by decide : 0 < 2 ^ 64) h
      simp [h, ne]
  by_cases done : ri.val = 0
  · refine ⟨6, b, by decide, br, ⟨(pc.trans (if_pos done)).trans (if_neg (by omega)).symm,
      st.src, st.dst, st.tree, st.owner, ?_, st.nodeRegs, (bMem 0x24d0 (by decide)).trans st.nodeTop, bBad⟩, bMem⟩
    rw [show b.getReg .x20 = _ from st.roundReg, show 7 - (n + 1) = ri.val by omega]
  · let t := nextRound.res.toState b
    have tail : Steps image b 2 2 t := path_steps nextRound trivial (init_entry b (pc.trans (if_neg done)))
    refine ⟨8, t, by decide, br.trans tail, ⟨(if_pos (by omega : n + 1 < 8)).symm,
      st.src, st.dst, st.tree, st.owner, ?_, st.nodeRegs, (bMem 0x24d0 (by decide)).trans st.nodeTop, bBad⟩, bMem⟩
    change s.getReg .x20 + (-1 : Word) = _
    rw [st.roundReg, subOne ri.val (by omega), show ri.val - 1 = 7 - (n + 1) by omega]

theorem rounds_run (answer : Tape) (i : Nat) (dec : HMsgDecoded) (sig : Sig) (mask : Word)
    {s : MachineState} (st : RoundsCursor s dec sig 0 (0, 0, 0))
    (leaves : ∀ j : Fin 8, s.getMem (BitVec.ofNat 64 (0x2260 + 8 * j.val)) = BitVec.ofNat 64 (dec.leafAt j))
    (codewords : ∀ j : Fin 8, s.getMem (BitVec.ofNat 64 (0x22a0 + 8 * j.val)) = BitVec.ofNat 64 (codewordAt dec j))
    (sigMem : RoundSigMemory s sig mask) (n : Nat) (hn : n ≤ 8) :
    ∃ k c t, k ≤ 5008 * n ∧ c ≤ 15008 * n ∧ Trace image answer i s k c (roundsCalls n) (roundsCalls n) t ∧
      RoundsCursor t dec sig n (roundsOn answer i dec sig n) ∧ RoundMem s t := by
  induction n with
  | zero => exact ⟨0, 0, s, Nat.zero_le _, Nat.zero_le _, .empty _ _, st, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    have hn' : n < 8 := by omega
    let ri : Fin 8 := ⟨7 - n, by omega⟩
    obtain ⟨kp, cp, p, kpb, cpb, before, head, frame⟩ := ih (by omega)
    have wordFrame (a : Nat) (ha : 0x2260 ≤ a ∧ a < 0x22e0) :
        p.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
      have ad : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (word_lt_small _ (by omega))
      have ne (v : Word) (hv : 0x22e0 ≤ v.toNat) : BitVec.ofNat 64 a ≠ v := by intro h; rw [h] at ad; omega
      exact frame _ (Or.inr (Or.inl (ad.symm ▸ ha))) (ne _ (by decide)) (ne _ (by decide))
        (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
    have rh : RoundHead p dec ri (roundsOn answer i dec sig n) :=
      ⟨head.pc.trans (if_pos hn'), head.src, head.dst, head.tree, head.owner, head.roundReg, head.nodeRegs,
        head.nodeTop,
        fun j => (wordFrame _ (by have := j.isLt; omega)).trans (leaves j),
        fun j => (wordFrame _ (by have := j.isLt; omega)).trans (codewords j)⟩
    have rs : RoundSigMemory p sig mask := by
      refine ⟨(frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sigMem.topMask,
        ?_, ?_, sigMem.hiExtract⟩
      · intro j
        have ha := sigAddr_bounds (roundPtr j) 0 (by decide) (roundPtr_bound j).2
        exact (Prod.ext (frame.input _ ha.1) (frame.input _ ha.2)).trans (sigMem.guard j)
      · intro j d hd
        have ha := sigAddr_bounds (roundPtr j) (d + 1) (by have := (depth_bounds j.val).2; omega) (roundPtr_bound j).2
        exact (Prod.ext (frame.input _ ha.1) (frame.input _ ha.2)).trans (sigMem.edge j d hd)
    obtain ⟨k, c, t, kh, ch, trace, done, keep, keepBad⟩ := round_run answer (i + roundsCalls n) rh sig mask rs
    have tBad : t.getMem 0x2450 = 0#64 ↔ roundsCanonProp dec sig n := by
      rw [keepBad]
      exact head.badOk
    obtain ⟨kx, u, kb, tail, next, mem⟩ := roundExit done n hn' rfl tBad
    have calls : roundsCalls n + (if ri.val = 7 then 65 else 59) = roundsCalls (n + 1) := by
      unfold roundsCalls; dsimp [ri]; split_ifs <;> omega
    refine ⟨_, _, u, by omega, by omega, (before.trans (trace.trans (.ofSteps tail))).costs rfl rfl calls calls,
      ?_, frame.trans (keep.trans (fun a _ h0 _ _ _ _ _ _ => mem a h0))⟩
    rw [roundsOn, dif_pos hn']
    exact next

/-! ### Top 4-Level Climb (`0x193c..0x19d4`) + BGS Canonical Check (`0x19d4..0x19f0`) -/

def topFrame (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ 0x2260 ≤ a.toNat → t.getMem a = s.getMem a

private theorem topFrame.trans {s t u : MachineState} (first : topFrame s t) (last : topFrame t u) :
    topFrame s u :=
  fun a h => (last a h).trans (first a h)

shrincs_block topStart := pathRun {} image 0x1948 4 0x193c SymState.init
shrincs_block topRead := symRunAux {} (Images.verifyCode.drop 594) 0x1948 12 hashBases
shrincs_block topEven := pathRun {} image 0 12 0x1978 hashBases
shrincs_block topOdd := pathRun {} image 0 11 0x198c hashBases
shrincs_block topAnswer := pathRun {} image 0x19c8 5 0x19b8 (pin SymState.init .x3 0x2200)
shrincs_block topBranch := symRunAux {} (Images.verifyCode.drop 626) 0x19c8 1 SymState.init
shrincs_block topAdvance := pathRun {} image 0x1948 3 0x19cc SymState.init
shrincs_block canonCheck := symRunAux {} (Images.verifyCode.drop 629) 0x19d4 3 SymState.init
shrincs_block htStart := pathRun {} image 0x19f0 5 0x19e0 (pin SymState.init .x5 0x2000)

structure TopHead (s : MachineState) (tree : Word) (level index ptr : Nat) (node : Node) : Prop where
  pc : s.pc = 0x1948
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
    BitVec.ofNat 64 idx >>> (1 : Nat) = BitVec.ofNat 64 (idx / 2) :=
  shr_one idx (by omega)

private theorem parityWord (idx : Nat) (hi : idx < 32) :
    BitVec.ofNat 64 idx &&& 1#64 = BitVec.ofNat 64 (idx % 2) :=
  mask_one idx (by omega)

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
    (topRead.res.toState s).pc = if index % 2 = 0 then 0x1978 else 0x198c := by
  change (if (s.getReg .x21 &&& 1#64) != 0#64 then (0x198c : Word) else 0x1978) = _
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
    change (20 : Word) ||| (s.getReg .x20 <<< 8) ||| ((s.getReg .x21 >>> (1 : Nat)) <<< 12) = _
    rw [st.lvlReg, st.idxReg, halfWord _ hi, top_header _ _ hl (by omega)]
  have l : b.getReg .x28 = sib.1 := by change s.getMem (s.getReg .x22) = _; rw [st.ptrReg]; rfl
  have r : b.getReg .x29 = sib.2 := by change s.getMem (s.getReg .x22 + 8) = _; rw [st.ptrReg]; rfl
  have lo : b.getReg .x18 = n.1 := congrArg Prod.fst st.nodeRegs
  have high : b.getReg .x19 = n.2 := congrArg Prod.snd st.nodeRegs
  by_cases even : index % 2 = 0
  · have eq : call = topEven.res.toState b := by simp only [call, topResult, even, decide_true, if_true]
    rw [eq, hashInput_block1 _ rfl rfl]
    change qBlock1 (b.getMem 0x2000) (b.getMem 0x2008) (b.getReg .x18) (b.getReg .x19)
      (b.getReg .x28) (b.getReg .x29) 0#64 0#64 = _
    rw [hdr, show b.getMem 0x2008 = tree from st.treeReg, l, r, lo, high]
    simp only [topQuery, if_pos even, reqBgsTopMerge]; rfl
  · have eq : call = topOdd.res.toState b := by
      simp only [call, topResult, even, decide_false, Bool.false_eq_true, if_false]
    rw [eq, hashInput_block1 _ rfl rfl]
    change qBlock1 (b.getMem 0x2000) (b.getMem 0x2008) (b.getReg .x28) (b.getReg .x29)
      (b.getReg .x18) (b.getReg .x19) 0#64 0#64 = _
    rw [hdr, show b.getMem 0x2008 = tree from st.treeReg, l, r, lo, high]
    simp only [topQuery, if_neg even, reqBgsTopMerge]; rfl

private def topLive (r : Reg) : Prop := r = .x8 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22

private structure TopCall (s t : MachineState) (q : Query) : Prop where
  pc : t.pc = 0x19b4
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
  have read : Steps image s 12 12 b := block_steps topRead
    (codeAt_drop image 0x1948 594 rfl (by decide)) (top_obl st align bound)
    (hashBases_entry s _ st.pc st.src st.dst)
  have parity := top_read_pc st hi
  have go : ∃ k, k ≤ 11 ∧ Steps image b k k call := by
    by_cases h : index % 2 = 0
    · have eq : call = topEven.res.toState b := by simp only [call, topResult, h, decide_true, if_true]
      rw [eq]
      exact ⟨11, by decide, path_steps topEven trivial (hashBases_entry b _ (parity.trans (if_pos h)) rfl rfl)⟩
    · have eq : call = topOdd.res.toState b := by
        simp only [call, topResult, h, decide_false, Bool.false_eq_true, if_false]
      rw [eq]
      exact ⟨10, by decide, path_steps topOdd trivial (hashBases_entry b _ (parity.trans (if_neg h)) rfl rfl)⟩
  have callPc : call.pc = 0x19b4 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have ec : fetch image call = some (.base .ECALL) :=
    (show fetch image call = fetch image (initialMachine.setPC call.pc) from rfl).trans
      (callPc.symm ▸ (rfl : fetch image (initialMachine.setPC 0x19b4) = some (.base .ECALL)))
  have service : call.getReg .x5 = 0 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have srcArg : call.getReg .x10 = 0x2000 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have lenArg : call.getReg .x11 = 64 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have dstArg : call.getReg .x12 = 0x2200 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, topResult, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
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
      rcases hr with h|h|h|h <;> subst r <;> rfl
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
      (if level = 0 then t.pc = 0x19d4 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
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
    change call.pc + 4 = _; rw [ready.pc]; rfl)) topDst)
  have cond : Steps image m 1 1 t := block_steps topBranch
    (codeAt_drop image 0x19c8 626 rfl (by decide)) trivial (init_entry m rfl)
  have frame : topFrame s t := by
    intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_outside call _ a 0x2200 ready.dst (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat; omega)]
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
      writeHash_words call (answer i q) 0x2200 ready.dst 0x2208]; rfl
  have tPC : t.pc = if level = 0 then 0x19d4 else 0x19cc := by
    change (if m.getReg .x20 == 0 then (0x19d4 : Word) else 0x19cc) = _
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
    change t.getReg .x20 + (-1 : Word) = _
    rw [tLevel, subOne level (by omega)]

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
    · rw [dif_pos hn, dif_pos hn]; dsimp only; rw [ih]; rfl
    · rw [dif_neg hn, dif_neg hn, ih]

private theorem top_loop (answer : Tape) (i : Nat) (tree : Word) (owner : Nat)
    (auth : Fin 4 → Node) (root : Node) {s : MachineState}
    (st : TopHead s tree 3 owner 0x90 root) (oo : owner < 32)
    (memAuth : ∀ j : Fin 4, nodeAt s (BitVec.ofNat 64 (0x90 + 16 * j.val)) = auth j)
    (n : Nat) (hn : n ≤ 4) :
    let nd := topOn answer i tree owner auth root n
    ∃ k c t, k ≤ 33 * n ∧ c ≤ 162 * n ∧ Trace image answer i s k c n n t ∧
      (if n < 4 then TopHead t tree (3 - n) (owner / 2 ^ n) (0x90 + 16 * n) nd
       else t.pc = 0x19d4 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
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
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hHi : (a + 8).toNat < 0x2000 := by
      change (BitVec.ofNat 64 (0x90 + 16 * n) + BitVec.ofNat 64 8).toNat < _
      rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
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
    · rw [if_neg (by omega : ¬ n + 1 < 4)]; rwa [if_pos done] at next
    · rw [if_pos (by omega : n + 1 < 4)]
      rw [if_neg done, show 3 - n - 1 = 3 - (n + 1) by omega,
        show (owner / 2 ^ n) / 2 = owner / 2 ^ (n + 1) by rw [Nat.div_div_eq_div_mul, pow_succ],
        show 0x90 + 16 * n + 16 = 0x90 + 16 * (n + 1) by omega] at next
      exact next

theorem top_run (answer : Tape) (i : Nat) (dec : HMsgDecoded) (sig : Sig) {s : MachineState} {root : Node129}
    (st : RoundsCursor s dec sig 8 root) (auth : Fin 4 → Node)
    (memAuth : ∀ j : Fin 4, nodeAt s (BitVec.ofNat 64 (0x90 + 16 * j.val)) = auth j) :
    ∃ k c t, k ≤ 180 ∧ c ≤ 830 ∧ Trace image answer i s k c 4 4 t ∧
      (if bgsCanonical dec sig.bgs6 sig.bgs7 then
        t.pc = 0x19f0 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
        t.getReg .x8 = 0 ∧ t.getReg .x9 = BitVec.ofNat 64 dec.treeIdx.val ∧
        nodeAt t 0x2240 = topOn answer i (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val auth (node129To128 root) 4 ∧
        topFrame s t
       else t.pc = 0x1edc) := by
  let p := topStart.res.toState s
  have prep : Steps image s 3 3 p := path_steps topStart trivial (init_entry s st.pc)
  have head : TopHead p (BitVec.ofNat 64 dec.treeIdx.val) 3 dec.uIdx.val 0x90 (node129To128 root) :=
    ⟨rfl, st.src, st.dst, st.tree, rfl, st.owner, rfl, st.nodeRegs⟩
  obtain ⟨k, c, u, hk, hc, path, ready, keep⟩ :=
    top_loop answer i (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val auth (node129To128 root) head
      (dec.uIdx.isLt.trans (by decide)) memAuth 4 (by decide)
  obtain ⟨pc, src, dst, tree, node⟩ := (show _ from ready)
  let cSt := canonCheck.res.toState u
  have stC : Steps image u 3 3 cSt :=
    block_steps canonCheck (codeAt_drop image 0x19d4 629 rfl (by decide)) trivial (init_entry u pc)
  have uBad : u.getMem 0x2450 = 0#64 ↔ bgsCanonical dec sig.bgs6 sig.bgs7 = true := by
    rw [keep 0x2450 (by decide)]
    change s.getMem 0x2450 = 0#64 ↔ _
    rw [st.badOk, roundsCanon_iff_bgsCanonical]
  have cPc : cSt.pc = if bgsCanonical dec sig.bgs6 sig.bgs7 then 0x19e0 else 0x1edc := by
    change (if u.getMem 0x2450 != 0#64 then (0x1edc : Word) else 0x19e0) = _
    by_cases hc' : bgsCanonical dec sig.bgs6 sig.bgs7 = true
    · rw [if_pos hc', uBad.mpr hc']; rfl
    · have hne : u.getMem 0x2450#64 ≠ 0#64 := fun h => hc' (uBad.mp h)
      simp [hc', hne]
  by_cases hcan : bgsCanonical dec sig.bgs6 sig.bgs7 = true
  · let t := htStart.res.toState cSt
    have tail : Steps image cSt 4 4 t :=
      path_steps htStart trivial (pin_entry (init_entry cSt (cPc.trans (if_pos hcan))) rfl)
    refine ⟨_, _, t, by omega, by omega, Trace.ordinary prep (path.trans (.ofSteps (stC.trans tail))), ?_⟩
    rw [if_pos hcan]
    refine ⟨rfl, src, dst, rfl, tree, node, ?_⟩
    intro a ha
    rw [result_frame_outside_constants htStart.res cSt 0x2240 0x2250 a (by omega) (by decide)]
    change u.getMem a = s.getMem a
    exact keep a ha
  · refine ⟨_, _, cSt, by omega, by omega, Trace.ordinary prep (path.trans (.ofSteps stC)), ?_⟩
    rw [if_neg hcan]
    exact cPc.trans (if_neg hcan)

end ShrincsGolfCandidate.V3.VerifyBgs
