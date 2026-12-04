import ShrincsGolfCandidate.V3.VerifyClimb
import ShrincsGolfCandidate.V3.VerifyDigits

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec VerifyClimb VerifyDigits

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block layer0 := pathRun {} image 0 172 0x1730 (pin hashBases .x8 0)
shrincs_block layer1 := pathRun {} image 0 172 0x1730 (pin hashBases .x8 1)
shrincs_block layer2 := pathRun {} image 0 172 0x1730 (pin hashBases .x8 2)
shrincs_block layer3 := pathRun {} image 0 172 0x1730 (pin hashBases .x8 3)
shrincs_block loadDigest := pathRun {} image 0x1854 6 0x1b1c (pin (pin SymState.init .x3 0x2200) .x1 0x184c)

private def layerResult : Fin 4 → Result
  | ⟨0, _⟩ => layer0.res
  | ⟨1, _⟩ => layer1.res
  | ⟨2, _⟩ => layer2.res
  | ⟨3, _⟩ => layer3.res

structure LayerHead (s : MachineState) (layer : Fin 4) (treeIdx ctr : Nat) (cur : Node) : Prop where
  pc : s.pc = 0x1730
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 layer.val
  treeReg : s.getReg .x9 = BitVec.ofNat 64 (treeIdx / 2 ^ layerShift layer)
  ctrMem : s.getMem (BitVec.ofNat 64 (0x23e0 + 8 * layer.val)) = BitVec.ofNat 64 ctr
  root : nodeAt s 0x2240 = cur

structure ChainRegs (s : MachineState) (layer : Fin 4) (treeIdx : Nat) : Prop where
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 layer.val
  treeReg : s.getReg .x9 = htTreeAddr treeIdx layer
  heightReg : s.getReg .x18 = BitVec.ofNat 64 (htH layer)
  radix : s.getReg .x19 = BitVec.ofNat 64 (htW layer)
  chainCount : s.getReg .x20 = BitVec.ofNat 64 (htL layer)
  leafReg : s.getReg .x26 = BitVec.ofNat 64 (htLeafIdx treeIdx layer)
  countMem : s.getMem 0x24e0 = BitVec.ofNat 64 (htN layer)
  signature : s.getReg .x27 = BitVec.ofNat 64 (0x80 + htSigOff layer)

private theorem leafIndex_lt (treeIdx : Nat) (layer : Fin 4) : htLeafIdx treeIdx layer < 1024 := by
  have ht : htH layer ≤ 10 := by fin_cases layer <;> decide
  unfold htLeafIdx
  exact (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le (Nat.pow_le_pow_right (by decide) ht)

private theorem indexReg (s : MachineState) (layer : Fin 4) (treeIdx : Nat)
    (ht : s.getReg .x9 = BitVec.ofNat 64 (treeIdx / 2 ^ layerShift layer)) (bound : treeIdx < 2 ^ 37) :
    ((layerResult layer).toState s).getReg .x26 = BitVec.ofNat 64 (htLeafIdx treeIdx layer) ∧
    ((layerResult layer).toState s).getReg .x9 = htTreeAddr treeIdx layer := by
  have small : treeIdx / 2 ^ layerShift layer < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt (by omega)
  have leafSmall := leafIndex_lt treeIdx layer
  have l : ((layerResult layer).toState s).getReg .x26 =
      (s.getReg .x9 &&& BitVec.ofNat 64 (2 ^ htH layer - 1)) := by fin_cases layer <;> rfl
  have t : ((layerResult layer).toState s).getReg .x9 = s.getReg .x9 >>> htH layer := by fin_cases layer <;> rfl
  constructor
  · rw [l, ht]
    apply BitVec.eq_of_toNat_eq
    have maskSmall : 2 ^ htH layer - 1 < 2 ^ 64 := by fin_cases layer <;> decide
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt maskSmall,
      Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt (by omega : htLeafIdx treeIdx layer < 2 ^ 64)]
    rfl
  · rw [t, ht]
    apply BitVec.eq_of_toNat_eq
    have taSmall : treeIdx / 2 ^ (layerShift layer + htH layer) < 2 ^ 64 :=
      (Nat.div_le_self _ _).trans_lt (by omega)
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, htTreeAddr]
    rw [← pow_add, Nat.mod_eq_of_lt taSmall]

private theorem digest_header (layer leaf ctr : Nat)
    (hl : layer < 4) (hf : leaf < 1024) (hc : ctr < 2 ^ 24) :
    (36 : Word) ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 12) |||
        (BitVec.ofNat 64 ctr <<< 24) = w0WotsDigest layer leaf ctr := by
  change ((BitVec.ofNat 64 36 ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0WotsDigest
  rw [Nat.mod_eq_of_lt (by omega : layer < 16), Nat.mod_eq_of_lt (by omega : leaf < 4096),
    Nat.mod_eq_of_lt hc]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private theorem digest_packet {s : MachineState} {layer : Fin 4} {treeIdx ctr : Nat} {cur : Node}
    (st : LayerHead s layer treeIdx ctr cur) (ht : treeIdx < 2 ^ 37) (hc : ctr < 2 ^ 24) :
    hashInput ((layerResult layer).toState s) =
      reqWotsDigest layer.val (htLeafIdx treeIdx layer) ctr (htTreeAddr treeIdx layer) cur := by
  let t := (layerResult layer).toState s
  have hidx := indexReg s layer treeIdx st.treeReg ht
  have srcArg : t.getReg .x10 = 0x2000 := by fin_cases layer <;> rfl
  have lenArg : t.getReg .x11 = 64 := by fin_cases layer <;> rfl
  have word0 : t.getMem 0x2000 =
      ((36 : Word) ||| (BitVec.ofNat 64 layer.val <<< 8) ||| (t.getReg .x26 <<< 12) |||
      (s.getMem (BitVec.ofNat 64 (0x23e0 + 8 * layer.val)) <<< 24)) := by fin_cases layer <;> rfl
  have word1 : t.getMem 0x2008 = t.getReg .x9 := by fin_cases layer <;> rfl
  have word2 : t.getMem 0x2010 = cur.1 := by fin_cases layer <;> exact congrArg Prod.fst st.root
  have word3 : t.getMem 0x2018 = cur.2 := by fin_cases layer <;> exact congrArg Prod.snd st.root
  have zero (a : Fin 4) : t.getMem (BitVec.ofNat 64 (0x2020 + 8 * a.val)) = 0 := by
    fin_cases layer <;> fin_cases a <;> rfl
  rw [hashInput_block1 t srcArg lenArg, word0, word1, word2, word3, hidx.1, hidx.2, st.ctrMem,
    digest_header _ _ _ layer.isLt (leafIndex_lt _ _) hc]
  have z0 : t.getMem 0x2020 = 0 := zero 0
  have z1 : t.getMem 0x2028 = 0 := zero 1
  have z2 : t.getMem 0x2030 = 0 := zero 2
  have z3 : t.getMem 0x2038 = 0 := zero 3
  rw [z0, z1, z2, z3]
  rfl

theorem digest_run (answer : Tape) (i : Nat) {s : MachineState} {layer : Fin 4}
    {treeIdx ctr : Nat} {cur : Node} (st : LayerHead s layer treeIdx ctr cur)
    (ht : treeIdx < 2 ^ 37) (hc : ctr < 2 ^ 24) :
    let q := reqWotsDigest layer.val (htLeafIdx treeIdx layer) ctr (htTreeAddr treeIdx layer) cur
    let d := loNode (answer i q)
    ∃ k c t, k ≤ 160 ∧ c ≤ 289 ∧ Trace image answer i s k c 1 1 t ∧
      DigitCheckHead t layer d.1 d.2 ∧ ChainRegs t layer treeIdx ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → a ≠ 0x24e0 → t.getMem a = s.getMem a := by
  intro q d
  let call := (layerResult layer).toState s
  let after := writeHash call (answer i q)
  let t := loadDigest.res.toState after
  have entry := pin_entry (hashBases_entry s _ st.pc st.src st.dst) st.layerReg
  have head : Steps image s (layerResult layer).steps (layerResult layer).cycles call := by
    fin_cases layer
    · exact path_steps layer0 trivial entry
    · exact path_steps layer1 trivial entry
    · exact path_steps layer2 trivial entry
    · exact path_steps layer3 trivial entry
  have ec : fetch image call = some (.base .ECALL) := by
    fin_cases layer
    · exact path_ecall layer0 trivial rfl
    · exact path_ecall layer1 trivial rfl
    · exact path_ecall layer2 trivial rfl
    · exact path_ecall layer3 trivial rfl
  have service : call.getReg .x5 = 0 := by fin_cases layer <;> rfl
  have srcArg : call.getReg .x10 = 0x2000 := by fin_cases layer <;> rfl
  have lenArg : call.getReg .x11 = 64 := by fin_cases layer <;> rfl
  have dstArg : call.getReg .x12 = 0x2200 := by fin_cases layer <;> rfl
  have trace : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash ec service (hashArguments_fixed call srcArg lenArg dstArg)
      (digest_packet st ht hc) (by change 0 < 6; decide)
  have read : Steps image after 5 5 t := path_steps loadDigest trivial
    (pin_entry (pin_entry (init_entry after (by fin_cases layer <;> rfl)) (by fin_cases layer <;> rfl)) (by fin_cases layer <;> rfl))
  have words (a : Word) := writeHash_words call (answer i q) 0x2200 dstArg a
  have hlo : t.getReg .x14 = d.1 := by change after.getMem 0x2200 = _; rw [words]; rfl
  have hhi : t.getReg .x15 = d.2 := by change after.getMem 0x2208 = _; rw [words]; rfl
  have hidx := indexReg s layer treeIdx st.treeReg ht
  refine ⟨_, _, t, ?_, ?_, Trace.ordinary head (trace.trans (.ofSteps read)), ?_, ?_, ?_⟩
  · fin_cases layer <;> decide
  · fin_cases layer <;> decide
  · refine ⟨rfl, hlo, hhi, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fin_cases layer <;> rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases layer <;> rfl
    · fin_cases layer <;> rfl
    · fin_cases layer <;> rfl
    · exact (writeHash_reg call (answer i q) .x9).trans hidx.2
    · fin_cases layer <;> rfl
    · fin_cases layer <;> rfl
    · fin_cases layer <;> rfl
    · exact (writeHash_reg call (answer i q) .x26).trans hidx.1
    · have hwords := writeHash_frame_above call (answer i q) (0x24e0 : Word) 0x2200 dstArg (by decide)
      change after.getMem 0x24e0 = _
      rw [hwords]
      fin_cases layer <;> rfl
    · fin_cases layer <;> rfl
  · intro a ha hn
    change after.getMem a = s.getMem a
    rw [writeHash_frame_outside call _ a 0x2200 dstArg (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat
      omega)]
    apply Result.toState_getMem_frame
    intro p hp he
    have writes : (layerResult layer).st.mem.all (fun p =>
        p.1.base.isNone && ((decide (0x2000 ≤ p.1.off.toNat ∧ p.1.off.toNat < 0x2040)) || p.1.off == (0x24e0 : Word))) = true := by
      fin_cases layer <;> decide
    obtain ⟨base, value⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp writes p hp)
    have hb : p.1.base = none := by simpa using base
    have heq : a = p.1.off := by simpa only [Addr.eval, hb] using he
    rcases Bool.or_eq_true_iff.mp value with range | count
    · have hr := of_decide_eq_true range
      rw [heq] at ha
      omega
    · exact hn (heq.trans (beq_iff_eq.mp count))

shrincs_block initChains := pathRun {} image 0x18c8 6 0x18bc (pin SymState.init .x3 0x2200)
shrincs_block chainBranch := symRunAux {} (Images.verifyCode.drop 562) 0x18c8 1 SymState.init
shrincs_block readChain := pathRun {noAlias := true} image 0x1900 20 0x18cc (pin SymState.init .x3 0x2200)
shrincs_block writeEnd := pathRun {noAlias := true} image 0x18c8 18 0x1964 (pin SymState.init .x3 0x2200)

structure ChainsHead (s : MachineState) (layer : Fin 4) (treeIdx chain : Nat) : Prop where
  pc : s.pc = 0x18c8
  regs : ChainRegs s layer treeIdx
  chainReg : s.getReg .x21 = BitVec.ofNat 64 chain
  stepLimit : s.getReg .x22 = BitVec.ofNat 64 (htW layer - 1)

private theorem wSmall (layer : Fin 4) : htW layer < 67 := by fin_cases layer <;> decide

private theorem w_minus_one (layer : Fin 4) :
    BitVec.ofNat 64 (htW layer) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htW layer - 1) := by
  fin_cases layer <;> decide

private def ChainFrameMem (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x3800) ∨ 0x3960 ≤ a.toNat → a ≠ 0x24c8 → a ≠ 0x24d8 →
    t.getMem a = s.getMem a

theorem init_chains (s : MachineState) (l : Fin 4) (treeIdx : Nat)
    (pc : s.pc = 0x18bc) (st : ChainRegs s l treeIdx) :
    let t := initChains.res.toState s
    Steps image s 3 3 t ∧ ChainsHead t l treeIdx 0 ∧ t.getMem 0x24c8 = 0 ∧ ChainFrameMem s t := by
  intro t
  refine ⟨path_steps initChains trivial (pin_entry (init_entry s pc) st.dst),
    ⟨rfl, ⟨st.src, rfl, st.layerReg, st.treeReg, st.heightReg, st.radix, st.chainCount,
      st.leafReg, st.countMem, st.signature⟩, rfl, ?_⟩, rfl, fun _ _ h _ => if_neg h⟩
  change s.getReg .x19 + 0xffffffffffffffff#64 = _
  rw [st.radix, w_minus_one]

private theorem chains_branch_pc {s : MachineState} {layer : Fin 4} {treeIdx chain : Nat}
    (st : ChainsHead s layer treeIdx chain) (hc : chain ≤ htL layer) :
    (chainBranch.res.toState s).pc = if chain < htL layer then 0x18cc else 0x1998 := by
  have n := htL_le_22 layer
  change (if !BitVec.ult (s.getReg .x21) (s.getReg .x20) then (0x1998 : Word) else 0x18cc) = _
  rw [st.chainReg, st.regs.chainCount, wordUlt (by omega) (by omega)]
  by_cases h : chain < htL layer <;> simp [h]

private theorem chainAddress (base chain : Nat) (k : Nat) :
    (BitVec.ofNat 64 chain <<< k) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 2 ^ k * chain) := by
  rw [wordShl, ofNat64_add]
  congr 1
  rw [Nat.add_comm, Nat.mul_comm]

private theorem sigPtrValid (l : Fin 4) : 0x80 + htSigOff l + 16 * htL l ≤ 0x2000 := by
  fin_cases l <;> decide

private theorem sigPtrAlign (l : Fin 4) : (0x80 + htSigOff l) % 8 = 0 := by
  fin_cases l <;> decide


def topAddr (l : Fin 4) : Word := BitVec.ofNat 64 (0x2410 + 8 * l.val)

private theorem topAddr_eq {s : MachineState} {l : Fin 4} {treeIdx : Nat} (st : ChainRegs s l treeIdx) :
    (s.getReg .x8 <<< 3) + 0x2410 = topAddr l := by
  rw [st.layerReg]
  exact chainAddress _ _ _

private theorem chain_read_oblig {s : MachineState} {l : Fin 4} {treeIdx chain : Nat}
    (st : ChainsHead s l treeIdx chain) (hc : chain < htL l) :
    readChain.res.obligs (chainBranch.res.toState s) := by
  let p := 0x80 + htSigOff l
  let r := s.getReg .x21
  let sig := s.getReg .x27 + (r <<< (4 : Nat))
  let dig := (r <<< (3 : Nat)) + 0x2320
  have eqSig : sig = BitVec.ofNat 64 (p + 16 * chain) := by
    change s.getReg .x27 + (s.getReg .x21 <<< 4) = _
    rw [st.chainReg, st.regs.signature, BitVec.add_comm]
    exact chainAddress _ _ _
  have eqDig : dig = Half.addr chain := by
    change (s.getReg .x21 <<< 3) + BitVec.ofNat 64 0x2320 = _
    rw [st.chainReg]
    exact chainAddress _ _ _
  have hSig := sigPtrValid l
  have aSig := sigPtrAlign l
  have lh := htL_le_22 l
  have hi := l.isLt
  have size : MEMORY_BYTES = 16777216 := rfl
  simp only [readChain.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
    Result.toState_getReg, BitVec.add_zero]
  change dig ≠ (0x24d8 : Word) ∧ accessValid dig 8 = true ∧
    accessValid ((s.getReg .x8 <<< 3) + 0x2410) 8 = true ∧
    accessValid (sig + BitVec.ofNat 64 8) 8 = true ∧ accessValid sig 8 = true
  rw [eqDig, eqSig, topAddr_eq st.regs, ofNat64_add]
  refine ⟨?_, validDword _ (by omega) (by omega), validDword _ (by omega) (by omega),
    validDword _ (by omega) (by omega), validDword _ (by omega) (by omega)⟩
  intro h
  have h' := congrArg BitVec.toNat h
  rw [Half.addr_toNat _ (by omega)] at h'
  change 0x2320 + 8 * chain = 0x24d8 at h'
  omega

private def endAddr (j : Nat) : Word := BitVec.ofNat 64 (0x3800 + 16 * j)

private theorem end_toNat (j : Nat) (bound : j < 22) :
    (endAddr j).toNat = 0x3800 + 16 * j ∧ (endAddr j + 8).toNat = 0x3800 + 16 * j + 8 := by
  constructor
  · exact Nat.mod_eq_of_lt (lt_trans (by omega : 0x3800 + 16 * j < 0x3960) (by decide))
  · change (BitVec.ofNat 64 (0x3800 + 16 * j) + BitVec.ofNat 64 8).toNat = _
    rw [ofNat64_add]
    exact Nat.mod_eq_of_lt (lt_trans (by omega : 0x3800 + 16 * j + 8 < 0x3960) (by decide))

private theorem end_write {s : MachineState} {chain : Nat} {n : Node129}
    (reg : s.getReg .x21 = BitVec.ofNat 64 chain) (hc : chain < 22)
    (node : (s.getReg .x23, s.getReg .x24) = node129To128 n)
    (top : s.getMem 0x24d8 = topBit64 n.2.2) :
    writeEnd.res.obligs s ∧ ∀ a : Word, (writeEnd.res.toState s).getMem a =
      if a = 0x24c8 then s.getMem 0x24c8 ||| (topBit64 n.2.2 <<< chain)
      else if a = endAddr chain + 8 then n.2.1 else if a = endAddr chain then n.1 else s.getMem a := by
  have lo : (s.getReg .x21 <<< 4) + 0x3800 = endAddr chain := by
    rw [reg]
    exact chainAddress _ _ _
  have hi : (s.getReg .x21 <<< 4) + 0x3808 = endAddr chain + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  constructor
  · have size : MEMORY_BYTES = 16777216 := rfl
    change (0x24c8 : Word) ≠ (s.getReg .x21 <<< 4) + 0x3800 ∧
      (0x24c8 : Word) ≠ (s.getReg .x21 <<< 4) + 0x3808 ∧
      (0x24d8 : Word) ≠ (s.getReg .x21 <<< 4) + 0x3800 ∧
      (0x24d8 : Word) ≠ (s.getReg .x21 <<< 4) + 0x3808 ∧
      accessValid ((s.getReg .x21 <<< 4) + 0x3808) 8 = true ∧
      accessValid ((s.getReg .x21 <<< 4) + 0x3800) 8 = true
    rw [lo, hi]
    have bounds := end_toNat chain hc
    have ne (v : Word) (hv : v.toNat < 0x3800) : v ≠ endAddr chain ∧ v ≠ endAddr chain + 8 := by
      constructor
      · intro he
        have he' := congrArg BitVec.toNat he
        rw [bounds.1] at he'
        omega
      · intro he
        have he' := congrArg BitVec.toNat he
        rw [bounds.2] at he'
        omega
    obtain ⟨n₀, n₁⟩ := ne 0x24c8 (by decide)
    obtain ⟨n₂, n₃⟩ := ne 0x24d8 (by decide)
    change _ ∧ _ ∧ _ ∧ _ ∧ accessValid (BitVec.ofNat 64 (0x3800 + 16 * chain) + BitVec.ofNat 64 8) 8 = true ∧ _
    rw [ofNat64_add]
    exact ⟨n₀, n₁, n₂, n₃, validDword _ (by omega) (by omega), validDword _ (by omega) (by omega)⟩
  · intro a
    change (if a = 0x24c8 then s.getMem 0x24c8 ||| BinOp.eval .sll (s.getMem 0x24d8) (s.getReg .x21)
      else if a = (s.getReg .x21 <<< 4) + 0x3808 then s.getReg .x24
      else if a = (s.getReg .x21 <<< 4) + 0x3800 then s.getReg .x23 else s.getMem a) = _
    rw [lo, hi, show s.getReg .x23 = n.1 from congrArg Prod.fst node,
      show s.getReg .x24 = n.2.1 from congrArg Prod.snd node, top]
    simp only [BinOp.eval, reg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hc (by decide : 22 < 2 ^ 64)),
      Nat.mod_eq_of_lt (lt_trans hc (by decide : 22 < 64))]

theorem chain_step (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4}
    {treeIdx chain digit : Nat} {sigNode : Node129} (st : ChainsHead s l treeIdx chain)
    (hc : chain < htL l) (hd : digit ≤ htW l - 1)
    (dMem : s.getMem (Half.addr chain) = BitVec.ofNat 64 digit)
    (sigMem : nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * chain)) = node129To128 sigNode)
    (sigTop : ((s.getMem (topAddr l) >>> chain) &&& 1) = topBit64 sigNode.2.2) :
    let n := htW l - 1 - digit
    let out := wotsChainOn answer l (htLeafIdx treeIdx l) chain (htTreeAddr treeIdx l) n i digit sigNode
    ∃ t, Trace image answer i s (33 * n + 28) (162 * n + 28) n n t ∧
      ChainsHead t l treeIdx (chain + 1) ∧ ChainFrameMem s t ∧
      t.getMem 0x24c8 = s.getMem 0x24c8 ||| (topBit64 out.2.2 <<< chain) ∧
      ∀ a : Word, 0x3800 ≤ a.toNat → t.getMem a =
        if a = endAddr chain + 8 then out.2.1 else if a = endAddr chain then out.1 else s.getMem a := by
  intro n out
  let b := chainBranch.res.toState s
  let entry := readChain.res.toState b
  have countLt := htL_le_22 l
  have bound : chain < 22 := by omega
  have br : Steps image s 1 1 b := block_steps chainBranch
    (codeAt_drop image 0x18c8 562 rfl (by decide)) trivial (init_entry s st.pc)
  have read : Steps image b 13 13 entry := path_steps readChain (chain_read_oblig st hc)
    (pin_entry (init_entry b ((chains_branch_pc st hc.le).trans (if_pos hc))) (show b.getReg .x3 = 0x2200 from st.regs.dst))
  have sigAddr : s.getReg .x27 + (s.getReg .x21 <<< 4) = BitVec.ofNat 64 (0x80 + htSigOff l + 16 * chain) := by
    rw [st.chainReg, st.regs.signature, BitVec.add_comm]
    exact chainAddress _ _ _
  have digitAddr : (s.getReg .x21 <<< 3) + 0x2320 = Half.addr chain := by
    rw [st.chainReg]
    exact chainAddress _ _ _
  have stepReg : entry.getReg .x25 = BitVec.ofNat 64 digit := by
    change s.getMem ((s.getReg .x21 <<< 3) + 0x2320) = _
    rw [digitAddr, dMem]
  have low : entry.getReg .x23 = sigNode.1 := by
    change s.getMem (s.getReg .x27 + (s.getReg .x21 <<< 4)) = _
    rw [sigAddr]
    exact congrArg Prod.fst sigMem
  have high : entry.getReg .x24 = sigNode.2.1 := by
    change s.getMem ((s.getReg .x27 + (s.getReg .x21 <<< 4)) + 8) = _
    rw [sigAddr]
    exact congrArg Prod.snd sigMem
  have top : entry.getMem 0x24d8 = topBit64 sigNode.2.2 := by
    change BinOp.eval .srl (s.getMem ((s.getReg .x8 <<< 3) + 0x2410)) (s.getReg .x21) &&& 1 = _
    simp only [BinOp.eval, topAddr_eq st.regs, st.chainReg, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans bound (by decide : 22 < 2 ^ 64)), Nat.mod_eq_of_lt (lt_trans bound (by decide : 22 < 64))]
    exact sigTop
  have entryHead : WotsHead entry l (htLeafIdx treeIdx l) chain digit (htTreeAddr treeIdx l) sigNode :=
    ⟨rfl, st.regs.src, rfl, st.regs.layerReg, st.regs.leafReg, st.chainReg, stepReg,
      st.stepLimit, st.regs.treeReg, low, high, top⟩
  obtain ⟨m, loop, pc, src, dst, layerReg, leafReg, chainReg, limit, ta, value, flag, frame⟩ :=
    wots_loop answer l (htLeafIdx treeIdx l) chain (htTreeAddr treeIdx l) (leafIndex_lt _ _) bound
      n i digit (by dsimp only [n]; omega) entry sigNode entryHead
  obtain ⟨valid, write⟩ := end_write chainReg bound value flag
  let t := writeEnd.res.toState m
  have store : Steps image m 13 13 t := path_steps writeEnd valid (pin_entry (init_entry m pc) dst)
  have whole := Trace.ordinary (br.trans read) (loop.trans (.ofSteps store))
  have mem (a : Word) (ha : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat)
      (hb : a.toNat < 0x2200 ∨ 0x2220 ≤ a.toNat) (hn : a ≠ 0x24c8) (ht : a ≠ 0x24d8) :
      t.getMem a = if a = endAddr chain + 8 then out.2.1 else if a = endAddr chain then out.1 else s.getMem a := by
    rw [write a, if_neg hn, frame.mem a ha hb ht]
    change (if a = endAddr chain + 8 then out.2.1 else if a = endAddr chain then out.1 else
      if a = 0x24d8 then _ else s.getMem a) = _
    rw [if_neg ht]
  refine ⟨t, whole.costs (by omega) (by omega) rfl rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, ⟨src, rfl, layerReg, ta,
      (frame.regs .x18 (by decide)).trans st.regs.heightReg,
      (frame.regs .x19 (by decide)).trans st.regs.radix,
      (frame.regs .x20 (by decide)).trans st.regs.chainCount, leafReg, ?_,
      (frame.regs .x27 (by decide)).trans st.regs.signature⟩, ?_, limit⟩
    · rw [mem 0x24e0 (by decide) (by decide) (by decide) (by decide)]
      have lo : (0x24e0 : Word) ≠ endAddr chain := by
        intro eq; have h := congrArg BitVec.toNat eq; rw [(end_toNat _ bound).1] at h; change 0x24e0 = _ at h; omega
      have hi : (0x24e0 : Word) ≠ endAddr chain + 8 := by
        intro eq; have h := congrArg BitVec.toNat eq; rw [(end_toNat _ bound).2] at h; change 0x24e0 = _ at h; omega
      rw [if_neg hi, if_neg lo, st.regs.countMem]
    · change m.getReg .x21 + BitVec.ofNat 64 1 = _
      rw [chainReg, ofNat64_add]
  · intro a ha hn ht
    rw [mem a (by omega) (by omega) hn ht]
    have lo (eq : a = endAddr chain) : False := by rw [eq, (end_toNat _ bound).1] at ha; omega
    have hi (eq : a = endAddr chain + 8) : False := by rw [eq, (end_toNat _ bound).2] at ha; omega
    rw [if_neg hi, if_neg lo]
  · rw [write 0x24c8, if_pos rfl, frame.mem 0x24c8 (by decide) (by decide) (by decide)]
    rfl
  · intro a ha
    exact mem a (by omega) (by omega)
      (by intro eq; rw [eq] at ha; revert ha; decide)
      (by intro eq; rw [eq] at ha; revert ha; decide)

private theorem ChainFrameMem.trans {s t u : MachineState} (first : ChainFrameMem s t)
    (last : ChainFrameMem t u) : ChainFrameMem s u :=
  fun a h h₀ h₁ => (last a h h₀ h₁).trans (first a h h₀ h₁)

private def stepCount (l : Fin 4) (lo hi : Word) (j : Nat) : Nat :=
  if h : j < htL l then htW l - 1 - extractDigit l lo hi ⟨j, h⟩ else 0

def chainCalls (l : Fin 4) (lo hi : Word) (n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, stepCount l lo hi j

theorem chainCalls_full (l : Fin 4) (lo hi : Word) (accept : wotsAccept l lo hi = true) :
    chainCalls l lo hi (htL l) = htL l * (htW l - 1) - htTargetSum l := by
  have sum : digitSum l lo hi = htTargetSum l := by
    have h := accept
    dsimp only [wotsAccept] at h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  rw [← verify_steps_sum l lo hi sum, chainCalls, ← Fin.sum_univ_eq_sum_range (stepCount l lo hi)]
  apply Finset.sum_congr rfl
  intro j _
  unfold stepCount
  rw [dif_pos j.isLt]

def chainEndOn (answer : Tape) (i : Nat) (l : Fin 4) (treeIdx : Nat)
    (lo hi : Word) (sig : HtLayerSig l) (j : Fin (htL l)) : Node129 :=
  wotsChainOn answer l (htLeafIdx treeIdx l) j.val (htTreeAddr treeIdx l)
    (stepCount l lo hi j.val) (i + chainCalls l lo hi j.val) (extractDigit l lo hi j) (sig.wots j)

theorem chainEndOn_const (h : Hash) (i : Nat) (l : Fin 4) (treeIdx : Nat)
    (lo hi : Word) (sig : HtLayerSig l) (j : Fin (htL l)) :
    chainEndOn (fun _ => h) i l treeIdx lo hi sig j =
      wotsChainF h l (htLeafIdx treeIdx l) j.val (htTreeAddr treeIdx l) (sig.wots j)
        (extractDigit l lo hi j) (htW l - 1 - extractDigit l lo hi j) := by
  rw [chainEndOn, wotsChainOn_const, stepCount, dif_pos j.isLt]

private theorem end_table_update {s t : MachineState} {j k : Nat} {n : Node}
    (hj : j < 22) (hk : k < 22)
    (write : ∀ a : Word, 0x3800 ≤ a.toNat → t.getMem a =
      if a = endAddr j + 8 then n.2 else if a = endAddr j then n.1 else s.getMem a) :
    nodeAt t (endAddr k) = if k = j then n else nodeAt s (endAddr k) := by
  have low := (end_toNat k hk).1
  have high := (end_toNat k hk).2
  have loMem := write (endAddr k) (by omega)
  have hiMem := write (endAddr k + 8) (by omega)
  by_cases same : k = j
  · subst k
    rw [if_pos rfl]
    have ne (eq : endAddr j = endAddr j + 8) : False := by
      have h := congrArg BitVec.toNat eq
      rw [low, high] at h
      omega
    apply Prod.ext
    · change t.getMem _ = n.1
      rw [loMem, if_neg ne, if_pos rfl]
    · change t.getMem (_ + 8) = n.2
      rw [hiMem, if_pos rfl]
  · have eqA : endAddr k ≠ endAddr j + 8 := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [low, (end_toNat j hj).2] at eq
      omega
    have eqB : endAddr k ≠ endAddr j := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [low, (end_toNat j hj).1] at eq
      omega
    have eqC : endAddr k + 8 ≠ endAddr j + 8 := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [high, (end_toNat j hj).2] at eq
      omega
    have eqD : endAddr k + 8 ≠ endAddr j := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [high, (end_toNat j hj).1] at eq
      omega
    rw [if_neg same]
    apply Prod.ext
    · change t.getMem _ = s.getMem _
      rw [loMem, if_neg eqA, if_neg eqB]
    · change t.getMem (_ + 8) = s.getMem (_ + 8)
      rw [hiMem, if_neg eqC, if_neg eqD]

theorem chains_run (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4} {treeIdx : Nat}
    (start : ChainsHead s l treeIdx 0) (lo hi : Word) (sig : HtLayerSig l)
    (digitMem : ∀ j : Fin (htL l), s.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit l lo hi j))
    (sigMem : ∀ j : Fin (htL l), nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) = node129To128 (sig.wots j))
    (sigTop : ∀ j : Fin (htL l), (s.getMem (topAddr l) >>> j.val) &&& 1 = topBit64 (sig.wots j).2.2)
    (mask₀ : s.getMem 0x24c8 = 0)
    (n : Nat) (hn : n ≤ htL l) :
    let calls := chainCalls l lo hi n
    ∃ t, Trace image answer i s (33 * calls + 28 * n) (162 * calls + 28 * n) calls calls t ∧
      ChainsHead t l treeIdx n ∧ ChainFrameMem s t ∧
      t.getMem 0x24c8 = wotsTopMask (fun j : Fin n => chainEndOn answer i l treeIdx lo hi sig ⟨j.val, by omega⟩) ∧
      ∀ j : Fin (htL l), nodeAt t (endAddr j.val) =
        if j.val < n then node129To128 (chainEndOn answer i l treeIdx lo hi sig j) else nodeAt s (endAddr j.val) := by
  intro calls
  induction n with
  | zero =>
    exact ⟨s, .empty _ _, start, fun _ _ _ _ => rfl, mask₀, fun _ => (if_neg (Nat.not_lt_zero _)).symm⟩
  | succ n ih =>
    obtain ⟨p, path, head, frame, mask, table⟩ := ih (by omega)
    let j : Fin (htL l) := ⟨n, by omega⟩
    have hl := htL_le_22 l
    have step : htW l - 1 - extractDigit l lo hi j = stepCount l lo hi n := by
      unfold stepCount
      rw [dif_pos j.isLt]
    have readDigit : p.getMem (Half.addr n) = BitVec.ofNat 64 (extractDigit l lo hi j) := by
      have ad := Half.addr_toNat n (by omega)
      have ne (v : Word) (hv : 0x23d0 ≤ v.toNat) : Half.addr n ≠ v := by
        intro h
        rw [h] at ad
        omega
      rw [frame _ (Or.inr (Or.inl (by rw [ad]; omega))) (ne _ (by decide)) (ne _ (by decide))]
      exact digitMem j
    let a := BitVec.ofNat 64 (0x80 + htSigOff l + 16 * n)
    have size := sigPtrValid l
    have addrLo : a.toNat < 0x2000 := by
      change (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * n)).toNat < _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have addrHi : (a + 8).toNat < 0x2000 := by
      change (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * n) + BitVec.ofNat 64 8).toNat < _
      rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have readSig : nodeAt p a = node129To128 (sig.wots j) := by
      refine (Prod.ext (frame a (Or.inl addrLo) ?_ ?_) (frame (a + 8) (Or.inl addrHi) ?_ ?_)).trans (sigMem j) <;>
        intro eq <;> first | (rw [eq] at addrLo; revert addrLo; decide) | (rw [eq] at addrHi; revert addrHi; decide)
    have topMem : p.getMem (topAddr l) = s.getMem (topAddr l) := by
      fin_cases l <;> exact frame _ (by decide) (by decide) (by decide)
    have readTop : (p.getMem (topAddr l) >>> n) &&& 1 = topBit64 (sig.wots j).2.2 := by
      rw [topMem]
      exact sigTop j
    obtain ⟨t, next, ready, keep, maskNext, mem⟩ := chain_step answer (i + chainCalls l lo hi n) head j.isLt
      (extractDigit_le_w_sub_one l lo hi j) readDigit readSig readTop
    have total : calls = chainCalls l lo hi n + stepCount l lo hi n := by
      change chainCalls l lo hi (n + 1) = _
      unfold chainCalls
      rw [Finset.sum_range_succ]
    have trace := path.trans next
    refine ⟨t, trace.costs (by rw [total, ← step]; omega) (by rw [total, ← step]; omega)
      (by rw [total, ← step]) (by rw [total, ← step]), ready, ChainFrameMem.trans frame keep, ?_, ?_⟩
    · rw [maskNext, mask]
      have hs := wotsTopMask_snoc
        (fun j' : Fin (n + 1) => chainEndOn answer i l treeIdx lo hi sig ⟨j'.val, by omega⟩)
        (by omega : n < 64)
      change _ ||| (topBit64 (wotsChainOn answer l (htLeafIdx treeIdx l) n (htTreeAddr treeIdx l)
        (htW l - 1 - extractDigit l lo hi j) (i + chainCalls l lo hi n) (extractDigit l lo hi j) (sig.wots j)).2.2 <<< n) = _
      rw [step]
      exact hs
    · intro q
      let out := wotsChainOn answer l (htLeafIdx treeIdx l) n (htTreeAddr treeIdx l)
        (htW l - 1 - extractDigit l lo hi j) (i + chainCalls l lo hi n) (extractDigit l lo hi j) (sig.wots j)
      rw [end_table_update (s := p) (n := node129To128 out) (by omega : n < 22) (by have := q.isLt; omega) mem]
      by_cases same : q.val = n
      · have hq : q = j := Fin.ext same
        subst q
        rw [if_pos rfl, if_pos (by change n < n + 1; omega)]
        unfold out
        rw [chainEndOn, ← step]
      · rw [if_neg same, table]
        have h : q.val < n ↔ q.val < n + 1 := by omega
        simp only [h]


shrincs_block xmssBranch := symRunAux {} (Images.verifyCode.drop 649) 0x1a24 1 SymState.init
shrincs_block xmssAuth := symRunAux {} (Images.verifyCode.drop 651) 0x1a2c 4 SymState.init
shrincs_block xmssRead := symRunAux {} (Images.verifyCode.drop 658) 0x1a48 12 hashBases
shrincs_block xmssEven := pathRun {} image 0 14 0x1a78 hashBases
shrincs_block xmssOdd := pathRun {} image 0 13 0x1a8c hashBases
shrincs_block xmssAnswer := pathRun {} image 0x1a24 12 0x1b1c (pin (pin SymState.init .x3 0x2200) .x1 0x1aa8)
shrincs_block xmssExit := pathRun {} image 0x1ac8 2 0x1a28 SymState.init

structure XmssHead (s : MachineState) (layer : Fin 4) (height index ptr : Nat)
    (tree : Word) (node : Node) : Prop where
  pc : s.pc = 0x1a24
  source : s.getReg .x31 = 0x2000
  dest : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 layer.val
  heightReg : s.getReg .x22 = BitVec.ofNat 64 height
  countReg : s.getReg .x19 = BitVec.ofNat 64 (xmssLevelCount (htN layer) (height - 1))
  heightLimit : s.getReg .x18 = BitVec.ofNat 64 (htH layer)
  indexReg : s.getReg .x26 = BitVec.ofNat 64 index
  ptrReg : s.getReg .x21 = BitVec.ofNat 64 ptr
  treeReg : s.getReg .x9 = tree
  low : s.getReg .x23 = node.1
  high : s.getReg .x24 = node.2

private theorem htH_small (layer : Fin 4) : htH layer ≤ 10 := by fin_cases layer <;> decide

private theorem xmssBranch_path (s : MachineState) (pc : s.pc = 0x1a24) :
    Steps image s 1 1 (xmssBranch.res.toState s) :=
  block_steps xmssBranch (codeAt_drop image 0x1a24 649 rfl (by decide)) trivial (init_entry s pc)

private theorem xmssBranch_pc {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node)
    (small : height ≤ htH layer + 1) :
    (xmssBranch.res.toState s).pc = if height ≤ htH layer then 0x1a2c else 0x1a28 := by
  have hh := htH_small layer
  change (if !BitVec.ult (s.getReg .x18) (s.getReg .x22) then (0x1a2c : Word) else 0x1a28) = _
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

private def xmssPut (even : Bool) : Result := if even then xmssEven.res else xmssOdd.res

private def xmssQuery (layer : Fin 4) (height index : Nat) (tree : Word)
    (node sibling : Node) : Query :=
  reqXmssNode layer.val height (index / 2) tree
    (if index % 2 = 0 then node else sibling) (if index % 2 = 0 then sibling else node)

private theorem xmss_read_oblig {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node)
    (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    xmssAuth.res.obligs (xmssBranch.res.toState s) := by
  simp only [xmssAuth.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
    Result.toState_getReg, BitVec.add_zero]
  change accessValid (s.getReg .x21 + BitVec.ofNat 64 8) 8 = true ∧
    accessValid (s.getReg .x21) 8 = true
  rw [head.ptrReg, ofNat64_add]
  have size : MEMORY_BYTES = 16777216 := rfl
  exact ⟨validDword _ (by omega) (by omega), validDword _ (by omega) align⟩

private theorem htN_small (layer : Fin 4) : htN layer ≤ 1024 := by fin_cases layer <;> decide

private theorem xmssCount_le (cnt k : Nat) : xmssLevelCount cnt k ≤ cnt := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [xmssLevelCount_succ_right]; omega

private theorem xmss_count_advance (layer : Fin 4) (height : Nat) (pos : 0 < height) :
    (BitVec.ofNat 64 (xmssLevelCount (htN layer) (height - 1)) + BitVec.ofNat 64 1) >>> (1 : Nat) =
      BitVec.ofNat 64 (xmssLevelCount (htN layer) (height + 1 - 1)) := by
  have h := (xmssCount_le (htN layer) (height - 1)).trans (htN_small layer)
  rw [ofNat64_add, shr_one _ (lt_trans (by omega : xmssLevelCount (htN layer) (height - 1) + 1 < 2048) (by decide)),
    show height + 1 - 1 = height - 1 + 1 by omega, xmssLevelCount_succ_right]

private theorem xmss_auth_pc {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node) (hi : index < 1024) :
    (xmssAuth.res.toState (xmssBranch.res.toState s)).pc =
      if (index ^^^ 1) < xmssLevelCount (htN layer) (height - 1) then 0x1a48 else 0x1a3c := by
  have count := (xmssCount_le (htN layer) (height - 1)).trans (htN_small layer)
  change (if BitVec.ult (s.getReg .x26 ^^^ (1 : Word)) (s.getReg .x19) then (0x1a48 : Word) else 0x1a3c) = _
  rw [head.indexReg, head.countReg]
  change (if decide ((BitVec.ofNat 64 index ^^^ (1 : Word)).toNat <
      (BitVec.ofNat 64 (xmssLevelCount (htN layer) (height - 1))).toNat) then (0x1a48 : Word) else 0x1a3c) = _
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hi (by decide)),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt count (by decide))]
  change (if decide ((index ^^^ 1) < _) then (0x1a48 : Word) else 0x1a3c) = _
  split <;> simp_all

private theorem xmss_read_pc (s : MachineState) (index : Nat)
    (reg : s.getReg .x26 = BitVec.ofNat 64 index) (bound : index < 1024) :
    (xmssRead.res.toState (xmssAuth.res.toState (xmssBranch.res.toState s))).pc =
      if index % 2 = 0 then 0x1a78 else 0x1a8c := by
  change (if (s.getReg .x26 &&& 1#64) != 0#64 then (0x1a8c : Word) else 0x1a78) = _
  rw [reg, mask_one _ (by omega)]
  have rem : index % 2 = 0 ∨ index % 2 = 1 := by omega
  rcases rem with rem | rem <;> simp [rem]

private theorem xmss_request_packet {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node)
    (hh : height ≤ htH layer) (hi : index < 1024) :
    let b := xmssAuth.res.toState (xmssBranch.res.toState s)
    let r := xmssRead.res.toState b
    let call := (xmssPut (decide (index % 2 = 0))).toState r
    hashInput call = xmssQuery layer height index tree node (nodeAt s (BitVec.ofNat 64 ptr)) := by
  intro b r call
  let addr := BitVec.ofNat 64 ptr
  let sib := nodeAt s addr
  have hdr : r.getMem 0x2000 = w0XmssNode layer.val height (index / 2) := by
    change (32 : Word) ||| (s.getReg .x8 <<< 8) ||| (s.getReg .x22 <<< 12) |||
      ((s.getReg .x26 >>> (1 : Nat)) <<< 16) = _
    have ht := htH_small layer
    rw [head.layerReg, head.heightReg, head.indexReg, shr_one _ (by omega),
      xmss_header _ _ _ layer.isLt (by omega) (by omega)]
  have readLo : r.getReg .x28 = sib.1 := by change s.getMem (s.getReg .x21) = _; rw [head.ptrReg]; rfl
  have readHi : r.getReg .x29 = sib.2 := by change s.getMem (s.getReg .x21 + 8) = _; rw [head.ptrReg]; rfl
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

theorem xmss_step (answer : Tape) (i : Nat) {s : MachineState} {layer : Fin 4}
    {height index ptr : Nat} {tree : Word} {node : Node}
    (head : XmssHead s layer height index ptr tree node) (hh : height ≤ htH layer)
    (heightPos : 0 < height) (available : (index ^^^ 1) < xmssLevelCount (htN layer) (height - 1))
    (hi : index < 1024) (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    let k := if index % 2 = 0 then 41 else 40
    ∃ t, Trace image answer i s k (129 + k) 1 1 t ∧
      XmssHead t layer (height + 1) (index / 2) (ptr + 16) tree
        (loNode (answer i (xmssQuery layer height index tree node (nodeAt s (BitVec.ofNat 64 ptr))))) ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a := by
  let b := xmssBranch.res.toState s
  let read := xmssAuth.res.toState b
  let r := xmssRead.res.toState read
  let q := xmssQuery layer height index tree node (nodeAt s (BitVec.ofNat 64 ptr))
  let call := (xmssPut (decide (index % 2 = 0))).toState r
  let after := writeHash call (answer i q)
  let t := xmssAnswer.res.toState after
  have go : b.pc = 0x1a2c := (xmssBranch_pc head (by omega)).trans (if_pos hh)
  have authPath : Steps image b 4 4 read := block_steps xmssAuth
    (codeAt_drop image 0x1a2c 651 rfl (by decide)) (xmss_read_oblig head align bound) (init_entry b go)
  have target : read.pc = 0x1a48 := (xmss_auth_pc head hi).trans (if_pos available)
  have readPath : Steps image read 12 12 r :=
    block_steps xmssRead (codeAt_drop image 0x1a48 658 rfl (by decide))
      trivial (hashBases_entry read _ target head.source head.dest)
  have choosePc := xmss_read_pc s index head.indexReg hi
  have packet : hashInput call = q := xmss_request_packet head hh hi
  have nd : call.getReg .x12 = 0x2200 := by
    by_cases h : index % 2 = 0 <;> simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have digest (a : Word) := writeHash_words call (answer i q) 0x2200 nd a
  have callPc : call.pc = 0x1b18 := by
    by_cases h : index % 2 = 0 <;> simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have fetchCall : fetch image call = some (.base .ECALL) :=
    (show fetch image call = fetch image (initialMachine.setPC call.pc) from rfl).trans
      (callPc.symm ▸ (rfl : fetch image (initialMachine.setPC 0x1b18) = some (.base .ECALL)))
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
  have retAfter : after.getReg .x1 = 0x1aa8 := by
    change (writeHash call (answer i q)).getReg .x1 = _
    rw [writeHash_reg]
    by_cases h : index % 2 = 0 <;> simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have finish : Steps image after 11 11 t := path_steps xmssAnswer trivial (pin_entry (pin_entry (init_entry after (by
    change call.pc + 4 = _
    rw [callPc]
    rfl)) dstAfter) retAfter)
  have before := (xmssBranch_path s head.pc).trans (authPath.trans readPath)
  have full : ∃ k, (k = if index % 2 = 0 then 41 else 40) ∧ Trace image answer i s k (129 + k) 1 1 t := by
    by_cases parity : index % 2 = 0
    · have eq : call = xmssEven.res.toState r := by simp only [call, xmssPut, parity, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      have hpath : Steps image r 12 12 call := by
        rw [eq]
        exact path_steps xmssEven trivial (hashBases_entry r _ (choosePc.trans (if_pos parity)) rfl rfl)
      exact ⟨41, (if_pos parity).symm, Trace.ordinary (before.trans hpath) (hd.trans (.ofSteps finish))⟩
    · have eq : call = xmssOdd.res.toState r := by simp only [call, xmssPut, parity, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      have hpath : Steps image r 11 11 call := by
        rw [eq]
        exact path_steps xmssOdd trivial (hashBases_entry r _ (choosePc.trans (if_neg parity)) rfl rfl)
      exact ⟨40, (if_neg parity).symm, Trace.ordinary (before.trans hpath) (hd.trans (.ofSteps finish))⟩
  obtain ⟨k, hk, trace⟩ := full
  subst k
  refine ⟨t, trace, ?_, ?_⟩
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
    · change after.getMem 0x2208 = _
      rw [digest]
      rfl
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


shrincs_block zeroLo := symRunAux {} (Images.verifyCode.drop 655) 0x1a3c 1 SymState.init
shrincs_block zeroHi := symRunAux {} (Images.verifyCode.drop 656) 0x1a40 1 SymState.init
shrincs_block skipHash := pathRun {} image 0x1a24 8 0x1a44 SymState.init

private theorem xmss_promote {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node)
    (hh : height ≤ htH layer) (hp : 0 < height) (hi : index < 1024)
    (absent : ¬ (index ^^^ 1) < xmssLevelCount (htN layer) (height - 1))
    (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    ∃ k t, k ≤ 14 ∧ Steps image s k k t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      if nodeAt s (BitVec.ofNat 64 ptr) = (0, 0) then
        XmssHead t layer (height + 1) (index / 2) (ptr + 16) tree node else t.pc = 0x1afc := by
  let b := xmssBranch.res.toState s
  let r := xmssAuth.res.toState b
  let u := zeroLo.res.toState r
  let v := zeroHi.res.toState u
  let t := skipHash.res.toState v
  have go : b.pc = 0x1a2c := (xmssBranch_pc head (by omega)).trans (if_pos hh)
  have auth : Steps image b 4 4 r := block_steps xmssAuth
    (codeAt_drop image 0x1a2c 651 rfl (by decide)) (xmss_read_oblig head align bound) (init_entry b go)
  have path := (xmssBranch_path s head.pc).trans auth
  have target : r.pc = 0x1a3c := (xmss_auth_pc head hi).trans (if_neg absent)
  have lp : Steps image r 1 1 u := block_steps zeroLo
    (codeAt_drop image 0x1a3c 655 rfl (by decide)) trivial (init_entry r target)
  let sib := nodeAt s (BitVec.ofNat 64 ptr)
  have lo : r.getReg .x28 = sib.1 := by change s.getMem (s.getReg .x21) = _; rw [head.ptrReg]; rfl
  have hhg : u.getReg .x29 = sib.2 := by change s.getMem (s.getReg .x21 + 8) = _; rw [head.ptrReg]; rfl
  have lpc : u.pc = if sib.1 = 0 then 0x1a40 else 0x1afc := by
    change (if r.getReg .x28 != 0 then (0x1afc : Word) else 0x1a40) = _
    rw [lo]
    by_cases h : sib.1 = 0 <;> simp [h]
  by_cases zl : sib.1 = 0
  · have rp : Steps image u 1 1 v := block_steps zeroHi
      (codeAt_drop image 0x1a40 656 rfl (by decide)) trivial (init_entry u (lpc.trans (if_pos zl)))
    have rpc : v.pc = if sib.2 = 0 then 0x1a44 else 0x1afc := by
      change (if u.getReg .x29 != 0 then (0x1afc : Word) else 0x1a44) = _
      rw [hhg]
      by_cases h : sib.2 = 0 <;> simp [h]
    by_cases zh : sib.2 = 0
    · have eq : sib = (0, 0) := Prod.ext zl zh
      have tail : Steps image v 7 7 t := path_steps skipHash trivial (init_entry v (rpc.trans (if_pos zh)))
      refine ⟨14, t, by decide, (path.trans (lp.trans rp)).trans tail, fun _ => rfl, ?_⟩
      rw [if_pos eq]
      refine ⟨rfl, head.source, head.dest, head.layerReg, ?_, ?_, head.heightLimit, ?_, ?_,
        head.treeReg, head.low, head.high⟩
      · change s.getReg .x22 + BitVec.ofNat 64 1 = _
        rw [head.heightReg, ofNat64_add]
      · change (s.getReg .x19 + BitVec.ofNat 64 1) >>> (1 : Nat) = _
        rw [head.countReg]
        exact xmss_count_advance layer height hp
      · change s.getReg .x26 >>> (1 : Nat) = _
        rw [head.indexReg, shr_one _ (lt_trans hi (by decide))]
      · change s.getReg .x21 + BitVec.ofNat 64 16 = _
        rw [head.ptrReg, ofNat64_add]
    · have nz : sib ≠ (0, 0) := fun h => zh (congrArg Prod.snd h)
      exact ⟨7, v, by decide, path.trans (lp.trans rp), fun _ => rfl,
        (if_neg nz).symm ▸ rpc.trans (if_neg zh)⟩
  · have nz : sib ≠ (0, 0) := fun h => zl (congrArg Prod.fst h)
    exact ⟨6, u, by decide, path.trans lp, fun _ => rfl,
      (if_neg nz).symm ▸ lpc.trans (if_neg zl)⟩

structure XmssResult where
  node : Option Node
  calls : Nat

/-- The XMSS climb consumes a tape answer precisely at levels with a present sibling. -/
def xmssOn (answer : Tape) (i : Nat) (layer : Fin 4) (leaf : Nat) (tree : Word)
    (auth : Nat → Node) (leafNode : Node) : Nat → XmssResult
  | 0 => ⟨some leafNode, 0⟩
  | n + 1 =>
    let r := xmssOn answer i layer leaf tree auth leafNode n
    match r.node with
    | none => r
    | some cur =>
      let idx := leaf / 2 ^ n
      if (idx ^^^ 1) < xmssLevelCount (htN layer) n then
        ⟨some (loNode (answer (i + r.calls) (xmssQuery layer (n + 1) idx tree cur (auth n)))), r.calls + 1⟩
      else if auth n = (0, 0) then r else ⟨none, r.calls⟩

theorem xmssOn_const (h : Hash) (i : Nat) (layer : Fin 4) (leaf : Nat) (tree : Word)
    (auth : Fin (htH layer) → Node) (leafNode : Node) (n : Nat) (hn : n ≤ htH layer) :
    (xmssOn (fun _ => h) i layer leaf tree (fun j => if hj : j < htH layer then auth ⟨j, hj⟩ else (0, 0))
        leafNode n).node = xmssClimbOptF h layer tree leaf leafNode auth n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < htH layer := by omega
    let a : Nat → Node := fun j => if hj : j < htH layer then auth ⟨j, hj⟩ else (0, 0)
    have ha : a n = auth ⟨n, hlt⟩ := dif_pos hlt
    let r := xmssOn (fun _ => h) i layer leaf tree a leafNode n
    have prev : r.node = xmssClimbOptF h layer tree leaf leafNode auth n := ih (by omega)
    rw [xmssClimbOptF, ← prev]
    change (match r.node with | none => r | some cur => _).node = _
    cases hnode : r.node with
    | none => exact hnode
    | some cur =>
      have bind (f : Node → Option Node) : (some cur >>= f) = f cur := rfl
      rw [bind, dif_pos hlt]
      change (if (leaf / 2 ^ n ^^^ 1) < xmssLevelCount (htN layer) n then
        { node := some (loNode (h (xmssQuery layer (n + 1) (leaf / 2 ^ n) tree cur (a n)))), calls := r.calls + 1 }
        else if a n = (0, 0) then r else { node := none, calls := r.calls }).node =
        (if (leaf / 2 ^ n ^^^ 1) < xmssLevelCount (htN layer) n then
          some (loNode (h (xmssQuery layer (n + 1) (leaf / 2 ^ n) tree cur (auth ⟨n, hlt⟩))))
          else if auth ⟨n, hlt⟩ = (0, 0) then some cur else none)
      rw [ha]
      split
      · rfl
      · split
        · exact hnode
        · rfl

theorem xmss_steps (answer : Tape) (i : Nat) (layer : Fin 4) (index ptr : Nat)
    (tree : Word) (node : Node) (s : MachineState) (head : XmssHead s layer 1 index ptr tree node)
    (hi : index < 1024) (align : ptr % 8 = 0) (bound : ptr + 16 * htH layer ≤ 0x2000)
    (n : Nat) (hn : n ≤ htH layer) :
    let res := xmssOn answer i layer index tree (fun j => nodeAt s (BitVec.ofNat 64 (ptr + 16 * j))) node n
    ∃ k c t, k ≤ 41 * n ∧ c ≤ 170 * n ∧ Trace image answer i s k c res.calls res.calls t ∧
      (match res.node with
        | none => t.pc = 0x1afc
        | some root => XmssHead t layer (n + 1) (index / 2 ^ n) (ptr + 16 * n) tree root) ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a := by
  induction n with
  | zero =>
    exact ⟨0, 0, s, by decide, by decide, .empty _ _, by simpa only [pow_zero, Nat.div_one,
      Nat.mul_zero, Nat.add_zero, xmssOn] using head, fun _ _ => rfl⟩
  | succ n ih =>
    let auth := fun j => nodeAt s (BitVec.ofNat 64 (ptr + 16 * j))
    let prev := xmssOn answer i layer index tree auth node n
    obtain ⟨k, c, mid, hk, hc, part, last, keep⟩ := ih (by omega)
    change Trace image answer i s k c prev.calls prev.calls mid at part
    change (match prev.node with | none => _ | some _ => _) at last
    cases hv : prev.node with
    | none =>
      rw [hv] at last
      change ∃ k c t, _ ∧ _ ∧ Trace image answer i s k c
        (xmssOn answer i layer index tree auth node (n + 1)).calls
        (xmssOn answer i layer index tree auth node (n + 1)).calls t ∧ _
      rw [xmssOn, show xmssOn answer i layer index tree auth node n = prev from rfl, hv, hv]
      exact ⟨k, c, mid, by omega, by omega, part, last, keep⟩
    | some root =>
      rw [hv] at last
      let idx := index / 2 ^ n
      let p := ptr + 16 * n
      let a := BitVec.ofNat 64 p
      have hptr : p + 16 ≤ 0x2000 := by dsimp [p]; omega
      have hidx : idx < 1024 := (Nat.div_le_self _ _).trans_lt hi
      have low : a.toNat < 0x2000 := by
        change (BitVec.ofNat 64 p).toNat < _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : p < 0x2000) (by decide))]
        omega
      have high : (a + 8).toNat < 0x2000 := by
        change (BitVec.ofNat 64 p + BitVec.ofNat 64 8).toNat < _
        rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : p + 8 < 0x2000) (by decide))]
        omega
      have same : nodeAt mid a = auth n := Prod.ext (keep _ (Or.inl low)) (keep _ (Or.inl high))
      have nextIdx : idx / 2 = index / 2 ^ (n + 1) := by dsimp [idx]; rw [Nat.div_div_eq_div_mul, pow_succ]
      have nextPtr : p + 16 = ptr + 16 * (n + 1) := by dsimp [p]; omega
      have resEq : xmssOn answer i layer index tree auth node (n + 1) =
          if (idx ^^^ 1) < xmssLevelCount (htN layer) n then
            ⟨some (loNode (answer (i + prev.calls) (xmssQuery layer (n + 1) idx tree root (auth n)))), prev.calls + 1⟩
          else if auth n = (0, 0) then prev else ⟨none, prev.calls⟩ := by
        rw [xmssOn, show xmssOn answer i layer index tree auth node n = prev from rfl, hv]
      dsimp only
      change ∃ k c t, _ ∧ _ ∧ Trace image answer i s k c
        (xmssOn answer i layer index tree auth node (n + 1)).calls
        (xmssOn answer i layer index tree auth node (n + 1)).calls t ∧ _
      rw [resEq]
      by_cases paired : (idx ^^^ 1) < xmssLevelCount (htN layer) n
      · simp only [if_pos paired]
        obtain ⟨t, trace, head', mem⟩ := xmss_step answer (i + prev.calls) last hn (by omega)
          (by simpa only [Nat.add_sub_cancel] using paired) hidx (by omega) hptr
        rw [nextIdx, nextPtr, same] at head'
        have lim : (if index / 2 ^ n % 2 = 0 then 41 else 40) ≤ 41 := by split <;> decide
        refine ⟨_, _, t, ?_, ?_, part.trans trace, head', fun addr ha => (mem addr ha).trans (keep addr ha)⟩
        · omega
        · omega
      · rw [if_neg paired]
        obtain ⟨k', t, small, path, mem, ready⟩ := xmss_promote last hn (by omega) hidx
          (by simpa only [Nat.add_sub_cancel] using paired) (by omega) hptr
        rw [same] at ready
        by_cases zero : auth n = (0, 0)
        · rw [if_pos zero] at ready ⊢
          rw [nextIdx, nextPtr] at ready
          refine ⟨_, _, t, by omega, by omega, (part.trans (.ofSteps path)).costs rfl rfl (Nat.add_zero _) (Nat.add_zero _),
            ?_, fun addr ha => (mem addr).trans (keep addr ha)⟩
          rwa [hv]
        · rw [if_neg zero] at ready ⊢
          exact ⟨_, _, t, by omega, by omega, (part.trans (.ofSteps path)).costs rfl rfl (Nat.add_zero _) (Nat.add_zero _),
            ready, fun addr ha => (mem addr).trans (keep addr ha)⟩

theorem xmss_finish {s : MachineState} {layer : Fin 4} {idx ptr : Nat} {tree : Word} {node : Node}
    (head : XmssHead s layer (htH layer + 1) idx ptr tree node) :
    let b := xmssBranch.res.toState s
    let t := xmssExit.res.toState b
    Steps image s 2 2 t ∧ t.pc = 0x1ac8 ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      t.getReg .x8 = BitVec.ofNat 64 layer.val ∧ t.getReg .x9 = tree ∧
      (t.getReg .x23, t.getReg .x24) = node ∧ ∀ a : Word, t.getMem a = s.getMem a := by
  intro b t
  have branch : Steps image s 1 1 b := xmssBranch_path s head.pc
  have next : b.pc = 0x1a28 :=
    (xmssBranch_pc head (Nat.le_refl _)).trans (if_neg (by omega))
  have finish : Steps image b 1 1 t := path_steps xmssExit trivial (init_entry b next)
  exact ⟨branch.trans finish, rfl, head.source, head.dest, head.layerReg, head.treeReg,
    Prod.ext head.low head.high, fun _ => rfl⟩


set_option maxHeartbeats 0 in
shrincs_block compress20 := pathRun {} image 0 602 0x1998 (pin hashBases .x20 20)
set_option maxHeartbeats 0 in
shrincs_block compress21 := pathRun {} image 0 602 0x1998 (pin hashBases .x20 21)
set_option maxHeartbeats 0 in
shrincs_block compress22 := pathRun {} image 0 602 0x1998 (pin hashBases .x20 22)
shrincs_block beginXmss := pathRun {} image 0x1a24 12 0x1b1c (pin (pin SymState.init .x3 0x2200) .x1 0x1a0c)
shrincs_block commitLayer := pathRun {} image 0x1730 7 0x1ac8 (pin SymState.init .x3 0x2200)

private def compressResult : Fin 4 → Result
  | ⟨0, _⟩ => compress21.res
  | ⟨1, _⟩ => compress22.res
  | ⟨2, _⟩ => compress20.res
  | ⟨3, _⟩ => compress22.res

def authBase (l : Fin 4) : Nat := 0x80 + htSigOff l + 16 * htL l

private theorem wotsCompress_header (layer leaf : Nat) (hl : layer < 4) (hf : leaf < 1024) :
    (28 : Word) ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 12) =
      w0WotsCompress layer leaf := by
  change (BitVec.ofNat 64 28 ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (by omega : layer < 16), Nat.mod_eq_of_lt (by omega : leaf < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

set_option maxHeartbeats 1500000 in
private theorem compressWords (s : MachineState) (l : Fin 4) (i : Fin 48) :
    ((compressResult l).toState s).getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) =
      if i.val = 0 then (28 : Word) ||| (s.getReg .x8 <<< 8) ||| (s.getReg .x26 <<< 12)
      else if i.val = 1 then s.getReg .x9
      else if i.val < 2 + 2 * htL l then
        if (i.val - 2) % 2 = 0 then (nodeAt s (endAddr ((i.val - 2) / 2))).1
        else (nodeAt s (endAddr ((i.val - 2) / 2))).2
      else if i.val = 46 then s.getMem 0x24c8 else 0 := by
  fin_cases l <;> fin_cases i <;> rfl

private theorem compress_packet {s : MachineState} {l : Fin 4} {treeIdx : Nat}
    (st : ChainRegs s l treeIdx) (ends : Fin (htL l) → Node129)
    (data : ∀ j, nodeAt s (endAddr j.val) = node129To128 (ends j))
    (mask : s.getMem 0x24c8 = wotsTopMask ends) :
    hashInput ((compressResult l).toState s) =
      reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends := by
  let t := (compressResult l).toState s
  have srcArg : t.getReg .x10 = 0x2000 := by fin_cases l <;> rfl
  have lenArg : t.getReg .x11 = 384 := by fin_cases l <;> rfl
  apply hashInput_block6 t (w0WotsCompress l.val (htLeafIdx treeIdx l)) (htTreeAddr treeIdx l)
    (htL l) (htL_le_22 l) ends srcArg lenArg
  intro i
  rw [compressWords]
  split
  · rw [st.layerReg, st.leafReg, wotsCompress_header _ _ l.isLt (leafIndex_lt _ _)]
  · split
    · exact st.treeReg
    · split
      · rename_i h₀ h₁ hc
        let c : Fin (htL l) := ⟨(i.val - 2) / 2, by omega⟩
        rw [show nodeAt s (endAddr ((i.val - 2) / 2)) = node129To128 (ends c) from data c]
        rfl
      · rw [mask]


theorem compress_run (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4} {treeIdx : Nat}
    (st : ChainsHead s l treeIdx (htL l)) (ends : Fin (htL l) → Node129)
    (data : ∀ j, nodeAt s (endAddr j.val) = node129To128 (ends j))
    (mask : s.getMem 0x24c8 = wotsTopMask ends) :
    let q := reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
      ends
    ∃ k c t, k ≤ 600 ∧ c ≤ 1379 ∧ Trace image answer i s k c 6 1 t ∧
      XmssHead t l 1 (htLeafIdx treeIdx l) (authBase l) (htTreeAddr treeIdx l) (loNode (answer i q)) ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a := by
  intro q
  let b := chainBranch.res.toState s
  let call := (compressResult l).toState b
  let after := writeHash call (answer i q)
  let t := beginXmss.res.toState after
  have branch : Steps image s 1 1 b := block_steps chainBranch
    (codeAt_drop image 0x18c8 562 rfl (by decide)) trivial (init_entry s st.pc)
  have go : b.pc = 0x1998 := (chains_branch_pc st (Nat.le_refl _)).trans (if_neg (Nat.lt_irrefl _))
  have entry := pin_entry (hashBases_entry b _ go st.regs.src st.regs.dst)
    (show b.getReg .x20 = _ from st.regs.chainCount)
  have write : Steps image b (compressResult l).steps (compressResult l).cycles call := by
    fin_cases l
    · exact path_steps compress21 trivial entry
    · exact path_steps compress22 trivial entry
    · exact path_steps compress20 trivial entry
    · exact path_steps compress22 trivial entry
  have ec : fetch image call = some (.base .ECALL) := by
    fin_cases l
    · exact path_ecall compress21 trivial rfl
    · exact path_ecall compress22 trivial rfl
    · exact path_ecall compress20 trivial rfl
    · exact path_ecall compress22 trivial rfl
  have service : call.getReg .x5 = 0 := by fin_cases l <;> rfl
  have srcArg : call.getReg .x10 = 0x2000 := by fin_cases l <;> rfl
  have lenArg : call.getReg .x11 = 384 := by fin_cases l <;> rfl
  have dstArg : call.getReg .x12 = 0x2200 := by fin_cases l <;> rfl
  have bregs : ChainRegs b l treeIdx := ⟨st.regs.src, st.regs.dst, st.regs.layerReg, st.regs.treeReg,
    st.regs.heightReg, st.regs.radix, st.regs.chainCount, st.regs.leafReg, st.regs.countMem, st.regs.signature⟩
  have packet : hashInput call = q := compress_packet bregs ends data mask
  have trace : Trace image answer i call 1 780 6 1 after :=
    Trace.oneHash ec service (hashArguments_literal call 384 0x2200 srcArg lenArg dstArg (by decide))
      packet (by change 5 < 6; decide)
  have tail : Steps image after 9 9 t := path_steps beginXmss trivial
    (pin_entry (pin_entry (init_entry after (by fin_cases l <;> rfl)) (by fin_cases l <;> rfl)) (by fin_cases l <;> rfl))
  have whole := Trace.ordinary (branch.trans write) (trace.trans (.ofSteps tail))
  have words (a : Word) := writeHash_words call (answer i q) 0x2200 dstArg a
  refine ⟨_, _, t, ?_, ?_, whole, ?_, ?_⟩
  · fin_cases l <;> decide
  · fin_cases l <;> decide
  · refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl
    · fin_cases l <;> exact st.regs.layerReg
    · change after.getMem 0x24e0 = _
      rw [writeHash_frame_above call _ 0x24e0 0x2200 dstArg (by decide)]
      fin_cases l <;> exact st.regs.countMem
    · fin_cases l <;> exact st.regs.heightReg
    · fin_cases l <;> exact st.regs.leafReg
    · have eq : t.getReg .x21 = s.getReg .x27 + (BitVec.ofNat 64 (htL l) <<< 4) := by fin_cases l <;> rfl
      rw [eq, st.regs.signature, BitVec.add_comm, chainAddress _ _ _]
      rfl
    · fin_cases l <;> exact st.regs.treeReg
    · change after.getMem 0x2200 = _
      rw [words]
      rfl
    · change after.getMem 0x2208 = _
      rw [words]
      rfl
  · intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_outside call _ a 0x2200 dstArg (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat
      omega)]
    apply result_frame_outside_constants (compressResult l) b 0x2000 0x2180 a (by omega)
    fin_cases l <;> decide


private theorem nat_xor_one (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hpar : n % 2 = 0
  · rw [if_pos hpar]
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      have hd : (2 * q + 1) / 2 = (2 * q) / 2 := by omega
      rw [hd]
  · rw [if_neg hpar]
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      have hd : (2 * q + 1 - 1) / 2 = (2 * q + 1) / 2 := by omega
      rw [hd]


private theorem xmssPair_iff (l : Fin 4) (leaf k : Nat) (hl : leaf < htN l) (hk : k < htH l) :
    (leaf / 2 ^ k ^^^ 1) < xmssLevelCount (htN l) k ↔ ¬ (l.val = 3 ∧ 256 ≤ leaf ∧ k = 7) := by
  have hkb := htH_small l
  have small : k < 10 := by omega
  rw [nat_xor_one]
  fin_cases l <;> interval_cases k <;>
    norm_num [htN, htH, xmssLevelCount] at * <;> split_ifs <;> omega

private theorem xmssOn_counts (answer : Tape) (i : Nat) (l : Fin 4) (leaf : Nat) (tree : Word)
    (auth : Nat → Node) (root : Node) (n : Nat) (hn : n ≤ htH l) (hl : leaf < htN l) :
    let r := xmssOn answer i l leaf tree auth root n
    r.calls ≤ n ∧ (r.node.isSome = true →
      r.calls = n - if l.val = 3 ∧ 256 ≤ leaf ∧ 7 < n then 1 else 0) := by
  induction n with
  | zero => simp [xmssOn]
  | succ n ih =>
    let prev := xmssOn answer i l leaf tree auth root n
    obtain ⟨le, exactCount⟩ := ih (by omega)
    change prev.calls ≤ n at le
    change prev.node.isSome = true →
      prev.calls = n - if l.val = 3 ∧ 256 ≤ leaf ∧ 7 < n then 1 else 0 at exactCount
    change (xmssOn answer i l leaf tree auth root (n + 1)).calls ≤ n + 1 ∧ _
    rw [xmssOn, show xmssOn answer i l leaf tree auth root n = prev from rfl]
    cases h : prev.node with
    | none =>
      dsimp only
      refine ⟨by omega, ?_⟩
      intro hf
      rw [h] at hf
      contradiction
    | some nd =>
      dsimp only
      have cc := exactCount (by rw [h]; rfl)
      have pair := xmssPair_iff l leaf n hl (by omega)
      by_cases paired : (leaf / 2 ^ n ^^^ 1) < xmssLevelCount (htN l) n
      · simp only [if_pos paired]
        refine ⟨by omega, fun _ => ?_⟩
        have hit := pair.mp paired
        by_cases miss : l.val = 3 ∧ 256 ≤ leaf
        · have hs : n ≠ 7 := fun h => hit ⟨miss.1, miss.2, h⟩
          by_cases hlt : 7 < n
          · rw [cc, if_pos ⟨miss.1, miss.2, hlt⟩, if_pos ⟨miss.1, miss.2, by omega⟩]
            omega
          · rw [cc, if_neg (by omega : ¬ (l.val = 3 ∧ 256 ≤ leaf ∧ 7 < n)),
              if_neg (by omega : ¬ (l.val = 3 ∧ 256 ≤ leaf ∧ 7 < n + 1))]
            omega
        · rw [cc, if_neg (fun h => miss ⟨h.1, h.2.1⟩), if_neg (fun h => miss ⟨h.1, h.2.1⟩)]
          omega
      · rw [if_neg paired]
        by_cases zero : auth n = (0, 0)
        · rw [if_pos zero]
          refine ⟨by omega, fun _ => ?_⟩
          have hit : l.val = 3 ∧ 256 ≤ leaf ∧ n = 7 := by by_contra nh; exact paired (pair.mpr nh)
          rw [cc, if_neg (by omega : ¬ (l.val = 3 ∧ 256 ≤ leaf ∧ 7 < n)),
            if_pos ⟨hit.1, hit.2.1, by omega⟩]
          omega
        · rw [if_neg zero]
          refine ⟨by dsimp only; omega, ?_⟩
          intro hf; contradiction

private theorem xmssOn_congr (answer : Tape) (i : Nat) (l : Fin 4) (leaf : Nat) (tree : Word)
    (a b : Nat → Node) (root : Node) (n : Nat) (eq : ∀ j < n, a j = b j) :
    xmssOn answer i l leaf tree a root n = xmssOn answer i l leaf tree b root n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xmssOn, xmssOn, ih (fun j hj => eq j (by omega)), eq n (by omega)]

def authOn (l : Fin 4) (sig : HtLayerSig l) (j : Nat) : Node :=
  if h : j < htH l then sig.auth ⟨j, h⟩ else (0, 0)

structure LayerResult where
  node : Option Node
  calls : Nat
  comps : Nat

private def layerAfterDigits (answer : Tape) (i : Nat) (treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l)
    (d : Node) : LayerResult :=
  let calls := chainCalls l d.1 d.2 (htL l)
  let ends := chainEndOn answer (i + 1) l treeIdx d.1 d.2 sig
  let q := reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends
  let root := loNode (answer (i + 1 + calls) q)
  let climb := xmssOn answer (i + 1 + calls + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
    (authOn l sig) root (htH l)
  ⟨climb.node, calls + 2 + climb.calls, calls + 7 + climb.calls⟩

def layerOn (answer : Tape) (i : Nat) (treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node) : LayerResult :=
  let q := reqWotsDigest l.val (htLeafIdx treeIdx l) sig.ctr.toNat (htTreeAddr treeIdx l) cur
  let d := loNode (answer i q)
  if wotsAccept l d.1 d.2 then layerAfterDigits answer i treeIdx l sig d else ⟨none, 1, 1⟩

def acceptedCalls (l : Fin 4) : Nat := htL l * (htW l - 1) - htTargetSum l + htH l + 2

def successfulCalls (l : Fin 4) (treeIdx : Nat) : Nat :=
  acceptedCalls l - if l.val = 3 ∧ 256 ≤ htLeafIdx treeIdx l then 1 else 0

theorem layerOn_const (h : Hash) (i treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node) :
    (layerOn (fun _ => h) i treeIdx l sig cur).node = v3VerifyHtLayerF h treeIdx l sig cur := by
  let q := reqWotsDigest l.val (htLeafIdx treeIdx l) sig.ctr.toNat (htTreeAddr treeIdx l) cur
  let d := loNode (h q)
  have agree : chainEndOn (fun _ => h) (i + 1) l treeIdx d.1 d.2 sig =
      (fun c : Fin (htL l) => wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l) (sig.wots c)
        (extractDigit l d.1 d.2 c) (htW l - 1 - extractDigit l d.1 d.2 c)) :=
    funext (fun c => chainEndOn_const h _ l treeIdx d.1 d.2 sig c)
  unfold layerOn v3VerifyHtLayerF
  change (if wotsAccept l d.1 d.2 then layerAfterDigits (fun _ => h) i treeIdx l sig d else _).node =
    (if !wotsAccept l d.1 d.2 then none else _)
  cases h' : wotsAccept l d.1 d.2
  · rfl
  · rw [if_pos rfl]
    unfold layerAfterDigits authOn
    dsimp only
    rw [xmssOn_const h _ l _ _ sig.auth _ _ (Nat.le_refl _), agree]
    rfl

theorem layerOn_bounds (answer : Tape) (i : Nat) (treeIdx : Fin BgsCode.HT_TOTAL_TREES)
    (l : Fin 4) (sig : HtLayerSig l) (cur : Node) :
    let r := layerOn answer i treeIdx.val l sig cur
    1 ≤ r.calls ∧ r.comps ≤ acceptedCalls l + 5 ∧
      (r.node.isSome = true → r.calls = successfulCalls l treeIdx.val) := by
  let d := loNode (answer i (reqWotsDigest l.val (htLeafIdx treeIdx.val l) sig.ctr.toNat (htTreeAddr treeIdx.val l) cur))
  let calls := chainCalls l d.1 d.2 (htL l)
  change let r := if wotsAccept l d.1 d.2 then layerAfterDigits answer i treeIdx.val l sig d else ⟨none, 1, 1⟩
    1 ≤ r.calls ∧ r.comps ≤ acceptedCalls l + 5 ∧ (r.node.isSome = true → r.calls = successfulCalls l treeIdx.val)
  by_cases accept : wotsAccept l d.1 d.2 = true
  · rw [if_pos accept]
    have count : calls = htL l * (htW l - 1) - htTargetSum l := chainCalls_full _ _ _ accept
    let ends := chainEndOn answer (i + 1) l treeIdx.val d.1 d.2 sig
    let root := loNode (answer (i + 1 + calls) (reqWotsCompress (htL l) (htL_le_22 l) l.val
      (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) ends))
    let r := xmssOn answer (i + 1 + calls + 1) l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l)
      (authOn l sig) root (htH l)
    obtain ⟨climbLe, matched⟩ := xmssOn_counts answer (i + 1 + calls + 1) l (htLeafIdx treeIdx.val l)
      (htTreeAddr treeIdx.val l) (authOn l sig) root (htH l) (Nat.le_refl _) (htLeafIdx_lt_htN treeIdx l)
    change 1 ≤ calls + 2 + r.calls ∧ calls + 7 + r.calls ≤ acceptedCalls l + 5 ∧
      (r.node.isSome = true → calls + 2 + r.calls = successfulCalls l treeIdx.val)
    change r.calls ≤ htH l at climbLe
    refine ⟨by omega, by unfold acceptedCalls; omega, ?_⟩
    intro ok
    have eq := matched ok
    change r.calls = htH l - (if l.val = 3 ∧ 256 ≤ htLeafIdx treeIdx.val l ∧ 7 < htH l then 1 else 0) at eq
    have nz : 0 < htH l := by fin_cases l <;> decide
    have at3 : l.val = 3 → 7 < htH l := by fin_cases l <;> decide
    unfold successfulCalls acceptedCalls
    by_cases h : l.val = 3 ∧ 256 ≤ htLeafIdx treeIdx.val l
    · rw [if_pos h, if_pos ⟨h.1, h.2, at3 h.1⟩] at *
      omega
    · rw [if_neg h] 
      rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)] at eq
      omega
  · rw [if_neg accept]
    have n : 1 ≤ acceptedCalls l + 5 := by omega
    exact ⟨by decide, n, fun h => by contradiction⟩

structure NextLayer (s : MachineState) (l : Fin 4) (treeIdx : Nat) (root : Node) : Prop where
  pc : s.pc = 0x1730
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 (l.val + 1)
  treeReg : s.getReg .x9 = htTreeAddr treeIdx l
  rootMem : nodeAt s 0x2240 = root

def HtFrame (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x23e0 ≤ a.toNat ∧ a.toNat < 0x2430) → t.getMem a = s.getMem a

theorem HtFrame.trans {s t u : MachineState} (first : HtFrame s t) (last : HtFrame t u) :
    HtFrame s u := fun a ha => (last a ha).trans (first a ha)

private theorem ChainRegs.afterDigits {s t : MachineState} {l : Fin 4} {treeIdx : Nat}
    (regs : ChainRegs s l treeIdx) (frame : CheckFrame s t) : ChainRegs t l treeIdx :=
  ⟨(frame.1 _ (by decide)).trans regs.src, (frame.1 _ (by decide)).trans regs.dst,
    (frame.1 _ (by decide)).trans regs.layerReg, (frame.1 _ (by decide)).trans regs.treeReg,
    (frame.1 _ (by decide)).trans regs.heightReg, (frame.1 _ (by decide)).trans regs.radix,
    (frame.1 _ (by decide)).trans regs.chainCount, (frame.1 _ (by decide)).trans regs.leafReg,
    (frame.2 _ (by decide)).trans regs.countMem, (frame.1 _ (by decide)).trans regs.signature⟩

private theorem authArea (l : Fin 4) : authBase l % 8 = 0 ∧ authBase l + 16 * htH l ≤ 0x2000 := by
  fin_cases l <;> decide

private theorem chainMax (l : Fin 4) : htL l * (htW l - 1) - htTargetSum l ≤ 554 := by
  fin_cases l <;> decide

private theorem htInput_ne (a : Word) (ha : a.toNat < 0x2000 ∨ (0x23e0 ≤ a.toNat ∧ a.toNat < 0x2430))
    (b : Word) (hb : 0x2430 ≤ b.toNat) : a ≠ b := by intro h; rw [h] at ha; omega

private theorem htReadNode {s t : MachineState} (frame : HtFrame s t) (n : Nat) (h : n + 8 < 0x2000) :
    nodeAt t (BitVec.ofNat 64 n) = nodeAt s (BitVec.ofNat 64 n) := by
  apply Prod.ext
  · apply frame
    left
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : n < 0x2000) (by decide))]
    omega
  · apply frame
    left
    change (BitVec.ofNat 64 n + BitVec.ofNat 64 8).toNat < _
    rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans h (by decide))]
    exact h

theorem layer_run (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4} {treeIdx : Nat} {cur : Node}
    (sig : HtLayerSig l) (head : LayerHead s l treeIdx sig.ctr.toNat cur) (ht : treeIdx < 2 ^ 37)
    (sigWots : ∀ j : Fin (htL l), nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) = node129To128 (sig.wots j))
    (sigTop : ∀ j : Fin (htL l), (s.getMem (topAddr l) >>> j.val) &&& 1 = topBit64 (sig.wots j).2.2)
    (sigAuth : ∀ j : Fin (htH l), nodeAt s (BitVec.ofNat 64 (authBase l + 16 * j.val)) = sig.auth j) :
    let out := layerOn answer i treeIdx l sig cur
    ∃ k c t, k ≤ 23000 ∧ c ≤ 105000 ∧ Trace image answer i s k c out.comps out.calls t ∧
      (match out.node with | none => t.pc = 0x1afc | some root => NextLayer t l treeIdx root) ∧ HtFrame s t := by
  intro out
  let q := reqWotsDigest l.val (htLeafIdx treeIdx l) sig.ctr.toNat (htTreeAddr treeIdx l) cur
  let d := loNode (answer i q)
  have ctrBound : sig.ctr.toNat < 2 ^ 24 := by
    have size : htCtrBits l ≤ 24 := by fin_cases l <;> decide
    exact sig.ctr.isLt.trans_le (Nat.pow_le_pow_right (by decide) size)
  obtain ⟨k0, c0, b, k0b, c0b, pre, checkHead, regs, mem0⟩ := digest_run answer i head ht ctrBound
  obtain ⟨kd, cd, checked, kdb, cdb, checkPath, checkPc, checkFrame, computed⟩ := digits_check checkHead
  have checkKeep : HtFrame s checked := fun a ha =>
    (checkFrame.2 a (by omega)).trans (mem0 a (by omega) (htInput_ne a ha _ (by decide)))
  have before := pre.trans (Trace.ofSteps checkPath)
  by_cases accept : wotsAccept l d.1 d.2 = true
  · let start := initChains.res.toState checked
    have head' : ChainRegs checked l treeIdx := regs.afterDigits checkFrame
    obtain ⟨init, first, zero, initFrame⟩ := init_chains checked l treeIdx (checkPc.trans (if_pos accept)) head'
    have seqMem : HtFrame s start := checkKeep.trans (fun a h =>
      initFrame a (by omega) (htInput_ne a h _ (by decide)) (htInput_ne a h _ (by decide)))
    have digits (j : Fin (htL l)) : start.getMem (Half.addr j.val) =
        BitVec.ofNat 64 (extractDigit l d.1 d.2 j) := by
      have ad := Half.addr_toNat j.val (by have := j.isLt; have := htL_le_22 l; omega)
      have hn (a : Word) (ha : 0x23d0 ≤ a.toNat) : Half.addr j.val ≠ a := by
        intro h
        rw [h] at ad
        have := j.isLt
        have := htL_le_22 l
        omega
      rw [initFrame _ (by rw [ad]; have := j.isLt; have := htL_le_22 l; omega) (hn _ (by decide)) (hn _ (by decide))]
      exact computed accept j
    have wots (j : Fin (htL l)) : nodeAt start (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) = node129To128 (sig.wots j) :=
      (htReadNode seqMem _ (by have := j.isLt; have := sigPtrValid l; omega)).trans (sigWots j)
    have tops (j : Fin (htL l)) : (start.getMem (topAddr l) >>> j.val) &&& 1 = topBit64 (sig.wots j).2.2 := by
      rw [seqMem _ (by fin_cases l <;> decide)]
      exact sigTop j
    let calls := chainCalls l d.1 d.2 (htL l)
    obtain ⟨ends, chains, endsHead, endsFrame, endMask, endNodes⟩ :=
      chains_run answer (i + 1) first d.1 d.2 sig digits wots tops zero (htL l) (Nat.le_refl _)
    have afterEnds : HtFrame s ends := seqMem.trans (fun a h =>
      endsFrame a (by omega) (htInput_ne a h _ (by decide)) (htInput_ne a h _ (by decide)))
    let ic := i + 1 + calls
    let values := chainEndOn answer (i + 1) l treeIdx d.1 d.2 sig
    have data (j : Fin (htL l)) : nodeAt ends (endAddr j.val) = node129To128 (values j) :=
      (endNodes j).trans (if_pos j.isLt)
    obtain ⟨kz, cz, leafState, zkb, zcb, comp, leafHead, compMem⟩ := compress_run answer ic endsHead values data endMask
    let root := loNode (answer ic (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) values))
    have aux : HtFrame s leafState := afterEnds.trans (fun a h => compMem a (by omega))
    obtain ⟨kx, cx, rootState, kxb, cxb, pathX, xmssHead, xmssMem⟩ :=
      xmss_steps answer (ic + 1) l (htLeafIdx treeIdx l) (authBase l) (htTreeAddr treeIdx l)
        root leafState leafHead (leafIndex_lt _ _) (authArea l).1 (authArea l).2 (htH l) (Nat.le_refl _)
    let climber := xmssOn answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) (authOn l sig) root (htH l)
    have authAgree (j : Nat) (hj : j < htH l) :
        nodeAt leafState (BitVec.ofNat 64 (authBase l + 16 * j)) = authOn l sig j := by
      rw [authOn, dif_pos hj]
      exact (htReadNode aux _ (by have := (authArea l).2; omega)).trans (sigAuth ⟨j, hj⟩)
    have climbEq : xmssOn answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
        (fun j => nodeAt leafState (BitVec.ofNat 64 (authBase l + 16 * j))) root (htH l) = climber :=
      xmssOn_congr answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) _ _ _ _ authAgree
    rw [climbEq] at pathX xmssHead
    have result : out = ⟨climber.node, calls + 2 + climber.calls, calls + 7 + climber.calls⟩ := by
      unfold out layerOn
      change (if wotsAccept l d.1 d.2 then _ else _) = _
      rw [if_pos accept]
      rfl
    have stepsMax : calls ≤ 554 := (chainCalls_full _ _ _ accept).trans_le (chainMax l)
    have hc := htH_small l
    have cL := htL_le_22 l
    have path := before.trans (Trace.ordinary init (chains.trans (comp.trans pathX)))
    have mem : HtFrame s rootState := aux.trans (fun a ha => xmssMem a (by omega))
    rw [result]
    cases eq : climber.node with
    | none =>
      refine ⟨_, _, rootState, ?_, ?_, path.costs rfl rfl ?_ ?_, ?_, mem⟩
      · omega
      · omega
      · dsimp only; omega
      · dsimp only; omega
      · simpa only [eq] using xmssHead
    | some nd =>
      rw [eq] at xmssHead
      obtain ⟨finish, fpc, src, dst, layerReg, treeReg, nd', same⟩ := xmss_finish xmssHead
      let m := xmssExit.res.toState (xmssBranch.res.toState rootState)
      let t := commitLayer.res.toState m
      have save : Steps image m 4 4 t := path_steps commitLayer trivial (pin_entry (init_entry m fpc) (show m.getReg .x3 = 0x2200 from dst))
      have doneFrame : HtFrame s t := mem.trans (fun a ha =>
        (result_frame_outside_constants commitLayer.res m 0x2240 0x2250 a (by omega) (by decide)).trans (same a))
      refine ⟨_, _, t, ?_, ?_, (path.trans (.ofSteps (finish.trans save))).costs rfl rfl ?_ ?_,
        ⟨rfl, src, rfl, ?_, treeReg, nd'⟩, doneFrame⟩
      · omega
      · omega
      · dsimp only; omega
      · dsimp only; omega
      · change m.getReg .x8 + BitVec.ofNat 64 1 = _
        rw [layerReg, ofNat64_add]
  · have outNone : out = ⟨none, 1, 1⟩ := by
      unfold out layerOn
      change (if wotsAccept l d.1 d.2 then _ else _) = _
      rw [if_neg accept]
    rw [outNone]
    exact ⟨_, _, checked, by omega, by omega, before, checkPc.trans (if_neg accept), checkKeep⟩

end ShrincsGolfCandidate.V3.VerifyHt
