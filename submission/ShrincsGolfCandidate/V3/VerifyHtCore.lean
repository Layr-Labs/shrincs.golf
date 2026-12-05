import ShrincsGolfCandidate.V3.VerifyClimb
import ShrincsGolfCandidate.V3.VerifyDigits
import ShrincsGolfCandidate.V3.VerifyBgs

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec VerifyClimb VerifyDigits VerifyBgs

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block layer0 := pathRun {} image 0 170 0x19f0 (pin hashBases .x8 0)
shrincs_block layer1 := pathRun {} image 0 170 0x19f0 (pin hashBases .x8 1)
shrincs_block layer2 := pathRun {} image 0 170 0x19f0 (pin hashBases .x8 2)
shrincs_block layer3 := pathRun {} image 0 170 0x19f0 (pin hashBases .x8 3)
shrincs_block wotsGuardCheck := symRunAux {} (Images.verifyCode.drop 736) 0x1b80 4 (pin SymState.init .x3 0x2200)
shrincs_block loadDigest := pathRun {} image 0x1ba0 5 0x1b90 (pin SymState.init .x3 0x2200)

def layerResult : Fin 4 → Result
  | ⟨0, _⟩ => layer0.res
  | ⟨1, _⟩ => layer1.res
  | ⟨2, _⟩ => layer2.res
  | ⟨3, _⟩ => layer3.res

structure LayerHead (s : MachineState) (layer : Fin 4) (treeIdx ctr : Nat) (cur : Node) : Prop where
  pc : s.pc = 0x19f0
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
  maxOddMem : s.getMem 0x24e8 = BitVec.ofNat 64 (htMaxOdd layer)
  signature : s.getReg .x27 = BitVec.ofNat 64 (0x80 + htSigOff layer)

theorem leafIndex_lt (treeIdx : Nat) (layer : Fin 4) : htLeafIdx treeIdx layer < 1024 := by
  have ht : htH layer ≤ 10 := by fin_cases layer <;> decide
  unfold htLeafIdx
  exact (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le (Nat.pow_le_pow_right (by decide) ht)

theorem indexReg (s : MachineState) (layer : Fin 4) (treeIdx : Nat)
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

theorem digest_header (layer leaf ctr : Nat)
    (hl : layer < 4) (hf : leaf < 1024) (hc : ctr < 2 ^ 25) :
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

/-! ### WOTS Canonicality Check & Chain Loop (`0x1c48..0x1d58`) -/

shrincs_block wotsCanonCheck := symRunAux {} (Images.verifyCode.drop 786) 0x1c48 7 SymState.init
shrincs_block initChains := pathRun {} image 0x1c6c 3 0x1c64 SymState.init
shrincs_block chainBranch := symRunAux {} (Images.verifyCode.drop 795) 0x1c6c 1 SymState.init
shrincs_block readChainHead := symRunAux {} (Images.verifyCode.drop 796) 0x1c70 12 SymState.init
shrincs_block readChainPop := pathRun {} image 0x1ca8 3 0x1ca0 SymState.init
shrincs_block readChainFinish := pathRun {} image 0x1cb0 3 0x1ca8 SymState.init
shrincs_block writeEnd := pathRun {noAlias := true} image 0x1c6c 9 0x1d38 SymState.init

def topAddr (l : Fin 4) : Word := BitVec.ofNat 64 (0x2410 + 8 * l.val)

private theorem chainAddress (base chain : Nat) (k : Nat) :
    (BitVec.ofNat 64 chain <<< k) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 2 ^ k * chain) := by
  rw [wordShl, ofNat64_add]
  congr 1
  rw [Nat.add_comm, Nat.mul_comm]

private theorem topAddr_eq {s : MachineState} {l : Fin 4} {treeIdx : Nat} (st : ChainRegs s l treeIdx) :
    0x2410 + (s.getReg .x8 <<< 3) = topAddr l := by
  rw [BitVec.add_comm, st.layerReg]
  exact chainAddress _ _ _

private theorem w_minus_one (layer : Fin 4) :
    BitVec.ofNat 64 (htW layer) + (-1 : Word) = BitVec.ofNat 64 (htW layer - 1) := by
  fin_cases layer <;> decide

structure ChainsHead (s : MachineState) (layer : Fin 4) (treeIdx chain : Nat)
    (lo hi : Word) (sigHi : BitVec (htMaxOdd layer)) : Prop where
  pc : s.pc = 0x1c6c
  regs : ChainRegs s layer treeIdx
  chainReg : s.getReg .x21 = BitVec.ofNat 64 chain
  stepLimit : s.getReg .x22 = BitVec.ofNat 64 (htW layer - 1)
  hiShift : s.getReg .x13 = sigHi.zeroExtend 64 >>> widePrefix (wotsSlotWide layer lo hi) chain

private def ChainFrameMem (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x3800) ∨ 0x3960 ≤ a.toNat →
    a ≠ 0x24d8 → t.getMem a = s.getMem a

private theorem ChainFrameMem.trans {s t u : MachineState} (first : ChainFrameMem s t)
    (last : ChainFrameMem t u) : ChainFrameMem s u :=
  fun a h h₁ => (last a h h₁).trans (first a h h₁)

theorem canon_and_init (s : MachineState) (l : Fin 4) (treeIdx : Nat) (lo hi : Word)
    (sigHi : BitVec (htMaxOdd l))
    (pc : s.pc = 0x1c48) (st : ChainRegs s l treeIdx)
    (hodd : s.getReg .x12 = BitVec.ofNat 64 (oddCount l lo hi))
    (htopMem : s.getMem (topAddr l) = sigHi.zeroExtend 64)
    (hacc : wotsAccept l lo hi = true) :
    ∃ k t, k ≤ 9 ∧ Steps image s k k t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      if sigHi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi) then
        ChainsHead t l treeIdx 0 lo hi sigHi
      else t.pc = 0x1edc := by
  have hl := l.isLt
  have hmax : htMaxOdd l < 64 := by fin_cases l <;> decide
  have hmaxLe : htMaxOdd l ≤ 64 := Nat.le_of_lt hmax
  have hoddLe : oddCount l lo hi ≤ htMaxOdd l := by
    rw [← wideTotal_wotsSlotWide]; exact wideTotal_wotsSlotWide_le l lo hi hacc
  have hoddLt : oddCount l lo hi < 64 := by omega
  have htopAddr : (s.getReg .x8 <<< 3) + 0x2410 = topAddr l := by
    rw [BitVec.add_comm]; exact topAddr_eq st
  have hobl : wotsCanonCheck.res.obligs s := by
    simp only [wotsCanonCheck.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    change accessValid ((s.getReg .x8 <<< 3) + 0x2410) 8 = true
    rw [htopAddr]
    have size : MEMORY_BYTES = 16777216 := rfl
    exact validDword _ (by omega) (by omega)
  let b := wotsCanonCheck.res.toState s
  have sb : Steps image s 7 7 b :=
    block_steps wotsCanonCheck (codeAt_drop image 0x1c48 786 rfl (by decide)) hobl (init_entry s pc)
  have bx13 : b.getReg .x13 = sigHi.zeroExtend 64 := by
    change s.getMem ((s.getReg .x8 <<< 3) + 0x2410) = _
    rw [htopAddr, htopMem]
  have bShift : BinOp.eval .srl (b.getReg .x13) (s.getReg .x12) =
      sigHi.zeroExtend 64 >>> wideTotal (wotsSlotWide l lo hi) := by
    rw [bx13, hodd, wideTotal_wotsSlotWide]
    simp only [BinOp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans hoddLt (by decide : 64 < 2 ^ 64)), Nat.mod_eq_of_lt hoddLt]
  have bPc : b.pc = if sigHi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi) then 0x1c64 else 0x1edc := by
    change (if BinOp.eval .srl (b.getReg .x13) (s.getReg .x12) != 0#64 then (0x1edc : Word) else 0x1c64) = _
    rw [bShift]
    by_cases hc : sigHi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi)
    · rw [if_pos hc, (zeroExtend_shr_eq_zero_iff hmaxLe sigHi _).mpr hc]; rfl
    · have hne : sigHi.zeroExtend 64 >>> wideTotal (wotsSlotWide l lo hi) ≠ 0#64 :=
        fun hz => hc ((zeroExtend_shr_eq_zero_iff hmaxLe sigHi _).mp hz)
      simp [hc, hne]
  by_cases hc : sigHi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi)
  · let t := initChains.res.toState b
    have stInit : Steps image b 2 2 t := path_steps initChains trivial (init_entry b (bPc.trans (if_pos hc)))
    refine ⟨9, t, by decide, sb.trans stInit, fun _ => rfl, ?_⟩
    rw [if_pos hc]
    refine ⟨rfl, ⟨st.src, st.dst, st.layerReg, st.treeReg, st.heightReg, st.radix, st.chainCount,
      st.leafReg, st.countMem, st.maxOddMem, st.signature⟩, rfl, ?_, ?_⟩
    · change s.getReg .x19 + (-1 : Word) = _
      rw [st.radix, w_minus_one]
    · rw [show t.getReg .x13 = b.getReg .x13 from rfl, bx13, widePrefix_zero, BitVec.ushiftRight_zero]
  · refine ⟨7, b, by decide, sb, fun _ => rfl, ?_⟩
    rw [if_neg hc]
    exact bPc.trans (if_neg hc)

private theorem chains_branch_pc {s : MachineState} {layer : Fin 4} {treeIdx chain : Nat}
    {lo hi : Word} {sigHi : BitVec (htMaxOdd layer)}
    (st : ChainsHead s layer treeIdx chain lo hi sigHi) (hc : chain ≤ htL layer) :
    (chainBranch.res.toState s).pc = if chain < htL layer then 0x1c70 else 0x1d58 := by
  have n := htL_le_22 layer
  change (if !BitVec.ult (s.getReg .x21) (s.getReg .x20) then (0x1d58 : Word) else 0x1c70) = _
  rw [st.chainReg, st.regs.chainCount, wordUlt (by omega) (by omega)]
  by_cases h : chain < htL layer <;> simp [h]

theorem sigPtrValid (l : Fin 4) : 0x80 + htSigOff l + 16 * htL l ≤ 0x2000 := by
  fin_cases l <;> decide

private theorem sigPtrAlign (l : Fin 4) : (0x80 + htSigOff l) % 8 = 0 := by
  fin_cases l <;> decide

private theorem chain_read_oblig {s : MachineState} {l : Fin 4} {treeIdx chain : Nat}
    {lo hi : Word} {sigHi : BitVec (htMaxOdd l)}
    (st : ChainsHead s l treeIdx chain lo hi sigHi) (hc : chain < htL l) :
    readChainHead.res.obligs (chainBranch.res.toState s) := by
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
  have size : MEMORY_BYTES = 16777216 := rfl
  simp only [readChainHead.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
    Result.toState_getReg, BitVec.add_zero]
  change accessValid dig 8 = true ∧ accessValid (sig + BitVec.ofNat 64 8) 8 = true ∧
    accessValid sig 8 = true
  rw [eqDig, eqSig, ofNat64_add]
  exact ⟨validDword _ (by omega) (by omega), validDword _ (by omega) (by omega),
    validDword _ (by omega) (by omega)⟩

def endAddr (j : Nat) : Word := BitVec.ofNat 64 (0x3800 + 16 * j)

private theorem end_toNat (j : Nat) (bound : j < 22) :
    (endAddr j).toNat = 0x3800 + 16 * j ∧ (endAddr j + 8).toNat = 0x3800 + 16 * j + 8 := by
  constructor
  · exact Nat.mod_eq_of_lt (lt_trans (by omega : 0x3800 + 16 * j < 0x3960) (by decide))
  · change (BitVec.ofNat 64 (0x3800 + 16 * j) + BitVec.ofNat 64 8).toNat = _
    rw [ofNat64_add]
    exact Nat.mod_eq_of_lt (lt_trans (by omega : 0x3800 + 16 * j + 8 < 0x3960) (by decide))

private theorem end_write {s : MachineState} {chain : Nat} {n : Node129}
    (reg : s.getReg .x21 = BitVec.ofNat 64 chain) (hc : chain < 22)
    (node : (s.getReg .x23, s.getReg .x24) = node129To128 n) :
    writeEnd.res.obligs s ∧ ∀ a : Word, (writeEnd.res.toState s).getMem a =
      if a = endAddr chain + 8 then n.2.1 else if a = endAddr chain then n.1 else s.getMem a := by
  have lo : (s.getReg .x21 <<< 4) + 0x3800 = endAddr chain := by
    rw [reg]; exact chainAddress _ _ _
  have hi : (s.getReg .x21 <<< 4) + 0x3808 = endAddr chain + 8 := by
    rw [show (0x3808 : Word) = 0x3800 + 8 from rfl, ← BitVec.add_assoc, lo]
  constructor
  · have size : MEMORY_BYTES = 16777216 := rfl
    simp only [writeEnd.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    change accessValid ((s.getReg .x21 <<< 4) + 0x3808) 8 = true ∧
      accessValid ((s.getReg .x21 <<< 4) + 0x3800) 8 = true
    rw [hi, lo]
    unfold endAddr
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add]
    exact ⟨validDword _ (by omega) (by omega), validDword _ (by omega) (by omega)⟩
  · intro a
    change (if a = (s.getReg .x21 <<< 4) + 0x3808 then s.getReg .x24
      else if a = (s.getReg .x21 <<< 4) + 0x3800 then s.getReg .x23 else s.getMem a) = _
    rw [hi, lo, show s.getReg .x23 = n.1 from congrArg Prod.fst node,
      show s.getReg .x24 = n.2.1 from congrArg Prod.snd node]

theorem chain_step (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4}
    {treeIdx chain : Nat} {lo hi : Word} {sig : HtLayerSig l}
    (st : ChainsHead s l treeIdx chain lo hi sig.hi)
    (hc : chain < htL l)
    (dMem : s.getMem (Half.addr chain) = BitVec.ofNat 64 (extractDigit l lo hi ⟨chain, hc⟩))
    (sigMem : nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * chain)) = sig.wots ⟨chain, hc⟩) :
    let digit := extractDigit l lo hi ⟨chain, hc⟩
    let n := htW l - 1 - digit
    let sigNode := wotsSig129 l lo hi sig ⟨chain, hc⟩
    let out := wotsChainOn answer l (htLeafIdx treeIdx l) chain (htTreeAddr treeIdx l) n i digit sigNode
    ∃ k c t, k ≤ 34 * n + 26 ∧ c ≤ 163 * n + 26 ∧ Trace image answer i s k c n n t ∧
      ChainsHead t l treeIdx (chain + 1) lo hi sig.hi ∧ ChainFrameMem s t ∧
      ∀ a : Word, 0x3800 ≤ a.toNat → t.getMem a =
        if a = endAddr chain + 8 then out.2.1 else if a = endAddr chain then out.1 else s.getMem a := by
  intro digit n sigNode out
  let b := chainBranch.res.toState s
  let h0 := readChainHead.res.toState b
  have countLt := htL_le_22 l
  have bound : chain < 22 := by omega
  have hmax : htMaxOdd l ≤ 64 := by fin_cases l <;> decide
  have hd : digit ≤ htW l - 1 := extractDigit_le_w_sub_one l lo hi ⟨chain, hc⟩
  have hwSmall : htW l ≤ 67 := by fin_cases l <;> decide
  have br : Steps image s 1 1 b := block_steps chainBranch
    (codeAt_drop image 0x1c6c 795 rfl (by decide)) trivial (init_entry s st.pc)
  have stH0 : Steps image b 12 12 h0 := block_steps readChainHead
    (codeAt_drop image 0x1c70 796 rfl (by decide)) (chain_read_oblig st hc)
    (init_entry b ((chains_branch_pc st hc.le).trans (if_pos hc)))
  have sigAddr : s.getReg .x27 + (s.getReg .x21 <<< 4) = BitVec.ofNat 64 (0x80 + htSigOff l + 16 * chain) := by
    rw [st.chainReg, st.regs.signature, BitVec.add_comm]; exact chainAddress _ _ _
  have digitAddr : (s.getReg .x21 <<< 3) + 0x2320 = Half.addr chain := by
    rw [st.chainReg]; exact chainAddress _ _ _
  have stepReg : h0.getReg .x25 = BitVec.ofNat 64 digit := by
    change s.getMem ((s.getReg .x21 <<< 3) + 0x2320) = _; rw [digitAddr, dMem]
  have low : h0.getReg .x23 = sigNode.1 := by
    change s.getMem (s.getReg .x27 + (s.getReg .x21 <<< 4)) = _
    rw [sigAddr]; exact congrArg Prod.fst sigMem
  have high : h0.getReg .x24 = sigNode.2.1 := by
    change s.getMem ((s.getReg .x27 + (s.getReg .x21 <<< 4)) + 8) = _
    rw [sigAddr]; exact congrArg Prod.snd sigMem
  have h0Pc : h0.pc = if wotsSlotWide l lo hi ⟨chain, hc⟩ then 0x1ca0 else 0x1ca8 := by
    change (if (h0.getReg .x25 &&& 1#64) == 0#64 then (0x1ca8 : Word) else 0x1ca0) = _
    rw [stepReg, mask_one _ (by omega)]
    unfold wotsSlotWide wotsStepWide
    change (if BitVec.ofNat 64 (digit % 2) == 0#64 then (0x1ca8 : Word) else 0x1ca0) =
      if decide (digit % 2 = 1) = true then 0x1ca0 else 0x1ca8
    by_cases ho : digit % 2 = 1
    · rw [ho]; rfl
    · have hev : digit % 2 = 0 := by omega
      rw [hev]; rfl
  have reachEntry : ∃ ke entry, ke ≤ 4 ∧ Steps image h0 ke ke entry ∧
      WotsHead entry l (htLeafIdx treeIdx l) chain digit (htTreeAddr treeIdx l) sigNode ∧
      entry.getReg .x13 = sig.hi.zeroExtend 64 >>> widePrefix (wotsSlotWide l lo hi) (chain + 1) ∧
      entry.getReg .x18 = s.getReg .x18 ∧ entry.getReg .x19 = s.getReg .x19 ∧
      entry.getReg .x20 = s.getReg .x20 ∧ entry.getReg .x27 = s.getReg .x27 ∧
      (∀ a : Word, a ≠ 0x24d8 → entry.getMem a = s.getMem a) := by
    have hsucc := widePrefix_succ (wotsSlotWide l lo hi) ⟨chain, hc⟩
    by_cases hw : wotsSlotWide l lo hi ⟨chain, hc⟩ = true
    · let h1 := readChainPop.res.toState h0
      let entry := readChainFinish.res.toState h1
      have st1 : Steps image h0 2 2 h1 := path_steps readChainPop trivial (init_entry h0 (h0Pc.trans (if_pos hw)))
      have st2 : Steps image h1 2 2 entry := path_steps readChainFinish trivial (init_entry h1 rfl)
      have eTop : entry.getMem 0x24d8 = topBit64 sigNode.2.2 := by
        change s.getReg .x13 &&& 1#64 = _
        rw [st.hiShift, zeroExtend_shr_bit0 hmax sig.hi _]
        unfold sigNode wotsSig129 unpackWideBit
        rw [if_pos hw, ← widePrefix_rank]
      have eX13 : entry.getReg .x13 = sig.hi.zeroExtend 64 >>> widePrefix (wotsSlotWide l lo hi) (chain + 1) := by
        change s.getReg .x13 >>> (1 : Nat) = _
        rw [st.hiShift, hsucc, if_pos hw]
        exact word_shr_add _ _ 1
      refine ⟨4, entry, by decide, st1.trans st2,
        ⟨rfl, st.regs.src, st.regs.dst, st.regs.layerReg, st.regs.leafReg, st.chainReg, stepReg,
          st.stepLimit, st.regs.treeReg, low, high, eTop⟩,
        eX13, rfl, rfl, rfl, rfl, fun a ha => if_neg ha⟩
    · let entry := readChainFinish.res.toState h0
      have st2 : Steps image h0 2 2 entry := path_steps readChainFinish trivial (init_entry h0 (h0Pc.trans (if_neg hw)))
      have eTop : entry.getMem 0x24d8 = topBit64 sigNode.2.2 := by
        change (0 : Word) = _
        unfold sigNode wotsSig129 unpackWideBit
        rw [if_neg hw]; rfl
      have eX13 : entry.getReg .x13 = sig.hi.zeroExtend 64 >>> widePrefix (wotsSlotWide l lo hi) (chain + 1) := by
        rw [show entry.getReg .x13 = s.getReg .x13 from rfl, st.hiShift, hsucc, if_neg hw, Nat.add_zero]
      refine ⟨2, entry, by decide, st2,
        ⟨rfl, st.regs.src, st.regs.dst, st.regs.layerReg, st.regs.leafReg, st.chainReg, stepReg,
          st.stepLimit, st.regs.treeReg, low, high, eTop⟩,
        eX13, rfl, rfl, rfl, rfl, fun a ha => if_neg ha⟩
  obtain ⟨ke, entry, hke, stEntry, entryHead, eX13, e18, e19, e20, e27, eMem⟩ := reachEntry
  obtain ⟨m, loop, pc, src, dst, layerReg, leafReg, chainReg, limit, ta, value, _, frame⟩ :=
    wots_loop answer l (htLeafIdx treeIdx l) chain (htTreeAddr treeIdx l) (leafIndex_lt _ _) bound
      n i digit (by dsimp only [n]; omega) entry sigNode entryHead
  obtain ⟨valid, write⟩ := end_write chainReg bound value
  let t := writeEnd.res.toState m
  have store : Steps image m 8 8 t := path_steps writeEnd valid (init_entry m pc)
  have whole := Trace.ordinary ((br.trans stH0).trans stEntry) (loop.trans (.ofSteps store))
  have mem (a : Word) (ha : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat)
      (hb : a.toNat < 0x2200 ∨ 0x2220 ≤ a.toNat) (ht : a ≠ 0x24d8) :
      t.getMem a = if a = endAddr chain + 8 then out.2.1 else if a = endAddr chain then out.1 else s.getMem a := by
    rw [write a, frame.mem a ha hb ht, eMem a ht]
  refine ⟨_, _, t, by omega, by omega, whole, ?_, ?_, ?_⟩
  · refine ⟨rfl, ⟨src, dst, layerReg, ta,
      (frame.regs .x18 (by decide)).trans (e18.trans st.regs.heightReg),
      (frame.regs .x19 (by decide)).trans (e19.trans st.regs.radix),
      (frame.regs .x20 (by decide)).trans (e20.trans st.regs.chainCount), leafReg, ?_, ?_,
      (frame.regs .x27 (by decide)).trans (e27.trans st.regs.signature)⟩, ?_, limit,
      (frame.regs .x13 (by decide)).trans eX13⟩
    · rw [mem 0x24e0 (by decide) (by decide) (by decide)]
      have loNe : (0x24e0 : Word) ≠ endAddr chain := by
        intro eq; have h := congrArg BitVec.toNat eq; rw [(end_toNat _ bound).1] at h; change 0x24e0 = _ at h; omega
      have hiNe : (0x24e0 : Word) ≠ endAddr chain + 8 := by
        intro eq; have h := congrArg BitVec.toNat eq; rw [(end_toNat _ bound).2] at h; change 0x24e0 = _ at h; omega
      rw [if_neg hiNe, if_neg loNe, st.regs.countMem]
    · rw [mem 0x24e8 (by decide) (by decide) (by decide)]
      have loNe : (0x24e8 : Word) ≠ endAddr chain := by
        intro eq; have h := congrArg BitVec.toNat eq; rw [(end_toNat _ bound).1] at h; change 0x24e8 = _ at h; omega
      have hiNe : (0x24e8 : Word) ≠ endAddr chain + 8 := by
        intro eq; have h := congrArg BitVec.toNat eq; rw [(end_toNat _ bound).2] at h; change 0x24e8 = _ at h; omega
      rw [if_neg hiNe, if_neg loNe, st.regs.maxOddMem]
    · change m.getReg .x21 + BitVec.ofNat 64 1 = _
      rw [chainReg, ofNat64_add]
  · intro a ha ht
    rw [mem a (by omega) (by omega) ht]
    have loNe (eq : a = endAddr chain) : False := by rw [eq, (end_toNat _ bound).1] at ha; omega
    have hiNe (eq : a = endAddr chain + 8) : False := by rw [eq, (end_toNat _ bound).2] at ha; omega
    rw [if_neg hiNe, if_neg loNe]
  · intro a ha
    exact mem a (by omega) (by omega) (by intro eq; rw [eq] at ha; revert ha; decide)

private def stepCount (l : Fin 4) (lo hi : Word) (j : Nat) : Nat :=
  if h : j < htL l then htW l - 1 - extractDigit l lo hi ⟨j, h⟩ else 0

def chainCalls (l : Fin 4) (lo hi : Word) (n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, stepCount l lo hi j

theorem chainCalls_full (l : Fin 4) (lo hi : Word) (accept : wotsAccept l lo hi = true) :
    chainCalls l lo hi (htL l) = htL l * (htW l - 1) - htTargetSum l := by
  have sum : digitSum l lo hi = htTargetSum l := by
    have h := accept
    unfold wotsAccept at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  rw [← verify_steps_sum l lo hi sum, chainCalls, ← Fin.sum_univ_eq_sum_range (stepCount l lo hi)]
  apply Finset.sum_congr rfl
  intro j _
  unfold stepCount
  rw [dif_pos j.isLt]

def chainEndOn (answer : Tape) (i : Nat) (l : Fin 4) (treeIdx : Nat)
    (lo hi : Word) (sig : HtLayerSig l) (j : Fin (htL l)) : Node129 :=
  wotsChainOn answer l (htLeafIdx treeIdx l) j.val (htTreeAddr treeIdx l)
    (stepCount l lo hi j.val) (i + chainCalls l lo hi j.val) (extractDigit l lo hi j)
    (wotsSig129 l lo hi sig j)

theorem chainEndOn_const (h : Hash) (i : Nat) (l : Fin 4) (treeIdx : Nat)
    (lo hi : Word) (sig : HtLayerSig l) (j : Fin (htL l)) :
    chainEndOn (fun _ => h) i l treeIdx lo hi sig j =
      wotsChainF h l (htLeafIdx treeIdx l) j.val (htTreeAddr treeIdx l) (wotsSig129 l lo hi sig j)
        (extractDigit l lo hi j) (htW l - 1 - extractDigit l lo hi j) := by
  rw [chainEndOn, wotsChainOn_const, stepCount, dif_pos j.isLt]

theorem chainEndOn_top_zero (answer : Tape) (i : Nat) (l : Fin 4) (treeIdx : Nat)
    (lo hi : Word) (sig : HtLayerSig l) (j : Fin (htL l)) :
    (chainEndOn answer i l treeIdx lo hi sig j).2.2 = 0#1 := by
  have heven : (htW l - 1) % 2 = 0 := by fin_cases l <;> decide
  have hle : extractDigit l lo hi j ≤ htW l - 1 := extractDigit_le_w_sub_one l lo hi j
  unfold chainEndOn stepCount
  rw [dif_pos j.isLt]
  suffices ∀ (n pos start : Nat) (nd : Node129), (n = 0 → nd.2.2 = 0#1) → (start + n) % 2 = 0 →
      (wotsChainOn answer l (htLeafIdx treeIdx l) j.val (htTreeAddr treeIdx l) n pos start nd).2.2 = 0#1 by
    simp only [Fin.eta]
    apply this _ _ _ _ ?_ (by omega)
    intro hz
    have hde : extractDigit l lo hi j = htW l - 1 := by omega
    unfold wotsSig129 unpackWideBit wotsSlotWide wotsStepWide
    rw [hde, show decide ((htW l - 1) % 2 = 1) = false by rw [heven]; decide]; rfl
  intro n
  induction n with
  | zero => intro _ _ nd h0 _; exact h0 rfl
  | succ n ih =>
    intro pos start nd _ hev
    rw [wotsChainOn]
    exact ih (pos + 1) (start + 1) _ (fun hz => by subst hz; exact stepNode_top_even (by omega) _) (by omega)

theorem wotsTopMask_chainEndOn (answer : Tape) (i : Nat) (l : Fin 4) (treeIdx : Nat)
    (lo hi : Word) (sig : HtLayerSig l) :
    wotsTopMask (chainEndOn answer i l treeIdx lo hi sig) = 0#64 := by
  unfold wotsTopMask
  simp [chainEndOn_top_zero]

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
  · subst k; rw [if_pos rfl]
    have ne (eq : endAddr j = endAddr j + 8) : False := by
      have h := congrArg BitVec.toNat eq; rw [low, high] at h; omega
    exact Prod.ext (by change t.getMem _ = n.1; rw [loMem, if_neg ne, if_pos rfl])
      (by change t.getMem (_ + 8) = n.2; rw [hiMem, if_pos rfl])
  · have eqA : endAddr k ≠ endAddr j + 8 := fun h => by have := congrArg BitVec.toNat h; rw [low, (end_toNat j hj).2] at this; omega
    have eqB : endAddr k ≠ endAddr j := fun h => by have := congrArg BitVec.toNat h; rw [low, (end_toNat j hj).1] at this; omega
    have eqC : endAddr k + 8 ≠ endAddr j + 8 := fun h => by have := congrArg BitVec.toNat h; rw [high, (end_toNat j hj).2] at this; omega
    have eqD : endAddr k + 8 ≠ endAddr j := fun h => by have := congrArg BitVec.toNat h; rw [high, (end_toNat j hj).1] at this; omega
    rw [if_neg same]
    exact Prod.ext (by change t.getMem _ = s.getMem _; rw [loMem, if_neg eqA, if_neg eqB])
      (by change t.getMem (_ + 8) = s.getMem (_ + 8); rw [hiMem, if_neg eqC, if_neg eqD])

theorem chains_run (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4} {treeIdx : Nat}
    {lo hi : Word} (sig : HtLayerSig l)
    (start : ChainsHead s l treeIdx 0 lo hi sig.hi)
    (digitMem : ∀ j : Fin (htL l), s.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit l lo hi j))
    (sigMem : ∀ j : Fin (htL l), nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) = sig.wots j)
    (n : Nat) (hn : n ≤ htL l) :
    let calls := chainCalls l lo hi n
    ∃ k c t, k ≤ 34 * calls + 26 * n ∧ c ≤ 163 * calls + 26 * n ∧
      Trace image answer i s k c calls calls t ∧
      ChainsHead t l treeIdx n lo hi sig.hi ∧ ChainFrameMem s t ∧
      ∀ j : Fin (htL l), nodeAt t (endAddr j.val) =
        if j.val < n then node129To128 (chainEndOn answer i l treeIdx lo hi sig j) else nodeAt s (endAddr j.val) := by
  intro calls
  induction n with
  | zero =>
    exact ⟨0, 0, s, Nat.zero_le _, Nat.zero_le _, .empty _ _, start, fun _ _ _ => rfl,
      fun _ => (if_neg (Nat.not_lt_zero _)).symm⟩
  | succ n ih =>
    obtain ⟨kp, cp, p, hkp, hcp, path, head, frame, table⟩ := ih (by omega)
    let j : Fin (htL l) := ⟨n, by omega⟩
    have hl := htL_le_22 l
    have step : htW l - 1 - extractDigit l lo hi j = stepCount l lo hi n := by
      unfold stepCount; rw [dif_pos j.isLt]
    have readDigit : p.getMem (Half.addr n) = BitVec.ofNat 64 (extractDigit l lo hi j) := by
      have ad := Half.addr_toNat n (by omega)
      have ne (v : Word) (hv : 0x23d0 ≤ v.toNat) : Half.addr n ≠ v := by intro h; rw [h] at ad; omega
      rw [frame _ (Or.inr (Or.inl (by rw [ad]; omega))) (ne _ (by decide))]
      exact digitMem j
    let a := BitVec.ofNat 64 (0x80 + htSigOff l + 16 * n)
    have size := sigPtrValid l
    have addrLo : a.toNat < 0x2000 := by
      change (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * n)).toNat < _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have addrHi : (a + 8).toNat < 0x2000 := by
      change (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * n) + BitVec.ofNat 64 8).toNat < _
      rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have readSig : nodeAt p a = sig.wots j := by
      refine (Prod.ext (frame a (Or.inl addrLo) ?_) (frame (a + 8) (Or.inl addrHi) ?_)).trans (sigMem j) <;>
        intro eq <;> first | (rw [eq] at addrLo; revert addrLo; decide) | (rw [eq] at addrHi; revert addrHi; decide)
    obtain ⟨ks, cs, t, hks, hcs, next, ready, keep, mem⟩ :=
      chain_step answer (i + chainCalls l lo hi n) head j.isLt readDigit readSig
    have total : calls = chainCalls l lo hi n + stepCount l lo hi n := by
      change chainCalls l lo hi (n + 1) = _; unfold chainCalls; rw [Finset.sum_range_succ]
    rw [step] at hks hcs
    refine ⟨_, _, t, by rw [total]; omega, by rw [total]; omega,
      (path.trans next).costs rfl rfl (by rw [total, ← step]) (by rw [total, ← step]),
      ready, ChainFrameMem.trans frame keep, ?_⟩
    intro q
    let out := wotsChainOn answer l (htLeafIdx treeIdx l) n (htTreeAddr treeIdx l)
      (htW l - 1 - extractDigit l lo hi j) (i + chainCalls l lo hi n) (extractDigit l lo hi j)
      (wotsSig129 l lo hi sig j)
    rw [end_table_update (s := p) (n := node129To128 out) (by omega : n < 22) (by have := q.isLt; omega) mem]
    by_cases same : q.val = n
    · have hq : q = j := Fin.ext same
      subst q
      rw [if_pos rfl, if_pos (by change n < n + 1; omega)]
      unfold out; rw [chainEndOn, ← step]
    · rw [if_neg same, table]
      have h : q.val < n ↔ q.val < n + 1 := by omega
      simp only [h]

/-! ### XMSS Climb (`0x1dec..0x1ea0`) -/

shrincs_block xmssBranch := symRunAux {} (Images.verifyCode.drop 891) 0x1dec 1 SymState.init
shrincs_block xmssExit := pathRun {} image 0x1ea0 2 0x1df0 SymState.init
shrincs_block xmssAuth := symRunAux {} (Images.verifyCode.drop 893) 0x1df4 4 SymState.init
shrincs_block zeroLo := symRunAux {} (Images.verifyCode.drop 897) 0x1e04 1 SymState.init
shrincs_block zeroHi := symRunAux {} (Images.verifyCode.drop 898) 0x1e08 1 SymState.init
shrincs_block skipHash := pathRun {} image 0x1dec 8 0x1e0c SymState.init
shrincs_block xmssRead := symRunAux {} (Images.verifyCode.drop 900) 0x1e10 12 hashBases
shrincs_block xmssEven := pathRun {} image 0 12 0x1e40 hashBases
shrincs_block xmssOdd := pathRun {} image 0 11 0x1e54 hashBases
shrincs_block xmssAnswer := pathRun {} image 0x1dec 9 0x1e80 (pin SymState.init .x3 0x2200)

structure XmssHead (s : MachineState) (layer : Fin 4) (height index ptr : Nat)
    (tree : Word) (node : Node) : Prop where
  pc : s.pc = 0x1dec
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

theorem htH_small (layer : Fin 4) : htH layer ≤ 10 := by fin_cases layer <;> decide

private theorem xmssBranch_path (s : MachineState) (pc : s.pc = 0x1dec) :
    Steps image s 1 1 (xmssBranch.res.toState s) :=
  block_steps xmssBranch (codeAt_drop image 0x1dec 891 rfl (by decide)) trivial (init_entry s pc)

private theorem xmssBranch_pc {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node)
    (small : height ≤ htH layer + 1) :
    (xmssBranch.res.toState s).pc = if height ≤ htH layer then 0x1df4 else 0x1df0 := by
  have hh := htH_small layer
  change (if !BitVec.ult (s.getReg .x18) (s.getReg .x22) then (0x1df4 : Word) else 0x1df0) = _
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
      if (index ^^^ 1) < xmssLevelCount (htN layer) (height - 1) then 0x1e10 else 0x1e04 := by
  have count := (xmssCount_le (htN layer) (height - 1)).trans (htN_small layer)
  change (if BitVec.ult (s.getReg .x26 ^^^ (1 : Word)) (s.getReg .x19) then (0x1e10 : Word) else 0x1e04) = _
  rw [head.indexReg, head.countReg]
  change (if decide ((BitVec.ofNat 64 index ^^^ (1 : Word)).toNat <
      (BitVec.ofNat 64 (xmssLevelCount (htN layer) (height - 1))).toNat) then (0x1e10 : Word) else 0x1e04) = _
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hi (by decide)),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt count (by decide))]
  change (if decide ((index ^^^ 1) < _) then (0x1e10 : Word) else 0x1e04) = _
  split <;> simp_all

private theorem xmss_read_pc (s : MachineState) (index : Nat)
    (reg : s.getReg .x26 = BitVec.ofNat 64 index) (bound : index < 1024) :
    (xmssRead.res.toState (xmssAuth.res.toState (xmssBranch.res.toState s))).pc =
      if index % 2 = 0 then 0x1e40 else 0x1e54 := by
  change (if (s.getReg .x26 &&& 1#64) != 0#64 then (0x1e54 : Word) else 0x1e40) = _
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
  · have ca : call = xmssEven.res.toState r := by simp only [call, xmssPut, parity, decide_true, if_true]
    rw [ca, hashInput_block1 _ rfl rfl]
    change qBlock1 (r.getMem 0x2000) (r.getMem 0x2008) (r.getReg .x23) (r.getReg .x24)
      (r.getReg .x28) (r.getReg .x29) 0#64 0#64 = _
    rw [hdr, show r.getMem 0x2008 = tree from head.treeReg, valLo, valHi, readLo, readHi]
    simp only [xmssQuery, if_pos parity, reqXmssNode]; rfl
  · have ca : call = xmssOdd.res.toState r := by
      simp only [call, xmssPut, parity, decide_false, Bool.false_eq_true, if_false]
    rw [ca, hashInput_block1 _ rfl rfl]
    change qBlock1 (r.getMem 0x2000) (r.getMem 0x2008) (r.getReg .x28) (r.getReg .x29)
      (r.getReg .x23) (r.getReg .x24) 0#64 0#64 = _
    rw [hdr, show r.getMem 0x2008 = tree from head.treeReg, valLo, valHi, readLo, readHi]
    simp only [xmssQuery, if_neg parity, reqXmssNode]; rfl

theorem xmss_step (answer : Tape) (i : Nat) {s : MachineState} {layer : Fin 4}
    {height index ptr : Nat} {tree : Word} {node : Node}
    (head : XmssHead s layer height index ptr tree node) (hh : height ≤ htH layer)
    (heightPos : 0 < height) (available : (index ^^^ 1) < xmssLevelCount (htN layer) (height - 1))
    (hi : index < 1024) (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    let k := if index % 2 = 0 then 37 else 36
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
  have go : b.pc = 0x1df4 := (xmssBranch_pc head (by omega)).trans (if_pos hh)
  have authPath : Steps image b 4 4 read := block_steps xmssAuth
    (codeAt_drop image 0x1df4 893 rfl (by decide)) (xmss_read_oblig head align bound) (init_entry b go)
  have target : read.pc = 0x1e10 := (xmss_auth_pc head hi).trans (if_pos available)
  have readPath : Steps image read 12 12 r :=
    block_steps xmssRead (codeAt_drop image 0x1e10 900 rfl (by decide))
      trivial (hashBases_entry read _ target head.source head.dest)
  have choosePc := xmss_read_pc s index head.indexReg hi
  have packet : hashInput call = q := xmss_request_packet head hh hi
  have nd : call.getReg .x12 = 0x2200 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have digest (a : Word) := writeHash_words call (answer i q) 0x2200 nd a
  have callPc : call.pc = 0x1e7c := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have fetchCall : fetch image call = some (.base .ECALL) :=
    (show fetch image call = fetch image (initialMachine.setPC call.pc) from rfl).trans
      (callPc.symm ▸ (rfl : fetch image (initialMachine.setPC 0x1e7c) = some (.base .ECALL)))
  have service : call.getReg .x5 = 0 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have srcArg : call.getReg .x10 = 0x2000 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have lenArg : call.getReg .x11 = 64 := by
    by_cases h : index % 2 = 0 <;>
      simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have hd : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash fetchCall service (hashArguments_fixed call srcArg lenArg nd)
      packet (by change 0 < 6; decide)
  have dstAfter : after.getReg .x3 = 0x2200 := by
    change (writeHash call (answer i q)).getReg .x3 = _
    rw [writeHash_reg]
    by_cases h : index % 2 = 0 <;>
      simp only [call, xmssPut, h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  have finish : Steps image after 8 8 t := path_steps xmssAnswer trivial (pin_entry (init_entry after (by
    change call.pc + 4 = _; rw [callPc]; rfl)) dstAfter)
  have before := (xmssBranch_path s head.pc).trans (authPath.trans readPath)
  have full : ∃ k, (k = if index % 2 = 0 then 37 else 36) ∧ Trace image answer i s k (129 + k) 1 1 t := by
    by_cases parity : index % 2 = 0
    · have eq : call = xmssEven.res.toState r := by simp only [call, xmssPut, parity, decide_true, if_true]
      have hpath : Steps image r 11 11 call := by
        rw [eq]; exact path_steps xmssEven trivial (hashBases_entry r _ (choosePc.trans (if_pos parity)) rfl rfl)
      exact ⟨37, (if_pos parity).symm, Trace.ordinary (before.trans hpath) (hd.trans (.ofSteps finish))⟩
    · have eq : call = xmssOdd.res.toState r := by
        simp only [call, xmssPut, parity, decide_false, Bool.false_eq_true, if_false]
      have hpath : Steps image r 10 10 call := by
        rw [eq]; exact path_steps xmssOdd trivial (hashBases_entry r _ (choosePc.trans (if_neg parity)) rfl rfl)
      exact ⟨36, (if_neg parity).symm, Trace.ordinary (before.trans hpath) (hd.trans (.ofSteps finish))⟩
  obtain ⟨k, hk, trace⟩ := full
  subst k
  refine ⟨t, trace, ?_, ?_⟩
  · have reg (rg : Reg) (h : rg = .x8 ∨ rg = .x9 ∨ rg = .x18 ∨ rg = .x19 ∨ rg = .x21 ∨ rg = .x22 ∨ rg = .x26) :
        call.getReg rg = s.getReg rg := by
      by_cases parity : index % 2 = 0 <;>
        simp only [call, xmssPut, parity, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;>
        rcases h with h|h|h|h|h|h|h <;> subst rg <;> rfl
    have src : t.getReg .x31 = 0x2000 := by
      change (writeHash call (answer i q)).getReg .x31 = _
      rw [writeHash_reg]
      by_cases parity : index % 2 = 0 <;>
        simp only [call, xmssPut, parity, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
    refine ⟨rfl, src, rfl,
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
    · change after.getMem 0x2200 = _; rw [digest]; rfl
    · change after.getMem 0x2208 = _; rw [digest]; rfl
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

private theorem xmss_promote {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node)
    (hh : height ≤ htH layer) (hp : 0 < height) (hi : index < 1024)
    (absent : ¬ (index ^^^ 1) < xmssLevelCount (htN layer) (height - 1))
    (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    ∃ k t, k ≤ 14 ∧ Steps image s k k t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      if nodeAt s (BitVec.ofNat 64 ptr) = (0, 0) then
        XmssHead t layer (height + 1) (index / 2) (ptr + 16) tree node else t.pc = 0x1edc := by
  let b := xmssBranch.res.toState s
  let r := xmssAuth.res.toState b
  let u := zeroLo.res.toState r
  let v := zeroHi.res.toState u
  let t := skipHash.res.toState v
  have go : b.pc = 0x1df4 := (xmssBranch_pc head (by omega)).trans (if_pos hh)
  have auth : Steps image b 4 4 r := block_steps xmssAuth
    (codeAt_drop image 0x1df4 893 rfl (by decide)) (xmss_read_oblig head align bound) (init_entry b go)
  have path := (xmssBranch_path s head.pc).trans auth
  have target : r.pc = 0x1e04 := (xmss_auth_pc head hi).trans (if_neg absent)
  have lp : Steps image r 1 1 u := block_steps zeroLo
    (codeAt_drop image 0x1e04 897 rfl (by decide)) trivial (init_entry r target)
  let sib := nodeAt s (BitVec.ofNat 64 ptr)
  have lo : r.getReg .x28 = sib.1 := by change s.getMem (s.getReg .x21) = _; rw [head.ptrReg]; rfl
  have hhg : u.getReg .x29 = sib.2 := by change s.getMem (s.getReg .x21 + 8) = _; rw [head.ptrReg]; rfl
  have lpc : u.pc = if sib.1 = 0 then 0x1e08 else 0x1edc := by
    change (if r.getReg .x28 != 0 then (0x1edc : Word) else 0x1e08) = _
    rw [lo]; by_cases h : sib.1 = 0 <;> simp [h]
  by_cases zl : sib.1 = 0
  · have rp : Steps image u 1 1 v := block_steps zeroHi
      (codeAt_drop image 0x1e08 898 rfl (by decide)) trivial (init_entry u (lpc.trans (if_pos zl)))
    have rpc : v.pc = if sib.2 = 0 then 0x1e0c else 0x1edc := by
      change (if u.getReg .x29 != 0 then (0x1edc : Word) else 0x1e0c) = _
      rw [hhg]; by_cases h : sib.2 = 0 <;> simp [h]
    by_cases zh : sib.2 = 0
    · have eq : sib = (0, 0) := Prod.ext zl zh
      have tail : Steps image v 7 7 t := path_steps skipHash trivial (init_entry v (rpc.trans (if_pos zh)))
      refine ⟨14, t, by decide, (path.trans (lp.trans rp)).trans tail, fun _ => rfl, ?_⟩
      rw [if_pos eq]
      refine ⟨rfl, head.source, head.dest, head.layerReg, ?_, ?_, head.heightLimit, ?_, ?_,
        head.treeReg, head.low, head.high⟩
      · change s.getReg .x22 + BitVec.ofNat 64 1 = _; rw [head.heightReg, ofNat64_add]
      · change (s.getReg .x19 + BitVec.ofNat 64 1) >>> (1 : Nat) = _
        rw [head.countReg]; exact xmss_count_advance layer height hp
      · change s.getReg .x26 >>> (1 : Nat) = _; rw [head.indexReg, shr_one _ (lt_trans hi (by decide))]
      · change s.getReg .x21 + BitVec.ofNat 64 16 = _; rw [head.ptrReg, ofNat64_add]
    · have nz : sib ≠ (0, 0) := fun h => zh (congrArg Prod.snd h)
      exact ⟨7, v, by decide, path.trans (lp.trans rp), fun _ => rfl,
        (if_neg nz).symm ▸ rpc.trans (if_neg zh)⟩
  · have nz : sib ≠ (0, 0) := fun h => zl (congrArg Prod.fst h)
    exact ⟨6, u, by decide, path.trans lp, fun _ => rfl,
      (if_neg nz).symm ▸ lpc.trans (if_neg zl)⟩

structure XmssResult where
  node : Option Node
  calls : Nat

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
    ∃ k c t, k ≤ 37 * n ∧ c ≤ 166 * n ∧ Trace image answer i s k c res.calls res.calls t ∧
      (match res.node with
        | none => t.pc = 0x1edc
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
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : p < 0x2000) (by decide))]; omega
      have high : (a + 8).toNat < 0x2000 := by
        change (BitVec.ofNat 64 p + BitVec.ofNat 64 8).toNat < _
        rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : p + 8 < 0x2000) (by decide))]; omega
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
        have lim : (if index / 2 ^ n % 2 = 0 then 37 else 36) ≤ 37 := by split <;> decide
        refine ⟨_, _, t, by omega, by omega, part.trans trace, head', fun addr ha => (mem addr ha).trans (keep addr ha)⟩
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
    Steps image s 2 2 t ∧ t.pc = 0x1ea0 ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      t.getReg .x8 = BitVec.ofNat 64 layer.val ∧ t.getReg .x9 = tree ∧
      (t.getReg .x23, t.getReg .x24) = node ∧ ∀ a : Word, t.getMem a = s.getMem a := by
  intro b t
  have branch : Steps image s 1 1 b := xmssBranch_path s head.pc
  have next : b.pc = 0x1df0 := (xmssBranch_pc head (Nat.le_refl _)).trans (if_neg (by omega))
  have finish : Steps image b 1 1 t := path_steps xmssExit trivial (init_entry b next)
  exact ⟨branch.trans finish, rfl, head.source, head.dest, head.layerReg, head.treeReg,
    Prod.ext head.low head.high, fun _ => rfl⟩

/-! ### WOTS Compress (`0x1d58..0x1dec`) & Layer Commit (`0x1ea0..0x19f0`) -/

set_option maxHeartbeats 0 in
shrincs_block compress20 := pathRun {} image 0 600 0x1d58 (pin hashBases .x20 20)
set_option maxHeartbeats 0 in
shrincs_block compress21 := pathRun {} image 0 600 0x1d58 (pin hashBases .x20 21)
set_option maxHeartbeats 0 in
shrincs_block compress22 := pathRun {} image 0 600 0x1d58 (pin hashBases .x20 22)
shrincs_block beginXmss := pathRun {} image 0x1dec 8 0x1dd0 (pin SymState.init .x3 0x2200)
shrincs_block commitLayer := pathRun {} image 0x19f0 6 0x1ea0 SymState.init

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
  congr 1; simp only [Nat.mul_comm, Nat.reducePow]

set_option maxHeartbeats 1500000 in
private theorem compressWords (s : MachineState) (l : Fin 4) (i : Fin 48) :
    ((compressResult l).toState s).getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) =
      if i.val = 0 then (28 : Word) ||| (s.getReg .x8 <<< 8) ||| (s.getReg .x26 <<< 12)
      else if i.val = 1 then s.getReg .x9
      else if i.val < 2 + 2 * htL l then
        if (i.val - 2) % 2 = 0 then (nodeAt s (endAddr ((i.val - 2) / 2))).1
        else (nodeAt s (endAddr ((i.val - 2) / 2))).2
      else 0 := by
  fin_cases l <;> fin_cases i <;> rfl

private theorem compress_packet {s : MachineState} {l : Fin 4} {treeIdx : Nat}
    (st : ChainRegs s l treeIdx) (ends : Fin (htL l) → Node129)
    (data : ∀ j, nodeAt s (endAddr j.val) = node129To128 (ends j))
    (maskZero : wotsTopMask ends = 0#64) :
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
        rw [show nodeAt s (endAddr ((i.val - 2) / 2)) = node129To128 (ends c) from data c]; rfl
      · split
        · exact maskZero.symm
        · rfl

theorem compress_run (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4} {treeIdx : Nat}
    {lo hi : Word} {sigHi : BitVec (htMaxOdd l)}
    (st : ChainsHead s l treeIdx (htL l) lo hi sigHi) (ends : Fin (htL l) → Node129)
    (data : ∀ j, nodeAt s (endAddr j.val) = node129To128 (ends j))
    (maskZero : wotsTopMask ends = 0#64) :
    let q := reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends
    ∃ k c t, k ≤ 600 ∧ c ≤ 1379 ∧ Trace image answer i s k c 6 1 t ∧
      XmssHead t l 1 (htLeafIdx treeIdx l) (authBase l) (htTreeAddr treeIdx l) (loNode (answer i q)) ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a := by
  intro q
  let b := chainBranch.res.toState s
  let call := (compressResult l).toState b
  let after := writeHash call (answer i q)
  let t := beginXmss.res.toState after
  have branch : Steps image s 1 1 b := block_steps chainBranch
    (codeAt_drop image 0x1c6c 795 rfl (by decide)) trivial (init_entry s st.pc)
  have go : b.pc = 0x1d58 := (chains_branch_pc st (Nat.le_refl _)).trans (if_neg (Nat.lt_irrefl _))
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
    st.regs.heightReg, st.regs.radix, st.regs.chainCount, st.regs.leafReg, st.regs.countMem,
    st.regs.maxOddMem, st.regs.signature⟩
  have packet : hashInput call = q := compress_packet bregs ends data maskZero
  have trace : Trace image answer i call 1 780 6 1 after :=
    Trace.oneHash ec service (hashArguments_literal call 384 0x2200 srcArg lenArg dstArg (by decide))
      packet (by change 5 < 6; decide)
  have tail : Steps image after 7 7 t := path_steps beginXmss trivial
    (pin_entry (init_entry after (by fin_cases l <;> rfl)) (by fin_cases l <;> rfl))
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
      rw [eq, st.regs.signature, BitVec.add_comm, chainAddress _ _ _]; rfl
    · fin_cases l <;> exact st.regs.treeReg
    · change after.getMem 0x2200 = _; rw [words]; rfl
    · change after.getMem 0x2208 = _; rw [words]; rfl
  · intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_outside call _ a 0x2200 dstArg (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat; omega)]
    apply result_frame_outside_constants (compressResult l) b 0x2000 0x2180 a (by omega)
    fin_cases l <;> decide

/-! ### Exact Layer Call & Compression Accounting -/

private theorem xmssOn_counts (answer : Tape) (i : Nat) (l : Fin 4) (leaf : Nat) (tree : Word)
    (auth : Nat → Node) (root : Node) (n : Nat) (hn : n ≤ htH l) :
    let r := xmssOn answer i l leaf tree auth root n
    r.calls ≤ n ∧ (r.node.isSome = true →
      r.calls = ∑ k ∈ Finset.range n, if ((leaf / 2 ^ k) ^^^ 1) < xmssLevelCount (htN l) k then 1 else 0) := by
  induction n with
  | zero => simp [xmssOn]
  | succ n ih =>
    let prev := xmssOn answer i l leaf tree auth root n
    obtain ⟨le, exactCount⟩ := ih (by omega)
    change prev.calls ≤ n at le
    change prev.node.isSome = true →
      prev.calls = ∑ k ∈ Finset.range n, if ((leaf / 2 ^ k) ^^^ 1) < xmssLevelCount (htN l) k then 1 else 0 at exactCount
    change (xmssOn answer i l leaf tree auth root (n + 1)).calls ≤ n + 1 ∧ _
    rw [xmssOn, show xmssOn answer i l leaf tree auth root n = prev from rfl]
    cases h : prev.node with
    | none =>
      dsimp only
      exact ⟨by omega, fun hf => by rw [h] at hf; contradiction⟩
    | some nd =>
      dsimp only
      have cc := exactCount (by rw [h]; rfl)
      by_cases paired : ((leaf / 2 ^ n) ^^^ 1) < xmssLevelCount (htN l) n
      · simp only [if_pos paired]
        refine ⟨by omega, fun _ => ?_⟩
        rw [Finset.sum_range_succ, if_pos paired, cc]
      · rw [if_neg paired]
        by_cases zero : auth n = (0, 0)
        · rw [if_pos zero]
          refine ⟨by omega, fun _ => ?_⟩
          rw [Finset.sum_range_succ, if_neg paired, Nat.add_zero, cc]
        · rw [if_neg zero]
          exact ⟨by dsimp only; omega, fun hf => by contradiction⟩

theorem xmssOn_congr (answer : Tape) (i : Nat) (l : Fin 4) (leaf : Nat) (tree : Word)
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

def layerAfterDigits (answer : Tape) (i : Nat) (treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l)
    (d : Node) : LayerResult :=
  if sig.hi.toNat < 2 ^ wideTotal (wotsSlotWide l d.1 d.2) then
    let calls := chainCalls l d.1 d.2 (htL l)
    let ends := chainEndOn answer (i + 1) l treeIdx d.1 d.2 sig
    let q := reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends
    let root := loNode (answer (i + 1 + calls) q)
    let climb := xmssOn answer (i + 1 + calls + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
      (authOn l sig) root (htH l)
    ⟨climb.node, calls + 2 + climb.calls, calls + 7 + climb.calls⟩
  else ⟨none, 1, 1⟩

def layerOn (answer : Tape) (i : Nat) (treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node) : LayerResult :=
  let q := reqWotsDigest l.val (htLeafIdx treeIdx l) sig.ctr.toNat (htTreeAddr treeIdx l) cur
  let ans := answer i q
  if wotsAnswer l ans then
    layerAfterDigits answer i treeIdx l sig (wotsLoMask (ans.extractLsb' 0 64), ans.extractLsb' 64 64)
  else ⟨none, 1, 1⟩

def acceptedCalls (l : Fin 4) : Nat := htL l * (htW l - 1) - htTargetSum l + htH l + 2

def successfulCalls (l : Fin 4) (treeIdx : Nat) : Nat :=
  htL l * (htW l - 1) - htTargetSum l + 2 + xmssMergeCount l (htLeafIdx treeIdx l)

theorem layerOn_const (h : Hash) (i treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node) :
    (layerOn (fun _ => h) i treeIdx l sig cur).node = v3VerifyHtLayerF h treeIdx l sig cur := by
  let q := reqWotsDigest l.val (htLeafIdx treeIdx l) sig.ctr.toNat (htTreeAddr treeIdx l) cur
  let ans := h q
  let lo := wotsLoMask (ans.extractLsb' 0 64)
  let hi := ans.extractLsb' 64 64
  have agree : chainEndOn (fun _ => h) (i + 1) l treeIdx lo hi sig =
      (fun c : Fin (htL l) => wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l)
        (wotsSig129 l lo hi sig c) (extractDigit l lo hi c) (htW l - 1 - extractDigit l lo hi c)) :=
    funext (fun c => chainEndOn_const h _ l treeIdx lo hi sig c)
  unfold layerOn v3VerifyHtLayerF
  change (if wotsAnswer l ans then layerAfterDigits (fun _ => h) i treeIdx l sig (lo, hi) else _).node =
    (if !wotsAnswer l ans then none else _)
  cases h' : wotsAnswer l ans
  · rfl
  · rw [if_pos rfl]
    unfold layerAfterDigits
    dsimp only
    by_cases hc : sig.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi)
    · rw [if_pos hc]
      have hneg : (!decide (sig.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi))) = false := by
        simp [hc]
      rw [show (if (!decide (sig.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi))) = true then none else _) = _
        from if_neg (by rw [hneg]; decide)]
      unfold authOn
      rw [xmssOn_const h _ l _ _ sig.auth _ _ (Nat.le_refl _), agree]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rw [if_neg hc]
      have hpos : (!decide (sig.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi))) = true := by
        simp [hc]
      exact (if_pos hpos).symm

theorem layerOn_bounds (answer : Tape) (i : Nat) (treeIdx : Fin BgsCode.HT_TOTAL_TREES)
    (l : Fin 4) (sig : HtLayerSig l) (cur : Node) :
    let r := layerOn answer i treeIdx.val l sig cur
    1 ≤ r.calls ∧ r.comps ≤ acceptedCalls l + 5 ∧
      (r.node.isSome = true → r.calls = successfulCalls l treeIdx.val) := by
  let ans := answer i (reqWotsDigest l.val (htLeafIdx treeIdx.val l) sig.ctr.toNat (htTreeAddr treeIdx.val l) cur)
  let lo := wotsLoMask (ans.extractLsb' 0 64)
  let hi := ans.extractLsb' 64 64
  let calls := chainCalls l lo hi (htL l)
  change let r := if wotsAnswer l ans then layerAfterDigits answer i treeIdx.val l sig (lo, hi) else ⟨none, 1, 1⟩
    1 ≤ r.calls ∧ r.comps ≤ acceptedCalls l + 5 ∧ (r.node.isSome = true → r.calls = successfulCalls l treeIdx.val)
  by_cases accept : Digits.wotsAnswer l ans = true
  · rw [if_pos accept]
    have hwa : wotsAccept l lo hi = true := by
      unfold Digits.wotsAnswer at accept
      exact (Bool.and_eq_true _ _).mp accept |>.2
    unfold layerAfterDigits
    dsimp only
    by_cases hcan : sig.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi)
    · rw [if_pos hcan]
      have count : calls = htL l * (htW l - 1) - htTargetSum l := chainCalls_full _ _ _ hwa
      let ends := chainEndOn answer (i + 1) l treeIdx.val lo hi sig
      let root := loNode (answer (i + 1 + calls) (reqWotsCompress (htL l) (htL_le_22 l) l.val
        (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) ends))
      let r := xmssOn answer (i + 1 + calls + 1) l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l)
        (authOn l sig) root (htH l)
      obtain ⟨climbLe, matched⟩ := xmssOn_counts answer (i + 1 + calls + 1) l (htLeafIdx treeIdx.val l)
        (htTreeAddr treeIdx.val l) (authOn l sig) root (htH l) (Nat.le_refl _)
      change 1 ≤ calls + 2 + r.calls ∧ calls + 7 + r.calls ≤ acceptedCalls l + 5 ∧
        (r.node.isSome = true → calls + 2 + r.calls = successfulCalls l treeIdx.val)
      change r.calls ≤ htH l at climbLe
      refine ⟨by omega, by unfold acceptedCalls; omega, ?_⟩
      intro ok
      have eq := matched ok
      rw [← Fin.sum_univ_eq_sum_range] at eq
      unfold successfulCalls xmssMergeCount
      rw [count, eq]
    · rw [if_neg hcan]
      exact ⟨by decide, by fin_cases l <;> decide, fun h => by contradiction⟩
  · rw [if_neg accept]
    exact ⟨by decide, by fin_cases l <;> decide, fun h => by contradiction⟩

structure NextLayer (s : MachineState) (l : Fin 4) (treeIdx : Nat) (root : Node) : Prop where
  pc : s.pc = 0x19f0
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 (l.val + 1)
  treeReg : s.getReg .x9 = htTreeAddr treeIdx l
  rootMem : nodeAt s 0x2240 = root

def HtFrame (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x23e0 ≤ a.toNat ∧ a.toNat < 0x2430) → t.getMem a = s.getMem a

theorem HtFrame.trans {s t u : MachineState} (first : HtFrame s t) (last : HtFrame t u) :
    HtFrame s u := fun a ha => (last a ha).trans (first a ha)

theorem authArea (l : Fin 4) : authBase l % 8 = 0 ∧ authBase l + 16 * htH l ≤ 0x2000 := by
  fin_cases l <;> decide

theorem chainMax (l : Fin 4) : htL l * (htW l - 1) - htTargetSum l ≤ 534 := by
  fin_cases l <;> decide

theorem htInput_ne (a : Word) (ha : a.toNat < 0x2000 ∨ (0x23e0 ≤ a.toNat ∧ a.toNat < 0x2430))
    (b : Word) (hb : 0x2430 ≤ b.toNat) : a ≠ b := by intro h; rw [h] at ha; omega

theorem htReadNode {s t : MachineState} (frame : HtFrame s t) (n : Nat) (h : n + 8 < 0x2000) :
    nodeAt t (BitVec.ofNat 64 n) = nodeAt s (BitVec.ofNat 64 n) := by
  apply Prod.ext
  · apply frame; left
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : n < 0x2000) (by decide))]; omega
  · apply frame; left
    change (BitVec.ofNat 64 n + BitVec.ofNat 64 8).toNat < _
    rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans h (by decide))]; exact h

end ShrincsGolfCandidate.V3.VerifyHt
