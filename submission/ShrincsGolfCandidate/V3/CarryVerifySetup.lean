import ShrincsGolfCandidate.V3.VerifyClimb
import ShrincsGolfCandidate.V3.VerifyDigits
import ShrincsGolfCandidate.V3.CarryAuth
import ShrincsGolfCandidate.V3.R2aHtLayout
import ShrincsGolfCandidate.V3.R2aVerifyCommon

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon R2aMaps R2aVerifyCommon VerifyClimb VerifyDigits R2aHtLayout
open ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.Spec

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block layer0 := pathRun {} image 0 200 0x18ac (pin hashBases .x8 0)
shrincs_block layer1 := pathRun {} image 0 200 0x18ac (pin hashBases .x8 1)
shrincs_block layer2 := pathRun {} image 0 200 0x18ac (pin hashBases .x8 2)
shrincs_block layer3 := pathRun {} image 0 200 0x18ac (pin hashBases .x8 3)
shrincs_block loadDigest := pathRun {} image 0x1af0 12 0x1ae8 (pin SymState.init .x12 0x2200)

private def layerResult : Fin 4 → Result
  | ⟨0, _⟩ => layer0.res
  | ⟨1, _⟩ => layer1.res
  | ⟨2, _⟩ => layer2.res
  | ⟨3, _⟩ => layer3.res

structure LayerHead (s : MachineState) (layer : Fin 4) (treeIdx ctr : Nat) (cur : BitVec 256) : Prop where
  pc : s.pc = 0x18ac
  src : s.getReg .x10 = 0x2000
  dst : s.getReg .x12 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 layer.val
  treeReg : s.getReg .x9 = BitVec.ofNat 64 (treeIdx / 2 ^ layerShift layer)
  ctrMem : s.getMem (BitVec.ofNat 64 (0x23e0 + 8 * layer.val)) = BitVec.ofNat 64 ctr
  root : RawAt s 0x2240 cur

structure ChainRegs (s : MachineState) (layer : Fin 4) (treeIdx : Nat) : Prop where
  src : s.getReg .x10 = 0x2000
  dst : s.getReg .x12 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 layer.val
  treeReg : s.getReg .x9 = htTreeAddr treeIdx layer
  heightReg : s.getReg .x18 = BitVec.ofNat 64 (htH layer)
  radix : s.getReg .x19 = BitVec.ofNat 64 (htW layer)
  chainCount : s.getReg .x20 = BitVec.ofNat 64 (htL layer)
  leafReg : s.getReg .x26 = BitVec.ofNat 64 (htLeafIdx treeIdx layer)
  countMem : s.getMem 0x24e0 = BitVec.ofNat 64 (htN layer)
  signature : s.getReg .x27 = BitVec.ofNat 64 (0x80 + htSigOffR2a layer)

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

private theorem digest_packet {s : MachineState} {layer : Fin 4} {treeIdx ctr : Nat} {cur : BitVec 256}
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
  have word2 : t.getMem 0x2010 = cur.extractLsb' 0 64 := by fin_cases layer <;> exact st.root.w0
  have word3 : t.getMem 0x2018 = cur.extractLsb' 64 64 := by fin_cases layer <;> exact st.root.w1
  have word4 : t.getMem 0x2020 = cur.extractLsb' 128 64 := by fin_cases layer <;> exact st.root.w2
  have word5 : t.getMem 0x2028 = cur.extractLsb' 192 64 := by fin_cases layer <;> exact st.root.w3
  have z2 : t.getMem 0x2030 = 0 := by fin_cases layer <;> rfl
  have z3 : t.getMem 0x2038 = 0 := by fin_cases layer <;> rfl
  rw [hashInput_block1 t srcArg lenArg, word0, word1, word2, word3, word4, word5, z2, z3, hidx.1, hidx.2,
    st.ctrMem, digest_header _ _ _ layer.isLt (leafIndex_lt _ _) hc]
  rfl

theorem digest_run (answer : Tape) (i : Nat) {s : MachineState} {layer : Fin 4}
    {treeIdx ctr : Nat} {cur : BitVec 256} (st : LayerHead s layer treeIdx ctr cur)
    (ht : treeIdx < 2 ^ 37) (hc : ctr < 2 ^ 24) :
    let q := reqWotsDigest layer.val (htLeafIdx treeIdx layer) ctr (htTreeAddr treeIdx layer) cur
    let d := loNode (answer i q)
    ∃ k c t, k ≤ 200 ∧ c ≤ 340 ∧ Trace image answer i s k c 1 1 t ∧
      DigitCheckHead t layer d.1 d.2 ∧ ChainRegs t layer treeIdx ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x10000) → a ≠ 0x24e0 → t.getMem a = s.getMem a := by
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
  have read : Steps image after 11 14 t := path_steps loadDigest trivial
    (pin_entry (init_entry after (by fin_cases layer <;> rfl)) (by fin_cases layer <;> rfl))
  have words (a : Word) := writeHash_words call (answer i q) 0x2200 dstArg a
  have hlo : t.getReg .x14 = d.1 := by change after.getMem 0x2200 = _; rw [words]; rfl
  have hhi : t.getReg .x15 = d.2 := by
    have w1 : after.getMem 0x2208 = (answer i q).extractLsb' 64 64 := by rw [words]; rfl
    have w2 : after.getMem 0x2210 = (answer i q).extractLsb' 128 64 := by rw [words]; rfl
    change merkleHi (after.getMem 0x2208) (rv64_remu (after.getMem 0x2210) 5) = _
    rw [w1, w2, ← loNode_hi]
  have hidx := indexReg s layer treeIdx st.treeReg ht
  refine ⟨_, _, t, ?_, ?_, Trace.ordinary head (trace.trans (.ofSteps read)), ?_, ?_, ?_⟩
  · fin_cases layer <;> decide
  · fin_cases layer <;> decide
  · refine ⟨rfl, hlo,hhi,?_,?_,?_,?_,?_,?_⟩
    · fin_cases layer <;> rfl
    · fin_cases layer <;> rfl
    · fin_cases layer <;> rfl
    · change after.getMem 0x10050 = _
      rw [writeHash_frame_above call (answer i q) (0x10050 : Word) 0x2200 dstArg (by decide)]
      fin_cases layer <;> rfl
    · change after.getMem 0x10058 = _
      rw [writeHash_frame_above call (answer i q) (0x10058 : Word) 0x2200 dstArg (by decide)]
      fin_cases layer <;> rfl
    · fin_cases layer <;> rfl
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
    have frame : SignCommon.Frame s call (fun v => (0x2000 ≤ v ∧ v < 0x2040) ∨ v = 0x24e0 ∨ 0x10050 ≤ v) := by
      apply SignCommon.Frame.of_constant_writes
      fin_cases layer <;> decide +kernel
    have ne : a.toNat ≠ 0x24e0 := by
      intro eq; apply hn; exact BitVec.eq_of_toNat_eq eq
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using frame a.toNat a.isLt (by omega)


end ShrincsGolfCandidate.V3.VerifyHt
