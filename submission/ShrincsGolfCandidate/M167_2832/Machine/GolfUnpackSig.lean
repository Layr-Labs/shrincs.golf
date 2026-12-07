import ShrincsGolfCandidate.M167_2832.Machine.GolfUnpackSigHelpers

/-!
# `M167_2832` Ultra-Compact Self-Contained `unpack_sig` (`GolfUnpackSig.lean`)

Drop-in, 100% self-contained, PC-independent, zero-stack-frame replacement `CODE_golf_unpack_sig`
(`123` insns = `492 B`, down from `CODE_load_le_bytes` 11 + `CODE_load_le_15` 43 +
`CODE_divmod_limbs32` 16 + `CODE_unpack_sig` 237 = `307` insns = `1,228 B`, saving `184` insns = **`736 B`**!).

Proves `golfUnpackSig_spec` matching `VfUnpackSigProof.unpackSig_spec` bit-for-bit against
`Codec.decodeSig` with zero external `jal` calls, `st ≤ 40000`, and `cyc ≤ 53000`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfUnpackSig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR2
open ShrincsGolfCandidate.M167_2832.Machine.GolfUnpackSigHelpers

export GolfUnpackSigHelpers (CODE_golf_unpack_sig CODE_golf_unpack_sig_length)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 0: Symbolic Blocks for Phase 2 (`[20..59]`) & Phase 3 (`[60..95]`)
    ============================================================================ -/

private def guP2Init    : List (BitVec 32) := guSlice CODE_golf_unpack_sig 20 3
private def guBatchInit : List (BitVec 32) := guSlice CODE_golf_unpack_sig 23 2
private def guBbPre     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 25 1
private def guBbMid     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 27 3
private def guBbStep    : List (BitVec 32) := guSlice CODE_golf_unpack_sig 30 3
private def guDmlInit   : List (BitVec 32) := guSlice CODE_golf_unpack_sig 33 2
private def guDmlLoop   : List (BitVec 32) := guSlice CODE_golf_unpack_sig 35 8
private def guShrA      : List (BitVec 32) := guSlice CODE_golf_unpack_sig 43 1
private def guShrB      : List (BitVec 32) := guSlice CODE_golf_unpack_sig 44 2
private def guShrC      : List (BitVec 32) := guSlice CODE_golf_unpack_sig 46 1
private def guUdPre     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 47 1
private def guUdMid     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 49 5
private def guUdCtr     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 54 1
private def guUdPost    : List (BitVec 32) := guSlice CODE_golf_unpack_sig 55 2
private def guBatchEnd  : List (BitVec 32) := guSlice CODE_golf_unpack_sig 57 1
private def guCanon     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 58 2
private def guP3Init    : List (BitVec 32) := guSlice CODE_golf_unpack_sig 60 8
private def guR0Head    : List (BitVec 32) := guSlice CODE_golf_unpack_sig 68 3
private def guR0Mid     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 71 8
private def guR0Tail    : List (BitVec 32) := guSlice CODE_golf_unpack_sig 80 6
private def guR1Init    : List (BitVec 32) := guSlice CODE_golf_unpack_sig 86 3
private def guR1Head    : List (BitVec 32) := guSlice CODE_golf_unpack_sig 89 1
private def guR1Tail    : List (BitVec 32) := guSlice CODE_golf_unpack_sig 91 3
private def guP3Ret     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 94 1

shrincs_block guSymP2Init    := symRun {} guP2Init    0x1000#64 6
shrincs_block guSymBatchInit := symRun {} guBatchInit 0x1000#64 4
shrincs_block guSymBbPre     := symRun {} guBbPre     0x1000#64 4
shrincs_block guSymBbMid     := symRun {} guBbMid     0x1000#64 6
shrincs_block guSymBbStep    := symRun {} guBbStep    0x1000#64 6
shrincs_block guSymDmlInit   := symRun {} guDmlInit   0x1000#64 4
shrincs_block guSymDmlLoop   := symRun {} guDmlLoop   0x1000#64 12
shrincs_block guSymShrA      := symRun {} guShrA      0x1000#64 4
shrincs_block guSymShrB      := symRun {} guShrB      0x1000#64 4
shrincs_block guSymShrC      := symRun {} guShrC      0x1000#64 4
shrincs_block guSymUdPre     := symRun {} guUdPre     0x1000#64 4
shrincs_block guSymUdMid     := symRun {} guUdMid     0x1000#64 8
shrincs_block guSymUdCtr     := symRun {} guUdCtr     0x1000#64 4
shrincs_block guSymUdPost    := symRun {} guUdPost    0x1000#64 4
shrincs_block guSymBatchEnd  := symRun {} guBatchEnd  0x1000#64 4
shrincs_block guSymCanon     := symRun {} guCanon     0x1000#64 4
shrincs_block guSymP3Init    := symRun {} guP3Init    0x1000#64 12
shrincs_block guSymR0Head    := symRun {} guR0Head    0x1000#64 6
shrincs_block guSymR0Mid     := symRun {} guR0Mid     0x1000#64 12
shrincs_block guSymR0Tail    := symRun {} guR0Tail    0x1000#64 10
shrincs_block guSymR1Init    := symRun {} guR1Init    0x1000#64 6
shrincs_block guSymR1Head    := symRun {} guR1Head    0x1000#64 4
shrincs_block guSymR1Tail    := symRun {} guR1Tail    0x1000#64 6
shrincs_block guSymP3Ret     := symRun {} guP3Ret     0x1000#64 4

private theorem guIndepP2Init    : allPcIndep guP2Init    = true := rfl
private theorem guIndepBatchInit : allPcIndep guBatchInit = true := rfl
private theorem guIndepBbPre     : allPcIndep guBbPre     = true := rfl
private theorem guIndepBbMid     : allPcIndep guBbMid     = true := rfl
private theorem guIndepBbStep    : allPcIndep guBbStep    = true := rfl
private theorem guIndepDmlInit   : allPcIndep guDmlInit   = true := rfl
private theorem guIndepDmlLoop   : allPcIndep guDmlLoop   = true := rfl
private theorem guIndepShrA      : allPcIndep guShrA      = true := rfl
private theorem guIndepShrB      : allPcIndep guShrB      = true := rfl
private theorem guIndepShrC      : allPcIndep guShrC      = true := rfl
private theorem guIndepUdPre     : allPcIndep guUdPre     = true := rfl
private theorem guIndepUdMid     : allPcIndep guUdMid     = true := rfl
private theorem guIndepUdCtr     : allPcIndep guUdCtr     = true := rfl
private theorem guIndepUdPost    : allPcIndep guUdPost    = true := rfl
private theorem guIndepBatchEnd  : allPcIndep guBatchEnd  = true := rfl
private theorem guIndepCanon     : allPcIndep guCanon     = true := rfl
private theorem guIndepP3Init    : allPcIndep guP3Init    = true := rfl
private theorem guIndepR0Head    : allPcIndep guR0Head    = true := rfl
private theorem guIndepR0Mid     : allPcIndep guR0Mid     = true := rfl
private theorem guIndepR0Tail    : allPcIndep guR0Tail    = true := rfl
private theorem guIndepR1Init    : allPcIndep guR1Init    = true := rfl
private theorem guIndepR1Head    : allPcIndep guR1Head    = true := rfl
private theorem guIndepR1Tail    : allPcIndep guR1Tail    = true := rfl
private theorem guIndepP3Ret     : allPcIndep guP3Ret     = true := rfl

private theorem guMemP2Init    : guSymP2Init.res.st.mem    = [] := rfl
private theorem guMemBatchInit : guSymBatchInit.res.st.mem = [] := rfl
private theorem guMemBbPre     : guSymBbPre.res.st.mem     = [] := rfl
private theorem guMemBbMid     : guSymBbMid.res.st.mem     = [] := rfl
private theorem guMemBbStep    : guSymBbStep.res.st.mem    = [] := rfl
private theorem guMemDmlInit   : guSymDmlInit.res.st.mem   = [] := rfl
private theorem guMemShrA      : guSymShrA.res.st.mem      = [] := rfl
private theorem guMemShrB      : guSymShrB.res.st.mem      = [] := rfl
private theorem guMemShrC      : guSymShrC.res.st.mem      = [] := rfl
private theorem guMemUdPre     : guSymUdPre.res.st.mem     = [] := rfl
private theorem guMemUdPost    : guSymUdPost.res.st.mem    = [] := rfl
private theorem guMemBatchEnd  : guSymBatchEnd.res.st.mem  = [] := rfl
private theorem guMemCanon     : guSymCanon.res.st.mem     = [] := rfl
private theorem guMemR0Head    : guSymR0Head.res.st.mem    = [] := rfl
private theorem guMemR0Mid     : guSymR0Mid.res.st.mem     = [] := rfl
private theorem guMemR1Init    : guSymR1Init.res.st.mem    = [] := rfl
private theorem guMemR1Head    : guSymR1Head.res.st.mem    = [] := rfl
private theorem guMemR1Tail    : guSymR1Tail.res.st.mem    = [] := rfl
private theorem guMemP3Ret     : guSymP3Ret.res.st.mem     = [] := rfl

private theorem gu_jal_26 : CODE_golf_unpack_sig[26]? = some 0x164000ef#32 := by decide
private theorem gu_jal_48 : CODE_golf_unpack_sig[48]? = some 0x10c000ef#32 := by decide
private theorem gu_jal_79 : CODE_golf_unpack_sig[79]? = some 0x04400f6f#32 := by decide
private theorem gu_jal_90 : CODE_golf_unpack_sig[90]? = some 0x01800f6f#32 := by decide
private theorem gu_jr_95  : CODE_golf_unpack_sig[95]? = some 0x000f8067#32 := by decide

/-! ### Small Address & Pure Arithmetic Helpers -/

private theorem gu_digAddr_eq (j : Nat) (hj : j < 181) :
    (0x1848#64 + guKOff j) + 8#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j) := by
  unfold guKOff
  by_cases h10 : j < 10
  · have hsub : BitVec.ofNat 64 (8 * j) - 80#64 = BitVec.ofNat 64 (2 ^ 64 - (80 - 8 * j)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hsub]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
  · have hsub : BitVec.ofNat 64 (8 * j) - 80#64 = BitVec.ofNat 64 (8 * j - 80) := by
      rw [show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, bv_ofNat_sub (by omega) (by omega)]
    rw [hsub]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega

private theorem gu_ctrAddr_eq (j : Nat) (hj : j < 10) :
    (0x1848#64 + guKOff j) + 0xfffffffffffff878#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * j) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem guWalkBatches_mono : ∀ fuel k P nb sm nbE smE endK endM ok,
    guWalkBatches fuel k P nb sm = (nbE, smE, endK, endM, ok) → nb ≤ nbE ∧ sm ≤ smE := by
  intro fuel
  induction fuel with
  | zero =>
    intro k P nb sm nbE smE endK endM ok h
    simp only [guWalkBatches, Prod.mk.injEq] at h
    omega
  | succ f ih =>
    intro k P nb sm nbE smE endK endM ok h
    unfold guWalkBatches at h
    by_cases hk : k < 181
    · rw [if_pos hk] at h; dsimp only at h
      split_ifs at h with hok hk'
      · simp only [Prod.mk.injEq] at h; omega
      · obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ h; omega
      · simp only [Prod.mk.injEq] at h; omega
    · rw [if_neg hk] at h; simp only [Prod.mk.injEq] at h; omega

private theorem smallRadList_drop_cons (j : Nat) (hj : j < 181) :
    smallRadList.drop j = guRadFast j :: smallRadList.drop (j + 1) := by
  have hlt : j < smallRadList.length := by rw [smallRadList_length]; unfold SMALL_DIGITS; omega
  rw [List.drop_eq_getElem_cons hlt, ← guRadFast_eq_smallRadList j hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

private theorem smallDig_getD_eq_div_mod (v j : Nat) (hj : j < 181) :
    (FracCodec.decode smallRadList v).getD j 0 =
      (v / (smallRadList.take j).prod) % guRadFast j := by
  have hdecLen : ∀ (rs : List Nat) (x : Nat), (FracCodec.decode rs x).length = rs.length := by
    intro rs; induction rs with
    | nil => intro _; rfl
    | cons r rs ih => intro x; simp [FracCodec.decode_cons, ih]
  have hsplit : smallRadList = smallRadList.take j ++ smallRadList.drop j := (List.take_append_drop j smallRadList).symm
  have hlen : (FracCodec.decode (smallRadList.take j) v).length = j := by
    rw [hdecLen, List.length_take, smallRadList_length]; unfold SMALL_DIGITS; omega
  conv_lhs => rw [hsplit, decode_append]
  have hget := decode_getD_append_right (FracCodec.decode (smallRadList.take j) v)
    (FracCodec.decode (smallRadList.drop j) (v / (smallRadList.take j).prod)) 0
  rw [hlen, Nat.add_zero] at hget
  rw [hget, smallRadList_drop_cons j hj, FracCodec.decode_cons]
  rfl

private theorem take_prod_succ (j : Nat) (hj : j < 181) :
    (smallRadList.take (j + 1)).prod = (smallRadList.take j).prod * guRadFast j := by
  have h1 := take_prod_extend j (j + 1) (by omega) (by omega)
  rw [h1, show j + 1 - j = 1 by omega, smallRadList_drop_cons j hj]
  simp

private theorem take_drop_prod_cons (j k' : Nat) (hjk : j < k') (hk' : k' ≤ 181) :
    ((smallRadList.drop j).take (k' - j)).prod =
      guRadFast j * ((smallRadList.drop (j + 1)).take (k' - (j + 1))).prod := by
  rw [show k' - j = (k' - (j + 1)) + 1 by omega, smallRadList_drop_cons j (by omega),
    List.take_succ_cons, List.prod_cons]

/-! ============================================================================
    SECTION 1: Phase 2 (`[20..59]`): Greedy `< 2^32` Batching + `divmod` + Unpack
    ============================================================================ -/

/-! ### 1.1 `build_batch` (`[25..32]`) -/

private theorem gu_build_batch_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0) :
    ∀ (fuel j D : Nat), j + fuel = 181 → 0 < D → D < 2 ^ 32 → j < 181 →
      ∀ (s : MachineState),
        s.pc = base + BitVec.ofNat 64 (4 * 25) →
        RodataAt s →
        s.getReg .x11 = guKOff 181 →
        s.getReg .x12 = BitVec.ofNat 64 D →
        s.getReg .x15 = 0x1000000#64 →
        s.getReg .x30 = guKOff j →
        let res := guExtendFast fuel j D
        ∃ t : MachineState, ∃ st cyc : Nat,
          st ≤ 16 * (res.1 - j) + 13 ∧
          cyc ≤ 19 * (res.1 - j) + 16 ∧
          Steps image s st cyc t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 33) ∧
          t.getReg .x12 = BitVec.ofNat 64 res.2 ∧
          t.getReg .x30 = guKOff res.1 ∧
          RegsPreserved [.x1, .x5, .x6, .x12, .x28, .x30] s t ∧
          (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro j D h _ _ hj; omega
  | succ f ih =>
    intro j D hjf hD0 hD32 hj s hpc hro ha1 ha2 ha5 ht5
    have hrad := guRadFast_bounds j hj
    have hprod_lt64 : D * guRadFast j < 2 ^ 64 := by
      have : 2 ^ 32 * 2 ^ 22 < 2 ^ 64 := by decide
      nlinarith
    -- `[25]`: addi t0, t5, 0
    have hstP := symRun_reloc guSymBbPre guIndepBbPre
      (by simpa [guBbPre, guSlice] using CodeAt.sub hcode 25 1 (by decide)) s hpc
      (by simp [Result.obligs, guSymBbPre.res, Oblig.all])
    set u1 := guSymBbPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x5] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemBbPre s _
    -- `[26]`: jal ra, get_rad
    obtain ⟨u2, stG, hstG_le, hstG, hu2pc, hu2_6, hregG, hmemG⟩ :=
      gu_call_get_rad hcode hbase4 26 0x164000ef#32 0x164#21 (by decide) gu_jal_26 rfl (by decide)
        j hj u1
        (by simp only [hu1, SymState.toState_pc, guSymBbPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (rodataAt_of_memEq hro hmemP)
        (by simp only [hu1, SymState.toState_getReg, guSymBbPre.res, RegFile.get, E.eval, BinOp.eval, ht5, BitVec.add_zero])
        ((hregP .x15 (by decide)).trans ha5)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (hmemG a).trans (hmemP a)
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 D := (hregG .x12 (by decide)).trans ((hregP .x12 (by decide)).trans ha2)
    -- `[27..29]`: mul t1, a2, t1; srli t3, t1, 32; bne t3, zero, -> [33]
    have hstM := symRun_reloc guSymBbMid guIndepBbMid
      (by simpa [guBbMid, guSlice] using CodeAt.sub hcode 27 3 (by decide)) u2 hu2pc
      (by simp [Result.obligs, guSymBbMid.res, Oblig.all])
    set u3 := guSymBbMid.res.st.toState u2 _ with hu3
    have hregM : RegsPreserved [.x6, .x28] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemM : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil guMemBbMid u2 _
    have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => (hmemM a).trans (hmem2 a)
    have hmul : BitVec.ofNat 64 D * BitVec.ofNat 64 (guRadFast j) = BitVec.ofNat 64 (D * guRadFast j) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (lt_trans hD32 (by decide)), Nat.mod_eq_of_lt (lt_trans hrad.2 (by decide))]
    have hshr : BitVec.ofNat 64 (D * guRadFast j) >>> ((32#64 : Word).toNat % 64) =
        BitVec.ofNat 64 (D * guRadFast j / 2 ^ 32) := by
      rw [show (32#64 : Word).toNat % 64 = 32 from rfl]
      exact bv_shr_ofNat_eq (D * guRadFast j) 32 hprod_lt64
    have hreg3 : RegsPreserved [.x1, .x5, .x6, .x12, .x28, .x30] s u3 :=
      (hregP.mono (by decide)).trans
        ((hregG.mono (by decide)).trans (hregM.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    have hdiv_lt64 : D * guRadFast j / 2 ^ 32 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hprod_lt64
    by_cases hlt : D * guRadFast j < 2 ^ 32
    · -- Fits in 32 bits: `t3 = 0`, fall through to `[30..32]`
      have hdiv0 : D * guRadFast j / 2 ^ 32 = 0 := Nat.div_eq_of_lt hlt
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 30) := by
        simp only [hu3, SymState.toState_pc, guSymBbMid.res, E.eval, BinOp.eval, CmpOp.eval,
          hu2_12, hu2_6, hmul, hshr, hdiv0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hu3_6 : u3.getReg .x6 = BitVec.ofNat 64 (D * guRadFast j) := by
        simp only [hu3, SymState.toState_getReg, guSymBbMid.res, RegFile.get, E.eval, BinOp.eval,
          hu2_12, hu2_6, hmul]
      have hu3_11 : u3.getReg .x11 = guKOff 181 := (hreg3 .x11 (by decide)).trans ha1
      have hu3_30 : u3.getReg .x30 = guKOff j := (hregM .x30 (by decide)).trans ((hregG .x30 (by decide)).trans ((hregP .x30 (by decide)).trans ht5))
      have hstS := symRun_reloc guSymBbStep guIndepBbStep
        (by simpa [guBbStep, guSlice] using CodeAt.sub hcode 30 3 (by decide)) u3 hu3pc
        (by simp [Result.obligs, guSymBbStep.res, Oblig.all])
      set u4 := guSymBbStep.res.st.toState u3 _ with hu4
      have hregS : RegsPreserved [.x12, .x30] u3 u4 := SymState.regsPreserved (by decide) u3 _
      have hmemS : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil guMemBbStep u3 _
      have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => (hmemS a).trans (hmem3 a)
      have hreg4 : RegsPreserved [.x1, .x5, .x6, .x12, .x28, .x30] s u4 :=
        hreg3.trans (hregS.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hu4_12 : u4.getReg .x12 = BitVec.ofNat 64 (D * guRadFast j) := by
        simp only [hu4, SymState.toState_getReg, guSymBbStep.res, RegFile.get, E.eval, BinOp.eval, hu3_6, BitVec.add_zero]
      have hu4_30 : u4.getReg .x30 = guKOff (j + 1) := by
        simp only [hu4, SymState.toState_getReg, guSymBbStep.res, RegFile.get, E.eval, BinOp.eval, hu3_30, guKOff_add8]
      have hres_eq : guExtendFast (f + 1) j D = guExtendFast f (j + 1) (D * guRadFast j) := by
        conv_lhs => unfold guExtendFast; rw [if_pos hj]; dsimp only; rw [if_pos hlt]
      by_cases hf0 : f = 0
      · subst hf0
        have hj180 : j + 1 = 181 := by omega
        have hsltF : (guKOff (j + 1)).slt (guKOff 181) = false := by
          rw [guKOff_slt (j + 1) 181 (by omega) (by decide), decide_eq_false (by omega)]
        have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 33) := by
          simp only [hu4, SymState.toState_pc, guSymBbStep.res, E.eval, BinOp.eval, CmpOp.eval,
            hu3_30, hu3_11, guKOff_add8, hsltF, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hres181 : guExtendFast 1 j D = (j + 1, D * guRadFast j) := by
          rw [hres_eq]; rfl
        refine ⟨u4, 1 + stG + 3 + 3, 1 + stG + 6 + 3,
          by simp only [hres181]; omega, by simp only [hres181]; omega,
          Steps.of_eq (hstP.trans (hstG.trans (hstM.trans hstS)))
            (by rw [show guSymBbPre.res.steps = 1 from rfl, show guSymBbMid.res.steps = 3 from rfl,
                    show guSymBbStep.res.steps = 3 from rfl]; omega)
            (by rw [show guSymBbPre.res.cycles = 1 from rfl, show guSymBbMid.res.cycles = 6 from rfl,
                    show guSymBbStep.res.cycles = 3 from rfl]; omega),
          hu4pc, by simp only [hres181]; exact hu4_12, by simp only [hres181]; exact hu4_30,
          hreg4, hmem4⟩
      · have hj1lt : j + 1 < 181 := by omega
        have hsltT : (guKOff (j + 1)).slt (guKOff 181) = true := by
          rw [guKOff_slt (j + 1) 181 (by omega) (by decide), decide_eq_true hj1lt]
        have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 25) := by
          simp only [hu4, SymState.toState_pc, guSymBbStep.res, E.eval, BinOp.eval, CmpOp.eval,
            hu3_30, hu3_11, guKOff_add8, hsltT, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, ht12, ht30, hregT, hmemT⟩ :=
          ih (j + 1) (D * guRadFast j) (by omega) (Nat.mul_pos hD0 hrad.1) hlt hj1lt u4 hu4pc
            (rodataAt_of_memEq hro hmem4) ((hreg4 .x11 (by decide)).trans ha1) hu4_12
            ((hreg4 .x15 (by decide)).trans ha5) hu4_30
        have hge : j + 1 ≤ (guExtendFast f (j + 1) (D * guRadFast j)).1 :=
          (guExtendFast_prod f (j + 1) (D * guRadFast j) (by omega)).1
        refine ⟨t, 1 + stG + 3 + 3 + stT, 1 + stG + 6 + 3 + cycT,
          by rw [hres_eq]; omega, by rw [hres_eq]; omega,
          Steps.of_eq (hstP.trans (hstG.trans (hstM.trans (hstS.trans hstT))))
            (by rw [show guSymBbPre.res.steps = 1 from rfl, show guSymBbMid.res.steps = 3 from rfl,
                    show guSymBbStep.res.steps = 3 from rfl]; omega)
            (by rw [show guSymBbPre.res.cycles = 1 from rfl, show guSymBbMid.res.cycles = 6 from rfl,
                    show guSymBbStep.res.cycles = 3 from rfl]; omega),
          htpc, by rw [hres_eq]; exact ht12, by rw [hres_eq]; exact ht30,
          hreg4.trans hregT (fun _ h => h) (fun _ h => h),
          fun a => (hmemT a).trans (hmem4 a)⟩
    · -- Overflow `D * guRadFast j ≥ 2^32`: `t3 ≠ 0`, branch directly to `[33]`
      have hdiv_ne : (BitVec.ofNat 64 (D * guRadFast j / 2 ^ 32) != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h
        have h1 := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt hdiv_lt64, show (0#64 : Word).toNat = 0 from rfl] at h1
        have : 1 ≤ D * guRadFast j / 2 ^ 32 := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 32)).mpr (by omega)
        omega
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 33) := by
        simp only [hu3, SymState.toState_pc, guSymBbMid.res, E.eval, BinOp.eval, CmpOp.eval,
          hu2_12, hu2_6, hmul, hshr, hdiv_ne, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hres_eq : guExtendFast (f + 1) j D = (j, D) := by
        unfold guExtendFast; rw [if_pos hj]; dsimp only; rw [if_neg hlt]
      refine ⟨u3, 1 + stG + 3, 1 + stG + 6,
        by rw [hres_eq]; omega, by rw [hres_eq]; omega,
        Steps.of_eq (hstP.trans (hstG.trans hstM))
          (by rw [show guSymBbPre.res.steps = 1 from rfl, show guSymBbMid.res.steps = 3 from rfl]; omega)
          (by rw [show guSymBbPre.res.cycles = 1 from rfl, show guSymBbMid.res.cycles = 6 from rfl]; omega),
        hu3pc,
        by rw [hres_eq]; exact (hregM .x12 (by decide)).trans hu2_12,
        by rw [hres_eq]; exact (hregM .x30 (by decide)).trans ((hregG .x30 (by decide)).trans ((hregP .x30 (by decide)).trans ht5)),
        hreg3, hmem3⟩

/-! ### 1.2 Inlined `divmod_limbs32` Loop (`[35..42]`) on `ADDR_NARR` (`0x2000`) -/

private theorem gu_dml_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig)
    (n N D : Nat) (hn42 : n ≤ 42) (hD0 : 0 < D) (hD32 : D < 2 ^ 32) :
    ∀ (i : Nat), i < n → ∀ (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 35) →
      s.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (8 * i) →
      s.getReg .x7 = BitVec.ofNat 64 ((N / 2 ^ (32 * (i + 1))) % D) →
      s.getReg .x12 = BitVec.ofNat 64 D →
      s.getReg .x16 = ADDR_NARR →
      (∀ j ≤ i, s.getMem (ADDR_NARR + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 ((N / 2 ^ (32 * j)) % 2 ^ 32)) →
      (∀ j, i < j → j < n → s.getMem (ADDR_NARR + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32)) →
      ∃ t : MachineState,
        Steps image s (8 * (i + 1)) (14 * (i + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 43) ∧
        t.getReg .x7 = BitVec.ofNat 64 (N % D) ∧
        t.getReg .x29 = BitVec.ofNat 64 ((N / D) % 2 ^ 32) ∧
        (∀ j < n, t.getMem (ADDR_NARR + BitVec.ofNat 64 (8 * j)) =
          BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32)) ∧
        RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
        MemEqOutside [(0x2000, 0x2000 + 8 * (i + 1))] s t := by
  intro i
  induction i with
  | zero =>
    intro _hi s hpc hx5 hx7 hx12 hx16 hlo hhi
    have haddr0 : ADDR_NARR + BitVec.ofNat 64 (8 * 0) = ADDR_NARR := by simp [BitVec.add_zero]
    have hstL := symRun_reloc guSymDmlLoop guIndepDmlLoop
      (by simpa [guDmlLoop, guSlice] using CodeAt.sub hcode 35 8 (by decide)) s hpc
      (by simp only [Result.obligs, guSymDmlLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hx5, haddr0, BitVec.add_zero, and_true]; decide)
    set t := guSymDmlLoop.res.st.toState s _ with ht
    have hregL : RegsPreserved [.x5, .x7, .x28, .x29] s t := SymState.regsPreserved (by decide) s _
    have hlimb0 : s.getMem ADDR_NARR = BitVec.ofNat 64 (N % 2 ^ 32) := by
      have h := hlo 0 le_rfl; simpa [haddr0] using h
    have hrem : (N / 2 ^ 32) % D < D := Nat.mod_lt _ hD0
    have hcur_eq : (BitVec.ofNat 64 ((N / 2 ^ 32) % D) <<< 32) ||| BitVec.ofNat 64 (N % 2 ^ 32) =
        BitVec.ofNat 64 (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) := by
      rw [BitVec.or_comm]
      have h1 := bv_or_shift_eq_add (a := N % 2 ^ 32) (b := (N / 2 ^ 32) % D) (k := 32)
        (Nat.mod_lt _ (by decide)) (by decide)
        (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_trans hrem hD32) (by positivity)) (by decide))
      simpa [Nat.add_comm] using h1
    have hcur_lt64 : ((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32 < 2 ^ 64 := by
      have h1 : ((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32 < D * 2 ^ 32 := by
        have hle : ((N / 2 ^ 32) % D) + 1 ≤ D := hrem
        have hlt : N % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        nlinarith
      exact lt_trans h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hD32 (by positivity)) (by decide))
    have hN_split : N = ((N / 2 ^ 32) / D * 2 ^ 32) * D + (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) := by
      have h1 := Nat.div_add_mod N (2 ^ 32); have h2 := Nat.div_add_mod (N / 2 ^ 32) D; nlinarith
    have hdiv0 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D = (N / D) % 2 ^ 32 := by
      have hq : N / D = (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D + (N / 2 ^ 32) / D * 2 ^ 32 := by
        conv_lhs => rw [hN_split, Nat.add_comm]; rw [Nat.add_mul_div_right _ _ hD0]
      have hlt32 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D < 2 ^ 32 := by
        apply (Nat.div_lt_iff_lt_mul hD0).mpr
        have hle : ((N / 2 ^ 32) % D) + 1 ≤ D := hrem
        have hlt : N % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        nlinarith
      rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]
    have hrem0 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) % D = N % D := by
      conv_rhs => rw [hN_split, Nat.add_comm]; rw [Nat.add_mul_mod_self_right]
    have hmem_out : MemEqOutside [(0x2000, 0x2008)] s t := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [ht, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [guSymDmlLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx5, haddr0, BitVec.add_zero] at h1
        change a.toNat = 0x2000 at h1; omega)]
    refine ⟨t, Steps.of_eq hstL
        (by rw [show guSymDmlLoop.res.steps = 8 from rfl])
        (by rw [show guSymDmlLoop.res.cycles = 14 from rfl]),
      by simp only [ht, SymState.toState_pc, guSymDmlLoop.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx16, haddr0]
         rw [show (!BitVec.ult (ADDR_NARR + 18446744073709551608#64) ADDR_NARR) = false by decide]
         simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, guSymDmlLoop.res, RegFile.get, E.eval, BinOp.eval,
           hx5, hx7, hx12, haddr0, BitVec.add_zero, hlimb0, show (32#64 : Word).toNat % 64 = 32 from rfl,
           show 32 * (0 + 1) = 32 from rfl, hcur_eq, rv64_remu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)),
           hrem0],
      by simp only [ht, SymState.toState_getReg, guSymDmlLoop.res, RegFile.get, E.eval, BinOp.eval,
           hx5, hx7, hx12, haddr0, BitVec.add_zero, hlimb0, show (32#64 : Word).toNat % 64 = 32 from rfl,
           show 32 * (0 + 1) = 32 from rfl, hcur_eq, rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)),
           hdiv0],
      fun j hj => by
        by_cases hj0 : j = 0
        · subst hj0
          simp only [ht, SymState.toState_getMem, guSymDmlLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hx5, hx7, hx12, haddr0, BitVec.add_zero, hlimb0, show (32#64 : Word).toNat % 64 = 32 from rfl,
            show 32 * (0 + 1) = 32 from rfl, ↓reduceIte, hcur_eq,
            rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hdiv0, Nat.mul_zero, pow_zero, Nat.div_one]
        · have ha : (ADDR_NARR + BitVec.ofNat 64 (8 * j)).toNat = 0x2000 + 8 * j := by
            rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_out _ (by intro r hr; simp at hr; subst hr; omega)]
          exact hhi j (by omega) hj,
      hregL, hmem_out⟩
  | succ i ih =>
    intro hi s hpc hx5 hx7 hx12 hx16 hlo hhi
    set addrI := ADDR_NARR + BitVec.ofNat 64 (8 * (i + 1)) with haddrI
    have haddrI_toNat : addrI.toNat = 0x2000 + 8 * (i + 1) := by
      rw [haddrI, BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hstL := symRun_reloc guSymDmlLoop guIndepDmlLoop
      (by simpa [guDmlLoop, guSlice] using CodeAt.sub hcode 35 8 (by decide)) s hpc
      (by simp only [Result.obligs, guSymDmlLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hx5, ← haddrI, BitVec.add_zero, and_true]
          exact accessValid_of_nat _ 8 (by rw [haddrI_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddrI_toNat]; omega))
    set u := guSymDmlLoop.res.st.toState s _ with hu
    have hregL : RegsPreserved [.x5, .x7, .x28, .x29] s u := SymState.regsPreserved (by decide) s _
    have hdec : addrI + 18446744073709551608#64 = ADDR_NARR + BitVec.ofNat 64 (8 * i) := by
      rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
        bv_add_neg_imm (by rw [haddrI_toNat]; omega), haddrI_toNat]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hgeu : (!BitVec.ult (ADDR_NARR + BitVec.ofNat 64 (8 * i)) ADDR_NARR) = true := by
      have ha : (ADDR_NARR + BitVec.ofNat 64 (8 * i)).toNat = 0x2000 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      simp only [BitVec.ult, ha, show ADDR_NARR.toNat = 0x2000 from rfl,
        decide_eq_false (by omega : ¬(0x2000 + 8 * i < 0x2000)), Bool.not_false]
    have hM_def : N / 2 ^ (32 * (i + 1)) = (N / 2 ^ (32 * (i + 2))) * 2 ^ 32 + (N / 2 ^ (32 * (i + 1))) % 2 ^ 32 := by
      have h1 := Nat.div_add_mod (N / 2 ^ (32 * (i + 1))) (2 ^ 32)
      rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * (i + 1) + 32 = 32 * (i + 2) by omega] at h1; linarith
    set M := N / 2 ^ (32 * (i + 1))
    set Mhi := N / 2 ^ (32 * (i + 2))
    have hrem : Mhi % D < D := Nat.mod_lt _ hD0
    have hlimbI : s.getMem addrI = BitVec.ofNat 64 (M % 2 ^ 32) := hlo (i + 1) le_rfl
    have hcur_eq : (BitVec.ofNat 64 (Mhi % D) <<< 32) ||| BitVec.ofNat 64 (M % 2 ^ 32) =
        BitVec.ofNat 64 ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) := by
      rw [BitVec.or_comm]
      have h1 := bv_or_shift_eq_add (a := M % 2 ^ 32) (b := Mhi % D) (k := 32)
        (Nat.mod_lt _ (by decide)) (by decide)
        (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_trans hrem hD32) (by positivity)) (by decide))
      simpa [Nat.add_comm] using h1
    have hcur_lt64 : (Mhi % D) * 2 ^ 32 + M % 2 ^ 32 < 2 ^ 64 := by
      have h1 : (Mhi % D) * 2 ^ 32 + M % 2 ^ 32 < D * 2 ^ 32 := by
        have hle : Mhi % D + 1 ≤ D := hrem; have hlt : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide); nlinarith
      exact lt_trans h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hD32 (by positivity)) (by decide))
    have hM_split : M = (Mhi / D * 2 ^ 32) * D + ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) := by
      have h2 := Nat.div_add_mod Mhi D; nlinarith
    have hdivI : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D = ((N / D) / 2 ^ (32 * (i + 1))) % 2 ^ 32 := by
      have hMD : M / D = (N / D) / 2 ^ (32 * (i + 1)) := by
        dsimp only [M]; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
      rw [← hMD]
      have hq : M / D = ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D + Mhi / D * 2 ^ 32 := by
        conv_lhs => rw [hM_split, Nat.add_comm]; rw [Nat.add_mul_div_right _ _ hD0]
      have hlt32 : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D < 2 ^ 32 := by
        apply (Nat.div_lt_iff_lt_mul hD0).mpr
        have hle : Mhi % D + 1 ≤ D := hrem; have hlt : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide); nlinarith
      rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]
    have hremI : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) % D = M % D := by
      conv_rhs => rw [hM_split, Nat.add_comm]; rw [Nat.add_mul_mod_self_right]
    have hmem_su : MemEqOutside [(0x2000 + 8 * (i + 1), 0x2000 + 8 * (i + 2))] s u := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [guSymDmlLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx5, ← haddrI, BitVec.add_zero] at h1
        rw [haddrI_toNat] at h1; omega)]
    obtain ⟨t, hstT, htpc, ht7, ht29, hmemQ, hregT, hmemUT⟩ :=
      ih (by omega) u
        (by simp only [hu, SymState.toState_pc, guSymDmlLoop.res, E.eval, BinOp.eval, CmpOp.eval,
              hx5, hx16, ← haddrI, hdec, hgeu, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu, SymState.toState_getReg, guSymDmlLoop.res, RegFile.get, E.eval, BinOp.eval,
              hx5, ← haddrI, hdec])
        (by simp only [hu, SymState.toState_getReg, guSymDmlLoop.res, RegFile.get, E.eval, BinOp.eval,
              hx5, hx7, hx12, ← haddrI, BitVec.add_zero, hlimbI, show (32#64 : Word).toNat % 64 = 32 from rfl,
              hcur_eq, rv64_remu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hremI])
        ((hregL .x12 (by decide)).trans hx12)
        ((hregL .x16 (by decide)).trans hx16)
        (fun j hj => by
          have ha : (ADDR_NARR + BitVec.ofNat 64 (8 * j)).toNat = 0x2000 + 8 * j := by
            rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_su _ (by intro r hr; simp at hr; subst hr; omega)]; exact hlo j (by omega))
        (fun j hj1 hj2 => by
          by_cases hjeq : j = i + 1
          · subst hjeq
            simp only [hu, SymState.toState_getMem, guSymDmlLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hx5, hx7, hx12, ← haddrI, BitVec.add_zero, hlimbI, show (32#64 : Word).toNat % 64 = 32 from rfl,
              ↓reduceIte, hcur_eq, rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hdivI]
          · have ha : (ADDR_NARR + BitVec.ofNat 64 (8 * j)).toNat = 0x2000 + 8 * j := by
              rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
            rw [hmem_su _ (by intro r hr; simp at hr; subst hr; omega)]; exact hhi j (by omega) hj2)
    refine ⟨t, Steps.of_eq (hstL.trans hstT)
        (by rw [show guSymDmlLoop.res.steps = 8 from rfl]; omega)
        (by rw [show guSymDmlLoop.res.cycles = 14 from rfl]; omega),
      htpc, ht7, ht29, hmemQ,
      hregL.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemUT a (by intro r hr; simp at hr; subst hr; omega),
            hmem_su a (by intro r hr; simp at hr; subst hr; omega)]⟩

private theorem gu_dml_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig)
    (n N D : Nat) (hn1 : 1 ≤ n) (hn42 : n ≤ 42) (hD0 : 0 < D) (hD32 : D < 2 ^ 32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 33))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 D)
    (ha3 : s.getReg .x13 = ADDR_NARR + BitVec.ofNat 64 (8 * (n - 1)))
    (ha6 : s.getReg .x16 = ADDR_NARR)
    (hlim : GuLimbsAt s n N) :
    ∃ t : MachineState,
      Steps image s (2 + 8 * n) (2 + 14 * n) t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 43) ∧
      t.getReg .x7 = BitVec.ofNat 64 (N % D) ∧
      t.getReg .x29 = BitVec.ofNat 64 ((N / D) % 2 ^ 32) ∧
      GuLimbsAt t n (N / D) ∧
      RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x2000, 0x2000 + 8 * n)] s t := by
  have hstI := symRun_reloc guSymDmlInit guIndepDmlInit
    (by simpa [guDmlInit, guSlice] using CodeAt.sub hcode 33 2 (by decide)) s hpc
    (by simp [Result.obligs, guSymDmlInit.res, Oblig.all])
  set u1 := guSymDmlInit.res.st.toState s _ with hu1
  have hregI : RegsPreserved [.x5, .x7] s u1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemDmlInit s _
  have htop0 : (N / 2 ^ (32 * ((n - 1) + 1))) % D = 0 := by
    rw [show (n - 1) + 1 = n by omega, Nat.div_eq_of_lt hlim.1, Nat.zero_mod]
  obtain ⟨t, hstL, htpc, ht7, ht29, hmemQ, hregL, hmemL⟩ :=
    gu_dml_loop_spec hcode n N D hn42 hD0 hD32 (n - 1) (by omega) u1
      (by simp only [hu1, SymState.toState_pc, guSymDmlInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu1, SymState.toState_getReg, guSymDmlInit.res, RegFile.get, E.eval, BinOp.eval, ha3, BitVec.add_zero])
      (by rw [htop0]; simp [hu1, guSymDmlInit.res, RegFile.get, E.eval])
      ((hregI .x12 (by decide)).trans ha2)
      ((hregI .x16 (by decide)).trans ha6)
      (fun j hj => by rw [hmemI]; exact hlim.2 j (by omega))
      (fun j hj1 hj2 => by omega)
  have hdivLt : N / D < 2 ^ (32 * n) := lt_of_le_of_lt (Nat.div_le_self N D) hlim.1
  refine ⟨t, Steps.of_eq (hstI.trans hstL)
      (by rw [show guSymDmlInit.res.steps = 2 from rfl]; omega)
      (by rw [show guSymDmlInit.res.cycles = 2 from rfl]; omega),
    htpc, ht7, ht29, ⟨hdivLt, hmemQ⟩,
    (hregI.mono (by decide)).trans hregL (fun _ h => h) (fun _ h => h),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemL a (by intro r hr; simp at hr; subst hr; omega), hmemI]⟩

/-! ### 1.3 One-Step Top-Limb Shrink (`[43..46]`) -/

private theorem gu_shrink_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig)
    (n m m' Q : Nat) (hn1 : 1 ≤ n) (hnm : n ≤ m) (hm42 : m ≤ 42)
    (hm'1 : 1 ≤ m') (hmstep : m ≤ m' + 1) (hQlt : Q < 2 ^ (32 * m'))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 43))
    (ha3 : s.getReg .x13 = ADDR_NARR + BitVec.ofNat 64 (8 * (n - 1)))
    (ha6 : s.getReg .x16 = ADDR_NARR)
    (hlim : GuLimbsAt s n Q) :
    ∃ t : MachineState, ∃ n' st : Nat,
      1 ≤ n' ∧ n' ≤ m' ∧ st ≤ 4 ∧ Steps image s st st t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 47) ∧
      t.getReg .x13 = ADDR_NARR + BitVec.ofNat 64 (8 * (n' - 1)) ∧
      GuLimbsAt t n' Q ∧
      RegsPreserved [.x13, .x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstA := symRun_reloc guSymShrA guIndepShrA
    (by simpa [guShrA, guSlice] using CodeAt.sub hcode 43 1 (by decide)) s hpc
    (by simp [Result.obligs, guSymShrA.res, Oblig.all])
  set u1 := guSymShrA.res.st.toState s _ with hu1
  have hregA : RegsPreserved [] s u1 := SymState.regsPreserved (by decide) s _
  have hmemA : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemShrA s _
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    have ha3_eq : s.getReg .x13 = ADDR_NARR := by simpa [BitVec.add_zero] using ha3
    refine ⟨u1, 1, 1, le_rfl, hm'1, by decide,
      Steps.of_eq hstA (by rw [show guSymShrA.res.steps = 1 from rfl]) (by rw [show guSymShrA.res.cycles = 1 from rfl]),
      by simp only [hu1, SymState.toState_pc, guSymShrA.res, E.eval, CmpOp.eval, ha3_eq, ha6, beq_self_eq_true, ↓reduceIte]
         exact bv_reloc_off base _ _ _ rfl,
      by rw [hregA .x13 (by decide), ha3],
      ⟨hlim.1, fun i hi => by rw [hmemA]; exact hlim.2 i hi⟩,
      hregA.mono (by decide), hmemA⟩
  · have hn2 : 2 ≤ n := by omega
    have haddrN : (ADDR_NARR + BitVec.ofNat 64 (8 * (n - 1))).toNat = 0x2000 + 8 * (n - 1) := by
      rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hneq : (ADDR_NARR + BitVec.ofNat 64 (8 * (n - 1)) == ADDR_NARR) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h
      have h1 := congrArg BitVec.toNat h
      rw [haddrN, show ADDR_NARR.toNat = 0x2000 from rfl] at h1; omega
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 44) := by
      simp only [hu1, SymState.toState_pc, guSymShrA.res, E.eval, CmpOp.eval, ha3, ha6, hneq,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hu1_13 : u1.getReg .x13 = ADDR_NARR + BitVec.ofNat 64 (8 * (n - 1)) := (hregA .x13 (by decide)).trans ha3
    have hstB := symRun_reloc guSymShrB guIndepShrB
      (by simpa [guShrB, guSlice] using CodeAt.sub hcode 44 2 (by decide)) u1 hu1pc
      (by simp only [Result.obligs, guSymShrB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hu1_13, BitVec.add_zero, and_true]
          exact accessValid_of_nat _ 8 (by rw [haddrN]; unfold MEMORY_BYTES; omega) (by rw [haddrN]; omega))
    set u2 := guSymShrB.res.st.toState u1 _ with hu2
    have hregB : RegsPreserved [.x28] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hmemB : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil guMemShrB u1 _
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (hmemB a).trans (hmemA a)
    have htopLimb : u1.getMem (ADDR_NARR + BitVec.ofNat 64 (8 * (n - 1))) =
        BitVec.ofNat 64 ((Q / 2 ^ (32 * (n - 1))) % 2 ^ 32) := by
      rw [hmemA]; exact hlim.2 (n - 1) (by omega)
    by_cases htop0 : (Q / 2 ^ (32 * (n - 1))) % 2 ^ 32 = 0
    · -- Top limb is 0: fall through to `[46]` and decrement `a3` by 8
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 46) := by
        simp only [hu2, SymState.toState_pc, guSymShrB.res, E.eval, CmpOp.eval, hu1_13, BitVec.add_zero,
          htopLimb, htop0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hu2_13 : u2.getReg .x13 = ADDR_NARR + BitVec.ofNat 64 (8 * (n - 1)) := (hregB .x13 (by decide)).trans hu1_13
      have hstC := symRun_reloc guSymShrC guIndepShrC
        (by simpa [guShrC, guSlice] using CodeAt.sub hcode 46 1 (by decide)) u2 hu2pc
        (by simp [Result.obligs, guSymShrC.res, Oblig.all])
      set u3 := guSymShrC.res.st.toState u2 _ with hu3
      have hregC : RegsPreserved [.x13] u2 u3 := SymState.regsPreserved (by decide) u2 _
      have hmemC : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil guMemShrC u2 _
      have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => (hmemC a).trans (hmem2 a)
      have hdec : ADDR_NARR + BitVec.ofNat 64 (8 * (n - 1)) + 18446744073709551608#64 =
          ADDR_NARR + BitVec.ofNat 64 (8 * (n - 1 - 1)) := by
        rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
          bv_add_neg_imm (by rw [haddrN]; omega), haddrN]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl,
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
      have hQ_shr : Q < 2 ^ (32 * (n - 1)) := by
        have hq_lt : Q / 2 ^ (32 * (n - 1)) < 2 ^ 32 := by
          apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
          rw [← pow_add, show 32 + 32 * (n - 1) = 32 * n by omega]; exact hlim.1
        have hq0 : Q / 2 ^ (32 * (n - 1)) = 0 := by rw [Nat.mod_eq_of_lt hq_lt] at htop0; exact htop0
        exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hq0
      have hregAll : RegsPreserved [.x13, .x28] s u3 :=
        (hregA.mono (by decide)).trans
          ((hregB.mono (by decide)).trans (hregC.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h)
      refine ⟨u3, n - 1, 4, by omega, by omega, le_rfl,
        Steps.of_eq (hstA.trans (hstB.trans hstC))
          (by rw [show guSymShrA.res.steps = 1 from rfl, show guSymShrB.res.steps = 2 from rfl,
                  show guSymShrC.res.steps = 1 from rfl])
          (by rw [show guSymShrA.res.cycles = 1 from rfl, show guSymShrB.res.cycles = 2 from rfl,
                  show guSymShrC.res.cycles = 1 from rfl]),
        by simp only [hu3, SymState.toState_pc, guSymShrC.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [hu3, SymState.toState_getReg, guSymShrC.res, RegFile.get, E.eval, BinOp.eval, hu2_13, hdec],
        ⟨hQ_shr, fun i hi => by rw [hmem3]; exact hlim.2 i (by omega)⟩,
        hregAll, hmem3⟩
    · -- Top limb is nonzero: branch taken to `[47]` (`n` already `≤ m'`)
      have htop_ne : (BitVec.ofNat 64 ((Q / 2 ^ (32 * (n - 1))) % 2 ^ 32) != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h
        have h1 := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
          show (0#64 : Word).toNat = 0 from rfl] at h1
        exact htop0 h1
      have hn_le_m' : n ≤ m' := by
        have hge1 : 1 ≤ Q / 2 ^ (32 * (n - 1)) :=
          Nat.pos_of_ne_zero fun h0 => htop0 (by rw [h0, Nat.zero_mod])
        have hpow_le : 2 ^ (32 * (n - 1)) ≤ Q := by
          simpa using (Nat.le_div_iff_mul_le (by positivity)).mp hge1
        have hpow_lt : (2 : Nat) ^ (32 * (n - 1)) < 2 ^ (32 * m') := lt_of_le_of_lt hpow_le hQlt
        have hexp : 32 * (n - 1) < 32 * m' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
        omega
      refine ⟨u2, n, 3, hn1, hn_le_m', by decide,
        Steps.of_eq (hstA.trans hstB)
          (by rw [show guSymShrA.res.steps = 1 from rfl, show guSymShrB.res.steps = 2 from rfl])
          (by rw [show guSymShrA.res.cycles = 1 from rfl, show guSymShrB.res.cycles = 2 from rfl]),
        by simp only [hu2, SymState.toState_pc, guSymShrB.res, E.eval, CmpOp.eval, hu1_13, BitVec.add_zero,
             htopLimb, htop_ne, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        by rw [hregB .x13 (by decide), hu1_13],
        ⟨hlim.1, fun i hi => by rw [hmem2]; exact hlim.2 i hi⟩,
        (hregA.mono (by decide)).trans (hregB.mono (by decide)) (fun _ h => h) (fun _ h => h),
        hmem2⟩

/-! ### 1.4 `unpack_digs` (`[47..56]`): Unpack Digits `k .. k'-1` from Remainder `t2` -/

private theorem gu_unpack_digs_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (smallVal k' : Nat) (hk' : k' ≤ 181) :
    let digs := FracCodec.decode smallRadList smallVal
    ∀ (rem j : Nat), j + (rem + 1) = k' →
      ∀ (s : MachineState),
        s.pc = base + BitVec.ofNat 64 (4 * 47) →
        RodataAt s →
        s.getReg .x7 = BitVec.ofNat 64
          ((smallVal / (smallRadList.take j).prod) % ((smallRadList.drop j).take (k' - j)).prod) →
        ((smallRadList.drop j).take (k' - j)).prod < 2 ^ 32 →
        s.getReg .x14 = guKOff j →
        s.getReg .x15 = 0x1000000#64 →
        s.getReg .x17 = 0x1848#64 →
        s.getReg .x30 = guKOff k' →
        GuDigsAt s digs j →
        (∀ l < min 4 j, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (digs.getD l 0)) →
        ∃ t : MachineState, ∃ st cyc : Nat,
          st ≤ 18 * (rem + 1) ∧ cyc ≤ 24 * (rem + 1) ∧
          Steps image s st cyc t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 57) ∧
          t.getReg .x14 = guKOff k' ∧
          GuDigsAt t digs k' ∧
          (∀ l < min 4 k', t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (digs.getD l 0)) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x14, .x28] s t ∧
          MemEqOutside [(0x1070, 0x10c0), (0x1800, 0x1da8)] s t := by
  intro digs rem
  induction rem with
  | zero =>
    intro j hjr s hpc hro ht2 hDlt ha4 ha5 ha7 ht5 hdigs hctrs
    have hj181 : j < 181 := by omega
    have hrad := guRadFast_bounds j hj181
    set Drem := ((smallRadList.drop j).take (k' - j)).prod
    set R := (smallVal / (smallRadList.take j).prod) % Drem
    have hDrem_eq : Drem = guRadFast j := by
      dsimp only [Drem]; rw [take_drop_prod_cons j k' (by omega) hk', show k' - (j + 1) = 0 by omega]; simp
    have hRlt64 : R < 2 ^ 64 := lt_trans (lt_of_lt_of_le (Nat.mod_lt _ (by rw [hDrem_eq]; exact hrad.1)) (le_of_lt hDlt)) (by decide)
    have hR_mod : R % guRadFast j = digs.getD j 0 := by
      dsimp only [R]; rw [hDrem_eq, Nat.mod_mod, smallDig_getD_eq_div_mod smallVal j hj181]
    -- `[47]`: addi t0, a4, 0
    have hstP := symRun_reloc guSymUdPre guIndepUdPre
      (by simpa [guUdPre, guSlice] using CodeAt.sub hcode 47 1 (by decide)) s hpc
      (by simp [Result.obligs, guSymUdPre.res, Oblig.all])
    set u1 := guSymUdPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x5] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemUdPre s _
    -- `[48]`: jal ra, get_rad
    obtain ⟨u2, stG, hstG_le, hstG, hu2pc, hu2_6, hregG, hmemG⟩ :=
      gu_call_get_rad hcode hbase4 48 0x10c000ef#32 0x10c#21 (by decide) gu_jal_48 rfl (by decide)
        j hj181 u1
        (by simp only [hu1, SymState.toState_pc, guSymUdPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (rodataAt_of_memEq hro hmemP)
        (by simp only [hu1, SymState.toState_getReg, guSymUdPre.res, RegFile.get, E.eval, BinOp.eval, ha4, BitVec.add_zero])
        ((hregP .x15 (by decide)).trans ha5)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (hmemG a).trans (hmemP a)
    have hu2_7  : u2.getReg .x7  = BitVec.ofNat 64 R := (hregG .x7 (by decide)).trans ((hregP .x7 (by decide)).trans ht2)
    have hu2_14 : u2.getReg .x14 = guKOff j := (hregG .x14 (by decide)).trans ((hregP .x14 (by decide)).trans ha4)
    have hu2_17 : u2.getReg .x17 = 0x1848#64 := (hregG .x17 (by decide)).trans ((hregP .x17 (by decide)).trans ha7)
    have hu2_30 : u2.getReg .x30 = guKOff k' := (hregG .x30 (by decide)).trans ((hregP .x30 (by decide)).trans ht5)
    have hdigA : (0x1848#64 + guKOff j) + 8#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j) := gu_digAddr_eq j hj181
    have hdigN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)).toNat = 0x1800 + 8 * j := by
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    -- `[49..53]`: remu; divu; add t0; sd 8(t0); bge a4, zero, -> [55]
    have hstM := symRun_reloc guSymUdMid guIndepUdMid
      (by simpa [guUdMid, guSlice] using CodeAt.sub hcode 49 5 (by decide)) u2 hu2pc
      (by simp only [Result.obligs, guSymUdMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hu2_14, hu2_17, hdigA, and_true]
          exact accessValid_of_nat _ 8 (by rw [hdigN]; unfold MEMORY_BYTES; omega) (by rw [hdigN]; omega))
    set u3 := guSymUdMid.res.st.toState u2 _ with hu3
    have hregM : RegsPreserved [.x5, .x7, .x28] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemM : MemEqOutside [(0x1800 + 8 * j, 0x1800 + 8 * (j + 1))] u2 u3 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [guSymUdMid.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu2_14, hu2_17, hdigA] at h1; rw [hdigN] at h1; omega)]
    have hu3_dig : u3.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (digs.getD j 0) := by
      simp only [hu3, SymState.toState_getMem, guSymUdMid.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu2_14, hu2_17, hu2_7, hu2_6, hdigA, ↓reduceIte,
        rv64_remu_ofNat _ _ hRlt64 hrad.1 (lt_trans hrad.2 (by decide)), hR_mod]
    have hu3_5 : u3.getReg .x5 = 0x1848#64 + guKOff j := by
      simp only [hu3, SymState.toState_getReg, guSymUdMid.res, RegFile.get, E.eval, BinOp.eval, hu2_14, hu2_17]
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (digs.getD j 0) := by
      simp only [hu3, SymState.toState_getReg, guSymUdMid.res, RegFile.get, E.eval, BinOp.eval,
        hu2_7, hu2_6, rv64_remu_ofNat _ _ hRlt64 hrad.1 (lt_trans hrad.2 (by decide)), hR_mod]
    have h0_eq : (0#64 : Word) = guKOff 10 := by decide
    have hreg3 : RegsPreserved [.x1, .x5, .x6, .x7, .x14, .x28] s u3 :=
      (hregP.mono (by decide)).trans
        ((hregG.mono (by decide)).trans (hregM.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    -- Step from `u3` to `u4` at `[55]` (optional `[54]` counter store when `j < 10`)
    have hmidTo55 : ∃ u4 : MachineState, ∃ stC : Nat,
        stC ≤ 1 ∧ Steps image u3 stC stC u4 ∧
        u4.pc = base + BitVec.ofNat 64 (4 * 55) ∧
        u4.getReg .x14 = guKOff j ∧ u4.getReg .x30 = guKOff k' ∧
        GuDigsAt u4 digs k' ∧
        (∀ l < min 4 k', u4.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (digs.getD l 0)) ∧
        RegsPreserved [] u3 u4 ∧
        MemEqOutside [(0x1070, 0x10c0)] u3 u4 := by
      by_cases hj10 : j < 10
      · have hgeF : (!((guKOff j).slt 0#64)) = false := by
          rw [h0_eq, guKOff_slt j 10 (by omega) (by decide), decide_eq_true hj10]; rfl
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 54) := by
          simp only [hu3, SymState.toState_pc, guSymUdMid.res, E.eval, CmpOp.eval, hu2_14, hgeF,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hctrA := gu_ctrAddr_eq j hj10
        have hctrN : (ADDR_CTRS + BitVec.ofNat 64 (8 * j)).toNat = 0x1070 + 8 * j := by
          rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have hstC := symRun_reloc guSymUdCtr guIndepUdCtr
          (by simpa [guUdCtr, guSlice] using CodeAt.sub hcode 54 1 (by decide)) u3 hu3pc
          (by simp only [Result.obligs, guSymUdCtr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                BinOp.eval, hu3_5, hctrA, and_true]
              exact accessValid_of_nat _ 8 (by rw [hctrN]; unfold MEMORY_BYTES; omega) (by rw [hctrN]; omega))
        set u4 := guSymUdCtr.res.st.toState u3 _ with hu4
        have hregC : RegsPreserved [] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmemC : MemEqOutside [(0x1070 + 8 * j, 0x1070 + 8 * (j + 1))] u3 u4 := by
          intro a ha; have h0 := ha _ List.mem_cons_self
          rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
            intro kv hkv; simp only [guSymUdCtr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
            simp only [Addr.eval, E.eval, BinOp.eval, hu3_5, hctrA] at h1; rw [hctrN] at h1; omega)]
        refine ⟨u4, 1, le_rfl,
          Steps.of_eq hstC (by rw [show guSymUdCtr.res.steps = 1 from rfl]) (by rw [show guSymUdCtr.res.cycles = 1 from rfl]),
          by simp only [hu4, SymState.toState_pc, guSymUdCtr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          (hregC .x14 (by decide)).trans ((hregM .x14 (by decide)).trans hu2_14),
          (hregC .x30 (by decide)).trans ((hregM .x30 (by decide)).trans hu2_30),
          fun i hi => by
            have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
              rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
            rw [hmemC _ (by intro r hr; simp at hr; subst hr; omega)]
            by_cases hij : i = j
            · subst hij; exact hu3_dig
            · rw [hmemM _ (by intro r hr; simp at hr; subst hr; omega), hmem2]; exact hdigs i (by omega),
          fun l hl => by
            by_cases hlj : l = j
            · subst hlj
              simp only [hu4, SymState.toState_getMem, guSymUdCtr.res, memEval, Addr.eval, E.eval,
                BinOp.eval, hu3_5, hu3_28, hctrA, ↓reduceIte]
            · have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
                rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
              rw [hmemC _ (by intro r hr; simp at hr; subst hr; omega),
                  hmemM _ (by intro r hr; simp at hr; subst hr; omega), hmem2]
              exact hctrs l (by omega),
          hregC,
          fun a ha => hmemC a (by intro r hr; simp at hr; subst hr; have h0 := ha _ List.mem_cons_self; omega)⟩
      · have hgeT : (!((guKOff j).slt 0#64)) = true := by
          rw [h0_eq, guKOff_slt j 10 (by omega) (by decide), decide_eq_false (by omega)]; rfl
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 55) := by
          simp only [hu3, SymState.toState_pc, guSymUdMid.res, E.eval, CmpOp.eval, hu2_14, hgeT, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u3, 0, by decide, Steps.refl u3, hu3pc,
          (hregM .x14 (by decide)).trans hu2_14, (hregM .x30 (by decide)).trans hu2_30,
          fun i hi => by
            by_cases hij : i = j
            · subst hij; exact hu3_dig
            · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
                rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
              rw [hmemM _ (by intro r hr; simp at hr; subst hr; omega), hmem2]; exact hdigs i (by omega),
          fun l hl => by
            have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
              rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
            rw [hmemM _ (by intro r hr; simp at hr; subst hr; omega), hmem2]; exact hctrs l (by omega),
          fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨u4, stC, hstC_le, hstC, hu4pc, hu4_14, hu4_30, hdigs4, hctrs4, hregC, hmemC⟩ := hmidTo55
    -- `[55..56]`: addi a4, a4, 8; blt a4, t5, -> [47] (exits to `[57]` since `j + 1 = k'`)
    have hstQ := symRun_reloc guSymUdPost guIndepUdPost
      (by simpa [guUdPost, guSlice] using CodeAt.sub hcode 55 2 (by decide)) u4 hu4pc
      (by simp [Result.obligs, guSymUdPost.res, Oblig.all])
    set t := guSymUdPost.res.st.toState u4 _ with ht
    have hregQ : RegsPreserved [.x14] u4 t := SymState.regsPreserved (by decide) u4 _
    have hmemQ : ∀ a, t.getMem a = u4.getMem a := SymState.memEq_of_nil guMemUdPost u4 _
    have hjeq : j + 1 = k' := by omega
    have hsltF : (guKOff (j + 1)).slt (guKOff k') = false := by
      rw [hjeq, guKOff_slt k' k' hk' hk', decide_eq_false (by omega)]
    refine ⟨t, 1 + stG + 5 + stC + 2, 1 + stG + 11 + stC + 2,
      by omega, by omega,
      Steps.of_eq (hstP.trans (hstG.trans (hstM.trans (hstC.trans hstQ))))
        (by rw [show guSymUdPre.res.steps = 1 from rfl, show guSymUdMid.res.steps = 5 from rfl,
                show guSymUdPost.res.steps = 2 from rfl]; omega)
        (by rw [show guSymUdPre.res.cycles = 1 from rfl, show guSymUdMid.res.cycles = 11 from rfl,
                show guSymUdPost.res.cycles = 2 from rfl]; omega),
      by simp only [ht, SymState.toState_pc, guSymUdPost.res, E.eval, BinOp.eval, CmpOp.eval,
           hu4_14, hu4_30, guKOff_add8, hsltF, Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_off base _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, guSymUdPost.res, RegFile.get, E.eval, BinOp.eval,
           hu4_14, guKOff_add8, hjeq],
      fun i hi => by rw [hmemQ]; exact hdigs4 i hi,
      fun l hl => by rw [hmemQ]; exact hctrs4 l hl,
      hreg3.trans ((hregC.mono (by decide)).trans (hregQ.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemQ, hmemC a (by intro r hr; simp at hr; subst hr; omega),
            hmemM a (by intro r hr; simp at hr; subst hr; omega), hmem2]⟩
  | succ r ih =>
    intro j hjr s hpc hro ht2 hDlt ha4 ha5 ha7 ht5 hdigs hctrs
    have hj181 : j < 181 := by omega
    have hrad := guRadFast_bounds j hj181
    set Drem := ((smallRadList.drop j).take (k' - j)).prod
    set Drest := ((smallRadList.drop (j + 1)).take (k' - (j + 1))).prod
    have hDrem_split : Drem = guRadFast j * Drest := take_drop_prod_cons j k' (by omega) hk'
    have hDrest_pos : 0 < Drest := by
      have : ∀ (a b : Nat), a + b ≤ 181 → 0 < ((smallRadList.drop a).take b).prod := by
        intro a b; induction b generalizing a with
        | zero => intro _; simp
        | succ b' ihb =>
          intro hab; rw [smallRadList_drop_cons a (by omega), List.take_succ_cons, List.prod_cons]
          exact Nat.mul_pos (guRadFast_bounds a (by omega)).1 (ihb (a + 1) (by omega))
      exact this (j + 1) (k' - (j + 1)) (by omega)
    have hDrest_lt : Drest < 2 ^ 32 := lt_of_le_of_lt (by rw [hDrem_split]; exact Nat.le_mul_of_pos_left _ hrad.1) hDlt
    set R := (smallVal / (smallRadList.take j).prod) % Drem
    have hRlt64 : R < 2 ^ 64 := lt_trans (lt_trans (Nat.mod_lt _ (by rw [hDrem_split]; exact Nat.mul_pos hrad.1 hDrest_pos)) hDlt) (by decide)
    have hR_mod : R % guRadFast j = digs.getD j 0 := by
      dsimp only [R]; rw [hDrem_split, Nat.mod_mul_right_mod, smallDig_getD_eq_div_mod smallVal j hj181]
    have hR_div : R / guRadFast j = (smallVal / (smallRadList.take (j + 1)).prod) % Drest := by
      dsimp only [R]
      rw [hDrem_split, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← take_prod_succ j hj181]
    -- `[47]`: addi t0, a4, 0
    have hstP := symRun_reloc guSymUdPre guIndepUdPre
      (by simpa [guUdPre, guSlice] using CodeAt.sub hcode 47 1 (by decide)) s hpc
      (by simp [Result.obligs, guSymUdPre.res, Oblig.all])
    set u1 := guSymUdPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x5] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemUdPre s _
    -- `[48]`: jal ra, get_rad
    obtain ⟨u2, stG, hstG_le, hstG, hu2pc, hu2_6, hregG, hmemG⟩ :=
      gu_call_get_rad hcode hbase4 48 0x10c000ef#32 0x10c#21 (by decide) gu_jal_48 rfl (by decide)
        j hj181 u1
        (by simp only [hu1, SymState.toState_pc, guSymUdPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (rodataAt_of_memEq hro hmemP)
        (by simp only [hu1, SymState.toState_getReg, guSymUdPre.res, RegFile.get, E.eval, BinOp.eval, ha4, BitVec.add_zero])
        ((hregP .x15 (by decide)).trans ha5)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (hmemG a).trans (hmemP a)
    have hu2_7  : u2.getReg .x7  = BitVec.ofNat 64 R := (hregG .x7 (by decide)).trans ((hregP .x7 (by decide)).trans ht2)
    have hu2_14 : u2.getReg .x14 = guKOff j := (hregG .x14 (by decide)).trans ((hregP .x14 (by decide)).trans ha4)
    have hu2_17 : u2.getReg .x17 = 0x1848#64 := (hregG .x17 (by decide)).trans ((hregP .x17 (by decide)).trans ha7)
    have hu2_30 : u2.getReg .x30 = guKOff k' := (hregG .x30 (by decide)).trans ((hregP .x30 (by decide)).trans ht5)
    have hdigA : (0x1848#64 + guKOff j) + 8#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j) := gu_digAddr_eq j hj181
    have hdigN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)).toNat = 0x1800 + 8 * j := by
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    -- `[49..53]`
    have hstM := symRun_reloc guSymUdMid guIndepUdMid
      (by simpa [guUdMid, guSlice] using CodeAt.sub hcode 49 5 (by decide)) u2 hu2pc
      (by simp only [Result.obligs, guSymUdMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hu2_14, hu2_17, hdigA, and_true]
          exact accessValid_of_nat _ 8 (by rw [hdigN]; unfold MEMORY_BYTES; omega) (by rw [hdigN]; omega))
    set u3 := guSymUdMid.res.st.toState u2 _ with hu3
    have hregM : RegsPreserved [.x5, .x7, .x28] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemM : MemEqOutside [(0x1800 + 8 * j, 0x1800 + 8 * (j + 1))] u2 u3 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [guSymUdMid.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu2_14, hu2_17, hdigA] at h1; rw [hdigN] at h1; omega)]
    have hu3_dig : u3.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (digs.getD j 0) := by
      simp only [hu3, SymState.toState_getMem, guSymUdMid.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu2_14, hu2_17, hu2_7, hu2_6, hdigA, ↓reduceIte,
        rv64_remu_ofNat _ _ hRlt64 hrad.1 (lt_trans hrad.2 (by decide)), hR_mod]
    have hu3_5 : u3.getReg .x5 = 0x1848#64 + guKOff j := by
      simp only [hu3, SymState.toState_getReg, guSymUdMid.res, RegFile.get, E.eval, BinOp.eval, hu2_14, hu2_17]
    have hu3_7 : u3.getReg .x7 = BitVec.ofNat 64 ((smallVal / (smallRadList.take (j + 1)).prod) % Drest) := by
      simp only [hu3, SymState.toState_getReg, guSymUdMid.res, RegFile.get, E.eval, BinOp.eval,
        hu2_7, hu2_6, rv64_divu_ofNat _ _ hRlt64 hrad.1 (lt_trans hrad.2 (by decide)), hR_div]
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (digs.getD j 0) := by
      simp only [hu3, SymState.toState_getReg, guSymUdMid.res, RegFile.get, E.eval, BinOp.eval,
        hu2_7, hu2_6, rv64_remu_ofNat _ _ hRlt64 hrad.1 (lt_trans hrad.2 (by decide)), hR_mod]
    have h0_eq : (0#64 : Word) = guKOff 10 := by decide
    have hreg3 : RegsPreserved [.x1, .x5, .x6, .x7, .x14, .x28] s u3 :=
      (hregP.mono (by decide)).trans
        ((hregG.mono (by decide)).trans (hregM.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    -- Optional `[54]` counter store
    have hmidTo55 : ∃ u4 : MachineState, ∃ stC : Nat,
        stC ≤ 1 ∧ Steps image u3 stC stC u4 ∧
        u4.pc = base + BitVec.ofNat 64 (4 * 55) ∧
        u4.getReg .x7 = BitVec.ofNat 64 ((smallVal / (smallRadList.take (j + 1)).prod) % Drest) ∧
        u4.getReg .x14 = guKOff j ∧ u4.getReg .x30 = guKOff k' ∧
        GuDigsAt u4 digs (j + 1) ∧
        (∀ l < min 4 (j + 1), u4.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (digs.getD l 0)) ∧
        RegsPreserved [] u3 u4 ∧
        MemEqOutside [(0x1070, 0x10c0)] u3 u4 := by
      by_cases hj10 : j < 10
      · have hgeF : (!((guKOff j).slt 0#64)) = false := by
          rw [h0_eq, guKOff_slt j 10 (by omega) (by decide), decide_eq_true hj10]; rfl
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 54) := by
          simp only [hu3, SymState.toState_pc, guSymUdMid.res, E.eval, CmpOp.eval, hu2_14, hgeF,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hctrA := gu_ctrAddr_eq j hj10
        have hctrN : (ADDR_CTRS + BitVec.ofNat 64 (8 * j)).toNat = 0x1070 + 8 * j := by
          rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have hstC := symRun_reloc guSymUdCtr guIndepUdCtr
          (by simpa [guUdCtr, guSlice] using CodeAt.sub hcode 54 1 (by decide)) u3 hu3pc
          (by simp only [Result.obligs, guSymUdCtr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                BinOp.eval, hu3_5, hctrA, and_true]
              exact accessValid_of_nat _ 8 (by rw [hctrN]; unfold MEMORY_BYTES; omega) (by rw [hctrN]; omega))
        set u4 := guSymUdCtr.res.st.toState u3 _ with hu4
        have hregC : RegsPreserved [] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmemC : MemEqOutside [(0x1070 + 8 * j, 0x1070 + 8 * (j + 1))] u3 u4 := by
          intro a ha; have h0 := ha _ List.mem_cons_self
          rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
            intro kv hkv; simp only [guSymUdCtr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
            simp only [Addr.eval, E.eval, BinOp.eval, hu3_5, hctrA] at h1; rw [hctrN] at h1; omega)]
        refine ⟨u4, 1, le_rfl,
          Steps.of_eq hstC (by rw [show guSymUdCtr.res.steps = 1 from rfl]) (by rw [show guSymUdCtr.res.cycles = 1 from rfl]),
          by simp only [hu4, SymState.toState_pc, guSymUdCtr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          (hregC .x7 (by decide)).trans hu3_7,
          (hregC .x14 (by decide)).trans ((hregM .x14 (by decide)).trans hu2_14),
          (hregC .x30 (by decide)).trans ((hregM .x30 (by decide)).trans hu2_30),
          fun i hi => by
            have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
              rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
            rw [hmemC _ (by intro r hr; simp at hr; subst hr; omega)]
            by_cases hij : i = j
            · subst hij; exact hu3_dig
            · rw [hmemM _ (by intro r hr; simp at hr; subst hr; omega), hmem2]; exact hdigs i (by omega),
          fun l hl => by
            by_cases hlj : l = j
            · subst hlj
              simp only [hu4, SymState.toState_getMem, guSymUdCtr.res, memEval, Addr.eval, E.eval,
                BinOp.eval, hu3_5, hu3_28, hctrA, ↓reduceIte]
            · have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
                rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
              rw [hmemC _ (by intro r hr; simp at hr; subst hr; omega),
                  hmemM _ (by intro r hr; simp at hr; subst hr; omega), hmem2]
              exact hctrs l (by omega),
          hregC,
          fun a ha => hmemC a (by intro r hr; simp at hr; subst hr; have h0 := ha _ List.mem_cons_self; omega)⟩
      · have hgeT : (!((guKOff j).slt 0#64)) = true := by
          rw [h0_eq, guKOff_slt j 10 (by omega) (by decide), decide_eq_false (by omega)]; rfl
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 55) := by
          simp only [hu3, SymState.toState_pc, guSymUdMid.res, E.eval, CmpOp.eval, hu2_14, hgeT, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u3, 0, by decide, Steps.refl u3, hu3pc, hu3_7,
          (hregM .x14 (by decide)).trans hu2_14, (hregM .x30 (by decide)).trans hu2_30,
          fun i hi => by
            by_cases hij : i = j
            · subst hij; exact hu3_dig
            · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
                rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
              rw [hmemM _ (by intro r hr; simp at hr; subst hr; omega), hmem2]; exact hdigs i (by omega),
          fun l hl => by
            have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
              rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
            rw [hmemM _ (by intro r hr; simp at hr; subst hr; omega), hmem2]; exact hctrs l (by omega),
          fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨u4, stC, hstC_le, hstC, hu4pc, hu4_7, hu4_14, hu4_30, hdigs4, hctrs4, hregC, hmemC⟩ := hmidTo55
    -- `[55..56]`: addi a4, a4, 8; blt a4, t5, -> [47] (loops since `j + 1 < k'`)
    have hstQ := symRun_reloc guSymUdPost guIndepUdPost
      (by simpa [guUdPost, guSlice] using CodeAt.sub hcode 55 2 (by decide)) u4 hu4pc
      (by simp [Result.obligs, guSymUdPost.res, Oblig.all])
    set u5 := guSymUdPost.res.st.toState u4 _ with hu5
    have hregQ : RegsPreserved [.x14] u4 u5 := SymState.regsPreserved (by decide) u4 _
    have hmemQ : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil guMemUdPost u4 _
    have hmem5 : MemEqOutside [(0x1070, 0x10c0), (0x1800, 0x1da8)] s u5 := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemQ, hmemC a (by intro r hr; simp at hr; subst hr; omega),
          hmemM a (by intro r hr; simp at hr; subst hr; omega), hmem2]
    have hreg5 : RegsPreserved [.x1, .x5, .x6, .x7, .x14, .x28] s u5 :=
      hreg3.trans ((hregC.mono (by decide)).trans (hregQ.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    have hsltT : (guKOff (j + 1)).slt (guKOff k') = true := by
      rw [guKOff_slt (j + 1) k' (by omega) hk', decide_eq_true (by omega)]
    obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, ht14, hdigsT, hctrsT, hregT, hmemT⟩ :=
      ih (j + 1) (by omega) u5
        (by simp only [hu5, SymState.toState_pc, guSymUdPost.res, E.eval, BinOp.eval, CmpOp.eval,
              hu4_14, hu4_30, guKOff_add8, hsltT, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (hro.of_memEqOutside hmem5 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (unfold RODATA_LO; omega)))
        ((hregQ .x7 (by decide)).trans hu4_7) hDrest_lt
        (by simp only [hu5, SymState.toState_getReg, guSymUdPost.res, RegFile.get, E.eval, BinOp.eval,
              hu4_14, guKOff_add8])
        ((hreg5 .x15 (by decide)).trans ha5)
        ((hreg5 .x17 (by decide)).trans ha7)
        ((hregQ .x30 (by decide)).trans hu4_30)
        (fun i hi => by rw [hmemQ]; exact hdigs4 i hi)
        (fun l hl => by rw [hmemQ]; exact hctrs4 l hl)
    refine ⟨t, 1 + stG + 5 + stC + 2 + stT, 1 + stG + 11 + stC + 2 + cycT,
      by omega, by omega,
      Steps.of_eq (hstP.trans (hstG.trans (hstM.trans (hstC.trans (hstQ.trans hstT)))))
        (by rw [show guSymUdPre.res.steps = 1 from rfl, show guSymUdMid.res.steps = 5 from rfl,
                show guSymUdPost.res.steps = 2 from rfl]; omega)
        (by rw [show guSymUdPre.res.cycles = 1 from rfl, show guSymUdMid.res.cycles = 11 from rfl,
                show guSymUdPost.res.cycles = 2 from rfl]; omega),
      htpc, ht14, hdigsT, hctrsT,
      hreg5.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => (hmemT a ha).trans (hmem5 a ha)⟩

/-! ### 1.5 Outer 48-Batch Loop (`[23..57]`) & Phase 2 Spec (`[20..59]`) -/

private theorem gu_batch_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) :
    let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
    let digs := FracCodec.decode smallRadList smallVal
    ∀ (fuel k P nb sm nbEnd smEnd : Nat),
      guWalkBatches fuel k P nb sm = (nbEnd, smEnd, 181, 1, true) →
      k < 181 → P = (smallRadList.take k).prod → 0 < P →
      ∀ (n : Nat) (_hn1 : 1 ≤ n) (_hnm : n ≤ guMinLimbs P) (s : MachineState),
        s.pc = base + BitVec.ofNat 64 (4 * 23) →
        RodataAt s →
        s.getReg .x11 = guKOff 181 →
        s.getReg .x13 = ADDR_NARR + BitVec.ofNat 64 (8 * (n - 1)) →
        s.getReg .x14 = guKOff k →
        s.getReg .x15 = 0x1000000#64 →
        s.getReg .x16 = ADDR_NARR →
        s.getReg .x17 = 0x1848#64 →
        GuLimbsAt s n (smallVal / P) →
        GuDigsAt s digs k →
        (∀ l < min 4 k, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (digs.getD l 0)) →
        ∃ t : MachineState, ∃ st cyc : Nat,
          st ≤ 22 * (nbEnd - nb) + 8 * (smEnd - sm) + 34 * (181 - k) ∧
          cyc ≤ 25 * (nbEnd - nb) + 14 * (smEnd - sm) + 43 * (181 - k) ∧
          Steps image s st cyc t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 58) ∧
          t.getReg .x29 = BitVec.ofNat 64 (smallVal / smallRadList.prod) ∧
          GuDigsAt t digs 181 ∧
          (∀ l < 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (digs.getD l 0)) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x12, .x13, .x14, .x28, .x29, .x30] s t ∧
          MemEqOutside [(0x1070, 0x10c0), (0x1800, 0x1da8), (0x2000, 0x2150)] s t := by
  intro smallVal digs fuel
  have hsmallLt : smallVal < 2 ^ 1336 := by
    rw [show (1336 : Nat) = SMALL_BITS from rfl]
    exact (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).isLt
  induction fuel with
  | zero => intro k P nb sm nbEnd smEnd h; simp [guWalkBatches] at h
  | succ f ih =>
    intro k P nb sm nbEnd smEnd hwalk hk hPeq hPpos n hn1 hnm s hpc hro ha1 ha3 ha4 ha5 ha6 ha7 hlim hdigs hctrs
    unfold guWalkBatches at hwalk
    rw [if_pos hk] at hwalk; dsimp only at hwalk
    set res := guNextFast k
    set k' := res.1
    set D := res.2
    set m := guMinLimbs P
    set P' := P * D
    set m' := guMinLimbs P'
    have hstepOk : decide (k < k' ∧ k' ≤ 181 ∧ 0 < D ∧ D < 2 ^ 32 ∧
        1 ≤ m ∧ m ≤ 42 ∧ 2 ^ 1336 ≤ P * 2 ^ (32 * m) ∧ m ≤ m' + 1) = true := by
      by_contra hc
      have hf : decide (k < k' ∧ k' ≤ 181 ∧ 0 < D ∧ D < 2 ^ 32 ∧
          1 ≤ m ∧ m ≤ 42 ∧ 2 ^ 1336 ≤ P * 2 ^ (32 * m) ∧ m ≤ m' + 1) = false := by
        cases h : decide (k < k' ∧ k' ≤ 181 ∧ 0 < D ∧ D < 2 ^ 32 ∧
          1 ≤ m ∧ m ≤ 42 ∧ 2 ^ 1336 ≤ P * 2 ^ (32 * m) ∧ m ≤ m' + 1)
        · rfl
        · exact absurd h hc
      rw [hf] at hwalk; simp at hwalk
    rw [if_pos hstepOk] at hwalk
    obtain ⟨hkk', hk'181, hD0, hD32, hm1, hm42, hPbound, hmstep⟩ := of_decide_eq_true hstepOk
    have hnextSpec := guNextFast_spec k hk
    have hD_prod : D = ((smallRadList.drop k).take (k' - k)).prod := hnextSpec.2.2.1
    have hP'_eq : P' = (smallRadList.take k').prod := by
      dsimp only [P']; rw [hPeq, hD_prod, ← take_prod_extend k k' (by omega) hk'181]
    have hP'_pos : 0 < P' := Nat.mul_pos hPpos hD0
    have hQ_eq : (smallVal / P) / D = smallVal / P' := by rw [Nat.div_div_eq_div_mul]
    -- `[23..24]`: addi a2, zero, 1; addi t5, a4, 0
    have hstBI := symRun_reloc guSymBatchInit guIndepBatchInit
      (by simpa [guBatchInit, guSlice] using CodeAt.sub hcode 23 2 (by decide)) s hpc
      (by simp [Result.obligs, guSymBatchInit.res, Oblig.all])
    set u1 := guSymBatchInit.res.st.toState s _ with hu1
    have hregBI : RegsPreserved [.x12, .x30] s u1 := SymState.regsPreserved (by decide) s _
    have hmemBI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemBatchInit s _
    -- `[25..32]`: build_batch
    obtain ⟨u2, stBB, cycBB, hstBB_le, hcycBB_le, hstBB, hu2pc, hu2_12, hu2_30, hregBB, hmemBB⟩ :=
      gu_build_batch_spec hcode hbase4 (181 - k) k 1 (by omega) (by decide) (by decide) hk u1
        (by simp only [hu1, SymState.toState_pc, guSymBatchInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (rodataAt_of_memEq hro hmemBI)
        ((hregBI .x11 (by decide)).trans ha1)
        (by simp [hu1, guSymBatchInit.res, RegFile.get, E.eval])
        ((hregBI .x15 (by decide)).trans ha5)
        (by simp only [hu1, SymState.toState_getReg, guSymBatchInit.res, RegFile.get, E.eval, BinOp.eval, ha4, BitVec.add_zero])
    change stBB ≤ 16 * (k' - k) + 13 at hstBB_le
    change cycBB ≤ 19 * (k' - k) + 16 at hcycBB_le
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (hmemBB a).trans (hmemBI a)
    have hreg2 : RegsPreserved [.x1, .x5, .x6, .x12, .x28, .x30] s u2 :=
      (hregBI.mono (by decide)).trans hregBB (fun _ h => h) (fun _ h => h)
    -- `[33..42]`: inlined divmod_limbs32
    obtain ⟨u3, hstDM, hu3pc, hu3_7, hu3_29, hlim3, hregDM, hmemDM⟩ :=
      gu_dml_spec hcode n (smallVal / P) D hn1 (by omega) hD0 hD32 u2 hu2pc hu2_12
        ((hreg2 .x13 (by decide)).trans ha3) ((hreg2 .x16 (by decide)).trans ha6)
        ⟨hlim.1, fun i hi => by rw [hmem2]; exact hlim.2 i hi⟩
    rw [hQ_eq] at hlim3 hu3_29
    have hmem3 : MemEqOutside [(0x2000, 0x2150)] s u3 := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemDM a (by intro r hr; simp at hr; subst hr; omega), hmem2]
    have hreg3 : RegsPreserved [.x1, .x5, .x6, .x7, .x12, .x28, .x29, .x30] s u3 :=
      (hreg2.mono (by decide)).trans (hregDM.mono (by decide)) (fun _ h => h) (fun _ h => h)
    -- Establish `1 ≤ m'`, `m' ≤ 42`, and `smallVal / P' < 2 ^ (32 * m')` from either branch of `if k' = 181`
    have hm'_props : 1 ≤ m' ∧ m' ≤ 42 ∧ smallVal / P' < 2 ^ (32 * m') := by
      by_cases hk'eq : k' = 181
      · rw [if_pos hk'eq] at hwalk
        simp only [Prod.mk.injEq] at hwalk
        obtain ⟨_, _, _, hm'1, hokB⟩ := hwalk
        have hokP := of_decide_eq_true hokB
        refine ⟨by omega, by omega, ?_⟩
        rw [hm'1, Nat.mul_one]
        exact div_lt_of_lt_mul_le hsmallLt hP'_pos hokP.2
      · rw [if_neg hk'eq] at hwalk
        cases f with
        | zero => simp [guWalkBatches] at hwalk
        | succ f' =>
          unfold guWalkBatches at hwalk
          rw [if_pos (by omega : k' < 181)] at hwalk; dsimp only at hwalk
          by_cases hok2 : decide (k' < (guNextFast k').1 ∧ (guNextFast k').1 ≤ 181 ∧
              0 < (guNextFast k').2 ∧ (guNextFast k').2 < 2 ^ 32 ∧
              1 ≤ guMinLimbs P' ∧ guMinLimbs P' ≤ 42 ∧
              2 ^ 1336 ≤ P' * 2 ^ (32 * guMinLimbs P') ∧
              guMinLimbs P' ≤ guMinLimbs (P' * (guNextFast k').2) + 1) = true
          · obtain ⟨_, _, _, _, hm'1, hm'42, hP'bd, _⟩ := of_decide_eq_true hok2
            exact ⟨hm'1, hm'42, div_lt_of_lt_mul_le hsmallLt hP'_pos hP'bd⟩
          · rw [if_neg hok2] at hwalk
            simp only [Prod.mk.injEq] at hwalk; exact absurd hwalk.2.2.2.2 (by decide)
    -- `[43..46]`: 1-step top-limb shrink
    obtain ⟨u4, n', stSh, hn'1, hn'm', hstSh_le, hstSh, hu4pc, hu4_13, hlim4, hregSh, hmemSh⟩ :=
      gu_shrink_spec hcode n m m' (smallVal / P') hn1 hnm hm42 hm'_props.1 hmstep hm'_props.2.2 u3 hu3pc
        ((hreg3 .x13 (by decide)).trans ha3) ((hreg3 .x16 (by decide)).trans ha6) hlim3
    have hmem4 : MemEqOutside [(0x2000, 0x2150)] s u4 := fun a ha => (hmemSh a).trans (hmem3 a ha)
    have hreg4 : RegsPreserved [.x1, .x5, .x6, .x7, .x12, .x13, .x28, .x29, .x30] s u4 :=
      (hreg3.mono (by decide)).trans (hregSh.mono (by decide)) (fun _ h => h) (fun _ h => h)
    -- `[47..56]`: unpack digits `k .. k'-1`
    obtain ⟨u5, stUD, cycUD, hstUD_le, hcycUD_le, hstUD, hu5pc, hu5_14, hdigs5, hctrs5, hregUD, hmemUD⟩ :=
      gu_unpack_digs_spec hcode hbase4 smallVal k' hk'181 (k' - k - 1) k (by omega) u4 hu4pc
        (hro.of_memEqOutside hmem4 (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; omega))
        (by rw [hregSh .x7 (by decide), hu3_7, hPeq, hD_prod])
        (by rw [← hD_prod]; exact hD32)
        ((hreg4 .x14 (by decide)).trans ha4)
        ((hreg4 .x15 (by decide)).trans ha5)
        ((hreg4 .x17 (by decide)).trans ha7)
        ((hregSh .x30 (by decide)).trans ((hregDM .x30 (by decide)).trans hu2_30))
        (hdigs.of_memEqOutside (by omega) hmem4 (by intro r hr; simp at hr; subst hr; omega))
        (fun l hl => by
          have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
            rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem4 _ (by intro r hr; simp at hr; subst hr; omega)]; exact hctrs l hl)
    have hmem5 : MemEqOutside [(0x1070, 0x10c0), (0x1800, 0x1da8), (0x2000, 0x2150)] s u5 := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hmemUD a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem4 a (by intro r hr; simp at hr; subst hr; omega)]
    have hreg5 : RegsPreserved [.x1, .x5, .x6, .x7, .x12, .x13, .x14, .x28, .x29, .x30] s u5 :=
      (hreg4.mono (by decide)).trans (hregUD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    -- `[57]`: blt a4, a1, -> [23]
    have hstE := symRun_reloc guSymBatchEnd guIndepBatchEnd
      (by simpa [guBatchEnd, guSlice] using CodeAt.sub hcode 57 1 (by decide)) u5 hu5pc
      (by simp [Result.obligs, guSymBatchEnd.res, Oblig.all])
    set u6 := guSymBatchEnd.res.st.toState u5 _ with hu6
    have hregE : RegsPreserved [] u5 u6 := SymState.regsPreserved (by decide) u5 _
    have hmemE : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil guMemBatchEnd u5 _
    have hmem6 : MemEqOutside [(0x1070, 0x10c0), (0x1800, 0x1da8), (0x2000, 0x2150)] s u6 :=
      fun a ha => (hmemE a).trans (hmem5 a ha)
    have hreg6 : RegsPreserved [.x1, .x5, .x6, .x7, .x12, .x13, .x14, .x28, .x29, .x30] s u6 :=
      hreg5.trans (hregE.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu5_11 : u5.getReg .x11 = guKOff 181 := (hreg5 .x11 (by decide)).trans ha1
    by_cases hk'eq : k' = 181
    · -- Final batch finished!
      rw [if_pos hk'eq] at hwalk
      simp only [Prod.mk.injEq] at hwalk
      obtain ⟨hnbE, hsmE, _, hm'1, hokB⟩ := hwalk
      have hokP := of_decide_eq_true hokB
      have hP'_all : P' = smallRadList.prod := by
        rw [hP'_eq, hk'eq, List.take_of_length_le (by rw [smallRadList_length])]
      have hlt32 : smallVal / smallRadList.prod < 2 ^ 32 := by
        rw [← hP'_all]; exact div_lt_of_lt_mul_le hsmallLt hP'_pos hokP.2
      have hsltF : (guKOff k').slt (guKOff 181) = false := by
        rw [hk'eq, guKOff_slt 181 181 (by decide) (by decide), decide_eq_false (by decide)]
      have hu6_29 : u6.getReg .x29 = BitVec.ofNat 64 (smallVal / smallRadList.prod) := by
        rw [hregE .x29 (by decide), hregUD .x29 (by decide), hregSh .x29 (by decide), hu3_29,
          hP'_all, Nat.mod_eq_of_lt hlt32]
      refine ⟨u6, 2 + stBB + (2 + 8 * n) + stSh + stUD + 1, 2 + cycBB + (2 + 14 * n) + stSh + cycUD + 1,
        by clear * - hstBB_le hstSh_le hstUD_le hnm hkk' hk'eq hnbE hsmE; omega,
        by clear * - hcycBB_le hstSh_le hcycUD_le hnm hkk' hk'eq hnbE hsmE; omega,
        Steps.of_eq (hstBI.trans (hstBB.trans (hstDM.trans (hstSh.trans (hstUD.trans hstE)))))
          (by rw [show guSymBatchInit.res.steps = 2 from rfl, show guSymBatchEnd.res.steps = 1 from rfl]; clear * -; omega)
          (by rw [show guSymBatchInit.res.cycles = 2 from rfl, show guSymBatchEnd.res.cycles = 1 from rfl]; clear * -; omega),
        by simp only [hu6, SymState.toState_pc, guSymBatchEnd.res, E.eval, CmpOp.eval,
             hu5_14, hu5_11, hsltF, Bool.false_eq_true, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        hu6_29,
        by rw [← hk'eq]; intro i hi; rw [hmemE]; exact hdigs5 i hi,
        fun l hl => by rw [hmemE]; exact hctrs5 l (by omega),
        hreg6, hmem6⟩
    · -- Continue to next batch at `k' < 181`
      rw [if_neg hk'eq] at hwalk
      have hk'lt : k' < 181 := by omega
      have hmono := guWalkBatches_mono f k' P' (nb + 1) (sm + m) nbEnd smEnd 181 1 true hwalk
      have hsltT : (guKOff k').slt (guKOff 181) = true := by
        rw [guKOff_slt k' 181 hk'181 (by decide), decide_eq_true hk'lt]
      have hlim6 : GuLimbsAt u6 n' (smallVal / P') :=
        hlim4.of_memEqOutside (le_trans hn'm' hm'_props.2.1)
          (fun a ha => (hmemE a).trans (hmemUD a ha))
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, ht29, hdigsT, hctrsT, hregT, hmemT⟩ :=
        ih k' P' (nb + 1) (sm + m) nbEnd smEnd hwalk hk'lt hP'_eq hP'_pos n' hn'1 hn'm' u6
          (by simp only [hu6, SymState.toState_pc, guSymBatchEnd.res, E.eval, CmpOp.eval,
                hu5_14, hu5_11, hsltT, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl)
          (hro.of_memEqOutside hmem6 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (unfold RODATA_LO; omega)))
          ((hreg6 .x11 (by decide)).trans ha1)
          ((hregE .x13 (by decide)).trans ((hregUD .x13 (by decide)).trans hu4_13))
          ((hregE .x14 (by decide)).trans hu5_14)
          ((hreg6 .x15 (by decide)).trans ha5)
          ((hreg6 .x16 (by decide)).trans ha6)
          ((hreg6 .x17 (by decide)).trans ha7)
          hlim6
          (fun i hi => by rw [hmemE]; exact hdigs5 i hi)
          (fun l hl => by rw [hmemE]; exact hctrs5 l hl)
      refine ⟨t, 2 + stBB + (2 + 8 * n) + stSh + stUD + 1 + stT,
        2 + cycBB + (2 + 14 * n) + stSh + cycUD + 1 + cycT,
        by clear * - hstBB_le hstSh_le hstUD_le hstT_le hnm hkk' hk'181 hmono; omega,
        by clear * - hcycBB_le hstSh_le hcycUD_le hcycT_le hnm hkk' hk'181 hmono; omega,
        Steps.of_eq (hstBI.trans (hstBB.trans (hstDM.trans (hstSh.trans (hstUD.trans (hstE.trans hstT))))))
          (by rw [show guSymBatchInit.res.steps = 2 from rfl, show guSymBatchEnd.res.steps = 1 from rfl]; clear * -; omega)
          (by rw [show guSymBatchInit.res.cycles = 2 from rfl, show guSymBatchEnd.res.cycles = 1 from rfl]; clear * -; omega),
        htpc, ht29, hdigsT, hctrsT,
        hreg6.trans hregT (fun _ h => h) (fun _ h => h),
        fun a ha => (hmemT a ha).trans (hmem6 a ha)⟩

/-- Phase 2 (`[20..59]`): decode all 181 `SMALL167` digits via 48 greedy `< 2^32` batches,
    write `ADDR_CTRS[0..3]`, and check canonical range `smallVal < smallRadList.prod`. -/
theorem gu_phase2_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 20))
    (hro : RodataAt s)
    (ha3 : s.getReg .x13 = 0x2148#64)
    (ha6 : s.getReg .x16 = ADDR_NARR)
    (ha7 : s.getReg .x17 = 0x1848#64)
    (hlim : GuLimbsAt s 42 (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat) :
    let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
    let digs := FracCodec.decode smallRadList smallVal
    let ok := smallVal < smallRadList.prod
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 15800 ∧ cyc ≤ 24000 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if ok then 60 else 95)) ∧
      t.getReg .x10 = (if ok then 1#64 else 0#64) ∧
      GuDigsAt t digs 181 ∧
      (∀ l < 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (digs.getD l 0)) ∧
      RegsPreserved callerClob s t ∧
      t.getReg .x16 = ADDR_NARR ∧ t.getReg .x17 = 0x1848#64 ∧ t.getReg .x31 = s.getReg .x31 ∧
      MemEqOutside [(0x1070, 0x10c0), (0x1800, 0x1da8), (0x2000, 0x2150)] s t := by
  intro smallVal digs ok
  -- `[20..22]`: lui a5, 0x1000; addi a4, zero, -80; addi a1, zero, 1368
  have hstI := symRun_reloc guSymP2Init guIndepP2Init
    (by simpa [guP2Init, guSlice] using CodeAt.sub hcode 20 3 (by decide)) s hpc
    (by simp [Result.obligs, guSymP2Init.res, Oblig.all])
  set u1 := guSymP2Init.res.st.toState s _ with hu1
  have hregI : RegsPreserved [.x11, .x14, .x15] s u1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemP2Init s _
  -- `[23..57]`: 48-batch loop guided by `guWalkBatches_ok`
  have hm0 : guMinLimbs 1 = 42 := by decide +kernel
  obtain ⟨u2, stB, cycB, hstB_le, hcycB_le, hstB, hu2pc, hu2_29, hdigs2, hctrs2, hregB, hmemB⟩ :=
    gu_batch_loop_spec hcode hbase4 raw 50 0 1 0 0 48 1065 guWalkBatches_ok (by decide) rfl (by decide)
      42 (by decide) (by rw [hm0]) u1
      (by simp only [hu1, SymState.toState_pc, guSymP2Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (rodataAt_of_memEq hro hmemI)
      (by simp only [hu1, SymState.toState_getReg, guSymP2Init.res, RegFile.get, E.eval]; decide)
      (by rw [hregI .x13 (by decide), ha3]; decide)
      (by simp only [hu1, SymState.toState_getReg, guSymP2Init.res, RegFile.get, E.eval]; decide)
      (by simp only [hu1, SymState.toState_getReg, guSymP2Init.res, RegFile.get, E.eval])
      ((hregI .x16 (by decide)).trans ha6)
      ((hregI .x17 (by decide)).trans ha7)
      ⟨by rw [Nat.div_one]; exact hlim.1, fun i hi => by rw [hmemI, Nat.div_one]; exact hlim.2 i hi⟩
      (fun i hi => by omega) (fun l hl => by omega)
  -- `[58..59]`: sltiu a0, t4, 1; beq a0, zero, -> [95]
  have hstC := symRun_reloc guSymCanon guIndepCanon
    (by simpa [guCanon, guSlice] using CodeAt.sub hcode 58 2 (by decide)) u2 hu2pc
    (by simp [Result.obligs, guSymCanon.res, Oblig.all])
  set t := guSymCanon.res.st.toState u2 _ with ht
  have hregC : RegsPreserved [.x10] u2 t := SymState.regsPreserved (by decide) u2 _
  have hmemC : ∀ a, t.getMem a = u2.getMem a := SymState.memEq_of_nil guMemCanon u2 _
  have hprod_pos : 0 < smallRadList.prod := by rw [smallRadList_prod_eq]; positivity
  have hqLt64 : smallVal / smallRadList.prod < 2 ^ 64 :=
    lt_trans (div_lt_of_lt_mul_le (by rw [show (1336 : Nat) = SMALL_BITS from rfl]; exact (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).isLt) hprod_pos shrink_final) (by decide)
  have hult_iff : (u2.getReg .x29).ult 1#64 = decide ok := by
    rw [hu2_29, BitVec.ult, bv_ofNat_toNat_of_lt hqLt64, show (1#64 : Word).toNat = 1 from rfl]
    dsimp only [ok]
    by_cases h : smallVal < smallRadList.prod
    · rw [Nat.div_eq_of_lt h, decide_eq_true (by decide), decide_eq_true h]
    · have hge : 1 ≤ smallVal / smallRadList.prod := (Nat.le_div_iff_mul_le hprod_pos).mpr (by omega)
      rw [decide_eq_false (by omega), decide_eq_false h]
  have hregAll : RegsPreserved callerClob s t :=
    (hregI.mono (by decide)).trans
      ((hregB.mono (by decide)).trans (hregC.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  refine ⟨t, 3 + stB + 2, 3 + cycB + 2,
    by clear * - hstB_le; omega, by clear * - hcycB_le; omega,
    Steps.of_eq (hstI.trans (hstB.trans hstC))
      (by rw [show guSymP2Init.res.steps = 3 from rfl, show guSymCanon.res.steps = 2 from rfl]; clear * -; omega)
      (by rw [show guSymP2Init.res.cycles = 3 from rfl, show guSymCanon.res.cycles = 2 from rfl]; clear * -; omega),
    by simp only [ht, SymState.toState_pc, guSymCanon.res, E.eval, BinOp.eval, CmpOp.eval, hult_iff]
       by_cases h : ok <;> simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
       · rw [show ((1 : Word) == 0#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_off base _ _ _ rfl
       · rw [show ((0 : Word) == 0#64) = true by decide]; simp only [↓reduceIte]
         exact bv_reloc_off base _ _ _ rfl,
    by simp only [ht, SymState.toState_getReg, guSymCanon.res, RegFile.get, E.eval, BinOp.eval, hult_iff]
       by_cases h : ok <;> simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl,
    fun i hi => by rw [hmemC]; exact hdigs2 i hi,
    fun l hl => by rw [hmemC]; exact hctrs2 l hl,
    hregAll,
    (hregC .x16 (by decide)).trans ((hregB .x16 (by decide)).trans ((hregI .x16 (by decide)).trans ha6)),
    (hregC .x17 (by decide)).trans ((hregB .x17 (by decide)).trans ((hregI .x17 (by decide)).trans ha7)),
    (hregC .x31 (by decide)).trans ((hregB .x31 (by decide)).trans (hregI .x31 (by decide))),
    fun a ha => (hmemC a).trans ((hmemB a ha).trans (hmemI a))⟩

/-! ============================================================================
    SECTION 2: Phase 3 (`[60..95]`): Unified Region 0 (171 Nodes) + Region 1 (5 Carries)
    ============================================================================ -/

/-! ### 2.1 Unified 171-Node Region 0 Loop (`[68..85]`) -/

private def guNodeAt (raw : Sig) (digs : List Nat) (i : Nat) : Node :=
  if h : i < 134 then (mkDecodedSig raw digs).chainLike ⟨i, by unfold N_CHAIN_LIKE; omega⟩
  else if h2 : i < 171 then (mkDecodedSig raw digs).merkle ⟨i - 134, by unfold N_MERKLE_UNCARRY; omega⟩
  else 0#129

private theorem gu_r0_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) (digs : List Nat) (hdig_lt : ∀ i < 171, digs.getD (10 + i) 0 < 256) :
    ∀ (rem i : Nat), i + (rem + 1) = 171 →
      ∀ (s : MachineState),
        readBuffer s 80 S_BYTES = raw →
        GuDigsAt s digs 181 →
        GuMidAt s raw (digs.getD 9 0) →
        s.pc = base + BitVec.ofNat 64 (4 * 68) →
        s.getReg .x10 = BitVec.ofNat 64 (80 + 15 * i) →
        s.getReg .x12 = 7#64 →
        s.getReg .x13 = BitVec.ofNat 64 i →
        s.getReg .x14 = ADDR_NARR + BitVec.ofNat 64 (32 * i) →
        s.getReg .x15 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (10 + i)) →
        s.getReg .x16 = ADDR_NARR →
        s.getReg .x28 = 171#64 →
        (∀ j < i, NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * j)) (guNodeAt raw digs j)) →
        ∃ t : MachineState, ∃ st : Nat,
          st ≤ 111 * (rem + 1) ∧ Steps image s st st t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 86) ∧
          t.getReg .x10 = BitVec.ofNat 64 (80 + 2565) ∧
          (∀ j < 171, NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * j)) (guNodeAt raw digs j)) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x29, .x30] s t ∧
          MemEqOutside [(0x2000 + 32 * i, 0x3560)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro i hir s hraw hdigs hmid hpc ha0 ha2 ha3 ha4 ha5 ha6 ht3 hprev
    have hi : i = 170 := by omega
    subst hi
    have hdigA_N : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (10 + 170))).toNat = 0x1da0 := by decide
    -- `[68..70]`: ld t4, 0(a5); sltiu t0, a3, 134; beq t0, zero, -> [79] (branch taken since `170 ≥ 134`)
    have hstH := symRun_reloc guSymR0Head guIndepR0Head
      (by simpa [guR0Head, guSlice] using CodeAt.sub hcode 68 3 (by decide)) s hpc
      (by simp only [Result.obligs, guSymR0Head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            ha5, BitVec.add_zero, and_true]; decide)
    set u1 := guSymR0Head.res.st.toState s _ with hu1
    have hregH : RegsPreserved [.x5, .x29] s u1 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemR0Head s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 79) := by
      simp only [hu1, SymState.toState_pc, guSymR0Head.res, E.eval, BinOp.eval, CmpOp.eval, ha3]
      rw [show (BitVec.ult 170#64 134#64) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact bv_reloc_off base _ _ _ rfl
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (digs.getD 180 0) := by
      simp only [hu1, SymState.toState_getReg, guSymR0Head.res, RegFile.get, E.eval, BinOp.eval, ha5, BitVec.add_zero]
      exact hdigs 180 (by decide)
    -- `[79]`: jal t5, ld_pair (`hiLen = 7`, `94` cyc)
    obtain ⟨u2, hstLP, hu2pc, hu2_10, hu2_d0, hu2_d8, hregLP, hmemLP⟩ :=
      gu_call_ld_pair hcode hbase4 79 0x04400f6f#32 0x44#21 (by decide) gu_jal_79 rfl (by decide) u1 hu1pc
        (BitVec.ofNat 64 (80 + 15 * 170)) (ADDR_NARR + BitVec.ofNat 64 (32 * 170))
        (BitVec.ofNat 64 (digs.getD 180 0)) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((hregH .x10 (by decide)).trans ha0) ((hregH .x12 (by decide)).trans ha2)
        ((hregH .x14 (by decide)).trans ha4) hu1_29
    have hraw1 : readBuffer u1 80 S_BYTES = raw := readBuffer_of_memEq hraw hmemH
    have hloParts := gu_lo120_parts_of_readBuffer hraw1 170 (by decide)
    have hmkParts := mkMerkleNode_parts (raw.extractLsb' (120 * 170) 120) (digs.getD 180 0) (hdig_lt 170 (by decide))
    have hnd170 : guNodeAt raw digs 170 = mkMerkleNode (raw.extractLsb' (120 * 170) 120) (digs.getD 180 0) := by
      unfold guNodeAt; simp only [show ¬(170 < 134) by decide, show (170 : Nat) < 171 by decide, ↓reduceDIte]
      rfl
    -- `[80..85]`: srli t2, t4, 8; sd t2, 16(a4); ...; bltu a3, t3, -> [68] (exits to `[86]`)
    have hu2_13 : u2.getReg .x13 = 170#64 := (hregLP .x13 (by decide)).trans ((hregH .x13 (by decide)).trans ha3)
    have hu2_14 : u2.getReg .x14 = ADDR_NARR + BitVec.ofNat 64 (32 * 170) := (hregLP .x14 (by decide)).trans ((hregH .x14 (by decide)).trans ha4)
    have hu2_28 : u2.getReg .x28 = 171#64 := (hregLP .x28 (by decide)).trans ((hregH .x28 (by decide)).trans ht3)
    have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 (digs.getD 180 0) := (hregLP .x29 (by decide)).trans hu1_29
    have hstT := symRun_reloc guSymR0Tail guIndepR0Tail
      (by simpa [guR0Tail, guSlice] using CodeAt.sub hcode 80 6 (by decide)) u2 hu2pc
      (by simp only [Result.obligs, guSymR0Tail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hu2_14, and_true]; decide)
    set t := guSymR0Tail.res.st.toState u2 _ with ht
    have hregT : RegsPreserved [.x7, .x13, .x14, .x15] u2 t := SymState.regsPreserved (by decide) u2 _
    have hmemT : MemEqOutside [(0x2000 + 32 * 170 + 16, 0x2000 + 32 * 170 + 24)] u2 t := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [ht, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [guSymR0Tail.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu2_14] at h1; change a.toNat = 0x2000 + 32 * 170 + 16 at h1; omega)]
    have hmemAll : MemEqOutside [(0x2000 + 32 * 170, 0x3560)] s t := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
          hmemLP a (by intro r hr; simp at hr; subst hr; omega), hmemH]
    have hregAll : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x29, .x30] s t :=
      (hregH.mono (by decide)).trans
        ((hregLP.mono (by decide)).trans (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    refine ⟨t, 3 + 94 + 6, by decide,
      Steps.of_eq (hstH.trans (hstLP.trans hstT))
        (by rw [show guSymR0Head.res.steps = 3 from rfl, show guSymR0Tail.res.steps = 6 from rfl])
        (by rw [show guSymR0Head.res.cycles = 3 from rfl, show guSymR0Tail.res.cycles = 6 from rfl]),
      by simp only [ht, SymState.toState_pc, guSymR0Tail.res, E.eval, BinOp.eval, CmpOp.eval, hu2_13, hu2_28]
         rw [show BitVec.ult (170#64 + 1#64) 171#64 = false by decide]
         simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by rw [hregT .x10 (by decide), hu2_10]; decide,
      fun j hj => by
        by_cases hj170 : j = 170
        · subst hj170; rw [hnd170]
          refine ⟨?_, ?_, ?_⟩
          · rw [hmemT _ (by intro r hr; simp at hr; subst hr; decide), hu2_d0,
              show (BitVec.ofNat 64 (80 + 15 * 170)).toNat = 80 + 15 * 170 by decide, hloParts.1, hmkParts.1]
          · rw [hmemT _ (by intro r hr; simp at hr; subst hr; decide), hu2_d8,
              show (BitVec.ofNat 64 (80 + 15 * 170)).toNat + 8 = 80 + 15 * 170 + 8 by decide,
              show (8 * 7) % 64 = 56 from rfl, hloParts.2, hmkParts.2.1]
          · simp only [ht, SymState.toState_getMem, guSymR0Tail.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hu2_14, hu2_29, show (8#64 : Word).toNat % 64 = 8 from rfl, ↓reduceIte]
            rw [gu_merkle_hiBit_eq _ (hdig_lt 170 (by decide)), hmkParts.2.2]
        · have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * j)).toNat = 0x2000 + 32 * j := by
            rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * j) + 8#64).toNat = 0x2000 + 32 * j + 8 := by
            rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
          have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * j) + 16#64).toNat = 0x2000 + 32 * j + 16 := by
            rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
          exact ⟨(hmemAll _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev j (by omega)).1,
                 (hmemAll _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev j (by omega)).2.1,
                 (hmemAll _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev j (by omega)).2.2⟩,
      hregAll, hmemAll⟩
  | succ r ih =>
    intro i hir s hraw hdigs hmid hpc ha0 ha2 ha3 ha4 ha5 ha6 ht3 hprev
    have hi170 : i < 170 := by omega
    have hdigA_N : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (10 + i))).toNat = 0x1800 + 8 * (10 + i) := by
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdstN : (ADDR_NARR + BitVec.ofNat 64 (32 * i)).toNat = 0x2000 + 32 * i := by
      rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    -- `[68..70]`
    have hstH := symRun_reloc guSymR0Head guIndepR0Head
      (by simpa [guR0Head, guSlice] using CodeAt.sub hcode 68 3 (by decide)) s hpc
      (by simp only [Result.obligs, guSymR0Head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            ha5, BitVec.add_zero, and_true]
          exact accessValid_of_nat _ 8 (by rw [hdigA_N]; unfold MEMORY_BYTES; omega) (by rw [hdigA_N]; omega))
    set u1 := guSymR0Head.res.st.toState s _ with hu1
    have hregH : RegsPreserved [.x5, .x29] s u1 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemR0Head s _
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (digs.getD (10 + i) 0) := by
      simp only [hu1, SymState.toState_getReg, guSymR0Head.res, RegFile.get, E.eval, BinOp.eval, ha5, BitVec.add_zero]
      exact hdigs (10 + i) (by omega)
    -- Dispatch `i < 134` (chain-like: run `guR0Mid` `[71..78]`) vs `134 ≤ i` (merkle: jump to `[79]`)
    have hto79 : ∃ u1m : MachineState, ∃ stM : Nat, ∃ top : Word,
        stM ≤ 8 ∧ Steps image u1 stM stM u1m ∧
        u1m.pc = base + BitVec.ofNat 64 (4 * 79) ∧
        u1m.getReg .x29 = top ∧
        RegsPreserved [.x5, .x29] u1 u1m ∧
        (∀ a, u1m.getMem a = u1.getMem a) ∧
        ((raw.extractLsb' (120 * i) 120).extractLsb' 0 64 = nodeLo0 (guNodeAt raw digs i) ∧
         (((raw.extractLsb' (120 * i) 120).extractLsb' 64 56).zeroExtend 64 ||| (top <<< 56)) = nodeLo1 (guNodeAt raw digs i) ∧
         (top >>> 8) = BitVec.ofNat 64 (nodeHiBit (guNodeAt raw digs i))) := by
      by_cases hi134 : i < 134
      · have hultT : (BitVec.ofNat 64 i).ult 134#64 = true := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (134#64 : Word).toNat = 134 from rfl, decide_eq_true hi134]
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 71) := by
          simp only [hu1, SymState.toState_pc, guSymR0Head.res, E.eval, BinOp.eval, CmpOp.eval, ha3, hultT, ↓reduceIte]
          rw [show ((1 : Word) == 0#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 i := (hregH .x13 (by decide)).trans ha3
        have hu1_16 : u1.getReg .x16 = ADDR_NARR := (hregH .x16 (by decide)).trans ha6
        have hmid1 : GuMidAt u1 raw (digs.getD 9 0) :=
          ⟨(hmemH _).trans hmid.1, (hmemH _).trans hmid.2.1, (hmemH _).trans hmid.2.2⟩
        obtain ⟨hvalM, hbitM⟩ := gu_mid_bit_extract hmid1 i hi134
        have hstM := symRun_reloc guSymR0Mid guIndepR0Mid
          (by simpa [guR0Mid, guSlice] using CodeAt.sub hcode 71 8 (by decide)) u1 hu1pc
          (by simp only [Result.obligs, guSymR0Mid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                BinOp.eval, hu1_13, hu1_16, show (6#64 : Word).toNat % 64 = 6 from rfl,
                show (3#64 : Word).toNat % 64 = 3 from rfl, and_true]; exact hvalM)
        set u1m := guSymR0Mid.res.st.toState u1 _ with hu1m
        have hregM : RegsPreserved [.x5, .x29] u1 u1m := SymState.regsPreserved (by decide) u1 _
        have hmemM : ∀ a, u1m.getMem a = u1.getMem a := SymState.memEq_of_nil guMemR0Mid u1 _
        set b120 := if i < 128 then raw.getLsbD (BIT_OFF_MID + i) else (digs.getD 9 0).testBit (i - 128)
        set top : Word := (BitVec.ofNat 64 (digs.getD (10 + i) 0) <<< 1) ||| BitVec.ofNat 64 (if b120 then 1 else 0)
        have hndCh : guNodeAt raw digs i = mkChainNode (raw.extractLsb' (120 * i) 120) b120 (digs.getD (10 + i) 0) := by
          unfold guNodeAt; rw [dif_pos hi134]; unfold mkDecodedSig ParsedSig.chainLike
          by_cases h5 : i < 5
          · simp only [show i < N_STEP1 by unfold N_STEP1; omega, ↓reduceDIte]; rfl
          · simp only [show ¬(i < N_STEP1) by unfold N_STEP1; omega, ↓reduceDIte]
            have hadd : N_STEP1 + (i - N_STEP1) = i := by unfold N_STEP1; omega
            rw [hadd]
        refine ⟨u1m, 8, top, le_rfl,
          Steps.of_eq hstM (by rw [show guSymR0Mid.res.steps = 8 from rfl]) (by rw [show guSymR0Mid.res.cycles = 8 from rfl]),
          by simp only [hu1m, SymState.toState_pc, guSymR0Mid.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hu1m, SymState.toState_getReg, guSymR0Mid.res, RegFile.get, E.eval, BinOp.eval,
               hu1_13, hu1_16, hu1_29, show (6#64 : Word).toNat % 64 = 6 from rfl,
               show (3#64 : Word).toNat % 64 = 3 from rfl, show (1#64 : Word).toNat % 64 = 1 from rfl,
               bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64), hbitM]; rfl,
          hregM, hmemM,
          by rw [hndCh]; exact gu_mkChainNode_unified (raw.extractLsb' (120 * i) 120) b120 (digs.getD (10 + i) 0) (hdig_lt i (by omega))⟩
      · have hultF : (BitVec.ofNat 64 i).ult 134#64 = false := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (134#64 : Word).toNat = 134 from rfl, decide_eq_false hi134]
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 79) := by
          simp only [hu1, SymState.toState_pc, guSymR0Head.res, E.eval, BinOp.eval, CmpOp.eval, ha3, hultF,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          exact bv_reloc_off base _ _ _ rfl
        have hndMk : guNodeAt raw digs i = mkMerkleNode (raw.extractLsb' (120 * i) 120) (digs.getD (10 + i) 0) := by
          unfold guNodeAt; rw [dif_neg hi134, dif_pos (by omega : i < 171)]
          unfold mkDecodedSig; dsimp only
          rw [show N_CHAIN_LIKE + (i - 134) = i by unfold N_CHAIN_LIKE; omega, show 144 + (i - 134) = 10 + i by omega]
        have hmkP := mkMerkleNode_parts (raw.extractLsb' (120 * i) 120) (digs.getD (10 + i) 0) (hdig_lt i (by omega))
        refine ⟨u1, 0, BitVec.ofNat 64 (digs.getD (10 + i) 0), by decide, Steps.refl u1, hu1pc, hu1_29,
          fun _ _ => rfl, fun _ => rfl,
          by rw [hndMk]; exact ⟨hmkP.1, hmkP.2.1, by rw [gu_merkle_hiBit_eq _ (hdig_lt i (by omega)), hmkP.2.2]⟩⟩
    obtain ⟨u1m, stM, top, hstM_le, hstM, hu1mpc, hu1m_29, hregM, hmemM, htopParts⟩ := hto79
    have hmem1m : ∀ a, u1m.getMem a = s.getMem a := fun a => (hmemM a).trans (hmemH a)
    have hreg1m : RegsPreserved [.x5, .x29] s u1m := hregH.trans hregM (fun _ h => h) (fun _ h => h)
    -- `[79]`: jal t5, ld_pair (`hiLen = 7`, `94` cyc)
    obtain ⟨u2, hstLP, hu2pc, hu2_10, hu2_d0, hu2_d8, hregLP, hmemLP⟩ :=
      gu_call_ld_pair hcode hbase4 79 0x04400f6f#32 0x44#21 (by decide) gu_jal_79 rfl (by decide) u1m hu1mpc
        (BitVec.ofNat 64 (80 + 15 * i)) (ADDR_NARR + BitVec.ofNat 64 (32 * i)) top 7
        (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [hdstN]; omega) (by rw [hdstN]; omega)
        (by right; rw [hdstN, bv_ofNat_toNat_of_lt (by omega)]; omega)
        ((hreg1m .x10 (by decide)).trans ha0) ((hreg1m .x12 (by decide)).trans ha2)
        ((hreg1m .x14 (by decide)).trans ha4) hu1m_29
    have hraw1m : readBuffer u1m 80 S_BYTES = raw := readBuffer_of_memEq hraw hmem1m
    have hloParts := gu_lo120_parts_of_readBuffer hraw1m i (by omega)
    -- `[80..85]`
    have hu2_13 : u2.getReg .x13 = BitVec.ofNat 64 i := (hregLP .x13 (by decide)).trans ((hreg1m .x13 (by decide)).trans ha3)
    have hu2_14 : u2.getReg .x14 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := (hregLP .x14 (by decide)).trans ((hreg1m .x14 (by decide)).trans ha4)
    have hu2_15 : u2.getReg .x15 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (10 + i)) := (hregLP .x15 (by decide)).trans ((hreg1m .x15 (by decide)).trans ha5)
    have hu2_28 : u2.getReg .x28 = 171#64 := (hregLP .x28 (by decide)).trans ((hreg1m .x28 (by decide)).trans ht3)
    have hu2_29 : u2.getReg .x29 = top := (hregLP .x29 (by decide)).trans hu1m_29
    have hdst16N : (ADDR_NARR + BitVec.ofNat 64 (32 * i) + 16#64).toNat = 0x2000 + 32 * i + 16 := by
      rw [BitVec.toNat_add, hdstN, show (16#64 : Word).toNat = 16 from rfl]; omega
    have hstT := symRun_reloc guSymR0Tail guIndepR0Tail
      (by simpa [guR0Tail, guSlice] using CodeAt.sub hcode 80 6 (by decide)) u2 hu2pc
      (by simp only [Result.obligs, guSymR0Tail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hu2_14, and_true]
          exact accessValid_of_nat _ 8 (by rw [hdst16N]; unfold MEMORY_BYTES; omega) (by rw [hdst16N]; omega))
    set u3 := guSymR0Tail.res.st.toState u2 _ with hu3
    have hregT : RegsPreserved [.x7, .x13, .x14, .x15] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemT : MemEqOutside [(0x2000 + 32 * i + 16, 0x2000 + 32 * i + 24)] u2 u3 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [guSymR0Tail.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu2_14] at h1; rw [hdst16N] at h1; omega)]
    have hmem3 : MemEqOutside [(0x2000 + 32 * i, 0x2000 + 32 * (i + 1))] s u3 := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemT a (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; omega),
          hmemLP a (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [hdstN]; omega), hmem1m]
    have hreg3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x29, .x30] s u3 :=
      (hreg1m.mono (by decide)).trans
        ((hregLP.mono (by decide)).trans (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    have hlt171 : (BitVec.ofNat 64 i + 1#64).ult 171#64 = true := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, BitVec.ult,
        bv_ofNat_toNat_of_lt (by omega), show (171#64 : Word).toNat = 171 from rfl, decide_eq_true (by omega)]
    have hprev3 : ∀ j < i + 1, NodeAt u3 (ADDR_NARR + BitVec.ofNat 64 (32 * j)) (guNodeAt raw digs j) := fun j hj => by
      by_cases hji : j = i
      · subst hji
        refine ⟨?_, ?_, ?_⟩
        · rw [hmemT _ (by intro r hr; simp at hr; subst hr; rw [hdstN]; omega), hu2_d0,
            bv_ofNat_toNat_of_lt (by omega), hloParts.1, htopParts.1]
        · have hdst8N : (ADDR_NARR + BitVec.ofNat 64 (32 * j) + 8#64).toNat = 0x2000 + 32 * j + 8 := by
            rw [BitVec.toNat_add, hdstN, show (8#64 : Word).toNat = 8 from rfl]; omega
          rw [hmemT _ (by intro r hr; simp at hr; subst hr; rw [hdst8N]; omega), hu2_d8,
            bv_ofNat_toNat_of_lt (by omega), show (8 * 7) % 64 = 56 from rfl, hloParts.2, htopParts.2.1]
        · simp only [hu3, SymState.toState_getMem, guSymR0Tail.res, memEval, Addr.eval, E.eval,
            BinOp.eval, hu2_14, hu2_29, show (8#64 : Word).toNat % 64 = 8 from rfl, ↓reduceIte, htopParts.2.2]
      · have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * j)).toNat = 0x2000 + 32 * j := by
          rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * j) + 8#64).toNat = 0x2000 + 32 * j + 8 := by
          rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
        have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * j) + 16#64).toNat = 0x2000 + 32 * j + 16 := by
          rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
        exact ⟨(hmem3 _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev j (by omega)).1,
               (hmem3 _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev j (by omega)).2.1,
               (hmem3 _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev j (by omega)).2.2⟩
    obtain ⟨t, stRest, hstRest_le, hstRest, htpc, ht10, hnodes, hregRest, hmemRest⟩ :=
      ih (i + 1) (by omega) u3
        (readBuffer_of_memEqOutside hraw hmem3 (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; omega))
        (hdigs.of_memEqOutside (by decide) hmem3 (by intro r hr; simp at hr; subst hr; omega))
        (hmid.of_memEqOutside hmem3 (by intro r hr; simp at hr; subst hr; omega))
        (by simp only [hu3, SymState.toState_pc, guSymR0Tail.res, E.eval, BinOp.eval, CmpOp.eval,
              hu2_13, hu2_28, hlt171, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (by rw [hregT .x10 (by decide), hu2_10, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega))
        ((hreg3 .x12 (by decide)).trans ha2)
        (by simp only [hu3, SymState.toState_getReg, guSymR0Tail.res, RegFile.get, E.eval, BinOp.eval,
              hu2_13, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add])
        (by simp only [hu3, SymState.toState_getReg, guSymR0Tail.res, RegFile.get, E.eval, BinOp.eval, hu2_14]
            rw [BitVec.add_assoc, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
            exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega))
        (by simp only [hu3, SymState.toState_getReg, guSymR0Tail.res, RegFile.get, E.eval, BinOp.eval, hu2_15]
            rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
            exact congrArg (ADDR_SMALL_LIMBS + BitVec.ofNat 64 ·) (by omega))
        ((hreg3 .x16 (by decide)).trans ha6)
        ((hreg3 .x28 (by decide)).trans ht3)
        hprev3
    refine ⟨t, 3 + stM + 94 + 6 + stRest, by omega,
      Steps.of_eq (hstH.trans (hstM.trans (hstLP.trans (hstT.trans hstRest))))
        (by rw [show guSymR0Head.res.steps = 3 from rfl, show guSymR0Tail.res.steps = 6 from rfl]; omega)
        (by rw [show guSymR0Head.res.cycles = 3 from rfl, show guSymR0Tail.res.cycles = 6 from rfl]; omega),
      htpc, ht10, hnodes,
      hreg3.trans hregRest (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemRest a (by intro r hr; simp at hr; subst hr; omega),
            hmem3 a (by intro r hr; simp at hr; subst hr; omega)]⟩

/-! ### 2.2 Region 1 Loop (`[89..93]`): 5 Carried Remainders -/

private theorem gu_r1_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) (digs : List Nat) (hr1_lt : ∀ c < 5, digs.getD (4 + c) 0 < 2 ^ 24) :
    let p := mkDecodedSig raw digs
    ∀ (rem c : Nat) (_hcr : c + (rem + 1) = 5),
      ∀ (s : MachineState),
        readBuffer s 80 S_BYTES = raw →
        GuDigsAt s digs 181 →
        s.pc = base + BitVec.ofNat 64 (4 * 89) →
        s.getReg .x10 = BitVec.ofNat 64 (80 + 2565 + 13 * c) →
        s.getReg .x12 = 5#64 →
        s.getReg .x14 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) →
        s.getReg .x15 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (4 + c)) →
        s.getReg .x17 = 0x1848#64 →
        (∀ j (hj : j < c),
          s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * j)) =
            BitVec.ofNat 64 (p.carryRem ⟨j, by unfold N_CARRY_TOTAL; omega⟩ % 2 ^ 64) ∧
          s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * j) + 8#64) =
            BitVec.ofNat 64 (p.carryRem ⟨j, by unfold N_CARRY_TOTAL; omega⟩ / 2 ^ 64)) →
        ∃ t : MachineState,
          Steps image s (88 * (rem + 1)) (88 * (rem + 1)) t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 94) ∧
          (∀ j (hj : j < 5),
            t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * j)) =
              BitVec.ofNat 64 (p.carryRem ⟨j, by unfold N_CARRY_TOTAL; omega⟩ % 2 ^ 64) ∧
            t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * j) + 8#64) =
              BitVec.ofNat 64 (p.carryRem ⟨j, by unfold N_CARRY_TOTAL; omega⟩ / 2 ^ 64)) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x15, .x29, .x30] s t ∧
          MemEqOutside [(0x1090 + 16 * c, 0x10e0)] s t := by
  intro p rem
  have hcarry_eq : ∀ c (hc : c < 5), p.carryRem ⟨c, by unfold N_CARRY_TOTAL; omega⟩ =
      (raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat + digs.getD (4 + c) 0 * 2 ^ 104 := fun c hc => by
    dsimp only [p]; unfold ParsedSig.carryRem mkDecodedSig
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
  induction rem with
  | zero =>
    intro c hcr s hraw hdigs hpc ha0 ha2 ha4 ha5 ha7 hprev
    have hc : c = 4 := by omega
    subst hc
    have hstH := symRun_reloc guSymR1Head guIndepR1Head
      (by simpa [guR1Head, guSlice] using CodeAt.sub hcode 89 1 (by decide)) s hpc
      (by simp only [Result.obligs, guSymR1Head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            ha5, BitVec.add_zero, and_true]; decide)
    set u1 := guSymR1Head.res.st.toState s _ with hu1
    have hregH : RegsPreserved [.x29] s u1 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemR1Head s _
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (digs.getD 8 0) := by
      simp only [hu1, SymState.toState_getReg, guSymR1Head.res, RegFile.get, E.eval, BinOp.eval, ha5, BitVec.add_zero]
      exact hdigs 8 (by decide)
    obtain ⟨u2, hstLP, hu2pc, _, hu2_d0, hu2_d8, hregLP, hmemLP⟩ :=
      gu_call_ld_pair hcode hbase4 90 0x01800f6f#32 0x18#21 (by decide) gu_jal_90 rfl (by decide) u1
        (by simp only [hu1, SymState.toState_pc, guSymR1Head.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (BitVec.ofNat 64 (80 + 2565 + 13 * 4)) (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * 4))
        (BitVec.ofNat 64 (digs.getD 8 0)) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((hregH .x10 (by decide)).trans ha0) ((hregH .x12 (by decide)).trans ha2)
        ((hregH .x14 (by decide)).trans ha4) hu1_29
    have hcp := carryAt_parts (readBuffer_of_memEq hraw hmemH) 4 (digs.getD 8 0) (by decide) (hr1_lt 4 (by decide))
    have hu2_15 : u2.getReg .x15 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 8) :=
      (hregLP .x15 (by decide)).trans ((hregH .x15 (by decide)).trans ha5)
    have hu2_17 : u2.getReg .x17 = 0x1848#64 :=
      (hregLP .x17 (by decide)).trans ((hregH .x17 (by decide)).trans ha7)
    have hstT := symRun_reloc guSymR1Tail guIndepR1Tail
      (by simpa [guR1Tail, guSlice] using CodeAt.sub hcode 91 3 (by decide)) u2 hu2pc
      (by simp [Result.obligs, guSymR1Tail.res, Oblig.all])
    set t := guSymR1Tail.res.st.toState u2 _ with ht
    have hregT : RegsPreserved [.x14, .x15] u2 t := SymState.regsPreserved (by decide) u2 _
    have hmemT : ∀ a, t.getMem a = u2.getMem a := SymState.memEq_of_nil guMemR1Tail u2 _
    have hmemAll : MemEqOutside [(0x1090 + 16 * 4, 0x10e0)] s t := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemT, hmemLP a (by intro r hr; simp at hr; subst hr; omega), hmemH]
    refine ⟨t, Steps.of_eq (hstH.trans (hstLP.trans hstT))
        (by rw [show guSymR1Head.res.steps = 1 from rfl, show guSymR1Tail.res.steps = 3 from rfl])
        (by rw [show guSymR1Head.res.cycles = 1 from rfl, show guSymR1Tail.res.cycles = 3 from rfl]),
      by simp only [ht, SymState.toState_pc, guSymR1Tail.res, E.eval, BinOp.eval, CmpOp.eval, hu2_15, hu2_17]
         rw [show BitVec.ult (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 8) + 8#64) 0x1848#64 = false by decide]
         simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      fun j hj => by
        by_cases hj4 : j = 4
        · subst hj4
          rw [hcarry_eq 4 (by decide), hmemT, hmemT, hu2_d0, hu2_d8]
          exact ⟨by simpa using hcp.1, by simpa using hcp.2⟩
        · have ha0 : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * j)).toNat = 0x1090 + 16 * j := by
            rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          have ha8 : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * j) + 8#64).toNat = 0x1090 + 16 * j + 8 := by
            rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
          exact ⟨(hmemAll _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev j (by omega)).1,
                 (hmemAll _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev j (by omega)).2⟩,
      (hregH.mono (by decide)).trans
        ((hregLP.mono (by decide)).trans (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h),
      hmemAll⟩
  | succ r ih =>
    intro c hcr s hraw hdigs hpc ha0 ha2 ha4 ha5 ha7 hprev
    have hc4 : c < 4 := by omega
    have hdigA_N : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (4 + c))).toNat = 0x1800 + 8 * (4 + c) := by
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdstN : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c)).toNat = 0x1090 + 16 * c := by
      rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hstH := symRun_reloc guSymR1Head guIndepR1Head
      (by simpa [guR1Head, guSlice] using CodeAt.sub hcode 89 1 (by decide)) s hpc
      (by simp only [Result.obligs, guSymR1Head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            ha5, BitVec.add_zero, and_true]
          exact accessValid_of_nat _ 8 (by rw [hdigA_N]; unfold MEMORY_BYTES; omega) (by rw [hdigA_N]; omega))
    set u1 := guSymR1Head.res.st.toState s _ with hu1
    have hregH : RegsPreserved [.x29] s u1 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemR1Head s _
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (digs.getD (4 + c) 0) := by
      simp only [hu1, SymState.toState_getReg, guSymR1Head.res, RegFile.get, E.eval, BinOp.eval, ha5, BitVec.add_zero]
      exact hdigs (4 + c) (by omega)
    obtain ⟨u2, hstLP, hu2pc, hu2_10, hu2_d0, hu2_d8, hregLP, hmemLP⟩ :=
      gu_call_ld_pair hcode hbase4 90 0x01800f6f#32 0x18#21 (by decide) gu_jal_90 rfl (by decide) u1
        (by simp only [hu1, SymState.toState_pc, guSymR1Head.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (BitVec.ofNat 64 (80 + 2565 + 13 * c)) (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c))
        (BitVec.ofNat 64 (digs.getD (4 + c) 0)) 5 (by decide) (by decide)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [hdstN]; omega) (by rw [hdstN]; omega)
        (by right; rw [hdstN, bv_ofNat_toNat_of_lt (by omega)]; omega)
        ((hregH .x10 (by decide)).trans ha0) ((hregH .x12 (by decide)).trans ha2)
        ((hregH .x14 (by decide)).trans ha4) hu1_29
    have hcp := carryAt_parts (readBuffer_of_memEq hraw hmemH) c (digs.getD (4 + c) 0) (by omega) (hr1_lt c (by omega))
    have hu2_14 : u2.getReg .x14 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) :=
      (hregLP .x14 (by decide)).trans ((hregH .x14 (by decide)).trans ha4)
    have hu2_15 : u2.getReg .x15 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (4 + c)) :=
      (hregLP .x15 (by decide)).trans ((hregH .x15 (by decide)).trans ha5)
    have hu2_17 : u2.getReg .x17 = 0x1848#64 :=
      (hregLP .x17 (by decide)).trans ((hregH .x17 (by decide)).trans ha7)
    have hstT := symRun_reloc guSymR1Tail guIndepR1Tail
      (by simpa [guR1Tail, guSlice] using CodeAt.sub hcode 91 3 (by decide)) u2 hu2pc
      (by simp [Result.obligs, guSymR1Tail.res, Oblig.all])
    set u3 := guSymR1Tail.res.st.toState u2 _ with hu3
    have hregT : RegsPreserved [.x14, .x15] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemT : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil guMemR1Tail u2 _
    have hmem3 : MemEqOutside [(0x1090 + 16 * c, 0x1090 + 16 * (c + 1))] s u3 := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemT, hmemLP a (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [hdstN]; omega), hmemH]
    have hreg3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x15, .x29, .x30] s u3 :=
      (hregH.mono (by decide)).trans
        ((hregLP.mono (by decide)).trans (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    have ha5_next : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (4 + c)) + 8#64 =
        ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (4 + (c + 1))) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_SMALL_LIMBS + BitVec.ofNat 64 ·) (by omega)
    have hultT : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (4 + (c + 1)))).ult 0x1848#64 = true := by
      rw [BitVec.ult, BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl,
        bv_ofNat_toNat_of_lt (by omega), show (0x1848#64 : Word).toNat = 0x1848 from rfl]
      exact decide_eq_true (by omega)
    obtain ⟨t, hstRest, htpc, hcars, hregRest, hmemRest⟩ :=
      ih (c + 1) (by omega) u3
        (readBuffer_of_memEqOutside hraw hmem3 (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; omega))
        (hdigs.of_memEqOutside (by decide) hmem3 (by intro r hr; simp at hr; subst hr; omega))
        (by simp only [hu3, SymState.toState_pc, guSymR1Tail.res, E.eval, BinOp.eval, CmpOp.eval,
              hu2_15, hu2_17, ha5_next, hultT, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (by rw [hregT .x10 (by decide), hu2_10, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega))
        ((hreg3 .x12 (by decide)).trans ha2)
        (by simp only [hu3, SymState.toState_getReg, guSymR1Tail.res, RegFile.get, E.eval, BinOp.eval, hu2_14]
            rw [BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
            exact congrArg (ADDR_CARRY_REM + BitVec.ofNat 64 ·) (by omega))
        (by simp only [hu3, SymState.toState_getReg, guSymR1Tail.res, RegFile.get, E.eval, BinOp.eval, hu2_15, ha5_next])
        ((hreg3 .x17 (by decide)).trans ha7)
        (fun j hj => by
          by_cases hjc : j = c
          · subst hjc
            rw [hcarry_eq j (by omega), hmemT, hmemT, hu2_d0, hu2_d8,
              bv_ofNat_toNat_of_lt (by omega), show (8 * 5) % 64 = 40 from rfl]
            exact hcp
          · have ha0 : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * j)).toNat = 0x1090 + 16 * j := by
              rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
            have ha8 : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * j) + 8#64).toNat = 0x1090 + 16 * j + 8 := by
              rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
            exact ⟨(hmem3 _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev j (by omega)).1,
                   (hmem3 _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev j (by omega)).2⟩)
    refine ⟨t, Steps.of_eq (hstH.trans (hstLP.trans (hstT.trans hstRest)))
        (by rw [show guSymR1Head.res.steps = 1 from rfl, show guSymR1Tail.res.steps = 3 from rfl]; omega)
        (by rw [show guSymR1Head.res.cycles = 1 from rfl, show guSymR1Tail.res.cycles = 3 from rfl]; omega),
      htpc, hcars,
      hreg3.trans hregRest (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemRest a (by intro r hr; simp at hr; subst hr; omega),
            hmem3 a (by intro r hr; simp at hr; subst hr; omega)]⟩

/-! ### 2.3 Phase 3 Spec (`[60..95]`) -/

theorem gu_phase3_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) (digs : List Nat)
    (hdig_r0 : ∀ i < 171, digs.getD (10 + i) 0 < 256)
    (hdig_r1 : ∀ c < 5, digs.getD (4 + c) 0 < 2 ^ 24)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 60))
    (hraw : readBuffer s 80 S_BYTES = raw)
    (hdigs : GuDigsAt s digs 181)
    (hm0 : s.getMem 0x1fe8#64 = raw.extractLsb' BIT_OFF_MID 64)
    (hm1 : s.getMem 0x1ff0#64 = raw.extractLsb' (BIT_OFF_MID + 64) 64)
    (ha6 : s.getReg .x16 = ADDR_NARR)
    (ha7 : s.getReg .x17 = 0x1848#64) :
    let p := mkDecodedSig raw digs
    ∃ t : MachineState, ∃ st : Nat,
      st ≤ 19500 ∧ Steps image s st st t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      t.getReg .x10 = 1#64 ∧
      (∀ j < 171, NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * j)) (guNodeAt raw digs j)) ∧
      (∀ j (hj : j < 5),
        t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * j)) =
          BitVec.ofNat 64 (p.carryRem ⟨j, by unfold N_CARRY_TOTAL; omega⟩ % 2 ^ 64) ∧
        t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * j) + 8#64) =
          BitVec.ofNat 64 (p.carryRem ⟨j, by unfold N_CARRY_TOTAL; omega⟩ / 2 ^ 64)) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1090, 0x10e0), (0x1ff8, 0x3560)] s t := by
  intro p
  -- `[60..67]`: store `mid[2] = digs[9]` at `0x1ff8`, initialize Region 0 loop
  have hstI := symRun_reloc guSymP3Init guIndepP3Init
    (by simpa [guP3Init, guSlice] using CodeAt.sub hcode 60 8 (by decide)) s hpc
    (by simp only [Result.obligs, guSymP3Init.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, ha6, ha7, BitVec.add_zero, and_true]; decide)
  set u1 := guSymP3Init.res.st.toState s _ with hu1
  have hregI : RegsPreserved [.x5, .x10, .x12, .x13, .x14, .x15, .x28] s u1 := SymState.regsPreserved (by decide) s _
  have hmemI : MemEqOutside [(0x1ff8, 0x2000)] s u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [guSymP3Init.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, ha6] at h1; change a.toNat = 0x1ff8 at h1; omega)]
  have hmid1 : GuMidAt u1 raw (digs.getD 9 0) :=
    ⟨(hmemI 0x1fe8#64 (by intro r hr; simp at hr; subst hr; decide)).trans hm0,
     (hmemI 0x1ff0#64 (by intro r hr; simp at hr; subst hr; decide)).trans hm1,
     by rw [hu1, SymState.toState_getMem]
        have hm : memEval s guSymP3Init.res.st.mem 0x1ff8#64 =
            if 0x1ff8#64 = s.getReg .x16 + 18446744073709551608#64 then s.getMem (s.getReg .x17) else s.getMem 0x1ff8#64 := rfl
        rw [hm, ha6, ha7, show (ADDR_NARR + 18446744073709551608#64 : Word) = 0x1ff8#64 by decide, if_pos rfl,
            show (0x1848#64 : Word) = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 9) by decide]
        exact hdigs 9 (by decide)⟩
  -- `[68..85]`: Region 0 unified 171-node loop
  obtain ⟨u2, stR0, hstR0_le, hstR0, hu2pc, hu2_10, hnodes2, hregR0, hmemR0⟩ :=
    gu_r0_loop_spec hcode hbase4 raw digs hdig_r0 170 0 (by decide) u1
      (readBuffer_of_memEqOutside hraw hmemI (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; decide))
      (hdigs.of_memEqOutside (by decide) hmemI (by intro r hr; simp at hr; subst hr; omega))
      hmid1
      (by simp only [hu1, SymState.toState_pc, guSymP3Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu1, guSymP3Init.res, RegFile.get, E.eval])
      (by simp [hu1, guSymP3Init.res, RegFile.get, E.eval])
      (by simp [hu1, guSymP3Init.res, RegFile.get, E.eval])
      (by simp only [hu1, SymState.toState_getReg, guSymP3Init.res, RegFile.get, E.eval, BinOp.eval, ha6, BitVec.add_zero]; decide)
      (by simp only [hu1, SymState.toState_getReg, guSymP3Init.res, RegFile.get, E.eval, BinOp.eval, ha7]; decide)
      ((hregI .x16 (by decide)).trans ha6)
      (by simp [hu1, guSymP3Init.res, RegFile.get, E.eval])
      (fun j hj => by omega)
  have hu2_17 : u2.getReg .x17 = 0x1848#64 := (hregR0 .x17 (by decide)).trans ((hregI .x17 (by decide)).trans ha7)
  -- `[86..88]`: Region 1 setup
  have hstR1I := symRun_reloc guSymR1Init guIndepR1Init
    (by simpa [guR1Init, guSlice] using CodeAt.sub hcode 86 3 (by decide)) u2 hu2pc
    (by simp [Result.obligs, guSymR1Init.res, Oblig.all])
  set u3 := guSymR1Init.res.st.toState u2 _ with hu3
  have hregR1I : RegsPreserved [.x12, .x14, .x15] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemR1I : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil guMemR1Init u2 _
  have hmem_s3 : MemEqOutside [(0x1ff8, 0x3560)] s u3 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    rw [hmemR1I, hmemR0 a (by intro r hr; simp at hr; subst hr; omega),
        hmemI a (by intro r hr; simp at hr; subst hr; omega)]
  -- `[89..93]`: Region 1 loop (5 carries)
  obtain ⟨u4, hstR1, hu4pc, hcars4, hregR1, hmemR1⟩ :=
    gu_r1_loop_spec hcode hbase4 raw digs hdig_r1 4 0 (by decide) u3
      (readBuffer_of_memEqOutside hraw hmem_s3 (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; decide))
      (hdigs.of_memEqOutside (by decide) hmem_s3 (by intro r hr; simp at hr; subst hr; omega))
      (by simp only [hu3, SymState.toState_pc, guSymR1Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by rw [hregR1I .x10 (by decide), hu2_10])
      (by simp [hu3, guSymR1Init.res, RegFile.get, E.eval])
      (by simp only [hu3, SymState.toState_getReg, guSymR1Init.res, RegFile.get, E.eval, BinOp.eval, hu2_17]; decide)
      (by simp only [hu3, SymState.toState_getReg, guSymR1Init.res, RegFile.get, E.eval, BinOp.eval, hu2_17]; decide)
      ((hregR1I .x17 (by decide)).trans hu2_17)
      (fun j hj => by omega)
  -- `[94]`: addi a0, zero, 1
  have hstRet := symRun_reloc guSymP3Ret guIndepP3Ret
    (by simpa [guP3Ret, guSlice] using CodeAt.sub hcode 94 1 (by decide)) u4 hu4pc
    (by simp [Result.obligs, guSymP3Ret.res, Oblig.all])
  set u5 := guSymP3Ret.res.st.toState u4 _ with hu5
  have hregRet : RegsPreserved [.x10] u4 u5 := SymState.regsPreserved (by decide) u4 _
  have hmemRet : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil guMemP3Ret u4 _
  -- `[95]`: jr t6
  have hjr := gu_jr hcode 95 0x000f8067#32 .x31 gu_jr_95 rfl u5
    (by simp only [hu5, SymState.toState_pc, guSymP3Ret.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
  set t := u5.setPC (u5.getReg .x31 &&& ~~~1#64) with ht
  have hregAll : RegsPreserved callerClob s u5 :=
    (hregI.mono (by decide)).trans
      ((hregR0.mono (by decide)).trans
        ((hregR1I.mono (by decide)).trans
          ((hregR1.mono (by decide)).trans (hregRet.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have hu5_31 : u5.getReg .x31 = s.getReg .x31 :=
    (hregRet .x31 (by decide)).trans ((hregR1 .x31 (by decide)).trans ((hregR1I .x31 (by decide)).trans
      ((hregR0 .x31 (by decide)).trans (hregI .x31 (by decide)))))
  refine ⟨t, 8 + stR0 + 3 + 440 + 1 + 1, by clear * - hstR0_le; omega,
    Steps.of_eq (hstI.trans (hstR0.trans (hstR1I.trans (hstR1.trans (hstRet.trans hjr)))))
      (by rw [show guSymP3Init.res.steps = 8 from rfl, show guSymR1Init.res.steps = 3 from rfl,
              show guSymP3Ret.res.steps = 1 from rfl]; clear * -; omega)
      (by rw [show guSymP3Init.res.cycles = 8 from rfl, show guSymR1Init.res.cycles = 3 from rfl,
              show guSymP3Ret.res.cycles = 1 from rfl]; clear * -; omega),
    by change u5.getReg .x31 &&& ~~~1#64 = _; rw [hu5_31],
    by rw [ht, MachineState.getReg_setPC]; simp [hu5, guSymP3Ret.res, RegFile.get, E.eval],
    fun j hj => by
      have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * j)).toNat = 0x2000 + 32 * j := by
        rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * j) + 8#64).toNat = 0x2000 + 32 * j + 8 := by
        rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
      have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * j) + 16#64).toNat = 0x2000 + 32 * j + 16 := by
        rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
      exact ⟨by rw [ht, MachineState.getMem_setPC, hmemRet, hmemR1 _ (by intro r hr; simp at hr; subst hr; omega), hmemR1I]
                exact (hnodes2 j hj).1,
             by rw [ht, MachineState.getMem_setPC, hmemRet, hmemR1 _ (by intro r hr; simp at hr; subst hr; omega), hmemR1I]
                exact (hnodes2 j hj).2.1,
             by rw [ht, MachineState.getMem_setPC, hmemRet, hmemR1 _ (by intro r hr; simp at hr; subst hr; omega), hmemR1I]
                exact (hnodes2 j hj).2.2⟩,
    fun j hj => ⟨by rw [ht, MachineState.getMem_setPC, hmemRet]; exact (hcars4 j hj).1,
                 by rw [ht, MachineState.getMem_setPC, hmemRet]; exact (hcars4 j hj).2⟩,
    fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hregAll r hr,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [ht, MachineState.getMem_setPC, hmemRet,
          hmemR1 a (by intro r hr; simp at hr; subst hr; omega),
          hmem_s3 a (by intro r hr; simp at hr; subst hr; omega)]⟩

/-! ============================================================================
    SECTION 3: Complete Self-Contained Drop-In Specification `golfUnpackSig_spec`
    ============================================================================ -/

/-- Complete specification of `CODE_golf_unpack_sig` (`123` insns = `492 B`), 100% self-contained
    (zero external `jal` calls), PC-independent, zero stack writes, matching `VfUnpackSigProof.unpackSig_spec`
    bit-for-bit against `Codec.decodeSig` with `st ≤ 40000 ∧ cyc ≤ 53000`. -/
theorem golfUnpackSig_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig)
    (hbase4 : base.toNat % 4 = 0) (raw : Sig)
    (s : MachineState) (hpc : s.pc = base)
    (hro : RodataAt s) (hraw : readBuffer s 80 S_BYTES = raw)
    (_hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (_hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (_hspHi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 40000 ∧ cyc ≤ 53000 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeSig raw with
       | none => t.getReg .x10 = 0#64
       | some p => t.getReg .x10 = 1#64 ∧ SigInMem t p) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3560), (sp.toNat - 80, sp.toNat)] s t := by
  intro sp
  -- Phase 1 (`[0..19]`): `r`, `mid0`, `mid1`, 42 limbs
  obtain ⟨u1, st1, hst1_le, hst1, hu1pc, hu1_31, hu1_16, hu1_17, hu1_13, hu1_r, hu1_m0, hu1_m1, hlim1, hreg1, hmem1⟩ :=
    gu_phase1_spec hcode hbase4 raw s hpc hraw
  have hro1 : RodataAt u1 :=
    hro.of_memEqOutside hmem1 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (unfold RODATA_LO; omega))
  -- Phase 2 (`[20..59]`): 48-batch decode + canonical check
  obtain ⟨u2, st2, cyc2, hst2_le, hcyc2_le, hst2, hu2pc, hu2_10, hdigs2, hctrs2, hreg2, hu2_16, hu2_17, hu2_31, hmem2⟩ :=
    gu_phase2_spec hcode hbase4 raw u1 hu1pc hro1 hu1_13 hu1_16 hu1_17 hlim1
  set smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
  set digs := FracCodec.decode smallRadList smallVal
  have hreg12 : RegsPreserved callerClob s u2 := hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)
  have hmem12 : MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3560)] s u2 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hmem2 a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega),
        hmem1 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
  by_cases hok : smallVal < smallRadList.prod
  · -- Valid signature: `decodeSig raw = some p`, execute Phase 3 (`[60..95]`)
    have hdec : decodeSig raw = some (mkDecodedSig raw digs) := by
      unfold decodeSig; dsimp only; unfold FracCodec.decodeChecked; rw [if_pos hok]
    set p := mkDecodedSig raw digs
    have hp_enc : Encodable p := decodeSig_encodable hdec
    have hr0_lt : ∀ i < 171, digs.getD (10 + i) 0 < 256 := fun i hi =>
      lt_trans (smallDig_lt hok (10 + i) (by omega)) (smallRadList_getD_lt_256 (10 + i) (by omega) (by omega))
    have hr1_lt : ∀ c < 5, digs.getD (4 + c) 0 < 2 ^ 24 := fun c hc =>
      lt_trans (smallDig_lt hok (4 + c) (by omega)) (smallRadList_getD_carry c hc)
    have hraw2 : readBuffer u2 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside hraw hmem12 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (right; unfold S_BYTES; decide))
    have hm0_2 : u2.getMem 0x1fe8#64 = raw.extractLsb' BIT_OFF_MID 64 :=
      (hmem2 0x1fe8#64 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hu1_m0
    have hm1_2 : u2.getMem 0x1ff0#64 = raw.extractLsb' (BIT_OFF_MID + 64) 64 :=
      (hmem2 0x1ff0#64 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hu1_m1
    obtain ⟨t, st3, hst3_le, hst3, htpc, ht10, hnodes, hcars, hreg3, hmem3⟩ :=
      gu_phase3_spec hcode hbase4 raw digs hr0_lt hr1_lt u2 (by rw [if_pos hok] at hu2pc; exact hu2pc) hraw2 hdigs2 hm0_2 hm1_2 hu2_16 hu2_17
    have hsig : SigInMem t p := by
      have hrLo : t.getMem ADDR_R97 = p.r.extractLsb' 0 64 := by
        rw [hmem3 ADDR_R97 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide),
            hmem2 ADDR_R97 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)]
        exact (hu1_r digs).1
      have hrHi : t.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 32).setWidth 64 := by
        rw [hmem3 (ADDR_R97 + 8#64) (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide),
            hmem2 (ADDR_R97 + 8#64) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)]
        exact (hu1_r digs).2
      have hctrs : ∀ l : Fin 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.rHt l) := fun l => by
        have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)).toNat = 0x1070 + 8 * l.val := by
          rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [hmem3 _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)]
        exact hctrs2 l.val l.isLt
      refine ⟨hp_enc, hrLo, hrHi, hctrs,
        by have h := (hcars 0 (by decide)).1
           rw [show ADDR_CARRY_REM + BitVec.ofNat 64 (16 * 0) = ADDR_CARRY_REM by decide] at h
           exact h,
        by have h := (hcars 0 (by decide)).2
           rw [show ADDR_CARRY_REM + BitVec.ofNat 64 (16 * 0) + 8#64 = ADDR_CARRY_REM + 8#64 by decide] at h
           exact h,
        fun l => by
          have h := (hcars (l.val + 1) (by omega)).1
          have hc : p.carryRem ⟨l.val + 1, by unfold N_CARRY_TOTAL; omega⟩ = p.auth0Rem l := by
            unfold ParsedSig.carryRem; simp
          rw [hc] at h; exact h,
        fun l => by
          have h := (hcars (l.val + 1) (by omega)).2
          have hc : p.carryRem ⟨l.val + 1, by unfold N_CARRY_TOTAL; omega⟩ = p.auth0Rem l := by
            unfold ParsedSig.carryRem; simp
          rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, hc] at h
          exact h,
        fun i => by
          have hi : i.val < 134 := by have := i.isLt; unfold N_STEP1 at this; omega
          have h := hnodes i.val (by omega)
          unfold guNodeAt at h; rw [dif_pos hi] at h
          have hc : (mkDecodedSig raw digs).chainLike ⟨i.val, by unfold N_CHAIN_LIKE; omega⟩ = p.step1 i := by
            unfold ParsedSig.chainLike; rw [dif_pos i.isLt]
          rw [hc] at h; exact h,
        fun i => by
          have hi : 5 + i.val < 134 := by have := i.isLt; unfold N_CHAINS at this; omega
          have h := hnodes (5 + i.val) (by omega)
          unfold guNodeAt at h; rw [dif_pos hi] at h
          have hc : (mkDecodedSig raw digs).chainLike ⟨5 + i.val, by unfold N_CHAIN_LIKE; omega⟩ = p.chains i := by
            unfold ParsedSig.chainLike; rw [dif_neg (by dsimp only; unfold N_STEP1; omega)]
            exact congrArg p.chains (Fin.ext (by dsimp only; unfold N_STEP1; omega))
          rw [hc] at h; exact h,
        fun j => by
          have hj : j.val < 37 := j.isLt
          have h := hnodes (134 + j.val) (by omega)
          unfold guNodeAt at h
          rw [dif_neg (by omega : ¬(134 + j.val < 134)), dif_pos (by omega : 134 + j.val < 171)] at h
          have hm : (mkDecodedSig raw digs).merkle ⟨134 + j.val - 134, by unfold N_MERKLE_UNCARRY; omega⟩ = p.merkle j :=
            congrArg p.merkle (Fin.ext (by dsimp only; omega))
          rw [hm] at h; exact h⟩
    refine ⟨t, st1 + st2 + st3, st1 + cyc2 + st3,
      by clear * - hst1_le hst2_le hst3_le; omega, by clear * - hst1_le hcyc2_le hst3_le; omega,
      (hst1.trans hst2).trans hst3,
      by rw [htpc, hu2_31, hu1_31],
      by rw [hdec]; exact ⟨ht10, hsig⟩,
      hreg12.trans hreg3 (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmem3 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
            hmem12 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)]⟩
  · -- Invalid signature: `decodeSig raw = none`, `u2` is already at `[95]` (`jr t6`) with `a0 = 0`
    have hdec : decodeSig raw = none := by
      unfold decodeSig; dsimp only; unfold FracCodec.decodeChecked; rw [if_neg hok]
    have hjr := gu_jr hcode 95 0x000f8067#32 .x31 gu_jr_95 rfl u2 (by rw [if_neg hok] at hu2pc; exact hu2pc)
    set t := u2.setPC (u2.getReg .x31 &&& ~~~1#64) with ht
    refine ⟨t, st1 + st2 + 1, st1 + cyc2 + 1,
      by clear * - hst1_le hst2_le; omega, by clear * - hst1_le hcyc2_le; omega,
      (hst1.trans hst2).trans hjr,
      by change u2.getReg .x31 &&& ~~~1#64 = _; rw [hu2_31, hu1_31],
      by rw [hdec, ht, MachineState.getReg_setPC, hu2_10, if_neg hok],
      fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hreg12 r hr,
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [ht, MachineState.getMem_setPC,
            hmem12 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.GolfUnpackSig
