import ShrincsGolfCandidate.M167_2832.Machine.Millicode
import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0m1

/-!
# `M167_2832` Complete `CODE_unpack_sig` Specification (`VfUnpackSigProof.lean`)

Composes `VfUnpackSigSmall`, `VfUnpackSigR2`, `VfUnpackSigR0c`, and `VfUnpackSigR0m1`
with stack save/restore to prove `unpackSig_spec` matching `Codec.decodeSig` bit-for-bit.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigProof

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
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall

set_option maxRecDepth 8000
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR2
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0c
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0m1
open ShrincsGolfCandidate.M167_2832.Machine.Millicode

private def usR0mInit  : List (BitVec 32) := sliceCode CODE_unpack_sig 168 2
private def usR1Init   : List (BitVec 32) := sliceCode CODE_unpack_sig 186 4
private def usOkExit   : List (BitVec 32) := sliceCode CODE_unpack_sig 208 2
private def usFailExit : List (BitVec 32) := sliceCode CODE_unpack_sig 210 1

shrincs_block usSymR0mInit  := symRun {} usR0mInit  0x1000#64 4
shrincs_block usSymR1Init   := symRun {} usR1Init   0x1000#64 6
shrincs_block usSymOkExit   := symRun {} usOkExit   0x1000#64 4
shrincs_block usSymFailExit := symRun {} usFailExit 0x1000#64 4

private theorem usIndepR0mInit  : allPcIndep usR0mInit  = true := rfl
private theorem usIndepR1Init   : allPcIndep usR1Init   = true := rfl
private theorem usIndepOkExit   : allPcIndep usOkExit   = true := rfl
private theorem usIndepFailExit : allPcIndep usFailExit = true := rfl

private theorem usMemR0mInit  : usSymR0mInit.res.st.mem  = [] := rfl
private theorem usMemR1Init   : usSymR1Init.res.st.mem   = [] := rfl
private theorem usMemOkExit   : usSymOkExit.res.st.mem   = [] := rfl
private theorem usMemFailExit : usSymFailExit.res.st.mem = [] := rfl


/-! ### Stack Restore (`[226..236]`) and Complete `unpackSig_spec` -/

private theorem us_restore_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hrs : CodeAt image (base + 0xa78#64) Millicode.CODE_mrest)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s u : MachineState) (hupc : u.pc = base + BitVec.ofNat 64 (4 * 211))
    (hu_sp : u.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 80))
    (hkeep : u.getReg .x3 = s.getReg .x3 ∧ u.getReg .x4 = s.getReg .x4 ∧
             u.getReg .x24 = s.getReg .x24 ∧ u.getReg .x25 = s.getReg .x25 ∧
             u.getReg .x26 = s.getReg .x26 ∧ u.getReg .x27 = s.getReg .x27)
    (hsaved :
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 0)) = s.getReg .x1 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 1)) = s.getReg .x8 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 2)) = s.getReg .x9 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 3)) = s.getReg .x18 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 4)) = s.getReg .x19 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 5)) = s.getReg .x20 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 6)) = s.getReg .x21 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 7)) = s.getReg .x22 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 8)) = s.getReg .x23)
    (hsp_eq : s.getReg .x2 = sp) :
    ∃ t : MachineState,
      Steps image u 13 13 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = u.getReg .x10 ∧
      RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = u.getMem a) := by
  have hspN : (BitVec.ofNat 64 (sp.toNat - 80)).toNat = sp.toNat - 80 :=
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  obtain ⟨t, hst, htpc, ht2, htsv, htoth, htmem⟩ :=
    mepilogue_spec hcode hrs 211 8 (by decide) 0x05000293#32 0x7380006f#32 0x050#12 0x738#21
      rfl rfl rfl rfl (by rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide))
      u hupc _ hu_sp (by rw [hspN]; omega) (by rw [hspN]; unfold RODATA_LO at hspHi; omega)
  have hslotEq : ∀ k, BitVec.ofNat 64 (sp.toNat - 80) + BitVec.ofNat 64 (8 * k) =
      BitVec.ofNat 64 (sp.toNat - 80 + 8 * k) := fun k => bv_ofNat_add _ _
  have hsv' : ∀ k, k ≤ 8 → u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) = s.getReg (savedReg k) := by
    intro k hk
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsaved
    interval_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
  have hsp_back : BitVec.ofNat 64 (sp.toNat - 80) + signExtend12 0x050#12 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hspN, show (signExtend12 0x050#12 : Word).toNat = 80 from rfl,
      Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)]; omega
  have hnsv : ∀ r : Reg, (r = .x0 ∨ r = .x3 ∨ r = .x4 ∨ r = .x10 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27) →
      ∀ i, i ≤ 8 → r ≠ savedReg i := fun r hr i hi => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases i <;> decide
  refine ⟨t, hst, by rw [htpc, show BitVec.ofNat 64 (sp.toNat - 80) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 0) from rfl,
      hsaved.1],
    htoth .x10 (by decide) (by decide) (hnsv .x10 (by simp)), fun r hr => ?_, htmem⟩
  have hnot : r = .x2 ∨ (∃ i, i < 9 ∧ r = savedReg i) ∨ r = .x0 ∨ r = .x3 ∨ r = .x4 ∨
      r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 := by
    revert hr; cases r <;> decide
  rcases hnot with rfl | ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ht2, hsp_back, hsp_eq]
  · rw [htsv i (by omega), hslotEq, hsv' i (by omega)]
  · simp [MachineState.getReg]
  · rw [htoth .x3 (by decide) (by decide) (hnsv .x3 (by simp)), hkeep.1]
  · rw [htoth .x4 (by decide) (by decide) (hnsv .x4 (by simp)), hkeep.2.1]
  · rw [htoth .x24 (by decide) (by decide) (hnsv .x24 (by simp)), hkeep.2.2.1]
  · rw [htoth .x25 (by decide) (by decide) (hnsv .x25 (by simp)), hkeep.2.2.2.1]
  · rw [htoth .x26 (by decide) (by decide) (hnsv .x26 (by simp)), hkeep.2.2.2.2.1]
  · rw [htoth .x27 (by decide) (by decide) (hnsv .x27 (by simp)), hkeep.2.2.2.2.2]

/-- Complete specification of `CODE_unpack_sig` (`0x1ccc`, 237 insns). -/
theorem unpackSig_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hsv : CodeAt image (base + 0xa40#64) Millicode.CODE_msave)
    (hrs : CodeAt image (base + 0xa78#64) Millicode.CODE_mrest)
    (hllb : CodeAt image (base - 0x94#64) CODE_load_le_bytes)
    (hll15 : CodeAt image (base - 0x68#64) CODE_load_le_15)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (raw : Sig)
    (s : MachineState) (hpc : s.pc = base)
    (hro : RodataAt s) (hraw : readBuffer s 80 S_BYTES = raw)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 51000 ∧ cyc ≤ 59900 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeSig raw with
       | none => t.getReg .x10 = 0#64
       | some p => t.getReg .x10 = 1#64 ∧ SigInMem t p) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3560), (sp.toNat - 80, sp.toNat)] s t := by
  intro sp
  have hsp_eq : s.getReg .x2 = sp := rfl
  have hsp8' : sp.toNat % 8 = 0 := hsp8
  have hspLo' : 0x50000 ≤ sp.toNat := hspLo
  have hspHi' : sp.toNat ≤ RODATA_LO := hspHi
  have hsp_neg : ∀ k < 9, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - (80 - 8 * k)) =
      BitVec.ofNat 64 (sp.toNat - 80 + 8 * k) := fun k hk => by
    rw [hsp_eq, bv_add_neg_imm (by omega), show sp.toNat - (80 - 8 * k) = sp.toNat - 80 + 8 * k by omega]
  have hsp_toNat : ∀ k < 9, (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)).toNat = sp.toNat - 80 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi'; omega)
  have hsp_valid : ∀ k < 9, accessValid (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hsp_toNat k hk]; unfold MEMORY_BYTES RODATA_LO at *; omega) (by rw [hsp_toNat k hk]; omega)
  have hsp_ne : ∀ j k, j < 9 → k < 9 → j ≠ k →
      BitVec.ofNat 64 (sp.toNat - 80 + 8 * j) ≠ BitVec.ofNat 64 (sp.toNat - 80 + 8 * k) := fun j k hj hk hne heq => by
    have h1 := congrArg BitVec.toNat heq; rw [hsp_toNat j hj, hsp_toNat k hk] at h1; omega
  have hneg :
      s.getReg .x2 + (18446744073709551536#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 0) ∧
      s.getReg .x2 + (18446744073709551544#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 1) ∧
      s.getReg .x2 + (18446744073709551552#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 2) ∧
      s.getReg .x2 + (18446744073709551560#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 3) ∧
      s.getReg .x2 + (18446744073709551568#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 4) ∧
      s.getReg .x2 + (18446744073709551576#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 5) ∧
      s.getReg .x2 + (18446744073709551584#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 6) ∧
      s.getReg .x2 + (18446744073709551592#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 7) ∧
      s.getReg .x2 + (18446744073709551600#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 8) :=
    ⟨hsp_neg 0 (by decide), hsp_neg 1 (by decide), hsp_neg 2 (by decide), hsp_neg 3 (by decide),
     hsp_neg 4 (by decide), hsp_neg 5 (by decide), hsp_neg 6 (by decide), hsp_neg 7 (by decide),
     hsp_neg 8 (by decide)⟩
  -- `[0..1]` `addi sp,sp,-80; jal t0, msave+16` (shared millicode saves `ra, s0..s7`)
  have hspN : (BitVec.ofNat 64 (sp.toNat - 80)).toNat = sp.toNat - 80 :=
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi'; omega)
  obtain ⟨u1, hstSave, hu1pc', hu1_sp, hu1reg, hu1slot, hu1out⟩ :=
    mprologue_spec hcode hsv 0 8 (by decide) 0xfb010113#32 0x24d002ef#32 0xfb0#12 0xa4c#21
      rfl rfl rfl rfl (by rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide))
      (by rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * (0 + 1)) + 4#64 = BitVec.ofNat 64 (4 * (0 + 2)) from rfl]
          exact bv_ret_align hcode _)
      s (by rw [hpc]; exact (BitVec.add_zero _).symm) (BitVec.ofNat 64 (sp.toNat - 80))
      (by rw [show signExtend12 0xfb0#12 = (18446744073709551536#64 : Word) from rfl]; exact hneg.1)
      (by rw [hspN]; omega) (by rw [hspN]; unfold RODATA_LO at hspHi'; omega)
  have hregSave : RegsPreserved [.x2, .x5] s u1 := fun r hr =>
    hu1reg r (fun h => hr (by simp [h])) (fun h => hr (by simp [h]))
  have hslotEq : ∀ k, BitVec.ofNat 64 (sp.toNat - 80) + BitVec.ofNat 64 (8 * k) =
      BitVec.ofNat 64 (sp.toNat - 80 + 8 * k) := fun k => bv_ofNat_add _ _
  have hmemSave : MemEqOutside [(sp.toNat - 80, sp.toNat)] s u1 := by
    intro a ha
    exact hu1out a (fun i hi heq => by
      have h := ha _ (List.mem_cons_self ..)
      rw [heq, hslotEq i, hsp_toNat i (by omega)] at h; dsimp only at h; omega)
  have hsv' : ∀ k, k ≤ 8 → u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) = s.getReg (savedReg k) :=
    fun k hk => by rw [← hslotEq k]; exact hu1slot k hk
  have hsaved :
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 0)) = s.getReg .x1 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 1)) = s.getReg .x8 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 2)) = s.getReg .x9 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 3)) = s.getReg .x18 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 4)) = s.getReg .x19 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 5)) = s.getReg .x20 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 6)) = s.getReg .x21 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 7)) = s.getReg .x22 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 8)) = s.getReg .x23 :=
    ⟨hsv' 0 (by decide), hsv' 1 (by decide), hsv' 2 (by decide), hsv' 3 (by decide), hsv' 4 (by decide),
     hsv' 5 (by decide), hsv' 6 (by decide), hsv' 7 (by decide), hsv' 8 (by decide)⟩
  have hro1 : RodataAt u1 := hro.of_memEqOutside hmemSave (by intro r hr; simp at hr; subst hr; exact hspHi')
  have hraw1 : readBuffer u1 80 S_BYTES = raw :=
    readBuffer_of_memEqOutside hraw hmemSave (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; omega)
  -- `[10..110]` `unpackSig_small_spec`
  obtain ⟨u2, stSm, cycSm, hstSm_le, hcycSm_le, hstSm, hu2pc, hu2_19, hdigs2, hregSm, hmemSm⟩ :=
    unpackSig_small_spec hcode hllb hdml hbase4 raw u1
      hu1pc'
      hro1 hraw1
  set smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
  set digs := FracCodec.decode smallRadList smallVal
  by_cases hok : smallVal < smallRadList.prod
  · -- Valid signature: `decodeSig raw = some p`
    have hdec : decodeSig raw = some (mkDecodedSig raw digs) := by
      unfold decodeSig; dsimp only; unfold FracCodec.decodeChecked; rw [if_pos hok]
    set p := mkDecodedSig raw digs
    have hp_enc : Encodable p := decodeSig_encodable hdec
    have hmid7_lt : digs.getD 9 0 < 128 := smallDig_lt hok 9 (by decide)
    have hr0c_lt : ∀ i < 134, digs.getD (10 + i) 0 < 256 := fun i hi =>
      lt_trans (smallDig_lt hok (10 + i) (by omega)) (smallRadList_getD_lt_256 (10 + i) (by omega) (by omega))
    have hr0m_lt : ∀ j < 37, digs.getD (144 + j) 0 < 256 := fun j hj =>
      lt_trans (smallDig_lt hok (144 + j) (by omega)) (smallRadList_getD_lt_256 (144 + j) (by omega) (by omega))
    have hr1_lt : ∀ c < 5, digs.getD (4 + c) 0 < 2 ^ 24 := fun c hc =>
      lt_trans (smallDig_lt hok (4 + c) (by omega)) (smallRadList_getD_carry c hc)
    have hraw2 : readBuffer u2 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside hraw1 hmemSm (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (right; unfold S_BYTES; decide))
    -- `[111..151]` Region 2
    obtain ⟨u3, hstR2, hu3pc, hu3_8, hu3_9, hu3_18, hu3_19, hu3_20, hu3_21, hu3_22, hu3_23,
            hrLo3, hrHi3, hctrs3, hregR2, hmemR2⟩ :=
      us_region2_spec hcode hllb hbase4 raw digs hmid7_lt u2
        (by simpa [hok] using hu2pc) hraw2 hdigs2 hu2_19
    have hraw3 : readBuffer u3 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside hraw2 hmemR2 (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; decide)
    have hdigs3 : SmallDigsInMem u3 digs 181 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR2 _ (by intro r hr; simp at hr; subst hr; omega)]; exact hdigs2 k hk
    -- `[152..182]` Region 0c
    obtain ⟨u4, stR0c, hstR0c_le, hstR0c, hu4pc, hu4_8, hu4_20, hchain4, hregR0c, hmemR0c⟩ :=
      us_r0c_loop hcode hll15 hllb hbase4 raw digs hr0c_lt 133 0 (by decide) u3 hraw3 hdigs3 hu3pc
        hu3_8 hu3_9 hu3_18 hu3_19 (by simpa using hu3_20) hu3_21 hu3_22 hu3_23 (fun k hk => by omega)
    have hraw4 : readBuffer u4 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside hraw3 hmemR0c (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; decide)
    have hdigs4 : SmallDigsInMem u4 digs 181 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR0c _ (by intro r hr; simp at hr; subst hr; omega)]; exact hdigs3 k hk
    -- `[183..200]` Region 0m
    have hsub0mI : CodeAt image (base + BitVec.ofNat 64 (4 * 168)) usR0mInit := by
      simpa [usR0mInit] using CodeAt.sub hcode 168 2 (by decide)
    have hst0mI := symRun_reloc usSymR0mInit usIndepR0mInit hsub0mI u4 hu4pc
      (by simp [Result.obligs, usSymR0mInit.res, Oblig.all])
    set u4m := usSymR0mInit.res.st.toState u4 _ with hu4m
    have hreg0mI : RegsPreserved [.x9, .x18] u4 u4m := SymState.regsPreserved (by decide) u4 _
    have hmem0mI : ∀ a, u4m.getMem a = u4.getMem a := SymState.memEq_of_nil usMemR0mInit u4 _
    obtain ⟨u5, hstR0m, hu5pc, hu5_8, hmerkle5, hregR0m, hmemR0m⟩ :=
      us_r0m_loop hcode hll15 hllb hbase4 raw digs hr0m_lt 36 0 (by decide) u4m
        (readBuffer_of_memEq hraw4 hmem0mI)
        (fun k hk => by rw [hmem0mI]; exact hdigs4 k hk)
        (by simp only [hu4m, SymState.toState_pc, usSymR0mInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hreg0mI .x8 (by decide), hu4_8])
        (by simp [hu4m, usSymR0mInit.res, RegFile.get, E.eval])
        (by simp [hu4m, usSymR0mInit.res, RegFile.get, E.eval])
        (by rw [hreg0mI .x19 (by decide), hregR0c .x19 (by decide), hu3_19])
        (by rw [hreg0mI .x20 (by decide), hu4_20]) (fun k hk => by omega)
    have hraw5 : readBuffer u5 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside (ranges := [(0x2000 + 32 * (134 + 0), 0x3560)]) hraw4 (fun a ha => by rw [hmemR0m a ha, hmem0mI])
        (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; decide)
    have hdigs5 : SmallDigsInMem u5 digs 181 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR0m _ (by intro r hr; simp at hr; subst hr; omega), hmem0mI]; exact hdigs4 k hk
    -- `[201..222]` Region 1
    have hsub1I : CodeAt image (base + BitVec.ofNat 64 (4 * 186)) usR1Init := by
      simpa [usR1Init] using CodeAt.sub hcode 186 4 (by decide)
    have hst1I := symRun_reloc usSymR1Init usIndepR1Init hsub1I u5 hu5pc
      (by simp [Result.obligs, usSymR1Init.res, Oblig.all])
    set u5r := usSymR1Init.res.st.toState u5 _ with hu5r
    have hreg1I : RegsPreserved [.x9, .x18, .x20] u5 u5r := SymState.regsPreserved (by decide) u5 _
    have hmem1I : ∀ a, u5r.getMem a = u5.getMem a := SymState.memEq_of_nil usMemR1Init u5 _
    obtain ⟨u6, hstR1, hu6pc, hcar6, hregR1, hmemR1⟩ :=
      us_r1_loop hcode hllb hbase4 raw digs hr1_lt 4 0 (by decide) u5r
        (readBuffer_of_memEq hraw5 hmem1I)
        (fun k hk => by rw [hmem1I]; exact hdigs5 k hk)
        (by simp only [hu5r, SymState.toState_pc, usSymR1Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hreg1I .x8 (by decide), hu5_8])
        (by simp [hu5r, usSymR1Init.res, RegFile.get, E.eval])
        (by simp [hu5r, usSymR1Init.res, RegFile.get, E.eval])
        (by rw [hreg1I .x19 (by decide), hregR0m .x19 (by decide), hreg0mI .x19 (by decide), hregR0c .x19 (by decide), hu3_19])
        (by simp only [hu5r, SymState.toState_getReg, usSymR1Init.res, RegFile.get, E.eval, BinOp.eval]; decide)
        (fun k hk => by omega)
    -- `[223..224]` `a0 := 1; j [226]`
    have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 208)) usOkExit := by
      simpa [usOkExit] using CodeAt.sub hcode 208 2 (by decide)
    have hstOk := symRun_reloc usSymOkExit usIndepOkExit hsubOk u6 hu6pc
      (by simp [Result.obligs, usSymOkExit.res, Oblig.all])
    set u7 := usSymOkExit.res.st.toState u6 _ with hu7
    have hregOk : RegsPreserved [.x10] u6 u7 := SymState.regsPreserved (by decide) u6 _
    have hmemOk : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil usMemOkExit u6 _
    have hmem_u1u7 : MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3560)] u1 u7 := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemOk, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I,
          hmemR0m a (by intro r hr; simp at hr; subst hr; omega), hmem0mI,
          hmemR0c a (by intro r hr; simp at hr; subst hr; omega),
          hmemR2 a (by intro r hr; simp at hr; subst hr; omega),
          hmemSm a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
    have hreg_u1u7 : ∀ r, r ∈ ([.x2, .x3, .x4, .x24, .x25, .x26, .x27] : List Reg) → u7.getReg r = u1.getReg r := fun r hr => by
      have hm : ∀ (cl : List Reg), (∀ x ∈ cl, x ∉ ([.x2, .x3, .x4, .x24, .x25, .x26, .x27] : List Reg)) →
          ∀ {a b : MachineState}, RegsPreserved cl a b → b.getReg r = a.getReg r :=
        fun cl hd _ _ hp => hp r fun hx => hd _ hx hr
      rw [hm _ (by decide) hregOk, hm _ (by decide) hregR1, hm _ (by decide) hreg1I,
          hm _ (by decide) hregR0m, hm _ (by decide) hreg0mI, hm _ (by decide) hregR0c,
          hm _ (by decide) hregR2, hm _ (by decide) hregSm]
    have hsp_unch : ∀ k < 9, u7.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) =
        u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) := fun k hk =>
      hmem_u1u7 _ (by intro r hr; simp at hr; rw [hsp_toNat k hk]; rcases hr with rfl | rfl <;> omega)
    -- `[226..236]` restore + return
    obtain ⟨t, hstRes, htpc, ht10, hregFin, hmemRes⟩ :=
      us_restore_spec hcode hrs hsp8' hspLo' hspHi' s u7
        (by simp only [hu7, SymState.toState_pc, usSymOkExit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hreg_u1u7 .x2 (by decide), hu1_sp])
        ⟨by rw [hreg_u1u7 .x3 (by decide), hregSave .x3 (by decide)],
         by rw [hreg_u1u7 .x4 (by decide), hregSave .x4 (by decide)],
         by rw [hreg_u1u7 .x24 (by decide), hregSave .x24 (by decide)],
         by rw [hreg_u1u7 .x25 (by decide), hregSave .x25 (by decide)],
         by rw [hreg_u1u7 .x26 (by decide), hregSave .x26 (by decide)],
         by rw [hreg_u1u7 .x27 (by decide), hregSave .x27 (by decide)]⟩
        ⟨(hsp_unch 0 (by decide)).trans hsaved.1, (hsp_unch 1 (by decide)).trans hsaved.2.1,
         (hsp_unch 2 (by decide)).trans hsaved.2.2.1, (hsp_unch 3 (by decide)).trans hsaved.2.2.2.1,
         (hsp_unch 4 (by decide)).trans hsaved.2.2.2.2.1, (hsp_unch 5 (by decide)).trans hsaved.2.2.2.2.2.1,
         (hsp_unch 6 (by decide)).trans hsaved.2.2.2.2.2.2.1, (hsp_unch 7 (by decide)).trans hsaved.2.2.2.2.2.2.2.1,
         (hsp_unch 8 (by decide)).trans hsaved.2.2.2.2.2.2.2.2⟩ hsp_eq
    have hsig : SigInMem t p := by
      have hmem_t3 : ∀ a : Word, 0x1060 ≤ a.toNat → a.toNat < 0x1090 → t.getMem a = u3.getMem a := fun a h1 h2 => by
        rw [hmemRes, hmemOk, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I,
            hmemR0m a (by intro r hr; simp at hr; subst hr; omega), hmem0mI,
            hmemR0c a (by intro r hr; simp at hr; subst hr; omega)]
      have hmem_t4 : ∀ a : Word, 0x2000 ≤ a.toNat → a.toNat < 0x2000 + 32 * 134 → t.getMem a = u4.getMem a := fun a h1 h2 => by
        rw [hmemRes, hmemOk, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I,
            hmemR0m a (by intro r hr; simp at hr; subst hr; omega), hmem0mI]
      have hmem_t5 : ∀ a : Word, 0x2000 + 32 * 134 ≤ a.toNat → a.toNat < 0x3560 → t.getMem a = u5.getMem a := fun a h1 h2 => by
        rw [hmemRes, hmemOk, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I]
      have hch_t : ∀ k (hk : k < 134), NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * k)) (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩) := by
        intro k hk
        have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * k)).toNat = 0x2000 + 32 * k := by
          rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * k) + 8#64).toNat = 0x2000 + 32 * k + 8 := by
          rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
        have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * k) + 16#64).toNat = 0x2000 + 32 * k + 16 := by
          rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
        exact ⟨(hmem_t4 _ (by omega) (by omega)).trans (hchain4 k hk).1,
               (hmem_t4 _ (by omega) (by omega)).trans (hchain4 k hk).2.1,
               (hmem_t4 _ (by omega) (by omega)).trans (hchain4 k hk).2.2⟩
      refine ⟨hp_enc,
        (hmem_t3 _ (by decide) (by decide)).trans hrLo3,
        (hmem_t3 _ (by decide) (by decide)).trans hrHi3,
        fun l => (hmem_t3 _ (by rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hctrs3 l),
        by rw [hmemRes, hmemOk]; simpa [ParsedSig.carryRem] using (hcar6 0 (by decide)).1,
        by rw [hmemRes, hmemOk]; simpa [ParsedSig.carryRem] using (hcar6 0 (by decide)).2,
        fun l => by rw [hmemRes, hmemOk]; simpa [ParsedSig.carryRem] using (hcar6 (l.val + 1) (by omega)).1,
        fun l => by rw [hmemRes, hmemOk]; simpa [ParsedSig.carryRem] using (hcar6 (l.val + 1) (by omega)).2,
        fun i => by have := hch_t i.val (by have := i.isLt; unfold N_STEP1 at this; omega)
                    simpa [ParsedSig.chainLike, i.isLt] using this,
        fun i => by have := hch_t (5 + i.val) (by have := i.isLt; unfold N_CHAINS at this; omega)
                    simpa [ParsedSig.chainLike, N_STEP1] using this,
        fun j => by
          have hj : j.val < 37 := j.isLt
          have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + j.val))).toNat = 0x2000 + 32 * (134 + j.val) := by
            rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + j.val)) + 8#64).toNat = 0x2000 + 32 * (134 + j.val) + 8 := by
            rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
          have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + j.val)) + 16#64).toNat = 0x2000 + 32 * (134 + j.val) + 16 := by
            rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
          exact ⟨(hmem_t5 _ (by omega) (by omega)).trans (hmerkle5 j.val hj).1,
                 (hmem_t5 _ (by omega) (by omega)).trans (hmerkle5 j.val hj).2.1,
                 (hmem_t5 _ (by omega) (by omega)).trans (hmerkle5 j.val hj).2.2⟩⟩
    have hstTot := hstSave.trans (hstSm.trans (hstR2.trans (hstR0c.trans (hst0mI.trans (hstR0m.trans
      (hst1I.trans (hstR1.trans (hstOk.trans hstRes))))))))
    refine ⟨t, 12 + stSm + 224 + stR0c + 2 + 126 * 37 + 4 + 106 * 5 + 2 + 13,
      12 + cycSm + 224 + stR0c + 2 + 126 * 37 + 4 + 106 * 5 + 2 + 13,
      by clear * - hstSm_le hstR0c_le; omega, by clear * - hcycSm_le hstR0c_le; omega,
      Steps.of_eq hstTot
        (by rw [show usSymR0mInit.res.steps = 2 from rfl,
                show usSymR1Init.res.steps = 4 from rfl, show usSymOkExit.res.steps = 2 from rfl]; clear * -; omega)
        (by rw [show usSymR0mInit.res.cycles = 2 from rfl,
                show usSymR1Init.res.cycles = 4 from rfl, show usSymOkExit.res.cycles = 2 from rfl]; clear * -; omega),
      htpc,
      by rw [hdec]; refine ⟨?_, hsig⟩
         rw [ht10]; simp [hu7, usSymOkExit.res, RegFile.get, E.eval],
      hregFin,
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [hmemRes, hmem_u1u7 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmemSave a (by intro r hr; simp at hr; subst hr; omega)]⟩
  · -- Invalid signature: `decodeSig raw = none`
    have hdec : decodeSig raw = none := by
      unfold decodeSig; dsimp only; unfold FracCodec.decodeChecked; rw [if_neg hok]
    have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 210)) usFailExit := by
      simpa [usFailExit] using CodeAt.sub hcode 210 1 (by decide)
    have hstFail := symRun_reloc usSymFailExit usIndepFailExit hsubFail u2 (by simpa [hok] using hu2pc)
      (by simp [Result.obligs, usSymFailExit.res, Oblig.all])
    set u3 := usSymFailExit.res.st.toState u2 _ with hu3
    have hregFail : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemFail : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil usMemFailExit u2 _
    have hsp_unch : ∀ k < 9, u3.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) =
        u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) := fun k hk => by
      rw [hmemFail, hmemSm _ (by intro r hr; simp at hr; rw [hsp_toNat k hk]; rcases hr with rfl | rfl <;> omega)]
    obtain ⟨t, hstRes, htpc, ht10, hregFin, hmemRes⟩ :=
      us_restore_spec hcode hrs hsp8' hspLo' hspHi' s u3
        (by simp only [hu3, SymState.toState_pc, usSymFailExit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hregFail .x2 (by decide), hregSm .x2 (by decide), hu1_sp])
        ⟨by rw [hregFail .x3 (by decide), hregSm .x3 (by decide), hregSave .x3 (by decide)],
         by rw [hregFail .x4 (by decide), hregSm .x4 (by decide), hregSave .x4 (by decide)],
         by rw [hregFail .x24 (by decide), hregSm .x24 (by decide), hregSave .x24 (by decide)],
         by rw [hregFail .x25 (by decide), hregSm .x25 (by decide), hregSave .x25 (by decide)],
         by rw [hregFail .x26 (by decide), hregSm .x26 (by decide), hregSave .x26 (by decide)],
         by rw [hregFail .x27 (by decide), hregSm .x27 (by decide), hregSave .x27 (by decide)]⟩
        ⟨(hsp_unch 0 (by decide)).trans hsaved.1, (hsp_unch 1 (by decide)).trans hsaved.2.1,
         (hsp_unch 2 (by decide)).trans hsaved.2.2.1, (hsp_unch 3 (by decide)).trans hsaved.2.2.2.1,
         (hsp_unch 4 (by decide)).trans hsaved.2.2.2.2.1, (hsp_unch 5 (by decide)).trans hsaved.2.2.2.2.2.1,
         (hsp_unch 6 (by decide)).trans hsaved.2.2.2.2.2.2.1, (hsp_unch 7 (by decide)).trans hsaved.2.2.2.2.2.2.2.1,
         (hsp_unch 8 (by decide)).trans hsaved.2.2.2.2.2.2.2.2⟩ hsp_eq
    refine ⟨t, 12 + stSm + 1 + 13, 12 + cycSm + 1 + 13,
      by clear * - hstSm_le; omega, by clear * - hcycSm_le; omega,
      Steps.of_eq (hstSave.trans (hstSm.trans (hstFail.trans hstRes)))
        (by rw [show usSymFailExit.res.steps = 1 from rfl]; clear * -; omega)
        (by rw [show usSymFailExit.res.cycles = 1 from rfl]; clear * -; omega),
      htpc,
      by rw [hdec, ht10]; simp [hu3, usSymFailExit.res, RegFile.get, E.eval],
      hregFin,
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [hmemRes, hmemFail, hmemSm a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmemSave a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigProof
