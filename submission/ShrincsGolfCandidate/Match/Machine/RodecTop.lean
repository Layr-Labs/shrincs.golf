import ShrincsGolfCandidate.Match.Machine.MtDec
import ShrincsGolfCandidate.Match.Machine.LebDec
import ShrincsGolfCandidate.Match.Machine.SbNibble
import ShrincsGolfCandidate.Match.Machine.MsGen
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.RodInit

/-!
# Boot-time table decoder specifications for all three S = 2,760 images (`RodecTop.lean`)

Composes the four relocatable decoder building blocks (`MtDec`, `LebDec`, `SbNibble`, `MsGen`) into:
* `rodecK_spec` (keygen: `1,834` steps, unpacks `kgData` -> `kroWords` at `0xfffd00..0x1000000`, jumps to `0x1004`);
* `rodecV_spec` (verify: `5,593` steps, unpacks `vfData` -> `mtBytes ++ roWords` at `0xfff970..0x1000000`, tail-jumps to `VF_PC_unpack_sig`);
* `rodecS_spec` (sign: `≤ 8,800` steps, unpacks `sgData` -> `msWords ++ mtBytes ++ roWords` at `0xffe7f0..0x1000000`, jumps to `0x1004`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.RodecTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Stream offset & backref tables (verified by `decide +kernel`) -/

def kgOffs : List Nat := [
  0, 1, 3, 4, 5, 6, 8, 11, 14, 19, 28, 35, 45, 48, 50, 52, 53, 55, 56, 57,
  58, 59, 60, 61, 62, 65, 68, 70, 73, 83, 84, 89, 90, 93, 96, 98, 100, 104, 105, 110,
  114, 118, 121, 123, 125, 129, 130, 135, 139, 143, 146, 148, 150, 154, 155, 160, 164, 168, 170, 172,
  173, 177, 178, 183, 187, 191, 193, 195, 196, 197, 198, 203, 207, 211, 213, 215, 216, 217, 218, 222,
  226, 230, 232, 233, 234, 238, 239, 249, 253]
def kgDists : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0]
def roOffs : List Nat := [
  0, 1, 3, 4, 5, 6, 8, 11, 14, 19, 28, 35, 45, 48, 49, 51, 52, 53, 55, 56,
  57, 58, 60, 63, 66, 71, 80, 87, 97, 100, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112,
  115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 128, 129, 130, 131, 132, 135, 136, 137, 138,
  139, 140, 142, 144, 145, 153, 162, 167, 174, 177, 182, 185, 194, 195, 196, 197, 198, 199, 200, 201,
  202, 203, 205, 207, 209, 210, 211, 212, 213, 215, 224, 233, 242, 251, 260, 269, 278, 287, 296, 305,
  314, 323, 332, 341, 350, 359, 361, 362, 363, 372, 374, 375, 376, 385, 386, 387, 388, 389, 390, 391,
  392, 401, 403, 404, 405, 414, 416, 417, 418, 423, 424, 425, 426, 427, 428, 429, 430, 439, 441, 442,
  443, 450, 451, 452, 453, 454, 455, 456, 457, 458, 467, 473, 474, 475, 476, 480, 481, 482, 483, 484,
  485]
def roDists : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 32, 32, 0,
  32, 32, 32, 32, 32, 12, 0, 0, 0, 0, 0, 0, 0, 32, 32, 0, 32, 32, 32, 32,
  32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 2, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40, 0, 0, 0, 40, 1, 0, 0, 0, 0, 0, 0]

theorem kgData_len : kgData.length = 253 := by decide +kernel
theorem roLeb_len : roLeb.length = 485 := by decide +kernel
theorem sbNib_len : sbNibbles.length = 72 := by decide +kernel
theorem vfData_len : vfData.length = 592 := by decide +kernel
theorem sgData_len : sgData.length = 736 := by decide +kernel

theorem kg_dwOk : ∀ d < 88, LebDec.DwOk 0xfffd00 kgData kgOffs kgDists (fun i => kroWords.getD i 0) d := by decide +kernel
theorem kg_inplace : ∀ d, d + 1 < 88 → 0xfffd00 + 8 * d + 8 ≤ 0xffff00 + kgOffs.getD (d + 1) 0 := by
  have h : ∀ d < 88, d + 1 < 88 → 0xfffd00 + 8 * d + 8 ≤ 0xffff00 + kgOffs.getD (d + 1) 0 := by decide +kernel
  intro d hd; exact h d (by omega) hd
theorem kg_steps : LebDec.dwStepsFrom kgOffs kgDists 0 88 = 1802 := by decide +kernel
theorem kg_tail_zero : ∀ i < 8, kroWords.getD (88 + i) 0 = 0#64 := by decide +kernel
theorem kro_row_w : ∀ i < 16, kroWords.getD i 0 = roWords.getD (48 + i) 0 := by decide +kernel
theorem kro_tab_w : ∀ i < 80, kroWords.getD (16 + i) 0 = msWords.getD (240 + i) 0 := by decide +kernel

theorem ro_dwOk : ∀ d < 160, LebDec.DwOk 0xfffa70 roLeb roOffs roDists (fun i => roWords.getD i 0) d := by decide +kernel
theorem ro_inplace : ∀ d, d + 1 < 160 → 0xfffa70 + 8 * d + 8 ≤ 0xfffdd3 + roOffs.getD (d + 1) 0 := by
  have h : ∀ d < 160, d + 1 < 160 → 0xfffa70 + 8 * d + 8 ≤ 0xfffdd3 + roOffs.getD (d + 1) 0 := by decide +kernel
  intro d hd; exact h d (by omega) hd
theorem ro_steps : LebDec.dwStepsFrom roOffs roDists 0 160 = 3454 := by decide +kernel
theorem ro_end_off : roOffs.getD 160 0 = 485 := by decide

theorem sb_code_eq : SbNibble.CODE_sb_nib = CODE_sb_nib := rfl
theorem sb_nib_eq : SbNibble.sbNibbles = sbNibbles := rfl

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

private theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

private theorem av8 (A : Nat) (h1 : A + 8 ≤ 0x1000000) (h2 : A % 8 = 0) :
    accessValid (BitVec.ofNat 64 A) 8 = true := by
  apply accessValid_of_nat
  · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h2

/-! ### Shared `CODE_vf_core` (`40` words: `MtDec` + `RoLeb` + `SbNibble`) -/

private def vfPreBlk : List (BitVec 32) := (CODE_vf_core.drop 0).take 3
private def vfMidBlk : List (BitVec 32) := (CODE_vf_core.drop 15).take 2

shrincs_block vfPreSym := symRun {} vfPreBlk 0x1000#64 5
shrincs_block vfMidSym := symRun {} vfMidBlk 0x1000#64 4

private theorem vfPreIndep : allPcIndep vfPreBlk = true := rfl
private theorem vfMidIndep : allPcIndep vfMidBlk = true := rfl
private theorem vfPrePres : regFilePreserved [.x6, .x7] vfPreSym.res.st.regs = true := rfl
private theorem vfMidPres : regFilePreserved [.x2, .x7] vfMidSym.res.st.regs = true := rfl
private theorem vfPreNil : vfPreSym.res.st.mem = [] := rfl
private theorem vfMidNil : vfMidSym.res.st.mem = [] := rfl

private theorem vf_sub_mt {image : Image} {R : Word} (h : CodeAt image R CODE_vf_core) :
    CodeAt image (R + 12#64) CODE_mt_dec := by
  have h1 := CodeAt.sub h 3 12 (by decide)
  have heq : (CODE_vf_core.drop 3).take 12 = CODE_mt_dec := by decide +kernel
  rw [heq] at h1; exact h1

private theorem vf_sub_leb {image : Image} {R : Word} (h : CodeAt image R CODE_vf_core) :
    CodeAt image (R + 68#64) CODE_leb_loop := by
  have h1 := CodeAt.sub h 17 14 (by decide)
  have heq : (CODE_vf_core.drop 17).take 14 = CODE_leb_loop := by decide +kernel
  rw [heq] at h1; exact h1

private theorem vf_sub_sb {image : Image} {R : Word} (h : CodeAt image R CODE_vf_core) :
    CodeAt image (R + 124#64) SbNibble.CODE_sb_nib := by
  have h1 := CodeAt.sub h 31 9 (by decide)
  have heq : (CODE_vf_core.drop 31).take 9 = SbNibble.CODE_sb_nib := by decide +kernel
  rw [heq] at h1; exact h1

/-- Shared relocatable verifier/signer RO unpacker (`5590` steps).
Unpacks `vfData` at `0xfffdb0..0x1000000` into `MidTabAt` (`0xfff970..0xfffa70`) and
`RodataAt` (`0xfffa70..0x1000000`), leaving `x5 = 0x1000000`, preserving `ra` (`x1`) and
all memory strictly below `0xfff970`. -/
theorem vf_core_run {image : Image} {R : Word} (hcode : CodeAt image R CODE_vf_core)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffdb0#64)
    (hmt : ∀ w < 4, s.getMem (BitVec.ofNat 64 (0xfffdb0 + 8 * w)) = MtDec.mtMaskWords.getD w 0#64)
    (hleb : ∀ k < 485, s.getByte (BitVec.ofNat 64 (0xfffdd3 + k)) = roLeb.getD k 0#8)
    (hsb : ∀ k < 72, s.getByte (BitVec.ofNat 64 (0xffffb8 + k)) = sbNibbles.getD k 0#8) :
    ∃ t, Steps image s 5590 5590 t ∧
      t.pc = R + 160#64 ∧
      t.getReg .x5 = 0x1000000#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧
      CodeW.Dig.M.MidTabAt t ∧
      RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff970 → t.getMem a = s.getMem a) := by
  -- 0..2: set t1 = 0xfff970, t2 = 0xfffa70
  have hst0 := symRun_reloc vfPreSym vfPreIndep (CodeAt.sub hcode 0 3 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, vfPreSym.res, Oblig.all])
  set s1 := vfPreSym.res.st.toState s (vfPreSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hreg0 : RegsPreserved [.x6, .x7] s s1 := SymState.regsPreserved vfPrePres s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vfPreNil s _
  have hs1pc : s1.pc = R + 12#64 := by rw [hs1, SymState.toState_pc]; simp only [vfPreSym.res, E.eval]; bv_omega
  have hs1_6 : s1.getReg .x6 = 0xfff970#64 := by
    rw [hs1, SymState.toState_getReg]; simp only [vfPreSym.res, RegFile.get, E.eval, BinOp.eval]
  have hs1_7 : s1.getReg .x7 = 0xfffa70#64 := by
    rw [hs1, SymState.toState_getReg]; simp only [vfPreSym.res, RegFile.get, E.eval, BinOp.eval]
  -- 3..14: MtDec (1554 steps)
  obtain ⟨s2, hst1, hs2pc, hs2_2, hs2_6, hmid2, hs2out, hreg1⟩ :=
    MtDec.mt_dec_run (vf_sub_mt hcode) s1 hs1pc ((hreg0 .x2 (by decide)).trans hsp) hs1_6 hs1_7
      (fun w hw => (hmem0 _).trans (hmt w hw))
  -- 15..16: sp += 3 (-> 0xfffdd3), t2 = t1 + 1280 (-> 0xffff70)
  have hst2 := symRun_reloc vfMidSym vfMidIndep (CodeAt.sub hcode 15 2 (by decide)) s2
    (by rw [hs2pc]; bv_omega) (by simp [Result.obligs, vfMidSym.res, Oblig.all])
  set s3 := vfMidSym.res.st.toState s2 (vfMidSym.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs3
  have hreg2 : RegsPreserved [.x2, .x7] s2 s3 := SymState.regsPreserved vfMidPres s2 _
  have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil vfMidNil s2 _
  have hs3pc : s3.pc = R + 68#64 := by rw [hs3, SymState.toState_pc]; simp only [vfMidSym.res, E.eval]; bv_omega
  have hs3_2 : s3.getReg .x2 = BitVec.ofNat 64 0xfffdd3 := by
    rw [hs3, SymState.toState_getReg]; simp only [vfMidSym.res, RegFile.get, E.eval, BinOp.eval, hs2_2]; decide
  have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 0xfffa70 := (hreg2 .x6 (by decide)).trans hs2_6
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 (0xfffa70 + 8 * 160) := by
    rw [hs3, SymState.toState_getReg]; simp only [vfMidSym.res, RegFile.get, E.eval, BinOp.eval, hs2_6]; decide
  -- 17..30: LebDec (160 words -> roWords[0..159] at 0xfffa70..0xffff70)
  obtain ⟨s4, hst3, hs4pc, hs4_2, hs4_6, hro4, hs4out, hreg3⟩ :=
    LebDec.leb_run (vf_sub_leb hcode) (srcBase := 0xfffdd3) (dstBase := 0xfffa70) (N := 160)
      (stream := roLeb) (offs := roOffs) (dists := roDists) (target := fun d => roWords.getD d 0)
      (by decide) rfl (by rw [roLeb_len]; decide) (by decide) (by decide)
      ro_dwOk ro_inplace s3 hs3pc hs3_2 hs3_6 hs3_7
      (fun k hk => by
        rw [roLeb_len] at hk
        rw [getByte_of_memEq hmem2]
        unfold MachineState.getByte
        rw [hs2out _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)), hmem0]
        exact hleb k hk)
  -- 31..39: SbNibble (577 steps -> roWords[160..177] at 0xffff70..0x1000000)
  obtain ⟨t, hst4, htpc, ht5, _, _, hsbT, htout, hreg4⟩ :=
    SbNibble.sb_nib_run (vf_sub_sb hcode) s4 (by rw [hs4pc]; bv_omega)
      (by rw [hs4_2, ro_end_off]) hs4_6
      (fun k hk => by
        unfold MachineState.getByte
        rw [hs4out _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)), hmem2,
          hs2out _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)), hmem0]
        exact hsb k hk)
  have ht_lt : ∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = s2.getMem a := fun a ha =>
    (htout a (by omega)).trans ((hs4out a (.inl ha)).trans (hmem2 a))
  refine ⟨t, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4)
    (by simp [vfPreSym.res, vfMidSym.res, ro_steps]) (by simp [vfPreSym.res, vfMidSym.res, ro_steps]),
    by rw [htpc]; bv_omega, ht5,
    (hreg4 .x1 (by decide)).trans ((hreg3 .x1 (by decide)).trans ((hreg2 .x1 (by decide)).trans ((hreg1 .x1 (by decide)).trans (hreg0 .x1 (by decide))))),
    fun i hi => (ht_lt _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmid2 i hi),
    fun i hi => ?_,
    fun a ha => (ht_lt a (by omega)).trans ((hs2out a (.inl ha)).trans (hmem0 a))⟩
  by_cases h160 : i < 160
  · rw [htout _ (by rw [show RODATA_LO = 0xfffa70 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hro4 i h160
  · rw [show RODATA_LO + 8 * i = 0xffff70 + 8 * (i - 160) by simp only [RODATA_LO]; omega,
      hsbT (i - 160) (by omega), show 160 + (i - 160) = i by omega]

/-! ### 1. Verify boot (`rodecV_spec`, `5,593` steps) -/

private def vfEntryBlk : List (BitVec 32) := (CODE_vf_start.drop 0).take 1
private def vfTailBlk  : List (BitVec 32) := (CODE_rodec_vf.drop 40).take 2

shrincs_block vfEntrySym := symRun {} vfEntryBlk 0x1000#64 2
shrincs_block vfTailSym  := symRun {} vfTailBlk  (VF_PC_rodec + 160#64) 4

private theorem vf_rodec_core : CodeAt verifyImage VF_PC_rodec CODE_vf_core := by
  have h1 := CodeAt.sub codeAt_VF_rodec 0 40 (by decide)
  have heq : (CODE_rodec_vf.drop 0).take 40 = CODE_vf_core := by decide +kernel
  rw [heq, show VF_PC_rodec + BitVec.ofNat 64 (4 * 0) = VF_PC_rodec from BitVec.add_zero _] at h1
  exact h1

private theorem vfData_mt (w : Nat) (hw : w < 4) :
    bytesToWordLE ((vfData.drop (8 * w)).take 8) = MtDec.mtMaskWords.getD w 0#64 := by
  have hm := MtDec.mtMaskBytes_words w hw
  unfold vfData
  rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by rw [MtDec.mtMaskBytes_len]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, MtDec.mtMaskBytes_len]; omega)]
  exact hm

private theorem vfData_leb (k : Nat) (hk : k < 485) :
    vfData.getD (35 + k) 0#8 = roLeb.getD k 0#8 := by
  unfold vfData
  have h1 : (mtMaskBytes ++ [0#8, 0#8, 0#8]).length = 35 := by rw [List.length_append, MtDec.mtMaskBytes_len]; rfl
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [show mtMaskBytes ++ ([0#8, 0#8, 0#8] ++ (roLeb ++ sbNibbles)) = (mtMaskBytes ++ [0#8, 0#8, 0#8]) ++ (roLeb ++ sbNibbles) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [roLeb_len]; omega)]

private theorem vfData_sb (k : Nat) (hk : k < 72) :
    vfData.getD (520 + k) 0#8 = sbNibbles.getD k 0#8 := by
  unfold vfData
  have h1 : (mtMaskBytes ++ [0#8, 0#8, 0#8] ++ roLeb).length = 520 := by
    rw [List.length_append, List.length_append, MtDec.mtMaskBytes_len, roLeb_len]; rfl
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left]

private theorem dataSt_getByte (base : Nat) (bs : List Byte) (hb8 : base % 8 = 0)
    (hlen : base + bs.length ≤ 0x1000000) (i : Nat) (hi : i < bs.length) :
    (RodInit.dataSt base bs).getByte (BitVec.ofNat 64 (base + i)) = bs.getD i 0#8 := by
  have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 base) bs
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hb8)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) i hi
  rw [bv_ofNat_add] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Verifier boot theorem: from `initialState vfSub .verify (msg, pk, sig)` (`pc = 0x1000`),
executes `5,593` steps to reach `VF_PC_unpack_sig` with `ra = 0x1004`, `sp = RO_MT`,
`PkInMem`, `MsgInMem`, `sig` intact, `RodataAt`, `MidTabAt`, and zeros on `[2856, RO_MT)`. -/
theorem rodecV_spec (msg : Message) (pk : PublicKey) (sig : Sig) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 5593 5593 t ∧
      t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 RO_MT ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 S_BYTES = sig ∧
      RodataAt t ∧ CodeW.Dig.M.MidTabAt t ∧
      ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_MT → t.getMem a = 0 := by
  have hfold : initialState vfSub .verify (msg, pk, sig) =
      ((((RodInit.dataSt 0xfffdb0 vfData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords
        (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 0xfffdb0#64 := by
    have h : initialState vfSub .verify (msg, pk, sig) =
      ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) vfData).writeBytesAsWords
        (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
        (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
    rw [h, dataBase_verify]
  set s := initialState vfSub .verify (msg, pk, sig) with hsDef
  set d := RodInit.dataSt 0xfffdb0 vfData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2840 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a ha =>
    RodInit.load_ne _ 80 S_BYTES _ _ (RodInit.len_bytes sig) (by decide) ha
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a ha =>
    RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr ha)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a ha =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr ha)
  have hs_mem : ∀ a, s.getMem a = s3.getMem a := fun a => by rw [hfold]; rfl
  have hs_pc : s.pc = 0x1000#64 := by rw [hfold, h3, h2, h1, hd]; unfold RodInit.dataSt; simp only [MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hs_sp : s.getReg .x2 = 0xfffdb0#64 := by rw [hfold]; exact MachineState.getReg_setReg_eq (by decide)
  have hs_pk : PkInMem s pk := ⟨(hs_mem _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
    (hs_mem _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩
  have hs_msg : MsgInMem s msg := fun i hi => by
    rw [hs_mem, m3 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
      m2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  have hs_sig : readBuffer s 80 S_BYTES = sig := by
    rw [hfold]; exact RodInit.load_readBuffer s2 80 sig rfl (by decide)
  have hs_zero : ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_MT → s.getMem a = 0 := fun a hlo hhi => by
    have hR : RO_MT = 0xfff970 := rfl
    rw [hs_mem, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero 0xfffdb0 592 _ _ vfData_len (by decide) (by omega)
  have hs_hi : ∀ a : Word, 0xfffdb0 ≤ a.toNat → s.getMem a = d.getMem a := fun a ha => by
    rw [hs_mem, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
  -- Step 1: entry jal ra, VF_PC_rodec
  have hstE := symRun_sound vfEntrySym (CodeAt.sub codeAt_VF_vf_start 0 1 (by decide)) s hs_pc trivial
  set u1 := vfEntrySym.res.toState s with hu1
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
  have hu1_pc : u1.pc = VF_PC_rodec := rfl
  have hu1_ra : u1.getReg .x1 = 0x1004#64 := rfl
  have hu1_sp : u1.getReg .x2 = 0xfffdb0#64 := hs_sp
  -- Step 2: vf_core_run (5590 steps)
  obtain ⟨u2, hstC, hu2pc, hu2_5, hu2_1, hmid2, hro2, hu2lt⟩ :=
    vf_core_run vf_rodec_core u1 hu1_pc hu1_sp
      (fun w hw => by
        rw [hu1_mem, hs_hi _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact (RodInit.load_word vfData w 0xfffdb0 _ (by rw [vfData_len]; decide) (by rw [vfData_len]; omega)).trans (vfData_mt w hw))
      (fun k hk => by
        unfold MachineState.getByte
        rw [hu1_mem, hs_hi _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have hb := dataSt_getByte 0xfffdb0 vfData (by decide) (by rw [vfData_len]) (35 + k) (by rw [vfData_len]; omega)
        rw [show 0xfffdb0 + (35 + k) = 0xfffdd3 + k by omega] at hb
        exact hb.trans (vfData_leb k hk))
      (fun k hk => by
        unfold MachineState.getByte
        rw [hu1_mem, hs_hi _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have hb := dataSt_getByte 0xfffdb0 vfData (by decide) (by rw [vfData_len]) (520 + k) (by rw [vfData_len]; omega)
        rw [show 0xfffdb0 + (520 + k) = 0xffffb8 + k by omega] at hb
        exact hb.trans (vfData_sb k hk))
  -- Step 3: tail (addi sp, t0, -1680; j VF_PC_unpack_sig)
  have hstT := symRun_sound vfTailSym (CodeAt.sub codeAt_VF_rodec 40 2 (by decide)) u2 hu2pc trivial
  set t := vfTailSym.res.toState u2 with ht
  have ht_mem : ∀ a, t.getMem a = u2.getMem a := fun _ => rfl
  have ht_lt : ∀ a : Word, a.toNat < 0xfff970 → t.getMem a = s.getMem a := fun a ha => (ht_mem a).trans ((hu2lt a ha).trans (hu1_mem a))
  refine ⟨t, Steps.of_eq ((hstE.trans hstC).trans hstT) (by simp [vfEntrySym.res, vfTailSym.res]) (by simp [vfEntrySym.res, vfTailSym.res]),
    rfl, hu2_1.trans hu1_ra,
    by rw [ht, Result.toState, SymState.toState_getReg]; simp only [vfTailSym.res, RegFile.get, E.eval, BinOp.eval, hu2_5]; decide,
    ⟨(ht_lt _ (by decide)).trans hs_pk.1, (ht_lt _ (by decide)).trans hs_pk.2⟩,
    fun i hi => (ht_lt _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs_msg i hi),
    ?_, fun i hi => (ht_mem _).trans (hro2 i hi), fun i hi => (ht_mem _).trans (hmid2 i hi),
    fun a hlo hhi => (ht_lt a (by unfold RO_MT at hhi; omega)).trans (hs_zero a hlo hhi)⟩
  rw [← hs_sig]
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [readBuffer_getLsbD t 80 S_BYTES bit hbit, readBuffer_getLsbD s 80 S_BYTES bit hbit]
  unfold MachineState.getByte
  have hSB : S_BYTES = 2760 := rfl
  rw [ht_lt _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]

/-! ### 2. Keygen boot (`rodecK_spec`, `1,834` steps) -/

private def kgEntryBlk : List (BitVec 32) := (CODE_kg_start.drop 0).take 1
private def kgPreBlk   : List (BitVec 32) := (CODE_rodec_kg.drop 0).take 3
private def kgZInitBlk : List (BitVec 32) := (CODE_rodec_kg.drop 17).take 1
private def kgZLoopBlk : List (BitVec 32) := (CODE_rodec_kg.drop 18).take 3
private def kgTailBlk  : List (BitVec 32) := (CODE_rodec_kg.drop 21).take 3

shrincs_block kgEntrySym := symRun {} kgEntryBlk 0x1000#64 2
shrincs_block kgPreSym   := symRun {} kgPreBlk   KG_PC_rodec 5
shrincs_block kgZInitSym := symRun {} kgZInitBlk (KG_PC_rodec + 68#64) 2
shrincs_block kgZLoopSym := symRun {} kgZLoopBlk 0x1000#64 5
shrincs_block kgTailSym  := symRun {} kgTailBlk  (KG_PC_rodec + 84#64) 5

private theorem kgZLoopIndep : allPcIndep kgZLoopBlk = true := rfl
private theorem kgZLoopPres  : regFilePreserved [.x6] kgZLoopSym.res.st.regs = true := rfl

private theorem kg_sub_leb : CodeAt keygenImage (KG_PC_rodec + 12#64) CODE_leb_loop := by
  have h1 := CodeAt.sub codeAt_KG_rodec 3 14 (by decide)
  have heq : (CODE_rodec_kg.drop 3).take 14 = CODE_leb_loop := by decide +kernel
  rw [heq] at h1; exact h1

private theorem kg_zloop : ∀ cnt i (s : MachineState), 1 ≤ cnt → i + cnt = 8 →
    s.pc = KG_PC_rodec + 72#64 →
    s.getReg .x6 = BitVec.ofNat 64 (0xffffc0 + 8 * i) →
    s.getReg .x7 = 0x1000000#64 →
    (∀ j < i, s.getMem (BitVec.ofNat 64 (0xffffc0 + 8 * j)) = 0#64) →
    ∃ t, Steps keygenImage s (3 * cnt) (3 * cnt) t ∧
      t.pc = KG_PC_rodec + 84#64 ∧
      t.getReg .x7 = 0x1000000#64 ∧
      (∀ j < 8, t.getMem (BitVec.ofNat 64 (0xffffc0 + 8 * j)) = 0#64) ∧
      (∀ a : Word, a.toNat < 0xffffc0 → t.getMem a = s.getMem a) := by
  intro cnt
  induction cnt with
  | zero => intro _ _ h1; omega
  | succ cnt ih =>
    intro i s _ hic hpc h6 h7 hprev
    have hst := symRun_reloc kgZLoopSym kgZLoopIndep (CodeAt.sub codeAt_KG_rodec 18 3 (by decide)) s hpc (by
      simp only [Result.obligs, kgZLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6, BitVec.add_zero]
      exact av8 _ (by omega) (by omega))
    set s1 := kgZLoopSym.res.st.toState s (kgZLoopSym.res.pc.eval s + ((KG_PC_rodec + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x6] s s1 := SymState.regsPreserved kgZLoopPres s _
    have hm1 : ∀ a, s1.getMem a = if a = BitVec.ofNat 64 (0xffffc0 + 8 * i) then 0#64 else s.getMem a := fun a => by
      rw [hs1, SymState.toState_getMem]; simp only [kgZLoopSym.res, memEval, Addr.eval, E.eval, h6, BitVec.add_zero]
    have hp1 : s1.pc = if i + 1 < 8 then KG_PC_rodec + 72#64 else KG_PC_rodec + 84#64 := by
      rw [hs1, SymState.toState_pc]
      simp only [kgZLoopSym.res, E.eval, CmpOp.eval, BinOp.eval, h6, h7, bv_ofNat_add]
      have hult : BitVec.ult (BitVec.ofNat 64 (0xffffc0 + 8 * i + 8)) 0x1000000#64 = decide (i + 1 < 8) := by
        unfold BitVec.ult; rw [bv_ofNat_toNat_of_lt (by omega), show (0x1000000#64 : Word).toNat = 0x1000000 from rfl]
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      by_cases hc : i + 1 < 8
      · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
      · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
    have h1_6 : s1.getReg .x6 = BitVec.ofNat 64 (0xffffc0 + 8 * (i + 1)) := by
      rw [hs1, SymState.toState_getReg]; simp only [kgZLoopSym.res, RegFile.get, E.eval, BinOp.eval, h6, bv_ofNat_add]; congr 1
    have h1_7 : s1.getReg .x7 = 0x1000000#64 := (hreg .x7 (by decide)).trans h7
    have h1_prev : ∀ j < i + 1, s1.getMem (BitVec.ofNat 64 (0xffffc0 + 8 * j)) = 0#64 := fun j hj => by
      rw [hm1]; by_cases hji : j = i
      · rw [hji, if_pos rfl]
      · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact hprev j (by omega)
    have h1_lt : ∀ a : Word, a.toNat < 0xffffc0 → s1.getMem a = s.getMem a := fun a ha => by
      rw [hm1, if_neg (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]
    cases cnt with
    | zero =>
      have hi7 : i + 1 = 8 := by omega
      exact ⟨s1, Steps.of_eq hst (by simp [kgZLoopSym.res]) (by simp [kgZLoopSym.res]),
        by rw [hp1, if_neg (by omega)], h1_7, fun j hj => h1_prev j (by omega), h1_lt⟩
    | succ cnt' =>
      obtain ⟨t, hst2, htpc, ht7, htdone, htlt⟩ :=
        ih (i + 1) s1 (by omega) (by omega) (by rw [hp1, if_pos (by omega)]) h1_6 h1_7 h1_prev
      exact ⟨t, Steps.of_eq (hst.trans hst2) (by simp [kgZLoopSym.res]; omega) (by simp [kgZLoopSym.res]; omega),
        htpc, ht7, htdone, fun a ha => (htlt a ha).trans (h1_lt a ha)⟩

/-- Keygen boot theorem (`1,834` steps): unpacks `kgData` into `MetaAt 3` + `MsTabAt 3` at `0xfffd00`,
sets `sp = a5 = 0xfffd00`, preserves `SkSeedInMem`, and lands at `0x1004` (`PK 1`). -/
theorem rodecK_spec (sk : SecretKey) :
    let s := initialState submission69 .keygen sk
    ∃ t, Steps keygenImage s 1834 1834 t ∧
      t.pc = 0x1004#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧
      t.getReg .x15 = BitVec.ofNat 64 KG_SP69 ∧
      SkSeedInMem t (skSeedOf sk) ∧
      MetaAt t (BitVec.ofNat 64 KG_SP69) 3 ∧
      MsTabAt t (BitVec.ofNat 64 (KG_SP69 + 128)) 3 := by
  have hfold : initialState submission69 .keygen sk =
      ((RodInit.dataSt 0xffff00 kgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 0xffff00#64 := by
    have h : initialState submission69 .keygen sk =
      ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) kgData).writeBytesAsWords
        (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
    rw [h, dataBase_keygen]
  set s := initialState submission69 .keygen sk with hsDef
  set d := RodInit.dataSt 0xffff00 kgData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  have hs_mem : ∀ a, s.getMem a = s1.getMem a := fun a => by rw [hfold]; rfl
  have hs_pc : s.pc = 0x1000#64 := by rw [hfold, h1, hd]; unfold RodInit.dataSt; simp only [MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hs_sp : s.getReg .x2 = 0xffff00#64 := by rw [hfold]; exact MachineState.getReg_setReg_eq (by decide)
  have hs_seed : SkSeedInMem s (skSeedOf sk) :=
    ⟨(hs_mem _).trans ((RodInit.load_bytes d 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
     (hs_mem _).trans ((RodInit.load_bytes d 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩
  have hs_hi : ∀ a : Word, 0xffff00 ≤ a.toNat → s.getMem a = d.getMem a := fun a ha => by
    rw [hs_mem, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by omega))]
  have hstE := symRun_sound kgEntrySym (CodeAt.sub codeAt_KG_kg_start 0 1 (by decide)) s hs_pc trivial
  set u1 := kgEntrySym.res.toState s
  have hstP := symRun_sound kgPreSym (CodeAt.sub codeAt_KG_rodec 0 3 (by decide)) u1 rfl trivial
  set u2 := kgPreSym.res.toState u1
  obtain ⟨u3, hstL, hu3pc, _, hu3_6, hk3, hu3out, _⟩ :=
    LebDec.leb_run kg_sub_leb (srcBase := 0xffff00) (dstBase := 0xfffd00) (N := 88)
      (stream := kgData) (offs := kgOffs) (dists := kgDists) (target := fun i => kroWords.getD i 0)
      (by decide) rfl (by rw [kgData_len]; decide) (by decide) (by decide)
      kg_dwOk kg_inplace u2 rfl hs_sp
      (by simp only [u2, Result.toState, SymState.toState_getReg, kgPreSym.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [u2, Result.toState, SymState.toState_getReg, kgPreSym.res, RegFile.get, E.eval, BinOp.eval])
      (fun k hk => by
        rw [kgData_len] at hk
        unfold MachineState.getByte
        rw [show u2.getMem _ = s.getMem _ from rfl, hs_hi _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact dataSt_getByte 0xffff00 kgData (by decide) (by rw [kgData_len]; decide) k (by rw [kgData_len]; omega))
  have hstZI := symRun_sound kgZInitSym (CodeAt.sub codeAt_KG_rodec 17 1 (by decide)) u3 (by rw [hu3pc]; rfl) trivial
  set u4 := kgZInitSym.res.toState u3
  have hu4_6 : u4.getReg .x6 = BitVec.ofNat 64 (0xffffc0 + 8 * 0) := hu3_6
  have hu4_7 : u4.getReg .x7 = 0x1000000#64 := by
    rw [show u4 = kgZInitSym.res.toState u3 from rfl, Result.toState, SymState.toState_getReg]
    simp only [kgZInitSym.res, RegFile.get, E.eval, BinOp.eval, hu3_6]; decide
  obtain ⟨u5, hstZ, hu5pc, hu5_7, hz5, hu5lt⟩ :=
    kg_zloop 8 0 u4 (by decide) rfl rfl hu4_6 hu4_7 (fun j hj => absurd hj (Nat.not_lt_zero j))
  have hstT := symRun_sound kgTailSym (CodeAt.sub codeAt_KG_rodec 21 3 (by decide)) u5 hu5pc trivial
  set t := kgTailSym.res.toState u5 with ht
  have ht_mem : ∀ a, t.getMem a = u5.getMem a := fun _ => rfl
  have ht_kro : ∀ i < 96, t.getMem (BitVec.ofNat 64 (0xfffd00 + 8 * i)) = kroWords.getD i 0 := fun i hi => by
    rw [ht_mem]
    by_cases h88 : i < 88
    · rw [hu5lt _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hk3 i h88
    · rw [show 0xfffd00 + 8 * i = 0xffffc0 + 8 * (i - 88) by omega, hz5 (i - 88) (by omega),
        show i = 88 + (i - 88) by omega, kg_tail_zero (i - 88) (by omega)]
  have ht_lt : ∀ a : Word, a.toNat < 0xfffd00 → t.getMem a = s.getMem a := fun a ha =>
    (ht_mem a).trans ((hu5lt a (by omega)).trans (hu3out a (.inl ha)))
  refine ⟨t, Steps.of_eq (((((hstE.trans hstP).trans hstL).trans hstZI).trans hstZ).trans hstT)
    (by simp [kgEntrySym.res, kgPreSym.res, kgZInitSym.res, kgTailSym.res, kg_steps])
    (by simp [kgEntrySym.res, kgPreSym.res, kgZInitSym.res, kgTailSym.res, kg_steps]),
    rfl,
    by rw [ht, Result.toState, SymState.toState_getReg]; simp only [kgTailSym.res, RegFile.get, E.eval, BinOp.eval, hu5_7]; decide,
    by rw [ht, Result.toState, SymState.toState_getReg]; simp only [kgTailSym.res, RegFile.get, E.eval, BinOp.eval, hu5_7]; decide,
    ⟨(ht_lt _ (by decide)).trans hs_seed.1, (ht_lt _ (by decide)).trans hs_seed.2⟩,
    fun i hi => by rw [bv_ofNat_add, show KG_SP69 = 0xfffd00 from rfl, ht_kro i (by omega), kro_row_w i hi],
    fun i hi => by rw [bv_ofNat_add, show KG_SP69 + 128 + 8 * i = 0xfffd00 + 8 * (16 + i) by simp only [KG_SP69]; omega,
      ht_kro (16 + i) (by omega), kro_tab_w i hi]⟩

/-! ### 3. Sign boot (`rodecS_spec`, `≤ 8,800` steps) -/

private def sgEntryBlk : List (BitVec 32) := (CODE_sg_start.drop 0).take 1
private def sgTailBlk  : List (BitVec 32) := (CODE_rodec_sg.drop 119).take 4

shrincs_block sgEntrySym := symRun {} sgEntryBlk 0x1000#64 2
shrincs_block sgTailSym  := symRun {} sgTailBlk  (SG_PC_rodec + 476#64) 6

private theorem sg_rodec_ms : CodeAt signImage SG_PC_rodec CODE_ms_gen := by
  have h1 := CodeAt.sub codeAt_SG_rodec 0 79 (by decide)
  have heq : (CODE_rodec_sg.drop 0).take 79 = CODE_ms_gen := by decide +kernel
  rw [heq, show SG_PC_rodec + BitVec.ofNat 64 (4 * 0) = SG_PC_rodec from BitVec.add_zero _] at h1
  exact h1

private theorem sg_rodec_vf : CodeAt signImage (SG_PC_rodec + 316#64) CODE_vf_core := by
  have h1 := CodeAt.sub codeAt_SG_rodec 79 40 (by decide)
  have heq : (CODE_rodec_sg.drop 79).take 40 = CODE_vf_core := by decide +kernel
  rw [heq] at h1; exact h1

private theorem sgData_ms (i : Nat) (hi : i < 144) : sgData.getD i 0#8 = msParams.getD i 0#8 := by
  unfold sgData
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [MsGen.msParams_len]; omega)]

private theorem sgData_vf (i : Nat) (hi : i < 592) : sgData.getD (144 + i) 0#8 = vfData.getD i 0#8 := by
  unfold sgData
  have hlen : msParams.length = 144 := MsGen.msParams_len
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

private theorem sgData_mt (w : Nat) (hw : w < 4) :
    bytesToWordLE ((sgData.drop (8 * (18 + w))).take 8) = MtDec.mtMaskWords.getD w 0#64 := by
  unfold sgData
  rw [show 8 * (18 + w) = msParams.length + 8 * w by rw [MsGen.msParams_len]; omega,
    List.drop_length_add_append]
  exact vfData_mt w hw

/-- Signer boot theorem (`≤ 8,800` steps): generates `MsTabs` (`0xffe7f0..0xfff970`),
`MidTabAt` (`0xfff970..0xfffa70`), and `RodataAt` (`0xfffa70..0x1000000`), sets `sp = RO_MS`,
`a5 = 0x1000000`, preserves inputs & zeros below `RO_MS`, and lands at `0x1004` (`mP 1`). -/
theorem rodecS_spec (sk : SecretKey) (msg : Message) :
    let s := initialState submission69 .sign (sk, msg)
    ∃ k t, k ≤ 8800 ∧ Steps signImage s k k t ∧
      t.pc = 0x1004#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 RO_MS ∧
      t.getReg .x15 = 0x1000000#64 ∧
      SkSeedInMem t (skSeedOf sk) ∧ SkPrfInMem t (skPrfOf sk) ∧ MsgInMem t msg ∧
      RodataAt t ∧ MsTabs t ∧ CodeW.Dig.M.MidTabAt t ∧
      ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_MS → t.getMem a = 0 := by
  have hfold : initialState submission69 .sign (sk, msg) =
      (((RodInit.dataSt 0xfffd20 sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords
        (BitVec.ofNat 64 48) (bytes msg)).setReg .x2 0xfffd20#64 := by
    have h : initialState submission69 .sign (sk, msg) =
      (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) sgData).writeBytesAsWords
        (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
        (BitVec.ofNat 64 (dataBase signImage)) := rfl
    rw [h, dataBase_sign]
  set s := initialState submission69 .sign (sk, msg) with hsDef
  set d := RodInit.dataSt 0xfffd20 sgData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a ha =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) ha
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a ha =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr ha)
  have hs_mem : ∀ a, s.getMem a = s2.getMem a := fun a => by rw [hfold]; rfl
  have hs_pc : s.pc = 0x1000#64 := by rw [hfold, h2, h1, hd]; unfold RodInit.dataSt; simp only [MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hs_sp : s.getReg .x2 = 0xfffd20#64 := by rw [hfold]; exact MachineState.getReg_setReg_eq (by decide)
  have ksk : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 :=
    RodInit.load_bytes _ 0 sk rfl (by decide)
  have hs_seed : SkSeedInMem s (skSeedOf sk) :=
    ⟨(hs_mem _).trans ((m2 _ (.inl (by decide))).trans ((ksk 2 (by decide)).trans (RodInit.seed_lo sk))),
     (hs_mem _).trans ((m2 _ (.inl (by decide))).trans ((ksk 3 (by decide)).trans (RodInit.seed_hi sk)))⟩
  have hs_prf : SkPrfInMem s (skPrfOf sk) :=
    ⟨(hs_mem _).trans ((m2 _ (.inl (by decide))).trans ((ksk 0 (by decide)).trans (RodInit.prf_lo sk))),
     (hs_mem _).trans ((m2 _ (.inl (by decide))).trans ((ksk 1 (by decide)).trans (RodInit.prf_hi sk)))⟩
  have hs_msg : MsgInMem s msg := fun i hi => (hs_mem _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega))
  have hs_zero : ∀ a : Word, 80 ≤ a.toNat → a.toNat < 0xfffd20 → s.getMem a = 0 := fun a hlo hhi => by
    rw [hs_mem, m2 _ (.inr hlo), m1 _ (by omega)]
    exact RodInit.data_zero 0xfffd20 736 _ _ sgData_len (by decide) hhi
  have hs_hi : ∀ a : Word, 0xfffd20 ≤ a.toNat → s.getMem a = d.getMem a := fun a ha => by
    rw [hs_mem, m2 _ (.inr (by omega)), m1 _ (by omega)]
  -- Step 1: entry j SG_PC_rodec
  have hstE := symRun_sound sgEntrySym (CodeAt.sub codeAt_SG_sg_start 0 1 (by decide)) s hs_pc trivial
  set u1 := sgEntrySym.res.toState s
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
  -- Step 2: MsGen (≤ 3200 steps)
  obtain ⟨kM, u2, hkM, hstM, hu2pc, hu2_2, hms2, hu2out⟩ :=
    MsGen.ms_gen_run sg_rodec_ms u1 rfl hs_sp
      (fun a h1 h2 => (hu1_mem a).trans (hs_zero a (by omega) (by omega)))
      (fun i hi => by
        unfold MachineState.getByte
        rw [hu1_mem, hs_hi _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact (dataSt_getByte 0xfffd20 sgData (by decide) (by rw [sgData_len]) i (by rw [sgData_len]; omega)).trans (sgData_ms i hi))
  -- Step 3: vf_core_run (5590 steps)
  obtain ⟨u3, hstC, hu3pc, hu3_5, _, hmid3, hro3, hu3lt⟩ :=
    vf_core_run sg_rodec_vf u2 hu2pc hu2_2
      (fun w hw => by
        rw [hu2out _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hu1_mem,
          hs_hi _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have haddr : 0xfffdb0 + 8 * w = 0xfffd20 + 8 * (18 + w) := by omega
        rw [haddr]
        exact (RodInit.load_word sgData (18 + w) 0xfffd20 _ (by rw [sgData_len]; decide) (by rw [sgData_len]; omega)).trans (sgData_mt w hw))
      (fun k hk => by
        unfold MachineState.getByte
        rw [hu2out _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)), hu1_mem,
          hs_hi _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have hb := dataSt_getByte 0xfffd20 sgData (by decide) (by rw [sgData_len]) (144 + (35 + k)) (by rw [sgData_len]; omega)
        rw [show 0xfffd20 + (144 + (35 + k)) = 0xfffdd3 + k by omega] at hb
        exact hb.trans ((sgData_vf (35 + k) (by omega)).trans (vfData_leb k hk)))
      (fun k hk => by
        unfold MachineState.getByte
        rw [hu2out _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)), hu1_mem,
          hs_hi _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have hb := dataSt_getByte 0xfffd20 sgData (by decide) (by rw [sgData_len]) (144 + (520 + k)) (by rw [sgData_len]; omega)
        rw [show 0xfffd20 + (144 + (520 + k)) = 0xffffb8 + k by omega] at hb
        exact hb.trans ((sgData_vf (520 + k) (by omega)).trans (vfData_sb k hk)))
  -- Step 4: tail (a5 = t0; sp = RO_MS; j 0x1004)
  have hstT := symRun_sound sgTailSym (CodeAt.sub codeAt_SG_rodec 119 4 (by decide)) u3 (by rw [hu3pc]; bv_omega) trivial
  set t := sgTailSym.res.toState u3 with ht
  have ht_mem : ∀ a, t.getMem a = u3.getMem a := fun _ => rfl
  have ht_lt : ∀ a : Word, a.toNat < 0xffe7f0 → t.getMem a = s.getMem a := fun a ha =>
    (ht_mem a).trans ((hu3lt a (by omega)).trans ((hu2out a (.inl ha)).trans (hu1_mem a)))
  refine ⟨1 + kM + 5590 + 4, t, by omega,
    Steps.of_eq (((hstE.trans hstM).trans hstC).trans hstT)
      (by simp [sgEntrySym.res, sgTailSym.res]) (by simp [sgEntrySym.res, sgTailSym.res]),
    rfl,
    by rw [ht, Result.toState, SymState.toState_getReg]; simp only [sgTailSym.res, RegFile.get, E.eval, BinOp.eval],
    by rw [ht, Result.toState, SymState.toState_getReg]; simp only [sgTailSym.res, RegFile.get, E.eval, BinOp.eval, hu3_5],
    ⟨(ht_lt _ (by decide)).trans hs_seed.1, (ht_lt _ (by decide)).trans hs_seed.2⟩,
    ⟨(ht_lt _ (by decide)).trans hs_prf.1, (ht_lt _ (by decide)).trans hs_prf.2⟩,
    fun i hi => (ht_lt _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs_msg i hi),
    fun i hi => (ht_mem _).trans (hro3 i hi),
    fun j hj i hi => ?_,
    fun i hi => (ht_mem _).trans (hmid3 i hi),
    fun a hlo hhi => (ht_lt a (by unfold RO_MS at hhi; omega)).trans (hs_zero a hlo (by unfold RO_MS at hhi; omega))⟩
  rw [ht_mem, bv_ofNat_add, show RO_MS + 640 * j + 8 * i = 0xffe7f0 + 8 * (80 * j + i) by simp only [RO_MS]; omega,
    hu3lt _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  exact hms2 (80 * j + i) (by omega)

end ShrincsGolfCandidate.S2769.Machine.RodecTop
