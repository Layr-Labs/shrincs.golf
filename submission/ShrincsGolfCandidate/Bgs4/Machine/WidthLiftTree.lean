import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.VerTree
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthLiftTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Scheme Rv Base Images VerTree
open private add_const_ne bv_ofNat_add_neg8_small bv_ofNat_shr_small bv_ofNat_slt_small bv_ofNat_sub_small bv_ofNat_toNat_small bv_ofNat_ult_small chainWireM_eq_chainM decode_jal_auth_rsn decode_jal_ch_rc decode_jal_ch_rsn decode_lbu_x13_x5_0 digits_of_scratch digits_of_stack hiMaskOf_append_singleton hiMaskOf_lt_pow hiMask_or_shl1 htL_bounds htVerTreeCode_len htW_sub1_le packHdr0_F_ht packHdr0_H_ht packHdr0_wotsLeaf runChainMem_sub_scratch scratchMem_sub_htVerTreeMem sigNodeAt_of_scratch sigNodeAt_of_stack sp32_off16 sp32_off8 stackSlot32_toNat vtBlkAuth0 vtBlkAuth1 vtBlkAuthLeft vtBlkAuthPost vtBlkAuthPre vtBlkAuthRight vtBlkCh0 vtBlkCh1 vtBlkCh2 vtBlkCh3 vtBlkEpi vtBlkLeafCp vtBlkLeafHdr vtBlkLeafPost vtBlkLeafPre vtBlkLeafZp vtBlkLeafZpTest vtBlkPrologue vtIndepAuth0 vtIndepAuth1 vtIndepAuthLeft vtIndepAuthPost vtIndepAuthPre vtIndepAuthRight vtIndepCh0 vtIndepCh1 vtIndepCh2 vtIndepCh3 vtIndepEpi vtIndepLeafCp vtIndepLeafHdr vtIndepLeafPost vtIndepLeafPre vtIndepLeafZp vtIndepLeafZpTest vtIndepPrologue vtMemNilAuth0 vtMemNilAuth1 vtMemNilAuthPost vtMemNilCh0 vtMemNilCh1 vtMemNilCh2 vtMemNilEpi vtMemNilLeafPost vtMemNilLeafPre vtMemNilLeafZpTest vtPresAuth0 vtPresAuth1 vtPresAuthLeft vtPresAuthPost vtPresAuthPre vtPresAuthRight vtPresCh0 vtPresCh1 vtPresCh2 vtPresCh3 vtPresEpi vtPresLeafCp vtPresLeafHdr vtPresLeafPost vtPresLeafPre vtPresLeafZp vtPresLeafZpTest vtPresPrologue MemEqOutside.mono RegsPreserved.trans_same from ShrincsGolfCandidate.Bgs4.Machine.VerTree
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
class Layout (old : Image) : Prop where
  tree : CodeAt old VR_PC_ht_ver_tree htVerTreeCode
  read : CodeAt old VR_PC_read_sig_node readSigNodeCode
  chain : CodeAt old VR_PC_run_chain runChainCode
variable {mirror : Image} [vtAsm : Layout mirror] [M : WidthLift.Mirror mirror]
variable [gc : WidthLift.Gate mirror (VR_PC_run_chain+92#64)]
variable [gl : WidthLift.Gate mirror (VR_PC_ht_ver_tree+248#64)]
variable [ga : WidthLift.Gate mirror (VR_PC_ht_ver_tree+448#64)]
include vtAsm M gc gl ga
private theorem vtPrologue_spec (s : MachineState)
    (hpc : s.pc = VR_PC_ht_ver_tree)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 32 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps mirror s 6 6 t ∧
      t.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 6) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffe0#64 ∧
      t.getReg .x22 = 0#64 ∧
      t.getReg .x23 = 0#64 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffe0#64) = s.getReg .x1 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffe0#64 + 8#64) = s.getReg .x22 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffe0#64 + 16#64) = s.getReg .x23 ∧
      RegsPreserved [.x2, .x22, .x23] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat)] s t := by
  have hsub0 : CodeAt mirror VR_PC_ht_ver_tree vtBlkPrologue := by
    simpa [vtBlkPrologue] using CodeAt.sub (vtAsm.tree) 0 6 (by rw [htVerTreeCode_len]; decide)
  have hsp_valid : ∀ k ∈ ([0, 8, 16] : List Nat),
      accessValid (s.getReg .x2 + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) 8 = true := by
    intro k hk
    have hkle : k ≤ 24 ∧ k % 8 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> omega
    exact accessValid_of_nat _ 8
      (by rw [stackSlot32_toNat hsp_lo k hkle.1]; omega)
      (by rw [stackSlot32_toNat hsp_lo k hkle.1]; omega)
  have hobl : vtSymPrologue.res.obligs s := by
    simp only [Result.obligs, vtSymPrologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨?_, ?_, ?_⟩
    · rw [← sp32_off16]; exact hsp_valid 16 (by simp)
    · rw [← sp32_off8];  exact hsp_valid 8 (by simp)
    · simpa using hsp_valid 0 (by simp)
  have hst : Steps mirror s 6 6 _ := symRun_reloc vtSymPrologue vtIndepPrologue hsub0 s hpc hobl
  set t := vtSymPrologue.res.st.toState s (vtSymPrologue.res.pc.eval s + (VR_PC_ht_ver_tree - 0x1000#64))
  have ht_mem : ∀ a, t.getMem a = memEval s vtSymPrologue.res.st.mem a :=
    fun a => SymState.toState_getMem _ _ _ a
  refine ⟨t, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved vtPresPrologue s _, ?_⟩
  · simp only [t, SymState.toState_pc, vtSymPrologue.res, E.eval]
    exact bv_reloc_pc0 VR_PC_ht_ver_tree 0x18#64
  · simp [t, vtSymPrologue.res, RegFile.get, E.eval, BinOp.eval]
  · simp [t, vtSymPrologue.res, RegFile.get, E.eval]
  · simp [t, vtSymPrologue.res, RegFile.get, E.eval]
  · have h16 := add_const_ne (s.getReg .x2) 0xffffffffffffffe0#64 0xfffffffffffffff0#64 (by decide)
    have h8  := add_const_ne (s.getReg .x2) 0xffffffffffffffe0#64 0xffffffffffffffe8#64 (by decide)
    rw [ht_mem]
    simp only [vtSymPrologue.res, memEval, Addr.eval, E.eval, h16, h8, ↓reduceIte]
  · have h16 := add_const_ne (s.getReg .x2) 0xffffffffffffffe8#64 0xfffffffffffffff0#64 (by decide)
    rw [sp32_off8, ht_mem]
    simp only [vtSymPrologue.res, memEval, Addr.eval, E.eval, h16, ↓reduceIte]
  · rw [sp32_off16, ht_mem]
    simp only [vtSymPrologue.res, memEval, Addr.eval, E.eval, ↓reduceIte]
  · intro a ha
    have hout := ha ((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat) (by simp)
    have hne : ∀ k ∈ ([0, 8, 16] : List Nat),
        a ≠ s.getReg .x2 + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k := by
      intro k hk heq
      have hkle : k ≤ 24 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> omega
      rw [heq, stackSlot32_toNat hsp_lo k hkle] at hout; omega
    have h0  : a ≠ s.getReg .x2 + 0xffffffffffffffe0#64 := by simpa using hne 0 (by simp)
    have h8  : a ≠ s.getReg .x2 + 0xffffffffffffffe8#64 := by rw [← sp32_off8];  exact hne 8 (by simp)
    have h16 : a ≠ s.getReg .x2 + 0xfffffffffffffff0#64 := by rw [← sp32_off16]; exact hne 16 (by simp)
    rw [ht_mem]
    simp only [vtSymPrologue.res, memEval, Addr.eval, E.eval, h0, h8, h16, ↓reduceIte]

private def vtEpiOut (s : MachineState) : MachineState :=
  let s1 := vtSymEpi.res.st.toState s
    (vtSymEpi.res.pc.eval s + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 121) - 0x1000#64))
  s1.setPC (s1.getReg .x1 &&& ~~~1#64)

private theorem vtEpi_spec (sp₀ : Word) (hsp_al : sp₀.toNat % 8 = 0)
    (hsp_lo : 32 ≤ sp₀.toNat) (hsp_hi : sp₀.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 121))
    (hsp : s.getReg .x2 = sp₀ + 0xffffffffffffffe0#64) :
    Steps mirror s 5 5 (vtEpiOut s) ∧
    (vtEpiOut s).pc = s.getMem (sp₀ + 0xffffffffffffffe0#64) &&& ~~~1#64 ∧
    (vtEpiOut s).getReg .x1 = s.getMem (sp₀ + 0xffffffffffffffe0#64) ∧
    (vtEpiOut s).getReg .x2 = sp₀ ∧
    (vtEpiOut s).getReg .x22 = s.getMem (sp₀ + 0xffffffffffffffe0#64 + 8#64) ∧
    (vtEpiOut s).getReg .x23 = s.getMem (sp₀ + 0xffffffffffffffe0#64 + 16#64) ∧
    RegsPreserved [.x1, .x2, .x22, .x23] s (vtEpiOut s) ∧
    (∀ a, (vtEpiOut s).getMem a = s.getMem a) := by
  have hsubEpi : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 121)) vtBlkEpi :=
    CodeAt.sub (vtAsm.tree) 121 4 (by rw [htVerTreeCode_len]; decide)
  have hret_code : htVerTreeCode[125]? = some 0x00008067#32 := rfl
  have hsp_valid : ∀ k ∈ ([0, 8, 16] : List Nat),
      accessValid (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) 8 = true := by
    intro k hk
    have hkle : k ≤ 24 ∧ k % 8 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> omega
    exact accessValid_of_nat _ 8
      (by rw [stackSlot32_toNat hsp_lo k hkle.1]; omega)
      (by rw [stackSlot32_toNat hsp_lo k hkle.1]; omega)
  have hobl : vtSymEpi.res.obligs s := by
    simp only [Result.obligs, vtSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    refine ⟨hsp_valid 16 (by simp), hsp_valid 8 (by simp), by simpa using hsp_valid 0 (by simp)⟩
  have hst0 : Steps mirror s 4 4 _ := symRun_reloc vtSymEpi vtIndepEpi hsubEpi s hpc hobl
  set s1 := vtSymEpi.res.st.toState s
    (vtSymEpi.res.pc.eval s + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 121) - 0x1000#64))
  have hpc1 : s1.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 125) := by
    simp only [s1, SymState.toState_pc, vtSymEpi.res, E.eval]
    exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 121)) 0x10#64
  have hstRet := Steps.of_ret (vtAsm.tree) 125 hret_code s1 hpc1
  have hregs0 : RegsPreserved [.x1, .x2, .x22, .x23] s s1 := SymState.regsPreserved vtPresEpi s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilEpi s _
  have hs1_x1 : s1.getReg .x1 = s.getMem (sp₀ + 0xffffffffffffffe0#64) := by
    simp [s1, vtSymEpi.res, RegFile.get, E.eval, hsp]
  have hs1_x2 : s1.getReg .x2 = sp₀ := by
    simp only [s1, SymState.toState_getReg, vtSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.add_assoc]
    simp
  change Steps mirror s 5 5 (s1.setPC (s1.getReg .x1 &&& ~~~1#64)) ∧ _
  refine ⟨Steps.of_eq (hst0.trans hstRet) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_x1],
    by change (s1.setPC _).getReg .x1 = _; rw [MachineState.getReg_setPC, hs1_x1],
    by change (s1.setPC _).getReg .x2 = _; rw [MachineState.getReg_setPC, hs1_x2],
    by change (s1.setPC _).getReg .x22 = _; simp [s1, vtSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by change (s1.setPC _).getReg .x23 = _; simp [s1, vtSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsp],
    hregs0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by change (s1.setPC _).getMem a = _; rw [MachineState.getMem_setPC, hmem0 a]⟩

/-! ============================================================================
    SECTION 4: Phase B — WOTS Chain Loop (`verifyTreeM.goChains`)
    ============================================================================ -/

private def vtChainClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x28, .x29, .x30, .x31]

private theorem vtChain_iter (layer tree leaf sigNodeIdx ci hiMask : Nat) (nd : Node) (v : Nat)
    (hl : layer < 16) (hlf : leaf < 4096)
    (hci : ci < htL layer)
    (hidx : sigNodeIdx + ci < TOTAL_NODES)
    (hv : v ≤ htW layer - 1)
    (hhiMask : hiMask < 2 ^ ci)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 6))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + ci))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 ci)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 hiMask)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL layer))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW layer - 1))
    (hnd : SigNodeAt s (sigNodeIdx + ci) nd)
    (hdig : (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = v) :
    let maxStep := htW layer - 1
    let L := htL layer
    WidthLift.Run (WidthLift.physical mirror) s (chainM layer tree leaf ci (maxStep - v) v nd) (52 + 18 * v)
      (fun t e cost =>
        t.pc = (if ci + 1 < L then VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 6)
                else VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 31)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + ci + 1) ∧
        t.getReg .x22 = BitVec.ofNat 64 (ci + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (hiMask + nodeHiBit e * 2 ^ ci) ∧
        t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)) = nodeLo0 e ∧
        t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)) = nodeLo1 e ∧
        (∀ j < ci,
          t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) ∧
          t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8))) ∧
        RegsPreserved vtChainClob s t ∧
        MemEqOutside htVerTreeScratchMem s t ∧
        cost.steps ≤ 52 + 18 * v ∧
        cost.cycles ≤ 52 + 147 * v ∧
        cost.blocks = v ∧
        cost.calls = v) := by
  intro maxStep L
  have hL_le : L ≤ 23 := (htL_bounds layer).2
  have hci_lt23 : ci < 23 := lt_of_lt_of_le hci hL_le
  have hms_le : maxStep ≤ 79 := htW_sub1_le layer
  have hsubCh0 : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 6)) vtBlkCh0 :=
    CodeAt.sub (vtAsm.tree) 6 1 (by rw [htVerTreeCode_len]; decide)
  have hsubCh1 : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 8)) vtBlkCh1 :=
    CodeAt.sub (vtAsm.tree) 8 4 (by rw [htVerTreeCode_len]; decide)
  have hsubCh2 : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 13)) vtBlkCh2 :=
    CodeAt.sub (vtAsm.tree) 13 7 (by rw [htVerTreeCode_len]; decide)
  have hsubCh3 : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 21)) vtBlkCh3 :=
    CodeAt.sub (vtAsm.tree) 21 10 (by rw [htVerTreeCode_len]; decide)
  have hjal_rsn : htVerTreeCode[7]? = some 0xfb1ff0ef#32 := rfl
  have hlbu_dig : htVerTreeCode[12]? = some 0x0002c683#32 := rfl
  have hjal_rc  : htVerTreeCode[20]? = some 0xefdff0ef#32 := rfl
  -- Step 1: [6] mv a0, s5; [7] call read_sig_node
  have hstCh0 : Steps mirror s 1 1 _ := symRun_reloc vtSymCh0 vtIndepCh0 hsubCh0 s hpc trivial
  set s1 := vtSymCh0.res.st.toState s
    (vtSymCh0.res.pc.eval s + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have hpc1 : s1.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 7) := by
    simp only [s1, SymState.toState_pc, vtSymCh0.res, E.eval]
    exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 6)) 4#64
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved vtPresCh0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilCh0 s _
  have hfJalRsn : fetch mirror s1 = some (.base (.JAL .x1 0x1fffb0#21)) := by
    rw [CodeAt.fetch_at (vtAsm.tree) 7 _ hjal_rsn s1 hpc1, decode_jal_ch_rsn]
  have hstJalRsn := Steps.of_jal_ra hfJalRsn
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1fffb0#21)
  have hpc2 : s2.pc = VR_PC_read_sig_node := by
    change s1.pc + signExtend21 0x1fffb0#21 = _; rw [hpc1]; decide
  have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (sigNodeIdx + ci) := by
    dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide)]
    simp [s1, vtSymCh0.res, RegFile.get, E.eval, hs5]
  have hnd2 : SigNodeAt s2 (sigNodeIdx + ci) nd := by
    have hm : ∀ a, s2.getMem a = s.getMem a := fun a => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    exact ⟨by rw [hm]; exact hnd.1, by rw [hm]; exact hnd.2.1,
      by unfold MachineState.getByte; rw [hm]; exact hnd.2.2⟩
  obtain ⟨s3, hstRsn, hpc3', hs3_14, hs3_15, hs3_16, hregs3, hmem3⟩ :=
    readSigNode_spec_at (vtAsm.read) (sigNodeIdx + ci) hidx nd s2 hpc2 hs2_a0 hnd2
  have hpc3 : s3.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 8) := by
    rw [hpc3']; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
  have hregs_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16] s s3 := by
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s1 _)
    exact hregs1.mono (by decide)
  have hmem_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
    rw [hmem3 a]; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  -- Step 2: [8..11] s5++, t0 = ADDR_DIGITS + ci
  have hstCh1 : Steps mirror s3 4 4 _ := symRun_reloc vtSymCh1 vtIndepCh1 hsubCh1 s3 hpc3 trivial
  set s4 := vtSymCh1.res.st.toState s3
    (vtSymCh1.res.pc.eval s3 + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
  have hpc4 : s4.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 12) := by
    simp only [s4, SymState.toState_pc, vtSymCh1.res, E.eval]
    exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 8)) 0x10#64
  have hregs4 : RegsPreserved [.x5, .x21] s3 s4 := SymState.regsPreserved vtPresCh1 s3 _
  have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilCh1 s3 _ a).trans (hmem_s3 a)
  have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + ci + 1) := by
    simp only [s4, SymState.toState_getReg, vtSymCh1.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s3 .x21 (by decide), hs5, bv_ofNat_add]
  have hs4_x5 : s4.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    simp only [s4, SymState.toState_getReg, vtSymCh1.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s3 .x22 (by decide), hs6, ADDR_DIGITS]
    exact BitVec.add_comm _ _
  -- Step 3: [12] lbu a3, 0(t0)
  have hflbu : fetch mirror s4 = some (.base (.LBU .x13 .x5 0#12)) := by
    rw [CodeAt.fetch_at (vtAsm.tree) 12 _ hlbu_dig s4 hpc4, decode_lbu_x13_x5_0]
  have haddr_dig : s4.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    rw [hs4_x5]; simp [signExtend12]
  have hval_dig : accessValid (s4.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [haddr_dig, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 1
      (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
  have hstLbu := Steps.of_lbu hflbu hval_dig
  set s5 := (s4.setReg .x13 ((s4.getByte (s4.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s4.pc + 4#64)
  have hpc5 : s5.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 13) := by
    change s4.pc + 4#64 = _; rw [hpc4, BitVec.add_assoc]; rfl
  have hregs5 : RegsPreserved [.x13] s4 s5 :=
    (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by
    dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4]
  have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 v := by
    dsimp only [s5]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_dig]
    have hgb : s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
      unfold MachineState.getByte; rw [hmem4]
    rw [hgb]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_small (by omega)]
  -- Step 4: [13..19] a2 = maxStep - v, a0 = hdr0_base, a1 = tree; [20] call run_chain
  have hstCh2 : Steps mirror s5 7 7 _ := symRun_reloc vtSymCh2 vtIndepCh2 hsubCh2 s5 hpc5 trivial
  set s6 := vtSymCh2.res.st.toState s5
    (vtSymCh2.res.pc.eval s5 + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
  have hpc6 : s6.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 20) := by
    simp only [s6, SymState.toState_pc, vtSymCh2.res, E.eval]
    exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 13)) 0x1c#64
  have hregs6 : RegsPreserved [.x7, .x10, .x11, .x12] s5 s6 := SymState.regsPreserved vtPresCh2 s5 _
  have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilCh2 s5 _ a).trans (hmem5 a)
  have hregs_s5 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x13, .x14, .x15, .x16, .x21] s s5 := by
    refine RegsPreserved.trans_same ?_ (hregs5.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs4.mono (by decide))
    exact hregs_s3.mono (by decide)
  have hs6_10 : s6.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
    have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have h28 : (28#64 : Word).toNat % 64 = 28 := rfl
    simp only [s6, SymState.toState_getReg, vtSymCh2.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s5 .x9 (by decide), hs1, hregs_s5 .x20 (by decide), hs4,
      hregs_s5 .x22 (by decide), hs6, h12, h16, h28]
    exact packHdr0_F_ht layer leaf ci hl hlf (by omega)
  have hs6_11 : s6.getReg .x11 = BitVec.ofNat 64 tree := by
    simp only [s6, SymState.toState_getReg, vtSymCh2.res, RegFile.get, E.eval,
      hregs_s5 .x18 (by decide), hs2]
  have hs6_12 : s6.getReg .x12 = BitVec.ofNat 64 (maxStep - v) := by
    have hs5_25 : s5.getReg .x25 = BitVec.ofNat 64 maxStep := by
      rw [hregs_s5 .x25 (by decide), hs9]
    simp only [s6, SymState.toState_getReg, vtSymCh2.res, RegFile.get, E.eval, BinOp.eval, hs5_25, hs5_13]
    exact bv_ofNat_sub_small hv (by omega)
  have hfJalRc : fetch mirror s6 = some (.base (.JAL .x1 0x1ffefc#21)) := by
    rw [CodeAt.fetch_at (vtAsm.tree) 20 _ hjal_rc s6 hpc6, decode_jal_ch_rc]
  have hstJalRc := Steps.of_jal_ra hfJalRc
  set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x1ffefc#21)
  have hpc7 : s7.pc = VR_PC_run_chain := by
    change s6.pc + signExtend21 0x1ffefc#21 = _; rw [hpc6]; decide
  have hregs7 : RegsPreserved [.x1] s6 s7 :=
    (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hregs_s7 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21] s s7 := by
    refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs6.mono (by decide))
    exact hregs_s5.mono (by decide)
  have hmem_s7 : ∀ a, s7.getMem a = s.getMem a := fun a => by
    dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
  have hs7_ra : s7.getReg .x1 = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 21) := by
    dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]
    rw [BitVec.add_assoc]; rfl
  have hstPre : Steps mirror s 28 28 s7 :=
    Steps.of_eq ((((((hstCh0.trans hstJalRsn).trans hstRsn).trans hstCh1).trans hstLbu).trans hstCh2).trans hstJalRc)
      rfl rfl
  -- Step 5: run_chain
  have hrc := WidthLiftChain.runChain_spec (vtAsm.chain) KIND_F_HT layer tree leaf ci (maxStep - v) v nd
    (by decide) hl hlf (by omega) (by omega) s7 hpc7
    (by rw [hregs7 .x10 (by decide), hs6_10])
    (by rw [hregs7 .x11 (by decide), hs6_11])
    (by rw [hregs7 .x12 (by decide), hs6_12])
    (by rw [hregs7 .x13 (by decide), hregs6 .x13 (by decide), hs5_13])
    (by rw [hregs7 .x14 (by decide), hregs6 .x14 (by decide), hregs5 .x14 (by decide),
            hregs4 .x14 (by decide), hs3_14])
    (by rw [hregs7 .x15 (by decide), hregs6 .x15 (by decide), hregs5 .x15 (by decide),
            hregs4 .x15 (by decide), hs3_15])
    (by rw [hregs7 .x16 (by decide), hregs6 .x16 (by decide), hregs5 .x16 (by decide),
            hregs4 .x16 (by decide), hs3_16])
  rw [chainWireM_eq_chainM] at hrc
  have hPreRc := WidthLift.Mirror.steps_then hstPre hrc
  -- Step 6: [21..30] store endpoint to EBUF + 16*ci, update s7, s6++, branch
  have hPost : ∀ (u : MachineState) (e : Node) (c₁ : ExecCost),
      (∃ c', (u.pc = s7.getReg .x1 &&& ~~~1#64 ∧
              u.getReg .x14 = nodeLo0 e ∧
              u.getReg .x15 = nodeLo1 e ∧
              u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e) ∧
              RegsPreserved runChainClob s7 u ∧
              MemEqOutside runChainMem s7 u ∧
              c' = if v = 0 then ⟨2, 2, 0, 0⟩ else ⟨14 + 18 * v, 14 + 147 * v, v, v⟩) ∧
            c'.steps ≤ 14 + 18 * v ∧
            c₁ = (ExecCost.mk 28 28 0 0).add c') →
      c₁.steps ≤ 28 + (14 + 18 * v) →
      Steps mirror u 10 10
        (vtSymCh3.res.st.toState u (vtSymCh3.res.pc.eval u + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 21) - 0x1000#64))) := by
    intro u e c₁ ⟨c', ⟨hupc, _, _, _, hregU, _, _⟩, _, _⟩ _
    have hupc' : u.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 21) := by
      rw [hupc, hs7_ra]; decide
    have hu6 : u.getReg .x22 = BitVec.ofNat 64 ci := by
      rw [hregU .x22 (by decide), hregs_s7 .x22 (by decide), hs6]
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    have hebuf0 : (BitVec.ofNat 64 ci <<< 4) + 0x2800#64 = BitVec.ofNat 64 (0x2800 + 16 * ci) := by
      rw [bv_ofNat_shl, show (0x2800#64 : Word) = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hebuf8 : (BitVec.ofNat 64 ci <<< 4) + 0x2808#64 = BitVec.ofNat 64 (0x2800 + 16 * ci + 8) := by
      rw [bv_ofNat_shl, show (0x2808#64 : Word) = BitVec.ofNat 64 0x2808 by rfl, bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hobl3 : vtSymCh3.res.obligs u := by
      simp only [Result.obligs, vtSymCh3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu6, hsh4, hebuf0, hebuf8]
      refine ⟨accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_small (by omega)]; omega),
              accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_small (by omega)]; omega)⟩
    exact symRun_reloc vtSymCh3 vtIndepCh3 hsubCh3 u hupc' hobl3
  have hAll := WidthLift.Mirror.then_steps hPreRc hPost
  refine hAll.conseq (m₂ := 52 + 18 * v) (by omega) ?_
  rintro t e cost ⟨u, c₁, ⟨c', ⟨_, hu14, hu15, hu16, hregU, hmemU, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hu22 : u.getReg .x22 = BitVec.ofNat 64 ci := by
    rw [hregU .x22 (by decide), hregs_s7 .x22 (by decide), hs6]
  have hu23 : u.getReg .x23 = BitVec.ofNat 64 hiMask := by
    rw [hregU .x23 (by decide), hregs_s7 .x23 (by decide), hs7]
  have hu24 : u.getReg .x24 = BitVec.ofNat 64 L := by
    rw [hregU .x24 (by decide), hregs_s7 .x24 (by decide), hs8]
  have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have hebuf0 : (BitVec.ofNat 64 ci <<< 4) + 0x2800#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
    rw [bv_ofNat_shl, BitVec.add_comm]
    apply congrArg (ADDR_EBUF + ·); apply congrArg (BitVec.ofNat 64); omega
  have hebuf8 : (BitVec.ofNat 64 ci <<< 4) + 0x2808#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    rw [bv_ofNat_shl, show (0x2808#64 : Word) = BitVec.ofNat 64 0x2808 by rfl,
        show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add, bv_ofNat_add]
    apply congrArg (BitVec.ofNat 64); omega
  let pcT := vtSymCh3.res.pc.eval u + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 21) - 0x1000#64)
  have hregsT : RegsPreserved [.x5, .x6, .x22, .x23] u (vtSymCh3.res.st.toState u pcT) :=
    SymState.regsPreserved vtPresCh3 u pcT
  have hregs_all : RegsPreserved vtChainClob s (vtSymCh3.res.st.toState u pcT) := by
    refine RegsPreserved.trans_same ?_ (hregsT.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregU.mono (by decide))
    exact hregs_s7.mono (by decide)
  have hmemU_scratch : MemEqOutside htVerTreeScratchMem s u := by
    intro a ha
    have h1 := MemEqOutside.mono hmemU runChainMem_sub_scratch a ha
    rw [h1, hmem_s7 a]
  have hmem_t_ne : ∀ a : Word,
      a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) →
      a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) →
      (vtSymCh3.res.st.toState u pcT).getMem a = u.getMem a := by
    intro a hne0 hne8
    simp only [SymState.toState_getMem, vtSymCh3.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu22, hsh4, hebuf0, hebuf8]
    simp [hne0, hne8]
  have hlt_slt : BitVec.slt (BitVec.ofNat 64 ci + 1#64) (BitVec.ofNat 64 L) = decide (ci + 1 < L) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
        bv_ofNat_slt_small (by omega) (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hregs_all, ?_, ?_, ?_, ?_, ?_⟩
  · -- t.pc
    simp only [SymState.toState_pc, vtSymCh3.res, E.eval, CmpOp.eval, BinOp.eval, hu22, hu24, hlt_slt]
    by_cases hlt : ci + 1 < L
    · simp only [hlt, decide_true, ↓reduceIte]
      simpa using bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 21)) 0xffffffffffffffc4#64
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 21)) 0x28#64
  · -- s5 = sigNodeIdx + ci + 1
    rw [hregsT .x21 (by decide), hregU .x21 (by decide), hregs7 .x21 (by decide),
        hregs6 .x21 (by decide), hregs5 .x21 (by decide), hs4_21]
  · -- s6 = ci + 1
    simp only [SymState.toState_getReg, vtSymCh3.res, RegFile.get, E.eval, BinOp.eval, hu22, bv_ofNat_add]
  · -- s7 = hiMask + nodeHiBit e * 2^ci
    simp only [SymState.toState_getReg, vtSymCh3.res, RegFile.get, E.eval, BinOp.eval, hu23, hu16, hu22]
    have hci64 : (BitVec.ofNat 64 ci).toNat % 64 = ci := by
      rw [bv_ofNat_toNat_small (by omega)]; omega
    rw [hci64]
    have hhb : nodeHiBit e < 2 := by unfold nodeHiBit; split <;> decide
    have h2ci : 2 ^ ci ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul_lt : nodeHiBit e * 2 ^ ci < 2 ^ 64 := by
      calc nodeHiBit e * 2 ^ ci ≤ 1 * 2 ^ 23 := Nat.mul_le_mul (by omega) h2ci
        _ < 2 ^ 64 := by norm_num
    exact bv_or_shift_eq_add hhiMask (by omega) hmul_lt
  · -- EBUF + 16*ci = nodeLo0 e
    have hne : ADDR_EBUF + BitVec.ofNat 64 (16 * ci) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
      intro h; have := congrArg BitVec.toNat h
      rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
      omega
    simp only [SymState.toState_getMem, vtSymCh3.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu22, hsh4, hebuf0, hebuf8, hne, ↓reduceIte, hu14]
  · -- EBUF + 16*ci + 8 = nodeLo1 e
    simp only [SymState.toState_getMem, vtSymCh3.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu22, hsh4, hebuf8, ↓reduceIte, hu15]
  · -- previous EBUF entries preserved
    intro j hj
    have hne_fn : ∀ (off₁ off₂ : Nat), off₁ ≤ 8 → off₂ ≤ 8 →
        ADDR_EBUF + BitVec.ofNat 64 (16 * j + off₁) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + off₂) := by
      intro off₁ off₂ ho₁ ho₂ h
      have := congrArg BitVec.toNat h
      rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
      omega
    have hne_rc : ∀ (off : Nat), off ≤ 8 →
        ∀ rng ∈ runChainMem,
          (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat < rng.1 ∨
          rng.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat := by
      intro off ho rng hrng
      rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)]
      simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> omega
    constructor
    · rw [hmem_t_ne _ (by simpa using hne_fn 0 0 (by omega) (by omega))
            (by simpa using hne_fn 0 8 (by omega) (by omega)),
          hmemU _ (by simpa using hne_rc 0 (by omega)), hmem_s7]
    · rw [hmem_t_ne _ (by simpa using hne_fn 8 0 (by omega) (by omega))
            (hne_fn 8 8 (by omega) (by omega)),
          hmemU _ (hne_rc 8 (by omega)), hmem_s7]
  · -- MemEqOutside htVerTreeScratchMem
    intro a ha
    have hout := ha (0x2800, 0x2970) (by simp [htVerTreeScratchMem])
    rw [hmem_t_ne a
      (by intro h; rw [h, show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_small (by omega)] at hout; omega)
      (by intro h; rw [h, show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_small (by omega)] at hout; omega)]
    exact hmemU_scratch a ha
  · split_ifs <;> simp only [ExecCost.add] <;> omega
  · split_ifs <;> simp only [ExecCost.add] <;> omega
  · split_ifs with hv0 <;> simp only [ExecCost.add] <;> omega
  · split_ifs with hv0 <;> simp only [ExecCost.add] <;> omega

private theorem vtChain_loop (layer tree leaf sigNodeIdx : Nat) (vf : Nat → Nat)
    (hl : layer < 16) (hlf : leaf < 4096)
    (hvf : ∀ ci < htL layer, vf ci ≤ htW layer - 1) :
    let maxStep := htW layer - 1
    let L := htL layer
    ∀ (cs : List Node) (ci : Nat) (acc : List Node) (s : MachineState),
      1 ≤ cs.length → ci + cs.length = L → (hacc : acc.length = ci) →
      sigNodeIdx + L ≤ TOTAL_NODES →
      s.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 6) →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x20 = BitVec.ofNat 64 leaf →
      s.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + ci) →
      s.getReg .x22 = BitVec.ofNat 64 ci →
      s.getReg .x23 = BitVec.ofNat 64 (hiMaskOf acc.reverse) →
      s.getReg .x24 = BitVec.ofNat 64 L →
      s.getReg .x25 = BitVec.ofNat 64 maxStep →
      (∀ j (hj : j < ci),
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 (acc.reverse[j]'(by simp [hacc, hj])) ∧
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 (acc.reverse[j]'(by simp [hacc, hj]))) →
      (∀ j (hj : j < cs.length), SigNodeAt s (sigNodeIdx + ci + j) cs[j]) →
      (∀ k < L, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 k)).toNat = vf k) →
      WidthLift.Run (WidthLift.physical mirror) s (verifyTreeM.goChains layer tree leaf vf maxStep ci cs acc)
        (52 * cs.length + 18 * ∑ i ∈ Finset.range cs.length, vf (ci + i))
        (fun t endpoints cost =>
          t.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 31) ∧
          endpoints.length = L ∧
          t.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + L) ∧
          t.getReg .x23 = BitVec.ofNat 64 (hiMaskOf endpoints) ∧
          (∀ j (hj : j < endpoints.length),
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 endpoints[j] ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 endpoints[j]) ∧
          RegsPreserved vtChainClob s t ∧
          MemEqOutside htVerTreeScratchMem s t ∧
          cost.steps ≤ 52 * cs.length + 18 * ∑ i ∈ Finset.range cs.length, vf (ci + i) ∧
          cost.cycles ≤ 52 * cs.length + 147 * ∑ i ∈ Finset.range cs.length, vf (ci + i) ∧
          cost.blocks = ∑ i ∈ Finset.range cs.length, vf (ci + i) ∧
          cost.calls = ∑ i ∈ Finset.range cs.length, vf (ci + i)) := by
  intro maxStep L cs
  induction cs with
  | nil => intro _ _ _ h1; simp at h1
  | cons nd rest ih =>
    intro ci acc s _ hlen hacc htot hpc hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 hebuf hsig hdig
    have hci : ci < L := by simp at hlen; omega
    have hL_le : L ≤ 23 := (htL_bounds layer).2
    have hhiLt : hiMaskOf acc.reverse < 2 ^ ci := by
      have := hiMaskOf_lt_pow acc.reverse
      simpa [hacc] using this
    have hnd : SigNodeAt s (sigNodeIdx + ci) nd := by
      have h := hsig 0 (by simp)
      rwa [Nat.add_zero] at h
    have hiter := vtChain_iter (mirror:=mirror) layer tree leaf sigNodeIdx ci (hiMaskOf acc.reverse) nd (vf ci)
      hl hlf hci (by omega) (hvf ci hci) hhiLt s hpc hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 hnd (hdig ci hci)
    have hsum_split : (∑ i ∈ Finset.range (nd :: rest).length, vf (ci + i)) =
        vf ci + ∑ i ∈ Finset.range rest.length, vf (ci + 1 + i) := by
      simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero]
      rw [Nat.add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro k _
      congr 1; omega
    cases rest with
    | nil =>
      have hci1 : ci + 1 = L := by simp at hlen; omega
      have hnotlt : ¬ (ci + 1 < L) := by omega
      simp only [verifyTreeM.goChains]
      have heq_bind : (chainM layer tree leaf ci (maxStep - vf ci) (vf ci) nd >>=
          fun e => pure (e :: acc).reverse) =
          (fun e => (e :: acc).reverse) <$> chainM layer tree leaf ci (maxStep - vf ci) (vf ci) nd := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [heq_bind]
      refine (WidthLift.Run.map (fun e => (e :: acc).reverse) hiter).conseq
        (m₂ := 52 * (nd :: []).length + 18 * ∑ i ∈ Finset.range (nd :: []).length, vf (ci + i))
        (by rw [hsum_split]; simp) ?_
      rintro t endpoints cost ⟨e, ⟨htpc, ht21, _, ht23, hte0, hte1, hteprev, hregs, hmem, hst, hcy, hbl, hca⟩, rfl⟩ _
      have hrev : (e :: acc).reverse = acc.reverse ++ [e] := List.reverse_cons
      have hlen_rev : acc.reverse.length = ci := by simp [hacc]
      have hrev_len : (e :: acc).reverse.length = L := by simp [hacc, hci1]
      have hhm : hiMaskOf (e :: acc).reverse = hiMaskOf acc.reverse + nodeHiBit e * 2 ^ ci := by
        rw [hrev, hiMaskOf_append_singleton]; simp [hacc]
      refine ⟨by simpa [L, hnotlt] using htpc, hrev_len, by simpa [hci1, Nat.add_assoc] using ht21,
        by rw [hhm]; exact ht23, ?_, hregs, hmem,
        by rw [hsum_split]; simp; omega,
        by rw [hsum_split]; simp; omega,
        by rw [hsum_split]; simp [hbl],
        by rw [hsum_split]; simp [hca]⟩
      intro j hj
      have hjL : j < L := by rw [← hrev_len]; exact hj
      by_cases hjlt : j < ci
      · obtain ⟨hp0, hp1⟩ := hteprev j hjlt
        obtain ⟨he0, he1⟩ := hebuf j hjlt
        have hget : (e :: acc).reverse[j]'hj = acc.reverse[j]'(by rw [hlen_rev]; exact hjlt) := by
          simp only [hrev, List.getElem_append_left (by rw [hlen_rev]; exact hjlt)]
        rw [hget]; exact ⟨hp0.trans he0, hp1.trans he1⟩
      · have hjeq : j = ci := by omega
        subst j
        have hget : (e :: acc).reverse[ci]'hj = e := by
          simp only [hrev, List.getElem_append_right (by rw [hlen_rev])]
          simp [hlen_rev]
        rw [hget]; exact ⟨hte0, hte1⟩
    | cons nd' rest' =>
      have hci_lt : ci + 1 < L := by simp at hlen; omega
      simp only [verifyTreeM.goChains]
      refine (WidthLift.Run.bind hiter (fun s1 e c₁ ⟨hs1_pc, hs1_21, hs1_22, hs1_23, hs1_e0, hs1_e1,
          hs1_prev, hregs1, hmem1, hst1, hcy1, hbl1, hca1⟩ _ => by
        have hrev : (e :: acc).reverse = acc.reverse ++ [e] := List.reverse_cons
        have hlen_rev : acc.reverse.length = ci := by simp [hacc]
        have hhm : hiMaskOf (e :: acc).reverse = hiMaskOf acc.reverse + nodeHiBit e * 2 ^ ci := by
          rw [hrev, hiMaskOf_append_singleton]; simp [hacc]
        have hacc' : (e :: acc).length = ci + 1 := by simp [hacc]
        have hs1_ebuf : ∀ j (hj : j < ci + 1),
            s1.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) =
              nodeLo0 ((e :: acc).reverse[j]'(by rw [List.length_reverse, hacc']; exact hj)) ∧
            s1.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) =
              nodeLo1 ((e :: acc).reverse[j]'(by rw [List.length_reverse, hacc']; exact hj)) := by
          intro j hj
          by_cases hjlt : j < ci
          · obtain ⟨hp0, hp1⟩ := hs1_prev j hjlt
            obtain ⟨he0, he1⟩ := hebuf j hjlt
            have hget : (e :: acc).reverse[j]'(by rw [List.length_reverse, hacc']; exact hj) =
                acc.reverse[j]'(by rw [hlen_rev]; exact hjlt) := by
              simp only [hrev, List.getElem_append_left (by rw [hlen_rev]; exact hjlt)]
            rw [hget]; exact ⟨hp0.trans he0, hp1.trans he1⟩
          · have hjeq : j = ci := by omega
            subst j
            have hget : (e :: acc).reverse[ci]'(by rw [List.length_reverse, hacc']; exact hj) = e := by
              simp only [hrev, List.getElem_append_right (by rw [hlen_rev])]
              simp [hlen_rev]
            rw [hget]; exact ⟨hs1_e0, hs1_e1⟩
        exact ih (ci + 1) (e :: acc) s1 (by simp) (by simp at hlen ⊢; omega) hacc' htot
          (by simpa [L, hci_lt] using hs1_pc)
          (by rw [hregs1 .x9 (by decide), hs1])
          (by rw [hregs1 .x18 (by decide), hs2])
          (by rw [hregs1 .x20 (by decide), hs4])
          (by simpa [Nat.add_assoc] using hs1_21)
          hs1_22 (by rw [hhm]; exact hs1_23)
          (by rw [hregs1 .x24 (by decide), hs8])
          (by rw [hregs1 .x25 (by decide), hs9])
          hs1_ebuf
          (fun j hj => by
            have hidx_eq : sigNodeIdx + (ci + 1) + j = sigNodeIdx + ci + (j + 1) := by omega
            have hprev : SigNodeAt s (sigNodeIdx + (ci + 1) + j) (nd' :: rest')[j] := by
              rw [hidx_eq]
              exact hsig (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
            exact sigNodeAt_of_scratch hmem1 (by simp only [List.length_cons] at hlen hj; omega) hprev)
          (fun k hk => by rw [digits_of_scratch hmem1 (lt_of_lt_of_le hk hL_le), hdig k hk])
      )).conseq (m₂ := 52 * (nd :: nd' :: rest').length + 18 * ∑ i ∈ Finset.range (nd :: nd' :: rest').length, vf (ci + i))
        (by rw [hsum_split]; simp only [List.length_cons]; omega) ?_
      rintro t endpoints cost ⟨s1, e, c₁, c₂,
        ⟨_, _, _, _, _, _, _, hregs1, hmem1, hst1, hcy1, hbl1, hca1⟩, _,
        ⟨htpc, hlen', ht21, ht23, htebuf, hregs2, hmem2, hst2, hcy2, hbl2, hca2⟩, _, rfl⟩ _
      refine ⟨htpc, hlen', ht21, ht23, htebuf,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add]; rw [hsum_split]; simp only [List.length_cons] at hst2 ⊢; omega
      · simp only [ExecCost.add]; rw [hsum_split]; simp only [List.length_cons] at hcy2 ⊢; omega
      · simp only [ExecCost.add]; rw [hsum_split, hbl1, hbl2]
      · simp only [ExecCost.add]; rw [hsum_split, hca1, hca2]

/-! ============================================================================
    SECTION 5: Phase C — Constant 6-Block Leaf Hash (`wireWotsLeaf`)
    ============================================================================ -/

private theorem vtCp_loop (L : Nat) (hL : L ≤ 23) :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem = 2 * L →
      s.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 45) →
      s.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * done) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
      s.getReg .x29 = BitVec.ofNat 64 (8 * rem) →
      ∃ t : MachineState,
        Steps mirror s (6 * rem) (6 * rem) t ∧
        t.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 51) ∧
        t.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 16 * L) ∧
        (∀ j < rem,
          t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + j))) =
          s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (done + j)))) ∧
        RegsPreserved [.x7, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000 + 16 + 8 * done, 0x1000 + 16 + 16 * L)] s t := by
  have hsubCp : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 45)) vtBlkLeafCp :=
    CodeAt.sub (vtAsm.tree) 45 6 (by rw [htVerTreeCode_len]; decide)
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro done s _ hdr hpc hx7 hx28 hx29
    have hsrc : s.getReg .x7 = BitVec.ofNat 64 (0x2800 + 8 * done) := by
      rw [hx7, show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add]
    have hdst : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 16 + 8 * done) := by
      rw [hx28, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add]
      congr 1; omega
    have hobl : vtSymLeafCp.res.obligs s := by
      simp only [Result.obligs, vtSymLeafCp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsrc, hdst,
        BitVec.add_zero]
      refine ⟨accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_small (by omega)]; omega),
              accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_small (by omega)]; omega)⟩
    have hst1 : Steps mirror s 6 6 _ := symRun_reloc vtSymLeafCp vtIndepLeafCp hsubCp s hpc hobl
    set s1 := vtSymLeafCp.res.st.toState s
      (vtSymLeafCp.res.pc.eval s + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved vtPresLeafCp s _
    have hs1_x7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, vtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval,
        hx7, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (ADDR_EBUF + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, vtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval,
        hx28, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (ADDR_HBUF + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * rem') := by
      simp only [s1, SymState.toState_getReg, vtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx29]
      rw [bv_ofNat_add_neg8_small (by omega) (by omega)]
      rfl
    have hs1_eq : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) =
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * done)) := by
      simp only [s1, SymState.toState_getMem, vtSymLeafCp.res, memEval, Addr.eval, E.eval, hx7, hx28,
        BitVec.add_zero, ↓reduceIte]
    have hs1_ne : ∀ a : Word, a ≠ ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
        s1.getMem a = s.getMem a := by
      intro a hne
      simp only [s1, SymState.toState_getMem, vtSymLeafCp.res, memEval, Addr.eval, E.eval, hx28]
      simp [hne]
    have hrem_sub : BitVec.ofNat 64 (8 * (rem' + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * rem') := by
      rw [bv_ofNat_add_neg8_small (by omega) (by omega)]; rfl
    cases rem' with
    | zero =>
      have hpc1 : s1.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 51) := by
        simp only [s1, SymState.toState_pc, vtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval,
          hx29, hrem_sub, Nat.mul_zero]
        exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 45)) 0x18#64
      refine ⟨s1, hst1, hpc1, by rw [hs1_x28]; congr 2; omega, ?_, hregs1, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_eq
      · intro a ha
        have hout := ha (0x1000 + 16 + 8 * done, 0x1000 + 16 + 16 * L) (by simp)
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega
    | succ rem'' =>
      have hne0 : BitVec.ofNat 64 (8 * (rem'' + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_small (by omega)] at this; simp at this
      have hpc1 : s1.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 45) := by
        simp only [s1, SymState.toState_pc, vtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval,
          hx29, hrem_sub, bne_iff_ne, ne_eq, hne0, not_false_eq_true, ↓reduceIte]
        have h := bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 45)) 0#64
        simp only [BitVec.add_zero] at h; exact h
      obtain ⟨t, hst2, hpc2, ht28, htcopy, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hs1_x7 hs1_x28 hs1_x29
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), hpc2, ht28, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          have hkeep := hmem2 (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by omega)]
            omega)
          rw [hkeep, hs1_eq]
        | succ j' =>
          have h := htcopy j' (by omega)
          rw [show done + 1 + j' = done + (j' + 1) by omega] at h
          rw [h]
          apply hs1_ne
          intro heq; have := congrArg BitVec.toNat heq
          rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl,
              show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl,
              bv_ofNat_add, bv_ofNat_add,
              bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
          omega
      · intro a ha
        have hout := ha (0x1000 + 16 + 8 * done, 0x1000 + 16 + 16 * L) (by simp)
        rw [hmem2 a (by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega)]
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega

private theorem vtZp_loop :
    ∀ (rem curWord : Nat) (s : MachineState),
      1 ≤ rem → curWord + rem = 48 →
      s.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 54) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * curWord) →
      s.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 384 →
      ∃ t : MachineState,
        Steps mirror s (3 * rem) (3 * rem) t ∧
        t.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 57) ∧
        (∀ w, curWord ≤ w → w < 48 → t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) = 0#64) ∧
        RegsPreserved [.x28] s t ∧
        MemEqOutside [(0x1000 + 8 * curWord, 0x1000 + 384)] s t := by
  have hsubZp : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 54)) vtBlkLeafZp :=
    CodeAt.sub (vtAsm.tree) 54 3 (by rw [htVerTreeCode_len]; decide)
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro curWord s _ hce hpc hx28 hx29
    have hdst : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 8 * curWord) := by
      rw [hx28, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add]
    have hobl : vtSymLeafZp.res.obligs s := by
      simp only [Result.obligs, vtSymLeafZp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hdst,
        BitVec.add_zero]
      exact accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_small (by omega)]; omega)
    have hst1 : Steps mirror s 3 3 _ := symRun_reloc vtSymLeafZp vtIndepLeafZp hsubZp s hpc hobl
    set s1 := vtSymLeafZp.res.st.toState s
      (vtSymLeafZp.res.pc.eval s + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 54) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28] s s1 := SymState.regsPreserved vtPresLeafZp s _
    have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * (curWord + 1)) := by
      simp only [s1, SymState.toState_getReg, vtSymLeafZp.res, RegFile.get, E.eval, BinOp.eval,
        hx28, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (ADDR_HBUF + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_eq : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * curWord)) = 0#64 := by
      simp only [s1, SymState.toState_getMem, vtSymLeafZp.res, memEval, Addr.eval, E.eval, hx28,
        BitVec.add_zero, ↓reduceIte]
    have hs1_ne : ∀ a : Word, a ≠ ADDR_HBUF + BitVec.ofNat 64 (8 * curWord) → s1.getMem a = s.getMem a := by
      intro a hne
      simp only [s1, SymState.toState_getMem, vtSymLeafZp.res, memEval, Addr.eval, E.eval, hx28]
      simp [hne]
    have hult : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (8 * curWord) + 8#64)
        (ADDR_HBUF + BitVec.ofNat 64 384) = decide (curWord + 1 < 48) := by
      rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, BitVec.add_assoc,
          show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_ult_small (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    cases rem' with
    | zero =>
      have hnotlt : ¬ (curWord + 1 < 48) := by omega
      have hpc1 : s1.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 57) := by
        simp only [s1, SymState.toState_pc, vtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval,
          hx28, hx29, hult, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 54)) 0xc#64
      refine ⟨s1, hst1, hpc1, ?_, hregs1, ?_⟩
      · intro w hlo hhi
        have hweq : w = curWord := by omega
        subst hweq; exact hs1_eq
      · intro a ha
        have hout := ha (0x1000 + 8 * curWord, 0x1000 + 384) (by simp)
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega
    | succ rem'' =>
      have hlt : curWord + 1 < 48 := by omega
      have hpc1 : s1.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 54) := by
        simp only [s1, SymState.toState_pc, vtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval,
          hx28, hx29, hult, hlt, decide_true, ↓reduceIte]
        have h := bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 54)) 0#64
        simp only [BitVec.add_zero] at h; exact h
      obtain ⟨t, hst2, hpc2, htzero, hregs2, hmem2⟩ :=
        ih (curWord + 1) s1 (by omega) (by omega) hpc1 hs1_x28 (by rw [hregs1 .x29 (by decide), hx29])
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), hpc2, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), ?_⟩
      · intro w hlo hhi
        by_cases hweq : w = curWord
        · subst w
          have hkeep := hmem2 (ADDR_HBUF + BitVec.ofNat 64 (8 * curWord)) (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by omega)]
            omega)
          rw [hkeep, hs1_eq]
        · exact htzero w (by omega) hhi
      · intro a ha
        have hout := ha (0x1000 + 8 * curWord, 0x1000 + 384) (by simp)
        rw [hmem2 a (by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega)]
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega

private def vtLeafClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x22, .x23, .x28, .x29, .x30]

private theorem vtLeafHash_spec (layer tree leaf : Nat) (endpoints : List Node)
    (hl : layer < 16) (hlf : leaf < 4096)
    (hlen : endpoints.length = htL layer)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 31))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (hiMaskOf endpoints))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL layer))
    (hebuf : ∀ j (hj : j < endpoints.length),
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 endpoints[j] ∧
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 endpoints[j]) :
    WidthLift.Run (WidthLift.physical mirror) s (hQuery (wireWotsLeaf layer tree leaf endpoints))
      (169 + 6 * htL layer)
      (fun t ans cost =>
        t.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 71) ∧
        t.getReg .x14 = nodeLo0 (ansNode ans) ∧
        t.getReg .x15 = nodeLo1 (ansNode ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
        t.getReg .x22 = 0#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 leaf ∧
        RegsPreserved vtLeafClob s t ∧
        MemEqOutside htVerTreeScratchMem s t ∧
        cost = ⟨169 + 6 * htL layer, 948 + 6 * htL layer, 6, 1⟩) := by
  set L := htL layer
  have hL_ge : 1 ≤ L := (htL_bounds layer).1
  have hL_le : L ≤ 23 := (htL_bounds layer).2
  have hsubHdr : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 31)) vtBlkLeafHdr :=
    CodeAt.sub (vtAsm.tree) 31 14 (by rw [htVerTreeCode_len]; decide)
  have hsubZpTest : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 51)) vtBlkLeafZpTest :=
    CodeAt.sub (vtAsm.tree) 51 3 (by rw [htVerTreeCode_len]; decide)
  have hsubPre : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 57)) vtBlkLeafPre :=
    CodeAt.sub (vtAsm.tree) 57 5 (by rw [htVerTreeCode_len]; decide)
  have hsubPost : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 63)) vtBlkLeafPost :=
    CodeAt.sub (vtAsm.tree) 63 8 (by rw [htVerTreeCode_len]; decide)
  have hecall_code : htVerTreeCode[62]? = some 0x00000073#32 := rfl
  -- 1. [31..44] header + copy setup
  have hoblHdr : vtSymLeafHdr.res.obligs s := by
    simp only [Result.obligs, vtSymLeafHdr.res, Oblig.all]
    try decide
  have hstHdr : Steps mirror s 14 14 _ := symRun_reloc vtSymLeafHdr vtIndepLeafHdr hsubHdr s hpc hoblHdr
  set s1 := vtSymLeafHdr.res.st.toState s
    (vtSymLeafHdr.res.pc.eval s + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
  have hpc1 : s1.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 45) := by
    simp only [s1, SymState.toState_pc, vtSymLeafHdr.res, E.eval]
    exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 31)) 0x38#64
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved vtPresLeafHdr s _
  have hs1_x6 : s1.getReg .x6 = ADDR_HBUF := by simp [s1, vtSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_m0 : s1.getMem ADDR_HBUF =
      packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF layer leaf 0 0 (hiMaskOf endpoints) := by
    have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have h40 : (40#64 : Word).toNat % 64 = 40 := rfl
    simp only [s1, SymState.toState_getMem, vtSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs1, hs4, hs7, h12, h16, h40, ADDR_HBUF, ↓reduceIte]
    exact packHdr0_wotsLeaf layer leaf endpoints hl hlf (by omega)
  have hs1_m8 : s1.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
    simp only [s1, SymState.toState_getMem, vtSymLeafHdr.res, memEval, Addr.eval, E.eval,
      hs2, ADDR_HBUF]
    rfl
  have hs1_mne : ∀ a : Word, a ≠ ADDR_HBUF → a ≠ ADDR_HBUF + 8#64 → s1.getMem a = s.getMem a := by
    intro a h0 h8
    simp only [s1, SymState.toState_getMem, vtSymLeafHdr.res, memEval, Addr.eval, E.eval]
    simp [ADDR_HBUF] at h0 h8
    simp [h0, h8]
  have hs1_x7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * 0) := by
    simp [s1, vtSymLeafHdr.res, RegFile.get, E.eval, ADDR_EBUF]
  have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * 0) := by
    simp [s1, vtSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * (2 * L)) := by
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    simp only [s1, SymState.toState_getReg, vtSymLeafHdr.res, RegFile.get, E.eval, BinOp.eval,
      hs8, hsh4, bv_ofNat_shl]
    congr 1; omega
  -- 2. [45..50] copy 2*L doublewords from EBUF to HBUF+16
  obtain ⟨s2, hstCp, hpc2, hs2_x28, hs2_copy, hregs2, hmem2⟩ :=
    vtCp_loop (mirror:=mirror) L hL_le (2 * L) 0 s1 (by omega) (by omega) hpc1 hs1_x7 hs1_x28 hs1_x29
  -- 3. [51..53] zero-pad check + [54..56] zero-pad loop (0 if L = 23, else 46 - 2*L iters)
  have hstZpT : Steps mirror s2 3 3 _ := symRun_reloc vtSymLeafZpTest vtIndepLeafZpTest hsubZpTest s2 hpc2 trivial
  set s3 := vtSymLeafZpTest.res.st.toState s2
    (vtSymLeafZpTest.res.pc.eval s2 + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 51) - 0x1000#64))
  have hregs3 : RegsPreserved [.x11, .x29] s2 s3 := SymState.regsPreserved vtPresLeafZpTest s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil vtMemNilLeafZpTest s2 _
  have hs2_x6 : s2.getReg .x6 = ADDR_HBUF := by rw [hregs2 .x6 (by decide), hs1_x6]
  have hs3_x28 : s3.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * (2 + 2 * L)) := by
    rw [hregs3 .x28 (by decide), hs2_x28]; congr 2; omega
  have hs3_x29 : s3.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 384 := by
    simp [s3, vtSymLeafZpTest.res, RegFile.get, E.eval, BinOp.eval, hs2_x6, ADDR_HBUF]
  have hult_zpt : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 16 * L)) (ADDR_HBUF + 0x180#64) =
      decide (2 + 2 * L < 48) := by
    rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl,
        show (0x180#64 : Word) = BitVec.ofNat 64 384 by rfl,
        bv_ofNat_add, bv_ofNat_add, bv_ofNat_ult_small (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hzp_done : ∃ s4 : MachineState,
      Steps mirror s3 (3 * (46 - 2 * L)) (3 * (46 - 2 * L)) s4 ∧
      s4.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 57) ∧
      (∀ w, 2 + 2 * L ≤ w → w < 48 → s4.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) = 0#64) ∧
      RegsPreserved [.x28] s3 s4 ∧
      MemEqOutside [(0x1000 + 8 * (2 + 2 * L), 0x1000 + 384)] s3 s4 := by
    by_cases hlt : 2 + 2 * L < 48
    · have hpc3 : s3.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 54) := by
        simp only [s3, SymState.toState_pc, vtSymLeafZpTest.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_x28, hs2_x6, hult_zpt, hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 51)) 0xc#64
      exact vtZp_loop (mirror:=mirror) (46 - 2 * L) (2 + 2 * L) s3 (by omega) (by omega) hpc3 hs3_x28 hs3_x29
    · have h0 : 46 - 2 * L = 0 := by omega
      have hpc3 : s3.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 57) := by
        simp only [s3, SymState.toState_pc, vtSymLeafZpTest.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_x28, hs2_x6, hult_zpt, hlt, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 51)) 0x18#64
      rw [h0, Nat.mul_zero]
      exact ⟨s3, Steps.refl _, hpc3, fun w hlo hhi => by omega, RegsPreserved.refl _ _, MemEqOutside.refl _ _⟩
  obtain ⟨s4, hstZp, hpc4, hs4_zero, hregs4, hmem4⟩ := hzp_done
  -- 4. [57..61] pre-ecall setup
  have hstPre : Steps mirror s4 5 5 _ := symRun_reloc vtSymLeafPre vtIndepLeafPre hsubPre s4 hpc4 trivial
  set s5 := vtSymLeafPre.res.st.toState s4
    (vtSymLeafPre.res.pc.eval s4 + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have hpc5 : s5.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 62) := by
    simp only [s5, SymState.toState_pc, vtSymLeafPre.res, E.eval]
    exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 57)) 0x14#64
  have hregs5 : RegsPreserved [.x5, .x10, .x11, .x12] s4 s5 := SymState.regsPreserved vtPresLeafPre s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil vtMemNilLeafPre s4 _
  have hs5_x5 : s5.getReg .x5 = 0#64 := by simp [s5, vtSymLeafPre.res, RegFile.get, E.eval]
  have hs5_x10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, vtSymLeafPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs5_x11 : s5.getReg .x11 = BitVec.ofNat 64 (64 * 6) := by simp [s5, vtSymLeafPre.res, RegFile.get, E.eval]
  have hs5_x12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, vtSymLeafPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hregs_s5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s s5 := by
    refine RegsPreserved.trans_same ?_ (hregs5.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs4.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs2.mono (by decide))
    exact hregs1.mono (by decide)
  have hmem_s5_scratch : MemEqOutside htVerTreeScratchMem s s5 := by
    intro a ha
    have hout := ha (0x1000, 0x1180) (by simp [htVerTreeScratchMem])
    rw [hmem5 a, hmem4 a (by
      intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega),
      hmem3 a, hmem2 a (by
      intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega)]
    exact hs1_mne a
      (by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout)
      (by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout)
  -- 5. [62] ecall hash (6 blocks)
  have hfEcall : fetch mirror s5 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at (vtAsm.tree) 62 _ hecall_code s5 hpc5, decode_ecall]
  have hvalid : hashArgumentsValid s5 = true :=
    hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT 6 hs5_x10 hs5_x11 hs5_x12 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s5 = wireWotsLeaf layer tree leaf endpoints := by
    rw [hashInput_eq_mkQuery s5 ADDR_HBUF 6 (by decide) hs5_x10 hs5_x11 (by decide) (by decide)]
    unfold wireWotsLeaf wireCircuit
    apply mkQuery_congr; intro w hw
    rw [hmem5]
    by_cases hw0 : w = 0
    · subst hw0
      simp only [Nat.mul_zero, BitVec.add_zero, ↓reduceIte]
      rw [hmem4 ADDR_HBUF (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            simp [ADDR_HBUF]),
          hmem3 ADDR_HBUF, hmem2 ADDR_HBUF (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            simp [ADDR_HBUF]),
          hs1_m0]
    · by_cases hw1 : w = 1
      · subst hw1
        simp only [Nat.mul_one, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
        rw [hmem4 (ADDR_HBUF + 8#64) (by
              intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
              simp [ADDR_HBUF]; omega),
            hmem3 (ADDR_HBUF + 8#64), hmem2 (ADDR_HBUF + 8#64) (by
              intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
              simp [ADDR_HBUF]),
            hs1_m8]
      · simp only [hw0, hw1, ↓reduceIte]
        by_cases hwin : w < 2 + 2 * L
        · have hkeep4 := hmem4 (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by omega)]
            omega)
          rw [hkeep4, hmem3]
          have hcp := hs2_copy (w - 2) (by omega)
          simp only [Nat.zero_add, show 16 + 8 * (w - 2) = 8 * w by omega] at hcp
          rw [hcp, hs1_mne _
            (by intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega)] at this
                simp [ADDR_HBUF] at this; omega)
            (by intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega)] at this
                simp [ADDR_HBUF] at this; omega)]
          have hidx_lt : (w - 2) / 2 < endpoints.length := by rw [hlen]; omega
          obtain ⟨he0, he1⟩ := hebuf ((w - 2) / 2) hidx_lt
          unfold nodesPayloadWord
          rw [List.getElem?_eq_getElem hidx_lt]
          by_cases heven : (w - 2) % 2 = 0
          · simp only [heven, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) by omega]; exact he0
          · simp only [heven, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) + 8 by omega]; exact he1
        · rw [hs4_zero w (by omega) hw]
          unfold nodesPayloadWord
          rw [List.getElem?_eq_none (by rw [hlen]; omega)]
          rfl
  have hpre_eq : 14 + 6 * (2 * L) + 3 + 3 * (46 - 2 * L) + 5 = 160 + 6 * L := by omega
  have hstAllPre : Steps mirror s (160 + 6 * L) (160 + 6 * L) s5 :=
    Steps.of_eq ((((hstHdr.trans hstCp).trans hstZpT).trans hstZp).trans hstPre) hpre_eq hpre_eq
  have hPreHash := WidthLift.Mirror.steps_then hstAllPre (WidthLift.Gate.exec (old:=mirror) (pc:=VR_PC_ht_ver_tree+248#64) s5 _ hpc5 hs5_x5 hvalid hquery)
  -- 6. [63..70] load (a4, a5, a6) from HOUT, set s6 = 0, s7 = leaf
  have hPost : ∀ (u : MachineState) (ans : BitVec 256) (c₁ : ExecCost),
      (∃ c', (u = writeHash s5 ans ∧
              c' = ⟨1, ORACLE_QUERY_RISCV_CYCLES * (wireWotsLeaf layer tree leaf endpoints).blocks,
                     (wireWotsLeaf layer tree leaf endpoints).blocks, 1⟩) ∧
            c'.steps ≤ 1 ∧
            c₁ = (ExecCost.mk (160 + 6 * L) (160 + 6 * L) 0 0).add c') →
      c₁.steps ≤ (160 + 6 * L) + 1 →
      Steps mirror u 8 8
        (vtSymLeafPost.res.st.toState u (vtSymLeafPost.res.pc.eval u + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 63) - 0x1000#64))) := by
    intro u ans c₁ ⟨c', ⟨hu, _⟩, _, _⟩ _
    have hupc : u.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 63) := by
      rw [hu, writeHash_pc, hpc5, BitVec.add_assoc]; rfl
    have hoblP : vtSymLeafPost.res.obligs u := by
      simp only [Result.obligs, vtSymLeafPost.res, Oblig.all]
      try decide
    exact symRun_reloc vtSymLeafPost vtIndepLeafPost hsubPost u hupc hoblP
  have hAll := WidthLift.Mirror.then_steps hPreHash hPost
  refine hAll.conseq (m₂ := 169 + 6 * L) (by omega) ?_
  rintro t ans cost ⟨u, c₁, ⟨c', ⟨hu, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words s5 ans
  rw [hs5_x12] at hw
  let pcT := vtSymLeafPost.res.pc.eval u + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 63) - 0x1000#64)
  have hregsP : RegsPreserved [.x6, .x14, .x15, .x16, .x22, .x23] u (vtSymLeafPost.res.st.toState u pcT) :=
    SymState.regsPreserved vtPresLeafPost u pcT
  have hmemP : ∀ a, (vtSymLeafPost.res.st.toState u pcT).getMem a = u.getMem a :=
    SymState.memEq_of_nil vtMemNilLeafPost u pcT
  have hmem_wh : MemEqOutside htVerTreeScratchMem s5 u := by
    rw [hu]
    apply writeHash_memEqOutside
    intro k hk addr haddr heq
    have hout := haddr (0x1200, 0x1220) (by simp [htVerTreeScratchMem])
    rw [heq, hs5_x12] at hout
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [ADDR_HOUT] at hout
  have hu20 : u.getReg .x20 = BitVec.ofNat 64 leaf := by
    rw [hu, writeHash_getReg, hregs_s5 .x20 (by decide), hs4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, vtSymLeafPost.res, E.eval]
    exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 63)) 0x20#64
  · simp only [SymState.toState_getReg, vtSymLeafPost.res, RegFile.get, E.eval, hu]
    rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hw.1, nodeLo0_ansNode]
  · simp only [SymState.toState_getReg, vtSymLeafPost.res, RegFile.get, E.eval, hu]
    rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hw.2.1, nodeLo1_ansNode]
  · simp only [SymState.toState_getReg, vtSymLeafPost.res, RegFile.get, E.eval, BinOp.eval, hu]
    rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by rfl, hw.2.2.1, nodeHiBit_eq_and1]
  · simp [vtSymLeafPost.res, RegFile.get, E.eval]
  · simp [vtSymLeafPost.res, RegFile.get, E.eval, hu20]
  · refine RegsPreserved.trans_same ?_ (hregsP.mono (by decide))
    refine RegsPreserved.trans_same ?_ (by rw [hu]; exact writeHash_regsPreserved _ _ _)
    exact hregs_s5.mono (by decide)
  · intro a ha; rw [hmemP a, hmem_wh a ha, hmem_s5_scratch a ha]
  · simp only [ExecCost.add, blocks_wireWotsLeaf, ORACLE_QUERY_RISCV_CYCLES]
    congr 1 <;> omega

/-! ============================================================================
    SECTION 6: Phase D — HT Auth Path Climb (`Scheme.authClimbM`, 0-Indexed `h`)
    ============================================================================ -/

private def vtAuthClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x21, .x22, .x23, .x28, .x29, .x30]

private theorem vtAuth_iter (layer tree height sigNodeIdx h idx : Nat) (sib cur : Node)
    (hl : layer < 16) (hh : h < height) (hht : height < 32) (hidx_lt : idx < 4096)
    (hsig : sigNodeIdx < TOTAL_NODES)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 71))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigNodeIdx)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 h)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (ha4 : s.getReg .x14 = nodeLo0 cur)
    (ha5 : s.getReg .x15 = nodeLo1 cur)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (hsib : SigNodeAt s sigNodeIdx sib) :
    let left := if idx % 2 = 0 then cur else sib
    let right := if idx % 2 = 0 then sib else cur
    WidthLift.Run (WidthLift.physical mirror) s (hQuery (wireH layer tree (idx / 2) h left right)) 57
      (fun t ans cost =>
        t.pc = (if h + 1 < height then VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 71)
                else VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 121)) ∧
        t.getReg .x14 = nodeLo0 (ansNode ans) ∧
        t.getReg .x15 = nodeLo1 (ansNode ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + 1) ∧
        t.getReg .x22 = BitVec.ofNat 64 (h + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (idx / 2) ∧
        RegsPreserved vtAuthClob s t ∧
        MemEqOutside htVerTreeScratchMem s t ∧
        cost.steps ≤ 57 ∧
        cost.cycles ≤ 186 ∧
        cost.blocks = 1 ∧
        cost.calls = 1) := by
  intro left right
  have hsubA0 : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 71)) vtBlkAuth0 :=
    CodeAt.sub (vtAsm.tree) 71 4 (by rw [htVerTreeCode_len]; decide)
  have hsubA1 : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 76)) vtBlkAuth1 :=
    CodeAt.sub (vtAsm.tree) 76 4 (by rw [htVerTreeCode_len]; decide)
  have hsubAL : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 80)) vtBlkAuthLeft :=
    CodeAt.sub (vtAsm.tree) 80 7 (by rw [htVerTreeCode_len]; decide)
  have hsubAR : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 87)) vtBlkAuthRight :=
    CodeAt.sub (vtAsm.tree) 87 6 (by rw [htVerTreeCode_len]; decide)
  have hsubPre : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 93)) vtBlkAuthPre :=
    CodeAt.sub (vtAsm.tree) 93 19 (by rw [htVerTreeCode_len]; decide)
  have hsubPost : CodeAt mirror (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 113)) vtBlkAuthPost :=
    CodeAt.sub (vtAsm.tree) 113 8 (by rw [htVerTreeCode_len]; decide)
  have hjal_rsn : htVerTreeCode[75]? = some 0xea1ff0ef#32 := rfl
  have hecall_code : htVerTreeCode[112]? = some 0x00000073#32 := rfl
  -- 1. [71..74] save cur to (t3,t4,t5), a0 = s5; [75] call read_sig_node
  have hst0 : Steps mirror s 4 4 _ := symRun_reloc vtSymAuth0 vtIndepAuth0 hsubA0 s hpc trivial
  set s1 := vtSymAuth0.res.st.toState s
    (vtSymAuth0.res.pc.eval s + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 71) - 0x1000#64))
  have hpc1 : s1.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 75) := by
    simp only [s1, SymState.toState_pc, vtSymAuth0.res, E.eval]
    exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 71)) 0x10#64
  have hregs1 : RegsPreserved [.x10, .x28, .x29, .x30] s s1 := SymState.regsPreserved vtPresAuth0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilAuth0 s _
  have hs1_28 : s1.getReg .x28 = nodeLo0 cur := by simp [s1, vtSymAuth0.res, RegFile.get, E.eval, ha4]
  have hs1_29 : s1.getReg .x29 = nodeLo1 cur := by simp [s1, vtSymAuth0.res, RegFile.get, E.eval, ha5]
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 (nodeHiBit cur) := by simp [s1, vtSymAuth0.res, RegFile.get, E.eval, ha6]
  have hfJal : fetch mirror s1 = some (.base (.JAL .x1 0x1ffea0#21)) := by
    rw [CodeAt.fetch_at (vtAsm.tree) 75 _ hjal_rsn s1 hpc1, decode_jal_auth_rsn]
  have hstJal := Steps.of_jal_ra hfJal
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1ffea0#21)
  have hpc2 : s2.pc = VR_PC_read_sig_node := by
    change s1.pc + signExtend21 0x1ffea0#21 = _; rw [hpc1]; decide
  have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 sigNodeIdx := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide)]
    simp [s1, vtSymAuth0.res, RegFile.get, E.eval, hs5]
  have hsib2 : SigNodeAt s2 sigNodeIdx sib := by
    have hm : ∀ a, s2.getMem a = s.getMem a := fun a => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    exact ⟨by rw [hm]; exact hsib.1, by rw [hm]; exact hsib.2.1,
      by unfold MachineState.getByte; rw [hm]; exact hsib.2.2⟩
  obtain ⟨s3, hstRsn, hpc3', hs3_14, hs3_15, hs3_16, hregs3, hmem3⟩ :=
    readSigNode_spec_at (vtAsm.read) sigNodeIdx hsig sib s2 hpc2 hs2_a0 hsib2
  have hpc3 : s3.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 76) := by
    rw [hpc3']; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
  have hregs_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x28, .x29, .x30] s s3 := by
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s1 _)
    exact hregs1.mono (by decide)
  have hmem_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
    rw [hmem3 a]; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hs3_28 : s3.getReg .x28 = nodeLo0 cur := by
    rw [hregs3 .x28 (by decide)]; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x28 _ (by decide), hs1_28]
  have hs3_29 : s3.getReg .x29 = nodeLo1 cur := by
    rw [hregs3 .x29 (by decide)]; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x29 _ (by decide), hs1_29]
  have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 (nodeHiBit cur) := by
    rw [hregs3 .x30 (by decide)]; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x30 _ (by decide), hs1_30]
  -- 2. [76..79] s5++, t1 = HBUF, branch on s7 & 1
  have hstA1 : Steps mirror s3 4 4 _ := symRun_reloc vtSymAuth1 vtIndepAuth1 hsubA1 s3 hpc3 trivial
  set s4 := vtSymAuth1.res.st.toState s3
    (vtSymAuth1.res.pc.eval s3 + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 76) - 0x1000#64))
  have hregs4 : RegsPreserved [.x5, .x6, .x21] s3 s4 := SymState.regsPreserved vtPresAuth1 s3 _
  have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilAuth1 s3 _ a).trans (hmem_s3 a)
  have hs4_x6 : s4.getReg .x6 = ADDR_HBUF := by simp [s4, vtSymAuth1.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + 1) := by
    simp only [s4, SymState.toState_getReg, vtSymAuth1.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s3 .x21 (by decide), hs5, bv_ofNat_add]
  have hbit_eq : (BitVec.ofNat 64 idx &&& 1#64) = BitVec.ofNat 64 (idx % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega), show (1#64 : Word).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_small (by omega)]
  -- 3. [80..92] place (left, right) in HBUF[16..40] and hiMaskOf [left, right] in t5
  have hlr_step : ∃ (kLR : Nat) (s5 : MachineState),
      kLR ≤ 7 ∧ Steps mirror s4 kLR kLR s5 ∧
      s5.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 93) ∧
      s5.getReg .x30 = BitVec.ofNat 64 (hiMaskOf [left, right]) ∧
      s5.getMem (ADDR_HBUF + 16#64) = nodeLo0 left ∧
      s5.getMem (ADDR_HBUF + 24#64) = nodeLo1 left ∧
      s5.getMem (ADDR_HBUF + 32#64) = nodeLo0 right ∧
      s5.getMem (ADDR_HBUF + 40#64) = nodeLo1 right ∧
      RegsPreserved [.x7, .x30] s4 s5 ∧
      MemEqOutside [(0x1010, 0x1030)] s4 s5 := by
    have hs4_14 : s4.getReg .x14 = nodeLo0 sib := by rw [hregs4 .x14 (by decide), hs3_14]
    have hs4_15 : s4.getReg .x15 = nodeLo1 sib := by rw [hregs4 .x15 (by decide), hs3_15]
    have hs4_16 : s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by rw [hregs4 .x16 (by decide), hs3_16]
    have hs4_28 : s4.getReg .x28 = nodeLo0 cur := by rw [hregs4 .x28 (by decide), hs3_28]
    have hs4_29 : s4.getReg .x29 = nodeLo1 cur := by rw [hregs4 .x29 (by decide), hs3_29]
    have hs4_30 : s4.getReg .x30 = BitVec.ofNat 64 (nodeHiBit cur) := by rw [hregs4 .x30 (by decide), hs3_30]
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    by_cases heven : idx % 2 = 0
    · have hleft : left = cur := by simp [left, heven]
      have hright : right = sib := by simp [right, heven]
      have hpc4 : s4.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 80) := by
        simp only [s4, SymState.toState_pc, vtSymAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
          hregs_s3 .x23 (by decide), hs7, hbit_eq, heven]
        exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 76)) 0x10#64
      have hoblL : vtSymAuthLeft.res.obligs s4 := by
        simp only [Result.obligs, vtSymAuthLeft.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_x6, ADDR_HBUF]
        decide
      have hstL : Steps mirror s4 7 7 _ := symRun_reloc vtSymAuthLeft vtIndepAuthLeft hsubAL s4 hpc4 hoblL
      set s5 := vtSymAuthLeft.res.st.toState s4
        (vtSymAuthLeft.res.pc.eval s4 + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 80) - 0x1000#64))
      refine ⟨7, s5, le_rfl, hstL, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved vtPresAuthLeft s4 _, ?_⟩
      · simp only [s5, SymState.toState_pc, vtSymAuthLeft.res, E.eval]
        exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 80)) 0x34#64
      · simp only [s5, SymState.toState_getReg, vtSymAuthLeft.res, RegFile.get, E.eval, BinOp.eval,
          hs4_30, hs4_16, hsh1, hleft, hright]
        exact hiMask_or_shl1 cur sib
      · simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_28, ADDR_HBUF, hleft]
      · simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_29, ADDR_HBUF, hleft]
      · simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_14, ADDR_HBUF, hright]
      · simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_15, ADDR_HBUF, hright]
      · intro a ha
        have hout := ha (0x1010, 0x1030) (by simp)
        simp only [s5, SymState.toState_getMem, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, ADDR_HBUF]
        have h16 : a ≠ 0x1010#64 := by intro h; rw [h] at hout; simp at hout
        have h24 : a ≠ 0x1018#64 := by intro h; rw [h] at hout; simp at hout
        have h32 : a ≠ 0x1020#64 := by intro h; rw [h] at hout; simp at hout
        have h40 : a ≠ 0x1028#64 := by intro h; rw [h] at hout; simp at hout
        simp [h16, h24, h32, h40]
    · have hmod1 : idx % 2 = 1 := by omega
      have hleft : left = sib := by simp [left, heven]
      have hright : right = cur := by simp [right, heven]
      have hpc4 : s4.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 87) := by
        simp only [s4, SymState.toState_pc, vtSymAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
          hregs_s3 .x23 (by decide), hs7, hbit_eq, hmod1]
        exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 76)) 0x2c#64
      have hoblR : vtSymAuthRight.res.obligs s4 := by
        simp only [Result.obligs, vtSymAuthRight.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_x6, ADDR_HBUF]
        decide
      have hstR : Steps mirror s4 6 6 _ := symRun_reloc vtSymAuthRight vtIndepAuthRight hsubAR s4 hpc4 hoblR
      set s5 := vtSymAuthRight.res.st.toState s4
        (vtSymAuthRight.res.pc.eval s4 + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 87) - 0x1000#64))
      refine ⟨6, s5, by omega, hstR, ?_, ?_, ?_, ?_, ?_, ?_,
        (SymState.regsPreserved vtPresAuthRight s4 _).mono (by decide), ?_⟩
      · simp only [s5, SymState.toState_pc, vtSymAuthRight.res, E.eval]
        exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 87)) 0x18#64
      · simp only [s5, SymState.toState_getReg, vtSymAuthRight.res, RegFile.get, E.eval, BinOp.eval,
          hs4_30, hs4_16, hsh1, hleft, hright]
        exact hiMask_or_shl1 sib cur
      · simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_14, ADDR_HBUF, hleft]
      · simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_15, ADDR_HBUF, hleft]
      · simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_28, ADDR_HBUF, hright]
      · simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_29, ADDR_HBUF, hright]
      · intro a ha
        have hout := ha (0x1010, 0x1030) (by simp)
        simp only [s5, SymState.toState_getMem, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, ADDR_HBUF]
        have h16 : a ≠ 0x1010#64 := by intro h; rw [h] at hout; simp at hout
        have h24 : a ≠ 0x1018#64 := by intro h; rw [h] at hout; simp at hout
        have h32 : a ≠ 0x1020#64 := by intro h; rw [h] at hout; simp at hout
        have h40 : a ≠ 0x1028#64 := by intro h; rw [h] at hout; simp at hout
        simp [h16, h24, h32, h40]
  obtain ⟨kLR, s5, hkLR, hstLR, hpc5, hs5_30, hm16, hm24, hm32, hm40, hregs5, hmem5⟩ := hlr_step
  have hs5_x6 : s5.getReg .x6 = ADDR_HBUF := by rw [hregs5 .x6 (by decide), hs4_x6]
  have hs5_s1 : s5.getReg .x9 = BitVec.ofNat 64 layer := by
    rw [hregs5 .x9 (by decide), hregs4 .x9 (by decide), hregs_s3 .x9 (by decide), hs1]
  have hs5_s2 : s5.getReg .x18 = BitVec.ofNat 64 tree := by
    rw [hregs5 .x18 (by decide), hregs4 .x18 (by decide), hregs_s3 .x18 (by decide), hs2]
  have hs5_s6 : s5.getReg .x22 = BitVec.ofNat 64 h := by
    rw [hregs5 .x22 (by decide), hregs4 .x22 (by decide), hregs_s3 .x22 (by decide), hs6]
  have hs5_s7 : s5.getReg .x23 = BitVec.ofNat 64 idx := by
    rw [hregs5 .x23 (by decide), hregs4 .x23 (by decide), hregs_s3 .x23 (by decide), hs7]
  -- 4. [93..111] header + pre-ecall setup
  have hoblPre : vtSymAuthPre.res.obligs s5 := by
    simp only [Result.obligs, vtSymAuthPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
    decide
  have hstPre : Steps mirror s5 19 19 _ := symRun_reloc vtSymAuthPre vtIndepAuthPre hsubPre s5 hpc5 hoblPre
  set s6 := vtSymAuthPre.res.st.toState s5
    (vtSymAuthPre.res.pc.eval s5 + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 93) - 0x1000#64))
  have hpc6 : s6.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 112) := by
    simp only [s6, SymState.toState_pc, vtSymAuthPre.res, E.eval]
    exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 93)) 0x4c#64
  have hregs6 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x23, .x30] s5 s6 := SymState.regsPreserved vtPresAuthPre s5 _
  have hs6_x5 : s6.getReg .x5 = 0#64 := by simp [s6, vtSymAuthPre.res, RegFile.get, E.eval]
  have hs6_x10 : s6.getReg .x10 = ADDR_HBUF := by simp [s6, vtSymAuthPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs6_x11 : s6.getReg .x11 = BitVec.ofNat 64 64 := by simp [s6, vtSymAuthPre.res, RegFile.get, E.eval]
  have hs6_x12 : s6.getReg .x12 = ADDR_HOUT := by simp [s6, vtSymAuthPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hs6_23 : s6.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    simp only [s6, SymState.toState_getReg, vtSymAuthPre.res, RegFile.get, E.eval, BinOp.eval,
      hs5_s7, hsh1]
    exact bv_ofNat_shr_small (by omega)
  have hregs_s6 : RegsPreserved vtAuthClob s s6 := by
    refine RegsPreserved.trans_same ?_ (hregs6.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs5.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs4.mono (by decide))
    exact hregs_s3.mono (by decide)
  have hmem_s6_scratch : MemEqOutside htVerTreeScratchMem s s6 := by
    intro a ha
    have hout := ha (0x1000, 0x1180) (by simp [htVerTreeScratchMem])
    have h0  : a ≠ 0x1000#64 := by intro h'; rw [h'] at hout; simp at hout
    have h8  : a ≠ 0x1008#64 := by intro h'; rw [h'] at hout; simp at hout
    have h48 : a ≠ 0x1030#64 := by intro h'; rw [h'] at hout; simp at hout
    have h56 : a ≠ 0x1038#64 := by intro h'; rw [h'] at hout; simp at hout
    have hm6 : s6.getMem a = s5.getMem a := by
      simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
      simp [h0, h8, h48, h56]
    rw [hm6, hmem5 a (by intro rng hrng; simp at hrng; subst hrng; omega), hmem4 a]
  -- 5. [112] ecall hash (1 block wireH)
  have hfEcall : fetch mirror s6 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at (vtAsm.tree) 112 _ hecall_code s6 hpc6, decode_ecall]
  have hvalid : hashArgumentsValid s6 = true :=
    hashArgumentsValid_of s6 ADDR_HBUF ADDR_HOUT 1 hs6_x10 hs6_x11 hs6_x12 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s6 = wireH layer tree (idx / 2) h left right := by
    rw [hashInput_eq_mkQuery s6 ADDR_HBUF 1 (by decide) hs6_x10 hs6_x11 (by decide) (by decide)]
    unfold wireH wireCircuit
    apply mkQuery_congr; intro w hw
    have h1 : (1#64 : Word).toNat % 64 = 1 := rfl
    have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have h28 : (28#64 : Word).toNat % 64 = 28 := rfl
    have h40 : (40#64 : Word).toNat % 64 = 40 := rfl
    have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.add_zero, ↓reduceIte]
      simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs5_x6, hs5_s1, hs5_s7, hs5_s6, hs5_30, h1, h12, h16, h28, h40, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      rw [bv_ofNat_shr_small (by omega)]
      exact packHdr0_H_ht layer (idx / 2) h left right hl (by omega) (by omega)
    · simp only [Nat.mul_one, ↓reduceIte]
      simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, hs5_s2, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
    · have hm6 : s6.getMem (ADDR_HBUF + 16#64) = s5.getMem (ADDR_HBUF + 16#64) := by
        simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm16] using hm6
    · have hm6 : s6.getMem (ADDR_HBUF + 24#64) = s5.getMem (ADDR_HBUF + 24#64) := by
        simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm24] using hm6
    · have hm6 : s6.getMem (ADDR_HBUF + 32#64) = s5.getMem (ADDR_HBUF + 32#64) := by
        simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm32] using hm6
    · have hm6 : s6.getMem (ADDR_HBUF + 40#64) = s5.getMem (ADDR_HBUF + 40#64) := by
        simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm40] using hm6
    · simp only [nodesPayloadWord]
      simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
      rw [if_neg (by decide), if_pos (by decide)]; rfl
    · simp only [nodesPayloadWord]
      simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
      rw [if_pos (by decide)]; rfl
  have hstAllPre : Steps mirror s (41 + kLR) (41 + kLR) s6 :=
    Steps.of_eq (((((hst0.trans hstJal).trans hstRsn).trans hstA1).trans hstLR).trans hstPre)
      (by omega) (by omega)
  have hPreHash := WidthLift.Mirror.steps_then hstAllPre (WidthLift.Gate.exec (old:=mirror) (pc:=VR_PC_ht_ver_tree+448#64) s6 _ hpc6 hs6_x5 hvalid hquery)
  -- 6. [113..120] load (a4,a5,a6) from HOUT, s6++, blt s6, s3
  have hPost : ∀ (u : MachineState) (ans : BitVec 256) (c₁ : ExecCost),
      (∃ c', (u = writeHash s6 ans ∧
              c' = ⟨1, ORACLE_QUERY_RISCV_CYCLES * (wireH layer tree (idx / 2) h left right).blocks,
                     (wireH layer tree (idx / 2) h left right).blocks, 1⟩) ∧
            c'.steps ≤ 1 ∧
            c₁ = (ExecCost.mk (41 + kLR) (41 + kLR) 0 0).add c') →
      c₁.steps ≤ (41 + kLR) + 1 →
      Steps mirror u 8 8
        (vtSymAuthPost.res.st.toState u (vtSymAuthPost.res.pc.eval u + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 113) - 0x1000#64))) := by
    intro u ans c₁ ⟨c', ⟨hu, _⟩, _, _⟩ _
    have hupc : u.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 113) := by
      rw [hu, writeHash_pc, hpc6, BitVec.add_assoc]; rfl
    have hoblP : vtSymAuthPost.res.obligs u := by
      simp only [Result.obligs, vtSymAuthPost.res, Oblig.all]
      try decide
    exact symRun_reloc vtSymAuthPost vtIndepAuthPost hsubPost u hupc hoblP
  have hAll := WidthLift.Mirror.then_steps hPreHash hPost
  refine hAll.conseq (m₂ := 57) (by omega) ?_
  rintro t ans cost ⟨u, c₁, ⟨c', ⟨hu, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words s6 ans
  rw [hs6_x12] at hw
  let pcT := vtSymAuthPost.res.pc.eval u + (VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 113) - 0x1000#64)
  have hregsP : RegsPreserved [.x6, .x14, .x15, .x16, .x22] u (vtSymAuthPost.res.st.toState u pcT) :=
    SymState.regsPreserved vtPresAuthPost u pcT
  have hmemP : ∀ a, (vtSymAuthPost.res.st.toState u pcT).getMem a = u.getMem a :=
    SymState.memEq_of_nil vtMemNilAuthPost u pcT
  have hmem_wh : MemEqOutside htVerTreeScratchMem s6 u := by
    rw [hu]
    apply writeHash_memEqOutside
    intro k hk addr haddr heq
    have hout := haddr (0x1200, 0x1220) (by simp [htVerTreeScratchMem])
    rw [heq, hs6_x12] at hout
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [ADDR_HOUT] at hout
  have hu22 : u.getReg .x22 = BitVec.ofNat 64 h := by
    rw [hu, writeHash_getReg, hregs6 .x22 (by decide), hs5_s6]
  have hu19 : u.getReg .x19 = BitVec.ofNat 64 height := by
    rw [hu, writeHash_getReg, hregs_s6 .x19 (by decide), hs3]
  have hlt_slt : BitVec.slt (BitVec.ofNat 64 h + 1#64) (BitVec.ofNat 64 height) = decide (h + 1 < height) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
        bv_ofNat_slt_small (by omega) (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, vtSymAuthPost.res, E.eval, CmpOp.eval, BinOp.eval, hu22, hu19, hlt_slt]
    by_cases hlt : h + 1 < height
    · simp only [hlt, decide_true, ↓reduceIte]
      simpa using bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 113)) 0xffffffffffffff58#64
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc VR_PC_ht_ver_tree (BitVec.ofNat 64 (4 * 113)) 0x20#64
  · simp only [SymState.toState_getReg, vtSymAuthPost.res, RegFile.get, E.eval, hu]
    rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hw.1, nodeLo0_ansNode]
  · simp only [SymState.toState_getReg, vtSymAuthPost.res, RegFile.get, E.eval, hu]
    rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hw.2.1, nodeLo1_ansNode]
  · simp only [SymState.toState_getReg, vtSymAuthPost.res, RegFile.get, E.eval, BinOp.eval, hu]
    rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by rfl, hw.2.2.1, nodeHiBit_eq_and1]
  · rw [hregsP .x21 (by decide), hu, writeHash_getReg, hregs6 .x21 (by decide), hregs5 .x21 (by decide), hs4_21]
  · simp only [SymState.toState_getReg, vtSymAuthPost.res, RegFile.get, E.eval, BinOp.eval, hu22, bv_ofNat_add]
  · rw [hregsP .x23 (by decide), hu, writeHash_getReg, hs6_23]
  · refine RegsPreserved.trans_same ?_ (hregsP.mono (by decide))
    refine RegsPreserved.trans_same ?_ (by rw [hu]; exact writeHash_regsPreserved _ _ _)
    exact hregs_s6
  · intro a ha; rw [hmemP a, hmem_wh a ha, hmem_s6_scratch a ha]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, blocks_wireH, ORACLE_QUERY_RISCV_CYCLES]; omega
  · simp only [ExecCost.add, blocks_wireH]
  · simp only [ExecCost.add]

private theorem vtAuth_loop (layer tree height : Nat) (hl : layer < 16) (hht : height < 32) :
    ∀ (auth : List Node) (h idx sigNodeIdx : Nat) (cur : Node) (s : MachineState),
      1 ≤ auth.length → h + auth.length = height → idx < 4096 →
      sigNodeIdx + auth.length ≤ TOTAL_NODES →
      s.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 71) →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x19 = BitVec.ofNat 64 height →
      s.getReg .x21 = BitVec.ofNat 64 sigNodeIdx →
      s.getReg .x22 = BitVec.ofNat 64 h →
      s.getReg .x23 = BitVec.ofNat 64 idx →
      s.getReg .x14 = nodeLo0 cur →
      s.getReg .x15 = nodeLo1 cur →
      s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) →
      (∀ i (hi : i < auth.length), SigNodeAt s (sigNodeIdx + i) auth[i]) →
      WidthLift.Run (WidthLift.physical mirror) s (authClimbM layer tree h idx auth cur) (57 * auth.length)
        (fun t root cost =>
          t.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 121) ∧
          t.getReg .x14 = nodeLo0 root ∧
          t.getReg .x15 = nodeLo1 root ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit root) ∧
          t.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + auth.length) ∧
          RegsPreserved vtAuthClob s t ∧
          MemEqOutside htVerTreeScratchMem s t ∧
          cost.steps ≤ 57 * auth.length ∧
          cost.cycles ≤ 186 * auth.length ∧
          cost.blocks = auth.length ∧
          cost.calls = auth.length) := by
  intro auth
  induction auth with
  | nil => intro _ _ _ _ _ h1; simp at h1
  | cons sib rest ih =>
    intro h idx sigNodeIdx cur s _ hlen hidx htot hpc hs1 hs2 hs3 hs5 hs6 hs7 ha4 ha5 ha6 hauth
    have hh : h < height := by simp at hlen; omega
    have hsib : SigNodeAt s sigNodeIdx sib := by
      have h0 := hauth 0 (by simp)
      rwa [Nat.add_zero] at h0
    have hiter := vtAuth_iter (mirror:=mirror) layer tree height sigNodeIdx h idx sib cur
      hl hh hht hidx (by simp at htot; omega) s hpc hs1 hs2 hs3 hs5 hs6 hs7 ha4 ha5 ha6 hsib
    cases rest with
    | nil =>
      have hnotlt : ¬ (h + 1 < height) := by simp at hlen; omega
      simp only [authClimbM]
      have hmap_eq :
          (hQuery (wireH layer tree (idx / 2) h (if idx % 2 = 0 then cur else sib) (if idx % 2 = 0 then sib else cur)) >>=
            fun ans => pure (ansNode ans)) =
          ansNode <$> hQuery (wireH layer tree (idx / 2) h (if idx % 2 = 0 then cur else sib) (if idx % 2 = 0 then sib else cur)) := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [hmap_eq]
      refine (WidthLift.Run.map ansNode hiter).conseq (m₂ := 57 * [sib].length) (by simp) ?_
      rintro t root cost ⟨ans, ⟨htpc, ht14, ht15, ht16, ht21, _, _, hregs, hmem, hst, hcy, hbl, hca⟩, rfl⟩ _
      refine ⟨by simpa [hnotlt] using htpc, ht14, ht15, ht16, ht21, hregs, hmem,
        by simpa using hst, by simpa using hcy, by simpa using hbl, by simpa using hca⟩
    | cons sib' rest' =>
      have hlt : h + 1 < height := by simp at hlen; omega
      simp only [authClimbM]
      refine (WidthLift.Run.bind hiter (fun s1 ans c₁ ⟨hs1_pc, hs1_14, hs1_15, hs1_16, hs1_21, hs1_22, hs1_23,
          hregs1, hmem1, _, _, _, _⟩ _ => by
        exact ih (h + 1) (idx / 2) (sigNodeIdx + 1) (ansNode ans) s1
          (by simp) (by simp at hlen ⊢; omega) (by omega) (by simp at htot ⊢; omega)
          (by simpa [hlt] using hs1_pc)
          (by rw [hregs1 .x9 (by decide), hs1])
          (by rw [hregs1 .x18 (by decide), hs2])
          (by rw [hregs1 .x19 (by decide), hs3])
          hs1_21 hs1_22 hs1_23 hs1_14 hs1_15 hs1_16
          (fun i hi => by
            have hprev : SigNodeAt s (sigNodeIdx + 1 + i) (sib' :: rest')[i] := by
              rw [show sigNodeIdx + 1 + i = sigNodeIdx + (i + 1) by omega]
              exact hauth (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
            exact sigNodeAt_of_scratch hmem1 (by simp only [List.length_cons] at htot hi; omega) hprev)
      )).conseq (m₂ := 57 * (sib :: sib' :: rest').length) (by simp only [List.length_cons]; omega) ?_
      rintro t root cost ⟨s1, ans, c₁, c₂,
        ⟨_, _, _, _, _, _, _, hregs1, hmem1, hst1, hcy1, hbl1, hca1⟩, _,
        ⟨htpc, ht14, ht15, ht16, ht21, hregs2, hmem2, hst2, hcy2, hbl2, hca2⟩, _, rfl⟩ _
      refine ⟨htpc, ht14, ht15, ht16, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using ht21,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2,
        by simp only [ExecCost.add, List.length_cons] at hst2 ⊢; omega,
        by simp only [ExecCost.add, List.length_cons] at hcy2 ⊢; omega,
        by simp only [ExecCost.add, List.length_cons, hbl1, hbl2]; omega,
        by simp only [ExecCost.add, List.length_cons, hca1, hca2]; omega⟩

/-! ============================================================================
    SECTION 7: Top-Level `htVerTree_spec (mirror:=mirror)`
    ============================================================================ -/

/-- Exact RV64IM lockstep simulation specification for `ht_ver_tree` in `mirror`. -/
theorem htVerTree_spec
    (layer tree height leaf sigNodeIdx : Nat)
    (vf : Nat → Nat) (chains auth : List Node)
    (hl : layer < 16) (hh1 : 1 ≤ height) (hh2 : height < 32) (hlf : leaf < 4096)
    (hchainsLen : chains.length = htL layer)
    (hauthLen : auth.length = height)
    (hsigBound : sigNodeIdx + htL layer + height ≤ TOTAL_NODES)
    (hvf : ∀ ci < htL layer, vf ci ≤ htW layer - 1)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ht_ver_tree)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigNodeIdx)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL layer))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW layer - 1))
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hdigits : ∀ ci < htL layer, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hchainsMem : ∀ i (hi : i < chains.length), SigNodeAt s (sigNodeIdx + i) chains[i])
    (hauthMem : ∀ i (hi : i < auth.length), SigNodeAt s (sigNodeIdx + chains.length + i) auth[i]) :
    let L := htL layer
    let sumV := ∑ i ∈ Finset.range L, vf i
    WidthLift.Run (WidthLift.physical mirror) s (verifyTreeM layer tree leaf height vf chains auth)
      (htVerTreeMaxSteps L height sumV)
      (fun t root cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 root ∧
        t.getReg .x15 = nodeLo1 root ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit root) ∧
        t.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + L + height) ∧
        RegsPreserved htVerTreeClob s t ∧
        MemEqOutside (htVerTreeMem (s.getReg .x2)) s t ∧
        cost.steps ≤ htVerTreeMaxSteps L height sumV ∧
        cost.cycles ≤ htVerTreeMaxCycles L height sumV ∧
        cost.blocks = sumV + 6 + height ∧
        cost.calls = sumV + 1 + height) := by
  intro L sumV
  set sp₀ := s.getReg .x2
  have hL_ge : 1 ≤ L := (htL_bounds layer).1
  have hL_le : L ≤ 23 := (htL_bounds layer).2
  have hsp_lo32 : 32 ≤ sp₀.toNat := by omega
  -- Phase A: Prologue
  obtain ⟨s1, hstA, hpc1, hs1_sp, hs1_22, hs1_23, hm_ra, hm_s6, hm_s7, hregsA, hmemA⟩ :=
    vtPrologue_spec (mirror:=mirror) s hpc hsp_al hsp_lo32 hsp_hi
  have hs1_s1 : s1.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregsA .x9 (by decide), hs1]
  have hs1_s2 : s1.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregsA .x18 (by decide), hs2]
  have hs1_s3 : s1.getReg .x19 = BitVec.ofNat 64 height := by rw [hregsA .x19 (by decide), hs3]
  have hs1_s4 : s1.getReg .x20 = BitVec.ofNat 64 leaf := by rw [hregsA .x20 (by decide), hs4]
  have hs1_s5 : s1.getReg .x21 = BitVec.ofNat 64 sigNodeIdx := by rw [hregsA .x21 (by decide), hs5]
  have hs1_s8 : s1.getReg .x24 = BitVec.ofNat 64 L := by rw [hregsA .x24 (by decide), hs8]
  have hs1_s9 : s1.getReg .x25 = BitVec.ofNat 64 (htW layer - 1) := by rw [hregsA .x25 (by decide), hs9]
  -- Phase B: Chain loop
  have hChains := vtChain_loop (mirror:=mirror) layer tree leaf sigNodeIdx vf hl hlf hvf chains 0 [] s1
    (by omega) (by omega) rfl (by omega) hpc1 hs1_s1 hs1_s2 hs1_s4
    (by simpa using hs1_s5) hs1_22 (by simpa [hiMaskOf] using hs1_23) hs1_s8 hs1_s9
    (fun j hj => by omega)
    (fun j hj => by
      simpa using sigNodeAt_of_stack hmemA hsp_lo hsp_al (sigNodeIdx + j) (by omega) chains[j] (hchainsMem j hj))
    (fun k hk => by rw [digits_of_stack hmemA hsp_lo hsp_al (lt_of_lt_of_le hk hL_le), hdigits k hk])
  -- Phase B + Phase C + Phase D
  have hBody : WidthLift.Run (WidthLift.physical mirror) s1 (verifyTreeM layer tree leaf height vf chains auth)
      (52 * L + 18 * sumV + (169 + 6 * L) + 57 * height)
      (fun u root cost =>
        u.pc = VR_PC_ht_ver_tree + BitVec.ofNat 64 (4 * 121) ∧
        u.getReg .x14 = nodeLo0 root ∧
        u.getReg .x15 = nodeLo1 root ∧
        u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit root) ∧
        u.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + L + height) ∧
        RegsPreserved (vtChainClob ++ vtLeafClob ++ vtAuthClob) s1 u ∧
        MemEqOutside htVerTreeScratchMem s1 u ∧
        cost.steps ≤ 52 * L + 18 * sumV + (169 + 6 * L) + 57 * height ∧
        cost.cycles ≤ 52 * L + 147 * sumV + (948 + 6 * L) + 186 * height ∧
        cost.blocks = sumV + 6 + height ∧
        cost.calls = sumV + 1 + height) := by
    unfold verifyTreeM
    have hBC := WidthLift.Run.bind hChains (fun s2 endpoints cB
        ⟨hs2_pc, hendLen, hs2_21, hs2_23, hs2_ebuf, hregsB, hmemB, hstB, hcyB, hblB, hcaB⟩ _ => by
      have hLeaf := vtLeafHash_spec (mirror:=mirror) layer tree leaf endpoints hl hlf hendLen s2 hs2_pc
        (by rw [hregsB .x9 (by decide), hs1_s1])
        (by rw [hregsB .x18 (by decide), hs1_s2])
        (by rw [hregsB .x20 (by decide), hs1_s4])
        hs2_23
        (by rw [hregsB .x24 (by decide), hs1_s8])
        hs2_ebuf
      exact WidthLift.Run.bind hLeaf (fun s3 ans cC
          ⟨hs3_pc, hs3_14, hs3_15, hs3_16, hs3_22, hs3_23, hregsC, hmemC, hcC⟩ _ => by
        have hAuth := vtAuth_loop (mirror:=mirror) layer tree height hl hh2 auth 0 leaf (sigNodeIdx + L) (ansNode ans) s3
          (by omega) (by omega) hlf (by omega) hs3_pc
          (by rw [hregsC .x9 (by decide), hregsB .x9 (by decide), hs1_s1])
          (by rw [hregsC .x18 (by decide), hregsB .x18 (by decide), hs1_s2])
          (by rw [hregsC .x19 (by decide), hregsB .x19 (by decide), hs1_s3])
          (by rw [hregsC .x21 (by decide), hs2_21])
          hs3_22 hs3_23 hs3_14 hs3_15 hs3_16
          (fun i hi => by
            have h0 := sigNodeAt_of_stack hmemA hsp_lo hsp_al (sigNodeIdx + L + i) (by omega) auth[i]
              (by simpa [hchainsLen] using hauthMem i hi)
            exact sigNodeAt_of_scratch (hmemB.trans hmemC) (by omega) h0)
        exact hAuth))
    have hsum_eq : (∑ i ∈ Finset.range chains.length, vf (0 + i)) = sumV := by
      simp [sumV, hchainsLen, L]
    refine hBC.conseq (m₂ := 52 * L + 18 * sumV + (169 + 6 * L) + 57 * height)
      (by rw [hsum_eq, hchainsLen, hauthLen]; change 52 * htL layer + 18 * sumV + (169 + 6 * htL layer + 57 * height) ≤ 52 * htL layer + 18 * sumV + (169 + 6 * htL layer) + 57 * height; omega) ?_
    rintro u root cost ⟨s2, endpoints, cB, cCD,
      ⟨_, _, _, _, _, hregsB, hmemB, hstB, hcyB, hblB, hcaB⟩, _,
      ⟨s3, ans, cC, cD, ⟨_, _, _, _, _, _, hregsC, hmemC, rfl⟩, _,
        ⟨hupc, hu14, hu15, hu16, hu21, hregsD, hmemD, hstD, hcyD, hblD, hcaD⟩, _, rfl⟩, _, rfl⟩ _
    rw [hsum_eq] at hstB hcyB hblB hcaB
    rw [hchainsLen] at hstB hcyB
    rw [hauthLen] at hu21 hstD hcyD hblD hcaD
    refine ⟨hupc, hu14, hu15, hu16, hu21, ?_, (hmemB.trans hmemC).trans hmemD, ?_, ?_, ?_, ?_⟩
    · have hBC_regs : RegsPreserved (vtChainClob ++ vtLeafClob) s1 s3 :=
        hregsB.trans hregsC (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
      exact hBC_regs.trans hregsD (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
    · simp only [ExecCost.add]; change _ ≤ 52 * htL layer + 18 * sumV + (169 + 6 * htL layer) + 57 * height; omega
    · simp only [ExecCost.add]; change _ ≤ 52 * htL layer + 147 * sumV + (948 + 6 * htL layer) + 186 * height; omega
    · simp only [ExecCost.add, hblB, hblD]; omega
    · simp only [ExecCost.add, hcaB, hcaD]; omega
  -- Phase A + Body + Phase E (Epilogue)
  have hAB := WidthLift.Mirror.steps_then hstA hBody
  have hABE := WidthLift.Mirror.then_steps hAB (f := vtEpiOut) (fun u _ _ ⟨cB, ⟨hupc, _, _, _, _, hregsB, _, _, _, _, _⟩, _, _⟩ _ => by
    have hu_sp : u.getReg .x2 = sp₀ + 0xffffffffffffffe0#64 := by
      rw [hregsB .x2 (by decide), hs1_sp]
    exact (vtEpi_spec (mirror:=mirror) sp₀ hsp_al hsp_lo32 hsp_hi u hupc hu_sp).1)
  refine hABE.conseq (m₂ := htVerTreeMaxSteps L height sumV) (by unfold htVerTreeMaxSteps; omega) ?_
  rintro t root cost ⟨u, cAB, ⟨cB, ⟨hupc, hu14, hu15, hu16, hu21, hregsB, hmemB, hstB, hcyB, hblB, hcaB⟩, _, rfl⟩,
    _, rfl, rfl⟩ _
  have hu_sp : u.getReg .x2 = sp₀ + 0xffffffffffffffe0#64 := by
    rw [hregsB .x2 (by decide), hs1_sp]
  obtain ⟨_, htpc, ht1, ht2, ht22, ht23, hregsE, hmemE⟩ :=
    vtEpi_spec (mirror:=mirror) sp₀ hsp_al hsp_lo32 hsp_hi u hupc hu_sp
  have hmem_stk_out : ∀ k ∈ ([0, 8, 16] : List Nat),
      u.getMem (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) =
      s1.getMem (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) := by
    intro k hk
    have hkle : k ≤ 24 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> omega
    apply hmemB
    intro rng hrng
    rw [stackSlot32_toNat hsp_lo32 k hkle]
    simp only [htVerTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    have hsp_lo' : 0x3000 ≤ sp₀.toNat := hsp_lo
    rcases hrng with rfl | rfl | rfl <;> omega
  have hu_ra : u.getMem (sp₀ + 0xffffffffffffffe0#64) = s.getReg .x1 := by
    have h0 := hmem_stk_out 0 (by simp)
    simp only [BitVec.add_zero] at h0
    rw [h0, hm_ra]
  have hu_s6 : u.getMem (sp₀ + 0xffffffffffffffe0#64 + 8#64) = s.getReg .x22 := by
    rw [hmem_stk_out 8 (by simp), hm_s6]
  have hu_s7 : u.getMem (sp₀ + 0xffffffffffffffe0#64 + 16#64) = s.getReg .x23 := by
    rw [hmem_stk_out 16 (by simp), hm_s7]
  refine ⟨by rw [htpc, hu_ra],
    by rw [hregsE .x14 (by decide), hu14],
    by rw [hregsE .x15 (by decide), hu15],
    by rw [hregsE .x16 (by decide), hu16],
    by rw [hregsE .x21 (by decide), hu21],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    cases r with
    | x0 => simp [MachineState.getReg]
    | x1 => rw [ht1, hu_ra]
    | x2 => rw [ht2]
    | x22 => rw [ht22, hu_s6]
    | x23 => rw [ht23, hu_s7]
    | _ =>
      first
        | exact absurd (by decide : _ ∈ htVerTreeClob) hr
        | (rw [hregsE _ (by decide), hregsB _ (by decide), hregsA _ (by decide)])
  · have hmemA' : MemEqOutside (htVerTreeMem sp₀) s s1 :=
      MemEqOutside.mono hmemA (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
        exact ⟨(sp₀.toNat - 32, sp₀.toNat), by simp [htVerTreeMem], le_rfl, le_rfl⟩)
    have hmemB' : MemEqOutside (htVerTreeMem sp₀) s1 u :=
      MemEqOutside.mono hmemB (scratchMem_sub_htVerTreeMem sp₀)
    intro a ha; rw [hmemE a, hmemB' a ha, hmemA' a ha]
  · simp only [ExecCost.add, htVerTreeMaxSteps]; omega
  · simp only [ExecCost.add, htVerTreeMaxCycles]; omega
  · simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, hblB]
  · simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, hcaB]


#print axioms htVerTree_spec
end ShrincsGolfCandidate.Bgs4.Machine.WidthLiftTree
