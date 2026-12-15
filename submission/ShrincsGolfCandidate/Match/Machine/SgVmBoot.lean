-- PiHiker. Adapted under Apache-2.0 from Layr-Labs/shrincs.golf
-- d214ec10b9b2640224ca982d610ecea10110aec0 (#920, @prasincs).
-- Adjusted the boot proof for the shorter signed image.
import ShrincsGolfCandidate.Match.Machine.SgBootMemory

namespace ShrincsGolfCandidate.S2769.Machine.SgVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Six setup and transition steps, the decoder, three steps per cleared word
and two final steps all fit the existing hybrid allowance. -/
private theorem sg_boot_cycle_bound (k : Nat) (hk : k ≤ 1320 * (SG_N_UOPS + 1)) :
    3 + k + 3 + 3 * SG_BLOB_DWORDS + 2 ≤ 6_000_000 := by
  calc
    _ ≤ 5_726_312 := by
      simp only [SG_N_UOPS, SG_BLOB_DWORDS] at hk ⊢
      omega
    _ ≤ 6_000_000 := by decide

/-- Full boot unpack theorem: `emuSignImage` starting from `emuSgInit sk msg` reaches
`SG_PC_VM_FETCH` in at most `6,000,000` steps (with `cycles = steps`) satisfying
`SgHostMatches h' (natSgInit sk msg)`. -/
theorem sg_boot_unpack (sk : SecretKey) (msg : Message) :
    ∃ h k, k ≤ 6_000_000 ∧ Steps emuSignImage (emuSgInit sk msg) k k h ∧
      SgHostMatches h (natSgInit sk msg) := by
  set h0 := emuSgInit sk msg
  have h0_pc : h0.pc = SG_PV 0 := by
    simp only [h0, emuSgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have h0_sp : h0.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE := by
    simp only [h0, emuSgInit, emuSign_dataBase]; exact MachineState.getReg_setReg_eq (by decide)
  have h0_reg_ne2 : ∀ r : Reg, r ≠ .x2 → h0.getReg r = 0#64 := by
    intro r hr
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg r = s.getReg r := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [writeBytesAsWords_nil]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]
          rfl
    simp only [h0, emuSgInit, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), hwb]
    cases r <;> rfl
  -- Phase 1: `b_sg_boot_init` (`SG_PV 0 .. SG_PV 2` → `SG_PV 92`)
  -- Header bytes 0..3 store explicit `uopEnd = 0x00fd8780` (= `SG_VM_UOPS + 8 * 4336`).
  have hobl0 : b_sg_boot_init.res.obligs h0 := by
    simp only [Result.obligs, b_sg_boot_init.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h0_sp]
    decide
  have htab : h0.getMem (BitVec.ofNat 64 SG_VM_DATA_BASE) = 0x0400000000fd8780#64 := by
    change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem
      (BitVec.ofNat 64 SG_VM_DATA_BASE) = _
    rw [emuSign_dataBase]
    rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
      intro heq; have hto := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hto; omega)]
    rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
      intro heq; have hto := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hto; omega)]
    -- The first word contains the 32-bit endpoint followed by four tag counts.
    change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_VM_DATA_BASE) vmSgData).getMem
      (BitVec.ofNat 64 SG_VM_DATA_BASE) = _
    rw [sg_write_image_split]
    rw [writeBytesAsWords_sgData_mem_only _ _ (fun i hi => by
      intro heq; have hto := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hto; omega)]
    have hp := (List.take_append_drop 8 (vmSgData.take SG_BLOB_PAD)).symm
    rw [hp, writeBytesAsWords_append_mul8 1 initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
        ((vmSgData.take SG_BLOB_PAD).take 8) ((vmSgData.take SG_BLOB_PAD).drop 8)
        (by simp [vmSgData_len, SG_BLOB_PAD, SG_BLOB_DWORDS])]
    rw [writeBytesAsWords_mem_only 487 _ _ ((vmSgData.take SG_BLOB_PAD).drop 8) _
      (by simp [vmSgData_len, SG_BLOB_PAD, SG_BLOB_DWORDS])
      (fun i hi => by
        intro heq
        have hto := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hto
        omega)]
    decide +kernel
  have st_init := sgVmBlk b_sg_boot_init (by decide) h0 h0_pc hobl0
  set h1 := b_sg_boot_init.res.toState h0
  have h1_inv : SgBootInv h1 h0 [] ⟨SG_OFF_BS, vmSgData.drop SG_OFF_BS, 0, 0⟩ :=
    { lenLe := by decide
      sp := h0_sp
      s0 := rfl
      s1 := by
        simp only [h1, Result.toState_getReg, b_sg_boot_init.res, RegFile.get, E.eval, UnOp.eval,
          Addr.eval, BinOp.eval, h0_sp, BitVec.add_zero, htab]
        decide
      bs := { posLe := by rw [vmSgData_len]; decide
              bsEq := rfl
              bufLt := by decide
              remLe := by decide
              s2 := by change h0.getReg .x2 + BitVec.ofNat 64 SG_OFF_BS = _; rw [h0_sp]; decide
              s3 := h0_reg_ne2 .x19 (by decide)
              a2 := h0_reg_ne2 .x12 (by decide), s4 := h0_reg_ne2 .x20 (by decide) }
      blob := sg_blobAt_emuSgInit sk msg
      uops := fun _ hi => absurd hi (Nat.not_lt_zero _)
      zeroTail := fun i _ hilt =>
        getMem_emuSgInit_vm_zero sk msg _ (by
          simp only [SG_VM_UOPS, VM_LO, VM_HI, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hilt ⊢; omega)
      pre0 := getMem_emuSgInit_pre0 sk msg
      outM := fun _ _ => rfl }
  -- Phase 2: `sg_step_boot_loop` (`SG_PV 92 ..` → `SG_PV 93`)
  obtain ⟨h2, klp, stf, hklp, st_lp, h2_pc, h2_inv, _, hend⟩ :=
    sg_step_boot_loop SG_N_UOPS SG_N_UOPS h1 [] ⟨SG_OFF_BS, vmSgData.drop SG_OFF_BS, 0, 0⟩ sgUopsOpt (by simp) vmDecodeSg_eq h1_inv (.inr ⟨rfl, by decide⟩)
  -- Phase 3: `b_sg_boot_done` (`SG_PV 93 .. SG_PV 96` → `SG_PV 96`)
  have h2_end : h2.getReg .x18 = 0xfffd60#64 := by
    rw [h2_inv.bs.s2, hend]; decide
  have hobl_done : b_sg_boot_done.res.obligs h2 := by
    simp only [Result.obligs, b_sg_boot_done.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero]
  have st_done := sgVmBlk b_sg_boot_done (by decide) h2 h2_pc hobl_done
  set h3 := b_sg_boot_done.res.toState h2
  have h3_mem : ∀ a, h3.getMem a = if a = 0xfd90c0#64 then 0xfffd60#64 else h2.getMem a := by
    intro a
    simp only [h3, Result.toState_getMem, b_sg_boot_done.res, memEval, Addr.eval, E.eval, BinOp.eval, h2_end]
  -- Phase 4: `sg_step_zero_blob` (`SG_PV 96 .. SG_PV 99`, `488` iters → `SG_PV 99`)
  have h3_sp : h3.getReg .x2 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * 0) := by
    change h2.getReg .x2 = _; simpa using h2_inv.sp
  obtain ⟨h4, st_zb, h4_pc, h4_reg, h4_mem⟩ :=
    sg_step_zero_blob SG_BLOB_DWORDS 0 (by decide) rfl rfl h3_sp h2_end
  -- Phase 5: `b_sg_boot_fin` (`SG_PV 99 .. SG_PV 101` → `SG_PV 101 = SG_PC_VM_FETCH`)
  have st_fin := sgVmBlk b_sg_boot_fin (by decide) h4 h4_pc trivial
  set h5 := b_sg_boot_fin.res.toState h4
  have h5_mem : ∀ a, h5.getMem a = h4.getMem a := fun _ => rfl
  -- Verify `SgHostMatches h5 (natSgInit sk msg)`!
  have hnat_pc : (natSgInit sk msg).pc = 0x1000#64 := by
    simp only [natSgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hnat_reg : ∀ r : Reg, (natSgInit sk msg).getReg r = if r = .x2 then 0xfffd60#64 else 0#64 := by
    intro r
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg r = s.getReg r := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [writeBytesAsWords_nil]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]
          rfl
    unfold natSgInit
    by_cases hr2 : r = .x2
    · subst hr2; rw [if_pos rfl, dataBase_sign]; exact MachineState.getReg_setReg_eq (by decide)
    · rw [if_neg hr2, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr2), hwb, hwb, hwb]; cases r <;> rfl
  refine ⟨h5, 3 + klp + 3 + 3 * SG_BLOB_DWORDS + 2, sg_boot_cycle_bound klp hklp,
    Steps.of_eq ((((st_init.trans st_lp).trans st_done).trans st_zb).trans st_fin)
      (by dsimp only [b_sg_boot_init.res, b_sg_boot_done.res, b_sg_boot_fin.res])
      (by dsimp only [b_sg_boot_init.res, b_sg_boot_done.res, b_sg_boot_fin.res]),
    { pcH := rfl
      s0H := (h4_reg .x8 (by decide)).trans rfl
      s1H := (h4_reg .x9 (by decide)).trans rfl
      s2H := hnat_pc.symm
      s4H := by change 0x11dc#64 = SG_PC_HANDLERS_BASE; decide
      uopsH := fun idx u hi hu => by
        rw [h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < SG_BLOB_DWORDS, SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [SG_VM_UOPS, SG_VM_DATA_BASE, SG_BLOB_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hj ⊢; omega
        rw [if_neg hnotz, h3_mem]
        have hne_sp : SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xfd90c0#64 := by
          intro heq; have hto := congrArg BitVec.toNat heq
          simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        rw [if_neg hne_sp]
        have hu' := h2_inv.uops idx (by simp [sgUopsOpt_len, hi])
        rw [List.reverse_reverse, List.getD_eq_getElem?_getD, hu] at hu'
        exact hu'
      regsH := fun r => by
        rw [h5_mem, h4_mem, hnat_reg r]
        have hr : sgSlot r < 32 := by cases r <;> decide
        have hnotz : ¬ ∃ j < SG_BLOB_DWORDS, SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [SG_VM_REGS, SG_VM_DATA_BASE, SG_BLOB_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hj; omega
        rw [if_neg hnotz, h3_mem]
        by_cases hr2 : r = .x2
        · subst hr2
          rw [if_pos (by decide : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot Reg.x2) = 0xfd90c0#64), if_pos rfl]
        · have hne2 : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) ≠ 0xfd90c0#64 := by
            intro heq; have hto := congrArg BitVec.toNat heq
            simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
            have h2 : sgSlot r = 24 := by omega
            cases r <;> first | exact hr2 rfl | (simp [sgSlot] at h2)
          rw [if_neg hne2, if_neg hr2]
          rw [h2_inv.outM _ (Or.inr (by simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
          exact getMem_emuSgInit_vm_zero sk msg _ (by simp only [SG_VM_REGS, VM_LO, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      memH := fun a ha => by
        rw [h5_mem, h4_mem]
        by_cases hz : ∃ j < SG_BLOB_DWORDS, a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j))
        · rw [if_pos hz]
          obtain ⟨j, hj, rfl⟩ := hz
          simpa [Nat.zero_add] using (getMem_natSgInit_blob_zero sk msg j hj).symm
        · rw [if_neg hz, h3_mem]
          have hne_sp : a ≠ 0xfd90c0#64 := by
            unfold SafeWord VM_LO VM_HI at ha; rintro rfl; simp at ha
          rw [if_neg hne_sp]
          have hout : a.toNat < VM_LO ∨ 0xfd8780 ≤ a.toNat := by
            unfold SafeWord VM_LO VM_HI at ha; unfold VM_LO; omega
          rw [h2_inv.outM a hout]
          exact getMem_emuSgInit_vs_natSgInit sk msg a (fun j hj heq => hz ⟨j, hj, by simpa using heq⟩)
      cbZeroH := by
        rw [h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < SG_BLOB_DWORDS, SG_CB_REGS = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [SG_CB_REGS, SG_VM_DATA_BASE, SG_BLOB_DWORDS, BitVec.toNat_ofNat] at hto hj; omega
        rw [if_neg hnotz, h3_mem, if_neg (by decide : SG_CB_REGS ≠ 0xfd90c0#64)]
        rw [h2_inv.outM _ (Or.inr (by simp only [SG_CB_REGS, BitVec.toNat_ofNat]; omega))]
        exact getMem_emuSgInit_vm_zero sk msg _ (by simp only [SG_CB_REGS, VM_LO, VM_HI, BitVec.toNat_ofNat]; omega) }⟩

end ShrincsGolfCandidate.S2769.Machine.SgVm
