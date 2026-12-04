import ShrincsGolfCandidate.Wct5.Machine.PackWire
import ShrincsGolfCandidate.Wct5.Machine.GroupedSignWords

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedSignHalt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Helpers Images Scheme GroupedWire
open ShrincsGolfCandidate.Wct5

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

private theorem rawCode : CodeAt signImage 0x1960#64 PackWords.packCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem newCode : CodeAt signImage 0x1f2c#64 GroupedSignWords.compactCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 16000 in
theorem pack_halt (p : ParsedSig) (s : MachineState)
    (hpc : s.pc = 0x1340#64)
    (hfj : fetch signImage s = some (.base (.JAL .x0 0x620#21)))
    (hold : readBuffer s LAYOUT_SIG 3437 = legacyEncodeSig p)
    (hfts : (s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).extractLsb' 19 28 = p.ctrFts)
    (hht : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3*l.val+b)) =
        (p.ctrsHt l).extractLsb' (8*b) 8) :
    ∃ t : MachineState, Steps signImage s 93 108 t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5=s.getReg .x5 ∧ t.getReg .x10=s.getReg .x10 ∧
      readBuffer t LAYOUT_SIG 3435 = pack (encodeSig p) := by
  set sj := s.setPC (s.pc + signExtend21 0x620#21)
  have hstJ : Steps signImage s 1 1 sj := by
    apply Steps.step hfj _ (Steps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, sj]
  have hpcJ : sj.pc = 0x1960#64 := by
    change s.pc + signExtend21 0x620#21 = _; rw [hpc]; decide
  obtain ⟨r,hraw,hpr,hr5,hr10,hrm⟩ := PackWords.pack_spec rawCode sj hpcJ
  have hrawmem : PackBuffer.PackedMemory s r := by
    simpa only [PackBuffer.PackedMemory,sj,MachineState.getMem_setPC] using hrm
  have bytes := PackWire.packed_readBuffer_eq p s r hold hfts hht hrawmem
  have hj : fetch signImage r=some (.base (.JAL .x0 0x4f0#21)) := by
    unfold fetch
    rw [hpr]
    rfl
  let u := r.setPC (r.pc + signExtend21 0x4f0#21)
  have jump : Steps signImage r 1 1 u := by
    apply Steps.step hj _ (Steps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, u]
  have pc : u.pc=0x1f2c#64 := by
    change r.pc+signExtend21 0x4f0#21=_
    rw [hpr]; decide
  obtain ⟨t,hrun,hpt,ht5,ht10,hm⟩ := GroupedSignWords.run newCode u pc
  refine ⟨t, ((hstJ.trans hraw).trans jump).trans hrun, ?_, ?_, ?_, ?_⟩
  · unfold fetch; rw [hpt]; rfl
  · simpa only [u,sj,MachineState.getReg_setPC,hr5] using ht5
  · simpa only [u,sj,MachineState.getReg_setPC,hr10] using ht10
  · have hread : readBuffer u LAYOUT_SIG 3436 = readBuffer r LAYOUT_SIG 3436 :=
      readBuffer_eq_of_getByte _ _ _ _ (by intro j hj; rfl)
    rw [GroupedSignWords.read_compact _ _ hm,hread]
    exact congrArg pack bytes

end ShrincsGolfCandidate.Wct5.Machine.GroupedSignHalt
