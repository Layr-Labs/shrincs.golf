import ShrincsGolfCandidate.Match.Machine.InitSign56
import ShrincsGolfCandidate.Match.Machine.SgGen

namespace ShrincsGolfCandidate.S2769.Machine.RestoreSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000

theorem file_length : sgFile.length = 671 := by decide +kernel

/-- All 671 bytes of `sgFile` sit at `SG_DB = 0xfffd60`. -/
def FileAt (s : MachineState) : Prop :=
  ∀ i < 671, s.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = sgFile.getD i 0#8

theorem FileAt.of_getMem_eq {s t : MachineState} (h : FileAt s)
    (heq : ∀ a : Word, 0xfffd60 ≤ a.toNat → t.getMem a = s.getMem a) : FileAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem FileAt.of_writeBytesAsWords (s : MachineState) :
    FileAt (s.writeBytesAsWords 0xfffd60#64 sgFile) := by
  intro i hi
  have hlen := file_length
  have h := getByte_writeBytesAsWords_eq s 0xfffd60#64 sgFile (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffd60#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffd60 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem code : CodeAt signImage 0x38b8#64 InitializeSign.program := by
  have h := CodeAt.sub codeAt_SG_sg_boot 0 1 (by decide)
  have eq : (CODE_SG_boot.drop 0).take 1 = InitializeSign.program := by decide +kernel
  rwa [eq] at h

private theorem fileBytes : ∀ i < 665, sgFile.getD (6 + i) 0#8 = sgData.getD i 0#8 := by decide +kernel

theorem restore (s : MachineState) (hp : s.pc = 0x38b8#64) (hs : s.getReg .x2 = 0xfffd60#64) (h : FileAt s) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = 0x38bc#64 ∧ t.getReg .x2 = 0xfffd66#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ SgGen.LebAt t ∧ (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t, st, pc, sp, h8, m⟩ := InitializeSign.run code s hp hs
  refine ⟨t, st, pc, sp, h8, ?_, m⟩
  intro i hi
  have heq : t.getByte (BitVec.ofNat 64 (0xfffd66 + i)) = s.getByte (BitVec.ofNat 64 (0xfffd66 + i)) := by
    unfold MachineState.getByte; rw [m]
  rw [heq, show 0xfffd66 + i = 0xfffd60 + (6 + i) by omega, h (6 + i) (by omega), fileBytes i hi]

end ShrincsGolfCandidate.S2769.Machine.RestoreSign
