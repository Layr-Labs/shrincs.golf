import ShrincsGolfCandidate.Match.Machine.InitSign56
import ShrincsGolfCandidate.Match.Machine.SgGen

namespace ShrincsGolfCandidate.S2769.Machine.RestoreSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000

theorem file_length : sgFile.length = 560 := by decide +kernel

/-- All 560 bytes of `sgFile` sit at `SG_DB = 0xfffdd0`. -/
def FileAt (s : MachineState) : Prop :=
  ∀ i < 560, s.getByte (BitVec.ofNat 64 (0xfffdd0 + i)) = sgFile.getD i 0#8

theorem FileAt.of_getMem_eq {s t : MachineState} (h : FileAt s)
    (heq : ∀ a : Word, 0xfffdd0 ≤ a.toNat → t.getMem a = s.getMem a) : FileAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem FileAt.of_writeBytesAsWords (s : MachineState) :
    FileAt (s.writeBytesAsWords 0xfffdd0#64 sgFile) := by
  intro i hi
  have hlen := file_length
  have h := getByte_writeBytesAsWords_eq s 0xfffdd0#64 sgFile (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffdd0#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffdd0 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem code : CodeAt signImage 0x3268#64 InitializeSign.program := by
  have h := CodeAt.sub codeAt_SG_ht_sign 143 4 (by decide)
  have eq : (CODE_ht_sign.drop 143).take 4 = InitializeSign.program := by decide +kernel
  rwa [eq] at h

private theorem fileBytes : ∀ i < 560, sgFile.getD i 0#8 = sgData.getD (2 + i) 0#8 := by decide +kernel

theorem restore (s : MachineState) (hp : s.pc = 0x3268#64) (hs : s.getReg .x2 = 0xfffdd0#64) (h : FileAt s) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = 0x2e58#64 ∧ t.getReg .x2 = 0xfffdce#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ SgGen.LebAt t ∧ (∀ a : Word, a.toNat < 0xfffdc8 → t.getMem a = s.getMem a) := by
  obtain ⟨t, st, pc, sp, h8, m, hb0, hb1⟩ := InitializeSign.run code s hp hs
  refine ⟨t, st, pc, sp, h8, ?_, fun x hx => m x (.inl hx)⟩
  intro i hi
  by_cases h01 : i < 2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact hb0.trans (by decide +kernel)
    · exact hb1.trans (by decide +kernel)
  have he : t.getByte (BitVec.ofNat 64 (0xfffdce + i)) = s.getByte (BitVec.ofNat 64 (0xfffdce + i)) := by
    unfold MachineState.getByte; rw [m]; right
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [he, show 0xfffdce + i = 0xfffdd0 + (i - 2) by omega, h _ (by omega), fileBytes _ (by omega),
    show 2 + (i - 2) = i by omega]

end ShrincsGolfCandidate.S2769.Machine.RestoreSign
