import ShrincsGolfCandidate.Match.Machine.InitSign56
import ShrincsGolfCandidate.Match.Machine.SgGen

namespace ShrincsGolfCandidate.S2769.Machine.RestoreSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000

theorem file_length : sgFile.length = 504 := by decide +kernel

/-- All 504 bytes of `sgFile` sit at `SG_DB = 0xfffe00`. -/
def FileAt (s : MachineState) : Prop :=
  ∀ i < 504, s.getByte (BitVec.ofNat 64 (0xfffe00 + i)) = sgFile.getD i 0#8

theorem FileAt.of_getMem_eq {s t : MachineState} (h : FileAt s)
    (heq : ∀ a : Word, 0xfffe00 ≤ a.toNat → t.getMem a = s.getMem a) : FileAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem FileAt.of_writeBytesAsWords (s : MachineState) :
    FileAt (s.writeBytesAsWords 0xfffe00#64 sgFile) := by
  intro i hi
  have hlen := file_length
  have h := getByte_writeBytesAsWords_eq s 0xfffe00#64 sgFile (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffe00#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffe00 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem code : CodeAt signImage 0x32c4#64 InitializeSign.program := by
  have h := CodeAt.sub codeAt_SG_ht_sign 143 43 (by decide)
  have eq : (CODE_ht_sign.drop 143).take 43 = InitializeSign.program := by decide +kernel
  rwa [eq] at h

private theorem codeGap : CodeAt signImage 0x303c#64 InitializeSign.gapProgram := by
  have h := CodeAt.sub codeAt_SG_open_pad 17 2 (by decide)
  have eq : (CODE_open_pad.drop 17).take 2 = InitializeSign.gapProgram := by decide +kernel
  rwa [eq] at h

private def packedWord (k : Nat) := bytesToWordLE ((sgData.drop (2 + 8*k)).take 8)
private theorem packedBytes : ∀ k < 70, ∀ j < 8, extractByte (packedWord k) j = sgData.getD (2 + 8*k + j) 0#8 := by decide +kernel
private theorem fileBytes : ∀ i < 504, sgFile.getD i 0#8 = sgData.getD (50 + i) 0#8 := by decide +kernel

theorem restore (s : MachineState) (hp : s.pc = 0x32c4#64) (hs : s.getReg .x2 = 0xfffe00#64) (h : FileAt s) :
    ∃ t, Steps signImage s 45 45 t ∧ t.pc = 0x2ea8#64 ∧ t.getReg .x2 = 0xfffdce#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ SgGen.LebAt t ∧ (∀ a : Word, a.toNat < 0xfffdc8 → t.getMem a = s.getMem a) := by
  obtain ⟨t, st, pc, sp, h8, m, hb0, hb1, w0, w1, w2, w3, w4, w5, w69⟩ := InitializeSign.run code codeGap s hp hs
  have words : ∀ k : Nat, k < 6 ∨ k = 69 →
      t.getMem (BitVec.ofNat 64 (0xfffdd0 + 8*k)) = packedWord k := by
    intro k hk
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=69 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact w0.trans (by decide +kernel)
    · exact w1.trans (by decide +kernel)
    · exact w2.trans (by decide +kernel)
    · exact w3.trans (by decide +kernel)
    · exact w4.trans (by decide +kernel)
    · exact w5.trans (by decide +kernel)
    · exact w69.trans (by decide +kernel)
  refine ⟨t, st, pc, sp, h8, ?_, fun x hx => m x (.inl hx)⟩
  intro i hi
  by_cases h01 : i < 2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact hb0.trans (by decide +kernel)
    · exact hb1.trans (by decide +kernel)
  by_cases mid : 50 ≤ i ∧ i < 554
  · have he : t.getByte (BitVec.ofNat 64 (0xfffdce + i)) = s.getByte (BitVec.ofNat 64 (0xfffdce + i)) := by
      unfold MachineState.getByte; rw [m]; right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [he, show 0xfffdce + i = 0xfffe00 + (i - 50) by omega, h _ (by omega), fileBytes _ (by omega),
      show 50 + (i - 50) = i by omega]
  have he := getByte_aligned_eq t 0xfffdd0#64 (by decide) ((i - 2) / 8) ((i - 2) % 8) (by omega)
    (by rw [show (0xfffdd0#64).toNat = 0xfffdd0 from rfl]; omega)
  rw [show (0xfffdd0#64).toNat = 0xfffdd0 from rfl,
    show (0xfffdd0#64 : Word) = BitVec.ofNat 64 0xfffdd0 from rfl,
    bv_ofNat_add, words _ (by omega), packedBytes _ (by omega) _ (by omega),
    show 0xfffdd0 + (8 * ((i - 2) / 8) + (i - 2) % 8) = 0xfffdce + i by omega,
    show 2 + 8 * ((i - 2) / 8) + (i - 2) % 8 = i by omega] at he
  exact he

end ShrincsGolfCandidate.S2769.Machine.RestoreSign
