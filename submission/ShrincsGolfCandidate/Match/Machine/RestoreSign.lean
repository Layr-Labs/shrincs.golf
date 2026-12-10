import ShrincsGolfCandidate.Match.Machine.InitSign56
import ShrincsGolfCandidate.Match.Machine.SgGen

namespace ShrincsGolfCandidate.S2769.Machine.RestoreSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000

theorem file_length : sgFile.length = 496 := by decide +kernel

/-- All 496 bytes of `sgFile` sit at `SG_DB = 0xfffe10`. -/
def FileAt (s : MachineState) : Prop :=
  ∀ i < 496, s.getByte (BitVec.ofNat 64 (0xfffe10 + i)) = sgFile.getD i 0#8

theorem FileAt.of_getMem_eq {s t : MachineState} (h : FileAt s)
    (heq : ∀ a : Word, 0xfffe10 ≤ a.toNat → t.getMem a = s.getMem a) : FileAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem FileAt.of_writeBytesAsWords (s : MachineState) :
    FileAt (s.writeBytesAsWords 0xfffe10#64 sgFile) := by
  intro i hi
  have hlen := file_length
  have h := getByte_writeBytesAsWords_eq s 0xfffe10#64 sgFile (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffe10#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffe10 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem codeA : CodeAt signImage 0x3304#64 InitializeSign.progA := by
  have h := CodeAt.sub codeAt_SG_ht_sign 143 25 (by decide)
  have eq : (CODE_ht_sign.drop 143).take 25 = InitializeSign.progA := by decide +kernel
  rwa [eq] at h

private theorem codeB : CodeAt signImage 0x3098#64 InitializeSign.progB := by
  have h := CodeAt.sub codeAt_SG_open_pad 22 9 (by decide)
  have eq : (CODE_open_pad.drop 22).take 9 = InitializeSign.progB := by decide +kernel
  rwa [eq] at h

private theorem codeC : CodeAt signImage 0x1ee0#64 InitializeSign.progC := by
  have h := CodeAt.sub codeAt_SG_rep_nodem 16 5 (by decide)
  have eq : (CODE_sg_mt_pad.drop 16).take 5 = InitializeSign.progC := by decide +kernel
  rwa [eq] at h

private def packedWord (k : Nat) := bytesToWordLE ((sgData.drop (8*k)).take 8)
private theorem packedBytes : ∀ k < 6, ∀ j < 8, extractByte (packedWord k) j = sgData.getD (8*k+j) 0#8 := by decide +kernel
private theorem fileBytes : ∀ i < 496, sgFile.getD i 0#8 = sgData.getD (48+i) 0#8 := by decide +kernel

theorem restore (s : MachineState) (hp : s.pc = 0x3304#64) (hs : s.getReg .x2 = 0xfffe10#64) (h : FileAt s) :
    ∃ t, Steps signImage s 39 39 t ∧ t.pc = 0x2ef0#64 ∧ t.getReg .x2 = 0xfffde0#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ SgGen.LebAt t ∧ (∀ a : Word, a.toNat < 0xfffde0 → t.getMem a = s.getMem a) := by
  obtain ⟨t,st,pc,sp,h8,m,w0,w1,w2,w3,w4,w5⟩ := InitializeSign.run codeA codeB codeC s hp hs
  have words : ∀ k < 6, t.getMem (BitVec.ofNat 64 (0xfffde0+8*k)) = packedWord k := by
    intro k hk
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact w0.trans (by decide +kernel)
    · exact w1.trans (by decide +kernel)
    · exact w2.trans (by decide +kernel)
    · exact w3.trans (by decide +kernel)
    · exact w4.trans (by decide +kernel)
    · exact w5.trans (by decide +kernel)
  refine ⟨t,st,pc,sp,h8,?_,fun x hx => m x (.inl hx)⟩
  intro i hi
  by_cases mid : 48 ≤ i
  · have he : t.getByte (BitVec.ofNat 64 (0xfffde0+i)) = s.getByte (BitVec.ofNat 64 (0xfffde0+i)) := by
      unfold MachineState.getByte; rw [m]; right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [he, show 0xfffde0+i = 0xfffe10+(i-48) by omega, h _ (by omega), fileBytes _ (by omega),
      show 48+(i-48)=i by omega]
  have he := getByte_aligned_eq t 0xfffde0#64 (by decide) (i/8) (i%8) (by omega)
    (by rw [show (0xfffde0#64).toNat = 0xfffde0 from rfl]; omega)
  rw [show (0xfffde0#64).toNat = 0xfffde0 from rfl,
    show (0xfffde0#64 : Word) = BitVec.ofNat 64 0xfffde0 from rfl,
    bv_ofNat_add, words _ (by omega), packedBytes _ (by omega) _ (by omega),
    show 8*(i/8)+i%8=i by omega] at he
  exact he

end ShrincsGolfCandidate.S2769.Machine.RestoreSign
