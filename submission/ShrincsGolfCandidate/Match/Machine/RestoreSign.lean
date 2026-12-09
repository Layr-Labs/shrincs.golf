import ShrincsGolfCandidate.Match.Machine.InitSign56
import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.SignTail

namespace ShrincsGolfCandidate.S2769.Machine.RestoreSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000

theorem file_length : sgFile.length = 577 := by decide +kernel

/-- All 577 bytes of `sgFile` sit at `SG_DB = 0xfffdb0`. -/
def FileAt (s : MachineState) : Prop :=
  ∀ i < 577, s.getByte (BitVec.ofNat 64 (0xfffdb0 + i)) = sgFile.getD i 0#8

theorem FileAt.of_getMem_eq {s t : MachineState} (h : FileAt s)
    (heq : ∀ a : Word, 0xfffdb0 ≤ a.toNat → t.getMem a = s.getMem a) : FileAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem FileAt.of_writeBytesAsWords (s : MachineState) :
    FileAt (s.writeBytesAsWords 0xfffdb0#64 sgFile) := by
  intro i hi
  have hlen := file_length
  have h := getByte_writeBytesAsWords_eq s 0xfffdb0#64 sgFile (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffdb0#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffdb0 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem code : CodeAt signImage 0x34a0#64 InitializeSign.program := by
  have h := CodeAt.sub codeAt_SG_ht_sign 159 43 (by decide)
  have eq : (CODE_ht_sign.drop 159).take 43 = InitializeSign.program := by decide +kernel
  rw [eq] at h
  exact h

private theorem codeTailA : CodeAt signImage 0x1efc#64 SignTail.firstCode := by
  have h := CodeAt.sub codeAt_SG_rep_nodem 16 5 (by decide)
  have eq : (CODE_sg_mt_pad.drop 16).take 5 = SignTail.firstCode := by decide +kernel
  rwa [eq] at h

private theorem codeTailB : CodeAt signImage 0x24f0#64 SignTail.secondCode := by
  have h := CodeAt.sub codeAt_SG_sg_ro_pad 22 3 (by decide)
  have eq : (CODE_sg_ro_pad.drop 22).take 3 = SignTail.secondCode := by decide +kernel
  rwa [eq] at h

private def packedWord (k : Nat) := bytesToWordLE ((sgData.drop (8*k)).take 8)
private theorem packedBytes : ∀ k < 80, ∀ j < 8, extractByte (packedWord k) j = sgData.getD (8*k+j) 0#8 := by decide +kernel
private theorem fileBytes : ∀ i < 577, sgFile.getD i 0#8 = sgData.getD (48+i) 0#8 := by decide +kernel

theorem restore (s : MachineState) (hp : s.pc = 0x34a0#64) (hs : s.getReg .x2 = 0xfffdb0#64) (h : FileAt s) :
    ∃ t, Steps signImage s 51 51 t ∧ t.pc = 0x3044#64 ∧ t.getReg .x2 = 0xfffd80#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ SgGen.LebAt t ∧ (∀ a : Word, a.toNat < 0xfffd80 → t.getMem a = s.getMem a) := by
  obtain ⟨u,st,pc,sp,h8,u5,m0,w0,w1,w2,w3,w4,w5,w79⟩ := InitializeSign.run code s hp hs
  obtain ⟨t,stTail,pcTail,spTail,h8Tail,m1,w78⟩ := SignTail.restore codeTailA codeTailB u pc sp u5
  have m (a : Word) (ha : a.toNat < 0xfffd80 ∨ 0xfffdb0 ≤ a.toNat ∧ a.toNat < 0xfffff0) :
      t.getMem a = s.getMem a := by
    have hne : a ≠ 0xfffff0#64 := by
      intro e
      have hn : a.toNat = 0xfffff0 := congrArg BitVec.toNat e
      omega
    exact (m1 a hne).trans (m0 a (by omega))
  have words : ∀ k : Nat, k < 6 ∨ k = 78 ∨ k = 79 →
      t.getMem (BitVec.ofNat 64 (0xfffd80+8*k)) = packedWord k := by
    intro k hk
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=78 ∨ k=79 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (m1 0xfffd80#64 (by decide)).trans (w0.trans (by decide +kernel))
    · exact (m1 0xfffd88#64 (by decide)).trans (w1.trans (by decide +kernel))
    · exact (m1 0xfffd90#64 (by decide)).trans (w2.trans (by decide +kernel))
    · exact (m1 0xfffd98#64 (by decide)).trans (w3.trans (by decide +kernel))
    · exact (m1 0xfffda0#64 (by decide)).trans (w4.trans (by decide +kernel))
    · exact (m1 0xfffda8#64 (by decide)).trans (w5.trans (by decide +kernel))
    · exact w78.trans (by decide +kernel)
    · exact (m1 0xfffff8#64 (by decide)).trans (w79.trans (by decide +kernel))
  refine ⟨t,st.trans stTail,pcTail,spTail,h8Tail.trans h8,?_,fun x hx => m x (.inl hx)⟩
  intro i hi
  by_cases mid : 48 ≤ i ∧ i < 624
  · have he : t.getByte (BitVec.ofNat 64 (0xfffd80+i)) = s.getByte (BitVec.ofNat 64 (0xfffd80+i)) := by
      unfold MachineState.getByte; rw [m]; right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [he, show 0xfffd80+i = 0xfffdb0+(i-48) by omega, h _ (by omega), fileBytes _ (by omega),
      show 48+(i-48)=i by omega]
  have he := getByte_aligned_eq t 0xfffd80#64 (by decide) (i/8) (i%8) (by omega)
    (by rw [show (0xfffd80#64).toNat = 0xfffd80 from rfl]; omega)
  rw [show (0xfffd80#64).toNat = 0xfffd80 from rfl,
    show (0xfffd80#64 : Word) = BitVec.ofNat 64 0xfffd80 from rfl,
    bv_ofNat_add, words _ (by omega), packedBytes _ (by omega) _ (by omega),
    show 8*(i/8)+i%8=i by omega] at he
  exact he

end ShrincsGolfCandidate.S2769.Machine.RestoreSign
