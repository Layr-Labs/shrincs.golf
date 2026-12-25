import ShrincsGolfCandidate.Match.Machine.Defs
import ShrincsGolfCandidate.S2795.Machine.Rod

/-!
Modified verifier's exact *initial state* proof, adapted from the original
Match/Machine/Rod.lean to the compact 912-byte embedded payload at 0xfffc70.
This is a preparation for the 14151-step fast_boot theorem, not that theorem.
No sorry, axioms, or security claims.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

abbrev FAST_DATA_BASE : Nat := 0xfffc70

theorem fast_data_len : vfRawData.length = 912 := by decide +kernel

/-- The 114 original, aligned 64-bit chunks of compact verifier data. -/
def FastPackedAt (s : MachineState) : Prop :=
  ∀ i < 114, s.getMem (BitVec.ofNat 64 (FAST_DATA_BASE + 8 * i)) =
    bytesToWordLE ((vfRawData.drop (8 * i)).take 8)

theorem fast_data_words : FastPackedAt (RodInit.dataSt FAST_DATA_BASE vfRawData) := by
  intro i hi
  exact RodInit.load_word vfRawData i FAST_DATA_BASE initialMachine
    (by rw [fast_data_len]; decide)
    (by rw [fast_data_len]; omega)

theorem FastPackedAt.of_getMem_eq {s t : MachineState} (h : FastPackedAt s)
    (heq : ∀ a : Word, FAST_DATA_BASE ≤ a.toNat → t.getMem a = s.getMem a) :
    FastPackedAt t := by
  intro i hi
  calc
    t.getMem (BitVec.ofNat 64 (FAST_DATA_BASE + 8 * i)) =
        s.getMem (BitVec.ofNat 64 (FAST_DATA_BASE + 8 * i)) :=
      heq _ (by
        unfold FAST_DATA_BASE
        have hbound : 0xfffc70 + 8 * i < 2 ^ 64 := by omega
        rw [bv_ofNat_toNat_of_lt hbound]
        omega)
    _ = bytesToWordLE ((vfRawData.drop (8 * i)).take 8) := h i hi

theorem fast_verify_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState vfSub .verify (msg, pk, sig) =
    ((((RodInit.dataSt FAST_DATA_BASE vfRawData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 FAST_DATA_BASE) := by
  have h : initialState vfSub .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) vfRawData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

/-- The initial state of the verifier: compact tables at `FAST_DATA_BASE = 0xfffc70`, inputs in place, zeros below `FAST_DATA_BASE`. -/
theorem fast_verify_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState vfSub .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 FAST_DATA_BASE ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      FastPackedAt s ∧
      ∀ a : Word, 2856 ≤ a.toNat → a.toNat < FAST_DATA_BASE → s.getMem a = 0 := by
  rw [fast_verify_fold]
  set d := RodInit.dataSt FAST_DATA_BASE vfRawData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 (BitVec.ofNat 64 FAST_DATA_BASE)).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2838 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 2758 _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h => RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :), fast_data_words.of_getMem_eq fun a h => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · unfold FAST_DATA_BASE at h
    rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
  · unfold FAST_DATA_BASE at h'
    rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero FAST_DATA_BASE 912 _ _ fast_data_len (by decide) (by omega)

end ShrincsGolfCandidate.S2769.Machine
