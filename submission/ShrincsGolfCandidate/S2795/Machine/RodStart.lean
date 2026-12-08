import ShrincsGolfCandidate.S2795.Machine.Rod
import ShrincsGolfCandidate.S2795.Machine.Rodec

/-! # Lane R: the initial states of sign and verify, whose data is the packed stream `lebBytes` -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem sign_fold (sk : SecretKey) (msg : Message) : initialState submission .sign (sk, msg) =
    (((RodInit.dataSt 0xfffe70 lebBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 0xfffe70) := by
  have h : initialState submission .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) lebBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase signImage)) := rfl
  rw [h, dataBase_sign]

theorem verify_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState submission .verify (msg, pk, sig) =
    ((((RodInit.dataSt 0xfffe70 lebBytes).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 0xfffe70) := by
  have h : initialState submission .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) lebBytes).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

/-- The first state of sign: `sp` at the stream, the stream in memory, zeros below the table. -/
theorem sign_init (sk : SecretKey) (msg : Message) : let s := initialState submission .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffe70#64 ∧ SkSeedInMem s (skSeedOf sk) ∧ SkPrfInMem s (skPrfOf sk) ∧ MsgInMem s msg ∧
      Rodec.LebAt s ∧ ∀ a : Word, 80 ≤ a.toNat → a.toNat < RODATA_LO → s.getMem a = 0 := by
  have hk : RODATA_LO = 0xfffb20 := rfl
  rw [sign_fold]
  have hleb : Rodec.LebAt ((((RodInit.dataSt 0xfffe70 lebBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48)
      (bytes msg)).setReg .x2 (BitVec.ofNat 64 0xfffe70)) :=
    (((Rodec.LebAt.of_writeBytesAsWords initialMachine).writeBytesAsWords_below (BitVec.ofNat 64 0) (bytes sk) (by simp [bytes])).writeBytesAsWords_below
      (BitVec.ofNat 64 48) (bytes msg) (by simp [bytes])).setReg _ _
  set d := RodInit.dataSt 0xfffe70 lebBytes with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 (BitVec.ofNat 64 0xfffe70)).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 := RodInit.load_bytes _ 0 sk rfl (by decide)
  refine ⟨by simp only [h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)), hleb, fun a h h' => ?_⟩
  rw [m, m2 _ (.inr h), m1 _ (by omega)]
  exact RodInit.data_zero 0xfffe70 400 _ _ Rodec.lebBytes_length (by decide) (by omega)

/-- The first state of verify. -/
theorem verify_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState submission .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffe70#64 ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      Rodec.LebAt s ∧ ∀ a : Word, 2872 ≤ a.toNat → a.toNat < RODATA_LO → s.getMem a = 0 := by
  have hk : RODATA_LO = 0xfffb20 := rfl
  rw [verify_fold]
  have hleb : Rodec.LebAt (((((RodInit.dataSt 0xfffe70 lebBytes).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32)
      (bytes pk)).writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 0xfffe70)) :=
    ((((Rodec.LebAt.of_writeBytesAsWords initialMachine).writeBytesAsWords_below (BitVec.ofNat 64 48) (bytes msg) (by simp [bytes])).writeBytesAsWords_below
      (BitVec.ofNat 64 32) (bytes pk) (by simp [bytes])).writeBytesAsWords_below (BitVec.ofNat 64 80) (bytes sig) (by simp [bytes, S_BYTES])).setReg _ _
  set d := RodInit.dataSt 0xfffe70 lebBytes with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 (BitVec.ofNat 64 0xfffe70)).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2870 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 2790 _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h => RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :), hleb, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero 0xfffe70 400 _ _ Rodec.lebBytes_length (by decide) (by omega)

end ShrincsGolfCandidate.S2795.Machine.Specs
