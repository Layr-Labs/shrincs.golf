import ShrincsGolfCandidate.S2795.Machine.Defs

/-! # Lane R helpers: memory after loading the data and the inputs -/

namespace ShrincsGolfCandidate.S2795.Machine.RodInit

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Loading leaves words outside the loaded range. -/
theorem load_ne (s : MachineState) (b n : Nat) (bs : List (BitVec 8)) (a : Word) (hl : bs.length = n) (hb : b + n + 8 < 2 ^ 64)
    (h : a.toNat < b ∨ b + n ≤ a.toNat) : (s.writeBytesAsWords (BitVec.ofNat 64 b) bs).getMem a = s.getMem a :=
  getMem_writeBytesAsWords_ne _ _ _ _ fun k hk he => by
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at this
    omega

/-- Words of a loaded list. -/
theorem load_word (bs : List (BitVec 8)) : ∀ (i b : Nat) (s : MachineState), b + bs.length + 16 < 2 ^ 64 → 8 * i < bs.length →
    (s.writeBytesAsWords (BitVec.ofNat 64 b) bs).getMem (BitVec.ofNat 64 (b + 8 * i)) = bytesToWordLE ((bs.drop (8 * i)).take 8) := by
  induction bs using WellFounded.induction (measure List.length).wf with
  | h bs ih =>
    intro i b s hb hi
    cases bs with
    | nil => cases hi
    | cons x xs =>
      rw [MachineState.writeBytesAsWords, show BitVec.ofNat 64 b + 8 = BitVec.ofNat 64 (b + 8) from (bv_ofNat_add b 8)]
      have hd : ((x :: xs).drop 8).length = (x :: xs).length - 8 := List.length_drop
      rcases i with _ | i
      · rw [load_ne _ (b + 8) _ _ _ rfl (by simp only [List.length_cons] at *; omega) (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          Nat.mul_zero, Nat.add_zero, MachineState.getMem_setMem_eq, List.drop_zero]
      · have h := ih ((x :: xs).drop 8) (show ((x :: xs).drop 8).length < (x :: xs).length by rw [hd]; simp only [List.length_cons]; omega) i (b + 8) (s.setMem (BitVec.ofNat 64 b) (bytesToWordLE ((x :: xs).take 8)))
          (by rw [hd]; simp only [List.length_cons] at *; omega) (by rw [hd]; omega)
        rw [List.drop_drop, show b + 8 + 8 * i = b + 8 * (i + 1) by omega, show 8 + 8 * i = 8 * (i + 1) by omega] at h
        exact h

/-- Words of a loaded input. -/
theorem load_bytes {n : Nat} (s : MachineState) (b : Nat) (v : Bytes n) (h8 : b % 8 = 0) (hb : b + n + 8 < 2 ^ 64) (k : Nat) (hk : 8 * k + 8 ≤ n) :
    (s.writeBytesAsWords (BitVec.ofNat 64 b) (bytes v)).getMem (BitVec.ofNat 64 (b + 8 * k)) = v.extractLsb' (64 * k) 64 := by
  have e : (BitVec.ofNat 64 b).toNat = b := bv_ofNat_toNat_of_lt (by omega)
  rw [← bv_ofNat_add]
  exact getMem_of_getByte _ _ v (by rw [e]; exact h8) (by rw [e]; omega)
    (getByte_writeBytesAsWords_bytes s _ v (by rw [e]; exact h8) (by rw [e]; omega)) k hk

theorem load_readBuffer {n : Nat} (s : MachineState) (b : Nat) (v : Bytes n) (h8 : b % 8 = 0) (hb : b + n + 8 < 2 ^ 64) :
    readBuffer (s.writeBytesAsWords (BitVec.ofNat 64 b) (bytes v)) b n = v := by
  have e : (BitVec.ofNat 64 b).toNat = b := bv_ofNat_toNat_of_lt (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD _ _ _ _ hi, ← bv_ofNat_add, getByte_writeBytesAsWords_bytes s _ v (by rw [e]; exact h8) (by rw [e]; omega) _ (by omega),
    BitVec.getLsbD_extractLsb']
  simp only [show i % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega]

theorem ro_len : roBytes.length = 509 := by decide +kernel
/-- Where the image data of sign and verify is loaded (their `dataBase`). -/
abbrev LEB_LO : Nat := 0xfffe00
theorem kro_len : kroBytes.length = 122 := by decide +kernel
theorem kro_words : ∀ i < 16, bytesToWordLE ((kroBytes.drop (8 * i)).take 8) = roWords.getD (48 + i) 0 := by decide +kernel
theorem len_bytes {n : Nat} (v : Bytes n) : (bytes v).length = n := by simp [bytes]

/-- The machine with the data section loaded at `b`. -/
abbrev dataSt (b : Nat) (bs : List (BitVec 8)) : MachineState := initialMachine.writeBytesAsWords (BitVec.ofNat 64 b) bs

theorem keygen_fold (sk : SecretKey) : initialState submission .keygen sk =
    ((dataSt KG_SP kroBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP) := by
  have h : initialState submission .keygen sk =
    ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) kroBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen]

theorem sign_fold (sk : SecretKey) (msg : Message) : initialState submission .sign (sk, msg) =
    (((dataSt LEB_LO roBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 LEB_LO) := by
  have h : initialState submission .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) roBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase signImage)) := rfl
  rw [h, dataBase_sign]

theorem verify_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState submission .verify (msg, pk, sig) =
    ((((dataSt LEB_LO roBytes).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 LEB_LO) := by
  have h : initialState submission .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) roBytes).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

theorem data_zero (b n : Nat) (bs : List (BitVec 8)) (a : Word) (hl : bs.length = n) (hb : b + n + 8 < 2 ^ 64) (h : a.toNat < b) :
    (dataSt b bs).getMem a = 0 := (load_ne _ b n bs a hl hb (.inl h)).trans rfl

/-- The image data: the table as a stream (`Rodec.lean`). -/
def LebAt (s : MachineState) : Prop := ∀ i < 509, s.getByte (BitVec.ofNat 64 (LEB_LO + i)) = roBytes.getD i 0#8

theorem leb_at : LebAt (dataSt LEB_LO roBytes) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 LEB_LO) roBytes (by decide) (by rw [ro_len]; decide) i (by rw [ro_len]; exact hi)
  rw [bv_ofNat_add] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ro_len]; exact hi), Option.getD_some]

theorem LebAt.keep {s t : MachineState} (h : LebAt s) (e : ∀ a : Word, LEB_LO ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [e]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold LEB_LO; omega)]; unfold LEB_LO; omega

theorem seed_lo (sk : SecretKey) : sk.extractLsb' 128 64 = (skSeedOf sk).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show i < 128 by omega]
theorem seed_hi (sk : SecretKey) : sk.extractLsb' 192 64 = (skSeedOf sk).extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]
theorem prf_lo (sk : SecretKey) : sk.extractLsb' 0 64 = (skPrfOf sk).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show i < 128 by omega]
theorem prf_hi (sk : SecretKey) : sk.extractLsb' 64 64 = (skPrfOf sk).extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show 64 + i < 128 by omega]

end ShrincsGolfCandidate.S2795.Machine.RodInit
