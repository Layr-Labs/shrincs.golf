/-
M.Ver.Input (VERIFY-M). The initial state of the verify program: the message, public key and signature
doublewords as the loader writes them, the zero memory between them, `sp`, the data table.
-/
import ShrincsGolfCandidate.BigRung.Image.Loaded

namespace ShrincsGolfCandidate.BigRung.M.Ver.Input

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

/-- The initial state of a verification run. -/
abbrev S0 (msg : Message) (pk : PublicKey) (sig : Bytes Spec.SIGNATURE_BYTES) : MachineState :=
  initialState Image.submission .verify (msg, pk, sig)

/-- A complete doubleword of a little-endian byte encoding (the reference's `encoded_word`). -/
theorem encoded_word {n : ℕ} (value : Bytes n) (k : ℕ) (hk : 8 * k + 8 ≤ n) :
    bytesToWordLE (((bytes value).drop (8 * k)).take 8) = value.extractLsb' (64 * k) 64 := by
  simp (disch := omega) [bytesToWordLE, bytes, List.getElem?_range]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp (disch := omega) [Nat.mul_add, Nat.add_assoc]
  all_goals (congr 1; omega)

theorem length_bytes {n : ℕ} (v : Bytes n) : (bytes v).length = n := by simp [bytes]

theorem S0_eq (msg : Message) (pk : PublicKey) (sig : Bytes Spec.SIGNATURE_BYTES) :
    S0 msg pk sig = ((((Riscv.initialMachine.writeBytesAsWords
      (BitVec.ofNat 64 (Riscv.dataBase (Image.submission.image .verify))) (Image.submission.image .verify).data
      ).writeBytesAsWords (BitVec.ofNat 64 0) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 64) (bytes pk)
      ).writeBytesAsWords (BitVec.ofNat 64 2048) (bytes sig)).setReg .x2
        (BitVec.ofNat 64 (Riscv.dataBase (Image.submission.image .verify))) := rfl

theorem hsig : Spec.SIGNATURE_BYTES = 3312 := rfl

theorem mem_sig (msg : Message) (pk : PublicKey) (sig : Bytes Spec.SIGNATURE_BYTES) (k : ℕ) (hk : k < 414) :
    (S0 msg pk sig).getMem (BitVec.ofNat 64 (2048 + 8 * k)) = sig.extractLsb' (64 * k) 64 := by
  rw [S0_eq, Image.getMem_setReg, (Image.wbw_getMem _ _ 2048 (by rw [length_bytes, hsig]; norm_num)).1 k
    (by rw [length_bytes, hsig]; omega)]
  exact encoded_word sig k (by rw [hsig]; omega)

theorem mem_pk (msg : Message) (pk : PublicKey) (sig : Bytes Spec.SIGNATURE_BYTES) (k : ℕ) (hk : k < 2) :
    (S0 msg pk sig).getMem (BitVec.ofNat 64 (64 + 8 * k)) = pk.extractLsb' (64 * k) 64 := by
  rw [S0_eq, Image.getMem_setReg, Image.wbw_frame _ 2048 _ (by rw [length_bytes, hsig]; norm_num) _
    (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
    (Image.wbw_getMem _ _ 64 (by rw [length_bytes]; norm_num)).1 k (by rw [length_bytes]; omega)]
  exact encoded_word pk k (by omega)

theorem mem_msg (msg : Message) (pk : PublicKey) (sig : Bytes Spec.SIGNATURE_BYTES) (k : ℕ) (hk : k < 4) :
    (S0 msg pk sig).getMem (BitVec.ofNat 64 (8 * k)) = msg.extractLsb' (64 * k) 64 := by
  have h0 : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (0 + 8 * k) := by rw [Nat.zero_add]
  rw [S0_eq, Image.getMem_setReg, Image.wbw_frame _ 2048 _ (by rw [length_bytes, hsig]; norm_num) _
    (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
    Image.wbw_frame _ 64 _ (by rw [length_bytes]; norm_num) _
    (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), h0,
    (Image.wbw_getMem _ _ 0 (by rw [length_bytes]; norm_num)).1 k (by rw [length_bytes]; omega)]
  exact encoded_word msg k (by omega)

/-- Memory between the inputs (the work buffers, below the signature) starts at zero. -/
theorem mem_zero (msg : Message) (pk : PublicKey) (sig : Bytes Spec.SIGNATURE_BYTES) (a : Word)
    (ha : 80 ≤ a.toNat) (hb : a.toNat < 2048) : (S0 msg pk sig).getMem a = 0 := by
  have hD : Riscv.dataBase (Image.submission.image .verify) = Rv.DATA.base + 800 := Image.dataBase_image .verify (by decide)
  rw [S0_eq, Image.getMem_setReg, Image.wbw_frame _ 2048 _ (by rw [length_bytes, hsig]; norm_num) _ (Or.inl hb),
    Image.wbw_frame _ 64 _ (by rw [length_bytes]; norm_num) _ (Or.inr (by rw [length_bytes]; omega)),
    Image.wbw_frame _ 0 _ (by rw [length_bytes]; norm_num) _ (Or.inr (by rw [length_bytes]; omega)), hD,
    Image.wbw_frame _ _ _ (by rw [show (Image.submission.image .verify).data = Image.tailBytes from Image.image_data .verify (by decide),
      Image.tailBytes_length]; simp only [Rv.DATA]; norm_num) _
      (Or.inl (by simp only [Rv.DATA]; omega))]
  rfl

end ShrincsGolfCandidate.BigRung.M.Ver.Input
