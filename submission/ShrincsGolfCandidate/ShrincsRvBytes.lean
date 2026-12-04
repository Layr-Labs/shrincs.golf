import ShrincsGolfCandidate.ShrincsRv

/-!
# Raw HASH input as aligned words

Adapted from the checked `Rv_Hash` section of `Merge028.lean` to the current
contract's Finset-based `readBuffer`. This theorem equates the actual bytes
read by HASH with the aligned memory words used by symbolic execution.
-/

section

namespace ShrincsGolfCandidate.ShrincsRv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
def wordsToNat : List Word → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * wordsToNat ws
def queryOfWords (n : Nat) (ws : List Word) : Query := ⟨n, BitVec.ofNat _ (wordsToNat ws)⟩
theorem wordsToNat_append_single (l : List Word) (w : Word) :
    wordsToNat (l ++ [w]) = wordsToNat l + 2 ^ (64 * l.length) * w.toNat := by
  induction l with
  | nil => simp [wordsToNat]
  | cons x xs ih =>
    simp only [List.cons_append, wordsToNat, ih, List.length_cons]
    rw [show 64 * (xs.length + 1) = 64 + 64 * xs.length by ring, Nat.pow_add]
    ring
theorem readWords_succ_last (t : MachineState) (base : Word) (m : Nat) :
    t.readWords base (m + 1) = t.readWords base m ++ [t.getMem (base + BitVec.ofNat 64 (8 * m))] := by
  induction m generalizing base with
  | zero => simp
  | succ m ih =>
    rw [MachineState.readWords_succ, ih (base + 8), MachineState.readWords_succ]
    simp only [List.cons_append, List.cons.injEq, List.append_cancel_left_eq, List.cons.injEq,
      and_true, true_and]
    congr 1
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl]
    omega
theorem readWords_length (t : MachineState) (base : Word) (m : Nat) :
    (t.readWords base m).length = m := by
  induction m generalizing base with
  | zero => rfl
  | succ m ih => simp [ih]
private theorem ofNat_toNat_add (address : Word) (i : Nat) :
    BitVec.ofNat 64 (address.toNat + i) = address + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
private theorem extractByte_toNat (w : Word) (b : Nat) :
    (extractByte w b).toNat = w.toNat / 2 ^ (8 * b) % 256 := by
  unfold extractByte
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mul_comm b 8]
private theorem word_bytes (x : Nat) (hx : x < 2 ^ 64) :
    x / 2 ^ (8 * 0) % 256 * 2 ^ (8 * 0) + x / 2 ^ (8 * 1) % 256 * 2 ^ (8 * 1) +
      x / 2 ^ (8 * 2) % 256 * 2 ^ (8 * 2) + x / 2 ^ (8 * 3) % 256 * 2 ^ (8 * 3) +
      x / 2 ^ (8 * 4) % 256 * 2 ^ (8 * 4) + x / 2 ^ (8 * 5) % 256 * 2 ^ (8 * 5) +
      x / 2 ^ (8 * 6) % 256 * 2 ^ (8 * 6) + x / 2 ^ (8 * 7) % 256 * 2 ^ (8 * 7) = x := by
  simp only [Nat.reducePow, Nat.reduceMul]
  omega
private theorem getByte_aligned (t : MachineState) (src : Word) (hal : src.toNat % 8 = 0)
    (m b : Nat) (hb : b < 8) (hi : 8 * m + b < 2 ^ 64) :
    t.getByte (src + BitVec.ofNat 64 (8 * m + b)) =
      extractByte (t.getMem (src + BitVec.ofNat 64 (8 * m))) b := by
  unfold MachineState.getByte
  obtain ⟨h1, h2⟩ := aligned_add src (BitVec.ofNat 64 (8 * m + b)) hal
  rw [h1, h2, byteOffset_eq]
  have hlt : (BitVec.ofNat 64 (8 * m + b)).toNat = 8 * m + b := by
    simp only [BitVec.toNat_ofNat]; omega
  congr 2
  · congr 1
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hlt]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [hlt]; omega
private theorem byte_term (t : MachineState) (src : Word) (hal : src.toNat % 8 = 0)
    (m b i : Nat) (hb : b < 8) (hi : i = 8 * m + b) (hlt : i < 2 ^ 64) :
    (t.getByte (src + BitVec.ofNat 64 i)).toNat * 2 ^ (8 * i) =
      2 ^ (64 * m) * ((t.getMem (src + BitVec.ofNat 64 (8 * m))).toNat / 2 ^ (8 * b) % 256 *
        2 ^ (8 * b)) := by
  subst hi
  rw [getByte_aligned t src hal m b hb hlt, extractByte_toNat,
    show 8 * (8 * m + b) = 64 * m + 8 * b by ring, Nat.pow_add]
  ring
theorem readBuffer_eq_words (t : MachineState) (src : Word) (count : Nat)
    (hal : src.toNat % 8 = 0) (hcount : 8 * count < 2 ^ 64) :
    readBuffer t src.toNat (8 * count) =
      BitVec.ofNat (8 * (8 * count)) (wordsToNat (t.readWords src count)) := by
  have key : ∀ m, 8 * m ≤ 8 * count →
      (∑ i ∈ Finset.range (8 * m),
        (t.getByte (src + BitVec.ofNat 64 i)).toNat * 2 ^ (8 * i)) =
        wordsToNat (t.readWords src m) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [show 8 * (m + 1) = 8 * m + 7 + 1 by omega]
      simp only [Finset.sum_range_succ]
      rw [ih (by omega), readWords_succ_last, wordsToNat_append_single, readWords_length,
        byte_term t src hal m 0 (8 * m) (by omega) (by omega) (by omega),
        byte_term t src hal m 1 (8 * m + 1) (by omega) (by omega) (by omega),
        byte_term t src hal m 2 (8 * m + 2) (by omega) (by omega) (by omega),
        byte_term t src hal m 3 (8 * m + 3) (by omega) (by omega) (by omega),
        byte_term t src hal m 4 (8 * m + 4) (by omega) (by omega) (by omega),
        byte_term t src hal m 5 (8 * m + 5) (by omega) (by omega) (by omega),
        byte_term t src hal m 6 (8 * m + 6) (by omega) (by omega) (by omega),
        byte_term t src hal m 7 (8 * m + 6 + 1) (by omega) (by omega) (by omega)]
      generalize (t.getMem (src + BitVec.ofNat 64 (8 * m))) = w
      conv_rhs => rw [← word_bytes w.toNat w.isLt]
      ring
  unfold readBuffer
  simp only [ofNat_toNat_add]
  rw [key count (by omega)]

theorem hashInput_eq_words (t : MachineState) (n : Nat)
    (h11 : t.getReg .x11 = BitVec.ofNat 64 (64 * (n + 1))) (hn : 64 * (n + 1) < 2 ^ 64)
    (h10 : (t.getReg .x10).toNat % 8 = 0) :
    hashInput t = queryOfWords n (t.readWords (t.getReg .x10) (8 * (n + 1))) := by
  have hN : (t.getReg .x11).toNat / 64 - 1 = n := by
    rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
  have key := readBuffer_eq_words t (t.getReg .x10) (8 * (n + 1)) h10 (by omega)
  rw [show 8 * (8 * (n + 1)) = 64 * (n + 1) by ring] at key
  unfold hashInput queryOfWords
  generalize (t.getReg .x11).toNat / 64 - 1 = N at hN ⊢
  subst hN
  dsimp only
  rw [key]
end ShrincsGolfCandidate.ShrincsRv
end

#print axioms ShrincsGolfCandidate.ShrincsRv.hashInput_eq_words
