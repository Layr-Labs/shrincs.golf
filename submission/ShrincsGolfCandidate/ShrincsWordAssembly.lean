import ShrincsGolfCandidate.ShrincsRvBytes
/-! Reconstructing bitvectors and HASH inputs from aligned 64-bit words. -/
namespace ShrincsGolfCandidate.ShrincsWordAssembly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option maxHeartbeats 1000000

theorem words_of_nat (n x : Nat) :
    wordsToNat (List.ofFn (fun i : Fin n => BitVec.ofNat 64 (x / 2^(64*i.val)))) =
      x % 2^(64*n) := by
  induction n generalizing x with
  | zero =>
    change 0 = x % 1
    exact (Nat.mod_one x).symm
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [wordsToNat, Fin.val_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      BitVec.toNat_ofNat, Fin.val_succ]
    have tail : (List.ofFn (fun i : Fin n => BitVec.ofNat 64 (x / 2^(64*(i.val+1))))) =
        List.ofFn (fun i : Fin n => BitVec.ofNat 64 ((x / 2^64) / 2^(64*i.val))) := by
      congr 1
      funext i
      simp only [Nat.div_div_eq_div_mul, Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [Nat.mul_comm (2^(64*i.val)) (2^64)]
    rw [tail, ih]
    rw [show 64*(n+1) = 64+64*n by omega, Nat.pow_add, Nat.mod_mul]

theorem word_slices {n : Nat} (x : BitVec (64*n)) :
    BitVec.ofNat (64*n) (wordsToNat (List.ofFn (fun i : Fin n =>
      x.extractLsb' (64*i.val) 64))) = x := by
  simp only [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  rw [words_of_nat]
  simp

theorem readWords_ofFn (t : MachineState) (base n : Nat) :
    t.readWords (BitVec.ofNat 64 base) n =
      List.ofFn (fun i : Fin n => t.getMem (BitVec.ofNat 64 (base+8*i.val))) := by
  induction n generalizing base with
  | zero => simp
  | succ n ih =>
    rw [MachineState.readWords_succ, List.ofFn_succ]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    change t.readWords (BitVec.ofNat 64 base + BitVec.ofNat 64 8) n = _
    rw [← BitVec.ofNat_add, ih]
    congr 1
    funext i
    congr 2
    omega
end ShrincsGolfCandidate.ShrincsWordAssembly
#print axioms ShrincsGolfCandidate.ShrincsWordAssembly.word_slices
#print axioms ShrincsGolfCandidate.ShrincsWordAssembly.readWords_ofFn
