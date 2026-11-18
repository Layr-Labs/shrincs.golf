import ShrincsGolfCandidate.ShrincsWotsMessageDigits

/-! Arithmetic of the compiled WOTS checksum accumulator. -/
namespace ShrincsGolfCandidate.ShrincsWotsChecksum
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def step (c n : Word) : Word := ((c-n).setWidth 32).signExtend 64 + 30#64

theorem step_eq (c n : Nat) (hc : c ≤ 480) (hn : n ≤ 30) :
    step (BitVec.ofNat 64 c) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (c+30-n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [step, BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.msb_eq_decide,
    BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  norm_num
  split_ifs <;> omega

def checksum (nibbles : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => checksum nibbles n + 30 - nibbles n

def machineChecksum (nibbles : Nat → Nat) : Nat → Word
  | 0 => 0
  | n+1 => step (machineChecksum nibbles n) (BitVec.ofNat 64 (nibbles n))

theorem checksum_bound (f : Nat → Nat) (n : Nat) : checksum f n ≤ 30*n := by
  induction n with
  | zero => simp [checksum]
  | succ n ih => simp only [checksum]; omega

theorem machine_eq (f : Nat → Nat) (n : Nat) (hn : n ≤ 16)
    (hf : ∀ i, i < n → f i ≤ 30) :
    machineChecksum f n = BitVec.ofNat 64 (checksum f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [machineChecksum, ih (by omega) (by intro i hi; exact hf i (by omega))]
    exact step_eq _ _ (by have h := checksum_bound f n; omega) (hf n (by omega))

theorem checksum_max (f : Nat → Nat) : checksum f 16 ≤ 480 := checksum_bound f 16

end ShrincsGolfCandidate.ShrincsWotsChecksum
#print axioms ShrincsGolfCandidate.ShrincsWotsChecksum.machine_eq
