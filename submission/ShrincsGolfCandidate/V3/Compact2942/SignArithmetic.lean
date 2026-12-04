import ShrincsGolfCandidate.V3.Compact2942.SignArithModel
namespace ShrincsGolfCandidate.V3.Compact2942.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def raw (a b c d : Word) : Counters.Raw := ⟨a.toNat, b.toNat, c.toNat, d.toNat⟩

private theorem hNat (a : Word) {k : Nat} (pk : 0 < k) (sk : k < 2 ^ 64) :
    hi a (BitVec.ofNat 64 k) = BitVec.ofNat 64 (a.toNat / (8192 * k)) := by
  have ne : (BitVec.ofNat 64 k == 0#64) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    have en := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sk] at en
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [hi, rv64_divu, ne, Bool.false_eq_true, if_false, BitVec.toNat_udiv, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt sk, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  exact (Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt a.isLt)).symm

private theorem h3Nat (a : Word) {k : Nat} (pk : 0 < k) (sk : k < 2 ^ 64) :
    hi3 a (BitVec.ofNat 64 k) = BitVec.ofNat 64 (a.toNat / (16384 * k)) := by
  have ne : (BitVec.ofNat 64 k == 0#64) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    have en := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sk] at en
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [hi3, rv64_divu, ne, Bool.false_eq_true, if_false, BitVec.toNat_udiv, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt sk, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  exact (Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt a.isLt)).symm

private theorem mNat (a : Word) {k : Nat} (pk : 0 < k) (sk : k < 2 ^ 64) :
    mid a (BitVec.ofNat 64 k) = BitVec.ofNat 64 ((a.toNat / 8192) % k) := by
  have ne : (BitVec.ofNat 64 k == 0#64) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    have en := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sk] at en
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [mid, rv64_remu, ne, Bool.false_eq_true, if_false, BitVec.toNat_umod, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt sk, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt ((Nat.mod_lt _ pk).trans sk)).symm

private theorem m3Nat (a : Word) {k : Nat} (pk : 0 < k) (sk : k < 2 ^ 64) :
    mid3 a (BitVec.ofNat 64 k) = BitVec.ofNat 64 ((a.toNat / 16384) % k) := by
  have ne : (BitVec.ofNat 64 k == 0#64) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    have en := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sk] at en
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [mid3, rv64_remu, ne, Bool.false_eq_true, if_false, BitVec.toNat_umod, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt sk, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt ((Nat.mod_lt _ pk).trans sk)).symm

private theorem ses (a : Word) :
    hi a 50 = BitVec.ofNat 64 (a.toNat / 409600) ∧ hi a 53 = BitVec.ofNat 64 (a.toNat / 434176) ∧
    hi a 58 = BitVec.ofNat 64 (a.toNat / 475136) ∧ hi3 a 19 = BitVec.ofNat 64 (a.toNat / 311296) :=
  ⟨hNat (k := 50) a (by decide) (by decide), hNat (k := 53) a (by decide) (by decide),
   hNat (k := 58) a (by decide) (by decide), h3Nat (k := 19) a (by decide) (by decide)⟩

private theorem total (a b c d : Word) : sum a b c d = BitVec.ofNat 64
    (a.toNat / 409600 + b.toNat / 434176 + c.toNat / 475136 + d.toNat / 311296) := by
  simp only [sum, (ses a).1, (ses b).2.1, (ses c).2.2.1, (ses d).2.2.2, BitVec.ofNat_add_ofNat]

theorem guard_ok (a b c d : Word) : BitVec.ult 15 (sum a b c d) =
    decide (¬ Counters.packable (raw a b c d)) := by
  change decide (15 < (sum a b c d).toNat) = _
  rw [total, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; omega)]
  apply decide_eq_decide.mpr
  simp only [Counters.packable, Counters.highs, Colex.Fits, Colex.bars, raw, List.sum_cons, List.sum_nil]
  omega

private theorem choose : ∀ x : Fin 16,
    two (BitVec.ofNat 64 x.val) = BitVec.ofNat 64 ((x.val + 1).choose 2) ∧
    three (BitVec.ofNat 64 x.val) = BitVec.ofNat 64 ((x.val + 2).choose 3) ∧
    four (BitVec.ofNat 64 x.val) = BitVec.ofNat 64 ((x.val + 3).choose 4) := by decide +kernel

theorem mixed_eq (a b c d : Word) (ok : Counters.packable (raw a b c d)) :
    mixed a b c d = BitVec.ofNat 64 (Counters.word (raw a b c d)) := by
  simp only [Counters.packable, Counters.highs, Colex.Fits, Colex.bars, raw, List.sum_cons, List.sum_nil] at ok
  have b2 := (choose ⟨a.toNat / 409600 + b.toNat / 434176, by omega⟩).1
  have b3 := (choose ⟨a.toNat / 409600 + b.toNat / 434176 + c.toNat / 475136, by omega⟩).2.1
  have b4 := (choose ⟨a.toNat / 409600 + b.toNat / 434176 + c.toNat / 475136 + d.toNat / 311296, by omega⟩).2.2
  dsimp only at b2 b3 b4
  unfold mixed
  simp only [(ses a).1, (ses b).2.1, (ses c).2.2.1, (ses d).2.2.2, BitVec.ofNat_add_ofNat, b2, b3, b4]
  simp only [
    mNat (k := 50) a (by decide) (by decide), mNat (k := 53) b (by decide) (by decide),
    mNat (k := 58) c (by decide) (by decide), m3Nat (k := 19) d (by decide) (by decide),
    show (19 : Word) = BitVec.ofNat 64 19 from rfl, show (58 : Word) = BitVec.ofNat 64 58 from rfl,
    show (53 : Word) = BitVec.ofNat 64 53 from rfl, show (50 : Word) = BitVec.ofNat 64 50 from rfl,
    BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, Counters.word, Colex.rank_formula, Counters.highs, raw]
  congr 1
  simp only [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
end ShrincsGolfCandidate.V3.Compact2942.SignMachine
