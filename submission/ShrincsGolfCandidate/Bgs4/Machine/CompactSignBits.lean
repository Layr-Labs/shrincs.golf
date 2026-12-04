import ShrincsGolfCandidate.Bgs4.Scan.Codec
import ShrincsGolfCandidate.Bgs4.Machine.CompactSignModel
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
private theorem low_high (f a b c d r : Word) :
    (high c d r ++ low f a b c).extractLsb' 0 104 =
    (((((r.extractLsb' 0 11 ++ d.extractLsb' 2 18) ++ c.extractLsb' 2 16) ++ b.extractLsb' 2 17)
      ++ a.extractLsb' 2 17) ++ f.extractLsb' 0 25) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have parts : i < 25 ∨ (25 ≤ i ∧ i < 42) ∨ (42 ≤ i ∧ i < 59) ∨ (59 ≤ i ∧ i < 64) ∨
      (64 ≤ i ∧ i < 75) ∨ (75 ≤ i ∧ i < 93) ∨ (93 ≤ i ∧ i < 104) := by omega
  rcases parts with h | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  all_goals simp (disch:=omega) only [high,low,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,
    BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge,
    decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,
    Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

private theorem extract_word (x k w : Nat) (hw : k+w≤64) :
    (BitVec.ofNat 64 x).extractLsb' k w = BitVec.ofNat w (x/2^k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_ofNat,hi,show k+i<64 by omega,
    decide_true,Bool.true_and,Nat.testBit_div_two_pow]
  congr 1; omega

/-- The two machine words, read as 104 bits, are the S=2996 suffix `ScanWire.tail` of the counter
    `f` and the bases `a/4 .. d/4`; `r` is the colex rank of the counters' high quotients. -/
theorem merged (f a b c d r : Nat) (hr : r=CompactColex.rank (CompactColex.bars (CompactWire.high a b c d))) :
    (high (BitVec.ofNat 64 c) (BitVec.ofNat 64 d) (BitVec.ofNat 64 r) ++
      low (BitVec.ofNat 64 f) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (BitVec.ofNat 64 c)).extractLsb' 0 104
      = ScanWire.tail f (a/4) (b/4) (c/4) (d/4) := by
  rw [low_high]
  simp (disch:=decide) only [extract_word,Nat.pow_zero,Nat.div_one]
  rw [ScanWire.tail,ScanWire.high_div4,←hr]
  rfl
end ShrincsGolfCandidate.Bgs4.Machine.CompactSign
#print axioms ShrincsGolfCandidate.Bgs4.Machine.CompactSign.merged
