import ShrincsGolfCandidate.Bgs4.CompactWire
import ShrincsGolfCandidate.Bgs4.Machine.CompactSignModel
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
private theorem low_high (f a b c d r : Word) :
    (high c d r ++ low f a b c).extractLsb' 0 112 =
    (((((r.extractLsb' 0 11 ++ d.extractLsb' 0 20) ++ c.extractLsb' 0 18) ++ b.extractLsb' 0 19)
      ++ a.extractLsb' 0 19) ++ f.extractLsb' 0 25) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have parts : i < 25 ∨ (25 ≤ i ∧ i < 44) ∨ (44 ≤ i ∧ i < 63) ∨ (63 ≤ i ∧ i < 64) ∨
      (64 ≤ i ∧ i < 81) ∨ (81 ≤ i ∧ i < 101) ∨ (101 ≤ i ∧ i < 112) := by omega
  rcases parts with h | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  all_goals simp (disch:=omega) only [high,low,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,
    BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge,
    decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,
    Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

private theorem extract_word (x w : Nat) (hw : w≤64) :
    (BitVec.ofNat 64 x).extractLsb' 0 w = BitVec.ofNat w x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_ofNat,hi,show i<64 by omega,
    Nat.zero_add,decide_true,Bool.true_and]

theorem merged (f a b c d r : Nat) (hr : r=CompactColex.rank (CompactColex.bars (CompactWire.high a b c d))) :
    (high (BitVec.ofNat 64 c) (BitVec.ofNat 64 d) (BitVec.ofNat 64 r) ++
      low (BitVec.ofNat 64 f) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (BitVec.ofNat 64 c)).extractLsb' 0 112
      = CompactWire.tail f a b c d := by
  rw [low_high]
  simp (disch:=decide) only [extract_word]
  subst r
  rfl
end ShrincsGolfCandidate.Bgs4.Machine.CompactSign
#print axioms ShrincsGolfCandidate.Bgs4.Machine.CompactSign.merged
