import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeUpper
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeIndex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeBlocks VerifyDecodeRouteBlocks VerifyDecodeDivide VerifyDecodeUpper
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private def source (x : BitVec 256) : Lanes := expected (x.extractLsb' 64 64) (x.extractLsb' 128 64) (x.extractLsb' 192 64)
private theorem limb0 (x : BitVec 256) : ((source x).w0).setWidth 32 = x.extractLsb' 85 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have r : i<11 ∨ 11 ≤ i:=by omega
  rcases r with h|h
  all_goals simp (disch:=omega) only [source,expected,doubles,BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge,
    decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_or,Bool.or_false,
    decide_eq_true_eq,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega)
private theorem limb1 (x : BitVec 256) : ((source x).w1).setWidth 32 = x.extractLsb' 117 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have r : i<11 ∨ 11 ≤ i:=by omega
  rcases r with h|h
  all_goals simp (disch:=omega) only [source,expected,doubles,BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge,
    decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_or,Bool.or_false,
    decide_eq_true_eq,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega)
private theorem limb2 (x : BitVec 256) : ((source x).w2).setWidth 32 = x.extractLsb' 149 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have r : i<11 ∨ 11 ≤ i:=by omega
  rcases r with h|h
  all_goals simp (disch:=omega) only [source,expected,doubles,BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge,
    decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_or,Bool.or_false,
    decide_eq_true_eq,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega)
private theorem limb3 (x : BitVec 256) : ((source x).w3).setWidth 32 = x.extractLsb' 181 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have r : i<11 ∨ 11 ≤ i:=by omega
  rcases r with h|h
  all_goals simp (disch:=omega) only [source,expected,doubles,BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge,
    decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_or,Bool.or_false,
    decide_eq_true_eq,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega)
private theorem limb4 (x : BitVec 256) : ((source x).w4).setWidth 32 = x.extractLsb' 213 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have r : i<11 ∨ 11 ≤ i:=by omega
  rcases r with h|h
  all_goals simp (disch:=omega) only [source,expected,doubles,BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge,
    decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_or,Bool.or_false,
    decide_eq_true_eq,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega)
private theorem limb5 (x : BitVec 256) : ((source x).w5).setWidth 32 = x.extractLsb' 245 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have r : i<11 ∨ 11 ≤ i:=by omega
  rcases r with h|h
  all_goals simp (disch:=omega) only [source,expected,doubles,BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge,
    decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_or,Bool.or_false,
    decide_eq_true_eq,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega)

private theorem numeric (x : BitVec 256) {w : Word} {k : Nat} (e : w.setWidth 32=x.extractLsb' k 32) :
    lane w=x.toNat/2^k%2^32 := by
  have h:=congrArg BitVec.toNat e
  simpa only [lane,BitVec.toNat_setWidth,BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow] using h

theorem value (s : MachineState) (x : BitVec 256)
    (u : Upper s (x.extractLsb' 64 64) (x.extractLsb' 128 64) (x.extractLsb' 192 64)) :
    num (input (initRank.res.toState (route.res.toState s)))=x.toNat/2^85 := by
  rw [normalized _ _ _ _ u]
  change num (source x)=_
  unfold num
  rw [numeric x (limb0 x),numeric x (limb1 x),numeric x (limb2 x),numeric x (limb3 x),numeric x (limb4 x),numeric x (limb5 x)]
  have h:=x.isLt
  dsimp [VerifyDecodeDivWord.B]
  omega

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeIndex
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeIndex.value
