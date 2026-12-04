import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeBlocks
namespace ShrincsGolfCandidate.Sparse2928.SignDecodeRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon SignDecodeBlocks
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
private def b (w : Word) (i : Nat) := LoadKind.bu.fromWord w i
private def low (w : Word) : Word :=
  (((((b w 7 <<< 16 ||| b w 6 <<< 8 ||| b w 5) <<< 16 ||| (b w 4 <<< 8 ||| b w 3))
     <<< 16 ||| (b w 2 <<< 8 ||| b w 1)) <<< 8) ||| b w 0)
private def high (w : Word) : Word :=
  ((((b w 7 <<< 16 ||| b w 6 <<< 8 ||| b w 5) <<< 32 |||
    (b w 4 <<< 24 ||| b w 3 <<< 16 ||| b w 2 <<< 8) ||| b w 1) <<< 8) ||| b w 0)
private theorem low_id (w : Word) : low w = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have which : (0 ≤ i ∧ i<8) ∨ (8 ≤ i ∧ i<16) ∨ (16 ≤ i ∧ i<24) ∨ (24 ≤ i ∧ i<32) ∨ (32 ≤ i ∧ i<40) ∨ (40 ≤ i ∧ i<48) ∨ (48 ≤ i ∧ i<56) ∨ (56 ≤ i ∧ i<64) := by omega
  rcases which with ⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩
  all_goals simp (disch:=omega) only [low,b,LoadKind.fromWord,extractByte,BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.truncate,
    BitVec.zeroExtend,Nat.reduceMul,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,
    decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,
    Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega)

private theorem high_id (w : Word) : high w = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have which : (0 ≤ i ∧ i<8) ∨ (8 ≤ i ∧ i<16) ∨ (16 ≤ i ∧ i<24) ∨ (24 ≤ i ∧ i<32) ∨ (32 ≤ i ∧ i<40) ∨ (40 ≤ i ∧ i<48) ∨ (48 ≤ i ∧ i<56) ∨ (56 ≤ i ∧ i<64) := by omega
  rcases which with ⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩
  all_goals simp (disch:=omega) only [high,b,LoadKind.fromWord,extractByte,BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.truncate,
    BitVec.zeroExtend,Nat.reduceMul,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,
    decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,
    Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega)

structure Registers (s t : MachineState) : Prop where
  pc : t.pc = 0x11bc
  stack : t.getReg .x2 = 0xffde70
  d0 : t.getMem 0xffde78=s.getMem 0xffdf78
  d1 : t.getMem 0xffde80=s.getMem 0xffdf80
  d2 : t.getMem 0xffde88=s.getMem 0xffdf88
  d3 : t.getMem 0xffde90=s.getMem 0xffdf90
  upper : t.getReg .x17=s.getMem 0xffdf90
  cmp : t.getReg .x6=s.getMem 0xfffdf0
  constant : ∀ i : Fin 3, t.getMem (BitVec.ofNat 64 (0xfffdf8+8*i.val))=s.getMem (BitVec.ofNat 64 (0xfffdf8+8*i.val))

theorem read (s : MachineState) : Registers s (loadDigest.res.toState s) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,rfl,?_⟩
  · exact low_id (s.getMem 0xffdf78)
  · exact low_id (s.getMem 0xffdf80)
  · exact low_id (s.getMem 0xffdf88)
  · exact high_id (s.getMem 0xffdf90)
  · exact high_id (s.getMem 0xffdf90)
  · intro i; fin_cases i <;> rfl
end ShrincsGolfCandidate.Sparse2928.SignDecodeRead
