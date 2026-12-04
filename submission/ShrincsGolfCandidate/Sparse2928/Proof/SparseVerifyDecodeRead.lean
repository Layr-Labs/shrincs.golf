import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeBlocks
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
  stack : t.getReg .x2 = 0xffea00
  d0 : t.getMem 0xffea08=s.getMem 0xffeae8
  d1 : t.getMem 0xffea10=s.getMem 0xffeaf0
  d2 : t.getMem 0xffea18=s.getMem 0xffeaf8
  d3 : t.getMem 0xffea20=s.getMem 0xffeb00
  upper : t.getReg .x17=s.getMem 0xffeb00
  cmp : t.getReg .x6=s.getMem 0xfffe00
  constant : ∀ i : Fin 3, t.getMem (BitVec.ofNat 64 (0xfffe08+8*i.val))=s.getMem (BitVec.ofNat 64 (0xfffe08+8*i.val))

theorem read (s : MachineState) : Registers s (loadDigest.res.toState s) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,rfl,?_⟩
  · exact low_id (s.getMem 0xffeae8)
  · exact low_id (s.getMem 0xffeaf0)
  · exact low_id (s.getMem 0xffeaf8)
  · exact high_id (s.getMem 0xffeb00)
  · exact high_id (s.getMem 0xffeb00)
  · intro i; fin_cases i <;> rfl
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeRead
