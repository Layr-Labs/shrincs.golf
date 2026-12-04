import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeRead
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeRouteBlocks
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeDivide
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeUpper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeBlocks VerifyDecodeRouteBlocks VerifyDecodeDivide
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
private def b (w : Word) (off : Nat) := LoadKind.bu.fromWord w off
private def lowP (w : Word) : Word :=
  ((((b w 7 <<< 16 ||| b w 6 <<< 8 ||| b w 5) <<< 16 ||| (b w 4 <<< 8 ||| b w 3))
     <<< 16 ||| (b w 2 <<< 8 ||| b w 1)) <<< 8)
private def top (w : Word) : Word := b w 7 <<< 16 ||| b w 6 <<< 8
private def highP (w : Word) : Word := ((top w ||| b w 5) <<< 32) ||| (b w 4 <<< 24 ||| b w 3 <<< 16 ||| b w 2 <<< 8)
private theorem lowP_read (w : Word) : (lowP w >>> 21)=w >>> 21 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have regions : (0 ≤ i+21 ∧ i+21 < 8) ∨ (8 ≤ i+21 ∧ i+21 < 16) ∨ (16 ≤ i+21 ∧ i+21 < 24) ∨ (24 ≤ i+21 ∧ i+21 < 32) ∨ (32 ≤ i+21 ∧ i+21 < 40) ∨ (40 ≤ i+21 ∧ i+21 < 48) ∨ (48 ≤ i+21 ∧ i+21 < 56) ∨ (56 ≤ i+21 ∧ i+21 < 64) ∨ 64 ≤ i+21 := by omega
  rcases regions with ⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|l
  all_goals simp (disch:=omega) only [lowP,top,b,LoadKind.fromWord,extractByte,BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.truncate,
    BitVec.zeroExtend,Nat.reduceMul,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,
    decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,
    Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega
private theorem top_read (w : Word) : (top w >>> 13)=w >>> 53 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have regions : (0 ≤ i+53 ∧ i+53 < 8) ∨ (8 ≤ i+53 ∧ i+53 < 16) ∨ (16 ≤ i+53 ∧ i+53 < 24) ∨ (24 ≤ i+53 ∧ i+53 < 32) ∨ (32 ≤ i+53 ∧ i+53 < 40) ∨ (40 ≤ i+53 ∧ i+53 < 48) ∨ (48 ≤ i+53 ∧ i+53 < 56) ∨ (56 ≤ i+53 ∧ i+53 < 64) ∨ 64 ≤ i+53 := by omega
  rcases regions with ⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|l
  all_goals simp (disch:=omega) only [top,top,b,LoadKind.fromWord,extractByte,BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.truncate,
    BitVec.zeroExtend,Nat.reduceMul,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,
    decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,
    Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega
private theorem highP_read (w : Word) : (highP w >>> 13)=w >>> 21 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have regions : (0 ≤ i+21 ∧ i+21 < 8) ∨ (8 ≤ i+21 ∧ i+21 < 16) ∨ (16 ≤ i+21 ∧ i+21 < 24) ∨ (24 ≤ i+21 ∧ i+21 < 32) ∨ (32 ≤ i+21 ∧ i+21 < 40) ∨ (40 ≤ i+21 ∧ i+21 < 48) ∨ (48 ≤ i+21 ∧ i+21 < 56) ∨ (56 ≤ i+21 ∧ i+21 < 64) ∨ 64 ≤ i+21 := by omega
  rcases regions with ⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|l
  all_goals simp (disch:=omega) only [highP,top,b,LoadKind.fromWord,extractByte,BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.truncate,
    BitVec.zeroExtend,Nat.reduceMul,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,
    decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,
    Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

structure Upper (u : MachineState) (a b c : Word) : Prop where
  x13 : u.getReg .x13 >>> 21 = a >>> 21
  x14 : u.getReg .x14 >>> 21 = b >>> 21
  x15 : u.getReg .x15 = b
  x17 : u.getReg .x17 = c
  x16 : u.getReg .x16 >>> 13 = c >>> 21
  x5 : u.getReg .x5 >>> 13 = c >>> 53

theorem raw (s : MachineState) : Upper (loadDigest.res.toState s) (s.getMem 0xffeaf0)
    (s.getMem 0xffeaf8) (s.getMem 0xffeb00) :=
  ⟨lowP_read (s.getMem 0xffeaf0),lowP_read (s.getMem 0xffeaf8),(VerifyDecodeRead.read s).d2,(VerifyDecodeRead.read s).upper,
    highP_read (s.getMem 0xffeb00),top_read (s.getMem 0xffeb00)⟩

theorem relocate {s t : MachineState} {a b c : Word} (u : Upper s a b c)
    (frame : ∀ r : Reg, r∉[.x6,.x7,.x10,.x28,.x29,.x30] → t.getReg r=s.getReg r) : Upper t a b c := by
  constructor
  · rw [frame .x13 (by decide)];exact u.x13
  · rw [frame .x14 (by decide)];exact u.x14
  · rw [frame .x15 (by decide)];exact u.x15
  · rw [frame .x17 (by decide)];exact u.x17
  · rw [frame .x16 (by decide)];exact u.x16
  · rw [frame .x5 (by decide)];exact u.x5

def doubles (a b : Word) := (b <<< 43) ||| (a >>> 21)
def expected (a b c : Word) : Lanes :=
  ⟨c>>>53,c>>>21,(doubles b c)>>>32,doubles b c,(doubles a b)>>>32,doubles a b⟩

theorem normalized (s : MachineState) (a b c : Word) (u : Upper s a b c) :
    input (initRank.res.toState (route.res.toState s))=expected a b c := by
  change Lanes.mk _ _ _ _ _ _=_
  change Lanes.mk ((s.getReg .x5) >>> (13:Nat)) ((s.getReg .x16) >>> (13:Nat))
    ((((s.getReg .x17) <<< (43:Nat)) ||| (s.getReg .x14 >>> (21:Nat))) >>> (32:Nat))
    (((s.getReg .x17) <<< (43:Nat)) ||| (s.getReg .x14 >>> (21:Nat)))
    ((((s.getReg .x15) <<< (43:Nat)) ||| (s.getReg .x13 >>> (21:Nat))) >>> (32:Nat))
    (((s.getReg .x15) <<< (43:Nat)) ||| (s.getReg .x13 >>> (21:Nat)))=_
  rw [u.x5,u.x16,u.x14,u.x13,u.x17,u.x15]
  rfl
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeUpper
