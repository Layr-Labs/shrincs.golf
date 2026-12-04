import ShrincsGolfCandidate.V3.Compact2943.SignArithModel
import ShrincsGolfCandidate.V3.Compact2943.Wire
namespace ShrincsGolfCandidate.V3.Compact2943.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def w0 (a : BitVec 21) (b : BitVec 20) (c d : BitVec 22) : Word :=
  a.setWidth 64 ||| (b.setWidth 64 <<< 21) ||| (c.setWidth 64 <<< 41) ||| (d.setWidth 64 <<< 63)
def w1 (d : BitVec 22) (e : BitVec 55) : Word := (d.setWidth 64 >>> 1) ||| (e.setWidth 64 <<< 21)
def w2 (e : BitVec 55) (f : BitVec 25) (a b c : Word) : Word :=
  (e.setWidth 64 >>> 43) ||| ((f.setWidth 64 >>> 3) <<< 12) ||| (low a <<< 34) ||| (low b <<< 47) ||| (low c <<< 60)
def w3 (c d m : Word) : Word := (low c >>> 4) ||| (low d <<< 9) ||| (m <<< 22)

def tail (p : Wire.ShortParts) : BitVec 248 :=
  ((((((((p.counters.mixed ++ p.counters.l3) ++ p.counters.l2) ++ p.counters.l1) ++ p.counters.l0) ++ p.group) ++ p.bgs) ++ p.w13) ++ p.w02)

theorem wireAppend (p : Wire.ShortParts) : Wire.compactView.symm p = tail p ++ p.lowNodes := rfl

theorem merge_words (t0 : BitVec 21) (t2 : BitVec 20) (t1 t3 : BitVec 22) (ft : BitVec 55)
    (f : BitVec 25) (a b c d m : Word) :
    ((w3 c d m).extractLsb' 0 56 ++ (w2 ft f a b c ++ (w1 t3 ft ++ w0 t0 t2 t1 t3))) =
    ((((((((m.extractLsb' 0 34 ++ d.extractLsb' 0 13) ++ c.extractLsb' 0 13) ++ b.extractLsb' 0 13) ++ a.extractLsb' 0 13)
      ++ f.extractLsb' 3 22) ++ ft) ++ (t3 ++ t1)) ++ (t2 ++ t0)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 21 ∨ (21 ≤ i ∧ i < 41) ∨ (41 ≤ i ∧ i < 63) ∨ (63 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 85) ∨
    (85 ≤ i ∧ i < 128) ∨ (128 ≤ i ∧ i < 140) ∨ (140 ≤ i ∧ i < 162) ∨ (162 ≤ i ∧ i < 175) ∨ (175 ≤ i ∧ i < 188) ∨
    (188 ≤ i ∧ i < 192) ∨ (192 ≤ i ∧ i < 201) ∨ (201 ≤ i ∧ i < 214) ∨ (214 ≤ i ∧ i < 248) := by omega
  rcases ranges with h | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ |
    ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  all_goals simp (disch:=omega) only [w0,w1,w2,w3,low,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,
    Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)
end ShrincsGolfCandidate.V3.Compact2943.SignMachine
