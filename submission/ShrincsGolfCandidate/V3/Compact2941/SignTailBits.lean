import ShrincsGolfCandidate.V3.Compact2941.SignArithModel
import ShrincsGolfCandidate.V3.Compact2941.Wire
namespace ShrincsGolfCandidate.V3.Compact2941.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def w0 (a : BitVec 21) (b : BitVec 20) (c d : BitVec 22) : Word :=
  a.setWidth 64 ||| (b.setWidth 64 <<< 21) ||| (c.setWidth 64 <<< 41) ||| (d.setWidth 64 <<< 63)
def w1 (d : BitVec 22) (e : BitVec 55) : Word := (d.setWidth 64 >>> 1) ||| (e.setWidth 64 <<< 21)
def w2 (e : BitVec 55) (f : BitVec 25) (a b c d : Word) : Word :=
  (e.setWidth 64 >>> 43) ||| ((f.setWidth 64 >>> 4) <<< 12) ||| (low a <<< 33) |||
  (low b <<< 41) ||| (low c <<< 49) ||| (low d <<< 57)
def w3 (d m : Word) : Word := (low d >>> 7) ||| (m <<< 1)

private theorem byteMask (i : Nat) : (255 : Word).getLsbD i = decide (i < 8) := by
  rw [show (255 : Word) = (BitVec.allOnes 8).setWidth 64 by decide,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes]
  by_cases h : i < 8
  · simp [h,show i < 64 by omega]
  · simp [h]

def tail (p : Wire.ShortParts) : BitVec 232 :=
  ((((((((p.counters.mixed ++ p.counters.l3) ++ p.counters.l2) ++ p.counters.l1) ++ p.counters.l0) ++ p.group) ++ p.bgs) ++ p.w13) ++ p.w02)

theorem wireAppend (p : Wire.ShortParts) : Wire.compactView.symm p = tail p ++ p.lowNodes := rfl

theorem merge_words (t0 : BitVec 21) (t2 : BitVec 20) (t1 t3 : BitVec 22) (ft : BitVec 55)
    (f : BitVec 25) (a b c d m : Word) :
    ((w3 d m).extractLsb' 0 40 ++ (w2 ft f a b c d ++ (w1 t3 ft ++ w0 t0 t2 t1 t3))) =
    ((((((((m.extractLsb' 0 39 ++ d.extractLsb' 0 8) ++ c.extractLsb' 0 8) ++ b.extractLsb' 0 8) ++ a.extractLsb' 0 8)
      ++ f.extractLsb' 4 21) ++ ft) ++ (t3 ++ t1)) ++ (t2 ++ t0)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 21 ∨ (21 ≤ i ∧ i < 41) ∨ (41 ≤ i ∧ i < 63) ∨ (63 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 85) ∨ (85 ≤ i ∧ i < 128) ∨ (128 ≤ i ∧ i < 140) ∨ (140 ≤ i ∧ i < 161) ∨ (161 ≤ i ∧ i < 169) ∨ (169 ≤ i ∧ i < 177) ∨ (177 ≤ i ∧ i < 185) ∨ (185 ≤ i ∧ i < 192) ∨ (192 ≤ i ∧ i < 193) ∨ (193 ≤ i ∧ i < 232) := by omega
  rcases ranges with h | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  all_goals simp (disch:=omega) only [w0,w1,w2,w3,low,BitVec.getLsbD_and,byteMask,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,
    Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)
end ShrincsGolfCandidate.V3.Compact2941.SignMachine
