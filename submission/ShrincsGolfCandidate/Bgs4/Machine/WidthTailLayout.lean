import ShrincsGolfCandidate.Bgs4.Machine.WidthTailStore
import ShrincsGolfCandidate.Bgs4.WidthCounter
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def wireWords (x y z w : Word) : BitVec 232 := (((w.extractLsb' 0 40 ++ z) ++ y) ++ x)

private theorem stitch (g : BitVec 119) (f : BitVec 25) (a b c d r : Word) :
    wireWords (g.extractLsb' 0 64)
      (w1 ((g.extractLsb' 64 55).zeroExtend 64) (f.zeroExtend 64))
      (w2 (f.zeroExtend 64) a b c) (w3 c d r) =
      (((((r.extractLsb' 0 11 ++ d.extractLsb' 0 20) ++ c.extractLsb' 0 19) ++ b.extractLsb' 0 19)
        ++ a.extractLsb' 0 19) ++ f) ++ g := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  have cuts : i < 64 ∨ (64 ≤ i ∧ i < 119) ∨ (119 ≤ i ∧ i < 128) ∨ (128 ≤ i ∧ i < 144) ∨
      (144 ≤ i ∧ i < 163) ∨ (163 ≤ i ∧ i < 182) ∨ (182 ≤ i ∧ i < 192) ∨
      (192 ≤ i ∧ i < 201) ∨ (201 ≤ i ∧ i < 221) ∨ 221 ≤ i := by omega
  rcases cuts with h | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | h
  all_goals simp (disch:=omega) only [wireWords,w1,w2,w3,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,
    decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,
    Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

private theorem extract_low {k : Nat} (h : k ≤ 64) (a : Nat) :
    (BitVec.ofNat 64 a).extractLsb' 0 k=BitVec.ofNat k a := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_ofNat,hi,show i < 64 by omega,
    Nat.zero_add,decide_true,Bool.true_and]

theorem layout (g f a b c d : Nat) (hg : g<2^119) (hf : f<2^25) :
    let w := BitVec.ofNat 64
    let r := CompactColex.rank (CompactColex.bars (WidthCounter.high a b c d))
    wireWords (w g) (w1 (w (g/2^64)) (w f)) (w2 (w f) (w a) (w b) (w c))
      (w3 (w c) (w d) (w r)) = WidthCounter.tail f a b c d ++ BitVec.ofNat 119 g := by
  dsimp only
  have lo : (BitVec.ofNat 119 g).extractLsb' 0 64=BitVec.ofNat 64 g := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hg,Nat.shiftRight_zero]
  have hi : ((BitVec.ofNat 119 g).extractLsb' 64 55).zeroExtend 64=BitVec.ofNat 64 (g/2^64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hg,Nat.shiftRight_eq_div_pow]
    omega
  have fv : (BitVec.ofNat 25 f).zeroExtend 64=BitVec.ofNat 64 f := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hf]
  have e := stitch (BitVec.ofNat 119 g) (BitVec.ofNat 25 f) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
    (BitVec.ofNat 64 c) (BitVec.ofNat 64 d) (BitVec.ofNat 64 (CompactColex.rank (CompactColex.bars (WidthCounter.high a b c d))))
  rw [lo,hi,fv] at e
  simp (disch:=decide) only [extract_low] at e
  exact e
#print axioms layout
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
