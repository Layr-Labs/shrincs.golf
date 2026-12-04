import ShrincsGolfCandidate.Bgs4.Machine.WidthTailStore
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def placedBits (x y z w : Word) : BitVec 232 := (((w.extractLsb' 0 40) ++ z) ++ y) ++ x

macro "byte_finish" : tactic => `(tactic|
  (simp (disch:=omega) only [placedBits,extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,
    replaceByte_getLsbD,replaceWord32_getLsbD,BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge,
    decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,
    Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,
    if_pos,if_neg,Nat.zero_add]
   all_goals first | rfl | (congr 1 <;> omega)))

theorem placed_spec (s t : MachineState) (x y z w : Word)
    (mem : ∀ a,t.getMem a=placed s x y z w a) :
    (∀ j<29,t.getByte (BitVec.ofNat 64 (3040+j))=(placedBits x y z w).extractLsb' (8*j) 8) ∧
    (∀ a : Word,a.toNat<3040 → t.getByte a=s.getByte a) := by
  constructor
  · intro j hj
    unfold MachineState.getByte
    rw [mem]
    interval_cases j
    · change extractByte x 0=(placedBits x y z w).extractLsb' 0 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte x 1=(placedBits x y z w).extractLsb' 8 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte x 2=(placedBits x y z w).extractLsb' 16 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte x 3=(placedBits x y z w).extractLsb' 24 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte x 4=(placedBits x y z w).extractLsb' 32 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte x 5=(placedBits x y z w).extractLsb' 40 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte x 6=(placedBits x y z w).extractLsb' 48 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte x 7=(placedBits x y z w).extractLsb' 56 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte y 0=(placedBits x y z w).extractLsb' 64 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte y 1=(placedBits x y z w).extractLsb' 72 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte y 2=(placedBits x y z w).extractLsb' 80 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte y 3=(placedBits x y z w).extractLsb' 88 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte y 4=(placedBits x y z w).extractLsb' 96 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte y 5=(placedBits x y z w).extractLsb' 104 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte y 6=(placedBits x y z w).extractLsb' 112 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte y 7=(placedBits x y z w).extractLsb' 120 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte z 0=(placedBits x y z w).extractLsb' 128 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte z 1=(placedBits x y z w).extractLsb' 136 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte z 2=(placedBits x y z w).extractLsb' 144 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte z 3=(placedBits x y z w).extractLsb' 152 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte z 4=(placedBits x y z w).extractLsb' 160 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte z 5=(placedBits x y z w).extractLsb' 168 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte z 6=(placedBits x y z w).extractLsb' 176 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte z 7=(placedBits x y z w).extractLsb' 184 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte (replaceByte (replaceWord32 (s.getMem 3064) 0 (w.truncate 32)) 4 ((w >>> 32).truncate 8)) 0=(placedBits x y z w).extractLsb' 192 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte (replaceByte (replaceWord32 (s.getMem 3064) 0 (w.truncate 32)) 4 ((w >>> 32).truncate 8)) 1=(placedBits x y z w).extractLsb' 200 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte (replaceByte (replaceWord32 (s.getMem 3064) 0 (w.truncate 32)) 4 ((w >>> 32).truncate 8)) 2=(placedBits x y z w).extractLsb' 208 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte (replaceByte (replaceWord32 (s.getMem 3064) 0 (w.truncate 32)) 4 ((w >>> 32).truncate 8)) 3=(placedBits x y z w).extractLsb' 216 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
    · change extractByte (replaceByte (replaceWord32 (s.getMem 3064) 0 (w.truncate 32)) 4 ((w >>> 32).truncate 8)) 4=(placedBits x y z w).extractLsb' 224 8
      apply BitVec.eq_of_getLsbD_eq;intro k hk
      byte_finish
  · intro a ha
    have hl := alignToDword_toNat a
    have outside (n : Word) (h : n.toNat≥3040) : alignToDword a≠n := by intro e;rw [e] at hl;omega
    unfold MachineState.getByte
    rw [mem]
    simp only [placed,if_neg (outside 3064#64 (by decide)), if_neg (outside 3056#64 (by decide)), if_neg (outside 3048#64 (by decide)), if_neg (outside 3040#64 (by decide))]
#print axioms placed_spec
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
