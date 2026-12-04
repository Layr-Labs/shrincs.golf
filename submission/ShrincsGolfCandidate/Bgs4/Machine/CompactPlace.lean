import ShrincsGolfCandidate.Bgs4.Machine.Base
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def placed (s : MachineState) (lo hi addr : Word) : Word :=
  if addr=3056#64 then hi >>> 8 else if addr=3048#64 then (lo >>> 8) ||| (hi <<< 56)
  else if addr=3040#64 then ((s.getMem 3040#64 <<< 8) >>> 8) ||| (lo <<< 56) else s.getMem addr

private theorem byte_bits (s : MachineState) (lo hi : Word) (j : Nat) (bound : j<14) :
    extractByte (placed s lo hi (alignToDword (BitVec.ofNat 64 (3047+j)))) (byteOffset (BitVec.ofNat 64 (3047+j))) =
    ((hi ++ lo).extractLsb' 0 112).extractLsb' (8*j) 8 := by
  interval_cases j
  · change extractByte ((s.getMem 3040#64 <<< 8) >>> 8 ||| lo <<< 56) 7=((hi ++ lo).extractLsb' 0 112).extractLsb' 0 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (lo >>> 8 ||| hi <<< 56) 0=((hi ++ lo).extractLsb' 0 112).extractLsb' 8 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (lo >>> 8 ||| hi <<< 56) 1=((hi ++ lo).extractLsb' 0 112).extractLsb' 16 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (lo >>> 8 ||| hi <<< 56) 2=((hi ++ lo).extractLsb' 0 112).extractLsb' 24 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (lo >>> 8 ||| hi <<< 56) 3=((hi ++ lo).extractLsb' 0 112).extractLsb' 32 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (lo >>> 8 ||| hi <<< 56) 4=((hi ++ lo).extractLsb' 0 112).extractLsb' 40 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (lo >>> 8 ||| hi <<< 56) 5=((hi ++ lo).extractLsb' 0 112).extractLsb' 48 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (lo >>> 8 ||| hi <<< 56) 6=((hi ++ lo).extractLsb' 0 112).extractLsb' 56 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (lo >>> 8 ||| hi <<< 56) 7=((hi ++ lo).extractLsb' 0 112).extractLsb' 64 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (hi >>> 8) 0=((hi ++ lo).extractLsb' 0 112).extractLsb' 72 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (hi >>> 8) 1=((hi ++ lo).extractLsb' 0 112).extractLsb' 80 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (hi >>> 8) 2=((hi ++ lo).extractLsb' 0 112).extractLsb' 88 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (hi >>> 8) 3=((hi ++ lo).extractLsb' 0 112).extractLsb' 96 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · change extractByte (hi >>> 8) 4=((hi ++ lo).extractLsb' 0 112).extractLsb' 104 8
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    simp (disch := omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,
      Bool.true_and,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)

private theorem first_seven (s : MachineState) (lo hi : Word) (p : Nat) (bound : p<7) :
    extractByte (placed s lo hi 3040#64) p=extractByte (s.getMem 3040#64) p := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have lt : p*8+k<56 := by omega
  change (extractByte ((s.getMem 3040#64 <<< 8) >>> 8 ||| lo <<< 56) p).getLsbD k=_
  rw [extractByte_getLsbD,extractByte_getLsbD]
  simp (disch:=omega) only [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
    decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.or_false]
  all_goals first | rfl | (congr 1 <;> omega)

theorem placed_spec (s t : MachineState) (lo hi : Word)
    (mem : ∀ addr, t.getMem addr=placed s lo hi addr) :
    (∀ j<14, t.getByte (BitVec.ofNat 64 (LAYOUT_SIG+OFF_CTR+j))=
      ((hi ++ lo).extractLsb' 0 112).extractLsb' (8*j) 8) ∧
    (∀ addr : Word, addr.toNat<LAYOUT_SIG+OFF_CTR → t.getByte addr=s.getByte addr) := by
  constructor
  · intro j hj; unfold MachineState.getByte; rw [mem]; exact byte_bits _ _ _ j hj
  · intro addr h
    change addr.toNat<3047 at h
    have ht : (alignToDword addr).toNat=addr.toNat-addr.toNat%8 := alignToDword_toNat addr
    have ha : alignToDword addr≠3056#64 := by intro eq; rw [eq] at ht;change 3056=_ at ht;omega
    have hb : alignToDword addr≠3048#64 := by intro eq; rw [eq] at ht;change 3048=_ at ht;omega
    unfold MachineState.getByte; rw [mem]
    by_cases hc : alignToDword addr=3040#64
    · rw [hc] at ht ⊢
      change 3040=_ at ht
      exact first_seven _ _ _ _ (by rw [byteOffset_eq];omega)
    · simp only [placed,if_neg ha,if_neg hb,if_neg hc]

end ShrincsGolfCandidate.Bgs4.Machine.CompactSign
#print axioms ShrincsGolfCandidate.Bgs4.Machine.CompactSign.placed_spec
