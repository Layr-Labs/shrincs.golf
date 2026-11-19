import ShrincsGolfCandidate.ShrincsKeygenCompressFrame
/-! Word slices of the encoded key-generation WOTS compression request. -/
namespace ShrincsGolfCandidate.ShrincsKeygenQuerySlices
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenCompressFrame
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem payload_word (s : MachineState) (i : Fin 70) :
    (payload s).extractLsb' (64*i.val) 64 =
      s.getMem (BitVec.ofNat 64 (16770040+8*i.val)) := by
  unfold payload
  fin_cases i <;> norm_num only [Nat.reduceMul, Nat.reduceAdd] <;>
    simp (disch := decide) only [BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le, Nat.reduceSub, BitVec.extractLsb'_eq_self]

theorem slice_shift {n : Nat} (x : BitVec n) (i : Nat) :
    x.extractLsb' (64*i+8) 64 =
      (x.extractLsb' (64*i) 64 >>> 8) ||| (x.extractLsb' (64*(i+1)) 64 <<< 56) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp [Nat.mul_add, Nat.add_assoc]

theorem extract_past_end {n : Nat} (x : BitVec n) (start len : Nat) (h : n ≤ start) :
    x.extractLsb' start len = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp (disch := omega) only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge,
    Bool.and_false]
  simp

theorem query_slice (s : MachineState) (i : Fin 76) :
    (compressQuery s).2.extractLsb' (64*(i.val+4)) 64 =
      (payload s).extractLsb' (64*i.val+8) 64 := by
  dsimp only [compressQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  rw [BitVec.extractLsb'_setWidth_of_le (by have := i.isLt; omega),
    BitVec.extractLsb'_append_eq_of_le (by omega),
    BitVec.extractLsb'_append_eq_of_le (by omega),
    BitVec.extractLsb'_append_eq_of_le (by omega)]
  congr 1

theorem query_data_word (s : MachineState) (i : Fin 69) :
    (compressQuery s).2.extractLsb' (64*(i.val+4)) 64 =
      (s.getMem (BitVec.ofNat 64 (16770040+8*i.val)) >>> 8) |||
        (s.getMem (BitVec.ofNat 64 (16770048+8*i.val)) <<< 56) := by
  rw [query_slice s ⟨i.val, by have := i.isLt; omega⟩, slice_shift]
  have hl := payload_word s ⟨i.val, by have := i.isLt; omega⟩
  have hh := payload_word s ⟨i.val+1, by have := i.isLt; omega⟩
  change (payload s).extractLsb' (64*(i.val+1)) 64 =
    s.getMem (BitVec.ofNat 64 (16770040+8*(i.val+1))) at hh
  rw [show 16770040+8*(i.val+1) = 16770048+8*i.val by omega] at hh
  rw [hl, hh]

theorem query_last_word (s : MachineState) :
    (compressQuery s).2.extractLsb' (64*73) 64 = s.getMem 16770592#64 >>> 8 := by
  rw [query_slice s ⟨69, by decide⟩, slice_shift]
  have hl := payload_word s ⟨69, by decide⟩
  have hh := extract_past_end (payload s) 4480 64 (by decide)
  norm_num only [Nat.reduceAdd, Nat.reduceMul] at hl ⊢
  rw [hl, hh]
  simp

theorem query_padding_word (s : MachineState) (i : Fin 6) :
    (compressQuery s).2.extractLsb' (64*(i.val+74)) 64 = 0 := by
  rw [show i.val+74 = (70+i.val)+4 by omega,
    query_slice s ⟨70+i.val, by have := i.isLt; omega⟩]
  change (payload s).extractLsb' (64*(70+i.val)+8) 64 = 0
  exact extract_past_end (payload s) _ 64 (by omega)

end ShrincsGolfCandidate.ShrincsKeygenQuerySlices
#print axioms ShrincsGolfCandidate.ShrincsKeygenQuerySlices.query_data_word
#print axioms ShrincsGolfCandidate.ShrincsKeygenQuerySlices.query_last_word
#print axioms ShrincsGolfCandidate.ShrincsKeygenQuerySlices.query_padding_word
