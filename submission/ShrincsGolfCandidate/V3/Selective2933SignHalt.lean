import ShrincsGolfCandidate.V3.RvCommon
import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.Selective2933Wire

/-!
# Sign finish: compact the 2,935-byte long wire into the 2,933-byte public wire

The stub at `SW_FIN` clears the top 16 bits of the salt word (`136`) and moves bits `40..55`
of the last tail word (`3056`, long-wire bytes `2933..2934`) into them, then halts at `0x1240`.
-/

namespace ShrincsGolfCandidate.V3.Selective2933SignHalt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon SignCommon

set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option exponentiation.threshold 24000

shrincs_block finish := pathRun {} Images.signImage 0x1240 12 0x24e8 SymState.init
def state (s : MachineState) := finish.res.toState s

theorem steps {s : MachineState} (pc : s.pc = 0x24e8) : Steps Images.signImage s 11 11 (state s) :=
  path_steps finish trivial (init_entry s pc)

theorem state_pc (s : MachineState) : (state s).pc = 0x1240 := rfl

def transfer (salt last : Word) : Word := ((salt <<< (16 : Nat)) >>> (16 : Nat)) ||| ((last >>> (40 : Nat)) <<< (48 : Nat))

private theorem changed (s : MachineState) : (state s).getMem 136 = transfer (s.getMem 136) (s.getMem 3056) := rfl

private theorem kept (s : MachineState) (a : Word) (ne : a ≠ 136) : (state s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro z hz
  simp only [finish.res, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  exact ne

private theorem small (x y : Word) (j : Nat) (hj : j < 6) :
    (transfer x y).extractLsb' (8 * j) 8 = x.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold transfer
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> interval_cases k <;> simp

private theorem upper (x y : Word) (j : Nat) (hj : j < 2) :
    (transfer x y).extractLsb' (8 * (6 + j)) 8 = y.extractLsb' (8 * (5 + j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold transfer
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> interval_cases k <;> simp

private theorem middle (s : MachineState) : readBuffer (state s) 144 2917 = readBuffer s 144 2917 := by
  apply buffer_ext; intro j hj
  rw [readBuffer_byte, readBuffer_byte]
  · apply congrArg (fun v => extractByte v (byteOffset (BitVec.ofNat 64 (144 + j))))
    apply kept
    intro e; have h := congrArg BitVec.toNat e
    rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 144 + j < 2 ^ 64)] at h
    change 144 + j - (144 + j) % 8 = 136 at h
    omega
  all_goals assumption

private theorem salt (s : MachineState) : readBuffer (state s) 128 14 = readBuffer s 128 14 := by
  rw [readBuffer_append (state s) 128 8 6, readBuffer_append s 128 8 6]
  change (readBuffer (state s) 136 6 ++ readBuffer (state s) 128 8) = (readBuffer s 136 6 ++ readBuffer s 128 8)
  apply congrArg₂ HAppend.hAppend
  · apply buffer_ext; intro j hj
    rw [readBuffer_byte, readBuffer_byte]
    · rw [getByte_at_word (state s) 136 j (by decide) (by omega) (by decide),
        getByte_at_word s 136 j (by decide) (by omega) (by decide)]
      change ((state s).getMem (136 : Word)).extractLsb' (8 * j) 8 = (s.getMem (136 : Word)).extractLsb' (8 * j) 8
      exact (congrArg (fun x : Word => x.extractLsb' (8 * j) 8) (changed s)).trans (small _ _ j hj)
    all_goals assumption
  · rw [readBuffer_word (state s) 128 (by decide) (by decide), readBuffer_word s 128 (by decide) (by decide)]
    exact kept s 128 (by decide)

private theorem tail (s : MachineState) : readBuffer (state s) 142 2 = readBuffer s 3061 2 := by
  apply buffer_ext; intro j hj
  rw [readBuffer_byte, readBuffer_byte]
  · rw [show 142 + j = 136 + (6 + j) by omega, show 3061 + j = 3056 + (5 + j) by omega,
      getByte_at_word (state s) 136 (6 + j) (by decide) (by omega) (by decide),
      getByte_at_word s 3056 (5 + j) (by decide) (by omega) (by decide)]
    change ((state s).getMem (136 : Word)).extractLsb' (8 * (6 + j)) 8 =
      (s.getMem (3056 : Word)).extractLsb' (8 * (5 + j)) 8
    exact (congrArg (fun x : Word => x.extractLsb' (8 * (6 + j)) 8) (changed s)).trans (upper _ _ j hj)
  all_goals assumption

theorem buffer (s : MachineState) :
    readBuffer (state s) 128 2933 = Selective2933.compact (readBuffer s 128 2935) := by
  rw [readBuffer_append s 128 2933 2, readBuffer_append s 128 16 2917, readBuffer_append s 128 14 2,
    readBuffer_append (state s) 128 16 2917, readBuffer_append (state s) 128 14 2]
  change readBuffer (state s) 144 2917 ++ (readBuffer (state s) 142 2 ++ readBuffer (state s) 128 14) =
    Selective2933.compact (readBuffer s 3061 2 ++ (readBuffer s 144 2917 ++ (readBuffer s 142 2 ++ readBuffer s 128 14)))
  rw [Selective2933.compact_parts, middle, salt, tail]; rfl

end ShrincsGolfCandidate.V3.Selective2933SignHalt
