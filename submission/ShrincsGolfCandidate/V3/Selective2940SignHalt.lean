import ShrincsGolfCandidate.V3.RvCommon
import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.Selective2940Wire

namespace ShrincsGolfCandidate.V3.Selective2940SignHalt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon SignCommon

set_option maxHeartbeats 700000
set_option maxRecDepth 16000

shrincs_block finish := pathRun {} Images.signImage 0 6 0x21f8 SymState.init
def state (s : MachineState) := finish.res.toState s

theorem execute {s : MachineState} (pc : s.pc = 0x21f8) (fuel : Nat) :
    Riscv.execute Images.signImage (fuel + 5) s = pure ⟨.success, state s, 5, 0⟩ := by
  have hs : Steps Images.signImage s 4 4 (state s) := path_steps finish trivial (init_entry s pc)
  rw [show fuel + 5 = fuel + 1 + 4 by omega, hs.execute]
  have halted : Riscv.execute Images.signImage (fuel + 1) (state s) = pure ⟨.success, state s, 1, 0⟩ :=
    SignCommon.execute_halt fuel (blocks_ecall finish s trivial rfl) (by rfl)
  rw [halted]; rfl

def transfer (lo last : Word) := replaceHalfword lo 3 ((last >>> (40 : Nat)).setWidth 16)

private theorem changed (s : MachineState) (hx7 : s.getReg .x7 = s.getMem 3056) :
    (state s).getMem 136 = transfer (s.getMem 136) (s.getMem 3056) := by
  change replaceHalfword (s.getMem 136) 3 ((s.getReg .x7 >>> (40 : Nat)).setWidth 16) = _
  rw [hx7]; rfl

private theorem kept (s : MachineState) (a : Word) (ne : a ≠ 136) :
    (state s).getMem a = s.getMem a := by
  change (if a = 136 then _ else _) = _
  rw [if_neg ne, memEval_nil]

private theorem small (x y : Word) (j : Nat) (hj : j < 6) :
    (transfer x y).extractLsb' (8 * j) 8 = x.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold transfer replaceHalfword
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
  interval_cases j <;> interval_cases k <;> simp

private theorem upper (x y : Word) (j : Nat) (hj : j < 2) :
    (transfer x y).extractLsb' (8 * (6 + j)) 8 = y.extractLsb' (8 * (5 + j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold transfer replaceHalfword
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ushiftRight]
  interval_cases j <;> interval_cases k <;> simp <;> (intro _ bad; exfalso; revert bad; decide)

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

private theorem salt (s : MachineState) (hx7 : s.getReg .x7 = s.getMem 3056) :
    readBuffer (state s) 128 14 = readBuffer s 128 14 := by
  rw [readBuffer_append (state s) 128 8 6, readBuffer_append s 128 8 6]
  change (readBuffer (state s) 136 6 ++ readBuffer (state s) 128 8) =
    (readBuffer s 136 6 ++ readBuffer s 128 8)
  apply congrArg₂ HAppend.hAppend
  · apply buffer_ext; intro j hj
    rw [readBuffer_byte, readBuffer_byte]
    · rw [getByte_at_word (state s) 136 j (by decide) (by omega) (by decide),
          getByte_at_word s 136 j (by decide) (by omega) (by decide)]
      change ((state s).getMem (136 : Word)).extractLsb' (8 * j) 8 = (s.getMem (136 : Word)).extractLsb' (8 * j) 8
      exact (congrArg (fun x : Word => x.extractLsb' (8 * j) 8) (changed s hx7)).trans (small _ _ j hj)
    all_goals assumption
  · rw [readBuffer_word (state s) 128 (by decide) (by decide), readBuffer_word s 128 (by decide) (by decide)]
    exact kept s 128 (by decide)

private theorem tail (s : MachineState) (hx7 : s.getReg .x7 = s.getMem 3056) :
    readBuffer (state s) 142 2 = readBuffer s 3061 2 := by
  apply buffer_ext; intro j hj
  rw [readBuffer_byte, readBuffer_byte]
  · rw [show 142 + j = 136 + (6 + j) by omega, show 3061 + j = 3056 + (5 + j) by omega,
      getByte_at_word (state s) 136 (6 + j) (by decide) (by omega) (by decide),
      getByte_at_word s 3056 (5 + j) (by decide) (by omega) (by decide)]
    change ((state s).getMem (136 : Word)).extractLsb' (8 * (6 + j)) 8 =
      (s.getMem (3056 : Word)).extractLsb' (8 * (5 + j)) 8
    exact (congrArg (fun x : Word => x.extractLsb' (8 * (6 + j)) 8) (changed s hx7)).trans (upper _ _ j hj)
  all_goals assumption

theorem buffer (s : MachineState) (hx7 : s.getReg .x7 = s.getMem 3056) :
    readBuffer (state s) 128 2933 = Selective2940.compact (readBuffer s 128 2935) := by
  rw [readBuffer_append s 128 2933 2, readBuffer_append s 128 16 2917, readBuffer_append s 128 14 2,
    readBuffer_append (state s) 128 16 2917, readBuffer_append (state s) 128 14 2]
  change readBuffer (state s) 144 2917 ++ (readBuffer (state s) 142 2 ++ readBuffer (state s) 128 14) =
    Selective2940.compact (readBuffer s 3061 2 ++
      (readBuffer s 144 2917 ++ (readBuffer s 142 2 ++ readBuffer s 128 14)))
  rw [Selective2940.compact_parts, middle, salt s hx7, tail s hx7]; rfl

end ShrincsGolfCandidate.V3.Selective2940SignHalt
