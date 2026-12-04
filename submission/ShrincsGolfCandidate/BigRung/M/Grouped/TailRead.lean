import ShrincsGolfCandidate.BigRung.M.Grouped.TailLane
import ShrincsGolfCandidate.BigRung.M.Grouped.TailBits

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem compressLane (s t : MachineState) (h : ∀ a, t.getMem a = compressMemory s a)
    (i : Nat) (hi : i < 256) :
    memoryLane t i = (packNative (memoryWords s)).getLsbD i := by
  have h0 := h 5328
  have h1 := h 5336
  have h2 := h 5344
  have h3 := h 5352
  simp only [compressMemory,BitVec.reduceEq,if_false,if_true] at h0 h1 h2 h3
  unfold memoryLane
  rw [h0,h1,h2,h3,compress0_eq,compress1_eq,compress2_eq,compress3_eq]
  exact slices_lane _ _ hi

theorem expandLane (s t : MachineState) (h : ∀ a, t.getMem a = expandMemory s a)
    (i : Nat) (hi : i < 256) :
    memoryLane t i = (expandNative ((memoryWords s).extractLsb' 0 216)).getLsbD i := by
  have h0 := h 5328
  have h1 := h 5336
  have h2 := h 5344
  have h3 := h 5352
  simp only [expandMemory,BitVec.reduceEq,if_false,if_true] at h0 h1 h2 h3
  unfold memoryLane
  rw [h0,h1,h2,h3,expand0_eq,expand1_eq,expand2_eq,expand3_eq]
  exact slices_lane _ _ hi

end ShrincsGolfCandidate.BigRung.M.Grouped
