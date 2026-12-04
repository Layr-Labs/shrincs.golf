import ShrincsGolfCandidate.Wct5.Machine.GridSignFrame
import ShrincsGolfCandidate.Wct5.Machine.GridSignLoop

namespace ShrincsGolfCandidate.Wct5.Machine.PackWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv Images GridSignBlocks GridSignFrame
set_option maxRecDepth 16000

private theorem start_gaps (s : MachineState) :
    GridSignLoop.GapsInWord (GridSignInputs.packed (B s) (C s)) (todo s) := by
  simp only [todo,GridSignInputs.todo, GridSignLoop.GapsInWord]
  refine ⟨?_,?_,?_,?_,?_,trivial⟩
  · simpa using GridSignInputs.gap_byte (A s) (B s) (C s) 0
  · exact GridSignInputs.gap_byte (A s) (B s) (C s) 1
  · rw [← BitVec.shiftRight_add]; exact GridSignInputs.gap_byte (A s) (B s) (C s) 2
  · rw [← BitVec.shiftRight_add, ← BitVec.shiftRight_add]; exact GridSignInputs.gap_byte (A s) (B s) (C s) 3
  · rw [← BitVec.shiftRight_add, ← BitVec.shiftRight_add, ← BitVec.shiftRight_add]
    exact GridSignInputs.gap_byte (A s) (B s) (C s) 4

/-- Until ECALL the appended packer only performs ordinary instructions.
Its status distinguishes the canonical simplex domain from rejected counters. -/
theorem pack_halt (s : MachineState) (hp : s.pc = 0x12e4#64) :
    ∃ (t : MachineState) (n c : Nat), Steps signImage s n c t ∧ n ≤ 600 ∧ c ≤ 600 ∧
      fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      (if R117CounterCodec.Fits (GridWords.oldF (s.getMem 0xdb8#64))
          (GridWords.oldHt (s.getMem 0xdb8#64) (s.getMem 0xdc0#64) (s.getMem 0xdc8#64))
       then t.getReg .x10 = 0#64 ∧ PackBuffer.PackedMemory s t else t.getReg .x10 = 1#64) := by
  have pre := front_steps s hp
  have branch := front_pc s
  have ff := GridSignInputs.fits_iff (A s) (B s) (C s)
  by_cases hf : fhi s < 696
  · rw [if_pos hf] at branch
    have begun := pre.trans (initSteps _ branch)
    obtain ⟨loaded, pc, word, h21, h22, h23⟩ := startup_words s
    have gaps := start_gaps s
    rw [← word] at gaps
    obtain ⟨u, n, c, run, hn, hc, regs, mem, done⟩ :=
      GridSignLoop.loop_spec (startup s) [] (todo s) pc (by simp [todo,GridSignInputs.todo]) rfl
        (by decide) (GridSignInputs.each_lt _ _ _) gaps h21 h22 h23
    have hn' : n ≤ 500 := hn
    have hc' : c ≤ 500 := hc
    simp only [List.sum_nil,Nat.zero_add,List.append_nil] at done
    by_cases hg : (todo s).sum ≤ 100
    · rw [if_pos hg] at done
      have keep := keep_loaded loaded regs mem
      obtain ⟨pc',rank⟩ := done
      have hfit := ff.2 ⟨hf,hg⟩
      have actual := (begun.trans run).trans (writeSteps _ pc' keep.base)
      have boundn : entrySym.res.steps+frontSym.res.steps+initSym.res.steps+writeSym.res.steps ≤ 100 := by decide
      have boundc : entrySym.res.cycles+frontSym.res.cycles+initSym.res.cycles+writeSym.res.cycles ≤ 100 := by decide
      obtain ⟨hfetch,h5,h10,hmem⟩ := write_result s u keep rank
      exact ⟨_,_,_,actual,by omega,by omega,hfetch,h5,by rw [if_pos hfit]; exact ⟨h10,hmem⟩⟩
    · rw [if_neg hg] at done
      have hfit : ¬ R117CounterCodec.Fits (GridWords.oldF (A s)) (GridWords.oldHt (A s) (B s) (C s)) :=
        fun h => hg (ff.1 h).2
      have actual := (begun.trans run).trans (rejectSteps _ done)
      have boundn : entrySym.res.steps+frontSym.res.steps+initSym.res.steps+rejectSym.res.steps ≤ 100 := by decide
      have boundc : entrySym.res.cycles+frontSym.res.cycles+initSym.res.cycles+rejectSym.res.cycles ≤ 100 := by decide
      obtain ⟨hfetch,h5,h10⟩ := reject_result u
      exact ⟨_,_,_,actual,by omega,by omega,hfetch,h5,by rw [if_neg hfit]; exact h10⟩
  · rw [if_neg hf] at branch
    have hfit : ¬ R117CounterCodec.Fits (GridWords.oldF (A s)) (GridWords.oldHt (A s) (B s) (C s)) :=
      fun h => hf (ff.1 h).1
    have actual := pre.trans (rejectSteps _ branch)
    obtain ⟨hfetch,h5,h10⟩ := reject_result (front s)
    exact ⟨_,_,_,actual,by decide,by decide,hfetch,h5,by rw [if_neg hfit]; exact h10⟩

end ShrincsGolfCandidate.Wct5.Machine.PackWords
