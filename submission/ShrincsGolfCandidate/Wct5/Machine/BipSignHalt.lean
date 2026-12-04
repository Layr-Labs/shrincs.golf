import ShrincsGolfCandidate.Wct5.Machine.BipSignFrame
import ShrincsGolfCandidate.Wct5.Machine.BipSignBuffer
import ShrincsGolfCandidate.Wct5.Machine.GridSignLoop

namespace ShrincsGolfCandidate.Wct5.Machine.BipSignHalt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv Images GridSignBlocks BipSignFrame BipSignBuffer BipSignWords BipWire
set_option maxRecDepth 20000

private theorem start_gaps (s : MachineState) : GridSignLoop.GapsInWord
    (packedAges (B s) (C s)) (todo (B s) (C s)) := by
  simp only [todo,GridSignLoop.GapsInWord]
  refine ⟨?_,?_,?_,?_,?_,trivial⟩
  · simpa [todo] using gap_of_packed (B s) (C s) 0
  · exact gap_of_packed (B s) (C s) 1
  · rw [← BitVec.shiftRight_add]; exact gap_of_packed (B s) (C s) 2
  · rw [← BitVec.shiftRight_add,← BitVec.shiftRight_add]; exact gap_of_packed (B s) (C s) 3
  · rw [← BitVec.shiftRight_add,← BitVec.shiftRight_add,← BitVec.shiftRight_add]; exact gap_of_packed (B s) (C s) 4

private theorem pack_none {w : Old} (h : ¬Fits w) : pack w=none := by
  cases e : pack w
  · rfl
  · exact False.elim (h ((pack_isSome_iff w).mp (by simp [e])))

theorem pack_halt (s : MachineState) (hp : s.pc=0x1400#64) :
    ∃ (t : MachineState) (n c : Nat), Steps signImage s n c t ∧ n≤600 ∧ c≤600 ∧
      fetch signImage t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧
      (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG 3423) else none)=pack (raw s) := by
  have pre := front_steps s hp
  have branch := front_pc s
  have ff := fits_iff s
  by_cases bad : blocked (A s)=true
  · rw [if_pos bad] at branch
    have hn : ¬ Fits (raw s) := fun h => by have h' := (ff.mp h).1; simp_all
    obtain ⟨hf,h5,h10⟩ := reject_result (front s)
    exact ⟨_,_,_,pre.trans (rejectSteps _ branch),by decide,by decide,hf,h5,by simp [h10,pack_none hn]⟩
  · rw [if_neg bad] at branch
    have begun := pre.trans (initSteps _ branch)
    obtain ⟨loaded,pc,word,h21,h22,h23⟩ := startup_words s
    have gaps := start_gaps s
    rw [← word] at gaps
    obtain ⟨u,n,c,run,hn,hc,regs,mem,done⟩ :=
      GridSignLoop.loop_spec (startup s) [] (todo (B s) (C s)) pc (by simp [todo]) rfl
        (by decide) (todo_small (B s) (C s)) gaps h21 h22 h23
    have hn' : n≤500 := hn
    have hc' : c≤500 := hc
    simp only [List.sum_nil,Nat.zero_add,List.append_nil] at done
    by_cases fit : (todo (B s) (C s)).sum≤142
    · rw [if_pos fit] at done
      obtain ⟨pc',rank⟩ := done
      have ok := ff.mpr ⟨Bool.eq_false_of_not_eq_true bad,fit⟩
      have keep := keep_loaded loaded regs mem
      have actual := (begun.trans run).trans (writeSteps _ pc' keep.base)
      have bn : entrySym.res.steps+frontSym.res.steps+initSym.res.steps+writeSym.res.steps≤100 := by decide
      have bc : entrySym.res.cycles+frontSym.res.cycles+initSym.res.cycles+writeSym.res.cycles≤100 := by decide
      obtain ⟨hf,h5,h10,hm⟩ := write_result s u keep _ rank
      exact ⟨_,_,_,actual,by omega,by omega,hf,h5,by rw [if_pos h10,pack_success _ ok,packed_buffer _ _ hm]⟩
    · rw [if_neg fit] at done
      have no : ¬ Fits (raw s) := fun h => fit (ff.mp h).2
      have actual := (begun.trans run).trans (rejectSteps _ done)
      have bn : entrySym.res.steps+frontSym.res.steps+initSym.res.steps+rejectSym.res.steps≤100 := by decide
      have bc : entrySym.res.cycles+frontSym.res.cycles+initSym.res.cycles+rejectSym.res.cycles≤100 := by decide
      obtain ⟨hf,h5,h10⟩ := reject_result u
      exact ⟨_,_,_,actual,by omega,by omega,hf,h5,by simp [h10,pack_none no]⟩
end ShrincsGolfCandidate.Wct5.Machine.BipSignHalt
