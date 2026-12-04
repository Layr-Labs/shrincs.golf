import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeChooseAll
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodePick
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeData
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodePickEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeDivWord

structure Fixed (s : MachineState) (j k n : Nat) : Prop where
  x8 : s.getReg .x8=W k
  x10 : s.getReg .x10=W j
  x28 : s.getReg .x28=3
  x30 : s.getReg .x30=W n

def Frame (s t : MachineState) : Prop :=
  (∀ g : Reg,g∉[.x21,.x22,.x23] → t.getReg g=s.getReg g) ∧ t.mem=s.mem

theorem prepare (s : MachineState) (j : Fin 11) (k : Fin 5) (n : Fin 17) (pc : s.pc=0x13a8)
    (ready : Fixed s j k n) :
    ∃ i t, Steps Images.verifyImage s i i t ∧ i≤20 ∧ t.pc=VerifyDecodeChoose.stop n ∧ Frame s t ∧
      t.getReg .x21=0 ∧ (0<n.val →
        t.getReg .x22=W (VerifyDecodeChoose.high j k n) ∧
        t.getReg .x23=s.getReg .x20+W (2*n.val)) := by
  have checked:=VerifyDecodeChoose.certified j k n
  cases rE : VerifyDecodeChoose.run j k n with
  | none => simp [VerifyDecodeChoose.checked,rE] at checked
  | some r =>
    have truth : VerifyDecodeChoose.valid j k n r=true := by
      simpa [VerifyDecodeChoose.checked,rE] using checked
    change ((_ && _ && _ && _ && _) = true) at truth
    simp only [Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true,
      VerifyDecodeChoose.valid] at truth
    obtain ⟨⟨⟨⟨hpc,mem⟩,obl⟩,si,ce⟩,rr⟩ := truth
    have entry : (VerifyDecodeChoose.start j k n).toState s 0x13a8=s :=
      pin_entry (pin_entry (pin_entry (pin_entry (init_entry s pc) ready.x8) ready.x10) ready.x28) ready.x30
    have rpath := path_steps (s:=s) rE (show r.obligs s by simp [Result.obligs,obl,Oblig.all]) entry
    have all (g : Reg) : (r.toState s).getReg g=E.eval s (VerifyDecodeChoose.expectedReg j k n g) := by
      have incl : g∈VerifyDecodeChoose.regs := by cases g <;> decide
      exact (SymState.toState_getReg _ _ _ _).trans (congrArg (E.eval s) (E.beq_eq (rr g incl)))
    have pcOut : (r.toState s).pc=VerifyDecodeChoose.stop n := congrArg (E.eval s) (E.beq_eq hpc)
    refine ⟨r.steps,_,ce ▸ rpath,si,pcOut,⟨?_,?_⟩,?_,?_⟩
    · intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hg
      rw [all,VerifyDecodeChoose.expectedReg,if_neg hg.1,if_neg (fun h=>hg.2.1 h.2),if_neg (fun h=>hg.2.2 h.2)]
      exact (SymState.toState_getReg _ _ _ _).symm.trans (congrArg (fun t : MachineState => t.getReg g) entry)
    · change memEval s r.st.mem=s.mem
      rw [mem];rfl
    · rw [all];rfl
    · intro v
      constructor
      · rw [all,VerifyDecodeChoose.expectedReg,if_neg (by decide : Reg.x22 ≠ Reg.x21),if_pos ⟨v,rfl⟩];rfl
      · rw [all,VerifyDecodeChoose.expectedReg,if_neg (by decide : Reg.x23 ≠ Reg.x21),
          if_neg (fun h=> (by decide : Reg.x23≠Reg.x22) h.2),if_pos ⟨v,rfl⟩];rfl

end ShrincsGolfCandidate.Sparse2928.VerifyDecodePickEntry
