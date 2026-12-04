import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.RvCommon
namespace ShrincsGolfCandidate.V3.Compact2941.SignOldExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon OracleComp SignCommon
set_option maxRecDepth 8192

shrincs_block stored := pathRun {} LongImages.signImage 0 43 0x21f0 SymState.init
shrincs_block digest := pathRun {} LongImages.signImage 0 4 0x1170 SymState.init
shrincs_block layer := pathRun {} LongImages.signImage 0 4 0x1e54 SymState.init

def expected (s : MachineState) : Prop := s.pc = 0x21f0 ∨ s.pc = 0x1170 ∨ s.pc = 0x1e54

theorem prefix_only (h : Hash) (sk : SecretKey) (msg : Message) {s : MachineState} {c : Cost}
    (path : Segment h (initialState LongImages.submission .sign (sk,msg)) s c) (pc : expected s)
    (room : c.steps + 43 ≤ CYCLE_LIMIT) :
    Spec.hashCalls h (LongImages.submission.run .sign (sk,msg)) = c.calls := by
  have ends : ∃ k cy t, k≤42 ∧ Steps LongImages.signImage s k cy t ∧
      fetch LongImages.signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1 := by
    rcases pc with saved|fts|ht
    · exact ⟨_,_,_,by decide,path_steps stored trivial (init_entry s saved),path_ecall stored trivial rfl,rfl⟩
    · exact ⟨_,_,_,by decide,path_steps digest trivial (init_entry s fts),path_ecall digest trivial rfl,rfl⟩
    · exact ⟨_,_,_,by decide,path_steps layer trivial (init_entry s ht),path_ecall layer trivial rfl,rfl⟩
  obtain ⟨k,cy,t,lim,steps,hf,hs⟩ := ends
  let extra := CYCLE_LIMIT - (c.steps+k+1)
  have fuel : CYCLE_LIMIT = (extra+1+k)+c.steps := by dsimp only [extra]; omega
  have q := path.calls (extra+1+k)
  rw [←fuel,steps.execute,RvCommon.hashCalls_map,RvCommon.execute_halt extra hf hs,Spec.hashCalls_pure,Nat.add_zero] at q
  unfold Submission.run
  rw [Spec.hashCalls_bind,Spec.hashCalls_pure,Nat.add_zero]
  exact q

end ShrincsGolfCandidate.V3.Compact2941.SignOldExit
