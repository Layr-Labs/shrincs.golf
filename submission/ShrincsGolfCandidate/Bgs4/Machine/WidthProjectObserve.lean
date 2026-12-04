import ShrincsGolfCandidate.Bgs4.Machine.Base
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf OracleComp OracleSpec Riscv RiscvZkvm.Rv64 Rv Base

structure Obs where
  e : Execution
  calls : Nat

def obs (h : Hash) (im : Image) (f : Nat) (s : MachineState) : Obs :=
  ⟨evalWithAnswerFn h (execute im f s),hashCalls h (execute im f s)⟩
def Obs.add (o : Obs) (cy bl ca : Nat) : Obs := ⟨o.e.charge cy bl,ca+o.calls⟩

theorem obs_steps {im s t n c} (steps : Steps im s n c t) (h : Hash) (f : Nat) :
    obs h im (f+n) s = (obs h im f t).add c 0 0 := by
  simp only [obs,steps.execute f,evalWithAnswerFn_map,Base.hashCalls_map,Obs.add,Nat.zero_add]

theorem obs_step {im s t i} (hf : fetch im s=some i) (hs : ordinaryStep s i=some t) (h : Hash) (f : Nat) :
    obs h im (f+1) s = (obs h im f t).add (instructionCycles i) 0 0 := by
  simp only [obs,execute_ordinary _ hf hs,evalWithAnswerFn_map,Base.hashCalls_map,Obs.add,Nat.zero_add]

theorem obs_hash {im s} (hf : fetch im s=some (.base .ECALL)) (hz : s.getReg .x5=0)
    (hv : hashArgumentsValid s=true) (h : Hash) (f : Nat) :
    obs h im (f+1) s = (obs h im f (writeHash s (h (hashInput s)))).add
      (ORACLE_QUERY_RISCV_CYCLES*(hashInput s).blocks) (hashInput s).blocks 1 := by
  unfold obs
  rw [execute_hash _ hf hz hv]
  simp [evalWithAnswerFn_bind,evalWithAnswerFn_map,hashCalls_bind,Obs.add,hashCalls_qQuery]
  exact ⟨rfl,rfl⟩

theorem obs_halt {im s} (hf : fetch im s=some (.base .ECALL)) (hz : s.getReg .x5=1#64)
    (h : Hash) (f : Nat) :
    obs h im (f+1) s=⟨⟨if s.getReg .x10=0 then .success else .failure,s,1,0⟩,0⟩ := by
  unfold obs;rw [execute_halt _ hf hz];rfl

theorem obs_bad_fetch {im s} (hf : fetch im s=none) (h : Hash) (f : Nat) :
    (obs h im (f+1) s).e.exit=.failure := by simp only [obs,execute,hf,evalWithAnswerFn_pure]

theorem obs_bad_step {im s i} (hf : fetch im s=some i) (nc : i≠.base .ECALL)
    (hs : ordinaryStep s i=none) (h : Hash) (f : Nat) : (obs h im (f+1) s).e.exit=.failure := by
  cases i with
  | base b => cases b <;> first | exact False.elim (nc rfl) | simp only [obs,execute,hf,hs,evalWithAnswerFn_pure]
  | word _ _ _ _ | sraiw _ _ _ => simp only [obs,execute,hf,hs,evalWithAnswerFn_pure]

theorem obs_invalid {im s} (hf : fetch im s=some (.base .ECALL))
    (hv : ¬(s.getReg .x5=0 ∧ hashArgumentsValid s=true)) (nh : s.getReg .x5≠1#64)
    (h : Hash) (f : Nat) : (obs h im (f+1) s).e.exit=.failure := by
  unfold obs execute
  rw [hf]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] 
  have nh2 : s.getReg .x5≠(1:Word) := nh
  rw [if_neg hv,if_neg nh2];rfl

structure Agreed (x y : Obs) : Prop where
  exit : y.e.exit=x.e.exit
  state : y.e.state=x.e.state.setPC y.e.state.pc
  cycles : y.e.cycles≤64*x.e.cycles
  blocks : y.e.compressions=x.e.compressions
  calls : y.calls=x.calls

theorem Agreed.charge {x y : Obs} (a : Agreed x y) (oc nc b k : Nat) (cost : nc≤64*oc) :
    Agreed (x.add oc b k) (y.add nc b k) := by
  obtain ⟨he,hs,hc,hb,hk⟩ := a
  exact ⟨he,hs,by change nc+y.e.cycles≤64*(oc+x.e.cycles);omega,congrArg (b+·) hb,congrArg (k+·) hk⟩

theorem positive_cycles (i : Instruction) : 0 < instructionCycles i := by
  cases i with
  | base b => cases b <;> simp [instructionCycles]
  | word op _ _ _ => cases op <;> simp [instructionCycles]
  | sraiw _ _ _ => simp [instructionCycles]

end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
