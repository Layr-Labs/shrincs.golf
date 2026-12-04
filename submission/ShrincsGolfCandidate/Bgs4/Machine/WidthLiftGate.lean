import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftRun
import ShrincsGolfCandidate.Bgs4.Machine.WidthGateRun
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthLift
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base OracleComp OracleSpec
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

theorem Run.of_hash_parts {im : Image} {s : MachineState} {q : Query} (p : WidthHooks.Parts im s q) :
    Run im s (qQuery q) 1
      (fun t a c => t=writeHash s a ∧ c=⟨1,ORACLE_QUERY_RISCV_CYCLES*q.blocks,q.blocks,1⟩) := by
  obtain ⟨mid,k,hk,before,op,tag,valid,arg,after⟩ := p
  apply Walk.block before
  change Walk im mid (HashSpec.query q >>= fun raw => pure (WidthProject.answer q raw)) _
  refine Walk.query op tag valid arg ?_
  intro raw
  obtain ⟨n,hn,post⟩ := after raw
  apply Walk.block post
  apply Walk.done
  refine ⟨hashCost q,⟨rfl,rfl⟩,le_rfl,?_⟩
  constructor <;> simp only [hashCost,plain,ExecCost.add,ExecCost.zero] <;> omega

theorem gate_run (j : WidthHooks.Location) [WidthHooks.Code j] (s : MachineState) (q : Query)
    (pc : s.pc=j.entry) (hz : s.getReg .x5=0) (hv : hashArgumentsValid s=true)
    (hq : hashInput s=q) :
    Run j.im s (qQuery q) 1
      (fun t a c => t=writeHash s a ∧ c=⟨1,ORACLE_QUERY_RISCV_CYCLES*q.blocks,q.blocks,1⟩) :=
  Run.of_hash_parts (WidthHooks.parts j s q pc hz hv hq)

#print axioms gate_run
end ShrincsGolfCandidate.Bgs4.Machine.WidthLift
