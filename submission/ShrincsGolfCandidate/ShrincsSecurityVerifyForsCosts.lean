import ShrincsGolfCandidate.ShrincsSecurityVerifyAuthCosts
import ShrincsGolfCandidate.ShrincsForsLoopSetup
namespace ShrincsGolfCandidate.ShrincsSecurityVerifyForsCosts
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecurityExecutionCalls (calls_map)
open ShrincsSecurityVerifyAuthCosts (query_bind)
open ShrincsForsLeafPreserved (execute_to_auth)
open ShrincsForsTreeExecution (start trace start_pointer tree_bounds)
open ShrincsForsTreeAdvance (next returned returned_pc returned_pointer iteration_bounds next_pc)
open ShrincsForsLoopInvariant (Invariant entry_eq next_invariant)
open ShrincsForsLoopExecution (run)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000
attribute [local irreducible] calls execute

theorem one (h : Hash) (s : MachineState) (i : Fin 10) (hs : Invariant i.val s) (hp : s.pc=4920) (fuel : Nat) (hf : 14508≤fuel) :
    calls h (execute ShrincsMachine.verifyImage fuel s) = 14+calls h (execute ShrincsMachine.verifyImage (fuel-((trace h s i).steps+260)) (next h s i)) := by
  let f := fuel-14508
  have hv := execute_to_auth s i (f+35+14290)
  rw [entry_eq s i hs hp,show f+35+14290+183=fuel by dsimp [f]; omega] at hv
  rw [hv,query_bind,calls_map]
  change 1+calls h (execute ShrincsMachine.verifyImage (f+35+14290) (start h s i)) = _
  have ht := (tree_bounds h s i).1
  rw [ShrincsSecurityVerifyAuthCosts.fors h (f+35) (256+224*i.val) _ rfl rfl rfl (start_pointer h s i) (by have := i.isLt; omega) (by omega)]
  change 1+(13+calls h (execute ShrincsMachine.verifyImage (f+35+14248-(trace h s i).steps) (returned h s i))) = _
  rw [show f+35+14248-(trace h s i).steps=fuel-((trace h s i).steps+260)+35 by dsimp [f]; omega,
    ShrincsForsStoreAdvance.execute_store_advance (returned h s i) (returned_pc h s i) i ((returned_pointer h s i).trans hs.rootPointer),calls_map,←Nat.add_assoc]
  rfl

theorem loop (h : Hash) (n i : Nat) (s : MachineState) (hn : i+n ≤ 10) (hs : Invariant i s) (hp : s.pc=4920) (fuel : Nat) (hf : 14508*n ≤ fuel) :
    calls h (execute ShrincsMachine.verifyImage fuel s) = 14*n+calls h (execute ShrincsMachine.verifyImage (fuel-(run h n i s).steps) (run h n i s).state) := by
  induction n generalizing i s fuel with
  | zero => simp only [run,Nat.sub_zero,Nat.mul_zero,Nat.zero_add]
  | succ n ih =>
    have hi : i<10 := by omega
    let j : Fin 10 := ⟨i,hi⟩
    have ht := (iteration_bounds h s j).1
    rw [one h s j hs hp fuel (by omega),ShrincsForsLoopExecution.run_succ h n i s hi]
    by_cases hz : n=0
    · subst n; simp only [run,Nat.add_zero,Nat.mul_one,j]
    · have p : (next h s j).pc=4920 := by rw [next_pc h s j hs.limit,if_neg]; have hj : j.val=i := rfl; omega
      have hr := ih (i+1) (next h s j) (by omega) (next_invariant h s j hs) p (fuel-((trace h s j).steps+260)) (by omega)
      rw [hr,Nat.sub_sub,Nat.mul_succ,←Nat.add_assoc,Nat.add_comm 14 (14*n)]

open ShrincsForsLoopSetup (loopStart digestAnswer)
open ShrincsForsExecution (rootsStart result)

theorem loaded (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 5776) (fuel : Nat) :
    let t := loopStart h msg pk sig
    calls h (execute ShrincsMachine.verifyImage (fuel+148818) (ShrincsLoadedInputs.loaded msg pk sig)) = 142+calls h (execute ShrincsMachine.verifyImage (fuel+145080-(run h 10 0 t).steps) (result h t)) := by
  intro t
  let s := ShrincsLoadedInputs.loaded msg pk sig
  let d := ShrincsForsLeafContext.decoded s (digestAnswer h msg pk sig)
  have hs := ShrincsForsLoopSetup.setup_invariant d
  change Invariant 0 t at hs
  have he := (ShrincsForsLoopSetup.setup_steps d).execute (fuel+146019)
  rw [ShrincsForsLoopSetup.decoded_entry] at he
  rw [show fuel+148818=(fuel+146025)+2793 by omega,ShrincsVerifyDigest.execute_prefix,query_bind,calls_map]
  change 1+calls h (execute ShrincsMachine.verifyImage (fuel+146025) d) = _
  rw [show fuel+146025=(fuel+146019)+6 by omega,he,calls_map]
  change 1+calls h (execute ShrincsMachine.verifyImage (fuel+146019) t) = _
  rw [loop h 10 0 t (by decide) hs rfl _ (by omega)]
  let v := run h 10 0 t
  have ht : v.steps ≤ 145080 := (ShrincsForsLoopExecution.ten_bounds h t).1
  have hsp := (ShrincsForsLoopExecution.invariant h 10 0 t (by decide) hs).stack
  change 1+(140+calls h (execute ShrincsMachine.verifyImage (fuel+146019-v.steps) v.state)) = _
  rw [show fuel+146019-v.steps=(fuel+145080-v.steps+928)+11 by omega,ShrincsForsRootsCall.execute_call v.state (ShrincsForsRootsCall.ten_pc h t hs) hsp,calls_map]
  have hh := ShrincsForsRootsReturn.execute_helper (rootsStart h t) (fuel+145080-v.steps)
  rw [ShrincsForsExecution.helper_entry h t hs] at hh
  change 1+(140+calls h (execute ShrincsMachine.verifyImage (fuel+145080-v.steps+928) (rootsStart h t))) = _
  rw [hh,query_bind,calls_map,←Nat.add_assoc 140 1,←Nat.add_assoc]
  rfl
end ShrincsGolfCandidate.ShrincsSecurityVerifyForsCosts
#print axioms ShrincsGolfCandidate.ShrincsSecurityVerifyForsCosts.loaded
