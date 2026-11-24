import ShrincsGolfCandidate.ShrincsSecuritySignAuthCosts

/-! Signer raw call counts up to the first hypertree layer, including the initial top-tree key calculation, ten FORS signatures, and all FORS recovery queries. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySignForsCosts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecurityExecutionCalls (calls_map)
open ShrincsSecuritySignAuthCosts (query_bind)
open ShrincsSignForsRecoveryIteration (Invariant trace next start root)
open ShrincsSignForsRecoveryLoop (run)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2100000
attribute [local irreducible] execute run

private theorem input_eq (tree : Fin 10) (s : MachineState) (h : Invariant tree.val s) (hp : s.pc = 5812) :
    (ShrincsSignForsRecoveryLeaf.entry tree).toState s 5812 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact h.stack.symm | exact h.signature.symm | exact h.counter.symm | exact h.indices.symm | exact h.kind.symm | rfl
  · exact hp.symm

theorem one (h : Hash) (s : MachineState) (j : Fin 10) (hs : Invariant j.val s) (hp : s.pc = 5812) (fuel : Nat) :
    calls h (execute ShrincsMachine.signImage (fuel+15153) s) = 14 + calls h (execute ShrincsMachine.signImage (fuel+14261-(trace h s j).steps) (next h s j)) := by
  have hl := ShrincsSignForsRecoveryLeaf.execute_leaf j s ((fuel+35)+14303)
  rw [input_eq j s hs hp] at hl
  rw [show fuel+15153=((fuel+35)+14303)+815 by omega,hl,query_bind,calls_map]
  change 1+calls h (execute ShrincsMachine.signImage ((fuel+35)+14303) (start h s j)) = _
  have ha := ShrincsSignForsRecoveryIteration.start_arguments h s j
  rw [ShrincsSecuritySignAuthCosts.fors h (fuel+35) (256+224*j.val) _ ha.1 ha.2.1 ha.2.2.2.1 ha.2.2.2.2 (by have := j.isLt; omega) (by fin_cases j <;> decide)]
  change 1+(13+calls h (execute ShrincsMachine.signImage (fuel+35+14261-(trace h s j).steps) (root h s j))) = _
  have hb := (ShrincsSignForsRecoveryIteration.iteration_bounds h s j).1
  rw [show fuel+35+14261-(trace h s j).steps = (fuel+14261-(trace h s j).steps)+35 by omega,
    (ShrincsSignForsRecoveryIteration.store_steps h s j hs).execute,calls_map,←Nat.add_assoc]

theorem loop (h : Hash) (n i : Nat) (s : MachineState) (hs : Invariant i s) (hp : s.pc = 5812) (hn : i+n ≤ 10) (fuel : Nat) (hf : 15153*n ≤ fuel) :
    calls h (execute ShrincsMachine.signImage fuel s) = 14*n + calls h (execute ShrincsMachine.signImage (fuel-(run h n i s).steps) (run h n i s).state) := by
  induction n generalizing i s fuel with
  | zero => simp only [run,Nat.mul_zero,Nat.zero_add,Nat.sub_zero]
  | succ n ih =>
    have hi : i < 10 := by omega
    let j : Fin 10 := ⟨i,hi⟩
    have h1 := one h s j hs hp (fuel-15153)
    have hb := (ShrincsSignForsRecoveryIteration.iteration_bounds h s j).1
    rw [Nat.sub_add_cancel (by omega : 15153≤fuel),show fuel-15153+14261-(trace h s j).steps=fuel-((trace h s j).steps+892) by omega] at h1
    rw [h1,ShrincsSignForsRecoveryLoop.run_succ h n i s hi]
    by_cases hz : n=0
    · subst n; simp only [run,Nat.add_zero,Nat.zero_add,Nat.mul_one,j]
    · have hp' : (next h s j).pc = 5812 := by
        rw [ShrincsSignForsRecoveryIteration.next_pc,if_neg]; have hv : j.val=i := rfl; omega
      have hr := ih (i+1) (next h s j) (ShrincsSignForsRecoveryIteration.next_invariant h s j) hp' (by omega) (fuel-((trace h s j).steps+892)) (by omega)
      rw [hr]
      dsimp only [j]
      rw [Nat.sub_sub,←Nat.add_assoc,show 14+14*n = 14*(n+1) by omega]

private theorem prepared_eq (s : MachineState) (hp : s.pc=5780) (hsp : s.getReg .x2=16776128) :
    ShrincsSignForsRecovery.entry.toState s 5780 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm
private theorem compression_eq (s : MachineState) (hp : s.pc=6048) (hsp : s.getReg .x2=16776128) :
    ShrincsSignForsRootCompression.entry.toState s 6048 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

open ShrincsSignForsRecovery (recovery afterGeneration completed)

theorem recovered (h : Hash) (s : MachineState) (hp : s.pc=5780) (hsp : s.getReg .x2=16776128) (fuel : Nat) :
    calls h (execute ShrincsMachine.signImage (fuel+154188) s) = 141+calls h (execute ShrincsMachine.signImage (fuel+151530-(recovery h s).steps) (completed h s)) := by
  have hb := (ShrincsSignForsRecoveryLoop.ten_bounds h (ShrincsSignForsRecovery.prepare.res.toState s)).1
  change (recovery h s).steps ≤ 151530 at hb
  have ht := (ShrincsSignForsRecovery.prepare_steps s).execute (fuel+2650+151530)
  rw [prepared_eq s hp hsp] at ht
  rw [show fuel+154188 = (fuel+2650+151530)+8 by omega,ht,calls_map,
    loop h 10 0 _ (ShrincsSignForsRecovery.initialized s) rfl (by decide) (fuel+2650+151530) (by omega)]
  change 140+calls h (execute ShrincsMachine.signImage (fuel+2650+151530-(recovery h s).steps) (recovery h s).state) = _
  have hc := ShrincsSignForsRootCompression.execute_compression (recovery h s).state (fuel+151530-(recovery h s).steps)
  rw [compression_eq _ (ShrincsSignForsRecovery.recovery_pc h s) (ShrincsSignForsRecovery.recovery_stack h s)] at hc
  rw [show fuel+2650+151530-(recovery h s).steps=(fuel+151530-(recovery h s).steps)+2650 by omega,hc,query_bind,calls_map,←Nat.add_assoc]
  rfl

theorem entry (h : Hash) (s : MachineState) (fuel : Nat) :
    533436+calls h (execute ShrincsMachine.signImage (fuel+151530-(recovery h (afterGeneration h s)).steps) (ShrincsSignForsRecovery.result h s)) ≤
    calls h (execute ShrincsMachine.signImage (fuel+457971558) (ShrincsSignEntry.entry.toState s 4096)) := by
  have hv := ShrincsSignForsGeneration.execute_entry h s 0
  have hz (t : MachineState) : evalWithAnswerFn h (execute ShrincsMachine.signImage 0 t) = ⟨.unfinished,t,0,0⟩ := by simp only [execute,evalWithAnswerFn_pure]
  rw [Nat.zero_add,hz] at hv
  simp only [Execution.charge,Nat.add_zero] at hv
  have hl := ShrincsSecurityExecutionPrefix.lower h ShrincsMachine.signImage (ShrincsSignEntry.entry.toState s 4096)
    (afterGeneration h s) 457817370 618673575 537965 533295 (fuel+154188) hv (by decide)
  rw [recovered h (afterGeneration h s) (ShrincsSignForsGeneration.result_pc h s) (ShrincsSignForsGeneration.result_stack h s) fuel,
    show fuel+154188+457817370 = fuel+457971558 by omega,←Nat.add_assoc] at hl
  exact hl
end ShrincsGolfCandidate.ShrincsSecuritySignForsCosts
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignForsCosts.entry
