import ShrincsGolfCandidate.ShrincsSignLayerSigning
import ShrincsGolfCandidate.ShrincsSignLayerRecovery

/-! Termination and uniform costs for the remaining hypertree layers. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerTermination
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsSignLayerInvariant
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def terminal (s : MachineState) : MachineState :=
  ShrincsSignLayerControl.terminal ((ShrincsSignLayerControl.branch 4).toState s)

theorem execute_final (s : MachineState) (hs : Signed 4 s) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+20) s =
      pure {exit := .success, state := terminal s, cycles := 5, compressions := 0} := by
  have hb := (ShrincsSignLayerControl.branch_steps s 4 hs.pc hs.layerIndex).execute (fuel+18)
  have hc := ShrincsSignLayerInvariant.branch 4 s hs.toContext
  have he := ShrincsSignLayerControl.execute_exit ((ShrincsSignLayerControl.branch 4).toState s) (fuel+15)
    (by rfl) hc.stack
  rw [show fuel+20 = (fuel+18)+2 by omega, hb, show fuel+18 = (fuel+15)+3 by omega, he]
  simp only [Functor.map, Pure.pure, Execution.charge]
  rfl

theorem finish (hash : Hash) (n i : Nat) (s : MachineState)
    (hi : i < 5) (h : i+n = 5) (hn : 0 < n) (hs : Invariant ⟨i,hi⟩ s) (fuel : Nat) :
    ∃ r : Execution,
      evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236514972*n+20) s) = r ∧
      r.exit = .success ∧ r.cycles ≤ 324618648*n+20 ∧ r.compressions ≤ 292876*n := by
  induction n generalizing i s fuel with
  | zero => omega
  | succ n ih =>
    let layer : Fin 5 := ⟨i,hi⟩
    generalize htdef : ShrincsSignLayerSigning.trace hash layer s = t
    have ht := ShrincsSignWotsLoop.all_bounds hash (ShrincsSignLayerSigning.prepared hash layer s)
    change (ShrincsSignLayerSigning.trace hash layer s).steps ≤ 453215 ∧
      (ShrincsSignLayerSigning.trace hash layer s).cycles ≤ 620655 ∧
      (ShrincsSignLayerSigning.trace hash layer s).blocks ≤ 560 at ht
    rw [htdef] at ht
    have hready := ShrincsSignLayerSigning.result_signed hash layer s hs
    rw [htdef] at hready
    have he := ShrincsSignLayerSigning.execute_signing hash layer s hs (fuel+236514972*n+20+443360)
    rw [htdef] at he
    rw [show fuel+236514972*n+20+443360+236071612 = fuel+236514972*(n+1)+20 by omega] at he
    by_cases hz : n = 0
    · subst n
      have hii : i = 4 := by omega
      subst i
      have hf : fuel+236514972*0+20+443360+453215-t.steps = (fuel+443360+453215-t.steps)+20 := by omega
      rw [hf] at he
      have hfini := congrArg (evalWithAnswerFn hash) (execute_final t.state hready (fuel+443360+453215-t.steps))
      simp only [evalWithAnswerFn_pure] at hfini
      refine ⟨({exit := .success, state := terminal t.state, cycles := 5, compressions := 0} : Execution).charge
        (t.cycles+322862824) (t.blocks+291772), he.trans (congrArg
          (fun r : Execution => r.charge (t.cycles+322862824) (t.blocks+291772)) hfini), rfl, ?_, ?_⟩
      · change (t.cycles+322862824)+5 ≤ 324618648*(0+1)+20
        omega
      · change (t.blocks+291772)+0 ≤ 292876*(0+1)
        omega
    · have hfour : i < 4 := by omega
      let l : Fin 4 := ⟨i,hfour⟩
      generalize hwdef : ShrincsSignLayerRecovery.wots hash l t.state = w
      generalize hadef : ShrincsSignLayerRecovery.auth hash l t.state = a
      generalize hudef : ShrincsSignLayerRecovery.result hash l t.state = u
      have hw := ShrincsSignWotsRecoveryLoop.all_bounds hash (ShrincsSignLayerRecovery.prepared l t.state)
      change (ShrincsSignLayerRecovery.wots hash l t.state).steps ≤ 425250 ∧
        (ShrincsSignLayerRecovery.wots hash l t.state).cycles ≤ 582225 ∧
        (ShrincsSignLayerRecovery.wots hash l t.state).blocks ≤ 525 at hw
      rw [hwdef] at hw
      have ha := ShrincsSignAuthCost.walk_bounds hash 9
        (ShrincsSignXmssAuthSetup.setup.res.toState (ShrincsSignXmssRecovery.called hash
          (ShrincsSignLayerRecovery.wots hash l t.state).state))
      change (ShrincsSignLayerRecovery.auth hash l t.state).steps ≤ 9873 ∧
        (ShrincsSignLayerRecovery.auth hash l t.state).cycles ≤ 12564 at ha
      rw [hadef] at ha
      have hr := ShrincsSignLayerRecovery.execute_recovery hash l t.state hready
        (fuel+236514972*n+20+453215-t.steps)
      rw [hwdef, hadef, hudef] at hr
      rw [show fuel+236514972*n+20+443360+453215-t.steps =
        (fuel+236514972*n+20+453215-t.steps)+443360 by omega] at he
      have hnext := ShrincsSignLayerRecovery.result_invariant hash l t.state hready
      rw [hudef] at hnext
      obtain ⟨r,heq,hex,hcy,hbl⟩ := ih (i+1) u (by omega) (by omega) (by omega) hnext
        (fuel+453215-t.steps+425250-w.steps+9873-a.steps)
      rw [show fuel+236514972*n+20+453215-t.steps+425250-w.steps+9873-a.steps =
        (fuel+453215-t.steps+425250-w.steps+9873-a.steps)+236514972*n+20 by omega] at hr
      have hj := hr.trans (congrArg (fun r : Execution => r.charge (w.cycles+a.cycles+11236) (w.blocks+19)) heq)
      refine ⟨(r.charge (w.cycles+a.cycles+11236) (w.blocks+19)).charge
        (t.cycles+322862824) (t.blocks+291772), he.trans (congrArg
          (fun r : Execution => r.charge (t.cycles+322862824) (t.blocks+291772)) hj), hex, ?_, ?_⟩
      · change (t.cycles+322862824)+((w.cycles+a.cycles+11236)+r.cycles) ≤ 324618648*(n+1)+20
        omega
      · change (t.blocks+291772)+((w.blocks+19)+r.compressions) ≤ 292876*(n+1)
        omega

end ShrincsGolfCandidate.ShrincsSignLayerTermination
#print axioms ShrincsGolfCandidate.ShrincsSignLayerTermination.finish
