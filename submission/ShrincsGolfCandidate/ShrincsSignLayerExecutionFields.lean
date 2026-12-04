import ShrincsGolfCandidate.ShrincsSignLayerTermination
import ShrincsGolfCandidate.ShrincsSigningBounds
import ShrincsGolfCandidate.ShrincsSignLoadedInputs
/-! Induction on the five layers of the actual sign execution transports semantic state invariants to its output. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerExecutionFields
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignLayerInvariant (Invariant)
open ShrincsSignLayerNext (current next)
open ShrincsSignLayerSigning (trace)
open ShrincsSignLayerTermination (terminal execute_final)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem finish (hash : Hash) (P : Fin 5 → MachineState → Prop) (Q : MachineState → Prop)
    (advance : ∀ (l : Fin 4) (s : MachineState), Invariant (current l) s → P (current l) s →
      P (next l) (ShrincsSignLayerRecovery.result hash l (trace hash (current l) s).state))
    (last : ∀ s, Invariant 4 s → P 4 s → Q (terminal (trace hash 4 s).state))
    (n i : Nat) (s : MachineState) (hi : i < 5) (h : i+n = 5) (hn : 0 < n)
    (hs : Invariant ⟨i,hi⟩ s) (hP : P ⟨i,hi⟩ s) (fuel : Nat) :
    ∃ r : Execution, evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236514956*n+20) s) = r ∧ Q r.state := by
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
    have he := ShrincsSignLayerSigning.execute_signing hash layer s hs (fuel+236514956*n+20+443344)
    rw [htdef] at he
    rw [show fuel+236514956*n+20+443344+236071612 = fuel+236514956*(n+1)+20 by omega] at he
    by_cases hz : n = 0
    · subst n
      have hii : i = 4 := by omega
      subst i
      have hf : fuel+236514956*0+20+443344+453215-t.steps = (fuel+443344+453215-t.steps+15)+5 := by omega
      rw [hf] at he
      have hfini := congrArg (evalWithAnswerFn hash) (execute_final t.state hready (fuel+443344+453215-t.steps+15))
      simp only [evalWithAnswerFn_pure] at hfini
      have hp := last s hs hP
      change Q (terminal (trace hash layer s).state) at hp
      rw [htdef] at hp
      refine ⟨({exit := .success, state := terminal t.state, cycles := 5, compressions := 0} : Execution).charge
        (t.cycles+322862824) (t.blocks+291772), he.trans (congrArg
          (fun r : Execution => r.charge (t.cycles+322862824) (t.blocks+291772)) hfini), hp⟩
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
        (fuel+236514956*n+20+453215-t.steps)
      rw [hwdef, hadef, hudef] at hr
      rw [show fuel+236514956*n+20+443344+453215-t.steps =
        (fuel+236514956*n+20+453215-t.steps)+443344 by omega] at he
      have hnext := ShrincsSignLayerRecovery.result_invariant hash l t.state hready
      rw [hudef] at hnext
      have hp := advance l s hs hP
      change P (next l) (ShrincsSignLayerRecovery.result hash l (trace hash layer s).state) at hp
      rw [htdef, hudef] at hp
      obtain ⟨r,heq,hq⟩ := ih (i+1) u (by omega) (by omega) (by omega) hnext hp
        (fuel+453215-t.steps+425250-w.steps+9873-a.steps)
      rw [show fuel+236514956*n+20+453215-t.steps+425250-w.steps+9873-a.steps =
        (fuel+453215-t.steps+425250-w.steps+9873-a.steps)+236514956*n+20 by omega] at hr
      have hj := hr.trans (congrArg (fun r : Execution => r.charge (w.cycles+a.cycles+11220) (w.blocks+19)) heq)
      refine ⟨(r.charge (w.cycles+a.cycles+11220) (w.blocks+19)).charge
        (t.cycles+322862824) (t.blocks+291772), he.trans (congrArg
          (fun r : Execution => r.charge (t.cycles+322862824) (t.blocks+291772)) hj), hq⟩


private theorem entry_witness (hash : Hash) (s : MachineState) (Q : MachineState → Prop)
    (layers : ∀ fuel : Nat, ∃ r : Execution, evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236514956*5+20) (ShrincsSignForsRecovery.result hash s)) = r ∧ Q r.state) (fuel : Nat) :
    ∃ r : Execution,
      evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+2805938873)
        (ShrincsSignEntry.entry.toState s 4096)) = r ∧
      Q r.state := by
  generalize htdef : ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s) = t
  have ht := ShrincsSignForsRecoveryLoop.ten_bounds hash
    (ShrincsSignForsRecovery.prepare.res.toState (ShrincsSignForsRecovery.afterGeneration hash s))
  change (ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s)).steps ≤ 147328 ∧
    (ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s)).cycles ≤ 187992 at ht
  rw [htdef] at ht
  generalize hudef : ShrincsSignForsRecovery.result hash s = u
  have he := ShrincsSignForsRecovery.execute_entry hash s (fuel+1182574800)
  rw [htdef, hudef] at he
  rw [show fuel+1182574800+1623364073 = fuel+2805938873 by omega] at he
  obtain ⟨r,hr,hq⟩ := layers (fuel+147328-t.steps)
  rw [hudef] at hr
  rw [show fuel+1182574800+147328-t.steps = (fuel+147328-t.steps)+236514956*5+20 by omega] at he
  refine ⟨r.charge (t.cycles+2180879727) 1865214,
    he.trans (congrArg (fun r : Execution => r.charge (t.cycles+2180879727) 1865214) hr), hq⟩

private theorem entry_eq (s : MachineState) (hp : s.pc = 4096) (hsp : s.getReg .x2 = 16777216) :
    ShrincsSignEntry.entry.toState s 4096 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

private theorem property_of_witness (e : Execution) (Q : MachineState → Prop)
    (h : ∃ r : Execution, e = r ∧ Q r.state) : Q e.state := by
  obtain ⟨_,rfl,hq⟩ := h; exact hq

theorem loaded (hash : Hash) (sk : SecretKey) (msg : Message) (Q : MachineState → Prop)
    (layers : ∀ fuel : Nat, ∃ r : Execution, evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236514956*5+20)
      (ShrincsSignForsRecovery.result hash (ShrincsSignLoadedInputs.loaded sk msg))) = r ∧ Q r.state) :
    Q (evalWithAnswerFn hash (execute ShrincsMachine.signImage CYCLE_LIMIT (ShrincsSignLoadedInputs.loaded sk msg))).state := by
  let s := ShrincsSignLoadedInputs.loaded sk msg
  have h := entry_witness hash s Q layers (CYCLE_LIMIT-2805938873)
  rw [Nat.sub_add_cancel (by decide : 2805938873 ≤ CYCLE_LIMIT)] at h
  have hp : s.pc = 4096 := by
    simp [s,ShrincsSignLoadedInputs.loaded, initialState, inputBuffers, MachineState.pc_writeBytesAsWords, initialMachine]
  rw [entry_eq _ hp rfl] at h
  exact property_of_witness (evalWithAnswerFn hash (execute ShrincsMachine.signImage CYCLE_LIMIT s)) Q h
end ShrincsGolfCandidate.ShrincsSignLayerExecutionFields
#print axioms ShrincsGolfCandidate.ShrincsSignLayerExecutionFields.finish
#print axioms ShrincsGolfCandidate.ShrincsSignLayerExecutionFields.loaded
