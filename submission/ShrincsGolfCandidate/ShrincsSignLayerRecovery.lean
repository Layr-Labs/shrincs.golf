import ShrincsGolfCandidate.ShrincsSignLayerNext

/-! Recover one signed layer and enter the next layer's sibling generation. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerRecovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsSignLayerInvariant
open ShrincsSignLayerNext (current next)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def branched (layer : Fin 4) (s : MachineState) : MachineState :=
  (ShrincsSignLayerControl.branch (current layer)).toState s
def prepared (layer : Fin 4) (s : MachineState) : MachineState :=
  ShrincsSignWotsRecoveryDecode.prepare.res.toState (branched layer s)
def wots (hash : Hash) (layer : Fin 4) (s : MachineState) : ShrincsSignWotsRecoveryLoop.Trace :=
  ShrincsSignWotsRecoveryLoop.run hash 35 0 (prepared layer s)
def auth (hash : Hash) (layer : Fin 4) (s : MachineState) : ShrincsSignAuthCost.Trace :=
  ShrincsSignXmssRecovery.trace hash (wots hash layer s).state
def result (hash : Hash) (layer : Fin 4) (s : MachineState) : MachineState :=
  ShrincsSignLayerNext.result (ShrincsSignXmssRecovery.result hash (wots hash layer s).state)

theorem branched_pc (layer : Fin 4) (s : MachineState) : (branched layer s).pc = 6848 := by
  rw [branched, ShrincsSignLayerControl.branch_pc]
  exact if_neg (by have := layer.isLt; dsimp only [current]; omega)

theorem branched_pointer (layer : Fin 4) (s : MachineState) :
    (branched layer s).getReg .x21 = s.getReg .x21 := by fin_cases layer <;> rfl

theorem prepared_context (layer : Fin 4) (s : MachineState) (hs : Signed (current layer) s) :
    Context (current layer) (prepared layer s) :=
  ShrincsSignLayerInvariant.recovery_decode _ _ (ShrincsSignLayerInvariant.branch _ s hs.toContext)

theorem prepared_invariant (layer : Fin 4) (s : MachineState) (hs : Signed (current layer) s) :
    ShrincsSignWotsRecoveryInvariant.Invariant 0 (prepared layer s) :=
  ShrincsSignLayerInvariant.recovery_prepared _ _ (ShrincsSignLayerInvariant.branch _ s hs.toContext)
    ((branched_pointer layer s).trans hs.pointer)

theorem wots_context (hash : Hash) (layer : Fin 4) (s : MachineState) (hs : Signed (current layer) s) :
    Context (current layer) (wots hash layer s).state :=
  ShrincsSignLayerInvariant.recovery hash _ _ (prepared_context layer s hs) (prepared_invariant layer s hs)

theorem wots_pointer (hash : Hash) (layer : Fin 4) (s : MachineState) (hs : Signed (current layer) s) :
    (wots hash layer s).state.getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val) := by
  have hw : (wots hash layer s).state.getReg .x21 = (prepared layer s).getReg .x21 := by
    simpa only [wots, ShrincsSignWotsLoopPreserved.reg] using
      ShrincsSignWotsLoopPreserved.recovery hash 35 0 (prepared layer s) (by decide)
        (prepared_invariant layer s hs) (⟨3,by decide⟩ : Fin 9)
  have hd : (prepared layer s).getReg .x21 = (branched layer s).getReg .x21 := rfl
  exact hw.trans (hd.trans ((branched_pointer layer s).trans hs.pointer))

theorem result_invariant (hash : Hash) (layer : Fin 4) (s : MachineState) (hs : Signed (current layer) s) :
    Invariant (next layer) (result hash layer s) :=
  ShrincsSignLayerNext.invariant layer _
    (ShrincsSignLayerInvariant.root hash _ _ (wots_context hash layer s hs) (wots_pointer hash layer s hs))

private theorem combine_prepare (r : Execution) (c b : Nat) :
    ((r.charge c b).charge 193 0).charge 2 0 = r.charge (c+195) b := by
  simp only [charge_charge, Nat.zero_add]
  congr 1
  omega

theorem execute_wots (hash : Hash) (layer : Fin 4) (s : MachineState)
    (hs : Signed (current layer) s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+425445) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+425250-(wots hash layer s).steps) (wots hash layer s).state)).charge
        ((wots hash layer s).cycles+195) (wots hash layer s).blocks := by
  have hb := (ShrincsSignLayerControl.branch_steps s (current layer) hs.pc hs.layerIndex).execute (fuel+425443)
  have hd := ShrincsSignWotsRecoveryDecode.execute_prepare (branched layer s) (branched_pc layer s)
    (ShrincsSignLayerInvariant.branch _ s hs.toContext).stack (fuel+425250)
  have hw := ShrincsSignWotsRecoveryLoop.execute_all hash (prepared layer s) (prepared_invariant layer s hs) rfl fuel
  have hj : evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+425443) (branched layer s)) =
      ((evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+425250-(wots hash layer s).steps) (wots hash layer s).state)).charge
        (wots hash layer s).cycles (wots hash layer s).blocks).charge 193 0 := by
    rw [show fuel+425443 = (fuel+425250)+193 by omega, hd, evalWithAnswerFn_map]
    exact congrArg (fun r : Execution => r.charge 193 0) hw
  rw [show fuel+425445 = (fuel+425443)+2 by omega, hb, evalWithAnswerFn_map]
  exact (congrArg (fun r : Execution => r.charge 2 0) hj).trans (combine_prepare _ _ _)

private theorem combine_root (r : Execution) (c : Nat) :
    (r.charge 20 0).charge (c+11021) 19 = r.charge (c+11041) 19 := by
  simp only [charge_charge, Nat.add_zero]

theorem execute_root (hash : Hash) (layer : Fin 4) (s : MachineState)
    (hs : Context (current layer) s) (hp : s.pc = 6152)
    (hptr : s.getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val)) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+17915) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+9873-(ShrincsSignXmssRecovery.trace hash s).steps)
        (ShrincsSignLayerNext.result (ShrincsSignXmssRecovery.result hash s)))).charge
        ((ShrincsSignXmssRecovery.trace hash s).cycles+11041) 19 := by
  have ht := ShrincsSignAuthCost.walk_bounds hash 9
    (ShrincsSignXmssAuthSetup.setup.res.toState (ShrincsSignXmssRecovery.called hash s))
  change (ShrincsSignXmssRecovery.trace hash s).steps ≤ 9873 ∧ _ at ht
  have hr := ShrincsSignXmssRecovery.execute_recovery hash s (current layer) hp hs.stack hptr (fuel+20)
  have hn := (ShrincsSignLayerControl.advance_steps (ShrincsSignXmssRecovery.result hash s)
    (ShrincsSignXmssRecovery.result_pc hash s (current layer) hptr)
    (ShrincsSignXmssRecovery.result_stack hash s (current layer) hptr)).execute
      (fuel+9873-(ShrincsSignXmssRecovery.trace hash s).steps)
  rw [show fuel+20+17895 = fuel+17915 by omega] at hr
  rw [show fuel+20+9873-(ShrincsSignXmssRecovery.trace hash s).steps =
    (fuel+9873-(ShrincsSignXmssRecovery.trace hash s).steps)+20 by omega] at hr
  have he := congrArg (evalWithAnswerFn hash) hn
  simp only [evalWithAnswerFn_map] at he
  exact hr.trans ((congrArg (fun r : Execution => r.charge ((ShrincsSignXmssRecovery.trace hash s).cycles+11021) 19) he).trans
    (combine_root _ _))

private theorem combine_recovery (r : Execution) (w a b : Nat) :
    (r.charge (a+11041) 19).charge (w+195) b = r.charge (w+a+11236) (b+19) := by
  simp only [charge_charge]
  congr 1
  omega

theorem execute_recovery (hash : Hash) (layer : Fin 4) (s : MachineState)
    (hs : Signed (current layer) s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+443360) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+425250-(wots hash layer s).steps+9873-(auth hash layer s).steps)
        (result hash layer s))).charge
        ((wots hash layer s).cycles+(auth hash layer s).cycles+11236) ((wots hash layer s).blocks+19) := by
  have ht := (ShrincsSignWotsRecoveryLoop.all_bounds hash (prepared layer s)).1
  change (wots hash layer s).steps ≤ 425250 at ht
  have hw := execute_wots hash layer s hs (fuel+17915)
  rw [show fuel+17915+425445 = fuel+443360 by omega] at hw
  rw [show fuel+17915+425250-(wots hash layer s).steps =
    (fuel+425250-(wots hash layer s).steps)+17915 by omega] at hw
  have hr := execute_root hash layer (wots hash layer s).state (wots_context hash layer s hs)
    (ShrincsSignWotsRecoveryLoop.pc hash 35 0 _ (by decide) (by decide) (prepared_invariant layer s hs))
    (wots_pointer hash layer s hs) (fuel+425250-(wots hash layer s).steps)
  exact hw.trans ((congrArg (fun r : Execution => r.charge ((wots hash layer s).cycles+195) (wots hash layer s).blocks) hr).trans
    (combine_recovery _ _ _ _))

end ShrincsGolfCandidate.ShrincsSignLayerRecovery
#print axioms ShrincsGolfCandidate.ShrincsSignLayerRecovery.execute_recovery
#print axioms ShrincsGolfCandidate.ShrincsSignLayerRecovery.result_invariant
