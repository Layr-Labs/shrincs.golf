import ShrincsGolfCandidate.ShrincsXmssOffset

/-! The caller registers needed to start the following hypertree layer. -/
namespace ShrincsGolfCandidate.ShrincsLayerRegisters
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem endpoint_layer (s : MachineState) (i : Fin 35) :
    ((ShrincsWotsEndpoint.result i).toState s).getReg .x18 = s.getReg .x18 := by
  fin_cases i <;> rfl

private theorem branch_layer (s : MachineState) (d : Fin 16) :
    (ShrincsWotsChainExecution.branchState s d).getReg .x18 = s.getReg .x18 := by
  fin_cases d <;> rfl

private theorem loaded_layer (s : MachineState) (i : Fin 35) :
    (ShrincsWotsLoadedChain.loaded s i).getReg .x18 = s.getReg .x18 := by
  fin_cases i <;> rfl

theorem iteration_layer (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (ShrincsWotsIteration.next hash s i hd).getReg .x18 = s.getReg .x18 := by
  rw [ShrincsWotsIteration.next, endpoint_layer, ShrincsWotsIteration.trace,
    ShrincsWotsChainPreserved.body_preserved hash _ _ .x18 (by decide), branch_layer, loaded_layer]

theorem loop_layer (hash : Hash) (n i : Nat) (s : MachineState)
    (hs : ShrincsWotsOuterInvariant.Invariant i s) :
    (ShrincsWotsOuterLoop.run hash n i s hs).state.getReg .x18 = s.getReg .x18 := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 35
    · simp only [ShrincsWotsOuterLoop.run, dif_pos hi]
      exact (ih (i+1) _ (ShrincsWotsOuterInvariant.next_invariant hash s ⟨i, hi⟩ hs)).trans
        (iteration_layer hash s ⟨i, hi⟩ (hs.digits ⟨i, hi⟩))
    · simp only [ShrincsWotsOuterLoop.run, dif_neg hi]

def registers : List Reg := [.x18, .x22, .x23, .x24, .x25, .x26]

theorem compress_registers (s : MachineState) (a : BitVec 256) (h25 : s.getReg .x25 = 16776424)
    (r : Reg) (hr : r ∈ registers) :
    (ShrincsWotsCompressExecution.returned s a).getReg r = s.getReg r := by
  simp only [registers, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr <;> subst r <;> first | rfl | exact h25.symm

private theorem auth_saved_register (hash : Hash) (s : MachineState) (base : Nat)
    (hp : s.getReg .x27 = BitVec.ofNat 64 base) (j : Fin 12) :
    (ShrincsXmssAuthExecution.returned hash s).getReg (ShrincsForsAuthExit.savedReg ⟨j.val, by omega⟩) =
      s.getReg (ShrincsForsAuthExit.savedReg ⟨j.val, by omega⟩) := by
  change (ShrincsForsAuthExit.epilogue.res.toState
    (ShrincsXmssAuthCaller.completed hash (ShrincsXmssAuthExecution.called s))).getReg _ = _
  have h := ShrincsXmssAuthCaller.caller_registers hash (ShrincsXmssAuthExecution.called s)
    (base+560) (ShrincsXmssAuthExecution.auth_pointer s base hp) ⟨j.val, by omega⟩
  have hc : (ShrincsXmssAuthExecution.called s).getReg (ShrincsForsAuthExit.savedReg ⟨j.val, by omega⟩) =
      s.getReg (ShrincsForsAuthExit.savedReg ⟨j.val, by omega⟩) := by fin_cases j <;> rfl
  exact h.trans hc

theorem auth_registers (hash : Hash) (s : MachineState) (base : Nat)
    (hp : s.getReg .x27 = BitVec.ofNat 64 base) (r : Reg) (hr : r ∈ registers) :
    (ShrincsXmssAuthExecution.returned hash s).getReg r = s.getReg r := by
  simp only [registers, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr <;> subst r
  · simpa only [ShrincsForsAuthExit.savedReg] using auth_saved_register hash s base hp ⟨9, by decide⟩
  · simpa only [ShrincsForsAuthExit.savedReg] using auth_saved_register hash s base hp ⟨5, by decide⟩
  · simpa only [ShrincsForsAuthExit.savedReg] using auth_saved_register hash s base hp ⟨4, by decide⟩
  · simpa only [ShrincsForsAuthExit.savedReg] using auth_saved_register hash s base hp ⟨3, by decide⟩
  · simpa only [ShrincsForsAuthExit.savedReg] using auth_saved_register hash s base hp ⟨2, by decide⟩
  · simpa only [ShrincsForsAuthExit.savedReg] using auth_saved_register hash s base hp ⟨1, by decide⟩

theorem layer_registers (hash : Hash) (s : MachineState) (i : Fin 5) (r : Reg)
    (hr : r ∈ registers) :
    (ShrincsLayerExecution.returned hash s i).getReg r =
      (ShrincsLayerChains.trace hash s i).state.getReg r := by
  rw [ShrincsLayerExecution.returned, auth_registers hash _ (2480+704*i.val)
    (ShrincsLayerExecution.compressed_pointer hash s i) r hr]
  exact compress_registers _ _ (ShrincsLayerChains.exit_invariant hash s i).endpoints r hr

theorem layer_parameters (hash : Hash) (s : MachineState) (i : Fin 5) :
    let t := ShrincsLayerExecution.returned hash s i
    t.getReg .x18 = BitVec.ofNat 64 i.val ∧ t.getReg .x22 = 16776344 ∧
    t.getReg .x23 = 14 ∧ t.getReg .x24 = 15 ∧ t.getReg .x25 = 16776424 ∧ t.getReg .x26 = 35 := by
  dsimp only
  have h := ShrincsLayerChains.exit_invariant hash s i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [layer_registers hash s i .x18 (by decide), ShrincsLayerChains.trace, loop_layer]
    exact (ShrincsLayerPrepare.parameters s i).2.1
  · rw [layer_registers hash s i .x22 (by decide)]; exact h.digitsBase
  · rw [layer_registers hash s i .x23 (by decide)]; exact h.lastHash
  · rw [layer_registers hash s i .x24 (by decide)]; exact h.chainLimit
  · rw [layer_registers hash s i .x25 (by decide)]; exact h.endpoints
  · rw [layer_registers hash s i .x26 (by decide)]; exact h.count

end ShrincsGolfCandidate.ShrincsLayerRegisters
#print axioms ShrincsGolfCandidate.ShrincsLayerRegisters.layer_parameters
