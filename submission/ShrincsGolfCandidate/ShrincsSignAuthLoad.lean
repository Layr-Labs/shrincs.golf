import ShrincsGolfCandidate.ShrincsSignAuthOrder

/-! The straight-line sibling loader and index-bit calculation.

Memory obligations are explicit: callers must establish alignment, valid
accesses, and separation of sibling data from the stack scratch words.
-/
namespace ShrincsGolfCandidate.ShrincsSignAuthLoad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16775840) }

shrincs_block loadSibling :=
  pathRun { noAlias := true } ShrincsMachine.signImage 9980 100 9652 entry

theorem load_steps (s : MachineState) (hmem : loadSibling.res.obligs s) :
    Steps ShrincsMachine.signImage (entry.toState s 9652) 82 82
      (loadSibling.res.toState s) :=
  (pathRun_sound { noAlias := true } ShrincsMachine.signImage 9980 s _ _ _ _
    loadSibling ((Oblig.all_iff s _).mp hmem)).1

shrincs_expr parityExpr := loadSibling.res.st.regs.get .x16

theorem parity (s : MachineState) :
    (loadSibling.res.toState s).getReg .x16 = s.getReg .x14 &&& 1 := by
  change (loadSibling.res.st.regs.get .x16).eval s = _
  rw [parityExpr]
  rfl

theorem preserved_node (s : MachineState) :
    (loadSibling.res.toState s).getReg .x10 = s.getReg .x10 ∧
    (loadSibling.res.toState s).getReg .x11 = s.getReg .x11 := by
  exact ⟨rfl, rfl⟩

shrincs_expr parentExpr :=
  ((readMem {} ⟨none, 16775952⟩ loadSibling.res.st.mem).getD (.c 0, [])).1

/-- The parent index uses the RV64 logical 32-bit shift required by the C source. -/
theorem parent_index (s : MachineState) :
    (loadSibling.res.toState s).getMem 16775952#64 =
      (((s.getReg .x14).setWidth 32 >>> 1).signExtend 64) := by
  have h := Result.toState_getMem_of_read loadSibling.res s
    (show readMem {} ⟨none, 16775952⟩ loadSibling.res.st.mem = some (parentExpr.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) parentExpr) (by simp [Oblig.all])
  change (loadSibling.res.toState s).getMem 16775952#64 = parentExpr.res.eval s at h
  rw [h]
  rfl

/-- Both possible branches are selected by the original index's low bit. -/
theorem branch_pc (s : MachineState) :
    (ShrincsSignAuthOrder.choose.res.toState (loadSibling.res.toState s)).pc =
      if s.getReg .x14 &&& 1 = 0 then 9404 else 9984 := by
  rw [ShrincsSignAuthOrder.choose_pc, parity]

/-- Sibling loading and branch selection retain an arbitrary continuation. -/
theorem execute_load_and_choose (s : MachineState) (hmem : loadSibling.res.obligs s)
    (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel + 83) (entry.toState s 9652) =
      (fun r : Execution => r.charge 83 0) <$>
        execute ShrincsMachine.signImage fuel
          (ShrincsSignAuthOrder.choose.res.toState (loadSibling.res.toState s)) := by
  have h := (load_steps s hmem).trans
    (ShrincsSignAuthOrder.choose_steps (loadSibling.res.toState s) (by rfl))
  exact h.execute fuel

end ShrincsGolfCandidate.ShrincsSignAuthLoad

#print axioms ShrincsGolfCandidate.ShrincsSignAuthLoad.load_steps
#print axioms ShrincsGolfCandidate.ShrincsSignAuthLoad.parity

#print axioms ShrincsGolfCandidate.ShrincsSignAuthLoad.execute_load_and_choose
#print axioms ShrincsGolfCandidate.ShrincsSignAuthLoad.parent_index
