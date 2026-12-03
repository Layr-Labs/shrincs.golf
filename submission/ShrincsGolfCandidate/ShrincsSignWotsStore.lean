import ShrincsGolfCandidate.ShrincsSignWotsSelect

/-! Store a WOTS signature element and advance its outer counter. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsStore
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def entry (i : Fin 35) : SymState :=
  let regs := RegFile.init.set .x26 (.c 35)
  { SymState.init with regs := regs.set .x19 (.c (BitVec.ofNat 64 i.val)) }
def stop (i : Fin 35) : Word := if i.val = 34 then 5576 else 5436
shrincs_block first := pathRun {} ShrincsMachine.signImage 5436 100 5412 (entry 0)
def frame (i : Fin 35) : Result :=
  (pathRun {} ShrincsMachine.signImage (stop i) 100 5412 (entry i)).getD first.res

theorem computed (i : Fin 35) :
    pathRun {} ShrincsMachine.signImage (stop i) 100 5412 (entry i) = some (frame i) := by
  fin_cases i <;> rfl

theorem obligation_list (i : Fin 35) : (frame i).st.obl =
    [.valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+8)⟩ 8,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val)⟩ 8] := by
  fin_cases i <;> rfl

theorem obligations (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x21).toNat+560 ≤ 6000) (ha : (s.getReg .x21).toNat % 8 = 0) :
    (frame i).obligs s := by
  change Oblig.all s (frame i).st.obl
  rw [obligation_list]
  simp only [Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid,
    MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hi := i.isLt
  norm_num only at *
  omega

theorem steps (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x21).toNat+560 ≤ 6000) (ha : (s.getReg .x21).toNat % 8 = 0) :
    Steps ShrincsMachine.signImage ((entry i).toState s 5412) 6 6 ((frame i).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage (stop i) s _ _ _ _ (computed i)
    ((Oblig.all_iff s (frame i).st.obl).mp (obligations s i hb ha))).1
  have hn : (frame i).steps = 6 ∧ (frame i).cycles = 6 := by
    fin_cases i <;> exact ⟨rfl,rfl⟩
  exact h.of_eq hn.1 hn.2

theorem pc (s : MachineState) (i : Fin 35) : ((frame i).toState s).pc = stop i := by
  fin_cases i <;> rfl

theorem counter (s : MachineState) (i : Fin 35) :
    ((frame i).toState s).getReg .x19 = BitVec.ofNat 64 (i.val+1) := by
  fin_cases i <;> rfl

theorem entry_eq (s : MachineState) (i : Fin 35) (hp : s.pc = 5412)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (hl : s.getReg .x26 = 35) :
    (entry i).toState s 5412 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hc.symm | exact hl.symm | rfl
  · exact hp.symm

end ShrincsGolfCandidate.ShrincsSignWotsStore
#print axioms ShrincsGolfCandidate.ShrincsSignWotsStore.steps
