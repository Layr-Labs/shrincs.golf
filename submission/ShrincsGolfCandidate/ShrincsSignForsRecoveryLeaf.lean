import ShrincsGolfCandidate.ShrincsSignEntry

/-! Hash each selected FORS secret and enter its authentication routine. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def entry (tree : Fin 10) : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776128)
  let regs := regs.set .x18 (.c (BitVec.ofNat 64 (240+224*tree.val)))
  let regs := regs.set .x21 (.c (BitVec.ofNat 64 (4*tree.val)))
  let regs := regs.set .x23 (.c 16776208)
  { SymState.init with regs := regs.set .x24 (.c 3) }

shrincs_block frame0 := pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry 0)
shrincs_block frame1 := pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry 1)
shrincs_block frame2 := pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry 2)
shrincs_block frame3 := pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry 3)
shrincs_block frame4 := pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry 4)
shrincs_block frame5 := pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry 5)
shrincs_block frame6 := pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry 6)
shrincs_block frame7 := pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry 7)
shrincs_block frame8 := pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry 8)
shrincs_block frame9 := pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry 9)

def frame (tree : Fin 10) : Result :=
  match tree.val with
  | 0 => frame0.res
  | 1 => frame1.res
  | 2 => frame2.res
  | 3 => frame3.res
  | 4 => frame4.res
  | 5 => frame5.res
  | 6 => frame6.res
  | 7 => frame7.res
  | 8 => frame8.res
  | _ => frame9.res

theorem computed (tree : Fin 10) :
    pathRun {} ShrincsMachine.signImage 0 2000 5812 (entry tree) = some (frame tree) := by
  fin_cases tree
  · exact frame0
  · exact frame1
  · exact frame2
  · exact frame3
  · exact frame4
  · exact frame5
  · exact frame6
  · exact frame7
  · exact frame8
  · exact frame9

theorem frame_steps (tree : Fin 10) (s : MachineState) :
    Steps ShrincsMachine.signImage ((entry tree).toState s 5812) 595 595 ((frame tree).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ (computed tree)
    ((Oblig.all_iff s (frame tree).st.obl).mp (by fin_cases tree <;> exact True.intro))).1
  have counts : (frame tree).steps = 595 ∧ (frame tree).cycles = 595 := by
    fin_cases tree <;> exact ⟨rfl,rfl⟩
  exact h.of_eq counts.1 counts.2

theorem frame_fetch (tree : Fin 10) (s : MachineState) :
    fetch ShrincsMachine.signImage ((frame tree).toState s) = some (.base .ECALL) := by
  apply (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ (computed tree)
    ((Oblig.all_iff s (frame tree).st.obl).mp (by fin_cases tree <;> exact True.intro))).2.2
  fin_cases tree <;> rfl

def returnEntry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16774816)).set .x1 (.c 5872) }

shrincs_block returnFrame := pathRun {} ShrincsMachine.signImage 9296 300 8292 returnEntry

theorem return_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (returnEntry.toState s 8292) 219 219 (returnFrame.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 9296 s _ _ _ _ returnFrame
    (by simp [returnFrame.res, Oblig.holds])).1

def returned (tree : Fin 10) (s : MachineState) (answer : BitVec 256) : MachineState :=
  returnFrame.res.toState (writeHash ((frame tree).toState s) answer)

private theorem return_entry_eq (s : MachineState) (hp : s.pc = 8292)
    (hsp : s.getReg .x2 = 16774816) (hr : s.getReg .x1 = 5872) :
    returnEntry.toState s 8292 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hr.symm | rfl
  · exact hp.symm

theorem execute_leaf (tree : Fin 10) (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+815) ((entry tree).toState s 5812) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput ((frame tree).toState s))
      (fun r : Execution => r.charge 1114 1) <$>
        execute ShrincsMachine.signImage fuel (returned tree s answer)) := by
  have h0 : ((frame tree).toState s).getReg .x5 = 0 := by fin_cases tree <;> rfl
  have h10 : ((frame tree).toState s).getReg .x10 = 16775480 := by fin_cases tree <;> rfl
  have h11 : ((frame tree).toState s).getReg .x11 = 64 := by fin_cases tree <;> rfl
  have h12 : ((frame tree).toState s).getReg .x12 = 16775448 := by fin_cases tree <;> rfl
  have hv : hashArgumentsValid ((frame tree).toState s) = true := by
    simp only [hashArgumentsValid, h10, h11, h12]
    decide
  have hb : (hashInput ((frame tree).toState s)).blocks = 1 := by
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+815 = ((fuel+219)+1)+595 by omega, (frame_steps tree s).execute,
    ShrincsRv.execute_hash _ (frame_fetch tree s) h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]
  congr 1
  funext answer
  have he : returnEntry.toState (writeHash ((frame tree).toState s) answer) 8292 =
      writeHash ((frame tree).toState s) answer := by
    apply return_entry_eq <;> fin_cases tree <;> rfl
  have hs := (return_steps (writeHash ((frame tree).toState s) answer)).execute fuel
  rw [he] at hs
  rw [hs, Functor.map_map]
  simp only [charge_charge]
  rfl

theorem returned_arguments (tree : Fin 10) (s : MachineState) (answer : BitVec 256) :
    (returned tree s answer).pc = 9296 ∧
    (returned tree s answer).getReg .x2 = 16776128 ∧
    (returned tree s answer).getReg .x1 = 5908 ∧
    (returned tree s answer).getReg .x13 = 13 ∧
    (returned tree s answer).getReg .x12 = BitVec.ofNat 64 (256+224*tree.val) := by
  fin_cases tree <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignForsRecoveryLeaf
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryLeaf.execute_leaf
