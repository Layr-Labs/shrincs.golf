import ShrincsGolfCandidate.ShrincsSignWotsSecret

/-! Load a WOTS signing digit and select the empty or nonempty chain path. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsSelect
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def code : List (BitVec 32) := ShrincsMachine.signImage.code.drop 663 |>.take 5

def entry (i : Fin 35) : SymState :=
  let regs := (RegFile.init.set .x2 (.c 16776128)).set .x23 (.c 16776424)
  { SymState.init with regs := regs.set .x19 (.c (BitVec.ofNat 64 i.val)) }
shrincs_block first := symRunAux {} code 6748 5 (entry 0)
def frame (i : Fin 35) : Result :=
  (symRunAux {} code 6748 5 (entry i)).getD first.res

theorem computed (i : Fin 35) : symRunAux {} code 6748 5 (entry i) = some (frame i) := by
  fin_cases i <;> rfl

private theorem code_at : CodeAt ShrincsMachine.signImage 6748 code := by
  unfold CodeAt code
  decide

theorem steps (s : MachineState) (i : Fin 35) :
    Steps ShrincsMachine.signImage ((entry i).toState s 6748) 5 5 ((frame i).toState s) := by
  have h := (symRunAux_sound {} ShrincsMachine.signImage s code 6748 5 (entry i) (frame i)
    (computed i) code_at ((Oblig.all_iff s (frame i).st.obl).mp
      (by fin_cases i <;> exact True.intro))).1
  have hn : (frame i).steps = 5 ∧ (frame i).cycles = 5 := by
    fin_cases i <;> exact ⟨rfl,rfl⟩
  exact h.of_eq hn.1 hn.2

theorem loaded_digit (s : MachineState) (i : Fin 35) :
    ((frame i).toState s).getReg .x20 =
      (s.getByte (BitVec.ofNat 64 (16776424+i.val))).setWidth 64 := by
  fin_cases i <;> rfl

theorem pc (s : MachineState) (i : Fin 35) :
    ((frame i).toState s).pc =
      if (s.getByte (BitVec.ofNat 64 (16776424+i.val))).setWidth 64 = 0#64
      then 6564 else 6768 := by
  have hb : ((frame i).toState s).pc =
      if ((frame i).toState s).getReg .x20 == 0#64 then 6564 else 6768 := by
    fin_cases i <;> rfl
  rw [hb, loaded_digit]
  simp only [beq_iff_eq]

theorem entry_eq (s : MachineState) (i : Fin 35) (hp : s.pc = 6748)
    (hsp : s.getReg .x2 = 16776128) (hc : s.getReg .x19 = BitVec.ofNat 64 i.val)
    (hb : s.getReg .x23 = 16776424) : (entry i).toState s 6748 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hc.symm | exact hb.symm | rfl
  · exact hp.symm

end ShrincsGolfCandidate.ShrincsSignWotsSelect
#print axioms ShrincsGolfCandidate.ShrincsSignWotsSelect.steps
