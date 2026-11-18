import ShrincsGolfCandidate.ShrincsSignChainExecution

/-! Store each signing leaf endpoint and advance to the next chain. -/
namespace ShrincsGolfCandidate.ShrincsSignEndpoint
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def pointerCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 1242 |>.take 2
shrincs_block pointer := symRun {} pointerCode 9064 2

def storeCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 1244 |>.take 32
shrincs_block storeEndpoint := symRun {} storeCode 9072 32

private theorem pointer_code : CodeAt ShrincsMachine.signImage 9064 pointerCode := by
  unfold CodeAt pointerCode
  decide
private theorem store_code : CodeAt ShrincsMachine.signImage 9072 storeCode := by
  unfold CodeAt storeCode
  decide

theorem pointer_steps (s : MachineState) (hp : s.pc = 9064) :
    Steps ShrincsMachine.signImage s 2 2 (pointer.res.toState s) := by
  apply symRun_sound pointer pointer_code s hp
  exact True.intro

def address (depth : Fin 10) (i : Fin 35) : Nat := stack depth+32+16*i.val

theorem pointer_value (s : MachineState) (depth : Fin 10) (i : Fin 35)
    (hi : s.getReg .x19 = BitVec.ofNat 64 i.val)
    (hb : s.getReg .x22 = BitVec.ofNat 64 (stack depth+32)) :
    (pointer.res.toState s).getReg .x12 = BitVec.ofNat 64 (address depth i) := by
  change s.getReg .x22 + (s.getReg .x19 <<< 4) = _
  rw [hi,hb]
  fin_cases depth <;> fin_cases i <;> rfl

theorem store_steps (s : MachineState) (depth : Fin 10) (i : Fin 35)
    (hp : s.pc = 9072) (ha : s.getReg .x12 = BitVec.ofNat 64 (address depth i)) :
    Steps ShrincsMachine.signImage s 32 32 (storeEndpoint.res.toState s) := by
  apply symRun_sound storeEndpoint store_code s hp
  simp only [Result.obligs, Oblig.all_iff, storeEndpoint.res, Oblig.holds, Addr.eval, E.eval, ha]
  fin_cases depth <;> fin_cases i <;>
    simp [E.eval, ha, address, stack, accessValid, rangeValid, MEMORY_BYTES]

def result (s : MachineState) : MachineState := storeEndpoint.res.toState (pointer.res.toState s)

theorem endpoint_steps (s : MachineState) (depth : Fin 10) (i : Fin 35)
    (hp : s.pc = 9064) (hi : s.getReg .x19 = BitVec.ofNat 64 i.val)
    (hb : s.getReg .x22 = BitVec.ofNat 64 (stack depth+32)) :
    Steps ShrincsMachine.signImage s 34 34 (result s) :=
  (pointer_steps s hp).trans (store_steps (pointer.res.toState s) depth i rfl (pointer_value s depth i hi hb))

def nextPc (i : Fin 35) : Word := if i.val = 34 then 9200 else 8940

theorem next_counter (s : MachineState) (i : Fin 35) (hi : s.getReg .x19 = BitVec.ofNat 64 i.val) :
    (result s).getReg .x19 = BitVec.ofNat 64 (i.val+1) := by
  change s.getReg .x19 + 1#64 = _
  rw [hi]
  fin_cases i <;> rfl

theorem store_pc (s : MachineState) (i : Fin 35) (hi : s.getReg .x19 = BitVec.ofNat 64 i.val)
    (hl : s.getReg .x23 = 35) : (storeEndpoint.res.toState s).pc = nextPc i := by
  simp only [Result.toState, SymState.toState, storeEndpoint.res, E.eval, BinOp.eval, CmpOp.eval, hi, hl]
  fin_cases i <;> rfl

theorem next_pc (s : MachineState) (i : Fin 35) (hi : s.getReg .x19 = BitVec.ofNat 64 i.val)
    (hl : s.getReg .x23 = 35) : (result s).pc = nextPc i :=
  store_pc (pointer.res.toState s) i hi hl

theorem next_stack (s : MachineState) : (result s).getReg .x2 = s.getReg .x2 := rfl

theorem preserved (s : MachineState) (r : Fin 8) (hr : r.val ≠ 3) :
    (result s).getReg (ShrincsSignChainPreserved.reg r) =
      s.getReg (ShrincsSignChainPreserved.reg r) := by
  fin_cases r <;> try contradiction
  all_goals rfl

end ShrincsGolfCandidate.ShrincsSignEndpoint
#print axioms ShrincsGolfCandidate.ShrincsSignEndpoint.endpoint_steps
#print axioms ShrincsGolfCandidate.ShrincsSignEndpoint.next_pc
