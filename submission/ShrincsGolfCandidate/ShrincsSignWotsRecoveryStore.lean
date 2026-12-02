import ShrincsGolfCandidate.ShrincsSignWotsRecoveryLoad

/-! Store a WOTS endpoint and advance the outer chain counter. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryStore
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (i : Fin 35) : SymState :=
  let regs := (RegFile.init.set .x23 (.c 16776424)).set .x26 (.c 35)
  let regs := regs.set .x19 (.c (BitVec.ofNat 64 i.val))
  { SymState.init with regs := regs.set .x20 (.c (BitVec.ofNat 64 (16*i.val))) }
def nextPc (i : Fin 35) : Word := if i.val = 34 then 6152 else 7092
shrincs_block firstStore := pathRun {} ShrincsMachine.signImage 7092 100 6960 (entry 0)
def result (i : Fin 35) : Result :=
  (pathRun {} ShrincsMachine.signImage (nextPc i) 100 6960 (entry i)).getD firstStore.res

theorem computed (i : Fin 35) :
    pathRun {} ShrincsMachine.signImage (nextPc i) 100 6960 (entry i) = some (result i) := by
  fin_cases i <;> rfl

theorem store_steps (s : MachineState) (i : Fin 35) :
    Steps ShrincsMachine.signImage ((entry i).toState s 6960) 33 33 ((result i).toState s) := by
  have ho : (result i).obligs s := by fin_cases i <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.signImage (nextPc i) s _ _ _ _
    (computed i) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result i).steps = 33 ∧ (result i).cycles = 33 := by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem next_counter (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getReg .x19 = BitVec.ofNat 64 (i.val+1) := by
  fin_cases i <;> rfl

theorem next_pc (s : MachineState) (i : Fin 35) :
    ((result i).toState s).pc = nextPc i := by fin_cases i <;> rfl

def storedExpr (addr : Word) (r : Reg) : E :=
  E.bin (.st .b 7) (E.bin (.st .b 6) (E.bin (.st .b 5) (E.bin (.st .b 4) (E.bin (.st .b 3) (E.bin (.st .b 2) (E.bin (.st .b 1) (E.bin (.st .b 0) (.ld (.c addr)) (.reg r)) (.bin .srl (.reg r) (.c 8))) (.bin .srl (.reg r) (.c 16))) (.bin .srl (.reg r) (.c 24))) (.bin .srl (.reg r) (.c 32))) (.bin .srl (.reg r) (.c 40))) (.bin .srl (.reg r) (.c 48))) (.bin .srl (.reg r) (.c 56))

theorem read_low (i : Fin 35) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776424+16*i.val)⟩ (result i).st.mem =
      some (storedExpr (BitVec.ofNat 64 (16776424+16*i.val)) .x10, []) := by fin_cases i <;> rfl

theorem read_high (i : Fin 35) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776432+16*i.val)⟩ (result i).st.mem =
      some (storedExpr (BitVec.ofNat 64 (16776432+16*i.val)) .x11, []) := by fin_cases i <;> rfl

theorem storedExpr_eval (s : MachineState) (addr : Word) (r : Reg) :
    (storedExpr addr r).eval s = s.getReg r := by
  norm_num [storedExpr, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  try simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem stored_low (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getMem (BitVec.ofNat 64 (16776424+16*i.val)) = s.getReg .x10 := by
  have h := Result.toState_getMem_of_read (result i) s (read_low i) (by simp [Oblig.all])
  change ((result i).toState s).getMem (BitVec.ofNat 64 (16776424+16*i.val)) =
    (storedExpr (BitVec.ofNat 64 (16776424+16*i.val)) .x10).eval s at h
  rw [h, storedExpr_eval]

theorem stored_high (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getMem (BitVec.ofNat 64 (16776432+16*i.val)) = s.getReg .x11 := by
  have h := Result.toState_getMem_of_read (result i) s (read_high i) (by simp [Oblig.all])
  change ((result i).toState s).getMem (BitVec.ofNat 64 (16776432+16*i.val)) =
    (storedExpr (BitVec.ofNat 64 (16776432+16*i.val)) .x11).eval s at h
  rw [h, storedExpr_eval]

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryStore
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryStore.store_steps
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryStore.stored_low
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryStore.stored_high
