import ShrincsGolfCandidate.ShrincsWotsChecksumDigits

/-! Loading a WOTS signature node and its chain-start digit. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainLoad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (i : Fin 35) : SymState :=
  let regs := (RegFile.init.set .x2 (.c 16776288)).set .x22 (.c 16776344)
  { SymState.init with regs := regs.set .x19 (.c (BitVec.ofNat 64 i.val)) }
shrincs_block firstLoad := pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨0, by decide⟩)

def result (i : Fin 35) : Result :=
  (pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry i)).getD firstLoad.res

theorem computed (i : Fin 35) :
    pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry i) = some (result i) := by
  fin_cases i <;> rfl

theorem obligation_list (i : Fin 35) : (result i).st.obl =
    [.valid ⟨some (.reg .x27), BitVec.ofNat 64 (16*i.val+8)⟩ 8,
     .valid ⟨some (.reg .x27), BitVec.ofNat 64 (16*i.val)⟩ 8] := by
  fin_cases i <;> rfl

theorem obligations (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x27).toNat+560 ≤ 6000) (ha : (s.getReg .x27).toNat % 8 = 0) :
    (result i).obligs s := by
  change Oblig.all s (result i).st.obl
  rw [obligation_list]
  simp only [Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid,
    MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have hi := i.isLt
  norm_num only at *
  omega

theorem load_steps (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x27).toNat+560 ≤ 6000) (ha : (s.getReg .x27).toNat % 8 = 0) :
    Steps ShrincsMachine.verifyImage ((entry i).toState s 5588) 8 8 ((result i).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.verifyImage 5620 s _ _ _ _ (computed i)
    ((Oblig.all_iff s _).mp (obligations s i hb ha))).1
  have hn : (result i).steps = 8 ∧ (result i).cycles = 8 := by fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem parameters (s : MachineState) (i : Fin 35) :
    ((result i).toState s).pc = 5620 ∧
    ((result i).toState s).getReg .x19 = BitVec.ofNat 64 i.val ∧
    ((result i).toState s).getReg .x21 = BitVec.ofNat 64 (16*i.val) ∧
    ((result i).toState s).getReg .x22 = 16776344 ∧
    ((result i).toState s).getReg .x27 = s.getReg .x27 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem loaded_digit (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getReg .x20 =
      (s.getByte (BitVec.ofNat 64 (16776344+i.val))).setWidth 64 := by
  fin_cases i <;> rfl

theorem prepared_digit_bound (s : MachineState) (i : Fin 35) :
    (((result i).toState (ShrincsWotsDecode.prepare.res.toState s)).getReg .x20).toNat ≤ 15 := by
  rw [loaded_digit]
  simp only [BitVec.toNat_setWidth]
  have h := ShrincsWotsChecksumDigits.all_digits_bound s i
  omega

end ShrincsGolfCandidate.ShrincsWotsChainLoad
#print axioms ShrincsGolfCandidate.ShrincsWotsChainLoad.load_steps

#print axioms ShrincsGolfCandidate.ShrincsWotsChainLoad.prepared_digit_bound
