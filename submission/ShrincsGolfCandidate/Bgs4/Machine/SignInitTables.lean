import ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs

/-!
The signer computes the two pairs of radix powers and calls the same record
writer for all four layers. The exact trace includes both exponentiations
and all stores, and stops immediately before the final return.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignInitTables

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs

def INIT_STEPS : Nat := 160
def INIT_CYCLES : Nat := 160

private def initClob : List Reg :=
  [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18,
    .x28, .x29, .x30, .x31]

private def returnPC : Word := AutoLayout.SG_PC_init_tables + BitVec.ofNat 64 (4 * 83)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
shrincs_block initTrace := pathRun {} signImage returnPC (INIT_STEPS + 1)
  AutoLayout.SG_PC_init_tables SymState.init

private theorem capsWord (s : MachineState) (p : Word) :
    (initTrace.res.st.toState s p).getMem ADDR_CCAP = 0x0008070706050403#64 := by
  change BinOp.eval (.st .w 4) (BinOp.eval (.st .w 0) (s.getMem ADDR_CCAP) 0x06050403#64)
    0x00080707#64 = _
  simp only [BinOp.eval, StoreKind.merge, replaceWord32]
  change (((s.getMem ADDR_CCAP &&& 0xffffffff00000000#64) ||| 0x06050403#64) &&&
    0x00000000ffffffff#64) ||| 0x0008070700000000#64 = _
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
    show (0xffffffff00000000#64 &&& 0x00000000ffffffff#64) = 0#64 from rfl,
    BitVec.and_zero, BitVec.zero_or] <;> rfl

private theorem caps (s : MachineState) (p : Word) :
    CCapTableAt (initTrace.res.st.toState s p) := by
  intro j hj
  have aligned : alignToDword (ADDR_CCAP + BitVec.ofNat 64 j) = ADDR_CCAP := by
    interval_cases j <;> decide
  unfold MachineState.getByte
  rw [aligned, capsWord]
  interval_cases j <;> decide

private theorem params (s : MachineState) (p : Word) :
    HtParamsTableAt (initTrace.res.st.toState s p) := by
  intro l hl
  interval_cases l <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def tableKey (a : Addr) : Bool :=
  a.base.isNone &&
    (decide (0x1320 ≤ a.off.toNat ∧ a.off.toNat < 0x1328) ||
     decide (0x2c00 ≤ a.off.toNat ∧ a.off.toNat < 0x2e00))

private theorem tableKeys : (initTrace.res.st.mem.all fun kv => tableKey kv.1) = true := by
  decide

private theorem frame (s : MachineState) (p : Word) :
    MemEqOutside initTablesMem s (initTrace.res.st.toState s p) := by
  apply SymState.memEqOutside s p
  intro kv hkv a ha he
  have hk := List.all_eq_true.mp tableKeys kv hkv
  simp only [tableKey, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true,
    decide_eq_true_eq] at hk
  have he' : a.toNat = kv.1.off.toNat := by
    simpa [Addr.eval, hk.1] using congrArg BitVec.toNat he
  rcases hk.2 with h | h
  · have := ha (0x1320, 0x1328) (by simp [initTablesMem])
    omega
  · have := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
    omega

set_option maxRecDepth 100000 in
theorem init_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_init_tables) :
    ∃ t : MachineState,
      Steps signImage s INIT_STEPS INIT_CYCLES t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧ HtParamsTableAt t ∧
      RegsPreserved initClob s t ∧ MemEqOutside initTablesMem s t ∧
      t.getMem ADDR_CCAP = 0x0008070706050403#64 := by
  have obligations : ∀ o ∈ initTrace.res.st.obl, o.holds s := by
    change ∀ o ∈ ([] : List Oblig), o.holds s
    simp
  have run := (pathRun_sound {} signImage returnPC s _ _ _ _ initTrace obligations).1
  rw [← hpc, SymState.init_toState] at run
  let u := initTrace.res.toState s
  have upc : u.pc = AutoLayout.SG_PC_init_tables + BitVec.ofNat 64 (4 * 83) := rfl
  have ret := Steps.of_ret codeAt_initTables_sign 83 rfl u upc
  have regs : RegsPreserved initClob s u := SymState.regsPreserved (st := initTrace.res.st) rfl s _
  let t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (run.trans ret) rfl rfl, ?_, ?_, ?_,
    regs.trans (setPC_regsPreserved [] u _) (fun _ h => h) (by simp),
    (frame s u.pc).trans (setPC_memEqOutside initTablesMem u _), capsWord s t.pc⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]
  · exact caps s t.pc
  · exact params s t.pc

end ShrincsGolfCandidate.Bgs4.Machine.SignInitTables
