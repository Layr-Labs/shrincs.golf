import ShrincsGolfCandidate.Bgs4.Machine.TableFacts

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-! ### Verifier parameter table initialization -/

private def verifyFillStop : Word := AutoLayout.VR_PC_init_tables + 152#64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
shrincs_block verifyFillBlock := pathRun {} verifyImage verifyFillStop 153
  AutoLayout.VR_PC_init_tables SymState.init

private theorem verifyFillCapsWord (s : MachineState) (pc : Word) :
    (verifyFillBlock.res.st.toState s pc).getMem ADDR_CCAP = 0x0008070706050403#64 := by
  change BinOp.eval (.st .w 4) (BinOp.eval (.st .w 0) (s.getMem ADDR_CCAP) 0x06050403#64)
    0x00080707#64 = _
  simp only [BinOp.eval, StoreKind.merge, replaceWord32]
  change (((s.getMem ADDR_CCAP &&& 0xffffffff00000000#64) ||| 0x06050403#64) &&&
    0x00000000ffffffff#64) ||| 0x0008070700000000#64 = _
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
    show (0xffffffff00000000#64 &&& 0x00000000ffffffff#64) = 0#64 from rfl,
    BitVec.and_zero, BitVec.zero_or] <;> rfl

private theorem verifyFillCaps (s : MachineState) (pc : Word) :
    CCapTableAt (verifyFillBlock.res.st.toState s pc) := by
  intro j hj
  have aligned : alignToDword (ADDR_CCAP + BitVec.ofNat 64 j) = ADDR_CCAP := by
    interval_cases j <;> decide
  unfold MachineState.getByte
  rw [aligned, verifyFillCapsWord]
  interval_cases j <;> decide

set_option maxRecDepth 100000 in
private theorem verifyFillParams (s : MachineState) (pc : Word) :
    HtParamsTableAt (verifyFillBlock.res.st.toState s pc) := by
  intro l hl
  interval_cases l <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def verifyFillKey (a : Addr) : Bool :=
  a.base.isNone &&
    (decide (0x1320 ≤ a.off.toNat ∧ a.off.toNat < 0x1328) ||
     decide (0x2c00 ≤ a.off.toNat ∧ a.off.toNat < 0x2e00))

private theorem verifyFillKeys : (verifyFillBlock.res.st.mem.all fun kv => verifyFillKey kv.1) = true := by
  decide

private theorem verifyFillFrame (s : MachineState) (pc : Word) :
    MemEqOutside initTablesMem s (verifyFillBlock.res.st.toState s pc) := by
  apply SymState.memEqOutside s pc
  intro kv hkv a ha he
  have hk := List.all_eq_true.mp verifyFillKeys kv hkv
  simp only [verifyFillKey, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true,
    decide_eq_true_eq] at hk
  have he' : a.toNat = kv.1.off.toNat := by
    simpa [Addr.eval, hk.1] using congrArg BitVec.toNat he
  rcases hk.2 with h | h
  · have := ha (0x1320, 0x1328) (by simp [initTablesMem])
    omega
  · have := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
    omega

set_option maxRecDepth 100000 in
/-- The verifier computes the two pairs of WOTS parameters and writes four table rows. -/
theorem verifyInitTables_spec
    (hcode : CodeAt verifyImage AutoLayout.VR_PC_init_tables verifyInitTablesCode)
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_init_tables) :
    ∃ t : MachineState,
      Steps verifyImage s 152 209 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x22, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside initTablesMem s t := by
  have raw := (pathRun_sound {} verifyImage verifyFillStop s 153 AutoLayout.VR_PC_init_tables
    SymState.init verifyFillBlock.res verifyFillBlock (by simp [verifyFillBlock.res])).1
  rw [← hpc, SymState.init_toState] at raw
  set u := verifyFillBlock.res.toState s
  have upc : u.pc = AutoLayout.VR_PC_init_tables + BitVec.ofNat 64 (4 * 38) := rfl
  have ret := Steps.of_ret hcode 38 rfl u upc
  have regs : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x22, .x28, .x29, .x30, .x31] s u :=
    SymState.regsPreserved (st := verifyFillBlock.res.st) rfl s _
  set t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (raw.trans ret) rfl rfl, ?_, ?_, ?_,
    regs.trans (setPC_regsPreserved [] u _) (fun _ h => h) (by simp),
    (verifyFillFrame s u.pc).trans (setPC_memEqOutside initTablesMem u _)⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]
  · exact verifyFillCaps s t.pc
  · exact verifyFillParams s t.pc

end ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
