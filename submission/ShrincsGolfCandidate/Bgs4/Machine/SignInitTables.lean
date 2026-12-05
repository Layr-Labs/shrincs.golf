import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

/-! The sign-specific table initializer provides the entire capacity word for the
signer's compact DP trace. -/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignInitTables

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.Images (ADDR_CCAP)
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

private def compactInitBody : List (BitVec 32) := AutoLayout.SG_CODE_init_tables.take 106

set_option maxRecDepth 100000 in
shrincs_block compactInitBlock := symRun {} compactInitBody 0x1000#64 107

private theorem compactInitCapsWord (s : MachineState) (pc : Word) :
    (compactInitBlock.res.st.toState s pc).getMem ADDR_CCAP = 0x0008070706050403#64 := by
  change BinOp.eval (.st .w 4) (BinOp.eval (.st .w 0) (s.getMem ADDR_CCAP) 0x06050403#64)
    0x00080707#64 = _
  simp only [BinOp.eval, StoreKind.merge, replaceWord32]
  change (((s.getMem ADDR_CCAP &&& 0xffffffff00000000#64) ||| 0x06050403#64) &&&
    0x00000000ffffffff#64) ||| 0x0008070700000000#64 = _
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
    show (0xffffffff00000000#64 &&& 0x00000000ffffffff#64) = 0#64 from rfl,
    BitVec.and_zero, BitVec.zero_or] <;> rfl

private theorem compactInitCaps (s : MachineState) (pc : Word) :
    CCapTableAt (compactInitBlock.res.st.toState s pc) := by
  intro j hj
  have aligned : alignToDword (ADDR_CCAP + BitVec.ofNat 64 j) = ADDR_CCAP := by
    interval_cases j <;> decide
  unfold MachineState.getByte
  rw [aligned, compactInitCapsWord]
  interval_cases j <;> decide

set_option maxRecDepth 100000 in
private theorem compactInitParams (s : MachineState) (pc : Word) :
    HtParamsTableAt (compactInitBlock.res.st.toState s pc) := by
  intro l hl
  interval_cases l <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def compactInitKey (a : Addr) : Bool :=
  a.base.isNone &&
    (decide (0x1320 ≤ a.off.toNat ∧ a.off.toNat < 0x1328) ||
     decide (0x2c00 ≤ a.off.toNat ∧ a.off.toNat < 0x2e00))

private theorem compactInitKeys : (compactInitBlock.res.st.mem.all fun kv => compactInitKey kv.1) = true := by
  decide

private theorem compactInitFrame (s : MachineState) (pc : Word) :
    MemEqOutside initTablesMem s (compactInitBlock.res.st.toState s pc) := by
  apply SymState.memEqOutside s pc
  intro kv hkv a ha he
  have hk := List.all_eq_true.mp compactInitKeys kv hkv
  simp only [compactInitKey, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true,
    decide_eq_true_eq] at hk
  have he' : a.toNat = kv.1.off.toNat := by
    simpa [Addr.eval, hk.1] using congrArg BitVec.toNat he
  rcases hk.2 with h | h
  · have := ha (0x1320, 0x1328) (by simp [initTablesMem])
    omega
  · have := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
    omega

set_option maxRecDepth 100000 in
theorem compactInitTablesSign_spec {image : Image} {base : Word}
    (hcode : CodeAt image base AutoLayout.SG_CODE_init_tables) (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 107 113 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t ∧ t.getMem ADDR_CCAP = 0x0008070706050403#64 := by
  have body : CodeAt image base compactInitBody := by
    simpa [compactInitBody] using CodeAt.sub hcode 0 106 (by decide)
  have run := symRun_reloc compactInitBlock rfl body s hpc trivial
  set u := compactInitBlock.res.st.toState s (compactInitBlock.res.pc.eval s + (base - 0x1000#64))
  have upc : u.pc = base + BitVec.ofNat 64 (4 * 106) := by
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 106))
  have ret := Steps.of_ret hcode 106 rfl u upc
  have regs : RegsPreserved initTablesClob s u := SymState.regsPreserved (st := compactInitBlock.res.st) rfl s _
  set t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (run.trans ret) rfl rfl, ?_, ?_, ?_,
    regs.trans (setPC_regsPreserved [] u _) (fun _ h => h) (by simp),
    (compactInitFrame s u.pc).trans (setPC_memEqOutside initTablesMem u _), compactInitCapsWord s t.pc⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]
  · exact compactInitCaps s t.pc
  · exact compactInitParams s t.pc


end ShrincsGolfCandidate.Bgs4.Machine.SignInitTables
