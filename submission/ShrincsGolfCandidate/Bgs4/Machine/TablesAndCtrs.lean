import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Wave 9B Tier 1B `init_tables` (`TablesAndCtrs.lean`)

`initTables_spec`: `init_tables` (`142` insns, shared between `signImage` and `verifyImage`, `142` steps, `142` cycles)
writes `ADDR_CCAP[0..6] = [3, 4, 5, 6, 7, 7, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`):
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 N_lo`, `+40 N_hi`, `+48 N_top40 = N_hi >> 8`,
`+56 KH_T = WOTS_HIT_K * htCarryT l`, `+64 htMaxCtr l`, `+72 OB_l = 13 + htOthBase l`,
`+80 N_l = htN l`, `+88 htCarrySqRadix l`, `+96 htCarryMaxQ l`, `+104 AB_l = 141 + htAuthBase l`,
`+112 htCarryT l`, `+120 htCarryRawBits l - 64`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### `init_tables` (`142` insns) -/

/-- `ADDR_CCAP[0..6]` holds `bgsCap j` (`[3, 4, 5, 6, 7, 7, 8]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds all `16` layer parameters. -/
def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 32#64) = BitVec.ofNat 64 (N_HTX l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 88#64) = BitVec.ofNat 64 (htCarrySqRadix l) ∧
    s.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryMaxQ l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase l) ∧
    s.getMem (b + 112#64) = BitVec.ofNat 64 (htCarryT l) ∧
    s.getMem (b + 120#64) = BitVec.ofNat 64 (htCarryRawBits l - 64)

/-- Registers clobbered by `init_tables`. -/
def initTablesClob : List Reg := [.x5, .x6, .x7]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

/-! ### Compact straight-line table initialization -/

private def compactInitBody : List (BitVec 32) := initTablesCode.take 141

set_option maxRecDepth 100000 in
shrincs_block compactInitBlock := symRun {} compactInitBody 0x1000#64 142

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
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode) (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 142 142 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have body : CodeAt image base compactInitBody := by
    simpa [compactInitBody] using CodeAt.sub hcode 0 141 (by decide)
  have run := symRun_reloc compactInitBlock rfl body s hpc trivial
  set u := compactInitBlock.res.st.toState s (compactInitBlock.res.pc.eval s + (base - 0x1000#64))
  have upc : u.pc = base + BitVec.ofNat 64 (4 * 141) := by
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 141))
  have ret := Steps.of_ret hcode 141 rfl u upc
  have regs : RegsPreserved initTablesClob s u := SymState.regsPreserved (st := compactInitBlock.res.st) rfl s _
  set t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (run.trans ret) rfl rfl, ?_, ?_, ?_,
    regs.trans (setPC_regsPreserved [] u _) (fun _ h => h) (by simp),
    (compactInitFrame s u.pc).trans (setPC_memEqOutside initTablesMem u _)⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]
  · exact compactInitCaps s t.pc
  · exact compactInitParams s t.pc

/-! ### `Nat.testBit` helpers (shared with `CodebookHelpers` / `SigMem`) -/

theorem testBit_add_mul_two_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [← nat_lor_eq_add_of_shift ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [if_pos hik, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [if_neg hik, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_or]

theorem testBit_of_lt_two_pow {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

end ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
