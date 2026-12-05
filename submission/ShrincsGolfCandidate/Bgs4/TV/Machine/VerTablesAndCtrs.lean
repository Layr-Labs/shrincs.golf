import ShrincsGolfCandidate.Bgs4.Machine.RvPath
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.TV.Machine.VerBase

/-!
# Wave 9B Tier 1B `init_tables` (`VerTablesAndCtrs.lean`)

`initTables_spec`: `init_tables` (`173` insns, shared between `signImage` and `verifyImage`, `173` steps, `173` cycles)
writes `ADDR_CCAP[0..6] = [3, 4, 5, 6, 7, 7, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`):
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 N_lo`, `+40 N_hi`, `+48 N_top40 = N_hi >> 8`,
`+56 KH_T = WOTS_HIT_K * htCarryT l`, `+64 htMaxCtr l`, `+72 OB_l = 13 + htOthBase l`,
`+80 N_l = htN l`, `+88 htCarrySqRadix l`, `+96 htCarryMaxQ l`, `+104 AB_l = 141 + htAuthBase l`,
`+112 htCarryT l`, `+120 htCarryRawBits l - 64`.
-/

namespace ShrincsGolfCandidate.Bgs4.TV.Machine.VerTablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.TV.Machine.Images
open ShrincsGolfCandidate.Bgs4.TV.Machine.VerBase

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### `init_tables` (`173` insns) -/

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
def initTablesClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x22, .x28, .x29, .x30, .x31]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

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


/-! ### Verifier parameter table initialization -/

/-- The literal words are read only by the verifier's initializer. -/
def VerifyInitPoolAt (s : MachineState) : Prop :=
  ∀ i < 6, s.getMem (0xffffc8#64 + BitVec.ofNat 64 (8 * i)) =
    verifyInitLiterals.extractLsb' (64 * i) 64

private def verifyFillStop : Word := VerLayout.VR_PC_init_tables + 220#64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
shrincs_block verifyFillBlock := pathRun {} verifyImage verifyFillStop 129
  VerLayout.VR_PC_init_tables SymState.init

private theorem verifyFillCapsWord (s : MachineState) (pc : Word) (hpool : VerifyInitPoolAt s) :
    (verifyFillBlock.res.st.toState s pc).getMem ADDR_CCAP = 0x0008070706050403#64 :=
  hpool 5 (by decide)

private theorem verifyFillCaps (s : MachineState) (pc : Word) (hpool : VerifyInitPoolAt s) :
    CCapTableAt (verifyFillBlock.res.st.toState s pc) := by
  intro j hj
  have aligned : alignToDword (ADDR_CCAP + BitVec.ofNat 64 j) = ADDR_CCAP := by
    interval_cases j <;> decide
  unfold MachineState.getByte
  rw [aligned, verifyFillCapsWord s pc hpool]
  interval_cases j <;> decide

set_option maxRecDepth 100000 in
private theorem verifyFillParams (s : MachineState) (pc : Word) (hpool : VerifyInitPoolAt s) :
    HtParamsTableAt (verifyFillBlock.res.st.toState s pc) := by
  have hw0 : s.getMem 0xffffc8#64 = 0xf7f620c5d8bbd7f9#64 := hpool 0 (by decide)
  have hw1 : s.getMem 0xffffd0#64 = 0xae90d337b69b#64 := hpool 1 (by decide)
  have hw2 : s.getMem 0xffffd8#64 = 0x4019ced5345104bc#64 := hpool 2 (by decide)
  have hw3 : s.getMem 0xffffe0#64 = 0xa88ad0bb77b5#64 := hpool 3 (by decide)
  have hw4 : s.getMem 0xffffe8#64 = 0x184d6f001776bc0#64 := hpool 4 (by decide)
  have hs0 : s.getMem 0xffffd0#64 >>> (8 : Nat) = 0xae90d337b6#64 := by rw [hw1]; rfl
  have hs1 : s.getMem 0xffffe0#64 >>> (8 : Nat) = 0xa88ad0bb77#64 := by rw [hw3]; rfl
  have hl0 : ((s.getMem 0xffffe8#64).extractLsb' 0 32).zeroExtend 64 = 0x1776bc0#64 := by rw [hw4]; rfl
  have hl1 : ((s.getMem 0xffffe8#64).extractLsb' 32 32).zeroExtend 64 = 0x184d6f0#64 := by rw [hw4]; rfl
  intro l hl
  interval_cases l
  · exact ⟨rfl, rfl, rfl, rfl, hw0, hw1, hs0, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, hw0, hw1, hs0, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, hw2, hw3, hs1, hl1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, hw2, hw3, hs1, hl1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
/-- The verifier expands the shared WOTS parameters and writes four table rows. -/
theorem initTables_spec
    (hcode : CodeAt verifyImage VerLayout.VR_PC_init_tables initTablesCode)
    (s : MachineState) (hpc : s.pc = VerLayout.VR_PC_init_tables) (hpool : VerifyInitPoolAt s) :
    ∃ t : MachineState,
      Steps verifyImage s 128 128 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have raw := (pathRun_sound {} verifyImage verifyFillStop s 129 VerLayout.VR_PC_init_tables
    SymState.init verifyFillBlock.res verifyFillBlock (by simp [verifyFillBlock.res])).1
  rw [← hpc, SymState.init_toState] at raw
  set u := verifyFillBlock.res.toState s
  have upc : u.pc = VerLayout.VR_PC_init_tables + BitVec.ofNat 64 (4 * 55) := rfl
  have ret := Steps.of_ret hcode 55 rfl u upc
  have regs : RegsPreserved initTablesClob s u :=
    SymState.regsPreserved (st := verifyFillBlock.res.st) rfl s _
  set t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (raw.trans ret) rfl rfl, ?_, ?_, ?_,
    regs.trans (setPC_regsPreserved [] u _) (fun _ h => h) (by simp),
    (verifyFillFrame s u.pc).trans (setPC_memEqOutside initTablesMem u _)⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]
  · exact verifyFillCaps s t.pc hpool
  · exact verifyFillParams s t.pc hpool

end ShrincsGolfCandidate.Bgs4.TV.Machine.VerTablesAndCtrs
