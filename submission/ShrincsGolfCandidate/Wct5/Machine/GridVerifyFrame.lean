import ShrincsGolfCandidate.Wct5.Machine.GridVerifyBlocks
import ShrincsGolfCandidate.Wct5.Machine.GridUnrankMath
import ShrincsGolfCandidate.Wct5.Machine.Helpers

namespace ShrincsGolfCandidate.Wct5.Machine.GridVerifyFrame
set_option maxRecDepth 16000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.GridVerifyBlocks

abbrev publicHigh (s : MachineState) := GridWords.wireHigh (s.getMem 0xdc0#64) (s.getMem 0xdc8#64)
abbrev rankOf (s : MachineState) := (publicHigh s).toNat / 696
abbrev front (s : MachineState) := frontState (entryState s)
abbrev startup (s : MachineState) := initState (front s)

theorem rank_test (h : BitVec 36) : h.toNat / 696 < 96560646 ↔ R117CounterCodec.validHigh h := by
  unfold R117CounterCodec.validHigh; omega

/-- Registers populated before the combinatorial scan and read when storing the legacy words. -/
structure Loaded (s t : MachineState) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  mem : ∀ u, t.getMem u = s.getMem u
  a : t.getReg .x8 = s.getMem 0xdb8#64
  b : t.getReg .x9 = s.getMem 0xdc0#64
  c : t.getReg .x18 = s.getMem 0xdc8#64
  f : t.getReg .x19 = GridWords.fhiWord (publicHigh s)
  initialWord : t.getReg .x24 = GridWords.take (s.getMem 0xdb8#64) 0 36
  zero1 : t.getReg .x25 = 0
  zero2 : t.getReg .x26 = 0
  base : t.getReg .x27 = 4096#64

def highRaw (s : MachineState) : Word :=
  ((((s.getMem 0xdc8#64) <<< 40) >>> 40) <<< 12) ||| ((s.getMem 0xdc0#64) >>> 52)

theorem front_pc (s : MachineState) (hv : highRaw s = (publicHigh s).setWidth 64) :
    (front s).pc = if R117CounterCodec.validHigh (publicHigh s) then 0x1820#64 else 0x1940#64 := by
  change (if !(BitVec.ult (rv64_divu (highRaw s) 696#64) 96560646#64) then 0x1940#64 else 0x1820#64) = _
  rw [hv]
  have hn : (publicHigh s).toNat < 18446744073709551616 := lt_trans (publicHigh s).isLt (by decide)
  by_cases valid : R117CounterCodec.validHigh (publicHigh s)
  · rw [if_pos valid]
    have hh := (rank_test _).2 valid
    simp [rv64_divu, BitVec.ult_eq_decide, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hn, hh]
  · rw [if_neg valid]
    have hh : ¬ (publicHigh s).toNat / 696 < 96560646 := fun h => valid ((rank_test _).1 h)
    simp [rv64_divu, BitVec.ult_eq_decide, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hn, hh]

theorem front_steps (s : MachineState) (hp : s.pc = 0x1000#64) :
    Steps verifyImage s (entrySym.res.steps+frontSym.res.steps) (entrySym.res.cycles+frontSym.res.cycles)
      (front s) :=
  (entrySteps s hp).trans (frontSteps (entryState s) rfl)

theorem startup_words (s : MachineState) (hv : highRaw s = (publicHigh s).setWidth 64) :
    Loaded s (startup s) ∧ (startup s).pc = 0x182c#64 ∧
      (startup s).getReg .x21 = 104#64 ∧ (startup s).getReg .x22 = 5#64 ∧
      (startup s).getReg .x20 = 0#64 ∧ (startup s).getReg .x23 = BitVec.ofNat 64 (rankOf s) := by
  have hn : (publicHigh s).toNat < 18446744073709551616 := lt_trans (publicHigh s).isLt (by decide)
  constructor
  · refine ⟨rfl, fun _ => rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    change rv64_remu (highRaw s) 696#64 = _
    rw [hv]; apply BitVec.eq_of_toNat_eq
    simp [rv64_remu, GridWords.fhiWord, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hn] <;> omega
  · refine ⟨rfl,rfl,rfl,rfl,?_⟩
    change rv64_divu (highRaw s) 696#64 = _
    rw [hv]; apply BitVec.eq_of_toNat_eq
    simp [rv64_divu, rankOf, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hn] <;> omega

theorem reject_result (s : MachineState) :
    fetch verifyImage (rejectState s) = some (.base .ECALL) ∧
    (rejectState s).getReg .x5 = 1#64 ∧ (rejectState s).getReg .x10 = 1#64 := by
  have hp : (rejectState s).pc = 0x1948#64 := rfl
  have h : CodeAt verifyImage 0x1948#64 [0x00000073#32] := by
    exact Helpers.CodeAt.of_take (by decide) (by decide) (by decide) rfl
  exact ⟨(CodeAt.fetch h _ hp).trans rfl, rfl, rfl⟩

end ShrincsGolfCandidate.Wct5.Machine.GridVerifyFrame
