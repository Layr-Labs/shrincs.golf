-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Machine.FieldRunPrf

/-! # Lane F, part 4: prologue, epilogue and the whole of `coefs` -/

namespace ShrincsGolfCandidate.S2795.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

private def cfA1 : List (BitVec 32) := CODE_coefs.take 13
private def cfA2 : List (BitVec 32) := (CODE_coefs.drop 13).take 1
private def cfA3 : List (BitVec 32) := (CODE_coefs.drop 14).take 25
private def cfE : List (BitVec 32) := (CODE_coefs.drop 70).take 9
shrincs_block cfSymA1 := symRun {} cfA1 0x1000#64 30
shrincs_block cfSymA2 := symRun {} cfA2 0x1000#64 30
shrincs_block cfSymA3 := symRun { noAlias := true } cfA3 0x1000#64 30
shrincs_block cfSymE := symRun {} cfE 0x1000#64 30
/-- The registers of `s` that `coefs` saved below its stack pointer. -/
def Saved (s t : MachineState) : Prop :=
  t.getMem (s.getReg .x2 + 18446744073709551536#64) = s.getReg .x1 ∧ t.getMem (s.getReg .x2 + 18446744073709551552#64) = s.getReg .x9 ∧
  t.getMem (s.getReg .x2 + 18446744073709551560#64) = s.getReg .x18 ∧ t.getMem (s.getReg .x2 + 18446744073709551568#64) = s.getReg .x19 ∧
  t.getMem (s.getReg .x2 + 18446744073709551576#64) = s.getReg .x20 ∧ t.getMem (s.getReg .x2 + 18446744073709551584#64) = s.getReg .x21 ∧
  t.getMem (s.getReg .x2 + 18446744073709551592#64) = s.getReg .x22 ∧ t.getMem (s.getReg .x2 + 18446744073709551600#64) = s.getReg .x23

theorem Saved.frame {s0 s t : MachineState} {rs : List (Nat × Nat)} (hsp : StackOK s0 80) (h : Saved s0 s) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, r.2 ≤ 0x200000) : Saved s0 t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have key : ∀ k : Nat, 18446744073709551536 ≤ k → k < 18446744073709551616 → t.getMem (s0.getReg .x2 + BitVec.ofNat 64 k) = s.getMem (s0.getReg .x2 + BitVec.ofNat 64 k) :=
    fun k h1 h2 => hm _ fun r hr' => by have := hr r hr'; simp only [wadd, wof]; omega
  obtain ⟨w1, w9, w18, w19, w20, w21, w22, w23⟩ := h
  exact ⟨(key _ (by decide) (by decide)).trans w1, (key _ (by decide) (by decide)).trans w9, (key _ (by decide) (by decide)).trans w18,
    (key _ (by decide) (by decide)).trans w19, (key _ (by decide) (by decide)).trans w20, (key _ (by decide) (by decide)).trans w21,
    (key _ (by decide) (by decide)).trans w22, (key _ (by decide) (by decide)).trans w23⟩

end ShrincsGolfCandidate.S2795.Machine.FieldRun
