import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStore

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsFinish

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (digitWord)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open private merkleHigh fixed_remu from ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev stack := VerifyAccHtChain.stack
abbrev saved : List (Reg × Nat) :=
  [(.x1, 152), (.x8, 144), (.x9, 136), (.x18, 128), (.x19, 120), (.x20, 112),
    (.x21, 104), (.x22, 96), (.x23, 88), (.x24, 80), (.x25, 72), (.x26, 64), (.x27, 56)]

def SavedAt (callee caller : MachineState) : Prop :=
  ∀ r off, (r, off) ∈ saved → callee.getMem (stack + BitVec.ofNat 64 off) = caller.getReg r

private def seed : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }
shrincs_block finishBlock := symRunAux {} verify_block_2630 0x2630#64 34 seed

/-- Return the compressed Merkle node and restore the caller's saved registers. -/
theorem run (s caller : MachineState) (a : BitVec 256)
    (hpc : s.pc = 0x2630#64) (hsp : s.getReg .x2 = stack)
    (ha : AnswerAt s a) (hframe : SavedAt s caller) :
    ∃ t, Steps verifyImage s 33 42 t ∧ t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x2 = VerifyStart.stack ∧ t.getReg .x10 = (merkleWords a).1 ∧
      t.getReg .x11 = (merkleWords a).2 ∧ t.mem = s.mem ∧
      ∀ r off, (r, off) ∈ saved → t.getReg r = caller.getReg r := by
  let t := finishBlock.res.toState s
  have ho : ∀ o ∈ finishBlock.res.st.obl, o.holds s := by simp [finishBlock.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_2630 0x2630#64 34 seed
    finishBlock.res finishBlock codeAt_verify_block_2630 ho).1
  have he : seed.toState s 0x2630#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  rw [he] at hs
  obtain ⟨h0, h1, h2, h3⟩ := ha
  refine ⟨t, hs, ?_, rfl, h0, ?_, rfl, ?_⟩
  · have hret := hframe .x1 152 (by simp [saved])
    change s.getMem (stack + 152#64) &&& ~~~1#64 = _
    rw [hret]
  · simpa (config := {decide := true}) [t, finishBlock.res, RegFile.get, E.eval, BinOp.eval,
      h1, h2, h3, fixed_remu, digitWord] using merkleHigh a
  · intro r off hr
    have hg : t.getReg r = s.getMem (stack + BitVec.ofNat 64 off) := by
      simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        injection h with h₀ h₁ <;> subst r <;> subst off <;> rfl
    exact hg.trans (hframe r off hr)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsFinish
