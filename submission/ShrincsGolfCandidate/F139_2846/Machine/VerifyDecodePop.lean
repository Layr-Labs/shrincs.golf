import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailDivide

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodePop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

abbrev ranges : List (Nat × Nat) :=
  [(stack.toNat, stack.toNat + 8), (limbs.toNat, limbs.toNat + 176)]

structure At (s : MachineState) (words : List (BitVec 32)) : Prop where
  stackReg : s.getReg .x2 = stack
  size : words.length ≤ 44
  countWord : s.getWord32 count = BitVec.ofNat 32 words.length
  wordsAt : LimbsAt s (limbs.toNat + 4 * words.length) words

theorem At.of_frame {rs : List (Nat × Nat)} {s t : MachineState} {words : List (BitVec 32)}
    (h : At s words) (hsp : t.getReg .x2 = stack) (hf : MemEqOutside rs s t)
    (hcount : ∀ r ∈ rs, stack.toNat < r.1 ∨ r.2 ≤ stack.toNat)
    (hlimbs : ∀ a : Nat, limbs.toNat ≤ a → a < limbs.toNat + 176 →
      ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) : At t words := by
  refine ⟨hsp, h.size, ?_, ?_⟩
  · unfold MachineState.getWord32
    rw [hf (alignToDword count) (by exact hcount)]
    exact h.countWord
  · intro i
    let a := limbAddr (limbs.toNat + 4 * words.length) i.val
    have hi := i.isLt
    have hn := h.size
    have hm : limbs.toNat + 4 * words.length ≤ MEMORY_BYTES := by
      have hmax : limbs.toNat + 176 ≤ MEMORY_BYTES := by decide
      omega
    change t.getWord32 a = _
    unfold MachineState.getWord32
    rw [hf]
    · exact h.wordsAt i
    · rw [alignToDword_toNat, show a.toNat = limbs.toNat + 4 * words.length - 4 * (i.val + 1) from
        limb_nat _ _ hm]
      apply hlimbs
      · have hb : limbs.toNat % 8 = 0 := by decide
        omega
      · omega

theorem run (s : MachineState) (words : List (BitVec 32)) (radix : Nat) (ret : Word)
    (hs : At s words) (hpc : s.pc = verify_pc_tail_pop) (hRadix : 0 < radix ∧ radix < 2 ^ 31)
    (hret : s.getReg .x1 = ret) (hAlign : ret &&& ~~~1#64 = ret)
    (h0 : s.getReg .x10 = limbs) (h1 : s.getReg .x11 = count)
    (h2 : s.getReg .x12 = BitVec.ofNat 64 radix) :
    ∃ steps cycles t quot, steps ≤ cycles ∧
      cycles ≤ 17 * words.length + 9 * (words.length - quot.length) + 19 ∧
      Steps verifyImage s steps cycles t ∧ t.pc = ret ∧
      t.getReg .x10 = BitVec.ofNat 64 (limbValue words % radix) ∧
      limbValue quot = limbValue words / radix ∧ quot.length ≤ words.length ∧
      (words ≠ [] → quot ≠ []) ∧ VerifyTailValue.Normalized quot ∧ At t quot ∧
      RegsPreserved VerifyTailDivide.clobbers s t ∧ MemEqOutside ranges s t := by
  have hn := hs.size
  have hm : limbs.toNat + 4 * words.length ≤ MEMORY_BYTES := by
    have hmax : limbs.toNat + 176 ≤ MEMORY_BYTES := by decide
    omega
  have hc : count.toNat < limbs.toNat := by decide
  obtain ⟨steps, cycles, t, quot, hsc, hb, hst, htPc, ht0, hq, hqLen, hne, hNorm,
    hCount, hLimbs, hRegs, _, hMem⟩ :=
    VerifyTailDivide.pop s limbs.toNat count words radix ret hpc hn hRadix.1 hRadix.2 hm (by decide)
      h0 h1 h2 hret hAlign hs.countWord (by decide) (by decide) (.inl hc) hs.wordsAt
  refine ⟨steps, cycles, t, quot, hsc, hb, hst, htPc, ht0, hq, hqLen, hne, hNorm,
    ⟨(hRegs _ (by decide)).trans hs.stackReg, hqLen.trans hn, hCount, hLimbs⟩, hRegs, ?_⟩
  intro a ha
  have hcount := ha (stack.toNat, stack.toNat + 8) (by simp)
  have hlimbs := ha (limbs.toNat, limbs.toNat + 176) (by simp)
  apply hMem
  · intro h
    have he : a.toNat = stack.toNat := congrArg BitVec.toNat h
    omega
  · rw [show 8 * (limbs.toNat / 8) = limbs.toNat by decide]
    omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodePop
