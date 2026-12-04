/-
Rv.Hoare (INFRA). Routine contracts with a link register (CONTRACTS.md 2: no stack, one fixed link
register per routine, call = `jal L, R`, return = `jalr zero, 0(L)` as the routine's last instruction).

A contract `Routine H image entry link pre k c qs post` says: from every state at `entry` satisfying
`pre`, the run under the hash function `H` reaches, in `k s` steps, `c s` cycles and with the oracle
inputs `qs s`, a state at the return address held in `link`, related to the entry state by `post`.
Costs and trace are FUNCTIONS of the entry state, so callers add them (`Routine.call`).

The return instruction: the symbolic executor cannot follow `jalr` (its target is not a literal), so
every routine's last block stops AT its `jalr` (`pathRun ... stop := jalr address`) and `Steps.ret`
below does the one remaining step.
-/
import ShrincsGolfCandidate.BigRung.Rv.Fixed

namespace ShrincsGolfCandidate.BigRung.Rv

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv (Steps classify classify_sound Micro)
open ShrincsGolfCandidate.BigRung.Base

/-- The return `jalr zero, 0(L)`: one step, one cycle, to the address in `L` with bit 0 cleared. -/
theorem Steps.ret {image : Image} {s : MachineState} {L : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 L 0))) :
    Steps image s 1 1 (s.setPC (s.getReg L &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 L 0)) = some (s.setPC (s.getReg L &&& ~~~1#64)) := by
    rw [classify_sound (m := .jalr .x0 L 0) rfl]
    simp [Micro.exec, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

/-- A conditional branch (any of `BEQ` .. `BGEU`, as the executor classifies it): one step, one cycle,
to `pc + off` or `pc + 4` according to the comparison. Data-dependent exits use this lemma at the loop
head; the blocks before and after it start at literal addresses. -/
theorem Steps.branch {image : Image} {s : MachineState} {i : Instr} {op : ShrincsRv.CmpOp}
    {rs1 rs2 : Reg} {off : Word} (hf : fetch image s = some (.base i))
    (hc : classify (.base i) = some (.branch op rs1 rs2 off)) (hcyc : instructionCycles (.base i) = 1) :
    Steps image s 1 1
      (s.setPC (if op.eval (s.getReg rs1) (s.getReg rs2) then s.pc + off else s.pc + 4)) := by
  have hs : ordinaryStep s (.base i) = some (s.setPC
      (if op.eval (s.getReg rs1) (s.getReg rs2) then s.pc + off else s.pc + 4)) := by
    rw [classify_sound hc]
    rfl
  have := Steps.step hf hs (Steps.refl _)
  rwa [hcyc] at this

/-- The return address is even, so the return lands on it. -/
theorem and_not_one_of_even {w : BitVec 64} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have : w.getLsbD 0 = false := by
      simp [BitVec.getLsbD, Nat.testBit_zero, h]
    simpa [BitVec.getLsbD_eq_getElem] using this
  · have : (1#64).getLsbD i = false := by
      simp [BitVec.getLsbD_one]; omega
    simp [this]

/-- **A routine contract.** -/
def Routine (H : Hash) (image : Image) (entry : Word) (link : Reg) (pre : MachineState → Prop)
    (k c : MachineState → ℕ) (qs : MachineState → List Query)
    (post : MachineState → MachineState → Prop) : Prop :=
  ∀ s, s.pc = entry → pre s →
    ∃ t, Reaches H image s t (k s) (c s) (qs s) ∧ t.pc = s.getReg link ∧ post s t

/-- **Call rule.** A run that arrives at the routine's entry with its precondition continues through the
routine: costs and traces add, the run is back at the address the caller put in `link`. -/
theorem Routine.call {H : Hash} {image : Image} {entry : Word} {link : Reg}
    {pre : MachineState → Prop} {k c : MachineState → ℕ} {qs : MachineState → List Query}
    {post : MachineState → MachineState → Prop}
    (hR : Routine H image entry link pre k c qs post)
    {s₀ s : MachineState} {k₀ c₀ : ℕ} {q₀ : List Query}
    (h : Reaches H image s₀ s k₀ c₀ q₀) (hpc : s.pc = entry) (hpre : pre s) :
    ∃ t, Reaches H image s₀ t (k₀ + k s) (c₀ + c s) (q₀ ++ qs s) ∧ t.pc = s.getReg link ∧ post s t := by
  obtain ⟨t, ht, hpc', hpost⟩ := hR s hpc hpre
  exact ⟨t, h.trans ht, hpc', hpost⟩

/-- Weakening of a contract's postcondition. -/
theorem Routine.mono {H : Hash} {image : Image} {entry : Word} {link : Reg}
    {pre pre' : MachineState → Prop} {k c : MachineState → ℕ} {qs : MachineState → List Query}
    {post post' : MachineState → MachineState → Prop}
    (hR : Routine H image entry link pre k c qs post) (hpre : ∀ s, pre' s → pre s)
    (hpost : ∀ s t, pre' s → post s t → post' s t) :
    Routine H image entry link pre' k c qs post' := by
  intro s hpc hp
  obtain ⟨t, ht, hpc', hq⟩ := hR s hpc (hpre s hp)
  exact ⟨t, ht, hpc', hpost s t hp hq⟩

/-- Registers that a run leaves unchanged. -/
def RegsPreserved (s t : MachineState) (except : List Reg) : Prop :=
  ∀ r, r ∉ except → t.getReg r = s.getReg r

/-- Memory that a run leaves unchanged: every doubleword address `a` with `keep a`. -/
def MemPreserved (s t : MachineState) (keep : Word → Prop) : Prop :=
  ∀ a, keep a → t.getMem a = s.getMem a

theorem RegsPreserved.trans {s t u : MachineState} {e₁ e₂ : List Reg}
    (h₁ : RegsPreserved s t e₁) (h₂ : RegsPreserved t u e₂) : RegsPreserved s u (e₁ ++ e₂) := by
  intro r hr
  simp only [List.mem_append, not_or] at hr
  rw [h₂ r hr.2, h₁ r hr.1]

theorem MemPreserved.trans {s t u : MachineState} {k₁ k₂ : Word → Prop}
    (h₁ : MemPreserved s t k₁) (h₂ : MemPreserved t u k₂) :
    MemPreserved s u (fun a => k₁ a ∧ k₂ a) := by
  intro a ha
  rw [h₂ a ha.2, h₁ a ha.1]

end ShrincsGolfCandidate.BigRung.Rv

#print axioms ShrincsGolfCandidate.BigRung.Rv.Steps.ret
#print axioms ShrincsGolfCandidate.BigRung.Rv.Routine.call
