import ShrincsGolfCandidate.S2795.Machine.Base

/-!
# Failure by fault

`Riscv.execute` ends a run with `Exit.failure` as soon as no instruction can be fetched: the
program counter is below `0x1000`, is not a multiple of four, lies past the last code word, or
names a word that does not decode. A rejecting path can therefore end at such an address instead
of an exit call. `SimRun.haltOrFault` is `SimRun.halt` with this second way to stop.
-/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

/-- A fetch fault ends the run as a failure and costs nothing. -/
theorem execute_fault {image : Image} {s : MachineState} (fuel : Nat) (hf : fetch image s = none) :
    Riscv.execute image (fuel + 1) s =
      pure { exit := .failure, state := s, cycles := 0, compressions := 0 } := by
  simp [Riscv.execute, hf]

/-- No instruction lives below the code base. -/
theorem fetch_below {image : Image} {s : MachineState} (h : s.pc.toNat < 0x1000) : fetch image s = none := by
  unfold fetch
  rw [if_neg (by omega)]

/-- The all-zero word is no instruction. -/
theorem decode_zero : decodeInstruction 0x00000000#32 = none := rfl

theorem SimRun0.haltOrFault {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun0 image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hhalt : ∀ t a c, P t a c → c.steps ≤ m →
      (fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
        R { exit := if t.getReg .x10 = 0 then .success else .failure,
            state := t,
            cycles := c.cycles + 1,
            compressions := c.blocks } a c.blocks c.calls) ∨
      (fetch image t = none ∧
        R { exit := .failure,
            state := t,
            cycles := c.cycles,
            compressions := c.blocks } a c.blocks c.calls)) :
    ExecSim R (Riscv.execute image fuel s) ideal := by
  have hb : ideal >>= pure = ideal := bind_pure ideal
  rw [← hb]
  apply hrun fuel (by omega) pure R
  intro t a c hp hst
  have hfk : (fuel - c.steps - 1) + 1 = fuel - c.steps := by omega
  rcases hhalt t a c hp hst with ⟨hf, ht0, hr⟩ | ⟨hf, hr⟩
  · rw [← hfk, execute_halt (fuel - c.steps - 1) hf ht0]
    apply ExecSim.pure
    simpa [Execution.charge, Nat.add_zero] using hr
  · rw [← hfk, execute_fault (fuel - c.steps - 1) hf]
    apply ExecSim.pure
    simpa [Execution.charge, Nat.add_zero] using hr

theorem SimRun.haltOrFault {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hhalt : ∀ t a c, P t a c → c.steps ≤ m →
      (fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
        R { exit := if t.getReg .x10 = 0 then .success else .failure,
            state := t,
            cycles := c.cycles + 1,
            compressions := c.blocks } a c.blocks c.calls) ∨
      (fetch image t = none ∧
        R { exit := .failure,
            state := t,
            cycles := c.cycles,
            compressions := c.blocks } a c.blocks c.calls)) :
    ExecSim R (Riscv.execute image fuel s) ideal :=
  SimRun0.haltOrFault hrun hfuel fun t a c hp hs => hhalt t a c hp.1 hs

end ShrincsGolfCandidate.S2795.Machine.Base
