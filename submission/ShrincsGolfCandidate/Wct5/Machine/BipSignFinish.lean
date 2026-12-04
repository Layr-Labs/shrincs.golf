import ShrincsGolfCandidate.Wct5.Security.FiniteTable
import ShrincsGolfCandidate.Wct5.Machine.BipSignAdapter

namespace ShrincsGolfCandidate.Wct5.Machine.BipSignProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5 Scheme Security.FiniteTable
open Rv Images Helpers
set_option maxRecDepth 16000

abbrev packedIdeal (input : SecretKey × Message) : OracleComp HashSpec (Option BipWire.Short) :=
  (fun a => a.bind BipWire.pack) <$> signIdeal input

attribute [local irreducible] Riscv.execute BipWire.pack readBuffer signImage

theorem finish (st : MachineState) (p : OracleComp HashSpec (Option BipWire.Old))
    (core : SimRun signImage st p 10500000000
      (fun t x c => (if t.getReg .x10=0#64 then t.pc=0x1400#64 else fetch signImage t=some (.base .ECALL)) ∧
        t.getReg .x5=1#64 ∧
        (if t.getReg .x10=0#64 then some (readBuffer t LAYOUT_SIG 3424) else none)=x ∧
        c.cycles+1000<CYCLE_LIMIT)) :
  ExecSim (fun e y blocks _calls =>
    (if e.exit = .success then some (readBuffer e.state LAYOUT_SIG 3423) else none)=y ∧
    e.compressions=blocks ∧ e.cycles<CYCLE_LIMIT)
    (Riscv.execute signImage CYCLE_LIMIT st)
    ((fun y => y.bind BipWire.pack) <$> p) := by
  have body := BipSignAdapter.body_spec st p core
  let relation := fun (e : Execution) (y : Option BipWire.Short) (blocks _calls : Nat) =>
      (if e.exit = .success then some (readBuffer e.state LAYOUT_SIG 3423) else none)=y ∧
      e.compressions=blocks ∧ e.cycles<CYCLE_LIMIT
  have mapeq (p : OracleComp HashSpec (Option BipWire.Old)) :
      ((fun y => y.bind BipWire.pack) <$> p) = (p >>= fun y => pure (y.bind BipWire.pack)) := by
    rw [map_eq_pure_bind]
  have final : ExecSim relation (Riscv.execute signImage CYCLE_LIMIT st)
      (p >>= fun y => pure (y.bind BipWire.pack)) := by
    refine body.halt (fuel:=CYCLE_LIMIT) (by decide) ?_
    intro t y cost ⟨hf,h5,hout,hc⟩ _
    refine ⟨hf,h5,?_,rfl,hc⟩
    by_cases h0 : t.getReg .x10=0#64 <;> simpa [h0] using hout
  exact Eq.mpr (congrArg (fun ideal => ExecSim relation (Riscv.execute signImage CYCLE_LIMIT st) ideal)
    (mapeq p)) final

end ShrincsGolfCandidate.Wct5.Machine.BipSignProof
