import ShrincsGolfCandidate.Wct5.Machine.BipSignStep
import ShrincsGolfCandidate.Wct5.Machine.BipSignBind

namespace ShrincsGolfCandidate.Wct5.Machine.BipSignAdapter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv Images Helpers
set_option maxRecDepth 8000

theorem body_spec (st : MachineState) (p : OracleComp HashSpec (Option BipWire.Old))
    (core : SimRun signImage st p 10500000000
      (fun t x c => (if t.getReg .x10=0#64 then t.pc=0x1400#64 else fetch signImage t=some (.base .ECALL)) ∧
        t.getReg .x5=1#64 ∧
        (if t.getReg .x10=0#64 then some (readBuffer t LAYOUT_SIG 3424) else none)=x ∧
        c.cycles+1000<CYCLE_LIMIT)) :
  SimRun signImage st (p >>= fun y => pure (y.bind BipWire.pack)) (10500000000+600)
      (fun t y c => fetch signImage t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧
        (if t.getReg .x10=0#64 then some (readBuffer t LAYOUT_SIG 3423) else none)=y ∧ c.cycles+1<CYCLE_LIMIT) := by
  let P := fun (t : MachineState) (x : Option BipWire.Old) =>
    (if t.getReg .x10=0#64 then t.pc=0x1400#64 else fetch signImage t=some (.base .ECALL)) ∧
    t.getReg .x5=1#64 ∧ (if t.getReg .x10=0#64 then some (readBuffer t LAYOUT_SIG 3424) else none)=x
  let R := fun (t : MachineState) (x : Option BipWire.Short) => fetch signImage t=some (.base .ECALL) ∧
    t.getReg .x5=1#64 ∧ (if t.getReg .x10=0#64 then some (readBuffer t LAYOUT_SIG 3423) else none)=x
  have hc : SimRun signImage st p 10500000000 (fun t x c => P t x ∧ c.cycles+1000<CYCLE_LIMIT) :=
    core.conseq le_rfl (fun _ _ _ h _ => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩)
  have endpt (t : MachineState) (x : Option BipWire.Old) (h : P t x) :
      ∃ u n c, Steps signImage t n c u ∧ n≤600 ∧ c≤600 ∧ R u (x.bind BipWire.pack) :=
    one t x h.1 h.2.1 h.2.2
  exact (append_run signImage st p (fun x => x.bind BipWire.pack) P R hc endpt).conseq le_rfl
    (fun _ _ _ h _ => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩)
end ShrincsGolfCandidate.Wct5.Machine.BipSignAdapter
