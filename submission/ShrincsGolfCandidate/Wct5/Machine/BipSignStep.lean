import ShrincsGolfCandidate.Wct5.Machine.BipSignHalt

namespace ShrincsGolfCandidate.Wct5.Machine.BipSignAdapter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv Images Helpers
set_option maxRecDepth 8000

private theorem one_generic {α β : Type} (im : Image) (raw : MachineState → α)
    (read : MachineState → β) (pack : α → Option β)
    (finish : ∀ s : MachineState, s.pc=0x1400#64 →
      ∃ t n c, Steps im s n c t ∧ n≤600 ∧ c≤600 ∧
        fetch im t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧
        (if t.getReg .x10=0#64 then some (read t) else none)=pack (raw s))
    (s : MachineState) (x : Option α)
    (hp : if s.getReg .x10=0#64 then s.pc=0x1400#64 else fetch im s=some (.base .ECALL))
    (h5 : s.getReg .x5=1#64)
    (hout : (if s.getReg .x10=0#64 then some (raw s) else none)=x) :
    ∃ (t : MachineState) (n c : Nat), Steps im s n c t ∧ n≤600 ∧ c≤600 ∧
      fetch im t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧
      (if t.getReg .x10=0#64 then some (read t) else none)=x.bind pack := by
  by_cases ok : s.getReg .x10=0#64
  · rw [if_pos ok] at hp hout
    obtain ⟨t,n,c,steps,hn,hc,hf,h5',value⟩ := finish s hp
    have hmap : pack (raw s) = x.bind pack := congrArg (fun y : Option α => y.bind pack) hout
    exact ⟨t,n,c,steps,hn,hc,hf,h5',value.trans hmap⟩
  · rw [if_neg ok] at hp hout
    have hmap : none = x.bind pack := congrArg (fun y : Option α => y.bind pack) hout
    exact ⟨s,0,0,Steps.refl s,by decide,by decide,hp,h5,by rw [if_neg ok]; exact hmap⟩

attribute [local irreducible] BipWire.pack readBuffer fetch signImage

/-- Ordinary execution starting at one of the raw signer's two exits. -/
theorem one (s : MachineState) (x : Option BipWire.Old)
    (hp : if s.getReg .x10=0#64 then s.pc=0x1400#64 else fetch signImage s=some (.base .ECALL))
    (h5 : s.getReg .x5=1#64)
    (hout : (if s.getReg .x10=0#64 then some (readBuffer s LAYOUT_SIG 3424) else none)=x) :
    ∃ (t : MachineState) (n c : Nat), Steps signImage s n c t ∧ n≤600 ∧ c≤600 ∧
      fetch signImage t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧
      (if t.getReg .x10=0#64 then some (readBuffer t LAYOUT_SIG 3423) else none)=x.bind BipWire.pack :=
  one_generic signImage (fun s => readBuffer s LAYOUT_SIG 3424) (fun t => readBuffer t LAYOUT_SIG 3423)
    BipWire.pack BipSignHalt.pack_halt s x hp h5 hout

end ShrincsGolfCandidate.Wct5.Machine.BipSignAdapter
