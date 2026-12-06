import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunMain
import ShrincsGolfCandidate.F139_2846.Machine.SignProof

namespace ShrincsGolfCandidate.F139_2846.Machine.SignGlue

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Spec Wire Rv Images AutoLayout Base
open SignStart (stack)

set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

theorem steps_le_cycles {image : Image} {s t : MachineState} {n c : Nat}
    (h : Steps image s n c t) : n ≤ c := by
  induction h with
  | refl => exact le_rfl
  | @step s t u i n c _ _ _ ih =>
    have hi : 1 ≤ instructionCycles i := by
      cases i with
      | base op => cases op <;> simp only [instructionCycles] <;> omega
      | word op => cases op <;> simp only [instructionCycles] <;> omega
      | sraiw => simp only [instructionCycles]; omega
    omega

shrincs_block packCall := symRun {} sign_block_1554 0x1554#64 3
shrincs_block successCode := symRun {} sign_block_155c 0x155c#64 3

theorem call_pack (s : MachineState) (hp : s.pc = 0x1554#64) :
    let t := packCall.res.toState s
    Steps signImage s 2 2 t ∧ t.pc = sign_pc_pack_signature ∧ t.getReg .x1 = 0x155c#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem := by
  have ho : packCall.res.obligs s := by simp [Result.obligs, packCall.res, Oblig.all]
  exact ⟨symRun_sound packCall codeAt_sign_block_1554 s hp ho, rfl, rfl, rfl, rfl⟩

theorem return_failure (t : MachineState) (c : ExecCost)
    (hp : t.pc = 0x1008#64) (hc : t.getReg .x10 = 1#64) (ht : c.cycles + 2 < CYCLE_LIMIT) :
    SignProof.Returned t none c :=
  ⟨hp, hc, (fun _ h => by cases h), ht⟩

theorem reject_ht (s : MachineState) (hp : s.pc = 0x1564#64)
    (hsp : s.getReg .x2 = stack) (hra : s.getMem 0xfff718#64 = 0x1008#64) :
    SimRun signImage s (pure (none : Option Sig)) 100_000_020
      (fun t r c => t.pc = 0x1008#64 ∧ t.getReg .x10 = 1#64 ∧
        r = none ∧ c.cycles < 100_000_020) := by
  obtain ⟨t, hst, hpc, hcode, _⟩ := SignFinish.reject s hp hsp hra
  refine (SimRun.of_steps_val (none : Option Sig) hst).conseq (by decide) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
  exact ⟨hpc, hcode, rfl, by decide⟩

/-- Call the checked encoder, set the success code and restore the main frame. -/
theorem pack_and_return (s : MachineState) (sig : Sig) (hp : s.pc = 0x1554#64)
    (hsp : s.getReg .x2 = stack) (hra : s.getMem 0xfff718#64 = 0x1008#64)
    (hslots : WireSlots.At s (sigParts sig)) (hdata : RodataAt signImage s)
    (hctr : CtrInBounds sig) :
    SimRun signImage s (pure (some sig)) 100_000_020
      (fun t r c => t.pc = 0x1008#64 ∧ t.getReg .x10 = 0#64 ∧ r = some sig ∧
        readOutput submission.sizes submission.layout .sign t = WireCodec.encodeSig sig ∧
        c.cycles < 100_000_020) := by
  obtain ⟨hcall, hpc, hlink, hsp', hmem⟩ := call_pack s hp
  let u := packCall.res.toState s
  have huMem (addr : Word) : u.getMem addr = s.getMem addr := by
    simp only [u, MachineState.getMem, hmem]
  have huSlots := hslots.of_mem fun addr _ _ => huMem addr
  have huData : RodataAt signImage u := by
    intro i hi
    simpa only [MachineState.getByte, huMem] using hdata i hi
  obtain ⟨v, n, c, hv, hc, hpv, _, hspv, hout, hframe, _, _⟩ :=
    SignPackRunMain.pack_sig_spec u sig hpc (hsp'.trans hsp) huSlots huData hctr
      (by rw [hlink]; decide)
  have ho : successCode.res.obligs v := by simp [Result.obligs, successCode.res, Oblig.all]
  let w := successCode.res.toState v
  have hw : Steps signImage v 2 2 w :=
    symRun_sound successCode codeAt_sign_block_155c v (hpv.trans hlink) ho
  have hret := (hframe 0xfff718#64 (by decide)).trans ((huMem _).trans hra)
  obtain ⟨t, ht, htp, hcode, hmt⟩ :=
    SignFinish.finish w 0#64 rfl (hspv.trans (hsp'.trans hsp)) hret rfl
  have hst := ((hcall.trans hv).trans hw).trans ht
  have hsteps := steps_le_cycles hst
  refine (SimRun.of_steps_val (some sig) hst).conseq (by omega) ?_
  rintro t' r cost ⟨he, hr, hcost⟩ _
  subst t' r cost
  refine ⟨htp, hcode, rfl, ?_, by change 2 + c + 2 + 16 < _; omega⟩
  have hm : t.mem = v.mem := hmt
  change readBuffer t SignPackRunMain.outputBase WireLayout.SIG_BYTES = _
  simpa only [readBuffer, MachineState.getByte, MachineState.getMem, hm] using hout

end ShrincsGolfCandidate.F139_2846.Machine.SignGlue
