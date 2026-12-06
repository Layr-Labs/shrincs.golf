import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBatch

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunSaltDigits

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Wire (Parts)
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame (limbRange)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunPush (AccAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBatch (digit digit_bound read_digit)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs (base)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev word := BitVec.ofNat 64

private def bitInit : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c limbsBase) }
private def digitInit : SymState :=
  { SymState.init with regs := { RegFile.init with r2 := .c limbsBase, r9 := .c 0x2cc8#64 } }

shrincs_block bitCall := pathRun {} signImage sign_pc_tail_push 8 0x27a4#64 bitInit
shrincs_block digitCall := pathRun {} signImage sign_pc_tail_push 7 0x27c0#64 digitInit

open private sext32 from ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRemainder in
/-- Push the salt bit and the salt's base-139 digit into the tail. -/
theorem run (s : MachineState) (p : Parts) (acc : Nat)
    (hp : s.pc = 0x27a4#64) (hsp : s.getReg .x2 = limbsBase) (hw : WireSlots.At s p)
    (ha : AccAt s acc)
    (hfit : (acc * 2 + saltTop1 p.salt) * 139 + digit p 172 < base ^ 44) :
    ∃ t, Steps signImage s 731 995 t ∧ t.pc = 0x27d8#64 ∧
      t.getReg .x2 = limbsBase ∧ t.getReg .x9 = 0x2cc8#64 ∧ t.getReg .x18 = 139#64 ∧
      AccAt t ((acc * 2 + saltTop1 p.salt) * 139 + digit p 172) ∧ MemEqOutside limbRange s t := by
  have hin : bitInit.toState s 0x27a4#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  let u := bitCall.res.toState s
  have hs := (pathRun_sound {} signImage sign_pc_tail_push s 8 0x27a4#64 _ _
    bitCall (by simp [bitCall.res])).1
  rw [hin] at hs
  have hbit : u.getReg .x12 = word (saltTop1 p.salt) := by
    change ((s.getMem (WireSlots.saltAddr + 16#64)).truncate 32).signExtend 64 = _
    rw [hw.salt.2.2]
    exact sext32 _ ((saltTop1_lt _).trans (by decide))
  have hau : AccAt u acc := by
    obtain ⟨xs, hl, hh, hv⟩ := ha.exists_limbs
    exact ⟨xs, hl, fun i => hh i, hv⟩
  obtain ⟨v, hpush, hvp, hva, hvg, hvf⟩ :=
    SignPackRunPush.run u acc 2 _ 0x27c0#64 rfl hau rfl rfl hbit rfl (by decide)
      (by decide) (saltTop1_lt _) (by omega)
  have h9 := hvg .x9 (by decide)
  have hsp' := hvg .x2 (by decide)
  have hin' : digitInit.toState v 0x27c0#64 = v := by
    refine MachineState.ext' ?_ rfl rfl hvp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp'.symm | exact h9.symm
  have hw' : WireSlots.At v p := hw.of_frame hvf (by simp [limbRange])
  let w := digitCall.res.toState v
  have hd := (pathRun_sound {} signImage sign_pc_tail_push v 7 0x27c0#64 _ _
    digitCall (by simp [digitCall.res])).1
  rw [hin'] at hd
  have hDig : w.getReg .x12 = word (digit p 172) := read_digit v p hw' 172 (by decide)
  have haw : AccAt w (acc * 2 + saltTop1 p.salt) := by
    obtain ⟨xs, hl, hh, hv⟩ := hva.exists_limbs
    exact ⟨xs, hl, fun i => hh i, hv⟩
  obtain ⟨t, hpush', htp, hta, htg, htf⟩ :=
    SignPackRunPush.run w _ 139 _ 0x27d8#64 rfl haw rfl rfl hDig rfl (by decide)
      (by decide) (digit_bound p _) hfit
  exact ⟨t, (((hs.trans hpush).trans hd).trans hpush'), htp, htg _ (by decide),
    htg _ (by decide), htg _ (by decide), hta, fun a ha' => (htf a ha').trans (hvf a ha')⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunSaltDigits
