import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunRowStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows (owners)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

abbrev rowSetupClobbers : List Reg := [.x10, .x11, .x12, .x19, .x20, .x24, .x25]

shrincs_block tableAddr := pathRun {} signImage 0x1afc#64 7 0x1ae4#64 SymState.init
shrincs_block rowSetup := symRunAux {} (sign_block_1ae4.drop 7) 0x1b00#64 14 SymState.init

/-- Set up the first owner call of a row. The two row buffers alternate in
the same parity as the row number, and the saved-prefix pointer comes from
the image's offset table. -/
theorem start_row (s : MachineState) (r : Fin 12) (hpc : s.pc = 0x1ae4#64)
    (hrow : s.getReg .x18 = BitVec.ofNat 64 r.val)
    (hpar : s.getReg .x22 = BitVec.ofNat 64 (r.val % 2))
    (hcount : s.getReg .x23 = BitVec.ofNat 64 (owners r.val))
    (hans : s.getReg .x21 = 0x1180#64)
    (hbase : s.getReg .x26 = 0x5000#64) (hsig : s.getReg .x27 = 0x2000#64)
    (hdata : RodataAt signImage s) :
    ∃ t, Steps signImage s 20 26 t ∧ t.pc = 0x1b34#64 ∧
      t.getReg .x19 = 0#64 ∧ t.getReg .x20 = prefixSlot r 0 ∧
      t.getReg .x24 = ownerSlot r.val 0 ∧ t.getReg .x25 = ownerSlot r.val 0 ∧
      RegsPreserved rowSetupClobbers s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let v := tableAddr.res.toState s
  have h₁ := (pathRun_sound {} signImage 0x1afc#64 s 7 0x1ae4#64 SymState.init
    tableAddr.res tableAddr (by simp [tableAddr.res])).1
  rw [← hpc, SymState.init_toState] at h₁
  have hv : v.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffb18 + r.val) := by
    simp only [v, Result.toState_getReg, tableAddr.res, RegFile.get, E.eval, BinOp.eval, hrow]
    rw [show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    fin_cases r <;> rfl
  have hf : fetch signImage v = some (.base (.LBU .x10 .x10 0#12)) :=
    CodeAt.fetch_at codeAt_sign_block_1ae4 6 0x00054503#32 rfl v rfl
  have ha : accessValid (v.getReg .x10 + signExtend12 0#12) 1 = true := by
    rw [hv]
    fin_cases r <;> decide
  let u := (v.setReg .x10 ((v.getByte (v.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC
    (v.pc + 4#64)
  have h₂ : Steps signImage v 1 1 u := Steps.of_lbu hf ha
  have hCode : CodeAt signImage 0x1b00#64 (sign_block_1ae4.drop 7) :=
    CodeAt.sub codeAt_sign_block_1ae4 7 13 (by decide)
  have h₃ := (symRunAux_sound {} signImage u (sign_block_1ae4.drop 7) 0x1b00#64 14 SymState.init
    rowSetup.res rowSetup hCode (by simp [rowSetup.res])).1
  have hu : SymState.init.toState u 0x1b00#64 = u := SymState.init_toState u
  rw [hu] at h₃
  have hlen : Steps signImage s 20 26 (rowSetup.res.toState u) := (h₁.trans h₂).trans h₃
  have hu18 : u.getReg .x18 = BitVec.ofNat 64 r.val := hrow
  have hu22 : u.getReg .x22 = BitVec.ofNat 64 (r.val % 2) := hpar
  have hu23 : u.getReg .x23 = BitVec.ofNat 64 (owners r.val) := hcount
  have hu21 : u.getReg .x21 = 0x1180#64 := hans
  have hu26 : u.getReg .x26 = 0x5000#64 := hbase
  have hu27 : u.getReg .x27 = 0x2000#64 := hsig
  have hu10 : u.getReg .x10 = (BitVec.ofNat 8 (prefixOffset r)).zeroExtend 64 := by
    change (v.getByte (v.getReg .x10 + signExtend12 0#12)).zeroExtend 64 = _
    rw [hv]
    exact congrArg (BitVec.zeroExtend 64) (offset_table s hdata r)
  have hp : (rowSetup.res.toState u).pc = 0x1b34#64 := by
    simp only [Result.toState_pc, rowSetup.res, E.eval, CmpOp.eval, hu23]
    fin_cases r <;> decide
  have hprefix : (rowSetup.res.toState u).getReg .x20 = prefixSlot r 0 := by
    simp only [Result.toState_getReg, rowSetup.res, RegFile.get, E.eval, BinOp.eval, hu10, hu27]
    fin_cases r <;> rfl
  have hcurrent : (rowSetup.res.toState u).getReg .x24 = ownerSlot r.val 0 := by
    simp only [Result.toState_getReg, rowSetup.res, RegFile.get, E.eval, BinOp.eval, hu18, hu26]
    fin_cases r <;> rfl
  have hptr : (rowSetup.res.toState u).getReg .x25 = ownerSlot r.val 0 := by
    simp only [Result.toState_getReg, rowSetup.res, RegFile.get, E.eval, BinOp.eval, hu22, hu21, hu26]
    fin_cases r <;> rfl
  have hreg₁ : RegsPreserved rowSetupClobbers s u := by
    intro reg hreg
    cases reg <;> first | rfl | exact False.elim (hreg (by decide))
  have hreg₂ : RegsPreserved rowSetupClobbers u (rowSetup.res.toState u) :=
    Base.SymState.regsPreserved (st := rowSetup.res.st) rfl u _
  exact ⟨_, hlen, hp, rfl, hprefix, hcurrent, hptr,
    hreg₁.trans hreg₂ (fun _ h => h) (fun _ h => h), fun _ => rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunRowStart
