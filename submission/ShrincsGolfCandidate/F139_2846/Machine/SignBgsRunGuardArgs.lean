import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChainCall
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeaf

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardArgs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup (leafHeader)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafCall (guardSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (low56)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChain (guardStride)
open ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter (Args)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (fixed_frame)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

abbrev guardInput : Word := 0xfff210#64
abbrev inputFrame : List (Nat × Nat) := [(0xfff210, 0xfff228)]

private def init : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c treeStack) }

private def firstInit : SymState :=
  { init with regs := init.regs.set .x20 (.c 0x1180#64) }

shrincs_block first := pathRun {} signImage sign_pc_chain 23 0x2d40#64 firstInit
shrincs_block second := pathRun {} signImage sign_pc_chain 15 0x2dcc#64 init
shrincs_block finish := pathRun {} signImage 0x2e24#64 6 0x2e04#64 init

abbrev firstClobbers : List Reg := [.x1, .x2, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20]
abbrev secondClobbers : List Reg := [.x1, .x2, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24]

theorem header_guard (r o i : Nat) (hr : r < 12) (ho : o < 256) (hi : i < 16) :
    leafHeader r o i + 4#64 = w0BgsGuard r o i 0 := by
  calc
    leafHeader r o i + 4#64 = BitVec.ofNat 64 (256 * r + 4096 * o + 1048576 * i + 4) :=
      bv_ofNat_add (256 * r + 4096 * o + 1048576 * i) 4
    _ = _ := by
      unfold w0BgsGuard
      rw [Nat.mod_eq_of_lt (by omega : r < 16), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hi]
      exact congrArg (BitVec.ofNat 64) (by omega)

theorem first_call (s : MachineState) (a : BitVec 256) (base ta : Word) (stop : Nat)
    (hpc : s.pc = 0x2d40#64) (hsp : s.getReg .x2 = treeStack)
    (hp : s.getReg .x20 = 0x1180#64) (hAns : AnswerAt s a)
    (hb : s.getReg .x25 + 4#64 = base)
    (hr : s.getReg .x10 = digitWord (a.extractLsb' 128 64) (a.extractLsb' 192 64))
    (hStop : s.getReg .x24 = BitVec.ofNat 64 stop)
    (hDP : s.getMem 0xfff1e8#64 = digest) (hPos : s.getMem digest = ta)
    (hMask : s.getMem 0xfff1d0#64 = 0x00ffffffffffffff#64) :
    let t := first.res.toState s
    Steps signImage s 22 22 t ∧ t.pc = sign_pc_chain ∧ t.getReg .x1 = 0x2d98#64 ∧
      t.getReg .x9 = base ∧ t.getReg .x20 = 0x1180#64 ∧
      Args t guardInput guardSlot treeStack base guardStride ta 0 stop (loNodeC a) ∧
      RegsPreserved firstClobbers s t ∧ MemEqOutside inputFrame s t := by
  have hinit : firstInit.toState s 0x2d40#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact hp.symm
  have hObl : ∀ o ∈ first.res.st.obl, o.holds s := by
    simp (config := {decide := true}) [first.res, Oblig.holds, E.eval, Addr.eval, hDP]
  have hs := (pathRun_sound {} signImage sign_pc_chain s 23 0x2d40#64 firstInit
    first.res first hObl).1
  rw [hinit] at hs
  have hslot : SlotAt (first.res.toState s) guardInput (loNodeC a) := by
    obtain ⟨ha0, ha1, _, _⟩ := hAns
    unfold SlotAt
    rw [chainSlot_answer]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [first.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hMask, low56, hr, ha0, ha1, BitVec.or_comm]
  have hta : (first.res.toState s).getReg .x13 = ta := by
    change s.getMem (s.getMem 0xfff1e8#64) = ta
    rw [hDP, hPos]
  exact ⟨hs, rfl, rfl, hb, rfl, ⟨rfl, rfl, rfl, hb, hta, rfl, rfl, hStop, hslot⟩,
    Base.SymState.regsPreserved (st := first.res.st) rfl s _, fixed_frame s first.res _ rfl⟩

theorem second_call (s : MachineState) (x : NodeC) (base ta : Word) (stop cap : Nat)
    (hpc : s.pc = 0x2dcc#64) (hsp : s.getReg .x2 = treeStack)
    (hb : s.getReg .x9 = base) (hStop : s.getReg .x24 = BitVec.ofNat 64 stop)
    (hCap : s.getReg .x23 = BitVec.ofNat 64 cap)
    (hx0 : s.getReg .x10 = (chainSlot x).1) (hx1 : s.getReg .x11 = (chainSlot x).2.1)
    (hx2 : s.getReg .x12 = (chainSlot x).2.2)
    (hDP : s.getMem 0xfff1e8#64 = digest) (hPos : s.getMem digest = ta) :
    let t := second.res.toState s
    Steps signImage s 14 14 t ∧ t.pc = sign_pc_chain ∧ t.getReg .x1 = 0x2e04#64 ∧
      t.getReg .x24 = digest ∧
      Args t guardInput guardSlot treeStack base guardStride ta stop cap x ∧
      RegsPreserved secondClobbers s t ∧ MemEqOutside inputFrame s t := by
  have hinit : init.toState s 0x2dcc#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  have hObl : ∀ o ∈ second.res.st.obl, o.holds s := by
    simp (config := {decide := true}) [second.res, Oblig.holds, E.eval, Addr.eval, hDP]
  have hs := (pathRun_sound {} signImage sign_pc_chain s 15 0x2dcc#64 init
    second.res second hObl).1
  rw [hinit] at hs
  have hta : (second.res.toState s).getReg .x13 = ta := by
    change s.getMem (s.getMem 0xfff1e8#64) = ta
    rw [hDP, hPos]
  exact ⟨hs, rfl, rfl, hDP, ⟨rfl, rfl, rfl, hb, hta, rfl, hStop, hCap, ⟨hx0, hx1, hx2⟩⟩,
    Base.SymState.regsPreserved (st := second.res.st) rfl s _, fixed_frame s second.res _ rfl⟩

theorem finish_guard (s : MachineState) (x : NodeC) (hpc : s.pc = 0x2e04#64)
    (hsp : s.getReg .x2 = treeStack) (hx : SlotAt s guardSlot x) :
    let t := finish.res.toState s
    Steps signImage s 5 5 t ∧ t.pc = 0x2e24#64 ∧ t.getReg .x2 = treeStack ∧
      t.getReg .x9 = 139#64 ∧
      t.getReg .x14 = (chainSlot x).1 ∧ t.getReg .x13 = (chainSlot x).2.1 ∧
      t.getReg .x12 = (chainSlot x).2.2 ∧ RegsPreserved [.x2, .x9, .x12, .x13, .x14] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hinit : init.toState s 0x2e04#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  have hs := (pathRun_sound {} signImage 0x2e24#64 s 6 0x2e04#64 init
    finish.res finish (by simp [finish.res])).1
  rw [hinit] at hs
  exact ⟨hs, rfl, rfl, rfl, hx.1, hx.2.1, hx.2.2,
    Base.SymState.regsPreserved (st := finish.res.st) rfl s _, fun _ => rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardArgs
