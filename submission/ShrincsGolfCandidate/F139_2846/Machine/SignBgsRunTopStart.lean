import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
import ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgMain
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunSelection
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (signStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout (ownerSlot rowBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (fixed_frame)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

open private byte_slice from ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgMain

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option maxErrors 5

abbrev siblingSlot : Word := 0x2498#64
abbrev nodeBase : Word := 0xfff478#64

theorem decoded_owner_word (s : MachineState) (d : HMsgDecoded)
    (h : SignDecodeHMsgFields.At s d) :
    (s.getWord32 (digest + 8#64)).zeroExtend 64 = BitVec.ofNat 64 d.uInit.val := by
  let w := s.getMem 0xfff658#64
  have hw (j : Fin 4) : w.extractLsb' (8 * j.val) 8 =
      (BitVec.ofNat 64 d.uInit.val).extractLsb' (8 * j.val) 8 := by
    have he := h.initialOwner j
    rw [← byte_slice w j.val]
    fin_cases j <;> exact he
  have hx (j : Fin 4) : w.toNat / 2 ^ (8 * j.val) % 256 =
      d.uInit.val / 2 ^ (8 * j.val) % 256 := by
    have hu := d.uInit.isLt
    have hb := congrArg BitVec.toNat (hw j)
    change d.uInit.val < 32 at hu
    simpa only [BitVec.extractLsb', BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : d.uInit.val < 2 ^ 64)] using hb
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h0' : w.toNat % 256 = d.uInit.val % 256 := by simpa only [show (0 : Fin 4).val = 0 by rfl,
    Nat.mul_zero, pow_zero, Nat.div_one] using h0
  change w.toNat / 256 % 256 = d.uInit.val / 256 % 256 at h1
  change w.toNat / 65536 % 256 = d.uInit.val / 65536 % 256 at h2
  change w.toNat / 16777216 % 256 = d.uInit.val / 16777216 % 256 at h3
  change (w.truncate 32).zeroExtend 64 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hu := d.uInit.isLt
  change d.uInit.val < 32 at hu
  omega

private def init : SymState :=
  { SymState.init with regs := { RegFile.init with r2 := .c signStack, r8 := .c digest } }

shrincs_block setup := pathRun { noAlias := true } signImage 0x1bd8#64 21 0x1b88#64 init

/-- Save the selected round-zero owner's sibling and initialize the first
owner-tree merge row. -/
theorem start (s : MachineState) (d : HMsgDecoded) (x : NodeC)
    (hpc : s.pc = 0x1b88#64) (hsp : s.getReg .x2 = signStack)
    (h8 : s.getReg .x8 = digest) (h : SignDecodeHMsgFields.At s d)
    (hx : SlotAt s (ownerSlot 0 (d.uInit.val ^^^ 1)) x) :
    let t := setup.res.toState s
    Steps signImage s 20 23 t ∧ t.pc = 0x1bd8#64 ∧
      t.getReg .x2 = signStack ∧ t.getReg .x8 = digest ∧
      t.getReg .x9 = w0BgsTopMerge 4 0 ∧ t.getReg .x18 = BitVec.ofNat 64 d.uInit.val ∧
      t.getReg .x19 = 0x00ffffffffffffff#64 ∧ t.getReg .x20 = ownerSlot 0 0 ∧
      t.getReg .x22 = 16#64 ∧ t.getReg .x23 = nodeBase + 8#64 ∧
      t.getReg .x24 = 139#64 ∧ t.getReg .x25 = 4096#64 ∧
      t.getReg .x21 = s.getReg .x21 ∧ SlotAt t siblingSlot x ∧
      MemEqOutside [(0x2498, 0x24b0)] s t := by
  have hu := decoded_owner_word s d h
  have he : init.toState s 0x1b88#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact h8.symm
  have hu' : UnOp.eval (.ld .wu 0) (s.getMem 0xfff658#64) = BitVec.ofNat 64 d.uInit.val := hu
  have hobl : ∀ o ∈ setup.res.st.obl, o.holds s := by
    apply (Oblig.all_iff _ _).mp
    have hlt := d.uInit.isLt
    change d.uInit.val < 32 at hlt
    generalize d.uInit.val = u at hu' hlt
    interval_cases u <;>
      simp (config := {decide := true}) [setup.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
        BinOp.eval, hu']
  have hs := (pathRun_sound { noAlias := true } signImage 0x1bd8#64 s 21 0x1b88#64 init setup.res setup hobl).1
  rw [he] at hs
  have hslot : SlotAt (setup.res.toState s) siblingSlot x := by
    obtain ⟨h0, h1, h2⟩ := hx
    have huLt := d.uInit.isLt
    change d.uInit.val < 32 at huLt
    generalize d.uInit.val = u at hu' huLt h0 h1 h2
    interval_cases u <;> refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [setup.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ownerSlot, rowBase, siblingSlot, hu'] <;> first | exact h0 | exact h1 | exact h2
  exact ⟨hs, rfl, rfl, rfl, rfl, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hslot,
    fixed_frame s setup.res _ rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopStart
