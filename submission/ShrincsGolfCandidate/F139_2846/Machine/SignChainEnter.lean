import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 8000

abbrev saved (sp : Word) : Word := sp + 0xfffffffffffffff8#64

theorem saved_toNat (sp : Word) (hsp : 8 ≤ sp.toNat) :
    (saved sp).toNat = sp.toNat - 8 := by
  simpa only [saved, show -BitVec.ofNat 64 8 = 0xfffffffffffffff8#64 by decide] using
    word_sub_offset_toNat sp 8 hsp

abbrev savedRange (sp : Word) : Nat × Nat := ((saved sp).toNat, (saved sp).toNat + 8)
abbrev callerClobbers : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
  .x28, .x29, .x30, .x31]
abbrev enterClobbers : List Reg := .x2 :: callerClobbers

structure Args (s : MachineState) (p q sp base stride tree : Word)
    (start stop : Nat) (node : NodeC) : Prop where
  input : s.getReg .x11 = p
  output : s.getReg .x10 = q
  stack : s.getReg .x2 = sp
  header : s.getReg .x12 = base
  tree : s.getReg .x13 = tree
  stride : s.getReg .x14 = stride
  start : s.getReg .x15 = BitVec.ofNat 64 start
  stop : s.getReg .x16 = BitVec.ofNat 64 stop
  slot : SlotAt s p node

shrincs_block branch := symRun {} sign_block_3200 0x3200#64 4

theorem dispatch (s : MachineState) (p q sp base stride tree : Word) (start stop : Nat)
    (node : NodeC) (hpc : s.pc = sign_pc_chain) (hstop : stop ≤ 70) (hle : start ≤ stop)
    (h : Args s p q sp base stride tree start stop node) :
    ∃ t, Steps signImage s 3 3 t ∧
      t.pc = (if start = stop then 0x32e0#64 else 0x320c#64) ∧
      Args t p q sp base stride tree start stop node ∧
      t.getReg .x17 = p ∧ t.getReg .x6 = q ∧
      RegsPreserved [.x6, .x17] s t ∧ t.mem = s.mem := by
  let t := branch.res.toState s
  have ho : branch.res.obligs s := by simp [Result.obligs, branch.res, Oblig.all]
  refine ⟨t, symRun_sound branch codeAt_sign_block_3200 s hpc ho, ?_,
    ⟨h.input, h.output, h.stack, h.header, h.tree, h.stride, h.start, h.stop, h.slot⟩,
    h.input, h.output, SymState.regsPreserved (st := branch.res.st) rfl s _, rfl⟩
  have he : BitVec.ofNat 64 stop = BitVec.ofNat 64 start ↔ start = stop := by
    constructor
    · intro he
      have hh := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hh
      exact hh.symm
    · intro he; rw [he]
  simp only [t, branch.res, Result.toState, SymState.toState, E.eval, CmpOp.eval,
    beq_iff_eq, h.start, h.stop, he]


end ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter
