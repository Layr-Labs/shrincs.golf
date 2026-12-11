import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.GetD
import RiscvZkvm.Rv64.Logic.MemRegion
import RiscvZkvm.Rv64.Logic.MemRegionWrite
import ShrincsGolf.Riscv
import ShrincsGolfCandidate.M167_2832.Machine.Rv
import ShrincsGolfCandidate.M167_2832.Machine.RvTactic
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.KeygenTop
import ShrincsGolfCandidate.Match.Machine.VmSafe
import ShrincsGolfCandidate.S2795.Machine.Base
import Std

/-!
# R50 VM source bundle

This file is generated from the exact development module hashes in its external
research manifest. It contains source only. Its actual full Lean build, allowed
axiom audit, official source policy and comparator checks remain independent
qualification gates. Public upstream dependencies retain their source credits.
-/


section R50Bundle_HuffmanNative

/-! Exact native blocks of the frozen R50 Huffman boot decoder.
This is a component proof. The complete decoder loop, initial data and
normalizer composition remain separate obligations.

The single-byte execution lemma uses the established upstream Steps.of_lbu
proof technique (shrincs.golf, Apache-2.0), without adding a dependency on the
large candidate framework.
-/
namespace YukonR50.HuffmanNative

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

set_option maxRecDepth 8000

def bitPrefix : List (BitVec 32) :=
  [0x007e5e93#32, 0x001efe93#32, 0x001e1e13#32,
   0xfffa8a93#32, 0x00129293#32, 0x01d2e2b3#32]

def bitSuffix : List (BitVec 32) := [0x00138393#32, 0x01e2e863#32]

def missWords : List (BitVec 32) :=
  [0x41e282b3#32, 0x01e30333#32, 0xfc5ff06f#32]

shrincs_block prefixSym := symRun {} bitPrefix 0x1054#64 7
shrincs_block suffixSym := symRun {} bitSuffix 0x1070#64 3
shrincs_block missSym := symRun {} missWords 0x1078#64 4

def nextCode (s : MachineState) : Word :=
  (s.getReg .x5 <<< 1) ||| ((s.getReg .x28 >>> 7) &&& 1#64)

def countByte (s : MachineState) : Word :=
  (s.getByte (s.getReg .x7)).zeroExtend 64

theorem byte_load {image : Image} {s : MachineState} {rd rs : Reg}
    (hf : fetch image s = some (.base (.LBU rd rs 0#12)))
    (hv : accessValid (s.getReg rs) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have step : ordinaryStep s (.base (.LBU rd rs 0#12)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simpa [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr,
      signExtend12, BitVec.add_zero]
  exact Steps.step hf step (Steps.refl _)

theorem bit_step {image : Image}
    (hp : CodeAt image 0x1054#64 bitPrefix)
    (hl : CodeAt image 0x106c#64 [0x0003cf03#32])
    (hs : CodeAt image 0x1070#64 bitSuffix)
    (s : MachineState) (pc : s.pc = 0x1054#64)
    (valid : accessValid (s.getReg .x7) 1 = true) :
    ∃ t, Steps image s 9 9 t ∧
      t.pc = (if BitVec.ult (nextCode s) (countByte s) then 0x1084#64 else 0x1078#64) ∧
      t.getReg .x5 = nextCode s ∧ t.getReg .x30 = countByte s ∧
      t.getReg .x7 = s.getReg .x7 + 1 ∧
      t.getReg .x28 = s.getReg .x28 <<< 1 ∧
      t.getReg .x21 = s.getReg .x21 - 1 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have prefix_obligations : prefixSym.res.obligs s := by
    simp [Result.obligs, prefixSym.res, Oblig.all]
  have prefix_run := symRun_sound prefixSym hp s pc prefix_obligations
  let p := prefixSym.res.toState s
  have ppc : p.pc = 0x106c#64 := rfl
  have preg : p.getReg .x7 = s.getReg .x7 := rfl
  have pmem : ∀ a, p.getByte a = s.getByte a := fun _ => rfl
  have fetch_load : fetch image p = some (.base (.LBU .x30 .x7 0#12)) := by
    rw [CodeAt.fetch hl p ppc]
    rfl
  have load_run := byte_load fetch_load (by simpa [preg] using valid)
  let l := (p.setReg .x30 ((p.getByte (p.getReg .x7)).zeroExtend 64)).setPC (p.pc + 4#64)
  have lpc : l.pc = 0x1070#64 := rfl
  have suffix_obligations : suffixSym.res.obligs l := by
    simp [Result.obligs, suffixSym.res, Oblig.all]
  have suffix_run := symRun_sound suffixSym hs l lpc suffix_obligations
  refine ⟨suffixSym.res.toState l, ?_, ?_⟩
  · simpa [prefixSym.res, suffixSym.res] using (prefix_run.trans load_run).trans suffix_run
  · simp [l, p, Result.toState, SymState.toState, prefixSym.res, suffixSym.res,
      RegFile.get, MachineState.getReg, MachineState.setReg, MachineState.setPC,
      MachineState.getMem, MachineState.getByte, E.eval, BinOp.eval, CmpOp.eval, memEval,
      nextCode, countByte, BitVec.sub_eq_add_neg] <;> rfl

/-- Failed canonical-code comparison subtracts this length's count, advances
the symbol offset and returns to the next bit. -/
theorem miss_step {image : Image}
    (hc : CodeAt image 0x1078#64 missWords)
    (s : MachineState) (pc : s.pc = 0x1078#64) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x1044#64 ∧
      t.getReg .x5 = s.getReg .x5 - s.getReg .x30 ∧
      t.getReg .x6 = s.getReg .x6 + s.getReg .x30 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have obligations : missSym.res.obligs s := by
    simp [Result.obligs, missSym.res, Oblig.all]
  refine ⟨missSym.res.toState s, symRun_sound missSym hc s pc obligations, ?_⟩
  simp [Result.toState, SymState.toState, missSym.res, RegFile.get,
    MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, memEval]

#print axioms byte_load
#print axioms bit_step
#print axioms miss_step

end YukonR50.HuffmanNative

end R50Bundle_HuffmanNative


section R50Bundle_HuffmanStages

/-! Native decoder stages with complete register frames.
Explicit validity premises are retained; complete boot composition is separate.
All words are from the frozen 964-byte native engine. -/
namespace YukonR50.HuffmanNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000

def Frame (s t : MachineState) (changed : List Reg) : Prop :=
  ∀ r, r ∉ changed → t.getReg r = s.getReg r

theorem bit_step_framed {image : Image}
    (hp : CodeAt image 0x1054#64 bitPrefix)
    (hl : CodeAt image 0x106c#64 [0x0003cf03#32])
    (hs : CodeAt image 0x1070#64 bitSuffix)
    (s : MachineState) (pc : s.pc = 0x1054#64)
    (valid : accessValid (s.getReg .x7) 1 = true) :
    ∃ t, Steps image s 9 9 t ∧
      Frame s t [.x5, .x7, .x21, .x28, .x29, .x30] ∧
      t.pc = (if BitVec.ult (nextCode s) (countByte s) then 0x1084#64 else 0x1078#64) ∧
      t.getReg .x5 = nextCode s ∧ t.getReg .x30 = countByte s ∧
      t.getReg .x7 = s.getReg .x7 + 1 ∧
      t.getReg .x28 = s.getReg .x28 <<< 1 ∧
      t.getReg .x21 = s.getReg .x21 - 1 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have prefix_obligations : prefixSym.res.obligs s := by
    simp [Result.obligs, prefixSym.res, Oblig.all]
  have prefix_run := symRun_sound prefixSym hp s pc prefix_obligations
  let p := prefixSym.res.toState s
  have ppc : p.pc = 0x106c#64 := rfl
  have preg : p.getReg .x7 = s.getReg .x7 := rfl
  have pmem : ∀ a, p.getByte a = s.getByte a := fun _ => rfl
  have fetch_load : fetch image p = some (.base (.LBU .x30 .x7 0#12)) := by
    rw [CodeAt.fetch hl p ppc]
    rfl
  have load_run := byte_load fetch_load (by simpa [preg] using valid)
  let l := (p.setReg .x30 ((p.getByte (p.getReg .x7)).zeroExtend 64)).setPC (p.pc + 4#64)
  have lpc : l.pc = 0x1070#64 := rfl
  have suffix_obligations : suffixSym.res.obligs l := by
    simp [Result.obligs, suffixSym.res, Oblig.all]
  have suffix_run := symRun_sound suffixSym hs l lpc suffix_obligations
  refine ⟨suffixSym.res.toState l, ?_, ?_, ?_⟩
  · simpa [prefixSym.res, suffixSym.res] using (prefix_run.trans load_run).trans suffix_run
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [l, p, Result.toState, SymState.toState, prefixSym.res, suffixSym.res,
      RegFile.get, MachineState.getReg, MachineState.setReg, MachineState.setPC,
      MachineState.getMem, MachineState.getByte, E.eval, BinOp.eval, CmpOp.eval, memEval,
      nextCode, countByte, BitVec.sub_eq_add_neg] <;> rfl

theorem miss_step_framed {image : Image}
    (hc : CodeAt image 0x1078#64 missWords)
    (s : MachineState) (pc : s.pc = 0x1078#64) :
    ∃ t, Steps image s 3 3 t ∧ Frame s t [.x5, .x6] ∧ t.pc = 0x1044#64 ∧
      t.getReg .x5 = s.getReg .x5 - s.getReg .x30 ∧
      t.getReg .x6 = s.getReg .x6 + s.getReg .x30 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have obligations : missSym.res.obligs s := by
    simp [Result.obligs, missSym.res, Oblig.all]
  refine ⟨missSym.res.toState s, symRun_sound missSym hc s pc obligations, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, missSym.res, RegFile.get,
    MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, memEval]


theorem byte_store {image : Image} {s : MachineState} {rs1 rs2 : Reg}
    (hf : fetch image s = some (.base (.SB rs1 rs2 0#12)))
    (hv : accessValid (s.getReg rs1) 1 = true) :
    Steps image s 1 1
      ((s.setByte (s.getReg rs1) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
  have step : ordinaryStep s (.base (.SB rs1 rs2 0#12)) =
      some ((s.setByte (s.getReg rs1) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
    simpa [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr,
      signExtend12, BitVec.add_zero]
  exact Steps.step hf step (Steps.refl _)

def refillBranchWords : List (BitVec 32) := [0x000a9863#32]
def refillSuffixWords : List (BitVec 32) := [0x001b0b13#32, 0x00800a93#32]
shrincs_block refillBranchSym := symRun {} refillBranchWords 0x1044#64 2
shrincs_block refillSuffixSym := symRun {} refillSuffixWords 0x104c#64 3

theorem refill_step {image : Image}
    (hb : CodeAt image 0x1044#64 refillBranchWords)
    (hl : CodeAt image 0x1048#64 [0x000b4e03#32])
    (ht : CodeAt image 0x104c#64 refillSuffixWords)
    (s : MachineState) (pc : s.pc = 0x1044#64)
    (valid : accessValid (s.getReg .x22) 1 = true) :
    ∃ t n, n ≤ 4 ∧ Steps image s n n t ∧
      Frame s t [.x21, .x22, .x28] ∧ t.pc = 0x1054#64 ∧
      t.getReg .x21 = (if s.getReg .x21 = 0#64 then 8#64 else s.getReg .x21) ∧
      t.getReg .x22 = (if s.getReg .x21 = 0#64 then s.getReg .x22 + 1 else s.getReg .x22) ∧
      t.getReg .x28 = (if s.getReg .x21 = 0#64 then (s.getByte (s.getReg .x22)).zeroExtend 64 else s.getReg .x28) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : refillBranchSym.res.obligs s := by
    simp [Result.obligs, refillBranchSym.res, Oblig.all]
  have bs := symRun_sound refillBranchSym hb s pc ob
  let b := refillBranchSym.res.toState s
  by_cases z : s.regs .x21 = 0#64
  · have bpc : b.pc = 0x1048#64 := by
      simp [b, Result.toState, SymState.toState, refillBranchSym.res,
        E.eval, CmpOp.eval, RegFile.get, MachineState.getReg, z]
    have fl : fetch image b = some (.base (.LBU .x28 .x22 0#12)) := by
      rw [CodeAt.fetch hl b bpc]; rfl
    have ls := byte_load fl (by change accessValid (s.getReg .x22) 1 = true; exact valid)
    let l := (b.setReg .x28 ((b.getByte (b.getReg .x22)).zeroExtend 64)).setPC (b.pc + 4#64)
    have lpc : l.pc = 0x104c#64 := by simp [l, MachineState.setPC, bpc]
    have ot : refillSuffixSym.res.obligs l := by
      simp [Result.obligs, refillSuffixSym.res, Oblig.all]
    refine ⟨refillSuffixSym.res.toState l, 4, by decide, ?_, ?_, ?_⟩
    · simpa [refillBranchSym.res, refillSuffixSym.res] using
        (bs.trans ls).trans (symRun_sound refillSuffixSym ht l lpc ot)
    · intro r hr
      cases r <;> first | exact (hr (by decide)).elim | rfl
    · simp [l, b, Result.toState, SymState.toState,
        refillBranchSym.res, refillSuffixSym.res, RegFile.get,
        MachineState.getReg, MachineState.getMem, MachineState.getByte,
        MachineState.setReg, MachineState.setPC, E.eval, BinOp.eval, memEval, z]
  · refine ⟨b, 1, by decide, bs, ?_, ?_⟩
    · intro r hr
      cases r <;> rfl
    · simp [b, Result.toState, SymState.toState, refillBranchSym.res,
        RegFile.get, MachineState.getReg, MachineState.getMem,
        E.eval, CmpOp.eval, memEval, z]

#print axioms bit_step_framed
#print axioms miss_step_framed
#print axioms byte_store
#print axioms refill_step
end YukonR50.HuffmanNative

end R50Bundle_HuffmanStages


section R50Bundle_HuffmanEmit

/-! Exact successful-symbol store and loop-counter stage of the native decoder. -/
namespace YukonR50.HuffmanNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000

def emitPrefixWords : List (BitVec 32) := [0x006282b3#32, 0x013282b3#32]
def emitSuffixWords : List (BitVec 32) := [0x001b8b93#32, 0xfffc8c93#32, 0xf80c9ee3#32]
shrincs_block emitPrefixSym := symRun {} emitPrefixWords 0x1084#64 3
shrincs_block emitSuffixSym := symRun {} emitSuffixWords 0x1094#64 4

def symbolAddress (s : MachineState) : Word :=
  (s.getReg .x5 + s.getReg .x6) + s.getReg .x19

theorem emit_step {image : Image}
    (hp : CodeAt image 0x1084#64 emitPrefixWords)
    (hl : CodeAt image 0x108c#64 [0x0002c283#32])
    (hw : CodeAt image 0x1090#64 [0x005b8023#32])
    (ht : CodeAt image 0x1094#64 emitSuffixWords)
    (s : MachineState) (pc : s.pc = 0x1084#64)
    (validRead : accessValid (symbolAddress s) 1 = true)
    (validWrite : accessValid (s.getReg .x23) 1 = true) :
    ∃ t, Steps image s 7 7 t ∧ Frame s t [.x5, .x23, .x25] ∧
      t.pc = (if s.getReg .x25 - 1#64 = 0#64 then 0x10a0#64 else 0x1038#64) ∧
      t.getReg .x23 = s.getReg .x23 + 1 ∧
      t.getReg .x25 = s.getReg .x25 - 1 ∧
      (∀ a, t.getMem a = (s.setByte (s.getReg .x23) (s.getByte (symbolAddress s))).getMem a) := by
  have op : emitPrefixSym.res.obligs s := by
    simp [Result.obligs, emitPrefixSym.res, Oblig.all]
  have rp := symRun_sound emitPrefixSym hp s pc op
  let p := emitPrefixSym.res.toState s
  have ppc : p.pc = 0x108c#64 := rfl
  have fl : fetch image p = some (.base (.LBU .x5 .x5 0#12)) := by
    rw [CodeAt.fetch hl p ppc]; rfl
  have vl : accessValid (p.getReg .x5) 1 = true := by
    change accessValid (symbolAddress s) 1 = true
    exact validRead
  have rl := byte_load fl vl
  let l := (p.setReg .x5 ((p.getByte (p.getReg .x5)).zeroExtend 64)).setPC (p.pc + 4#64)
  have lpc : l.pc = 0x1090#64 := rfl
  have fw : fetch image l = some (.base (.SB .x23 .x5 0#12)) := by
    rw [CodeAt.fetch hw l lpc]; rfl
  have vw : accessValid (l.getReg .x23) 1 = true := by
    change accessValid (s.getReg .x23) 1 = true
    exact validWrite
  have rw := byte_store fw vw
  let w := (l.setByte (l.getReg .x23) ((l.getReg .x5).truncate 8)).setPC (l.pc + 4#64)
  have wpc : w.pc = 0x1094#64 := rfl
  have ot : emitSuffixSym.res.obligs w := by
    simp [Result.obligs, emitSuffixSym.res, Oblig.all]
  have rt := symRun_sound emitSuffixSym ht w wpc ot
  refine ⟨emitSuffixSym.res.toState w, ?_, ?_, ?_⟩
  · simpa [emitPrefixSym.res, emitSuffixSym.res] using ((rp.trans rl).trans rw).trans rt
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [w, l, p, Result.toState, SymState.toState, emitPrefixSym.res,
      emitSuffixSym.res, RegFile.get, MachineState.getReg, MachineState.getMem,
      MachineState.getByte, MachineState.setReg, MachineState.setPC,
      MachineState.setByte, MachineState.setMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, symbolAddress, BitVec.sub_eq_add_neg]

#print axioms emit_step
end YukonR50.HuffmanNative

end R50Bundle_HuffmanEmit


section R50Bundle_HuffmanBookControl

/-! Exact native setup, headers, symbol reset and outer-book control.
Every header byte is loaded separately, including unaligned headers. -/
namespace YukonR50.HuffmanNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000

def resetWords : List (BitVec 32) := [0x00000293#32, 0x00000313#32, 0x00090393#32]
def setupWords : List (BitVec 32) := [0x00010b13#32, 0x00e02bb7#32, 0x000b8f93#32, 0x00300c13#32]
def advanceWords : List (BitVec 32) := [0x000012b7#32, 0x005f8fb3#32, 0x000f8b93#32, 0xfffc0c13#32, 0xf60c10e3#32]
def headerMidWords : List (BitVec 32) := [0x008d1d13#32, 0x01acecb3#32]
def headerTailWords : List (BitVec 32) := [0x004b0913#32, 0x01a909b3#32, 0x01b98b33#32, 0x00000a93#32]
shrincs_block resetSym := symRun {} resetWords 0x1038#64 4
shrincs_block setupSym := symRun {} setupWords 0x1000#64 5
shrincs_block advanceSym := symRun {} advanceWords 0x10a0#64 6
shrincs_block headerMidSym := symRun {} headerMidWords 0x1018#64 3
shrincs_block headerTailSym := symRun {} headerTailWords 0x1028#64 5

theorem reset_step {image : Image} (hc : CodeAt image 0x1038#64 resetWords)
    (s : MachineState) (pc : s.pc = 0x1038#64) :
    ∃ t, Steps image s 3 3 t ∧ Frame s t [.x5, .x6, .x7] ∧
      t.pc = 0x1044#64 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x6 = 0#64 ∧
      t.getReg .x7 = s.getReg .x18 ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ob : resetSym.res.obligs s := by simp [Result.obligs, resetSym.res, Oblig.all]
  refine ⟨resetSym.res.toState s, symRun_sound resetSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, resetSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, memEval]

theorem setup_step {image : Image} (hc : CodeAt image 0x1000#64 setupWords)
    (s : MachineState) (pc : s.pc = 0x1000#64) :
    ∃ t, Steps image s 4 4 t ∧ Frame s t [.x22, .x23, .x24, .x31] ∧
      t.pc = 0x1010#64 ∧ t.getReg .x22 = s.getReg .x2 ∧
      t.getReg .x23 = 0xe02000#64 ∧ t.getReg .x31 = 0xe02000#64 ∧
      t.getReg .x24 = 3#64 ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ob : setupSym.res.obligs s := by simp [Result.obligs, setupSym.res, Oblig.all]
  refine ⟨setupSym.res.toState s, symRun_sound setupSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, setupSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, memEval]

theorem advance_step {image : Image} (hc : CodeAt image 0x10a0#64 advanceWords)
    (s : MachineState) (pc : s.pc = 0x10a0#64) :
    ∃ t, Steps image s 5 5 t ∧ Frame s t [.x5, .x23, .x24, .x31] ∧
      t.pc = (if s.getReg .x24 - 1#64 = 0#64 then 0x10b4#64 else 0x1010#64) ∧
      t.getReg .x5 = 4096#64 ∧ t.getReg .x23 = s.getReg .x31 + 4096#64 ∧
      t.getReg .x31 = s.getReg .x31 + 4096#64 ∧
      t.getReg .x24 = s.getReg .x24 - 1#64 ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ob : advanceSym.res.obligs s := by simp [Result.obligs, advanceSym.res, Oblig.all]
  refine ⟨advanceSym.res.toState s, symRun_sound advanceSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, advanceSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg]

def lbuNext (s : MachineState) (rd rs : Reg) (imm : BitVec 12) : MachineState :=
  (s.setReg rd ((s.getByte (s.getReg rs + signExtend12 imm)).zeroExtend 64)).setPC (s.pc + 4#64)

theorem byte_load_offset {image : Image} {s : MachineState} {rd rs : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs imm)))
    (hv : accessValid (s.getReg rs + signExtend12 imm) 1 = true) :
    Steps image s 1 1 (lbuNext s rd rs imm) := by
  have step : ordinaryStep s (.base (.LBU rd rs imm)) = some (lbuNext s rd rs imm) := by
    simpa [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr, lbuNext]
  exact Steps.step hf step (Steps.refl _)

def headerByte (s : MachineState) (n : Word) : Word :=
  (s.getByte (s.getReg .x22 + n)).zeroExtend 64

theorem header_step {image : Image}
    (h0 : CodeAt image 0x1010#64 [0x000b4c83#32])
    (h1 : CodeAt image 0x1014#64 [0x001b4d03#32])
    (hm : CodeAt image 0x1018#64 headerMidWords)
    (h2 : CodeAt image 0x1020#64 [0x002b4d03#32])
    (h3 : CodeAt image 0x1024#64 [0x003b4d83#32])
    (ht : CodeAt image 0x1028#64 headerTailWords)
    (s : MachineState) (pc : s.pc = 0x1010#64)
    (valid : ∀ n : Fin 4, accessValid (s.getReg .x22 + BitVec.ofNat 64 n.val) 1 = true) :
    ∃ t, Steps image s 10 10 t ∧ Frame s t [.x18, .x19, .x21, .x22, .x25, .x26, .x27] ∧
      t.pc = 0x1038#64 ∧
      t.getReg .x25 = (headerByte s 0#64 ||| (headerByte s 1#64 <<< 8)) ∧
      t.getReg .x18 = s.getReg .x22 + 4#64 ∧
      t.getReg .x19 = (s.getReg .x22 + 4#64) + headerByte s 2#64 ∧
      t.getReg .x22 = ((s.getReg .x22 + 4#64) + headerByte s 2#64) + headerByte s 3#64 ∧
      t.getReg .x21 = 0#64 ∧ (∀ a, t.getMem a = s.getMem a) := by
  have f0 : fetch image s = some (.base (.LBU .x25 .x22 0#12)) := by
    rw [CodeAt.fetch h0 s pc]; rfl
  have v0 : accessValid (s.getReg .x22 + signExtend12 0#12) 1 = true := by
    simpa [signExtend12] using valid ⟨0, by decide⟩
  have r0 := byte_load_offset f0 v0
  let a := lbuNext s .x25 .x22 0#12
  have apc : a.pc = 0x1014#64 := by simp [a, lbuNext, MachineState.setPC, pc]
  have f1 : fetch image a = some (.base (.LBU .x26 .x22 1#12)) := by
    rw [CodeAt.fetch h1 a apc]; rfl
  have v1 : accessValid (a.getReg .x22 + signExtend12 1#12) 1 = true := by
    simpa [a, lbuNext, MachineState.getReg, MachineState.setReg, MachineState.setPC,
      signExtend12] using valid ⟨1, by decide⟩
  have r1 := byte_load_offset f1 v1
  let b := lbuNext a .x26 .x22 1#12
  have bpc : b.pc = 0x1018#64 := by simp [b, lbuNext, MachineState.setPC, apc]
  have om : headerMidSym.res.obligs b := by
    simp [Result.obligs, headerMidSym.res, Oblig.all]
  have rm := symRun_sound headerMidSym hm b bpc om
  let m := headerMidSym.res.toState b
  have mpc : m.pc = 0x1020#64 := rfl
  have f2 : fetch image m = some (.base (.LBU .x26 .x22 2#12)) := by
    rw [CodeAt.fetch h2 m mpc]; rfl
  have v2 : accessValid (m.getReg .x22 + signExtend12 2#12) 1 = true := by
    change accessValid (s.getReg .x22 + 2#64) 1 = true
    exact valid ⟨2, by decide⟩
  have r2 := byte_load_offset f2 v2
  let c := lbuNext m .x26 .x22 2#12
  have cpc : c.pc = 0x1024#64 := rfl
  have f3 : fetch image c = some (.base (.LBU .x27 .x22 3#12)) := by
    rw [CodeAt.fetch h3 c cpc]; rfl
  have v3 : accessValid (c.getReg .x22 + signExtend12 3#12) 1 = true := by
    change accessValid (s.getReg .x22 + 3#64) 1 = true
    exact valid ⟨3, by decide⟩
  have r3 := byte_load_offset f3 v3
  let d := lbuNext c .x27 .x22 3#12
  have dpc : d.pc = 0x1028#64 := rfl
  have ot : headerTailSym.res.obligs d := by
    simp [Result.obligs, headerTailSym.res, Oblig.all]
  have rt := symRun_sound headerTailSym ht d dpc ot
  refine ⟨headerTailSym.res.toState d, ?_, ?_, ?_⟩
  · simpa [headerMidSym.res, headerTailSym.res] using
      ((((r0.trans r1).trans rm).trans r2).trans r3).trans rt
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [d, c, m, b, a, lbuNext, headerByte, Result.toState, SymState.toState,
      headerMidSym.res, headerTailSym.res, RegFile.get, MachineState.getReg,
      MachineState.getMem, MachineState.getByte, MachineState.setReg, MachineState.setPC,
      E.eval, BinOp.eval, memEval, signExtend12]

#print axioms reset_step
#print axioms setup_step
#print axioms advance_step
#print axioms byte_load_offset
#print axioms header_step
end YukonR50.HuffmanNative

end R50Bundle_HuffmanBookControl


section R50Bundle_HuffmanWordModel

/-! Machine-shaped canonical decoder for the exact native boot.
This finite model is not yet a theorem about executing the boot image. Its
Word cursor is intended to match the framed native loop exactly. -/
namespace YukonR50.HuffmanWord
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

structure Cursor where
  code : Word := 0
  offset : Word := 0
  countPtr : Word := 0
  bits : Word := 0
  inputPtr : Word := 0
  byte : Word := 0
  deriving DecidableEq, Repr

def refill (read : Word → Byte) (c : Cursor) : Cursor :=
  if c.bits = 0 then
    { c with
      bits := 8
      inputPtr := c.inputPtr + 1
      byte := (read c.inputPtr).zeroExtend 64 }
  else c

def bitStep (read : Word → Byte) (c : Cursor) : Cursor × Word :=
  let d := refill read c
  let count := (read d.countPtr).zeroExtend 64
  ({ d with
      code := (d.code <<< 1) ||| ((d.byte >>> 7) &&& 1)
      countPtr := d.countPtr + 1
      bits := d.bits - 1
      byte := d.byte <<< 1 }, count)

def miss (c : Cursor) (count : Word) : Cursor :=
  { c with code := c.code - count, offset := c.offset + count }

def symbol (read : Word → Byte) : Nat → Cursor → Option (Cursor × Nat)
  | 0, _ => none
  | fuel + 1, c =>
      let (d, count) := bitStep read c
      let cycles := (if c.bits = 0 then 4 else 1) + 9
      if d.code.ult count then some (d, cycles)
      else do
        let (e, rest) ← symbol read fuel (miss d count)
        return (e, cycles + 3 + rest)

def readValid (c : Cursor) : Bool :=
  accessValid c.inputPtr 1 && accessValid c.countPtr 1

def validTrace (read : Word → Byte) : Nat → Cursor → Bool
  | 0, _ => false
  | fuel + 1, c =>
      let (d, count) := bitStep read c
      readValid c &&
        (if d.code.ult count then true else validTrace read fuel (miss d count))

def decode (read : Word → Byte) (countBase symbols : Word) :
    Nat → Cursor → Option (List Byte × Cursor × Nat)
  | 0, c => some ([], c, 0)
  | n + 1, c => do
      let start := { c with code := 0#64, offset := 0#64, countPtr := countBase }
      let (d, cost) ← symbol read 10 start
      let value := read (d.code + d.offset + symbols)
      let (values, final, rest) ← decode read countBase symbols n d
      return (value :: values, final, cost + 10 + rest)

def arrayRead (bytes : Array Byte) (a : Word) : Byte :=
  bytes[a.toNat]?.getD 0

def modelBytes (counts symbols payload : List Nat) : Array Byte :=
  ((counts ++ symbols ++ payload).map (BitVec.ofNat 8)).toArray

def modelDecode (counts symbols payload : List Nat) (n : Nat) :=
  let data := modelBytes counts symbols payload
  decode (arrayRead data) 0 (BitVec.ofNat 64 counts.length) n
    { inputPtr := BitVec.ofNat 64 (counts.length + symbols.length) }

theorem symbol_cost (read : Word → Byte) (fuel : Nat) :
    ∀ c d cost, symbol read fuel c = some (d, cost) → cost ≤ 16 * fuel := by
  induction fuel with
  | zero => intro c d cost h; simp [symbol] at h
  | succ fuel ih =>
      intro c d cost h
      simp only [symbol] at h
      split at h
      · cases h
        split <;> omega
      · cases hs : symbol read fuel (miss (bitStep read c).1 (bitStep read c).2) with
        | none => simp [hs] at h
        | some r =>
            rcases r with ⟨e, rest⟩
            simp [hs] at h
            rcases h with ⟨rfl, rfl⟩
            have hr := ih _ _ _ hs
            split <;> omega

/-- Compose bounded decoder chunks without reducing the preceding chunks again. -/
theorem decode_add (read : Word → Byte) (countBase symbols : Word) (m : Nat) :
    ∀ n c xs d firstCost ys e secondCost,
      decode read countBase symbols m c = some (xs, d, firstCost) →
      decode read countBase symbols n d = some (ys, e, secondCost) →
      decode read countBase symbols (m + n) c =
        some (xs ++ ys, e, firstCost + secondCost) := by
  induction m with
  | zero =>
      intro n c xs d firstCost ys e secondCost h1 h2
      simp [decode] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      simpa using h2
  | succ m ih =>
      intro n c xs d firstCost ys e secondCost h1 h2
      cases hs : symbol read 10 { c with code := 0#64, offset := 0#64, countPtr := countBase } with
      | none => simp [decode, hs] at h1
      | some pair =>
          rcases pair with ⟨a, cost⟩
          cases hd : decode read countBase symbols m a with
          | none => simp [decode, hs, hd] at h1
          | some result =>
              rcases result with ⟨rest, final, restCost⟩
              simp [decode, hs, hd] at h1
              rcases h1 with ⟨rfl, rfl, rfl⟩
              have hh := ih n a rest final restCost ys e secondCost hd h2
              rw [Nat.succ_add, decode, hs]
              simp [hh, Nat.add_assoc]

#print axioms symbol_cost
#print axioms decode_add
end YukonR50.HuffmanWord

end R50Bundle_HuffmanWordModel


section R50Bundle_HuffmanLoop

/-! Native execution bridge for the machine-shaped Huffman cursor. -/
namespace YukonR50.HuffmanLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative
open YukonR50.HuffmanWord
set_option maxRecDepth 8000

structure CursorAt (s : MachineState) (c : Cursor) : Prop where
  code : s.getReg .x5 = c.code
  offset : s.getReg .x6 = c.offset
  countPtr : s.getReg .x7 = c.countPtr
  bits : s.getReg .x21 = c.bits
  inputPtr : s.getReg .x22 = c.inputPtr
  byte : s.getReg .x28 = c.byte

structure DecoderCode (image : Image) : Prop where
  refillBranch : CodeAt image 0x1044#64 refillBranchWords
  refillLoad : CodeAt image 0x1048#64 [0x000b4e03#32]
  refillSuffix : CodeAt image 0x104c#64 refillSuffixWords
  bitHead : CodeAt image 0x1054#64 bitPrefix
  countLoad : CodeAt image 0x106c#64 [0x0003cf03#32]
  suffix : CodeAt image 0x1070#64 bitSuffix
  miss : CodeAt image 0x1078#64 missWords

def loopClobbers : List Reg := [.x5, .x6, .x7, .x21, .x22, .x28, .x29, .x30]

theorem bytes_of_mem {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : ∀ a, t.getByte a = s.getByte a := by
  intro a
  simp only [MachineState.getByte, h]

theorem frame_trans {s u t : MachineState} {a b c : List Reg}
    (h1 : Frame s u a) (h2 : Frame u t b)
    (ha : ∀ r, r ∈ a → r ∈ c) (hb : ∀ r, r ∈ b → r ∈ c) : Frame s t c := by
  intro r hr
  rw [h2 r (fun h => hr (hb r h)), h1 r (fun h => hr (ha r h))]

theorem refill_cursor {s t : MachineState} {c : Cursor} {read : Word → Byte}
    (h : CursorAt s c) (reader : ∀ a, s.getByte a = read a)
    (frame : Frame s t [.x21, .x22, .x28])
    (bits : t.getReg .x21 = if s.getReg .x21 = 0#64 then 8#64 else s.getReg .x21)
    (input : t.getReg .x22 = if s.getReg .x21 = 0#64 then s.getReg .x22 + 1 else s.getReg .x22)
    (byte : t.getReg .x28 = if s.getReg .x21 = 0#64 then (s.getByte (s.getReg .x22)).zeroExtend 64 else s.getReg .x28) :
    CursorAt t (refill read c) := by
  constructor
  · rw [frame .x5 (by decide), h.code]
    by_cases z : c.bits = 0#64 <;> simp [refill, z]
  · rw [frame .x6 (by decide), h.offset]
    by_cases z : c.bits = 0#64 <;> simp [refill, z]
  · rw [frame .x7 (by decide), h.countPtr]
    by_cases z : c.bits = 0#64 <;> simp [refill, z]
  · rw [bits, h.bits]
    by_cases z : c.bits = 0#64 <;> simp [refill, z]
  · rw [input, h.bits, h.inputPtr]
    by_cases z : c.bits = 0#64 <;> simp [refill, z]
  · rw [byte, h.bits, h.inputPtr, reader, h.byte]
    by_cases z : c.bits = 0#64 <;> simp [refill, z]

theorem one_bit {image : Image} (code : DecoderCode image)
    (s : MachineState) (c : Cursor) (read : Word → Byte)
    (pc : s.pc = 0x1044#64) (cursor : CursorAt s c)
    (reader : ∀ a, s.getByte a = read a) (valid : readValid c = true) :
    ∃ t n, n ≤ 13 ∧ Steps image s n n t ∧
      CursorAt t (bitStep read c).1 ∧ t.getReg .x30 = (bitStep read c).2 ∧
      t.pc = (if (bitStep read c).1.code.ult (bitStep read c).2 then 0x1084#64 else 0x1078#64) ∧
      Frame s t loopClobbers ∧ (∀ a, t.getMem a = s.getMem a) := by
  have vi : accessValid (s.getReg .x22) 1 = true := by
    rw [cursor.inputPtr]
    exact (Bool.and_eq_true_iff.mp valid).1
  have vc : accessValid c.countPtr 1 = true := (Bool.and_eq_true_iff.mp valid).2
  obtain ⟨u, n, hn, run1, frame1, pc1, bits1, input1, byte1, mem1⟩ :=
    refill_step code.refillBranch code.refillLoad code.refillSuffix s pc vi
  have cu := refill_cursor cursor reader frame1 bits1 input1 byte1
  have reader1 : ∀ a, u.getByte a = read a := by
    intro a
    rw [bytes_of_mem mem1, reader]
  have countPtr1 : (refill read c).countPtr = c.countPtr := by
    by_cases z : c.bits = 0#64 <;> simp [refill, z]
  have valid1 : accessValid (u.getReg .x7) 1 = true := by
    rw [cu.countPtr, countPtr1]; exact vc
  obtain ⟨t, run2, frame2, pc2, code2, count2, ptr2, byte2, bits2, mem2⟩ :=
    bit_step_framed code.bitHead code.countLoad code.suffix u pc1 valid1
  have hnext : nextCode u = (bitStep read c).1.code := by
    simp only [nextCode, cu.code, cu.byte, bitStep] <;> rfl
  have hcount : countByte u = (bitStep read c).2 := by
    simp only [countByte, cu.countPtr, reader1, bitStep]
  refine ⟨t, n + 9, by omega, run1.trans run2, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [code2, hnext]
    · rw [frame2 .x6 (by decide), cu.offset]; rfl
    · rw [ptr2, cu.countPtr]; rfl
    · rw [bits2, cu.bits]; rfl
    · rw [frame2 .x22 (by decide), cu.inputPtr]; rfl
    · rw [byte2, cu.byte]; rfl
  · rw [count2, hcount]
  · simpa [hnext, hcount] using pc2
  · exact frame_trans frame1 frame2
      (by intro r hr; cases r <;> simp_all [loopClobbers])
      (by intro r hr; cases r <;> simp_all [loopClobbers])
  · intro a; rw [mem2, mem1]

/-- The complete canonical-symbol loop, for every byte-valued reader whose
actual accesses are valid. This preserves query-free execution and all memory. -/
theorem symbol_native {image : Image} (code : DecoderCode image)
    (read : Word → Byte) (fuel : Nat) :
    ∀ c out cost s,
      symbol read fuel c = some (out, cost) →
      validTrace read fuel c = true → s.pc = 0x1044#64 →
      CursorAt s c → (∀ a, s.getByte a = read a) →
      ∃ t n, n ≤ 16 * fuel ∧ Steps image s n n t ∧
        CursorAt t out ∧ t.pc = 0x1084#64 ∧
        Frame s t loopClobbers ∧ (∀ a, t.getMem a = s.getMem a) := by
  induction fuel with
  | zero => intro c out cost s result valid pc cursor reader; simp [symbol] at result
  | succ fuel ih =>
      intro c out cost s result valid pc cursor reader
      have validHead : readValid c = true := by
        exact (Bool.and_eq_true_iff.mp valid).1
      obtain ⟨t, n, hn, run, ct, count, pt, ft, mt⟩ :=
        one_bit code s c read pc cursor reader validHead
      by_cases good : (bitStep read c).1.code.ult (bitStep read c).2 = true
      · have r := result
        simp [symbol, good] at r
        rcases r with ⟨rfl, rfl⟩
        exact ⟨t, n, by omega, run, ct, by simpa [good] using pt, ft, mt⟩
      · have pcMiss : t.pc = 0x1078#64 := by simpa [good] using pt
        obtain ⟨u, rm, fm, pm, cm, om, mm⟩ := miss_step_framed code.miss t pcMiss
        have cu : CursorAt u (miss (bitStep read c).1 (bitStep read c).2) := by
          constructor
          · rw [cm, ct.code, count]; rfl
          · rw [om, ct.offset, count]; rfl
          · rw [fm .x7 (by decide), ct.countPtr]; rfl
          · rw [fm .x21 (by decide), ct.bits]; rfl
          · rw [fm .x22 (by decide), ct.inputPtr]; rfl
          · rw [fm .x28 (by decide), ct.byte]; rfl
        have readerU : ∀ a, u.getByte a = read a := by
          intro a
          rw [bytes_of_mem mm, bytes_of_mem mt, reader]
        have tailValid : validTrace read fuel (miss (bitStep read c).1 (bitStep read c).2) = true := by
          have v := valid
          simp [validTrace, good] at v
          exact v.2
        cases rec : symbol read fuel (miss (bitStep read c).1 (bitStep read c).2) with
        | none => simp [symbol, good, rec] at result
        | some pair =>
            rcases pair with ⟨last, tailCost⟩
            have r := result
            simp [symbol, good, rec] at r
            rcases r with ⟨rfl, rfl⟩
            obtain ⟨v, k, hk, rv, cv, pv, fv, mv⟩ :=
              ih _ _ _ u rec tailValid pm cu readerU
            refine ⟨v, n + 3 + k, by omega, (run.trans rm).trans rv, cv, pv, ?_, ?_⟩
            · apply frame_trans (frame_trans ft fm (fun _ h => h) ?_) fv
                (fun _ h => h) (fun _ h => h)
              intro r hr
              cases r <;> simp_all [loopClobbers]
            · intro a; rw [mv, mm, mt]

#print axioms bytes_of_mem
#print axioms frame_trans
#print axioms refill_cursor
#print axioms one_bit
#print axioms symbol_native
end YukonR50.HuffmanLoop

end R50Bundle_HuffmanLoop


section R50Bundle_HuffmanScope

/-! Read-scope certificates connect the finite image reader to actual machine
memory without assuming that secret/input/private-output bytes equal the
compressed image. Scope guards are later checked on bounded exact chunks. -/
namespace YukonR50.HuffmanScope
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.HuffmanWord
set_option maxRecDepth 8000

def scopedSymbol (p : Word → Bool) (read : Word → Byte) : Nat → Cursor → Bool
  | 0, _ => false
  | fuel + 1, c =>
      let (d, count) := bitStep read c
      p c.inputPtr && (p c.countPtr &&
        (if d.code.ult count then true else scopedSymbol p read fuel (miss d count)))

theorem bitStep_congr {read other : Word → Byte} (c : Cursor)
    (hi : read c.inputPtr = other c.inputPtr)
    (hc : read c.countPtr = other c.countPtr) :
    bitStep read c = bitStep other c := by
  by_cases z : c.bits = 0#64 <;> simp [bitStep, refill, z, hi, hc]

theorem symbol_congr (p : Word → Bool) (read other : Word → Byte)
    (agree : ∀ a, p a = true → read a = other a) (fuel : Nat) :
    ∀ c, scopedSymbol p read fuel c = true →
      symbol read fuel c = symbol other fuel c := by
  induction fuel with
  | zero => intro c h; simp [scopedSymbol] at h
  | succ fuel ih =>
      intro c h
      have hi : p c.inputPtr = true := (Bool.and_eq_true_iff.mp h).1
      have hc : p c.countPtr = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
      have step := bitStep_congr c (agree _ hi) (agree _ hc)
      by_cases matched : (bitStep read c).1.code.ult (bitStep read c).2 = true
      · simp only [symbol, ← step, matched, if_true]
      · have ht : scopedSymbol p read fuel (miss (bitStep read c).1 (bitStep read c).2) = true := by
          simpa [scopedSymbol, hi, hc, matched] using h
        have tail := ih _ ht
        simp only [symbol, ← step, matched, if_false, tail]

theorem scoped_transfer (p : Word → Bool) (read other : Word → Byte)
    (agree : ∀ a, p a = true → read a = other a) (fuel : Nat) :
    ∀ c, scopedSymbol p read fuel c = true → scopedSymbol p other fuel c = true := by
  induction fuel with
  | zero => intro c h; simp [scopedSymbol] at h
  | succ fuel ih =>
      intro c h
      have hi : p c.inputPtr = true := (Bool.and_eq_true_iff.mp h).1
      have hc : p c.countPtr = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
      have step := bitStep_congr c (agree _ hi) (agree _ hc)
      by_cases matched : (bitStep read c).1.code.ult (bitStep read c).2 = true
      · simp only [scopedSymbol, ← step, hi, hc, matched, if_true, Bool.and_true] <;> decide
      · have ht : scopedSymbol p read fuel (miss (bitStep read c).1 (bitStep read c).2) = true := by
          simpa [scopedSymbol, hi, hc, matched] using h
        have tail := ih _ ht
        simp only [scopedSymbol, ← step, hi, hc, matched, if_false, tail, Bool.and_true] <;> decide

theorem scoped_valid (p : Word → Bool) (read : Word → Byte)
    (valid : ∀ a, p a = true → accessValid a 1 = true) (fuel : Nat) :
    ∀ c, scopedSymbol p read fuel c = true → validTrace read fuel c = true := by
  induction fuel with
  | zero => intro c h; simp [scopedSymbol] at h
  | succ fuel ih =>
      intro c h
      have hi : p c.inputPtr = true := (Bool.and_eq_true_iff.mp h).1
      have hc : p c.countPtr = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
      have vh : readValid c = true := by simp [readValid, valid _ hi, valid _ hc]
      by_cases matched : (bitStep read c).1.code.ult (bitStep read c).2 = true
      · simp [validTrace, vh, matched]
      · have ht : scopedSymbol p read fuel (miss (bitStep read c).1 (bitStep read c).2) = true := by
          simpa [scopedSymbol, hi, hc, matched] using h
        simp [validTrace, vh, matched, ih _ ht]

def checkedDecode (p : Word → Bool) (read : Word → Byte) (countBase symbols : Word) :
    Nat → Cursor → Option (List Byte × Cursor × Nat)
  | 0, c => some ([], c, 0)
  | n + 1, c => do
      let start := { c with code := 0#64, offset := 0#64, countPtr := countBase }
      if scopedSymbol p read 10 start then
        let (d, cost) ← symbol read 10 start
        if p (d.code + d.offset + symbols) then
          let (values, final, rest) ← checkedDecode p read countBase symbols n d
          return (read (d.code + d.offset + symbols) :: values, final, cost + 10 + rest)
        else none
      else none

theorem checkedDecode_sound (p : Word → Bool) (read : Word → Byte)
    (countBase symbols : Word) (n : Nat) :
    ∀ c result, checkedDecode p read countBase symbols n c = some result →
      decode read countBase symbols n c = some result := by
  induction n with
  | zero => intro c result h; exact h
  | succ n ih =>
      intro c result h
      let start : Cursor := { c with code := 0#64, offset := 0#64, countPtr := countBase }
      by_cases hg : scopedSymbol p read 10 start = true
      · cases hs : symbol read 10 start with
        | none => simp [checkedDecode, start, hg, hs] at h
        | some pair =>
            rcases pair with ⟨d, cost⟩
            by_cases hp : p (d.code + d.offset + symbols) = true
            · cases ht : checkedDecode p read countBase symbols n d with
              | none => simp [checkedDecode, start, hg, hs, hp, ht] at h
              | some tail =>
                  rcases tail with ⟨ys, final, rest⟩
                  have hh := ih d (ys, final, rest) ht
                  have h' := h
                  simp [checkedDecode, start, hg, hs, hp, ht] at h'
                  rw [← h']
                  rw [decode]
                  change (symbol read 10 start).bind _ = _
                  rw [hs]
                  simp [hh]
            · simp [checkedDecode, start, hg, hs, hp] at h
      · simp [checkedDecode, start, hg] at h

theorem checkedDecode_add (p : Word → Bool) (read : Word → Byte)
    (countBase symbols : Word) (m : Nat) :
    ∀ n c xs d firstCost ys e secondCost,
      checkedDecode p read countBase symbols m c = some (xs, d, firstCost) →
      checkedDecode p read countBase symbols n d = some (ys, e, secondCost) →
      checkedDecode p read countBase symbols (m + n) c =
        some (xs ++ ys, e, firstCost + secondCost) := by
  induction m with
  | zero =>
      intro n c xs d firstCost ys e secondCost h1 h2
      simp [checkedDecode] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      simpa using h2
  | succ m ih =>
      intro n c xs d firstCost ys e secondCost h1 h2
      let start : Cursor := { c with code := 0#64, offset := 0#64, countPtr := countBase }
      by_cases hg : scopedSymbol p read 10 start = true
      · cases hs : symbol read 10 start with
        | none => simp [checkedDecode, start, hg, hs] at h1
        | some pair =>
            rcases pair with ⟨a, cost⟩
            by_cases hp : p (a.code + a.offset + symbols) = true
            · cases hd : checkedDecode p read countBase symbols m a with
              | none => simp [checkedDecode, start, hg, hs, hp, hd] at h1
              | some result =>
                  rcases result with ⟨rest, final, restCost⟩
                  simp [checkedDecode, start, hg, hs, hp, hd] at h1
                  rcases h1 with ⟨rfl, rfl, rfl⟩
                  have hh := ih n a rest final restCost ys e secondCost hd h2
                  rw [Nat.succ_add, checkedDecode]
                  change (if scopedSymbol p read 10 start then _ else _) = _
                  rw [hg]
                  change (symbol read 10 start).bind _ = _
                  rw [hs]
                  simp [hp, hh, Nat.add_assoc]
            · simp [checkedDecode, start, hg, hs, hp] at h1
      · simp [checkedDecode, start, hg] at h1

#print axioms bitStep_congr
#print axioms symbol_congr
#print axioms scoped_valid
#print axioms scoped_transfer
#print axioms checkedDecode_sound
#print axioms checkedDecode_add
end YukonR50.HuffmanScope

end R50Bundle_HuffmanScope


section R50Bundle_HuffmanScopedNative

/-! Instantiating the native symbol loop requires equality only on certified
read locations. No premise equates arbitrary secret or output RAM to image data. -/
namespace YukonR50.HuffmanScopedNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanWord
open YukonR50.HuffmanLoop YukonR50.HuffmanScope

theorem symbol_read_scope {image : Image} (code : DecoderCode image)
    (p : Word → Bool) (read : Word → Byte)
    (valid : ∀ a, p a = true → accessValid a 1 = true)
    (fuel : Nat) (c out : Cursor) (cost : Nat)
    (scope : scopedSymbol p read fuel c = true)
    (result : symbol read fuel c = some (out, cost))
    (s : MachineState) (pc : s.pc = 0x1044#64) (cursor : CursorAt s c)
    (readerMatches : ∀ a, p a = true → s.getByte a = read a) :
    ∃ t n, n ≤ 16 * fuel ∧ Steps image s n n t ∧
      CursorAt t out ∧ t.pc = 0x1084#64 ∧
      Frame s t loopClobbers ∧ (∀ a, t.getMem a = s.getMem a) := by
  let actual : Word → Byte := s.getByte
  have agree : ∀ a, p a = true → read a = actual a :=
    fun a h => (readerMatches a h).symm
  have actualScope := scoped_transfer p read actual agree fuel c scope
  have equal := symbol_congr p read actual agree fuel c scope
  have actualResult : symbol actual fuel c = some (out, cost) := equal.symm.trans result
  have actualValid := scoped_valid p actual valid fuel c actualScope
  exact symbol_native code actual fuel c out cost s actualResult actualValid pc cursor (fun _ => rfl)

theorem getByte_store_other (s : MachineState) (address query : Word) (value : Byte)
    (separated : alignToDword query ≠ alignToDword address) :
    (s.setByte address value).getByte query = s.getByte query := by
  simp [MachineState.setByte, MachineState.getByte, MachineState.setMem,
    MachineState.getMem, separated, Ne.symm separated]

theorem reader_after_byte_store (s : MachineState) (p : Word → Bool)
    (read : Word → Byte) (address : Word) (value : Byte)
    (readerMatches : ∀ a, p a = true → s.getByte a = read a)
    (separated : ∀ a, p a = true → alignToDword a ≠ alignToDword address) :
    ∀ a, p a = true → (s.setByte address value).getByte a = read a := by
  intro a ha
  rw [getByte_store_other s address a value (separated a ha), readerMatches a ha]

#print axioms symbol_read_scope
#print axioms getByte_store_other
#print axioms reader_after_byte_store
end YukonR50.HuffmanScopedNative

end R50Bundle_HuffmanScopedNative


section R50Bundle_HuffmanByte

/-! One complete decoded byte: reset, bounded symbol loop, and output store.
The bit cursor survives emission; the code/offset registers are reset again
before the next byte. All memory and register changes are explicit. -/
namespace YukonR50.HuffmanByte
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanWord
open YukonR50.HuffmanLoop YukonR50.HuffmanScope YukonR50.HuffmanScopedNative
set_option maxRecDepth 8000

structure BitCursorAt (s : MachineState) (c : Cursor) : Prop where
  bits : s.getReg .x21 = c.bits
  inputPtr : s.getReg .x22 = c.inputPtr
  byte : s.getReg .x28 = c.byte

structure BookCode (image : Image) : Prop where
  reset : CodeAt image 0x1038#64 resetWords
  decoder : DecoderCode image
  emitHead : CodeAt image 0x1084#64 emitPrefixWords
  emitLoad : CodeAt image 0x108c#64 [0x0002c283#32]
  emitStore : CodeAt image 0x1090#64 [0x005b8023#32]
  emitTail : CodeAt image 0x1094#64 emitSuffixWords

def bookClobbers : List Reg := [.x5, .x6, .x7, .x21, .x22, .x23, .x25, .x28, .x29, .x30]

theorem setByte_mem_congr {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) (address : Word) (value : Byte) :
    ∀ a, (t.setByte address value).getMem a = (s.setByte address value).getMem a := by
  have hm : t.mem = s.mem := funext h
  simp [MachineState.setByte, MachineState.getMem, MachineState.setMem, hm]

theorem decode_byte {image : Image} (code : BookCode image)
    (p : Word → Bool) (read : Word → Byte)
    (valid : ∀ a, p a = true → accessValid a 1 = true)
    (cb syms : Word) (c out : Cursor) (cost : Nat)
    (scope : scopedSymbol p read 10 { c with code := 0#64, offset := 0#64, countPtr := cb } = true)
    (result : symbol read 10 { c with code := 0#64, offset := 0#64, countPtr := cb } = some (out, cost))
    (valueScope : p (out.code + out.offset + syms) = true)
    (s : MachineState) (pc : s.pc = 0x1038#64) (cursor : BitCursorAt s c)
    (countBase : s.getReg .x18 = cb) (symbols : s.getReg .x19 = syms)
    (readerMatches : ∀ a, p a = true → s.getByte a = read a)
    (validWrite : accessValid (s.getReg .x23) 1 = true) :
    ∃ t n, n ≤ 170 ∧ Steps image s n n t ∧ Frame s t bookClobbers ∧
      BitCursorAt t out ∧
      t.pc = (if s.getReg .x25 - 1#64 = 0#64 then 0x10a0#64 else 0x1038#64) ∧
      t.getReg .x23 = s.getReg .x23 + 1#64 ∧
      t.getReg .x25 = s.getReg .x25 - 1#64 ∧
      (∀ a, t.getMem a =
        (s.setByte (s.getReg .x23) (read (out.code + out.offset + syms))).getMem a) := by
  obtain ⟨r, run1, frame1, pc1, code1, offset1, ptr1, mem1⟩ := reset_step code.reset s pc
  have cr : CursorAt r { c with code := 0#64, offset := 0#64, countPtr := cb } := by
    constructor
    · exact code1
    · exact offset1
    · exact ptr1.trans countBase
    · exact (frame1 .x21 (by decide)).trans cursor.bits
    · exact (frame1 .x22 (by decide)).trans cursor.inputPtr
    · exact (frame1 .x28 (by decide)).trans cursor.byte
  have reader1 : ∀ a, p a = true → r.getByte a = read a := by
    intro a h
    rw [bytes_of_mem mem1]
    exact readerMatches a h
  obtain ⟨u, k, hk, run2, cu, pc2, frame2, mem2⟩ :=
    symbol_read_scope code.decoder p read valid 10 _ out cost scope result r pc1 cr reader1
  have mem12 : ∀ a, u.getMem a = s.getMem a := by
    intro a; rw [mem2, mem1]
  have dest2 : u.getReg .x23 = s.getReg .x23 :=
    (frame2 .x23 (by decide)).trans (frame1 .x23 (by decide))
  have count2 : u.getReg .x25 = s.getReg .x25 :=
    (frame2 .x25 (by decide)).trans (frame1 .x25 (by decide))
  have symbols2 : u.getReg .x19 = syms :=
    (frame2 .x19 (by decide)).trans ((frame1 .x19 (by decide)).trans symbols)
  have address2 : symbolAddress u = out.code + out.offset + syms := by
    simp only [symbolAddress, cu.code, cu.offset, symbols2]
  have value2 : u.getByte (symbolAddress u) = read (out.code + out.offset + syms) := by
    rw [address2, bytes_of_mem mem12]
    exact readerMatches _ valueScope
  have vr : accessValid (symbolAddress u) 1 = true := by
    rw [address2]; exact valid _ valueScope
  have vw : accessValid (u.getReg .x23) 1 = true := by
    rw [dest2]; exact validWrite
  obtain ⟨t, run3, frame3, pc3, dest3, count3, mem3⟩ :=
    emit_step code.emitHead code.emitLoad code.emitStore code.emitTail u pc2 vr vw
  refine ⟨t, k + 10, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (run1.trans run2).trans run3
  · have f12 : Frame s u bookClobbers := frame_trans frame1 frame2
      (by intro q h; cases q <;> simp_all [bookClobbers])
      (by intro q h; cases q <;> simp_all [loopClobbers, bookClobbers])
    exact frame_trans f12 frame3 (fun _ h => h)
      (by intro q h; cases q <;> simp_all [bookClobbers])
  · constructor
    · exact (frame3 .x21 (by decide)).trans cu.bits
    · exact (frame3 .x22 (by decide)).trans cu.inputPtr
    · exact (frame3 .x28 (by decide)).trans cu.byte
  · simpa only [count2] using pc3
  · calc
      t.getReg .x23 = u.getReg .x23 + 1 := dest3
      _ = s.getReg .x23 + 1#64 := by rw [dest2]; rfl
  · calc
      t.getReg .x25 = u.getReg .x25 - 1 := count3
      _ = s.getReg .x25 - 1#64 := by rw [count2]; rfl
  · intro a
    rw [mem3 a, dest2, value2]
    exact setByte_mem_congr mem12 _ _ a

#print axioms setByte_mem_congr
#print axioms decode_byte
end YukonR50.HuffmanByte

end R50Bundle_HuffmanByte


section R50Bundle_HuffmanBook

/-! Complete native execution of a checked canonical-code book.
The proof counts every reset, failed prefix, successful symbol and output store.
Output memory is described by an explicit byte-write fold. -/
namespace YukonR50.HuffmanBook
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanWord
open YukonR50.HuffmanLoop YukonR50.HuffmanScope YukonR50.HuffmanScopedNative
open YukonR50.HuffmanByte
set_option maxRecDepth 8000

def putBytes (s : MachineState) (dest : Nat) : List Byte → MachineState
  | [] => s
  | b :: bs => putBytes (s.setByte (BitVec.ofNat 64 dest) b) (dest + 1) bs

theorem putBytes_mem_congr (bytes : List Byte) {s t : MachineState} (dest : Nat)
    (h : ∀ a, t.getMem a = s.getMem a) :
    ∀ a, (putBytes t dest bytes).getMem a = (putBytes s dest bytes).getMem a := by
  induction bytes generalizing s t dest with
  | nil => exact h
  | cons b bs ih =>
      exact ih (dest + 1) (setByte_mem_congr h (BitVec.ofNat 64 dest) b)

theorem word_succ_sub (n : Nat) : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  change BitVec.ofNat 64 (n + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 n
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem word_nat_zero_iff (n : Nat) (bound : n < 2^64) :
    BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  constructor
  · intro h
    have z := congrArg BitVec.toNat h
    change n % 18446744073709551616 = 0 at z
    have small : n < 18446744073709551616 := bound
    rw [Nat.mod_eq_of_lt small] at z
    exact z
  · intro h; subst n; rfl

theorem decode_native {image : Image} (code : BookCode image)
    (p : Word → Bool) (read : Word → Byte)
    (valid : ∀ a, p a = true → accessValid a 1 = true)
    (cb syms : Word) (n : Nat) :
    ∀ (c final : Cursor) (values : List Byte) (cost dest : Nat) (s : MachineState),
      n < 2^64 →
      checkedDecode p read cb syms n c = some (values, final, cost) →
      s.pc = (if n = 0 then 0x10a0#64 else 0x1038#64) →
      BitCursorAt s c → s.getReg .x18 = cb → s.getReg .x19 = syms →
      s.getReg .x23 = BitVec.ofNat 64 dest → s.getReg .x25 = BitVec.ofNat 64 n →
      (∀ a, p a = true → s.getByte a = read a) →
      (∀ i, i < n → accessValid (BitVec.ofNat 64 (dest + i)) 1 = true) →
      (∀ i, i < n → ∀ a, p a = true →
        alignToDword a ≠ alignToDword (BitVec.ofNat 64 (dest + i))) →
      ∃ t steps, steps ≤ 170*n ∧ Steps image s steps steps t ∧
        Frame s t bookClobbers ∧ BitCursorAt t final ∧ t.pc = 0x10a0#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 (dest + n) ∧ t.getReg .x25 = 0#64 ∧
        (∀ a, t.getMem a = (putBytes s dest values).getMem a) ∧
        (∀ a, p a = true → t.getByte a = read a) := by
  induction n with
  | zero =>
      intro c final values cost dest s bound result pc cursor cbAt symsAt destAt countAt readerMatches validDest separated
      simp only [checkedDecode, Option.some.injEq, Prod.mk.injEq] at result
      rcases result with ⟨rfl, rfl, rfl⟩
      refine ⟨s, 0, by omega, Steps.refl s, ?_, cursor, ?_, ?_, countAt, ?_, readerMatches⟩
      · intro r _; rfl
      · simpa using pc
      · simpa using destAt
      · intro a; rfl
  | succ n ih =>
      intro c final values cost dest s bound result pc cursor cbAt symsAt destAt countAt readerMatches validDest separated
      let start : Cursor := { c with code := 0#64, offset := 0#64, countPtr := cb }
      by_cases hg : scopedSymbol p read 10 start = true
      · cases hs : symbol read 10 start with
        | none => simp [checkedDecode, start, hg, hs] at result
        | some pair =>
            rcases pair with ⟨d, headCost⟩
            by_cases hp : p (d.code + d.offset + syms) = true
            · cases ht : checkedDecode p read cb syms n d with
              | none => simp [checkedDecode, start, hg, hs, hp, ht] at result
              | some tail =>
                  rcases tail with ⟨ys, endCursor, restCost⟩
                  have r := result
                  simp [checkedDecode, start, hg, hs, hp, ht] at r
                  rcases r with ⟨rfl, rfl, rfl⟩
                  have entry : s.pc = 0x1038#64 := by simpa using pc
                  have write0 : accessValid (s.getReg .x23) 1 = true := by
                    rw [destAt]
                    simpa using validDest 0 (by omega)
                  obtain ⟨u, k, hk, run1, frame1, cursor1, pc1, dest1, count1, mem1⟩ :=
                    decode_byte code p read valid cb syms c d headCost hg hs hp
                      s entry cursor cbAt symsAt readerMatches write0
                  have cbu : u.getReg .x18 = cb := (frame1 .x18 (by decide)).trans cbAt
                  have symsu : u.getReg .x19 = syms := (frame1 .x19 (by decide)).trans symsAt
                  have destu : u.getReg .x23 = BitVec.ofNat 64 (dest + 1) := by
                    rw [dest1, destAt, BitVec.ofNat_add]
                  have countu : u.getReg .x25 = BitVec.ofNat 64 n := by
                    rw [count1, countAt, word_succ_sub]
                  have entryu : u.pc = (if n = 0 then 0x10a0#64 else 0x1038#64) := by
                    simpa [countAt, word_succ_sub, word_nat_zero_iff n (by omega)] using pc1
                  have headMem : ∀ a, u.getMem a =
                      (s.setByte (BitVec.ofNat 64 dest) (read (d.code + d.offset + syms))).getMem a := by
                    simpa only [destAt] using mem1
                  have readeru : ∀ a, p a = true → u.getByte a = read a := by
                    intro a ha
                    rw [bytes_of_mem headMem]
                    exact reader_after_byte_store s p read (BitVec.ofNat 64 dest)
                      (read (d.code + d.offset + syms)) readerMatches
                      (by intro a ha; simpa using separated 0 (by omega) a ha) a ha
                  have validu : ∀ i, i < n →
                      accessValid (BitVec.ofNat 64 ((dest + 1) + i)) 1 = true := by
                    intro i hi
                    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                      validDest (i + 1) (by omega)
                  have separatedu : ∀ i, i < n → ∀ a, p a = true →
                      alignToDword a ≠ alignToDword (BitVec.ofNat 64 ((dest + 1) + i)) := by
                    intro i hi a ha
                    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                      separated (i + 1) (by omega) a ha
                  obtain ⟨t, k2, hk2, run2, frame2, cursor2, pc2, dest2, count2, mem2, reader2⟩ :=
                    ih d endCursor ys restCost (dest + 1) u (by omega) ht entryu cursor1
                      cbu symsu destu countu readeru validu separatedu
                  refine ⟨t, k + k2, by omega, run1.trans run2, ?_, cursor2, pc2, ?_, count2, ?_, reader2⟩
                  · exact frame_trans frame1 frame2 (fun _ h => h) (fun _ h => h)
                  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using dest2
                  · intro a
                    rw [mem2 a]
                    exact putBytes_mem_congr ys (dest + 1) headMem a
            · simp [checkedDecode, start, hg, hs, hp] at result
      · simp [checkedDecode, start, hg] at result

#print axioms putBytes_mem_congr
#print axioms word_succ_sub
#print axioms word_nat_zero_iff
#print axioms decode_native
end YukonR50.HuffmanBook

end R50Bundle_HuffmanBook


section R50Bundle_BootErase

/-! Native erasure of the extra encoded source bytes before guest entry. -/
namespace YukonR50.BootErase
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanLoop YukonR50.HuffmanBook
set_option maxRecDepth 8000

def clearSetupWords : List (BitVec 32) := [0x010002b7#32, 0xf3028293#32, 0x00010313#32]
def clearTailWords : List (BitVec 32) := [0x00130313#32, 0xfe536ce3#32]
shrincs_block clearSetupSym := symRun {} clearSetupWords 0x1168#64 4
shrincs_block clearTailSym := symRun {} clearTailWords 0x1178#64 3

theorem clear_setup {image : Image} (code : CodeAt image 0x1168#64 clearSetupWords)
    (s : MachineState) (pc : s.pc = 0x1168#64) :
    ∃ t, Steps image s 3 3 t ∧ Frame s t [.x5, .x6] ∧ t.pc = 0x1174#64 ∧
      t.getReg .x5 = 0xffff30#64 ∧ t.getReg .x6 = s.getReg .x2 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : clearSetupSym.res.obligs s := by simp [Result.obligs, clearSetupSym.res, Oblig.all]
  refine ⟨clearSetupSym.res.toState s, symRun_sound clearSetupSym code s pc ob, ?_, ?_⟩
  · intro r hr; cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, clearSetupSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, memEval]

theorem clear_step {image : Image}
    (store : CodeAt image 0x1174#64 [0x00030023#32])
    (tail : CodeAt image 0x1178#64 clearTailWords)
    (s : MachineState) (pc : s.pc = 0x1174#64)
    (valid : accessValid (s.getReg .x6) 1 = true) :
    ∃ t, Steps image s 3 3 t ∧ Frame s t [.x6] ∧
      t.pc = (if (s.getReg .x6 + 1#64).ult (s.getReg .x5) then 0x1174#64 else 0x1180#64) ∧
      t.getReg .x6 = s.getReg .x6 + 1#64 ∧
      (∀ a, t.getMem a = (s.setByte (s.getReg .x6) 0#8).getMem a) := by
  have fetchStore : fetch image s = some (.base (.SB .x6 .x0 0#12)) := by
    rw [CodeAt.fetch store s pc]; rfl
  have run1 := byte_store fetchStore valid
  let w := (s.setByte (s.getReg .x6) 0#8).setPC (s.pc + 4#64)
  have wpc : w.pc = 0x1178#64 := by simp [w, MachineState.setPC, pc]
  have ob : clearTailSym.res.obligs w := by simp [Result.obligs, clearTailSym.res, Oblig.all]
  have run2 := symRun_sound clearTailSym tail w wpc ob
  refine ⟨clearTailSym.res.toState w, ?_, ?_, ?_⟩
  · simpa [w, clearTailSym.res, MachineState.getReg] using run1.trans run2
  · intro r hr; cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [w, Result.toState, SymState.toState, clearTailSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, MachineState.setPC, MachineState.setByte,
      MachineState.setMem, E.eval, BinOp.eval, CmpOp.eval, memEval] <;> rfl

theorem word_ult_nat (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  change decide (a % 18446744073709551616 < b % 18446744073709551616) = _
  have aa : a < 18446744073709551616 := ha
  have bb : b < 18446744073709551616 := hb
  rw [Nat.mod_eq_of_lt aa, Nat.mod_eq_of_lt bb]

theorem erase_loop {image : Image}
    (store : CodeAt image 0x1174#64 [0x00030023#32])
    (tail : CodeAt image 0x1178#64 clearTailWords) (n : Nat) :
    ∀ (s : MachineState) (base : Nat), base + n < MEMORY_BYTES →
      s.pc = (if n = 0 then 0x1180#64 else 0x1174#64) →
      s.getReg .x5 = BitVec.ofNat 64 (base + n) → s.getReg .x6 = BitVec.ofNat 64 base →
      ∃ t, Steps image s (3*n) (3*n) t ∧ Frame s t [.x6] ∧
        t.pc = 0x1180#64 ∧ t.getReg .x6 = BitVec.ofNat 64 (base + n) ∧
        (∀ a, t.getMem a = (putBytes s base (List.replicate n 0#8)).getMem a) := by
  induction n with
  | zero =>
      intro s base bound pc limit current
      refine ⟨s, Steps.refl s, ?_, ?_, ?_, ?_⟩
      · intro r _; rfl
      · simpa using pc
      · simpa using current
      · intro a; rfl
  | succ n ih =>
      intro s base bound pc limit current
      have memSize : MEMORY_BYTES = 16777216 := rfl
      have vb : (BitVec.ofNat 64 base).toNat = base := by
        change base % 18446744073709551616 = base
        apply Nat.mod_eq_of_lt
        rw [memSize] at bound; omega
      have valid : accessValid (s.getReg .x6) 1 = true := by
        rw [current]
        change (decide ((BitVec.ofNat 64 base).toNat + 1 ≤ MEMORY_BYTES) &&
          decide ((BitVec.ofNat 64 base).toNat % 1 = 0)) = true
        rw [vb]
        simp only [Nat.mod_one, decide_true, Bool.and_true, decide_eq_true_eq]
        omega
      have entry : s.pc = 0x1174#64 := by simpa using pc
      obtain ⟨u, run1, frame1, pc1, current1, mem1⟩ := clear_step store tail s entry valid
      have next : u.getReg .x6 = BitVec.ofNat 64 (base + 1) := by
        rw [current1, current, BitVec.ofNat_add]
      have lim : u.getReg .x5 = BitVec.ofNat 64 ((base + 1) + n) := by
        rw [frame1 .x5 (by decide), limit]
        congr 1; omega
      have cmp : (s.getReg .x6 + 1#64).ult (s.getReg .x5) = decide (0 < n) := by
        have addWord : s.getReg .x6 + 1#64 = BitVec.ofNat 64 (base + 1) := by
          rw [current, BitVec.ofNat_add]
        calc
          (s.getReg .x6 + 1#64).ult (s.getReg .x5) =
              (BitVec.ofNat 64 (base + 1)).ult (BitVec.ofNat 64 (base + (n + 1))) := by
            rw [addWord, limit]
          _ = decide (base + 1 < base + (n + 1)) :=
            word_ult_nat (base + 1) (base + (n + 1))
              (by rw [memSize] at bound; omega) (by rw [memSize] at bound; omega)
          _ = decide (0 < n) := by simp
      have entryu : u.pc = (if n = 0 then 0x1180#64 else 0x1174#64) := by
        rw [pc1, cmp]
        by_cases hn : n = 0 <;> simp [hn, show n ≠ 0 → 0 < n by omega]
      obtain ⟨t, run2, frame2, pc2, current2, mem2⟩ :=
        ih u (base + 1) (by omega) entryu lim next
      refine ⟨t, ?_, ?_, pc2, ?_, ?_⟩
      · simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using run1.trans run2
      · exact frame_trans frame1 frame2 (fun _ h => h) (fun _ h => h)
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using current2
      · intro a
        rw [mem2 a]
        have hm : ∀ q, u.getMem q = (s.setByte (BitVec.ofNat 64 base) 0#8).getMem q := by
          simpa only [current] using mem1
        exact putBytes_mem_congr (List.replicate n 0#8) (base + 1) hm a

#print axioms clear_setup
#print axioms clear_step
#print axioms word_ult_nat
#print axioms erase_loop
end YukonR50.BootErase

end R50Bundle_BootErase


section R50Bundle_BootFinal

/-! Exact native guest-register initialization after source erasure. -/
namespace YukonR50.BootFinal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative
set_option maxRecDepth 8000

def finalHeadWords : List (BitVec 32) := [0x00e00437#32]
def finalTailWords : List (BitVec 32) :=
  [0x000014b7#32, 0x00dfe937#32, 0x10090913#32,
   0x00001ab7#32, 0x1fca8a93#32]
shrincs_block finalHeadSym := symRun {} finalHeadWords 0x1180#64 2
shrincs_block finalTailSym := symRun {} finalTailWords 0x1188#64 6

theorem initialize_registers {image : Image}
    (hh : CodeAt image 0x1180#64 finalHeadWords)
    (hw : CodeAt image 0x1184#64 [0x00543823#32])
    (ht : CodeAt image 0x1188#64 finalTailWords)
    (s : MachineState) (pc : s.pc = 0x1180#64) :
    ∃ t, Steps image s 7 7 t ∧ Frame s t [.x8, .x9, .x18, .x21] ∧
      t.pc = 0x119c#64 ∧ t.getReg .x8 = 0xe00000#64 ∧ t.getReg .x9 = 0x1000#64 ∧
      t.getReg .x18 = 0xdfe100#64 ∧ t.getReg .x21 = 0x11fc#64 ∧
      (∀ a, t.getMem a = (s.setMem 0xe00010#64 (s.getReg .x5)).getMem a) := by
  have oh : finalHeadSym.res.obligs s := by simp [Result.obligs, finalHeadSym.res, Oblig.all]
  have run1 := symRun_sound finalHeadSym hh s pc oh
  let h := finalHeadSym.res.toState s
  have hp : h.pc = 0x1184#64 := rfl
  have fetchW : fetch image h = some (.base (.SD .x8 .x5 16#12)) := by
    rw [CodeAt.fetch hw h hp]; rfl
  let w := (h.setMem 0xe00010#64 (h.getReg .x5)).setPC 0x1188#64
  have stepW : ordinaryStep h (.base (.SD .x8 .x5 16#12)) = some w := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend12,
      accessValid, rangeValid, h, w, Result.toState, SymState.toState, finalHeadSym.res,
      RegFile.get, MachineState.getReg, E.eval, BinOp.eval, memEval, MEMORY_BYTES]
  have run2 : Steps image h 1 1 w := Steps.step fetchW stepW (Steps.refl _)
  have wp : w.pc = 0x1188#64 := rfl
  have ot : finalTailSym.res.obligs w := by simp [Result.obligs, finalTailSym.res, Oblig.all]
  have run3 := symRun_sound finalTailSym ht w wp ot
  refine ⟨finalTailSym.res.toState w, ?_, ?_, ?_⟩
  · simpa [finalHeadSym.res, finalTailSym.res] using (run1.trans run2).trans run3
  · intro r hr; cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [w, h, Result.toState, SymState.toState, finalHeadSym.res, finalTailSym.res,
      RegFile.get, MachineState.getReg, MachineState.getMem, MachineState.setMem,
      MachineState.setPC, E.eval, BinOp.eval, memEval]

#print axioms initialize_registers
end YukonR50.BootFinal

end R50Bundle_BootFinal


section R50Bundle_BootMemory

/-! Byte-write facts for the boot output streams and source erasure. -/
namespace YukonR50.BootMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.HuffmanBook YukonR50.HuffmanScopedNative
set_option maxRecDepth 8000

theorem getByte_setByte (s : MachineState) (address query : Word) (value : Byte) :
    (s.setByte address value).getByte query =
      if query = address then value else s.getByte query := by
  by_cases same : query = address
  · subst query
    simpa [MachineState.setByte, MachineState.getByte, MachineState.setMem,
      MachineState.getMem] using
      extractByte_replaceByte_same (s.getMem (alignToDword address))
        ⟨byteOffset address, byteOffset_lt_8⟩ value
  · rw [if_neg same]
    by_cases aligned : alignToDword query = alignToDword address
    · have offsetNe : byteOffset query ≠ byteOffset address := by
        intro offsets
        have q := alignToDword_add_byteOffset query
        rw [aligned, offsets] at q
        exact same (q.symm.trans (alignToDword_add_byteOffset address))
      simpa [MachineState.setByte, MachineState.getByte, MachineState.setMem,
        MachineState.getMem, aligned] using
        extractByte_replaceByte_diff (s.getMem (alignToDword address)) value
          (j := byteOffset query) (k := byteOffset address)
          byteOffset_lt_8 byteOffset_lt_8 offsetNe
    · exact getByte_store_other s address query value aligned

theorem putBytes_getByte_away (bytes : List Byte) (s : MachineState) (dest : Nat)
    (query : Word)
    (away : ∀ i, i < bytes.length → query ≠ BitVec.ofNat 64 (dest + i)) :
    (putBytes s dest bytes).getByte query = s.getByte query := by
  induction bytes generalizing s dest with
  | nil => rfl
  | cons b bs ih =>
      have rest : ∀ i, i < bs.length → query ≠ BitVec.ofNat 64 ((dest + 1) + i) := by
        intro i hi
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using away (i + 1) (by simpa using Nat.succ_lt_succ hi)
      rw [putBytes, ih _ _ rest, getByte_setByte]
      exact if_neg (by simpa using away 0 (by simp))

theorem putBytes_getMem_away (bytes : List Byte) (s : MachineState) (dest : Nat)
    (query : Word)
    (away : ∀ i, i < bytes.length → query ≠ alignToDword (BitVec.ofNat 64 (dest + i))) :
    (putBytes s dest bytes).getMem query = s.getMem query := by
  induction bytes generalizing s dest with
  | nil => rfl
  | cons b bs ih =>
      have rest : ∀ i, i < bs.length → query ≠ alignToDword (BitVec.ofNat 64 ((dest + 1) + i)) := by
        intro i hi
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using away (i + 1) (by simpa using Nat.succ_lt_succ hi)
      rw [putBytes, ih _ _ rest]
      have h : query ≠ alignToDword (BitVec.ofNat 64 dest) := by simpa using away 0 (by simp)
      simp [MachineState.setByte, MachineState.setMem, MachineState.getMem, h]

theorem nat_word_injective {a b : Nat} (ha : a < 2^64) (hb : b < 2^64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have k := congrArg BitVec.toNat h
  change a % 18446744073709551616 = b % 18446744073709551616 at k
  have aSmall : a < 18446744073709551616 := ha
  have bSmall : b < 18446744073709551616 := hb
  simpa only [Nat.mod_eq_of_lt aSmall, Nat.mod_eq_of_lt bSmall] using k

theorem putBytes_getByte (bytes : List Byte) (s : MachineState) (dest i : Nat)
    (bound : dest + bytes.length < 2^64) (hi : i < bytes.length) :
    (putBytes s dest bytes).getByte (BitVec.ofNat 64 (dest + i)) = bytes.getD i 0 := by
  induction bytes generalizing s dest i with
  | nil => simp at hi
  | cons b bs ih =>
      cases i with
      | zero =>
          have rest : ∀ j, j < bs.length →
              BitVec.ofNat 64 dest ≠ BitVec.ofNat 64 ((dest + 1) + j) := by
            intro j hj equal
            have e := nat_word_injective (by simp only [List.length_cons] at bound; omega)
              (by simp only [List.length_cons] at bound; omega) equal
            omega
          simp only [Nat.add_zero, putBytes]
          rw [putBytes_getByte_away bs _ (dest + 1) _ rest, getByte_setByte]
          simp
      | succ i =>
          have ib : (dest + 1) + bs.length < 2^64 := by
            simp only [List.length_cons] at bound; omega
          have ii : i < bs.length := by simpa using hi
          simpa [putBytes, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            ih (s.setByte (BitVec.ofNat 64 dest) b) (dest + 1) i ib ii

def BytesAt (s : MachineState) (dest : Nat) (bytes : List Byte) : Prop :=
  ∀ i, i < bytes.length → s.getByte (BitVec.ofNat 64 (dest + i)) = bytes.getD i 0

theorem putBytes_bytesAt (bytes : List Byte) (s : MachineState) (dest : Nat)
    (bound : dest + bytes.length < 2^64) : BytesAt (putBytes s dest bytes) dest bytes := by
  intro i hi
  exact putBytes_getByte bytes s dest i bound hi

#print axioms getByte_setByte
#print axioms putBytes_getByte_away
#print axioms putBytes_getMem_away
#print axioms nat_word_injective
#print axioms putBytes_getByte
#print axioms putBytes_bytesAt
end YukonR50.BootMemory

end R50Bundle_BootMemory


section R50Bundle_R50VmBlocks

/-!
Exact experimental semantic VM image derived from pending #809 at
54398711633e6cc4ed9c821c6c32f5474100f076. This module proves only the stated
native blocks. It is not a full program/security certificate.
- Short blocks use shrincs_block, whose results are kernel checked.
- No RAM contains instructions executed by instruction fetch.
- Canonical-Huffman payload, decoder, normalizer, dispatch and handlers are all
  included in the exact 3346-byte image below.
The 33-entry dispatch jump table is replaced by boot-written handler offsets;
register/immediate arithmetic share x31 after OR of the unused-zero operand.
-/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000

def vmCode : List (BitVec 32) := [
  0x00010b13#32, 0x00e02bb7#32, 0x000b8f93#32, 0x00300c13#32, 0x000b4c83#32, 0x001b4d03#32, 0x008d1d13#32, 0x01acecb3#32, 0x002b4d03#32, 0x003b4d83#32,
  0x004b0913#32, 0x01a909b3#32, 0x01b98b33#32, 0x00000a93#32, 0x00000293#32, 0x00000313#32, 0x00090393#32, 0x000a9863#32, 0x000b4e03#32, 0x001b0b13#32,
  0x00800a93#32, 0x007e5e93#32, 0x001efe93#32, 0x001e1e13#32, 0xfffa8a93#32, 0x00129293#32, 0x01d2e2b3#32, 0x0003cf03#32, 0x00138393#32, 0x01e2e863#32,
  0x41e282b3#32, 0x01e30333#32, 0xfc5ff06f#32, 0x006282b3#32, 0x013282b3#32, 0x0002c283#32, 0x005b8023#32, 0x001b8b93#32, 0xfffc8c93#32, 0xf80c9ee3#32,
  0x000012b7#32, 0x005f8fb3#32, 0x000f8b93#32, 0xfffc0c13#32, 0xf60c10e3#32, 0x00e022b7#32, 0x00e03337#32, 0x00e043b7#32, 0x00e00437#32, 0x10040413#32,
  0x39200493#32, 0x00800793#32, 0x0002c503#32, 0x00128293#32, 0x00ab05b3#32, 0x0215c503#32, 0x00a40023#32, 0x0005c583#32, 0x00140613#32, 0x00100693#32,
  0x00d5f733#32, 0x00070863#32, 0x00034703#32, 0x00130313#32, 0x00e60023#32, 0x00160613#32, 0x00169693#32, 0xfef6e2e3#32, 0x0085f713#32, 0x04070463#32,
  0x00000693#32, 0x00000713#32, 0x0003c803#32, 0x00138393#32, 0x07f87893#32, 0x00e898b3#32, 0x0116e6b3#32, 0x00770713#32, 0x08087813#32, 0xfe0812e3#32,
  0x0016f713#32, 0x40e00733#32, 0x0016d693#32, 0x00e6c6b3#32, 0x0045d593#32, 0x00b696b3#32, 0x00d42223#32, 0x00840413#32, 0xfff48493#32, 0xf60496e3#32,
  0x010002b7#32, 0xf3028293#32, 0x00010313#32, 0x00030023#32, 0x00130313#32, 0xfe536ce3#32, 0x00e00437#32, 0x00543823#32, 0x000014b7#32, 0x00dfe937#32,
  0x10090913#32, 0x00001ab7#32, 0x1fca8a93#32, 0x00149293#32, 0x012282b3#32, 0x0002cf03#32, 0x0012c303#32, 0x00331313#32, 0x00830333#32, 0x0022c383#32,
  0x00339393#32, 0x008383b3#32, 0x0003b383#32, 0x0032ce03#32, 0x003e1e13#32, 0x008e0e33#32, 0x000e3e03#32, 0x0042ae83#32, 0x01de6fb3#32, 0x00448993#32,
  0x002f1f13#32, 0x015f0f33#32, 0x000f0067#32, 0x00a33023#32, 0x00043023#32, 0x00098493#32, 0xfa5ff06f#32, 0x01d38fb3#32, 0x000f8503#32, 0xfe9ff06f#32,
  0x01d38fb3#32, 0x01cf8023#32, 0xfe5ff06f#32, 0x01f38533#32, 0xfd5ff06f#32, 0x000e8513#32, 0xfcdff06f#32, 0x0fc38863#32, 0xfcdff06f#32, 0x00098513#32,
  0x01d389b3#32, 0xffe9f993#32, 0xfb5ff06f#32, 0x00098513#32, 0x01d489b3#32, 0xfa9ff06f#32, 0x02843283#32, 0x05043503#32, 0x05843583#32, 0x06043603#32,
  0x00000073#32, 0xf99ff06f#32, 0x01f39533#32, 0xf89ff06f#32, 0x0bc39663#32, 0xf89ff06f#32, 0x01d38fb3#32, 0x01cfa023#32, 0xf7dff06f#32, 0x01d38fb3#32,
  0x000fb503#32, 0xf69ff06f#32, 0x01d38fb3#32, 0x01cfb023#32, 0xf65ff06f#32, 0x01f3b533#32, 0xf55ff06f#32, 0x01f3c533#32, 0xf4dff06f#32, 0x01d38fb3#32,
  0x000fd503#32, 0xf41ff06f#32, 0x01f3d533#32, 0xf39ff06f#32, 0x05c3de63#32, 0xf39ff06f#32, 0x01d38fb3#32, 0x000fe503#32, 0xf25ff06f#32, 0x01f3e533#32,
  0xf1dff06f#32, 0x05c3e063#32, 0xf1dff06f#32, 0x01f3f533#32, 0xf0dff06f#32, 0x03c3f863#32, 0xf0dff06f#32, 0x03f38533#32, 0xefdff06f#32, 0x03f3b533#32,
  0xef5ff06f#32, 0x03f3d533#32, 0xeedff06f#32, 0x03f3f533#32, 0xee5ff06f#32, 0x41f38533#32, 0xeddff06f#32, 0x01d489b3#32, 0xeddff06f#32
]

def vmData : List Byte := [
  0x92#8, 0x03#8, 0x0a#8, 0x21#8, 0x00#8, 0x01#8, 0x03#8, 0x02#8, 0x02#8, 0x08#8,
  0x04#8, 0x05#8, 0x04#8, 0x04#8, 0x01#8, 0x07#8, 0x0d#8, 0x0e#8, 0x03#8, 0x09#8,
  0x04#8, 0x0b#8, 0x05#8, 0x06#8, 0x12#8, 0x17#8, 0x18#8, 0x19#8, 0x1b#8, 0x1c#8,
  0x0a#8, 0x0f#8, 0x11#8, 0x20#8, 0x08#8, 0x15#8, 0x16#8, 0x1a#8, 0x1f#8, 0x02#8,
  0x0c#8, 0x1d#8, 0x1e#8, 0x00#8, 0x10#8, 0x13#8, 0x14#8, 0x48#8, 0x00#8, 0x34#8,
  0xc3#8, 0x6d#8, 0xe0#8, 0xb1#8, 0x38#8, 0xe0#8, 0x7c#8, 0x3c#8, 0xc4#8, 0xde#8,
  0x53#8, 0x79#8, 0x4f#8, 0x2d#8, 0x11#8, 0x80#8, 0x0d#8, 0xb4#8, 0x74#8, 0xcd#8,
  0x6e#8, 0x8f#8, 0xf8#8, 0xd4#8, 0x24#8, 0x01#8, 0xb7#8, 0x80#8, 0x57#8, 0x4f#8,
  0xa7#8, 0xd3#8, 0xcb#8, 0xe6#8, 0xe8#8, 0x48#8, 0xd1#8, 0x2e#8, 0x92#8, 0x12#8,
  0x50#8, 0x33#8, 0x65#8, 0xd3#8, 0x59#8, 0x2f#8, 0x84#8, 0x19#8, 0xb1#8, 0x5d#8,
  0x33#8, 0xba#8, 0x6e#8, 0x49#8, 0xd5#8, 0xd7#8, 0xa9#8, 0xea#8, 0x17#8, 0xc0#8,
  0x91#8, 0xd5#8, 0x8a#8, 0xe9#8, 0xf4#8, 0x92#8, 0x98#8, 0x20#8, 0x70#8, 0xae#8,
  0x9b#8, 0xe9#8, 0xe5#8, 0xdd#8, 0x37#8, 0x5d#8, 0x6d#8, 0xce#8, 0x87#8, 0x04#8,
  0x57#8, 0x42#8, 0x49#8, 0x25#8, 0x2e#8, 0x9e#8, 0x2e#8, 0xa1#8, 0xc2#8, 0x0e#8,
  0xeb#8, 0x18#8, 0xba#8, 0xd0#8, 0x3d#8, 0x5d#8, 0x39#8, 0x04#8, 0x3b#8, 0xf0#8,
  0xeb#8, 0xe7#8, 0x41#8, 0x02#8, 0x2f#8, 0xa7#8, 0xf4#8, 0xa3#8, 0xd1#8, 0xe8#8,
  0x17#8, 0xbc#8, 0xbc#8, 0x53#8, 0x5e#8, 0xa1#8, 0x94#8, 0xd1#8, 0x8b#8, 0xa8#8,
  0x21#8, 0x3d#8, 0x01#8, 0x7a#8, 0x49#8, 0x1d#8, 0x3e#8, 0x7b#8, 0x7e#8, 0x1d#8,
  0x5d#8, 0x43#8, 0xa1#8, 0xe2#8, 0xeb#8, 0xa6#8, 0x1d#8, 0xd7#8, 0xac#8, 0xa5#8,
  0xc9#8, 0xa1#8, 0xb0#8, 0x65#8, 0x5f#8, 0x87#8, 0x5f#8, 0x26#8, 0x80#8, 0x98#8,
  0x88#8, 0x4f#8, 0x5a#8, 0x27#8, 0xf7#8, 0x6f#8, 0xc3#8, 0xaa#8, 0xf9#8, 0xd5#8,
  0x9a#8, 0x87#8, 0xf8#8, 0x5d#8, 0x7f#8, 0xe7#8, 0x39#8, 0xda#8, 0xe1#8, 0xc1#8,
  0x84#8, 0xfb#8, 0x75#8, 0xab#8, 0xbe#8, 0xdd#8, 0x1d#8, 0xd7#8, 0x75#8, 0x5a#8,
  0xc6#8, 0xc6#8, 0xcb#8, 0x74#8, 0x24#8, 0xf5#8, 0x97#8, 0x4d#8, 0xb6#8, 0xdd#8,
  0xba#8, 0x33#8, 0x74#8, 0xbd#8, 0xde#8, 0xe9#8, 0xf6#8, 0xe8#8, 0xee#8, 0xa4#8,
  0x84#8, 0xd4#8, 0xee#8, 0x9f#8, 0xdd#8, 0xbf#8, 0x15#8, 0x43#8, 0xfd#8, 0xe7#8,
  0xf7#8, 0xae#8, 0xc7#8, 0x75#8, 0xe1#8, 0xef#8, 0x35#8, 0x89#8, 0xe2#8, 0xe9#8,
  0xe3#8, 0xd9#8, 0xa1#8, 0xdd#8, 0x7a#8, 0xba#8, 0xfb#8, 0x98#8, 0xba#8, 0x6b#8,
  0x58#8, 0x99#8, 0x8c#8, 0x5e#8, 0x85#8, 0x40#8, 0xe0#8, 0xe8#8, 0xae#8, 0x0a#8,
  0xe0#8, 0xaa#8, 0x2a#8, 0x8a#8, 0x6f#8, 0xae#8, 0x9b#8, 0xe3#8, 0x2d#8, 0xf1#8,
  0x05#8, 0x03#8, 0x8e#8, 0x00#8, 0xb4#8, 0x51#8, 0xd3#8, 0x63#8, 0x79#8, 0x6f#8,
  0x27#8, 0xeb#8, 0xf4#8, 0xb5#8, 0x6c#8, 0x7c#8, 0xe4#8, 0x0d#8, 0x65#8, 0xef#8,
  0x13#8, 0xe4#8, 0xc9#8, 0xea#8, 0x26#8, 0xf5#8, 0x91#8, 0x1d#8, 0x31#8, 0xaf#8,
  0xf5#8, 0xf8#8, 0xaa#8, 0xf9#8, 0x7b#8, 0x17#8, 0x4c#8, 0x92#8, 0x37#8, 0xad#8,
  0xef#8, 0x7b#8, 0xc9#8, 0x24#8, 0x92#8, 0x00#8, 0x7c#8, 0x6a#8, 0x36#8, 0xff#8,
  0x2f#8, 0x6b#8, 0xdc#8, 0xd7#8, 0xbf#8, 0xe7#8, 0x7f#8, 0xce#8, 0xeb#8, 0xcd#8,
  0x57#8, 0x9a#8, 0xf3#8, 0x55#8, 0x55#8, 0x7b#8, 0x6e#8, 0x7f#8, 0x7f#8, 0x03#8,
  0xba#8, 0xf3#8, 0x7b#8, 0x56#8, 0xd5#8, 0x7b#8, 0x79#8, 0xf6#8, 0x7d#8, 0xfb#8,
  0xf7#8, 0xcd#8, 0xef#8, 0xb7#8, 0x9f#8, 0x7e#8, 0x7d#8, 0xfb#8, 0xd4#8, 0x81#8,
  0x0c#8, 0x5e#8, 0xff#8, 0x51#8, 0xc7#8, 0x24#8, 0x93#8, 0x00#8, 0x18#8, 0x27#8,
  0xc5#8, 0x1c#8, 0x00#8, 0x58#8, 0x1f#8, 0x2b#8, 0xf6#8, 0x75#8, 0x24#8, 0x38#8,
  0x44#8, 0xc1#8, 0x83#8, 0x9c#8, 0xec#8, 0x20#8, 0x90#8, 0xc5#8, 0xee#8, 0x02#8,
  0xbd#8, 0xc0#8, 0x15#8, 0xd4#8, 0x9e#8, 0x37#8, 0x0e#8, 0x05#8, 0xf5#8, 0x7b#8,
  0xc8#8, 0x07#8, 0xc2#8, 0x0e#8, 0x0b#8, 0xa9#8, 0x03#8, 0x86#8, 0x2d#8, 0xb6#8,
  0xe4#8, 0xe3#8, 0x38#8, 0xc0#8, 0x1c#8, 0xdc#8, 0x8e#8, 0x38#8, 0xe3#8, 0x9b#8,
  0x01#8, 0x9d#8, 0x2e#8, 0x8f#8, 0x68#8, 0xfc#8, 0x3b#8, 0xef#8, 0x05#8, 0x3b#8,
  0xdf#8, 0x75#8, 0x9a#8, 0x32#8, 0xb4#8, 0x92#8, 0x48#8, 0x8c#8, 0xe8#8, 0x5e#8,
  0xeb#8, 0x20#8, 0x6a#8, 0x05#8, 0xee#8, 0x01#8, 0x7a#8, 0xc9#8, 0x3e#8, 0x1b#8,
  0x7f#8, 0x85#8, 0xed#8, 0x7b#8, 0xed#8, 0x46#8, 0xa0#8, 0x45#8, 0x07#8, 0x08#8,
  0x1f#8, 0x00#8, 0x00#8, 0x03#8, 0x02#8, 0x0a#8, 0x09#8, 0x05#8, 0x02#8, 0x00#8,
  0x05#8, 0x06#8, 0x0a#8, 0x1c#8, 0x01#8, 0x02#8, 0x07#8, 0x08#8, 0x09#8, 0x0b#8,
  0x0c#8, 0x1d#8, 0x1e#8, 0x1f#8, 0x03#8, 0x0d#8, 0x0e#8, 0x0f#8, 0x10#8, 0x11#8,
  0x18#8, 0x19#8, 0x1b#8, 0x13#8, 0x15#8, 0x16#8, 0x17#8, 0x1a#8, 0x12#8, 0x14#8,
  0x10#8, 0xb0#8, 0xd4#8, 0x6c#8, 0x37#8, 0x1c#8, 0x0e#8, 0x43#8, 0x03#8, 0x63#8,
  0xa9#8, 0xdc#8, 0xf0#8, 0x59#8, 0x99#8, 0x9a#8, 0xa2#8, 0x07#8, 0x40#8, 0x4e#8,
  0x80#8, 0x90#8, 0xc0#8, 0xd0#8, 0x8f#8, 0x4c#8, 0x29#8, 0x13#8, 0x42#8, 0x05#8,
  0x22#8, 0x68#8, 0x40#8, 0x34#8, 0x21#8, 0x50#8, 0x46#8, 0x31#8, 0x84#8, 0xeb#8,
  0x4a#8, 0xea#8, 0xcc#8, 0x2a#8, 0x2c#8, 0x36#8, 0x9e#8, 0xf3#8, 0xe2#8, 0x70#8,
  0x9c#8, 0xe7#8, 0x48#8, 0x46#8, 0x31#8, 0x10#8, 0x2c#8, 0x4e#8, 0x89#8, 0xba#8,
  0xe9#8, 0x31#8, 0x10#8, 0x68#8, 0xc6#8, 0x31#8, 0x84#8, 0x5a#8, 0x8d#8, 0xeb#8,
  0xe7#8, 0xf0#8, 0xff#8, 0x6f#8, 0x6d#8, 0xf5#8, 0xbe#8, 0x4c#8, 0x75#8, 0xf0#8,
  0x19#8, 0xf5#8, 0xf0#8, 0xf7#8, 0xd4#8, 0xff#8, 0xd5#8, 0x3b#8, 0x52#8, 0xea#8,
  0x40#8, 0xf4#8, 0x4c#8, 0xe7#8, 0x39#8, 0x9a#8, 0x50#8, 0x41#8, 0x09#8, 0xa8#8,
  0x0e#8, 0xfd#8, 0xc2#8, 0x0d#8, 0xdc#8, 0x00#8, 0xf5#8, 0x59#8, 0x8f#8, 0x04#8,
  0xfc#8, 0xf3#8, 0xca#8, 0x50#8, 0xcc#8, 0xfc#8, 0x3d#8, 0x98#8, 0x72#8, 0x27#8,
  0x33#8, 0xff#8, 0x32#8, 0x26#8, 0x3c#8, 0x13#8, 0xf3#8, 0xcf#8, 0x29#8, 0x48#8,
  0x19#8, 0xe7#8, 0xd1#8, 0x96#8, 0x5c#8, 0x3c#8, 0x9d#8, 0xf5#8, 0x7d#8, 0x9f#8,
  0x77#8, 0xce#8, 0xd9#8, 0xdf#8, 0x22#8, 0x7f#8, 0xe6#8, 0x67#8, 0xd1#8, 0x4e#8,
  0x52#8, 0x72#8, 0xa7#8, 0x33#8, 0xff#8, 0x32#8, 0xc0#8, 0x09#8, 0x89#8, 0xff#8,
  0xce#8, 0x74#8, 0xa0#8, 0x33#8, 0xeb#8, 0xe1#8, 0xef#8, 0xae#8, 0xfd#8, 0xc2#8,
  0x03#8, 0xae#8, 0xcf#8, 0xe0#8, 0x7f#8, 0x13#8, 0xfb#8, 0xf7#8, 0xee#8, 0xc1#8,
  0x9f#8, 0x5f#8, 0x0f#8, 0x7d#8, 0x1a#8, 0x76#8, 0x65#8, 0xd4#8, 0x81#8, 0xe9#8,
  0x4d#8, 0x7c#8, 0x52#8, 0x4e#8, 0xaf#8, 0x27#8, 0x37#8, 0x62#8, 0x8a#8, 0x12#8,
  0x76#8, 0x91#8, 0x3d#8, 0x11#8, 0x39#8, 0xce#8, 0x6a#8, 0x94#8, 0x80#8, 0x84#8,
  0x20#8, 0x3a#8, 0xec#8, 0xcc#8, 0xfc#8, 0x24#8, 0xa2#8, 0x4a#8, 0x28#8, 0x24#8,
  0x8c#8, 0x0f#8, 0x68#8, 0x2e#8, 0xd2#8, 0xd5#8, 0x67#8, 0x12#8, 0xef#8, 0x18#8,
  0x91#8, 0x09#8, 0x63#8, 0x0e#8, 0x9d#8, 0xdf#8, 0x2f#8, 0x77#8, 0xc5#8, 0xdc#8,
  0x92#8, 0x3f#8, 0x05#8, 0x43#8, 0x32#8, 0x52#8, 0xa1#8, 0x2b#8, 0xc3#8, 0xe0#8,
  0xd8#8, 0x41#8, 0xbc#8, 0xa8#8, 0x86#8, 0x7e#8, 0x99#8, 0x9f#8, 0xfc#8, 0xd0#8,
  0x9b#8, 0xc4#8, 0xca#8, 0x32#8, 0x06#8, 0x9f#8, 0x8b#8, 0x79#8, 0x59#8, 0x2a#8,
  0xa6#8, 0x51#8, 0x46#8, 0xa8#8, 0xa2#8, 0x4c#8, 0x15#8, 0x62#8, 0x91#8, 0x22#8,
  0x16#8, 0x8c#8, 0x17#8, 0x66#8, 0x5f#8, 0x89#8, 0x91#8, 0x5f#8, 0xbf#8, 0x0d#8,
  0x84#8, 0x0d#8, 0x3f#8, 0x16#8, 0xf2#8, 0xa2#8, 0x1e#8, 0x30#8, 0x84#8, 0x33#8,
  0xf6#8, 0x7f#8, 0xf9#8, 0xa1#8, 0x9e#8, 0x72#8, 0x55#8, 0x0c#8, 0xd2#8, 0xa1#8,
  0x29#8, 0x65#8, 0x14#8, 0x41#8, 0x28#8, 0xec#8, 0x37#8, 0xa5#8, 0x6d#8, 0xfa#8,
  0xd5#8, 0xb5#8, 0x6c#8, 0xd5#8, 0xad#8, 0x48#8, 0x2c#8, 0x4e#8, 0xa4#8, 0x92#8,
  0x20#8, 0x0c#8, 0xe7#8, 0x32#8, 0x27#8, 0x39#8, 0xce#8, 0x94#8, 0x22#8, 0x64#8,
  0x19#8, 0x92#8, 0x95#8, 0x09#8, 0x5e#8, 0x16#8, 0x1e#8, 0x06#8, 0xf2#8, 0xa2#8,
  0x19#8, 0xa1#8, 0x17#8, 0xa9#8, 0xf5#8, 0x55#8, 0xe7#8, 0xa5#8, 0xe3#8, 0x10#8,
  0x30#8, 0xd8#8, 0xc6#8, 0x71#8, 0x85#8, 0x42#8, 0x52#8, 0xa1#8, 0x28#8, 0x9c#8,
  0x12#8, 0x2f#8, 0x08#8, 0xc6#8, 0x22#8, 0x06#8, 0x28#8, 0x4a#8, 0x31#8, 0x8a#8,
  0x49#8, 0x4a#8, 0x41#8, 0xd4#8, 0xa5#8, 0x20#8, 0xee#8, 0xee#8, 0x5c#8, 0x93#8,
  0x18#8, 0x9d#8, 0x01#8, 0xa1#8, 0x33#8, 0x54#8, 0xd4#8, 0xa1#8, 0x07#8, 0xa5#8,
  0xe7#8, 0x7b#8, 0xba#8, 0xa5#8, 0xee#8, 0x90#8, 0x66#8, 0x4d#8, 0x76#8, 0xad#8,
  0x55#8, 0x6f#8, 0x5a#8, 0xd5#8, 0xc4#8, 0x23#8, 0x0b#8, 0x36#8, 0xad#8, 0xb0#8,
  0xde#8, 0xbc#8, 0x57#8, 0x90#8, 0xd3#8, 0x34#8, 0x66#8, 0x35#8, 0xfe#8, 0x84#8,
  0x21#8, 0x11#8, 0x08#8, 0xc1#8, 0x4d#8, 0x7a#8, 0x56#8, 0x5a#8, 0xad#8, 0x96#8,
  0xeb#8, 0x85#8, 0xca#8, 0x97#8, 0x6d#8, 0x46#8, 0x69#8, 0x57#8, 0xfb#8, 0xe8#8,
  0x53#8, 0x66#8, 0x41#8, 0x4f#8, 0xfd#8, 0x2a#8, 0xd5#8, 0x03#8, 0x42#8, 0x66#8,
  0xa9#8, 0xa9#8, 0x44#8, 0x1e#8, 0xc9#8, 0xd4#8, 0x96#8, 0x35#8, 0x36#8, 0xef#8,
  0xbe#8, 0xbb#8, 0x10#8, 0xb8#8, 0x2d#8, 0x73#8, 0xa9#8, 0xc1#8, 0xc6#8, 0x33#8,
  0x8c#8, 0x2a#8, 0x29#8, 0xa4#8, 0xb7#8, 0x4b#8, 0x0c#8, 0xd2#8, 0x49#8, 0xa4#8,
  0x13#8, 0x08#8, 0x3c#8, 0x9d#8, 0xcb#8, 0xdc#8, 0xea#8, 0x59#8, 0xb6#8, 0x72#8,
  0xee#8, 0xc5#8, 0xc4#8, 0x23#8, 0x08#8, 0x42#8, 0x25#8, 0x78#8, 0x4a#8, 0x27#8,
  0x3b#8, 0x0d#8, 0xb0#8, 0x08#8, 0x46#8, 0x4b#8, 0x12#8, 0xd6#8, 0x4f#8, 0x27#8,
  0x77#8, 0xcb#8, 0xdc#8, 0xec#8, 0xf7#8, 0x29#8, 0x12#8, 0x89#8, 0x02#8, 0x11#8,
  0x84#8, 0x21#8, 0x1e#8, 0x43#8, 0x56#8, 0xdd#8, 0xd8#8, 0x16#8, 0x4d#8, 0x63#8,
  0xae#8, 0xba#8, 0x92#8, 0x56#8, 0xc3#8, 0x6b#8, 0x11#8, 0xb9#8, 0xdb#8, 0x7b#8,
  0x6f#8, 0x6e#8, 0x37#8, 0xdb#8, 0x8b#8, 0x71#8, 0x64#8, 0xc5#8, 0xea#8, 0x4f#8,
  0x1a#8, 0xd7#8, 0x89#8, 0x36#8, 0xfb#8, 0xcb#8, 0x86#8, 0xe2#8, 0xeb#8, 0x12#8,
  0x5b#8, 0xcb#8, 0x8e#8, 0x6f#8, 0x9c#8, 0x73#8, 0x9e#8, 0x73#8, 0xcd#8, 0xf3#8,
  0x8c#8, 0xf2#8, 0xf7#8, 0x48#8, 0x3e#8, 0x25#8, 0x27#8, 0x77#8, 0xd4#8, 0xd8#8,
  0xb3#8, 0x56#8, 0xa7#8, 0x6d#8, 0x87#8, 0x22#8, 0xcd#8, 0x6b#8, 0x59#8, 0xad#8,
  0x76#8, 0xc3#8, 0x33#8, 0x1b#8, 0xac#8, 0x14#8, 0x6e#8, 0xb0#8, 0x57#8, 0x22#8,
  0xfc#8, 0xe3#8, 0x90#8, 0x20#8, 0xdd#8, 0x57#8, 0xaa#8, 0xd4#8, 0xf4#8, 0x49#8,
  0x09#8, 0x9a#8, 0xb5#8, 0x42#8, 0x11#8, 0x82#8, 0xaa#8, 0x65#8, 0x15#8, 0x03#8,
  0xd1#8, 0x2a#8, 0xa4#8, 0x26#8, 0x4b#8, 0xa5#8, 0x0b#8, 0x46#8, 0x11#8, 0x10#8,
  0x8c#8, 0x22#8, 0xd0#8, 0xcf#8, 0xd9#8, 0xff#8, 0xe6#8, 0x9b#8, 0x0d#8, 0xe9#8,
  0x03#8, 0x35#8, 0x42#8, 0x51#8, 0x3b#8, 0x93#8, 0x82#8, 0x65#8, 0x19#8, 0xce#8,
  0x94#8, 0x53#8, 0xeb#8, 0xe2#8, 0x5d#8, 0x25#8, 0xd2#8, 0xea#8, 0x5d#8, 0x1e#8,
  0xfa#8, 0x84#8, 0x44#8, 0x25#8, 0xcc#8, 0xa5#8, 0xb4#8, 0xa5#8, 0x26#8, 0x96#8,
  0x92#8, 0xd2#8, 0xba#8, 0x5b#8, 0x4d#8, 0x74#8, 0xdf#8, 0x4e#8, 0x34#8, 0x1a#8,
  0x02#8, 0x1b#8, 0x4a#8, 0x8b#8, 0x68#8, 0x21#8, 0x20#8, 0xda#8, 0x57#8, 0x45#8,
  0xa2#8, 0x52#8, 0xad#8, 0x6b#8, 0x54#8, 0xab#8, 0x55#8, 0x60#8, 0x20#8, 0x5b#8,
  0x54#8, 0xda#8, 0xca#8, 0xba#8, 0xbd#8, 0x75#8, 0xbd#8, 0xb5#8, 0x27#8, 0x6c#8,
  0x1d#8, 0x92#8, 0xc2#8, 0x52#8, 0xc2#8, 0x92#8, 0x5b#8, 0xe5#8, 0x6e#8, 0xef#8,
  0x77#8, 0x7c#8, 0x3b#8, 0xe5#8, 0xdf#8, 0x87#8, 0x7b#8, 0xa7#8, 0x7b#8, 0xe0#8,
  0x72#8, 0xf8#8, 0x77#8, 0xc7#8, 0x3c#8, 0xe4#8, 0x67#8, 0x9c#8, 0x93#8, 0x9c#8,
  0x9c#8, 0xa4#8, 0x92#8, 0x59#8, 0xca#8, 0x77#8, 0xca#8, 0x49#8, 0x65#8, 0xf1#8,
  0xcf#8, 0x39#8, 0xbe#8, 0x6f#8, 0x7c#8, 0x3b#8, 0xdf#8, 0x23#8, 0x39#8, 0xce#8,
  0x1d#8, 0x2c#8, 0x59#8, 0xf0#8, 0x72#8, 0xc7#8, 0x39#8, 0x58#8, 0xaa#8, 0xc5#8,
  0xad#8, 0x91#8, 0x08#8, 0xc6#8, 0x30#8, 0xf5#8, 0xb1#8, 0xdb#8, 0x63#8, 0xfe#8,
  0x54#8, 0xac#8, 0x94#8, 0x92#8, 0xd0#8, 0x48#8, 0x69#8, 0x29#8, 0x0d#8, 0x25#8,
  0xa0#8, 0xd0#8, 0x68#8, 0x34#8, 0x1f#8, 0xd6#8, 0xfe#8, 0x6d#8, 0x2a#8, 0x08#8,
  0x95#8, 0x3f#8, 0xb4#8, 0x49#8, 0x4a#8, 0xd6#8, 0xb5#8, 0x18#8, 0x54#8, 0x58#8,
  0x6a#8, 0x35#8, 0xd7#8, 0x71#8, 0xc0#8, 0xf7#8, 0x4d#8, 0xbd#8, 0xc3#8, 0xdf#8,
  0x3e#8, 0xfd#8, 0xfb#8, 0xfe#8, 0xf4#8, 0xde#8, 0xab#8, 0xea#8, 0xde#8, 0xbd#8,
  0x7a#8, 0xff#8, 0x11#8, 0x8c#8, 0x61#8, 0xf3#8, 0xe8#8, 0xef#8, 0xbe#8, 0xcf#8,
  0xd2#8, 0x2d#8, 0xf7#8, 0x6e#8, 0xe1#8, 0xf8#8, 0x74#8, 0x34#8, 0x1a#8, 0x0f#8,
  0x07#8, 0xb3#8, 0xf7#8, 0xdf#8, 0xb2#8, 0xdf#8, 0xbf#8, 0x7e#8, 0xaf#8, 0x70#8,
  0xd7#8, 0xcd#8, 0x75#8, 0xf7#8, 0xb0#8, 0xdc#8, 0x70#8, 0x39#8, 0x10#8, 0x3e#8,
  0x2d#8, 0x0a#8, 0x65#8, 0x53#8, 0x6f#8, 0x3a#8, 0xe8#8, 0xf9#8, 0xe1#8, 0x1e#8,
  0x16#8, 0x10#8, 0x5e#8, 0xe5#8, 0xd2#8, 0x52#8, 0x64#8, 0xc0#8, 0x8a#8, 0x8b#8,
  0x69#8, 0x03#8, 0xf5#8, 0x0f#8, 0xa8#8, 0xfd#8, 0x24#8, 0xfc#8, 0x25#8, 0x8d#8,
  0x7e#8, 0xfd#8, 0x23#8, 0xe9#8, 0x84#8, 0x63#8, 0x10#8, 0x75#8, 0x5a#8, 0xa5#8,
  0x24#8, 0x64#8, 0x64#8, 0xf2#8, 0x94#8, 0xb1#8, 0xd5#8, 0xd6#8, 0x71#8, 0x9c#8,
  0xcb#8, 0x32#8, 0xdb#8, 0x2f#8, 0x2c#8, 0xe5#8, 0xe5#8, 0x9c#8, 0xbc#8, 0xb3#8,
  0x97#8, 0x96#8, 0x71#8, 0x87#8, 0x79#8, 0x4a#8, 0xf7#8, 0xb8#8, 0xe0#8, 0x72#8,
  0x79#8, 0xe4#8, 0xf3#8, 0xcf#8, 0x3c#8, 0xef#8, 0x9c#8, 0xa6#8, 0xe7#8, 0x3b#8,
  0x86#8, 0x6d#8, 0xf7#8, 0xce#8, 0xfc#8, 0xf3#8, 0xcb#8, 0x37#8, 0x29#8, 0xb3#8,
  0x8c#8, 0xac#8, 0xe7#8, 0x3a#8, 0xa6#8, 0xe5#8, 0x9b#8, 0x76#8, 0x6e#8, 0x00#8,
  0xe0#8, 0x69#8, 0xb6#8, 0x83#8, 0x41#8, 0xa0#8, 0xd0#8, 0x65#8, 0xb4#8, 0xdc#8,
  0x72#8, 0x36#8, 0x19#8, 0xc6#8, 0x73#8, 0xaa#8, 0xe0#8, 0x33#8, 0xd6#8, 0xf6#8,
  0xc0#8, 0x83#8, 0xb5#8, 0xeb#8, 0x8b#8, 0x4b#8, 0x7d#8, 0x75#8, 0x91#8, 0x15#8,
  0x16#8, 0xd3#8, 0x61#8, 0x2a#8, 0x8c#8, 0xb6#8, 0x59#8, 0xda#8, 0xef#8, 0x6b#8,
  0xdb#8, 0x36#8, 0xce#8, 0x76#8, 0xd8#8, 0x5e#8, 0xf7#8, 0xbe#8, 0x33#8, 0x7b#8,
  0xe3#8, 0x19#8, 0xd7#8, 0x59#8, 0x71#8, 0xc0#8, 0x40#8, 0x71#8, 0x03#8, 0x0a#8,
  0x82#8, 0x00#8, 0x01#8, 0x01#8, 0x03#8, 0x01#8, 0x09#8, 0x08#8, 0x1a#8, 0x17#8,
  0x3a#8, 0x00#8, 0x02#8, 0x01#8, 0x04#8, 0x06#8, 0x0e#8, 0x03#8, 0x05#8, 0x08#8,
  0x0a#8, 0x0c#8, 0x10#8, 0x1e#8, 0x20#8, 0x80#8, 0x07#8, 0x12#8, 0x16#8, 0x1a#8,
  0x1c#8, 0x30#8, 0x40#8, 0xa0#8, 0x09#8, 0x0b#8, 0x11#8, 0x14#8, 0x18#8, 0x19#8,
  0x1f#8, 0x22#8, 0x24#8, 0x2c#8, 0x2f#8, 0x36#8, 0x48#8, 0x50#8, 0x60#8, 0x72#8,
  0x84#8, 0x8e#8, 0x90#8, 0xb0#8, 0xb7#8, 0xc0#8, 0xd0#8, 0xd2#8, 0xf0#8, 0xfc#8,
  0x0f#8, 0x13#8, 0x17#8, 0x1b#8, 0x21#8, 0x23#8, 0x35#8, 0x38#8, 0x42#8, 0x44#8,
  0x54#8, 0x7f#8, 0x82#8, 0x86#8, 0x98#8, 0x9e#8, 0xb3#8, 0xb4#8, 0xb8#8, 0xc1#8,
  0xc2#8, 0xc6#8, 0xe9#8, 0x0d#8, 0x25#8, 0x2a#8, 0x2d#8, 0x2e#8, 0x32#8, 0x3d#8,
  0x3f#8, 0x4b#8, 0x4c#8, 0x4e#8, 0x52#8, 0x5e#8, 0x61#8, 0x64#8, 0x66#8, 0x6d#8,
  0x70#8, 0x77#8, 0x81#8, 0x88#8, 0x89#8, 0x8a#8, 0x8f#8, 0x9a#8, 0x9b#8, 0x9c#8,
  0x9f#8, 0xa4#8, 0xa6#8, 0xa9#8, 0xaa#8, 0xac#8, 0xaf#8, 0xb5#8, 0xb6#8, 0xbe#8,
  0xc7#8, 0xc8#8, 0xcc#8, 0xce#8, 0xd3#8, 0xd6#8, 0xd9#8, 0xda#8, 0xdf#8, 0xe4#8,
  0xea#8, 0xed#8, 0xee#8, 0xef#8, 0xf1#8, 0xf4#8, 0xf6#8, 0xf8#8, 0xfa#8, 0xfe#8,
  0xff#8, 0xe3#8, 0x9f#8, 0xf2#8, 0xcd#8, 0x00#8, 0x0a#8, 0xb2#8, 0xb5#8, 0x77#8,
  0xf4#8, 0x30#8, 0xee#8, 0x5d#8, 0x6f#8, 0xff#8, 0xcf#8, 0x47#8, 0xd3#8, 0x99#8,
  0x5d#8, 0x17#8, 0xe9#8, 0x44#8, 0x66#8, 0x60#8, 0xed#8, 0x36#8, 0x18#8, 0xce#8,
  0xfd#8, 0x5b#8, 0x0c#8, 0x73#8, 0xbe#8, 0x36#8, 0x8e#8, 0x7e#8, 0x1f#8, 0xa9#8,
  0xf4#8, 0x8d#8, 0x80#8, 0x00#8, 0x4f#8, 0xf2#8, 0xe6#8, 0x79#8, 0xb9#8, 0x85#8,
  0xa5#8, 0x13#8, 0xe5#8, 0xe7#8, 0x07#8, 0xc2#8, 0x8c#8, 0x20#8, 0x09#8, 0xf2#8,
  0xba#8, 0xc9#8, 0x2a#8, 0x4b#8, 0x5f#8, 0xb0#8, 0xd1#8, 0x24#8, 0x95#8, 0xcd#8,
  0xa3#8, 0xdd#8, 0xbc#8, 0xaf#8, 0xf8#8, 0x2f#8, 0x47#8, 0xab#8, 0xc8#8, 0xfd#8,
  0xa9#8, 0xdb#8, 0xf0#8, 0xbd#8, 0xd1#8, 0xf7#8, 0xda#8, 0xc7#8, 0x78#8, 0x57#8,
  0x35#8, 0x27#8, 0xfb#8, 0x3f#8, 0x55#8, 0x2e#8, 0x6f#8, 0xc8#8, 0xce#8, 0xf0#8,
  0xae#8, 0x6e#8, 0x59#8, 0xa9#8, 0x8c#8, 0x62#8, 0x13#8, 0xca#8, 0xaa#8, 0xe2#8,
  0xfc#8, 0x92#8, 0xd6#8, 0x5f#8, 0x14#8, 0xdf#8, 0xb3#8, 0x2a#8, 0x15#8, 0xcd#8,
  0x3d#8, 0x25#8, 0x1f#8, 0xe4#8, 0xd9#8, 0x5e#8, 0x75#8, 0xc4#8, 0xe1#8, 0x5a#8,
  0x9f#8, 0xf7#8, 0x6a#8, 0x47#8, 0xd7#8, 0x8f#8, 0x21#8, 0x54#8, 0xa9#8, 0xd4#8,
  0x49#8, 0xca#8, 0x12#8, 0xe8#8, 0xab#8, 0x9b#8, 0xe0#8, 0x8f#8, 0x27#8, 0xf4#8,
  0x9f#8, 0xfb#8, 0x9f#8, 0x8e#8, 0x6e#8, 0x92#8, 0xa8#8, 0xdf#8, 0x78#8, 0x2b#8,
  0x9b#8, 0x89#8, 0x18#8, 0xf7#8, 0xdf#8, 0x96#8, 0x78#8, 0xc1#8, 0xad#8, 0xcc#8,
  0xae#8, 0x00#8, 0x6e#8, 0x69#8, 0x85#8, 0x58#8, 0x7a#8, 0x8b#8, 0xed#8, 0x99#8,
  0x8f#8, 0x79#8, 0x09#8, 0xf0#8, 0x2f#8, 0x0b#8, 0x62#8, 0xc5#8, 0xae#8, 0xfe#8,
  0x5b#8, 0x35#8, 0xb6#8, 0xc7#8, 0x0b#8, 0x9c#8, 0x8d#8, 0x83#8, 0x13#8, 0x53#8,
  0xff#8, 0x35#8, 0xbe#8, 0x04#8, 0xdc#8, 0x4f#8, 0x02#8, 0xe9#8, 0x1c#8, 0xa9#8,
  0xea#8, 0x63#8, 0xc2#8, 0xd8#8, 0x3d#8, 0x3e#8, 0xdc#8, 0xdd#8, 0xd6#8, 0x1e#8,
  0x15#8, 0x32#8, 0x82#8, 0xb9#8, 0xb6#8, 0xa5#8, 0xc4#8, 0xf1#8, 0x9e#8, 0x57#8,
  0x8f#8, 0x07#8, 0x8d#8, 0x72#8, 0xce#8, 0x4b#8, 0xef#8, 0x4c#8, 0xba#8, 0xeb#8,
  0x81#8, 0x77#8, 0xdd#8, 0x58#8, 0x18#8, 0xd8#8, 0xf4#8, 0xb0#8, 0x45#8, 0x6d#8,
  0x63#8, 0x60#8, 0xc1#8, 0xa3#8, 0xf5#8, 0xcc#8, 0x46#8, 0x1b#8, 0x00#8, 0xca#8,
  0x8f#8, 0xce#8, 0x01#8, 0x4a#8, 0xf7#8, 0x61#8, 0x59#8, 0x14#8, 0x48#8, 0xaf#8,
  0x47#8, 0xf8#8, 0xcc#8, 0x5f#8, 0xcc#8, 0xe8#8, 0x2f#8, 0xaa#8, 0xf1#8, 0x96#8,
  0x08#8, 0x11#8, 0x6d#8, 0x47#8, 0xcd#8, 0x37#8, 0xdd#8, 0x35#8, 0x85#8, 0x95#8,
  0x09#8, 0xe8#8, 0xa6#8, 0xae#8, 0xa5#8, 0x45#8, 0x16#8, 0xd1#8, 0xb5#8, 0xac#8,
  0x8c#8, 0x62#8, 0x74#8, 0x18#8, 0xc8#8, 0xa5#8, 0x0a#8, 0x03#8, 0x23#8, 0x3b#8,
  0x96#8, 0x70#8, 0x35#8, 0x9b#8, 0xef#8, 0x0d#8, 0xc2#8, 0xf8#8, 0xf1#8, 0x35#8,
  0xf8#8, 0x39#8, 0x67#8, 0x83#8, 0x44#8, 0xb3#8, 0xc4#8, 0xd6#8, 0x1f#8, 0xd3#8,
  0xf7#8, 0xa7#8, 0x8b#8, 0x98#8, 0x31#8, 0xd7#8, 0x3d#8, 0x7e#8, 0x80#8, 0xe3#8,
  0x80#8, 0x1a#8, 0x15#8, 0x85#8, 0x32#8, 0x4a#8, 0x82#8, 0xb8#8, 0x2b#8, 0xaf#8,
  0xa1#8, 0xe6#8, 0x00#8, 0xbc#8, 0xe3#8, 0x99#8, 0x88#8, 0x55#8, 0x86#8, 0x6a#8,
  0x59#8, 0xcb#8, 0x57#8, 0x57#8, 0x44#8, 0x78#8, 0x64#8, 0xa8#8, 0x00#8, 0xd3#8,
  0xb6#8, 0xdf#8, 0x6e#8, 0x64#8, 0x87#8, 0x33#8, 0xe3#8, 0xd9#8, 0x9a#8, 0xdd#8,
  0x33#8, 0x4f#8, 0x17#8, 0xcf#8, 0x30#8, 0xf1#8, 0x92#8, 0x8e#8, 0x04#8, 0xa9#8,
  0x31#8, 0x2e#8, 0xbd#8, 0x29#8, 0x27#8, 0x83#8, 0x4c#8, 0x5b#8, 0x22#8, 0x78#8,
  0xa2#8, 0x9a#8, 0xa4#8, 0x17#8, 0x35#8, 0xcc#8, 0x6e#8, 0xaa#8, 0xef#8, 0xe7#8,
  0xd7#8, 0x5f#8, 0xae#8, 0x12#8, 0xdb#8, 0xdd#8, 0x4a#8, 0x52#8, 0x96#8, 0xdc#8,
  0xa4#8, 0xd2#8, 0xdb#8, 0x91#8, 0xa4#8, 0x17#8, 0x3e#8, 0xc6#8, 0x48#8, 0xb5#8,
  0x27#8, 0x78#8, 0x8a#8, 0x29#8, 0xaa#8, 0x54#8, 0x05#8, 0xcc#8, 0x5d#8, 0x75#8,
  0x1c#8, 0x28#8, 0xc9#8, 0x78#8, 0x05#8, 0x90#8, 0x2f#8, 0x1d#8, 0xc6#8, 0x2f#8,
  0x5e#8, 0x13#8, 0xe4#8, 0xe8#8, 0x78#8, 0xa9#8, 0xd2#8, 0x32#8, 0xb1#8, 0x45#8,
  0xcf#8, 0x14#8, 0xb9#8, 0xec#8, 0x23#8, 0x8a#8, 0x6e#8, 0x39#8, 0x88#8, 0xb4#8,
  0x47#8, 0x73#8, 0x37#8, 0xa6#8, 0x1d#8, 0x63#8, 0x62#8, 0x8d#8, 0xc9#8, 0xbb#8,
  0x33#8, 0x2d#8, 0x5f#8, 0x1f#8, 0x57#8, 0xe8#8, 0xcd#8, 0xb9#8, 0xf6#8, 0x44#8,
  0x5c#8, 0xd7#8, 0x37#8, 0x7d#8, 0x5d#8, 0x47#8, 0x23#8, 0xbf#8, 0xd8#8, 0xd4#8,
  0x89#8, 0x77#8, 0xa3#8, 0xd6#8, 0x2d#8, 0xfc#8, 0x73#8, 0x7a#8, 0x7a#8, 0x0b#8,
  0x53#8, 0x6b#8, 0xca#8, 0x51#8, 0x76#8, 0x81#8, 0x7e#8, 0x3d#8, 0x11#8, 0xf7#8,
  0x26#8, 0xa7#8, 0xb3#8, 0x35#8, 0x5e#8, 0xd4#8, 0xd2#8, 0xf7#8, 0x26#8, 0xad#8,
  0xf2#8, 0x6f#8, 0x33#8, 0x69#8, 0x75#8, 0x97#8, 0x57#8, 0xcf#8, 0xbf#8, 0xbc#8,
  0xd1#8, 0xbd#8, 0xa0#8, 0xdb#8, 0x3b#8, 0x0f#8, 0xee#8, 0xb7#8, 0x32#8, 0xdd#8,
  0x45#8, 0x45#8, 0x35#8, 0x4b#8, 0x09#8, 0x0f#8, 0xdb#8, 0x5b#8, 0x3a#8, 0x73#8,
  0x80#8, 0x01#8, 0xd4#8, 0x2e#8, 0x6b#8, 0x9b#8, 0x75#8, 0x6b#8, 0x83#8, 0xc0#8,
  0x9f#8, 0x75#8, 0x4a#8, 0x5b#8, 0x72#8, 0x60#8, 0x0b#8, 0x0b#8, 0x0e#8, 0x07#8,
  0xc9#8, 0x2e#8, 0x0b#8, 0x29#8, 0x00#8, 0x0b#8, 0x07#8, 0x2e#8, 0x2e#8, 0x3b#8,
  0x3e#8, 0x07#8, 0x0b#8, 0x1b#8, 0x0b#8, 0x07#8, 0x2e#8, 0x2b#8, 0x0b#8, 0x07#8,
  0x2e#8, 0x0b#8, 0x07#8, 0x2e#8, 0x07#8, 0x07#8, 0x07#8, 0x07#8, 0x07#8, 0x00#8,
  0x06#8, 0x03#8, 0x06#8, 0x08#8, 0x0a#8, 0x0c#8, 0x10#8, 0x13#8, 0x19#8, 0x19#8,
  0x1b#8, 0x1d#8, 0x20#8, 0x23#8, 0x26#8, 0x28#8, 0x2a#8, 0x2d#8, 0x2d#8, 0x2f#8,
  0x31#8, 0x34#8, 0x34#8, 0x36#8, 0x38#8, 0x38#8, 0x3a#8, 0x3c#8, 0x3e#8, 0x40#8,
  0x42#8, 0x44#8, 0x01#8, 0xcd#8, 0x8b#8, 0x80#8, 0x80#8, 0x80#8, 0x80#8, 0x80#8,
  0x80#8, 0x39#8, 0x74#8, 0xdf#8, 0x15#8, 0x05#8, 0xcf#8, 0x38#8, 0x8e#8, 0x1f#8,
  0x7f#8, 0xfe#8, 0x01#8, 0x7f#8, 0x7f#8, 0x7f#8, 0x7f#8, 0x7f#8, 0x7e#8, 0x6d#8,
  0x7f#8, 0xff#8, 0x95#8, 0x6f#8, 0x7f#8, 0x0c#8, 0xc0#8, 0x01#8, 0x7f#8, 0x7f#8,
  0x7f#8, 0x7f#8, 0x7f#8, 0x7e#8, 0x6d#8, 0x7f#8, 0xff#8, 0x7c#8, 0x4d#8, 0x9f#8,
  0x04#8, 0x2f#8, 0xbf#8, 0x0b#8, 0xd3#8, 0x01#8, 0xfe#8, 0x6d#8, 0x58#8, 0x80#8,
  0x8a#8, 0x5f#8, 0x7e#8, 0x0c#8, 0xc0#8, 0x6d#8, 0x60#8, 0x80#8, 0x01#8, 0x12#8,
  0x6c#8, 0x9f#8, 0x01#8, 0x4b#8, 0xcf#8, 0x04#8, 0x9e#8, 0xfe#8, 0x6d#8, 0x68#8,
  0x80#8, 0x89#8, 0x4f#8, 0x7c#8, 0x0c#8, 0xc0#8, 0x6d#8, 0x70#8, 0x80#8, 0x01#8,
  0x1f#8, 0x3a#8, 0x9f#8, 0x66#8, 0xdf#8, 0x02#8, 0x91#8, 0xbe#8, 0x6d#8, 0x78#8,
  0x80#8, 0x88#8, 0x3f#8, 0x78#8, 0x0c#8, 0xc0#8, 0x6e#8, 0x00#8, 0x80#8, 0x01#8,
  0x2c#8, 0x4a#8, 0x9f#8, 0x32#8, 0x9f#8, 0x01#8, 0x85#8, 0x8e#8, 0x6e#8, 0x0c#8,
  0x80#8, 0x86#8, 0x2f#8, 0x70#8, 0x0c#8, 0xc0#8, 0x6e#8, 0x10#8, 0x80#8, 0x01#8,
  0x30#8, 0x12#8, 0x9f#8, 0x2b#8, 0x8f#8, 0xf2#8, 0x8e#8, 0x6e#8, 0x10#8, 0x80#8,
  0x86#8, 0x1f#8, 0x60#8, 0x0c#8, 0xc0#8, 0x6e#8, 0x18#8, 0x80#8, 0x01#8, 0x31#8,
  0x22#8, 0x9f#8, 0x29#8, 0xff#8, 0xef#8, 0x8e#8, 0x6e#8, 0x18#8, 0x80#8, 0x86#8,
  0x7c#8, 0x00#8, 0x63#8, 0xff#8, 0x6e#8, 0x28#8, 0x80#8, 0x02#8, 0x00#8, 0x62#8,
  0x9f#8, 0x02#8, 0x9f#8, 0x8b#8, 0x80#8, 0x6e#8, 0x46#8, 0x80#8, 0x82#8, 0x01#8,
  0x7f#8, 0x7f#8, 0x7f#8, 0x7f#8, 0x7f#8, 0x78#8, 0x00#8, 0x63#8, 0xff#8, 0x06#8,
  0x74#8, 0x39#8, 0xdf#8, 0x80#8, 0x80#8, 0x80#8, 0x80#8, 0x80#8, 0x80#8, 0x80#8
]

def vmImage : Image := ⟨vmCode, vmData⟩
theorem image_bytes : vmImage.byteSize = 3346 := by decide +kernel
theorem image_data_base : dataBase vmImage = 0xfff600 := by decide +kernel

def registerBase : Word := 0xe00000#64

def writeWords : List (BitVec 32) := [
  0xa33023#32, 0x43023#32, 0x98493#32, 0xfa5ff06f#32
]
def addWords : List (BitVec 32) := [
  0x1f38533#32, 0xfd5ff06f#32
]
def addiWords : List (BitVec 32) := [
  0x1f38533#32, 0xfd5ff06f#32
]

shrincs_block writeSym := symRun {} writeWords 0x11ec#64 5
shrincs_block addSym := symRun {} addWords 0x1214#64 3
shrincs_block addiSym := symRun {} addiWords 0x1214#64 3

theorem write_at : CodeAt vmImage 0x11ec#64 writeWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change writeWords <+: vmCode.drop 123
  decide +kernel

theorem add_at : CodeAt vmImage 0x1214#64 addWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change addWords <+: vmCode.drop 133
  decide +kernel

theorem addi_at : CodeAt vmImage 0x1214#64 addiWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change addiWords <+: vmCode.drop 133
  decide +kernel

/-- Native writeback stores the result, then restores guest x0, before advancing
its virtual PC. Address validity is an explicit premise; image safety is not
inferred from the existence of this local block proof. -/
theorem writeback_spec {image : Image} (hc : CodeAt image 0x11ec#64 writeWords)
    (s : MachineState) (hpc : s.pc = 0x11ec#64)
    (h8 : s.getReg .x8 = registerBase) (hd : accessValid (s.getReg .x6) 8 = true) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x119c#64 ∧
      t.getReg .x9 = s.getReg .x19 ∧
      (∀ a, t.getMem a = if a = registerBase then 0#64 else
        if a = s.getReg .x6 then s.getReg .x10 else s.getMem a) := by
  have hv : accessValid registerBase 8 = true := by decide
  have ho : writeSym.res.obligs s := by
    simp [Result.obligs, writeSym.res, Oblig.all, Oblig.holds, Addr.eval,
      E.eval, BinOp.eval, h8, hd, hv]
  refine ⟨writeSym.res.toState s, symRun_sound writeSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, writeSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a
    simp [Result.toState, SymState.toState, writeSym.res, memEval, Addr.eval,
      E.eval, BinOp.eval, h8, MachineState.getMem]

/-- The arithmetic ADD handler computes the guest arithmetic value and reaches
writeback, preserving memory. Operand fetch and register-file correspondence
are separate obligations. -/
theorem add_spec {image : Image} (hc : CodeAt image 0x1214#64 addWords)
    (s : MachineState) (hpc : s.pc = 0x1214#64) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = 0x11ec#64 ∧
      t.getReg .x10 = s.getReg .x7 + s.getReg .x31 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : addSym.res.obligs s := by simp [Result.obligs, addSym.res, Oblig.all]
  refine ⟨addSym.res.toState s, symRun_sound addSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, addSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval]
  · intro a; rfl

/-- ADDI and ADD share the same native addition using combined operand x31. -/
theorem addi_spec {image : Image} (hc : CodeAt image 0x1214#64 addiWords)
    (s : MachineState) (hpc : s.pc = 0x1214#64) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = 0x11ec#64 ∧
      t.getReg .x10 = s.getReg .x7 + s.getReg .x31 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : addiSym.res.obligs s := by simp [Result.obligs, addiSym.res, Oblig.all]
  refine ⟨addiSym.res.toState s, symRun_sound addiSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, addiSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval]
  · intro a; rfl

/-! All arithmetic handlers. Each two-instruction native block has its own
opaque kernel witness; no full-image execution trace is materialized. -/
def ArithmeticBlock (image : Image) (pc : Word) (cycles : Nat)
    (op : BinOp) (rhs : Reg) : Prop :=
  ∀ s : MachineState, s.pc = pc →
    ∃ t, Steps image s 2 cycles t ∧ t.pc = 0x11ec#64 ∧
      t.getReg .x10 = op.eval (s.getReg .x7) (s.getReg rhs) ∧
      (∀ r, r ≠ .x10 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a)

def aluAddWords : List (BitVec 32) := [ 0x1f38533#32, 0xfd5ff06f#32 ]
shrincs_block aluAddSym := symRun {} aluAddWords 0x1214#64 3
theorem aluadd_at : CodeAt vmImage 0x1214#64 aluAddWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluAddWords <+: vmCode.drop 133
  decide +kernel
theorem aluadd_spec {image : Image} (hc : CodeAt image 0x1214#64 aluAddWords) :
    ArithmeticBlock image 0x1214#64 2 .add .x31 := by
  intro s hpc
  have ho : aluAddSym.res.obligs s := by simp [Result.obligs, aluAddSym.res, Oblig.all]
  refine ⟨aluAddSym.res.toState s, symRun_sound aluAddSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluAddSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluAddSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluAddiWords : List (BitVec 32) := [ 0x1f38533#32, 0xfd5ff06f#32 ]
shrincs_block aluAddiSym := symRun {} aluAddiWords 0x1214#64 3
theorem aluaddi_at : CodeAt vmImage 0x1214#64 aluAddiWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluAddiWords <+: vmCode.drop 133
  decide +kernel
theorem aluaddi_spec {image : Image} (hc : CodeAt image 0x1214#64 aluAddiWords) :
    ArithmeticBlock image 0x1214#64 2 .add .x31 := by
  intro s hpc
  have ho : aluAddiSym.res.obligs s := by simp [Result.obligs, aluAddiSym.res, Oblig.all]
  refine ⟨aluAddiSym.res.toState s, symRun_sound aluAddiSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluAddiSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluAddiSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluSubWords : List (BitVec 32) := [ 0x41f38533#32, 0xeddff06f#32 ]
shrincs_block aluSubSym := symRun {} aluSubWords 0x130c#64 3
theorem alusub_at : CodeAt vmImage 0x130c#64 aluSubWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluSubWords <+: vmCode.drop 195
  decide +kernel
theorem alusub_spec {image : Image} (hc : CodeAt image 0x130c#64 aluSubWords) :
    ArithmeticBlock image 0x130c#64 2 .sub .x31 := by
  intro s hpc
  have ho : aluSubSym.res.obligs s := by simp [Result.obligs, aluSubSym.res, Oblig.all]
  refine ⟨aluSubSym.res.toState s, symRun_sound aluSubSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluSubSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluSubSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluAndWords : List (BitVec 32) := [ 0x1f3f533#32, 0xf0dff06f#32 ]
shrincs_block aluAndSym := symRun {} aluAndWords 0x12dc#64 3
theorem aluand_at : CodeAt vmImage 0x12dc#64 aluAndWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluAndWords <+: vmCode.drop 183
  decide +kernel
theorem aluand_spec {image : Image} (hc : CodeAt image 0x12dc#64 aluAndWords) :
    ArithmeticBlock image 0x12dc#64 2 .and .x31 := by
  intro s hpc
  have ho : aluAndSym.res.obligs s := by simp [Result.obligs, aluAndSym.res, Oblig.all]
  refine ⟨aluAndSym.res.toState s, symRun_sound aluAndSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluAndSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluAndSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluAndiWords : List (BitVec 32) := [ 0x1f3f533#32, 0xf0dff06f#32 ]
shrincs_block aluAndiSym := symRun {} aluAndiWords 0x12dc#64 3
theorem aluandi_at : CodeAt vmImage 0x12dc#64 aluAndiWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluAndiWords <+: vmCode.drop 183
  decide +kernel
theorem aluandi_spec {image : Image} (hc : CodeAt image 0x12dc#64 aluAndiWords) :
    ArithmeticBlock image 0x12dc#64 2 .and .x31 := by
  intro s hpc
  have ho : aluAndiSym.res.obligs s := by simp [Result.obligs, aluAndiSym.res, Oblig.all]
  refine ⟨aluAndiSym.res.toState s, symRun_sound aluAndiSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluAndiSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluAndiSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluOrWords : List (BitVec 32) := [ 0x1f3e533#32, 0xf1dff06f#32 ]
shrincs_block aluOrSym := symRun {} aluOrWords 0x12cc#64 3
theorem aluor_at : CodeAt vmImage 0x12cc#64 aluOrWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluOrWords <+: vmCode.drop 179
  decide +kernel
theorem aluor_spec {image : Image} (hc : CodeAt image 0x12cc#64 aluOrWords) :
    ArithmeticBlock image 0x12cc#64 2 .or .x31 := by
  intro s hpc
  have ho : aluOrSym.res.obligs s := by simp [Result.obligs, aluOrSym.res, Oblig.all]
  refine ⟨aluOrSym.res.toState s, symRun_sound aluOrSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluOrSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluOrSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluOriWords : List (BitVec 32) := [ 0x1f3e533#32, 0xf1dff06f#32 ]
shrincs_block aluOriSym := symRun {} aluOriWords 0x12cc#64 3
theorem aluori_at : CodeAt vmImage 0x12cc#64 aluOriWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluOriWords <+: vmCode.drop 179
  decide +kernel
theorem aluori_spec {image : Image} (hc : CodeAt image 0x12cc#64 aluOriWords) :
    ArithmeticBlock image 0x12cc#64 2 .or .x31 := by
  intro s hpc
  have ho : aluOriSym.res.obligs s := by simp [Result.obligs, aluOriSym.res, Oblig.all]
  refine ⟨aluOriSym.res.toState s, symRun_sound aluOriSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluOriSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluOriSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluXoriWords : List (BitVec 32) := [ 0x1f3c533#32, 0xf4dff06f#32 ]
shrincs_block aluXoriSym := symRun {} aluXoriWords 0x129c#64 3
theorem aluxori_at : CodeAt vmImage 0x129c#64 aluXoriWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluXoriWords <+: vmCode.drop 167
  decide +kernel
theorem aluxori_spec {image : Image} (hc : CodeAt image 0x129c#64 aluXoriWords) :
    ArithmeticBlock image 0x129c#64 2 .xor .x31 := by
  intro s hpc
  have ho : aluXoriSym.res.obligs s := by simp [Result.obligs, aluXoriSym.res, Oblig.all]
  refine ⟨aluXoriSym.res.toState s, symRun_sound aluXoriSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluXoriSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluXoriSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluSllWords : List (BitVec 32) := [ 0x1f39533#32, 0xf89ff06f#32 ]
shrincs_block aluSllSym := symRun {} aluSllWords 0x1260#64 3
theorem alusll_at : CodeAt vmImage 0x1260#64 aluSllWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluSllWords <+: vmCode.drop 152
  decide +kernel
theorem alusll_spec {image : Image} (hc : CodeAt image 0x1260#64 aluSllWords) :
    ArithmeticBlock image 0x1260#64 2 .sll .x31 := by
  intro s hpc
  have ho : aluSllSym.res.obligs s := by simp [Result.obligs, aluSllSym.res, Oblig.all]
  refine ⟨aluSllSym.res.toState s, symRun_sound aluSllSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluSllSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluSllSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluSlliWords : List (BitVec 32) := [ 0x1f39533#32, 0xf89ff06f#32 ]
shrincs_block aluSlliSym := symRun {} aluSlliWords 0x1260#64 3
theorem aluslli_at : CodeAt vmImage 0x1260#64 aluSlliWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluSlliWords <+: vmCode.drop 152
  decide +kernel
theorem aluslli_spec {image : Image} (hc : CodeAt image 0x1260#64 aluSlliWords) :
    ArithmeticBlock image 0x1260#64 2 .sll .x31 := by
  intro s hpc
  have ho : aluSlliSym.res.obligs s := by simp [Result.obligs, aluSlliSym.res, Oblig.all]
  refine ⟨aluSlliSym.res.toState s, symRun_sound aluSlliSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluSlliSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluSlliSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluSrlWords : List (BitVec 32) := [ 0x1f3d533#32, 0xf39ff06f#32 ]
shrincs_block aluSrlSym := symRun {} aluSrlWords 0x12b0#64 3
theorem alusrl_at : CodeAt vmImage 0x12b0#64 aluSrlWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluSrlWords <+: vmCode.drop 172
  decide +kernel
theorem alusrl_spec {image : Image} (hc : CodeAt image 0x12b0#64 aluSrlWords) :
    ArithmeticBlock image 0x12b0#64 2 .srl .x31 := by
  intro s hpc
  have ho : aluSrlSym.res.obligs s := by simp [Result.obligs, aluSrlSym.res, Oblig.all]
  refine ⟨aluSrlSym.res.toState s, symRun_sound aluSrlSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluSrlSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluSrlSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluSrliWords : List (BitVec 32) := [ 0x1f3d533#32, 0xf39ff06f#32 ]
shrincs_block aluSrliSym := symRun {} aluSrliWords 0x12b0#64 3
theorem alusrli_at : CodeAt vmImage 0x12b0#64 aluSrliWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluSrliWords <+: vmCode.drop 172
  decide +kernel
theorem alusrli_spec {image : Image} (hc : CodeAt image 0x12b0#64 aluSrliWords) :
    ArithmeticBlock image 0x12b0#64 2 .srl .x31 := by
  intro s hpc
  have ho : aluSrliSym.res.obligs s := by simp [Result.obligs, aluSrliSym.res, Oblig.all]
  refine ⟨aluSrliSym.res.toState s, symRun_sound aluSrliSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluSrliSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluSrliSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluSltuWords : List (BitVec 32) := [ 0x1f3b533#32, 0xf55ff06f#32 ]
shrincs_block aluSltuSym := symRun {} aluSltuWords 0x1294#64 3
theorem alusltu_at : CodeAt vmImage 0x1294#64 aluSltuWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluSltuWords <+: vmCode.drop 165
  decide +kernel
theorem alusltu_spec {image : Image} (hc : CodeAt image 0x1294#64 aluSltuWords) :
    ArithmeticBlock image 0x1294#64 2 .sltu .x31 := by
  intro s hpc
  have ho : aluSltuSym.res.obligs s := by simp [Result.obligs, aluSltuSym.res, Oblig.all]
  refine ⟨aluSltuSym.res.toState s, symRun_sound aluSltuSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluSltuSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluSltuSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluMulWords : List (BitVec 32) := [ 0x3f38533#32, 0xefdff06f#32 ]
shrincs_block aluMulSym := symRun {} aluMulWords 0x12ec#64 3
theorem alumul_at : CodeAt vmImage 0x12ec#64 aluMulWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluMulWords <+: vmCode.drop 187
  decide +kernel
theorem alumul_spec {image : Image} (hc : CodeAt image 0x12ec#64 aluMulWords) :
    ArithmeticBlock image 0x12ec#64 5 .mul .x31 := by
  intro s hpc
  have ho : aluMulSym.res.obligs s := by simp [Result.obligs, aluMulSym.res, Oblig.all]
  refine ⟨aluMulSym.res.toState s, symRun_sound aluMulSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluMulSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluMulSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluMulhuWords : List (BitVec 32) := [ 0x3f3b533#32, 0xef5ff06f#32 ]
shrincs_block aluMulhuSym := symRun {} aluMulhuWords 0x12f4#64 3
theorem alumulhu_at : CodeAt vmImage 0x12f4#64 aluMulhuWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluMulhuWords <+: vmCode.drop 189
  decide +kernel
theorem alumulhu_spec {image : Image} (hc : CodeAt image 0x12f4#64 aluMulhuWords) :
    ArithmeticBlock image 0x12f4#64 5 .mulhu .x31 := by
  intro s hpc
  have ho : aluMulhuSym.res.obligs s := by simp [Result.obligs, aluMulhuSym.res, Oblig.all]
  refine ⟨aluMulhuSym.res.toState s, symRun_sound aluMulhuSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluMulhuSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluMulhuSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluDivuWords : List (BitVec 32) := [ 0x3f3d533#32, 0xeedff06f#32 ]
shrincs_block aluDivuSym := symRun {} aluDivuWords 0x12fc#64 3
theorem aludivu_at : CodeAt vmImage 0x12fc#64 aluDivuWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluDivuWords <+: vmCode.drop 191
  decide +kernel
theorem aludivu_spec {image : Image} (hc : CodeAt image 0x12fc#64 aluDivuWords) :
    ArithmeticBlock image 0x12fc#64 5 .divu .x31 := by
  intro s hpc
  have ho : aluDivuSym.res.obligs s := by simp [Result.obligs, aluDivuSym.res, Oblig.all]
  refine ⟨aluDivuSym.res.toState s, symRun_sound aluDivuSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluDivuSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluDivuSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def aluRemuWords : List (BitVec 32) := [ 0x3f3f533#32, 0xee5ff06f#32 ]
shrincs_block aluRemuSym := symRun {} aluRemuWords 0x1304#64 3
theorem aluremu_at : CodeAt vmImage 0x1304#64 aluRemuWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change aluRemuWords <+: vmCode.drop 193
  decide +kernel
theorem aluremu_spec {image : Image} (hc : CodeAt image 0x1304#64 aluRemuWords) :
    ArithmeticBlock image 0x1304#64 5 .remu .x31 := by
  intro s hpc
  have ho : aluRemuSym.res.obligs s := by simp [Result.obligs, aluRemuSym.res, Oblig.all]
  refine ⟨aluRemuSym.res.toState s, symRun_sound aluRemuSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, aluRemuSym.res, RegFile.get, MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, aluRemuSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

/-! Dynamic operand fetch. The symbolic trace is exact. Its explicit
`fetchSym.res.obligs` premise contains bounded/aligned record and register-slot
reads; discharging that premise from the simulation invariant is a separate
lemma, rather than an assumed universal footprint result. -/
def fetchWords : List (BitVec 32) := [
  0x00149293#32, 0x012282b3#32, 0x0002cf03#32, 0x0012c303#32, 0x00331313#32, 0x00830333#32, 0x0022c383#32, 0x00339393#32, 0x008383b3#32, 0x0003b383#32,
  0x0032ce03#32, 0x003e1e13#32, 0x008e0e33#32, 0x000e3e03#32, 0x0042ae83#32, 0x01de6fb3#32, 0x00448993#32, 0x002f1f13#32, 0x015f0f33#32, 0x000f0067#32
]
shrincs_block fetchSym := symRun {} fetchWords 0x119c#64 21

theorem fetch_at : CodeAt vmImage 0x119c#64 fetchWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fetchWords <+: vmCode.drop 103
  decide +kernel

def recAddress (s : MachineState) : Word := (s.getReg .x9 <<< 1) + s.getReg .x18
def recByte (s : MachineState) (k : Nat) : Word :=
  (extractByte (s.getMem (recAddress s)) k).zeroExtend 64
def slotAddress (s : MachineState) (field : Nat) : Word :=
  (recByte s field <<< 3) + s.getReg .x8

theorem fetch_spec {image : Image} (hc : CodeAt image 0x119c#64 fetchWords)
    (s : MachineState) (hpc : s.pc = 0x119c#64)
    (ho : fetchSym.res.obligs s) :
    ∃ t, Steps image s 20 20 t ∧
      t.pc = ((recByte s 0 <<< 2) + s.getReg .x21) &&& ~~~1#64 ∧
      t.getReg .x6 = slotAddress s 1 ∧
      t.getReg .x7 = s.getMem (slotAddress s 2) ∧
      t.getReg .x28 = s.getMem (slotAddress s 3) ∧
      t.getReg .x29 = (extractWord32 (s.getMem (recAddress s)) 1).signExtend 64 ∧
      t.getReg .x31 = s.getMem (slotAddress s 3) ||| (extractWord32 (s.getMem (recAddress s)) 1).signExtend 64 ∧
      t.getReg .x19 = s.getReg .x9 + 4#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x21 = s.getReg .x21 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  refine ⟨fetchSym.res.toState s, symRun_sound fetchSym hc s hpc ho, ?_⟩
  simp [Result.toState, SymState.toState, fetchSym.res, RegFile.get, MachineState.getReg,
    E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, recByte, recAddress, slotAddress]
  intro a
  rfl


end ShrincsGolfCandidate.R50.SemanticVm


#print axioms ShrincsGolfCandidate.R50.SemanticVm.image_bytes
#print axioms ShrincsGolfCandidate.R50.SemanticVm.image_data_base
#print axioms ShrincsGolfCandidate.R50.SemanticVm.write_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.add_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.addi_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.writeback_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.add_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.addi_spec

#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluadd_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluadd_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluaddi_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluaddi_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alusub_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alusub_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluand_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluand_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluandi_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluandi_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluor_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluor_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluori_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluori_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluxori_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluxori_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alusll_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alusll_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluslli_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluslli_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alusrl_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alusrl_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alusrli_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alusrli_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alusltu_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alusltu_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alumul_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alumul_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alumulhu_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.alumulhu_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aludivu_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aludivu_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluremu_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.aluremu_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fetch_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fetch_spec

end R50Bundle_R50VmBlocks


section R50Bundle_BootLoaded

/-! Exact initial memory for the R50 image.
The word-loader splitting/preservation proofs below are adapted from @abhay,
shrincs.golf PR811 VmBoot.lean, commit8cfcc364f88f48cf296e447fc328f3b68f4e3e50
(Git blob f2f4fc6ad85c2aa46403d292d79af95966600c17), Apache-2.0.
Adaptation changes the actual data prefix2240→2352 bytes, image data and private
window. These are new exact-source obligations, not inherited check receipts.
The originalMemoryImage below describes only initial memory; it is not an
executable replacement for the original guest image.
-/
namespace YukonR50.BootLoaded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.R50.SemanticVm
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev VM_SOURCE_BASE : Nat := 0xfff600
abbrev VM_LO : Nat := 0xe00000
abbrev VM_HI : Nat := 0xe05000

def guestData : List Byte := [
  1#8, 205#8, 139#8, 128#8, 128#8, 128#8, 128#8, 128#8, 128#8, 57#8, 116#8, 223#8, 21#8, 5#8, 207#8, 56#8, 142#8, 31#8, 127#8, 254#8,
  1#8, 127#8, 127#8, 127#8, 127#8, 127#8, 126#8, 109#8, 127#8, 255#8, 149#8, 111#8, 127#8, 12#8, 192#8, 1#8, 127#8, 127#8, 127#8, 127#8,
  127#8, 126#8, 109#8, 127#8, 255#8, 124#8, 77#8, 159#8, 4#8, 47#8, 191#8, 11#8, 211#8, 1#8, 254#8, 109#8, 88#8, 128#8, 138#8, 95#8,
  126#8, 12#8, 192#8, 109#8, 96#8, 128#8, 1#8, 18#8, 108#8, 159#8, 1#8, 75#8, 207#8, 4#8, 158#8, 254#8, 109#8, 104#8, 128#8, 137#8,
  79#8, 124#8, 12#8, 192#8, 109#8, 112#8, 128#8, 1#8, 31#8, 58#8, 159#8, 102#8, 223#8, 2#8, 145#8, 190#8, 109#8, 120#8, 128#8, 136#8,
  63#8, 120#8, 12#8, 192#8, 110#8, 0#8, 128#8, 1#8, 44#8, 74#8, 159#8, 50#8, 159#8, 1#8, 133#8, 142#8, 110#8, 12#8, 128#8, 134#8,
  47#8, 112#8, 12#8, 192#8, 110#8, 16#8, 128#8, 1#8, 48#8, 18#8, 159#8, 43#8, 143#8, 242#8, 142#8, 110#8, 16#8, 128#8, 134#8, 31#8,
  96#8, 12#8, 192#8, 110#8, 24#8, 128#8, 1#8, 49#8, 34#8, 159#8, 41#8, 255#8, 239#8, 142#8, 110#8, 24#8, 128#8, 134#8, 124#8, 0#8,
  99#8, 255#8, 110#8, 40#8, 128#8, 2#8, 0#8, 98#8, 159#8, 2#8, 159#8, 139#8, 128#8, 110#8, 70#8, 128#8, 130#8, 1#8, 127#8, 127#8,
  127#8, 127#8, 127#8, 120#8, 0#8, 99#8, 255#8, 6#8, 116#8, 57#8, 223#8, 128#8, 128#8, 128#8, 128#8, 128#8, 128#8, 128#8
]
def originalMemoryImage : Image := ⟨[], guestData⟩
theorem vmData_len : vmData.length = 2550 := by decide +kernel
theorem vmData_tail : vmData.drop 2352 = guestData := by decide +kernel
theorem vm_source_base : dataBase vmImage = VM_SOURCE_BASE := by decide +kernel
theorem original_dataBase : dataBase originalMemoryImage = 0xffff30 := by decide +kernel

def vmStart (sk : SecretKey) : MachineState :=
  ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase vmImage)) vmImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase vmImage))

def originalInit (sk : SecretKey) : MachineState :=
  ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase originalMemoryImage)) originalMemoryImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase originalMemoryImage))

def DataAt (s : MachineState) : Prop :=
  ∀ k (hk : k < vmData.length), s.getByte (BitVec.ofNat 64 (VM_SOURCE_BASE + k)) = vmData[k]

private theorem setMem_getMem_ne (s : MachineState) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, hne]

private theorem writeBytesAsWords_nil (s : MachineState) (base : Word) :
    s.writeBytesAsWords base [] = s := by
  unfold MachineState.writeBytesAsWords; rfl

private theorem writeBytesAsWords_append_mul8 :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs ys : List Byte),
      xs.length = 8 * n →
      s.writeBytesAsWords base (xs ++ ys) =
        (s.writeBytesAsWords base xs).writeBytesAsWords (base + BitVec.ofNat 64 (8 * n)) ys := by
  intro n
  induction n with
  | zero =>
    intro s base xs ys hx
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; simp [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs ys hx
    have hne : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, rfl⟩
    have htake : ((b :: bs) ++ ys).take 8 = (b :: bs).take 8 := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : ((b :: bs) ++ ys).drop 8 = (b :: bs).drop 8 ++ ys := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [List.cons_append, MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
    rw [← List.cons_append, htake, hdrop]
    have hlen : ((b :: bs).drop 8).length = 8 * n := by
      simp only [List.length_drop, List.length_cons] at hx ⊢; omega
    rw [ih _ (base + 8) _ _ hlen]
    congr 1
    have h8 : (8 : Word) + BitVec.ofNat 64 (8 * n) = BitVec.ofNat 64 (8 * (n + 1)) := by
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [BitVec.add_assoc, h8]

private theorem writeBytesAsWords_mem_only :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs : List Byte) (a : Word),
      xs.length = 8 * n →
      (∀ j < n, a ≠ base + BitVec.ofNat 64 (8 * j)) →
      (s.writeBytesAsWords base xs).getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro s base xs a hx _
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; rw [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs a hx hne
    have hne0 : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne0 with ⟨b, bs, rfl⟩
    rw [MachineState.writeBytesAsWords]
    rw [ih _ (base + 8) _ a (by simp only [List.length_drop, List.length_cons] at hx ⊢; omega) (fun j hj => by
      have := hne (j + 1) (by omega)
      have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
        have h8 : (8 : Word) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (8 * (j + 1)) := by
          rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
        rw [BitVec.add_assoc, h8]
      rw [heq]; exact this)]
    exact setMem_getMem_ne s _ (by simpa using hne 0 (by omega))

private theorem writeBytesAsWords_guestData_mem_only (s : MachineState) (a : Word)
    (hne : ∀ j < 25, a ≠ 0xffff30#64 + BitVec.ofNat 64 (8 * j)) :
    (s.writeBytesAsWords 0xffff30#64 guestData).getMem a = s.getMem a := by
  have hlen : guestData.length = 198 := by decide +kernel
  have hsplit : guestData = guestData.take 192 ++ guestData.drop 192 := (List.take_append_drop 192 guestData).symm
  have hdrop_len : (guestData.drop 192).length = 6 := by simp [hlen]
  obtain ⟨b0, b1, b2, b3, b4, b5, hdrop⟩ : ∃ b0 b1 b2 b3 b4 b5, guestData.drop 192 = [b0, b1, b2, b3, b4, b5] := by
    match hd : guestData.drop 192 with
    | [b0, b1, b2, b3, b4, b5] => exact ⟨b0, b1, b2, b3, b4, b5, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp [hd] at hdrop_len
  rw [hsplit, writeBytesAsWords_append_mul8 24 s 0xffff30#64 (guestData.take 192) (guestData.drop 192) (by simp [hlen]),
      hdrop, MachineState.writeBytesAsWords]
  simp only [List.take, List.drop, writeBytesAsWords_nil]
  rw [setMem_getMem_ne _ _ (hne 24 (by omega))]
  exact writeBytesAsWords_mem_only 24 s 0xffff30#64 (guestData.take 192) a (by simp [hlen])
    (fun j hj => hne j (by omega))

private theorem writeBytesAsWords_congr_mem (s1 s2 : MachineState) (base : Word) (bs : List Byte) (a : Word)
    (heq : s1.getMem a = s2.getMem a) :
    (s1.writeBytesAsWords base bs).getMem a = (s2.writeBytesAsWords base bs).getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s1 s2 base with
  | h bs ih =>
    cases bs with
    | nil => rw [writeBytesAsWords_nil, writeBytesAsWords_nil]; exact heq
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
      apply ih ((b :: bs').drop 8) (by show ((b :: bs').drop 8).length < (b :: bs').length; simp)
      by_cases hhit : a = base
      · subst hhit; simp [MachineState.setMem, MachineState.getMem]
      · rw [setMem_getMem_ne s1 _ hhit, setMem_getMem_ne s2 _ hhit, heq]

theorem getMem_vmStart_vs_originalInit (sk : SecretKey) (a : Word)
    (hnotblob : ∀ j < 294, a ≠ BitVec.ofNat 64 (VM_SOURCE_BASE + 8 * j)) :
    (vmStart sk).getMem a = (originalInit sk).getMem a := by
  unfold vmStart originalInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase vmImage)) vmImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a =
    ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase originalMemoryImage)) originalMemoryImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a
  apply writeBytesAsWords_congr_mem
  rw [vm_source_base, original_dataBase]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_SOURCE_BASE) vmData).getMem a =
    (initialMachine.writeBytesAsWords 0xffff30#64 guestData).getMem a
  have hsplit : vmData = vmData.take 2352 ++ vmData.drop 2352 := (List.take_append_drop 2352 vmData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 294 initialMachine (BitVec.ofNat 64 VM_SOURCE_BASE)
      (vmData.take 2352) (vmData.drop 2352) (by simp [vmData_len])]
  have hbase_eq : BitVec.ofNat 64 VM_SOURCE_BASE + BitVec.ofNat 64 (8 * 294) = 0xffff30#64 := by decide
  rw [hbase_eq, vmData_tail]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_mem_only 294 initialMachine (BitVec.ofNat 64 VM_SOURCE_BASE) (vmData.take 2352) a
    (by simp [vmData_len])
  intro j hj
  have heq : BitVec.ofNat 64 VM_SOURCE_BASE + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (VM_SOURCE_BASE + 8 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SOURCE_BASE]; omega
  rw [heq]; exact hnotblob j hj

theorem getMem_originalInit_blob_zero (sk : SecretKey) (j : Nat) (hj : j < 294) :
    (originalInit sk).getMem (BitVec.ofNat 64 (VM_SOURCE_BASE + 8 * j)) = 0#64 := by
  unfold originalInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase originalMemoryImage)) originalMemoryImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem (BitVec.ofNat 64 (VM_SOURCE_BASE + 8 * j)) = 0#64
  rw [original_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SOURCE_BASE] at hto; omega)]
  change (initialMachine.writeBytesAsWords 0xffff30#64 guestData).getMem (BitVec.ofNat 64 (VM_SOURCE_BASE + 8 * j)) = 0#64
  rw [writeBytesAsWords_guestData_mem_only initialMachine _ (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SOURCE_BASE] at hto; omega)]
  rfl

theorem getMem_vmStart_vm_zero (sk : SecretKey) (a : Word)
    (ha : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI) :
    (vmStart sk).getMem a = 0#64 := by
  unfold vmStart
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase vmImage)) vmImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a = 0#64
  rw [vm_source_base]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_SOURCE_BASE) vmData).getMem a = 0#64
  have hsplit : vmData = vmData.take 2352 ++ vmData.drop 2352 := (List.take_append_drop 2352 vmData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 294 initialMachine (BitVec.ofNat 64 VM_SOURCE_BASE)
      (vmData.take 2352) (vmData.drop 2352) (by simp [vmData_len])]
  have hbase_eq : BitVec.ofNat 64 VM_SOURCE_BASE + BitVec.ofNat 64 (8 * 294) = 0xffff30#64 := by decide
  rw [hbase_eq, vmData_tail]
  rw [writeBytesAsWords_guestData_mem_only _ a (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  rw [writeBytesAsWords_mem_only 294 initialMachine (BitVec.ofNat 64 VM_SOURCE_BASE) (vmData.take 2352) a
      (by simp [vmData_len]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SOURCE_BASE, VM_LO, VM_HI] at ha hto; omega)]
  rfl

theorem blobAt_vmStart (sk : SecretKey) : DataAt (vmStart sk) := by
  intro k hk
  unfold vmStart
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase vmImage)) vmImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getByte (BitVec.ofNat 64 (VM_SOURCE_BASE + k)) = vmData[k]'hk
  rw [vm_source_base]
  simp only [MachineState.getByte]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SOURCE_BASE] at hto
    rw [vmData_len] at hk; omega)]
  have hb := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 VM_SOURCE_BASE) vmData
    (by decide) (by rw [vmData_len]; decide) k hk
  have heq : BitVec.ofNat 64 VM_SOURCE_BASE + BitVec.ofNat 64 k = BitVec.ofNat 64 (VM_SOURCE_BASE + k) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SOURCE_BASE]
    rw [vmData_len] at hk; omega
  rw [heq] at hb
  exact hb


#print axioms vmData_tail
#print axioms getMem_vmStart_vs_originalInit
#print axioms getMem_originalInit_blob_zero
#print axioms getMem_vmStart_vm_zero
#print axioms blobAt_vmStart
end YukonR50.BootLoaded

end R50Bundle_BootLoaded


section R50Bundle_BootErasedMemory

/-! Erasure restores exactly the original image's extra-source word region.
The statement quantifies every actual Word address, including unaligned keys. -/
namespace YukonR50.BootErasedMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.BootLoaded YukonR50.BootMemory YukonR50.HuffmanBook
set_option maxRecDepth 8000

def erasedMemory (s : MachineState) : MachineState :=
  putBytes s VM_SOURCE_BASE (List.replicate 2352 0#8)

theorem word_zero_of_bytes (s : MachineState) (base : Word)
    (aligned : base.toNat % 8 = 0) (bound : base.toNat+8 < 2^64)
    (zero : ∀ i, i < 8 → s.getByte (base+BitVec.ofNat 64 i) = 0#8) :
    s.getMem base = 0#64 := by
  apply eq_of_forall_extractByte
  intro i hi
  have h := zero i hi
  have small : base.toNat+i < 2^64 := by omega
  simp only [MachineState.getByte, alignToDword_add_ofNat_of_aligned aligned small,
    byteOffset_add_ofNat_of_aligned aligned small, Nat.div_eq_of_lt hi,
    Nat.mod_eq_of_lt hi, Nat.mul_zero,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  calc
    extractByte (s.getMem base) i = 0#8 := h
    _ = extractByte 0#64 i := by simp [extractByte]

theorem erased_word_zero (s : MachineState) (j : Nat) (hj : j < 294) :
    (erasedMemory s).getMem (BitVec.ofNat 64 (VM_SOURCE_BASE+8*j)) = 0#64 := by
  have addrNat : (BitVec.ofNat 64 (VM_SOURCE_BASE+8*j)).toNat = VM_SOURCE_BASE+8*j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [VM_SOURCE_BASE]; omega)]
  apply word_zero_of_bytes
  · rw [addrNat]; dsimp [VM_SOURCE_BASE]; omega
  · rw [addrNat]; dsimp [VM_SOURCE_BASE]; omega
  · intro i hi
    rw [← BitVec.ofNat_add]
    have h := putBytes_getByte (List.replicate 2352 0#8) s VM_SOURCE_BASE (8*j+i)
      (by rw [List.length_replicate]; decide) (by simp only [List.length_replicate]; omega)
    rw [List.getD_replicate (0#8) (by omega : 8*j+i < 2352)] at h
    simpa only [erasedMemory, Nat.add_assoc] using h

theorem erased_memory_away (s : MachineState) (query : Word)
    (away : ∀ j, j < 294 → query ≠ BitVec.ofNat 64 (VM_SOURCE_BASE+8*j)) :
    (erasedMemory s).getMem query = s.getMem query := by
  apply putBytes_getMem_away
  intro i hi eq
  have ib : i < 2352 := by simpa only [List.length_replicate] using hi
  have aligned : alignToDword (BitVec.ofNat 64 (VM_SOURCE_BASE+i)) =
      BitVec.ofNat 64 (VM_SOURCE_BASE+8*(i/8)) := by
    have h := alignToDword_add_ofNat_of_aligned
      (base := BitVec.ofNat 64 VM_SOURCE_BASE) (i := i) (by decide)
      (by change 16774656+i < 2^64; omega)
    simpa only [← BitVec.ofNat_add] using h
  exact away (i/8) (by omega) (eq.trans aligned)

theorem erased_matches_original (sk : SecretKey) (s : MachineState)
    (previous : ∀ a, (a.toNat < VM_LO ∨ VM_HI ≤ a.toNat) →
      s.getMem a = (vmStart sk).getMem a) :
    ∀ a, (a.toNat < VM_LO ∨ VM_HI ≤ a.toNat) →
      (erasedMemory s).getMem a = (originalInit sk).getMem a := by
  intro a ha
  by_cases hit : ∃ j, j < 294 ∧ a = BitVec.ofNat 64 (VM_SOURCE_BASE+8*j)
  · obtain ⟨j, hj, rfl⟩ := hit
    rw [erased_word_zero s j hj, getMem_originalInit_blob_zero sk j hj]
  · have away : ∀ j, j < 294 → a ≠ BitVec.ofNat 64 (VM_SOURCE_BASE+8*j) := by
      intro j hj eq; exact hit ⟨j, hj, eq⟩
    rw [erased_memory_away s a away, previous a ha,
      getMem_vmStart_vs_originalInit sk a away]

#print axioms word_zero_of_bytes
#print axioms erased_word_zero
#print axioms erased_memory_away
#print axioms erased_matches_original
end YukonR50.BootErasedMemory

end R50Bundle_BootErasedMemory


section R50Bundle_VmRegisters

/-!
# Semantic VM guest register representation

These lemmas connect the exact native writeback block to RV64's architectural
register update, including writes to x0. They do not assume that the original
keygen's memory avoids the VM reserve; that separate footprint theorem remains
necessary for store and HASH simulation.
-/

namespace ShrincsGolfCandidate.R50.SemanticVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

def registerAddress (r : Reg) : Word :=
  registerBase + BitVec.ofNat 64 (8 * r.toNat)

def RegistersAgree (guest host : MachineState) : Prop :=
  ∀ r, host.getMem (registerAddress r) = guest.getReg r

theorem reg_nat_lt (r : Reg) : r.toNat < 32 := by
  cases r <;> decide

theorem register_address_nat (r : Reg) :
    (registerAddress r).toNat = 0xe00000 + 8 * r.toNat := by
  have hr := reg_nat_lt r
  simp only [registerAddress, registerBase, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem register_address_injective (r t : Reg) :
    registerAddress r = registerAddress t ↔ r = t := by
  constructor
  · intro h
    apply Reg.toNat_inj
    have hnat := congrArg BitVec.toNat h
    rw [register_address_nat, register_address_nat] at hnat
    omega
  · rintro rfl
    rfl

theorem register_address_zero (r : Reg) : registerAddress r = registerBase ↔ r = .x0 := by
  change registerAddress r = registerAddress .x0 ↔ r = .x0
  exact register_address_injective r .x0

theorem register_address_valid (r : Reg) : accessValid (registerAddress r) 8 = true := by
  have hr := reg_nat_lt r
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq,
    MEMORY_BYTES, register_address_nat]
  omega

/-- Exact architectural correspondence for native writeback's two stores. -/
theorem registers_agree_write {guest host out : MachineState} (rd : Reg) (value : Word)
    (hg : RegistersAgree guest host)
    (hm : ∀ a, out.getMem a = if a = registerBase then 0#64 else
      if a = registerAddress rd then value else host.getMem a) :
    RegistersAgree (guest.setReg rd value) out := by
  intro r
  rw [hm]
  by_cases hz : r = .x0
  · subst r
    simp [registerAddress, registerBase, Reg.toNat, MachineState.getReg]
  · have ha : registerAddress r ≠ registerBase := fun h => hz ((register_address_zero r).mp h)
    by_cases hd : r = rd
    · subst rd
      simp [ha, MachineState.getReg_setReg_eq hz]
    · have hn : registerAddress r ≠ registerAddress rd :=
        fun h => hd ((register_address_injective r rd).mp h)
      rw [if_neg ha, if_neg hn, hg r]
      exact (MachineState.getReg_setReg_ne guest rd r value (Ne.symm hd)).symm

/-- The fetched destination slot gives writeback its actual memory validity. -/
theorem writeback_registers {image : Image} (hc : CodeAt image 0x11ec#64 writeWords)
    (guest host : MachineState) (rd : Reg)
    (hpc : host.pc = 0x11ec#64) (h8 : host.getReg .x8 = registerBase)
    (h6 : host.getReg .x6 = registerAddress rd) (hg : RegistersAgree guest host) :
    ∃ out, Steps image host 4 4 out ∧ out.pc = 0x119c#64 ∧
      out.getReg .x9 = host.getReg .x19 ∧
      RegistersAgree (guest.setReg rd (host.getReg .x10)) out ∧
      (∀ a, a ≠ registerBase → a ≠ registerAddress rd → out.getMem a = host.getMem a) := by
  have hv : accessValid (host.getReg .x6) 8 = true := by
    rw [h6]
    exact register_address_valid rd
  obtain ⟨out, hs, hp, h9, hm⟩ := writeback_spec hc host hpc h8 hv
  have hm' : ∀ a, out.getMem a = if a = registerBase then 0#64 else
      if a = registerAddress rd then host.getReg .x10 else host.getMem a := by
    intro a
    simpa only [h6] using hm a
  refine ⟨out, hs, hp, h9, registers_agree_write rd (host.getReg .x10) hg hm', ?_⟩
  intro a ha hd
  rw [hm', if_neg ha, if_neg hd]

#print axioms reg_nat_lt
#print axioms register_address_nat
#print axioms register_address_injective
#print axioms register_address_zero
#print axioms register_address_valid
#print axioms registers_agree_write
#print axioms writeback_registers

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmRegisters


section R50Bundle_VmMemoryRelation

/-!
# Word-addressed memory relation for the semantic VM

All addresses below are actual 64-bit Words. In particular, no unbounded Nat
address can wrap into the VM reserve while satisfying an outside-range test.
These lemmas preserve load/store/HASH correspondence under explicit actual
access separation. They do not assert that all original keygen accesses have
that separation; the original-program footprint proof supplies it.
-/
namespace ShrincsGolfCandidate.R50.SemanticVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

def OutsideReserve (a : Word) : Prop := a.toNat < 0xe00000 ∨ 0xe05000 ≤ a.toNat

def InsideReserve (a : Word) : Prop := 0xe00000 ≤ a.toNat ∧ a.toNat < 0xe05000

def MemoryAgreeOutside (guest host : MachineState) : Prop :=
  ∀ a : Word, OutsideReserve a → host.getMem a = guest.getMem a

theorem outside_align (a : Word) (ha : OutsideReserve a) : OutsideReserve (alignToDword a) := by
  simp only [OutsideReserve, alignToDword_toNat] at *
  omega

theorem register_inside (r : Reg) : InsideReserve (registerAddress r) := by
  have hr := reg_nat_lt r
  simp only [InsideReserve, register_address_nat]
  omega

theorem inside_ne_outside (a b : Word) (ha : InsideReserve a) (hb : OutsideReserve b) : a ≠ b := by
  intro h
  subst b
  simp only [InsideReserve, OutsideReserve] at *
  omega

theorem memory_agree_load {guest host : MachineState} (hm : MemoryAgreeOutside guest host)
    (a : Word) (ha : OutsideReserve a) (kind : LoadKind) :
    kind.read host a = kind.read guest a := by
  by_cases hd : kind = .d
  · subst kind
    exact hm a ha
  · rw [LoadKind.read_sub host a kind hd, LoadKind.read_sub guest a kind hd,
      hm (alignToDword a) (outside_align a ha)]

theorem memory_agree_byte {guest host : MachineState} (hm : MemoryAgreeOutside guest host)
    (a : Word) (ha : OutsideReserve a) : host.getByte a = guest.getByte a := by
  unfold MachineState.getByte
  rw [hm (alignToDword a) (outside_align a ha)]

theorem memory_agree_setMem {guest host : MachineState} (hm : MemoryAgreeOutside guest host)
    (a value : Word) : MemoryAgreeOutside (guest.setMem a value) (host.setMem a value) := by
  intro b hb
  by_cases hba : b = a
  · subst b
    simp
  · rw [MachineState.getMem_setMem_ne hba, MachineState.getMem_setMem_ne hba, hm b hb]

/-- Same-width actual stores preserve the external memory relation. -/
theorem memory_agree_store {guest host : MachineState} (hm : MemoryAgreeOutside guest host)
    (a value : Word) (ha : OutsideReserve a) (kind : StoreKind) :
    MemoryAgreeOutside (kind.write guest a value) (kind.write host a value) := by
  by_cases hd : kind = .d
  · subst kind
    exact memory_agree_setMem hm a value
  · rw [StoreKind.write_sub guest a value kind hd, StoreKind.write_sub host a value kind hd,
      hm (alignToDword a) (outside_align a ha)]
    exact memory_agree_setMem hm _ _

/-- No actual guest store outside the aligned reserve alters any reserved word. -/
theorem store_keeps_reserve (host : MachineState) (a value : Word) (ha : OutsideReserve a)
    (kind : StoreKind) (b : Word) (hb : InsideReserve b) :
    (kind.write host a value).getMem b = host.getMem b := by
  by_cases hd : kind = .d
  · subst kind
    exact MachineState.getMem_setMem_ne (inside_ne_outside b a hb ha)
  · rw [StoreKind.write_sub host a value kind hd]
    exact MachineState.getMem_setMem_ne
      (inside_ne_outside b (alignToDword a) hb (outside_align a ha))

theorem registers_agree_store {guest host : MachineState} (hg : RegistersAgree guest host)
    (a value : Word) (ha : OutsideReserve a) (kind : StoreKind) :
    RegistersAgree (kind.write guest a value) (kind.write host a value) := by
  intro r
  rw [store_keeps_reserve host a value ha kind (registerAddress r) (register_inside r), hg r]
  cases kind <;> rfl

theorem memory_agree_writeWords (words : List Word) :
    ∀ {guest host : MachineState}, MemoryAgreeOutside guest host → ∀ a,
      MemoryAgreeOutside (guest.writeWords a words) (host.writeWords a words) := by
  induction words with
  | nil => intro guest host hm a; exact hm
  | cons w words ih =>
      intro guest host hm a
      exact ih (memory_agree_setMem hm a w) (a + 8#64)

/-- Identical HASH outputs and destination addresses preserve outside memory.
Input-query identity is proved independently, before choosing the same answer. -/
theorem memory_agree_hash {guest host : MachineState} (hm : MemoryAgreeOutside guest host)
    (hd : host.getReg .x12 = guest.getReg .x12) (answer : BitVec 256) :
    MemoryAgreeOutside (writeHash guest answer) (writeHash host answer) := by
  intro a ha
  simpa only [writeHash, MachineState.getMem_setPC, hd] using
    memory_agree_writeWords [answer.extractLsb' 0 64, answer.extractLsb' 64 64,
      answer.extractLsb' 128 64, answer.extractLsb' 192 64] hm (guest.getReg .x12) a ha

/-- The four real HASH output words preserve the virtual register file when
all four destinations avoid the reserved region. -/
theorem registers_agree_hash {guest host : MachineState} (hg : RegistersAgree guest host)
    (h0 : OutsideReserve (host.getReg .x12))
    (h8 : OutsideReserve (host.getReg .x12 + 8#64))
    (h16 : OutsideReserve (host.getReg .x12 + 16#64))
    (h24 : OutsideReserve (host.getReg .x12 + 24#64)) (answer : BitVec 256) :
    RegistersAgree (writeHash guest answer) (writeHash host answer) := by
  intro r
  have hr := register_inside r
  rw [writeHash_getMem_ne host answer (registerAddress r)
      (inside_ne_outside _ _ hr h0) (inside_ne_outside _ _ hr h8)
      (inside_ne_outside _ _ hr h16) (inside_ne_outside _ _ hr h24),
      writeHash_getReg]
  exact hg r

#print axioms outside_align
#print axioms register_inside
#print axioms inside_ne_outside
#print axioms memory_agree_load
#print axioms memory_agree_byte
#print axioms memory_agree_setMem
#print axioms memory_agree_store
#print axioms store_keeps_reserve
#print axioms registers_agree_store
#print axioms memory_agree_writeWords
#print axioms memory_agree_hash
#print axioms registers_agree_hash

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmMemoryRelation


section R50Bundle_HuffmanFacts

/-! Pure canonical-Huffman decoder facts for the exact R50 VM data.
The statements below are not native machine simulation or whole-candidate
qualification. The native boot must be linked to this decoder separately.
-/
namespace YukonR50.Huffman

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def byteBits (b : Nat) : List Bool :=
  (List.range 8).map (fun j => b.testBit (7 - j))

def dataBits (data : List Nat) : List Bool := data.flatMap byteBits

def symbol (symbols : List Nat) :
    List Nat → Nat → Nat → List Bool → Option (Nat × List Bool)
  | [], _, _, _ => none
  | count :: counts, code, offset, input =>
      match input with
      | [] => none
      | bit :: remaining =>
          let next := 2 * code + bit.toNat
          if next < count then
            match symbols[offset + next]? with
            | none => none
            | some value => some (value, remaining)
          else symbol symbols counts (next - count) (offset + count) remaining

def decode (counts symbols : List Nat) :
    Nat → List Bool → Option (List Nat × List Bool)
  | 0, input => some ([], input)
  | n + 1, input => do
      let (value, remaining) ← symbol symbols counts 0 0 input
      let (values, final) ← decode counts symbols n remaining
      return (value :: values, final)

theorem symbol_consumes (symbols counts : List Nat) :
    ∀ code offset input value remaining,
      symbol symbols counts code offset input = some (value, remaining) →
      ∃ usedBits, input = usedBits ++ remaining ∧
        0 < usedBits.length ∧ usedBits.length ≤ counts.length := by
  induction counts with
  | nil => intro code offset input value remaining h; simp [symbol] at h
  | cons count counts ih =>
      intro code offset input value remaining h
      cases input with
      | nil => simp [symbol] at h
      | cons bit rest =>
          simp only [symbol] at h
          split at h
          · split at h
            · contradiction
            · cases h
              exact ⟨[bit], rfl, by simp, by simp⟩
          · obtain ⟨usedBits, hp, hpos, hlen⟩ := ih _ _ _ _ _ h
            refine ⟨bit :: usedBits, ?_, by simp, ?_⟩
            · simp [hp]
            · simp only [List.length_cons]
              omega

def stream0Counts : List Nat := [
  0, 1, 3, 2, 2, 8, 4, 5, 4, 4
]

def stream0Symbols : List Nat := [
  1, 7, 13, 14, 3, 9, 4, 11, 5, 6, 18, 23, 24, 25, 27, 28, 10, 15, 17, 32, 8, 21, 22, 26,
  31, 2, 12, 29, 30, 0, 16, 19, 20
]

def stream0Payload : List Nat := [
  72, 0, 52, 195, 109, 224, 177, 56, 224, 124, 60, 196, 222, 83, 121, 79, 45, 17, 128, 13, 180, 116, 205, 110,
  143, 248, 212, 36, 1, 183, 128, 87, 79, 167, 211, 203, 230, 232, 72, 209, 46, 146, 18, 80, 51, 101, 211, 89,
  47, 132, 25, 177, 93, 51, 186, 110, 73, 213, 215, 169, 234, 23, 192, 145, 213, 138, 233, 244, 146, 152, 32, 112,
  174, 155, 233, 229, 221, 55, 93, 109, 206, 135, 4, 87, 66, 73, 37, 46, 158, 46, 161, 194, 14, 235, 24, 186,
  208, 61, 93, 57, 4, 59, 240, 235, 231, 65, 2, 47, 167, 244, 163, 209, 232, 23, 188, 188, 83, 94, 161, 148,
  209, 139, 168, 33, 61, 1, 122, 73, 29, 62, 123, 126, 29, 93, 67, 161, 226, 235, 166, 29, 215, 172, 165, 201,
  161, 176, 101, 95, 135, 95, 38, 128, 152, 136, 79, 90, 39, 247, 111, 195, 170, 249, 213, 154, 135, 248, 93, 127,
  231, 57, 218, 225, 193, 132, 251, 117, 171, 190, 221, 29, 215, 117, 90, 198, 198, 203, 116, 36, 245, 151, 77, 182,
  221, 186, 51, 116, 189, 222, 233, 246, 232, 238, 164, 132, 212, 238, 159, 221, 191, 21, 67, 253, 231, 247, 174, 199,
  117, 225, 239, 53, 137, 226, 233, 227, 217, 161, 221, 122, 186, 251, 152, 186, 107, 88, 153, 140, 94, 133, 64, 224,
  232, 174, 10, 224, 170, 42, 138, 111, 174, 155, 227, 45, 241, 5, 3, 142, 0, 180, 81, 211, 99, 121, 111, 39,
  235, 244, 181, 108, 124, 228, 13, 101, 239, 19, 228, 201, 234, 38, 245, 145, 29, 49, 175, 245, 248, 170, 249, 123,
  23, 76, 146, 55, 173, 239, 123, 201, 36, 146, 0, 124, 106, 54, 255, 47, 107, 220, 215, 191, 231, 127, 206, 235,
  205, 87, 154, 243, 85, 85, 123, 110, 127, 127, 3, 186, 243, 123, 86, 213, 123, 121, 246, 125, 251, 247, 205, 239,
  183, 159, 126, 125, 251, 212, 129, 12, 94, 255, 81, 199, 36, 147, 0, 24, 39, 197, 28, 0, 88, 31, 43, 246,
  117, 36, 56, 68, 193, 131, 156, 236, 32, 144, 197, 238, 2, 189, 192, 21, 212, 158, 55, 14, 5, 245, 123, 200,
  7, 194, 14, 11, 169, 3, 134, 45, 182, 228, 227, 56, 192, 28, 220, 142, 56, 227, 155, 1, 157, 46, 143, 104,
  252, 59, 239, 5, 59, 223, 117, 154, 50, 180, 146, 72, 140, 232, 94, 235, 32, 106, 5, 238, 1, 122, 201, 62,
  27, 127, 133, 237, 123, 237, 70, 160
]

def stream0Decoded : List Nat := [
  7, 7, 1, 1, 1, 1, 1, 1, 5, 4, 13, 13, 13, 13, 4, 1, 9, 1, 7, 13, 14, 13, 14, 1,
  1, 8, 13, 11, 14, 7, 13, 13, 11, 7, 13, 13, 11, 7, 13, 11, 13, 7, 1, 14, 13, 1, 1, 1,
  1, 1, 13, 13, 13, 7, 1, 27, 13, 1, 6, 9, 3, 1, 19, 1, 6, 1, 1, 14, 14, 1, 1, 1,
  13, 13, 13, 4, 1, 1, 7, 9, 3, 13, 27, 13, 27, 13, 11, 13, 25, 9, 3, 1, 7, 7, 1, 5,
  7, 7, 27, 7, 7, 1, 7, 7, 7, 14, 1, 1, 11, 9, 1, 9, 3, 13, 7, 11, 1, 9, 24, 7,
  1, 1, 11, 9, 1, 7, 9, 3, 13, 1, 28, 3, 13, 13, 14, 14, 14, 27, 9, 3, 17, 14, 17, 14,
  1, 9, 24, 1, 7, 7, 1, 27, 9, 1, 7, 9, 3, 13, 27, 7, 7, 7, 14, 4, 1, 14, 1, 1,
  24, 7, 9, 3, 13, 13, 27, 13, 11, 13, 9, 3, 13, 13, 3, 27, 18, 25, 5, 1, 24, 1, 14, 7,
  9, 3, 1, 7, 7, 7, 7, 7, 7, 14, 9, 3, 13, 4, 9, 3, 14, 1, 24, 7, 1, 1, 28, 3,
  4, 4, 9, 3, 5, 1, 1, 17, 9, 3, 13, 14, 14, 1, 7, 1, 13, 9, 10, 13, 3, 21, 5, 1,
  7, 1, 1, 7, 1, 9, 27, 13, 22, 7, 14, 13, 5, 13, 5, 1, 1, 9, 23, 14, 9, 4, 3, 13,
  7, 17, 14, 1, 11, 7, 13, 7, 1, 4, 9, 3, 14, 1, 7, 1, 7, 13, 5, 1, 1, 7, 17, 7,
  7, 7, 1, 27, 13, 25, 28, 13, 10, 13, 3, 9, 3, 14, 1, 27, 1, 13, 4, 9, 3, 27, 13, 1,
  1, 28, 3, 17, 11, 7, 7, 25, 1, 5, 1, 18, 1, 1, 11, 7, 9, 10, 13, 3, 21, 1, 5, 1,
  1, 7, 13, 1, 7, 1, 14, 1, 14, 17, 5, 7, 13, 26, 9, 13, 10, 13, 3, 3, 21, 6, 13, 1,
  6, 1, 1, 0, 1, 9, 3, 20, 1, 25, 11, 18, 9, 14, 1, 24, 1, 4, 7, 13, 28, 13, 3, 6,
  13, 9, 28, 13, 3, 1, 28, 3, 28, 3, 3, 6, 14, 13, 13, 1, 13, 13, 1, 9, 13, 3, 1, 7,
  7, 13, 6, 14, 9, 3, 13, 13, 13, 13, 13, 13, 9, 13, 3, 1, 11, 9, 3, 7, 32, 9, 23, 7,
  13, 28, 13, 3, 1, 28, 3, 14, 14, 14, 1, 14, 6, 1, 28, 3, 13, 26, 9, 13, 10, 3, 3, 1,
  13, 12, 11, 12, 6, 18, 1, 28, 3, 10, 13, 23, 14, 6, 14, 7, 13, 4, 9, 3, 13, 4, 32, 1,
  5, 1, 28, 3, 17, 9, 3, 26, 14, 4, 9, 3, 13, 7, 6, 14, 7, 13, 1, 4, 4, 9, 5, 1,
  3, 14, 1, 1, 24, 1, 27, 1, 3, 24, 1, 3, 24, 1, 3, 3, 1, 3, 3, 1, 3, 13, 13, 27,
  27, 13, 13, 24, 11, 13, 13, 24, 14, 1, 7, 14, 1, 1, 24, 24, 1, 1, 1, 9, 7, 1, 3, 1,
  27, 13, 13, 1, 13, 13, 11, 13, 13, 11, 1, 2, 2, 7, 6, 13, 13, 1, 13, 25, 11, 1, 1, 1,
  6, 14, 9, 23, 14, 7, 13, 25, 1, 11, 1, 17, 14, 7, 13, 13, 6, 14, 14, 7, 1, 27, 13, 1,
  13, 7, 16, 13, 10, 3, 3, 21, 13, 18, 1, 9, 3, 13, 1, 14, 14, 14, 13, 13, 6, 9, 23, 9,
  23, 14, 14, 14, 14, 14, 14, 14, 14, 1, 1, 1, 1, 8, 6, 1, 13, 13, 13, 31, 9, 18, 9, 23,
  1, 6, 28, 29, 28, 29, 28, 3, 15, 3, 3, 15, 3, 15, 3, 3, 3, 3, 9, 18, 23, 1, 30, 31,
  1, 1, 28, 3, 15, 9, 18, 3, 18, 3, 9, 18, 15, 32, 1, 26, 32, 32, 25, 9, 23, 18, 15, 32,
  15, 32, 32, 6, 1, 14, 1, 1, 14, 1, 4, 9, 23, 22, 14, 13, 14, 13, 14, 14, 14, 14, 14, 4,
  1, 1, 1, 1, 4, 1, 14, 8, 3, 1, 24, 1, 1, 1, 1, 9, 1, 1, 1, 21, 7, 12, 1, 27,
  14, 14, 14, 1, 24, 7, 1, 14, 4, 1, 4, 1, 25, 11, 18, 1, 7, 1, 1, 14, 14, 1, 4, 9,
  23, 1, 1, 1, 7, 9, 23, 1, 1, 1, 1, 7, 9, 3, 14, 14, 10, 23, 1, 1, 24, 1, 7, 22,
  9, 23, 14, 14, 1, 1, 1, 8, 7, 1, 1, 24, 1, 9, 3, 14, 14, 1, 1, 24, 13, 1, 7, 18,
  18, 25, 1, 24, 11, 4, 4, 1, 1, 1, 25, 9, 14, 14, 13, 14, 13, 14, 13, 14, 13, 14, 18, 1,
  1, 1, 11, 5, 9, 3, 1, 32, 7, 1, 31, 1, 28, 28, 4, 1, 3, 13, 9, 23, 23, 7, 11, 3,
  1, 11, 7, 5, 14, 14, 14, 14, 14, 7, 1, 11, 5, 1, 9, 23, 7, 11, 1, 1, 1, 6, 1, 1,
  1, 9, 23, 1, 1, 1, 1, 9, 6, 14, 14, 14, 8, 13, 13, 13, 31, 1, 9, 18, 9, 23, 18, 3,
  1, 6
]

def stream0Padding : List Bool := [
  false, false, false, false, false
]

theorem stream0_exact :
    decode stream0Counts stream0Symbols 914 (dataBits stream0Payload) =
      some (stream0Decoded, stream0Padding) := by decide

theorem stream0_lengths :
    stream0Decoded.length = 914 ∧
    stream0Counts.length = 10 ∧
    stream0Symbols.length = 33 ∧
    stream0Payload.length = 440 ∧
    stream0Padding.length = 5 := by decide

def stream1Counts : List Nat := [
  0, 0, 3, 2, 10, 9, 5, 2
]

def stream1Symbols : List Nat := [
  0, 5, 6, 10, 28, 1, 2, 7, 8, 9, 11, 12, 29, 30, 31, 3, 13, 14, 15, 16, 17, 24, 25, 27,
  19, 21, 22, 23, 26, 18, 20
]

def stream1Payload : List Nat := [
  16, 176, 212, 108, 55, 28, 14, 67, 3, 99, 169, 220, 240, 89, 153, 154, 162, 7, 64, 78, 128, 144, 192, 208,
  143, 76, 41, 19, 66, 5, 34, 104, 64, 52, 33, 80, 70, 49, 132, 235, 74, 234, 204, 42, 44, 54, 158, 243,
  226, 112, 156, 231, 72, 70, 49, 16, 44, 78, 137, 186, 233, 49, 16, 104, 198, 49, 132, 90, 141, 235, 231, 240,
  255, 111, 109, 245, 190, 76, 117, 240, 25, 245, 240, 247, 212, 255, 213, 59, 82, 234, 64, 244, 76, 231, 57, 154,
  80, 65, 9, 168, 14, 253, 194, 13, 220, 0, 245, 89, 143, 4, 252, 243, 202, 80, 204, 252, 61, 152, 114, 39,
  51, 255, 50, 38, 60, 19, 243, 207, 41, 72, 25, 231, 209, 150, 92, 60, 157, 245, 125, 159, 119, 206, 217, 223,
  34, 127, 230, 103, 209, 78, 82, 114, 167, 51, 255, 50, 192, 9, 137, 255, 206, 116, 160, 51, 235, 225, 239, 174,
  253, 194, 3, 174, 207, 224, 127, 19, 251, 247, 238, 193, 159, 95, 15, 125, 26, 118, 101, 212, 129, 233, 77, 124,
  82, 78, 175, 39, 55, 98, 138, 18, 118, 145, 61, 17, 57, 206, 106, 148, 128, 132, 32, 58, 236, 204, 252, 36,
  162, 74, 40, 36, 140, 15, 104, 46, 210, 213, 103, 18, 239, 24, 145, 9, 99, 14, 157, 223, 47, 119, 197, 220,
  146, 63, 5, 67, 50, 82, 161, 43, 195, 224, 216, 65, 188, 168, 134, 126, 153, 159, 252, 208, 155, 196, 202, 50,
  6, 159, 139, 121, 89, 42, 166, 81, 70, 168, 162, 76, 21, 98, 145, 34, 22, 140, 23, 102, 95, 137, 145, 95,
  191, 13, 132, 13, 63, 22, 242, 162, 30, 48, 132, 51, 246, 127, 249, 161, 158, 114, 85, 12, 210, 161, 41, 101,
  20, 65, 40, 236, 55, 165, 109, 250, 213, 181, 108, 213, 173, 72, 44, 78, 164, 146, 32, 12, 231, 50, 39, 57,
  206, 148, 34, 100, 25, 146, 149, 9, 94, 22, 30, 6, 242, 162, 25, 161, 23, 169, 245, 85, 231, 165, 227, 16,
  48, 216, 198, 113, 133, 66, 82, 161, 40, 156, 18, 47, 8, 198, 34, 6, 40, 74, 49, 138, 73, 74, 65, 212,
  165, 32, 238, 238, 92, 147, 24, 157, 1, 161, 51, 84, 212, 161, 7, 165, 231, 123, 186, 165, 238, 144, 102, 77,
  118, 173, 85, 111, 90, 213, 196, 35, 11, 54, 173, 176, 222, 188, 87, 144, 211, 52, 102, 53, 254, 132, 33, 17,
  8, 193, 77, 122, 86, 90, 173, 150, 235, 133, 202, 151, 109, 70, 105, 87, 251, 232, 83, 102, 65, 79, 253, 42,
  213, 3, 66, 102, 169, 169, 68, 30, 201, 212, 150, 53, 54, 239, 190, 187, 16, 184, 45, 115, 169, 193, 198, 51,
  140, 42, 41, 164, 183, 75, 12, 210, 73, 164, 19, 8, 60, 157, 203, 220, 234, 89, 182, 114, 238, 197, 196, 35,
  8, 66, 37, 120, 74, 39, 59, 13, 176, 8, 70, 75, 18, 214, 79, 39, 119, 203, 220, 236, 247, 41, 18, 137,
  2, 17, 132, 33, 30, 67, 86, 221, 216, 22, 77, 99, 174, 186, 146, 86, 195, 107, 17, 185, 219, 123, 111, 110,
  55, 219, 139, 113, 100, 197, 234, 79, 26, 215, 137, 54, 251, 203, 134, 226, 235, 18, 91, 203, 142, 111, 156, 115,
  158, 115, 205, 243, 140, 242, 247, 72, 62, 37, 39, 119, 212, 216, 179, 86, 167, 109, 135, 34, 205, 107, 89, 173,
  118, 195, 51, 27, 172, 20, 110, 176, 87, 34, 252, 227, 144, 32, 221, 87, 170, 212, 244, 73, 9, 154, 181, 66,
  17, 130, 170, 101, 21, 3, 209, 42, 164, 38, 75, 165, 11, 70, 17, 16, 140, 34, 208, 207, 217, 255, 230, 155,
  13, 233, 3, 53, 66, 81, 59, 147, 130, 101, 25, 206, 148, 83, 235, 226, 93, 37, 210, 234, 93, 30, 250, 132,
  68, 37, 204, 165, 180, 165, 38, 150, 146, 210, 186, 91, 77, 116, 223, 78, 52, 26, 2, 27, 74, 139, 104, 33,
  32, 218, 87, 69, 162, 82, 173, 107, 84, 171, 85, 96, 32, 91, 84, 218, 202, 186, 189, 117, 189, 181, 39, 108,
  29, 146, 194, 82, 194, 146, 91, 229, 110, 239, 119, 124, 59, 229, 223, 135, 123, 167, 123, 224, 114, 248, 119, 199,
  60, 228, 103, 156, 147, 156, 156, 164, 146, 89, 202, 119, 202, 73, 101, 241, 207, 57, 190, 111, 124, 59, 223, 35,
  57, 206, 29, 44, 89, 240, 114, 199, 57, 88, 170, 197, 173, 145, 8, 198, 48, 245, 177, 219, 99, 254, 84, 172,
  148, 146, 208, 72, 105, 41, 13, 37, 160, 208, 104, 52, 31, 214, 254, 109, 42, 8, 149, 63, 180, 73, 74, 214,
  181, 24, 84, 88, 106, 53, 215, 113, 192, 247, 77, 189, 195, 223, 62, 253, 251, 254, 244, 222, 171, 234, 222, 189,
  122, 255, 17, 140, 97, 243, 232, 239, 190, 207, 210, 45, 247, 110, 225, 248, 116, 52, 26, 15, 7, 179, 247, 223,
  178, 223, 191, 126, 175, 112, 215, 205, 117, 247, 176, 220, 112, 57, 16, 62, 45, 10, 101, 83, 111, 58, 232, 249,
  225, 30, 22, 16, 94, 229, 210, 82, 100, 192, 138, 139, 105, 3, 245, 15, 168, 253, 36, 252, 37, 141, 126, 253,
  35, 233, 132, 99, 16, 117, 90, 165, 36, 100, 100, 242, 148, 177, 213, 214, 113, 156, 203, 50, 219, 47, 44, 229,
  229, 156, 188, 179, 151, 150, 113, 135, 121, 74, 247, 184, 224, 114, 121, 228, 243, 207, 60, 239, 156, 166, 231, 59,
  134, 109, 247, 206, 252, 243, 203, 55, 41, 179, 140, 172, 231, 58, 166, 229, 155, 118, 110, 0, 224, 105, 182, 131,
  65, 160, 208, 101, 180, 220, 114, 54, 25, 198, 115, 170, 224, 51, 214, 246, 192, 131, 181, 235, 139, 75, 125, 117,
  145, 21, 22, 211, 97, 42, 140, 182, 89, 218, 239, 107, 219, 54, 206, 118, 216, 94, 247, 190, 51, 123, 227, 25,
  215, 89, 113, 192, 64
]

def stream1Decoded : List Nat := [
  0, 1, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 10, 0, 5, 12, 5, 13, 5, 15, 5, 16,
  5, 10, 10, 10, 10, 10, 11, 0, 1, 5, 3, 0, 5, 5, 3, 0, 5, 5, 0, 10, 0, 5, 9, 5,
  0, 19, 10, 0, 9, 2, 5, 9, 5, 0, 0, 9, 2, 5, 9, 5, 0, 0, 5, 9, 5, 0, 6, 9,
  0, 2, 2, 2, 1, 8, 11, 9, 11, 13, 10, 10, 0, 11, 0, 12, 0, 14, 8, 15, 8, 16, 8, 1,
  8, 8, 8, 9, 1, 2, 2, 2, 0, 1, 5, 10, 5, 5, 3, 6, 10, 24, 24, 6, 10, 5, 0, 1,
  10, 2, 2, 2, 2, 1, 2, 10, 9, 10, 19, 22, 18, 0, 20, 10, 21, 10, 23, 10, 22, 8, 0, 24,
  22, 0, 5, 8, 24, 22, 5, 25, 24, 8, 20, 6, 9, 25, 6, 7, 24, 7, 0, 5, 24, 5, 5, 8,
  8, 8, 8, 5, 9, 9, 0, 1, 6, 0, 8, 6, 1, 0, 25, 21, 1, 1, 10, 25, 1, 0, 0, 19,
  11, 8, 0, 27, 0, 8, 27, 27, 27, 9, 9, 5, 8, 5, 22, 5, 25, 5, 1, 17, 0, 8, 8, 5,
  20, 8, 5, 0, 8, 0, 27, 0, 8, 27, 27, 27, 9, 9, 1, 5, 8, 31, 19, 5, 7, 31, 28, 0,
  28, 7, 28, 28, 13, 28, 14, 28, 15, 28, 31, 14, 31, 15, 31, 0, 8, 20, 5, 8, 5, 19, 5, 6,
  28, 5, 6, 6, 28, 5, 6, 8, 8, 5, 20, 8, 5, 10, 0, 0, 0, 8, 0, 8, 20, 8, 8, 9,
  9, 0, 5, 8, 24, 22, 5, 25, 24, 25, 21, 1, 1, 0, 24, 25, 5, 26, 0, 5, 26, 5, 5, 26,
  26, 26, 25, 0, 5, 8, 24, 22, 5, 25, 24, 5, 9, 25, 5, 7, 24, 7, 0, 5, 24, 6, 8, 6,
  22, 6, 7, 6, 28, 6, 29, 7, 28, 5, 29, 10, 5, 6, 5, 6, 0, 7, 28, 10, 7, 5, 5, 24,
  5, 0, 8, 8, 8, 8, 6, 9, 9, 1, 0, 1, 1, 1, 0, 24, 25, 5, 8, 5, 22, 5, 5, 5,
  6, 5, 5, 5, 6, 5, 6, 0, 6, 6, 6, 5, 1, 5, 25, 6, 0, 6, 25, 6, 6, 13, 6, 31,
  30, 7, 25, 30, 30, 7, 5, 0, 6, 6, 30, 30, 28, 6, 28, 28, 28, 31, 28, 29, 28, 30, 29, 28,
  5, 5, 5, 0, 26, 0, 6, 9, 5, 8, 5, 5, 6, 6, 9, 5, 5, 6, 27, 5, 27, 0, 14, 0,
  1, 10, 27, 11, 0, 1, 31, 23, 5, 8, 5, 20, 31, 9, 5, 5, 29, 2, 5, 7, 2, 7, 0, 5,
  9, 26, 5, 10, 27, 11, 7, 6, 11, 6, 10, 6, 2, 6, 5, 11, 6, 5, 6, 5, 5, 5, 1, 6,
  11, 2, 6, 6, 5, 5, 0, 1, 12, 2, 1, 6, 25, 5, 7, 26, 5, 5, 7, 5, 6, 26, 26, 0,
  14, 0, 1, 5, 9, 26, 5, 10, 27, 11, 0, 1, 27, 10, 0, 1, 1, 31, 23, 8, 20, 31, 9, 5,
  8, 31, 31, 5, 6, 9, 5, 8, 6, 6, 9, 5, 5, 6, 6, 31, 6, 5, 6, 5, 0, 5, 5, 6,
  5, 14, 0, 15, 9, 11, 12, 26, 12, 11, 12, 11, 12, 10, 11, 11, 11, 5, 0, 5, 10, 5, 5, 13,
  5, 5, 5, 5, 0, 1, 0, 5, 8, 8, 8, 5, 0, 8, 8, 8, 8, 9, 9, 5, 0, 8, 5, 0,
  5, 8, 5, 5, 6, 6, 9, 5, 5, 6, 27, 5, 10, 0, 27, 0, 10, 27, 11, 0, 1, 31, 9, 5,
  0, 29, 11, 5, 19, 11, 6, 27, 19, 6, 27, 10, 5, 0, 0, 30, 10, 30, 30, 31, 30, 30, 6, 9,
  5, 5, 6, 6, 9, 5, 5, 6, 5, 5, 30, 5, 5, 0, 29, 1, 2, 2, 2, 0, 1, 5, 2, 6,
  0, 7, 2, 2, 2, 6, 6, 6, 6, 7, 7, 0, 28, 6, 7, 7, 7, 0, 28, 28, 28, 28, 5, 28,
  5, 5, 5, 2, 2, 5, 3, 0, 5, 9, 5, 5, 8, 6, 9, 13, 5, 6, 0, 1, 28, 9, 29, 8,
  29, 29, 28, 6, 9, 29, 29, 6, 6, 0, 10, 10, 6, 10, 29, 10, 11, 11, 6, 11, 29, 11, 11, 11,
  28, 0, 1, 2, 1, 12, 10, 13, 10, 14, 0, 15, 11, 16, 11, 17, 0, 10, 8, 5, 9, 10, 10, 5,
  11, 18, 1, 1, 1, 2, 0, 1, 2, 1, 6, 8, 6, 19, 6, 12, 6, 13, 6, 14, 6, 15, 6, 16,
  6, 17, 6, 7, 25, 10, 9, 10, 10, 7, 11, 18, 23, 0, 6, 8, 10, 10, 6, 0, 6, 8, 20, 6,
  6, 11, 11, 6, 0, 5, 9, 5, 5, 8, 6, 9, 13, 5, 6, 5, 0, 5, 25, 5, 5, 13, 5, 5,
  10, 5, 11, 5, 12, 25, 25, 24, 25, 0, 1, 29, 0, 5, 10, 29, 5, 13, 5, 30, 5, 30, 30, 31,
  30, 30, 6, 9, 6, 8, 6, 6, 6, 15, 6, 6, 30, 10, 10, 7, 6, 6, 10, 7, 0, 6, 10, 0,
  1, 28, 7, 28, 28, 5, 28, 29, 5, 13, 5, 10, 10, 14, 28, 5, 28, 28, 10, 5, 28, 0, 1, 2,
  1, 1, 1, 2, 5, 6, 27, 5, 5, 6, 5, 5, 31, 14, 0, 14, 30, 0, 5, 0, 6, 5, 7, 6,
  30, 7, 13, 7, 28, 7, 28, 28, 28, 31, 28, 29, 5, 14, 28, 29, 5, 6, 6, 5, 5, 6, 5, 5,
  0, 0, 1, 2, 1, 1, 1, 2, 17, 0, 10, 11, 12, 25, 12, 0, 5, 10, 6, 10, 12, 5, 13, 13,
  13, 5, 5, 5, 6, 14, 0, 14, 12, 5, 0, 15, 5, 14, 15, 12, 15, 12, 16, 15, 14, 16, 12, 16,
  12, 6, 10, 5, 28, 11, 5, 5, 16, 13, 11, 16, 7, 10, 15, 15, 7, 16, 10, 16, 29, 6, 30, 7,
  6, 15, 7, 16, 17, 29, 31, 30, 17, 31, 17, 31, 17, 29, 31, 30, 31, 17, 28, 29, 6, 6, 0, 28,
  30, 7, 7, 28, 28, 28, 13, 5, 12, 5, 10, 10, 11, 11, 5, 14, 14, 0, 17, 0, 12, 10, 12, 12,
  12, 10, 12, 29, 10, 30, 10, 10, 10, 5, 29, 6, 30, 5, 6, 5, 29, 6, 30, 5, 6, 17, 0, 29,
  17, 30, 17, 0, 0, 1, 10, 24, 11, 24, 11, 11, 5, 24, 5, 5, 5, 0, 6, 10, 10, 11, 11, 6,
  0, 1, 2, 1, 6, 11, 6, 10, 6, 2, 6, 1, 5, 24, 5, 5, 6, 11, 5, 0, 6, 10, 6, 6,
  24, 6, 1, 12, 2, 1, 2, 0, 1, 2, 1, 2, 10, 1, 31, 23, 8, 20, 31, 9, 14, 0, 15, 9,
  1, 5, 8, 6, 9, 5, 5, 6, 5, 5, 15, 5, 5, 30, 5, 5, 7, 2, 8, 8, 9, 9, 6, 8,
  24, 22, 6, 6, 24, 6, 6, 24, 6, 24, 7, 24, 5, 25, 24, 1, 2, 0, 1, 7, 17, 7, 7, 14,
  7, 7, 7, 10, 7, 3, 7, 3, 11, 3, 12, 3, 13, 3, 15, 3, 16, 3, 0, 3, 0, 5, 0, 10,
  3, 11, 0, 12, 3, 0, 1, 7, 0, 10, 3, 11, 3, 6, 3, 6, 6, 7, 11, 11, 11, 11, 6, 6,
  11, 11, 6, 12, 0, 0, 1, 5, 10, 13, 6, 10, 13, 7, 11, 13, 28, 11, 13, 29, 12, 13, 5, 5,
  14, 30, 5, 14, 6, 6, 30, 6, 6, 7, 30, 6, 7, 6, 6, 15, 31, 6, 15, 28, 28, 29, 28, 28,
  30, 28, 28, 31, 28, 28, 16, 28, 28, 29, 6, 28, 28, 29, 30, 0, 17, 28, 30, 28, 28, 30, 17, 17,
  31, 0, 31, 17, 31, 5, 5, 31, 31, 5, 31, 6, 6, 6, 6, 6, 6, 31, 31, 6, 28, 28, 31, 6,
  6, 6, 6, 31, 28, 30, 17, 17, 31, 29, 31, 29, 29, 30, 28, 28, 29, 31, 0, 31, 31, 31, 30, 28,
  6, 6, 30, 12, 28, 30, 5, 31, 10, 5, 31, 31, 6, 30, 11, 6, 30, 12, 12, 31, 0, 1, 2, 2,
  2, 1, 19, 14, 5, 14, 14, 5, 20, 5, 6, 7, 12, 6, 6, 7, 6, 6, 3, 0, 7, 0, 3, 7,
  7, 0, 3, 7, 3, 0, 3, 0, 3, 0, 3, 0, 18, 12, 18, 10, 3, 11, 0, 5, 0, 7, 9, 18,
  3, 6, 6, 6, 7, 12, 12, 12, 9, 10, 0, 11, 0, 12, 0, 13, 0, 13, 13, 15, 0, 16, 0, 21,
  9, 14, 21, 1, 21, 17, 21, 21, 21, 18, 19, 10, 19, 11, 19, 12, 19, 19, 19, 20, 0, 2, 2, 2,
  1, 22, 23, 0, 25, 25, 25, 5, 23, 5, 0, 12, 23, 14, 25, 1, 26, 0, 24, 0, 3, 0, 3, 0,
  27, 0, 21, 5, 23, 21, 21, 5, 10, 26, 26, 26, 11, 25, 1, 13, 27, 13, 13, 21, 14, 0, 15, 0,
  16, 0, 17, 0, 1, 5, 27, 6, 3, 5, 6, 10, 6, 11, 5, 12, 27, 24, 24, 5, 27, 27, 5, 0,
  27, 5, 10, 0, 1, 6, 21, 7, 24, 6, 6, 7, 10, 6, 10, 0, 5, 0, 11, 0, 12, 3, 1, 5,
  23, 6, 0, 23, 6, 5, 23, 5, 5, 5, 22, 5, 5, 10, 5, 11, 23, 23, 5, 0, 23, 5, 1, 2,
  2, 2, 0, 5, 13, 6, 13, 6, 6, 7, 6, 5, 7, 5, 7, 28, 7, 7, 7, 30, 24, 29, 6, 31,
  30, 31, 31, 7, 31, 7, 14, 31, 28, 7, 31, 31, 28, 7, 31, 31, 28, 7, 31, 31, 28, 7, 31, 30,
  30, 28, 28, 7, 7, 29, 29, 29, 0, 16, 0, 17, 5, 17, 17, 5, 17, 17, 17, 17, 15, 31, 31, 6,
  10, 17, 31, 15, 0, 10, 10, 15, 15, 31, 15, 17, 17, 17, 10, 10, 17, 6, 10, 31, 30, 31, 6, 31,
  31, 31, 13, 6, 10, 17, 10, 10, 15, 10, 10, 16, 0, 0, 16, 0, 3, 14, 3, 0, 3, 0, 3, 0,
  3, 0, 31, 10, 3, 15, 0, 17, 0, 14, 0, 31, 30, 31, 31, 13, 6, 16, 0, 10, 28, 11, 29, 12,
  30, 0, 1, 28, 10, 29, 11, 30, 12, 7, 15, 13, 13, 7, 5, 0, 11, 0, 12, 3, 14, 0, 7, 11,
  0, 31, 10, 31, 10, 28, 10, 29, 28, 12, 29, 12, 31, 12, 31, 31, 14, 14, 0, 29, 29, 29, 29, 30,
  31, 29, 29, 30, 30, 31, 13, 13, 7, 16, 16, 0, 6
]

def stream1Padding : List Bool := [
  false, false, false, false, false
]

theorem stream1_exact :
    decode stream1Counts stream1Symbols 1861 (dataBits stream1Payload) =
      some (stream1Decoded, stream1Padding) := by decide

theorem stream1_lengths :
    stream1Decoded.length = 1861 ∧
    stream1Counts.length = 8 ∧
    stream1Symbols.length = 31 ∧
    stream1Payload.length = 1037 ∧
    stream1Padding.length = 5 := by decide

def stream2Counts : List Nat := [
  0, 1, 1, 3, 1, 9, 8, 26, 23, 58
]

def stream2Symbols : List Nat := [
  0, 2, 1, 4, 6, 14, 3, 5, 8, 10, 12, 16, 30, 32, 128, 7, 18, 22, 26, 28, 48, 64, 160, 9,
  11, 17, 20, 24, 25, 31, 34, 36, 44, 47, 54, 72, 80, 96, 114, 132, 142, 144, 176, 183, 192, 208, 210, 240,
  252, 15, 19, 23, 27, 33, 35, 53, 56, 66, 68, 84, 127, 130, 134, 152, 158, 179, 180, 184, 193, 194, 198, 233,
  13, 37, 42, 45, 46, 50, 61, 63, 75, 76, 78, 82, 94, 97, 100, 102, 109, 112, 119, 129, 136, 137, 138, 143,
  154, 155, 156, 159, 164, 166, 169, 170, 172, 175, 181, 182, 190, 199, 200, 204, 206, 211, 214, 217, 218, 223, 228, 234,
  237, 238, 239, 241, 244, 246, 248, 250, 254, 255
]

def stream2Payload : List Nat := [
  227, 159, 242, 205, 0, 10, 178, 181, 119, 244, 48, 238, 93, 111, 255, 207, 71, 211, 153, 93, 23, 233, 68, 102,
  96, 237, 54, 24, 206, 253, 91, 12, 115, 190, 54, 142, 126, 31, 169, 244, 141, 128, 0, 79, 242, 230, 121, 185,
  133, 165, 19, 229, 231, 7, 194, 140, 32, 9, 242, 186, 201, 42, 75, 95, 176, 209, 36, 149, 205, 163, 221, 188,
  175, 248, 47, 71, 171, 200, 253, 169, 219, 240, 189, 209, 247, 218, 199, 120, 87, 53, 39, 251, 63, 85, 46, 111,
  200, 206, 240, 174, 110, 89, 169, 140, 98, 19, 202, 170, 226, 252, 146, 214, 95, 20, 223, 179, 42, 21, 205, 61,
  37, 31, 228, 217, 94, 117, 196, 225, 90, 159, 247, 106, 71, 215, 143, 33, 84, 169, 212, 73, 202, 18, 232, 171,
  155, 224, 143, 39, 244, 159, 251, 159, 142, 110, 146, 168, 223, 120, 43, 155, 137, 24, 247, 223, 150, 120, 193, 173,
  204, 174, 0, 110, 105, 133, 88, 122, 139, 237, 153, 143, 121, 9, 240, 47, 11, 98, 197, 174, 254, 91, 53, 182,
  199, 11, 156, 141, 131, 19, 83, 255, 53, 190, 4, 220, 79, 2, 233, 28, 169, 234, 99, 194, 216, 61, 62, 220,
  221, 214, 30, 21, 50, 130, 185, 182, 165, 196, 241, 158, 87, 143, 7, 141, 114, 206, 75, 239, 76, 186, 235, 129,
  119, 221, 88, 24, 216, 244, 176, 69, 109, 99, 96, 193, 163, 245, 204, 70, 27, 0, 202, 143, 206, 1, 74, 247,
  97, 89, 20, 72, 175, 71, 248, 204, 95, 204, 232, 47, 170, 241, 150, 8, 17, 109, 71, 205, 55, 221, 53, 133,
  149, 9, 232, 166, 174, 165, 69, 22, 209, 181, 172, 140, 98, 116, 24, 200, 165, 10, 3, 35, 59, 150, 112, 53,
  155, 239, 13, 194, 248, 241, 53, 248, 57, 103, 131, 68, 179, 196, 214, 31, 211, 247, 167, 139, 152, 49, 215, 61,
  126, 128, 227, 128, 26, 21, 133, 50, 74, 130, 184, 43, 175, 161, 230, 0, 188, 227, 153, 136, 85, 134, 106, 89,
  203, 87, 87, 68, 120, 100, 168, 0, 211, 182, 223, 110, 100, 135, 51, 227, 217, 154, 221, 51, 79, 23, 207, 48,
  241, 146, 142, 4, 169, 49, 46, 189, 41, 39, 131, 76, 91, 34, 120, 162, 154, 164, 23, 53, 204, 110, 170, 239,
  231, 215, 95, 174, 18, 219, 221, 74, 82, 150, 220, 164, 210, 219, 145, 164, 23, 62, 198, 72, 181, 39, 120, 138,
  41, 170, 84, 5, 204, 93, 117, 28, 40, 201, 120, 5, 144, 47, 29, 198, 47, 94, 19, 228, 232, 120, 169, 210,
  50, 177, 69, 207, 20, 185, 236, 35, 138, 110, 57, 136, 180, 71, 115, 55, 166, 29, 99, 98, 141, 201, 187, 51,
  45, 95, 31, 87, 232, 205, 185, 246, 68, 92, 215, 55, 125, 93, 71, 35, 191, 216, 212, 137, 119, 163, 214, 45,
  252, 115, 122, 122, 11, 83, 107, 202, 81, 118, 129, 126, 61, 17, 247, 38, 167, 179, 53, 94, 212, 210, 247, 38,
  173, 242, 111, 51, 105, 117, 151, 87, 207, 191, 188, 209, 189, 160, 219, 59, 15, 238, 183, 50, 221, 69, 69, 53,
  75, 9, 15, 219, 91, 58, 115, 128, 1, 212, 46, 107, 155, 117, 107, 131, 192, 159, 117, 74, 91, 114, 96
]

def stream2Decoded : List Nat := [
  210, 5, 218, 11, 0, 0, 0, 0, 0, 0, 12, 160, 1, 16, 18, 24, 26, 132, 128, 32, 255, 27, 2, 0,
  182, 9, 16, 8, 18, 10, 2, 0, 6, 9, 22, 152, 1, 26, 6, 17, 234, 1, 26, 6, 23, 166, 1, 6,
  27, 26, 190, 4, 31, 0, 72, 0, 0, 0, 0, 0, 0, 2, 4, 170, 9, 63, 9, 0, 32, 0, 8, 5,
  160, 23, 0, 0, 159, 2, 0, 26, 0, 0, 0, 0, 2, 4, 160, 4, 2, 64, 14, 10, 0, 32, 4, 130,
  1, 6, 14, 2, 2, 2, 128, 1, 25, 180, 7, 2, 18, 194, 7, 6, 102, 240, 4, 152, 5, 1, 214, 7,
  35, 155, 1, 30, 4, 4, 6, 2, 128, 1, 10, 0, 250, 5, 68, 2, 2, 19, 169, 1, 4, 4, 6, 2,
  128, 1, 252, 3, 10, 6, 48, 0, 2, 0, 2, 4, 14, 12, 16, 6, 18, 14, 2, 2, 47, 2, 164, 3,
  237, 1, 2, 8, 2, 128, 1, 5, 10, 0, 8, 248, 3, 160, 4, 5, 2, 208, 4, 0, 0, 16, 2, 5,
  238, 1, 10, 0, 4, 54, 6, 42, 2, 12, 2, 10, 36, 2, 2, 4, 0, 8, 2, 2, 35, 2, 128, 1,
  156, 6, 45, 228, 5, 246, 5, 210, 3, 53, 2, 12, 0, 176, 4, 6, 0, 16, 3, 208, 2, 0, 48, 176,
  4, 252, 5, 6, 22, 47, 15, 16, 6, 0, 0, 0, 1, 19, 0, 26, 2, 30, 0, 100, 2, 204, 3, 1,
  0, 154, 2, 0, 2, 4, 22, 2, 198, 1, 28, 28, 54, 4, 50, 1, 1, 32, 32, 6, 192, 4, 0, 240,
  1, 22, 28, 1, 10, 254, 1, 32, 194, 2, 1, 208, 4, 6, 0, 2, 53, 0, 252, 2, 4, 12, 1, 0,
  198, 1, 22, 97, 158, 3, 180, 1, 0, 4, 6, 2, 10, 14, 6, 0, 16, 3, 96, 14, 208, 4, 6, 20,
  0, 16, 48, 22, 13, 128, 2, 17, 2, 2, 211, 2, 1, 2, 127, 2, 183, 2, 193, 4, 2, 30, 0, 0,
  48, 1, 0, 94, 22, 6, 16, 1, 30, 1, 22, 22, 25, 199, 3, 0, 6, 26, 30, 0, 0, 0, 160, 2,
  0, 223, 6, 0, 0, 2, 14, 7, 130, 2, 30, 6, 8, 14, 0, 16, 25, 239, 9, 2, 241, 5, 2, 0,
  0, 18, 2, 16, 48, 0, 30, 0, 2, 0, 0, 2, 0, 32, 12, 0, 172, 3, 206, 3, 30, 0, 30, 12,
  0, 2, 4, 8, 10, 12, 66, 12, 0, 8, 32, 8, 96, 47, 2, 0, 48, 0, 2, 4, 2, 0, 0, 48,
  0, 6, 10, 2, 0, 2, 6, 0, 0, 64, 1, 4, 4, 0, 30, 183, 1, 30, 176, 4, 6, 1, 192, 4,
  48, 28, 1, 18, 6, 0, 252, 5, 6, 0, 25, 0, 30, 233, 1, 30, 0, 244, 4, 184, 5, 6, 128, 1,
  0, 0, 48, 16, 5, 16, 78, 0, 4, 0, 4, 0, 0, 0, 0, 0, 24, 16, 0, 0, 10, 14, 2, 2,
  8, 0, 16, 6, 0, 16, 16, 33, 61, 0, 0, 0, 2, 75, 0, 15, 28, 0, 2, 16, 0, 0, 11, 2,
  2, 17, 2, 44, 44, 25, 0, 4, 6, 1, 2, 2, 8, 0, 0, 0, 0, 34, 32, 32, 137, 3, 2, 2,
  0, 4, 0, 20, 6, 129, 3, 32, 34, 0, 34, 28, 175, 3, 0, 4, 6, 64, 8, 183, 2, 2, 10, 0,
  28, 2, 127, 10, 2, 2, 2, 4, 6, 0, 34, 0, 2, 80, 0, 2, 4, 6, 8, 10, 12, 14, 0, 0,
  128, 1, 128, 1, 0, 142, 2, 16, 18, 20, 16, 16, 112, 0, 0, 14, 114, 142, 2, 2, 14, 14, 14, 114,
  14, 14, 1, 14, 114, 14, 0, 31, 0, 0, 128, 4, 72, 64, 6, 32, 2, 2, 4, 4, 6, 6, 8, 10,
  12, 14, 8, 0, 0, 128, 1, 0, 128, 128, 8, 192, 2, 0, 64, 7, 0, 0, 0, 2, 64, 0, 0, 7,
  0, 179, 1, 0, 7, 7, 0, 2, 4, 64, 33, 233, 10, 31, 0, 160, 1, 0, 8, 128, 4, 6, 10, 4,
  0, 119, 2, 0, 208, 3, 210, 3, 0, 6, 32, 0, 2, 0, 179, 11, 56, 0, 0, 84, 0, 72, 8, 132,
  3, 134, 3, 2, 44, 37, 44, 181, 11, 128, 4, 80, 0, 2, 0, 128, 1, 128, 1, 193, 2, 128, 8, 240,
  4, 4, 200, 1, 10, 0, 2, 2, 184, 6, 109, 0, 32, 217, 11, 56, 24, 2, 36, 96, 46, 2, 6, 128,
  24, 0, 18, 6, 82, 0, 4, 132, 3, 10, 134, 3, 12, 136, 3, 14, 138, 3, 16, 4, 64, 144, 1, 1,
  31, 84, 2, 68, 76, 18, 144, 1, 6, 144, 24, 1, 80, 72, 4, 143, 1, 15, 32, 36, 2, 8, 10, 12,
  14, 26, 0, 6, 4, 158, 2, 80, 34, 5, 0, 0, 0, 0, 0, 0, 0, 66, 0, 128, 1, 128, 1, 142,
  2, 54, 0, 0, 4, 6, 0, 2, 4, 142, 2, 14, 14, 114, 14, 1, 0
]

def stream2Padding : List Bool := [
  false, false
]

theorem stream2_exact :
    decode stream2Counts stream2Symbols 881 (dataBits stream2Payload) =
      some (stream2Decoded, stream2Padding) := by decide

theorem stream2_lengths :
    stream2Decoded.length = 881 ∧
    stream2Counts.length = 10 ∧
    stream2Symbols.length = 130 ∧
    stream2Payload.length = 575 ∧
    stream2Padding.length = 2 := by decide

#print axioms symbol_consumes
#print axioms stream0_exact
#print axioms stream0_lengths
#print axioms stream1_exact
#print axioms stream1_lengths
#print axioms stream2_exact
#print axioms stream2_lengths

end YukonR50.Huffman

end R50Bundle_HuffmanFacts


section R50Bundle_RecordFacts

/-! Pure normalization of the frozen Huffman streams and exact reconstruction
of the original #809 guest instruction words. Native loop simulation remains
an independent obligation; none of these facts constitutes a full certificate.
-/
namespace YukonR50.Records
open YukonR50.Huffman

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

structure Record where
  op : Nat
  rd : Nat
  rs1 : Nat
  rs2 : Nat
  imm : Nat
  deriving DecidableEq

def field (present : Bool) (input : List Nat) : Option (Nat × List Nat) :=
  if present then match input with
    | [] => none
    | x :: xs => some (x, xs)
  else some (0, input)

def uleb : Nat → List Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, _, _, _ => none
  | fuel + 1, input, acc, shift =>
      match input with
      | [] => none
      | x :: xs =>
          let next := acc ||| ((x % 128) <<< shift)
          if x < 128 then some (next, xs)
          else uleb fuel xs next (shift + 7)

def unzig32 (z scale : Nat) : Nat :=
  ((if z % 2 = 0 then z / 2 else 2 ^ 32 - (z / 2 + 1)) * 2 ^ scale) % 2 ^ 32

def normalize (descriptors : List Nat) :
    Nat → List Nat → List Nat → List Nat →
      Option (List Record × List Nat × List Nat × List Nat)
  | 0, ops, regs, imms => some ([], ops, regs, imms)
  | n + 1, ops, regs, imms => do
      let op :: remainingOps := ops | none
      let desc ← descriptors[op]?
      let (rd, regs) ← field (desc.testBit 0) regs
      let (rs1, regs) ← field (desc.testBit 1) regs
      let (rs2, regs) ← field (desc.testBit 2) regs
      let (imm, imms) ← if desc.testBit 3 then do
          let (z, remaining) ← uleb 5 imms 0 0
          pure (unzig32 z (desc / 16), remaining)
        else pure (0, imms)
      let (tail, ops', regs', imms') ← normalize descriptors n remainingOps regs imms
      pure (⟨op, rd, rs1, rs2, imm⟩ :: tail, ops', regs', imms')

def reencode (bases : List Nat) (r : Record) : Nat :=
  let base := bases[r.op]!
  let opcode := base % 128
  let d := r.rd <<< 7
  let a := r.rs1 <<< 15
  let b := r.rs2 <<< 20
  let i := r.imm
  if opcode = 51 then base ||| d ||| a ||| b
  else if opcode = 19 ∨ opcode = 3 ∨ opcode = 103 then
    base ||| d ||| a ||| ((i % 4096) <<< 20)
  else if opcode = 35 then
    base ||| a ||| b ||| ((i % 32) <<< 7) ||| (((i / 32) % 128) <<< 25)
  else if opcode = 99 then
    base ||| a ||| b ||| (((i / 4096) % 2) <<< 31) |||
      (((i / 2048) % 2) <<< 7) ||| (((i / 32) % 64) <<< 25) |||
      (((i / 2) % 16) <<< 8)
  else if opcode = 55 then base ||| d ||| ((i / 4096) <<< 12)
  else if opcode = 111 then
    base ||| d ||| (((i / 1048576) % 2) <<< 31) |||
      (((i / 4096) % 256) <<< 12) ||| (((i / 2048) % 2) <<< 20) |||
      (((i / 2) % 1024) <<< 21)
  else base

def bases : List Nat := [
  3, 19, 35, 51, 55, 99, 103, 111, 115, 4115, 4147, 4195, 8227, 12291, 12323, 12339, 16403, 20483, 20499, 20531,
  20579, 24579, 24595, 24627, 24675, 28691, 28723, 28771, 33554483, 33566771, 33574963, 33583155, 1073741875
]

def descriptors : List Nat := [
  11, 11, 14, 7, 201, 46, 11, 41, 0, 11, 7, 46, 46, 59, 62, 7, 11, 27, 11, 7,
  46, 43, 11, 7, 46, 11, 7, 46, 7, 7, 7, 7, 7
]

def guestWords : List Nat := [
  1514143855, 995098863, 1555, 1683, 1811, 1939, 2067, 2195, 330851, 328375, 67286531, 75675267, 100841347, 109230083, 1073751351, 2416248083, 1381651, 1427, 382730479, 67220099,
  38809635, 75608707, 38810659, 1049235, 1299, 115, 25473667, 4261582563, 78232611, 318767215, 109130883, 25473667, 4228030179, 490733679, 109130883, 25473667, 4228028643, 348127343, 25473667, 4228027619,
  109359875, 1203765359, 4278255891, 1126435, 302363651, 361619, 329363, 1299, 1427, 1555, 276227, 8664963, 17053699, 357564655, 4261676051, 4271142627, 77955, 16843027, 32871, 4526739,
  3310259, 4292150035, 7101491, 1560446227, 32871, 66835, 4144038163, 1126435, 111227939, 328851, 723347, 2323, 342531, 8731267, 17120131, 1116983, 1049619, 34278419, 29360239, 5509779,
  5966899, 801923, 88371299, 17085187, 275575395, 25965443, 237155, 9187971, 1241747, 1315859, 5506099, 67404947, 4242534511, 1988100335, 1049363, 40108643, 2017460463, 12583023, 224196195, 1308623087,
  1392509167, 4294739219, 2059403503, 4221562991, 3969904751, 112835619, 2098195, 2100627, 28579427, 1940883, 67404947, 5509779, 5964467, 179331, 1598030063, 134780003, 1311763, 1708691, 4233391331, 3940544623,
  2098195, 2100627, 28579427, 1940883, 67404947, 1065353455, 5509779, 5869491, 26194819, 25169427, 63147571, 29789747, 931587, 9320323, 15708195, 16757795, 1030179, 21266019, 6558355, 5866163,
  17715971, 6470691, 19813123, 40025123, 1311763, 1708691, 4199833827, 1049875, 880803951, 3797938287, 1049619, 21264483, 1315859, 67404947, 4284477551, 5509779, 5966899, 801923, 22870115, 1056964847,
  1140850927, 4284477551, 27014179, 1213111, 3347, 27439139, 8553107, 1903891, 4288506595, 499122287, 5509779, 5966899, 801923, 17085059, 106755683, 25965443, 67344995, 9187971, 6558483, 7013171,
  8598403, 42155523, 29593267, 97711203, 1234195, 1241875, 197731, 918419, 7694435, 1213075, 6042659, 4221562991, 1315859, 6554675, 67404947, 1669333231, 4200591471, 1551892719, 1589641455, 977273071,
  4183814255, 27014179, 6558355, 5964467, 176771, 1147703, 3314323, 5440179, 208931, 8586003, 4266880227, 704643311, 819859, 25166611, 40665907, 6718259, 1150903, 1568567, 3969939, 8326963,
  33719907, 4269998867, 4287565587, 16997891, 4070931, 30379571, 933507, 31404067, 6172707, 4294083219, 4255117423, 3347, 109359875, 1315475, 6460083, 126137091, 6455987, 191875, 202212451, 1050387,
  964690159, 4294804755, 1427, 591397103, 757651, 1315475, 21165155, 92585859, 1237651, 415239919, 105986083, 117519235, 100894307, 17085059, 106758755, 4294804755, 4294149523, 17142547, 6644531, 140587043,
  3510931, 1180471, 5440179, 176771, 503316719, 23450371, 107034659, 4294083347, 170595, 532676847, 134297091, 675283183, 4294738707, 1213111, 4002707, 7504563, 6467619, 1903891, 4183814255, 1811,
  796917999, 17085059, 6098019, 4294804755, 1427, 415236335, 23420291, 4091539567, 868221167, 377487599, 757651, 21263459, 25476995, 1340051, 39817139, 42251011, 6558387, 59028227, 6455987, 4166419,
  6456115, 176163, 8553107, 4266884323, 50333459, 59029379, 1213879, 4003347, 12944947, 46527587, 374019, 8750483, 25166483, 39125683, 5669555, 23253635, 4261581539, 536871151, 4259311727, 1340051,
  1311763, 3556936931, 4294181907, 1332243, 4228154515, 1049235, 3629390051, 3084906607, 1315475, 6460083, 126137091, 6455987, 191875, 1299, 101548131, 4294804755, 1427, 197132527, 92585859, 3146387,
  33558255, 4294083987, 112835619, 4294804243, 74038307, 23420291, 4228024035, 3340759151, 343811, 33521459, 4136723, 109359875, 6460083, 126137091, 6455987, 31621811, 189059, 950375, 77955, 151060755,
  32871, 3842048659, 787, 66435, 1114387, 7541523, 7537459, 4261664995, 135466515, 15987603, 235107, 5135891, 8265235, 29536291, 8553107, 4230145763, 3632431379, 4535, 2715807855, 8696451,
  42107571, 307971, 6457011, 32871, 75808259, 1318547, 63868595, 67416835, 7245491, 25166611, 40174899, 11437363, 40207795, 12486067, 29722035, 32871, 101792803, 341507, 8730243, 1811,
  374659, 8763395, 2195, 17044755, 50639491, 5571891, 591251, 897581295, 968884463, 125907075, 32871, 101792803, 6558483, 6914867, 210435, 8599171, 16987907, 33765251, 42153987, 50542723,
  35427219, 50640131, 7669043, 591251, 759907, 17044243, 6620467, 16777327, 1094976307, 50533139, 6677939, 4196397167, 8696451, 42107571, 307971, 6457011, 25166483, 39617203, 5669555, 10661923,
  11711523, 12761123, 1870995, 27013155, 32871, 25169555, 64291507, 5669555, 179971, 33521459, 4136723, 42251011, 6558515, 15926067, 31654707, 1377555, 209795, 10691107, 235107, 10690595,
  32871, 33807891, 4294839827, 64881331, 5669555, 15013171, 16956931, 11431475, 29538339, 32871, 101792803, 3911184623, 125907075, 1147575, 4035347, 6455987, 4286755459, 1183671, 1088423731, 25169683,
  33721443, 4294083347, 65209267, 7766963, 19127811, 4070931, 30379571, 14876339, 31338531, 1565367, 3347219, 6455987, 176771, 4242534511, 32871, 101792803, 3806327023, 125907075, 2195, 1287479,
  1426871, 3970579, 268828771, 328339, 12911411, 13807651, 25593491, 8553107, 4267895523, 8390419, 147291747, 659, 14845875, 13100131, 395155, 15173683, 13132899, 395283, 5571379, 5606963,
  524947, 17139379, 16057267, 231315, 17106995, 212611, 245507, 49510499, 50589795, 964739, 999299, 33090147, 33070691, 9353347, 9387907, 18868323, 31338531, 8586003, 12583023, 32387107,
  8618899, 9309715, 4208881379, 4173521635, 328339, 361747, 165267, 1513235, 4137676911, 2195, 12912179, 4286973459, 46496867, 343683, 8732419, 8717587, 963203, 996099, 4267873507, 9351811,
  9384707, 4234321635, 1050771, 18778915, 18811683, 4242534511, 32871, 17577219, 25965955, 4294280595, 9187971, 1241747, 170083, 328467, 361747, 198035, 32871, 135345187, 17142547, 6644531,
  140587043, 3470782703, 9187971, 1241747, 361235, 169059, 328467, 21189379, 7093283, 3487559919, 134297091, 142684291, 32871, 135345187, 111228963, 3391090927, 757651, 21263459, 25476995, 33556243,
  33863555, 3642749167, 1327763, 42251011, 6460083, 15893171, 31621811, 189059, 117519235, 1332243, 4228154515, 5509907, 7015475, 9188099, 1245971, 7091235, 8140835, 6044707, 801923, 142684291,
  32871, 1610643, 14934963, 42177427, 7693235, 7450659, 11645987, 12695587, 13745187, 49393699, 50443299, 33667107, 33668131, 659, 99603, 67110291, 67208723, 115, 32871, 141558675,
  67220739, 75609475, 83997443, 41120563, 8754579, 8770963, 58921747, 6677939, 1555, 32871, 47514291, 47526707, 47547315, 47562291, 47582899, 14844595, 14860083, 31654707, 7537459, 7552819,
  15926067, 15941555, 31329843, 32378419, 33426995, 17698355, 8265235, 59989651, 31354419, 141561619, 65951923, 65961523, 1607827, 7344019, 66621363, 32670387, 32686003, 7541523, 7557907, 32703283,
  59989907, 33426995, 7541523, 7557907, 32391091, 1106806963, 4294938259, 32439987, 1105071667, 1106251699, 8388499, 60694291, 31679283, 8279571, 32685875, 1106412851, 31670195, 1105397171, 1106642483, 32871,
  4278255891, 1126435, 461203, 268894867, 307703843, 33720851, 13111, 17175443, 7562035, 1270547, 111651, 16790403, 7452707, 25179011, 7453731, 33665059, 33666083, 33667107, 33668131, 18743,
  591379, 99603, 67110291, 659, 268436407, 168363155, 6402083, 115, 7537459, 33949203, 4271270115, 1299, 1427, 1555, 1050259, 33986195, 1939, 2067, 4291070611, 714499,
  3919573231, 18522147, 4291463827, 4281006307, 11120675, 12170275, 13219875, 34179475, 4215926499, 3536842863, 4278255891, 1126435, 330551, 2963, 19639, 269257875, 3928723, 170595, 2872851, 821011,
  4045402351, 1051923, 3091, 1946267683, 1946268707, 3475, 15031, 17535635, 5958323, 853267, 1903891, 820627, 3381653743, 30250643, 22472371, 1811, 1939, 44042259, 2195, 150995183,
  5083795, 5342003, 1621309475, 1622359075, 28709555, 6057011, 1936787, 23069331, 4200458979, 23069971, 3377459439, 269148947, 42734483, 7562035, 6631459, 341027, 659, 67110291, 67208723, 115,
  3621777647, 537625235, 327156499, 7070819, 105611923, 5411475, 5964467, 10661923, 11711523, 1805203, 432013971, 4066108131, 77955, 16843027, 3301961839, 29807251, 13030163, 1274643, 19071891, 208855139,
  74620515, 7735, 13239, 1610843027, 790291, 9637523, 4161427, 44015507, 32747555, 14923811, 1628323715, 66303011, 1636712323, 66304035, 1645100931, 66305059, 1653489539, 99856419, 3104531, 34475539,
  75727763, 4294872723, 4228813027, 168297571, 1218707, 5802163, 36210835, 1090029747, 159387631, 9637779, 66647347, 75499411, 49612083, 50300851, 14519, 1619560595, 18154803, 4286919427, 42934163, 32731059,
  14675891, 150995823, 18158691, 16057651, 4219798803, 4261941475, 67108975, 67634275, 14791715, 33665059, 33666083, 33667107, 33668131, 54530031, 99603, 497251, 558179, 149948179, 42934163, 14675891,
  71304047, 4261944035, 918803, 951699, 984595, 32871, 331283, 364179, 397075, 35099539, 7792307, 659, 67110291, 67208723, 141559571, 28677011, 1015911, 32845859, 29702179, 30751779,
  115, 409091, 8797827, 17186691, 49282995, 141559571, 8298131, 8314515, 60792595, 32435891, 8380179, 7767731, 4294445075, 196711
]

def records : List Record := [
  ⟨7, 0, 0, 0, 1444⟩,
  ⟨7, 1, 0, 0, 2996⟩,
  ⟨1, 12, 0, 0, 0⟩,
  ⟨1, 13, 0, 0, 0⟩,
  ⟨1, 14, 0, 0, 0⟩,
  ⟨1, 15, 0, 0, 0⟩,
  ⟨1, 16, 0, 0, 0⟩,
  ⟨1, 17, 0, 0, 0⟩,
  ⟨5, 0, 10, 0, 24⟩,
  ⟨4, 5, 0, 0, 327680⟩,
  ⟨13, 12, 5, 0, 64⟩,
  ⟨13, 13, 5, 0, 72⟩,
  ⟨13, 15, 5, 0, 96⟩,
  ⟨13, 16, 5, 0, 104⟩,
  ⟨4, 10, 0, 0, 1073750016⟩,
  ⟨1, 10, 10, 0, 4294965504⟩,
  ⟨9, 10, 10, 0, 1⟩,
  ⟨1, 11, 0, 0, 0⟩,
  ⟨7, 1, 0, 0, 2412⟩,
  ⟨13, 5, 3, 0, 64⟩,
  ⟨14, 0, 0, 5, 32⟩,
  ⟨13, 5, 3, 0, 72⟩,
  ⟨14, 0, 0, 5, 40⟩,
  ⟨1, 5, 0, 0, 1⟩,
  ⟨1, 10, 0, 0, 0⟩,
  ⟨8, 0, 0, 0, 0⟩,
  ⟨13, 5, 9, 0, 24⟩,
  ⟨11, 0, 5, 0, 4294967276⟩,
  ⟨14, 0, 19, 10, 88⟩,
  ⟨7, 0, 0, 0, 304⟩,
  ⟨13, 9, 2, 0, 104⟩,
  ⟨13, 5, 9, 0, 24⟩,
  ⟨11, 0, 5, 0, 4294967260⟩,
  ⟨7, 0, 0, 0, 468⟩,
  ⟨13, 9, 2, 0, 104⟩,
  ⟨13, 5, 9, 0, 24⟩,
  ⟨11, 0, 5, 0, 4294967248⟩,
  ⟨7, 0, 0, 0, 332⟩,
  ⟨13, 5, 9, 0, 24⟩,
  ⟨11, 0, 5, 0, 4294967240⟩,
  ⟨13, 6, 9, 0, 104⟩,
  ⟨7, 0, 0, 0, 1148⟩,
  ⟨1, 2, 2, 0, 4294967280⟩,
  ⟨14, 0, 2, 1, 0⟩,
  ⟨13, 8, 11, 0, 288⟩,
  ⟨1, 9, 11, 0, 0⟩,
  ⟨1, 13, 10, 0, 0⟩,
  ⟨1, 10, 0, 0, 0⟩,
  ⟨1, 11, 0, 0, 0⟩,
  ⟨1, 12, 0, 0, 0⟩,
  ⟨13, 14, 8, 0, 0⟩,
  ⟨13, 15, 8, 0, 8⟩,
  ⟨13, 16, 8, 0, 16⟩,
  ⟨7, 1, 0, 0, 2388⟩,
  ⟨1, 8, 8, 0, 4294967264⟩,
  ⟨27, 0, 8, 9, 4294967276⟩,
  ⟨13, 1, 2, 0, 0⟩,
  ⟨1, 2, 2, 0, 16⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨9, 5, 10, 0, 4⟩,
  ⟨3, 5, 5, 3, 0⟩,
  ⟨1, 6, 10, 0, 4294967293⟩,
  ⟨19, 24, 24, 6, 0⟩,
  ⟨1, 10, 5, 0, 1488⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨1, 10, 2, 0, 0⟩,
  ⟨1, 2, 2, 0, 4294967152⟩,
  ⟨14, 0, 2, 1, 0⟩,
  ⟨14, 0, 2, 10, 104⟩,
  ⟨1, 9, 10, 0, 0⟩,
  ⟨1, 19, 22, 0, 0⟩,
  ⟨1, 18, 0, 0, 0⟩,
  ⟨13, 20, 10, 0, 0⟩,
  ⟨13, 21, 10, 0, 8⟩,
  ⟨13, 23, 10, 0, 16⟩,
  ⟨4, 22, 0, 0, 1114112⟩,
  ⟨1, 8, 0, 0, 1⟩,
  ⟨1, 24, 22, 0, 32⟩,
  ⟨7, 0, 0, 0, 28⟩,
  ⟨9, 5, 8, 0, 5⟩,
  ⟨3, 24, 22, 5, 0⟩,
  ⟨13, 25, 24, 0, 0⟩,
  ⟨27, 0, 8, 20, 64⟩,
  ⟨13, 6, 9, 0, 16⟩,
  ⟨27, 0, 25, 6, 260⟩,
  ⟨13, 7, 24, 0, 24⟩,
  ⟨11, 0, 7, 0, 28⟩,
  ⟨13, 5, 24, 0, 8⟩,
  ⟨25, 5, 5, 0, 1⟩,
  ⟨9, 8, 8, 0, 1⟩,
  ⟨3, 8, 8, 5, 0⟩,
  ⟨1, 9, 9, 0, 64⟩,
  ⟨7, 0, 0, 0, 4294967244⟩,
  ⟨7, 1, 0, 0, 1896⟩,
  ⟨1, 6, 0, 0, 1⟩,
  ⟨5, 0, 8, 6, 36⟩,
  ⟨7, 1, 0, 0, 1924⟩,
  ⟨7, 0, 0, 0, 12⟩,
  ⟨27, 0, 25, 21, 204⟩,
  ⟨7, 1, 0, 0, 1248⟩,
  ⟨7, 1, 0, 0, 1328⟩,
  ⟨1, 10, 25, 0, 4294967295⟩,
  ⟨7, 1, 0, 0, 1964⟩,
  ⟨7, 0, 0, 0, 4294967224⟩,
  ⟨7, 0, 0, 0, 4294966984⟩,
  ⟨14, 0, 19, 11, 120⟩,
  ⟨1, 8, 0, 0, 2⟩,
  ⟨1, 27, 0, 0, 2⟩,
  ⟨11, 0, 8, 27, 12⟩,
  ⟨9, 27, 27, 0, 1⟩,
  ⟨1, 9, 9, 0, 64⟩,
  ⟨9, 5, 8, 0, 5⟩,
  ⟨3, 5, 22, 5, 0⟩,
  ⟨13, 25, 5, 0, 0⟩,
  ⟨7, 1, 0, 0, 1524⟩,
  ⟨11, 0, 17, 0, 136⟩,
  ⟨1, 8, 8, 0, 1⟩,
  ⟨9, 5, 20, 0, 1⟩,
  ⟨24, 0, 8, 5, 4294967256⟩,
  ⟨7, 0, 0, 0, 4294966956⟩,
  ⟨1, 8, 0, 0, 2⟩,
  ⟨1, 27, 0, 0, 2⟩,
  ⟨11, 0, 8, 27, 12⟩,
  ⟨9, 27, 27, 0, 1⟩,
  ⟨1, 9, 9, 0, 64⟩,
  ⟨7, 1, 0, 0, 1016⟩,
  ⟨9, 5, 8, 0, 5⟩,
  ⟨3, 31, 19, 5, 0⟩,
  ⟨13, 7, 31, 0, 24⟩,
  ⟨1, 28, 0, 0, 24⟩,
  ⟨28, 28, 7, 28, 0⟩,
  ⟨3, 28, 13, 28, 0⟩,
  ⟨13, 14, 28, 0, 0⟩,
  ⟨13, 15, 28, 0, 8⟩,
  ⟨14, 0, 31, 14, 0⟩,
  ⟨14, 0, 31, 15, 8⟩,
  ⟨14, 0, 31, 0, 16⟩,
  ⟨27, 0, 8, 20, 28⟩,
  ⟨9, 5, 8, 0, 6⟩,
  ⟨3, 5, 19, 5, 0⟩,
  ⟨17, 6, 28, 0, 16⟩,
  ⟨14, 0, 5, 6, 24⟩,
  ⟨17, 6, 28, 0, 18⟩,
  ⟨14, 0, 5, 6, 56⟩,
  ⟨1, 8, 8, 0, 1⟩,
  ⟨9, 5, 20, 0, 1⟩,
  ⟨24, 0, 8, 5, 4294967200⟩,
  ⟨1, 10, 0, 0, 1⟩,
  ⟨7, 0, 0, 0, 840⟩,
  ⟨7, 0, 0, 0, 4294966820⟩,
  ⟨1, 8, 0, 0, 1⟩,
  ⟨27, 0, 8, 20, 16⟩,
  ⟨9, 8, 8, 0, 1⟩,
  ⟨1, 9, 9, 0, 64⟩,
  ⟨7, 0, 0, 0, 4294967284⟩,
  ⟨9, 5, 8, 0, 5⟩,
  ⟨3, 24, 22, 5, 0⟩,
  ⟨13, 25, 24, 0, 0⟩,
  ⟨27, 0, 25, 21, 16⟩,
  ⟨7, 1, 0, 0, 1008⟩,
  ⟨7, 1, 0, 0, 1088⟩,
  ⟨7, 0, 0, 0, 4294967284⟩,
  ⟨14, 0, 24, 25, 8⟩,
  ⟨4, 5, 0, 0, 1212416⟩,
  ⟨1, 26, 0, 0, 0⟩,
  ⟨14, 0, 5, 26, 0⟩,
  ⟨1, 5, 5, 0, 8⟩,
  ⟨1, 26, 26, 0, 1⟩,
  ⟨24, 0, 26, 25, 4294967284⟩,
  ⟨7, 0, 0, 0, 476⟩,
  ⟨9, 5, 8, 0, 5⟩,
  ⟨3, 24, 22, 5, 0⟩,
  ⟨13, 25, 24, 0, 0⟩,
  ⟨13, 5, 9, 0, 16⟩,
  ⟨27, 0, 25, 5, 108⟩,
  ⟨13, 7, 24, 0, 24⟩,
  ⟨11, 0, 7, 0, 84⟩,
  ⟨13, 5, 24, 0, 8⟩,
  ⟨9, 6, 8, 0, 6⟩,
  ⟨3, 6, 22, 6, 0⟩,
  ⟨13, 7, 6, 0, 8⟩,
  ⟨13, 28, 6, 0, 40⟩,
  ⟨3, 29, 7, 28, 0⟩,
  ⟨27, 0, 5, 29, 72⟩,
  ⟨18, 10, 5, 0, 1⟩,
  ⟨25, 6, 5, 0, 1⟩,
  ⟨5, 0, 6, 0, 8⟩,
  ⟨1, 7, 28, 0, 0⟩,
  ⟨24, 0, 10, 7, 16⟩,
  ⟨1, 5, 5, 0, 1⟩,
  ⟨14, 0, 24, 5, 8⟩,
  ⟨7, 0, 0, 0, 4294967224⟩,
  ⟨9, 8, 8, 0, 1⟩,
  ⟨3, 8, 8, 6, 0⟩,
  ⟨1, 9, 9, 0, 64⟩,
  ⟨7, 1, 0, 0, 1592⟩,
  ⟨7, 0, 0, 0, 4294967204⟩,
  ⟨7, 1, 0, 0, 1480⟩,
  ⟨7, 1, 0, 0, 1516⟩,
  ⟨7, 1, 0, 0, 932⟩,
  ⟨7, 0, 0, 0, 4294967188⟩,
  ⟨14, 0, 24, 25, 8⟩,
  ⟨9, 5, 8, 0, 6⟩,
  ⟨3, 5, 22, 5, 0⟩,
  ⟨13, 5, 5, 0, 0⟩,
  ⟨4, 6, 0, 0, 1146880⟩,
  ⟨9, 5, 5, 0, 3⟩,
  ⟨3, 5, 6, 5, 0⟩,
  ⟨14, 0, 6, 0, 0⟩,
  ⟨1, 6, 6, 0, 8⟩,
  ⟨24, 0, 6, 5, 4294967288⟩,
  ⟨7, 1, 0, 0, 672⟩,
  ⟨1, 5, 25, 0, 0⟩,
  ⟨1, 6, 0, 0, 24⟩,
  ⟨28, 6, 25, 6, 0⟩,
  ⟨3, 6, 13, 6, 0⟩,
  ⟨4, 31, 0, 0, 1146880⟩,
  ⟨4, 30, 0, 0, 1564672⟩,
  ⟨9, 7, 25, 0, 3⟩,
  ⟨3, 30, 30, 7, 0⟩,
  ⟨5, 0, 5, 0, 44⟩,
  ⟨1, 6, 6, 0, 4294967272⟩,
  ⟨1, 30, 30, 0, 4294967288⟩,
  ⟨17, 28, 6, 0, 16⟩,
  ⟨9, 28, 28, 0, 3⟩,
  ⟨3, 28, 31, 28, 0⟩,
  ⟨13, 29, 28, 0, 0⟩,
  ⟨14, 0, 30, 29, 0⟩,
  ⟨14, 0, 28, 5, 0⟩,
  ⟨1, 5, 5, 0, 4294967295⟩,
  ⟨7, 0, 0, 0, 4294967256⟩,
  ⟨1, 26, 0, 0, 0⟩,
  ⟨13, 6, 9, 0, 104⟩,
  ⟨9, 5, 8, 0, 1⟩,
  ⟨10, 5, 5, 6, 0⟩,
  ⟨13, 6, 9, 0, 120⟩,
  ⟨3, 5, 5, 6, 0⟩,
  ⟨21, 27, 5, 0, 0⟩,
  ⟨5, 0, 27, 0, 200⟩,
  ⟨1, 14, 0, 0, 1⟩,
  ⟨7, 1, 0, 0, 920⟩,
  ⟨1, 10, 27, 0, 4294967295⟩,
  ⟨1, 11, 0, 0, 0⟩,
  ⟨7, 1, 0, 0, 564⟩,
  ⟨1, 31, 23, 0, 0⟩,
  ⟨9, 5, 8, 0, 1⟩,
  ⟨27, 0, 5, 20, 8⟩,
  ⟨13, 31, 9, 0, 88⟩,
  ⟨22, 5, 5, 0, 1⟩,
  ⟨7, 29, 0, 0, 396⟩,
  ⟨14, 0, 2, 5, 112⟩,
  ⟨13, 7, 2, 0, 112⟩,
  ⟨5, 0, 7, 0, 108⟩,
  ⟨13, 5, 9, 0, 16⟩,
  ⟨5, 0, 26, 5, 100⟩,
  ⟨1, 10, 27, 0, 4294967295⟩,
  ⟨1, 11, 7, 0, 4294967295⟩,
  ⟨9, 6, 11, 0, 16⟩,
  ⟨23, 6, 10, 6, 0⟩,
  ⟨14, 0, 2, 6, 128⟩,
  ⟨9, 5, 11, 0, 3⟩,
  ⟨4, 6, 0, 0, 1179648⟩,
  ⟨3, 5, 6, 5, 0⟩,
  ⟨13, 5, 5, 0, 0⟩,
  ⟨7, 1, 0, 0, 480⟩,
  ⟨17, 6, 11, 0, 22⟩,
  ⟨14, 0, 2, 6, 112⟩,
  ⟨1, 6, 5, 0, 4294967295⟩,
  ⟨11, 0, 5, 0, 20⟩,
  ⟨7, 1, 0, 0, 508⟩,
  ⟨13, 12, 2, 0, 128⟩,
  ⟨7, 1, 0, 0, 644⟩,
  ⟨1, 6, 25, 0, 4294967295⟩,
  ⟨4, 5, 0, 0, 1212416⟩,
  ⟨9, 7, 26, 0, 3⟩,
  ⟨3, 5, 5, 7, 0⟩,
  ⟨14, 0, 5, 6, 0⟩,
  ⟨1, 26, 26, 0, 1⟩,
  ⟨7, 0, 0, 0, 4294967188⟩,
  ⟨1, 14, 0, 0, 0⟩,
  ⟨7, 1, 0, 0, 760⟩,
  ⟨13, 5, 9, 0, 16⟩,
  ⟨5, 0, 26, 5, 24⟩,
  ⟨1, 10, 27, 0, 4294967295⟩,
  ⟨1, 11, 0, 0, 0⟩,
  ⟨7, 1, 0, 0, 396⟩,
  ⟨17, 27, 10, 0, 22⟩,
  ⟨7, 0, 0, 0, 4294967100⟩,
  ⟨7, 1, 0, 0, 828⟩,
  ⟨7, 1, 0, 0, 360⟩,
  ⟨1, 31, 23, 0, 0⟩,
  ⟨27, 0, 8, 20, 8⟩,
  ⟨13, 31, 9, 0, 24⟩,
  ⟨25, 5, 8, 0, 1⟩,
  ⟨28, 31, 31, 5, 0⟩,
  ⟨13, 6, 9, 0, 40⟩,
  ⟨10, 5, 8, 6, 0⟩,
  ⟨13, 6, 9, 0, 56⟩,
  ⟨3, 5, 5, 6, 0⟩,
  ⟨9, 6, 31, 0, 3⟩,
  ⟨3, 6, 5, 6, 0⟩,
  ⟨14, 0, 5, 0, 0⟩,
  ⟨1, 5, 5, 0, 8⟩,
  ⟨27, 0, 6, 5, 4294967288⟩,
  ⟨1, 14, 0, 0, 48⟩,
  ⟨13, 15, 9, 0, 56⟩,
  ⟨4, 11, 0, 0, 1212416⟩,
  ⟨9, 12, 26, 0, 3⟩,
  ⟨3, 12, 11, 12, 0⟩,
  ⟨27, 0, 11, 12, 40⟩,
  ⟨13, 10, 11, 0, 0⟩,
  ⟨1, 11, 11, 0, 8⟩,
  ⟨1, 5, 0, 0, 24⟩,
  ⟨28, 5, 10, 5, 0⟩,
  ⟨3, 5, 13, 5, 0⟩,
  ⟨17, 5, 5, 0, 22⟩,
  ⟨11, 0, 5, 0, 4294967268⟩,
  ⟨7, 1, 0, 0, 512⟩,
  ⟨7, 0, 0, 0, 4294967260⟩,
  ⟨25, 5, 8, 0, 1⟩,
  ⟨1, 8, 8, 0, 1⟩,
  ⟨5, 0, 5, 0, 4294966616⟩,
  ⟨1, 8, 8, 0, 4294967295⟩,
  ⟨18, 8, 8, 0, 1⟩,
  ⟨1, 9, 9, 0, 4294967232⟩,
  ⟨1, 5, 0, 0, 1⟩,
  ⟨11, 0, 8, 5, 4294966672⟩,
  ⟨7, 0, 0, 0, 4294966140⟩,
  ⟨9, 5, 8, 0, 1⟩,
  ⟨10, 5, 5, 6, 0⟩,
  ⟨13, 6, 9, 0, 120⟩,
  ⟨3, 5, 5, 6, 0⟩,
  ⟨21, 27, 5, 0, 0⟩,
  ⟨1, 10, 0, 0, 0⟩,
  ⟨5, 0, 27, 0, 96⟩,
  ⟨1, 10, 27, 0, 4294967295⟩,
  ⟨1, 11, 0, 0, 0⟩,
  ⟨7, 1, 0, 0, 188⟩,
  ⟨13, 31, 9, 0, 88⟩,
  ⟨1, 5, 0, 0, 3⟩,
  ⟨7, 29, 0, 0, 32⟩,
  ⟨1, 11, 5, 0, 4294967295⟩,
  ⟨14, 0, 19, 11, 120⟩,
  ⟨1, 6, 27, 0, 4294967295⟩,
  ⟨14, 0, 19, 6, 88⟩,
  ⟨17, 27, 10, 0, 22⟩,
  ⟨5, 0, 5, 0, 4294967244⟩,
  ⟨7, 0, 0, 0, 4294966384⟩,
  ⟨13, 30, 10, 0, 0⟩,
  ⟨26, 30, 30, 31, 0⟩,
  ⟨9, 30, 30, 0, 3⟩,
  ⟨13, 6, 9, 0, 104⟩,
  ⟨10, 5, 5, 6, 0⟩,
  ⟨13, 6, 9, 0, 120⟩,
  ⟨3, 5, 5, 6, 0⟩,
  ⟨3, 5, 5, 30, 0⟩,
  ⟨21, 5, 5, 0, 0⟩,
  ⟨6, 0, 29, 0, 0⟩,
  ⟨13, 1, 2, 0, 0⟩,
  ⟨1, 2, 2, 0, 144⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨1, 5, 2, 0, 4294966864⟩,
  ⟨1, 6, 0, 0, 0⟩,
  ⟨0, 7, 2, 0, 0⟩,
  ⟨1, 2, 2, 0, 1⟩,
  ⟨9, 6, 6, 0, 7⟩,
  ⟨3, 6, 6, 7, 0⟩,
  ⟨20, 0, 7, 0, 4294967280⟩,
  ⟨1, 28, 6, 0, 129⟩,
  ⟨25, 7, 7, 0, 15⟩,
  ⟨11, 0, 7, 0, 12⟩,
  ⟨18, 28, 28, 0, 4⟩,
  ⟨9, 28, 28, 0, 7⟩,
  ⟨14, 0, 5, 28, 0⟩,
  ⟨1, 5, 5, 0, 8⟩,
  ⟨24, 0, 5, 2, 4294967244⟩,
  ⟨1, 2, 5, 0, 4294966664⟩,
  ⟨4, 3, 0, 0, 4096⟩,
  ⟨7, 0, 0, 0, 4294965788⟩,
  ⟨13, 5, 9, 0, 8⟩,
  ⟨28, 5, 5, 8, 0⟩,
  ⟨13, 6, 9, 0, 0⟩,
  ⟨3, 13, 5, 6, 0⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨13, 28, 9, 0, 72⟩,
  ⟨9, 29, 8, 0, 1⟩,
  ⟨28, 29, 29, 28, 0⟩,
  ⟨13, 6, 9, 0, 64⟩,
  ⟨3, 29, 29, 6, 0⟩,
  ⟨1, 6, 0, 0, 24⟩,
  ⟨28, 10, 10, 6, 0⟩,
  ⟨3, 10, 29, 10, 0⟩,
  ⟨28, 11, 11, 6, 0⟩,
  ⟨3, 11, 29, 11, 0⟩,
  ⟨3, 11, 11, 28, 0⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨14, 0, 2, 1, 120⟩,
  ⟨13, 12, 10, 0, 0⟩,
  ⟨13, 13, 10, 0, 8⟩,
  ⟨1, 14, 0, 0, 0⟩,
  ⟨13, 15, 11, 0, 0⟩,
  ⟨13, 16, 11, 0, 8⟩,
  ⟨1, 17, 0, 0, 0⟩,
  ⟨9, 10, 8, 0, 16⟩,
  ⟨13, 5, 9, 0, 48⟩,
  ⟨3, 10, 10, 5, 0⟩,
  ⟨1, 11, 18, 0, 0⟩,
  ⟨7, 1, 0, 0, 856⟩,
  ⟨7, 1, 0, 0, 924⟩,
  ⟨13, 1, 2, 0, 120⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨14, 0, 2, 1, 120⟩,
  ⟨9, 6, 8, 0, 6⟩,
  ⟨3, 6, 19, 6, 0⟩,
  ⟨13, 12, 6, 0, 0⟩,
  ⟨13, 13, 6, 0, 8⟩,
  ⟨13, 14, 6, 0, 16⟩,
  ⟨13, 15, 6, 0, 32⟩,
  ⟨13, 16, 6, 0, 40⟩,
  ⟨13, 17, 6, 0, 48⟩,
  ⟨9, 7, 25, 0, 33⟩,
  ⟨13, 10, 9, 0, 48⟩,
  ⟨3, 10, 10, 7, 0⟩,
  ⟨1, 11, 18, 0, 0⟩,
  ⟨11, 0, 23, 0, 16⟩,
  ⟨9, 6, 8, 0, 16⟩,
  ⟨3, 10, 10, 6, 0⟩,
  ⟨7, 0, 0, 0, 16⟩,
  ⟨32, 6, 8, 20, 0⟩,
  ⟨9, 6, 6, 0, 48⟩,
  ⟨23, 11, 11, 6, 0⟩,
  ⟨7, 0, 0, 0, 4294967200⟩,
  ⟨13, 5, 9, 0, 8⟩,
  ⟨28, 5, 5, 8, 0⟩,
  ⟨13, 6, 9, 0, 0⟩,
  ⟨3, 13, 5, 6, 0⟩,
  ⟨1, 5, 0, 0, 24⟩,
  ⟨28, 5, 25, 5, 0⟩,
  ⟨3, 5, 13, 5, 0⟩,
  ⟨14, 0, 5, 10, 0⟩,
  ⟨14, 0, 5, 11, 8⟩,
  ⟨14, 0, 5, 12, 16⟩,
  ⟨1, 25, 25, 0, 1⟩,
  ⟨14, 0, 24, 25, 0⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨1, 29, 0, 0, 24⟩,
  ⟨28, 5, 10, 29, 0⟩,
  ⟨3, 5, 13, 5, 0⟩,
  ⟨13, 30, 5, 0, 0⟩,
  ⟨26, 30, 30, 31, 0⟩,
  ⟨9, 30, 30, 0, 3⟩,
  ⟨13, 6, 9, 0, 40⟩,
  ⟨10, 6, 8, 6, 0⟩,
  ⟨3, 6, 6, 15, 0⟩,
  ⟨3, 6, 6, 30, 0⟩,
  ⟨1, 10, 10, 0, 1⟩,
  ⟨13, 7, 6, 0, 0⟩,
  ⟨12, 0, 6, 10, 4⟩,
  ⟨11, 0, 7, 0, 12⟩,
  ⟨12, 0, 6, 10, 0⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨18, 28, 7, 0, 32⟩,
  ⟨1, 28, 28, 0, 4294967295⟩,
  ⟨28, 5, 28, 29, 0⟩,
  ⟨3, 5, 13, 5, 0⟩,
  ⟨10, 10, 10, 14, 0⟩,
  ⟨13, 28, 5, 0, 16⟩,
  ⟨23, 28, 28, 10, 0⟩,
  ⟨14, 0, 5, 28, 16⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨14, 0, 2, 1, 120⟩,
  ⟨7, 1, 0, 0, 4294966928⟩,
  ⟨13, 1, 2, 0, 120⟩,
  ⟨4, 5, 0, 0, 1146880⟩,
  ⟨9, 6, 27, 0, 3⟩,
  ⟨3, 5, 5, 6, 0⟩,
  ⟨13, 5, 5, 0, 4294967288⟩,
  ⟨4, 31, 0, 0, 1179648⟩,
  ⟨32, 14, 0, 14, 0⟩,
  ⟨1, 30, 0, 0, 24⟩,
  ⟨5, 0, 5, 0, 56⟩,
  ⟨1, 6, 5, 0, 4294967295⟩,
  ⟨28, 7, 6, 30, 0⟩,
  ⟨3, 7, 13, 7, 0⟩,
  ⟨17, 28, 7, 0, 18⟩,
  ⟨9, 28, 28, 0, 3⟩,
  ⟨3, 28, 31, 28, 0⟩,
  ⟨26, 29, 5, 14, 0⟩,
  ⟨14, 0, 28, 29, 0⟩,
  ⟨4, 5, 0, 0, 1564672⟩,
  ⟨9, 6, 6, 0, 3⟩,
  ⟨3, 5, 5, 6, 0⟩,
  ⟨13, 5, 5, 0, 0⟩,
  ⟨7, 0, 0, 0, 4294967244⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨14, 0, 2, 1, 120⟩,
  ⟨7, 1, 0, 0, 4294966828⟩,
  ⟨13, 1, 2, 0, 120⟩,
  ⟨1, 17, 0, 0, 0⟩,
  ⟨4, 10, 0, 0, 1286144⟩,
  ⟨4, 11, 0, 0, 1425408⟩,
  ⟨9, 12, 25, 0, 3⟩,
  ⟨5, 0, 12, 0, 256⟩,
  ⟨1, 5, 10, 0, 0⟩,
  ⟨3, 6, 10, 12, 0⟩,
  ⟨14, 0, 5, 13, 0⟩,
  ⟨1, 13, 13, 0, 24⟩,
  ⟨1, 5, 5, 0, 8⟩,
  ⟨24, 0, 5, 6, 4294967284⟩,
  ⟨1, 14, 0, 0, 8⟩,
  ⟨27, 0, 14, 12, 156⟩,
  ⟨1, 5, 0, 0, 0⟩,
  ⟨3, 15, 5, 14, 0⟩,
  ⟨24, 0, 15, 12, 8⟩,
  ⟨1, 15, 12, 0, 0⟩,
  ⟨3, 16, 15, 14, 0⟩,
  ⟨24, 0, 16, 12, 8⟩,
  ⟨1, 16, 12, 0, 0⟩,
  ⟨3, 6, 10, 5, 0⟩,
  ⟨3, 28, 11, 5, 0⟩,
  ⟨1, 5, 16, 0, 0⟩,
  ⟨3, 13, 11, 16, 0⟩,
  ⟨3, 7, 10, 15, 0⟩,
  ⟨1, 15, 7, 0, 0⟩,
  ⟨3, 16, 10, 16, 0⟩,
  ⟨13, 29, 6, 0, 0⟩,
  ⟨13, 30, 7, 0, 0⟩,
  ⟨27, 0, 6, 15, 48⟩,
  ⟨27, 0, 7, 16, 32⟩,
  ⟨13, 17, 29, 0, 0⟩,
  ⟨13, 31, 30, 0, 0⟩,
  ⟨24, 0, 17, 31, 20⟩,
  ⟨11, 0, 17, 31, 28⟩,
  ⟨13, 17, 29, 0, 8⟩,
  ⟨13, 31, 30, 0, 8⟩,
  ⟨24, 0, 31, 17, 16⟩,
  ⟨14, 0, 28, 29, 0⟩,
  ⟨1, 6, 6, 0, 8⟩,
  ⟨7, 0, 0, 0, 12⟩,
  ⟨14, 0, 28, 30, 0⟩,
  ⟨1, 7, 7, 0, 8⟩,
  ⟨1, 28, 28, 0, 8⟩,
  ⟨24, 0, 28, 13, 4294967228⟩,
  ⟨24, 0, 5, 12, 4294967172⟩,
  ⟨1, 5, 10, 0, 0⟩,
  ⟨1, 10, 11, 0, 0⟩,
  ⟨1, 11, 5, 0, 0⟩,
  ⟨9, 14, 14, 0, 1⟩,
  ⟨7, 0, 0, 0, 4294967144⟩,
  ⟨1, 17, 0, 0, 0⟩,
  ⟨3, 12, 10, 12, 0⟩,
  ⟨1, 12, 12, 0, 4294967288⟩,
  ⟨27, 0, 10, 12, 56⟩,
  ⟨13, 29, 10, 0, 0⟩,
  ⟨13, 30, 10, 0, 8⟩,
  ⟨1, 10, 10, 0, 8⟩,
  ⟨13, 5, 29, 0, 0⟩,
  ⟨13, 6, 30, 0, 0⟩,
  ⟨11, 0, 5, 6, 4294967272⟩,
  ⟨13, 5, 29, 0, 8⟩,
  ⟨13, 6, 30, 0, 8⟩,
  ⟨11, 0, 5, 6, 4294967260⟩,
  ⟨1, 17, 0, 0, 1⟩,
  ⟨2, 0, 29, 17, 22⟩,
  ⟨2, 0, 30, 17, 22⟩,
  ⟨7, 0, 0, 0, 4294967244⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨13, 10, 24, 0, 16⟩,
  ⟨13, 11, 24, 0, 24⟩,
  ⟨1, 11, 11, 0, 4294967295⟩,
  ⟨13, 5, 24, 0, 8⟩,
  ⟨25, 5, 5, 0, 1⟩,
  ⟨11, 0, 5, 0, 16⟩,
  ⟨1, 6, 10, 0, 0⟩,
  ⟨1, 10, 11, 0, 0⟩,
  ⟨1, 11, 6, 0, 0⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨14, 0, 2, 1, 136⟩,
  ⟨9, 6, 11, 0, 16⟩,
  ⟨23, 6, 10, 6, 0⟩,
  ⟨14, 0, 2, 6, 128⟩,
  ⟨7, 1, 0, 0, 4294966508⟩,
  ⟨13, 5, 24, 0, 8⟩,
  ⟨25, 5, 5, 0, 1⟩,
  ⟨1, 6, 11, 0, 0⟩,
  ⟨11, 0, 5, 0, 8⟩,
  ⟨1, 6, 10, 0, 0⟩,
  ⟨17, 6, 6, 0, 20⟩,
  ⟨14, 0, 24, 6, 24⟩,
  ⟨7, 1, 0, 0, 4294966524⟩,
  ⟨13, 12, 2, 0, 128⟩,
  ⟨13, 1, 2, 0, 136⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨14, 0, 2, 1, 136⟩,
  ⟨14, 0, 2, 10, 112⟩,
  ⟨7, 1, 0, 0, 4294966432⟩,
  ⟨1, 31, 23, 0, 0⟩,
  ⟨27, 0, 8, 20, 8⟩,
  ⟨13, 31, 9, 0, 24⟩,
  ⟨1, 14, 0, 0, 32⟩,
  ⟨13, 15, 9, 0, 32⟩,
  ⟨7, 1, 0, 0, 4294966672⟩,
  ⟨16, 5, 8, 0, 1⟩,
  ⟨13, 6, 9, 0, 40⟩,
  ⟨10, 5, 5, 6, 0⟩,
  ⟨3, 5, 5, 15, 0⟩,
  ⟨3, 5, 5, 30, 0⟩,
  ⟨21, 5, 5, 0, 0⟩,
  ⟨13, 7, 2, 0, 112⟩,
  ⟨18, 8, 8, 0, 1⟩,
  ⟨1, 9, 9, 0, 4294967232⟩,
  ⟨9, 6, 8, 0, 5⟩,
  ⟨3, 24, 22, 6, 0⟩,
  ⟨13, 6, 24, 0, 8⟩,
  ⟨1, 6, 6, 0, 1⟩,
  ⟨14, 0, 24, 6, 8⟩,
  ⟨14, 0, 24, 7, 16⟩,
  ⟨14, 0, 24, 5, 24⟩,
  ⟨13, 25, 24, 0, 0⟩,
  ⟨13, 1, 2, 0, 136⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨9, 7, 17, 0, 1⟩,
  ⟨23, 7, 7, 14, 0⟩,
  ⟨9, 7, 7, 0, 40⟩,
  ⟨23, 7, 10, 7, 0⟩,
  ⟨14, 0, 3, 7, 0⟩,
  ⟨14, 0, 3, 11, 8⟩,
  ⟨14, 0, 3, 12, 16⟩,
  ⟨14, 0, 3, 13, 24⟩,
  ⟨14, 0, 3, 15, 32⟩,
  ⟨14, 0, 3, 16, 40⟩,
  ⟨14, 0, 3, 0, 48⟩,
  ⟨14, 0, 3, 0, 56⟩,
  ⟨1, 5, 0, 0, 0⟩,
  ⟨1, 10, 3, 0, 0⟩,
  ⟨1, 11, 0, 0, 64⟩,
  ⟨1, 12, 3, 0, 64⟩,
  ⟨8, 0, 0, 0, 0⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨1, 7, 0, 0, 135⟩,
  ⟨13, 10, 3, 0, 64⟩,
  ⟨13, 11, 3, 0, 72⟩,
  ⟨13, 6, 3, 0, 80⟩,
  ⟨31, 6, 6, 7, 0⟩,
  ⟨9, 11, 11, 0, 8⟩,
  ⟨18, 11, 11, 0, 8⟩,
  ⟨9, 6, 6, 0, 56⟩,
  ⟨23, 11, 11, 6, 0⟩,
  ⟨1, 12, 0, 0, 0⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨28, 5, 10, 13, 0⟩,
  ⟨29, 6, 10, 13, 0⟩,
  ⟨28, 7, 11, 13, 0⟩,
  ⟨29, 28, 11, 13, 0⟩,
  ⟨28, 29, 12, 13, 0⟩,
  ⟨3, 5, 5, 14, 0⟩,
  ⟨15, 30, 5, 14, 0⟩,
  ⟨3, 6, 6, 30, 0⟩,
  ⟨3, 6, 6, 7, 0⟩,
  ⟨15, 30, 6, 7, 0⟩,
  ⟨3, 6, 6, 15, 0⟩,
  ⟨15, 31, 6, 15, 0⟩,
  ⟨3, 28, 28, 29, 0⟩,
  ⟨3, 28, 28, 30, 0⟩,
  ⟨3, 28, 28, 31, 0⟩,
  ⟨3, 28, 28, 16, 0⟩,
  ⟨9, 28, 28, 0, 7⟩,
  ⟨18, 29, 6, 0, 57⟩,
  ⟨23, 28, 28, 29, 0⟩,
  ⟨1, 30, 0, 0, 135⟩,
  ⟨30, 17, 28, 30, 0⟩,
  ⟨31, 28, 28, 30, 0⟩,
  ⟨1, 17, 17, 0, 1⟩,
  ⟨1, 31, 0, 0, 7⟩,
  ⟨28, 31, 17, 31, 0⟩,
  ⟨3, 5, 5, 31, 0⟩,
  ⟨15, 31, 5, 31, 0⟩,
  ⟨9, 6, 6, 0, 7⟩,
  ⟨18, 6, 6, 0, 7⟩,
  ⟨3, 6, 6, 31, 0⟩,
  ⟨18, 31, 6, 0, 57⟩,
  ⟨3, 28, 28, 31, 0⟩,
  ⟨9, 6, 6, 0, 7⟩,
  ⟨18, 6, 6, 0, 7⟩,
  ⟨15, 31, 28, 30, 0⟩,
  ⟨32, 17, 17, 31, 0⟩,
  ⟨1, 29, 31, 0, 4294967295⟩,
  ⟨26, 29, 29, 30, 0⟩,
  ⟨32, 28, 28, 29, 0⟩,
  ⟨32, 31, 0, 31, 0⟩,
  ⟨25, 31, 31, 0, 7⟩,
  ⟨9, 30, 28, 0, 57⟩,
  ⟨23, 6, 6, 30, 0⟩,
  ⟨18, 12, 28, 0, 7⟩,
  ⟨15, 30, 5, 31, 0⟩,
  ⟨32, 10, 5, 31, 0⟩,
  ⟨15, 31, 6, 30, 0⟩,
  ⟨32, 11, 6, 30, 0⟩,
  ⟨32, 12, 12, 31, 0⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨1, 2, 2, 0, 4294967280⟩,
  ⟨14, 0, 2, 1, 0⟩,
  ⟨1, 19, 14, 0, 0⟩,
  ⟨1, 5, 14, 0, 256⟩,
  ⟨14, 0, 14, 5, 288⟩,
  ⟨1, 20, 5, 0, 32⟩,
  ⟨4, 6, 0, 0, 12288⟩,
  ⟨9, 7, 12, 0, 16⟩,
  ⟨23, 6, 6, 7, 0⟩,
  ⟨22, 6, 6, 0, 1⟩,
  ⟨14, 0, 3, 0, 8⟩,
  ⟨13, 7, 0, 0, 16⟩,
  ⟨14, 0, 3, 7, 16⟩,
  ⟨13, 7, 0, 0, 24⟩,
  ⟨14, 0, 3, 7, 24⟩,
  ⟨14, 0, 3, 0, 32⟩,
  ⟨14, 0, 3, 0, 40⟩,
  ⟨14, 0, 3, 0, 48⟩,
  ⟨14, 0, 3, 0, 56⟩,
  ⟨4, 18, 0, 0, 16384⟩,
  ⟨1, 12, 18, 0, 0⟩,
  ⟨1, 10, 3, 0, 0⟩,
  ⟨1, 11, 0, 0, 64⟩,
  ⟨1, 5, 0, 0, 0⟩,
  ⟨4, 7, 0, 0, 268435456⟩,
  ⟨1, 9, 18, 0, 160⟩,
  ⟨14, 0, 3, 6, 0⟩,
  ⟨8, 0, 0, 0, 0⟩,
  ⟨3, 6, 6, 7, 0⟩,
  ⟨1, 12, 12, 0, 32⟩,
  ⟨24, 0, 12, 9, 4294967280⟩,
  ⟨1, 10, 0, 0, 0⟩,
  ⟨1, 11, 0, 0, 0⟩,
  ⟨1, 12, 0, 0, 0⟩,
  ⟨1, 13, 0, 0, 1⟩,
  ⟨9, 13, 13, 0, 32⟩,
  ⟨1, 15, 0, 0, 0⟩,
  ⟨1, 16, 0, 0, 0⟩,
  ⟨1, 21, 9, 0, 4294967292⟩,
  ⟨21, 14, 21, 0, 0⟩,
  ⟨7, 1, 0, 0, 4294966936⟩,
  ⟨12, 0, 21, 17, 0⟩,
  ⟨1, 21, 21, 0, 4294967292⟩,
  ⟨27, 0, 21, 18, 4294967280⟩,
  ⟨14, 0, 19, 10, 0⟩,
  ⟨14, 0, 19, 11, 8⟩,
  ⟨14, 0, 19, 12, 16⟩,
  ⟨1, 19, 19, 0, 32⟩,
  ⟨24, 0, 19, 20, 4294967228⟩,
  ⟨7, 0, 0, 0, 4294964524⟩,
  ⟨1, 2, 2, 0, 4294967280⟩,
  ⟨14, 0, 2, 1, 0⟩,
  ⟨4, 22, 0, 0, 327680⟩,
  ⟨1, 23, 0, 0, 0⟩,
  ⟨4, 25, 0, 0, 16384⟩,
  ⟨1, 25, 25, 0, 256⟩,
  ⟨25, 5, 23, 0, 3⟩,
  ⟨11, 0, 5, 0, 20⟩,
  ⟨18, 12, 23, 0, 2⟩,
  ⟨1, 14, 25, 0, 0⟩,
  ⟨7, 1, 0, 0, 4294967056⟩,
  ⟨1, 26, 0, 0, 1⟩,
  ⟨1, 24, 0, 0, 0⟩,
  ⟨14, 0, 3, 0, 1856⟩,
  ⟨14, 0, 3, 0, 1864⟩,
  ⟨1, 27, 0, 0, 0⟩,
  ⟨4, 21, 0, 0, 12288⟩,
  ⟨9, 5, 23, 0, 16⟩,
  ⟨23, 21, 21, 5, 0⟩,
  ⟨1, 10, 26, 0, 0⟩,
  ⟨1, 26, 26, 0, 1⟩,
  ⟨1, 11, 25, 0, 0⟩,
  ⟨7, 1, 0, 0, 4294964376⟩,
  ⟨9, 13, 27, 0, 28⟩,
  ⟨23, 13, 13, 21, 0⟩,
  ⟨1, 14, 0, 0, 0⟩,
  ⟨1, 15, 0, 0, 0⟩,
  ⟨1, 16, 0, 0, 42⟩,
  ⟨1, 17, 0, 0, 0⟩,
  ⟨7, 1, 0, 0, 144⟩,
  ⟨9, 5, 27, 0, 4⟩,
  ⟨3, 6, 3, 5, 0⟩,
  ⟨14, 0, 6, 10, 1552⟩,
  ⟨14, 0, 6, 11, 1560⟩,
  ⟨10, 5, 12, 27, 0⟩,
  ⟨23, 24, 24, 5, 0⟩,
  ⟨1, 27, 27, 0, 1⟩,
  ⟨1, 5, 0, 0, 22⟩,
  ⟨24, 0, 27, 5, 4294967220⟩,
  ⟨1, 10, 0, 0, 22⟩,
  ⟨7, 1, 0, 0, 4294964372⟩,
  ⟨22, 6, 21, 0, 256⟩,
  ⟨9, 7, 24, 0, 40⟩,
  ⟨23, 6, 6, 7, 0⟩,
  ⟨14, 0, 10, 6, 0⟩,
  ⟨14, 0, 10, 0, 8⟩,
  ⟨1, 5, 0, 0, 0⟩,
  ⟨1, 11, 0, 0, 64⟩,
  ⟨1, 12, 3, 0, 64⟩,
  ⟨8, 0, 0, 0, 0⟩,
  ⟨7, 1, 0, 0, 4294966652⟩,
  ⟨1, 5, 23, 0, 512⟩,
  ⟨1, 6, 0, 0, 312⟩,
  ⟨24, 0, 23, 6, 8⟩,
  ⟨1, 5, 23, 0, 100⟩,
  ⟨9, 5, 5, 0, 5⟩,
  ⟨3, 5, 22, 5, 0⟩,
  ⟨14, 0, 5, 10, 0⟩,
  ⟨14, 0, 5, 11, 8⟩,
  ⟨1, 23, 23, 0, 1⟩,
  ⟨1, 5, 0, 0, 412⟩,
  ⟨24, 0, 23, 5, 4294967076⟩,
  ⟨13, 1, 2, 0, 0⟩,
  ⟨1, 2, 2, 0, 16⟩,
  ⟨7, 0, 0, 0, 4294964300⟩,
  ⟨18, 5, 13, 0, 28⟩,
  ⟨18, 6, 13, 0, 12⟩,
  ⟨25, 6, 6, 0, 1⟩,
  ⟨1, 7, 6, 0, 18⟩,
  ⟨24, 0, 5, 7, 192⟩,
  ⟨11, 0, 5, 7, 92⟩,
  ⟨4, 28, 0, 0, 4096⟩,
  ⟨4, 7, 0, 0, 12288⟩,
  ⟨1, 7, 7, 0, 1536⟩,
  ⟨1, 30, 24, 0, 0⟩,
  ⟨1, 29, 6, 0, 9⟩,
  ⟨25, 31, 30, 0, 3⟩,
  ⟨9, 31, 31, 0, 41⟩,
  ⟨14, 0, 7, 31, 0⟩,
  ⟨14, 0, 7, 14, 16⟩,
  ⟨13, 31, 28, 0, 1552⟩,
  ⟨14, 0, 7, 31, 40⟩,
  ⟨13, 31, 28, 0, 1560⟩,
  ⟨14, 0, 7, 31, 48⟩,
  ⟨13, 31, 28, 0, 1568⟩,
  ⟨14, 0, 7, 31, 56⟩,
  ⟨13, 31, 28, 0, 1576⟩,
  ⟨14, 0, 7, 31, 64⟩,
  ⟨18, 30, 30, 0, 2⟩,
  ⟨1, 28, 28, 0, 32⟩,
  ⟨1, 7, 7, 0, 72⟩,
  ⟨1, 29, 29, 0, 4294967295⟩,
  ⟨11, 0, 29, 0, 4294967232⟩,
  ⟨5, 0, 16, 0, 168⟩,
  ⟨9, 17, 5, 0, 1⟩,
  ⟨3, 17, 17, 5, 0⟩,
  ⟨1, 17, 17, 0, 34⟩,
  ⟨32, 17, 17, 15, 0⟩,
  ⟨7, 31, 0, 0, 152⟩,
  ⟨1, 31, 6, 0, 9⟩,
  ⟨31, 10, 17, 31, 0⟩,
  ⟨1, 15, 0, 0, 72⟩,
  ⟨28, 10, 10, 15, 0⟩,
  ⟨28, 15, 31, 15, 0⟩,
  ⟨4, 17, 0, 0, 12288⟩,
  ⟨1, 17, 17, 0, 1544⟩,
  ⟨3, 10, 10, 17, 0⟩,
  ⟨13, 6, 10, 0, 4294967288⟩,
  ⟨9, 31, 30, 0, 40⟩,
  ⟨23, 31, 6, 31, 0⟩,
  ⟨23, 31, 31, 13, 0⟩,
  ⟨7, 6, 0, 0, 144⟩,
  ⟨11, 0, 10, 17, 8⟩,
  ⟨3, 10, 10, 15, 0⟩,
  ⟨1, 10, 10, 0, 4294967224⟩,
  ⟨11, 0, 16, 0, 4294967264⟩,
  ⟨7, 0, 0, 0, 64⟩,
  ⟨5, 0, 16, 0, 72⟩,
  ⟨14, 0, 3, 14, 8⟩,
  ⟨14, 0, 3, 0, 32⟩,
  ⟨14, 0, 3, 0, 40⟩,
  ⟨14, 0, 3, 0, 48⟩,
  ⟨14, 0, 3, 0, 56⟩,
  ⟨7, 31, 0, 0, 52⟩,
  ⟨1, 10, 3, 0, 0⟩,
  ⟨11, 0, 15, 0, 12⟩,
  ⟨5, 0, 17, 0, 8⟩,
  ⟨1, 14, 0, 0, 143⟩,
  ⟨9, 31, 30, 0, 40⟩,
  ⟨23, 31, 31, 13, 0⟩,
  ⟨7, 6, 0, 0, 68⟩,
  ⟨11, 0, 16, 0, 4294967284⟩,
  ⟨1, 10, 28, 0, 0⟩,
  ⟨1, 11, 29, 0, 0⟩,
  ⟨1, 12, 30, 0, 0⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨1, 28, 10, 0, 0⟩,
  ⟨1, 29, 11, 0, 0⟩,
  ⟨1, 30, 12, 0, 0⟩,
  ⟨9, 7, 15, 0, 33⟩,
  ⟨23, 13, 13, 7, 0⟩,
  ⟨1, 5, 0, 0, 0⟩,
  ⟨1, 11, 0, 0, 64⟩,
  ⟨1, 12, 3, 0, 64⟩,
  ⟨1, 14, 0, 0, 135⟩,
  ⟨9, 7, 11, 0, 27⟩,
  ⟨6, 0, 31, 0, 0⟩,
  ⟨14, 0, 10, 31, 0⟩,
  ⟨14, 0, 10, 28, 16⟩,
  ⟨14, 0, 10, 29, 24⟩,
  ⟨8, 0, 0, 0, 0⟩,
  ⟨13, 28, 12, 0, 0⟩,
  ⟨13, 29, 12, 0, 8⟩,
  ⟨13, 31, 12, 0, 16⟩,
  ⟨31, 31, 31, 14, 0⟩,
  ⟨1, 14, 0, 0, 135⟩,
  ⟨9, 29, 29, 0, 7⟩,
  ⟨18, 29, 29, 0, 7⟩,
  ⟨9, 30, 31, 0, 57⟩,
  ⟨23, 29, 29, 30, 0⟩,
  ⟨18, 30, 31, 0, 7⟩,
  ⟨3, 13, 13, 7, 0⟩,
  ⟨1, 16, 16, 0, 4294967295⟩,
  ⟨6, 0, 6, 0, 0⟩
]

theorem normalization_exact :
    normalize descriptors 914 stream0Decoded stream1Decoded stream2Decoded =
      some (records, [], [], []) := by decide

theorem instruction_words_exact : records.map (reencode bases) = guestWords := by decide

theorem record_bounds :
    records.length = 914 ∧ bases.length = 33 ∧ descriptors.length = 33 ∧
    records.all (fun r => r.op < 33 && r.rd < 32 && r.rs1 < 32 &&
      r.rs2 < 32 && r.imm < 2 ^ 32) = true := by decide

#print axioms normalization_exact
#print axioms instruction_words_exact
#print axioms record_bounds
end YukonR50.Records

end R50Bundle_RecordFacts


section R50Bundle_VmRecords

/-!
# Exact normalized-record correspondence to official RV64 instruction semantics

The 33 opcode IDs and normalized signed 32-bit immediates below are the frozen
native VM format. Finite equalities use the official decoder and the existing
`classify` function, whose `classify_sound` theorem relates Micro execution to
the unchanged contest `ordinaryStep`. ECALL is checked separately.

This checks the actual original #809 words preserved by RecordFacts; native
boot-to-record memory simulation remains a separate required theorem.
-/

namespace ShrincsGolfCandidate.R50.SemanticVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.Records

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

deriving instance DecidableEq for Src
deriving instance DecidableEq for Micro

def recordReg (n : Nat) : Reg := regOfBits (BitVec.ofNat 5 n)
def recordImm (r : Record) : Word := (BitVec.ofNat 32 r.imm).signExtend 64

def recordMicro (r : Record) : Option Micro :=
  let d := recordReg r.rd
  let a := recordReg r.rs1
  let b := recordReg r.rs2
  let i := recordImm r
  match r.op with
  | 0 => some (.load .b d a i)
  | 1 => some (.alu d .add (.reg a) (.imm i))
  | 2 => some (.store .b a b i)
  | 3 => some (.alu d .add (.reg a) (.reg b))
  | 4 => some (.alu d .add (.imm i) (.imm 0))
  | 5 => some (.branch .eq a b i)
  | 6 => some (.jalr d a i)
  | 7 => some (.jal d i)
  | 8 => none
  | 9 => some (.alu d .sll (.reg a) (.imm i))
  | 10 => some (.alu d .sll (.reg a) (.reg b))
  | 11 => some (.branch .ne a b i)
  | 12 => some (.store .w a b i)
  | 13 => some (.load .d d a i)
  | 14 => some (.store .d a b i)
  | 15 => some (.alu d .sltu (.reg a) (.reg b))
  | 16 => some (.alu d .xor (.reg a) (.imm i))
  | 17 => some (.load .hu d a i)
  | 18 => some (.alu d .srl (.reg a) (.imm i))
  | 19 => some (.alu d .srl (.reg a) (.reg b))
  | 20 => some (.branch .ge a b i)
  | 21 => some (.load .wu d a i)
  | 22 => some (.alu d .or (.reg a) (.imm i))
  | 23 => some (.alu d .or (.reg a) (.reg b))
  | 24 => some (.branch .ltu a b i)
  | 25 => some (.alu d .and (.reg a) (.imm i))
  | 26 => some (.alu d .and (.reg a) (.reg b))
  | 27 => some (.branch .geu a b i)
  | 28 => some (.alu d .mul (.reg a) (.reg b))
  | 29 => some (.alu d .mulhu (.reg a) (.reg b))
  | 30 => some (.alu d .divu (.reg a) (.reg b))
  | 31 => some (.alu d .remu (.reg a) (.reg b))
  | 32 => some (.alu d .sub (.reg a) (.reg b))
  | _ => none

def decodedMicro (word : Nat) : Option Micro :=
  (decodeInstruction (BitVec.ofNat 32 word)).bind classify

/-- Every original word decodes under the actual contest decoder. -/
theorem guest_words_decode :
    guestWords.all (fun w => (decodeInstruction (BitVec.ofNat 32 w)).isSome) = true := by
  decide +kernel

#print axioms guest_words_decode

/-- All 914 record operations and operands match official decoded Micro. -/
theorem record_micro_exact : records.map recordMicro = guestWords.map decodedMicro := by
  decide +kernel

#print axioms record_micro_exact

/-- The only unclassified record opcode is exactly an original ECALL word. -/
theorem record_ecall_positions :
    records.map (fun r => r.op == 8) = guestWords.map (fun w => w == 115) := by
  decide +kernel

#print axioms record_ecall_positions

theorem records_length : records.length = 914 := record_bounds.1
theorem guest_words_length : guestWords.length = 914 := by decide +kernel

/-- A pointwise form avoids reducing the full source list during composition. -/
theorem record_micro_at (i : Fin 914) :
    recordMicro (records[i.val]'(by rw [records_length]; exact i.isLt)) =
      decodedMicro (guestWords[i.val]'(by rw [guest_words_length]; exact i.isLt)) := by
  have hr : i.val < records.length := by rw [records_length]; exact i.isLt
  have hw : i.val < guestWords.length := by rw [guest_words_length]; exact i.isLt
  have h := congrArg (fun xs : List (Option Micro) => xs[i.val]?) record_micro_exact
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hr,
    List.getElem?_eq_getElem hw, Option.map_some, Option.some.injEq] using h

#print axioms records_length
#print axioms guest_words_length
#print axioms record_micro_at

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmRecords


section R50Bundle_VmHandlerMap

/-! Exact boot-written handler offsets for the 199-word VM2 image.
The original normalized record op IDs and Micro semantics are unchanged.
These offsets are data, and instruction fetch still uses only immutable code. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.Records
set_option maxRecDepth 16384

def handlerOffsets : List Nat := [0, 6, 3, 6, 8, 10, 12, 16, 19, 25, 25, 27, 29, 32, 35, 38, 40, 42, 45, 45, 47, 49, 52, 52, 54, 56, 56, 58, 60, 62, 64, 66, 68]
def handlerOffset (op : Nat) : Nat := handlerOffsets.getD op 0

theorem handler_offsets_length : handlerOffsets.length = 33 := by decide +kernel
#print axioms handler_offsets_length

theorem handler_offset_bound : ∀ op : Fin 33, handlerOffset op.val < 256 := by decide +kernel
#print axioms handler_offset_bound

def arithmeticImmediate (op : Nat) : Bool := [1,9,16,18,22,25].contains op
def arithmeticRegister (op : Nat) : Bool := [3,10,15,19,23,26,28,29,30,31,32].contains op

theorem record_unused_arithmetic : records.all (fun r =>
    (if arithmeticImmediate r.op then decide (r.rs2 = 0) else true) &&
    (if arithmeticRegister r.op then decide (r.imm = 0) else true)) = true := by
  decide +kernel
#print axioms record_unused_arithmetic

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmHandlerMap


section R50Bundle_VmPackedArithmetic

/-! Small generic Nat packing lemmas replace expensive finite BitVec decisions.
Every coefficient is constant; there is no table or machine-state reduction. -/
namespace ShrincsGolfCandidate.R50.SemanticVm

def packedRecordNat (op rd rs1 rs2 imm : Nat) : Nat :=
  op + 256 * rd + 65536 * rs1 + 16777216 * rs2 + 4294967296 * imm

theorem packed_record_bound (op rd rs1 rs2 imm : Nat)
    (h0 : op < 256) (h1 : rd < 256) (h2 : rs1 < 256) (h3 : rs2 < 256)
    (h4 : imm < 4294967296) : packedRecordNat op rd rs1 rs2 imm < 18446744073709551616 := by
  unfold packedRecordNat
  omega
#print axioms packed_record_bound

theorem packed_record_byte0 (op rd rs1 rs2 imm : Nat) (h0 : op < 256) :
    packedRecordNat op rd rs1 rs2 imm % 256 = op := by
  unfold packedRecordNat
  omega
#print axioms packed_record_byte0

theorem packed_record_byte1 (op rd rs1 rs2 imm : Nat) (h0 : op < 256) (h1 : rd < 256) :
    (packedRecordNat op rd rs1 rs2 imm / 256) % 256 = rd := by
  unfold packedRecordNat
  omega
#print axioms packed_record_byte1

theorem packed_record_byte2 (op rd rs1 rs2 imm : Nat)
    (h0 : op < 256) (h1 : rd < 256) (h2 : rs1 < 256) :
    (packedRecordNat op rd rs1 rs2 imm / 65536) % 256 = rs1 := by
  unfold packedRecordNat
  omega
#print axioms packed_record_byte2

theorem packed_record_byte3 (op rd rs1 rs2 imm : Nat)
    (h0 : op < 256) (h1 : rd < 256) (h2 : rs1 < 256) (h3 : rs2 < 256) :
    (packedRecordNat op rd rs1 rs2 imm / 16777216) % 256 = rs2 := by
  unfold packedRecordNat
  omega
#print axioms packed_record_byte3

theorem packed_record_immediate (op rd rs1 rs2 imm : Nat)
    (h0 : op < 256) (h1 : rd < 256) (h2 : rs1 < 256) (h3 : rs2 < 256) :
    packedRecordNat op rd rs1 rs2 imm / 4294967296 = imm := by
  unfold packedRecordNat
  omega
#print axioms packed_record_immediate
end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmPackedArithmetic


section R50Bundle_VmPackedWord

/-! Controlled Word-to-Nat rewrites for fixed record fields. No large
kernel-reflected finite table or broad BitVec simplification is used. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem packed_extract_byte (n pos : Nat) (bound : n < 2 ^ 64) :
    (extractByte (BitVec.ofNat 64 n) pos).toNat = (n / 2 ^ (pos * 8)) % 256 := by
  unfold extractByte
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound, Nat.shiftRight_eq_div_pow]
#print axioms packed_extract_byte

theorem packed_extract_word (n pos : Nat) (bound : n < 2 ^ 64) :
    (extractWord32 (BitVec.ofNat 64 n) pos).toNat =
      (n / 2 ^ (pos * 32)) % 4294967296 := by
  unfold extractWord32
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound, Nat.shiftRight_eq_div_pow]
#print axioms packed_extract_word
end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmPackedWord


section R50Bundle_VmRecordFields

/-! Exact little-endian record packing and operand-slot interpretation.
The finite facts are tied to the 914 fixed records, not to sampled data. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.Records

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def recordWord (r : Record) : Word :=
  BitVec.ofNat 64 ((handlerOffset r.op) + 256 * r.rd + 65536 * r.rs1 + 16777216 * r.rs2 + 4294967296 * r.imm)

def RecordWordFields (w : Word) (r : Record) : Prop :=
  (extractByte w 0).toNat = (handlerOffset r.op) ∧ (extractByte w 1).toNat = r.rd ∧
  (extractByte w 2).toNat = r.rs1 ∧ (extractByte w 3).toNat = r.rs2 ∧
  extractWord32 w 1 = BitVec.ofNat 32 r.imm

instance recordWordFieldsDecidable (w : Word) (r : Record) : Decidable (RecordWordFields w r) := by
  unfold RecordWordFields
  infer_instance

/-- Generic arithmetic proof of the frozen eight-byte record packing. -/
theorem record_fields_of_bounds (r : Record)
    (h0 : (handlerOffset r.op) < 256) (h1 : r.rd < 256) (h2 : r.rs1 < 256) (h3 : r.rs2 < 256)
    (h4 : r.imm < 4294967296) : RecordWordFields (recordWord r) r := by
  have bound := packed_record_bound (handlerOffset r.op) r.rd r.rs1 r.rs2 r.imm h0 h1 h2 h3 h4
  have wr : recordWord r = BitVec.ofNat 64 (packedRecordNat (handlerOffset r.op) r.rd r.rs1 r.rs2 r.imm) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [wr, packed_extract_byte _ _ bound]
    simpa only [Nat.zero_mul, Nat.pow_zero, Nat.div_one] using
      packed_record_byte0 (handlerOffset r.op) r.rd r.rs1 r.rs2 r.imm h0
  · rw [wr, packed_extract_byte _ _ bound]
    exact packed_record_byte1 (handlerOffset r.op) r.rd r.rs1 r.rs2 r.imm h0 h1
  · rw [wr, packed_extract_byte _ _ bound]
    exact packed_record_byte2 (handlerOffset r.op) r.rd r.rs1 r.rs2 r.imm h0 h1 h2
  · rw [wr, packed_extract_byte _ _ bound]
    exact packed_record_byte3 (handlerOffset r.op) r.rd r.rs1 r.rs2 r.imm h0 h1 h2 h3
  · apply BitVec.eq_of_toNat_eq
    rw [wr, packed_extract_word _ _ bound, BitVec.toNat_ofNat]
    change (packedRecordNat (handlerOffset r.op) r.rd r.rs1 r.rs2 r.imm / 4294967296) % 4294967296 =
      r.imm % 4294967296
    rw [packed_record_immediate (handlerOffset r.op) r.rd r.rs1 r.rs2 r.imm h0 h1 h2 h3]
#print axioms record_fields_of_bounds

theorem record_fields_mem (r : Record) (hr : r ∈ records) : RecordWordFields (recordWord r) r := by
  have hb := List.all_eq_true.mp record_bounds.2.2.2 r hr
  have bounds : r.op < 33 ∧ r.rd < 32 ∧ r.rs1 < 32 ∧ r.rs2 < 32 ∧ r.imm < 2 ^ 32 := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hb
  exact record_fields_of_bounds r (handler_offset_bound ⟨r.op, bounds.1⟩)
    (Nat.lt_trans bounds.2.1 (by decide)) (Nat.lt_trans bounds.2.2.1 (by decide))
    (Nat.lt_trans bounds.2.2.2.1 (by decide)) bounds.2.2.2.2

theorem record_word_fields_exact :
    records.all (fun r => decide (RecordWordFields (recordWord r) r)) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact decide_eq_true (record_fields_mem r hr)
#print axioms record_word_fields_exact

theorem record_reg_nat (n : Nat) (hn : n < 32) : (recordReg n).toNat = n := by
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem record_slot_address (n : Nat) (hn : n < 32) :
    ((BitVec.ofNat 64 n <<< 3) + registerBase) = registerAddress (recordReg n) := by
  apply BitVec.eq_of_toNat_eq
  rw [register_address_nat, record_reg_nat n hn]
  have h0 : n < 18446744073709551616 := by omega
  have h1 : n * 8 < 18446744073709551616 := by omega
  have h2 : n * 8 + 14680064 < 18446744073709551616 := by omega
  change (((BitVec.ofNat 64 n <<< (3 : Nat)) + BitVec.ofNat 64 14680064).toNat) = _
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change ((n % 18446744073709551616 * 8) % 18446744073709551616 +
    14680064 % 18446744073709551616) % 18446744073709551616 = 14680064 + 8 * n
  rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt (by decide : 14680064 < 18446744073709551616), Nat.mod_eq_of_lt h2]
  omega

theorem byte_zero_extend_of_nat (b : Byte) (n : Nat) (hb : b.toNat = n) :
    b.zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hb]

/-- The actual word read by the native fetch yields exact normalized fields. -/
theorem record_state_fields (s : MachineState) (r : Record)
    (hm : s.getMem (recAddress s) = recordWord r)
    (hf : RecordWordFields (recordWord r) r) :
    recByte s 0 = BitVec.ofNat 64 (handlerOffset r.op) ∧
    recByte s 1 = BitVec.ofNat 64 r.rd ∧
    recByte s 2 = BitVec.ofNat 64 r.rs1 ∧
    recByte s 3 = BitVec.ofNat 64 r.rs2 ∧
    (extractWord32 (s.getMem (recAddress s)) 1).signExtend 64 = recordImm r := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hf
  simp only [recByte, hm]
  refine ⟨byte_zero_extend_of_nat _ _ h0, byte_zero_extend_of_nat _ _ h1,
    byte_zero_extend_of_nat _ _ h2, byte_zero_extend_of_nat _ _ h3, ?_⟩
  rw [h4]
  rfl

#print axioms record_fields_mem
#print axioms record_reg_nat
#print axioms record_slot_address
#print axioms byte_zero_extend_of_nat
#print axioms record_state_fields
end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmRecordFields


section R50Bundle_VmInvariant

/-! Private register/record state and external guest-memory relation.
The relation does not assume a valid guest PC: a real successful guest fetch
supplies its index when a step is simulated. Footprint conditions are separate. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.Records

def recordAt (i : Fin 914) : Record :=
  records[i.val]'(by rw [records_length]; exact i.isLt)

def recordAddressAt (i : Fin 914) : Word := BitVec.ofNat 64 (0xe00100 + 8 * i.val)

def RecordsAgree (host : MachineState) : Prop :=
  ∀ i, host.getMem (recordAddressAt i) = recordWord (recordAt i)

theorem recordAt_mem (i : Fin 914) : recordAt i ∈ records := by
  exact List.mem_iff_getElem.mpr ⟨i.val, by rw [records_length]; exact i.isLt, rfl⟩

theorem record_address_at_nat (i : Fin 914) :
    (recordAddressAt i).toNat = 0xe00100 + 8 * i.val := by
  have hi := i.isLt
  rw [recordAddressAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem record_address_inside (i : Fin 914) : InsideReserve (recordAddressAt i) := by
  have hi := i.isLt
  simp only [InsideReserve, record_address_at_nat]
  omega

theorem record_ne_register (i : Fin 914) (r : Reg) : recordAddressAt i ≠ registerAddress r := by
  have hr := reg_nat_lt r
  have hlt : (registerAddress r).toNat < (recordAddressAt i).toNat := by
    rw [record_address_at_nat, register_address_nat]
    omega
  intro h
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

structure VmFrame (guest host : MachineState) : Prop where
  base : host.getReg .x8 = registerBase
  virtualPc : host.getReg .x9 = guest.pc
  indexBase : host.getReg .x18 = 0xdfe100#64
  dispatchBase : host.getReg .x21 = 0x11fc#64
  registers : RegistersAgree guest host
  memory : MemoryAgreeOutside guest host
  records : RecordsAgree host

def VmRelated (guest host : MachineState) : Prop := host.pc = 0x119c#64 ∧ VmFrame guest host

theorem frame_unchanged {guest host out : MachineState} (h : VmFrame guest host)
    (h8 : out.getReg .x8 = host.getReg .x8) (h9 : out.getReg .x9 = host.getReg .x9)
    (h18 : out.getReg .x18 = host.getReg .x18) (h21 : out.getReg .x21 = host.getReg .x21)
    (hm : ∀ a, out.getMem a = host.getMem a) : VmFrame guest out := by
  refine ⟨h8.trans h.base, h9.trans h.virtualPc, h18.trans h.indexBase,
    h21.trans h.dispatchBase, ?_, ?_, ?_⟩
  · intro r
    rw [hm]
    exact h.registers r
  · intro a ha
    rw [hm]
    exact h.memory a ha
  · intro i
    rw [hm]
    exact h.records i

/-- The two actual native writeback stores update the virtual register file and
leave both the original memory and all normalized records in the relation. -/
theorem frame_register_write {guest host out : MachineState} (h : VmFrame guest host)
    (rd : Reg) (value nextPc : Word)
    (h8 : out.getReg .x8 = host.getReg .x8) (h9 : out.getReg .x9 = nextPc)
    (h18 : out.getReg .x18 = host.getReg .x18) (h21 : out.getReg .x21 = host.getReg .x21)
    (hm : ∀ a, out.getMem a = if a = registerBase then 0#64 else
      if a = registerAddress rd then value else host.getMem a) :
    VmFrame ((guest.setReg rd value).setPC nextPc) out := by
  refine ⟨h8.trans h.base, h9, h18.trans h.indexBase, h21.trans h.dispatchBase, ?_, ?_, ?_⟩
  · intro r
    simpa only [MachineState.getReg_setPC] using
      registers_agree_write rd value h.registers hm r
  · intro a ha
    have hbase : a ≠ registerBase := by
      have hh := inside_ne_outside (registerAddress .x0) a (register_inside .x0) ha
      exact Ne.symm hh
    have hrd : a ≠ registerAddress rd :=
      Ne.symm (inside_ne_outside (registerAddress rd) a (register_inside rd) ha)
    rw [hm, if_neg hbase, if_neg hrd]
    simpa only [MachineState.getMem_setPC, MachineState.getMem_setReg] using h.memory a ha
  · intro i
    have hbase : recordAddressAt i ≠ registerBase := record_ne_register i .x0
    rw [hm, if_neg hbase, if_neg (record_ne_register i rd)]
    exact h.records i

/-- Advancing the virtual PC without guest memory/register writes preserves the
complete representation. This covers ordinary branch/advance tails. -/
theorem frame_pc_change {guest host out : MachineState} (h : VmFrame guest host) (nextPc : Word)
    (h8 : out.getReg .x8 = host.getReg .x8) (h9 : out.getReg .x9 = nextPc)
    (h18 : out.getReg .x18 = host.getReg .x18) (h21 : out.getReg .x21 = host.getReg .x21)
    (hm : ∀ a, out.getMem a = host.getMem a) : VmFrame (guest.setPC nextPc) out := by
  refine ⟨h8.trans h.base, h9, h18.trans h.indexBase, h21.trans h.dispatchBase, ?_, ?_, ?_⟩
  · intro r
    rw [hm]
    simpa using h.registers r
  · intro a ha
    rw [hm]
    simpa using h.memory a ha
  · intro i
    rw [hm]
    exact h.records i


/-- Guest stores may change external memory, but cannot alter virtual registers
or records when the actual store address is outside the aligned reserve. -/
theorem frame_guest_store {guest host out : MachineState} (h : VmFrame guest host)
    (address value nextPc : Word) (kind : StoreKind) (away : OutsideReserve address)
    (h8 : out.getReg .x8 = host.getReg .x8) (h9 : out.getReg .x9 = nextPc)
    (h18 : out.getReg .x18 = host.getReg .x18) (h21 : out.getReg .x21 = host.getReg .x21)
    (hm : ∀ a, out.getMem a = (kind.write host address value).getMem a) :
    VmFrame ((kind.write guest address value).setPC nextPc) out := by
  refine ⟨h8.trans h.base, h9, h18.trans h.indexBase, h21.trans h.dispatchBase, ?_, ?_, ?_⟩
  · intro r
    rw [hm]
    simpa only [MachineState.getReg_setPC] using registers_agree_store h.registers address value away kind r
  · intro a ha
    rw [hm]
    simpa only [MachineState.getMem_setPC] using memory_agree_store h.memory address value away kind a ha
  · intro i
    rw [hm, store_keeps_reserve host address value away kind (recordAddressAt i) (record_address_inside i)]
    exact h.records i

#print axioms frame_guest_store

#print axioms recordAt_mem
#print axioms record_address_at_nat
#print axioms record_address_inside
#print axioms record_ne_register
#print axioms frame_unchanged
#print axioms frame_register_write
#print axioms frame_pc_change
end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmInvariant


section R50Bundle_BootEntry

/-! Exact erasure and native runtime entry establish the VM's initial relation.
Normalization must supply the real RecordsAgree and private-register zeros. -/
namespace YukonR50.BootEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.BootLoaded YukonR50.BootMemory YukonR50.HuffmanBook
open YukonR50.HuffmanLoop YukonR50.BootErase YukonR50.BootFinal YukonR50.BootErasedMemory
set_option maxRecDepth 8000

theorem clear_setup_at : CodeAt vmImage 0x1168#64 clearSetupWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change clearSetupWords <+: vmCode.drop 90
  decide +kernel
theorem clear_store_at : CodeAt vmImage 0x1174#64 [0x00030023#32] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [0x00030023#32] <+: vmCode.drop 93
  decide +kernel
theorem clear_tail_at : CodeAt vmImage 0x1178#64 clearTailWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change clearTailWords <+: vmCode.drop 94
  decide +kernel
theorem final_head_at : CodeAt vmImage 0x1180#64 finalHeadWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change finalHeadWords <+: vmCode.drop 96
  decide +kernel
theorem final_store_at : CodeAt vmImage 0x1184#64 [0x00543823#32] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [0x00543823#32] <+: vmCode.drop 97
  decide +kernel
theorem final_tail_at : CodeAt vmImage 0x1188#64 finalTailWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change finalTailWords <+: vmCode.drop 98
  decide +kernel

theorem originalInit_pc (sk : SecretKey) : (originalInit sk).pc = 0x1000#64 := by
  simp [originalInit, initialMachine]

theorem originalInit_reg (sk : SecretKey) (r : Reg) :
    (originalInit sk).getReg r = if r = .x2 then 0xffff30#64 else 0#64 := by
  unfold originalInit
  rw [original_dataBase]
  by_cases same : r = .x2
  · subst r
    rw [MachineState.getReg_setReg_eq (by decide)]
    simp
  · rw [MachineState.getReg_setReg_ne _ .x2 r _ (Ne.symm same),
      MachineState.getReg_writeBytesAsWords, MachineState.getReg_writeBytesAsWords, if_neg same]
    cases r <;> rfl

theorem erased_register_zero (s : MachineState)
    (zero : ∀ r, s.getMem (registerAddress r) = 0#64) (r : Reg) :
    (erasedMemory s).getMem (registerAddress r) = 0#64 := by
  rw [erased_memory_away]
  · exact zero r
  · intro j hj eq
    have hr := reg_nat_lt r
    have same := congrArg BitVec.toNat eq
    rw [register_address_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by dsimp [VM_SOURCE_BASE]; omega : VM_SOURCE_BASE+8*j < 2^64)] at same
    dsimp [VM_SOURCE_BASE] at same
    omega

theorem erased_records (s : MachineState) (records : RecordsAgree s) : RecordsAgree (erasedMemory s) := by
  intro i
  rw [erased_memory_away]
  · exact records i
  · intro j hj eq
    have hi := i.isLt
    have same := congrArg BitVec.toNat eq
    rw [record_address_at_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by dsimp [VM_SOURCE_BASE]; omega : VM_SOURCE_BASE+8*j < 2^64)] at same
    dsimp [VM_SOURCE_BASE] at same
    omega

theorem finish_boot (sk : SecretKey) (s : MachineState)
    (pc : s.pc = 0x1168#64) (stack : s.getReg .x2 = 0xfff600#64)
    (records : RecordsAgree s) (zero : ∀ r, s.getMem (registerAddress r) = 0#64)
    (outside : MemoryAgreeOutside (vmStart sk) s) :
    ∃ t, Steps vmImage s 7066 7066 t ∧ VmRelated (originalInit sk) t := by
  obtain ⟨u, setupRun, setupFrame, upc, limit, current, umem⟩ := clear_setup clear_setup_at s pc
  have ucurrent : u.getReg .x6 = 0xfff600#64 := current.trans stack
  obtain ⟨v, clearRun, clearFrame, vpc, vcurrent, vmem⟩ :=
    erase_loop clear_store_at clear_tail_at 2352 u VM_SOURCE_BASE (by decide)
      (by simpa using upc) limit ucurrent
  have vx5 : v.getReg .x5 = 0xffff30#64 := (clearFrame .x5 (by decide)).trans limit
  have erased : ∀ a, v.getMem a = (erasedMemory s).getMem a := by
    intro a
    rw [vmem]
    exact putBytes_mem_congr (List.replicate 2352 0#8) VM_SOURCE_BASE umem a
  obtain ⟨t, entryRun, entryFrame, tpc, tbase, tvpc, tindex, tdispatch, tmem⟩ :=
    initialize_registers final_head_at final_store_at final_tail_at v vpc
  have finalMem : ∀ a, t.getMem a = ((erasedMemory s).setMem 0xe00010#64 0xffff30#64).getMem a := by
    intro a
    rw [tmem, vx5]
    simp only [MachineState.setMem, MachineState.getMem]
    split <;> first | rfl | exact erased a
  refine ⟨t, ?_, tpc, tbase, ?_, tindex, tdispatch, ?_, ?_, ?_⟩
  · simpa only using (setupRun.trans clearRun).trans entryRun
  · exact tvpc.trans (originalInit_pc sk).symm
  · intro r
    rw [finalMem, originalInit_reg]
    by_cases same : r = .x2
    · subst r
      change (((erasedMemory s).setMem 0xe00010#64 0xffff30#64).getMem 0xe00010#64) = _
      simp
    · have addr : registerAddress r ≠ 0xe00010#64 := by
        change registerAddress r ≠ registerAddress .x2
        exact fun h => same ((register_address_injective r .x2).mp h)
      rw [MachineState.getMem_setMem_ne addr, if_neg same]
      exact erased_register_zero s zero r
  · intro a ha
    rw [finalMem]
    have addr : a ≠ 0xe00010#64 := by
      intro eq; subst a; simp [OutsideReserve] at ha
    rw [MachineState.getMem_setMem_ne addr]
    exact erased_matches_original sk s outside a ha
  · intro i
    rw [finalMem]
    have addr : recordAddressAt i ≠ 0xe00010#64 := record_ne_register i .x2
    rw [MachineState.getMem_setMem_ne addr]
    exact erased_records s records i

#print axioms originalInit_pc
#print axioms originalInit_reg
#print axioms erased_register_zero
#print axioms erased_records
#print axioms finish_boot
end YukonR50.BootEntry

end R50Bundle_BootEntry


section R50Bundle_HuffmanCold

/-! A new book resets the bit count, but does not erase the previous byte
register. Its first refill overwrites that register before using it. -/
namespace YukonR50.HuffmanCold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.HuffmanNative YukonR50.HuffmanWord
open YukonR50.HuffmanLoop YukonR50.HuffmanScope YukonR50.HuffmanByte YukonR50.HuffmanBook

theorem symbol_cold (read : Word → Byte) (fuel : Nat) (c : Cursor) (b : Word)
    (cold : c.bits = 0#64) :
    symbol read fuel {c with byte := b} = symbol read fuel c := by
  cases fuel <;> simp [symbol, bitStep, refill, cold]

theorem scoped_cold (p : Word → Bool) (read : Word → Byte) (fuel : Nat) (c : Cursor) (b : Word)
    (cold : c.bits = 0#64) :
    scopedSymbol p read fuel {c with byte := b} = scopedSymbol p read fuel c := by
  cases fuel <;> simp [scopedSymbol, bitStep, refill, cold]

theorem checkedDecode_cold (p : Word → Bool) (read : Word → Byte) (cb syms : Word)
    (n : Nat) (c : Cursor) (b : Word) (cold : c.bits = 0#64) :
    checkedDecode p read cb syms (n + 1) {c with byte := b} =
      checkedDecode p read cb syms (n + 1) c := by
  let start : Cursor := {c with code := 0#64, offset := 0#64, countPtr := cb}
  have hc : start.bits = 0#64 := cold
  have ss := symbol_cold read 10 start b hc
  have sc := scoped_cold p read 10 start b hc
  simp only [checkedDecode]
  change (if scopedSymbol p read 10 {start with byte := b} then _ else _) =
    (if scopedSymbol p read 10 start then _ else _)
  rw [sc, ss]

#print axioms symbol_cold
#print axioms scoped_cold
#print axioms checkedDecode_cold
end YukonR50.HuffmanCold

end R50Bundle_HuffmanCold


section R50Bundle_HuffmanImageCode

/-! Exact instruction slices of the frozen 241-word native image. -/
namespace YukonR50.HuffmanImageCode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.HuffmanNative YukonR50.HuffmanLoop YukonR50.HuffmanByte
set_option maxRecDepth 8000

theorem setup_at : CodeAt vmImage 0x1000#64 setupWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change setupWords <+: vmCode.drop 0
  decide +kernel

theorem header0_at : CodeAt vmImage 0x1010#64 [0x000b4c83#32] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [0x000b4c83#32] <+: vmCode.drop 4
  decide +kernel

theorem header1_at : CodeAt vmImage 0x1014#64 [0x001b4d03#32] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [0x001b4d03#32] <+: vmCode.drop 5
  decide +kernel

theorem headerMid_at : CodeAt vmImage 0x1018#64 headerMidWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change headerMidWords <+: vmCode.drop 6
  decide +kernel

theorem header2_at : CodeAt vmImage 0x1020#64 [0x002b4d03#32] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [0x002b4d03#32] <+: vmCode.drop 8
  decide +kernel

theorem header3_at : CodeAt vmImage 0x1024#64 [0x003b4d83#32] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [0x003b4d83#32] <+: vmCode.drop 9
  decide +kernel

theorem headerTail_at : CodeAt vmImage 0x1028#64 headerTailWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change headerTailWords <+: vmCode.drop 10
  decide +kernel

theorem reset_at : CodeAt vmImage 0x1038#64 resetWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change resetWords <+: vmCode.drop 14
  decide +kernel

theorem refillBranch_at : CodeAt vmImage 0x1044#64 refillBranchWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change refillBranchWords <+: vmCode.drop 17
  decide +kernel

theorem refillLoad_at : CodeAt vmImage 0x1048#64 [0x000b4e03#32] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [0x000b4e03#32] <+: vmCode.drop 18
  decide +kernel

theorem refillSuffix_at : CodeAt vmImage 0x104c#64 refillSuffixWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change refillSuffixWords <+: vmCode.drop 19
  decide +kernel

theorem bitHead_at : CodeAt vmImage 0x1054#64 bitPrefix := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change bitPrefix <+: vmCode.drop 21
  decide +kernel

theorem countLoad_at : CodeAt vmImage 0x106c#64 [0x0003cf03#32] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [0x0003cf03#32] <+: vmCode.drop 27
  decide +kernel

theorem bitTail_at : CodeAt vmImage 0x1070#64 bitSuffix := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change bitSuffix <+: vmCode.drop 28
  decide +kernel

theorem miss_at : CodeAt vmImage 0x1078#64 missWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change missWords <+: vmCode.drop 30
  decide +kernel

theorem emitHead_at : CodeAt vmImage 0x1084#64 emitPrefixWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change emitPrefixWords <+: vmCode.drop 33
  decide +kernel

theorem emitLoad_at : CodeAt vmImage 0x108c#64 [0x0002c283#32] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [0x0002c283#32] <+: vmCode.drop 35
  decide +kernel

theorem emitStore_at : CodeAt vmImage 0x1090#64 [0x005b8023#32] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [0x005b8023#32] <+: vmCode.drop 36
  decide +kernel

theorem emitTail_at : CodeAt vmImage 0x1094#64 emitSuffixWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change emitSuffixWords <+: vmCode.drop 37
  decide +kernel

theorem advance_at : CodeAt vmImage 0x10a0#64 advanceWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change advanceWords <+: vmCode.drop 40
  decide +kernel

theorem decoder_code : DecoderCode vmImage :=
  ⟨refillBranch_at, refillLoad_at, refillSuffix_at, bitHead_at, countLoad_at, bitTail_at, miss_at⟩

theorem book_code : BookCode vmImage :=
  ⟨reset_at, decoder_code, emitHead_at, emitLoad_at, emitStore_at, emitTail_at⟩

#print axioms decoder_code
#print axioms book_code
end YukonR50.HuffmanImageCode

end R50Bundle_HuffmanImageCode


section R50Bundle_HuffmanRunBook

/-! Native header, complete bounded book and page-advance composition. -/
namespace YukonR50.HuffmanRunBook
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.HuffmanNative YukonR50.HuffmanWord YukonR50.HuffmanLoop
open YukonR50.HuffmanScope YukonR50.HuffmanByte YukonR50.HuffmanBook
open YukonR50.HuffmanCold YukonR50.HuffmanImageCode
set_option maxRecDepth 8000

def allClobbers : List Reg := [.x5, .x6, .x7, .x18, .x19, .x21, .x22, .x23,
  .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

theorem run_one_book (p : Word → Bool) (read : Word → Byte)
    (valid : ∀ a, p a = true → accessValid a 1 = true)
    (cb syms : Word) (n dest : Nat) (c final : Cursor) (values : List Byte) (cost : Nat)
    (s : MachineState) (pc : s.pc = 0x1010#64)
    (validHeader : ∀ i : Fin 4, accessValid (s.getReg .x22 + BitVec.ofNat 64 i.val) 1 = true)
    (count : (headerByte s 0#64 ||| (headerByte s 1#64 <<< 8)) = BitVec.ofNat 64 (n+1))
    (counts : s.getReg .x22 + 4#64 = cb)
    (symbols : (s.getReg .x22 + 4#64) + headerByte s 2#64 = syms)
    (payload : ((s.getReg .x22 + 4#64) + headerByte s 2#64) + headerByte s 3#64 = c.inputPtr)
    (cold : c.bits = 0#64)
    (destAt : s.getReg .x23 = BitVec.ofNat 64 dest)
    (bound : n+1 < 2^64)
    (decoded : checkedDecode p read cb syms (n+1) c = some (values, final, cost))
    (reader : ∀ a, p a = true → s.getByte a = read a)
    (validDest : ∀ i, i < n+1 → accessValid (BitVec.ofNat 64 (dest+i)) 1 = true)
    (separated : ∀ i, i < n+1 → ∀ a, p a = true →
      alignToDword a ≠ alignToDword (BitVec.ofNat 64 (dest+i))) :
    ∃ t steps, steps ≤ 15+170*(n+1) ∧ Steps vmImage s steps steps t ∧
      Frame s t allClobbers ∧
      t.pc = (if s.getReg .x24 - 1#64 = 0#64 then 0x10b4#64 else 0x1010#64) ∧
      t.getReg .x22 = final.inputPtr ∧
      t.getReg .x23 = s.getReg .x31 + 4096#64 ∧
      t.getReg .x31 = s.getReg .x31 + 4096#64 ∧
      t.getReg .x24 = s.getReg .x24 - 1#64 ∧
      (∀ a, t.getMem a = (putBytes s dest values).getMem a) := by
  obtain ⟨u, headerRun, headerFrame, upc, ucount, ucb, usyms, uinput, ubits, umem⟩ :=
    header_step header0_at header1_at headerMid_at header2_at header3_at headerTail_at s pc validHeader
  let start : Cursor := {c with byte := u.getReg .x28}
  have udest : u.getReg .x23 = BitVec.ofNat 64 dest :=
    (headerFrame .x23 (by decide)).trans destAt
  have ucursor : BitCursorAt u start := ⟨ubits.trans cold.symm, uinput.trans payload, rfl⟩
  have udecoded : checkedDecode p read cb syms (n+1) start = some (values, final, cost) := by
    rw [checkedDecode_cold p read cb syms n c (u.getReg .x28) cold]
    exact decoded
  have ureader : ∀ a, p a = true → u.getByte a = read a := by
    intro a ha; rw [bytes_of_mem umem]; exact reader a ha
  obtain ⟨v, k, kb, bookRun, bookFrame, vcursor, vpc, vdest, vcount, vmem, vreader⟩ :=
    decode_native book_code p read valid cb syms (n+1) start final values cost dest u
      bound udecoded (by simpa using upc) ucursor (ucb.trans counts) (usyms.trans symbols)
      udest (ucount.trans count) ureader validDest separated
  have page : v.getReg .x31 = s.getReg .x31 :=
    (bookFrame .x31 (by decide)).trans (headerFrame .x31 (by decide))
  have remain : v.getReg .x24 = s.getReg .x24 :=
    (bookFrame .x24 (by decide)).trans (headerFrame .x24 (by decide))
  obtain ⟨t, advanceRun, advanceFrame, tpc, tx5, tdest, tpage, tremain, tmem⟩ :=
    advance_step advance_at v vpc
  refine ⟨t, 10+k+5, by omega, (headerRun.trans bookRun).trans advanceRun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact frame_trans (frame_trans headerFrame bookFrame
      (by intro r h; simp only [List.mem_cons, List.mem_singleton] at h;
          simp only [allClobbers, List.mem_cons, List.mem_singleton]; tauto)
      (by intro r h; simp only [bookClobbers, List.mem_cons, List.mem_singleton] at h;
          simp only [allClobbers, List.mem_cons, List.mem_singleton]; tauto)) advanceFrame
      (fun _ h => h)
      (by intro r h; simp only [List.mem_cons, List.mem_singleton] at h;
          simp only [allClobbers, List.mem_cons, List.mem_singleton]; tauto)
  · simpa only [remain] using tpc
  · exact (advanceFrame .x22 (by decide)).trans vcursor.inputPtr
  · simpa only [page] using tdest
  · simpa only [page] using tpage
  · simpa only [remain] using tremain
  · intro a
    rw [tmem, vmem]
    exact putBytes_mem_congr values dest umem a

#print axioms run_one_book
end YukonR50.HuffmanRunBook

end R50Bundle_HuffmanRunBook


section R50Bundle_HuffmanBookFacts0

/-! Bounded exact Word-cursor decoder checks. Each finite proof executes at
most16 decoded bytes. Generic decode_add composes chunks without replaying
preceding chunks. These are model facts, not native boot acceptance. -/
namespace YukonR50.HuffmanBookFacts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.HuffmanWord
open YukonR50.HuffmanScope
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

def s0Data : Array Byte := #[
  146#8, 3#8, 10#8, 33#8, 0#8, 1#8, 3#8, 2#8, 2#8, 8#8, 4#8, 5#8, 4#8, 4#8, 1#8, 7#8, 13#8, 14#8, 3#8, 9#8, 4#8, 11#8, 5#8, 6#8,
  18#8, 23#8, 24#8, 25#8, 27#8, 28#8, 10#8, 15#8, 17#8, 32#8, 8#8, 21#8, 22#8, 26#8, 31#8, 2#8, 12#8, 29#8, 30#8, 0#8, 16#8, 19#8, 20#8, 72#8,
  0#8, 52#8, 195#8, 109#8, 224#8, 177#8, 56#8, 224#8, 124#8, 60#8, 196#8, 222#8, 83#8, 121#8, 79#8, 45#8, 17#8, 128#8, 13#8, 180#8, 116#8, 205#8, 110#8, 143#8,
  248#8, 212#8, 36#8, 1#8, 183#8, 128#8, 87#8, 79#8, 167#8, 211#8, 203#8, 230#8, 232#8, 72#8, 209#8, 46#8, 146#8, 18#8, 80#8, 51#8, 101#8, 211#8, 89#8, 47#8,
  132#8, 25#8, 177#8, 93#8, 51#8, 186#8, 110#8, 73#8, 213#8, 215#8, 169#8, 234#8, 23#8, 192#8, 145#8, 213#8, 138#8, 233#8, 244#8, 146#8, 152#8, 32#8, 112#8, 174#8,
  155#8, 233#8, 229#8, 221#8, 55#8, 93#8, 109#8, 206#8, 135#8, 4#8, 87#8, 66#8, 73#8, 37#8, 46#8, 158#8, 46#8, 161#8, 194#8, 14#8, 235#8, 24#8, 186#8, 208#8,
  61#8, 93#8, 57#8, 4#8, 59#8, 240#8, 235#8, 231#8, 65#8, 2#8, 47#8, 167#8, 244#8, 163#8, 209#8, 232#8, 23#8, 188#8, 188#8, 83#8, 94#8, 161#8, 148#8, 209#8,
  139#8, 168#8, 33#8, 61#8, 1#8, 122#8, 73#8, 29#8, 62#8, 123#8, 126#8, 29#8, 93#8, 67#8, 161#8, 226#8, 235#8, 166#8, 29#8, 215#8, 172#8, 165#8, 201#8, 161#8,
  176#8, 101#8, 95#8, 135#8, 95#8, 38#8, 128#8, 152#8, 136#8, 79#8, 90#8, 39#8, 247#8, 111#8, 195#8, 170#8, 249#8, 213#8, 154#8, 135#8, 248#8, 93#8, 127#8, 231#8,
  57#8, 218#8, 225#8, 193#8, 132#8, 251#8, 117#8, 171#8, 190#8, 221#8, 29#8, 215#8, 117#8, 90#8, 198#8, 198#8, 203#8, 116#8, 36#8, 245#8, 151#8, 77#8, 182#8, 221#8,
  186#8, 51#8, 116#8, 189#8, 222#8, 233#8, 246#8, 232#8, 238#8, 164#8, 132#8, 212#8, 238#8, 159#8, 221#8, 191#8, 21#8, 67#8, 253#8, 231#8, 247#8, 174#8, 199#8, 117#8,
  225#8, 239#8, 53#8, 137#8, 226#8, 233#8, 227#8, 217#8, 161#8, 221#8, 122#8, 186#8, 251#8, 152#8, 186#8, 107#8, 88#8, 153#8, 140#8, 94#8, 133#8, 64#8, 224#8, 232#8,
  174#8, 10#8, 224#8, 170#8, 42#8, 138#8, 111#8, 174#8, 155#8, 227#8, 45#8, 241#8, 5#8, 3#8, 142#8, 0#8, 180#8, 81#8, 211#8, 99#8, 121#8, 111#8, 39#8, 235#8,
  244#8, 181#8, 108#8, 124#8, 228#8, 13#8, 101#8, 239#8, 19#8, 228#8, 201#8, 234#8, 38#8, 245#8, 145#8, 29#8, 49#8, 175#8, 245#8, 248#8, 170#8, 249#8, 123#8, 23#8,
  76#8, 146#8, 55#8, 173#8, 239#8, 123#8, 201#8, 36#8, 146#8, 0#8, 124#8, 106#8, 54#8, 255#8, 47#8, 107#8, 220#8, 215#8, 191#8, 231#8, 127#8, 206#8, 235#8, 205#8,
  87#8, 154#8, 243#8, 85#8, 85#8, 123#8, 110#8, 127#8, 127#8, 3#8, 186#8, 243#8, 123#8, 86#8, 213#8, 123#8, 121#8, 246#8, 125#8, 251#8, 247#8, 205#8, 239#8, 183#8,
  159#8, 126#8, 125#8, 251#8, 212#8, 129#8, 12#8, 94#8, 255#8, 81#8, 199#8, 36#8, 147#8, 0#8, 24#8, 39#8, 197#8, 28#8, 0#8, 88#8, 31#8, 43#8, 246#8, 117#8,
  36#8, 56#8, 68#8, 193#8, 131#8, 156#8, 236#8, 32#8, 144#8, 197#8, 238#8, 2#8, 189#8, 192#8, 21#8, 212#8, 158#8, 55#8, 14#8, 5#8, 245#8, 123#8, 200#8, 7#8,
  194#8, 14#8, 11#8, 169#8, 3#8, 134#8, 45#8, 182#8, 228#8, 227#8, 56#8, 192#8, 28#8, 220#8, 142#8, 56#8, 227#8, 155#8, 1#8, 157#8, 46#8, 143#8, 104#8, 252#8,
  59#8, 239#8, 5#8, 59#8, 223#8, 117#8, 154#8, 50#8, 180#8, 146#8, 72#8, 140#8, 232#8, 94#8, 235#8, 32#8, 106#8, 5#8, 238#8, 1#8, 122#8, 201#8, 62#8, 27#8,
  127#8, 133#8, 237#8, 123#8, 237#8, 70#8, 160#8, 69#8
]
def s0Read (a : Word) : Byte := arrayRead s0Data (a - 16774656#64)
def s0Scope (a : Word) : Bool := decide (16774656 ≤ a.toNat ∧ a.toNat < 16775144)

def s0Cursor0 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774660#64, bits := 0#64, inputPtr := 16774703#64, byte := 0#64 }
def s0Cursor1 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 0#64, inputPtr := 16774709#64, byte := 57344#64 }
def s0Cursor2 : Cursor := { code := 1#64, offset := 1#64, countPtr := 16774663#64, bits := 3#64, inputPtr := 16774716#64, byte := 7104#64 }
def s0Cursor3 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 1#64, inputPtr := 16774722#64, byte := 16384#64 }
def s0Cursor4 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 0#64, inputPtr := 16774729#64, byte := 63488#64 }
def s0Cursor5 : Cursor := { code := 1#64, offset := 4#64, countPtr := 16774664#64, bits := 1#64, inputPtr := 16774735#64, byte := 11136#64 }
def s0Cursor6 : Cursor := { code := 0#64, offset := 8#64, countPtr := 16774666#64, bits := 2#64, inputPtr := 16774743#64, byte := 13376#64 }
def s0Cursor7 : Cursor := { code := 1#64, offset := 4#64, countPtr := 16774664#64, bits := 7#64, inputPtr := 16774750#64, byte := 422#64 }
def s0Cursor8 : Cursor := { code := 0#64, offset := 4#64, countPtr := 16774664#64, bits := 7#64, inputPtr := 16774757#64, byte := 102#64 }
def s0Cursor9 : Cursor := { code := 2#64, offset := 1#64, countPtr := 16774663#64, bits := 7#64, inputPtr := 16774765#64, byte := 46#64 }
def s0Cursor10 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16774663#64, bits := 6#64, inputPtr := 16774772#64, byte := 584#64 }
def s0Cursor11 : Cursor := { code := 1#64, offset := 1#64, countPtr := 16774663#64, bits := 7#64, inputPtr := 16774779#64, byte := 458#64 }
def s0Cursor12 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16774663#64, bits := 5#64, inputPtr := 16774787#64, byte := 696#64 }
def s0Cursor13 : Cursor := { code := 0#64, offset := 4#64, countPtr := 16774664#64, bits := 6#64, inputPtr := 16774794#64, byte := 644#64 }
def s0Cursor14 : Cursor := { code := 2#64, offset := 16#64, countPtr := 16774667#64, bits := 7#64, inputPtr := 16774802#64, byte := 186#64 }
def s0Cursor15 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 2#64, inputPtr := 16774809#64, byte := 4160#64 }
def s0Cursor16 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 7#64, inputPtr := 16774817#64, byte := 46#64 }
def s0Cursor17 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16774663#64, bits := 3#64, inputPtr := 16774824#64, byte := 6688#64 }
def s0Cursor18 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16774663#64, bits := 5#64, inputPtr := 16774831#64, byte := 584#64 }
def s0Cursor19 : Cursor := { code := 6#64, offset := 8#64, countPtr := 16774666#64, bits := 4#64, inputPtr := 16774839#64, byte := 2576#64 }
def s0Cursor20 : Cursor := { code := 5#64, offset := 8#64, countPtr := 16774666#64, bits := 3#64, inputPtr := 16774847#64, byte := 6432#64 }
def s0Cursor21 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 3#64, inputPtr := 16774855#64, byte := 4096#64 }
def s0Cursor22 : Cursor := { code := 1#64, offset := 1#64, countPtr := 16774663#64, bits := 2#64, inputPtr := 16774862#64, byte := 7104#64 }
def s0Cursor23 : Cursor := { code := 3#64, offset := 29#64, countPtr := 16774670#64, bits := 5#64, inputPtr := 16774872#64, byte := 1848#64 }
def s0Cursor24 : Cursor := { code := 1#64, offset := 8#64, countPtr := 16774666#64, bits := 3#64, inputPtr := 16774880#64, byte := 5472#64 }
def s0Cursor25 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 4#64, inputPtr := 16774888#64, byte := 3168#64 }
def s0Cursor26 : Cursor := { code := 1#64, offset := 1#64, countPtr := 16774663#64, bits := 7#64, inputPtr := 16774895#64, byte := 364#64 }
def s0Cursor27 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16774663#64, bits := 2#64, inputPtr := 16774902#64, byte := 14912#64 }
def s0Cursor28 : Cursor := { code := 0#64, offset := 4#64, countPtr := 16774664#64, bits := 6#64, inputPtr := 16774910#64, byte := 636#64 }
def s0Cursor29 : Cursor := { code := 7#64, offset := 8#64, countPtr := 16774666#64, bits := 5#64, inputPtr := 16774920#64, byte := 936#64 }
def s0Cursor30 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 1#64, inputPtr := 16774928#64, byte := 27776#64 }
def s0Cursor31 : Cursor := { code := 2#64, offset := 1#64, countPtr := 16774663#64, bits := 1#64, inputPtr := 16774937#64, byte := 11264#64 }
def s0Cursor32 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 0#64, inputPtr := 16774944#64, byte := 59392#64 }
def s0Cursor33 : Cursor := { code := 6#64, offset := 8#64, countPtr := 16774666#64, bits := 4#64, inputPtr := 16774952#64, byte := 2784#64 }
def s0Cursor34 : Cursor := { code := 4#64, offset := 8#64, countPtr := 16774666#64, bits := 6#64, inputPtr := 16774960#64, byte := 0#64 }
def s0Cursor35 : Cursor := { code := 1#64, offset := 1#64, countPtr := 16774663#64, bits := 5#64, inputPtr := 16774966#64, byte := 888#64 }
def s0Cursor36 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 4#64, inputPtr := 16774974#64, byte := 208#64 }
def s0Cursor37 : Cursor := { code := 1#64, offset := 1#64, countPtr := 16774663#64, bits := 6#64, inputPtr := 16774982#64, byte := 980#64 }
def s0Cursor38 : Cursor := { code := 1#64, offset := 20#64, countPtr := 16774668#64, bits := 0#64, inputPtr := 16774990#64, byte := 63744#64 }
def s0Cursor39 : Cursor := { code := 1#64, offset := 4#64, countPtr := 16774664#64, bits := 5#64, inputPtr := 16774998#64, byte := 984#64 }
def s0Cursor40 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 7#64, inputPtr := 16775005#64, byte := 108#64 }
def s0Cursor41 : Cursor := { code := 0#64, offset := 4#64, countPtr := 16774664#64, bits := 2#64, inputPtr := 16775015#64, byte := 15040#64 }
def s0Cursor42 : Cursor := { code := 4#64, offset := 20#64, countPtr := 16774668#64, bits := 6#64, inputPtr := 16775026#64, byte := 12#64 }
def s0Cursor43 : Cursor := { code := 3#64, offset := 20#64, countPtr := 16774668#64, bits := 7#64, inputPtr := 16775036#64, byte := 502#64 }
def s0Cursor44 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16774662#64, bits := 1#64, inputPtr := 16775046#64, byte := 16512#64 }
def s0Cursor45 : Cursor := { code := 0#64, offset := 6#64, countPtr := 16774665#64, bits := 5#64, inputPtr := 16775054#64, byte := 0#64 }
def s0Cursor46 : Cursor := { code := 1#64, offset := 4#64, countPtr := 16774664#64, bits := 3#64, inputPtr := 16775060#64, byte := 2816#64 }
def s0Cursor47 : Cursor := { code := 2#64, offset := 1#64, countPtr := 16774663#64, bits := 0#64, inputPtr := 16775067#64, byte := 17408#64 }
def s0Cursor48 : Cursor := { code := 1#64, offset := 4#64, countPtr := 16774664#64, bits := 7#64, inputPtr := 16775075#64, byte := 476#64 }
def s0Cursor49 : Cursor := { code := 2#64, offset := 1#64, countPtr := 16774663#64, bits := 5#64, inputPtr := 16775081#64, byte := 1264#64 }
def s0Cursor50 : Cursor := { code := 0#64, offset := 20#64, countPtr := 16774668#64, bits := 3#64, inputPtr := 16775089#64, byte := 6208#64 }
def s0Cursor51 : Cursor := { code := 2#64, offset := 8#64, countPtr := 16774666#64, bits := 6#64, inputPtr := 16775096#64, byte := 728#64 }
def s0Cursor52 : Cursor := { code := 2#64, offset := 1#64, countPtr := 16774663#64, bits := 7#64, inputPtr := 16775104#64, byte := 112#64 }
def s0Cursor53 : Cursor := { code := 3#64, offset := 16#64, countPtr := 16774667#64, bits := 5#64, inputPtr := 16775111#64, byte := 832#64 }
def s0Cursor54 : Cursor := { code := 0#64, offset := 4#64, countPtr := 16774664#64, bits := 0#64, inputPtr := 16775119#64, byte := 39424#64 }
def s0Cursor55 : Cursor := { code := 3#64, offset := 8#64, countPtr := 16774666#64, bits := 5#64, inputPtr := 16775127#64, byte := 1880#64 }
def s0Cursor56 : Cursor := { code := 1#64, offset := 4#64, countPtr := 16774664#64, bits := 5#64, inputPtr := 16775133#64, byte := 976#64 }
def s0Cursor57 : Cursor := { code := 0#64, offset := 4#64, countPtr := 16774664#64, bits := 5#64, inputPtr := 16775142#64, byte := 560#64 }
def s0Cursor58 : Cursor := { code := 1#64, offset := 8#64, countPtr := 16774666#64, bits := 5#64, inputPtr := 16775143#64, byte := 1280#64 }

def s0Out0 : List Byte := [7#8, 7#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 5#8, 4#8, 13#8, 13#8, 13#8, 13#8, 4#8, 1#8]
theorem s0Chunk0 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor0 =
  some (s0Out0, s0Cursor1, 754) := by decide

def s0Out1 : List Byte := [9#8, 1#8, 7#8, 13#8, 14#8, 13#8, 14#8, 1#8, 1#8, 8#8, 13#8, 11#8, 14#8, 7#8, 13#8, 13#8]
theorem s0Chunk1 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor1 =
  some (s0Out1, s0Cursor2, 822) := by decide

def s0Out2 : List Byte := [11#8, 7#8, 13#8, 13#8, 11#8, 7#8, 13#8, 11#8, 13#8, 7#8, 1#8, 14#8, 13#8, 1#8, 1#8, 1#8]
theorem s0Chunk2 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor2 =
  some (s0Out2, s0Cursor3, 780) := by decide

def s0Out3 : List Byte := [1#8, 1#8, 13#8, 13#8, 13#8, 7#8, 1#8, 27#8, 13#8, 1#8, 6#8, 9#8, 3#8, 1#8, 19#8, 1#8]
theorem s0Chunk3 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor3 =
  some (s0Out3, s0Cursor4, 874) := by decide

def s0Out4 : List Byte := [6#8, 1#8, 1#8, 14#8, 14#8, 1#8, 1#8, 1#8, 13#8, 13#8, 13#8, 4#8, 1#8, 1#8, 7#8, 9#8]
theorem s0Chunk4 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor4 =
  some (s0Out4, s0Cursor5, 741) := by decide

def s0Out5 : List Byte := [3#8, 13#8, 27#8, 13#8, 27#8, 13#8, 11#8, 13#8, 25#8, 9#8, 3#8, 1#8, 7#8, 7#8, 1#8, 5#8]
theorem s0Chunk5 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor5 =
  some (s0Out5, s0Cursor6, 955) := by decide

def s0Out6 : List Byte := [7#8, 7#8, 27#8, 7#8, 7#8, 1#8, 7#8, 7#8, 7#8, 14#8, 1#8, 1#8, 11#8, 9#8, 1#8, 9#8]
theorem s0Chunk6 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor6 =
  some (s0Out6, s0Cursor7, 796) := by decide

def s0Out7 : List Byte := [3#8, 13#8, 7#8, 11#8, 1#8, 9#8, 24#8, 7#8, 1#8, 1#8, 11#8, 9#8, 1#8, 7#8, 9#8, 3#8]
theorem s0Chunk7 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor7 =
  some (s0Out7, s0Cursor8, 861) := by decide

def s0Out8 : List Byte := [13#8, 1#8, 28#8, 3#8, 13#8, 13#8, 14#8, 14#8, 14#8, 27#8, 9#8, 3#8, 17#8, 14#8, 17#8, 14#8]
theorem s0Chunk8 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor8 =
  some (s0Out8, s0Cursor9, 968) := by decide

def s0Out9 : List Byte := [1#8, 9#8, 24#8, 1#8, 7#8, 7#8, 1#8, 27#8, 9#8, 1#8, 7#8, 9#8, 3#8, 13#8, 27#8, 7#8]
theorem s0Chunk9 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor9 =
  some (s0Out9, s0Cursor10, 874) := by decide

def s0Out10 : List Byte := [7#8, 7#8, 14#8, 4#8, 1#8, 14#8, 1#8, 1#8, 24#8, 7#8, 9#8, 3#8, 13#8, 13#8, 27#8, 13#8]
theorem s0Chunk10 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor10 =
  some (s0Out10, s0Cursor11, 848) := by decide

def s0Out11 : List Byte := [11#8, 13#8, 9#8, 3#8, 13#8, 13#8, 3#8, 27#8, 18#8, 25#8, 5#8, 1#8, 24#8, 1#8, 14#8, 7#8]
theorem s0Chunk11 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor11 =
  some (s0Out11, s0Cursor12, 994) := by decide

def s0Out12 : List Byte := [9#8, 3#8, 1#8, 7#8, 7#8, 7#8, 7#8, 7#8, 7#8, 14#8, 9#8, 3#8, 13#8, 4#8, 9#8, 3#8]
theorem s0Chunk12 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor12 =
  some (s0Out12, s0Cursor13, 848) := by decide

def s0Out13 : List Byte := [14#8, 1#8, 24#8, 7#8, 1#8, 1#8, 28#8, 3#8, 4#8, 4#8, 9#8, 3#8, 5#8, 1#8, 1#8, 17#8]
theorem s0Chunk13 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor13 =
  some (s0Out13, s0Cursor14, 955) := by decide

def s0Out14 : List Byte := [9#8, 3#8, 13#8, 14#8, 14#8, 1#8, 7#8, 1#8, 13#8, 9#8, 10#8, 13#8, 3#8, 21#8, 5#8, 1#8]
theorem s0Chunk14 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor14 =
  some (s0Out14, s0Cursor15, 926) := by decide

def s0Out15 : List Byte := [7#8, 1#8, 1#8, 7#8, 1#8, 9#8, 27#8, 13#8, 22#8, 7#8, 14#8, 13#8, 5#8, 13#8, 5#8, 1#8]
theorem s0Chunk15 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor15 =
  some (s0Out15, s0Cursor16, 903) := by decide

def s0Out16 : List Byte := [1#8, 9#8, 23#8, 14#8, 9#8, 4#8, 3#8, 13#8, 7#8, 17#8, 14#8, 1#8, 11#8, 7#8, 13#8, 7#8]
theorem s0Chunk16 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor16 =
  some (s0Out16, s0Cursor17, 913) := by decide

def s0Out17 : List Byte := [1#8, 4#8, 9#8, 3#8, 14#8, 1#8, 7#8, 1#8, 7#8, 13#8, 5#8, 1#8, 1#8, 7#8, 17#8, 7#8]
theorem s0Chunk17 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor17 =
  some (s0Out17, s0Cursor18, 835) := by decide

def s0Out18 : List Byte := [7#8, 7#8, 1#8, 27#8, 13#8, 25#8, 28#8, 13#8, 10#8, 13#8, 3#8, 9#8, 3#8, 14#8, 1#8, 27#8]
theorem s0Chunk18 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor18 =
  some (s0Out18, s0Cursor19, 981) := by decide

def s0Out19 : List Byte := [1#8, 13#8, 4#8, 9#8, 3#8, 27#8, 13#8, 1#8, 1#8, 28#8, 3#8, 17#8, 11#8, 7#8, 7#8, 25#8]
theorem s0Chunk19 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor19 =
  some (s0Out19, s0Cursor20, 981) := by decide

def s0Out20 : List Byte := [1#8, 5#8, 1#8, 18#8, 1#8, 1#8, 11#8, 7#8, 9#8, 10#8, 13#8, 3#8, 21#8, 1#8, 5#8, 1#8]
theorem s0Chunk20 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor20 =
  some (s0Out20, s0Cursor21, 968) := by decide

def s0Out21 : List Byte := [1#8, 7#8, 13#8, 1#8, 7#8, 1#8, 14#8, 1#8, 14#8, 17#8, 5#8, 7#8, 13#8, 26#8, 9#8, 13#8]
theorem s0Chunk21 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor21 =
  some (s0Out21, s0Cursor22, 874) := by decide

def s0Out22 : List Byte := [10#8, 13#8, 3#8, 3#8, 21#8, 6#8, 13#8, 1#8, 6#8, 1#8, 1#8, 0#8, 1#8, 9#8, 3#8, 20#8]
theorem s0Chunk22 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor22 =
  some (s0Out22, s0Cursor23, 1143) := by decide

def s0Out23 : List Byte := [1#8, 25#8, 11#8, 18#8, 9#8, 14#8, 1#8, 24#8, 1#8, 4#8, 7#8, 13#8, 28#8, 13#8, 3#8, 6#8]
theorem s0Chunk23 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor23 =
  some (s0Out23, s0Cursor24, 994) := by decide

def s0Out24 : List Byte := [13#8, 9#8, 28#8, 13#8, 3#8, 1#8, 28#8, 3#8, 28#8, 3#8, 3#8, 6#8, 14#8, 13#8, 13#8, 1#8]
theorem s0Chunk24 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor24 =
  some (s0Out24, s0Cursor25, 955) := by decide

def s0Out25 : List Byte := [13#8, 13#8, 1#8, 9#8, 13#8, 3#8, 1#8, 7#8, 7#8, 13#8, 6#8, 14#8, 9#8, 3#8, 13#8, 13#8]
theorem s0Chunk25 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor25 =
  some (s0Out25, s0Cursor26, 822) := by decide

def s0Out26 : List Byte := [13#8, 13#8, 13#8, 13#8, 9#8, 13#8, 3#8, 1#8, 11#8, 9#8, 3#8, 7#8, 32#8, 9#8, 23#8, 7#8]
theorem s0Chunk26 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor26 =
  some (s0Out26, s0Cursor27, 926) := by decide

def s0Out27 : List Byte := [13#8, 28#8, 13#8, 3#8, 1#8, 28#8, 3#8, 14#8, 14#8, 14#8, 1#8, 14#8, 6#8, 1#8, 28#8, 3#8]
theorem s0Chunk27 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor27 =
  some (s0Out27, s0Cursor28, 916) := by decide

def s0Out28 : List Byte := [13#8, 26#8, 9#8, 13#8, 10#8, 3#8, 3#8, 1#8, 13#8, 12#8, 11#8, 12#8, 6#8, 18#8, 1#8, 28#8]
theorem s0Chunk28 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor28 =
  some (s0Out28, s0Cursor29, 1195) := by decide

def s0Out29 : List Byte := [3#8, 10#8, 13#8, 23#8, 14#8, 6#8, 14#8, 7#8, 13#8, 4#8, 9#8, 3#8, 13#8, 4#8, 32#8, 1#8]
theorem s0Chunk29 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor29 =
  some (s0Out29, s0Cursor30, 1020) := by decide

def s0Out30 : List Byte := [5#8, 1#8, 28#8, 3#8, 17#8, 9#8, 3#8, 26#8, 14#8, 4#8, 9#8, 3#8, 13#8, 7#8, 6#8, 14#8]
theorem s0Chunk30 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor30 =
  some (s0Out30, s0Cursor31, 1075) := by decide

def s0Out31 : List Byte := [7#8, 13#8, 1#8, 4#8, 4#8, 9#8, 5#8, 1#8, 3#8, 14#8, 1#8, 1#8, 24#8, 1#8, 27#8, 1#8]
theorem s0Chunk31 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor31 =
  some (s0Out31, s0Cursor32, 874) := by decide

def s0Out32 : List Byte := [3#8, 24#8, 1#8, 3#8, 24#8, 1#8, 3#8, 3#8, 1#8, 3#8, 3#8, 1#8, 3#8, 13#8, 13#8, 27#8]
theorem s0Chunk32 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor32 =
  some (s0Out32, s0Cursor33, 916) := by decide

def s0Out33 : List Byte := [27#8, 13#8, 13#8, 24#8, 11#8, 13#8, 13#8, 24#8, 14#8, 1#8, 7#8, 14#8, 1#8, 1#8, 24#8, 24#8]
theorem s0Chunk33 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor33 =
  some (s0Out33, s0Cursor34, 942) := by decide

def s0Out34 : List Byte := [1#8, 1#8, 1#8, 9#8, 7#8, 1#8, 3#8, 1#8, 27#8, 13#8, 13#8, 1#8, 13#8, 13#8, 11#8, 13#8]
theorem s0Chunk34 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor34 =
  some (s0Out34, s0Cursor35, 767) := by decide

def s0Out35 : List Byte := [13#8, 11#8, 1#8, 2#8, 2#8, 7#8, 6#8, 13#8, 13#8, 1#8, 13#8, 25#8, 11#8, 1#8, 1#8, 1#8]
theorem s0Chunk35 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor35 =
  some (s0Out35, s0Cursor36, 981) := by decide

def s0Out36 : List Byte := [6#8, 14#8, 9#8, 23#8, 14#8, 7#8, 13#8, 25#8, 1#8, 11#8, 1#8, 17#8, 14#8, 7#8, 13#8, 13#8]
theorem s0Chunk36 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor36 =
  some (s0Out36, s0Cursor37, 942) := by decide

def s0Out37 : List Byte := [6#8, 14#8, 14#8, 7#8, 1#8, 27#8, 13#8, 1#8, 13#8, 7#8, 16#8, 13#8, 10#8, 3#8, 3#8, 21#8]
theorem s0Chunk37 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor37 =
  some (s0Out37, s0Cursor38, 1046) := by decide

def s0Out38 : List Byte := [13#8, 18#8, 1#8, 9#8, 3#8, 13#8, 1#8, 14#8, 14#8, 14#8, 13#8, 13#8, 6#8, 9#8, 23#8, 9#8]
theorem s0Chunk38 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor38 =
  some (s0Out38, s0Cursor39, 903) := by decide

def s0Out39 : List Byte := [23#8, 14#8, 14#8, 14#8, 14#8, 14#8, 14#8, 14#8, 14#8, 1#8, 1#8, 1#8, 1#8, 8#8, 6#8, 1#8]
theorem s0Chunk39 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor39 =
  some (s0Out39, s0Cursor40, 835) := by decide

def s0Out40 : List Byte := [13#8, 13#8, 13#8, 31#8, 9#8, 18#8, 9#8, 23#8, 1#8, 6#8, 28#8, 29#8, 28#8, 29#8, 28#8, 3#8]
theorem s0Chunk40 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor40 =
  some (s0Out40, s0Cursor41, 1247) := by decide

def s0Out41 : List Byte := [15#8, 3#8, 3#8, 15#8, 3#8, 15#8, 3#8, 3#8, 3#8, 3#8, 9#8, 18#8, 23#8, 1#8, 30#8, 31#8]
theorem s0Chunk41 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor41 =
  some (s0Out41, s0Cursor42, 1237) := by decide

def s0Out42 : List Byte := [1#8, 1#8, 28#8, 3#8, 15#8, 9#8, 18#8, 3#8, 18#8, 3#8, 9#8, 18#8, 15#8, 32#8, 1#8, 26#8]
theorem s0Chunk42 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor42 =
  some (s0Out42, s0Cursor43, 1169) := by decide

def s0Out43 : List Byte := [32#8, 32#8, 25#8, 9#8, 23#8, 18#8, 15#8, 32#8, 15#8, 32#8, 32#8, 6#8, 1#8, 14#8, 1#8, 1#8]
theorem s0Chunk43 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor43 =
  some (s0Out43, s0Cursor44, 1260) := by decide

def s0Out44 : List Byte := [14#8, 1#8, 4#8, 9#8, 23#8, 22#8, 14#8, 13#8, 14#8, 13#8, 14#8, 14#8, 14#8, 14#8, 14#8, 4#8]
theorem s0Chunk44 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor44 =
  some (s0Out44, s0Cursor45, 916) := by decide

def s0Out45 : List Byte := [1#8, 1#8, 1#8, 1#8, 4#8, 1#8, 14#8, 8#8, 3#8, 1#8, 24#8, 1#8, 1#8, 1#8, 1#8, 9#8]
theorem s0Chunk45 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor45 =
  some (s0Out45, s0Cursor46, 780) := by decide

def s0Out46 : List Byte := [1#8, 1#8, 1#8, 21#8, 7#8, 12#8, 1#8, 27#8, 14#8, 14#8, 14#8, 1#8, 24#8, 7#8, 1#8, 14#8]
theorem s0Chunk46 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor46 =
  some (s0Out46, s0Cursor47, 900) := by decide

def s0Out47 : List Byte := [4#8, 1#8, 4#8, 1#8, 25#8, 11#8, 18#8, 1#8, 7#8, 1#8, 1#8, 14#8, 14#8, 1#8, 4#8, 9#8]
theorem s0Chunk47 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor47 =
  some (s0Out47, s0Cursor48, 877) := by decide

def s0Out48 : List Byte := [23#8, 1#8, 1#8, 1#8, 7#8, 9#8, 23#8, 1#8, 1#8, 1#8, 1#8, 7#8, 9#8, 3#8, 14#8, 14#8]
theorem s0Chunk48 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor48 =
  some (s0Out48, s0Cursor49, 780) := by decide

def s0Out49 : List Byte := [10#8, 23#8, 1#8, 1#8, 24#8, 1#8, 7#8, 22#8, 9#8, 23#8, 14#8, 14#8, 1#8, 1#8, 1#8, 8#8]
theorem s0Chunk49 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor49 =
  some (s0Out49, s0Cursor50, 994) := by decide

def s0Out50 : List Byte := [7#8, 1#8, 1#8, 24#8, 1#8, 9#8, 3#8, 14#8, 14#8, 1#8, 1#8, 24#8, 13#8, 1#8, 7#8, 18#8]
theorem s0Chunk50 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor50 =
  some (s0Out50, s0Cursor51, 822) := by decide

def s0Out51 : List Byte := [18#8, 25#8, 1#8, 24#8, 11#8, 4#8, 4#8, 1#8, 1#8, 1#8, 25#8, 9#8, 14#8, 14#8, 13#8, 14#8]
theorem s0Chunk51 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor51 =
  some (s0Out51, s0Cursor52, 955) := by decide

def s0Out52 : List Byte := [13#8, 14#8, 13#8, 14#8, 13#8, 14#8, 18#8, 1#8, 1#8, 1#8, 11#8, 5#8, 9#8, 3#8, 1#8, 32#8]
theorem s0Chunk52 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor52 =
  some (s0Out52, s0Cursor53, 887) := by decide

def s0Out53 : List Byte := [7#8, 1#8, 31#8, 1#8, 28#8, 28#8, 4#8, 1#8, 3#8, 13#8, 9#8, 23#8, 23#8, 7#8, 11#8, 3#8]
theorem s0Chunk53 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor53 =
  some (s0Out53, s0Cursor54, 1033) := by decide

def s0Out54 : List Byte := [1#8, 11#8, 7#8, 5#8, 14#8, 14#8, 14#8, 14#8, 14#8, 7#8, 1#8, 11#8, 5#8, 1#8, 9#8, 23#8]
theorem s0Chunk54 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor54 =
  some (s0Out54, s0Cursor55, 903) := by decide

def s0Out55 : List Byte := [7#8, 11#8, 1#8, 1#8, 1#8, 6#8, 1#8, 1#8, 1#8, 9#8, 23#8, 1#8, 1#8, 1#8, 1#8, 9#8]
theorem s0Chunk55 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor55 =
  some (s0Out55, s0Cursor56, 754) := by decide

def s0Out56 : List Byte := [6#8, 14#8, 14#8, 14#8, 8#8, 13#8, 13#8, 13#8, 31#8, 1#8, 9#8, 18#8, 9#8, 23#8, 18#8, 3#8]
theorem s0Chunk56 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 16 s0Cursor56 =
  some (s0Out56, s0Cursor57, 1075) := by decide

def s0Out57 : List Byte := [1#8, 6#8]
theorem s0Chunk57 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 2 s0Cursor57 =
  some (s0Out57, s0Cursor58, 121) := by decide

def s0Tail58 : List Byte := []
theorem s0TailProof58 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 0 s0Cursor58 =
  some (s0Tail58, s0Cursor58, 0) := rfl

def s0Tail57 : List Byte := s0Out57 ++ s0Tail58
theorem s0TailProof57 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 2 s0Cursor57 =
  some (s0Tail57, s0Cursor58, 121) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 2 0
    s0Cursor57 s0Out57 s0Cursor58 121
    s0Tail58 s0Cursor58 0 s0Chunk57 s0TailProof58

def s0Tail56 : List Byte := s0Out56 ++ s0Tail57
theorem s0TailProof56 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 18 s0Cursor56 =
  some (s0Tail56, s0Cursor58, 1196) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 2
    s0Cursor56 s0Out56 s0Cursor57 1075
    s0Tail57 s0Cursor58 121 s0Chunk56 s0TailProof57

def s0Tail55 : List Byte := s0Out55 ++ s0Tail56
theorem s0TailProof55 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 34 s0Cursor55 =
  some (s0Tail55, s0Cursor58, 1950) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 18
    s0Cursor55 s0Out55 s0Cursor56 754
    s0Tail56 s0Cursor58 1196 s0Chunk55 s0TailProof56

def s0Tail54 : List Byte := s0Out54 ++ s0Tail55
theorem s0TailProof54 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 50 s0Cursor54 =
  some (s0Tail54, s0Cursor58, 2853) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 34
    s0Cursor54 s0Out54 s0Cursor55 903
    s0Tail55 s0Cursor58 1950 s0Chunk54 s0TailProof55

def s0Tail53 : List Byte := s0Out53 ++ s0Tail54
theorem s0TailProof53 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 66 s0Cursor53 =
  some (s0Tail53, s0Cursor58, 3886) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 50
    s0Cursor53 s0Out53 s0Cursor54 1033
    s0Tail54 s0Cursor58 2853 s0Chunk53 s0TailProof54

def s0Tail52 : List Byte := s0Out52 ++ s0Tail53
theorem s0TailProof52 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 82 s0Cursor52 =
  some (s0Tail52, s0Cursor58, 4773) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 66
    s0Cursor52 s0Out52 s0Cursor53 887
    s0Tail53 s0Cursor58 3886 s0Chunk52 s0TailProof53

def s0Tail51 : List Byte := s0Out51 ++ s0Tail52
theorem s0TailProof51 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 98 s0Cursor51 =
  some (s0Tail51, s0Cursor58, 5728) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 82
    s0Cursor51 s0Out51 s0Cursor52 955
    s0Tail52 s0Cursor58 4773 s0Chunk51 s0TailProof52

def s0Tail50 : List Byte := s0Out50 ++ s0Tail51
theorem s0TailProof50 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 114 s0Cursor50 =
  some (s0Tail50, s0Cursor58, 6550) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 98
    s0Cursor50 s0Out50 s0Cursor51 822
    s0Tail51 s0Cursor58 5728 s0Chunk50 s0TailProof51

def s0Tail49 : List Byte := s0Out49 ++ s0Tail50
theorem s0TailProof49 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 130 s0Cursor49 =
  some (s0Tail49, s0Cursor58, 7544) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 114
    s0Cursor49 s0Out49 s0Cursor50 994
    s0Tail50 s0Cursor58 6550 s0Chunk49 s0TailProof50

def s0Tail48 : List Byte := s0Out48 ++ s0Tail49
theorem s0TailProof48 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 146 s0Cursor48 =
  some (s0Tail48, s0Cursor58, 8324) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 130
    s0Cursor48 s0Out48 s0Cursor49 780
    s0Tail49 s0Cursor58 7544 s0Chunk48 s0TailProof49

def s0Tail47 : List Byte := s0Out47 ++ s0Tail48
theorem s0TailProof47 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 162 s0Cursor47 =
  some (s0Tail47, s0Cursor58, 9201) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 146
    s0Cursor47 s0Out47 s0Cursor48 877
    s0Tail48 s0Cursor58 8324 s0Chunk47 s0TailProof48

def s0Tail46 : List Byte := s0Out46 ++ s0Tail47
theorem s0TailProof46 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 178 s0Cursor46 =
  some (s0Tail46, s0Cursor58, 10101) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 162
    s0Cursor46 s0Out46 s0Cursor47 900
    s0Tail47 s0Cursor58 9201 s0Chunk46 s0TailProof47

def s0Tail45 : List Byte := s0Out45 ++ s0Tail46
theorem s0TailProof45 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 194 s0Cursor45 =
  some (s0Tail45, s0Cursor58, 10881) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 178
    s0Cursor45 s0Out45 s0Cursor46 780
    s0Tail46 s0Cursor58 10101 s0Chunk45 s0TailProof46

def s0Tail44 : List Byte := s0Out44 ++ s0Tail45
theorem s0TailProof44 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 210 s0Cursor44 =
  some (s0Tail44, s0Cursor58, 11797) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 194
    s0Cursor44 s0Out44 s0Cursor45 916
    s0Tail45 s0Cursor58 10881 s0Chunk44 s0TailProof45

def s0Tail43 : List Byte := s0Out43 ++ s0Tail44
theorem s0TailProof43 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 226 s0Cursor43 =
  some (s0Tail43, s0Cursor58, 13057) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 210
    s0Cursor43 s0Out43 s0Cursor44 1260
    s0Tail44 s0Cursor58 11797 s0Chunk43 s0TailProof44

def s0Tail42 : List Byte := s0Out42 ++ s0Tail43
theorem s0TailProof42 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 242 s0Cursor42 =
  some (s0Tail42, s0Cursor58, 14226) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 226
    s0Cursor42 s0Out42 s0Cursor43 1169
    s0Tail43 s0Cursor58 13057 s0Chunk42 s0TailProof43

def s0Tail41 : List Byte := s0Out41 ++ s0Tail42
theorem s0TailProof41 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 258 s0Cursor41 =
  some (s0Tail41, s0Cursor58, 15463) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 242
    s0Cursor41 s0Out41 s0Cursor42 1237
    s0Tail42 s0Cursor58 14226 s0Chunk41 s0TailProof42

def s0Tail40 : List Byte := s0Out40 ++ s0Tail41
theorem s0TailProof40 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 274 s0Cursor40 =
  some (s0Tail40, s0Cursor58, 16710) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 258
    s0Cursor40 s0Out40 s0Cursor41 1247
    s0Tail41 s0Cursor58 15463 s0Chunk40 s0TailProof41

def s0Tail39 : List Byte := s0Out39 ++ s0Tail40
theorem s0TailProof39 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 290 s0Cursor39 =
  some (s0Tail39, s0Cursor58, 17545) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 274
    s0Cursor39 s0Out39 s0Cursor40 835
    s0Tail40 s0Cursor58 16710 s0Chunk39 s0TailProof40

def s0Tail38 : List Byte := s0Out38 ++ s0Tail39
theorem s0TailProof38 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 306 s0Cursor38 =
  some (s0Tail38, s0Cursor58, 18448) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 290
    s0Cursor38 s0Out38 s0Cursor39 903
    s0Tail39 s0Cursor58 17545 s0Chunk38 s0TailProof39

def s0Tail37 : List Byte := s0Out37 ++ s0Tail38
theorem s0TailProof37 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 322 s0Cursor37 =
  some (s0Tail37, s0Cursor58, 19494) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 306
    s0Cursor37 s0Out37 s0Cursor38 1046
    s0Tail38 s0Cursor58 18448 s0Chunk37 s0TailProof38

def s0Tail36 : List Byte := s0Out36 ++ s0Tail37
theorem s0TailProof36 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 338 s0Cursor36 =
  some (s0Tail36, s0Cursor58, 20436) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 322
    s0Cursor36 s0Out36 s0Cursor37 942
    s0Tail37 s0Cursor58 19494 s0Chunk36 s0TailProof37

def s0Tail35 : List Byte := s0Out35 ++ s0Tail36
theorem s0TailProof35 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 354 s0Cursor35 =
  some (s0Tail35, s0Cursor58, 21417) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 338
    s0Cursor35 s0Out35 s0Cursor36 981
    s0Tail36 s0Cursor58 20436 s0Chunk35 s0TailProof36

def s0Tail34 : List Byte := s0Out34 ++ s0Tail35
theorem s0TailProof34 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 370 s0Cursor34 =
  some (s0Tail34, s0Cursor58, 22184) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 354
    s0Cursor34 s0Out34 s0Cursor35 767
    s0Tail35 s0Cursor58 21417 s0Chunk34 s0TailProof35

def s0Tail33 : List Byte := s0Out33 ++ s0Tail34
theorem s0TailProof33 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 386 s0Cursor33 =
  some (s0Tail33, s0Cursor58, 23126) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 370
    s0Cursor33 s0Out33 s0Cursor34 942
    s0Tail34 s0Cursor58 22184 s0Chunk33 s0TailProof34

def s0Tail32 : List Byte := s0Out32 ++ s0Tail33
theorem s0TailProof32 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 402 s0Cursor32 =
  some (s0Tail32, s0Cursor58, 24042) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 386
    s0Cursor32 s0Out32 s0Cursor33 916
    s0Tail33 s0Cursor58 23126 s0Chunk32 s0TailProof33

def s0Tail31 : List Byte := s0Out31 ++ s0Tail32
theorem s0TailProof31 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 418 s0Cursor31 =
  some (s0Tail31, s0Cursor58, 24916) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 402
    s0Cursor31 s0Out31 s0Cursor32 874
    s0Tail32 s0Cursor58 24042 s0Chunk31 s0TailProof32

def s0Tail30 : List Byte := s0Out30 ++ s0Tail31
theorem s0TailProof30 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 434 s0Cursor30 =
  some (s0Tail30, s0Cursor58, 25991) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 418
    s0Cursor30 s0Out30 s0Cursor31 1075
    s0Tail31 s0Cursor58 24916 s0Chunk30 s0TailProof31

def s0Tail29 : List Byte := s0Out29 ++ s0Tail30
theorem s0TailProof29 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 450 s0Cursor29 =
  some (s0Tail29, s0Cursor58, 27011) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 434
    s0Cursor29 s0Out29 s0Cursor30 1020
    s0Tail30 s0Cursor58 25991 s0Chunk29 s0TailProof30

def s0Tail28 : List Byte := s0Out28 ++ s0Tail29
theorem s0TailProof28 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 466 s0Cursor28 =
  some (s0Tail28, s0Cursor58, 28206) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 450
    s0Cursor28 s0Out28 s0Cursor29 1195
    s0Tail29 s0Cursor58 27011 s0Chunk28 s0TailProof29

def s0Tail27 : List Byte := s0Out27 ++ s0Tail28
theorem s0TailProof27 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 482 s0Cursor27 =
  some (s0Tail27, s0Cursor58, 29122) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 466
    s0Cursor27 s0Out27 s0Cursor28 916
    s0Tail28 s0Cursor58 28206 s0Chunk27 s0TailProof28

def s0Tail26 : List Byte := s0Out26 ++ s0Tail27
theorem s0TailProof26 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 498 s0Cursor26 =
  some (s0Tail26, s0Cursor58, 30048) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 482
    s0Cursor26 s0Out26 s0Cursor27 926
    s0Tail27 s0Cursor58 29122 s0Chunk26 s0TailProof27

def s0Tail25 : List Byte := s0Out25 ++ s0Tail26
theorem s0TailProof25 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 514 s0Cursor25 =
  some (s0Tail25, s0Cursor58, 30870) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 498
    s0Cursor25 s0Out25 s0Cursor26 822
    s0Tail26 s0Cursor58 30048 s0Chunk25 s0TailProof26

def s0Tail24 : List Byte := s0Out24 ++ s0Tail25
theorem s0TailProof24 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 530 s0Cursor24 =
  some (s0Tail24, s0Cursor58, 31825) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 514
    s0Cursor24 s0Out24 s0Cursor25 955
    s0Tail25 s0Cursor58 30870 s0Chunk24 s0TailProof25

def s0Tail23 : List Byte := s0Out23 ++ s0Tail24
theorem s0TailProof23 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 546 s0Cursor23 =
  some (s0Tail23, s0Cursor58, 32819) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 530
    s0Cursor23 s0Out23 s0Cursor24 994
    s0Tail24 s0Cursor58 31825 s0Chunk23 s0TailProof24

def s0Tail22 : List Byte := s0Out22 ++ s0Tail23
theorem s0TailProof22 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 562 s0Cursor22 =
  some (s0Tail22, s0Cursor58, 33962) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 546
    s0Cursor22 s0Out22 s0Cursor23 1143
    s0Tail23 s0Cursor58 32819 s0Chunk22 s0TailProof23

def s0Tail21 : List Byte := s0Out21 ++ s0Tail22
theorem s0TailProof21 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 578 s0Cursor21 =
  some (s0Tail21, s0Cursor58, 34836) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 562
    s0Cursor21 s0Out21 s0Cursor22 874
    s0Tail22 s0Cursor58 33962 s0Chunk21 s0TailProof22

def s0Tail20 : List Byte := s0Out20 ++ s0Tail21
theorem s0TailProof20 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 594 s0Cursor20 =
  some (s0Tail20, s0Cursor58, 35804) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 578
    s0Cursor20 s0Out20 s0Cursor21 968
    s0Tail21 s0Cursor58 34836 s0Chunk20 s0TailProof21

def s0Tail19 : List Byte := s0Out19 ++ s0Tail20
theorem s0TailProof19 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 610 s0Cursor19 =
  some (s0Tail19, s0Cursor58, 36785) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 594
    s0Cursor19 s0Out19 s0Cursor20 981
    s0Tail20 s0Cursor58 35804 s0Chunk19 s0TailProof20

def s0Tail18 : List Byte := s0Out18 ++ s0Tail19
theorem s0TailProof18 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 626 s0Cursor18 =
  some (s0Tail18, s0Cursor58, 37766) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 610
    s0Cursor18 s0Out18 s0Cursor19 981
    s0Tail19 s0Cursor58 36785 s0Chunk18 s0TailProof19

def s0Tail17 : List Byte := s0Out17 ++ s0Tail18
theorem s0TailProof17 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 642 s0Cursor17 =
  some (s0Tail17, s0Cursor58, 38601) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 626
    s0Cursor17 s0Out17 s0Cursor18 835
    s0Tail18 s0Cursor58 37766 s0Chunk17 s0TailProof18

def s0Tail16 : List Byte := s0Out16 ++ s0Tail17
theorem s0TailProof16 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 658 s0Cursor16 =
  some (s0Tail16, s0Cursor58, 39514) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 642
    s0Cursor16 s0Out16 s0Cursor17 913
    s0Tail17 s0Cursor58 38601 s0Chunk16 s0TailProof17

def s0Tail15 : List Byte := s0Out15 ++ s0Tail16
theorem s0TailProof15 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 674 s0Cursor15 =
  some (s0Tail15, s0Cursor58, 40417) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 658
    s0Cursor15 s0Out15 s0Cursor16 903
    s0Tail16 s0Cursor58 39514 s0Chunk15 s0TailProof16

def s0Tail14 : List Byte := s0Out14 ++ s0Tail15
theorem s0TailProof14 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 690 s0Cursor14 =
  some (s0Tail14, s0Cursor58, 41343) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 674
    s0Cursor14 s0Out14 s0Cursor15 926
    s0Tail15 s0Cursor58 40417 s0Chunk14 s0TailProof15

def s0Tail13 : List Byte := s0Out13 ++ s0Tail14
theorem s0TailProof13 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 706 s0Cursor13 =
  some (s0Tail13, s0Cursor58, 42298) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 690
    s0Cursor13 s0Out13 s0Cursor14 955
    s0Tail14 s0Cursor58 41343 s0Chunk13 s0TailProof14

def s0Tail12 : List Byte := s0Out12 ++ s0Tail13
theorem s0TailProof12 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 722 s0Cursor12 =
  some (s0Tail12, s0Cursor58, 43146) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 706
    s0Cursor12 s0Out12 s0Cursor13 848
    s0Tail13 s0Cursor58 42298 s0Chunk12 s0TailProof13

def s0Tail11 : List Byte := s0Out11 ++ s0Tail12
theorem s0TailProof11 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 738 s0Cursor11 =
  some (s0Tail11, s0Cursor58, 44140) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 722
    s0Cursor11 s0Out11 s0Cursor12 994
    s0Tail12 s0Cursor58 43146 s0Chunk11 s0TailProof12

def s0Tail10 : List Byte := s0Out10 ++ s0Tail11
theorem s0TailProof10 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 754 s0Cursor10 =
  some (s0Tail10, s0Cursor58, 44988) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 738
    s0Cursor10 s0Out10 s0Cursor11 848
    s0Tail11 s0Cursor58 44140 s0Chunk10 s0TailProof11

def s0Tail9 : List Byte := s0Out9 ++ s0Tail10
theorem s0TailProof9 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 770 s0Cursor9 =
  some (s0Tail9, s0Cursor58, 45862) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 754
    s0Cursor9 s0Out9 s0Cursor10 874
    s0Tail10 s0Cursor58 44988 s0Chunk9 s0TailProof10

def s0Tail8 : List Byte := s0Out8 ++ s0Tail9
theorem s0TailProof8 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 786 s0Cursor8 =
  some (s0Tail8, s0Cursor58, 46830) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 770
    s0Cursor8 s0Out8 s0Cursor9 968
    s0Tail9 s0Cursor58 45862 s0Chunk8 s0TailProof9

def s0Tail7 : List Byte := s0Out7 ++ s0Tail8
theorem s0TailProof7 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 802 s0Cursor7 =
  some (s0Tail7, s0Cursor58, 47691) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 786
    s0Cursor7 s0Out7 s0Cursor8 861
    s0Tail8 s0Cursor58 46830 s0Chunk7 s0TailProof8

def s0Tail6 : List Byte := s0Out6 ++ s0Tail7
theorem s0TailProof6 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 818 s0Cursor6 =
  some (s0Tail6, s0Cursor58, 48487) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 802
    s0Cursor6 s0Out6 s0Cursor7 796
    s0Tail7 s0Cursor58 47691 s0Chunk6 s0TailProof7

def s0Tail5 : List Byte := s0Out5 ++ s0Tail6
theorem s0TailProof5 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 834 s0Cursor5 =
  some (s0Tail5, s0Cursor58, 49442) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 818
    s0Cursor5 s0Out5 s0Cursor6 955
    s0Tail6 s0Cursor58 48487 s0Chunk5 s0TailProof6

def s0Tail4 : List Byte := s0Out4 ++ s0Tail5
theorem s0TailProof4 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 850 s0Cursor4 =
  some (s0Tail4, s0Cursor58, 50183) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 834
    s0Cursor4 s0Out4 s0Cursor5 741
    s0Tail5 s0Cursor58 49442 s0Chunk4 s0TailProof5

def s0Tail3 : List Byte := s0Out3 ++ s0Tail4
theorem s0TailProof3 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 866 s0Cursor3 =
  some (s0Tail3, s0Cursor58, 51057) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 850
    s0Cursor3 s0Out3 s0Cursor4 874
    s0Tail4 s0Cursor58 50183 s0Chunk3 s0TailProof4

def s0Tail2 : List Byte := s0Out2 ++ s0Tail3
theorem s0TailProof2 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 882 s0Cursor2 =
  some (s0Tail2, s0Cursor58, 51837) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 866
    s0Cursor2 s0Out2 s0Cursor3 780
    s0Tail3 s0Cursor58 51057 s0Chunk2 s0TailProof3

def s0Tail1 : List Byte := s0Out1 ++ s0Tail2
theorem s0TailProof1 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 898 s0Cursor1 =
  some (s0Tail1, s0Cursor58, 52659) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 882
    s0Cursor1 s0Out1 s0Cursor2 822
    s0Tail2 s0Cursor58 51837 s0Chunk1 s0TailProof2

def s0Tail0 : List Byte := s0Out0 ++ s0Tail1
theorem s0TailProof0 : checkedDecode s0Scope s0Read 16774660#64 16774670#64 914 s0Cursor0 =
  some (s0Tail0, s0Cursor58, 53413) :=
  checkedDecode_add s0Scope s0Read 16774660#64 16774670#64 16 898
    s0Cursor0 s0Out0 s0Cursor1 754
    s0Tail1 s0Cursor58 52659 s0Chunk0 s0TailProof1

theorem stream0_values :
    (checkedDecode s0Scope s0Read 16774660#64 16774670#64 914 s0Cursor0).map
      (fun result => result.1.map BitVec.toNat) = some YukonR50.Huffman.stream0Decoded := by
  rw [s0TailProof0]
  decide

#print axioms stream0_values

end YukonR50.HuffmanBookFacts

end R50Bundle_HuffmanBookFacts0


section R50Bundle_HuffmanBookFacts1

/-! Bounded exact Word-cursor decoder checks. Each finite proof executes at
most16 decoded bytes. Generic decode_add composes chunks without replaying
preceding chunks. These are model facts, not native boot acceptance. -/
namespace YukonR50.HuffmanBookFacts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.HuffmanWord
open YukonR50.HuffmanScope
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

def s1Data : Array Byte := #[
  69#8, 7#8, 8#8, 31#8, 0#8, 0#8, 3#8, 2#8, 10#8, 9#8, 5#8, 2#8, 0#8, 5#8, 6#8, 10#8, 28#8, 1#8, 2#8, 7#8, 8#8, 9#8, 11#8, 12#8,
  29#8, 30#8, 31#8, 3#8, 13#8, 14#8, 15#8, 16#8, 17#8, 24#8, 25#8, 27#8, 19#8, 21#8, 22#8, 23#8, 26#8, 18#8, 20#8, 16#8, 176#8, 212#8, 108#8, 55#8,
  28#8, 14#8, 67#8, 3#8, 99#8, 169#8, 220#8, 240#8, 89#8, 153#8, 154#8, 162#8, 7#8, 64#8, 78#8, 128#8, 144#8, 192#8, 208#8, 143#8, 76#8, 41#8, 19#8, 66#8,
  5#8, 34#8, 104#8, 64#8, 52#8, 33#8, 80#8, 70#8, 49#8, 132#8, 235#8, 74#8, 234#8, 204#8, 42#8, 44#8, 54#8, 158#8, 243#8, 226#8, 112#8, 156#8, 231#8, 72#8,
  70#8, 49#8, 16#8, 44#8, 78#8, 137#8, 186#8, 233#8, 49#8, 16#8, 104#8, 198#8, 49#8, 132#8, 90#8, 141#8, 235#8, 231#8, 240#8, 255#8, 111#8, 109#8, 245#8, 190#8,
  76#8, 117#8, 240#8, 25#8, 245#8, 240#8, 247#8, 212#8, 255#8, 213#8, 59#8, 82#8, 234#8, 64#8, 244#8, 76#8, 231#8, 57#8, 154#8, 80#8, 65#8, 9#8, 168#8, 14#8,
  253#8, 194#8, 13#8, 220#8, 0#8, 245#8, 89#8, 143#8, 4#8, 252#8, 243#8, 202#8, 80#8, 204#8, 252#8, 61#8, 152#8, 114#8, 39#8, 51#8, 255#8, 50#8, 38#8, 60#8,
  19#8, 243#8, 207#8, 41#8, 72#8, 25#8, 231#8, 209#8, 150#8, 92#8, 60#8, 157#8, 245#8, 125#8, 159#8, 119#8, 206#8, 217#8, 223#8, 34#8, 127#8, 230#8, 103#8, 209#8,
  78#8, 82#8, 114#8, 167#8, 51#8, 255#8, 50#8, 192#8, 9#8, 137#8, 255#8, 206#8, 116#8, 160#8, 51#8, 235#8, 225#8, 239#8, 174#8, 253#8, 194#8, 3#8, 174#8, 207#8,
  224#8, 127#8, 19#8, 251#8, 247#8, 238#8, 193#8, 159#8, 95#8, 15#8, 125#8, 26#8, 118#8, 101#8, 212#8, 129#8, 233#8, 77#8, 124#8, 82#8, 78#8, 175#8, 39#8, 55#8,
  98#8, 138#8, 18#8, 118#8, 145#8, 61#8, 17#8, 57#8, 206#8, 106#8, 148#8, 128#8, 132#8, 32#8, 58#8, 236#8, 204#8, 252#8, 36#8, 162#8, 74#8, 40#8, 36#8, 140#8,
  15#8, 104#8, 46#8, 210#8, 213#8, 103#8, 18#8, 239#8, 24#8, 145#8, 9#8, 99#8, 14#8, 157#8, 223#8, 47#8, 119#8, 197#8, 220#8, 146#8, 63#8, 5#8, 67#8, 50#8,
  82#8, 161#8, 43#8, 195#8, 224#8, 216#8, 65#8, 188#8, 168#8, 134#8, 126#8, 153#8, 159#8, 252#8, 208#8, 155#8, 196#8, 202#8, 50#8, 6#8, 159#8, 139#8, 121#8, 89#8,
  42#8, 166#8, 81#8, 70#8, 168#8, 162#8, 76#8, 21#8, 98#8, 145#8, 34#8, 22#8, 140#8, 23#8, 102#8, 95#8, 137#8, 145#8, 95#8, 191#8, 13#8, 132#8, 13#8, 63#8,
  22#8, 242#8, 162#8, 30#8, 48#8, 132#8, 51#8, 246#8, 127#8, 249#8, 161#8, 158#8, 114#8, 85#8, 12#8, 210#8, 161#8, 41#8, 101#8, 20#8, 65#8, 40#8, 236#8, 55#8,
  165#8, 109#8, 250#8, 213#8, 181#8, 108#8, 213#8, 173#8, 72#8, 44#8, 78#8, 164#8, 146#8, 32#8, 12#8, 231#8, 50#8, 39#8, 57#8, 206#8, 148#8, 34#8, 100#8, 25#8,
  146#8, 149#8, 9#8, 94#8, 22#8, 30#8, 6#8, 242#8, 162#8, 25#8, 161#8, 23#8, 169#8, 245#8, 85#8, 231#8, 165#8, 227#8, 16#8, 48#8, 216#8, 198#8, 113#8, 133#8,
  66#8, 82#8, 161#8, 40#8, 156#8, 18#8, 47#8, 8#8, 198#8, 34#8, 6#8, 40#8, 74#8, 49#8, 138#8, 73#8, 74#8, 65#8, 212#8, 165#8, 32#8, 238#8, 238#8, 92#8,
  147#8, 24#8, 157#8, 1#8, 161#8, 51#8, 84#8, 212#8, 161#8, 7#8, 165#8, 231#8, 123#8, 186#8, 165#8, 238#8, 144#8, 102#8, 77#8, 118#8, 173#8, 85#8, 111#8, 90#8,
  213#8, 196#8, 35#8, 11#8, 54#8, 173#8, 176#8, 222#8, 188#8, 87#8, 144#8, 211#8, 52#8, 102#8, 53#8, 254#8, 132#8, 33#8, 17#8, 8#8, 193#8, 77#8, 122#8, 86#8,
  90#8, 173#8, 150#8, 235#8, 133#8, 202#8, 151#8, 109#8, 70#8, 105#8, 87#8, 251#8, 232#8, 83#8, 102#8, 65#8, 79#8, 253#8, 42#8, 213#8, 3#8, 66#8, 102#8, 169#8,
  169#8, 68#8, 30#8, 201#8, 212#8, 150#8, 53#8, 54#8, 239#8, 190#8, 187#8, 16#8, 184#8, 45#8, 115#8, 169#8, 193#8, 198#8, 51#8, 140#8, 42#8, 41#8, 164#8, 183#8,
  75#8, 12#8, 210#8, 73#8, 164#8, 19#8, 8#8, 60#8, 157#8, 203#8, 220#8, 234#8, 89#8, 182#8, 114#8, 238#8, 197#8, 196#8, 35#8, 8#8, 66#8, 37#8, 120#8, 74#8,
  39#8, 59#8, 13#8, 176#8, 8#8, 70#8, 75#8, 18#8, 214#8, 79#8, 39#8, 119#8, 203#8, 220#8, 236#8, 247#8, 41#8, 18#8, 137#8, 2#8, 17#8, 132#8, 33#8, 30#8,
  67#8, 86#8, 221#8, 216#8, 22#8, 77#8, 99#8, 174#8, 186#8, 146#8, 86#8, 195#8, 107#8, 17#8, 185#8, 219#8, 123#8, 111#8, 110#8, 55#8, 219#8, 139#8, 113#8, 100#8,
  197#8, 234#8, 79#8, 26#8, 215#8, 137#8, 54#8, 251#8, 203#8, 134#8, 226#8, 235#8, 18#8, 91#8, 203#8, 142#8, 111#8, 156#8, 115#8, 158#8, 115#8, 205#8, 243#8, 140#8,
  242#8, 247#8, 72#8, 62#8, 37#8, 39#8, 119#8, 212#8, 216#8, 179#8, 86#8, 167#8, 109#8, 135#8, 34#8, 205#8, 107#8, 89#8, 173#8, 118#8, 195#8, 51#8, 27#8, 172#8,
  20#8, 110#8, 176#8, 87#8, 34#8, 252#8, 227#8, 144#8, 32#8, 221#8, 87#8, 170#8, 212#8, 244#8, 73#8, 9#8, 154#8, 181#8, 66#8, 17#8, 130#8, 170#8, 101#8, 21#8,
  3#8, 209#8, 42#8, 164#8, 38#8, 75#8, 165#8, 11#8, 70#8, 17#8, 16#8, 140#8, 34#8, 208#8, 207#8, 217#8, 255#8, 230#8, 155#8, 13#8, 233#8, 3#8, 53#8, 66#8,
  81#8, 59#8, 147#8, 130#8, 101#8, 25#8, 206#8, 148#8, 83#8, 235#8, 226#8, 93#8, 37#8, 210#8, 234#8, 93#8, 30#8, 250#8, 132#8, 68#8, 37#8, 204#8, 165#8, 180#8,
  165#8, 38#8, 150#8, 146#8, 210#8, 186#8, 91#8, 77#8, 116#8, 223#8, 78#8, 52#8, 26#8, 2#8, 27#8, 74#8, 139#8, 104#8, 33#8, 32#8, 218#8, 87#8, 69#8, 162#8,
  82#8, 173#8, 107#8, 84#8, 171#8, 85#8, 96#8, 32#8, 91#8, 84#8, 218#8, 202#8, 186#8, 189#8, 117#8, 189#8, 181#8, 39#8, 108#8, 29#8, 146#8, 194#8, 82#8, 194#8,
  146#8, 91#8, 229#8, 110#8, 239#8, 119#8, 124#8, 59#8, 229#8, 223#8, 135#8, 123#8, 167#8, 123#8, 224#8, 114#8, 248#8, 119#8, 199#8, 60#8, 228#8, 103#8, 156#8, 147#8,
  156#8, 156#8, 164#8, 146#8, 89#8, 202#8, 119#8, 202#8, 73#8, 101#8, 241#8, 207#8, 57#8, 190#8, 111#8, 124#8, 59#8, 223#8, 35#8, 57#8, 206#8, 29#8, 44#8, 89#8,
  240#8, 114#8, 199#8, 57#8, 88#8, 170#8, 197#8, 173#8, 145#8, 8#8, 198#8, 48#8, 245#8, 177#8, 219#8, 99#8, 254#8, 84#8, 172#8, 148#8, 146#8, 208#8, 72#8, 105#8,
  41#8, 13#8, 37#8, 160#8, 208#8, 104#8, 52#8, 31#8, 214#8, 254#8, 109#8, 42#8, 8#8, 149#8, 63#8, 180#8, 73#8, 74#8, 214#8, 181#8, 24#8, 84#8, 88#8, 106#8,
  53#8, 215#8, 113#8, 192#8, 247#8, 77#8, 189#8, 195#8, 223#8, 62#8, 253#8, 251#8, 254#8, 244#8, 222#8, 171#8, 234#8, 222#8, 189#8, 122#8, 255#8, 17#8, 140#8, 97#8,
  243#8, 232#8, 239#8, 190#8, 207#8, 210#8, 45#8, 247#8, 110#8, 225#8, 248#8, 116#8, 52#8, 26#8, 15#8, 7#8, 179#8, 247#8, 223#8, 178#8, 223#8, 191#8, 126#8, 175#8,
  112#8, 215#8, 205#8, 117#8, 247#8, 176#8, 220#8, 112#8, 57#8, 16#8, 62#8, 45#8, 10#8, 101#8, 83#8, 111#8, 58#8, 232#8, 249#8, 225#8, 30#8, 22#8, 16#8, 94#8,
  229#8, 210#8, 82#8, 100#8, 192#8, 138#8, 139#8, 105#8, 3#8, 245#8, 15#8, 168#8, 253#8, 36#8, 252#8, 37#8, 141#8, 126#8, 253#8, 35#8, 233#8, 132#8, 99#8, 16#8,
  117#8, 90#8, 165#8, 36#8, 100#8, 100#8, 242#8, 148#8, 177#8, 213#8, 214#8, 113#8, 156#8, 203#8, 50#8, 219#8, 47#8, 44#8, 229#8, 229#8, 156#8, 188#8, 179#8, 151#8,
  150#8, 113#8, 135#8, 121#8, 74#8, 247#8, 184#8, 224#8, 114#8, 121#8, 228#8, 243#8, 207#8, 60#8, 239#8, 156#8, 166#8, 231#8, 59#8, 134#8, 109#8, 247#8, 206#8, 252#8,
  243#8, 203#8, 55#8, 41#8, 179#8, 140#8, 172#8, 231#8, 58#8, 166#8, 229#8, 155#8, 118#8, 110#8, 0#8, 224#8, 105#8, 182#8, 131#8, 65#8, 160#8, 208#8, 101#8, 180#8,
  220#8, 114#8, 54#8, 25#8, 198#8, 115#8, 170#8, 224#8, 51#8, 214#8, 246#8, 192#8, 131#8, 181#8, 235#8, 139#8, 75#8, 125#8, 117#8, 145#8, 21#8, 22#8, 211#8, 97#8,
  42#8, 140#8, 182#8, 89#8, 218#8, 239#8, 107#8, 219#8, 54#8, 206#8, 118#8, 216#8, 94#8, 247#8, 190#8, 51#8, 123#8, 227#8, 25#8, 215#8, 89#8, 113#8, 192#8, 64#8,
  113#8
]
def s1Read (a : Word) : Byte := arrayRead s1Data (a - 16775143#64)
def s1Scope (a : Word) : Bool := decide (16775143 ≤ a.toNat ∧ a.toNat < 16776224)

def s1Cursor0 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775147#64, bits := 0#64, inputPtr := 16775186#64, byte := 0#64 }
def s1Cursor1 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 4#64, inputPtr := 16775195#64, byte := 48#64 }
def s1Cursor2 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 2#64, inputPtr := 16775203#64, byte := 10368#64 }
def s1Cursor3 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 7#64, inputPtr := 16775211#64, byte := 286#64 }
def s1Cursor4 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 6#64, inputPtr := 16775219#64, byte := 256#64 }
def s1Cursor5 : Cursor := { code := 4#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16775227#64, byte := 1184#64 }
def s1Cursor6 : Cursor := { code := 0#64, offset := 5#64, countPtr := 16775152#64, bits := 0#64, inputPtr := 16775236#64, byte := 28672#64 }
def s1Cursor7 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 2#64, inputPtr := 16775245#64, byte := 8768#64 }
def s1Cursor8 : Cursor := { code := 0#64, offset := 3#64, countPtr := 16775151#64, bits := 2#64, inputPtr := 16775254#64, byte := 5760#64 }
def s1Cursor9 : Cursor := { code := 6#64, offset := 15#64, countPtr := 16775153#64, bits := 1#64, inputPtr := 16775265#64, byte := 14976#64 }
def s1Cursor10 : Cursor := { code := 2#64, offset := 5#64, countPtr := 16775152#64, bits := 0#64, inputPtr := 16775275#64, byte := 20992#64 }
def s1Cursor11 : Cursor := { code := 0#64, offset := 5#64, countPtr := 16775152#64, bits := 2#64, inputPtr := 16775284#64, byte := 4160#64 }
def s1Cursor12 : Cursor := { code := 0#64, offset := 24#64, countPtr := 16775154#64, bits := 1#64, inputPtr := 16775293#64, byte := 31360#64 }
def s1Cursor13 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 5#64, inputPtr := 16775303#64, byte := 488#64 }
def s1Cursor14 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 5#64, inputPtr := 16775312#64, byte := 152#64 }
def s1Cursor15 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 7#64, inputPtr := 16775322#64, byte := 120#64 }
def s1Cursor16 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 2#64, inputPtr := 16775331#64, byte := 2176#64 }
def s1Cursor17 : Cursor := { code := 3#64, offset := 5#64, countPtr := 16775152#64, bits := 1#64, inputPtr := 16775339#64, byte := 21376#64 }
def s1Cursor18 : Cursor := { code := 4#64, offset := 5#64, countPtr := 16775152#64, bits := 0#64, inputPtr := 16775348#64, byte := 29696#64 }
def s1Cursor19 : Cursor := { code := 7#64, offset := 15#64, countPtr := 16775153#64, bits := 6#64, inputPtr := 16775359#64, byte := 828#64 }
def s1Cursor20 : Cursor := { code := 2#64, offset := 24#64, countPtr := 16775154#64, bits := 6#64, inputPtr := 16775369#64, byte := 60#64 }
def s1Cursor21 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 7#64, inputPtr := 16775378#64, byte := 248#64 }
def s1Cursor22 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 0#64, inputPtr := 16775385#64, byte := 35328#64 }
def s1Cursor23 : Cursor := { code := 4#64, offset := 5#64, countPtr := 16775152#64, bits := 5#64, inputPtr := 16775394#64, byte := 1184#64 }
def s1Cursor24 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 7#64, inputPtr := 16775403#64, byte := 324#64 }
def s1Cursor25 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 2#64, inputPtr := 16775409#64, byte := 6656#64 }
def s1Cursor26 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 5#64, inputPtr := 16775418#64, byte := 72#64 }
def s1Cursor27 : Cursor := { code := 1#64, offset := 3#64, countPtr := 16775151#64, bits := 2#64, inputPtr := 16775426#64, byte := 14080#64 }
def s1Cursor28 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 0#64, inputPtr := 16775433#64, byte := 41216#64 }
def s1Cursor29 : Cursor := { code := 3#64, offset := 24#64, countPtr := 16775154#64, bits := 7#64, inputPtr := 16775443#64, byte := 306#64 }
def s1Cursor30 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 2#64, inputPtr := 16775451#64, byte := 384#64 }
def s1Cursor31 : Cursor := { code := 5#64, offset := 5#64, countPtr := 16775152#64, bits := 5#64, inputPtr := 16775460#64, byte := 1344#64 }
def s1Cursor32 : Cursor := { code := 0#64, offset := 5#64, countPtr := 16775152#64, bits := 5#64, inputPtr := 16775467#64, byte := 176#64 }
def s1Cursor33 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 4#64, inputPtr := 16775476#64, byte := 208#64 }
def s1Cursor34 : Cursor := { code := 0#64, offset := 5#64, countPtr := 16775152#64, bits := 3#64, inputPtr := 16775485#64, byte := 4224#64 }
def s1Cursor35 : Cursor := { code := 3#64, offset := 5#64, countPtr := 16775152#64, bits := 6#64, inputPtr := 16775495#64, byte := 840#64 }
def s1Cursor36 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 2#64, inputPtr := 16775501#64, byte := 2560#64 }
def s1Cursor37 : Cursor := { code := 5#64, offset := 5#64, countPtr := 16775152#64, bits := 3#64, inputPtr := 16775511#64, byte := 5536#64 }
def s1Cursor38 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 3#64, inputPtr := 16775518#64, byte := 384#64 }
def s1Cursor39 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 7#64, inputPtr := 16775527#64, byte := 50#64 }
def s1Cursor40 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 4#64, inputPtr := 16775534#64, byte := 96#64 }
def s1Cursor41 : Cursor := { code := 8#64, offset := 15#64, countPtr := 16775153#64, bits := 3#64, inputPtr := 16775543#64, byte := 7392#64 }
def s1Cursor42 : Cursor := { code := 4#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16775552#64, byte := 1056#64 }
def s1Cursor43 : Cursor := { code := 0#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16775559#64, byte := 128#64 }
def s1Cursor44 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 2#64, inputPtr := 16775567#64, byte := 4672#64 }
def s1Cursor45 : Cursor := { code := 1#64, offset := 3#64, countPtr := 16775151#64, bits := 2#64, inputPtr := 16775575#64, byte := 5888#64 }
def s1Cursor46 : Cursor := { code := 1#64, offset := 15#64, countPtr := 16775153#64, bits := 2#64, inputPtr := 16775583#64, byte := 13568#64 }
def s1Cursor47 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 6#64, inputPtr := 16775592#64, byte := 576#64 }
def s1Cursor48 : Cursor := { code := 5#64, offset := 5#64, countPtr := 16775152#64, bits := 2#64, inputPtr := 16775600#64, byte := 13632#64 }
def s1Cursor49 : Cursor := { code := 5#64, offset := 15#64, countPtr := 16775153#64, bits := 4#64, inputPtr := 16775610#64, byte := 2304#64 }
def s1Cursor50 : Cursor := { code := 0#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16775619#64, byte := 128#64 }
def s1Cursor51 : Cursor := { code := 4#64, offset := 15#64, countPtr := 16775153#64, bits := 4#64, inputPtr := 16775628#64, byte := 2128#64 }
def s1Cursor52 : Cursor := { code := 3#64, offset := 5#64, countPtr := 16775152#64, bits := 0#64, inputPtr := 16775637#64, byte := 21248#64 }
def s1Cursor53 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 1#64, inputPtr := 16775645#64, byte := 8448#64 }
def s1Cursor54 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 4#64, inputPtr := 16775653#64, byte := 2400#64 }
def s1Cursor55 : Cursor := { code := 7#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16775662#64, byte := 1840#64 }
def s1Cursor56 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 1#64, inputPtr := 16775670#64, byte := 20992#64 }
def s1Cursor57 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 4#64, inputPtr := 16775678#64, byte := 128#64 }
def s1Cursor58 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 1#64, inputPtr := 16775686#64, byte := 14592#64 }
def s1Cursor59 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 6#64, inputPtr := 16775695#64, byte := 296#64 }
def s1Cursor60 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 2#64, inputPtr := 16775702#64, byte := 4800#64 }
def s1Cursor61 : Cursor := { code := 7#64, offset := 5#64, countPtr := 16775152#64, bits := 0#64, inputPtr := 16775711#64, byte := 63232#64 }
def s1Cursor62 : Cursor := { code := 1#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16775719#64, byte := 480#64 }
def s1Cursor63 : Cursor := { code := 1#64, offset := 15#64, countPtr := 16775153#64, bits := 5#64, inputPtr := 16775728#64, byte := 1488#64 }
def s1Cursor64 : Cursor := { code := 6#64, offset := 5#64, countPtr := 16775152#64, bits := 7#64, inputPtr := 16775737#64, byte := 222#64 }
def s1Cursor65 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 3#64, inputPtr := 16775746#64, byte := 2528#64 }
def s1Cursor66 : Cursor := { code := 2#64, offset := 5#64, countPtr := 16775152#64, bits := 0#64, inputPtr := 16775756#64, byte := 4608#64 }
def s1Cursor67 : Cursor := { code := 8#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16775767#64, byte := 2240#64 }
def s1Cursor68 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 7#64, inputPtr := 16775776#64, byte := 432#64 }
def s1Cursor69 : Cursor := { code := 6#64, offset := 5#64, countPtr := 16775152#64, bits := 7#64, inputPtr := 16775785#64, byte := 178#64 }
def s1Cursor70 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 6#64, inputPtr := 16775793#64, byte := 440#64 }
def s1Cursor71 : Cursor := { code := 6#64, offset := 15#64, countPtr := 16775153#64, bits := 7#64, inputPtr := 16775802#64, byte := 174#64 }
def s1Cursor72 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 5#64, inputPtr := 16775810#64, byte := 528#64 }
def s1Cursor73 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 5#64, inputPtr := 16775818#64, byte := 336#64 }
def s1Cursor74 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 5#64, inputPtr := 16775826#64, byte := 128#64 }
def s1Cursor75 : Cursor := { code := 4#64, offset := 5#64, countPtr := 16775152#64, bits := 1#64, inputPtr := 16775836#64, byte := 29824#64 }
def s1Cursor76 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 6#64, inputPtr := 16775844#64, byte := 404#64 }
def s1Cursor77 : Cursor := { code := 6#64, offset := 15#64, countPtr := 16775153#64, bits := 3#64, inputPtr := 16775853#64, byte := 6720#64 }
def s1Cursor78 : Cursor := { code := 2#64, offset := 15#64, countPtr := 16775153#64, bits := 3#64, inputPtr := 16775863#64, byte := 5760#64 }
def s1Cursor79 : Cursor := { code := 0#64, offset := 15#64, countPtr := 16775153#64, bits := 4#64, inputPtr := 16775874#64, byte := 1248#64 }
def s1Cursor80 : Cursor := { code := 2#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16775883#64, byte := 512#64 }
def s1Cursor81 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 6#64, inputPtr := 16775892#64, byte := 684#64 }
def s1Cursor82 : Cursor := { code := 1#64, offset := 15#64, countPtr := 16775153#64, bits := 7#64, inputPtr := 16775901#64, byte := 378#64 }
def s1Cursor83 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 0#64, inputPtr := 16775909#64, byte := 49664#64 }
def s1Cursor84 : Cursor := { code := 1#64, offset := 3#64, countPtr := 16775151#64, bits := 4#64, inputPtr := 16775918#64, byte := 1984#64 }
def s1Cursor85 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 7#64, inputPtr := 16775927#64, byte := 228#64 }
def s1Cursor86 : Cursor := { code := 9#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16775936#64, byte := 2496#64 }
def s1Cursor87 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 0#64, inputPtr := 16775943#64, byte := 51712#64 }
def s1Cursor88 : Cursor := { code := 1#64, offset := 3#64, countPtr := 16775151#64, bits := 7#64, inputPtr := 16775953#64, byte := 446#64 }
def s1Cursor89 : Cursor := { code := 9#64, offset := 5#64, countPtr := 16775152#64, bits := 1#64, inputPtr := 16775961#64, byte := 14592#64 }
def s1Cursor90 : Cursor := { code := 1#64, offset := 5#64, countPtr := 16775152#64, bits := 2#64, inputPtr := 16775970#64, byte := 12672#64 }
def s1Cursor91 : Cursor := { code := 2#64, offset := 5#64, countPtr := 16775152#64, bits := 6#64, inputPtr := 16775980#64, byte := 584#64 }
def s1Cursor92 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 7#64, inputPtr := 16775989#64, byte := 208#64 }
def s1Cursor93 : Cursor := { code := 0#64, offset := 29#64, countPtr := 16775155#64, bits := 6#64, inputPtr := 16775999#64, byte := 720#64 }
def s1Cursor94 : Cursor := { code := 1#64, offset := 15#64, countPtr := 16775153#64, bits := 1#64, inputPtr := 16776007#64, byte := 13568#64 }
def s1Cursor95 : Cursor := { code := 1#64, offset := 24#64, countPtr := 16775154#64, bits := 7#64, inputPtr := 16776019#64, byte := 502#64 }
def s1Cursor96 : Cursor := { code := 1#64, offset := 5#64, countPtr := 16775152#64, bits := 6#64, inputPtr := 16776031#64, byte := 388#64 }
def s1Cursor97 : Cursor := { code := 0#64, offset := 5#64, countPtr := 16775152#64, bits := 1#64, inputPtr := 16776041#64, byte := 28800#64 }
def s1Cursor98 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 1#64, inputPtr := 16776051#64, byte := 22784#64 }
def s1Cursor99 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 7#64, inputPtr := 16776063#64, byte := 224#64 }
def s1Cursor100 : Cursor := { code := 6#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16776071#64, byte := 1776#64 }
def s1Cursor101 : Cursor := { code := 2#64, offset := 5#64, countPtr := 16775152#64, bits := 1#64, inputPtr := 16776080#64, byte := 29312#64 }
def s1Cursor102 : Cursor := { code := 1#64, offset := 0#64, countPtr := 16775150#64, bits := 1#64, inputPtr := 16776088#64, byte := 384#64 }
def s1Cursor103 : Cursor := { code := 5#64, offset := 5#64, countPtr := 16775152#64, bits := 6#64, inputPtr := 16776097#64, byte := 504#64 }
def s1Cursor104 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 4#64, inputPtr := 16776106#64, byte := 2640#64 }
def s1Cursor105 : Cursor := { code := 9#64, offset := 5#64, countPtr := 16775152#64, bits := 6#64, inputPtr := 16776115#64, byte := 452#64 }
def s1Cursor106 : Cursor := { code := 9#64, offset := 5#64, countPtr := 16775152#64, bits := 7#64, inputPtr := 16776125#64, byte := 376#64 }
def s1Cursor107 : Cursor := { code := 7#64, offset := 5#64, countPtr := 16775152#64, bits := 3#64, inputPtr := 16776134#64, byte := 5888#64 }
def s1Cursor108 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 4#64, inputPtr := 16776144#64, byte := 2656#64 }
def s1Cursor109 : Cursor := { code := 0#64, offset := 3#64, countPtr := 16775151#64, bits := 3#64, inputPtr := 16776154#64, byte := 1760#64 }
def s1Cursor110 : Cursor := { code := 0#64, offset := 3#64, countPtr := 16775151#64, bits := 2#64, inputPtr := 16776163#64, byte := 9920#64 }
def s1Cursor111 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16775150#64, bits := 0#64, inputPtr := 16776172#64, byte := 40960#64 }
def s1Cursor112 : Cursor := { code := 1#64, offset := 15#64, countPtr := 16775153#64, bits := 3#64, inputPtr := 16776182#64, byte := 5440#64 }
def s1Cursor113 : Cursor := { code := 8#64, offset := 5#64, countPtr := 16775152#64, bits := 4#64, inputPtr := 16776191#64, byte := 2224#64 }
def s1Cursor114 : Cursor := { code := 5#64, offset := 5#64, countPtr := 16775152#64, bits := 7#64, inputPtr := 16776201#64, byte := 280#64 }
def s1Cursor115 : Cursor := { code := 9#64, offset := 5#64, countPtr := 16775152#64, bits := 6#64, inputPtr := 16776210#64, byte := 472#64 }
def s1Cursor116 : Cursor := { code := 1#64, offset := 15#64, countPtr := 16775153#64, bits := 4#64, inputPtr := 16776220#64, byte := 1424#64 }
def s1Cursor117 : Cursor := { code := 2#64, offset := 0#64, countPtr := 16775150#64, bits := 5#64, inputPtr := 16776223#64, byte := 512#64 }

def s1Out0 : List Byte := [0#8, 1#8, 12#8, 0#8, 13#8, 0#8, 14#8, 0#8, 15#8, 0#8, 16#8, 0#8, 17#8, 0#8, 10#8, 0#8]
theorem s1Chunk0 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor0 =
  some (s1Out0, s1Cursor1, 1023) := by decide

def s1Out1 : List Byte := [5#8, 12#8, 5#8, 13#8, 5#8, 15#8, 5#8, 16#8, 5#8, 10#8, 10#8, 10#8, 10#8, 10#8, 11#8, 0#8]
theorem s1Chunk1 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor1 =
  some (s1Out1, s1Cursor2, 994) := by decide

def s1Out2 : List Byte := [1#8, 5#8, 3#8, 0#8, 5#8, 5#8, 3#8, 0#8, 5#8, 5#8, 0#8, 10#8, 0#8, 5#8, 9#8, 5#8]
theorem s1Chunk2 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor2 =
  some (s1Out2, s1Cursor3, 903) := by decide

def s1Out3 : List Byte := [0#8, 19#8, 10#8, 0#8, 9#8, 2#8, 5#8, 9#8, 5#8, 0#8, 0#8, 9#8, 2#8, 5#8, 9#8, 5#8]
theorem s1Chunk3 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor3 =
  some (s1Out3, s1Cursor4, 981) := by decide

def s1Out4 : List Byte := [0#8, 0#8, 5#8, 9#8, 5#8, 0#8, 6#8, 9#8, 0#8, 2#8, 2#8, 2#8, 1#8, 8#8, 11#8, 9#8]
theorem s1Chunk4 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor4 =
  some (s1Out4, s1Cursor5, 994) := by decide

def s1Out5 : List Byte := [11#8, 13#8, 10#8, 10#8, 0#8, 11#8, 0#8, 12#8, 0#8, 14#8, 8#8, 15#8, 8#8, 16#8, 8#8, 1#8]
theorem s1Chunk5 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor5 =
  some (s1Out5, s1Cursor6, 1127) := by decide

def s1Out6 : List Byte := [8#8, 8#8, 8#8, 9#8, 1#8, 2#8, 2#8, 2#8, 0#8, 1#8, 5#8, 10#8, 5#8, 5#8, 3#8, 6#8]
theorem s1Chunk6 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor6 =
  some (s1Out6, s1Cursor7, 1049) := by decide

def s1Out7 : List Byte := [10#8, 24#8, 24#8, 6#8, 10#8, 5#8, 0#8, 1#8, 10#8, 2#8, 2#8, 2#8, 2#8, 1#8, 2#8, 10#8]
theorem s1Chunk7 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor7 =
  some (s1Out7, s1Cursor8, 1075) := by decide

def s1Out8 : List Byte := [9#8, 10#8, 19#8, 22#8, 18#8, 0#8, 20#8, 10#8, 21#8, 10#8, 23#8, 10#8, 22#8, 8#8, 0#8, 24#8]
theorem s1Chunk8 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor8 =
  some (s1Out8, s1Cursor9, 1302) := by decide

def s1Out9 : List Byte := [22#8, 0#8, 5#8, 8#8, 24#8, 22#8, 5#8, 25#8, 24#8, 8#8, 20#8, 6#8, 9#8, 25#8, 6#8, 7#8]
theorem s1Chunk9 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor9 =
  some (s1Out9, s1Cursor10, 1195) := by decide

def s1Out10 : List Byte := [24#8, 7#8, 0#8, 5#8, 24#8, 5#8, 5#8, 8#8, 8#8, 8#8, 8#8, 5#8, 9#8, 9#8, 0#8, 1#8]
theorem s1Chunk10 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor10 =
  some (s1Out10, s1Cursor11, 1049) := by decide

def s1Out11 : List Byte := [6#8, 0#8, 8#8, 6#8, 1#8, 0#8, 25#8, 21#8, 1#8, 1#8, 10#8, 25#8, 1#8, 0#8, 0#8, 19#8]
theorem s1Chunk11 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor11 =
  some (s1Out11, s1Cursor12, 1088) := by decide

def s1Out12 : List Byte := [11#8, 8#8, 0#8, 27#8, 0#8, 8#8, 27#8, 27#8, 27#8, 9#8, 9#8, 5#8, 8#8, 5#8, 22#8, 5#8]
theorem s1Chunk12 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor12 =
  some (s1Out12, s1Cursor13, 1130) := by decide

def s1Out13 : List Byte := [25#8, 5#8, 1#8, 17#8, 0#8, 8#8, 8#8, 5#8, 20#8, 8#8, 5#8, 0#8, 8#8, 0#8, 27#8, 0#8]
theorem s1Chunk13 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor13 =
  some (s1Out13, s1Cursor14, 1075) := by decide

def s1Out14 : List Byte := [8#8, 27#8, 27#8, 27#8, 9#8, 9#8, 1#8, 5#8, 8#8, 31#8, 19#8, 5#8, 7#8, 31#8, 28#8, 0#8]
theorem s1Chunk14 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor14 =
  some (s1Out14, s1Cursor15, 1156) := by decide

def s1Out15 : List Byte := [28#8, 7#8, 28#8, 28#8, 13#8, 28#8, 14#8, 28#8, 15#8, 28#8, 31#8, 14#8, 31#8, 15#8, 31#8, 0#8]
theorem s1Chunk15 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor15 =
  some (s1Out15, s1Cursor16, 1140) := by decide

def s1Out16 : List Byte := [8#8, 20#8, 5#8, 8#8, 5#8, 19#8, 5#8, 6#8, 28#8, 5#8, 6#8, 6#8, 28#8, 5#8, 6#8, 8#8]
theorem s1Chunk16 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor16 =
  some (s1Out16, s1Cursor17, 981) := by decide

def s1Out17 : List Byte := [8#8, 5#8, 20#8, 8#8, 5#8, 10#8, 0#8, 0#8, 0#8, 8#8, 0#8, 8#8, 20#8, 8#8, 8#8, 9#8]
theorem s1Chunk17 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor17 =
  some (s1Out17, s1Cursor18, 1088) := by decide

def s1Out18 : List Byte := [9#8, 0#8, 5#8, 8#8, 24#8, 22#8, 5#8, 25#8, 24#8, 25#8, 21#8, 1#8, 1#8, 0#8, 24#8, 25#8]
theorem s1Chunk18 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor18 =
  some (s1Out18, s1Cursor19, 1211) := by decide

def s1Out19 : List Byte := [5#8, 26#8, 0#8, 5#8, 26#8, 5#8, 5#8, 26#8, 26#8, 26#8, 25#8, 0#8, 5#8, 8#8, 24#8, 22#8]
theorem s1Chunk19 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor19 =
  some (s1Out19, s1Cursor20, 1182) := by decide

def s1Out20 : List Byte := [5#8, 25#8, 24#8, 5#8, 9#8, 25#8, 5#8, 7#8, 24#8, 7#8, 0#8, 5#8, 24#8, 6#8, 8#8, 6#8]
theorem s1Chunk20 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor20 =
  some (s1Out20, s1Cursor21, 1062) := by decide

def s1Out21 : List Byte := [22#8, 6#8, 7#8, 6#8, 28#8, 6#8, 29#8, 7#8, 28#8, 5#8, 29#8, 10#8, 5#8, 6#8, 5#8, 6#8]
theorem s1Chunk21 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor21 =
  some (s1Out21, s1Cursor22, 952) := by decide

def s1Out22 : List Byte := [0#8, 7#8, 28#8, 10#8, 7#8, 5#8, 5#8, 24#8, 5#8, 0#8, 8#8, 8#8, 8#8, 8#8, 6#8, 9#8]
theorem s1Chunk22 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor22 =
  some (s1Out22, s1Cursor23, 1010) := by decide

def s1Out23 : List Byte := [9#8, 1#8, 0#8, 1#8, 1#8, 1#8, 0#8, 24#8, 25#8, 5#8, 8#8, 5#8, 22#8, 5#8, 5#8, 5#8]
theorem s1Chunk23 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor23 =
  some (s1Out23, s1Cursor24, 1049) := by decide

def s1Out24 : List Byte := [6#8, 5#8, 5#8, 5#8, 6#8, 5#8, 6#8, 0#8, 6#8, 6#8, 6#8, 5#8, 1#8, 5#8, 25#8, 6#8]
theorem s1Chunk24 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor24 =
  some (s1Out24, s1Cursor25, 819) := by decide

def s1Out25 : List Byte := [0#8, 6#8, 25#8, 6#8, 6#8, 13#8, 6#8, 31#8, 30#8, 7#8, 25#8, 30#8, 30#8, 7#8, 5#8, 0#8]
theorem s1Chunk25 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor25 =
  some (s1Out25, s1Cursor26, 1036) := by decide

def s1Out26 : List Byte := [6#8, 6#8, 30#8, 30#8, 28#8, 6#8, 28#8, 28#8, 28#8, 31#8, 28#8, 29#8, 28#8, 30#8, 29#8, 28#8]
theorem s1Chunk26 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor26 =
  some (s1Out26, s1Cursor27, 1007) := by decide

def s1Out27 : List Byte := [5#8, 5#8, 5#8, 0#8, 26#8, 0#8, 6#8, 9#8, 5#8, 8#8, 5#8, 5#8, 6#8, 6#8, 9#8, 5#8]
theorem s1Chunk27 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor27 =
  some (s1Out27, s1Cursor28, 887) := by decide

def s1Out28 : List Byte := [5#8, 6#8, 27#8, 5#8, 27#8, 0#8, 14#8, 0#8, 1#8, 10#8, 27#8, 11#8, 0#8, 1#8, 31#8, 23#8]
theorem s1Chunk28 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor28 =
  some (s1Out28, s1Cursor29, 1091) := by decide

def s1Out29 : List Byte := [5#8, 8#8, 5#8, 20#8, 31#8, 9#8, 5#8, 5#8, 29#8, 2#8, 5#8, 7#8, 2#8, 7#8, 0#8, 5#8]
theorem s1Chunk29 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor29 =
  some (s1Out29, s1Cursor30, 1033) := by decide

def s1Out30 : List Byte := [9#8, 26#8, 5#8, 10#8, 27#8, 11#8, 7#8, 6#8, 11#8, 6#8, 10#8, 6#8, 2#8, 6#8, 5#8, 11#8]
theorem s1Chunk30 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor30 =
  some (s1Out30, s1Cursor31, 1036) := by decide

def s1Out31 : List Byte := [6#8, 5#8, 6#8, 5#8, 5#8, 5#8, 1#8, 6#8, 11#8, 2#8, 6#8, 6#8, 5#8, 5#8, 0#8, 1#8]
theorem s1Chunk31 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor31 =
  some (s1Out31, s1Cursor32, 861) := by decide

def s1Out32 : List Byte := [12#8, 2#8, 1#8, 6#8, 25#8, 5#8, 7#8, 26#8, 5#8, 5#8, 7#8, 5#8, 6#8, 26#8, 26#8, 0#8]
theorem s1Chunk32 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor32 =
  some (s1Out32, s1Cursor33, 1088) := by decide

def s1Out33 : List Byte := [14#8, 0#8, 1#8, 5#8, 9#8, 26#8, 5#8, 10#8, 27#8, 11#8, 0#8, 1#8, 27#8, 10#8, 0#8, 1#8]
theorem s1Chunk33 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor33 =
  some (s1Out33, s1Cursor34, 1088) := by decide

def s1Out34 : List Byte := [1#8, 31#8, 23#8, 8#8, 20#8, 31#8, 9#8, 5#8, 8#8, 31#8, 31#8, 5#8, 6#8, 9#8, 5#8, 8#8]
theorem s1Chunk34 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor34 =
  some (s1Out34, s1Cursor35, 1143) := by decide

def s1Out35 : List Byte := [6#8, 6#8, 9#8, 5#8, 5#8, 6#8, 6#8, 31#8, 6#8, 5#8, 6#8, 5#8, 0#8, 5#8, 5#8, 6#8]
theorem s1Chunk35 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor35 =
  some (s1Out35, s1Cursor36, 806) := by decide

def s1Out36 : List Byte := [5#8, 14#8, 0#8, 15#8, 9#8, 11#8, 12#8, 26#8, 12#8, 11#8, 12#8, 11#8, 12#8, 10#8, 11#8, 11#8]
theorem s1Chunk36 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor36 =
  some (s1Out36, s1Cursor37, 1169) := by decide

def s1Out37 : List Byte := [11#8, 5#8, 0#8, 5#8, 10#8, 5#8, 5#8, 13#8, 5#8, 5#8, 5#8, 5#8, 0#8, 1#8, 0#8, 5#8]
theorem s1Chunk37 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor37 =
  some (s1Out37, s1Cursor38, 861) := by decide

def s1Out38 : List Byte := [8#8, 8#8, 8#8, 5#8, 0#8, 8#8, 8#8, 8#8, 8#8, 9#8, 9#8, 5#8, 0#8, 8#8, 5#8, 0#8]
theorem s1Chunk38 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor38 =
  some (s1Out38, s1Cursor39, 1023) := by decide

def s1Out39 : List Byte := [5#8, 8#8, 5#8, 5#8, 6#8, 6#8, 9#8, 5#8, 5#8, 6#8, 27#8, 5#8, 10#8, 0#8, 27#8, 0#8]
theorem s1Chunk39 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor39 =
  some (s1Out39, s1Cursor40, 900) := by decide

def s1Out40 : List Byte := [10#8, 27#8, 11#8, 0#8, 1#8, 31#8, 9#8, 5#8, 0#8, 29#8, 11#8, 5#8, 19#8, 11#8, 6#8, 27#8]
theorem s1Chunk40 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor40 =
  some (s1Out40, s1Cursor41, 1088) := by decide

def s1Out41 : List Byte := [19#8, 6#8, 27#8, 10#8, 5#8, 0#8, 0#8, 30#8, 10#8, 30#8, 30#8, 31#8, 30#8, 30#8, 6#8, 9#8]
theorem s1Chunk41 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor41 =
  some (s1Out41, s1Cursor42, 1062) := by decide

def s1Out42 : List Byte := [5#8, 5#8, 6#8, 6#8, 9#8, 5#8, 5#8, 6#8, 5#8, 5#8, 30#8, 5#8, 5#8, 0#8, 29#8, 1#8]
theorem s1Chunk42 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor42 =
  some (s1Out42, s1Cursor43, 861) := by decide

def s1Out43 : List Byte := [2#8, 2#8, 2#8, 0#8, 1#8, 5#8, 2#8, 6#8, 0#8, 7#8, 2#8, 2#8, 2#8, 6#8, 6#8, 6#8]
theorem s1Chunk43 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor43 =
  some (s1Out43, s1Cursor44, 994) := by decide

def s1Out44 : List Byte := [6#8, 7#8, 7#8, 0#8, 28#8, 6#8, 7#8, 7#8, 7#8, 0#8, 28#8, 28#8, 28#8, 28#8, 5#8, 28#8]
theorem s1Chunk44 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor44 =
  some (s1Out44, s1Cursor45, 968) := by decide

def s1Out45 : List Byte := [5#8, 5#8, 5#8, 2#8, 2#8, 5#8, 3#8, 0#8, 5#8, 9#8, 5#8, 5#8, 8#8, 6#8, 9#8, 13#8]
theorem s1Chunk45 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor45 =
  some (s1Out45, s1Cursor46, 968) := by decide

def s1Out46 : List Byte := [5#8, 6#8, 0#8, 1#8, 28#8, 9#8, 29#8, 8#8, 29#8, 29#8, 28#8, 6#8, 9#8, 29#8, 29#8, 6#8]
theorem s1Chunk46 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor46 =
  some (s1Out46, s1Cursor47, 1023) := by decide

def s1Out47 : List Byte := [6#8, 0#8, 10#8, 10#8, 6#8, 10#8, 29#8, 10#8, 11#8, 11#8, 6#8, 11#8, 29#8, 11#8, 11#8, 11#8]
theorem s1Chunk47 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor47 =
  some (s1Out47, s1Cursor48, 1020) := by decide

def s1Out48 : List Byte := [28#8, 0#8, 1#8, 2#8, 1#8, 12#8, 10#8, 13#8, 10#8, 14#8, 0#8, 15#8, 11#8, 16#8, 11#8, 17#8]
theorem s1Chunk48 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor48 =
  some (s1Out48, s1Cursor49, 1156) := by decide

def s1Out49 : List Byte := [0#8, 10#8, 8#8, 5#8, 9#8, 10#8, 10#8, 5#8, 11#8, 18#8, 1#8, 1#8, 1#8, 2#8, 0#8, 1#8]
theorem s1Chunk49 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor49 =
  some (s1Out49, s1Cursor50, 1075) := by decide

def s1Out50 : List Byte := [2#8, 1#8, 6#8, 8#8, 6#8, 19#8, 6#8, 12#8, 6#8, 13#8, 6#8, 14#8, 6#8, 15#8, 6#8, 16#8]
theorem s1Chunk50 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor50 =
  some (s1Out50, s1Cursor51, 1075) := by decide

def s1Out51 : List Byte := [6#8, 17#8, 6#8, 7#8, 25#8, 10#8, 9#8, 10#8, 10#8, 7#8, 11#8, 18#8, 23#8, 0#8, 6#8, 8#8]
theorem s1Chunk51 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor51 =
  some (s1Out51, s1Cursor52, 1127) := by decide

def s1Out52 : List Byte := [10#8, 10#8, 6#8, 0#8, 6#8, 8#8, 20#8, 6#8, 6#8, 11#8, 11#8, 6#8, 0#8, 5#8, 9#8, 5#8]
theorem s1Chunk52 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor52 =
  some (s1Out52, s1Cursor53, 955) := by decide

def s1Out53 : List Byte := [5#8, 8#8, 6#8, 9#8, 13#8, 5#8, 6#8, 5#8, 0#8, 5#8, 25#8, 5#8, 5#8, 13#8, 5#8, 5#8]
theorem s1Chunk53 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor53 =
  some (s1Out53, s1Cursor54, 929) := by decide

def s1Out54 : List Byte := [10#8, 5#8, 11#8, 5#8, 12#8, 25#8, 25#8, 24#8, 25#8, 0#8, 1#8, 29#8, 0#8, 5#8, 10#8, 29#8]
theorem s1Chunk54 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor54 =
  some (s1Out54, s1Cursor55, 1075) := by decide

def s1Out55 : List Byte := [5#8, 13#8, 5#8, 30#8, 5#8, 30#8, 30#8, 31#8, 30#8, 30#8, 6#8, 9#8, 6#8, 8#8, 6#8, 6#8]
theorem s1Chunk55 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor55 =
  some (s1Out55, s1Cursor56, 1007) := by decide

def s1Out56 : List Byte := [6#8, 15#8, 6#8, 6#8, 30#8, 10#8, 10#8, 7#8, 6#8, 6#8, 10#8, 7#8, 0#8, 6#8, 10#8, 0#8]
theorem s1Chunk56 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor56 =
  some (s1Out56, s1Cursor57, 929) := by decide

def s1Out57 : List Byte := [1#8, 28#8, 7#8, 28#8, 28#8, 5#8, 28#8, 29#8, 5#8, 13#8, 5#8, 10#8, 10#8, 14#8, 28#8, 5#8]
theorem s1Chunk57 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor57 =
  some (s1Out57, s1Cursor58, 1007) := by decide

def s1Out58 : List Byte := [28#8, 28#8, 10#8, 5#8, 28#8, 0#8, 1#8, 2#8, 1#8, 1#8, 1#8, 2#8, 5#8, 6#8, 27#8, 5#8]
theorem s1Chunk58 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor58 =
  some (s1Out58, s1Cursor59, 1010) := by decide

def s1Out59 : List Byte := [5#8, 6#8, 5#8, 5#8, 31#8, 14#8, 0#8, 14#8, 30#8, 0#8, 5#8, 0#8, 6#8, 5#8, 7#8, 6#8]
theorem s1Chunk59 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor59 =
  some (s1Out59, s1Cursor60, 913) := by decide

def s1Out60 : List Byte := [30#8, 7#8, 13#8, 7#8, 28#8, 7#8, 28#8, 28#8, 28#8, 31#8, 28#8, 29#8, 5#8, 14#8, 28#8, 29#8]
theorem s1Chunk60 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor60 =
  some (s1Out60, s1Cursor61, 1101) := by decide

def s1Out61 : List Byte := [5#8, 6#8, 6#8, 5#8, 5#8, 6#8, 5#8, 5#8, 0#8, 0#8, 1#8, 2#8, 1#8, 1#8, 1#8, 2#8]
theorem s1Chunk61 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor61 =
  some (s1Out61, s1Cursor62, 916) := by decide

def s1Out62 : List Byte := [17#8, 0#8, 10#8, 11#8, 12#8, 25#8, 12#8, 0#8, 5#8, 10#8, 6#8, 10#8, 12#8, 5#8, 13#8, 13#8]
theorem s1Chunk62 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor62 =
  some (s1Out62, s1Cursor63, 1062) := by decide

def s1Out63 : List Byte := [13#8, 5#8, 5#8, 5#8, 6#8, 14#8, 0#8, 14#8, 12#8, 5#8, 0#8, 15#8, 5#8, 14#8, 15#8, 12#8]
theorem s1Chunk63 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor63 =
  some (s1Out63, s1Cursor64, 1049) := by decide

def s1Out64 : List Byte := [15#8, 12#8, 16#8, 15#8, 14#8, 16#8, 12#8, 16#8, 12#8, 6#8, 10#8, 5#8, 28#8, 11#8, 5#8, 5#8]
theorem s1Chunk64 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor64 =
  some (s1Out64, s1Cursor65, 1127) := by decide

def s1Out65 : List Byte := [16#8, 13#8, 11#8, 16#8, 7#8, 10#8, 15#8, 15#8, 7#8, 16#8, 10#8, 16#8, 29#8, 6#8, 30#8, 7#8]
theorem s1Chunk65 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor65 =
  some (s1Out65, s1Cursor66, 1221) := by decide

def s1Out66 : List Byte := [6#8, 15#8, 7#8, 16#8, 17#8, 29#8, 31#8, 30#8, 17#8, 31#8, 17#8, 31#8, 17#8, 29#8, 31#8, 30#8]
theorem s1Chunk66 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor66 =
  some (s1Out66, s1Cursor67, 1237) := by decide

def s1Out67 : List Byte := [31#8, 17#8, 28#8, 29#8, 6#8, 6#8, 0#8, 28#8, 30#8, 7#8, 7#8, 28#8, 28#8, 28#8, 13#8, 5#8]
theorem s1Chunk67 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor67 =
  some (s1Out67, s1Cursor68, 1036) := by decide

def s1Out68 : List Byte := [12#8, 5#8, 10#8, 10#8, 11#8, 11#8, 5#8, 14#8, 14#8, 0#8, 17#8, 0#8, 12#8, 10#8, 12#8, 12#8]
theorem s1Chunk68 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor68 =
  some (s1Out68, s1Cursor69, 1075) := by decide

def s1Out69 : List Byte := [12#8, 10#8, 12#8, 29#8, 10#8, 30#8, 10#8, 10#8, 10#8, 5#8, 29#8, 6#8, 30#8, 5#8, 6#8, 5#8]
theorem s1Chunk69 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor69 =
  some (s1Out69, s1Cursor70, 981) := by decide

def s1Out70 : List Byte := [29#8, 6#8, 30#8, 5#8, 6#8, 17#8, 0#8, 29#8, 17#8, 30#8, 17#8, 0#8, 0#8, 1#8, 10#8, 24#8]
theorem s1Chunk70 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor70 =
  some (s1Out70, s1Cursor71, 1062) := by decide

def s1Out71 : List Byte := [11#8, 24#8, 11#8, 11#8, 5#8, 24#8, 5#8, 5#8, 5#8, 0#8, 6#8, 10#8, 10#8, 11#8, 11#8, 6#8]
theorem s1Chunk71 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor71 =
  some (s1Out71, s1Cursor72, 994) := by decide

def s1Out72 : List Byte := [0#8, 1#8, 2#8, 1#8, 6#8, 11#8, 6#8, 10#8, 6#8, 2#8, 6#8, 1#8, 5#8, 24#8, 5#8, 5#8]
theorem s1Chunk72 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor72 =
  some (s1Out72, s1Cursor73, 968) := by decide

def s1Out73 : List Byte := [6#8, 11#8, 5#8, 0#8, 6#8, 10#8, 6#8, 6#8, 24#8, 6#8, 1#8, 12#8, 2#8, 1#8, 2#8, 0#8]
theorem s1Chunk73 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor73 =
  some (s1Out73, s1Cursor74, 968) := by decide

def s1Out74 : List Byte := [1#8, 2#8, 1#8, 2#8, 10#8, 1#8, 31#8, 23#8, 8#8, 20#8, 31#8, 9#8, 14#8, 0#8, 15#8, 9#8]
theorem s1Chunk74 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor74 =
  some (s1Out74, s1Cursor75, 1234) := by decide

def s1Out75 : List Byte := [1#8, 5#8, 8#8, 6#8, 9#8, 5#8, 5#8, 6#8, 5#8, 5#8, 15#8, 5#8, 5#8, 30#8, 5#8, 5#8]
theorem s1Chunk75 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor75 =
  some (s1Out75, s1Cursor76, 903) := by decide

def s1Out76 : List Byte := [7#8, 2#8, 8#8, 8#8, 9#8, 9#8, 6#8, 8#8, 24#8, 22#8, 6#8, 6#8, 24#8, 6#8, 6#8, 24#8]
theorem s1Chunk76 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor76 =
  some (s1Out76, s1Cursor77, 1114) := by decide

def s1Out77 : List Byte := [6#8, 24#8, 7#8, 24#8, 5#8, 25#8, 24#8, 1#8, 2#8, 0#8, 1#8, 7#8, 17#8, 7#8, 7#8, 14#8]
theorem s1Chunk77 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor77 =
  some (s1Out77, s1Cursor78, 1182) := by decide

def s1Out78 : List Byte := [7#8, 7#8, 7#8, 10#8, 7#8, 3#8, 7#8, 3#8, 11#8, 3#8, 12#8, 3#8, 13#8, 3#8, 15#8, 3#8]
theorem s1Chunk78 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor78 =
  some (s1Out78, s1Cursor79, 1276) := by decide

def s1Out79 : List Byte := [16#8, 3#8, 0#8, 3#8, 0#8, 5#8, 0#8, 10#8, 3#8, 11#8, 0#8, 12#8, 3#8, 0#8, 1#8, 7#8]
theorem s1Chunk79 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor79 =
  some (s1Out79, s1Cursor80, 1075) := by decide

def s1Out80 : List Byte := [0#8, 10#8, 3#8, 11#8, 3#8, 6#8, 3#8, 6#8, 6#8, 7#8, 11#8, 11#8, 11#8, 11#8, 6#8, 6#8]
theorem s1Chunk80 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor80 =
  some (s1Out80, s1Cursor81, 1049) := by decide

def s1Out81 : List Byte := [11#8, 11#8, 6#8, 12#8, 0#8, 0#8, 1#8, 5#8, 10#8, 13#8, 6#8, 10#8, 13#8, 7#8, 11#8, 13#8]
theorem s1Chunk81 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor81 =
  some (s1Out81, s1Cursor82, 1062) := by decide

def s1Out82 : List Byte := [28#8, 11#8, 13#8, 29#8, 12#8, 13#8, 5#8, 5#8, 14#8, 30#8, 5#8, 14#8, 6#8, 6#8, 30#8, 6#8]
theorem s1Chunk82 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor82 =
  some (s1Out82, s1Cursor83, 1059) := by decide

def s1Out83 : List Byte := [6#8, 7#8, 30#8, 6#8, 7#8, 6#8, 6#8, 15#8, 31#8, 6#8, 15#8, 28#8, 28#8, 29#8, 28#8, 28#8]
theorem s1Chunk83 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor83 =
  some (s1Out83, s1Cursor84, 1023) := by decide

def s1Out84 : List Byte := [30#8, 28#8, 28#8, 31#8, 28#8, 28#8, 16#8, 28#8, 28#8, 29#8, 6#8, 28#8, 28#8, 29#8, 30#8, 0#8]
theorem s1Chunk84 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor84 =
  some (s1Out84, s1Cursor85, 1036) := by decide

def s1Out85 : List Byte := [17#8, 28#8, 30#8, 28#8, 28#8, 30#8, 17#8, 17#8, 31#8, 0#8, 31#8, 17#8, 31#8, 5#8, 5#8, 31#8]
theorem s1Chunk85 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor85 =
  some (s1Out85, s1Cursor86, 1114) := by decide

def s1Out86 : List Byte := [31#8, 5#8, 31#8, 6#8, 6#8, 6#8, 6#8, 6#8, 6#8, 31#8, 31#8, 6#8, 28#8, 28#8, 31#8, 6#8]
theorem s1Chunk86 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor86 =
  some (s1Out86, s1Cursor87, 913) := by decide

def s1Out87 : List Byte := [6#8, 6#8, 6#8, 31#8, 28#8, 30#8, 17#8, 17#8, 31#8, 29#8, 31#8, 29#8, 29#8, 30#8, 28#8, 28#8]
theorem s1Chunk87 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor87 =
  some (s1Out87, s1Cursor88, 1091) := by decide

def s1Out88 : List Byte := [29#8, 31#8, 0#8, 31#8, 31#8, 31#8, 30#8, 28#8, 6#8, 6#8, 30#8, 12#8, 28#8, 30#8, 5#8, 31#8]
theorem s1Chunk88 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor88 =
  some (s1Out88, s1Cursor89, 1046) := by decide

def s1Out89 : List Byte := [10#8, 5#8, 31#8, 31#8, 6#8, 30#8, 11#8, 6#8, 30#8, 12#8, 12#8, 31#8, 0#8, 1#8, 2#8, 2#8]
theorem s1Chunk89 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor89 =
  some (s1Out89, s1Cursor90, 1062) := by decide

def s1Out90 : List Byte := [2#8, 1#8, 19#8, 14#8, 5#8, 14#8, 14#8, 5#8, 20#8, 5#8, 6#8, 7#8, 12#8, 6#8, 6#8, 7#8]
theorem s1Chunk90 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor90 =
  some (s1Out90, s1Cursor91, 1130) := by decide

def s1Out91 : List Byte := [6#8, 6#8, 3#8, 0#8, 7#8, 0#8, 3#8, 7#8, 7#8, 0#8, 3#8, 7#8, 3#8, 0#8, 3#8, 0#8]
theorem s1Chunk91 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor91 =
  some (s1Out91, s1Cursor92, 1062) := by decide

def s1Out92 : List Byte := [3#8, 0#8, 3#8, 0#8, 18#8, 12#8, 18#8, 10#8, 3#8, 11#8, 0#8, 5#8, 0#8, 7#8, 9#8, 18#8]
theorem s1Chunk92 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor92 =
  some (s1Out92, s1Cursor93, 1195) := by decide

def s1Out93 : List Byte := [3#8, 6#8, 6#8, 6#8, 7#8, 12#8, 12#8, 12#8, 9#8, 10#8, 0#8, 11#8, 0#8, 12#8, 0#8, 13#8]
theorem s1Chunk93 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor93 =
  some (s1Out93, s1Cursor94, 1033) := by decide

def s1Out94 : List Byte := [0#8, 13#8, 13#8, 15#8, 0#8, 16#8, 0#8, 21#8, 9#8, 14#8, 21#8, 1#8, 21#8, 17#8, 21#8, 21#8]
theorem s1Chunk94 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor94 =
  some (s1Out94, s1Cursor95, 1318) := by decide

def s1Out95 : List Byte := [21#8, 18#8, 19#8, 10#8, 19#8, 11#8, 19#8, 12#8, 19#8, 19#8, 19#8, 20#8, 0#8, 2#8, 2#8, 2#8]
theorem s1Chunk95 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor95 =
  some (s1Out95, s1Cursor96, 1409) := by decide

def s1Out96 : List Byte := [1#8, 22#8, 23#8, 0#8, 25#8, 25#8, 25#8, 5#8, 23#8, 5#8, 0#8, 12#8, 23#8, 14#8, 25#8, 1#8]
theorem s1Chunk96 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor96 =
  some (s1Out96, s1Cursor97, 1247) := by decide

def s1Out97 : List Byte := [26#8, 0#8, 24#8, 0#8, 3#8, 0#8, 3#8, 0#8, 27#8, 0#8, 21#8, 5#8, 23#8, 21#8, 21#8, 5#8]
theorem s1Chunk97 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor97 =
  some (s1Out97, s1Cursor98, 1182) := by decide

def s1Out98 : List Byte := [10#8, 26#8, 26#8, 26#8, 11#8, 25#8, 1#8, 13#8, 27#8, 13#8, 13#8, 21#8, 14#8, 0#8, 15#8, 0#8]
theorem s1Chunk98 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor98 =
  some (s1Out98, s1Cursor99, 1318) := by decide

def s1Out99 : List Byte := [16#8, 0#8, 17#8, 0#8, 1#8, 5#8, 27#8, 6#8, 3#8, 5#8, 6#8, 10#8, 6#8, 11#8, 5#8, 12#8]
theorem s1Chunk99 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor99 =
  some (s1Out99, s1Cursor100, 1007) := by decide

def s1Out100 : List Byte := [27#8, 24#8, 24#8, 5#8, 27#8, 27#8, 5#8, 0#8, 27#8, 5#8, 10#8, 0#8, 1#8, 6#8, 21#8, 7#8]
theorem s1Chunk100 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor100 =
  some (s1Out100, s1Cursor101, 1114) := by decide

def s1Out101 : List Byte := [24#8, 6#8, 6#8, 7#8, 10#8, 6#8, 10#8, 0#8, 5#8, 0#8, 11#8, 0#8, 12#8, 3#8, 1#8, 5#8]
theorem s1Chunk101 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor101 =
  some (s1Out101, s1Cursor102, 968) := by decide

def s1Out102 : List Byte := [23#8, 6#8, 0#8, 23#8, 6#8, 5#8, 23#8, 5#8, 5#8, 5#8, 22#8, 5#8, 5#8, 10#8, 5#8, 11#8]
theorem s1Chunk102 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor102 =
  some (s1Out102, s1Cursor103, 1010) := by decide

def s1Out103 : List Byte := [23#8, 23#8, 5#8, 0#8, 23#8, 5#8, 1#8, 2#8, 2#8, 2#8, 0#8, 5#8, 13#8, 6#8, 13#8, 6#8]
theorem s1Chunk103 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor103 =
  some (s1Out103, s1Cursor104, 1101) := by decide

def s1Out104 : List Byte := [6#8, 7#8, 6#8, 5#8, 7#8, 5#8, 7#8, 28#8, 7#8, 7#8, 7#8, 30#8, 24#8, 29#8, 6#8, 31#8]
theorem s1Chunk104 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor104 =
  some (s1Out104, s1Cursor105, 1049) := by decide

def s1Out105 : List Byte := [30#8, 31#8, 31#8, 7#8, 31#8, 7#8, 14#8, 31#8, 28#8, 7#8, 31#8, 31#8, 28#8, 7#8, 31#8, 31#8]
theorem s1Chunk105 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor105 =
  some (s1Out105, s1Cursor106, 1169) := by decide

def s1Out106 : List Byte := [28#8, 7#8, 31#8, 31#8, 28#8, 7#8, 31#8, 30#8, 30#8, 28#8, 28#8, 7#8, 7#8, 29#8, 29#8, 29#8]
theorem s1Chunk106 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor106 =
  some (s1Out106, s1Cursor107, 1127) := by decide

def s1Out107 : List Byte := [0#8, 16#8, 0#8, 17#8, 5#8, 17#8, 17#8, 5#8, 17#8, 17#8, 17#8, 17#8, 15#8, 31#8, 31#8, 6#8]
theorem s1Chunk107 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor107 =
  some (s1Out107, s1Cursor108, 1169) := by decide

def s1Out108 : List Byte := [10#8, 17#8, 31#8, 15#8, 0#8, 10#8, 10#8, 15#8, 15#8, 31#8, 15#8, 17#8, 17#8, 17#8, 10#8, 10#8]
theorem s1Chunk108 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor108 =
  some (s1Out108, s1Cursor109, 1195) := by decide

def s1Out109 : List Byte := [17#8, 6#8, 10#8, 31#8, 30#8, 31#8, 6#8, 31#8, 31#8, 31#8, 13#8, 6#8, 10#8, 17#8, 10#8, 10#8]
theorem s1Chunk109 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor109 =
  some (s1Out109, s1Cursor110, 1088) := by decide

def s1Out110 : List Byte := [15#8, 10#8, 10#8, 16#8, 0#8, 0#8, 16#8, 0#8, 3#8, 14#8, 3#8, 0#8, 3#8, 0#8, 3#8, 0#8]
theorem s1Chunk110 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor110 =
  some (s1Out110, s1Cursor111, 1101) := by decide

def s1Out111 : List Byte := [3#8, 0#8, 31#8, 10#8, 3#8, 15#8, 0#8, 17#8, 0#8, 14#8, 0#8, 31#8, 30#8, 31#8, 31#8, 13#8]
theorem s1Chunk111 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor111 =
  some (s1Out111, s1Cursor112, 1143) := by decide

def s1Out112 : List Byte := [6#8, 16#8, 0#8, 10#8, 28#8, 11#8, 29#8, 12#8, 30#8, 0#8, 1#8, 28#8, 10#8, 29#8, 11#8, 30#8]
theorem s1Chunk112 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor112 =
  some (s1Out112, s1Cursor113, 1062) := by decide

def s1Out113 : List Byte := [12#8, 7#8, 15#8, 13#8, 13#8, 7#8, 5#8, 0#8, 11#8, 0#8, 12#8, 3#8, 14#8, 0#8, 7#8, 11#8]
theorem s1Chunk113 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor113 =
  some (s1Out113, s1Cursor114, 1143) := by decide

def s1Out114 : List Byte := [0#8, 31#8, 10#8, 31#8, 10#8, 28#8, 10#8, 29#8, 28#8, 12#8, 29#8, 12#8, 31#8, 12#8, 31#8, 31#8]
theorem s1Chunk114 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor114 =
  some (s1Out114, s1Cursor115, 1088) := by decide

def s1Out115 : List Byte := [14#8, 14#8, 0#8, 29#8, 29#8, 29#8, 29#8, 30#8, 31#8, 29#8, 29#8, 30#8, 30#8, 31#8, 13#8, 13#8]
theorem s1Chunk115 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 16 s1Cursor115 =
  some (s1Out115, s1Cursor116, 1208) := by decide

def s1Out116 : List Byte := [7#8, 16#8, 16#8, 0#8, 6#8]
theorem s1Chunk116 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 5 s1Cursor116 =
  some (s1Out116, s1Cursor117, 343) := by decide

def s1Tail117 : List Byte := []
theorem s1TailProof117 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 0 s1Cursor117 =
  some (s1Tail117, s1Cursor117, 0) := rfl

def s1Tail116 : List Byte := s1Out116 ++ s1Tail117
theorem s1TailProof116 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 5 s1Cursor116 =
  some (s1Tail116, s1Cursor117, 343) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 5 0
    s1Cursor116 s1Out116 s1Cursor117 343
    s1Tail117 s1Cursor117 0 s1Chunk116 s1TailProof117

def s1Tail115 : List Byte := s1Out115 ++ s1Tail116
theorem s1TailProof115 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 21 s1Cursor115 =
  some (s1Tail115, s1Cursor117, 1551) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 5
    s1Cursor115 s1Out115 s1Cursor116 1208
    s1Tail116 s1Cursor117 343 s1Chunk115 s1TailProof116

def s1Tail114 : List Byte := s1Out114 ++ s1Tail115
theorem s1TailProof114 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 37 s1Cursor114 =
  some (s1Tail114, s1Cursor117, 2639) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 21
    s1Cursor114 s1Out114 s1Cursor115 1088
    s1Tail115 s1Cursor117 1551 s1Chunk114 s1TailProof115

def s1Tail113 : List Byte := s1Out113 ++ s1Tail114
theorem s1TailProof113 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 53 s1Cursor113 =
  some (s1Tail113, s1Cursor117, 3782) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 37
    s1Cursor113 s1Out113 s1Cursor114 1143
    s1Tail114 s1Cursor117 2639 s1Chunk113 s1TailProof114

def s1Tail112 : List Byte := s1Out112 ++ s1Tail113
theorem s1TailProof112 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 69 s1Cursor112 =
  some (s1Tail112, s1Cursor117, 4844) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 53
    s1Cursor112 s1Out112 s1Cursor113 1062
    s1Tail113 s1Cursor117 3782 s1Chunk112 s1TailProof113

def s1Tail111 : List Byte := s1Out111 ++ s1Tail112
theorem s1TailProof111 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 85 s1Cursor111 =
  some (s1Tail111, s1Cursor117, 5987) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 69
    s1Cursor111 s1Out111 s1Cursor112 1143
    s1Tail112 s1Cursor117 4844 s1Chunk111 s1TailProof112

def s1Tail110 : List Byte := s1Out110 ++ s1Tail111
theorem s1TailProof110 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 101 s1Cursor110 =
  some (s1Tail110, s1Cursor117, 7088) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 85
    s1Cursor110 s1Out110 s1Cursor111 1101
    s1Tail111 s1Cursor117 5987 s1Chunk110 s1TailProof111

def s1Tail109 : List Byte := s1Out109 ++ s1Tail110
theorem s1TailProof109 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 117 s1Cursor109 =
  some (s1Tail109, s1Cursor117, 8176) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 101
    s1Cursor109 s1Out109 s1Cursor110 1088
    s1Tail110 s1Cursor117 7088 s1Chunk109 s1TailProof110

def s1Tail108 : List Byte := s1Out108 ++ s1Tail109
theorem s1TailProof108 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 133 s1Cursor108 =
  some (s1Tail108, s1Cursor117, 9371) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 117
    s1Cursor108 s1Out108 s1Cursor109 1195
    s1Tail109 s1Cursor117 8176 s1Chunk108 s1TailProof109

def s1Tail107 : List Byte := s1Out107 ++ s1Tail108
theorem s1TailProof107 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 149 s1Cursor107 =
  some (s1Tail107, s1Cursor117, 10540) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 133
    s1Cursor107 s1Out107 s1Cursor108 1169
    s1Tail108 s1Cursor117 9371 s1Chunk107 s1TailProof108

def s1Tail106 : List Byte := s1Out106 ++ s1Tail107
theorem s1TailProof106 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 165 s1Cursor106 =
  some (s1Tail106, s1Cursor117, 11667) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 149
    s1Cursor106 s1Out106 s1Cursor107 1127
    s1Tail107 s1Cursor117 10540 s1Chunk106 s1TailProof107

def s1Tail105 : List Byte := s1Out105 ++ s1Tail106
theorem s1TailProof105 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 181 s1Cursor105 =
  some (s1Tail105, s1Cursor117, 12836) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 165
    s1Cursor105 s1Out105 s1Cursor106 1169
    s1Tail106 s1Cursor117 11667 s1Chunk105 s1TailProof106

def s1Tail104 : List Byte := s1Out104 ++ s1Tail105
theorem s1TailProof104 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 197 s1Cursor104 =
  some (s1Tail104, s1Cursor117, 13885) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 181
    s1Cursor104 s1Out104 s1Cursor105 1049
    s1Tail105 s1Cursor117 12836 s1Chunk104 s1TailProof105

def s1Tail103 : List Byte := s1Out103 ++ s1Tail104
theorem s1TailProof103 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 213 s1Cursor103 =
  some (s1Tail103, s1Cursor117, 14986) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 197
    s1Cursor103 s1Out103 s1Cursor104 1101
    s1Tail104 s1Cursor117 13885 s1Chunk103 s1TailProof104

def s1Tail102 : List Byte := s1Out102 ++ s1Tail103
theorem s1TailProof102 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 229 s1Cursor102 =
  some (s1Tail102, s1Cursor117, 15996) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 213
    s1Cursor102 s1Out102 s1Cursor103 1010
    s1Tail103 s1Cursor117 14986 s1Chunk102 s1TailProof103

def s1Tail101 : List Byte := s1Out101 ++ s1Tail102
theorem s1TailProof101 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 245 s1Cursor101 =
  some (s1Tail101, s1Cursor117, 16964) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 229
    s1Cursor101 s1Out101 s1Cursor102 968
    s1Tail102 s1Cursor117 15996 s1Chunk101 s1TailProof102

def s1Tail100 : List Byte := s1Out100 ++ s1Tail101
theorem s1TailProof100 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 261 s1Cursor100 =
  some (s1Tail100, s1Cursor117, 18078) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 245
    s1Cursor100 s1Out100 s1Cursor101 1114
    s1Tail101 s1Cursor117 16964 s1Chunk100 s1TailProof101

def s1Tail99 : List Byte := s1Out99 ++ s1Tail100
theorem s1TailProof99 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 277 s1Cursor99 =
  some (s1Tail99, s1Cursor117, 19085) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 261
    s1Cursor99 s1Out99 s1Cursor100 1007
    s1Tail100 s1Cursor117 18078 s1Chunk99 s1TailProof100

def s1Tail98 : List Byte := s1Out98 ++ s1Tail99
theorem s1TailProof98 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 293 s1Cursor98 =
  some (s1Tail98, s1Cursor117, 20403) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 277
    s1Cursor98 s1Out98 s1Cursor99 1318
    s1Tail99 s1Cursor117 19085 s1Chunk98 s1TailProof99

def s1Tail97 : List Byte := s1Out97 ++ s1Tail98
theorem s1TailProof97 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 309 s1Cursor97 =
  some (s1Tail97, s1Cursor117, 21585) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 293
    s1Cursor97 s1Out97 s1Cursor98 1182
    s1Tail98 s1Cursor117 20403 s1Chunk97 s1TailProof98

def s1Tail96 : List Byte := s1Out96 ++ s1Tail97
theorem s1TailProof96 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 325 s1Cursor96 =
  some (s1Tail96, s1Cursor117, 22832) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 309
    s1Cursor96 s1Out96 s1Cursor97 1247
    s1Tail97 s1Cursor117 21585 s1Chunk96 s1TailProof97

def s1Tail95 : List Byte := s1Out95 ++ s1Tail96
theorem s1TailProof95 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 341 s1Cursor95 =
  some (s1Tail95, s1Cursor117, 24241) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 325
    s1Cursor95 s1Out95 s1Cursor96 1409
    s1Tail96 s1Cursor117 22832 s1Chunk95 s1TailProof96

def s1Tail94 : List Byte := s1Out94 ++ s1Tail95
theorem s1TailProof94 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 357 s1Cursor94 =
  some (s1Tail94, s1Cursor117, 25559) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 341
    s1Cursor94 s1Out94 s1Cursor95 1318
    s1Tail95 s1Cursor117 24241 s1Chunk94 s1TailProof95

def s1Tail93 : List Byte := s1Out93 ++ s1Tail94
theorem s1TailProof93 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 373 s1Cursor93 =
  some (s1Tail93, s1Cursor117, 26592) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 357
    s1Cursor93 s1Out93 s1Cursor94 1033
    s1Tail94 s1Cursor117 25559 s1Chunk93 s1TailProof94

def s1Tail92 : List Byte := s1Out92 ++ s1Tail93
theorem s1TailProof92 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 389 s1Cursor92 =
  some (s1Tail92, s1Cursor117, 27787) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 373
    s1Cursor92 s1Out92 s1Cursor93 1195
    s1Tail93 s1Cursor117 26592 s1Chunk92 s1TailProof93

def s1Tail91 : List Byte := s1Out91 ++ s1Tail92
theorem s1TailProof91 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 405 s1Cursor91 =
  some (s1Tail91, s1Cursor117, 28849) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 389
    s1Cursor91 s1Out91 s1Cursor92 1062
    s1Tail92 s1Cursor117 27787 s1Chunk91 s1TailProof92

def s1Tail90 : List Byte := s1Out90 ++ s1Tail91
theorem s1TailProof90 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 421 s1Cursor90 =
  some (s1Tail90, s1Cursor117, 29979) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 405
    s1Cursor90 s1Out90 s1Cursor91 1130
    s1Tail91 s1Cursor117 28849 s1Chunk90 s1TailProof91

def s1Tail89 : List Byte := s1Out89 ++ s1Tail90
theorem s1TailProof89 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 437 s1Cursor89 =
  some (s1Tail89, s1Cursor117, 31041) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 421
    s1Cursor89 s1Out89 s1Cursor90 1062
    s1Tail90 s1Cursor117 29979 s1Chunk89 s1TailProof90

def s1Tail88 : List Byte := s1Out88 ++ s1Tail89
theorem s1TailProof88 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 453 s1Cursor88 =
  some (s1Tail88, s1Cursor117, 32087) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 437
    s1Cursor88 s1Out88 s1Cursor89 1046
    s1Tail89 s1Cursor117 31041 s1Chunk88 s1TailProof89

def s1Tail87 : List Byte := s1Out87 ++ s1Tail88
theorem s1TailProof87 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 469 s1Cursor87 =
  some (s1Tail87, s1Cursor117, 33178) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 453
    s1Cursor87 s1Out87 s1Cursor88 1091
    s1Tail88 s1Cursor117 32087 s1Chunk87 s1TailProof88

def s1Tail86 : List Byte := s1Out86 ++ s1Tail87
theorem s1TailProof86 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 485 s1Cursor86 =
  some (s1Tail86, s1Cursor117, 34091) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 469
    s1Cursor86 s1Out86 s1Cursor87 913
    s1Tail87 s1Cursor117 33178 s1Chunk86 s1TailProof87

def s1Tail85 : List Byte := s1Out85 ++ s1Tail86
theorem s1TailProof85 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 501 s1Cursor85 =
  some (s1Tail85, s1Cursor117, 35205) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 485
    s1Cursor85 s1Out85 s1Cursor86 1114
    s1Tail86 s1Cursor117 34091 s1Chunk85 s1TailProof86

def s1Tail84 : List Byte := s1Out84 ++ s1Tail85
theorem s1TailProof84 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 517 s1Cursor84 =
  some (s1Tail84, s1Cursor117, 36241) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 501
    s1Cursor84 s1Out84 s1Cursor85 1036
    s1Tail85 s1Cursor117 35205 s1Chunk84 s1TailProof85

def s1Tail83 : List Byte := s1Out83 ++ s1Tail84
theorem s1TailProof83 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 533 s1Cursor83 =
  some (s1Tail83, s1Cursor117, 37264) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 517
    s1Cursor83 s1Out83 s1Cursor84 1023
    s1Tail84 s1Cursor117 36241 s1Chunk83 s1TailProof84

def s1Tail82 : List Byte := s1Out82 ++ s1Tail83
theorem s1TailProof82 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 549 s1Cursor82 =
  some (s1Tail82, s1Cursor117, 38323) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 533
    s1Cursor82 s1Out82 s1Cursor83 1059
    s1Tail83 s1Cursor117 37264 s1Chunk82 s1TailProof83

def s1Tail81 : List Byte := s1Out81 ++ s1Tail82
theorem s1TailProof81 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 565 s1Cursor81 =
  some (s1Tail81, s1Cursor117, 39385) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 549
    s1Cursor81 s1Out81 s1Cursor82 1062
    s1Tail82 s1Cursor117 38323 s1Chunk81 s1TailProof82

def s1Tail80 : List Byte := s1Out80 ++ s1Tail81
theorem s1TailProof80 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 581 s1Cursor80 =
  some (s1Tail80, s1Cursor117, 40434) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 565
    s1Cursor80 s1Out80 s1Cursor81 1049
    s1Tail81 s1Cursor117 39385 s1Chunk80 s1TailProof81

def s1Tail79 : List Byte := s1Out79 ++ s1Tail80
theorem s1TailProof79 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 597 s1Cursor79 =
  some (s1Tail79, s1Cursor117, 41509) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 581
    s1Cursor79 s1Out79 s1Cursor80 1075
    s1Tail80 s1Cursor117 40434 s1Chunk79 s1TailProof80

def s1Tail78 : List Byte := s1Out78 ++ s1Tail79
theorem s1TailProof78 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 613 s1Cursor78 =
  some (s1Tail78, s1Cursor117, 42785) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 597
    s1Cursor78 s1Out78 s1Cursor79 1276
    s1Tail79 s1Cursor117 41509 s1Chunk78 s1TailProof79

def s1Tail77 : List Byte := s1Out77 ++ s1Tail78
theorem s1TailProof77 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 629 s1Cursor77 =
  some (s1Tail77, s1Cursor117, 43967) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 613
    s1Cursor77 s1Out77 s1Cursor78 1182
    s1Tail78 s1Cursor117 42785 s1Chunk77 s1TailProof78

def s1Tail76 : List Byte := s1Out76 ++ s1Tail77
theorem s1TailProof76 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 645 s1Cursor76 =
  some (s1Tail76, s1Cursor117, 45081) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 629
    s1Cursor76 s1Out76 s1Cursor77 1114
    s1Tail77 s1Cursor117 43967 s1Chunk76 s1TailProof77

def s1Tail75 : List Byte := s1Out75 ++ s1Tail76
theorem s1TailProof75 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 661 s1Cursor75 =
  some (s1Tail75, s1Cursor117, 45984) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 645
    s1Cursor75 s1Out75 s1Cursor76 903
    s1Tail76 s1Cursor117 45081 s1Chunk75 s1TailProof76

def s1Tail74 : List Byte := s1Out74 ++ s1Tail75
theorem s1TailProof74 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 677 s1Cursor74 =
  some (s1Tail74, s1Cursor117, 47218) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 661
    s1Cursor74 s1Out74 s1Cursor75 1234
    s1Tail75 s1Cursor117 45984 s1Chunk74 s1TailProof75

def s1Tail73 : List Byte := s1Out73 ++ s1Tail74
theorem s1TailProof73 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 693 s1Cursor73 =
  some (s1Tail73, s1Cursor117, 48186) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 677
    s1Cursor73 s1Out73 s1Cursor74 968
    s1Tail74 s1Cursor117 47218 s1Chunk73 s1TailProof74

def s1Tail72 : List Byte := s1Out72 ++ s1Tail73
theorem s1TailProof72 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 709 s1Cursor72 =
  some (s1Tail72, s1Cursor117, 49154) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 693
    s1Cursor72 s1Out72 s1Cursor73 968
    s1Tail73 s1Cursor117 48186 s1Chunk72 s1TailProof73

def s1Tail71 : List Byte := s1Out71 ++ s1Tail72
theorem s1TailProof71 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 725 s1Cursor71 =
  some (s1Tail71, s1Cursor117, 50148) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 709
    s1Cursor71 s1Out71 s1Cursor72 994
    s1Tail72 s1Cursor117 49154 s1Chunk71 s1TailProof72

def s1Tail70 : List Byte := s1Out70 ++ s1Tail71
theorem s1TailProof70 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 741 s1Cursor70 =
  some (s1Tail70, s1Cursor117, 51210) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 725
    s1Cursor70 s1Out70 s1Cursor71 1062
    s1Tail71 s1Cursor117 50148 s1Chunk70 s1TailProof71

def s1Tail69 : List Byte := s1Out69 ++ s1Tail70
theorem s1TailProof69 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 757 s1Cursor69 =
  some (s1Tail69, s1Cursor117, 52191) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 741
    s1Cursor69 s1Out69 s1Cursor70 981
    s1Tail70 s1Cursor117 51210 s1Chunk69 s1TailProof70

def s1Tail68 : List Byte := s1Out68 ++ s1Tail69
theorem s1TailProof68 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 773 s1Cursor68 =
  some (s1Tail68, s1Cursor117, 53266) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 757
    s1Cursor68 s1Out68 s1Cursor69 1075
    s1Tail69 s1Cursor117 52191 s1Chunk68 s1TailProof69

def s1Tail67 : List Byte := s1Out67 ++ s1Tail68
theorem s1TailProof67 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 789 s1Cursor67 =
  some (s1Tail67, s1Cursor117, 54302) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 773
    s1Cursor67 s1Out67 s1Cursor68 1036
    s1Tail68 s1Cursor117 53266 s1Chunk67 s1TailProof68

def s1Tail66 : List Byte := s1Out66 ++ s1Tail67
theorem s1TailProof66 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 805 s1Cursor66 =
  some (s1Tail66, s1Cursor117, 55539) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 789
    s1Cursor66 s1Out66 s1Cursor67 1237
    s1Tail67 s1Cursor117 54302 s1Chunk66 s1TailProof67

def s1Tail65 : List Byte := s1Out65 ++ s1Tail66
theorem s1TailProof65 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 821 s1Cursor65 =
  some (s1Tail65, s1Cursor117, 56760) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 805
    s1Cursor65 s1Out65 s1Cursor66 1221
    s1Tail66 s1Cursor117 55539 s1Chunk65 s1TailProof66

def s1Tail64 : List Byte := s1Out64 ++ s1Tail65
theorem s1TailProof64 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 837 s1Cursor64 =
  some (s1Tail64, s1Cursor117, 57887) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 821
    s1Cursor64 s1Out64 s1Cursor65 1127
    s1Tail65 s1Cursor117 56760 s1Chunk64 s1TailProof65

def s1Tail63 : List Byte := s1Out63 ++ s1Tail64
theorem s1TailProof63 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 853 s1Cursor63 =
  some (s1Tail63, s1Cursor117, 58936) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 837
    s1Cursor63 s1Out63 s1Cursor64 1049
    s1Tail64 s1Cursor117 57887 s1Chunk63 s1TailProof64

def s1Tail62 : List Byte := s1Out62 ++ s1Tail63
theorem s1TailProof62 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 869 s1Cursor62 =
  some (s1Tail62, s1Cursor117, 59998) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 853
    s1Cursor62 s1Out62 s1Cursor63 1062
    s1Tail63 s1Cursor117 58936 s1Chunk62 s1TailProof63

def s1Tail61 : List Byte := s1Out61 ++ s1Tail62
theorem s1TailProof61 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 885 s1Cursor61 =
  some (s1Tail61, s1Cursor117, 60914) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 869
    s1Cursor61 s1Out61 s1Cursor62 916
    s1Tail62 s1Cursor117 59998 s1Chunk61 s1TailProof62

def s1Tail60 : List Byte := s1Out60 ++ s1Tail61
theorem s1TailProof60 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 901 s1Cursor60 =
  some (s1Tail60, s1Cursor117, 62015) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 885
    s1Cursor60 s1Out60 s1Cursor61 1101
    s1Tail61 s1Cursor117 60914 s1Chunk60 s1TailProof61

def s1Tail59 : List Byte := s1Out59 ++ s1Tail60
theorem s1TailProof59 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 917 s1Cursor59 =
  some (s1Tail59, s1Cursor117, 62928) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 901
    s1Cursor59 s1Out59 s1Cursor60 913
    s1Tail60 s1Cursor117 62015 s1Chunk59 s1TailProof60

def s1Tail58 : List Byte := s1Out58 ++ s1Tail59
theorem s1TailProof58 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 933 s1Cursor58 =
  some (s1Tail58, s1Cursor117, 63938) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 917
    s1Cursor58 s1Out58 s1Cursor59 1010
    s1Tail59 s1Cursor117 62928 s1Chunk58 s1TailProof59

def s1Tail57 : List Byte := s1Out57 ++ s1Tail58
theorem s1TailProof57 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 949 s1Cursor57 =
  some (s1Tail57, s1Cursor117, 64945) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 933
    s1Cursor57 s1Out57 s1Cursor58 1007
    s1Tail58 s1Cursor117 63938 s1Chunk57 s1TailProof58

def s1Tail56 : List Byte := s1Out56 ++ s1Tail57
theorem s1TailProof56 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 965 s1Cursor56 =
  some (s1Tail56, s1Cursor117, 65874) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 949
    s1Cursor56 s1Out56 s1Cursor57 929
    s1Tail57 s1Cursor117 64945 s1Chunk56 s1TailProof57

def s1Tail55 : List Byte := s1Out55 ++ s1Tail56
theorem s1TailProof55 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 981 s1Cursor55 =
  some (s1Tail55, s1Cursor117, 66881) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 965
    s1Cursor55 s1Out55 s1Cursor56 1007
    s1Tail56 s1Cursor117 65874 s1Chunk55 s1TailProof56

def s1Tail54 : List Byte := s1Out54 ++ s1Tail55
theorem s1TailProof54 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 997 s1Cursor54 =
  some (s1Tail54, s1Cursor117, 67956) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 981
    s1Cursor54 s1Out54 s1Cursor55 1075
    s1Tail55 s1Cursor117 66881 s1Chunk54 s1TailProof55

def s1Tail53 : List Byte := s1Out53 ++ s1Tail54
theorem s1TailProof53 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1013 s1Cursor53 =
  some (s1Tail53, s1Cursor117, 68885) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 997
    s1Cursor53 s1Out53 s1Cursor54 929
    s1Tail54 s1Cursor117 67956 s1Chunk53 s1TailProof54

def s1Tail52 : List Byte := s1Out52 ++ s1Tail53
theorem s1TailProof52 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1029 s1Cursor52 =
  some (s1Tail52, s1Cursor117, 69840) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1013
    s1Cursor52 s1Out52 s1Cursor53 955
    s1Tail53 s1Cursor117 68885 s1Chunk52 s1TailProof53

def s1Tail51 : List Byte := s1Out51 ++ s1Tail52
theorem s1TailProof51 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1045 s1Cursor51 =
  some (s1Tail51, s1Cursor117, 70967) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1029
    s1Cursor51 s1Out51 s1Cursor52 1127
    s1Tail52 s1Cursor117 69840 s1Chunk51 s1TailProof52

def s1Tail50 : List Byte := s1Out50 ++ s1Tail51
theorem s1TailProof50 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1061 s1Cursor50 =
  some (s1Tail50, s1Cursor117, 72042) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1045
    s1Cursor50 s1Out50 s1Cursor51 1075
    s1Tail51 s1Cursor117 70967 s1Chunk50 s1TailProof51

def s1Tail49 : List Byte := s1Out49 ++ s1Tail50
theorem s1TailProof49 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1077 s1Cursor49 =
  some (s1Tail49, s1Cursor117, 73117) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1061
    s1Cursor49 s1Out49 s1Cursor50 1075
    s1Tail50 s1Cursor117 72042 s1Chunk49 s1TailProof50

def s1Tail48 : List Byte := s1Out48 ++ s1Tail49
theorem s1TailProof48 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1093 s1Cursor48 =
  some (s1Tail48, s1Cursor117, 74273) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1077
    s1Cursor48 s1Out48 s1Cursor49 1156
    s1Tail49 s1Cursor117 73117 s1Chunk48 s1TailProof49

def s1Tail47 : List Byte := s1Out47 ++ s1Tail48
theorem s1TailProof47 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1109 s1Cursor47 =
  some (s1Tail47, s1Cursor117, 75293) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1093
    s1Cursor47 s1Out47 s1Cursor48 1020
    s1Tail48 s1Cursor117 74273 s1Chunk47 s1TailProof48

def s1Tail46 : List Byte := s1Out46 ++ s1Tail47
theorem s1TailProof46 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1125 s1Cursor46 =
  some (s1Tail46, s1Cursor117, 76316) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1109
    s1Cursor46 s1Out46 s1Cursor47 1023
    s1Tail47 s1Cursor117 75293 s1Chunk46 s1TailProof47

def s1Tail45 : List Byte := s1Out45 ++ s1Tail46
theorem s1TailProof45 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1141 s1Cursor45 =
  some (s1Tail45, s1Cursor117, 77284) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1125
    s1Cursor45 s1Out45 s1Cursor46 968
    s1Tail46 s1Cursor117 76316 s1Chunk45 s1TailProof46

def s1Tail44 : List Byte := s1Out44 ++ s1Tail45
theorem s1TailProof44 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1157 s1Cursor44 =
  some (s1Tail44, s1Cursor117, 78252) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1141
    s1Cursor44 s1Out44 s1Cursor45 968
    s1Tail45 s1Cursor117 77284 s1Chunk44 s1TailProof45

def s1Tail43 : List Byte := s1Out43 ++ s1Tail44
theorem s1TailProof43 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1173 s1Cursor43 =
  some (s1Tail43, s1Cursor117, 79246) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1157
    s1Cursor43 s1Out43 s1Cursor44 994
    s1Tail44 s1Cursor117 78252 s1Chunk43 s1TailProof44

def s1Tail42 : List Byte := s1Out42 ++ s1Tail43
theorem s1TailProof42 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1189 s1Cursor42 =
  some (s1Tail42, s1Cursor117, 80107) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1173
    s1Cursor42 s1Out42 s1Cursor43 861
    s1Tail43 s1Cursor117 79246 s1Chunk42 s1TailProof43

def s1Tail41 : List Byte := s1Out41 ++ s1Tail42
theorem s1TailProof41 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1205 s1Cursor41 =
  some (s1Tail41, s1Cursor117, 81169) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1189
    s1Cursor41 s1Out41 s1Cursor42 1062
    s1Tail42 s1Cursor117 80107 s1Chunk41 s1TailProof42

def s1Tail40 : List Byte := s1Out40 ++ s1Tail41
theorem s1TailProof40 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1221 s1Cursor40 =
  some (s1Tail40, s1Cursor117, 82257) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1205
    s1Cursor40 s1Out40 s1Cursor41 1088
    s1Tail41 s1Cursor117 81169 s1Chunk40 s1TailProof41

def s1Tail39 : List Byte := s1Out39 ++ s1Tail40
theorem s1TailProof39 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1237 s1Cursor39 =
  some (s1Tail39, s1Cursor117, 83157) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1221
    s1Cursor39 s1Out39 s1Cursor40 900
    s1Tail40 s1Cursor117 82257 s1Chunk39 s1TailProof40

def s1Tail38 : List Byte := s1Out38 ++ s1Tail39
theorem s1TailProof38 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1253 s1Cursor38 =
  some (s1Tail38, s1Cursor117, 84180) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1237
    s1Cursor38 s1Out38 s1Cursor39 1023
    s1Tail39 s1Cursor117 83157 s1Chunk38 s1TailProof39

def s1Tail37 : List Byte := s1Out37 ++ s1Tail38
theorem s1TailProof37 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1269 s1Cursor37 =
  some (s1Tail37, s1Cursor117, 85041) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1253
    s1Cursor37 s1Out37 s1Cursor38 861
    s1Tail38 s1Cursor117 84180 s1Chunk37 s1TailProof38

def s1Tail36 : List Byte := s1Out36 ++ s1Tail37
theorem s1TailProof36 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1285 s1Cursor36 =
  some (s1Tail36, s1Cursor117, 86210) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1269
    s1Cursor36 s1Out36 s1Cursor37 1169
    s1Tail37 s1Cursor117 85041 s1Chunk36 s1TailProof37

def s1Tail35 : List Byte := s1Out35 ++ s1Tail36
theorem s1TailProof35 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1301 s1Cursor35 =
  some (s1Tail35, s1Cursor117, 87016) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1285
    s1Cursor35 s1Out35 s1Cursor36 806
    s1Tail36 s1Cursor117 86210 s1Chunk35 s1TailProof36

def s1Tail34 : List Byte := s1Out34 ++ s1Tail35
theorem s1TailProof34 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1317 s1Cursor34 =
  some (s1Tail34, s1Cursor117, 88159) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1301
    s1Cursor34 s1Out34 s1Cursor35 1143
    s1Tail35 s1Cursor117 87016 s1Chunk34 s1TailProof35

def s1Tail33 : List Byte := s1Out33 ++ s1Tail34
theorem s1TailProof33 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1333 s1Cursor33 =
  some (s1Tail33, s1Cursor117, 89247) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1317
    s1Cursor33 s1Out33 s1Cursor34 1088
    s1Tail34 s1Cursor117 88159 s1Chunk33 s1TailProof34

def s1Tail32 : List Byte := s1Out32 ++ s1Tail33
theorem s1TailProof32 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1349 s1Cursor32 =
  some (s1Tail32, s1Cursor117, 90335) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1333
    s1Cursor32 s1Out32 s1Cursor33 1088
    s1Tail33 s1Cursor117 89247 s1Chunk32 s1TailProof33

def s1Tail31 : List Byte := s1Out31 ++ s1Tail32
theorem s1TailProof31 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1365 s1Cursor31 =
  some (s1Tail31, s1Cursor117, 91196) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1349
    s1Cursor31 s1Out31 s1Cursor32 861
    s1Tail32 s1Cursor117 90335 s1Chunk31 s1TailProof32

def s1Tail30 : List Byte := s1Out30 ++ s1Tail31
theorem s1TailProof30 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1381 s1Cursor30 =
  some (s1Tail30, s1Cursor117, 92232) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1365
    s1Cursor30 s1Out30 s1Cursor31 1036
    s1Tail31 s1Cursor117 91196 s1Chunk30 s1TailProof31

def s1Tail29 : List Byte := s1Out29 ++ s1Tail30
theorem s1TailProof29 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1397 s1Cursor29 =
  some (s1Tail29, s1Cursor117, 93265) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1381
    s1Cursor29 s1Out29 s1Cursor30 1033
    s1Tail30 s1Cursor117 92232 s1Chunk29 s1TailProof30

def s1Tail28 : List Byte := s1Out28 ++ s1Tail29
theorem s1TailProof28 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1413 s1Cursor28 =
  some (s1Tail28, s1Cursor117, 94356) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1397
    s1Cursor28 s1Out28 s1Cursor29 1091
    s1Tail29 s1Cursor117 93265 s1Chunk28 s1TailProof29

def s1Tail27 : List Byte := s1Out27 ++ s1Tail28
theorem s1TailProof27 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1429 s1Cursor27 =
  some (s1Tail27, s1Cursor117, 95243) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1413
    s1Cursor27 s1Out27 s1Cursor28 887
    s1Tail28 s1Cursor117 94356 s1Chunk27 s1TailProof28

def s1Tail26 : List Byte := s1Out26 ++ s1Tail27
theorem s1TailProof26 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1445 s1Cursor26 =
  some (s1Tail26, s1Cursor117, 96250) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1429
    s1Cursor26 s1Out26 s1Cursor27 1007
    s1Tail27 s1Cursor117 95243 s1Chunk26 s1TailProof27

def s1Tail25 : List Byte := s1Out25 ++ s1Tail26
theorem s1TailProof25 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1461 s1Cursor25 =
  some (s1Tail25, s1Cursor117, 97286) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1445
    s1Cursor25 s1Out25 s1Cursor26 1036
    s1Tail26 s1Cursor117 96250 s1Chunk25 s1TailProof26

def s1Tail24 : List Byte := s1Out24 ++ s1Tail25
theorem s1TailProof24 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1477 s1Cursor24 =
  some (s1Tail24, s1Cursor117, 98105) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1461
    s1Cursor24 s1Out24 s1Cursor25 819
    s1Tail25 s1Cursor117 97286 s1Chunk24 s1TailProof25

def s1Tail23 : List Byte := s1Out23 ++ s1Tail24
theorem s1TailProof23 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1493 s1Cursor23 =
  some (s1Tail23, s1Cursor117, 99154) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1477
    s1Cursor23 s1Out23 s1Cursor24 1049
    s1Tail24 s1Cursor117 98105 s1Chunk23 s1TailProof24

def s1Tail22 : List Byte := s1Out22 ++ s1Tail23
theorem s1TailProof22 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1509 s1Cursor22 =
  some (s1Tail22, s1Cursor117, 100164) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1493
    s1Cursor22 s1Out22 s1Cursor23 1010
    s1Tail23 s1Cursor117 99154 s1Chunk22 s1TailProof23

def s1Tail21 : List Byte := s1Out21 ++ s1Tail22
theorem s1TailProof21 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1525 s1Cursor21 =
  some (s1Tail21, s1Cursor117, 101116) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1509
    s1Cursor21 s1Out21 s1Cursor22 952
    s1Tail22 s1Cursor117 100164 s1Chunk21 s1TailProof22

def s1Tail20 : List Byte := s1Out20 ++ s1Tail21
theorem s1TailProof20 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1541 s1Cursor20 =
  some (s1Tail20, s1Cursor117, 102178) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1525
    s1Cursor20 s1Out20 s1Cursor21 1062
    s1Tail21 s1Cursor117 101116 s1Chunk20 s1TailProof21

def s1Tail19 : List Byte := s1Out19 ++ s1Tail20
theorem s1TailProof19 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1557 s1Cursor19 =
  some (s1Tail19, s1Cursor117, 103360) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1541
    s1Cursor19 s1Out19 s1Cursor20 1182
    s1Tail20 s1Cursor117 102178 s1Chunk19 s1TailProof20

def s1Tail18 : List Byte := s1Out18 ++ s1Tail19
theorem s1TailProof18 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1573 s1Cursor18 =
  some (s1Tail18, s1Cursor117, 104571) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1557
    s1Cursor18 s1Out18 s1Cursor19 1211
    s1Tail19 s1Cursor117 103360 s1Chunk18 s1TailProof19

def s1Tail17 : List Byte := s1Out17 ++ s1Tail18
theorem s1TailProof17 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1589 s1Cursor17 =
  some (s1Tail17, s1Cursor117, 105659) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1573
    s1Cursor17 s1Out17 s1Cursor18 1088
    s1Tail18 s1Cursor117 104571 s1Chunk17 s1TailProof18

def s1Tail16 : List Byte := s1Out16 ++ s1Tail17
theorem s1TailProof16 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1605 s1Cursor16 =
  some (s1Tail16, s1Cursor117, 106640) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1589
    s1Cursor16 s1Out16 s1Cursor17 981
    s1Tail17 s1Cursor117 105659 s1Chunk16 s1TailProof17

def s1Tail15 : List Byte := s1Out15 ++ s1Tail16
theorem s1TailProof15 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1621 s1Cursor15 =
  some (s1Tail15, s1Cursor117, 107780) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1605
    s1Cursor15 s1Out15 s1Cursor16 1140
    s1Tail16 s1Cursor117 106640 s1Chunk15 s1TailProof16

def s1Tail14 : List Byte := s1Out14 ++ s1Tail15
theorem s1TailProof14 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1637 s1Cursor14 =
  some (s1Tail14, s1Cursor117, 108936) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1621
    s1Cursor14 s1Out14 s1Cursor15 1156
    s1Tail15 s1Cursor117 107780 s1Chunk14 s1TailProof15

def s1Tail13 : List Byte := s1Out13 ++ s1Tail14
theorem s1TailProof13 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1653 s1Cursor13 =
  some (s1Tail13, s1Cursor117, 110011) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1637
    s1Cursor13 s1Out13 s1Cursor14 1075
    s1Tail14 s1Cursor117 108936 s1Chunk13 s1TailProof14

def s1Tail12 : List Byte := s1Out12 ++ s1Tail13
theorem s1TailProof12 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1669 s1Cursor12 =
  some (s1Tail12, s1Cursor117, 111141) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1653
    s1Cursor12 s1Out12 s1Cursor13 1130
    s1Tail13 s1Cursor117 110011 s1Chunk12 s1TailProof13

def s1Tail11 : List Byte := s1Out11 ++ s1Tail12
theorem s1TailProof11 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1685 s1Cursor11 =
  some (s1Tail11, s1Cursor117, 112229) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1669
    s1Cursor11 s1Out11 s1Cursor12 1088
    s1Tail12 s1Cursor117 111141 s1Chunk11 s1TailProof12

def s1Tail10 : List Byte := s1Out10 ++ s1Tail11
theorem s1TailProof10 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1701 s1Cursor10 =
  some (s1Tail10, s1Cursor117, 113278) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1685
    s1Cursor10 s1Out10 s1Cursor11 1049
    s1Tail11 s1Cursor117 112229 s1Chunk10 s1TailProof11

def s1Tail9 : List Byte := s1Out9 ++ s1Tail10
theorem s1TailProof9 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1717 s1Cursor9 =
  some (s1Tail9, s1Cursor117, 114473) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1701
    s1Cursor9 s1Out9 s1Cursor10 1195
    s1Tail10 s1Cursor117 113278 s1Chunk9 s1TailProof10

def s1Tail8 : List Byte := s1Out8 ++ s1Tail9
theorem s1TailProof8 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1733 s1Cursor8 =
  some (s1Tail8, s1Cursor117, 115775) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1717
    s1Cursor8 s1Out8 s1Cursor9 1302
    s1Tail9 s1Cursor117 114473 s1Chunk8 s1TailProof9

def s1Tail7 : List Byte := s1Out7 ++ s1Tail8
theorem s1TailProof7 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1749 s1Cursor7 =
  some (s1Tail7, s1Cursor117, 116850) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1733
    s1Cursor7 s1Out7 s1Cursor8 1075
    s1Tail8 s1Cursor117 115775 s1Chunk7 s1TailProof8

def s1Tail6 : List Byte := s1Out6 ++ s1Tail7
theorem s1TailProof6 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1765 s1Cursor6 =
  some (s1Tail6, s1Cursor117, 117899) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1749
    s1Cursor6 s1Out6 s1Cursor7 1049
    s1Tail7 s1Cursor117 116850 s1Chunk6 s1TailProof7

def s1Tail5 : List Byte := s1Out5 ++ s1Tail6
theorem s1TailProof5 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1781 s1Cursor5 =
  some (s1Tail5, s1Cursor117, 119026) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1765
    s1Cursor5 s1Out5 s1Cursor6 1127
    s1Tail6 s1Cursor117 117899 s1Chunk5 s1TailProof6

def s1Tail4 : List Byte := s1Out4 ++ s1Tail5
theorem s1TailProof4 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1797 s1Cursor4 =
  some (s1Tail4, s1Cursor117, 120020) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1781
    s1Cursor4 s1Out4 s1Cursor5 994
    s1Tail5 s1Cursor117 119026 s1Chunk4 s1TailProof5

def s1Tail3 : List Byte := s1Out3 ++ s1Tail4
theorem s1TailProof3 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1813 s1Cursor3 =
  some (s1Tail3, s1Cursor117, 121001) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1797
    s1Cursor3 s1Out3 s1Cursor4 981
    s1Tail4 s1Cursor117 120020 s1Chunk3 s1TailProof4

def s1Tail2 : List Byte := s1Out2 ++ s1Tail3
theorem s1TailProof2 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1829 s1Cursor2 =
  some (s1Tail2, s1Cursor117, 121904) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1813
    s1Cursor2 s1Out2 s1Cursor3 903
    s1Tail3 s1Cursor117 121001 s1Chunk2 s1TailProof3

def s1Tail1 : List Byte := s1Out1 ++ s1Tail2
theorem s1TailProof1 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1845 s1Cursor1 =
  some (s1Tail1, s1Cursor117, 122898) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1829
    s1Cursor1 s1Out1 s1Cursor2 994
    s1Tail2 s1Cursor117 121904 s1Chunk1 s1TailProof2

def s1Tail0 : List Byte := s1Out0 ++ s1Tail1
theorem s1TailProof0 : checkedDecode s1Scope s1Read 16775147#64 16775155#64 1861 s1Cursor0 =
  some (s1Tail0, s1Cursor117, 123921) :=
  checkedDecode_add s1Scope s1Read 16775147#64 16775155#64 16 1845
    s1Cursor0 s1Out0 s1Cursor1 1023
    s1Tail1 s1Cursor117 122898 s1Chunk0 s1TailProof1

theorem stream1_values :
    (checkedDecode s1Scope s1Read 16775147#64 16775155#64 1861 s1Cursor0).map
      (fun result => result.1.map BitVec.toNat) = some YukonR50.Huffman.stream1Decoded := by
  rw [s1TailProof0]
  decide

#print axioms stream1_values

end YukonR50.HuffmanBookFacts

end R50Bundle_HuffmanBookFacts1


section R50Bundle_HuffmanBookFacts2

/-! Bounded exact Word-cursor decoder checks. Each finite proof executes at
most16 decoded bytes. Generic decode_add composes chunks without replaying
preceding chunks. These are model facts, not native boot acceptance. -/
namespace YukonR50.HuffmanBookFacts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.HuffmanWord
open YukonR50.HuffmanScope
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

def s2Data : Array Byte := #[
  113#8, 3#8, 10#8, 130#8, 0#8, 1#8, 1#8, 3#8, 1#8, 9#8, 8#8, 26#8, 23#8, 58#8, 0#8, 2#8, 1#8, 4#8, 6#8, 14#8, 3#8, 5#8, 8#8, 10#8,
  12#8, 16#8, 30#8, 32#8, 128#8, 7#8, 18#8, 22#8, 26#8, 28#8, 48#8, 64#8, 160#8, 9#8, 11#8, 17#8, 20#8, 24#8, 25#8, 31#8, 34#8, 36#8, 44#8, 47#8,
  54#8, 72#8, 80#8, 96#8, 114#8, 132#8, 142#8, 144#8, 176#8, 183#8, 192#8, 208#8, 210#8, 240#8, 252#8, 15#8, 19#8, 23#8, 27#8, 33#8, 35#8, 53#8, 56#8, 66#8,
  68#8, 84#8, 127#8, 130#8, 134#8, 152#8, 158#8, 179#8, 180#8, 184#8, 193#8, 194#8, 198#8, 233#8, 13#8, 37#8, 42#8, 45#8, 46#8, 50#8, 61#8, 63#8, 75#8, 76#8,
  78#8, 82#8, 94#8, 97#8, 100#8, 102#8, 109#8, 112#8, 119#8, 129#8, 136#8, 137#8, 138#8, 143#8, 154#8, 155#8, 156#8, 159#8, 164#8, 166#8, 169#8, 170#8, 172#8, 175#8,
  181#8, 182#8, 190#8, 199#8, 200#8, 204#8, 206#8, 211#8, 214#8, 217#8, 218#8, 223#8, 228#8, 234#8, 237#8, 238#8, 239#8, 241#8, 244#8, 246#8, 248#8, 250#8, 254#8, 255#8,
  227#8, 159#8, 242#8, 205#8, 0#8, 10#8, 178#8, 181#8, 119#8, 244#8, 48#8, 238#8, 93#8, 111#8, 255#8, 207#8, 71#8, 211#8, 153#8, 93#8, 23#8, 233#8, 68#8, 102#8,
  96#8, 237#8, 54#8, 24#8, 206#8, 253#8, 91#8, 12#8, 115#8, 190#8, 54#8, 142#8, 126#8, 31#8, 169#8, 244#8, 141#8, 128#8, 0#8, 79#8, 242#8, 230#8, 121#8, 185#8,
  133#8, 165#8, 19#8, 229#8, 231#8, 7#8, 194#8, 140#8, 32#8, 9#8, 242#8, 186#8, 201#8, 42#8, 75#8, 95#8, 176#8, 209#8, 36#8, 149#8, 205#8, 163#8, 221#8, 188#8,
  175#8, 248#8, 47#8, 71#8, 171#8, 200#8, 253#8, 169#8, 219#8, 240#8, 189#8, 209#8, 247#8, 218#8, 199#8, 120#8, 87#8, 53#8, 39#8, 251#8, 63#8, 85#8, 46#8, 111#8,
  200#8, 206#8, 240#8, 174#8, 110#8, 89#8, 169#8, 140#8, 98#8, 19#8, 202#8, 170#8, 226#8, 252#8, 146#8, 214#8, 95#8, 20#8, 223#8, 179#8, 42#8, 21#8, 205#8, 61#8,
  37#8, 31#8, 228#8, 217#8, 94#8, 117#8, 196#8, 225#8, 90#8, 159#8, 247#8, 106#8, 71#8, 215#8, 143#8, 33#8, 84#8, 169#8, 212#8, 73#8, 202#8, 18#8, 232#8, 171#8,
  155#8, 224#8, 143#8, 39#8, 244#8, 159#8, 251#8, 159#8, 142#8, 110#8, 146#8, 168#8, 223#8, 120#8, 43#8, 155#8, 137#8, 24#8, 247#8, 223#8, 150#8, 120#8, 193#8, 173#8,
  204#8, 174#8, 0#8, 110#8, 105#8, 133#8, 88#8, 122#8, 139#8, 237#8, 153#8, 143#8, 121#8, 9#8, 240#8, 47#8, 11#8, 98#8, 197#8, 174#8, 254#8, 91#8, 53#8, 182#8,
  199#8, 11#8, 156#8, 141#8, 131#8, 19#8, 83#8, 255#8, 53#8, 190#8, 4#8, 220#8, 79#8, 2#8, 233#8, 28#8, 169#8, 234#8, 99#8, 194#8, 216#8, 61#8, 62#8, 220#8,
  221#8, 214#8, 30#8, 21#8, 50#8, 130#8, 185#8, 182#8, 165#8, 196#8, 241#8, 158#8, 87#8, 143#8, 7#8, 141#8, 114#8, 206#8, 75#8, 239#8, 76#8, 186#8, 235#8, 129#8,
  119#8, 221#8, 88#8, 24#8, 216#8, 244#8, 176#8, 69#8, 109#8, 99#8, 96#8, 193#8, 163#8, 245#8, 204#8, 70#8, 27#8, 0#8, 202#8, 143#8, 206#8, 1#8, 74#8, 247#8,
  97#8, 89#8, 20#8, 72#8, 175#8, 71#8, 248#8, 204#8, 95#8, 204#8, 232#8, 47#8, 170#8, 241#8, 150#8, 8#8, 17#8, 109#8, 71#8, 205#8, 55#8, 221#8, 53#8, 133#8,
  149#8, 9#8, 232#8, 166#8, 174#8, 165#8, 69#8, 22#8, 209#8, 181#8, 172#8, 140#8, 98#8, 116#8, 24#8, 200#8, 165#8, 10#8, 3#8, 35#8, 59#8, 150#8, 112#8, 53#8,
  155#8, 239#8, 13#8, 194#8, 248#8, 241#8, 53#8, 248#8, 57#8, 103#8, 131#8, 68#8, 179#8, 196#8, 214#8, 31#8, 211#8, 247#8, 167#8, 139#8, 152#8, 49#8, 215#8, 61#8,
  126#8, 128#8, 227#8, 128#8, 26#8, 21#8, 133#8, 50#8, 74#8, 130#8, 184#8, 43#8, 175#8, 161#8, 230#8, 0#8, 188#8, 227#8, 153#8, 136#8, 85#8, 134#8, 106#8, 89#8,
  203#8, 87#8, 87#8, 68#8, 120#8, 100#8, 168#8, 0#8, 211#8, 182#8, 223#8, 110#8, 100#8, 135#8, 51#8, 227#8, 217#8, 154#8, 221#8, 51#8, 79#8, 23#8, 207#8, 48#8,
  241#8, 146#8, 142#8, 4#8, 169#8, 49#8, 46#8, 189#8, 41#8, 39#8, 131#8, 76#8, 91#8, 34#8, 120#8, 162#8, 154#8, 164#8, 23#8, 53#8, 204#8, 110#8, 170#8, 239#8,
  231#8, 215#8, 95#8, 174#8, 18#8, 219#8, 221#8, 74#8, 82#8, 150#8, 220#8, 164#8, 210#8, 219#8, 145#8, 164#8, 23#8, 62#8, 198#8, 72#8, 181#8, 39#8, 120#8, 138#8,
  41#8, 170#8, 84#8, 5#8, 204#8, 93#8, 117#8, 28#8, 40#8, 201#8, 120#8, 5#8, 144#8, 47#8, 29#8, 198#8, 47#8, 94#8, 19#8, 228#8, 232#8, 120#8, 169#8, 210#8,
  50#8, 177#8, 69#8, 207#8, 20#8, 185#8, 236#8, 35#8, 138#8, 110#8, 57#8, 136#8, 180#8, 71#8, 115#8, 55#8, 166#8, 29#8, 99#8, 98#8, 141#8, 201#8, 187#8, 51#8,
  45#8, 95#8, 31#8, 87#8, 232#8, 205#8, 185#8, 246#8, 68#8, 92#8, 215#8, 55#8, 125#8, 93#8, 71#8, 35#8, 191#8, 216#8, 212#8, 137#8, 119#8, 163#8, 214#8, 45#8,
  252#8, 115#8, 122#8, 122#8, 11#8, 83#8, 107#8, 202#8, 81#8, 118#8, 129#8, 126#8, 61#8, 17#8, 247#8, 38#8, 167#8, 179#8, 53#8, 94#8, 212#8, 210#8, 247#8, 38#8,
  173#8, 242#8, 111#8, 51#8, 105#8, 117#8, 151#8, 87#8, 207#8, 191#8, 188#8, 209#8, 189#8, 160#8, 219#8, 59#8, 15#8, 238#8, 183#8, 50#8, 221#8, 69#8, 69#8, 53#8,
  75#8, 9#8, 15#8, 219#8, 91#8, 58#8, 115#8, 128#8, 1#8, 212#8, 46#8, 107#8, 155#8, 117#8, 107#8, 131#8, 192#8, 159#8, 117#8, 74#8, 91#8, 114#8, 96#8, 11#8
]
def s2Read (a : Word) : Byte := arrayRead s2Data (a - 16776223#64)
def s2Scope (a : Word) : Bool := decide (16776223 ≤ a.toNat ∧ a.toNat < 16776943)

def s2Cursor0 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16776227#64, bits := 0#64, inputPtr := 16776367#64, byte := 0#64 }
def s2Cursor1 : Cursor := { code := 4#64, offset := 23#64, countPtr := 16776235#64, bits := 6#64, inputPtr := 16776378#64, byte := 192#64 }
def s2Cursor2 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16776229#64, bits := 3#64, inputPtr := 16776390#64, byte := 2176#64 }
def s2Cursor3 : Cursor := { code := 2#64, offset := 2#64, countPtr := 16776231#64, bits := 4#64, inputPtr := 16776403#64, byte := 2272#64 }
def s2Cursor4 : Cursor := { code := 31#64, offset := 72#64, countPtr := 16776237#64, bits := 7#64, inputPtr := 16776413#64, byte := 460#64 }
def s2Cursor5 : Cursor := { code := 3#64, offset := 15#64, countPtr := 16776234#64, bits := 5#64, inputPtr := 16776424#64, byte := 256#64 }
def s2Cursor6 : Cursor := { code := 12#64, offset := 49#64, countPtr := 16776236#64, bits := 1#64, inputPtr := 16776432#64, byte := 22528#64 }
def s2Cursor7 : Cursor := { code := 2#64, offset := 2#64, countPtr := 16776231#64, bits := 3#64, inputPtr := 16776443#64, byte := 2272#64 }
def s2Cursor8 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16776230#64, bits := 5#64, inputPtr := 16776456#64, byte := 696#64 }
def s2Cursor9 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16776230#64, bits := 6#64, inputPtr := 16776467#64, byte := 696#64 }
def s2Cursor10 : Cursor := { code := 2#64, offset := 2#64, countPtr := 16776231#64, bits := 2#64, inputPtr := 16776476#64, byte := 14464#64 }
def s2Cursor11 : Cursor := { code := 1#64, offset := 6#64, countPtr := 16776233#64, bits := 3#64, inputPtr := 16776487#64, byte := 1952#64 }
def s2Cursor12 : Cursor := { code := 1#64, offset := 6#64, countPtr := 16776233#64, bits := 2#64, inputPtr := 16776497#64, byte := 10176#64 }
def s2Cursor13 : Cursor := { code := 1#64, offset := 2#64, countPtr := 16776231#64, bits := 6#64, inputPtr := 16776508#64, byte := 808#64 }
def s2Cursor14 : Cursor := { code := 23#64, offset := 23#64, countPtr := 16776235#64, bits := 2#64, inputPtr := 16776520#64, byte := 9088#64 }
def s2Cursor15 : Cursor := { code := 19#64, offset := 23#64, countPtr := 16776235#64, bits := 6#64, inputPtr := 16776531#64, byte := 892#64 }
def s2Cursor16 : Cursor := { code := 3#64, offset := 15#64, countPtr := 16776234#64, bits := 2#64, inputPtr := 16776541#64, byte := 8512#64 }
def s2Cursor17 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16776230#64, bits := 4#64, inputPtr := 16776551#64, byte := 752#64 }
def s2Cursor18 : Cursor := { code := 24#64, offset := 23#64, countPtr := 16776235#64, bits := 5#64, inputPtr := 16776563#64, byte := 1128#64 }
def s2Cursor19 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16776230#64, bits := 0#64, inputPtr := 16776573#64, byte := 512#64 }
def s2Cursor20 : Cursor := { code := 0#64, offset := 2#64, countPtr := 16776231#64, bits := 0#64, inputPtr := 16776585#64, byte := 54784#64 }
def s2Cursor21 : Cursor := { code := 3#64, offset := 23#64, countPtr := 16776235#64, bits := 1#64, inputPtr := 16776595#64, byte := 20224#64 }
def s2Cursor22 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16776230#64, bits := 2#64, inputPtr := 16776606#64, byte := 15040#64 }
def s2Cursor23 : Cursor := { code := 0#64, offset := 2#64, countPtr := 16776231#64, bits := 1#64, inputPtr := 16776616#64, byte := 13952#64 }
def s2Cursor24 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16776230#64, bits := 6#64, inputPtr := 16776627#64, byte := 572#64 }
def s2Cursor25 : Cursor := { code := 5#64, offset := 6#64, countPtr := 16776233#64, bits := 2#64, inputPtr := 16776636#64, byte := 11200#64 }
def s2Cursor26 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16776229#64, bits := 5#64, inputPtr := 16776647#64, byte := 64#64 }
def s2Cursor27 : Cursor := { code := 4#64, offset := 6#64, countPtr := 16776233#64, bits := 7#64, inputPtr := 16776657#64, byte := 18#64 }
def s2Cursor28 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16776229#64, bits := 4#64, inputPtr := 16776667#64, byte := 2240#64 }
def s2Cursor29 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16776229#64, bits := 4#64, inputPtr := 16776674#64, byte := 48#64 }
def s2Cursor30 : Cursor := { code := 1#64, offset := 2#64, countPtr := 16776231#64, bits := 5#64, inputPtr := 16776684#64, byte := 1984#64 }
def s2Cursor31 : Cursor := { code := 6#64, offset := 6#64, countPtr := 16776233#64, bits := 7#64, inputPtr := 16776695#64, byte := 62#64 }
def s2Cursor32 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16776229#64, bits := 1#64, inputPtr := 16776705#64, byte := 16384#64 }
def s2Cursor33 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16776230#64, bits := 2#64, inputPtr := 16776712#64, byte := 4736#64 }
def s2Cursor34 : Cursor := { code := 0#64, offset := 49#64, countPtr := 16776236#64, bits := 1#64, inputPtr := 16776722#64, byte := 19584#64 }
def s2Cursor35 : Cursor := { code := 1#64, offset := 2#64, countPtr := 16776231#64, bits := 4#64, inputPtr := 16776732#64, byte := 1920#64 }
def s2Cursor36 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16776230#64, bits := 6#64, inputPtr := 16776741#64, byte := 540#64 }
def s2Cursor37 : Cursor := { code := 1#64, offset := 2#64, countPtr := 16776231#64, bits := 5#64, inputPtr := 16776752#64, byte := 1928#64 }
def s2Cursor38 : Cursor := { code := 1#64, offset := 2#64, countPtr := 16776231#64, bits := 0#64, inputPtr := 16776761#64, byte := 9984#64 }
def s2Cursor39 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16776229#64, bits := 5#64, inputPtr := 16776770#64, byte := 184#64 }
def s2Cursor40 : Cursor := { code := 0#64, offset := 5#64, countPtr := 16776232#64, bits := 0#64, inputPtr := 16776780#64, byte := 4608#64 }
def s2Cursor41 : Cursor := { code := 6#64, offset := 23#64, countPtr := 16776235#64, bits := 1#64, inputPtr := 16776791#64, byte := 20992#64 }
def s2Cursor42 : Cursor := { code := 3#64, offset := 6#64, countPtr := 16776233#64, bits := 0#64, inputPtr := 16776800#64, byte := 10496#64 }
def s2Cursor43 : Cursor := { code := 0#64, offset := 15#64, countPtr := 16776234#64, bits := 2#64, inputPtr := 16776810#64, byte := 7680#64 }
def s2Cursor44 : Cursor := { code := 0#64, offset := 1#64, countPtr := 16776230#64, bits := 3#64, inputPtr := 16776818#64, byte := 608#64 }
def s2Cursor45 : Cursor := { code := 1#64, offset := 2#64, countPtr := 16776231#64, bits := 3#64, inputPtr := 16776829#64, byte := 5920#64 }
def s2Cursor46 : Cursor := { code := 1#64, offset := 23#64, countPtr := 16776235#64, bits := 2#64, inputPtr := 16776839#64, byte := 3520#64 }
def s2Cursor47 : Cursor := { code := 34#64, offset := 72#64, countPtr := 16776237#64, bits := 0#64, inputPtr := 16776852#64, byte := 59392#64 }
def s2Cursor48 : Cursor := { code := 24#64, offset := 23#64, countPtr := 16776235#64, bits := 3#64, inputPtr := 16776863#64, byte := 1120#64 }
def s2Cursor49 : Cursor := { code := 7#64, offset := 49#64, countPtr := 16776236#64, bits := 5#64, inputPtr := 16776875#64, byte := 976#64 }
def s2Cursor50 : Cursor := { code := 16#64, offset := 23#64, countPtr := 16776235#64, bits := 6#64, inputPtr := 16776887#64, byte := 152#64 }
def s2Cursor51 : Cursor := { code := 0#64, offset := 2#64, countPtr := 16776231#64, bits := 7#64, inputPtr := 16776900#64, byte := 210#64 }
def s2Cursor52 : Cursor := { code := 23#64, offset := 72#64, countPtr := 16776237#64, bits := 7#64, inputPtr := 16776914#64, byte := 366#64 }
def s2Cursor53 : Cursor := { code := 13#64, offset := 23#64, countPtr := 16776235#64, bits := 5#64, inputPtr := 16776925#64, byte := 464#64 }
def s2Cursor54 : Cursor := { code := 17#64, offset := 23#64, countPtr := 16776235#64, bits := 2#64, inputPtr := 16776933#64, byte := 7488#64 }
def s2Cursor55 : Cursor := { code := 0#64, offset := 2#64, countPtr := 16776231#64, bits := 4#64, inputPtr := 16776942#64, byte := 1536#64 }
def s2Cursor56 : Cursor := { code := 0#64, offset := 0#64, countPtr := 16776229#64, bits := 2#64, inputPtr := 16776942#64, byte := 6144#64 }

def s2Out0 : List Byte := [210#8, 5#8, 218#8, 11#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 12#8, 160#8, 1#8, 16#8, 18#8, 24#8]
theorem s2Chunk0 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor0 =
  some (s2Out0, s2Cursor1, 1211) := by decide

def s2Out1 : List Byte := [26#8, 132#8, 128#8, 32#8, 255#8, 27#8, 2#8, 0#8, 182#8, 9#8, 16#8, 8#8, 18#8, 10#8, 2#8, 0#8]
theorem s2Chunk1 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor1 =
  some (s2Out1, s2Cursor2, 1435) := by decide

def s2Out2 : List Byte := [6#8, 9#8, 22#8, 152#8, 1#8, 26#8, 6#8, 17#8, 234#8, 1#8, 26#8, 6#8, 23#8, 166#8, 1#8, 6#8]
theorem s2Chunk2 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor2 =
  some (s2Out2, s2Cursor3, 1490) := by decide

def s2Out3 : List Byte := [27#8, 26#8, 190#8, 4#8, 31#8, 0#8, 72#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 2#8, 4#8, 170#8]
theorem s2Chunk3 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor3 =
  some (s2Out3, s2Cursor4, 1143) := by decide

def s2Out4 : List Byte := [9#8, 63#8, 9#8, 0#8, 32#8, 0#8, 8#8, 5#8, 160#8, 23#8, 0#8, 0#8, 159#8, 2#8, 0#8, 26#8]
theorem s2Chunk4 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor4 =
  some (s2Out4, s2Cursor5, 1315) := by decide

def s2Out5 : List Byte := [0#8, 0#8, 0#8, 0#8, 2#8, 4#8, 160#8, 4#8, 2#8, 64#8, 14#8, 10#8, 0#8, 32#8, 4#8, 130#8]
theorem s2Chunk5 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor5 =
  some (s2Out5, s2Cursor6, 1020) := by decide

def s2Out6 : List Byte := [1#8, 6#8, 14#8, 2#8, 2#8, 2#8, 128#8, 1#8, 25#8, 180#8, 7#8, 2#8, 18#8, 194#8, 7#8, 6#8]
theorem s2Chunk6 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor6 =
  some (s2Out6, s2Cursor7, 1263) := by decide

def s2Out7 : List Byte := [102#8, 240#8, 4#8, 152#8, 5#8, 1#8, 214#8, 7#8, 35#8, 155#8, 1#8, 30#8, 4#8, 4#8, 6#8, 2#8]
theorem s2Chunk7 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor7 =
  some (s2Out7, s2Cursor8, 1477) := by decide

def s2Out8 : List Byte := [128#8, 1#8, 10#8, 0#8, 250#8, 5#8, 68#8, 2#8, 2#8, 19#8, 169#8, 1#8, 4#8, 4#8, 6#8, 2#8]
theorem s2Chunk8 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor8 =
  some (s2Out8, s2Cursor9, 1276) := by decide

def s2Out9 : List Byte := [128#8, 1#8, 252#8, 3#8, 10#8, 6#8, 48#8, 0#8, 2#8, 0#8, 2#8, 4#8, 14#8, 12#8, 16#8, 6#8]
theorem s2Chunk9 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor9 =
  some (s2Out9, s2Cursor10, 1127) := by decide

def s2Out10 : List Byte := [18#8, 14#8, 2#8, 2#8, 47#8, 2#8, 164#8, 3#8, 237#8, 1#8, 2#8, 8#8, 2#8, 128#8, 1#8, 5#8]
theorem s2Chunk10 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor10 =
  some (s2Out10, s2Cursor11, 1276) := by decide

def s2Out11 : List Byte := [10#8, 0#8, 8#8, 248#8, 3#8, 160#8, 4#8, 5#8, 2#8, 208#8, 4#8, 0#8, 0#8, 16#8, 2#8, 5#8]
theorem s2Chunk11 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor11 =
  some (s2Out11, s2Cursor12, 1195) := by decide

def s2Out12 : List Byte := [238#8, 1#8, 10#8, 0#8, 4#8, 54#8, 6#8, 42#8, 2#8, 12#8, 2#8, 10#8, 36#8, 2#8, 2#8, 4#8]
theorem s2Chunk12 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor12 =
  some (s2Out12, s2Cursor13, 1237) := by decide

def s2Out13 : List Byte := [0#8, 8#8, 2#8, 2#8, 35#8, 2#8, 128#8, 1#8, 156#8, 6#8, 45#8, 228#8, 5#8, 246#8, 5#8, 210#8]
theorem s2Chunk13 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor13 =
  some (s2Out13, s2Cursor14, 1448) := by decide

def s2Out14 : List Byte := [3#8, 53#8, 2#8, 12#8, 0#8, 176#8, 4#8, 6#8, 0#8, 16#8, 3#8, 208#8, 2#8, 0#8, 48#8, 176#8]
theorem s2Chunk14 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor14 =
  some (s2Out14, s2Cursor15, 1237) := by decide

def s2Out15 : List Byte := [4#8, 252#8, 5#8, 6#8, 22#8, 47#8, 15#8, 16#8, 6#8, 0#8, 0#8, 0#8, 1#8, 19#8, 0#8, 26#8]
theorem s2Chunk15 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor15 =
  some (s2Out15, s2Cursor16, 1234) := by decide

def s2Out16 : List Byte := [2#8, 30#8, 0#8, 100#8, 2#8, 204#8, 3#8, 1#8, 0#8, 154#8, 2#8, 0#8, 2#8, 4#8, 22#8, 2#8]
theorem s2Chunk16 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor16 =
  some (s2Out16, s2Cursor17, 1156) := by decide

def s2Out17 : List Byte := [198#8, 1#8, 28#8, 28#8, 54#8, 4#8, 50#8, 1#8, 1#8, 32#8, 32#8, 6#8, 192#8, 4#8, 0#8, 240#8]
theorem s2Chunk17 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor17 =
  some (s2Out17, s2Cursor18, 1383) := by decide

def s2Out18 : List Byte := [1#8, 22#8, 28#8, 1#8, 10#8, 254#8, 1#8, 32#8, 194#8, 2#8, 1#8, 208#8, 4#8, 6#8, 0#8, 2#8]
theorem s2Chunk18 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor18 =
  some (s2Out18, s2Cursor19, 1247) := by decide

def s2Out19 : List Byte := [53#8, 0#8, 252#8, 2#8, 4#8, 12#8, 1#8, 0#8, 198#8, 1#8, 22#8, 97#8, 158#8, 3#8, 180#8, 1#8]
theorem s2Chunk19 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor19 =
  some (s2Out19, s2Cursor20, 1396) := by decide

def s2Out20 : List Byte := [0#8, 4#8, 6#8, 2#8, 10#8, 14#8, 6#8, 0#8, 16#8, 3#8, 96#8, 14#8, 208#8, 4#8, 6#8, 20#8]
theorem s2Chunk20 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor20 =
  some (s2Out20, s2Cursor21, 1169) := by decide

def s2Out21 : List Byte := [0#8, 16#8, 48#8, 22#8, 13#8, 128#8, 2#8, 17#8, 2#8, 2#8, 211#8, 2#8, 1#8, 2#8, 127#8, 2#8]
theorem s2Chunk21 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor21 =
  some (s2Out21, s2Cursor22, 1276) := by decide

def s2Out22 : List Byte := [183#8, 2#8, 193#8, 4#8, 2#8, 30#8, 0#8, 0#8, 48#8, 1#8, 0#8, 94#8, 22#8, 6#8, 16#8, 1#8]
theorem s2Chunk22 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor22 =
  some (s2Out22, s2Cursor23, 1195) := by decide

def s2Out23 : List Byte := [30#8, 1#8, 22#8, 22#8, 25#8, 199#8, 3#8, 0#8, 6#8, 26#8, 30#8, 0#8, 0#8, 0#8, 160#8, 2#8]
theorem s2Chunk23 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor23 =
  some (s2Out23, s2Cursor24, 1224) := by decide

def s2Out24 : List Byte := [0#8, 223#8, 6#8, 0#8, 0#8, 2#8, 14#8, 7#8, 130#8, 2#8, 30#8, 6#8, 8#8, 14#8, 0#8, 16#8]
theorem s2Chunk24 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor24 =
  some (s2Out24, s2Cursor25, 1127) := by decide

def s2Out25 : List Byte := [25#8, 239#8, 9#8, 2#8, 241#8, 5#8, 2#8, 0#8, 0#8, 18#8, 2#8, 16#8, 48#8, 0#8, 30#8, 0#8]
theorem s2Chunk25 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor25 =
  some (s2Out25, s2Cursor26, 1250) := by decide

def s2Out26 : List Byte := [2#8, 0#8, 0#8, 2#8, 0#8, 32#8, 12#8, 0#8, 172#8, 3#8, 206#8, 3#8, 30#8, 0#8, 30#8, 12#8]
theorem s2Chunk26 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor26 =
  some (s2Out26, s2Cursor27, 1156) := by decide

def s2Out27 : List Byte := [0#8, 2#8, 4#8, 8#8, 10#8, 12#8, 66#8, 12#8, 0#8, 8#8, 32#8, 8#8, 96#8, 47#8, 2#8, 0#8]
theorem s2Chunk27 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor27 =
  some (s2Out27, s2Cursor28, 1221) := by decide

def s2Out28 : List Byte := [48#8, 0#8, 2#8, 4#8, 2#8, 0#8, 0#8, 48#8, 0#8, 6#8, 10#8, 2#8, 0#8, 2#8, 6#8, 0#8]
theorem s2Chunk28 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor28 =
  some (s2Out28, s2Cursor29, 861) := by decide

def s2Out29 : List Byte := [0#8, 64#8, 1#8, 4#8, 4#8, 0#8, 30#8, 183#8, 1#8, 30#8, 176#8, 4#8, 6#8, 1#8, 192#8, 4#8]
theorem s2Chunk29 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor29 =
  some (s2Out29, s2Cursor30, 1169) := by decide

def s2Out30 : List Byte := [48#8, 28#8, 1#8, 18#8, 6#8, 0#8, 252#8, 5#8, 6#8, 0#8, 25#8, 0#8, 30#8, 233#8, 1#8, 30#8]
theorem s2Chunk30 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor30 =
  some (s2Out30, s2Cursor31, 1263) := by decide

def s2Out31 : List Byte := [0#8, 244#8, 4#8, 184#8, 5#8, 6#8, 128#8, 1#8, 0#8, 0#8, 48#8, 16#8, 5#8, 16#8, 78#8, 0#8]
theorem s2Chunk31 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor31 =
  some (s2Out31, s2Cursor32, 1260) := by decide

def s2Out32 : List Byte := [4#8, 0#8, 4#8, 0#8, 0#8, 0#8, 0#8, 0#8, 24#8, 16#8, 0#8, 0#8, 10#8, 14#8, 2#8, 2#8]
theorem s2Chunk32 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor32 =
  some (s2Out32, s2Cursor33, 848) := by decide

def s2Out33 : List Byte := [8#8, 0#8, 16#8, 6#8, 0#8, 16#8, 16#8, 33#8, 61#8, 0#8, 0#8, 0#8, 2#8, 75#8, 0#8, 15#8]
theorem s2Chunk33 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor33 =
  some (s2Out33, s2Cursor34, 1195) := by decide

def s2Out34 : List Byte := [28#8, 0#8, 2#8, 16#8, 0#8, 0#8, 11#8, 2#8, 2#8, 17#8, 2#8, 44#8, 44#8, 25#8, 0#8, 4#8]
theorem s2Chunk34 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor34 =
  some (s2Out34, s2Cursor35, 1143) := by decide

def s2Out35 : List Byte := [6#8, 1#8, 2#8, 2#8, 8#8, 0#8, 0#8, 0#8, 0#8, 34#8, 32#8, 32#8, 137#8, 3#8, 2#8, 2#8]
theorem s2Chunk35 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor35 =
  some (s2Out35, s2Cursor36, 1049) := by decide

def s2Out36 : List Byte := [0#8, 4#8, 0#8, 20#8, 6#8, 129#8, 3#8, 32#8, 34#8, 0#8, 34#8, 28#8, 175#8, 3#8, 0#8, 4#8]
theorem s2Chunk36 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor36 =
  some (s2Out36, s2Cursor37, 1302) := by decide

def s2Out37 : List Byte := [6#8, 64#8, 8#8, 183#8, 2#8, 2#8, 10#8, 0#8, 28#8, 2#8, 127#8, 10#8, 2#8, 2#8, 2#8, 4#8]
theorem s2Chunk37 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor37 =
  some (s2Out37, s2Cursor38, 1140) := by decide

def s2Out38 : List Byte := [6#8, 0#8, 34#8, 0#8, 2#8, 80#8, 0#8, 2#8, 4#8, 6#8, 8#8, 10#8, 12#8, 14#8, 0#8, 0#8]
theorem s2Chunk38 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor38 =
  some (s2Out38, s2Cursor39, 1010) := by decide

def s2Out39 : List Byte := [128#8, 1#8, 128#8, 1#8, 0#8, 142#8, 2#8, 16#8, 18#8, 20#8, 16#8, 16#8, 112#8, 0#8, 0#8, 14#8]
theorem s2Chunk39 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor39 =
  some (s2Out39, s2Cursor40, 1247) := by decide

def s2Out40 : List Byte := [114#8, 142#8, 2#8, 2#8, 14#8, 14#8, 14#8, 114#8, 14#8, 14#8, 1#8, 14#8, 114#8, 14#8, 0#8, 31#8]
theorem s2Chunk40 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor40 =
  some (s2Out40, s2Cursor41, 1276) := by decide

def s2Out41 : List Byte := [0#8, 0#8, 128#8, 4#8, 72#8, 64#8, 6#8, 32#8, 2#8, 2#8, 4#8, 4#8, 6#8, 6#8, 8#8, 10#8]
theorem s2Chunk41 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor41 =
  some (s2Out41, s2Cursor42, 1088) := by decide

def s2Out42 : List Byte := [12#8, 14#8, 8#8, 0#8, 0#8, 128#8, 1#8, 0#8, 128#8, 128#8, 8#8, 192#8, 2#8, 0#8, 64#8, 7#8]
theorem s2Chunk42 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor42 =
  some (s2Out42, s2Cursor43, 1156) := by decide

def s2Out43 : List Byte := [0#8, 0#8, 0#8, 2#8, 64#8, 0#8, 0#8, 7#8, 0#8, 179#8, 1#8, 0#8, 7#8, 7#8, 0#8, 2#8]
theorem s2Chunk43 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor43 =
  some (s2Out43, s2Cursor44, 955) := by decide

def s2Out44 : List Byte := [4#8, 64#8, 33#8, 233#8, 10#8, 31#8, 0#8, 160#8, 1#8, 0#8, 8#8, 128#8, 4#8, 6#8, 10#8, 4#8]
theorem s2Chunk44 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor44 =
  some (s2Out44, s2Cursor45, 1289) := by decide

def s2Out45 : List Byte := [0#8, 119#8, 2#8, 0#8, 208#8, 3#8, 210#8, 3#8, 0#8, 6#8, 32#8, 0#8, 2#8, 0#8, 179#8, 11#8]
theorem s2Chunk45 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor45 =
  some (s2Out45, s2Cursor46, 1195) := by decide

def s2Out46 : List Byte := [56#8, 0#8, 0#8, 84#8, 0#8, 72#8, 8#8, 132#8, 3#8, 134#8, 3#8, 2#8, 44#8, 37#8, 44#8, 181#8]
theorem s2Chunk46 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor46 =
  some (s2Out46, s2Cursor47, 1529) := by decide

def s2Out47 : List Byte := [11#8, 128#8, 4#8, 80#8, 0#8, 2#8, 0#8, 128#8, 1#8, 128#8, 1#8, 193#8, 2#8, 128#8, 8#8, 240#8]
theorem s2Chunk47 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor47 =
  some (s2Out47, s2Cursor48, 1250) := by decide

def s2Out48 : List Byte := [4#8, 4#8, 200#8, 1#8, 10#8, 0#8, 2#8, 2#8, 184#8, 6#8, 109#8, 0#8, 32#8, 217#8, 11#8, 56#8]
theorem s2Chunk48 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor48 =
  some (s2Out48, s2Cursor49, 1370) := by decide

def s2Out49 : List Byte := [24#8, 2#8, 36#8, 96#8, 46#8, 2#8, 6#8, 128#8, 24#8, 0#8, 18#8, 6#8, 82#8, 0#8, 4#8, 132#8]
theorem s2Chunk49 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor49 =
  some (s2Out49, s2Cursor50, 1383) := by decide

def s2Out50 : List Byte := [3#8, 10#8, 134#8, 3#8, 12#8, 136#8, 3#8, 14#8, 138#8, 3#8, 16#8, 4#8, 64#8, 144#8, 1#8, 1#8]
theorem s2Chunk50 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor50 =
  some (s2Out50, s2Cursor51, 1490) := by decide

def s2Out51 : List Byte := [31#8, 84#8, 2#8, 68#8, 76#8, 18#8, 144#8, 1#8, 6#8, 144#8, 24#8, 1#8, 80#8, 72#8, 4#8, 143#8]
theorem s2Chunk51 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor51 =
  some (s2Out51, s2Cursor52, 1610) := by decide

def s2Out52 : List Byte := [1#8, 15#8, 32#8, 36#8, 2#8, 8#8, 10#8, 12#8, 14#8, 26#8, 0#8, 6#8, 4#8, 158#8, 2#8, 80#8]
theorem s2Chunk52 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor52 =
  some (s2Out52, s2Cursor53, 1315) := by decide

def s2Out53 : List Byte := [34#8, 5#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 66#8, 0#8, 128#8, 1#8, 128#8, 1#8, 142#8]
theorem s2Chunk53 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor53 =
  some (s2Out53, s2Cursor54, 1007) := by decide

def s2Out54 : List Byte := [2#8, 54#8, 0#8, 0#8, 4#8, 6#8, 0#8, 2#8, 4#8, 142#8, 2#8, 14#8, 14#8, 114#8, 14#8, 1#8]
theorem s2Chunk54 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 16 s2Cursor54 =
  some (s2Out54, s2Cursor55, 1049) := by decide

def s2Out55 : List Byte := [0#8]
theorem s2Chunk55 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 1 s2Cursor55 =
  some (s2Out55, s2Cursor56, 33) := by decide

def s2Tail56 : List Byte := []
theorem s2TailProof56 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 0 s2Cursor56 =
  some (s2Tail56, s2Cursor56, 0) := rfl

def s2Tail55 : List Byte := s2Out55 ++ s2Tail56
theorem s2TailProof55 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 1 s2Cursor55 =
  some (s2Tail55, s2Cursor56, 33) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 1 0
    s2Cursor55 s2Out55 s2Cursor56 33
    s2Tail56 s2Cursor56 0 s2Chunk55 s2TailProof56

def s2Tail54 : List Byte := s2Out54 ++ s2Tail55
theorem s2TailProof54 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 17 s2Cursor54 =
  some (s2Tail54, s2Cursor56, 1082) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 1
    s2Cursor54 s2Out54 s2Cursor55 1049
    s2Tail55 s2Cursor56 33 s2Chunk54 s2TailProof55

def s2Tail53 : List Byte := s2Out53 ++ s2Tail54
theorem s2TailProof53 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 33 s2Cursor53 =
  some (s2Tail53, s2Cursor56, 2089) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 17
    s2Cursor53 s2Out53 s2Cursor54 1007
    s2Tail54 s2Cursor56 1082 s2Chunk53 s2TailProof54

def s2Tail52 : List Byte := s2Out52 ++ s2Tail53
theorem s2TailProof52 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 49 s2Cursor52 =
  some (s2Tail52, s2Cursor56, 3404) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 33
    s2Cursor52 s2Out52 s2Cursor53 1315
    s2Tail53 s2Cursor56 2089 s2Chunk52 s2TailProof53

def s2Tail51 : List Byte := s2Out51 ++ s2Tail52
theorem s2TailProof51 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 65 s2Cursor51 =
  some (s2Tail51, s2Cursor56, 5014) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 49
    s2Cursor51 s2Out51 s2Cursor52 1610
    s2Tail52 s2Cursor56 3404 s2Chunk51 s2TailProof52

def s2Tail50 : List Byte := s2Out50 ++ s2Tail51
theorem s2TailProof50 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 81 s2Cursor50 =
  some (s2Tail50, s2Cursor56, 6504) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 65
    s2Cursor50 s2Out50 s2Cursor51 1490
    s2Tail51 s2Cursor56 5014 s2Chunk50 s2TailProof51

def s2Tail49 : List Byte := s2Out49 ++ s2Tail50
theorem s2TailProof49 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 97 s2Cursor49 =
  some (s2Tail49, s2Cursor56, 7887) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 81
    s2Cursor49 s2Out49 s2Cursor50 1383
    s2Tail50 s2Cursor56 6504 s2Chunk49 s2TailProof50

def s2Tail48 : List Byte := s2Out48 ++ s2Tail49
theorem s2TailProof48 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 113 s2Cursor48 =
  some (s2Tail48, s2Cursor56, 9257) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 97
    s2Cursor48 s2Out48 s2Cursor49 1370
    s2Tail49 s2Cursor56 7887 s2Chunk48 s2TailProof49

def s2Tail47 : List Byte := s2Out47 ++ s2Tail48
theorem s2TailProof47 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 129 s2Cursor47 =
  some (s2Tail47, s2Cursor56, 10507) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 113
    s2Cursor47 s2Out47 s2Cursor48 1250
    s2Tail48 s2Cursor56 9257 s2Chunk47 s2TailProof48

def s2Tail46 : List Byte := s2Out46 ++ s2Tail47
theorem s2TailProof46 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 145 s2Cursor46 =
  some (s2Tail46, s2Cursor56, 12036) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 129
    s2Cursor46 s2Out46 s2Cursor47 1529
    s2Tail47 s2Cursor56 10507 s2Chunk46 s2TailProof47

def s2Tail45 : List Byte := s2Out45 ++ s2Tail46
theorem s2TailProof45 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 161 s2Cursor45 =
  some (s2Tail45, s2Cursor56, 13231) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 145
    s2Cursor45 s2Out45 s2Cursor46 1195
    s2Tail46 s2Cursor56 12036 s2Chunk45 s2TailProof46

def s2Tail44 : List Byte := s2Out44 ++ s2Tail45
theorem s2TailProof44 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 177 s2Cursor44 =
  some (s2Tail44, s2Cursor56, 14520) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 161
    s2Cursor44 s2Out44 s2Cursor45 1289
    s2Tail45 s2Cursor56 13231 s2Chunk44 s2TailProof45

def s2Tail43 : List Byte := s2Out43 ++ s2Tail44
theorem s2TailProof43 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 193 s2Cursor43 =
  some (s2Tail43, s2Cursor56, 15475) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 177
    s2Cursor43 s2Out43 s2Cursor44 955
    s2Tail44 s2Cursor56 14520 s2Chunk43 s2TailProof44

def s2Tail42 : List Byte := s2Out42 ++ s2Tail43
theorem s2TailProof42 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 209 s2Cursor42 =
  some (s2Tail42, s2Cursor56, 16631) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 193
    s2Cursor42 s2Out42 s2Cursor43 1156
    s2Tail43 s2Cursor56 15475 s2Chunk42 s2TailProof43

def s2Tail41 : List Byte := s2Out41 ++ s2Tail42
theorem s2TailProof41 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 225 s2Cursor41 =
  some (s2Tail41, s2Cursor56, 17719) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 209
    s2Cursor41 s2Out41 s2Cursor42 1088
    s2Tail42 s2Cursor56 16631 s2Chunk41 s2TailProof42

def s2Tail40 : List Byte := s2Out40 ++ s2Tail41
theorem s2TailProof40 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 241 s2Cursor40 =
  some (s2Tail40, s2Cursor56, 18995) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 225
    s2Cursor40 s2Out40 s2Cursor41 1276
    s2Tail41 s2Cursor56 17719 s2Chunk40 s2TailProof41

def s2Tail39 : List Byte := s2Out39 ++ s2Tail40
theorem s2TailProof39 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 257 s2Cursor39 =
  some (s2Tail39, s2Cursor56, 20242) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 241
    s2Cursor39 s2Out39 s2Cursor40 1247
    s2Tail40 s2Cursor56 18995 s2Chunk39 s2TailProof40

def s2Tail38 : List Byte := s2Out38 ++ s2Tail39
theorem s2TailProof38 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 273 s2Cursor38 =
  some (s2Tail38, s2Cursor56, 21252) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 257
    s2Cursor38 s2Out38 s2Cursor39 1010
    s2Tail39 s2Cursor56 20242 s2Chunk38 s2TailProof39

def s2Tail37 : List Byte := s2Out37 ++ s2Tail38
theorem s2TailProof37 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 289 s2Cursor37 =
  some (s2Tail37, s2Cursor56, 22392) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 273
    s2Cursor37 s2Out37 s2Cursor38 1140
    s2Tail38 s2Cursor56 21252 s2Chunk37 s2TailProof38

def s2Tail36 : List Byte := s2Out36 ++ s2Tail37
theorem s2TailProof36 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 305 s2Cursor36 =
  some (s2Tail36, s2Cursor56, 23694) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 289
    s2Cursor36 s2Out36 s2Cursor37 1302
    s2Tail37 s2Cursor56 22392 s2Chunk36 s2TailProof37

def s2Tail35 : List Byte := s2Out35 ++ s2Tail36
theorem s2TailProof35 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 321 s2Cursor35 =
  some (s2Tail35, s2Cursor56, 24743) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 305
    s2Cursor35 s2Out35 s2Cursor36 1049
    s2Tail36 s2Cursor56 23694 s2Chunk35 s2TailProof36

def s2Tail34 : List Byte := s2Out34 ++ s2Tail35
theorem s2TailProof34 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 337 s2Cursor34 =
  some (s2Tail34, s2Cursor56, 25886) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 321
    s2Cursor34 s2Out34 s2Cursor35 1143
    s2Tail35 s2Cursor56 24743 s2Chunk34 s2TailProof35

def s2Tail33 : List Byte := s2Out33 ++ s2Tail34
theorem s2TailProof33 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 353 s2Cursor33 =
  some (s2Tail33, s2Cursor56, 27081) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 337
    s2Cursor33 s2Out33 s2Cursor34 1195
    s2Tail34 s2Cursor56 25886 s2Chunk33 s2TailProof34

def s2Tail32 : List Byte := s2Out32 ++ s2Tail33
theorem s2TailProof32 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 369 s2Cursor32 =
  some (s2Tail32, s2Cursor56, 27929) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 353
    s2Cursor32 s2Out32 s2Cursor33 848
    s2Tail33 s2Cursor56 27081 s2Chunk32 s2TailProof33

def s2Tail31 : List Byte := s2Out31 ++ s2Tail32
theorem s2TailProof31 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 385 s2Cursor31 =
  some (s2Tail31, s2Cursor56, 29189) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 369
    s2Cursor31 s2Out31 s2Cursor32 1260
    s2Tail32 s2Cursor56 27929 s2Chunk31 s2TailProof32

def s2Tail30 : List Byte := s2Out30 ++ s2Tail31
theorem s2TailProof30 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 401 s2Cursor30 =
  some (s2Tail30, s2Cursor56, 30452) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 385
    s2Cursor30 s2Out30 s2Cursor31 1263
    s2Tail31 s2Cursor56 29189 s2Chunk30 s2TailProof31

def s2Tail29 : List Byte := s2Out29 ++ s2Tail30
theorem s2TailProof29 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 417 s2Cursor29 =
  some (s2Tail29, s2Cursor56, 31621) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 401
    s2Cursor29 s2Out29 s2Cursor30 1169
    s2Tail30 s2Cursor56 30452 s2Chunk29 s2TailProof30

def s2Tail28 : List Byte := s2Out28 ++ s2Tail29
theorem s2TailProof28 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 433 s2Cursor28 =
  some (s2Tail28, s2Cursor56, 32482) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 417
    s2Cursor28 s2Out28 s2Cursor29 861
    s2Tail29 s2Cursor56 31621 s2Chunk28 s2TailProof29

def s2Tail27 : List Byte := s2Out27 ++ s2Tail28
theorem s2TailProof27 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 449 s2Cursor27 =
  some (s2Tail27, s2Cursor56, 33703) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 433
    s2Cursor27 s2Out27 s2Cursor28 1221
    s2Tail28 s2Cursor56 32482 s2Chunk27 s2TailProof28

def s2Tail26 : List Byte := s2Out26 ++ s2Tail27
theorem s2TailProof26 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 465 s2Cursor26 =
  some (s2Tail26, s2Cursor56, 34859) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 449
    s2Cursor26 s2Out26 s2Cursor27 1156
    s2Tail27 s2Cursor56 33703 s2Chunk26 s2TailProof27

def s2Tail25 : List Byte := s2Out25 ++ s2Tail26
theorem s2TailProof25 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 481 s2Cursor25 =
  some (s2Tail25, s2Cursor56, 36109) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 465
    s2Cursor25 s2Out25 s2Cursor26 1250
    s2Tail26 s2Cursor56 34859 s2Chunk25 s2TailProof26

def s2Tail24 : List Byte := s2Out24 ++ s2Tail25
theorem s2TailProof24 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 497 s2Cursor24 =
  some (s2Tail24, s2Cursor56, 37236) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 481
    s2Cursor24 s2Out24 s2Cursor25 1127
    s2Tail25 s2Cursor56 36109 s2Chunk24 s2TailProof25

def s2Tail23 : List Byte := s2Out23 ++ s2Tail24
theorem s2TailProof23 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 513 s2Cursor23 =
  some (s2Tail23, s2Cursor56, 38460) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 497
    s2Cursor23 s2Out23 s2Cursor24 1224
    s2Tail24 s2Cursor56 37236 s2Chunk23 s2TailProof24

def s2Tail22 : List Byte := s2Out22 ++ s2Tail23
theorem s2TailProof22 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 529 s2Cursor22 =
  some (s2Tail22, s2Cursor56, 39655) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 513
    s2Cursor22 s2Out22 s2Cursor23 1195
    s2Tail23 s2Cursor56 38460 s2Chunk22 s2TailProof23

def s2Tail21 : List Byte := s2Out21 ++ s2Tail22
theorem s2TailProof21 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 545 s2Cursor21 =
  some (s2Tail21, s2Cursor56, 40931) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 529
    s2Cursor21 s2Out21 s2Cursor22 1276
    s2Tail22 s2Cursor56 39655 s2Chunk21 s2TailProof22

def s2Tail20 : List Byte := s2Out20 ++ s2Tail21
theorem s2TailProof20 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 561 s2Cursor20 =
  some (s2Tail20, s2Cursor56, 42100) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 545
    s2Cursor20 s2Out20 s2Cursor21 1169
    s2Tail21 s2Cursor56 40931 s2Chunk20 s2TailProof21

def s2Tail19 : List Byte := s2Out19 ++ s2Tail20
theorem s2TailProof19 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 577 s2Cursor19 =
  some (s2Tail19, s2Cursor56, 43496) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 561
    s2Cursor19 s2Out19 s2Cursor20 1396
    s2Tail20 s2Cursor56 42100 s2Chunk19 s2TailProof20

def s2Tail18 : List Byte := s2Out18 ++ s2Tail19
theorem s2TailProof18 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 593 s2Cursor18 =
  some (s2Tail18, s2Cursor56, 44743) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 577
    s2Cursor18 s2Out18 s2Cursor19 1247
    s2Tail19 s2Cursor56 43496 s2Chunk18 s2TailProof19

def s2Tail17 : List Byte := s2Out17 ++ s2Tail18
theorem s2TailProof17 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 609 s2Cursor17 =
  some (s2Tail17, s2Cursor56, 46126) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 593
    s2Cursor17 s2Out17 s2Cursor18 1383
    s2Tail18 s2Cursor56 44743 s2Chunk17 s2TailProof18

def s2Tail16 : List Byte := s2Out16 ++ s2Tail17
theorem s2TailProof16 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 625 s2Cursor16 =
  some (s2Tail16, s2Cursor56, 47282) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 609
    s2Cursor16 s2Out16 s2Cursor17 1156
    s2Tail17 s2Cursor56 46126 s2Chunk16 s2TailProof17

def s2Tail15 : List Byte := s2Out15 ++ s2Tail16
theorem s2TailProof15 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 641 s2Cursor15 =
  some (s2Tail15, s2Cursor56, 48516) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 625
    s2Cursor15 s2Out15 s2Cursor16 1234
    s2Tail16 s2Cursor56 47282 s2Chunk15 s2TailProof16

def s2Tail14 : List Byte := s2Out14 ++ s2Tail15
theorem s2TailProof14 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 657 s2Cursor14 =
  some (s2Tail14, s2Cursor56, 49753) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 641
    s2Cursor14 s2Out14 s2Cursor15 1237
    s2Tail15 s2Cursor56 48516 s2Chunk14 s2TailProof15

def s2Tail13 : List Byte := s2Out13 ++ s2Tail14
theorem s2TailProof13 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 673 s2Cursor13 =
  some (s2Tail13, s2Cursor56, 51201) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 657
    s2Cursor13 s2Out13 s2Cursor14 1448
    s2Tail14 s2Cursor56 49753 s2Chunk13 s2TailProof14

def s2Tail12 : List Byte := s2Out12 ++ s2Tail13
theorem s2TailProof12 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 689 s2Cursor12 =
  some (s2Tail12, s2Cursor56, 52438) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 673
    s2Cursor12 s2Out12 s2Cursor13 1237
    s2Tail13 s2Cursor56 51201 s2Chunk12 s2TailProof13

def s2Tail11 : List Byte := s2Out11 ++ s2Tail12
theorem s2TailProof11 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 705 s2Cursor11 =
  some (s2Tail11, s2Cursor56, 53633) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 689
    s2Cursor11 s2Out11 s2Cursor12 1195
    s2Tail12 s2Cursor56 52438 s2Chunk11 s2TailProof12

def s2Tail10 : List Byte := s2Out10 ++ s2Tail11
theorem s2TailProof10 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 721 s2Cursor10 =
  some (s2Tail10, s2Cursor56, 54909) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 705
    s2Cursor10 s2Out10 s2Cursor11 1276
    s2Tail11 s2Cursor56 53633 s2Chunk10 s2TailProof11

def s2Tail9 : List Byte := s2Out9 ++ s2Tail10
theorem s2TailProof9 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 737 s2Cursor9 =
  some (s2Tail9, s2Cursor56, 56036) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 721
    s2Cursor9 s2Out9 s2Cursor10 1127
    s2Tail10 s2Cursor56 54909 s2Chunk9 s2TailProof10

def s2Tail8 : List Byte := s2Out8 ++ s2Tail9
theorem s2TailProof8 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 753 s2Cursor8 =
  some (s2Tail8, s2Cursor56, 57312) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 737
    s2Cursor8 s2Out8 s2Cursor9 1276
    s2Tail9 s2Cursor56 56036 s2Chunk8 s2TailProof9

def s2Tail7 : List Byte := s2Out7 ++ s2Tail8
theorem s2TailProof7 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 769 s2Cursor7 =
  some (s2Tail7, s2Cursor56, 58789) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 753
    s2Cursor7 s2Out7 s2Cursor8 1477
    s2Tail8 s2Cursor56 57312 s2Chunk7 s2TailProof8

def s2Tail6 : List Byte := s2Out6 ++ s2Tail7
theorem s2TailProof6 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 785 s2Cursor6 =
  some (s2Tail6, s2Cursor56, 60052) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 769
    s2Cursor6 s2Out6 s2Cursor7 1263
    s2Tail7 s2Cursor56 58789 s2Chunk6 s2TailProof7

def s2Tail5 : List Byte := s2Out5 ++ s2Tail6
theorem s2TailProof5 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 801 s2Cursor5 =
  some (s2Tail5, s2Cursor56, 61072) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 785
    s2Cursor5 s2Out5 s2Cursor6 1020
    s2Tail6 s2Cursor56 60052 s2Chunk5 s2TailProof6

def s2Tail4 : List Byte := s2Out4 ++ s2Tail5
theorem s2TailProof4 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 817 s2Cursor4 =
  some (s2Tail4, s2Cursor56, 62387) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 801
    s2Cursor4 s2Out4 s2Cursor5 1315
    s2Tail5 s2Cursor56 61072 s2Chunk4 s2TailProof5

def s2Tail3 : List Byte := s2Out3 ++ s2Tail4
theorem s2TailProof3 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 833 s2Cursor3 =
  some (s2Tail3, s2Cursor56, 63530) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 817
    s2Cursor3 s2Out3 s2Cursor4 1143
    s2Tail4 s2Cursor56 62387 s2Chunk3 s2TailProof4

def s2Tail2 : List Byte := s2Out2 ++ s2Tail3
theorem s2TailProof2 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 849 s2Cursor2 =
  some (s2Tail2, s2Cursor56, 65020) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 833
    s2Cursor2 s2Out2 s2Cursor3 1490
    s2Tail3 s2Cursor56 63530 s2Chunk2 s2TailProof3

def s2Tail1 : List Byte := s2Out1 ++ s2Tail2
theorem s2TailProof1 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 865 s2Cursor1 =
  some (s2Tail1, s2Cursor56, 66455) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 849
    s2Cursor1 s2Out1 s2Cursor2 1435
    s2Tail2 s2Cursor56 65020 s2Chunk1 s2TailProof2

def s2Tail0 : List Byte := s2Out0 ++ s2Tail1
theorem s2TailProof0 : checkedDecode s2Scope s2Read 16776227#64 16776237#64 881 s2Cursor0 =
  some (s2Tail0, s2Cursor56, 67666) :=
  checkedDecode_add s2Scope s2Read 16776227#64 16776237#64 16 865
    s2Cursor0 s2Out0 s2Cursor1 1211
    s2Tail1 s2Cursor56 66455 s2Chunk0 s2TailProof1

theorem stream2_values :
    (checkedDecode s2Scope s2Read 16776227#64 16776237#64 881 s2Cursor0).map
      (fun result => result.1.map BitVec.toNat) = some YukonR50.Huffman.stream2Decoded := by
  rw [s2TailProof0]
  decide

#print axioms stream2_values

end YukonR50.HuffmanBookFacts

end R50Bundle_HuffmanBookFacts2


section R50Bundle_HuffmanBookFactsAll

#print axioms YukonR50.HuffmanBookFacts.stream0_values
#print axioms YukonR50.HuffmanBookFacts.stream1_values
#print axioms YukonR50.HuffmanBookFacts.stream2_values

end R50Bundle_HuffmanBookFactsAll


section R50Bundle_ReaderFromData

/-! Bridge exact image bytes to the bounded decoder readers. No total-memory
enumeration is required: every requested byte lies in a checked image slice. -/
namespace YukonR50.ReaderFromData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.BootLoaded YukonR50.HuffmanBookFacts
open YukonR50.HuffmanWord YukonR50.HuffmanBook YukonR50.BootMemory
open ShrincsGolfCandidate.R50.SemanticVm
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem arrayReader_of_slice (source : List Byte) (book : Array Byte)
    (base off : Nat) (s : MachineState)
    (slice : book.toList = (source.drop off).take book.size)
    (fits : off + book.size ≤ source.length)
    (bound : base + source.length < 2^64)
    (present : ∀ i (hi : i < source.length),
      s.getByte (BitVec.ofNat 64 (base + i)) = source[i])
    (a : Word) (ha : base + off ≤ a.toNat ∧ a.toNat < base + off + book.size) :
    s.getByte a = arrayRead book (a - BitVec.ofNat 64 (base + off)) := by
  let i := a.toNat - (base + off)
  have hi : i < book.size := by dsimp [i]; omega
  have hs : off + i < source.length := by omega
  have hb : base + off + i < 2^64 := by omega
  have ib : i < 2^64 := by omega
  have aw : a = BitVec.ofNat 64 (base + off + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    dsimp [i]; omega
  have diff : (a - BitVec.ofNat 64 (base + off)).toNat = i := by
    rw [aw, BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 (base + off)) (BitVec.ofNat 64 i),
      BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ib]
  have p := present (off + i) hs
  have pa : s.getByte a = source[off + i] := by
    rw [aw, Nat.add_assoc]; exact p
  rw [pa]
  unfold arrayRead
  rw [diff, ← Array.getElem?_toList, slice, List.getElem?_take_of_lt hi,
    List.getElem?_drop, List.getElem?_eq_getElem hs]
  rfl

theorem s0_slice : s0Data.toList = (vmData.drop 0).take s0Data.size := by decide +kernel
theorem s1_slice : s1Data.toList = (vmData.drop 487).take s1Data.size := by decide +kernel
theorem s2_slice : s2Data.toList = (vmData.drop 1567).take s2Data.size := by decide +kernel

theorem s0_reader (s : MachineState) (data : DataAt s) :
    ∀ a, s0Scope a = true → s.getByte a = s0Read a := by
  intro a ha
  have hp : 16774656 ≤ a.toNat ∧ a.toNat < 16775144 := of_decide_eq_true ha
  exact arrayReader_of_slice vmData s0Data VM_SOURCE_BASE 0 s s0_slice
    (by rw [vmData_len]; change 0+488 ≤ 2550; decide)
    (by rw [vmData_len]; decide) data a hp

theorem s1_reader (s : MachineState) (data : DataAt s) :
    ∀ a, s1Scope a = true → s.getByte a = s1Read a := by
  intro a ha
  have hp : 16775143 ≤ a.toNat ∧ a.toNat < 16776224 := of_decide_eq_true ha
  exact arrayReader_of_slice vmData s1Data VM_SOURCE_BASE 487 s s1_slice
    (by rw [vmData_len]; change 487+1081 ≤ 2550; decide)
    (by rw [vmData_len]; decide) data a hp

theorem s2_reader (s : MachineState) (data : DataAt s) :
    ∀ a, s2Scope a = true → s.getByte a = s2Read a := by
  intro a ha
  have hp : 16776223 ≤ a.toNat ∧ a.toNat < 16776943 := of_decide_eq_true ha
  exact arrayReader_of_slice vmData s2Data VM_SOURCE_BASE 1567 s s2_slice
    (by rw [vmData_len]; change 1567+720 ≤ 2550; decide)
    (by rw [vmData_len]; decide) data a hp

theorem dataAt_mem_congr {s t : MachineState}
    (mem : ∀ a, t.getMem a = s.getMem a) (data : DataAt s) : DataAt t := by
  intro i hi
  rw [YukonR50.HuffmanLoop.bytes_of_mem mem]
  exact data i hi

#print axioms arrayReader_of_slice
#print axioms s0_reader
#print axioms s1_reader
#print axioms s2_reader
#print axioms dataAt_mem_congr
end YukonR50.ReaderFromData

end R50Bundle_ReaderFromData


section R50Bundle_BootMemoryFrame

/-! Image-source preservation and exact output footprints for native boot. -/
namespace YukonR50.BootMemoryFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.BootLoaded YukonR50.BootMemory YukonR50.HuffmanBook
open YukonR50.HuffmanLoop
set_option maxRecDepth 8000

theorem byte_access_valid {a : Word} (bound : a.toNat < MEMORY_BYTES) :
    accessValid a 1 = true := by
  change (decide (a.toNat + 1 ≤ MEMORY_BYTES) && decide (a.toNat % 1 = 0)) = true
  simp only [Nat.mod_one, decide_true, Bool.and_true, decide_eq_true_eq]
  omega

theorem byte_access_valid_nat (a : Nat) (bound : a < MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 1 = true := by
  apply byte_access_valid
  have small : a < 18446744073709551616 := by
    change a < 16777216 at bound; omega
  change a % 18446744073709551616 < MEMORY_BYTES
  simpa only [Nat.mod_eq_of_lt small] using bound

theorem dataAt_putBytes (s : MachineState) (data : DataAt s) (dest : Nat)
    (values : List Byte) (below : dest + values.length ≤ VM_SOURCE_BASE) :
    DataAt (putBytes s dest values) := by
  intro i hi
  rw [putBytes_getByte_away]
  · exact data i hi
  · intro j hj eq
    have same := nat_word_injective (by rw [vmData_len] at hi; dsimp [VM_SOURCE_BASE]; omega)
      (by dsimp [VM_SOURCE_BASE] at below; omega) eq
    omega

theorem bytesAt_mem_congr {s t : MachineState} (dest : Nat) (values : List Byte)
    (mem : ∀ a, t.getMem a = s.getMem a) (present : BytesAt s dest values) :
    BytesAt t dest values := by
  intro i hi; rw [bytes_of_mem mem]; exact present i hi

theorem aligned_word_separated {a : Word} (lo hi dest count : Nat)
    (scope : lo ≤ a.toNat ∧ a.toNat < hi) (gap : dest + count + 7 ≤ lo)
    (destBound : dest + count < 2^64) (i : Nat) (ii : i < count) :
    alignToDword a ≠ alignToDword (BitVec.ofNat 64 (dest+i)) := by
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [alignToDword_toNat, alignToDword_toNat, BitVec.toNat_ofNat] at same
  have small : dest+i < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt small] at same
  omega

theorem bytesAt_putBytes_before (s : MachineState) (first second : Nat)
    (earlier later : List Byte) (present : BytesAt s first earlier)
    (ordered : first + earlier.length ≤ second)
    (bound : second + later.length < 2^64) :
    BytesAt (putBytes s second later) first earlier := by
  intro i hi
  rw [putBytes_getByte_away]
  · exact present i hi
  · intro j hj eq
    have same := nat_word_injective (by omega) (by omega) eq
    omega

theorem headerByte_at (s : MachineState) (data : DataAt s) (off i : Nat)
    (bound : off+i < vmData.length)
    (cursor : s.getReg .x22 = BitVec.ofNat 64 (VM_SOURCE_BASE+off)) :
    YukonR50.HuffmanNative.headerByte s (BitVec.ofNat 64 i) =
      (vmData[off+i]).zeroExtend 64 := by
  unfold YukonR50.HuffmanNative.headerByte
  rw [cursor, ← BitVec.ofNat_add, Nat.add_assoc, data (off+i) bound]

theorem header_valid (s : MachineState) (off : Nat) (bound : off+4 ≤ vmData.length)
    (cursor : s.getReg .x22 = BitVec.ofNat 64 (VM_SOURCE_BASE+off)) :
    ∀ i : Fin 4, accessValid (s.getReg .x22 + BitVec.ofNat 64 i.val) 1 = true := by
  intro i
  rw [cursor, ← BitVec.ofNat_add]
  apply byte_access_valid_nat
  rw [vmData_len] at bound
  change VM_SOURCE_BASE+off+i.val < 16777216
  dsimp [VM_SOURCE_BASE]; omega

#print axioms byte_access_valid
#print axioms dataAt_putBytes
#print axioms bytesAt_mem_congr
#print axioms aligned_word_separated
#print axioms bytesAt_putBytes_before
#print axioms headerByte_at
#print axioms header_valid
end YukonR50.BootMemoryFrame

end R50Bundle_BootMemoryFrame


section R50Bundle_NativeBooks

/-! Exact native execution of each of the three frozen canonical-code books.
Generated by make_native_books.py; every theorem uses the genuine bounded
word-model tables and generic native whole-book execution. -/
namespace YukonR50.NativeBooks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.BootLoaded YukonR50.BootMemory YukonR50.BootMemoryFrame
open YukonR50.HuffmanNative YukonR50.HuffmanLoop YukonR50.HuffmanBook
open YukonR50.HuffmanBookFacts YukonR50.HuffmanRunBook YukonR50.ReaderFromData
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem book0 (s : MachineState) (data : DataAt s)
    (pc : s.pc = 0x1010#64) (source : s.getReg .x22 = 16774656#64)
    (destAt : s.getReg .x23 = 14688256#64) (page : s.getReg .x31 = 14688256#64)
    (remaining : s.getReg .x24 = 3#64) :
    ∃ t steps, steps ≤ 155395 ∧ Steps vmImage s steps steps t ∧
      Frame s t allClobbers ∧ t.pc = 4112#64 ∧ t.getReg .x22 = 16775143#64 ∧
      t.getReg .x23 = 14692352#64 ∧ t.getReg .x31 = 14692352#64 ∧
      t.getReg .x24 = 2#64 ∧ DataAt t ∧ BytesAt t 14688256 s0Tail0 ∧
      (∀ a, t.getMem a = (putBytes s 14688256 s0Tail0).getMem a) := by
  have valid : ∀ a, s0Scope a = true → accessValid a 1 = true := by
    intro a ha
    have range : 16774656 ≤ a.toNat ∧ a.toNat < 16775144 := of_decide_eq_true ha
    apply byte_access_valid
    change a.toNat < 16777216
    omega
  have count : (headerByte s 0#64 ||| (headerByte s 1#64 <<< 8)) = 914#64 := by
    rw [headerByte_at s data 0 0 (by rw [vmData_len]; decide) source,
      headerByte_at s data 0 1 (by rw [vmData_len]; decide) source]
    decide +kernel
  have counts : s.getReg .x22 + 4#64 = 16774660#64 := by rw [source]; decide
  have symbols : (s.getReg .x22 + 4#64) + headerByte s 2#64 = 16774670#64 := by
    rw [headerByte_at s data 0 2 (by rw [vmData_len]; decide) source, source]
    decide +kernel
  have payload : ((s.getReg .x22 + 4#64) + headerByte s 2#64) + headerByte s 3#64 =
      s0Cursor0.inputPtr := by
    rw [headerByte_at s data 0 2 (by rw [vmData_len]; decide) source,
      headerByte_at s data 0 3 (by rw [vmData_len]; decide) source, source]
    decide +kernel
  have validDest : ∀ i, i < 914 → accessValid (BitVec.ofNat 64 (14688256+i)) 1 = true := by
    intro i hi
    apply byte_access_valid_nat
    change 14688256+i < 16777216
    omega
  have separated : ∀ i, i < 914 → ∀ a, s0Scope a = true →
      alignToDword a ≠ alignToDword (BitVec.ofNat 64 (14688256+i)) := by
    intro i hi a ha
    exact aligned_word_separated 16774656 16775144 14688256 914
      (of_decide_eq_true ha) (by decide) (by decide) i hi
  obtain ⟨t, steps, bound, run, frame, tpc, tsource, tdest, tpage, tremain, mem⟩ :=
    run_one_book s0Scope s0Read valid 16774660#64 16774670#64 913 14688256
      s0Cursor0 s0Cursor58 s0Tail0 53413 s pc
      (header_valid s 0 (by rw [vmData_len]; decide) source) count counts symbols payload (by rfl) destAt
      (by decide) s0TailProof0 (s0_reader s data) validDest separated
  refine ⟨t, steps, bound, run, frame, ?_, tsource, ?_, ?_, ?_, ?_, ?_, mem⟩
  · calc
      t.pc = (if s.getReg .x24 - 1#64 = 0#64 then 0x10b4#64 else 0x1010#64) := tpc
      _ = 4112#64 := by rw [remaining]; decide
  · calc
      t.getReg .x23 = s.getReg .x31 + 4096#64 := tdest
      _ = 14692352#64 := by rw [page]; decide
  · calc
      t.getReg .x31 = s.getReg .x31 + 4096#64 := tpage
      _ = 14692352#64 := by rw [page]; decide
  · calc
      t.getReg .x24 = s.getReg .x24 - 1#64 := tremain
      _ = 2#64 := by rw [remaining]; decide
  · exact dataAt_mem_congr mem (dataAt_putBytes s data 14688256 s0Tail0 (by decide +kernel))
  · exact bytesAt_mem_congr 14688256 s0Tail0 mem
      (putBytes_bytesAt s0Tail0 s 14688256 (by decide +kernel))

#print axioms book0

theorem book1 (s : MachineState) (data : DataAt s)
    (pc : s.pc = 0x1010#64) (source : s.getReg .x22 = 16775143#64)
    (destAt : s.getReg .x23 = 14692352#64) (page : s.getReg .x31 = 14692352#64)
    (remaining : s.getReg .x24 = 2#64) :
    ∃ t steps, steps ≤ 316385 ∧ Steps vmImage s steps steps t ∧
      Frame s t allClobbers ∧ t.pc = 4112#64 ∧ t.getReg .x22 = 16776223#64 ∧
      t.getReg .x23 = 14696448#64 ∧ t.getReg .x31 = 14696448#64 ∧
      t.getReg .x24 = 1#64 ∧ DataAt t ∧ BytesAt t 14692352 s1Tail0 ∧
      (∀ a, t.getMem a = (putBytes s 14692352 s1Tail0).getMem a) := by
  have valid : ∀ a, s1Scope a = true → accessValid a 1 = true := by
    intro a ha
    have range : 16775143 ≤ a.toNat ∧ a.toNat < 16776224 := of_decide_eq_true ha
    apply byte_access_valid
    change a.toNat < 16777216
    omega
  have count : (headerByte s 0#64 ||| (headerByte s 1#64 <<< 8)) = 1861#64 := by
    rw [headerByte_at s data 487 0 (by rw [vmData_len]; decide) source,
      headerByte_at s data 487 1 (by rw [vmData_len]; decide) source]
    decide +kernel
  have counts : s.getReg .x22 + 4#64 = 16775147#64 := by rw [source]; decide
  have symbols : (s.getReg .x22 + 4#64) + headerByte s 2#64 = 16775155#64 := by
    rw [headerByte_at s data 487 2 (by rw [vmData_len]; decide) source, source]
    decide +kernel
  have payload : ((s.getReg .x22 + 4#64) + headerByte s 2#64) + headerByte s 3#64 =
      s1Cursor0.inputPtr := by
    rw [headerByte_at s data 487 2 (by rw [vmData_len]; decide) source,
      headerByte_at s data 487 3 (by rw [vmData_len]; decide) source, source]
    decide +kernel
  have validDest : ∀ i, i < 1861 → accessValid (BitVec.ofNat 64 (14692352+i)) 1 = true := by
    intro i hi
    apply byte_access_valid_nat
    change 14692352+i < 16777216
    omega
  have separated : ∀ i, i < 1861 → ∀ a, s1Scope a = true →
      alignToDword a ≠ alignToDword (BitVec.ofNat 64 (14692352+i)) := by
    intro i hi a ha
    exact aligned_word_separated 16775143 16776224 14692352 1861
      (of_decide_eq_true ha) (by decide) (by decide) i hi
  obtain ⟨t, steps, bound, run, frame, tpc, tsource, tdest, tpage, tremain, mem⟩ :=
    run_one_book s1Scope s1Read valid 16775147#64 16775155#64 1860 14692352
      s1Cursor0 s1Cursor117 s1Tail0 123921 s pc
      (header_valid s 487 (by rw [vmData_len]; decide) source) count counts symbols payload (by rfl) destAt
      (by decide) s1TailProof0 (s1_reader s data) validDest separated
  refine ⟨t, steps, bound, run, frame, ?_, tsource, ?_, ?_, ?_, ?_, ?_, mem⟩
  · calc
      t.pc = (if s.getReg .x24 - 1#64 = 0#64 then 0x10b4#64 else 0x1010#64) := tpc
      _ = 4112#64 := by rw [remaining]; decide
  · calc
      t.getReg .x23 = s.getReg .x31 + 4096#64 := tdest
      _ = 14696448#64 := by rw [page]; decide
  · calc
      t.getReg .x31 = s.getReg .x31 + 4096#64 := tpage
      _ = 14696448#64 := by rw [page]; decide
  · calc
      t.getReg .x24 = s.getReg .x24 - 1#64 := tremain
      _ = 1#64 := by rw [remaining]; decide
  · exact dataAt_mem_congr mem (dataAt_putBytes s data 14692352 s1Tail0 (by decide +kernel))
  · exact bytesAt_mem_congr 14692352 s1Tail0 mem
      (putBytes_bytesAt s1Tail0 s 14692352 (by decide +kernel))

#print axioms book1

theorem book2 (s : MachineState) (data : DataAt s)
    (pc : s.pc = 0x1010#64) (source : s.getReg .x22 = 16776223#64)
    (destAt : s.getReg .x23 = 14696448#64) (page : s.getReg .x31 = 14696448#64)
    (remaining : s.getReg .x24 = 1#64) :
    ∃ t steps, steps ≤ 149785 ∧ Steps vmImage s steps steps t ∧
      Frame s t allClobbers ∧ t.pc = 4276#64 ∧ t.getReg .x22 = 16776942#64 ∧
      t.getReg .x23 = 14700544#64 ∧ t.getReg .x31 = 14700544#64 ∧
      t.getReg .x24 = 0#64 ∧ DataAt t ∧ BytesAt t 14696448 s2Tail0 ∧
      (∀ a, t.getMem a = (putBytes s 14696448 s2Tail0).getMem a) := by
  have valid : ∀ a, s2Scope a = true → accessValid a 1 = true := by
    intro a ha
    have range : 16776223 ≤ a.toNat ∧ a.toNat < 16776943 := of_decide_eq_true ha
    apply byte_access_valid
    change a.toNat < 16777216
    omega
  have count : (headerByte s 0#64 ||| (headerByte s 1#64 <<< 8)) = 881#64 := by
    rw [headerByte_at s data 1567 0 (by rw [vmData_len]; decide) source,
      headerByte_at s data 1567 1 (by rw [vmData_len]; decide) source]
    decide +kernel
  have counts : s.getReg .x22 + 4#64 = 16776227#64 := by rw [source]; decide
  have symbols : (s.getReg .x22 + 4#64) + headerByte s 2#64 = 16776237#64 := by
    rw [headerByte_at s data 1567 2 (by rw [vmData_len]; decide) source, source]
    decide +kernel
  have payload : ((s.getReg .x22 + 4#64) + headerByte s 2#64) + headerByte s 3#64 =
      s2Cursor0.inputPtr := by
    rw [headerByte_at s data 1567 2 (by rw [vmData_len]; decide) source,
      headerByte_at s data 1567 3 (by rw [vmData_len]; decide) source, source]
    decide +kernel
  have validDest : ∀ i, i < 881 → accessValid (BitVec.ofNat 64 (14696448+i)) 1 = true := by
    intro i hi
    apply byte_access_valid_nat
    change 14696448+i < 16777216
    omega
  have separated : ∀ i, i < 881 → ∀ a, s2Scope a = true →
      alignToDword a ≠ alignToDword (BitVec.ofNat 64 (14696448+i)) := by
    intro i hi a ha
    exact aligned_word_separated 16776223 16776943 14696448 881
      (of_decide_eq_true ha) (by decide) (by decide) i hi
  obtain ⟨t, steps, bound, run, frame, tpc, tsource, tdest, tpage, tremain, mem⟩ :=
    run_one_book s2Scope s2Read valid 16776227#64 16776237#64 880 14696448
      s2Cursor0 s2Cursor56 s2Tail0 67666 s pc
      (header_valid s 1567 (by rw [vmData_len]; decide) source) count counts symbols payload (by rfl) destAt
      (by decide) s2TailProof0 (s2_reader s data) validDest separated
  refine ⟨t, steps, bound, run, frame, ?_, tsource, ?_, ?_, ?_, ?_, ?_, mem⟩
  · calc
      t.pc = (if s.getReg .x24 - 1#64 = 0#64 then 0x10b4#64 else 0x1010#64) := tpc
      _ = 4276#64 := by rw [remaining]; decide
  · calc
      t.getReg .x23 = s.getReg .x31 + 4096#64 := tdest
      _ = 14700544#64 := by rw [page]; decide
  · calc
      t.getReg .x31 = s.getReg .x31 + 4096#64 := tpage
      _ = 14700544#64 := by rw [page]; decide
  · calc
      t.getReg .x24 = s.getReg .x24 - 1#64 := tremain
      _ = 0#64 := by rw [remaining]; decide
  · exact dataAt_mem_congr mem (dataAt_putBytes s data 14696448 s2Tail0 (by decide +kernel))
  · exact bytesAt_mem_congr 14696448 s2Tail0 mem
      (putBytes_bytesAt s2Tail0 s 14696448 (by decide +kernel))

#print axioms book2

end YukonR50.NativeBooks

end R50Bundle_NativeBooks


section R50Bundle_NativeDecoded

/-! Native entry through all three decoded byte streams, before normalization. -/
namespace YukonR50.NativeDecoded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.BootLoaded YukonR50.BootMemory YukonR50.BootMemoryFrame
open YukonR50.HuffmanNative YukonR50.HuffmanLoop YukonR50.HuffmanBook
open YukonR50.HuffmanBookFacts YukonR50.HuffmanRunBook YukonR50.ReaderFromData
open YukonR50.HuffmanImageCode YukonR50.NativeBooks
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def decodedMemory (s : MachineState) : MachineState :=
  putBytes (putBytes (putBytes s 0xe02000 s0Tail0) 0xe03000 s1Tail0) 0xe04000 s2Tail0

theorem decode_all (s : MachineState) (data : DataAt s)
    (pc : s.pc = 0x1000#64) (stack : s.getReg .x2 = 0xfff600#64) :
    ∃ t steps, steps ≤ 621569 ∧ Steps vmImage s steps steps t ∧
      Frame s t allClobbers ∧ t.pc = 0x10b4#64 ∧ t.getReg .x22 = 0xfffeee#64 ∧
      DataAt t ∧ BytesAt t 0xe02000 s0Tail0 ∧ BytesAt t 0xe03000 s1Tail0 ∧
      BytesAt t 0xe04000 s2Tail0 ∧
      (∀ a, t.getMem a = (decodedMemory s).getMem a) := by
  obtain ⟨u, setupRun, setupFrame, upc, usource, udest, upage, uremain, umem⟩ :=
    setup_step setup_at s pc
  have udata := dataAt_mem_congr umem data
  have ubase : u.getReg .x22 = 0xfff600#64 := usource.trans stack
  obtain ⟨v, kv, bv, run0, frame0, vpc, vsource, vdest, vpage, vremain, vdata, vbytes, vmem⟩ :=
    book0 u udata upc ubase udest upage uremain
  obtain ⟨w, kw, bw, run1, frame1, wpc, wsource, wdest, wpage, wremain, wdata, wbytes, wmem⟩ :=
    book1 v vdata vpc vsource vdest vpage vremain
  obtain ⟨t, kt, bt, run2, frame2, tpc, tsource, tdest, tpage, tremain, tdata, tbytes, tmem⟩ :=
    book2 w wdata wpc wsource wdest wpage wremain
  have wbytes0 : BytesAt w 0xe02000 s0Tail0 :=
    bytesAt_mem_congr 0xe02000 s0Tail0 wmem
      (bytesAt_putBytes_before v 0xe02000 0xe03000 s0Tail0 s1Tail0 vbytes
        (by decide +kernel) (by decide +kernel))
  have tbytes0 : BytesAt t 0xe02000 s0Tail0 :=
    bytesAt_mem_congr 0xe02000 s0Tail0 tmem
      (bytesAt_putBytes_before w 0xe02000 0xe04000 s0Tail0 s2Tail0 wbytes0
        (by decide +kernel) (by decide +kernel))
  have tbytes1 : BytesAt t 0xe03000 s1Tail0 :=
    bytesAt_mem_congr 0xe03000 s1Tail0 tmem
      (bytesAt_putBytes_before w 0xe03000 0xe04000 s1Tail0 s2Tail0 wbytes
        (by decide +kernel) (by decide +kernel))
  have mem0 : ∀ a, v.getMem a = (putBytes s 0xe02000 s0Tail0).getMem a := by
    intro a; rw [vmem]; exact putBytes_mem_congr s0Tail0 0xe02000 umem a
  have mem1 : ∀ a, w.getMem a = (putBytes (putBytes s 0xe02000 s0Tail0) 0xe03000 s1Tail0).getMem a := by
    intro a; rw [wmem]; exact putBytes_mem_congr s1Tail0 0xe03000 mem0 a
  have mem2 : ∀ a, t.getMem a = (decodedMemory s).getMem a := by
    intro a; rw [tmem]; exact putBytes_mem_congr s2Tail0 0xe04000 mem1 a
  have frameU : Frame s u allClobbers := by
    intro r hr
    apply setupFrame r
    intro h
    apply hr
    simp only [List.mem_cons, List.mem_singleton] at h
    simp only [allClobbers, List.mem_cons, List.mem_singleton]
    tauto
  have frameV := frame_trans frameU frame0 (fun _ h => h) (fun _ h => h)
  have frameW := frame_trans frameV frame1 (fun _ h => h) (fun _ h => h)
  have frameT := frame_trans frameW frame2 (fun _ h => h) (fun _ h => h)
  refine ⟨t, 4+kv+kw+kt, by omega, ((setupRun.trans run0).trans run1).trans run2,
    frameT, tpc, tsource, tdata, tbytes0, tbytes1, tbytes, mem2⟩

#print axioms decode_all
end YukonR50.NativeDecoded

end R50Bundle_NativeDecoded


section R50Bundle_DecodedMemoryFrame

/-! The decoder writes only its three private stream pages. Register and record
cells remain zero; every original word outside the reserve is unchanged. -/
namespace YukonR50.DecodedMemoryFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.BootLoaded YukonR50.BootMemory YukonR50.HuffmanBook
open YukonR50.HuffmanBookFacts YukonR50.NativeDecoded
set_option maxRecDepth 16000

theorem putBytes_region (s : MachineState) (dest lo hi : Nat) (values : List Byte)
    (aligned : lo % 8 = 0) (start : lo ≤ dest) (stop : dest+values.length ≤ hi)
    (bound : hi < 2^64) (query : Word) (outside : query.toNat < lo ∨ hi ≤ query.toNat) :
    (putBytes s dest values).getMem query = s.getMem query := by
  apply putBytes_getMem_away
  intro i ib eq
  have same := congrArg BitVec.toNat eq
  rw [alignToDword_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : dest+i < 2^64)] at same
  omega

theorem decoded_memory_away (s : MachineState) (query : Word)
    (outside : query.toNat < 0xe02000 ∨ 0xe05000 ≤ query.toNat) :
    (decodedMemory s).getMem query = s.getMem query := by
  unfold decodedMemory
  rw [putBytes_region _ 0xe04000 0xe02000 0xe05000 s2Tail0 (by decide) (by decide)
      (by decide +kernel) (by decide) query outside,
    putBytes_region _ 0xe03000 0xe02000 0xe05000 s1Tail0 (by decide) (by decide)
      (by decide +kernel) (by decide) query outside,
    putBytes_region _ 0xe02000 0xe02000 0xe05000 s0Tail0 (by decide) (by decide)
      (by decide +kernel) (by decide) query outside]

theorem decoded_memory_outside (s : MachineState) (query : Word) (outside : OutsideReserve query) :
    (decodedMemory s).getMem query = s.getMem query := by
  apply decoded_memory_away
  simp only [OutsideReserve] at outside
  omega

theorem decoded_register_zero (sk : SecretKey) (r : Reg) :
    (decodedMemory (vmStart sk)).getMem (registerAddress r) = 0#64 := by
  have hr := reg_nat_lt r
  rw [decoded_memory_away _ _ (by rw [register_address_nat]; omega)]
  apply getMem_vmStart_vm_zero
  rw [register_address_nat]
  dsimp [VM_LO, VM_HI]
  omega

theorem decoded_record_zero (sk : SecretKey) (i : Fin 914) :
    (decodedMemory (vmStart sk)).getMem (recordAddressAt i) = 0#64 := by
  have hi := i.isLt
  rw [decoded_memory_away _ _ (by rw [record_address_at_nat]; omega)]
  apply getMem_vmStart_vm_zero
  rw [record_address_at_nat]
  dsimp [VM_LO, VM_HI]
  omega

#print axioms putBytes_region
#print axioms decoded_memory_away
#print axioms decoded_memory_outside
#print axioms decoded_register_zero
#print axioms decoded_record_zero
end YukonR50.DecodedMemoryFrame

end R50Bundle_DecodedMemoryFrame


section R50Bundle_NormalizerModel

/-! Machine-shaped pure normalizer model for the frozen 8-byte records.
Reads are explicitly guarded by a source-scope predicate. The bounded ULEB
fuel matches the five-byte finite source certificate; the native loop is
connected separately. No interpreter execution or security claim follows
from a finite model result alone. -/
namespace YukonR50.NormalizerModel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.Records YukonR50.Huffman
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

structure Cursor where
  ops : Word
  regs : Word
  imms : Word
  deriving DecidableEq, Repr

def field (p : Word → Bool) (read : Word → Byte)
    (desc mask ptr before : Word) (pos : Nat) : Option (Word × Word) :=
  if desc &&& mask = 0#64 then some (before, ptr)
  else if p ptr then some (replaceByte before pos (read ptr), ptr + 1#64)
  else none

def uleb (p : Word → Bool) (read : Word → Byte) :
    Nat → Word → Word → Word → Option (Word × Word)
  | 0, _, _, _ => none
  | fuel + 1, ptr, acc, shift =>
      if p ptr then
        let b := (read ptr).zeroExtend 64
        let next := acc ||| ((b &&& 127#64) <<< (shift.toNat % 64))
        if b &&& 128#64 = 0#64 then some (next, ptr + 1#64)
        else uleb p read fuel (ptr + 1#64) next (shift + 7#64)
      else none

def unzig (z desc : Word) : BitVec 32 :=
  (((z >>> 1) ^^^ (0#64 - (z &&& 1#64))) <<< ((desc >>> 4).toNat % 64)).truncate 32

def one (p : Word → Bool) (read : Word → Byte) (descriptors : Word)
    (c : Cursor) : Option (Word × Cursor) := do
  if p c.ops then pure () else none
  let op := read c.ops
  let addr := descriptors + op.zeroExtend 64
  if p addr then pure () else none
  let desc := (read addr).zeroExtend 64
  let mapAddr := addr + 33#64
  if p mapAddr then pure () else none
  let start := replaceByte 0#64 0 (read mapAddr)
  let (a, rp) ← field p read desc 1#64 c.regs start 1
  let (b, rp) ← field p read desc 2#64 rp a 2
  let (d, rp) ← field p read desc 4#64 rp b 3
  let (value, ip) ← if desc &&& 8#64 = 0#64 then pure (d, c.imms)
    else do
      let (z, ip) ← uleb p read 5 c.imms 0#64 0#64
      pure (replaceWord32 d 1 (unzig z desc), ip)
  pure (value, ⟨c.ops + 1#64, rp, ip⟩)

def decode (p : Word → Bool) (read : Word → Byte) (descriptors : Word) :
    Nat → Cursor → Option (List Word × Cursor)
  | 0, c => some ([], c)
  | n + 1, c => do
      let (value, d) ← one p read descriptors c
      let (values, final) ← decode p read descriptors n d
      pure (value :: values, final)

theorem decode_add (p : Word → Bool) (read : Word → Byte) (descriptors : Word)
    (m : Nat) : ∀ n c xs d ys final,
      decode p read descriptors m c = some (xs, d) →
      decode p read descriptors n d = some (ys, final) →
      decode p read descriptors (m + n) c = some (xs ++ ys, final) := by
  induction m with
  | zero =>
      intro n c xs d ys final h1 h2
      simp [decode] at h1
      rcases h1 with ⟨rfl, rfl⟩
      simpa using h2
  | succ m ih =>
      intro n c xs d ys final h1 h2
      cases step : one p read descriptors c with
      | none => simp [decode, step] at h1
      | some pair =>
          rcases pair with ⟨value, middle⟩
          cases tail : decode p read descriptors m middle with
          | none => simp [decode, step, tail] at h1
          | some pair =>
              rcases pair with ⟨rest, ending⟩
              have h := h1
              simp [decode, step, tail] at h
              rcases h with ⟨rfl, rfl⟩
              have joined := ih n middle rest ending ys final tail h2
              simpa [Nat.succ_add, decode, step, joined] using
                (show some (value :: (rest ++ ys), final) = some (value :: (rest ++ ys), final) from rfl)
#print axioms decode_add

theorem field_congr (p : Word → Bool) (read other : Word → Byte)
    (agree : ∀ a, p a = true → read a = other a) (desc mask ptr before : Word) (pos : Nat) :
    field p read desc mask ptr before pos = field p other desc mask ptr before pos := by
  by_cases hz : desc &&& mask = 0#64
  · simp [field, hz]
  · by_cases hp : p ptr = true
    · simp [field, hz, hp, agree ptr hp]
    · simp [field, hz, hp]
#print axioms field_congr

theorem uleb_congr (p : Word → Bool) (read other : Word → Byte)
    (agree : ∀ a, p a = true → read a = other a) (fuel : Nat) :
    ∀ ptr acc shift, uleb p read fuel ptr acc shift = uleb p other fuel ptr acc shift := by
  induction fuel with
  | zero => intro ptr acc shift; rfl
  | succ fuel ih =>
      intro ptr acc shift
      by_cases hp : p ptr = true
      · simp only [uleb, hp, if_true, agree ptr hp]
        split <;> first | rfl | exact ih _ _ _
      · simp [uleb, hp]
#print axioms uleb_congr

theorem one_congr (p : Word → Bool) (read other : Word → Byte)
    (agree : ∀ a, p a = true → read a = other a) (descriptors : Word) (c : Cursor) :
    one p read descriptors c = one p other descriptors c := by
  by_cases ho : p c.ops = true
  · have hop := agree c.ops ho
    simp only [one, ho, if_true, Option.bind_some, hop]
    by_cases hd : p (descriptors + (other c.ops).zeroExtend 64) = true
    · simp only [hd, if_true, Option.bind_some, agree _ hd]
      by_cases hm : p (descriptors + (other c.ops).zeroExtend 64 + 33#64) = true
      · simp only [hm, if_true, Option.bind_some, agree _ hm,
          field_congr p read other agree, uleb_congr p read other agree]
      · simp only [hm, Bool.false_eq_true, if_false, Option.bind_none] <;> rfl
    · simp only [hd, Bool.false_eq_true, if_false, Option.bind_none] <;> rfl
  · simp [one, ho]
#print axioms one_congr

def initialCursor : Cursor := ⟨0xe02000#64, 0xe03000#64, 0xe04000#64⟩
def descriptorBase : Word := 0xfffeee#64

def sourceScope (a : Word) : Bool :=
  decide ((0xe02000 ≤ a.toNat ∧ a.toNat < 0xe02000 + 914) ∨
    (0xe03000 ≤ a.toNat ∧ a.toNat < 0xe03000 + 1861) ∨
    (0xe04000 ≤ a.toNat ∧ a.toNat < 0xe04000 + 881) ∨
    (0xfffeee ≤ a.toNat ∧ a.toNat < 0xfffeee + 66))

def sourceRead (a : Word) : Byte :=
  if 0xe02000 ≤ a.toNat ∧ a.toNat < 0xe02000 + 914 then
    BitVec.ofNat 8 (stream0Decoded.getD (a.toNat - 0xe02000) 0)
  else if 0xe03000 ≤ a.toNat ∧ a.toNat < 0xe03000 + 1861 then
    BitVec.ofNat 8 (stream1Decoded.getD (a.toNat - 0xe03000) 0)
  else if 0xe04000 ≤ a.toNat ∧ a.toNat < 0xe04000 + 881 then
    BitVec.ofNat 8 (stream2Decoded.getD (a.toNat - 0xe04000) 0)
  else if 0xfffeee ≤ a.toNat ∧ a.toNat < 0xfffeee + 33 then
    BitVec.ofNat 8 (YukonR50.Records.descriptors.getD (a.toNat - 0xfffeee) 0)
  else if 0xffff0f ≤ a.toNat ∧ a.toNat < 0xffff0f + 33 then
    BitVec.ofNat 8 (handlerOffsets.getD (a.toNat - 0xffff0f) 0)
  else 0#8

end YukonR50.NormalizerModel

end R50Bundle_NormalizerModel


section R50Bundle_NormalizerInput

/-! Exact connection between native decoder output bytes and the normalizer's
guarded source function, including the 33 original descriptor bytes and 33 exact handler offsets. -/
namespace YukonR50.NormalizerInput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.BootLoaded YukonR50.BootMemory YukonR50.HuffmanBookFacts
open YukonR50.Huffman YukonR50.NormalizerModel
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem stream0_bytes : s0Tail0 = stream0Decoded.map (BitVec.ofNat 8) := by decide +kernel
theorem stream1_bytes : s1Tail0 = stream1Decoded.map (BitVec.ofNat 8) := by decide +kernel
theorem stream2_bytes : s2Tail0 = stream2Decoded.map (BitVec.ofNat 8) := by decide +kernel
theorem descriptor_bytes : (vmData.drop 2286).take 33 =
    YukonR50.Records.descriptors.map (BitVec.ofNat 8) := by decide +kernel

theorem handler_bytes : (vmData.drop 2319).take 33 =
    handlerOffsets.map (BitVec.ofNat 8) := by decide +kernel

theorem dataAt_slice (s : MachineState) (data : DataAt s) (off len : Nat)
    (fits : off+len ≤ vmData.length) :
    BytesAt s (VM_SOURCE_BASE+off) ((vmData.drop off).take len) := by
  intro i hi
  rw [List.getD_eq_getElem ((vmData.drop off).take len) (0 : Byte) hi,
    List.getElem_take, List.getElem_drop]
  have hib : off+i < vmData.length := by
    simp only [List.length_take, List.length_drop] at hi
    omega
  simpa only [Nat.add_assoc] using data (off+i) hib

theorem bytesAt_to_reader (s : MachineState) (base : Nat) (values : List Nat)
    (bound : base+values.length < 2^64)
    (present : BytesAt s base (values.map (BitVec.ofNat 8))) (a : Word)
    (range : base ≤ a.toNat ∧ a.toNat < base+values.length) :
    s.getByte a = BitVec.ofNat 8 (values.getD (a.toNat-base) 0) := by
  let i := a.toNat-base
  have hi : i < values.length := by dsimp [i]; omega
  have aw : a = BitVec.ofNat 64 (base+i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base+i < 2^64)]
    dsimp [i]; omega
  have actual := present i (by simpa only [List.length_map] using hi)
  rw [← aw] at actual
  change s.getByte a = (values.map (BitVec.ofNat 8)).getD i (BitVec.ofNat 8 0) at actual
  rw [List.getD_map] at actual
  exact actual

theorem source_reader (s : MachineState) (data : DataAt s)
    (b0 : BytesAt s 0xe02000 s0Tail0) (b1 : BytesAt s 0xe03000 s1Tail0)
    (b2 : BytesAt s 0xe04000 s2Tail0) :
    ∀ a, sourceScope a = true → s.getByte a = sourceRead a := by
  have d : BytesAt s 0xfffeee (YukonR50.Records.descriptors.map (BitVec.ofNat 8)) := by
    rw [← descriptor_bytes]
    exact dataAt_slice s data 2286 33 (by rw [vmData_len]; decide)
  have m : BytesAt s 0xffff0f (handlerOffsets.map (BitVec.ofNat 8)) := by
    rw [← handler_bytes]
    exact dataAt_slice s data 2319 33 (by rw [vmData_len]; decide)
  rw [stream0_bytes] at b0
  rw [stream1_bytes] at b1
  rw [stream2_bytes] at b2
  have len0 : stream0Decoded.length = 914 := by decide +kernel
  have len1 : stream1Decoded.length = 1861 := by decide +kernel
  have len2 : stream2Decoded.length = 881 := by decide +kernel
  have lenD : YukonR50.Records.descriptors.length = 33 := by decide +kernel
  have lenM : handlerOffsets.length = 33 := handler_offsets_length
  intro a ha
  have scope : ((0xe02000 ≤ a.toNat ∧ a.toNat < 0xe02000+914) ∨
    (0xe03000 ≤ a.toNat ∧ a.toNat < 0xe03000+1861) ∨
    (0xe04000 ≤ a.toNat ∧ a.toNat < 0xe04000+881) ∨
    (0xfffeee ≤ a.toNat ∧ a.toNat < 0xfffeee+66)) := of_decide_eq_true ha
  rcases scope with h0 | h1 | h2 | hD
  · rw [sourceRead, if_pos h0]
    exact bytesAt_to_reader s 0xe02000 stream0Decoded (by rw [len0]; decide) b0 a
      (by simpa only [len0] using h0)
  · rw [sourceRead, if_neg (by omega), if_pos h1]
    exact bytesAt_to_reader s 0xe03000 stream1Decoded (by rw [len1]; decide) b1 a
      (by simpa only [len1] using h1)
  · rw [sourceRead, if_neg (by omega), if_neg (by omega), if_pos h2]
    exact bytesAt_to_reader s 0xe04000 stream2Decoded (by rw [len2]; decide) b2 a
      (by simpa only [len2] using h2)
  · by_cases low : a.toNat < 0xfffeee+33
    · have range : 0xfffeee ≤ a.toNat ∧ a.toNat < 0xfffeee+33 := ⟨hD.1, low⟩
      rw [sourceRead, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos range]
      exact bytesAt_to_reader s 0xfffeee YukonR50.Records.descriptors (by rw [lenD]; decide) d a
        (by simpa only [lenD] using range)
    · have range : 0xffff0f ≤ a.toNat ∧ a.toNat < 0xffff0f+33 := by omega
      rw [sourceRead, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos range]
      exact bytesAt_to_reader s 0xffff0f handlerOffsets (by rw [lenM]; decide) m a
        (by simpa only [lenM] using range)

#print axioms stream0_bytes
#print axioms stream1_bytes
#print axioms stream2_bytes
#print axioms descriptor_bytes
#print axioms handler_bytes
#print axioms source_reader
end YukonR50.NormalizerInput

end R50Bundle_NormalizerInput


section R50Bundle_NormalizerControl

/-! Exact bounded control blocks for the frozen native record normalizer.
These statements use actual immutable instructions and make no assumption
about decoded stream contents. The byte/word memory stages and loop link to
the exact 914 records are separate obligations. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.HuffmanNative
set_option maxRecDepth 8000
def setupWords : List (BitVec 32) := [0x00e022b7#32, 0x00e03337#32, 0x00e043b7#32, 0x00e00437#32, 0x10040413#32, 0x39200493#32, 0x00800793#32]
shrincs_block setupSym := symRun {} setupWords 0x10b4#64 8
theorem setup_at : CodeAt vmImage 0x10b4#64 setupWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change setupWords <+: vmCode.drop 45
  decide +kernel
#print axioms setup_at
theorem setup_step {image : Image}
    (hc : CodeAt image 0x10b4#64 setupWords)
    (s : MachineState) (pc : s.pc = 0x10b4#64) :
    ∃ t, Steps image s 7 7 t ∧ Frame s t [.x5, .x6, .x7, .x8, .x9, .x15] ∧
      t.pc = 0x10d0#64 ∧
      t.getReg .x5 = (0xe02000#64) ∧
      t.getReg .x6 = (0xe03000#64) ∧
      t.getReg .x7 = (0xe04000#64) ∧
      t.getReg .x8 = (0xe00100#64) ∧
      t.getReg .x9 = (914#64) ∧
      t.getReg .x15 = (8#64) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : setupSym.res.obligs s := by
    simp [Result.obligs, setupSym.res, Oblig.all]
  refine ⟨setupSym.res.toState s, symRun_sound setupSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, setupSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms setup_step
def opLoadWords : List (BitVec 32) := [0x0002c503#32]
theorem opLoad_at : CodeAt vmImage 0x10d0#64 opLoadWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change opLoadWords <+: vmCode.drop 52
  decide +kernel
#print axioms opLoad_at
def opIncWords : List (BitVec 32) := [0x00128293#32]
shrincs_block opIncSym := symRun {} opIncWords 0x10d4#64 2
theorem opInc_at : CodeAt vmImage 0x10d4#64 opIncWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change opIncWords <+: vmCode.drop 53
  decide +kernel
#print axioms opInc_at
theorem opInc_step {image : Image}
    (hc : CodeAt image 0x10d4#64 opIncWords)
    (s : MachineState) (pc : s.pc = 0x10d4#64) :
    ∃ t, Steps image s 1 1 t ∧ Frame s t [.x5] ∧
      t.pc = 0x10d8#64 ∧
      t.getReg .x5 = (s.getReg .x5 + 1#64) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : opIncSym.res.obligs s := by
    simp [Result.obligs, opIncSym.res, Oblig.all]
  refine ⟨opIncSym.res.toState s, symRun_sound opIncSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, opIncSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms opInc_step
def descAddrWords : List (BitVec 32) := [0x00ab05b3#32]
shrincs_block descAddrSym := symRun {} descAddrWords 0x10d8#64 2
theorem descAddr_at : CodeAt vmImage 0x10d8#64 descAddrWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change descAddrWords <+: vmCode.drop 54
  decide +kernel
#print axioms descAddr_at
theorem descAddr_step {image : Image}
    (hc : CodeAt image 0x10d8#64 descAddrWords)
    (s : MachineState) (pc : s.pc = 0x10d8#64) :
    ∃ t, Steps image s 1 1 t ∧ Frame s t [.x11] ∧
      t.pc = 0x10dc#64 ∧
      t.getReg .x11 = (s.getReg .x22 + s.getReg .x10) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : descAddrSym.res.obligs s := by
    simp [Result.obligs, descAddrSym.res, Oblig.all]
  refine ⟨descAddrSym.res.toState s, symRun_sound descAddrSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, descAddrSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms descAddr_step
def handlerLoadWords : List (BitVec 32) := [0x0215c503#32]
theorem handlerLoad_at : CodeAt vmImage 0x10dc#64 handlerLoadWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change handlerLoadWords <+: vmCode.drop 55
  decide +kernel
#print axioms handlerLoad_at
def opStoreWords : List (BitVec 32) := [0x00a40023#32]
theorem opStore_at : CodeAt vmImage 0x10e0#64 opStoreWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change opStoreWords <+: vmCode.drop 56
  decide +kernel
#print axioms opStore_at
def descLoadWords : List (BitVec 32) := [0x0005c583#32]
theorem descLoad_at : CodeAt vmImage 0x10e4#64 descLoadWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change descLoadWords <+: vmCode.drop 57
  decide +kernel
#print axioms descLoad_at
def fieldInitWords : List (BitVec 32) := [0x00140613#32, 0x00100693#32]
shrincs_block fieldInitSym := symRun {} fieldInitWords 0x10e8#64 3
theorem fieldInit_at : CodeAt vmImage 0x10e8#64 fieldInitWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fieldInitWords <+: vmCode.drop 58
  decide +kernel
#print axioms fieldInit_at
theorem fieldInit_step {image : Image}
    (hc : CodeAt image 0x10e8#64 fieldInitWords)
    (s : MachineState) (pc : s.pc = 0x10e8#64) :
    ∃ t, Steps image s 2 2 t ∧ Frame s t [.x12, .x13] ∧
      t.pc = 0x10f0#64 ∧
      t.getReg .x12 = (s.getReg .x8 + 1#64) ∧
      t.getReg .x13 = (1#64) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : fieldInitSym.res.obligs s := by
    simp [Result.obligs, fieldInitSym.res, Oblig.all]
  refine ⟨fieldInitSym.res.toState s, symRun_sound fieldInitSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, fieldInitSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms fieldInit_step
def fieldTestWords : List (BitVec 32) := [0x00d5f733#32, 0x00070863#32]
shrincs_block fieldTestSym := symRun {} fieldTestWords 0x10f0#64 3
theorem fieldTest_at : CodeAt vmImage 0x10f0#64 fieldTestWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fieldTestWords <+: vmCode.drop 60
  decide +kernel
#print axioms fieldTest_at
theorem fieldTest_step {image : Image}
    (hc : CodeAt image 0x10f0#64 fieldTestWords)
    (s : MachineState) (pc : s.pc = 0x10f0#64) :
    ∃ t, Steps image s 2 2 t ∧ Frame s t [.x14] ∧
      t.pc = (if s.getReg .x11 &&& s.getReg .x13 = 0#64 then 0x1104#64 else 0x10f8#64) ∧
      t.getReg .x14 = (s.getReg .x11 &&& s.getReg .x13) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : fieldTestSym.res.obligs s := by
    simp [Result.obligs, fieldTestSym.res, Oblig.all]
  refine ⟨fieldTestSym.res.toState s, symRun_sound fieldTestSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, fieldTestSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms fieldTest_step
def fieldLoadWords : List (BitVec 32) := [0x00034703#32]
theorem fieldLoad_at : CodeAt vmImage 0x10f8#64 fieldLoadWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fieldLoadWords <+: vmCode.drop 62
  decide +kernel
#print axioms fieldLoad_at
def fieldIncWords : List (BitVec 32) := [0x00130313#32]
shrincs_block fieldIncSym := symRun {} fieldIncWords 0x10fc#64 2
theorem fieldInc_at : CodeAt vmImage 0x10fc#64 fieldIncWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fieldIncWords <+: vmCode.drop 63
  decide +kernel
#print axioms fieldInc_at
theorem fieldInc_step {image : Image}
    (hc : CodeAt image 0x10fc#64 fieldIncWords)
    (s : MachineState) (pc : s.pc = 0x10fc#64) :
    ∃ t, Steps image s 1 1 t ∧ Frame s t [.x6] ∧
      t.pc = 0x1100#64 ∧
      t.getReg .x6 = (s.getReg .x6 + 1#64) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : fieldIncSym.res.obligs s := by
    simp [Result.obligs, fieldIncSym.res, Oblig.all]
  refine ⟨fieldIncSym.res.toState s, symRun_sound fieldIncSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, fieldIncSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms fieldInc_step
def fieldStoreWords : List (BitVec 32) := [0x00e60023#32]
theorem fieldStore_at : CodeAt vmImage 0x1100#64 fieldStoreWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fieldStoreWords <+: vmCode.drop 64
  decide +kernel
#print axioms fieldStore_at
def fieldTailWords : List (BitVec 32) := [0x00160613#32, 0x00169693#32, 0xfef6e2e3#32]
shrincs_block fieldTailSym := symRun {} fieldTailWords 0x1104#64 4
theorem fieldTail_at : CodeAt vmImage 0x1104#64 fieldTailWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fieldTailWords <+: vmCode.drop 65
  decide +kernel
#print axioms fieldTail_at
theorem fieldTail_step {image : Image}
    (hc : CodeAt image 0x1104#64 fieldTailWords)
    (s : MachineState) (pc : s.pc = 0x1104#64) :
    ∃ t, Steps image s 3 3 t ∧ Frame s t [.x12, .x13] ∧
      t.pc = (if (s.getReg .x13 <<< 1).ult (s.getReg .x15) then 0x10f0#64 else 0x1110#64) ∧
      t.getReg .x12 = (s.getReg .x12 + 1#64) ∧
      t.getReg .x13 = (s.getReg .x13 <<< 1) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : fieldTailSym.res.obligs s := by
    simp [Result.obligs, fieldTailSym.res, Oblig.all]
  refine ⟨fieldTailSym.res.toState s, symRun_sound fieldTailSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, fieldTailSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms fieldTail_step
def immTestWords : List (BitVec 32) := [0x0085f713#32, 0x04070463#32]
shrincs_block immTestSym := symRun {} immTestWords 0x1110#64 3
theorem immTest_at : CodeAt vmImage 0x1110#64 immTestWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change immTestWords <+: vmCode.drop 68
  decide +kernel
#print axioms immTest_at
theorem immTest_step {image : Image}
    (hc : CodeAt image 0x1110#64 immTestWords)
    (s : MachineState) (pc : s.pc = 0x1110#64) :
    ∃ t, Steps image s 2 2 t ∧ Frame s t [.x14] ∧
      t.pc = (if s.getReg .x11 &&& 8#64 = 0#64 then 0x115c#64 else 0x1118#64) ∧
      t.getReg .x14 = (s.getReg .x11 &&& 8#64) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : immTestSym.res.obligs s := by
    simp [Result.obligs, immTestSym.res, Oblig.all]
  refine ⟨immTestSym.res.toState s, symRun_sound immTestSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, immTestSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms immTest_step
def immResetWords : List (BitVec 32) := [0x00000693#32, 0x00000713#32]
shrincs_block immResetSym := symRun {} immResetWords 0x1118#64 3
theorem immReset_at : CodeAt vmImage 0x1118#64 immResetWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change immResetWords <+: vmCode.drop 70
  decide +kernel
#print axioms immReset_at
theorem immReset_step {image : Image}
    (hc : CodeAt image 0x1118#64 immResetWords)
    (s : MachineState) (pc : s.pc = 0x1118#64) :
    ∃ t, Steps image s 2 2 t ∧ Frame s t [.x13, .x14] ∧
      t.pc = 0x1120#64 ∧
      t.getReg .x13 = (0#64) ∧
      t.getReg .x14 = (0#64) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : immResetSym.res.obligs s := by
    simp [Result.obligs, immResetSym.res, Oblig.all]
  refine ⟨immResetSym.res.toState s, symRun_sound immResetSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, immResetSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms immReset_step
def ulebLoadWords : List (BitVec 32) := [0x0003c803#32]
theorem ulebLoad_at : CodeAt vmImage 0x1120#64 ulebLoadWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ulebLoadWords <+: vmCode.drop 72
  decide +kernel
#print axioms ulebLoad_at
def ulebTailWords : List (BitVec 32) := [0x00138393#32, 0x07f87893#32, 0x00e898b3#32, 0x0116e6b3#32, 0x00770713#32, 0x08087813#32, 0xfe0812e3#32]
shrincs_block ulebTailSym := symRun {} ulebTailWords 0x1124#64 8
theorem ulebTail_at : CodeAt vmImage 0x1124#64 ulebTailWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ulebTailWords <+: vmCode.drop 73
  decide +kernel
#print axioms ulebTail_at
theorem ulebTail_step {image : Image}
    (hc : CodeAt image 0x1124#64 ulebTailWords)
    (s : MachineState) (pc : s.pc = 0x1124#64) :
    ∃ t, Steps image s 7 7 t ∧ Frame s t [.x7, .x13, .x14, .x16, .x17] ∧
      t.pc = (if s.getReg .x16 &&& 128#64 = 0#64 then 0x1140#64 else 0x1120#64) ∧
      t.getReg .x7 = (s.getReg .x7 + 1#64) ∧
      t.getReg .x13 = (s.getReg .x13 ||| ((s.getReg .x16 &&& 127#64) <<< ((s.getReg .x14).toNat % 64))) ∧
      t.getReg .x14 = (s.getReg .x14 + 7#64) ∧
      t.getReg .x16 = (s.getReg .x16 &&& 128#64) ∧
      t.getReg .x17 = ((s.getReg .x16 &&& 127#64) <<< ((s.getReg .x14).toNat % 64)) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : ulebTailSym.res.obligs s := by
    simp [Result.obligs, ulebTailSym.res, Oblig.all]
  refine ⟨ulebTailSym.res.toState s, symRun_sound ulebTailSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, ulebTailSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms ulebTail_step
def unzigWords : List (BitVec 32) := [0x0016f713#32, 0x40e00733#32, 0x0016d693#32, 0x00e6c6b3#32, 0x0045d593#32, 0x00b696b3#32]
shrincs_block unzigSym := symRun {} unzigWords 0x1140#64 7
theorem unzig_at : CodeAt vmImage 0x1140#64 unzigWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change unzigWords <+: vmCode.drop 80
  decide +kernel
#print axioms unzig_at
theorem unzig_step {image : Image}
    (hc : CodeAt image 0x1140#64 unzigWords)
    (s : MachineState) (pc : s.pc = 0x1140#64) :
    ∃ t, Steps image s 6 6 t ∧ Frame s t [.x11, .x13, .x14] ∧
      t.pc = 0x1158#64 ∧
      t.getReg .x11 = (s.getReg .x11 >>> 4) ∧
      t.getReg .x13 = (((s.getReg .x13 >>> 1) ^^^ (0#64 - (s.getReg .x13 &&& 1#64))) <<< ((s.getReg .x11 >>> 4).toNat % 64)) ∧
      t.getReg .x14 = (0#64 - (s.getReg .x13 &&& 1#64)) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : unzigSym.res.obligs s := by
    simp [Result.obligs, unzigSym.res, Oblig.all]
  refine ⟨unzigSym.res.toState s, symRun_sound unzigSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, unzigSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms unzig_step
def immStoreWords : List (BitVec 32) := [0x00d42223#32]
theorem immStore_at : CodeAt vmImage 0x1158#64 immStoreWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change immStoreWords <+: vmCode.drop 86
  decide +kernel
#print axioms immStore_at
def advanceWords : List (BitVec 32) := [0x00840413#32, 0xfff48493#32, 0xf60496e3#32]
shrincs_block advanceSym := symRun {} advanceWords 0x115c#64 4
theorem advance_at : CodeAt vmImage 0x115c#64 advanceWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change advanceWords <+: vmCode.drop 87
  decide +kernel
#print axioms advance_at
theorem advance_step {image : Image}
    (hc : CodeAt image 0x115c#64 advanceWords)
    (s : MachineState) (pc : s.pc = 0x115c#64) :
    ∃ t, Steps image s 3 3 t ∧ Frame s t [.x8, .x9] ∧
      t.pc = (if s.getReg .x9 - 1#64 = 0#64 then 0x1168#64 else 0x10d0#64) ∧
      t.getReg .x8 = (s.getReg .x8 + 8#64) ∧
      t.getReg .x9 = (s.getReg .x9 - 1#64) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ob : advanceSym.res.obligs s := by
    simp [Result.obligs, advanceSym.res, Oblig.all]
  refine ⟨advanceSym.res.toState s, symRun_sound advanceSym hc s pc ob, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [Result.toState, SymState.toState, advanceSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, E.eval, BinOp.eval, CmpOp.eval,
      memEval, BitVec.sub_eq_add_neg] <;> rfl
#print axioms advance_step
structure NormalizerCode (image : Image) : Prop where
  setup : CodeAt image 0x10b4#64 setupWords
  opLoad : CodeAt image 0x10d0#64 opLoadWords
  opInc : CodeAt image 0x10d4#64 opIncWords
  descAddr : CodeAt image 0x10d8#64 descAddrWords
  handlerLoad : CodeAt image 0x10dc#64 handlerLoadWords
  opStore : CodeAt image 0x10e0#64 opStoreWords
  descLoad : CodeAt image 0x10e4#64 descLoadWords
  fieldInit : CodeAt image 0x10e8#64 fieldInitWords
  fieldTest : CodeAt image 0x10f0#64 fieldTestWords
  fieldLoad : CodeAt image 0x10f8#64 fieldLoadWords
  fieldInc : CodeAt image 0x10fc#64 fieldIncWords
  fieldStore : CodeAt image 0x1100#64 fieldStoreWords
  fieldTail : CodeAt image 0x1104#64 fieldTailWords
  immTest : CodeAt image 0x1110#64 immTestWords
  immReset : CodeAt image 0x1118#64 immResetWords
  ulebLoad : CodeAt image 0x1120#64 ulebLoadWords
  ulebTail : CodeAt image 0x1124#64 ulebTailWords
  unzig : CodeAt image 0x1140#64 unzigWords
  immStore : CodeAt image 0x1158#64 immStoreWords
  advance : CodeAt image 0x115c#64 advanceWords

theorem normalizer_code : NormalizerCode vmImage :=
  ⟨setup_at, opLoad_at, opInc_at, descAddr_at, handlerLoad_at, opStore_at, descLoad_at, fieldInit_at, fieldTest_at, fieldLoad_at, fieldInc_at, fieldStore_at, fieldTail_at, immTest_at, immReset_at, ulebLoad_at, ulebTail_at, unzig_at, immStore_at, advance_at⟩
#print axioms normalizer_code

end YukonR50.NormalizerNative

end R50Bundle_NormalizerControl


section R50Bundle_NormalizerMemory

/-! Native byte and word stages for the frozen normalizer.
Every memory operation retains its true access-width validity premise.
The opcode/descriptor stage also states its source/destination separation;
no byte read is silently assumed unchanged across a store. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanScopedNative
set_option maxRecDepth 8000

def opByte (s : MachineState) : Byte := s.getByte (s.getReg .x5)
def descriptorAddress (s : MachineState) : Word := s.getReg .x22 + (opByte s).zeroExtend 64
def descriptor (s : MachineState) : Word := (s.getByte (descriptorAddress s)).zeroExtend 64

def handlerByte (s : MachineState) : Byte :=
  s.getByte (descriptorAddress s + 33#64)

theorem op_step {image : Image} (code : NormalizerCode image)
    (s : MachineState) (pc : s.pc = 0x10d0#64)
    (validOp : accessValid (s.getReg .x5) 1 = true)
    (validDest : accessValid (s.getReg .x8) 1 = true)
    (validDesc : accessValid (descriptorAddress s) 1 = true)
    (validHandler : accessValid (descriptorAddress s + 33#64) 1 = true)
    (separated : alignToDword (descriptorAddress s) ≠ alignToDword (s.getReg .x8)) :
    ∃ t, Steps image s 8 8 t ∧ Frame s t [.x5, .x10, .x11, .x12, .x13] ∧
      t.pc = 0x10f0#64 ∧ t.getReg .x5 = s.getReg .x5 + 1#64 ∧
      t.getReg .x10 = (handlerByte s).zeroExtend 64 ∧ t.getReg .x11 = descriptor s ∧
      t.getReg .x12 = s.getReg .x8 + 1#64 ∧ t.getReg .x13 = 1#64 ∧
      (∀ q, t.getMem q = (s.setByte (s.getReg .x8) (handlerByte s)).getMem q) := by
  have f0 : fetch image s = some (.base (.LBU .x10 .x5 0#12)) := by
    rw [CodeAt.fetch code.opLoad s pc]; rfl
  have r0 := byte_load f0 validOp
  let a := (s.setReg .x10 ((s.getByte (s.getReg .x5)).zeroExtend 64)).setPC (s.pc + 4#64)
  have apc : a.pc = 0x10d4#64 := by simp [a, MachineState.setPC, pc]
  have o1 : opIncSym.res.obligs a := by simp [Result.obligs, opIncSym.res, Oblig.all]
  have r1 := symRun_sound opIncSym code.opInc a apc o1
  let b := opIncSym.res.toState a
  have bpc : b.pc = 0x10d8#64 := rfl
  have o2 : descAddrSym.res.obligs b := by simp [Result.obligs, descAddrSym.res, Oblig.all]
  have r2 := symRun_sound descAddrSym code.descAddr b bpc o2
  let c := descAddrSym.res.toState b
  have cpc : c.pc = 0x10dc#64 := rfl
  have f3 : fetch image c = some (.base (.LBU .x10 .x11 33#12)) := by
    rw [CodeAt.fetch code.handlerLoad c cpc]; rfl
  have v3 : accessValid (c.getReg .x11 + signExtend12 33#12) 1 = true := validHandler
  have r3 := byte_load_offset f3 v3
  let d := lbuNext c .x10 .x11 33#12
  have dpc : d.pc = 0x10e0#64 := rfl
  have f4 : fetch image d = some (.base (.SB .x8 .x10 0#12)) := by
    rw [CodeAt.fetch code.opStore d dpc]; rfl
  have v4 : accessValid (d.getReg .x8) 1 = true := validDest
  have r4 := byte_store f4 v4
  let e := (d.setByte (d.getReg .x8) ((d.getReg .x10).truncate 8)).setPC (d.pc + 4#64)
  have epc : e.pc = 0x10e4#64 := rfl
  have f5 : fetch image e = some (.base (.LBU .x11 .x11 0#12)) := by
    rw [CodeAt.fetch code.descLoad e epc]; rfl
  have v5 : accessValid (e.getReg .x11) 1 = true := validDesc
  have r5 := byte_load f5 v5
  have descriptorRead : (e.getByte (e.getReg .x11)).zeroExtend 64 = descriptor s := by
    change ((s.setByte (s.getReg .x8) (((handlerByte s).zeroExtend 64).truncate 8)).getByte
      (descriptorAddress s)).zeroExtend 64 = descriptor s
    rw [getByte_store_other s _ _ _ separated]
    rfl
  let f := (e.setReg .x11 ((e.getByte (e.getReg .x11)).zeroExtend 64)).setPC (e.pc + 4#64)
  have fpc : f.pc = 0x10e8#64 := rfl
  have o6 : fieldInitSym.res.obligs f := by simp [Result.obligs, fieldInitSym.res, Oblig.all]
  have r6 := symRun_sound fieldInitSym code.fieldInit f fpc o6
  refine ⟨fieldInitSym.res.toState f, ?_, ?_, ?_⟩
  · simpa [opIncSym.res, descAddrSym.res, fieldInitSym.res] using
      (((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · refine ⟨rfl, rfl, rfl, descriptorRead, rfl, rfl, ?_⟩
    intro q
    change (s.setByte (s.getReg .x8) (((handlerByte s).zeroExtend 64).truncate 8)).getMem q =
      (s.setByte (s.getReg .x8) (handlerByte s)).getMem q
    simp
#print axioms op_step

theorem field_read_step {image : Image} (code : NormalizerCode image)
    (s : MachineState) (pc : s.pc = 0x10f8#64)
    (validRead : accessValid (s.getReg .x6) 1 = true)
    (validWrite : accessValid (s.getReg .x12) 1 = true) :
    ∃ t, Steps image s 3 3 t ∧ Frame s t [.x6, .x14] ∧
      t.pc = 0x1104#64 ∧ t.getReg .x6 = s.getReg .x6 + 1#64 ∧
      t.getReg .x14 = (s.getByte (s.getReg .x6)).zeroExtend 64 ∧
      (∀ q, t.getMem q = (s.setByte (s.getReg .x12) (s.getByte (s.getReg .x6))).getMem q) := by
  have f0 : fetch image s = some (.base (.LBU .x14 .x6 0#12)) := by
    rw [CodeAt.fetch code.fieldLoad s pc]; rfl
  have r0 := byte_load f0 validRead
  let a := (s.setReg .x14 ((s.getByte (s.getReg .x6)).zeroExtend 64)).setPC (s.pc + 4#64)
  have apc : a.pc = 0x10fc#64 := by simp [a, MachineState.setPC, pc]
  have o1 : fieldIncSym.res.obligs a := by simp [Result.obligs, fieldIncSym.res, Oblig.all]
  have r1 := symRun_sound fieldIncSym code.fieldInc a apc o1
  let b := fieldIncSym.res.toState a
  have bpc : b.pc = 0x1100#64 := rfl
  have f2 : fetch image b = some (.base (.SB .x12 .x14 0#12)) := by
    rw [CodeAt.fetch code.fieldStore b bpc]; rfl
  have v2 : accessValid (b.getReg .x12) 1 = true := validWrite
  have r2 := byte_store f2 v2
  let t := (b.setByte (b.getReg .x12) ((b.getReg .x14).truncate 8)).setPC (b.pc + 4#64)
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [fieldIncSym.res] using (r0.trans r1).trans r2
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [t, b, a, Result.toState, SymState.toState, fieldIncSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, MachineState.setReg,
      MachineState.setPC, MachineState.setByte, MachineState.setMem,
      E.eval, BinOp.eval, memEval]
#print axioms field_read_step

def ulebByte (s : MachineState) : Word := (s.getByte (s.getReg .x7)).zeroExtend 64

def ulebNext (s : MachineState) : Word :=
  s.getReg .x13 ||| ((ulebByte s &&& 127#64) <<< ((s.getReg .x14).toNat % 64))

theorem uleb_step {image : Image} (code : NormalizerCode image)
    (s : MachineState) (pc : s.pc = 0x1120#64)
    (valid : accessValid (s.getReg .x7) 1 = true) :
    ∃ t, Steps image s 8 8 t ∧ Frame s t [.x7, .x13, .x14, .x16, .x17] ∧
      t.pc = (if ulebByte s &&& 128#64 = 0#64 then 0x1140#64 else 0x1120#64) ∧
      t.getReg .x7 = s.getReg .x7 + 1#64 ∧ t.getReg .x13 = ulebNext s ∧
      t.getReg .x14 = s.getReg .x14 + 7#64 ∧
      (∀ q, t.getMem q = s.getMem q) := by
  have f0 : fetch image s = some (.base (.LBU .x16 .x7 0#12)) := by
    rw [CodeAt.fetch code.ulebLoad s pc]; rfl
  have r0 := byte_load f0 valid
  let a := (s.setReg .x16 ((s.getByte (s.getReg .x7)).zeroExtend 64)).setPC (s.pc + 4#64)
  have apc : a.pc = 0x1124#64 := by simp [a, MachineState.setPC, pc]
  have o1 : ulebTailSym.res.obligs a := by simp [Result.obligs, ulebTailSym.res, Oblig.all]
  have r1 := symRun_sound ulebTailSym code.ulebTail a apc o1
  refine ⟨ulebTailSym.res.toState a, ?_, ?_, ?_⟩
  · simpa [ulebTailSym.res] using r0.trans r1
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [a, Result.toState, SymState.toState, ulebTailSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, MachineState.setReg,
      MachineState.setPC, E.eval, BinOp.eval, CmpOp.eval, memEval, ulebByte, ulebNext] <;> rfl
#print axioms uleb_step

theorem word_store_offset {image : Image} {s : MachineState} {rs1 rs2 : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.SW rs1 rs2 imm)))
    (hv : accessValid (s.getReg rs1 + signExtend12 imm) 4 = true) :
    Steps image s 1 1
      ((s.setWord32 (s.getReg rs1 + signExtend12 imm) ((s.getReg rs2).truncate 32)).setPC (s.pc + 4#64)) := by
  have step : ordinaryStep s (.base (.SW rs1 rs2 imm)) =
      some ((s.setWord32 (s.getReg rs1 + signExtend12 imm) ((s.getReg rs2).truncate 32)).setPC (s.pc + 4#64)) := by
    simpa [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf step (Steps.refl _)
#print axioms word_store_offset

def unzigValue (s : MachineState) : Word :=
  ((s.getReg .x13 >>> 1) ^^^ (0#64 - (s.getReg .x13 &&& 1#64))) <<<
    ((s.getReg .x11 >>> 4).toNat % 64)

theorem immediate_write_step {image : Image} (code : NormalizerCode image)
    (s : MachineState) (pc : s.pc = 0x1140#64)
    (valid : accessValid (s.getReg .x8 + 4#64) 4 = true) :
    ∃ t, Steps image s 7 7 t ∧ Frame s t [.x11, .x13, .x14] ∧
      t.pc = 0x115c#64 ∧ t.getReg .x11 = s.getReg .x11 >>> 4 ∧
      t.getReg .x13 = unzigValue s ∧
      (∀ q, t.getMem q = (s.setWord32 (s.getReg .x8 + 4#64) ((unzigValue s).truncate 32)).getMem q) := by
  have o0 : unzigSym.res.obligs s := by simp [Result.obligs, unzigSym.res, Oblig.all]
  have r0 := symRun_sound unzigSym code.unzig s pc o0
  let a := unzigSym.res.toState s
  have apc : a.pc = 0x1158#64 := rfl
  have f1 : fetch image a = some (.base (.SW .x8 .x13 4#12)) := by
    rw [CodeAt.fetch code.immStore a apc]; rfl
  have v1 : accessValid (a.getReg .x8 + signExtend12 4#12) 4 = true := valid
  have r1 := word_store_offset f1 v1
  let t := (a.setWord32 (a.getReg .x8 + signExtend12 4#12) ((a.getReg .x13).truncate 32)).setPC (a.pc + 4#64)
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [unzigSym.res] using r0.trans r1
  · intro r hr
    cases r <;> first | exact (hr (by decide)).elim | rfl
  · simp [t, a, Result.toState, SymState.toState, unzigSym.res, RegFile.get,
      MachineState.getReg, MachineState.getMem, MachineState.setReg,
      MachineState.setPC, MachineState.setWord32, MachineState.setMem,
      E.eval, BinOp.eval, memEval, unzigValue, BitVec.sub_eq_add_neg, signExtend12]
#print axioms immediate_write_step

end YukonR50.NormalizerNative

end R50Bundle_NormalizerMemory


section R50Bundle_NormalizerCell

/-! One aligned normalizer record is an eight-byte cell. These lemmas make all
byte/word writes, address validity, and source-reader preservation explicit. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

structure CellValid (base : Word) : Prop where
  aligned : base.toNat % 8 = 0
  bound : base.toNat + 8 ≤ MEMORY_BYTES

def CellUpdate (s t : MachineState) (base value : Word) : Prop :=
  ∀ q, t.getMem q = if q = base then value else s.getMem q

def SourceAt (p : Word → Bool) (read : Word → Byte) (s : MachineState) : Prop :=
  ∀ a, p a = true → s.getByte a = read a

def SourceAvoids (p : Word → Bool) (base : Word) : Prop :=
  ∀ a, p a = true → alignToDword a ≠ base

theorem cell_small {base : Word} (valid : CellValid base) : base.toNat + 8 < 2 ^ 64 := by
  have h := valid.bound
  change base.toNat + 8 ≤ 16777216 at h
  omega
#print axioms cell_small

theorem cell_address_nat {base : Word} (valid : CellValid base) (pos : Nat) (hp : pos < 8) :
    (base + BitVec.ofNat 64 pos).toNat = base.toNat + pos := by
  have h := cell_small valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
#print axioms cell_address_nat

theorem cell_byte_valid {base : Word} (valid : CellValid base) (pos : Nat) (hp : pos < 8) :
    accessValid (base + BitVec.ofNat 64 pos) 1 = true := by
  have h := valid.bound
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq,
    cell_address_nat valid pos hp]
  omega
#print axioms cell_byte_valid

theorem cell_word_valid {base : Word} (valid : CellValid base) :
    accessValid (base + 4#64) 4 = true := by
  have h := valid.bound
  have a := valid.aligned
  have nat4 := cell_address_nat valid 4 (by decide)
  change (base + 4#64).toNat = base.toNat + 4 at nat4
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, nat4]
  omega
#print axioms cell_word_valid

theorem cell_align_offset {base : Word} (valid : CellValid base) (pos : Nat) (hp : pos < 8) :
    alignToDword (base + BitVec.ofNat 64 pos) = base ∧
      byteOffset (base + BitVec.ofNat 64 pos) = pos := by
  have h := cell_small valid
  have high : base.toNat + pos < 2 ^ 64 := by omega
  refine ⟨?_, ?_⟩
  · rw [alignToDword_add_ofNat_of_aligned valid.aligned high, Nat.div_eq_of_lt hp]
    simp
  · rw [byteOffset_add_ofNat_of_aligned valid.aligned high, Nat.mod_eq_of_lt hp]
#print axioms cell_align_offset

theorem cell_byte_store (s : MachineState) {base : Word} (valid : CellValid base)
    (pos : Nat) (hp : pos < 8) (value : Byte) :
    CellUpdate s (s.setByte (base + BitVec.ofNat 64 pos) value) base
      (replaceByte (s.getMem base) pos value) := by
  have ⟨aligned, offset⟩ := cell_align_offset valid pos hp
  intro q
  simp only [MachineState.setByte, aligned, offset, MachineState.setMem, MachineState.getMem, beq_iff_eq]
#print axioms cell_byte_store

theorem cell_word_store (s : MachineState) {base : Word} (valid : CellValid base)
    (value : BitVec 32) :
    CellUpdate s (s.setWord32 (base + 4#64) value) base
      (replaceWord32 (s.getMem base) 1 value) := by
  have ⟨aligned, offset⟩ := cell_align_offset valid 4 (by decide)
  change alignToDword (base + 4#64) = base at aligned
  change byteOffset (base + 4#64) = 4 at offset
  intro q
  simp only [MachineState.setWord32, aligned, offset, MachineState.setMem, MachineState.getMem, beq_iff_eq]
#print axioms cell_word_store

theorem cell_update_value {s t : MachineState} {base value : Word}
    (update : CellUpdate s t base value) : t.getMem base = value := by
  simpa using update base

theorem cell_update_trans {s t u : MachineState} {base first last : Word}
    (h1 : CellUpdate s t base first) (h2 : CellUpdate t u base last) :
    CellUpdate s u base last := by
  intro q
  rw [h2, h1]
  split <;> rfl

theorem cell_update_unchanged {s t : MachineState} (base : Word)
    (memory : ∀ q, t.getMem q = s.getMem q) : CellUpdate s t base (s.getMem base) := by
  intro q
  rw [memory]
  by_cases equal : q = base
  · subst q; simp
  · rw [if_neg equal]

theorem cell_update_source {s t : MachineState} {p : Word → Bool} {read : Word → Byte}
    {base value : Word} (update : CellUpdate s t base value)
    (away : SourceAvoids p base) (source : SourceAt p read s) : SourceAt p read t := by
  intro a ha
  unfold MachineState.getByte
  rw [update, if_neg (away a ha)]
  exact source a ha

#print axioms cell_update_value
#print axioms cell_update_trans
#print axioms cell_update_unchanged
#print axioms cell_update_source
end YukonR50.NormalizerNative

end R50Bundle_NormalizerCell


section R50Bundle_NormalizerField

/-! Each native masked-register iteration matches the guarded pure field
operation and updates only the actual eight-byte record cell. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanLoop
set_option maxRecDepth 8000

def fieldClobbers : List Reg := [.x6, .x12, .x13, .x14]

theorem source_of_memory {s t : MachineState} {p : Word → Bool} {read : Word → Byte}
    (memory : ∀ q, t.getMem q = s.getMem q) (source : SourceAt p read s) : SourceAt p read t := by
  intro a ha
  exact (bytes_of_mem memory a).trans (source a ha)
#print axioms source_of_memory

theorem field_native {image : Image} (code : NormalizerCode image)
    (p : Word → Bool) (read : Word → Byte)
    (validRead : ∀ a, p a = true → accessValid a 1 = true)
    (base desc mask ptr before value final : Word) (pos : Nat) (hp : pos < 8)
    (validCell : CellValid base)
    (result : NormalizerModel.field p read desc mask ptr before pos = some (value, final))
    (s : MachineState) (pc : s.pc = 0x10f0#64)
    (h11 : s.getReg .x11 = desc) (h13 : s.getReg .x13 = mask)
    (h6 : s.getReg .x6 = ptr) (h12 : s.getReg .x12 = base + BitVec.ofNat 64 pos)
    (h15 : s.getReg .x15 = 8#64) (word : s.getMem base = before)
    (source : SourceAt p read s) :
    ∃ t n, n ≤ 8 ∧ Steps image s n n t ∧ Frame s t fieldClobbers ∧
      t.pc = (if (mask <<< 1).ult 8#64 then 0x10f0#64 else 0x1110#64) ∧
      t.getReg .x6 = final ∧ t.getReg .x12 = (base + BitVec.ofNat 64 pos) + 1#64 ∧
      t.getReg .x13 = mask <<< 1 ∧ CellUpdate s t base value := by
  obtain ⟨a, ra, fa, ap, a14, ma⟩ := fieldTest_step code.fieldTest s pc
  have a11 : a.getReg .x11 = desc := (fa .x11 (by decide)).trans h11
  have a13 : a.getReg .x13 = mask := (fa .x13 (by decide)).trans h13
  have a6 : a.getReg .x6 = ptr := (fa .x6 (by decide)).trans h6
  have a12 : a.getReg .x12 = base + BitVec.ofNat 64 pos := (fa .x12 (by decide)).trans h12
  have a15 : a.getReg .x15 = 8#64 := (fa .x15 (by decide)).trans h15
  by_cases hz : desc &&& mask = 0#64
  · have result' : before = value ∧ ptr = final := by
      simpa only [NormalizerModel.field, hz, if_true, Option.some.injEq, Prod.mk.injEq] using result
    rcases result' with ⟨rfl, rfl⟩
    have apc : a.pc = 0x1104#64 := by simpa only [h11, h13, hz, if_true] using ap
    obtain ⟨t, rt, ft, tp, t12, t13, mt⟩ := fieldTail_step code.fieldTail a apc
    refine ⟨t, 5, by decide, ra.trans rt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact frame_trans fa ft (by decide) (by decide)
    · simpa only [a13, a15] using tp
    · exact (ft .x6 (by decide)).trans a6
    · simpa only [a12] using t12
    · simpa only [a13] using t13
    · have equal : ∀ q, t.getMem q = s.getMem q := fun q => (mt q).trans (ma q)
      simpa only [word] using cell_update_unchanged base equal
  · by_cases scope : p ptr = true
    · have result' : replaceByte before pos (read ptr) = value ∧ ptr + 1#64 = final := by
        simpa only [NormalizerModel.field, hz, if_false, scope, if_true,
          Option.some.injEq, Prod.mk.injEq] using result
      rcases result' with ⟨rfl, rfl⟩
      have apc : a.pc = 0x10f8#64 := by simpa only [h11, h13, hz, if_false] using ap
      have vr : accessValid (a.getReg .x6) 1 = true := by rw [a6]; exact validRead ptr scope
      have vw : accessValid (a.getReg .x12) 1 = true := by
        rw [a12]; exact cell_byte_valid validCell pos hp
      have byte : a.getByte (a.getReg .x6) = read ptr := by
        rw [a6]
        exact (bytes_of_mem ma ptr).trans (source ptr scope)
      obtain ⟨b, rb, fb, bp, b6, b14, mb⟩ := field_read_step code a apc vr vw
      have b12 : b.getReg .x12 = base + BitVec.ofNat 64 pos := (fb .x12 (by decide)).trans a12
      have b13 : b.getReg .x13 = mask := (fb .x13 (by decide)).trans a13
      have b15 : b.getReg .x15 = 8#64 := (fb .x15 (by decide)).trans a15
      have bm : CellUpdate s b base (replaceByte before pos (read ptr)) := by
        intro q
        rw [mb, a12, byte, cell_byte_store a validCell pos hp (read ptr) q]
        simp only [ma, word]
      obtain ⟨t, rt, ft, tp, t12, t13, mt⟩ := fieldTail_step code.fieldTail b bp
      refine ⟨t, 8, by decide, (ra.trans rb).trans rt, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have ab : Frame s b fieldClobbers := frame_trans fa fb (by decide) (by decide)
        exact frame_trans ab ft (by decide) (by decide)
      · simpa only [b13, b15] using tp
      · rw [ft .x6 (by decide), b6, a6]
      · simpa only [b12] using t12
      · simpa only [b13] using t13
      · intro q
        exact (mt q).trans (bm q)
    · simp [NormalizerModel.field, hz, scope] at result
#print axioms field_native

end YukonR50.NormalizerNative

end R50Bundle_NormalizerField


section R50Bundle_NormalizerHead

/-! Exact opcode/descriptor reads and the initial store into a zero record
cell, with the source-read predicate preserved across that store. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanLoop
set_option maxRecDepth 8000

def headClobbers : List Reg := [.x5, .x10, .x11, .x12, .x13]

theorem head_native {image : Image} (code : NormalizerCode image)
    (p : Word → Bool) (read : Word → Byte)
    (validRead : ∀ a, p a = true → accessValid a 1 = true)
    (base ops descriptors : Word) (validCell : CellValid base)
    (opScope : p ops = true) (descScope : p (descriptors + (read ops).zeroExtend 64) = true)
    (mapScope : p (descriptors + (read ops).zeroExtend 64 + 33#64) = true)
    (s : MachineState) (pc : s.pc = 0x10d0#64)
    (h5 : s.getReg .x5 = ops) (h8 : s.getReg .x8 = base) (h22 : s.getReg .x22 = descriptors)
    (word : s.getMem base = 0#64) (source : SourceAt p read s) (away : SourceAvoids p base) :
    ∃ t, Steps image s 8 8 t ∧ Frame s t headClobbers ∧ t.pc = 0x10f0#64 ∧
      t.getReg .x5 = ops + 1#64 ∧
      t.getReg .x11 = (read (descriptors + (read ops).zeroExtend 64)).zeroExtend 64 ∧
      t.getReg .x12 = base + 1#64 ∧ t.getReg .x13 = 1#64 ∧
      CellUpdate s t base (replaceByte 0#64 0 (read (descriptors + (read ops).zeroExtend 64 + 33#64))) := by
  have op : opByte s = read ops := by
    unfold opByte
    rw [h5, source ops opScope]
  have addr : descriptorAddress s = descriptors + (read ops).zeroExtend 64 := by
    simp only [descriptorAddress, h22, op]
  have desc : descriptor s = (read (descriptors + (read ops).zeroExtend 64)).zeroExtend 64 := by
    unfold descriptor
    rw [addr, source _ descScope]
  have mapped : handlerByte s = read (descriptors + (read ops).zeroExtend 64 + 33#64) := by
    unfold handlerByte
    rw [addr, source _ mapScope]
  have vm : accessValid (descriptorAddress s + 33#64) 1 = true := by
    rw [addr]
    exact validRead _ mapScope
  have vo : accessValid (s.getReg .x5) 1 = true := by rw [h5]; exact validRead ops opScope
  have vd : accessValid (s.getReg .x8) 1 = true := by
    rw [h8]
    simpa using cell_byte_valid validCell 0 (by decide)
  have vs : accessValid (descriptorAddress s) 1 = true := by rw [addr]; exact validRead _ descScope
  have aligned : alignToDword base = base := by
    simpa using (cell_align_offset validCell 0 (by decide)).1
  have sep : alignToDword (descriptorAddress s) ≠ alignToDword (s.getReg .x8) := by
    rw [addr, h8, aligned]
    exact away _ descScope
  obtain ⟨t, run, frame, tp, t5, t10, t11, t12, t13, memory⟩ := op_step code s pc vo vd vs vm sep
  refine ⟨t, run, frame, tp, ?_, t11.trans desc, ?_, t13, ?_⟩
  · simpa only [h5] using t5
  · simpa only [h8] using t12
  · have cell := cell_byte_store s validCell 0 (by decide) (read (descriptors + (read ops).zeroExtend 64 + 33#64))
    intro q
    rw [memory, h8, mapped]
    simpa only [BitVec.add_zero, word] using cell q
#print axioms head_native

end YukonR50.NormalizerNative

end R50Bundle_NormalizerHead


section R50Bundle_NormalizerFields

/-! Three masked register fields, using the exact 1,2,4 native loop masks.
The proof composes three bounded iterations and preserves all source reads. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanLoop
set_option maxRecDepth 8000

def fields (p : Word → Bool) (read : Word → Byte) (desc ptr before : Word) : Option (Word × Word) := do
  let (a, rp) ← NormalizerModel.field p read desc 1#64 ptr before 1
  let (b, rp) ← NormalizerModel.field p read desc 2#64 rp a 2
  NormalizerModel.field p read desc 4#64 rp b 3

theorem fields_native {image : Image} (code : NormalizerCode image)
    (p : Word → Bool) (read : Word → Byte)
    (validRead : ∀ a, p a = true → accessValid a 1 = true)
    (base desc ptr before value final : Word) (validCell : CellValid base)
    (result : fields p read desc ptr before = some (value, final))
    (s : MachineState) (pc : s.pc = 0x10f0#64)
    (h11 : s.getReg .x11 = desc) (h13 : s.getReg .x13 = 1#64)
    (h6 : s.getReg .x6 = ptr) (h12 : s.getReg .x12 = base + 1#64)
    (h15 : s.getReg .x15 = 8#64) (word : s.getMem base = before)
    (source : SourceAt p read s) (away : SourceAvoids p base) :
    ∃ t n, n ≤ 24 ∧ Steps image s n n t ∧ Frame s t fieldClobbers ∧
      t.pc = 0x1110#64 ∧ t.getReg .x6 = final ∧
      t.getReg .x12 = base + 4#64 ∧ t.getReg .x13 = 8#64 ∧ CellUpdate s t base value := by
  unfold fields at result
  rcases Option.bind_eq_some_iff.mp result with ⟨⟨w1, rp1⟩, r1, rest⟩
  rcases Option.bind_eq_some_iff.mp rest with ⟨⟨w2, rp2⟩, r2, r3⟩
  obtain ⟨a, n1, hn1, ra, fa, ap, a6, a12, a13, ma⟩ :=
    field_native code p read validRead base desc 1#64 ptr before w1 rp1 1 (by decide) validCell
      r1 s pc h11 h13 h6 h12 h15 word source
  have apc : a.pc = 0x10f0#64 := by simpa using ap
  have a11 : a.getReg .x11 = desc := (fa .x11 (by decide)).trans h11
  have a15 : a.getReg .x15 = 8#64 := (fa .x15 (by decide)).trans h15
  have a13' : a.getReg .x13 = 2#64 := a13
  have a12' : a.getReg .x12 = base + 2#64 := by
    rw [a12, BitVec.add_assoc, show (1#64 + 1#64 : Word) = 2#64 from by decide]
  obtain ⟨b, n2, hn2, rb, fb, bp, b6, b12, b13, mb⟩ :=
    field_native code p read validRead base desc 2#64 rp1 w1 w2 rp2 2 (by decide) validCell
      r2 a apc a11 a13' a6 a12' a15 (cell_update_value ma) (cell_update_source ma away source)
  have bpc : b.pc = 0x10f0#64 := by simpa using bp
  have b11 : b.getReg .x11 = desc := (fb .x11 (by decide)).trans a11
  have b15 : b.getReg .x15 = 8#64 := (fb .x15 (by decide)).trans a15
  have b13' : b.getReg .x13 = 4#64 := b13
  have b12' : b.getReg .x12 = base + 3#64 := by
    rw [b12, BitVec.add_assoc, show (2#64 + 1#64 : Word) = 3#64 from by decide]
  obtain ⟨t, n3, hn3, rt, ft, tp, t6, t12, t13, mt⟩ :=
    field_native code p read validRead base desc 4#64 rp2 w2 value final 3 (by decide) validCell
      r3 b bpc b11 b13' b6 b12' b15 (cell_update_value mb)
        (cell_update_source mb away (cell_update_source ma away source))
  refine ⟨t, (n1 + n2) + n3, by omega, (ra.trans rb).trans rt, ?_, ?_, t6, ?_, t13, ?_⟩
  · have ab : Frame s b fieldClobbers := frame_trans fa fb (by decide) (by decide)
    exact frame_trans ab ft (by decide) (by decide)
  · simpa using tp
  · rw [t12, BitVec.add_assoc, show (3#64 + 1#64 : Word) = 4#64 from by decide]
  · exact cell_update_trans (cell_update_trans ma mb) mt
#print axioms fields_native

end YukonR50.NormalizerNative

end R50Bundle_NormalizerFields


section R50Bundle_NormalizerUleb

/-! Generic bounded native ULEB loop. Every read is in the explicit source
scope, every native instruction is counted, and no memory word is changed. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanLoop
set_option maxRecDepth 8000

def ulebClobbers : List Reg := [.x7, .x13, .x14, .x16, .x17]

theorem uleb_native {image : Image} (code : NormalizerCode image)
    (p : Word → Bool) (read : Word → Byte)
    (valid : ∀ a, p a = true → accessValid a 1 = true) (fuel : Nat) :
    ∀ ptr acc shift value final s,
      NormalizerModel.uleb p read fuel ptr acc shift = some (value, final) →
      s.pc = 0x1120#64 → s.getReg .x7 = ptr → s.getReg .x13 = acc →
      s.getReg .x14 = shift → SourceAt p read s →
      ∃ t n, n ≤ 8 * fuel ∧ Steps image s n n t ∧ Frame s t ulebClobbers ∧
        t.pc = 0x1140#64 ∧ t.getReg .x7 = final ∧ t.getReg .x13 = value ∧
        (∀ q, t.getMem q = s.getMem q) := by
  induction fuel with
  | zero =>
      intro ptr acc shift value final s result
      simp [NormalizerModel.uleb] at result
  | succ fuel ih =>
      intro ptr acc shift value final s result pc h7 h13 h14 source
      by_cases scope : p ptr = true
      · let b : Word := (read ptr).zeroExtend 64
        let next : Word := acc ||| ((b &&& 127#64) <<< (shift.toNat % 64))
        have stepResult : (if b &&& 128#64 = 0#64 then some (next, ptr + 1#64)
            else NormalizerModel.uleb p read fuel (ptr + 1#64) next (shift + 7#64)) =
              some (value, final) := by
          simpa only [NormalizerModel.uleb, scope, if_true] using result
        have readByte : ulebByte s = b := by
          unfold ulebByte
          rw [h7, source ptr scope]
        have nextAcc : ulebNext s = next := by
          simp only [ulebNext, readByte, h13, h14, next]
        have vr : accessValid (s.getReg .x7) 1 = true := by rw [h7]; exact valid ptr scope
        obtain ⟨a, ra, fa, ap, a7, a13, a14, ma⟩ := uleb_step code s pc vr
        have ap' : a.pc = (if b &&& 128#64 = 0#64 then 0x1140#64 else 0x1120#64) := by
          simpa only [readByte] using ap
        have a7' : a.getReg .x7 = ptr + 1#64 := by simpa only [h7] using a7
        have a13' : a.getReg .x13 = next := a13.trans nextAcc
        have a14' : a.getReg .x14 = shift + 7#64 := by simpa only [h14] using a14
        by_cases ended : b &&& 128#64 = 0#64
        · have vals : next = value ∧ ptr + 1#64 = final := by
            simpa only [ended, if_true, Option.some.injEq, Prod.mk.injEq] using stepResult
          refine ⟨a, 8, by omega, ra, fa, ?_, ?_, ?_, ma⟩
          · simpa only [ended, if_true] using ap'
          · exact a7'.trans vals.2
          · exact a13'.trans vals.1
        · have tail : NormalizerModel.uleb p read fuel (ptr + 1#64) next (shift + 7#64) =
              some (value, final) := by simpa only [ended, if_false] using stepResult
          have apc : a.pc = 0x1120#64 := by simpa only [ended, if_false] using ap'
          obtain ⟨t, n, hn, rt, ft, tp, t7, t13, mt⟩ :=
            ih (ptr + 1#64) next (shift + 7#64) value final a tail apc a7' a13' a14'
              (source_of_memory ma source)
          refine ⟨t, 8 + n, by omega, ra.trans rt, ?_, tp, t7, t13, ?_⟩
          · exact frame_trans fa ft (by decide) (by decide)
          · intro q
            exact (mt q).trans (ma q)
      · simp [NormalizerModel.uleb, scope] at result
#print axioms uleb_native

end YukonR50.NormalizerNative

end R50Bundle_NormalizerUleb


section R50Bundle_NormalizerImmediate

/-! Optional immediate decoding: descriptor test, bounded ULEB, exact native
zigzag/scale and aligned low32 store, including the absent-immediate path. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanLoop
set_option maxRecDepth 8000

def immediate (p : Word → Bool) (read : Word → Byte)
    (desc before ptr : Word) : Option (Word × Word) :=
  if desc &&& 8#64 = 0#64 then some (before, ptr)
  else do
    let (z, ip) ← NormalizerModel.uleb p read 5 ptr 0#64 0#64
    pure (replaceWord32 before 1 (NormalizerModel.unzig z desc), ip)

def immediateClobbers : List Reg := [.x7, .x11, .x13, .x14, .x16, .x17]

theorem immediate_native {image : Image} (code : NormalizerCode image)
    (p : Word → Bool) (read : Word → Byte)
    (validRead : ∀ a, p a = true → accessValid a 1 = true)
    (base desc before ptr value final : Word) (validCell : CellValid base)
    (result : immediate p read desc before ptr = some (value, final))
    (s : MachineState) (pc : s.pc = 0x1110#64)
    (h11 : s.getReg .x11 = desc) (h7 : s.getReg .x7 = ptr) (h8 : s.getReg .x8 = base)
    (word : s.getMem base = before) (source : SourceAt p read s) :
    ∃ t n, n ≤ 51 ∧ Steps image s n n t ∧ Frame s t immediateClobbers ∧
      t.pc = 0x115c#64 ∧ t.getReg .x7 = final ∧ CellUpdate s t base value := by
  obtain ⟨a, ra, fa, ap, a14, ma⟩ := immTest_step code.immTest s pc
  have a11 : a.getReg .x11 = desc := (fa .x11 (by decide)).trans h11
  have a7 : a.getReg .x7 = ptr := (fa .x7 (by decide)).trans h7
  have a8 : a.getReg .x8 = base := (fa .x8 (by decide)).trans h8
  by_cases absent : desc &&& 8#64 = 0#64
  · have vals : before = value ∧ ptr = final := by
      simpa only [immediate, absent, if_true, Option.some.injEq, Prod.mk.injEq] using result
    refine ⟨a, 2, by decide, ra, ?_, ?_, a7.trans vals.2, ?_⟩
    · intro r hr
      exact fa r (fun h => hr ((by decide : ∀ r, r ∈ [.x14] → r ∈ immediateClobbers) r h))
    · simpa only [h11, absent, if_true] using ap
    · have update := cell_update_unchanged base ma
      simpa only [word, vals.1] using update
  · cases decoded : NormalizerModel.uleb p read 5 ptr 0#64 0#64 with
    | none => simp [immediate, absent, decoded] at result
    | some pair =>
        rcases pair with ⟨z, ip⟩
        have vals : replaceWord32 before 1 (NormalizerModel.unzig z desc) = value ∧ ip = final := by
          simpa [immediate, absent, decoded] using result
        have apc : a.pc = 0x1118#64 := by simpa only [h11, absent, if_false] using ap
        obtain ⟨b, rb, fb, bp, b13, b14, mb⟩ := immReset_step code.immReset a apc
        have b7 : b.getReg .x7 = ptr := (fb .x7 (by decide)).trans a7
        have b11 : b.getReg .x11 = desc := (fb .x11 (by decide)).trans a11
        have b8 : b.getReg .x8 = base := (fb .x8 (by decide)).trans a8
        have bmem : ∀ q, b.getMem q = s.getMem q := fun q => (mb q).trans (ma q)
        obtain ⟨u, n, hn, ru, fu, up, u7, u13, mu⟩ :=
          uleb_native code p read validRead 5 ptr 0#64 0#64 z ip b decoded bp b7 b13 b14
            (source_of_memory bmem source)
        have u11 : u.getReg .x11 = desc := (fu .x11 (by decide)).trans b11
        have u8 : u.getReg .x8 = base := (fu .x8 (by decide)).trans b8
        have umem : ∀ q, u.getMem q = s.getMem q := fun q => (mu q).trans (bmem q)
        have validWrite : accessValid (u.getReg .x8 + 4#64) 4 = true := by
          rw [u8]; exact cell_word_valid validCell
        obtain ⟨t, rt, ft, tp, t11, t13, mt⟩ := immediate_write_step code u up validWrite
        have decodedWord : (unzigValue u).truncate 32 = NormalizerModel.unzig z desc := by
          simp only [unzigValue, u13, u11, NormalizerModel.unzig]
        refine ⟨t, ((2 + 2) + n) + 7, by omega, ((ra.trans rb).trans ru).trans rt, ?_, tp, ?_, ?_⟩
        · have ab : Frame s b immediateClobbers := frame_trans fa fb (by decide) (by decide)
          have au : Frame s u immediateClobbers := frame_trans ab fu (by decide) (by decide)
          exact frame_trans au ft (by decide) (by decide)
        · exact (ft .x7 (by decide)).trans (u7.trans vals.2)
        · intro q
          rw [mt, u8, decodedWord, cell_word_store u validCell (NormalizerModel.unzig z desc) q]
          simp only [umem, word, vals.1]
#print axioms immediate_native

end YukonR50.NormalizerNative

end R50Bundle_NormalizerImmediate


section R50Bundle_NormalizerOne

/-! One complete native record normalization, with exact source guards,
zero-cell input, framed memory update and a universal bounded step count. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanLoop
set_option maxRecDepth 8000

structure CursorAt (s : MachineState) (c : NormalizerModel.Cursor) : Prop where
  ops : s.getReg .x5 = c.ops
  regs : s.getReg .x6 = c.regs
  imms : s.getReg .x7 = c.imms

def recordClobbers : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17]

theorem one_expand (p : Word → Bool) (read : Word → Byte) (descriptors : Word)
    (c : NormalizerModel.Cursor) (ho : p c.ops = true)
    (hd : p (descriptors + (read c.ops).zeroExtend 64) = true)
    (hm : p (descriptors + (read c.ops).zeroExtend 64 + 33#64) = true) :
    NormalizerModel.one p read descriptors c =
      (fields p read ((read (descriptors + (read c.ops).zeroExtend 64)).zeroExtend 64)
        c.regs (replaceByte 0#64 0 (read (descriptors + (read c.ops).zeroExtend 64 + 33#64)))).bind (fun pair =>
          (immediate p read ((read (descriptors + (read c.ops).zeroExtend 64)).zeroExtend 64)
            pair.1 c.imms).bind (fun final =>
              some (final.1, ⟨c.ops + 1#64, pair.2, final.2⟩))) := by
  by_cases absent : (read (descriptors + (read c.ops).zeroExtend 64)).zeroExtend 64 &&& 8#64 = 0#64
  · simp [NormalizerModel.one, ho, hd, hm, fields, immediate, Option.bind_assoc, absent]
  · simp [NormalizerModel.one, ho, hd, hm, fields, immediate, Option.bind_assoc, absent]
#print axioms one_expand

theorem one_native {image : Image} (code : NormalizerCode image)
    (p : Word → Bool) (read : Word → Byte)
    (validRead : ∀ a, p a = true → accessValid a 1 = true)
    (base descriptors : Word) (validCell : CellValid base)
    (c final : NormalizerModel.Cursor) (value : Word)
    (result : NormalizerModel.one p read descriptors c = some (value, final))
    (s : MachineState) (pc : s.pc = 0x10d0#64) (cursor : CursorAt s c)
    (h8 : s.getReg .x8 = base) (h22 : s.getReg .x22 = descriptors) (h15 : s.getReg .x15 = 8#64)
    (zero : s.getMem base = 0#64) (source : SourceAt p read s) (away : SourceAvoids p base) :
    ∃ t n, n ≤ 83 ∧ Steps image s n n t ∧ Frame s t recordClobbers ∧
      t.pc = 0x115c#64 ∧ CursorAt t final ∧ CellUpdate s t base value := by
  by_cases ho : p c.ops = true
  · by_cases hd : p (descriptors + (read c.ops).zeroExtend 64) = true
    · by_cases hm : p (descriptors + (read c.ops).zeroExtend 64 + 33#64) = true
      · rw [one_expand p read descriptors c ho hd hm] at result
        rcases Option.bind_eq_some_iff.mp result with ⟨⟨w, rp⟩, fieldResult, rest⟩
        rcases Option.bind_eq_some_iff.mp rest with ⟨⟨v, ip⟩, immResult, finalEq⟩
        have vals : v = value ∧ (⟨c.ops + 1#64, rp, ip⟩ : NormalizerModel.Cursor) = final :=
          Prod.mk.inj (Option.some.inj finalEq)
        rcases vals with ⟨hv, hf⟩
        subst value final
        let desc : Word := (read (descriptors + (read c.ops).zeroExtend 64)).zeroExtend 64
        let start : Word := replaceByte 0#64 0 (read (descriptors + (read c.ops).zeroExtend 64 + 33#64))
        obtain ⟨a, ra, fa, ap, a5, a11, a12, a13, ma⟩ :=
          head_native code p read validRead base c.ops descriptors validCell ho hd hm s pc
            cursor.ops h8 h22 zero source away
        have a6 : a.getReg .x6 = c.regs := (fa .x6 (by decide)).trans cursor.regs
        have a7 : a.getReg .x7 = c.imms := (fa .x7 (by decide)).trans cursor.imms
        have a8 : a.getReg .x8 = base := (fa .x8 (by decide)).trans h8
        have a15 : a.getReg .x15 = 8#64 := (fa .x15 (by decide)).trans h15
        obtain ⟨b, nb, hb, rb, fb, bp, b6, b12, b13, mb⟩ :=
          fields_native code p read validRead base desc c.regs start w rp validCell
            fieldResult a ap a11 a13 a6 a12 a15 (cell_update_value ma)
              (cell_update_source ma away source) away
        have b11 : b.getReg .x11 = desc := (fb .x11 (by decide)).trans a11
        have b7 : b.getReg .x7 = c.imms := (fb .x7 (by decide)).trans a7
        have b8 : b.getReg .x8 = base := (fb .x8 (by decide)).trans a8
        obtain ⟨t, nt, ht, rt, ft, tp, t7, mt⟩ :=
          immediate_native code p read validRead base desc w c.imms v ip validCell
            immResult b bp b11 b7 b8 (cell_update_value mb)
              (cell_update_source mb away (cell_update_source ma away source))
        refine ⟨t, (8 + nb) + nt, by omega, (ra.trans rb).trans rt, ?_, tp, ?_, ?_⟩
        · have ab : Frame s b recordClobbers := frame_trans fa fb (by decide) (by decide)
          exact frame_trans ab ft (by decide) (by decide)
        · refine ⟨?_, ?_, t7⟩
          · exact (ft .x5 (by decide)).trans ((fb .x5 (by decide)).trans a5)
          · exact (ft .x6 (by decide)).trans b6
        · exact cell_update_trans (cell_update_trans ma mb) mt
      · simp [NormalizerModel.one, ho, hd, hm] at result
    · simp [NormalizerModel.one, ho, hd] at result
  · simp [NormalizerModel.one, ho] at result
#print axioms one_native

end YukonR50.NormalizerNative

end R50Bundle_NormalizerOne


section R50Bundle_NormalizerWrites

/-! Exact whole-record write fold and its pointwise memory behavior. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.BootMemory
set_option maxRecDepth 8000

def slotAddress (dest i : Nat) : Word := BitVec.ofNat 64 (dest + 8 * i)

def putRecords (s : MachineState) (dest : Nat) : List Word → MachineState
  | [] => s
  | v :: vs => putRecords (s.setMem (BitVec.ofNat 64 dest) v) (dest + 8) vs

theorem slotAddress_succ (dest i : Nat) : slotAddress (dest + 8) i = slotAddress dest (i + 1) := by
  unfold slotAddress
  congr 1
  omega

 theorem setMem_memory_congr {s t : MachineState} (address value : Word)
    (same : ∀ q, t.getMem q = s.getMem q) :
    ∀ q, (t.setMem address value).getMem q = (s.setMem address value).getMem q := by
  intro q
  by_cases hq : q = address
  · subst q; simp
  · rw [MachineState.getMem_setMem_ne hq, MachineState.getMem_setMem_ne hq, same q]

theorem putRecords_memory_congr (values : List Word) {s t : MachineState} (dest : Nat)
    (same : ∀ q, t.getMem q = s.getMem q) :
    ∀ q, (putRecords t dest values).getMem q = (putRecords s dest values).getMem q := by
  induction values generalizing s t dest with
  | nil => exact same
  | cons v vs ih =>
      exact ih (dest + 8) (setMem_memory_congr (BitVec.ofNat 64 dest) v same)

theorem cell_update_as_store {s t : MachineState} {base value : Word}
    (update : CellUpdate s t base value) :
    ∀ q, t.getMem q = (s.setMem base value).getMem q := by
  intro q
  rw [update]
  simp only [MachineState.setMem, MachineState.getMem, beq_iff_eq]

theorem putRecords_getMem_away (values : List Word) (s : MachineState) (dest : Nat) (q : Word)
    (away : ∀ i, i < values.length → q ≠ slotAddress dest i) :
    (putRecords s dest values).getMem q = s.getMem q := by
  induction values generalizing s dest with
  | nil => rfl
  | cons v vs ih =>
      have rest : ∀ i, i < vs.length → q ≠ slotAddress (dest + 8) i := by
        intro i hi
        rw [slotAddress_succ]
        exact away (i + 1) (by simpa using Nat.succ_lt_succ hi)
      rw [putRecords, ih _ _ rest]
      apply MachineState.getMem_setMem_ne
      simpa only [slotAddress, Nat.mul_zero, Nat.add_zero] using away 0 (by simp)

theorem putRecords_getMem (values : List Word) (s : MachineState) (dest i : Nat)
    (bound : dest + 8 * values.length < 2 ^ 64) (hi : i < values.length) :
    (putRecords s dest values).getMem (slotAddress dest i) = values.getD i 0#64 := by
  induction values generalizing s dest i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          have rest : ∀ j, j < vs.length → BitVec.ofNat 64 dest ≠ slotAddress (dest + 8) j := by
            intro j hj equal
            have e := nat_word_injective
              (by simp only [List.length_cons] at bound; omega)
              (by simp only [List.length_cons] at bound; omega) equal
            omega
          simp only [slotAddress, Nat.mul_zero, Nat.add_zero, putRecords]
          rw [putRecords_getMem_away vs _ (dest + 8) _ rest]
          simp
      | succ i =>
          have ib : (dest + 8) + 8 * vs.length < 2 ^ 64 := by
            simp only [List.length_cons] at bound
            omega
          have ii : i < vs.length := by simpa using hi
          rw [← slotAddress_succ dest i]
          simpa only [putRecords, List.getD_cons_succ] using
            ih (s.setMem (BitVec.ofNat 64 dest) v) (dest + 8) i ib ii

#print axioms slotAddress_succ
#print axioms setMem_memory_congr
#print axioms putRecords_memory_congr
#print axioms cell_update_as_store
#print axioms putRecords_getMem_away
#print axioms putRecords_getMem
end YukonR50.NormalizerNative

end R50Bundle_NormalizerWrites


section R50Bundle_NormalizerLoop

/-! Complete bounded native normalization of any checked source sequence.
The exact 914-record finite model result is instantiated separately. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.HuffmanNative YukonR50.HuffmanLoop YukonR50.HuffmanBook
set_option maxRecDepth 8000

structure RecordRegion (p : Word → Bool) (dest n : Nat) : Prop where
  valid : ∀ i, i < n → CellValid (slotAddress dest i)
  away : ∀ i, i < n → SourceAvoids p (slotAddress dest i)
  distinct : ∀ i, i < n → ∀ j, j < n → i ≠ j → slotAddress dest i ≠ slotAddress dest j

def ZeroRecords (s : MachineState) (dest n : Nat) : Prop :=
  ∀ i, i < n → s.getMem (slotAddress dest i) = 0#64

def loopClobbers : List Reg := [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x16, .x17]

theorem region_tail {p : Word → Bool} {dest n : Nat} (region : RecordRegion p dest (n + 1)) :
    RecordRegion p (dest + 8) n := by
  constructor
  · intro i hi
    rw [slotAddress_succ]
    exact region.valid (i + 1) (Nat.succ_lt_succ hi)
  · intro i hi
    rw [slotAddress_succ]
    exact region.away (i + 1) (Nat.succ_lt_succ hi)
  · intro i hi j hj ne
    rw [slotAddress_succ, slotAddress_succ]
    exact region.distinct (i + 1) (Nat.succ_lt_succ hi) (j + 1) (Nat.succ_lt_succ hj)
      (fun h => ne (Nat.succ.inj h))
#print axioms region_tail

theorem zero_records_tail {p : Word → Bool} {dest n : Nat} {s t : MachineState} {value : Word}
    (region : RecordRegion p dest (n + 1)) (zero : ZeroRecords s dest (n + 1))
    (update : CellUpdate s t (BitVec.ofNat 64 dest) value) : ZeroRecords t (dest + 8) n := by
  intro i hi
  rw [slotAddress_succ, update]
  have ne : slotAddress dest (i + 1) ≠ BitVec.ofNat 64 dest := by
    simpa only [slotAddress, Nat.mul_zero, Nat.add_zero] using
      region.distinct (i + 1) (Nat.succ_lt_succ hi) 0 (Nat.zero_lt_succ n) (Nat.succ_ne_zero i)
  rw [if_neg ne, zero (i + 1) (Nat.succ_lt_succ hi)]
#print axioms zero_records_tail

private theorem record_cost (a : Nat) (ha : a ≤ 83) : a + 3 ≤ 86 := by omega
private theorem loop_cost (a b n : Nat) (ha : a ≤ 83) (hb : b ≤ 86 * n) :
    (a + 3) + b ≤ 86 * (n + 1) := by omega
private theorem dest_step (dest n : Nat) : (dest + 8) + 8 * n = dest + 8 * (n + 1) := by omega

theorem decode_native {image : Image} (code : NormalizerCode image)
    (p : Word → Bool) (read : Word → Byte)
    (validRead : ∀ a, p a = true → accessValid a 1 = true) (descriptors : Word) (n : Nat) :
    ∀ c final values dest s,
      0 < n → n < 2 ^ 64 →
      NormalizerModel.decode p read descriptors n c = some (values, final) →
      RecordRegion p dest n → ZeroRecords s dest n → SourceAt p read s →
      s.pc = 0x10d0#64 → CursorAt s c →
      s.getReg .x8 = BitVec.ofNat 64 dest → s.getReg .x9 = BitVec.ofNat 64 n →
      s.getReg .x22 = descriptors → s.getReg .x15 = 8#64 →
      ∃ t steps, steps ≤ 86 * n ∧ Steps image s steps steps t ∧ Frame s t loopClobbers ∧
        t.pc = 0x1168#64 ∧ t.getReg .x8 = BitVec.ofNat 64 (dest + 8 * n) ∧
        t.getReg .x9 = 0#64 ∧ CursorAt t final ∧
        (∀ q, t.getMem q = (putRecords s dest values).getMem q) := by
  induction n with
  | zero =>
      intro c final values dest s positive
      exact False.elim (Nat.not_lt_zero _ positive)
  | succ n ih =>
      intro c final values dest s positive bound result region zeros source pc cursor h8 h9 h22 h15
      change (NormalizerModel.one p read descriptors c).bind _ = some (values, final) at result
      rcases Option.bind_eq_some_iff.mp result with ⟨⟨value, middle⟩, first, rest⟩
      rcases Option.bind_eq_some_iff.mp rest with ⟨⟨tail, ending⟩, tailResult, finalEq⟩
      have vals : value :: tail = values ∧ ending = final := Prod.mk.inj (Option.some.inj finalEq)
      rcases vals with ⟨hv, he⟩
      subst values final
      have validCell : CellValid (BitVec.ofNat 64 dest) := region.valid 0 (Nat.zero_lt_succ n)
      have away : SourceAvoids p (BitVec.ofNat 64 dest) := region.away 0 (Nat.zero_lt_succ n)
      have zero : s.getMem (BitVec.ofNat 64 dest) = 0#64 := zeros 0 (Nat.zero_lt_succ n)
      obtain ⟨a, na, ha, ra, fa, ap, ac, ma⟩ :=
        one_native code p read validRead (BitVec.ofNat 64 dest) descriptors validCell
          c middle value first s pc cursor h8 h22 h15 zero source away
      obtain ⟨b, rb, fb, bp, b8, b9, mb⟩ := advance_step code.advance a ap
      have b8' : b.getReg .x8 = BitVec.ofNat 64 (dest + 8) := by
        rw [b8, fa .x8 (by decide), h8, BitVec.ofNat_add]
      have b9' : b.getReg .x9 = BitVec.ofNat 64 n := by
        rw [b9, fa .x9 (by decide), h9, word_succ_sub]
      have bpc : b.pc = (if BitVec.ofNat 64 n = 0#64 then 0x1168#64 else 0x10d0#64) := by
        simpa only [fa .x9 (by decide), h9, word_succ_sub] using bp
      have bc : CursorAt b middle :=
        ⟨(fb .x5 (by decide)).trans ac.ops, (fb .x6 (by decide)).trans ac.regs,
          (fb .x7 (by decide)).trans ac.imms⟩
      have bmem : CellUpdate s b (BitVec.ofNat 64 dest) value := fun q => (mb q).trans (ma q)
      have prefixFrame : Frame s b loopClobbers := frame_trans fa fb (by decide) (by decide)
      by_cases done : n = 0
      · subst n
        have last : [] = tail ∧ middle = ending := by
          simpa only [NormalizerModel.decode, Option.some.injEq, Prod.mk.injEq] using tailResult
        rcases last with ⟨ht, hm⟩
        subst tail ending
        refine ⟨b, na + 3, record_cost na ha, ra.trans rb, prefixFrame, ?_, b8', b9', bc, ?_⟩
        · simpa using bpc
        · exact cell_update_as_store bmem
      · have remain : 0 < n := Nat.pos_of_ne_zero done
        have nbound : n < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self n) bound
        have nz : BitVec.ofNat 64 n ≠ 0#64 := fun h => done ((word_nat_zero_iff n nbound).mp h)
        have bpc' : b.pc = 0x10d0#64 := by simpa only [nz, if_false] using bpc
        have b22 : b.getReg .x22 = descriptors := (prefixFrame .x22 (by decide)).trans h22
        have b15 : b.getReg .x15 = 8#64 := (prefixFrame .x15 (by decide)).trans h15
        obtain ⟨t, nt, hnt, rt, ft, tp, t8, t9, tc, mt⟩ :=
          ih middle ending tail (dest + 8) b remain nbound tailResult (region_tail region)
            (zero_records_tail region zeros bmem) (cell_update_source bmem away source)
            bpc' bc b8' b9' b22 b15
        refine ⟨t, (na + 3) + nt, loop_cost na nt n ha hnt, (ra.trans rb).trans rt,
          ?_, tp, ?_, t9, tc, ?_⟩
        · exact frame_trans prefixFrame ft (by decide) (by decide)
        · simpa only [dest_step] using t8
        · intro q
          exact (mt q).trans (putRecords_memory_congr tail (dest + 8) (cell_update_as_store bmem) q)
#print axioms decode_native

end YukonR50.NormalizerNative

end R50Bundle_NormalizerLoop


section R50Bundle_NormalizerFixed

/-! Exact fixed record region. The checked finite decoder equation remains
an explicit input; no unexecuted finite proof is assumed. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolfCandidate.S2795.Machine.Base
open YukonR50.HuffmanNative YukonR50.HuffmanLoop
open YukonR50.NormalizerModel
set_option maxRecDepth 8000

theorem fixed_slot_nat (i : Nat) (hi : i < 914) :
    (slotAddress 0xe00100 i).toNat = 0xe00100 + 8 * i := by
  have h : 0xe00100 + 8 * i < 2 ^ 64 := by omega
  rw [slotAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
#print axioms fixed_slot_nat

theorem source_scope_bounds (a : Word) (scope : sourceScope a = true) :
    0xe02000 ≤ a.toNat ∧ a.toNat + 1 ≤ MEMORY_BYTES := by
  unfold sourceScope at scope
  have h := of_decide_eq_true scope
  change 0xe02000 ≤ a.toNat ∧ a.toNat + 1 ≤ 16777216
  omega
#print axioms source_scope_bounds

theorem source_scope_valid (a : Word) (scope : sourceScope a = true) : accessValid a 1 = true := by
  have h := (source_scope_bounds a scope).2
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq]
  omega
#print axioms source_scope_valid

theorem fixed_record_region : RecordRegion sourceScope 0xe00100 914 := by
  constructor
  · intro i hi
    constructor
    · rw [fixed_slot_nat i hi]; omega
    · rw [fixed_slot_nat i hi]
      change 14680320 + 8 * i + 8 ≤ 16777216
      omega
  · intro i hi a scope equal
    have h := (source_scope_bounds a scope).1
    have e := congrArg BitVec.toNat equal
    rw [alignToDword_toNat, fixed_slot_nat i hi] at e
    omega
  · intro i hi j hj ne equal
    have e := congrArg BitVec.toNat equal
    rw [fixed_slot_nat i hi, fixed_slot_nat j hj] at e
    exact ne (by omega)
#print axioms fixed_record_region

theorem normalized_records_agree (values : List Word)
    (exactValues : values = YukonR50.Records.records.map recordWord) (s t : MachineState)
    (memory : ∀ q, t.getMem q = (putRecords s 0xe00100 values).getMem q) : RecordsAgree t := by
  intro i
  have len : values.length = 914 := by rw [exactValues, List.length_map, records_length]
  have hi : i.val < values.length := by rw [len]; exact i.isLt
  have bound : 0xe00100 + 8 * values.length < 2 ^ 64 := by rw [len]; decide
  change t.getMem (slotAddress 0xe00100 i.val) = recordWord (recordAt i)
  rw [memory, putRecords_getMem values s 0xe00100 i.val bound hi]
  have hir : i.val < YukonR50.Records.records.length := by rw [records_length]; exact i.isLt
  rw [exactValues, List.getD_eq_getElem (YukonR50.Records.records.map recordWord) 0#64 (by simpa only [List.length_map] using hir), List.getElem_map]
  rfl
#print axioms normalized_records_agree

theorem record_memory_outside (values : List Word) (len : values.length = 914)
    (s : MachineState) (q : Word) (outside : q.toNat < 0xe00100 ∨ 0xe01d90 ≤ q.toNat) :
    (putRecords s 0xe00100 values).getMem q = s.getMem q := by
  apply putRecords_getMem_away
  intro i hi equal
  have hi' : i < 914 := by simpa only [len] using hi
  have e := congrArg BitVec.toNat equal
  rw [fixed_slot_nat i hi'] at e
  omega
#print axioms record_memory_outside

def finalCursor : NormalizerModel.Cursor := ⟨0xe02392#64, 0xe03745#64, 0xe04371#64⟩
def normalizerClobbers : List Reg := [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

private theorem setup_loop_cost (n : Nat) (hn : n ≤ 86 * 914) : 7 + n ≤ 78611 := by omega

theorem normalizer_native (values : List Word)
    (exactValues : values = YukonR50.Records.records.map recordWord)
    (decoded : NormalizerModel.decode sourceScope sourceRead descriptorBase 914 initialCursor =
      some (values, finalCursor))
    (s : MachineState) (pc : s.pc = 0x10b4#64)
    (h22 : s.getReg .x22 = descriptorBase) (zeros : ZeroRecords s 0xe00100 914)
    (source : SourceAt sourceScope sourceRead s) :
    ∃ t n, n ≤ 78611 ∧ Steps vmImage s n n t ∧ Frame s t normalizerClobbers ∧
      t.pc = 0x1168#64 ∧ t.getReg .x8 = 0xe01d90#64 ∧ t.getReg .x9 = 0#64 ∧
      CursorAt t finalCursor ∧ RecordsAgree t ∧
      (∀ q, q.toNat < 0xe00100 ∨ 0xe01d90 ≤ q.toNat → t.getMem q = s.getMem q) := by
  obtain ⟨a, ra, fa, ap, a5, a6, a7, a8, a9, a15, ma⟩ := setup_step normalizer_code.setup s pc
  have ac : CursorAt a initialCursor := ⟨a5, a6, a7⟩
  have a22 : a.getReg .x22 = descriptorBase := (fa .x22 (by decide)).trans h22
  have az : ZeroRecords a 0xe00100 914 := fun i hi => (ma _).trans (zeros i hi)
  obtain ⟨t, nt, hn, rt, ft, tp, t8, t9, tc, mt⟩ :=
    decode_native normalizer_code sourceScope sourceRead source_scope_valid descriptorBase 914
      initialCursor finalCursor values 0xe00100 a (by decide) (by decide) decoded fixed_record_region
        az (source_of_memory ma source) ap ac a8 a9 a22 a15
  have memory : ∀ q, t.getMem q = (putRecords s 0xe00100 values).getMem q := by
    intro q
    exact (mt q).trans (putRecords_memory_congr values 0xe00100 ma q)
  refine ⟨t, 7 + nt, setup_loop_cost nt hn, ra.trans rt, ?_, tp, t8, t9, tc,
    normalized_records_agree values exactValues s t memory, ?_⟩
  · exact frame_trans fa ft (by decide) (by decide)
  · intro q outside
    rw [memory]
    exact record_memory_outside values (by rw [exactValues, List.length_map, records_length]) s q outside
#print axioms normalizer_native

end YukonR50.NormalizerNative

end R50Bundle_NormalizerFixed


section R50Bundle_NormalizerData

/-! Exact normalized record values; native/model equality checked separately. -/
namespace YukonR50.NormalizerModel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

def normalizedValues : List Word := [
  0x000005a400000010#64, 0x00000bb400000110#64, 0x0000000000000c06#64, 0x0000000000000d06#64, 0x0000000000000e06#64, 0x0000000000000f06#64,
  0x0000000000001006#64, 0x0000000000001106#64, 0x00000018000a000a#64, 0x0005000000000508#64, 0x0000004000050c20#64, 0x0000004800050d20#64,
  0x0000006000050f20#64, 0x0000006800051020#64, 0x4000200000000a08#64, 0xfffff900000a0a06#64, 0x00000001000a0a19#64, 0x0000000000000b06#64,
  0x0000096c00000110#64, 0x0000004000030520#64, 0x0000002005000023#64, 0x0000004800030520#64, 0x0000002805000023#64, 0x0000000100000506#64,
  0x0000000000000a06#64, 0x0000000000000013#64, 0x0000001800090520#64, 0xffffffec0005001b#64, 0x000000580a130023#64, 0x0000013000000010#64,
  0x0000006800020920#64, 0x0000001800090520#64, 0xffffffdc0005001b#64, 0x000001d400000010#64, 0x0000006800020920#64, 0x0000001800090520#64,
  0xffffffd00005001b#64, 0x0000014c00000010#64, 0x0000001800090520#64, 0xffffffc80005001b#64, 0x0000006800090620#64, 0x0000047c00000010#64,
  0xfffffff000020206#64, 0x0000000001020023#64, 0x00000120000b0820#64, 0x00000000000b0906#64, 0x00000000000a0d06#64, 0x0000000000000a06#64,
  0x0000000000000b06#64, 0x0000000000000c06#64, 0x0000000000080e20#64, 0x0000000800080f20#64, 0x0000001000081020#64, 0x0000095400000110#64,
  0xffffffe000080806#64, 0xffffffec0908003a#64, 0x0000000000020120#64, 0x0000001000020206#64, 0x000000000001000c#64, 0x00000004000a0519#64,
  0x0000000003050506#64, 0xfffffffd000a0606#64, 0x000000000618182d#64, 0x000005d000050a06#64, 0x000000000001000c#64, 0x0000000000020a06#64,
  0xffffff7000020206#64, 0x0000000001020023#64, 0x000000680a020023#64, 0x00000000000a0906#64, 0x0000000000161306#64, 0x0000000000001206#64,
  0x00000000000a1420#64, 0x00000008000a1520#64, 0x00000010000a1720#64, 0x0011000000001608#64, 0x0000000100000806#64, 0x0000002000161806#64,
  0x0000001c00000010#64, 0x0000000500080519#64, 0x0000000005161806#64, 0x0000000000181920#64, 0x000000401408003a#64, 0x0000001000090620#64,
  0x000001040619003a#64, 0x0000001800180720#64, 0x0000001c0007001b#64, 0x0000000800180520#64, 0x0000000100050538#64, 0x0000000100080819#64,
  0x0000000005080806#64, 0x0000004000090906#64, 0xffffffcc00000010#64, 0x0000076800000110#64, 0x0000000100000606#64, 0x000000240608000a#64,
  0x0000078400000110#64, 0x0000000c00000010#64, 0x000000cc1519003a#64, 0x000004e000000110#64, 0x0000053000000110#64, 0xffffffff00190a06#64,
  0x000007ac00000110#64, 0xffffffb800000010#64, 0xfffffec800000010#64, 0x000000780b130023#64, 0x0000000200000806#64, 0x0000000200001b06#64,
  0x0000000c1b08001b#64, 0x00000001001b1b19#64, 0x0000004000090906#64, 0x0000000500080519#64, 0x0000000005160506#64, 0x0000000000051920#64,
  0x000005f400000110#64, 0x000000880011001b#64, 0x0000000100080806#64, 0x0000000100140519#64, 0xffffffd805080036#64, 0xfffffeac00000010#64,
  0x0000000200000806#64, 0x0000000200001b06#64, 0x0000000c1b08001b#64, 0x00000001001b1b19#64, 0x0000004000090906#64, 0x000003f800000110#64,
  0x0000000500080519#64, 0x0000000005131f06#64, 0x00000018001f0720#64, 0x0000001800001c06#64, 0x000000001c071c3c#64, 0x000000001c0d1c06#64,
  0x00000000001c0e20#64, 0x00000008001c0f20#64, 0x000000000e1f0023#64, 0x000000080f1f0023#64, 0x00000010001f0023#64, 0x0000001c1408003a#64,
  0x0000000600080519#64, 0x0000000005130506#64, 0x00000010001c062a#64, 0x0000001806050023#64, 0x00000012001c062a#64, 0x0000003806050023#64,
  0x0000000100080806#64, 0x0000000100140519#64, 0xffffffa005080036#64, 0x0000000100000a06#64, 0x0000034800000010#64, 0xfffffe2400000010#64,
  0x0000000100000806#64, 0x000000101408003a#64, 0x0000000100080819#64, 0x0000004000090906#64, 0xfffffff400000010#64, 0x0000000500080519#64,
  0x0000000005161806#64, 0x0000000000181920#64, 0x000000101519003a#64, 0x000003f000000110#64, 0x0000044000000110#64, 0xfffffff400000010#64,
  0x0000000819180023#64, 0x0012800000000508#64, 0x0000000000001a06#64, 0x000000001a050023#64, 0x0000000800050506#64, 0x00000001001a1a06#64,
  0xfffffff4191a0036#64, 0x000001dc00000010#64, 0x0000000500080519#64, 0x0000000005161806#64, 0x0000000000181920#64, 0x0000001000090520#64,
  0x0000006c0519003a#64, 0x0000001800180720#64, 0x000000540007001b#64, 0x0000000800180520#64, 0x0000000600080619#64, 0x0000000006160606#64,
  0x0000000800060720#64, 0x0000002800061c20#64, 0x000000001c071d06#64, 0x000000481d05003a#64, 0x0000000100050a2d#64, 0x0000000100050638#64,
  0x000000080006000a#64, 0x00000000001c0706#64, 0x00000010070a0036#64, 0x0000000100050506#64, 0x0000000805180023#64, 0xffffffb800000010#64,
  0x0000000100080819#64, 0x0000000006080806#64, 0x0000004000090906#64, 0x0000063800000110#64, 0xffffffa400000010#64, 0x000005c800000110#64,
  0x000005ec00000110#64, 0x000003a400000110#64, 0xffffff9400000010#64, 0x0000000819180023#64, 0x0000000600080519#64, 0x0000000005160506#64,
  0x0000000000050520#64, 0x0011800000000608#64, 0x0000000300050519#64, 0x0000000005060506#64, 0x0000000000060023#64, 0x0000000800060606#64,
  0xfffffff805060036#64, 0x000002a000000110#64, 0x0000000000190506#64, 0x0000001800000606#64, 0x000000000619063c#64, 0x00000000060d0606#64,
  0x0011800000001f08#64, 0x0017e00000001e08#64, 0x0000000300190719#64, 0x00000000071e1e06#64, 0x0000002c0005000a#64, 0xffffffe800060606#64,
  0xfffffff8001e1e06#64, 0x0000001000061c2a#64, 0x00000003001c1c19#64, 0x000000001c1f1c06#64, 0x00000000001c1d20#64, 0x000000001d1e0023#64,
  0x00000000051c0023#64, 0xffffffff00050506#64, 0xffffffd800000010#64, 0x0000000000001a06#64, 0x0000006800090620#64, 0x0000000100080519#64,
  0x0000000006050519#64, 0x0000007800090620#64, 0x0000000006050506#64, 0x0000000000051b31#64, 0x000000c8001b000a#64, 0x0000000100000e06#64,
  0x0000039800000110#64, 0xffffffff001b0a06#64, 0x0000000000000b06#64, 0x0000023400000110#64, 0x0000000000171f06#64, 0x0000000100080519#64,
  0x000000081405003a#64, 0x0000005800091f20#64, 0x0000000100050534#64, 0x0000018c00001d10#64, 0x0000007005020023#64, 0x0000007000020720#64,
  0x0000006c0007000a#64, 0x0000001000090520#64, 0x00000064051a000a#64, 0xffffffff001b0a06#64, 0xffffffff00070b06#64, 0x00000010000b0619#64,
  0x00000000060a0634#64, 0x0000008006020023#64, 0x00000003000b0519#64, 0x0012000000000608#64, 0x0000000005060506#64, 0x0000000000050520#64,
  0x000001e000000110#64, 0x00000016000b062a#64, 0x0000007006020023#64, 0xffffffff00050606#64, 0x000000140005001b#64, 0x000001fc00000110#64,
  0x0000008000020c20#64, 0x0000028400000110#64, 0xffffffff00190606#64, 0x0012800000000508#64, 0x00000003001a0719#64, 0x0000000007050506#64,
  0x0000000006050023#64, 0x00000001001a1a06#64, 0xffffff9400000010#64, 0x0000000000000e06#64, 0x000002f800000110#64, 0x0000001000090520#64,
  0x00000018051a000a#64, 0xffffffff001b0a06#64, 0x0000000000000b06#64, 0x0000018c00000110#64, 0x00000016000a1b2a#64, 0xffffff3c00000010#64,
  0x0000033c00000110#64, 0x0000016800000110#64, 0x0000000000171f06#64, 0x000000081408003a#64, 0x0000001800091f20#64, 0x0000000100080538#64,
  0x00000000051f1f3c#64, 0x0000002800090620#64, 0x0000000006080519#64, 0x0000003800090620#64, 0x0000000006050506#64, 0x00000003001f0619#64,
  0x0000000006050606#64, 0x0000000000050023#64, 0x0000000800050506#64, 0xfffffff80506003a#64, 0x0000003000000e06#64, 0x0000003800090f20#64,
  0x0012800000000b08#64, 0x00000003001a0c19#64, 0x000000000c0b0c06#64, 0x000000280c0b003a#64, 0x00000000000b0a20#64, 0x00000008000b0b06#64,
  0x0000001800000506#64, 0x00000000050a053c#64, 0x00000000050d0506#64, 0x000000160005052a#64, 0xffffffe40005001b#64, 0x0000020000000110#64,
  0xffffffdc00000010#64, 0x0000000100080538#64, 0x0000000100080806#64, 0xfffffd580005000a#64, 0xffffffff00080806#64, 0x000000010008082d#64,
  0xffffffc000090906#64, 0x0000000100000506#64, 0xfffffd900508001b#64, 0xfffffb7c00000010#64, 0x0000000100080519#64, 0x0000000006050519#64,
  0x0000007800090620#64, 0x0000000006050506#64, 0x0000000000051b31#64, 0x0000000000000a06#64, 0x00000060001b000a#64, 0xffffffff001b0a06#64,
  0x0000000000000b06#64, 0x000000bc00000110#64, 0x0000005800091f20#64, 0x0000000300000506#64, 0x0000002000001d10#64, 0xffffffff00050b06#64,
  0x000000780b130023#64, 0xffffffff001b0606#64, 0x0000005806130023#64, 0x00000016000a1b2a#64, 0xffffffcc0005000a#64, 0xfffffc7000000010#64,
  0x00000000000a1e20#64, 0x000000001f1e1e38#64, 0x00000003001e1e19#64, 0x0000006800090620#64, 0x0000000006050519#64, 0x0000007800090620#64,
  0x0000000006050506#64, 0x000000001e050506#64, 0x0000000000050531#64, 0x00000000001d000c#64, 0x0000000000020120#64, 0x0000009000020206#64,
  0x000000000001000c#64, 0xfffffe5000020506#64, 0x0000000000000606#64, 0x0000000000020700#64, 0x0000000100020206#64, 0x0000000700060619#64,
  0x0000000007060606#64, 0xfffffff00007002f#64, 0x0000008100061c06#64, 0x0000000f00070738#64, 0x0000000c0007001b#64, 0x00000004001c1c2d#64,
  0x00000007001c1c19#64, 0x000000001c050023#64, 0x0000000800050506#64, 0xffffffcc02050036#64, 0xfffffd8800050206#64, 0x0000100000000308#64,
  0xfffffa1c00000010#64, 0x0000000800090520#64, 0x000000000805053c#64, 0x0000000000090620#64, 0x0000000006050d06#64, 0x000000000001000c#64,
  0x0000004800091c20#64, 0x0000000100081d19#64, 0x000000001c1d1d3c#64, 0x0000004000090620#64, 0x00000000061d1d06#64, 0x0000001800000606#64,
  0x00000000060a0a3c#64, 0x000000000a1d0a06#64, 0x00000000060b0b3c#64, 0x000000000b1d0b06#64, 0x000000001c0b0b06#64, 0x000000000001000c#64,
  0x0000007801020023#64, 0x00000000000a0c20#64, 0x00000008000a0d20#64, 0x0000000000000e06#64, 0x00000000000b0f20#64, 0x00000008000b1020#64,
  0x0000000000001106#64, 0x0000001000080a19#64, 0x0000003000090520#64, 0x00000000050a0a06#64, 0x0000000000120b06#64, 0x0000035800000110#64,
  0x0000039c00000110#64, 0x0000007800020120#64, 0x000000000001000c#64, 0x0000007801020023#64, 0x0000000600080619#64, 0x0000000006130606#64,
  0x0000000000060c20#64, 0x0000000800060d20#64, 0x0000001000060e20#64, 0x0000002000060f20#64, 0x0000002800061020#64, 0x0000003000061120#64,
  0x0000002100190719#64, 0x0000003000090a20#64, 0x00000000070a0a06#64, 0x0000000000120b06#64, 0x000000100017001b#64, 0x0000001000080619#64,
  0x00000000060a0a06#64, 0x0000001000000010#64, 0x0000000014080644#64, 0x0000003000060619#64, 0x00000000060b0b34#64, 0xffffffa000000010#64,
  0x0000000800090520#64, 0x000000000805053c#64, 0x0000000000090620#64, 0x0000000006050d06#64, 0x0000001800000506#64, 0x000000000519053c#64,
  0x00000000050d0506#64, 0x000000000a050023#64, 0x000000080b050023#64, 0x000000100c050023#64, 0x0000000100191906#64, 0x0000000019180023#64,
  0x000000000001000c#64, 0x0000001800001d06#64, 0x000000001d0a053c#64, 0x00000000050d0506#64, 0x0000000000051e20#64, 0x000000001f1e1e38#64,
  0x00000003001e1e19#64, 0x0000002800090620#64, 0x0000000006080619#64, 0x000000000f060606#64, 0x000000001e060606#64, 0x00000001000a0a06#64,
  0x0000000000060720#64, 0x000000040a06001d#64, 0x0000000c0007001b#64, 0x000000000a06001d#64, 0x000000000001000c#64, 0x0000002000071c2d#64,
  0xffffffff001c1c06#64, 0x000000001d1c053c#64, 0x00000000050d0506#64, 0x000000000e0a0a19#64, 0x0000001000051c20#64, 0x000000000a1c1c34#64,
  0x000000101c050023#64, 0x000000000001000c#64, 0x0000007801020023#64, 0xfffffe9000000110#64, 0x0000007800020120#64, 0x0011800000000508#64,
  0x00000003001b0619#64, 0x0000000006050506#64, 0xfffffff800050520#64, 0x0012000000001f08#64, 0x000000000e000e44#64, 0x0000001800001e06#64,
  0x000000380005000a#64, 0xffffffff00050606#64, 0x000000001e06073c#64, 0x00000000070d0706#64, 0x0000001200071c2a#64, 0x00000003001c1c19#64,
  0x000000001c1f1c06#64, 0x000000000e051d38#64, 0x000000001d1c0023#64, 0x0017e00000000508#64, 0x0000000300060619#64, 0x0000000006050506#64,
  0x0000000000050520#64, 0xffffffcc00000010#64, 0x000000000001000c#64, 0x0000007801020023#64, 0xfffffe2c00000110#64, 0x0000007800020120#64,
  0x0000000000001106#64, 0x0013a00000000a08#64, 0x0015c00000000b08#64, 0x0000000300190c19#64, 0x00000100000c000a#64, 0x00000000000a0506#64,
  0x000000000c0a0606#64, 0x000000000d050023#64, 0x00000018000d0d06#64, 0x0000000800050506#64, 0xfffffff406050036#64, 0x0000000800000e06#64,
  0x0000009c0c0e003a#64, 0x0000000000000506#64, 0x000000000e050f06#64, 0x000000080c0f0036#64, 0x00000000000c0f06#64, 0x000000000e0f1006#64,
  0x000000080c100036#64, 0x00000000000c1006#64, 0x00000000050a0606#64, 0x00000000050b1c06#64, 0x0000000000100506#64, 0x00000000100b0d06#64,
  0x000000000f0a0706#64, 0x0000000000070f06#64, 0x00000000100a1006#64, 0x0000000000061d20#64, 0x0000000000071e20#64, 0x000000300f06003a#64,
  0x000000201007003a#64, 0x00000000001d1120#64, 0x00000000001e1f20#64, 0x000000141f110036#64, 0x0000001c1f11001b#64, 0x00000008001d1120#64,
  0x00000008001e1f20#64, 0x00000010111f0036#64, 0x000000001d1c0023#64, 0x0000000800060606#64, 0x0000000c00000010#64, 0x000000001e1c0023#64,
  0x0000000800070706#64, 0x00000008001c1c06#64, 0xffffffbc0d1c0036#64, 0xffffff840c050036#64, 0x00000000000a0506#64, 0x00000000000b0a06#64,
  0x0000000000050b06#64, 0x00000001000e0e19#64, 0xffffff6800000010#64, 0x0000000000001106#64, 0x000000000c0a0c06#64, 0xfffffff8000c0c06#64,
  0x000000380c0a003a#64, 0x00000000000a1d20#64, 0x00000008000a1e20#64, 0x00000008000a0a06#64, 0x00000000001d0520#64, 0x00000000001e0620#64,
  0xffffffe80605001b#64, 0x00000008001d0520#64, 0x00000008001e0620#64, 0xffffffdc0605001b#64, 0x0000000100001106#64, 0x00000016111d0003#64,
  0x00000016111e0003#64, 0xffffffcc00000010#64, 0x000000000001000c#64, 0x0000001000180a20#64, 0x0000001800180b20#64, 0xffffffff000b0b06#64,
  0x0000000800180520#64, 0x0000000100050538#64, 0x000000100005001b#64, 0x00000000000a0606#64, 0x00000000000b0a06#64, 0x0000000000060b06#64,
  0x000000000001000c#64, 0x0000008801020023#64, 0x00000010000b0619#64, 0x00000000060a0634#64, 0x0000008006020023#64, 0xfffffcec00000110#64,
  0x0000000800180520#64, 0x0000000100050538#64, 0x00000000000b0606#64, 0x000000080005001b#64, 0x00000000000a0606#64, 0x000000140006062a#64,
  0x0000001806180023#64, 0xfffffcfc00000110#64, 0x0000008000020c20#64, 0x0000008800020120#64, 0x000000000001000c#64, 0x0000008801020023#64,
  0x000000700a020023#64, 0xfffffca000000110#64, 0x0000000000171f06#64, 0x000000081408003a#64, 0x0000001800091f20#64, 0x0000002000000e06#64,
  0x0000002000090f20#64, 0xfffffd9000000110#64, 0x0000000100080528#64, 0x0000002800090620#64, 0x0000000006050519#64, 0x000000000f050506#64,
  0x000000001e050506#64, 0x0000000000050531#64, 0x0000007000020720#64, 0x000000010008082d#64, 0xffffffc000090906#64, 0x0000000500080619#64,
  0x0000000006161806#64, 0x0000000800180620#64, 0x0000000100060606#64, 0x0000000806180023#64, 0x0000001007180023#64, 0x0000001805180023#64,
  0x0000000000181920#64, 0x0000008800020120#64, 0x000000000001000c#64, 0x0000000100110719#64, 0x000000000e070734#64, 0x0000002800070719#64,
  0x00000000070a0734#64, 0x0000000007030023#64, 0x000000080b030023#64, 0x000000100c030023#64, 0x000000180d030023#64, 0x000000200f030023#64,
  0x0000002810030023#64, 0x0000003000030023#64, 0x0000003800030023#64, 0x0000000000000506#64, 0x0000000000030a06#64, 0x0000004000000b06#64,
  0x0000004000030c06#64, 0x0000000000000013#64, 0x000000000001000c#64, 0x0000008700000706#64, 0x0000004000030a20#64, 0x0000004800030b20#64,
  0x0000005000030620#64, 0x0000000007060642#64, 0x00000008000b0b19#64, 0x00000008000b0b2d#64, 0x0000003800060619#64, 0x00000000060b0b34#64,
  0x0000000000000c06#64, 0x000000000001000c#64, 0x000000000d0a053c#64, 0x000000000d0a063e#64, 0x000000000d0b073c#64, 0x000000000d0b1c3e#64,
  0x000000000d0c1d3c#64, 0x000000000e050506#64, 0x000000000e051e26#64, 0x000000001e060606#64, 0x0000000007060606#64, 0x0000000007061e26#64,
  0x000000000f060606#64, 0x000000000f061f26#64, 0x000000001d1c1c06#64, 0x000000001e1c1c06#64, 0x000000001f1c1c06#64, 0x00000000101c1c06#64,
  0x00000007001c1c19#64, 0x0000003900061d2d#64, 0x000000001d1c1c34#64, 0x0000008700001e06#64, 0x000000001e1c1140#64, 0x000000001e1c1c42#64,
  0x0000000100111106#64, 0x0000000700001f06#64, 0x000000001f111f3c#64, 0x000000001f050506#64, 0x000000001f051f26#64, 0x0000000700060619#64,
  0x000000070006062d#64, 0x000000001f060606#64, 0x0000003900061f2d#64, 0x000000001f1c1c06#64, 0x0000000700060619#64, 0x000000070006062d#64,
  0x000000001e1c1f26#64, 0x000000001f111144#64, 0xffffffff001f1d06#64, 0x000000001e1d1d38#64, 0x000000001d1c1c44#64, 0x000000001f001f44#64,
  0x00000007001f1f38#64, 0x00000039001c1e19#64, 0x000000001e060634#64, 0x00000007001c0c2d#64, 0x000000001f051e26#64, 0x000000001f050a44#64,
  0x000000001e061f26#64, 0x000000001e060b44#64, 0x000000001f0c0c44#64, 0x000000000001000c#64, 0xfffffff000020206#64, 0x0000000001020023#64,
  0x00000000000e1306#64, 0x00000100000e0506#64, 0x00000120050e0023#64, 0x0000002000051406#64, 0x0000300000000608#64, 0x00000010000c0719#64,
  0x0000000007060634#64, 0x0000000100060634#64, 0x0000000800030023#64, 0x0000001000000720#64, 0x0000001007030023#64, 0x0000001800000720#64,
  0x0000001807030023#64, 0x0000002000030023#64, 0x0000002800030023#64, 0x0000003000030023#64, 0x0000003800030023#64, 0x0000400000001208#64,
  0x0000000000120c06#64, 0x0000000000030a06#64, 0x0000004000000b06#64, 0x0000000000000506#64, 0x1000000000000708#64, 0x000000a000120906#64,
  0x0000000006030023#64, 0x0000000000000013#64, 0x0000000007060606#64, 0x00000020000c0c06#64, 0xfffffff0090c0036#64, 0x0000000000000a06#64,
  0x0000000000000b06#64, 0x0000000000000c06#64, 0x0000000100000d06#64, 0x00000020000d0d19#64, 0x0000000000000f06#64, 0x0000000000001006#64,
  0xfffffffc00091506#64, 0x0000000000150e31#64, 0xfffffe9800000110#64, 0x000000001115001d#64, 0xfffffffc00151506#64, 0xfffffff01215003a#64,
  0x000000000a130023#64, 0x000000080b130023#64, 0x000000100c130023#64, 0x0000002000131306#64, 0xffffffbc14130036#64, 0xfffff52c00000010#64,
  0xfffffff000020206#64, 0x0000000001020023#64, 0x0005000000001608#64, 0x0000000000001706#64, 0x0000400000001908#64, 0x0000010000191906#64,
  0x0000000300170538#64, 0x000000140005001b#64, 0x0000000200170c2d#64, 0x0000000000190e06#64, 0xffffff1000000110#64, 0x0000000100001a06#64,
  0x0000000000001806#64, 0x0000074000030023#64, 0x0000074800030023#64, 0x0000000000001b06#64, 0x0000300000001508#64, 0x0000001000170519#64,
  0x0000000005151534#64, 0x00000000001a0a06#64, 0x00000001001a1a06#64, 0x0000000000190b06#64, 0xfffff49800000110#64, 0x0000001c001b0d19#64,
  0x00000000150d0d34#64, 0x0000000000000e06#64, 0x0000000000000f06#64, 0x0000002a00001006#64, 0x0000000000001106#64, 0x0000009000000110#64,
  0x00000004001b0519#64, 0x0000000005030606#64, 0x000006100a060023#64, 0x000006180b060023#64, 0x000000001b0c0519#64, 0x0000000005181834#64,
  0x00000001001b1b06#64, 0x0000001600000506#64, 0xffffffb4051b0036#64, 0x0000001600000a06#64, 0xfffff49400000110#64, 0x0000010000150634#64,
  0x0000002800180719#64, 0x0000000007060634#64, 0x00000000060a0023#64, 0x00000008000a0023#64, 0x0000000000000506#64, 0x0000004000000b06#64,
  0x0000004000030c06#64, 0x0000000000000013#64, 0xfffffd7c00000110#64, 0x0000020000170506#64, 0x0000013800000606#64, 0x0000000806170036#64,
  0x0000006400170506#64, 0x0000000500050519#64, 0x0000000005160506#64, 0x000000000a050023#64, 0x000000080b050023#64, 0x0000000100171706#64,
  0x0000019c00000506#64, 0xffffff2405170036#64, 0x0000000000020120#64, 0x0000001000020206#64, 0xfffff44c00000010#64, 0x0000001c000d052d#64,
  0x0000000c000d062d#64, 0x0000000100060638#64, 0x0000001200060706#64, 0x000000c007050036#64, 0x0000005c0705001b#64, 0x0000100000001c08#64,
  0x0000300000000708#64, 0x0000060000070706#64, 0x0000000000181e06#64, 0x0000000900061d06#64, 0x00000003001e1f38#64, 0x00000029001f1f19#64,
  0x000000001f070023#64, 0x000000100e070023#64, 0x00000610001c1f20#64, 0x000000281f070023#64, 0x00000618001c1f20#64, 0x000000301f070023#64,
  0x00000620001c1f20#64, 0x000000381f070023#64, 0x00000628001c1f20#64, 0x000000401f070023#64, 0x00000002001e1e2d#64, 0x00000020001c1c06#64,
  0x0000004800070706#64, 0xffffffff001d1d06#64, 0xffffffc0001d001b#64, 0x000000a80010000a#64, 0x0000000100051119#64, 0x0000000005111106#64,
  0x0000002200111106#64, 0x000000000f111144#64, 0x0000009800001f10#64, 0x0000000900061f06#64, 0x000000001f110a42#64, 0x0000004800000f06#64,
  0x000000000f0a0a3c#64, 0x000000000f1f0f3c#64, 0x0000300000001108#64, 0x0000060800111106#64, 0x00000000110a0a06#64, 0xfffffff8000a0620#64,
  0x00000028001e1f19#64, 0x000000001f061f34#64, 0x000000000d1f1f34#64, 0x0000009000000610#64, 0x00000008110a001b#64, 0x000000000f0a0a06#64,
  0xffffffb8000a0a06#64, 0xffffffe00010001b#64, 0x0000004000000010#64, 0x000000480010000a#64, 0x000000080e030023#64, 0x0000002000030023#64,
  0x0000002800030023#64, 0x0000003000030023#64, 0x0000003800030023#64, 0x0000003400001f10#64, 0x0000000000030a06#64, 0x0000000c000f001b#64,
  0x000000080011000a#64, 0x0000008f00000e06#64, 0x00000028001e1f19#64, 0x000000000d1f1f34#64, 0x0000004400000610#64, 0xfffffff40010001b#64,
  0x00000000001c0a06#64, 0x00000000001d0b06#64, 0x00000000001e0c06#64, 0x000000000001000c#64, 0x00000000000a1c06#64, 0x00000000000b1d06#64,
  0x00000000000c1e06#64, 0x00000021000f0719#64, 0x00000000070d0d34#64, 0x0000000000000506#64, 0x0000004000000b06#64, 0x0000004000030c06#64,
  0x0000008700000e06#64, 0x0000001b000b0719#64, 0x00000000001f000c#64, 0x000000001f0a0023#64, 0x000000101c0a0023#64, 0x000000181d0a0023#64,
  0x0000000000000013#64, 0x00000000000c1c20#64, 0x00000008000c1d20#64, 0x00000010000c1f20#64, 0x000000000e1f1f42#64, 0x0000008700000e06#64,
  0x00000007001d1d19#64, 0x00000007001d1d2d#64, 0x00000039001f1e19#64, 0x000000001e1d1d34#64, 0x00000007001f1e2d#64, 0x00000000070d0d06#64,
  0xffffffff00101006#64, 0x000000000006000c#64
]

end YukonR50.NormalizerModel

end R50Bundle_NormalizerData


section R50Bundle_NormalizerFacts00

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_000 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02000#64, 0xe03000#64, 0xe04000#64⟩ =
    some ((normalizedValues.drop 0).take 8, ⟨0xe02008#64, 0xe0300e#64, 0xe0400a#64⟩) := by
  decide +kernel
#print axioms chunk_000

theorem chunk_008 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02008#64, 0xe0300e#64, 0xe0400a#64⟩ =
    some ((normalizedValues.drop 8).take 8, ⟨0xe02010#64, 0xe0301c#64, 0xe04016#64⟩) := by
  decide +kernel
#print axioms chunk_008

theorem chunk_016 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02010#64, 0xe0301c#64, 0xe04016#64⟩ =
    some ((normalizedValues.drop 16).take 8, ⟨0xe02018#64, 0xe0302b#64, 0xe0401f#64⟩) := by
  decide +kernel
#print axioms chunk_016

theorem chunk_024 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02018#64, 0xe0302b#64, 0xe0401f#64⟩ =
    some ((normalizedValues.drop 24).take 8, ⟨0xe02020#64, 0xe03038#64, 0xe04027#64⟩) := by
  decide +kernel
#print axioms chunk_024

theorem chunk_032 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02020#64, 0xe03038#64, 0xe04027#64⟩ =
    some ((normalizedValues.drop 32).take 8, ⟨0xe02028#64, 0xe03046#64, 0xe04031#64⟩) := by
  decide +kernel
#print axioms chunk_032

theorem chunk_040 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02028#64, 0xe03046#64, 0xe04031#64⟩ =
    some ((normalizedValues.drop 40).take 8, ⟨0xe02030#64, 0xe03055#64, 0xe0403a#64⟩) := by
  decide +kernel
#print axioms chunk_040

theorem chunk_048 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02030#64, 0xe03055#64, 0xe0403a#64⟩ =
    some ((normalizedValues.drop 48).take 8, ⟨0xe02038#64, 0xe03064#64, 0xe04043#64⟩) := by
  decide +kernel
#print axioms chunk_048

theorem chunk_056 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02038#64, 0xe03064#64, 0xe04043#64⟩ =
    some ((normalizedValues.drop 56).take 8, ⟨0xe02040#64, 0xe03076#64, 0xe0404a#64⟩) := by
  decide +kernel
#print axioms chunk_056

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts00


section R50Bundle_NormalizerFacts01

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_064 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02040#64, 0xe03076#64, 0xe0404a#64⟩ =
    some ((normalizedValues.drop 64).take 8, ⟨0xe02048#64, 0xe03086#64, 0xe04053#64⟩) := by
  decide +kernel
#print axioms chunk_064

theorem chunk_072 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02048#64, 0xe03086#64, 0xe04053#64⟩ =
    some ((normalizedValues.drop 72).take 8, ⟨0xe02050#64, 0xe03094#64, 0xe0405c#64⟩) := by
  decide +kernel
#print axioms chunk_072

theorem chunk_080 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02050#64, 0xe03094#64, 0xe0405c#64⟩ =
    some ((normalizedValues.drop 80).take 8, ⟨0xe02058#64, 0xe030a5#64, 0xe04064#64⟩) := by
  decide +kernel
#print axioms chunk_080

theorem chunk_088 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02058#64, 0xe030a5#64, 0xe04064#64⟩ =
    some ((normalizedValues.drop 88).take 8, ⟨0xe02060#64, 0xe030b4#64, 0xe0406d#64⟩) := by
  decide +kernel
#print axioms chunk_088

theorem chunk_096 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02060#64, 0xe030b4#64, 0xe0406d#64⟩ =
    some ((normalizedValues.drop 96).take 8, ⟨0xe02068#64, 0xe030be#64, 0xe04079#64⟩) := by
  decide +kernel
#print axioms chunk_096

theorem chunk_104 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02068#64, 0xe030be#64, 0xe04079#64⟩ =
    some ((normalizedValues.drop 104).take 8, ⟨0xe02070#64, 0xe030cd#64, 0xe04083#64⟩) := by
  decide +kernel
#print axioms chunk_104

theorem chunk_112 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02070#64, 0xe030cd#64, 0xe04083#64⟩ =
    some ((normalizedValues.drop 112).take 8, ⟨0xe02078#64, 0xe030dc#64, 0xe0408c#64⟩) := by
  decide +kernel
#print axioms chunk_112

theorem chunk_120 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02078#64, 0xe030dc#64, 0xe0408c#64⟩ =
    some ((normalizedValues.drop 120).take 8, ⟨0xe02080#64, 0xe030ec#64, 0xe04095#64⟩) := by
  decide +kernel
#print axioms chunk_120

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts01


section R50Bundle_NormalizerFacts02

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_128 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02080#64, 0xe030ec#64, 0xe04095#64⟩ =
    some ((normalizedValues.drop 128).take 8, ⟨0xe02088#64, 0xe030fe#64, 0xe0409b#64⟩) := by
  decide +kernel
#print axioms chunk_128

theorem chunk_136 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02088#64, 0xe030fe#64, 0xe0409b#64⟩ =
    some ((normalizedValues.drop 136).take 8, ⟨0xe02090#64, 0xe0310f#64, 0xe040a2#64⟩) := by
  decide +kernel
#print axioms chunk_136

theorem chunk_144 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02090#64, 0xe0310f#64, 0xe040a2#64⟩ =
    some ((normalizedValues.drop 144).take 8, ⟨0xe02098#64, 0xe0311d#64, 0xe040ac#64⟩) := by
  decide +kernel
#print axioms chunk_144

theorem chunk_152 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02098#64, 0xe0311d#64, 0xe040ac#64⟩ =
    some ((normalizedValues.drop 152).take 8, ⟨0xe020a0#64, 0xe0312c#64, 0xe040b5#64⟩) := by
  decide +kernel
#print axioms chunk_152

theorem chunk_160 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020a0#64, 0xe0312c#64, 0xe040b5#64⟩ =
    some ((normalizedValues.drop 160).take 8, ⟨0xe020a8#64, 0xe03139#64, 0xe040bf#64⟩) := by
  decide +kernel
#print axioms chunk_160

theorem chunk_168 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020a8#64, 0xe03139#64, 0xe040bf#64⟩ =
    some ((normalizedValues.drop 168).take 8, ⟨0xe020b0#64, 0xe03149#64, 0xe040c7#64⟩) := by
  decide +kernel
#print axioms chunk_168

theorem chunk_176 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020b0#64, 0xe03149#64, 0xe040c7#64⟩ =
    some ((normalizedValues.drop 176).take 8, ⟨0xe020b8#64, 0xe0315b#64, 0xe040cd#64⟩) := by
  decide +kernel
#print axioms chunk_176

theorem chunk_184 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020b8#64, 0xe0315b#64, 0xe040cd#64⟩ =
    some ((normalizedValues.drop 184).take 8, ⟨0xe020c0#64, 0xe0316a#64, 0xe040d5#64⟩) := by
  decide +kernel
#print axioms chunk_184

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts02


section R50Bundle_NormalizerFacts03

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_192 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020c0#64, 0xe0316a#64, 0xe040d5#64⟩ =
    some ((normalizedValues.drop 192).take 8, ⟨0xe020c8#64, 0xe03176#64, 0xe040e1#64⟩) := by
  decide +kernel
#print axioms chunk_192

theorem chunk_200 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020c8#64, 0xe03176#64, 0xe040e1#64⟩ =
    some ((normalizedValues.drop 200).take 8, ⟨0xe020d0#64, 0xe03186#64, 0xe040e8#64⟩) := by
  decide +kernel
#print axioms chunk_200

theorem chunk_208 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020d0#64, 0xe03186#64, 0xe040e8#64⟩ =
    some ((normalizedValues.drop 208).take 8, ⟨0xe020d8#64, 0xe03197#64, 0xe040ef#64⟩) := by
  decide +kernel
#print axioms chunk_208

theorem chunk_216 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020d8#64, 0xe03197#64, 0xe040ef#64⟩ =
    some ((normalizedValues.drop 216).take 8, ⟨0xe020e0#64, 0xe031a6#64, 0xe040f8#64⟩) := by
  decide +kernel
#print axioms chunk_216

theorem chunk_224 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020e0#64, 0xe031a6#64, 0xe040f8#64⟩ =
    some ((normalizedValues.drop 224).take 8, ⟨0xe020e8#64, 0xe031b6#64, 0xe040ff#64⟩) := by
  decide +kernel
#print axioms chunk_224

theorem chunk_232 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020e8#64, 0xe031b6#64, 0xe040ff#64⟩ =
    some ((normalizedValues.drop 232).take 8, ⟨0xe020f0#64, 0xe031c8#64, 0xe04105#64⟩) := by
  decide +kernel
#print axioms chunk_232

theorem chunk_240 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020f0#64, 0xe031c8#64, 0xe04105#64⟩ =
    some ((normalizedValues.drop 240).take 8, ⟨0xe020f8#64, 0xe031d6#64, 0xe0410f#64⟩) := by
  decide +kernel
#print axioms chunk_240

theorem chunk_248 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe020f8#64, 0xe031d6#64, 0xe0410f#64⟩ =
    some ((normalizedValues.drop 248).take 8, ⟨0xe02100#64, 0xe031e5#64, 0xe04118#64⟩) := by
  decide +kernel
#print axioms chunk_248

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts03


section R50Bundle_NormalizerFacts04

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_256 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02100#64, 0xe031e5#64, 0xe04118#64⟩ =
    some ((normalizedValues.drop 256).take 8, ⟨0xe02108#64, 0xe031f6#64, 0xe0411f#64⟩) := by
  decide +kernel
#print axioms chunk_256

theorem chunk_264 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02108#64, 0xe031f6#64, 0xe0411f#64⟩ =
    some ((normalizedValues.drop 264).take 8, ⟨0xe02110#64, 0xe03203#64, 0xe0412a#64⟩) := by
  decide +kernel
#print axioms chunk_264

theorem chunk_272 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02110#64, 0xe03203#64, 0xe0412a#64⟩ =
    some ((normalizedValues.drop 272).take 8, ⟨0xe02118#64, 0xe03212#64, 0xe04132#64⟩) := by
  decide +kernel
#print axioms chunk_272

theorem chunk_280 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02118#64, 0xe03212#64, 0xe04132#64⟩ =
    some ((normalizedValues.drop 280).take 8, ⟨0xe02120#64, 0xe0321f#64, 0xe0413c#64⟩) := by
  decide +kernel
#print axioms chunk_280

theorem chunk_288 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02120#64, 0xe0321f#64, 0xe0413c#64⟩ =
    some ((normalizedValues.drop 288).take 8, ⟨0xe02128#64, 0xe0322e#64, 0xe04145#64⟩) := by
  decide +kernel
#print axioms chunk_288

theorem chunk_296 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02128#64, 0xe0322e#64, 0xe04145#64⟩ =
    some ((normalizedValues.drop 296).take 8, ⟨0xe02130#64, 0xe03241#64, 0xe0414a#64⟩) := by
  decide +kernel
#print axioms chunk_296

theorem chunk_304 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02130#64, 0xe03241#64, 0xe0414a#64⟩ =
    some ((normalizedValues.drop 304).take 8, ⟨0xe02138#64, 0xe03251#64, 0xe04152#64⟩) := by
  decide +kernel
#print axioms chunk_304

theorem chunk_312 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02138#64, 0xe03251#64, 0xe04152#64⟩ =
    some ((normalizedValues.drop 312).take 8, ⟨0xe02140#64, 0xe03261#64, 0xe04159#64⟩) := by
  decide +kernel
#print axioms chunk_312

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts04


section R50Bundle_NormalizerFacts05

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_320 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02140#64, 0xe03261#64, 0xe04159#64⟩ =
    some ((normalizedValues.drop 320).take 8, ⟨0xe02148#64, 0xe03270#64, 0xe04164#64⟩) := by
  decide +kernel
#print axioms chunk_320

theorem chunk_328 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02148#64, 0xe03270#64, 0xe04164#64⟩ =
    some ((normalizedValues.drop 328).take 8, ⟨0xe02150#64, 0xe03282#64, 0xe0416a#64⟩) := by
  decide +kernel
#print axioms chunk_328

theorem chunk_336 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02150#64, 0xe03282#64, 0xe0416a#64⟩ =
    some ((normalizedValues.drop 336).take 8, ⟨0xe02158#64, 0xe03290#64, 0xe04172#64⟩) := by
  decide +kernel
#print axioms chunk_336

theorem chunk_344 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02158#64, 0xe03290#64, 0xe04172#64⟩ =
    some ((normalizedValues.drop 344).take 8, ⟨0xe02160#64, 0xe032a0#64, 0xe0417a#64⟩) := by
  decide +kernel
#print axioms chunk_344

theorem chunk_352 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02160#64, 0xe032a0#64, 0xe0417a#64⟩ =
    some ((normalizedValues.drop 352).take 8, ⟨0xe02168#64, 0xe032b3#64, 0xe04180#64⟩) := by
  decide +kernel
#print axioms chunk_352

theorem chunk_360 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02168#64, 0xe032b3#64, 0xe04180#64⟩ =
    some ((normalizedValues.drop 360).take 8, ⟨0xe02170#64, 0xe032c4#64, 0xe04188#64⟩) := by
  decide +kernel
#print axioms chunk_360

theorem chunk_368 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02170#64, 0xe032c4#64, 0xe04188#64⟩ =
    some ((normalizedValues.drop 368).take 8, ⟨0xe02178#64, 0xe032d4#64, 0xe04191#64⟩) := by
  decide +kernel
#print axioms chunk_368

theorem chunk_376 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02178#64, 0xe032d4#64, 0xe04191#64⟩ =
    some ((normalizedValues.drop 376).take 8, ⟨0xe02180#64, 0xe032e4#64, 0xe04199#64⟩) := by
  decide +kernel
#print axioms chunk_376

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts05


section R50Bundle_NormalizerFacts06

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_384 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02180#64, 0xe032e4#64, 0xe04199#64⟩ =
    some ((normalizedValues.drop 384).take 8, ⟨0xe02188#64, 0xe032f8#64, 0xe0419d#64⟩) := by
  decide +kernel
#print axioms chunk_384

theorem chunk_392 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02188#64, 0xe032f8#64, 0xe0419d#64⟩ =
    some ((normalizedValues.drop 392).take 8, ⟨0xe02190#64, 0xe0330b#64, 0xe041a2#64⟩) := by
  decide +kernel
#print axioms chunk_392

theorem chunk_400 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02190#64, 0xe0330b#64, 0xe041a2#64⟩ =
    some ((normalizedValues.drop 400).take 8, ⟨0xe02198#64, 0xe0331b#64, 0xe041aa#64⟩) := by
  decide +kernel
#print axioms chunk_400

theorem chunk_408 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02198#64, 0xe0331b#64, 0xe041aa#64⟩ =
    some ((normalizedValues.drop 408).take 8, ⟨0xe021a0#64, 0xe0332b#64, 0xe041b2#64⟩) := by
  decide +kernel
#print axioms chunk_408

theorem chunk_416 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021a0#64, 0xe0332b#64, 0xe041b2#64⟩ =
    some ((normalizedValues.drop 416).take 8, ⟨0xe021a8#64, 0xe0333c#64, 0xe041b9#64⟩) := by
  decide +kernel
#print axioms chunk_416

theorem chunk_424 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021a8#64, 0xe0333c#64, 0xe041b9#64⟩ =
    some ((normalizedValues.drop 424).take 8, ⟨0xe021b0#64, 0xe0334d#64, 0xe041be#64⟩) := by
  decide +kernel
#print axioms chunk_424

theorem chunk_432 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021b0#64, 0xe0334d#64, 0xe041be#64⟩ =
    some ((normalizedValues.drop 432).take 8, ⟨0xe021b8#64, 0xe03361#64, 0xe041c2#64⟩) := by
  decide +kernel
#print axioms chunk_432

theorem chunk_440 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021b8#64, 0xe03361#64, 0xe041c2#64⟩ =
    some ((normalizedValues.drop 440).take 8, ⟨0xe021c0#64, 0xe03373#64, 0xe041c8#64⟩) := by
  decide +kernel
#print axioms chunk_440

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts06


section R50Bundle_NormalizerFacts07

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_448 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021c0#64, 0xe03373#64, 0xe041c8#64⟩ =
    some ((normalizedValues.drop 448).take 8, ⟨0xe021c8#64, 0xe03387#64, 0xe041cc#64⟩) := by
  decide +kernel
#print axioms chunk_448

theorem chunk_456 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021c8#64, 0xe03387#64, 0xe041cc#64⟩ =
    some ((normalizedValues.drop 456).take 8, ⟨0xe021d0#64, 0xe03398#64, 0xe041d3#64⟩) := by
  decide +kernel
#print axioms chunk_456

theorem chunk_464 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021d0#64, 0xe03398#64, 0xe041d3#64⟩ =
    some ((normalizedValues.drop 464).take 8, ⟨0xe021d8#64, 0xe033aa#64, 0xe041d9#64⟩) := by
  decide +kernel
#print axioms chunk_464

theorem chunk_472 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021d8#64, 0xe033aa#64, 0xe041d9#64⟩ =
    some ((normalizedValues.drop 472).take 8, ⟨0xe021e0#64, 0xe033ba#64, 0xe041e1#64⟩) := by
  decide +kernel
#print axioms chunk_472

theorem chunk_480 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021e0#64, 0xe033ba#64, 0xe041e1#64⟩ =
    some ((normalizedValues.drop 480).take 8, ⟨0xe021e8#64, 0xe033ce#64, 0xe041e5#64⟩) := by
  decide +kernel
#print axioms chunk_480

theorem chunk_488 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021e8#64, 0xe033ce#64, 0xe041e5#64⟩ =
    some ((normalizedValues.drop 488).take 8, ⟨0xe021f0#64, 0xe033dd#64, 0xe041ed#64⟩) := by
  decide +kernel
#print axioms chunk_488

theorem chunk_496 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021f0#64, 0xe033dd#64, 0xe041ed#64⟩ =
    some ((normalizedValues.drop 496).take 8, ⟨0xe021f8#64, 0xe033ea#64, 0xe041f9#64⟩) := by
  decide +kernel
#print axioms chunk_496

theorem chunk_504 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe021f8#64, 0xe033ea#64, 0xe041f9#64⟩ =
    some ((normalizedValues.drop 504).take 8, ⟨0xe02200#64, 0xe033fb#64, 0xe04200#64⟩) := by
  decide +kernel
#print axioms chunk_504

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts07


section R50Bundle_NormalizerFacts08

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_512 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02200#64, 0xe033fb#64, 0xe04200#64⟩ =
    some ((normalizedValues.drop 512).take 8, ⟨0xe02208#64, 0xe0340f#64, 0xe04204#64⟩) := by
  decide +kernel
#print axioms chunk_512

theorem chunk_520 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02208#64, 0xe0340f#64, 0xe04204#64⟩ =
    some ((normalizedValues.drop 520).take 8, ⟨0xe02210#64, 0xe03422#64, 0xe04209#64⟩) := by
  decide +kernel
#print axioms chunk_520

theorem chunk_528 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02210#64, 0xe03422#64, 0xe04209#64⟩ =
    some ((normalizedValues.drop 528).take 8, ⟨0xe02218#64, 0xe03432#64, 0xe04211#64⟩) := by
  decide +kernel
#print axioms chunk_528

theorem chunk_536 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02218#64, 0xe03432#64, 0xe04211#64⟩ =
    some ((normalizedValues.drop 536).take 8, ⟨0xe02220#64, 0xe03441#64, 0xe04219#64⟩) := by
  decide +kernel
#print axioms chunk_536

theorem chunk_544 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02220#64, 0xe03441#64, 0xe04219#64⟩ =
    some ((normalizedValues.drop 544).take 8, ⟨0xe02228#64, 0xe03451#64, 0xe04220#64⟩) := by
  decide +kernel
#print axioms chunk_544

theorem chunk_552 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02228#64, 0xe03451#64, 0xe04220#64⟩ =
    some ((normalizedValues.drop 552).take 8, ⟨0xe02230#64, 0xe03461#64, 0xe04228#64⟩) := by
  decide +kernel
#print axioms chunk_552

theorem chunk_560 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02230#64, 0xe03461#64, 0xe04228#64⟩ =
    some ((normalizedValues.drop 560).take 8, ⟨0xe02238#64, 0xe03470#64, 0xe04230#64⟩) := by
  decide +kernel
#print axioms chunk_560

theorem chunk_568 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02238#64, 0xe03470#64, 0xe04230#64⟩ =
    some ((normalizedValues.drop 568).take 8, ⟨0xe02240#64, 0xe03480#64, 0xe04238#64⟩) := by
  decide +kernel
#print axioms chunk_568

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts08


section R50Bundle_NormalizerFacts09

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_576 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02240#64, 0xe03480#64, 0xe04238#64⟩ =
    some ((normalizedValues.drop 576).take 8, ⟨0xe02248#64, 0xe03490#64, 0xe04240#64⟩) := by
  decide +kernel
#print axioms chunk_576

theorem chunk_584 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02248#64, 0xe03490#64, 0xe04240#64⟩ =
    some ((normalizedValues.drop 584).take 8, ⟨0xe02250#64, 0xe0349f#64, 0xe04249#64⟩) := by
  decide +kernel
#print axioms chunk_584

theorem chunk_592 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02250#64, 0xe0349f#64, 0xe04249#64⟩ =
    some ((normalizedValues.drop 592).take 8, ⟨0xe02258#64, 0xe034ae#64, 0xe04252#64⟩) := by
  decide +kernel
#print axioms chunk_592

theorem chunk_600 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02258#64, 0xe034ae#64, 0xe04252#64⟩ =
    some ((normalizedValues.drop 600).take 8, ⟨0xe02260#64, 0xe034c0#64, 0xe04258#64⟩) := by
  decide +kernel
#print axioms chunk_600

theorem chunk_608 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02260#64, 0xe034c0#64, 0xe04258#64⟩ =
    some ((normalizedValues.drop 608).take 8, ⟨0xe02268#64, 0xe034d1#64, 0xe0425f#64⟩) := by
  decide +kernel
#print axioms chunk_608

theorem chunk_616 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02268#64, 0xe034d1#64, 0xe0425f#64⟩ =
    some ((normalizedValues.drop 616).take 8, ⟨0xe02270#64, 0xe034e2#64, 0xe04266#64⟩) := by
  decide +kernel
#print axioms chunk_616

theorem chunk_624 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02270#64, 0xe034e2#64, 0xe04266#64⟩ =
    some ((normalizedValues.drop 624).take 8, ⟨0xe02278#64, 0xe034f3#64, 0xe0426d#64⟩) := by
  decide +kernel
#print axioms chunk_624

theorem chunk_632 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02278#64, 0xe034f3#64, 0xe0426d#64⟩ =
    some ((normalizedValues.drop 632).take 8, ⟨0xe02280#64, 0xe03501#64, 0xe04277#64⟩) := by
  decide +kernel
#print axioms chunk_632

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts09


section R50Bundle_NormalizerFacts10

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_640 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02280#64, 0xe03501#64, 0xe04277#64⟩ =
    some ((normalizedValues.drop 640).take 8, ⟨0xe02288#64, 0xe03513#64, 0xe0427d#64⟩) := by
  decide +kernel
#print axioms chunk_640

theorem chunk_648 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02288#64, 0xe03513#64, 0xe0427d#64⟩ =
    some ((normalizedValues.drop 648).take 8, ⟨0xe02290#64, 0xe03529#64, 0xe0427f#64⟩) := by
  decide +kernel
#print axioms chunk_648

theorem chunk_656 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02290#64, 0xe03529#64, 0xe0427f#64⟩ =
    some ((normalizedValues.drop 656).take 8, ⟨0xe02298#64, 0xe03541#64, 0xe0427f#64⟩) := by
  decide +kernel
#print axioms chunk_656

theorem chunk_664 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02298#64, 0xe03541#64, 0xe0427f#64⟩ =
    some ((normalizedValues.drop 664).take 8, ⟨0xe022a0#64, 0xe03556#64, 0xe04283#64⟩) := by
  decide +kernel
#print axioms chunk_664

theorem chunk_672 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022a0#64, 0xe03556#64, 0xe04283#64⟩ =
    some ((normalizedValues.drop 672).take 8, ⟨0xe022a8#64, 0xe0356a#64, 0xe04287#64⟩) := by
  decide +kernel
#print axioms chunk_672

theorem chunk_680 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022a8#64, 0xe0356a#64, 0xe04287#64⟩ =
    some ((normalizedValues.drop 680).take 8, ⟨0xe022b0#64, 0xe0357e#64, 0xe0428b#64⟩) := by
  decide +kernel
#print axioms chunk_680

theorem chunk_688 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022b0#64, 0xe0357e#64, 0xe0428b#64⟩ =
    some ((normalizedValues.drop 688).take 8, ⟨0xe022b8#64, 0xe03593#64, 0xe0428e#64⟩) := by
  decide +kernel
#print axioms chunk_688

theorem chunk_696 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022b8#64, 0xe03593#64, 0xe0428e#64⟩ =
    some ((normalizedValues.drop 696).take 8, ⟨0xe022c0#64, 0xe035a6#64, 0xe04294#64⟩) := by
  decide +kernel
#print axioms chunk_696

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts10


section R50Bundle_NormalizerFacts11

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_704 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022c0#64, 0xe035a6#64, 0xe04294#64⟩ =
    some ((normalizedValues.drop 704).take 8, ⟨0xe022c8#64, 0xe035b6#64, 0xe0429b#64⟩) := by
  decide +kernel
#print axioms chunk_704

theorem chunk_712 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022c8#64, 0xe035b6#64, 0xe0429b#64⟩ =
    some ((normalizedValues.drop 712).take 8, ⟨0xe022d0#64, 0xe035c5#64, 0xe042a3#64⟩) := by
  decide +kernel
#print axioms chunk_712

theorem chunk_720 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022d0#64, 0xe035c5#64, 0xe042a3#64⟩ =
    some ((normalizedValues.drop 720).take 8, ⟨0xe022d8#64, 0xe035d2#64, 0xe042ae#64⟩) := by
  decide +kernel
#print axioms chunk_720

theorem chunk_728 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022d8#64, 0xe035d2#64, 0xe042ae#64⟩ =
    some ((normalizedValues.drop 728).take 8, ⟨0xe022e0#64, 0xe035e3#64, 0xe042b5#64⟩) := by
  decide +kernel
#print axioms chunk_728

theorem chunk_736 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022e0#64, 0xe035e3#64, 0xe042b5#64⟩ =
    some ((normalizedValues.drop 736).take 8, ⟨0xe022e8#64, 0xe035f2#64, 0xe042be#64⟩) := by
  decide +kernel
#print axioms chunk_736

theorem chunk_744 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022e8#64, 0xe035f2#64, 0xe042be#64⟩ =
    some ((normalizedValues.drop 744).take 8, ⟨0xe022f0#64, 0xe03601#64, 0xe042c7#64⟩) := by
  decide +kernel
#print axioms chunk_744

theorem chunk_752 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022f0#64, 0xe03601#64, 0xe042c7#64⟩ =
    some ((normalizedValues.drop 752).take 8, ⟨0xe022f8#64, 0xe0360f#64, 0xe042d1#64⟩) := by
  decide +kernel
#print axioms chunk_752

theorem chunk_760 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe022f8#64, 0xe0360f#64, 0xe042d1#64⟩ =
    some ((normalizedValues.drop 760).take 8, ⟨0xe02300#64, 0xe0361d#64, 0xe042db#64⟩) := by
  decide +kernel
#print axioms chunk_760

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts11


section R50Bundle_NormalizerFacts12

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_768 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02300#64, 0xe0361d#64, 0xe042db#64⟩ =
    some ((normalizedValues.drop 768).take 8, ⟨0xe02308#64, 0xe0362e#64, 0xe042e2#64⟩) := by
  decide +kernel
#print axioms chunk_768

theorem chunk_776 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02308#64, 0xe0362e#64, 0xe042e2#64⟩ =
    some ((normalizedValues.drop 776).take 8, ⟨0xe02310#64, 0xe0363e#64, 0xe042eb#64⟩) := by
  decide +kernel
#print axioms chunk_776

theorem chunk_784 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02310#64, 0xe0363e#64, 0xe042eb#64⟩ =
    some ((normalizedValues.drop 784).take 8, ⟨0xe02318#64, 0xe0364f#64, 0xe042f3#64⟩) := by
  decide +kernel
#print axioms chunk_784

theorem chunk_792 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02318#64, 0xe0364f#64, 0xe042f3#64⟩ =
    some ((normalizedValues.drop 792).take 8, ⟨0xe02320#64, 0xe0365e#64, 0xe042fb#64⟩) := by
  decide +kernel
#print axioms chunk_792

theorem chunk_800 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02320#64, 0xe0365e#64, 0xe042fb#64⟩ =
    some ((normalizedValues.drop 800).take 8, ⟨0xe02328#64, 0xe0366e#64, 0xe04306#64⟩) := by
  decide +kernel
#print axioms chunk_800

theorem chunk_808 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02328#64, 0xe0366e#64, 0xe04306#64⟩ =
    some ((normalizedValues.drop 808).take 8, ⟨0xe02330#64, 0xe0367d#64, 0xe04310#64⟩) := by
  decide +kernel
#print axioms chunk_808

theorem chunk_816 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02330#64, 0xe0367d#64, 0xe04310#64⟩ =
    some ((normalizedValues.drop 816).take 8, ⟨0xe02338#64, 0xe0368b#64, 0xe04319#64⟩) := by
  decide +kernel
#print axioms chunk_816

theorem chunk_824 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02338#64, 0xe0368b#64, 0xe04319#64⟩ =
    some ((normalizedValues.drop 824).take 8, ⟨0xe02340#64, 0xe0369b#64, 0xe04322#64⟩) := by
  decide +kernel
#print axioms chunk_824

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts12


section R50Bundle_NormalizerFacts13

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_832 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02340#64, 0xe0369b#64, 0xe04322#64⟩ =
    some ((normalizedValues.drop 832).take 8, ⟨0xe02348#64, 0xe036ab#64, 0xe0432d#64⟩) := by
  decide +kernel
#print axioms chunk_832

theorem chunk_840 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02348#64, 0xe036ab#64, 0xe0432d#64⟩ =
    some ((normalizedValues.drop 840).take 8, ⟨0xe02350#64, 0xe036bd#64, 0xe04334#64⟩) := by
  decide +kernel
#print axioms chunk_840

theorem chunk_848 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02350#64, 0xe036bd#64, 0xe04334#64⟩ =
    some ((normalizedValues.drop 848).take 8, ⟨0xe02358#64, 0xe036ce#64, 0xe0433b#64⟩) := by
  decide +kernel
#print axioms chunk_848

theorem chunk_856 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02358#64, 0xe036ce#64, 0xe0433b#64⟩ =
    some ((normalizedValues.drop 856).take 8, ⟨0xe02360#64, 0xe036e1#64, 0xe0433f#64⟩) := by
  decide +kernel
#print axioms chunk_856

theorem chunk_864 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02360#64, 0xe036e1#64, 0xe0433f#64⟩ =
    some ((normalizedValues.drop 864).take 8, ⟨0xe02368#64, 0xe036f0#64, 0xe04348#64⟩) := by
  decide +kernel
#print axioms chunk_864

theorem chunk_872 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02368#64, 0xe036f0#64, 0xe04348#64⟩ =
    some ((normalizedValues.drop 872).take 8, ⟨0xe02370#64, 0xe03700#64, 0xe04350#64⟩) := by
  decide +kernel
#print axioms chunk_872

theorem chunk_880 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02370#64, 0xe03700#64, 0xe04350#64⟩ =
    some ((normalizedValues.drop 880).take 8, ⟨0xe02378#64, 0xe0370f#64, 0xe04358#64⟩) := by
  decide +kernel
#print axioms chunk_880

theorem chunk_888 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02378#64, 0xe0370f#64, 0xe04358#64⟩ =
    some ((normalizedValues.drop 888).take 8, ⟨0xe02380#64, 0xe03720#64, 0xe04362#64⟩) := by
  decide +kernel
#print axioms chunk_888

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts13


section R50Bundle_NormalizerFacts14

/-! Independent kernel checks of at most eight records per declaration. -/
namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chunk_896 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02380#64, 0xe03720#64, 0xe04362#64⟩ =
    some ((normalizedValues.drop 896).take 8, ⟨0xe02388#64, 0xe0372e#64, 0xe04369#64⟩) := by
  decide +kernel
#print axioms chunk_896

theorem chunk_904 : decode sourceScope sourceRead descriptorBase 8 ⟨0xe02388#64, 0xe0372e#64, 0xe04369#64⟩ =
    some ((normalizedValues.drop 904).take 8, ⟨0xe02390#64, 0xe03741#64, 0xe0436f#64⟩) := by
  decide +kernel
#print axioms chunk_904

theorem chunk_912 : decode sourceScope sourceRead descriptorBase 2 ⟨0xe02390#64, 0xe03741#64, 0xe0436f#64⟩ =
    some ((normalizedValues.drop 912).take 2, ⟨0xe02392#64, 0xe03745#64, 0xe04371#64⟩) := by
  decide +kernel
#print axioms chunk_912

end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts14


section R50Bundle_NormalizerValues

namespace YukonR50.NormalizerModel
open ShrincsGolfCandidate.R50.SemanticVm
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem normalized_values_exact : normalizedValues = YukonR50.Records.records.map recordWord := by
  decide +kernel
#print axioms normalized_values_exact

theorem normalized_values_length : normalizedValues.length = 914 := by
  rw [normalized_values_exact, List.length_map, records_length]
#print axioms normalized_values_length
end YukonR50.NormalizerModel

end R50Bundle_NormalizerValues


section R50Bundle_NormalizerFacts

namespace YukonR50.NormalizerModel
set_option maxRecDepth 16384

theorem take_append_slice {α : Type} (xs : List α) (m n : Nat) : xs.take m ++ (xs.drop m).take n = xs.take (m+n) := by
  induction m generalizing xs with
  | zero => simp
  | succ m ih =>
      cases xs with
      | nil => simp
      | cons x xs => simpa [Nat.succ_add] using congrArg (List.cons x) (ih xs)
#print axioms take_append_slice

theorem prefix_008 : decode sourceScope sourceRead descriptorBase 8 initialCursor =
    some (normalizedValues.take 8, ⟨0xe02008#64, 0xe0300e#64, 0xe0400a#64⟩) := by
  simpa only [List.drop_zero, initialCursor] using chunk_000

theorem prefix_016 : decode sourceScope sourceRead descriptorBase 16 initialCursor =
    some (normalizedValues.take 16, ⟨0xe02010#64, 0xe0301c#64, 0xe04016#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 8 8 initialCursor
    (normalizedValues.take 8) ⟨0xe02008#64, 0xe0300e#64, 0xe0400a#64⟩ ((normalizedValues.drop 8).take 8)
    ⟨0xe02010#64, 0xe0301c#64, 0xe04016#64⟩ prefix_008 chunk_008
  simpa only [take_append_slice] using h

theorem prefix_024 : decode sourceScope sourceRead descriptorBase 24 initialCursor =
    some (normalizedValues.take 24, ⟨0xe02018#64, 0xe0302b#64, 0xe0401f#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 16 8 initialCursor
    (normalizedValues.take 16) ⟨0xe02010#64, 0xe0301c#64, 0xe04016#64⟩ ((normalizedValues.drop 16).take 8)
    ⟨0xe02018#64, 0xe0302b#64, 0xe0401f#64⟩ prefix_016 chunk_016
  simpa only [take_append_slice] using h

theorem prefix_032 : decode sourceScope sourceRead descriptorBase 32 initialCursor =
    some (normalizedValues.take 32, ⟨0xe02020#64, 0xe03038#64, 0xe04027#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 24 8 initialCursor
    (normalizedValues.take 24) ⟨0xe02018#64, 0xe0302b#64, 0xe0401f#64⟩ ((normalizedValues.drop 24).take 8)
    ⟨0xe02020#64, 0xe03038#64, 0xe04027#64⟩ prefix_024 chunk_024
  simpa only [take_append_slice] using h

theorem prefix_040 : decode sourceScope sourceRead descriptorBase 40 initialCursor =
    some (normalizedValues.take 40, ⟨0xe02028#64, 0xe03046#64, 0xe04031#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 32 8 initialCursor
    (normalizedValues.take 32) ⟨0xe02020#64, 0xe03038#64, 0xe04027#64⟩ ((normalizedValues.drop 32).take 8)
    ⟨0xe02028#64, 0xe03046#64, 0xe04031#64⟩ prefix_032 chunk_032
  simpa only [take_append_slice] using h

theorem prefix_048 : decode sourceScope sourceRead descriptorBase 48 initialCursor =
    some (normalizedValues.take 48, ⟨0xe02030#64, 0xe03055#64, 0xe0403a#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 40 8 initialCursor
    (normalizedValues.take 40) ⟨0xe02028#64, 0xe03046#64, 0xe04031#64⟩ ((normalizedValues.drop 40).take 8)
    ⟨0xe02030#64, 0xe03055#64, 0xe0403a#64⟩ prefix_040 chunk_040
  simpa only [take_append_slice] using h

theorem prefix_056 : decode sourceScope sourceRead descriptorBase 56 initialCursor =
    some (normalizedValues.take 56, ⟨0xe02038#64, 0xe03064#64, 0xe04043#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 48 8 initialCursor
    (normalizedValues.take 48) ⟨0xe02030#64, 0xe03055#64, 0xe0403a#64⟩ ((normalizedValues.drop 48).take 8)
    ⟨0xe02038#64, 0xe03064#64, 0xe04043#64⟩ prefix_048 chunk_048
  simpa only [take_append_slice] using h

theorem prefix_064 : decode sourceScope sourceRead descriptorBase 64 initialCursor =
    some (normalizedValues.take 64, ⟨0xe02040#64, 0xe03076#64, 0xe0404a#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 56 8 initialCursor
    (normalizedValues.take 56) ⟨0xe02038#64, 0xe03064#64, 0xe04043#64⟩ ((normalizedValues.drop 56).take 8)
    ⟨0xe02040#64, 0xe03076#64, 0xe0404a#64⟩ prefix_056 chunk_056
  simpa only [take_append_slice] using h

theorem prefix_072 : decode sourceScope sourceRead descriptorBase 72 initialCursor =
    some (normalizedValues.take 72, ⟨0xe02048#64, 0xe03086#64, 0xe04053#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 64 8 initialCursor
    (normalizedValues.take 64) ⟨0xe02040#64, 0xe03076#64, 0xe0404a#64⟩ ((normalizedValues.drop 64).take 8)
    ⟨0xe02048#64, 0xe03086#64, 0xe04053#64⟩ prefix_064 chunk_064
  simpa only [take_append_slice] using h

theorem prefix_080 : decode sourceScope sourceRead descriptorBase 80 initialCursor =
    some (normalizedValues.take 80, ⟨0xe02050#64, 0xe03094#64, 0xe0405c#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 72 8 initialCursor
    (normalizedValues.take 72) ⟨0xe02048#64, 0xe03086#64, 0xe04053#64⟩ ((normalizedValues.drop 72).take 8)
    ⟨0xe02050#64, 0xe03094#64, 0xe0405c#64⟩ prefix_072 chunk_072
  simpa only [take_append_slice] using h

theorem prefix_088 : decode sourceScope sourceRead descriptorBase 88 initialCursor =
    some (normalizedValues.take 88, ⟨0xe02058#64, 0xe030a5#64, 0xe04064#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 80 8 initialCursor
    (normalizedValues.take 80) ⟨0xe02050#64, 0xe03094#64, 0xe0405c#64⟩ ((normalizedValues.drop 80).take 8)
    ⟨0xe02058#64, 0xe030a5#64, 0xe04064#64⟩ prefix_080 chunk_080
  simpa only [take_append_slice] using h

theorem prefix_096 : decode sourceScope sourceRead descriptorBase 96 initialCursor =
    some (normalizedValues.take 96, ⟨0xe02060#64, 0xe030b4#64, 0xe0406d#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 88 8 initialCursor
    (normalizedValues.take 88) ⟨0xe02058#64, 0xe030a5#64, 0xe04064#64⟩ ((normalizedValues.drop 88).take 8)
    ⟨0xe02060#64, 0xe030b4#64, 0xe0406d#64⟩ prefix_088 chunk_088
  simpa only [take_append_slice] using h

theorem prefix_104 : decode sourceScope sourceRead descriptorBase 104 initialCursor =
    some (normalizedValues.take 104, ⟨0xe02068#64, 0xe030be#64, 0xe04079#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 96 8 initialCursor
    (normalizedValues.take 96) ⟨0xe02060#64, 0xe030b4#64, 0xe0406d#64⟩ ((normalizedValues.drop 96).take 8)
    ⟨0xe02068#64, 0xe030be#64, 0xe04079#64⟩ prefix_096 chunk_096
  simpa only [take_append_slice] using h

theorem prefix_112 : decode sourceScope sourceRead descriptorBase 112 initialCursor =
    some (normalizedValues.take 112, ⟨0xe02070#64, 0xe030cd#64, 0xe04083#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 104 8 initialCursor
    (normalizedValues.take 104) ⟨0xe02068#64, 0xe030be#64, 0xe04079#64⟩ ((normalizedValues.drop 104).take 8)
    ⟨0xe02070#64, 0xe030cd#64, 0xe04083#64⟩ prefix_104 chunk_104
  simpa only [take_append_slice] using h

theorem prefix_120 : decode sourceScope sourceRead descriptorBase 120 initialCursor =
    some (normalizedValues.take 120, ⟨0xe02078#64, 0xe030dc#64, 0xe0408c#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 112 8 initialCursor
    (normalizedValues.take 112) ⟨0xe02070#64, 0xe030cd#64, 0xe04083#64⟩ ((normalizedValues.drop 112).take 8)
    ⟨0xe02078#64, 0xe030dc#64, 0xe0408c#64⟩ prefix_112 chunk_112
  simpa only [take_append_slice] using h

theorem prefix_128 : decode sourceScope sourceRead descriptorBase 128 initialCursor =
    some (normalizedValues.take 128, ⟨0xe02080#64, 0xe030ec#64, 0xe04095#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 120 8 initialCursor
    (normalizedValues.take 120) ⟨0xe02078#64, 0xe030dc#64, 0xe0408c#64⟩ ((normalizedValues.drop 120).take 8)
    ⟨0xe02080#64, 0xe030ec#64, 0xe04095#64⟩ prefix_120 chunk_120
  simpa only [take_append_slice] using h

theorem prefix_136 : decode sourceScope sourceRead descriptorBase 136 initialCursor =
    some (normalizedValues.take 136, ⟨0xe02088#64, 0xe030fe#64, 0xe0409b#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 128 8 initialCursor
    (normalizedValues.take 128) ⟨0xe02080#64, 0xe030ec#64, 0xe04095#64⟩ ((normalizedValues.drop 128).take 8)
    ⟨0xe02088#64, 0xe030fe#64, 0xe0409b#64⟩ prefix_128 chunk_128
  simpa only [take_append_slice] using h

theorem prefix_144 : decode sourceScope sourceRead descriptorBase 144 initialCursor =
    some (normalizedValues.take 144, ⟨0xe02090#64, 0xe0310f#64, 0xe040a2#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 136 8 initialCursor
    (normalizedValues.take 136) ⟨0xe02088#64, 0xe030fe#64, 0xe0409b#64⟩ ((normalizedValues.drop 136).take 8)
    ⟨0xe02090#64, 0xe0310f#64, 0xe040a2#64⟩ prefix_136 chunk_136
  simpa only [take_append_slice] using h

theorem prefix_152 : decode sourceScope sourceRead descriptorBase 152 initialCursor =
    some (normalizedValues.take 152, ⟨0xe02098#64, 0xe0311d#64, 0xe040ac#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 144 8 initialCursor
    (normalizedValues.take 144) ⟨0xe02090#64, 0xe0310f#64, 0xe040a2#64⟩ ((normalizedValues.drop 144).take 8)
    ⟨0xe02098#64, 0xe0311d#64, 0xe040ac#64⟩ prefix_144 chunk_144
  simpa only [take_append_slice] using h

theorem prefix_160 : decode sourceScope sourceRead descriptorBase 160 initialCursor =
    some (normalizedValues.take 160, ⟨0xe020a0#64, 0xe0312c#64, 0xe040b5#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 152 8 initialCursor
    (normalizedValues.take 152) ⟨0xe02098#64, 0xe0311d#64, 0xe040ac#64⟩ ((normalizedValues.drop 152).take 8)
    ⟨0xe020a0#64, 0xe0312c#64, 0xe040b5#64⟩ prefix_152 chunk_152
  simpa only [take_append_slice] using h

theorem prefix_168 : decode sourceScope sourceRead descriptorBase 168 initialCursor =
    some (normalizedValues.take 168, ⟨0xe020a8#64, 0xe03139#64, 0xe040bf#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 160 8 initialCursor
    (normalizedValues.take 160) ⟨0xe020a0#64, 0xe0312c#64, 0xe040b5#64⟩ ((normalizedValues.drop 160).take 8)
    ⟨0xe020a8#64, 0xe03139#64, 0xe040bf#64⟩ prefix_160 chunk_160
  simpa only [take_append_slice] using h

theorem prefix_176 : decode sourceScope sourceRead descriptorBase 176 initialCursor =
    some (normalizedValues.take 176, ⟨0xe020b0#64, 0xe03149#64, 0xe040c7#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 168 8 initialCursor
    (normalizedValues.take 168) ⟨0xe020a8#64, 0xe03139#64, 0xe040bf#64⟩ ((normalizedValues.drop 168).take 8)
    ⟨0xe020b0#64, 0xe03149#64, 0xe040c7#64⟩ prefix_168 chunk_168
  simpa only [take_append_slice] using h

theorem prefix_184 : decode sourceScope sourceRead descriptorBase 184 initialCursor =
    some (normalizedValues.take 184, ⟨0xe020b8#64, 0xe0315b#64, 0xe040cd#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 176 8 initialCursor
    (normalizedValues.take 176) ⟨0xe020b0#64, 0xe03149#64, 0xe040c7#64⟩ ((normalizedValues.drop 176).take 8)
    ⟨0xe020b8#64, 0xe0315b#64, 0xe040cd#64⟩ prefix_176 chunk_176
  simpa only [take_append_slice] using h

theorem prefix_192 : decode sourceScope sourceRead descriptorBase 192 initialCursor =
    some (normalizedValues.take 192, ⟨0xe020c0#64, 0xe0316a#64, 0xe040d5#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 184 8 initialCursor
    (normalizedValues.take 184) ⟨0xe020b8#64, 0xe0315b#64, 0xe040cd#64⟩ ((normalizedValues.drop 184).take 8)
    ⟨0xe020c0#64, 0xe0316a#64, 0xe040d5#64⟩ prefix_184 chunk_184
  simpa only [take_append_slice] using h

theorem prefix_200 : decode sourceScope sourceRead descriptorBase 200 initialCursor =
    some (normalizedValues.take 200, ⟨0xe020c8#64, 0xe03176#64, 0xe040e1#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 192 8 initialCursor
    (normalizedValues.take 192) ⟨0xe020c0#64, 0xe0316a#64, 0xe040d5#64⟩ ((normalizedValues.drop 192).take 8)
    ⟨0xe020c8#64, 0xe03176#64, 0xe040e1#64⟩ prefix_192 chunk_192
  simpa only [take_append_slice] using h

theorem prefix_208 : decode sourceScope sourceRead descriptorBase 208 initialCursor =
    some (normalizedValues.take 208, ⟨0xe020d0#64, 0xe03186#64, 0xe040e8#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 200 8 initialCursor
    (normalizedValues.take 200) ⟨0xe020c8#64, 0xe03176#64, 0xe040e1#64⟩ ((normalizedValues.drop 200).take 8)
    ⟨0xe020d0#64, 0xe03186#64, 0xe040e8#64⟩ prefix_200 chunk_200
  simpa only [take_append_slice] using h

theorem prefix_216 : decode sourceScope sourceRead descriptorBase 216 initialCursor =
    some (normalizedValues.take 216, ⟨0xe020d8#64, 0xe03197#64, 0xe040ef#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 208 8 initialCursor
    (normalizedValues.take 208) ⟨0xe020d0#64, 0xe03186#64, 0xe040e8#64⟩ ((normalizedValues.drop 208).take 8)
    ⟨0xe020d8#64, 0xe03197#64, 0xe040ef#64⟩ prefix_208 chunk_208
  simpa only [take_append_slice] using h

theorem prefix_224 : decode sourceScope sourceRead descriptorBase 224 initialCursor =
    some (normalizedValues.take 224, ⟨0xe020e0#64, 0xe031a6#64, 0xe040f8#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 216 8 initialCursor
    (normalizedValues.take 216) ⟨0xe020d8#64, 0xe03197#64, 0xe040ef#64⟩ ((normalizedValues.drop 216).take 8)
    ⟨0xe020e0#64, 0xe031a6#64, 0xe040f8#64⟩ prefix_216 chunk_216
  simpa only [take_append_slice] using h

theorem prefix_232 : decode sourceScope sourceRead descriptorBase 232 initialCursor =
    some (normalizedValues.take 232, ⟨0xe020e8#64, 0xe031b6#64, 0xe040ff#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 224 8 initialCursor
    (normalizedValues.take 224) ⟨0xe020e0#64, 0xe031a6#64, 0xe040f8#64⟩ ((normalizedValues.drop 224).take 8)
    ⟨0xe020e8#64, 0xe031b6#64, 0xe040ff#64⟩ prefix_224 chunk_224
  simpa only [take_append_slice] using h

theorem prefix_240 : decode sourceScope sourceRead descriptorBase 240 initialCursor =
    some (normalizedValues.take 240, ⟨0xe020f0#64, 0xe031c8#64, 0xe04105#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 232 8 initialCursor
    (normalizedValues.take 232) ⟨0xe020e8#64, 0xe031b6#64, 0xe040ff#64⟩ ((normalizedValues.drop 232).take 8)
    ⟨0xe020f0#64, 0xe031c8#64, 0xe04105#64⟩ prefix_232 chunk_232
  simpa only [take_append_slice] using h

theorem prefix_248 : decode sourceScope sourceRead descriptorBase 248 initialCursor =
    some (normalizedValues.take 248, ⟨0xe020f8#64, 0xe031d6#64, 0xe0410f#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 240 8 initialCursor
    (normalizedValues.take 240) ⟨0xe020f0#64, 0xe031c8#64, 0xe04105#64⟩ ((normalizedValues.drop 240).take 8)
    ⟨0xe020f8#64, 0xe031d6#64, 0xe0410f#64⟩ prefix_240 chunk_240
  simpa only [take_append_slice] using h

theorem prefix_256 : decode sourceScope sourceRead descriptorBase 256 initialCursor =
    some (normalizedValues.take 256, ⟨0xe02100#64, 0xe031e5#64, 0xe04118#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 248 8 initialCursor
    (normalizedValues.take 248) ⟨0xe020f8#64, 0xe031d6#64, 0xe0410f#64⟩ ((normalizedValues.drop 248).take 8)
    ⟨0xe02100#64, 0xe031e5#64, 0xe04118#64⟩ prefix_248 chunk_248
  simpa only [take_append_slice] using h

theorem prefix_264 : decode sourceScope sourceRead descriptorBase 264 initialCursor =
    some (normalizedValues.take 264, ⟨0xe02108#64, 0xe031f6#64, 0xe0411f#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 256 8 initialCursor
    (normalizedValues.take 256) ⟨0xe02100#64, 0xe031e5#64, 0xe04118#64⟩ ((normalizedValues.drop 256).take 8)
    ⟨0xe02108#64, 0xe031f6#64, 0xe0411f#64⟩ prefix_256 chunk_256
  simpa only [take_append_slice] using h

theorem prefix_272 : decode sourceScope sourceRead descriptorBase 272 initialCursor =
    some (normalizedValues.take 272, ⟨0xe02110#64, 0xe03203#64, 0xe0412a#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 264 8 initialCursor
    (normalizedValues.take 264) ⟨0xe02108#64, 0xe031f6#64, 0xe0411f#64⟩ ((normalizedValues.drop 264).take 8)
    ⟨0xe02110#64, 0xe03203#64, 0xe0412a#64⟩ prefix_264 chunk_264
  simpa only [take_append_slice] using h

theorem prefix_280 : decode sourceScope sourceRead descriptorBase 280 initialCursor =
    some (normalizedValues.take 280, ⟨0xe02118#64, 0xe03212#64, 0xe04132#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 272 8 initialCursor
    (normalizedValues.take 272) ⟨0xe02110#64, 0xe03203#64, 0xe0412a#64⟩ ((normalizedValues.drop 272).take 8)
    ⟨0xe02118#64, 0xe03212#64, 0xe04132#64⟩ prefix_272 chunk_272
  simpa only [take_append_slice] using h

theorem prefix_288 : decode sourceScope sourceRead descriptorBase 288 initialCursor =
    some (normalizedValues.take 288, ⟨0xe02120#64, 0xe0321f#64, 0xe0413c#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 280 8 initialCursor
    (normalizedValues.take 280) ⟨0xe02118#64, 0xe03212#64, 0xe04132#64⟩ ((normalizedValues.drop 280).take 8)
    ⟨0xe02120#64, 0xe0321f#64, 0xe0413c#64⟩ prefix_280 chunk_280
  simpa only [take_append_slice] using h

theorem prefix_296 : decode sourceScope sourceRead descriptorBase 296 initialCursor =
    some (normalizedValues.take 296, ⟨0xe02128#64, 0xe0322e#64, 0xe04145#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 288 8 initialCursor
    (normalizedValues.take 288) ⟨0xe02120#64, 0xe0321f#64, 0xe0413c#64⟩ ((normalizedValues.drop 288).take 8)
    ⟨0xe02128#64, 0xe0322e#64, 0xe04145#64⟩ prefix_288 chunk_288
  simpa only [take_append_slice] using h

theorem prefix_304 : decode sourceScope sourceRead descriptorBase 304 initialCursor =
    some (normalizedValues.take 304, ⟨0xe02130#64, 0xe03241#64, 0xe0414a#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 296 8 initialCursor
    (normalizedValues.take 296) ⟨0xe02128#64, 0xe0322e#64, 0xe04145#64⟩ ((normalizedValues.drop 296).take 8)
    ⟨0xe02130#64, 0xe03241#64, 0xe0414a#64⟩ prefix_296 chunk_296
  simpa only [take_append_slice] using h

theorem prefix_312 : decode sourceScope sourceRead descriptorBase 312 initialCursor =
    some (normalizedValues.take 312, ⟨0xe02138#64, 0xe03251#64, 0xe04152#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 304 8 initialCursor
    (normalizedValues.take 304) ⟨0xe02130#64, 0xe03241#64, 0xe0414a#64⟩ ((normalizedValues.drop 304).take 8)
    ⟨0xe02138#64, 0xe03251#64, 0xe04152#64⟩ prefix_304 chunk_304
  simpa only [take_append_slice] using h

theorem prefix_320 : decode sourceScope sourceRead descriptorBase 320 initialCursor =
    some (normalizedValues.take 320, ⟨0xe02140#64, 0xe03261#64, 0xe04159#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 312 8 initialCursor
    (normalizedValues.take 312) ⟨0xe02138#64, 0xe03251#64, 0xe04152#64⟩ ((normalizedValues.drop 312).take 8)
    ⟨0xe02140#64, 0xe03261#64, 0xe04159#64⟩ prefix_312 chunk_312
  simpa only [take_append_slice] using h

theorem prefix_328 : decode sourceScope sourceRead descriptorBase 328 initialCursor =
    some (normalizedValues.take 328, ⟨0xe02148#64, 0xe03270#64, 0xe04164#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 320 8 initialCursor
    (normalizedValues.take 320) ⟨0xe02140#64, 0xe03261#64, 0xe04159#64⟩ ((normalizedValues.drop 320).take 8)
    ⟨0xe02148#64, 0xe03270#64, 0xe04164#64⟩ prefix_320 chunk_320
  simpa only [take_append_slice] using h

theorem prefix_336 : decode sourceScope sourceRead descriptorBase 336 initialCursor =
    some (normalizedValues.take 336, ⟨0xe02150#64, 0xe03282#64, 0xe0416a#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 328 8 initialCursor
    (normalizedValues.take 328) ⟨0xe02148#64, 0xe03270#64, 0xe04164#64⟩ ((normalizedValues.drop 328).take 8)
    ⟨0xe02150#64, 0xe03282#64, 0xe0416a#64⟩ prefix_328 chunk_328
  simpa only [take_append_slice] using h

theorem prefix_344 : decode sourceScope sourceRead descriptorBase 344 initialCursor =
    some (normalizedValues.take 344, ⟨0xe02158#64, 0xe03290#64, 0xe04172#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 336 8 initialCursor
    (normalizedValues.take 336) ⟨0xe02150#64, 0xe03282#64, 0xe0416a#64⟩ ((normalizedValues.drop 336).take 8)
    ⟨0xe02158#64, 0xe03290#64, 0xe04172#64⟩ prefix_336 chunk_336
  simpa only [take_append_slice] using h

theorem prefix_352 : decode sourceScope sourceRead descriptorBase 352 initialCursor =
    some (normalizedValues.take 352, ⟨0xe02160#64, 0xe032a0#64, 0xe0417a#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 344 8 initialCursor
    (normalizedValues.take 344) ⟨0xe02158#64, 0xe03290#64, 0xe04172#64⟩ ((normalizedValues.drop 344).take 8)
    ⟨0xe02160#64, 0xe032a0#64, 0xe0417a#64⟩ prefix_344 chunk_344
  simpa only [take_append_slice] using h

theorem prefix_360 : decode sourceScope sourceRead descriptorBase 360 initialCursor =
    some (normalizedValues.take 360, ⟨0xe02168#64, 0xe032b3#64, 0xe04180#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 352 8 initialCursor
    (normalizedValues.take 352) ⟨0xe02160#64, 0xe032a0#64, 0xe0417a#64⟩ ((normalizedValues.drop 352).take 8)
    ⟨0xe02168#64, 0xe032b3#64, 0xe04180#64⟩ prefix_352 chunk_352
  simpa only [take_append_slice] using h

theorem prefix_368 : decode sourceScope sourceRead descriptorBase 368 initialCursor =
    some (normalizedValues.take 368, ⟨0xe02170#64, 0xe032c4#64, 0xe04188#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 360 8 initialCursor
    (normalizedValues.take 360) ⟨0xe02168#64, 0xe032b3#64, 0xe04180#64⟩ ((normalizedValues.drop 360).take 8)
    ⟨0xe02170#64, 0xe032c4#64, 0xe04188#64⟩ prefix_360 chunk_360
  simpa only [take_append_slice] using h

theorem prefix_376 : decode sourceScope sourceRead descriptorBase 376 initialCursor =
    some (normalizedValues.take 376, ⟨0xe02178#64, 0xe032d4#64, 0xe04191#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 368 8 initialCursor
    (normalizedValues.take 368) ⟨0xe02170#64, 0xe032c4#64, 0xe04188#64⟩ ((normalizedValues.drop 368).take 8)
    ⟨0xe02178#64, 0xe032d4#64, 0xe04191#64⟩ prefix_368 chunk_368
  simpa only [take_append_slice] using h

theorem prefix_384 : decode sourceScope sourceRead descriptorBase 384 initialCursor =
    some (normalizedValues.take 384, ⟨0xe02180#64, 0xe032e4#64, 0xe04199#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 376 8 initialCursor
    (normalizedValues.take 376) ⟨0xe02178#64, 0xe032d4#64, 0xe04191#64⟩ ((normalizedValues.drop 376).take 8)
    ⟨0xe02180#64, 0xe032e4#64, 0xe04199#64⟩ prefix_376 chunk_376
  simpa only [take_append_slice] using h

theorem prefix_392 : decode sourceScope sourceRead descriptorBase 392 initialCursor =
    some (normalizedValues.take 392, ⟨0xe02188#64, 0xe032f8#64, 0xe0419d#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 384 8 initialCursor
    (normalizedValues.take 384) ⟨0xe02180#64, 0xe032e4#64, 0xe04199#64⟩ ((normalizedValues.drop 384).take 8)
    ⟨0xe02188#64, 0xe032f8#64, 0xe0419d#64⟩ prefix_384 chunk_384
  simpa only [take_append_slice] using h

theorem prefix_400 : decode sourceScope sourceRead descriptorBase 400 initialCursor =
    some (normalizedValues.take 400, ⟨0xe02190#64, 0xe0330b#64, 0xe041a2#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 392 8 initialCursor
    (normalizedValues.take 392) ⟨0xe02188#64, 0xe032f8#64, 0xe0419d#64⟩ ((normalizedValues.drop 392).take 8)
    ⟨0xe02190#64, 0xe0330b#64, 0xe041a2#64⟩ prefix_392 chunk_392
  simpa only [take_append_slice] using h

theorem prefix_408 : decode sourceScope sourceRead descriptorBase 408 initialCursor =
    some (normalizedValues.take 408, ⟨0xe02198#64, 0xe0331b#64, 0xe041aa#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 400 8 initialCursor
    (normalizedValues.take 400) ⟨0xe02190#64, 0xe0330b#64, 0xe041a2#64⟩ ((normalizedValues.drop 400).take 8)
    ⟨0xe02198#64, 0xe0331b#64, 0xe041aa#64⟩ prefix_400 chunk_400
  simpa only [take_append_slice] using h

theorem prefix_416 : decode sourceScope sourceRead descriptorBase 416 initialCursor =
    some (normalizedValues.take 416, ⟨0xe021a0#64, 0xe0332b#64, 0xe041b2#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 408 8 initialCursor
    (normalizedValues.take 408) ⟨0xe02198#64, 0xe0331b#64, 0xe041aa#64⟩ ((normalizedValues.drop 408).take 8)
    ⟨0xe021a0#64, 0xe0332b#64, 0xe041b2#64⟩ prefix_408 chunk_408
  simpa only [take_append_slice] using h

theorem prefix_424 : decode sourceScope sourceRead descriptorBase 424 initialCursor =
    some (normalizedValues.take 424, ⟨0xe021a8#64, 0xe0333c#64, 0xe041b9#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 416 8 initialCursor
    (normalizedValues.take 416) ⟨0xe021a0#64, 0xe0332b#64, 0xe041b2#64⟩ ((normalizedValues.drop 416).take 8)
    ⟨0xe021a8#64, 0xe0333c#64, 0xe041b9#64⟩ prefix_416 chunk_416
  simpa only [take_append_slice] using h

theorem prefix_432 : decode sourceScope sourceRead descriptorBase 432 initialCursor =
    some (normalizedValues.take 432, ⟨0xe021b0#64, 0xe0334d#64, 0xe041be#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 424 8 initialCursor
    (normalizedValues.take 424) ⟨0xe021a8#64, 0xe0333c#64, 0xe041b9#64⟩ ((normalizedValues.drop 424).take 8)
    ⟨0xe021b0#64, 0xe0334d#64, 0xe041be#64⟩ prefix_424 chunk_424
  simpa only [take_append_slice] using h

theorem prefix_440 : decode sourceScope sourceRead descriptorBase 440 initialCursor =
    some (normalizedValues.take 440, ⟨0xe021b8#64, 0xe03361#64, 0xe041c2#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 432 8 initialCursor
    (normalizedValues.take 432) ⟨0xe021b0#64, 0xe0334d#64, 0xe041be#64⟩ ((normalizedValues.drop 432).take 8)
    ⟨0xe021b8#64, 0xe03361#64, 0xe041c2#64⟩ prefix_432 chunk_432
  simpa only [take_append_slice] using h

theorem prefix_448 : decode sourceScope sourceRead descriptorBase 448 initialCursor =
    some (normalizedValues.take 448, ⟨0xe021c0#64, 0xe03373#64, 0xe041c8#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 440 8 initialCursor
    (normalizedValues.take 440) ⟨0xe021b8#64, 0xe03361#64, 0xe041c2#64⟩ ((normalizedValues.drop 440).take 8)
    ⟨0xe021c0#64, 0xe03373#64, 0xe041c8#64⟩ prefix_440 chunk_440
  simpa only [take_append_slice] using h

theorem prefix_456 : decode sourceScope sourceRead descriptorBase 456 initialCursor =
    some (normalizedValues.take 456, ⟨0xe021c8#64, 0xe03387#64, 0xe041cc#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 448 8 initialCursor
    (normalizedValues.take 448) ⟨0xe021c0#64, 0xe03373#64, 0xe041c8#64⟩ ((normalizedValues.drop 448).take 8)
    ⟨0xe021c8#64, 0xe03387#64, 0xe041cc#64⟩ prefix_448 chunk_448
  simpa only [take_append_slice] using h

theorem prefix_464 : decode sourceScope sourceRead descriptorBase 464 initialCursor =
    some (normalizedValues.take 464, ⟨0xe021d0#64, 0xe03398#64, 0xe041d3#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 456 8 initialCursor
    (normalizedValues.take 456) ⟨0xe021c8#64, 0xe03387#64, 0xe041cc#64⟩ ((normalizedValues.drop 456).take 8)
    ⟨0xe021d0#64, 0xe03398#64, 0xe041d3#64⟩ prefix_456 chunk_456
  simpa only [take_append_slice] using h

theorem prefix_472 : decode sourceScope sourceRead descriptorBase 472 initialCursor =
    some (normalizedValues.take 472, ⟨0xe021d8#64, 0xe033aa#64, 0xe041d9#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 464 8 initialCursor
    (normalizedValues.take 464) ⟨0xe021d0#64, 0xe03398#64, 0xe041d3#64⟩ ((normalizedValues.drop 464).take 8)
    ⟨0xe021d8#64, 0xe033aa#64, 0xe041d9#64⟩ prefix_464 chunk_464
  simpa only [take_append_slice] using h

theorem prefix_480 : decode sourceScope sourceRead descriptorBase 480 initialCursor =
    some (normalizedValues.take 480, ⟨0xe021e0#64, 0xe033ba#64, 0xe041e1#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 472 8 initialCursor
    (normalizedValues.take 472) ⟨0xe021d8#64, 0xe033aa#64, 0xe041d9#64⟩ ((normalizedValues.drop 472).take 8)
    ⟨0xe021e0#64, 0xe033ba#64, 0xe041e1#64⟩ prefix_472 chunk_472
  simpa only [take_append_slice] using h

theorem prefix_488 : decode sourceScope sourceRead descriptorBase 488 initialCursor =
    some (normalizedValues.take 488, ⟨0xe021e8#64, 0xe033ce#64, 0xe041e5#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 480 8 initialCursor
    (normalizedValues.take 480) ⟨0xe021e0#64, 0xe033ba#64, 0xe041e1#64⟩ ((normalizedValues.drop 480).take 8)
    ⟨0xe021e8#64, 0xe033ce#64, 0xe041e5#64⟩ prefix_480 chunk_480
  simpa only [take_append_slice] using h

theorem prefix_496 : decode sourceScope sourceRead descriptorBase 496 initialCursor =
    some (normalizedValues.take 496, ⟨0xe021f0#64, 0xe033dd#64, 0xe041ed#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 488 8 initialCursor
    (normalizedValues.take 488) ⟨0xe021e8#64, 0xe033ce#64, 0xe041e5#64⟩ ((normalizedValues.drop 488).take 8)
    ⟨0xe021f0#64, 0xe033dd#64, 0xe041ed#64⟩ prefix_488 chunk_488
  simpa only [take_append_slice] using h

theorem prefix_504 : decode sourceScope sourceRead descriptorBase 504 initialCursor =
    some (normalizedValues.take 504, ⟨0xe021f8#64, 0xe033ea#64, 0xe041f9#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 496 8 initialCursor
    (normalizedValues.take 496) ⟨0xe021f0#64, 0xe033dd#64, 0xe041ed#64⟩ ((normalizedValues.drop 496).take 8)
    ⟨0xe021f8#64, 0xe033ea#64, 0xe041f9#64⟩ prefix_496 chunk_496
  simpa only [take_append_slice] using h

theorem prefix_512 : decode sourceScope sourceRead descriptorBase 512 initialCursor =
    some (normalizedValues.take 512, ⟨0xe02200#64, 0xe033fb#64, 0xe04200#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 504 8 initialCursor
    (normalizedValues.take 504) ⟨0xe021f8#64, 0xe033ea#64, 0xe041f9#64⟩ ((normalizedValues.drop 504).take 8)
    ⟨0xe02200#64, 0xe033fb#64, 0xe04200#64⟩ prefix_504 chunk_504
  simpa only [take_append_slice] using h

theorem prefix_520 : decode sourceScope sourceRead descriptorBase 520 initialCursor =
    some (normalizedValues.take 520, ⟨0xe02208#64, 0xe0340f#64, 0xe04204#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 512 8 initialCursor
    (normalizedValues.take 512) ⟨0xe02200#64, 0xe033fb#64, 0xe04200#64⟩ ((normalizedValues.drop 512).take 8)
    ⟨0xe02208#64, 0xe0340f#64, 0xe04204#64⟩ prefix_512 chunk_512
  simpa only [take_append_slice] using h

theorem prefix_528 : decode sourceScope sourceRead descriptorBase 528 initialCursor =
    some (normalizedValues.take 528, ⟨0xe02210#64, 0xe03422#64, 0xe04209#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 520 8 initialCursor
    (normalizedValues.take 520) ⟨0xe02208#64, 0xe0340f#64, 0xe04204#64⟩ ((normalizedValues.drop 520).take 8)
    ⟨0xe02210#64, 0xe03422#64, 0xe04209#64⟩ prefix_520 chunk_520
  simpa only [take_append_slice] using h

theorem prefix_536 : decode sourceScope sourceRead descriptorBase 536 initialCursor =
    some (normalizedValues.take 536, ⟨0xe02218#64, 0xe03432#64, 0xe04211#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 528 8 initialCursor
    (normalizedValues.take 528) ⟨0xe02210#64, 0xe03422#64, 0xe04209#64⟩ ((normalizedValues.drop 528).take 8)
    ⟨0xe02218#64, 0xe03432#64, 0xe04211#64⟩ prefix_528 chunk_528
  simpa only [take_append_slice] using h

theorem prefix_544 : decode sourceScope sourceRead descriptorBase 544 initialCursor =
    some (normalizedValues.take 544, ⟨0xe02220#64, 0xe03441#64, 0xe04219#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 536 8 initialCursor
    (normalizedValues.take 536) ⟨0xe02218#64, 0xe03432#64, 0xe04211#64⟩ ((normalizedValues.drop 536).take 8)
    ⟨0xe02220#64, 0xe03441#64, 0xe04219#64⟩ prefix_536 chunk_536
  simpa only [take_append_slice] using h

theorem prefix_552 : decode sourceScope sourceRead descriptorBase 552 initialCursor =
    some (normalizedValues.take 552, ⟨0xe02228#64, 0xe03451#64, 0xe04220#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 544 8 initialCursor
    (normalizedValues.take 544) ⟨0xe02220#64, 0xe03441#64, 0xe04219#64⟩ ((normalizedValues.drop 544).take 8)
    ⟨0xe02228#64, 0xe03451#64, 0xe04220#64⟩ prefix_544 chunk_544
  simpa only [take_append_slice] using h

theorem prefix_560 : decode sourceScope sourceRead descriptorBase 560 initialCursor =
    some (normalizedValues.take 560, ⟨0xe02230#64, 0xe03461#64, 0xe04228#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 552 8 initialCursor
    (normalizedValues.take 552) ⟨0xe02228#64, 0xe03451#64, 0xe04220#64⟩ ((normalizedValues.drop 552).take 8)
    ⟨0xe02230#64, 0xe03461#64, 0xe04228#64⟩ prefix_552 chunk_552
  simpa only [take_append_slice] using h

theorem prefix_568 : decode sourceScope sourceRead descriptorBase 568 initialCursor =
    some (normalizedValues.take 568, ⟨0xe02238#64, 0xe03470#64, 0xe04230#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 560 8 initialCursor
    (normalizedValues.take 560) ⟨0xe02230#64, 0xe03461#64, 0xe04228#64⟩ ((normalizedValues.drop 560).take 8)
    ⟨0xe02238#64, 0xe03470#64, 0xe04230#64⟩ prefix_560 chunk_560
  simpa only [take_append_slice] using h

theorem prefix_576 : decode sourceScope sourceRead descriptorBase 576 initialCursor =
    some (normalizedValues.take 576, ⟨0xe02240#64, 0xe03480#64, 0xe04238#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 568 8 initialCursor
    (normalizedValues.take 568) ⟨0xe02238#64, 0xe03470#64, 0xe04230#64⟩ ((normalizedValues.drop 568).take 8)
    ⟨0xe02240#64, 0xe03480#64, 0xe04238#64⟩ prefix_568 chunk_568
  simpa only [take_append_slice] using h

theorem prefix_584 : decode sourceScope sourceRead descriptorBase 584 initialCursor =
    some (normalizedValues.take 584, ⟨0xe02248#64, 0xe03490#64, 0xe04240#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 576 8 initialCursor
    (normalizedValues.take 576) ⟨0xe02240#64, 0xe03480#64, 0xe04238#64⟩ ((normalizedValues.drop 576).take 8)
    ⟨0xe02248#64, 0xe03490#64, 0xe04240#64⟩ prefix_576 chunk_576
  simpa only [take_append_slice] using h

theorem prefix_592 : decode sourceScope sourceRead descriptorBase 592 initialCursor =
    some (normalizedValues.take 592, ⟨0xe02250#64, 0xe0349f#64, 0xe04249#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 584 8 initialCursor
    (normalizedValues.take 584) ⟨0xe02248#64, 0xe03490#64, 0xe04240#64⟩ ((normalizedValues.drop 584).take 8)
    ⟨0xe02250#64, 0xe0349f#64, 0xe04249#64⟩ prefix_584 chunk_584
  simpa only [take_append_slice] using h

theorem prefix_600 : decode sourceScope sourceRead descriptorBase 600 initialCursor =
    some (normalizedValues.take 600, ⟨0xe02258#64, 0xe034ae#64, 0xe04252#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 592 8 initialCursor
    (normalizedValues.take 592) ⟨0xe02250#64, 0xe0349f#64, 0xe04249#64⟩ ((normalizedValues.drop 592).take 8)
    ⟨0xe02258#64, 0xe034ae#64, 0xe04252#64⟩ prefix_592 chunk_592
  simpa only [take_append_slice] using h

theorem prefix_608 : decode sourceScope sourceRead descriptorBase 608 initialCursor =
    some (normalizedValues.take 608, ⟨0xe02260#64, 0xe034c0#64, 0xe04258#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 600 8 initialCursor
    (normalizedValues.take 600) ⟨0xe02258#64, 0xe034ae#64, 0xe04252#64⟩ ((normalizedValues.drop 600).take 8)
    ⟨0xe02260#64, 0xe034c0#64, 0xe04258#64⟩ prefix_600 chunk_600
  simpa only [take_append_slice] using h

theorem prefix_616 : decode sourceScope sourceRead descriptorBase 616 initialCursor =
    some (normalizedValues.take 616, ⟨0xe02268#64, 0xe034d1#64, 0xe0425f#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 608 8 initialCursor
    (normalizedValues.take 608) ⟨0xe02260#64, 0xe034c0#64, 0xe04258#64⟩ ((normalizedValues.drop 608).take 8)
    ⟨0xe02268#64, 0xe034d1#64, 0xe0425f#64⟩ prefix_608 chunk_608
  simpa only [take_append_slice] using h

theorem prefix_624 : decode sourceScope sourceRead descriptorBase 624 initialCursor =
    some (normalizedValues.take 624, ⟨0xe02270#64, 0xe034e2#64, 0xe04266#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 616 8 initialCursor
    (normalizedValues.take 616) ⟨0xe02268#64, 0xe034d1#64, 0xe0425f#64⟩ ((normalizedValues.drop 616).take 8)
    ⟨0xe02270#64, 0xe034e2#64, 0xe04266#64⟩ prefix_616 chunk_616
  simpa only [take_append_slice] using h

theorem prefix_632 : decode sourceScope sourceRead descriptorBase 632 initialCursor =
    some (normalizedValues.take 632, ⟨0xe02278#64, 0xe034f3#64, 0xe0426d#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 624 8 initialCursor
    (normalizedValues.take 624) ⟨0xe02270#64, 0xe034e2#64, 0xe04266#64⟩ ((normalizedValues.drop 624).take 8)
    ⟨0xe02278#64, 0xe034f3#64, 0xe0426d#64⟩ prefix_624 chunk_624
  simpa only [take_append_slice] using h

theorem prefix_640 : decode sourceScope sourceRead descriptorBase 640 initialCursor =
    some (normalizedValues.take 640, ⟨0xe02280#64, 0xe03501#64, 0xe04277#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 632 8 initialCursor
    (normalizedValues.take 632) ⟨0xe02278#64, 0xe034f3#64, 0xe0426d#64⟩ ((normalizedValues.drop 632).take 8)
    ⟨0xe02280#64, 0xe03501#64, 0xe04277#64⟩ prefix_632 chunk_632
  simpa only [take_append_slice] using h

theorem prefix_648 : decode sourceScope sourceRead descriptorBase 648 initialCursor =
    some (normalizedValues.take 648, ⟨0xe02288#64, 0xe03513#64, 0xe0427d#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 640 8 initialCursor
    (normalizedValues.take 640) ⟨0xe02280#64, 0xe03501#64, 0xe04277#64⟩ ((normalizedValues.drop 640).take 8)
    ⟨0xe02288#64, 0xe03513#64, 0xe0427d#64⟩ prefix_640 chunk_640
  simpa only [take_append_slice] using h

theorem prefix_656 : decode sourceScope sourceRead descriptorBase 656 initialCursor =
    some (normalizedValues.take 656, ⟨0xe02290#64, 0xe03529#64, 0xe0427f#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 648 8 initialCursor
    (normalizedValues.take 648) ⟨0xe02288#64, 0xe03513#64, 0xe0427d#64⟩ ((normalizedValues.drop 648).take 8)
    ⟨0xe02290#64, 0xe03529#64, 0xe0427f#64⟩ prefix_648 chunk_648
  simpa only [take_append_slice] using h

theorem prefix_664 : decode sourceScope sourceRead descriptorBase 664 initialCursor =
    some (normalizedValues.take 664, ⟨0xe02298#64, 0xe03541#64, 0xe0427f#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 656 8 initialCursor
    (normalizedValues.take 656) ⟨0xe02290#64, 0xe03529#64, 0xe0427f#64⟩ ((normalizedValues.drop 656).take 8)
    ⟨0xe02298#64, 0xe03541#64, 0xe0427f#64⟩ prefix_656 chunk_656
  simpa only [take_append_slice] using h

theorem prefix_672 : decode sourceScope sourceRead descriptorBase 672 initialCursor =
    some (normalizedValues.take 672, ⟨0xe022a0#64, 0xe03556#64, 0xe04283#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 664 8 initialCursor
    (normalizedValues.take 664) ⟨0xe02298#64, 0xe03541#64, 0xe0427f#64⟩ ((normalizedValues.drop 664).take 8)
    ⟨0xe022a0#64, 0xe03556#64, 0xe04283#64⟩ prefix_664 chunk_664
  simpa only [take_append_slice] using h

theorem prefix_680 : decode sourceScope sourceRead descriptorBase 680 initialCursor =
    some (normalizedValues.take 680, ⟨0xe022a8#64, 0xe0356a#64, 0xe04287#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 672 8 initialCursor
    (normalizedValues.take 672) ⟨0xe022a0#64, 0xe03556#64, 0xe04283#64⟩ ((normalizedValues.drop 672).take 8)
    ⟨0xe022a8#64, 0xe0356a#64, 0xe04287#64⟩ prefix_672 chunk_672
  simpa only [take_append_slice] using h

theorem prefix_688 : decode sourceScope sourceRead descriptorBase 688 initialCursor =
    some (normalizedValues.take 688, ⟨0xe022b0#64, 0xe0357e#64, 0xe0428b#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 680 8 initialCursor
    (normalizedValues.take 680) ⟨0xe022a8#64, 0xe0356a#64, 0xe04287#64⟩ ((normalizedValues.drop 680).take 8)
    ⟨0xe022b0#64, 0xe0357e#64, 0xe0428b#64⟩ prefix_680 chunk_680
  simpa only [take_append_slice] using h

theorem prefix_696 : decode sourceScope sourceRead descriptorBase 696 initialCursor =
    some (normalizedValues.take 696, ⟨0xe022b8#64, 0xe03593#64, 0xe0428e#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 688 8 initialCursor
    (normalizedValues.take 688) ⟨0xe022b0#64, 0xe0357e#64, 0xe0428b#64⟩ ((normalizedValues.drop 688).take 8)
    ⟨0xe022b8#64, 0xe03593#64, 0xe0428e#64⟩ prefix_688 chunk_688
  simpa only [take_append_slice] using h

theorem prefix_704 : decode sourceScope sourceRead descriptorBase 704 initialCursor =
    some (normalizedValues.take 704, ⟨0xe022c0#64, 0xe035a6#64, 0xe04294#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 696 8 initialCursor
    (normalizedValues.take 696) ⟨0xe022b8#64, 0xe03593#64, 0xe0428e#64⟩ ((normalizedValues.drop 696).take 8)
    ⟨0xe022c0#64, 0xe035a6#64, 0xe04294#64⟩ prefix_696 chunk_696
  simpa only [take_append_slice] using h

theorem prefix_712 : decode sourceScope sourceRead descriptorBase 712 initialCursor =
    some (normalizedValues.take 712, ⟨0xe022c8#64, 0xe035b6#64, 0xe0429b#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 704 8 initialCursor
    (normalizedValues.take 704) ⟨0xe022c0#64, 0xe035a6#64, 0xe04294#64⟩ ((normalizedValues.drop 704).take 8)
    ⟨0xe022c8#64, 0xe035b6#64, 0xe0429b#64⟩ prefix_704 chunk_704
  simpa only [take_append_slice] using h

theorem prefix_720 : decode sourceScope sourceRead descriptorBase 720 initialCursor =
    some (normalizedValues.take 720, ⟨0xe022d0#64, 0xe035c5#64, 0xe042a3#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 712 8 initialCursor
    (normalizedValues.take 712) ⟨0xe022c8#64, 0xe035b6#64, 0xe0429b#64⟩ ((normalizedValues.drop 712).take 8)
    ⟨0xe022d0#64, 0xe035c5#64, 0xe042a3#64⟩ prefix_712 chunk_712
  simpa only [take_append_slice] using h

theorem prefix_728 : decode sourceScope sourceRead descriptorBase 728 initialCursor =
    some (normalizedValues.take 728, ⟨0xe022d8#64, 0xe035d2#64, 0xe042ae#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 720 8 initialCursor
    (normalizedValues.take 720) ⟨0xe022d0#64, 0xe035c5#64, 0xe042a3#64⟩ ((normalizedValues.drop 720).take 8)
    ⟨0xe022d8#64, 0xe035d2#64, 0xe042ae#64⟩ prefix_720 chunk_720
  simpa only [take_append_slice] using h

theorem prefix_736 : decode sourceScope sourceRead descriptorBase 736 initialCursor =
    some (normalizedValues.take 736, ⟨0xe022e0#64, 0xe035e3#64, 0xe042b5#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 728 8 initialCursor
    (normalizedValues.take 728) ⟨0xe022d8#64, 0xe035d2#64, 0xe042ae#64⟩ ((normalizedValues.drop 728).take 8)
    ⟨0xe022e0#64, 0xe035e3#64, 0xe042b5#64⟩ prefix_728 chunk_728
  simpa only [take_append_slice] using h

theorem prefix_744 : decode sourceScope sourceRead descriptorBase 744 initialCursor =
    some (normalizedValues.take 744, ⟨0xe022e8#64, 0xe035f2#64, 0xe042be#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 736 8 initialCursor
    (normalizedValues.take 736) ⟨0xe022e0#64, 0xe035e3#64, 0xe042b5#64⟩ ((normalizedValues.drop 736).take 8)
    ⟨0xe022e8#64, 0xe035f2#64, 0xe042be#64⟩ prefix_736 chunk_736
  simpa only [take_append_slice] using h

theorem prefix_752 : decode sourceScope sourceRead descriptorBase 752 initialCursor =
    some (normalizedValues.take 752, ⟨0xe022f0#64, 0xe03601#64, 0xe042c7#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 744 8 initialCursor
    (normalizedValues.take 744) ⟨0xe022e8#64, 0xe035f2#64, 0xe042be#64⟩ ((normalizedValues.drop 744).take 8)
    ⟨0xe022f0#64, 0xe03601#64, 0xe042c7#64⟩ prefix_744 chunk_744
  simpa only [take_append_slice] using h

theorem prefix_760 : decode sourceScope sourceRead descriptorBase 760 initialCursor =
    some (normalizedValues.take 760, ⟨0xe022f8#64, 0xe0360f#64, 0xe042d1#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 752 8 initialCursor
    (normalizedValues.take 752) ⟨0xe022f0#64, 0xe03601#64, 0xe042c7#64⟩ ((normalizedValues.drop 752).take 8)
    ⟨0xe022f8#64, 0xe0360f#64, 0xe042d1#64⟩ prefix_752 chunk_752
  simpa only [take_append_slice] using h

theorem prefix_768 : decode sourceScope sourceRead descriptorBase 768 initialCursor =
    some (normalizedValues.take 768, ⟨0xe02300#64, 0xe0361d#64, 0xe042db#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 760 8 initialCursor
    (normalizedValues.take 760) ⟨0xe022f8#64, 0xe0360f#64, 0xe042d1#64⟩ ((normalizedValues.drop 760).take 8)
    ⟨0xe02300#64, 0xe0361d#64, 0xe042db#64⟩ prefix_760 chunk_760
  simpa only [take_append_slice] using h

theorem prefix_776 : decode sourceScope sourceRead descriptorBase 776 initialCursor =
    some (normalizedValues.take 776, ⟨0xe02308#64, 0xe0362e#64, 0xe042e2#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 768 8 initialCursor
    (normalizedValues.take 768) ⟨0xe02300#64, 0xe0361d#64, 0xe042db#64⟩ ((normalizedValues.drop 768).take 8)
    ⟨0xe02308#64, 0xe0362e#64, 0xe042e2#64⟩ prefix_768 chunk_768
  simpa only [take_append_slice] using h

theorem prefix_784 : decode sourceScope sourceRead descriptorBase 784 initialCursor =
    some (normalizedValues.take 784, ⟨0xe02310#64, 0xe0363e#64, 0xe042eb#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 776 8 initialCursor
    (normalizedValues.take 776) ⟨0xe02308#64, 0xe0362e#64, 0xe042e2#64⟩ ((normalizedValues.drop 776).take 8)
    ⟨0xe02310#64, 0xe0363e#64, 0xe042eb#64⟩ prefix_776 chunk_776
  simpa only [take_append_slice] using h

theorem prefix_792 : decode sourceScope sourceRead descriptorBase 792 initialCursor =
    some (normalizedValues.take 792, ⟨0xe02318#64, 0xe0364f#64, 0xe042f3#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 784 8 initialCursor
    (normalizedValues.take 784) ⟨0xe02310#64, 0xe0363e#64, 0xe042eb#64⟩ ((normalizedValues.drop 784).take 8)
    ⟨0xe02318#64, 0xe0364f#64, 0xe042f3#64⟩ prefix_784 chunk_784
  simpa only [take_append_slice] using h

theorem prefix_800 : decode sourceScope sourceRead descriptorBase 800 initialCursor =
    some (normalizedValues.take 800, ⟨0xe02320#64, 0xe0365e#64, 0xe042fb#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 792 8 initialCursor
    (normalizedValues.take 792) ⟨0xe02318#64, 0xe0364f#64, 0xe042f3#64⟩ ((normalizedValues.drop 792).take 8)
    ⟨0xe02320#64, 0xe0365e#64, 0xe042fb#64⟩ prefix_792 chunk_792
  simpa only [take_append_slice] using h

theorem prefix_808 : decode sourceScope sourceRead descriptorBase 808 initialCursor =
    some (normalizedValues.take 808, ⟨0xe02328#64, 0xe0366e#64, 0xe04306#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 800 8 initialCursor
    (normalizedValues.take 800) ⟨0xe02320#64, 0xe0365e#64, 0xe042fb#64⟩ ((normalizedValues.drop 800).take 8)
    ⟨0xe02328#64, 0xe0366e#64, 0xe04306#64⟩ prefix_800 chunk_800
  simpa only [take_append_slice] using h

theorem prefix_816 : decode sourceScope sourceRead descriptorBase 816 initialCursor =
    some (normalizedValues.take 816, ⟨0xe02330#64, 0xe0367d#64, 0xe04310#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 808 8 initialCursor
    (normalizedValues.take 808) ⟨0xe02328#64, 0xe0366e#64, 0xe04306#64⟩ ((normalizedValues.drop 808).take 8)
    ⟨0xe02330#64, 0xe0367d#64, 0xe04310#64⟩ prefix_808 chunk_808
  simpa only [take_append_slice] using h

theorem prefix_824 : decode sourceScope sourceRead descriptorBase 824 initialCursor =
    some (normalizedValues.take 824, ⟨0xe02338#64, 0xe0368b#64, 0xe04319#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 816 8 initialCursor
    (normalizedValues.take 816) ⟨0xe02330#64, 0xe0367d#64, 0xe04310#64⟩ ((normalizedValues.drop 816).take 8)
    ⟨0xe02338#64, 0xe0368b#64, 0xe04319#64⟩ prefix_816 chunk_816
  simpa only [take_append_slice] using h

theorem prefix_832 : decode sourceScope sourceRead descriptorBase 832 initialCursor =
    some (normalizedValues.take 832, ⟨0xe02340#64, 0xe0369b#64, 0xe04322#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 824 8 initialCursor
    (normalizedValues.take 824) ⟨0xe02338#64, 0xe0368b#64, 0xe04319#64⟩ ((normalizedValues.drop 824).take 8)
    ⟨0xe02340#64, 0xe0369b#64, 0xe04322#64⟩ prefix_824 chunk_824
  simpa only [take_append_slice] using h

theorem prefix_840 : decode sourceScope sourceRead descriptorBase 840 initialCursor =
    some (normalizedValues.take 840, ⟨0xe02348#64, 0xe036ab#64, 0xe0432d#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 832 8 initialCursor
    (normalizedValues.take 832) ⟨0xe02340#64, 0xe0369b#64, 0xe04322#64⟩ ((normalizedValues.drop 832).take 8)
    ⟨0xe02348#64, 0xe036ab#64, 0xe0432d#64⟩ prefix_832 chunk_832
  simpa only [take_append_slice] using h

theorem prefix_848 : decode sourceScope sourceRead descriptorBase 848 initialCursor =
    some (normalizedValues.take 848, ⟨0xe02350#64, 0xe036bd#64, 0xe04334#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 840 8 initialCursor
    (normalizedValues.take 840) ⟨0xe02348#64, 0xe036ab#64, 0xe0432d#64⟩ ((normalizedValues.drop 840).take 8)
    ⟨0xe02350#64, 0xe036bd#64, 0xe04334#64⟩ prefix_840 chunk_840
  simpa only [take_append_slice] using h

theorem prefix_856 : decode sourceScope sourceRead descriptorBase 856 initialCursor =
    some (normalizedValues.take 856, ⟨0xe02358#64, 0xe036ce#64, 0xe0433b#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 848 8 initialCursor
    (normalizedValues.take 848) ⟨0xe02350#64, 0xe036bd#64, 0xe04334#64⟩ ((normalizedValues.drop 848).take 8)
    ⟨0xe02358#64, 0xe036ce#64, 0xe0433b#64⟩ prefix_848 chunk_848
  simpa only [take_append_slice] using h

theorem prefix_864 : decode sourceScope sourceRead descriptorBase 864 initialCursor =
    some (normalizedValues.take 864, ⟨0xe02360#64, 0xe036e1#64, 0xe0433f#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 856 8 initialCursor
    (normalizedValues.take 856) ⟨0xe02358#64, 0xe036ce#64, 0xe0433b#64⟩ ((normalizedValues.drop 856).take 8)
    ⟨0xe02360#64, 0xe036e1#64, 0xe0433f#64⟩ prefix_856 chunk_856
  simpa only [take_append_slice] using h

theorem prefix_872 : decode sourceScope sourceRead descriptorBase 872 initialCursor =
    some (normalizedValues.take 872, ⟨0xe02368#64, 0xe036f0#64, 0xe04348#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 864 8 initialCursor
    (normalizedValues.take 864) ⟨0xe02360#64, 0xe036e1#64, 0xe0433f#64⟩ ((normalizedValues.drop 864).take 8)
    ⟨0xe02368#64, 0xe036f0#64, 0xe04348#64⟩ prefix_864 chunk_864
  simpa only [take_append_slice] using h

theorem prefix_880 : decode sourceScope sourceRead descriptorBase 880 initialCursor =
    some (normalizedValues.take 880, ⟨0xe02370#64, 0xe03700#64, 0xe04350#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 872 8 initialCursor
    (normalizedValues.take 872) ⟨0xe02368#64, 0xe036f0#64, 0xe04348#64⟩ ((normalizedValues.drop 872).take 8)
    ⟨0xe02370#64, 0xe03700#64, 0xe04350#64⟩ prefix_872 chunk_872
  simpa only [take_append_slice] using h

theorem prefix_888 : decode sourceScope sourceRead descriptorBase 888 initialCursor =
    some (normalizedValues.take 888, ⟨0xe02378#64, 0xe0370f#64, 0xe04358#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 880 8 initialCursor
    (normalizedValues.take 880) ⟨0xe02370#64, 0xe03700#64, 0xe04350#64⟩ ((normalizedValues.drop 880).take 8)
    ⟨0xe02378#64, 0xe0370f#64, 0xe04358#64⟩ prefix_880 chunk_880
  simpa only [take_append_slice] using h

theorem prefix_896 : decode sourceScope sourceRead descriptorBase 896 initialCursor =
    some (normalizedValues.take 896, ⟨0xe02380#64, 0xe03720#64, 0xe04362#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 888 8 initialCursor
    (normalizedValues.take 888) ⟨0xe02378#64, 0xe0370f#64, 0xe04358#64⟩ ((normalizedValues.drop 888).take 8)
    ⟨0xe02380#64, 0xe03720#64, 0xe04362#64⟩ prefix_888 chunk_888
  simpa only [take_append_slice] using h

theorem prefix_904 : decode sourceScope sourceRead descriptorBase 904 initialCursor =
    some (normalizedValues.take 904, ⟨0xe02388#64, 0xe0372e#64, 0xe04369#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 896 8 initialCursor
    (normalizedValues.take 896) ⟨0xe02380#64, 0xe03720#64, 0xe04362#64⟩ ((normalizedValues.drop 896).take 8)
    ⟨0xe02388#64, 0xe0372e#64, 0xe04369#64⟩ prefix_896 chunk_896
  simpa only [take_append_slice] using h

theorem prefix_912 : decode sourceScope sourceRead descriptorBase 912 initialCursor =
    some (normalizedValues.take 912, ⟨0xe02390#64, 0xe03741#64, 0xe0436f#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 904 8 initialCursor
    (normalizedValues.take 904) ⟨0xe02388#64, 0xe0372e#64, 0xe04369#64⟩ ((normalizedValues.drop 904).take 8)
    ⟨0xe02390#64, 0xe03741#64, 0xe0436f#64⟩ prefix_904 chunk_904
  simpa only [take_append_slice] using h

theorem prefix_914 : decode sourceScope sourceRead descriptorBase 914 initialCursor =
    some (normalizedValues.take 914, ⟨0xe02392#64, 0xe03745#64, 0xe04371#64⟩) := by
  have h := decode_add sourceScope sourceRead descriptorBase 912 2 initialCursor
    (normalizedValues.take 912) ⟨0xe02390#64, 0xe03741#64, 0xe0436f#64⟩ ((normalizedValues.drop 912).take 2)
    ⟨0xe02392#64, 0xe03745#64, 0xe04371#64⟩ prefix_912 chunk_912
  simpa only [take_append_slice] using h

theorem normalization_word_exact : decode sourceScope sourceRead descriptorBase 914 initialCursor =
    some (normalizedValues, ⟨0xe02392#64, 0xe03745#64, 0xe04371#64⟩) := by
  simpa only [← normalized_values_length, List.take_length] using prefix_914
#print axioms normalization_word_exact
end YukonR50.NormalizerModel

end R50Bundle_NormalizerFacts


section R50Bundle_NormalizerCertificate

/-! Exact source-specific normalizer certificate. This composes only genuine
finite/model/native declarations; it remains one component of full keygen. -/
namespace YukonR50.NormalizerNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.HuffmanNative
open YukonR50.NormalizerModel

theorem exact_normalizer_native
    (s : MachineState) (pc : s.pc = 0x10b4#64)
    (h22 : s.getReg .x22 = descriptorBase) (zeros : ZeroRecords s 0xe00100 914)
    (source : SourceAt sourceScope sourceRead s) :
    ∃ t n, n ≤ 78611 ∧ Steps vmImage s n n t ∧ Frame s t normalizerClobbers ∧
      t.pc = 0x1168#64 ∧ t.getReg .x8 = 0xe01d90#64 ∧ t.getReg .x9 = 0#64 ∧
      CursorAt t finalCursor ∧ RecordsAgree t ∧
      (∀ q, q.toNat < 0xe00100 ∨ 0xe01d90 ≤ q.toNat → t.getMem q = s.getMem q) := by
  exact normalizer_native normalizedValues normalized_values_exact normalization_word_exact
    s pc h22 zeros source
#print axioms exact_normalizer_native

end YukonR50.NormalizerNative

end R50Bundle_NormalizerCertificate


section R50Bundle_VmFullBoot

/-! Complete exact native boot for every 32-byte secret key. The program starts
with the contest's immutable image data, decodes and normalizes all records,
erases its extra source bytes, and establishes the checked simulation relation. -/
namespace YukonR50.VmFullBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.BootLoaded YukonR50.BootEntry YukonR50.HuffmanLoop
open YukonR50.NativeDecoded YukonR50.DecodedMemoryFrame YukonR50.NormalizerInput
open YukonR50.NormalizerNative
set_option maxRecDepth 8000

theorem vmStart_pc (sk : SecretKey) : (vmStart sk).pc = 0x1000#64 := by
  simp [vmStart, initialMachine]

theorem vmStart_stack (sk : SecretKey) : (vmStart sk).getReg .x2 = 0xfff600#64 := by
  unfold vmStart
  rw [MachineState.getReg_setReg_eq (by decide), vm_source_base]

theorem boot_native (sk : SecretKey) :
    ∃ t n, n ≤ 707246 ∧ Steps vmImage (vmStart sk) n n t ∧ VmRelated (originalInit sk) t := by
  obtain ⟨d, nd, bd, runD, frameD, dpc, dsource, ddata, d0, d1, d2, dmem⟩ :=
    decode_all (vmStart sk) (blobAt_vmStart sk) (vmStart_pc sk) (vmStart_stack sk)
  have zeros : ZeroRecords d 0xe00100 914 := by
    intro i hi
    change d.getMem (recordAddressAt ⟨i, hi⟩) = 0#64
    rw [dmem]
    exact decoded_record_zero sk ⟨i, hi⟩
  have source : SourceAt YukonR50.NormalizerModel.sourceScope YukonR50.NormalizerModel.sourceRead d :=
    source_reader d ddata d0 d1 d2
  obtain ⟨u, nu, bu, runU, frameU, upc, u8, u9, ucursor, urecords, umem⟩ :=
    exact_normalizer_native d dpc dsource zeros source
  have ustack : u.getReg .x2 = 0xfff600#64 :=
    (frameU .x2 (by decide)).trans ((frameD .x2 (by decide)).trans (vmStart_stack sk))
  have uzeros : ∀ r, u.getMem (registerAddress r) = 0#64 := by
    intro r
    have hr := reg_nat_lt r
    rw [umem _ (by rw [register_address_nat]; omega), dmem]
    exact decoded_register_zero sk r
  have uoutside : MemoryAgreeOutside (vmStart sk) u := by
    intro a ha
    have outsideRecords : a.toNat < 0xe00100 ∨ 0xe01d90 ≤ a.toNat := by
      simp only [OutsideReserve] at ha
      omega
    rw [umem a outsideRecords, dmem]
    exact decoded_memory_outside (vmStart sk) a ha
  obtain ⟨t, runT, related⟩ := finish_boot sk u upc ustack urecords uzeros uoutside
  refine ⟨t, nd+nu+7066, by omega, (runD.trans runU).trans runT, related⟩

#print axioms vmStart_pc
#print axioms vmStart_stack
#print axioms boot_native
end YukonR50.VmFullBoot

end R50Bundle_VmFullBoot


section R50Bundle_Save1Footprint

/-!
# Explicit memory footprint for the actual keygen save1 prologue

This module strengthens the two-instruction prologue used by KeygenTree.save1_spec.
Its code is exactly [0xff010113, 0x00113023]: addi sp, sp, -16; sd ra, 0(sp).
The underlying machine and ordinary-step relation are the unchanged contest ones.
The arithmetic proof follows the existing upstream save1_spec (Apache-2.0).

Fetch hypotheses remain explicit so this reusable module imports only Rv, rather
than the full keygen/tree certificate. An image-specific CodeAt witness supplies
them. This is a checked component only when its external Lean receipt succeeds;
it does not establish the footprint of all keygen calls or of HASH instructions.
-/

namespace YukonR50.Save1Footprint

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- The complete byte interval of this ordinary data access avoids [lo, hi). -/
def InstructionAvoids (lo hi : Nat) (s : MachineState) : Instruction → Prop
  | .base inst =>
      match memAccess s inst with
      | none => True
      | some (address, width, _) => address.toNat + width ≤ lo ∨ hi ≤ address.toNat
  | .word .. => True
  | .sraiw .. => True

/-- Ordinary steps retaining the access predicate at every intermediate state. -/
inductive SafeSteps (image : Image) (lo hi : Nat) :
    MachineState → Nat → Nat → MachineState → Prop where
  | refl (s) : SafeSteps image lo hi s 0 0 s
  | step {s t u i k c}
      (fetches : fetch image s = some i)
      (steps : ordinaryStep s i = some t)
      (avoids : InstructionAvoids lo hi s i)
      (tail : SafeSteps image lo hi t k c u) :
      SafeSteps image lo hi s (k + 1) (instructionCycles i + c) u

theorem SafeSteps.erase {image : Image} {lo hi : Nat}
    {s t : MachineState} {k c : Nat} (run : SafeSteps image lo hi s k c t) :
    Steps image s k c t := by
  induction run with
  | refl => exact .refl _
  | step hf hs ha tail ih => exact .step hf hs ih

theorem SafeSteps.trans {image : Image} {lo hi : Nat}
    {s t u : MachineState} {k c m d : Nat}
    (left : SafeSteps image lo hi s k c t)
    (right : SafeSteps image lo hi t m d u) :
    SafeSteps image lo hi s (k + m) (c + d) u := by
  induction left with
  | refl => simpa using right
  | step hf hs ha tail ih =>
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        SafeSteps.step hf hs ha (ih right)

/-- The literal program words are the original save1 prologue. -/
theorem save1_decodes :
    decodeInstruction 0xff010113#32 = some (.base (.ADDI .x2 .x2 0xff0#12)) ∧
    decodeInstruction 0x00113023#32 = some (.base (.SD .x2 .x1 0#12)) := by
  exact ⟨rfl, rfl⟩

/-- The intermediate state after the exact first instruction. -/
def afterAdjust (s : MachineState) : MachineState :=
  (s.setReg .x2 (s.getReg .x2 + signExtend12 0xff0#12)).setPC (s.pc + 4#64)

private theorem getReg_setMem (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

/-- Every actual data access of save1 avoids [lo, hi), under explicit frame
separation. Unlike the old save1 contract, this excludes a stack frame in the
VM-reserved range. The theorem retains the ordinary Steps trace via erase. -/
theorem save1_safe {image : Image} (s : MachineState) (F lo hi : Nat)
    (hF8 : F % 8 = 0) (hFhi : F + 16 ≤ MEMORY_BYTES)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 16))
    (separated : F + 16 ≤ lo ∨ hi ≤ F)
    (fetch0 : fetch image s = decodeInstruction 0xff010113#32)
    (fetch1 : fetch image (afterAdjust s) = decodeInstruction 0x00113023#32) :
    ∃ t, SafeSteps image lo hi s 2 2 t ∧ t.pc = s.pc + 8#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 F ∧
      t.getMem (BitVec.ofNat 64 F) = s.getReg .x1 ∧
      (∀ r, r ≠ .x2 → t.getReg r = s.getReg r) ∧
      (∀ a, a ≠ BitVec.ofNat 64 F → t.getMem a = s.getMem a) := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hFlt : F < 2 ^ 64 := by omega
  have hFnat : (BitVec.ofNat 64 F).toNat = F := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFlt]
  have hse : (signExtend12 0xff0#12).toNat = 2 ^ 64 - 16 := by decide
  have hsub : s.getReg .x2 + signExtend12 0xff0#12 = BitVec.ofNat 64 F := by
    rw [hsp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hse, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hf0 : fetch image s = some (.base (.ADDI .x2 .x2 0xff0#12)) :=
    fetch0.trans save1_decodes.1
  have hs0 : ordinaryStep s (.base (.ADDI .x2 .x2 0xff0#12)) =
      some (afterAdjust s) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, afterAdjust]
  have ha0 : InstructionAvoids lo hi s (.base (.ADDI .x2 .x2 0xff0#12)) := by
    trivial
  have u2 : (afterAdjust s).getReg .x2 = BitVec.ofNat 64 F := by
    rw [afterAdjust, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide), hsub]
  have u1 : (afterAdjust s).getReg .x1 = s.getReg .x1 := by
    rw [afterAdjust, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hf1 : fetch image (afterAdjust s) = some (.base (.SD .x2 .x1 0#12)) :=
    fetch1.trans save1_decodes.2
  have haddr : (afterAdjust s).getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 F := by
    rw [u2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid ((afterAdjust s).getReg .x2 + signExtend12 0#12) 8 = true := by
    rw [haddr]
    simp only [accessValid, rangeValid, hFnat, hF8]
    have hF8hi : F + 8 ≤ MEMORY_BYTES := by omega
    simp [hF8hi]
  have ha1 : InstructionAvoids lo hi (afterAdjust s) (.base (.SD .x2 .x1 0#12)) := by
    change (((afterAdjust s).getReg .x2 + signExtend12 0#12).toNat + 8 ≤ lo ∨
      hi ≤ ((afterAdjust s).getReg .x2 + signExtend12 0#12).toNat)
    rw [haddr, hFnat]
    omega
  let t := ((afterAdjust s).setMem
    ((afterAdjust s).getReg .x2 + signExtend12 0#12)
    ((afterAdjust s).getReg .x1)).setPC ((afterAdjust s).pc + 4#64)
  have hs1 : ordinaryStep (afterAdjust s) (.base (.SD .x2 .x1 0#12)) = some t := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr, t]
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact SafeSteps.step hf0 hs0 ha0 (SafeSteps.step hf1 hs1 ha1 (.refl _))
  · change (s.pc + 4#64) + 4#64 = s.pc + 8#64
    rw [BitVec.add_assoc]
    rfl
  · dsimp only [t]
    rw [MachineState.getReg_setPC, getReg_setMem, u2]
  · dsimp only [t]
    rw [MachineState.getMem_setPC, haddr,
      MachineState.getMem_setMem_eq, u1]
  · intro r hr
    dsimp only [t]
    rw [MachineState.getReg_setPC, getReg_setMem,
      afterAdjust, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · intro a ha
    dsimp only [t]
    rw [MachineState.getMem_setPC, haddr,
      MachineState.getMem_setMem_ne ha, afterAdjust,
      MachineState.getMem_setPC, MachineState.getMem_setReg]

/-- The old save1 numerical premises alone allow a frame at the VM boundary.
This exact witness prevents accidental use of the old contract as a no-alias
proof. It is not a claim that the actual keygen call stack reaches that frame. -/
theorem old_save1_allows_vm_frame :
    0xe00000 % 8 = 0 ∧ 0x50000 ≤ (0xe00000 : Nat) ∧
    0xe00000 + 16 ≤ MEMORY_BYTES ∧
    ¬ (0xe00000 + 16 ≤ (0xe00000 : Nat) ∨ 0xe05000 ≤ (0xe00000 : Nat)) := by
  decide

#print axioms SafeSteps.erase
#print axioms SafeSteps.trans
#print axioms save1_decodes
#print axioms save1_safe
#print axioms old_save1_allows_vm_frame

end YukonR50.Save1Footprint

end R50Bundle_Save1Footprint


section R50Bundle_VmTransport

/-!
# Bounded, query-preserving transport for a RISC-V interpreter

This module is a reusable proof component, not a certificate for the experimental
image. `Simulation.ordinary` and `Simulation.hash` must be proved for the exact
engine and its memory invariant before `Segment.transport` can be used.

The underlying machine, oracle, memory checks, instruction charges and query
semantics are the unchanged contest definitions. A segment records every HASH
query, including repeats. All lemmas quantify over an arbitrary fixed oracle.

The ordinary execution rewrite follows the established proof technique in
ShrincsGolfCandidate.M167_2832.Machine.Rv (upstream shrincs.golf, Apache-2.0).
-/

namespace YukonR50.VmTransport

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

def queries (H : Hash) : {α : Type} → OracleComp HashSpec α → List Query
  | _, computation => OracleComp.construct (fun _ => [])
      (fun q _ next => q :: next (H q)) computation

def blocks (qs : List Query) : Nat := (qs.map Query.blocks).sum

@[simp] theorem blocks_nil : blocks [] = 0 := rfl
@[simp] theorem blocks_cons (q : Query) (qs : List Query) :
    blocks (q :: qs) = q.blocks + blocks qs := rfl
@[simp] theorem blocks_append (qs rs : List Query) :
    blocks (qs ++ rs) = blocks qs + blocks rs := by
  simp [blocks]

@[simp] theorem queries_pure {α : Type} (H : Hash) (x : α) :
    queries H (pure x : OracleComp HashSpec α) = [] := rfl

theorem queries_hash_bind {α : Type} (H : Hash) (q : Query)
    (continuation : BitVec 256 → OracleComp HashSpec α) :
    queries H (HashSpec.query q >>= continuation) =
      q :: queries H (continuation (H q)) := rfl

theorem queries_map {α β : Type} (H : Hash) (f : α → β)
    (computation : OracleComp HashSpec α) :
    queries H (f <$> computation) = queries H computation := by
  induction computation using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q continuation ih =>
      rw [map_bind]
      change q :: queries H (f <$> continuation (H q)) =
        q :: queries H (continuation (H q))
      rw [ih]

@[simp] theorem charge_zero (e : Execution) : e.charge 0 0 = e := by
  cases e
  simp [Execution.charge]

@[simp] theorem charge_add (e : Execution) (c b c' b' : Nat) :
    (e.charge c b).charge c' b' = e.charge (c' + c) (b' + b) := by
  cases e
  simp [Execution.charge, Nat.add_assoc]

theorem execute_ordinary {image : Image} {s t : MachineState}
    {i : Instruction} (fuel : Nat) (hf : fetch image s = some i)
    (hs : ordinaryStep s i = some t) :
    execute image (fuel + 1) s =
      (fun r => r.charge (instructionCycles i) 0) <$> execute image fuel t := by
  have hne : i ≠ .base .ECALL := by
    rintro rfl
    simp [ordinaryStep] at hs
  cases i with
  | base j =>
      cases j <;> first | exact absurd rfl hne | simp_all [execute]
  | word op rd rs1 rs2 => simp [execute, hf, hs]
  | sraiw rd rs sh => simp [execute, hf, hs]

theorem execute_hash {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) :
    execute image (fuel + 1) s = (do
      let answer ← HashSpec.query (hashInput s)
      (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks)
        (hashInput s).blocks) <$> execute image fuel (writeHash s answer)) := by
  simp [execute, hf, ht, hv, map_eq_bind_pure_comp]

/-- A terminating prefix which has not yet executed HALT. -/
inductive Segment (image : Image) (H : Hash) :
    MachineState → Nat → Nat → List Query → MachineState → Prop where
  | refl (s) : Segment image H s 0 0 [] s
  | ordinary {s t u i n c qs}
      (fetches : fetch image s = some i)
      (steps : ordinaryStep s i = some t)
      (tail : Segment image H t n c qs u) :
      Segment image H s (n + 1) (instructionCycles i + c) qs u
  | hash {s u n c qs}
      (fetches : fetch image s = some (.base .ECALL))
      (tag : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true)
      (tail : Segment image H (writeHash s (H (hashInput s))) n c qs u) :
      Segment image H s (n + 1)
        (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks + c)
        (hashInput s :: qs) u

theorem Segment.trans {image : Image} {H : Hash} {s t u : MachineState}
    {n c m d : Nat} {qs rs : List Query}
    (left : Segment image H s n c qs t)
    (right : Segment image H t m d rs u) :
    Segment image H s (n + m) (c + d) (qs ++ rs) u := by
  induction left with
  | refl => simpa using right
  | ordinary hf hs _ ih =>
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Segment.ordinary hf hs (ih right)
  | hash hf ht hv _ ih =>
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Segment.hash hf ht hv (ih right)

/-- A prefix has exactly its recorded effect and charged compression count. -/
theorem Segment.execute {image : Image} {H : Hash} {s t : MachineState}
    {n c : Nat} {qs : List Query} (run : Segment image H s n c qs t)
    (fuel : Nat) :
    evalWithAnswerFn H (Riscv.execute image (fuel + n) s) =
      (evalWithAnswerFn H (Riscv.execute image fuel t)).charge c (blocks qs) := by
  induction run with
  | refl => simp
  | ordinary hf hs _ ih =>
      rw [← Nat.add_assoc, execute_ordinary _ hf hs, evalWithAnswerFn_map, ih]
      simp
  | @hash s u n c qs hf ht hv _ ih =>
      rw [← Nat.add_assoc, execute_hash _ hf ht hv]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
      change (evalWithAnswerFn H
        (Riscv.execute image (fuel + n) (writeHash s (H (hashInput s))))).charge
          (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks = _
      rw [ih]
      simp

/-- Every repeated or fresh query is retained, in execution order. -/
theorem Segment.query_trace {image : Image} {H : Hash} {s t : MachineState}
    {n c : Nat} {qs : List Query} (run : Segment image H s n c qs t)
    (fuel : Nat) :
    queries H (Riscv.execute image (fuel + n) s) =
      qs ++ queries H (Riscv.execute image fuel t) := by
  induction run with
  | refl => simp
  | ordinary hf hs _ ih =>
      rw [← Nat.add_assoc, execute_ordinary _ hf hs, queries_map, ih]
  | hash hf ht hv _ ih =>
      rw [← Nat.add_assoc, execute_hash _ hf ht hv]
      rw [queries_hash_bind, queries_map, ih]
      rfl

/-- Exact handler obligations. `R` must include the proved no-alias and code
invariants; choosing an arbitrary relation does not discharge these fields. -/
structure Simulation (guest host : Image) (H : Hash)
    (R : MachineState → MachineState → Prop) (K : Nat) : Prop where
  ordinary : ∀ {g g' h i}, R g h → fetch guest g = some i →
    ordinaryStep g i = some g' →
    ∃ h' n c, Segment host H h n c [] h' ∧ n ≤ K ∧ c ≤ K ∧ R g' h'
  hash : ∀ {g h}, R g h → fetch guest g = some (.base .ECALL) →
    g.getReg .x5 = 0 → hashArgumentsValid g = true →
    ∃ h' n c, Segment host H h n c [hashInput g] h' ∧ n ≤ K ∧
      c ≤ K + ORACLE_QUERY_RISCV_CYCLES * (hashInput g).blocks ∧
      R (writeHash g (H (hashInput g))) h'

/-- Bounded stuttering preserves every query and the terminal relation. No
assumption here identifies the experimental engine with the abstract host. -/
theorem Segment.transport {guest host : Image} {H : Hash}
    {R : MachineState → MachineState → Prop} {K : Nat}
    (simulation : Simulation guest host H R K)
    {g g' h : MachineState} {n c : Nat} {qs : List Query}
    (run : Segment guest H g n c qs g') (related : R g h) :
    ∃ h' m d, Segment host H h m d qs h' ∧ m ≤ K * n ∧
      d ≤ K * n + ORACLE_QUERY_RISCV_CYCLES * blocks qs ∧ R g' h' := by
  induction run generalizing h with
  | refl g =>
      exact ⟨h, 0, 0, .refl h, by simp, by simp, related⟩
  | @ordinary g t u i n c qs hf hs tail ih =>
      obtain ⟨h1, m1, d1, head, hm1, hd1, hr1⟩ :=
        simulation.ordinary related hf hs
      obtain ⟨h2, m2, d2, rest, hm2, hd2, hr2⟩ := ih hr1
      refine ⟨h2, m1 + m2, d1 + d2, ?_, ?_, ?_, hr2⟩
      · simpa using head.trans rest
      · simp only [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [Nat.mul_add, Nat.mul_one]
        omega
  | @hash g u n c qs hf ht hv tail ih =>
      obtain ⟨h1, m1, d1, head, hm1, hd1, hr1⟩ :=
        simulation.hash related hf ht hv
      obtain ⟨h2, m2, d2, rest, hm2, hd2, hr2⟩ := ih hr1
      refine ⟨h2, m1 + m2, d1 + d2, ?_, ?_, ?_, hr2⟩
      · simpa using head.trans rest
      · simp only [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [blocks_cons, Nat.mul_add, Nat.mul_one]
        omega

/-- The final HALT is charged, and extra available fuel does not change the
successful result. This closes the official executor once a prefix is proved. -/
theorem Segment.finish {image : Image} {H : Hash} {s t : MachineState}
    {n c : Nat} {qs : List Query} (run : Segment image H s n c qs t)
    (hf : fetch image t = some (.base .ECALL))
    (ht : t.getReg .x5 = 1) (he : t.getReg .x10 = 0) (extra : Nat) :
    evalWithAnswerFn H (Riscv.execute image ((extra + 1) + n) s) =
      { exit := .success, state := t, cycles := c + 1, compressions := blocks qs } ∧
    queries H (Riscv.execute image ((extra + 1) + n) s) = qs := by
  have end_run : Riscv.execute image (extra + 1) t =
      pure { exit := .success, state := t, cycles := 1, compressions := 0 } := by
    simp [Riscv.execute, hf, ht, he]
  constructor
  · rw [run.execute (extra + 1), end_run]
    simp [evalWithAnswerFn_pure, Execution.charge]
  · rw [run.query_trace (extra + 1), end_run]
    simp

/-- Byte equality outside a reserved, half-open interval. -/
def EqualOutside (lo hi : Nat) (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < lo ∨ hi ≤ a.toNat →
    s.getByte a = t.getByte a

theorem EqualOutside.readBuffer {lo hi a n : Nat} {s t : MachineState}
    (equal : EqualOutside lo hi s t) (away : a + n ≤ lo ∨ hi ≤ a)
    (range : a + n ≤ MEMORY_BYTES) :
    Riscv.readBuffer s a n = Riscv.readBuffer t a n := by
  unfold Riscv.readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi'
  have hir : i < n := Finset.mem_range.mp hi'
  have memory_lt : MEMORY_BYTES < 2 ^ 64 := by decide
  have address_lt : a + i < 2 ^ 64 := by omega
  rw [equal (BitVec.ofNat 64 (a + i)) (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt address_lt]
    omega)]

/-- Identical HASH operands and non-aliasing input bytes imply the identical
oracle query, including its block length. -/
theorem EqualOutside.hashInput {lo hi : Nat} {s t : MachineState}
    (equal : EqualOutside lo hi s t)
    (ha : s.getReg .x10 = t.getReg .x10)
    (hn : s.getReg .x11 = t.getReg .x11)
    (away : (s.getReg .x10).toNat +
      64 * ((s.getReg .x11).toNat / 64 - 1 + 1) ≤ lo ∨
      hi ≤ (s.getReg .x10).toNat)
    (range : (s.getReg .x10).toNat +
      64 * ((s.getReg .x11).toNat / 64 - 1 + 1) ≤ MEMORY_BYTES) :
    Riscv.hashInput s = Riscv.hashInput t := by
  unfold Riscv.hashInput
  have same := equal.readBuffer away range
  rw [ha, hn] at same
  rw [ha, hn]
  exact congrArg (fun b => (⟨(t.getReg .x11).toNat / 64 - 1, b⟩ : Query)) same

private theorem execute_failed_ordinary {image : Image} {s : MachineState}
    {i : Instruction} (fuel : Nat) (hf : fetch image s = some i)
    (hne : i ≠ .base .ECALL) (hs : ordinaryStep s i = none) :
    Riscv.execute image (fuel + 1) s =
      pure { exit := .failure, state := s, cycles := 1, compressions := 0 } := by
  cases i with
  | base j =>
      cases j <;> first | exact absurd rfl hne | simp_all [execute]
  | word op rd rs1 rs2 => simp [ordinaryStep] at hs
  | sraiw rd rs sh => simp [ordinaryStep] at hs

/-- A successful official execution has an actual finite prefix ending at
HALT. Thus an existing universal success theorem can supply a transport trace;
the separate no-alias invariant is still required. -/
theorem success_has_segment (image : Image) (H : Hash) (fuel : Nat)
    (s : MachineState)
    (success : (evalWithAnswerFn H (Riscv.execute image fuel s)).exit = .success) :
    ∃ t n c qs, Segment image H s n c qs t ∧ n < fuel ∧
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 := by
  classical
  induction fuel generalizing s with
  | zero => simp [Riscv.execute] at success
  | succ fuel ih =>
      cases hf : fetch image s with
      | none => simp [Riscv.execute, hf] at success
      | some i =>
          rcases Classical.em (i = .base .ECALL) with hecall | hecall
          · subst i
            by_cases hz : s.getReg .x5 = 0#64
            · by_cases hv : hashArgumentsValid s = true
              · rw [execute_hash fuel hf hz hv] at success
                simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map,
                  Execution.charge] at success
                change (evalWithAnswerFn H (Riscv.execute image fuel
                  (writeHash s (H (hashInput s))))).exit = .success at success
                obtain ⟨t, n, c, qs, run, hn, halt, tag, code⟩ := ih _ success
                exact ⟨t, n + 1, ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks + c,
                  hashInput s :: qs, .hash hf hz hv run, by omega, halt, tag, code⟩
              · simp [Riscv.execute, hf, hz, hv] at success
            · by_cases ht : s.getReg .x5 = 1#64
              · by_cases he : s.getReg .x10 = 0#64
                · exact ⟨s, 0, 0, [], .refl s, by omega, hf, ht, he⟩
                · simp [Riscv.execute, hf, hz, ht, he] at success
              · simp [Riscv.execute, hf, hz, ht] at success
          · cases hs : ordinaryStep s i with
            | none =>
                rw [execute_failed_ordinary fuel hf hecall hs] at success
                simp at success
            | some next =>
                rw [execute_ordinary fuel hf hs] at success
                simp only [evalWithAnswerFn_map, Execution.charge] at success
                obtain ⟨t, n, c, qs, run, hn, halt, tag, code⟩ := ih next success
                exact ⟨t, n + 1, instructionCycles i + c, qs,
                  .ordinary hf hs run, by omega, halt, tag, code⟩

#print axioms Segment.execute
#print axioms Segment.query_trace
#print axioms Segment.transport
#print axioms Segment.finish
#print axioms EqualOutside.readBuffer
#print axioms EqualOutside.hashInput
#print axioms success_has_segment

end YukonR50.VmTransport

end R50Bundle_VmTransport


section R50Bundle_VmAccess

/-! Access separation is transported from the official decoded instruction to
its classified Micro. This is an interface lemma, not an assertion that all
original keygen instructions avoid the reserved region. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.Save1Footprint
open YukonR50.VmTransport

def MicroAvoids (lo hi : Nat) (s : MachineState) : Micro → Prop
  | .load kind _ rs off =>
      (s.getReg rs + off).toNat + kind.width ≤ lo ∨ hi ≤ (s.getReg rs + off).toNat
  | .store kind rs _ off =>
      (s.getReg rs + off).toNat + kind.width ≤ lo ∨ hi ≤ (s.getReg rs + off).toNat
  | _ => True

theorem classify_avoids (i : Instruction) (m : Micro) (s : MachineState) (lo hi : Nat)
    (classified : classify i = some m) (away : InstructionAvoids lo hi s i) :
    MicroAvoids lo hi s m := by
  cases i with
  | base instruction =>
      cases instruction <;> simp only [classify, Option.some.injEq] at classified
      all_goals cases classified
      all_goals simpa only [InstructionAvoids, MicroAvoids, memAccess,
        LoadKind.width, StoreKind.width] using away
  | word op rd rs1 rs2 =>
      simp only [classify, Option.some.injEq] at classified
      cases classified
      exact True.intro
  | sraiw rd rs sh =>
      simp only [classify, Option.some.injEq] at classified
      cases classified
      exact True.intro
#print axioms classify_avoids

private theorem nat_access_outside (n width : Nat) (positive : 0 < width)
    (away : n + width ≤ 0xe00000 ∨ 0xe05000 ≤ n) :
    n < 0xe00000 ∨ 0xe05000 ≤ n := by omega

theorem load_avoids_address (kind : LoadKind) (rd rs : Reg) (off : Word) (s : MachineState)
    (away : MicroAvoids 0xe00000 0xe05000 s (.load kind rd rs off)) :
    OutsideReserve (s.getReg rs + off) := by
  have positive : 0 < kind.width := by cases kind <;> decide
  exact nat_access_outside _ _ positive away
#print axioms load_avoids_address

theorem store_avoids_address (kind : StoreKind) (rs rt : Reg) (off : Word) (s : MachineState)
    (away : MicroAvoids 0xe00000 0xe05000 s (.store kind rs rt off)) :
    OutsideReserve (s.getReg rs + off) := by
  have positive : 0 < kind.width := by cases kind <;> decide
  exact nat_access_outside _ _ positive away
#print axioms store_avoids_address

/-- Every exact ordinary native block yields a query-free official segment. -/
theorem steps_to_segment {image : Image} (H : Hash) {s t : MachineState} {n c : Nat}
    (steps : Steps image s n c t) : Segment image H s n c [] t := by
  induction steps with
  | refl => exact .refl _
  | step hf hs tail ih => exact .ordinary hf hs ih
#print axioms steps_to_segment

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmAccess


section R50Bundle_VmSmallArithmetic

/-! Pure Nat bounds, isolated from all MachineState/BitVec hypotheses. -/
namespace ShrincsGolfCandidate.R50.SemanticVm

theorem small_record_mod (n : Nat) (hn : n < 914) :
    (((4096 + 4 * n) % 18446744073709551616 * 2) % 18446744073709551616 +
      14672128 % 18446744073709551616) % 18446744073709551616 = 14680320 + 8 * n := by
  have h1 : 4096 + 4 * n < 18446744073709551616 := by omega
  have h2 : (4096 + 4 * n) * 2 < 18446744073709551616 := by omega
  have h3 : (4096 + 4 * n) * 2 + 14672128 < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt (by decide : 14672128 < 18446744073709551616), Nat.mod_eq_of_lt h3]
  omega
#print axioms small_record_mod

theorem small_slot_mod (n : Nat) (hn : n < 256) :
    (((n % 18446744073709551616) * 8) % 18446744073709551616 +
      14680064 % 18446744073709551616) % 18446744073709551616 = n * 8 + 14680064 := by
  have h0 : n < 18446744073709551616 := by omega
  have h1 : n * 8 < 18446744073709551616 := by omega
  have h2 : n * 8 + 14680064 < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt (by decide : 14680064 < 18446744073709551616), Nat.mod_eq_of_lt h2]
#print axioms small_slot_mod

theorem small_slot_range (n : Nat) (hn : n < 256) :
    n * 8 + 14680064 + 8 ≤ 16777216 ∧ (n * 8 + 14680064) % 8 = 0 := by omega
#print axioms small_slot_range

theorem small_offset_mod (n off width : Nat)
    (hb : n + off + width ≤ 16777216) (ha : (n + off) % width = 0) :
    (n + off % 18446744073709551616) % 18446744073709551616 + width ≤ 16777216 ∧
    (n + off % 18446744073709551616) % 18446744073709551616 % width = 0 := by
  have h0 : off < 18446744073709551616 := by omega
  have h1 : n + off < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1]
  exact ⟨hb, ha⟩
#print axioms small_offset_mod

theorem small_record_align (n : Nat) : (14680320 + 8 * n) % 8 = 0 := by omega
#print axioms small_record_align

theorem small_record_byte (n off : Nat) (hn : n < 914) (ho : off < 4) :
    14680320 + 8 * n + off + 1 ≤ 16777216 ∧ (14680320 + 8 * n + off) % 1 = 0 := by omega
#print axioms small_record_byte

theorem small_record_word (n : Nat) (hn : n < 914) :
    14680320 + 8 * n + 4 + 4 ≤ 16777216 ∧ (14680320 + 8 * n + 4) % 4 = 0 := by omega
#print axioms small_record_word
end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmSmallArithmetic


section R50Bundle_VmFetchBoundsDiagnostic

namespace ShrincsGolfCandidate.R50.SemanticVm.FetchBoundsDiagnostic
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.R50.SemanticVm

theorem register_rewrite (s : MachineState) (i : Fin 914)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x1000 + 4 * i.val))
    (h18 : s.getReg .x18 = 0xdfe100#64) :
    recAddress s = ((BitVec.ofNat 64 (0x1000 + 4 * i.val)) <<< (1 : Nat)) + 0xdfe100#64 := by
  change (s.getReg .x9 <<< (1 : Nat)) + s.getReg .x18 = _
  rw [h9, h18]
#print axioms register_rewrite

theorem add_nat (x y : Word) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 64 :=
  BitVec.toNat_add x y
#print axioms add_nat

theorem shift_nat (x : Word) : (x <<< (1 : Nat)).toNat = (x.toNat <<< 1) % 2 ^ 64 :=
  BitVec.toNat_shiftLeft
#print axioms shift_nat

theorem of_nat (n : Nat) : (BitVec.ofNat 64 n).toNat = n % 2 ^ 64 :=
  BitVec.toNat_ofNat n 64
#print axioms of_nat

theorem rewritten_record_nat (s : MachineState) (i : Fin 914)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x1000 + 4 * i.val))
    (h18 : s.getReg .x18 = 0xdfe100#64) :
    (recAddress s).toNat = 0xe00100 + 8 * i.val := by
  rw [register_rewrite s i h9 h18]
  rw [add_nat, shift_nat, of_nat, of_nat, Nat.shiftLeft_eq]
  exact small_record_mod i.val i.isLt
#print axioms rewritten_record_nat
end ShrincsGolfCandidate.R50.SemanticVm.FetchBoundsDiagnostic

end R50Bundle_VmFetchBoundsDiagnostic


section R50Bundle_R50VmFetchBounds

/-! Word-level fetch bounds use pure Nat helper certificates; no omega runs in
a context containing machine-register or memory equalities. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem record_address_nat (s : MachineState) (i : Fin 914)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x1000 + 4 * i.val))
    (h18 : s.getReg .x18 = 0xdfe100#64) :
    (recAddress s).toNat = 0xe00100 + 8 * i.val := by
  exact FetchBoundsDiagnostic.rewritten_record_nat s i h9 h18
#print axioms record_address_nat

theorem byte_slot_valid (b : Byte) :
    accessValid ((b.zeroExtend 64 <<< 3) + registerBase) 8 = true := by
  have hn : ((b.zeroExtend 64 <<< 3) + registerBase).toNat = b.toNat * 8 + 14680064 := by
    change (((b.setWidth 64) <<< (3 : Nat)) + BitVec.ofNat 64 14680064).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    exact small_slot_mod b.toNat b.isLt
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES, hn]
  exact small_slot_range b.toNat b.isLt
#print axioms byte_slot_valid

theorem small_offset_valid (a : Word) (off width : Nat)
    (hbound : a.toNat + off + width ≤ MEMORY_BYTES)
    (halign : (a.toNat + off) % width = 0) :
    accessValid (a + BitVec.ofNat 64 off) width = true := by
  change (decide ((a + BitVec.ofNat 64 off).toNat + width ≤ MEMORY_BYTES) &&
    decide ((a + BitVec.ofNat 64 off).toNat % width = 0)) = true
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  exact small_offset_mod a.toNat off width hbound halign
#print axioms small_offset_valid
end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_R50VmFetchBounds


section R50Bundle_R50VmFetch

namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem shifted_alignment (x y : Word) :
    ((x <<< (1 : Nat)) + y).toNat % 8 = (x.toNat <<< 1 + y.toNat) % 8 := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  exact (Nat.add_mod _ _ _).symm
#print axioms shifted_alignment

theorem fetch_valid (s : MachineState) (i : Fin 914)
    (h8 : s.getReg .x8 = registerBase)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x1000 + 4 * i.val))
    (h18 : s.getReg .x18 = 0xdfe100#64) : fetchSym.res.obligs s := by
  have hr := record_address_nat s i h9 h18
  have ha : (recAddress s).toNat % 8 = 0 := by
    rw [hr]
    exact small_record_align i.val
  have ha' : ((s.getReg .x9).toNat <<< 1 + (s.getReg .x18).toNat) % 8 = 0 :=
    (shifted_alignment (s.getReg .x9) (s.getReg .x18)).symm.trans ha
  have hb0 := small_record_byte i.val 0 i.isLt (by decide)
  have hv0 : accessValid (recAddress s) 1 = true := by
    simpa using small_offset_valid (recAddress s) 0 1
      (by rw [hr]; exact hb0.1) (by rw [hr]; exact hb0.2)
  have hb1 := small_record_byte i.val 1 i.isLt (by decide)
  have hv1 : accessValid (recAddress s + 1#64) 1 = true := by
    exact small_offset_valid (recAddress s) 1 1
      (by rw [hr]; exact hb1.1) (by rw [hr]; exact hb1.2)
  have hb2 := small_record_byte i.val 2 i.isLt (by decide)
  have hv2 : accessValid (recAddress s + 2#64) 1 = true := by
    exact small_offset_valid (recAddress s) 2 1
      (by rw [hr]; exact hb2.1) (by rw [hr]; exact hb2.2)
  have hb3 := small_record_byte i.val 3 i.isLt (by decide)
  have hv3 : accessValid (recAddress s + 3#64) 1 = true := by
    exact small_offset_valid (recAddress s) 3 1
      (by rw [hr]; exact hb3.1) (by rw [hr]; exact hb3.2)
  have hw := small_record_word i.val i.isLt
  have hv4 : accessValid (recAddress s + 4#64) 4 = true :=
    small_offset_valid (recAddress s) 4 4 (by rw [hr]; exact hw.1) (by rw [hr]; exact hw.2)
  have hs2 : accessValid (slotAddress s 2) 8 = true := by
    simpa only [slotAddress, recByte, h8] using
      byte_slot_valid (extractByte (s.getMem (recAddress s)) 2)
  have hs3 : accessValid (slotAddress s 3) 8 = true := by
    simpa only [slotAddress, recByte, h8] using
      byte_slot_valid (extractByte (s.getMem (recAddress s)) 3)
  simp only [slotAddress, recByte, recAddress] at ha hv0 hv1 hv2 hv3 hv4 hs2 hs3
  simp [Result.obligs, fetchSym.res, Oblig.all, Oblig.holds, Addr.eval,
    E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord,
    ha', hv0, hv1, hv2, hv3, hv4, hs2, hs3]

#print axioms fetch_valid

/-- The dynamic fetch theorem now has no symbolic-obligation premise. It is
still a local native result; record/guest-operand correspondence and the old
keygen's all-path reserved-memory exclusion are separate obligations. -/
theorem fetch_at_index {image : Image} (hc : CodeAt image 0x119c#64 fetchWords)
    (s : MachineState) (hpc : s.pc = 0x119c#64) (i : Fin 914)
    (h8 : s.getReg .x8 = registerBase)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x1000 + 4 * i.val))
    (h18 : s.getReg .x18 = 0xdfe100#64) :
    ∃ t, Steps image s 20 20 t ∧
      t.pc = ((recByte s 0 <<< 2) + s.getReg .x21) &&& ~~~1#64 ∧
      t.getReg .x6 = slotAddress s 1 ∧
      t.getReg .x7 = s.getMem (slotAddress s 2) ∧
      t.getReg .x28 = s.getMem (slotAddress s 3) ∧
      t.getReg .x29 = (extractWord32 (s.getMem (recAddress s)) 1).signExtend 64 ∧
      t.getReg .x31 = s.getMem (slotAddress s 3) ||| (extractWord32 (s.getMem (recAddress s)) 1).signExtend 64 ∧
      t.getReg .x19 = s.getReg .x9 + 4#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x21 = s.getReg .x21 ∧
      (∀ a, t.getMem a = s.getMem a) :=
  fetch_spec hc s hpc (fetch_valid s i h8 h9 h18)

/-- Full native register frame for the shared writeback block. -/
theorem writeback_full {image : Image} (hc : CodeAt image 0x11ec#64 writeWords)
    (s : MachineState) (hpc : s.pc = 0x11ec#64)
    (h8 : s.getReg .x8 = registerBase) (hd : accessValid (s.getReg .x6) 8 = true) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x119c#64 ∧
      t.getReg .x9 = s.getReg .x19 ∧
      (∀ r, r ≠ .x9 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = if a = registerBase then 0#64 else
        if a = s.getReg .x6 then s.getReg .x10 else s.getMem a) := by
  have hv : accessValid registerBase 8 = true := by decide
  have ho : writeSym.res.obligs s := by
    simp [Result.obligs, writeSym.res, Oblig.all, Oblig.holds, Addr.eval,
      E.eval, BinOp.eval, h8, hd, hv]
  refine ⟨writeSym.res.toState s, symRun_sound writeSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, writeSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro r hr; cases r <;> simp_all [Result.toState, SymState.toState, writeSym.res,
      RegFile.get, MachineState.getReg, E.eval]
  · intro a
    simp [Result.toState, SymState.toState, writeSym.res, memEval, Addr.eval,
      E.eval, BinOp.eval, h8, MachineState.getMem]


end ShrincsGolfCandidate.R50.SemanticVm

#print axioms ShrincsGolfCandidate.R50.SemanticVm.fetch_valid
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fetch_at_index
#print axioms ShrincsGolfCandidate.R50.SemanticVm.writeback_full

end R50Bundle_R50VmFetch


section R50Bundle_VmFetchOperands

/-! Composition of exact native fetch with record packing and the architectural
register relation. Native boot must still establish the selected record word. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.Records

theorem record_bounds_mem (r : Record) (hr : r ∈ records) :
    r.op < 33 ∧ r.rd < 32 ∧ r.rs1 < 32 ∧ r.rs2 < 32 ∧ r.imm < 2 ^ 32 := by
  have h := List.all_eq_true.mp record_bounds.2.2.2 r hr
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-- All operand reads match the actual normalized original instruction fields. -/
theorem fetch_operands (guest host : MachineState) (r : Record) (hr : r ∈ records)
    (i : Fin 914) (hpc : host.pc = 0x119c#64)
    (h8 : host.getReg .x8 = registerBase) (h9 : host.getReg .x9 = guest.pc)
    (hguestpc : guest.pc = BitVec.ofNat 64 (0x1000 + 4 * i.val))
    (h18 : host.getReg .x18 = 0xdfe100#64) (h21 : host.getReg .x21 = 0x11fc#64)
    (hrecord : host.getMem (recAddress host) = recordWord r)
    (hregs : RegistersAgree guest host) :
    ∃ out, Steps vmImage host 20 20 out ∧
      out.pc = ((BitVec.ofNat 64 (handlerOffset r.op) <<< 2) + 0x11fc#64) &&& ~~~1#64 ∧
      out.getReg .x6 = registerAddress (recordReg r.rd) ∧
      out.getReg .x7 = guest.getReg (recordReg r.rs1) ∧
      out.getReg .x28 = guest.getReg (recordReg r.rs2) ∧
      out.getReg .x29 = recordImm r ∧
      out.getReg .x31 = guest.getReg (recordReg r.rs2) ||| recordImm r ∧
      out.getReg .x19 = guest.pc + 4#64 ∧
      out.getReg .x8 = registerBase ∧ out.getReg .x9 = guest.pc ∧
      out.getReg .x18 = 0xdfe100#64 ∧ out.getReg .x21 = 0x11fc#64 ∧
      RegistersAgree guest out ∧ (∀ a, out.getMem a = host.getMem a) := by
  have hbounds := record_bounds_mem r hr
  obtain ⟨b0, b1, b2, b3, bi⟩ := record_state_fields host r hrecord (record_fields_mem r hr)
  have slot1 : slotAddress host 1 = registerAddress (recordReg r.rd) := by
    rw [slotAddress, b1, h8]
    exact record_slot_address r.rd hbounds.2.1
  have slot2 : slotAddress host 2 = registerAddress (recordReg r.rs1) := by
    rw [slotAddress, b2, h8]
    exact record_slot_address r.rs1 hbounds.2.2.1
  have slot3 : slotAddress host 3 = registerAddress (recordReg r.rs2) := by
    rw [slotAddress, b3, h8]
    exact record_slot_address r.rs2 hbounds.2.2.2.1
  obtain ⟨out, hs, hp, h6, h7, h28, h29, h31, h19, ho8, ho9, ho18, ho21, hm⟩ :=
    fetch_at_index fetch_at host hpc i h8 (h9.trans hguestpc) h18
  refine ⟨out, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm⟩
  · simpa only [b0, h21] using hp
  · rw [h6, slot1]
  · rw [h7, slot2]
    exact hregs _
  · rw [h28, slot3]
    exact hregs _
  · rw [h29, bi]
  · rw [h31, slot3, bi, hregs]
  · rw [h19, h9]
  · exact ho8.trans h8
  · exact ho9.trans h9
  · exact ho18.trans h18
  · exact ho21.trans h21
  · intro reg
    rw [hm]
    exact hregs reg

#print axioms record_bounds_mem
#print axioms fetch_operands
end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmFetchOperands


section R50Bundle_VmOriginalCode

/-! Successful instruction fetches in the exact frozen original code supply a
real Fin914 index. All machine decoding is the unchanged official decoder;
no unchecked PC/word interpretation is assumed by the native simulation. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.Records

def originalWordAt (i : Fin 914) : BitVec 32 :=
  BitVec.ofNat 32 (guestWords[i.val]'(by rw [guest_words_length]; exact i.isLt))

def OriginalCode (image : Image) : Prop :=
  image.code = guestWords.map (BitVec.ofNat 32)

private theorem aligned_pc (n : Nat) (lower : 4096 ≤ n) (align : n % 4 = 0) :
    n = 4096 + 4 * ((n - 4096) / 4) := by omega

theorem original_fetch_index {image : Image} (code : OriginalCode image)
    (s : MachineState) (instruction : Instruction) (fetched : fetch image s = some instruction) :
    ∃ i : Fin 914, s.pc = BitVec.ofNat 64 (0x1000 + 4 * i.val) ∧
      decodeInstruction (originalWordAt i) = some instruction := by
  change image.code = guestWords.map (BitVec.ofNat 32) at code
  simp only [fetch, code, List.getElem?_map] at fetched
  split at fetched
  · rename_i valid
    cases word : guestWords[(s.pc.toNat - 0x1000) / 4]? with
    | none => simp only [word, Option.map_none] at fetched; cases fetched
    | some w =>
        simp only [word, Option.map_some] at fetched
        obtain ⟨bound, selected⟩ := List.getElem?_eq_some_iff.mp word
        let index : Fin 914 := ⟨(s.pc.toNat - 0x1000) / 4, by
          rw [guest_words_length] at bound
          exact bound⟩
        have pcNat := aligned_pc s.pc.toNat valid.1 valid.2
        refine ⟨index, ?_, ?_⟩
        · apply BitVec.eq_of_toNat_eq
          change s.pc.toNat = (BitVec.ofNat 64 (4096 + 4 * ((s.pc.toNat - 4096) / 4))).toNat
          rw [BitVec.toNat_ofNat, ← pcNat, Nat.mod_eq_of_lt s.pc.isLt]
        · change decodeInstruction (BitVec.ofNat 32 (guestWords[(s.pc.toNat - 4096) / 4]'bound)) = _
          rw [selected]
          exact fetched
  · cases fetched
#print axioms original_fetch_index

theorem original_classify (i : Fin 914) (instruction : Instruction)
    (decoded : decodeInstruction (originalWordAt i) = some instruction) :
    recordMicro (recordAt i) = classify instruction := by
  rw [recordAt, record_micro_at]
  change (decodeInstruction (originalWordAt i)).bind classify = _
  rw [decoded]
  rfl
#print axioms original_classify

theorem record_ecall_flag (i : Fin 914) :
    ((recordAt i).op == 8) =
      (guestWords[i.val]'(by rw [guest_words_length]; exact i.isLt) == 115) := by
  have hr : i.val < records.length := by rw [records_length]; exact i.isLt
  have hw : i.val < guestWords.length := by rw [guest_words_length]; exact i.isLt
  have h := congrArg (fun xs : List Bool => xs[i.val]?) record_ecall_positions
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hr,
    List.getElem?_eq_getElem hw, Option.map_some, Option.some.injEq, recordAt] using h
#print axioms record_ecall_flag

theorem record_ecall_word (i : Fin 914) (ecall : (recordAt i).op = 8) :
    originalWordAt i = 0x73#32 := by
  have h := record_ecall_flag i
  rw [ecall] at h
  have word : guestWords[i.val]'(by rw [guest_words_length]; exact i.isLt) = 115 := by
    simpa using h.symm
  unfold originalWordAt
  rw [word]
#print axioms record_ecall_word

theorem record_micro_none (r : Record) (bound : r.op < 33)
    (unclassified : recordMicro r = none) : r.op = 8 := by
  rcases r with ⟨op, d, a, b, u⟩
  interval_cases op <;> simp_all [recordMicro]
#print axioms record_micro_none

/-- A successful original ordinary step always has its matching classified
record. The only None class in the normalized table is an actual ECALL. -/
theorem original_ordinary_record (i : Fin 914) (instruction : Instruction)
    (guest next : MachineState)
    (decoded : decodeInstruction (originalWordAt i) = some instruction)
    (step : ordinaryStep guest instruction = some next) :
    ∃ m, recordMicro (recordAt i) = some m ∧ classify instruction = some m ∧
      m.exec guest = some next := by
  have correspondence := original_classify i instruction decoded
  cases classified : recordMicro (recordAt i) with
  | none =>
      have isEcall := record_micro_none (recordAt i)
        (record_bounds_mem (recordAt i) (recordAt_mem i)).1 classified
      rw [record_ecall_word i isEcall] at decoded
      have ii : instruction = .base .ECALL := (Option.some.inj decoded).symm
      subst instruction
      simp [ordinaryStep] at step
  | some m =>
      have ci : classify instruction = some m := correspondence.symm.trans classified
      exact ⟨m, rfl, ci, (classify_sound ci guest).symm.trans step⟩
#print axioms original_ordinary_record

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmOriginalCode


section R50Bundle_VmImageLink

/-! Exact links from the frozen guest/image data to official program loading.
The image replacement is parameterized by the unchanged sibling images, so
no signer/verifier optimization is silently included in the VM candidate. -/
namespace YukonR50.VmImageLink
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolfCandidate.S2769.Machine
open YukonR50.BootLoaded
set_option maxRecDepth 8000

def replaceKeygen (images : Program → Image) : Program → Image
  | .keygen => vmImage
  | .sign => images .sign
  | .verify => images .verify

theorem keygen_code : OriginalCode keygenImage := by
  unfold OriginalCode
  decide +kernel
#print axioms keygen_code

theorem keygen_data : keygenImage.data = guestData := by decide +kernel
#print axioms keygen_data

theorem keygen_data_base : dataBase keygenImage = dataBase originalMemoryImage := by
  simp only [dataBase, keygen_data, originalMemoryImage]
#print axioms keygen_data_base

theorem original_initial (sk : SecretKey) :
    initialState submission69 .keygen sk = originalInit sk := by
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) keygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) = originalInit sk
  rw [keygen_data_base, keygen_data]
  rfl
#print axioms original_initial

theorem replacement_initial (images : Program → Image) (sizes : Sizes) (sk : SecretKey) :
    initialState ⟨sizes, layout69, replaceKeygen images⟩ .keygen sk = vmStart sk := by rfl
#print axioms replacement_initial

end YukonR50.VmImageLink

end R50Bundle_VmImageLink


section R50Bundle_R50VmControl

namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! Exact branch and control blocks for the compact VM2 engine. -/
def branchBeqWords : List (BitVec 32) := [ 0xfc38863#32 ]
shrincs_block branchBeqSym := symRun {} branchBeqWords 0x1224#64 2
theorem branchBeq_at : CodeAt vmImage 0x1224#64 branchBeqWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change branchBeqWords <+: vmCode.drop 137
  decide +kernel
theorem branchBeq_spec {image : Image} (hc : CodeAt image 0x1224#64 branchBeqWords)
    (s : MachineState) (hpc : s.pc = 0x1224#64) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if CmpOp.eval .eq (s.getReg .x7) (s.getReg .x28)
        then 0x1314#64 else 0x1228#64) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : branchBeqSym.res.obligs s := by simp [Result.obligs, branchBeqSym.res, Oblig.all]
  refine ⟨branchBeqSym.res.toState s, symRun_sound branchBeqSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl

def fallBeqWords : List (BitVec 32) := [ 0xfcdff06f#32 ]
shrincs_block fallBeqSym := symRun {} fallBeqWords 0x1228#64 2
theorem fallBeq_at : CodeAt vmImage 0x1228#64 fallBeqWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fallBeqWords <+: vmCode.drop 138
  decide +kernel
theorem fallBeq_spec {image : Image} (hc : CodeAt image 0x1228#64 fallBeqWords)
    (s : MachineState) (hpc : s.pc = 0x1228#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x11f4#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : fallBeqSym.res.obligs s := by simp [Result.obligs, fallBeqSym.res, Oblig.all]
  refine ⟨fallBeqSym.res.toState s, symRun_sound fallBeqSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl

def branchBneWords : List (BitVec 32) := [ 0xbc39663#32 ]
shrincs_block branchBneSym := symRun {} branchBneWords 0x1268#64 2
theorem branchBne_at : CodeAt vmImage 0x1268#64 branchBneWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change branchBneWords <+: vmCode.drop 154
  decide +kernel
theorem branchBne_spec {image : Image} (hc : CodeAt image 0x1268#64 branchBneWords)
    (s : MachineState) (hpc : s.pc = 0x1268#64) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if CmpOp.eval .ne (s.getReg .x7) (s.getReg .x28)
        then 0x1314#64 else 0x126c#64) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : branchBneSym.res.obligs s := by simp [Result.obligs, branchBneSym.res, Oblig.all]
  refine ⟨branchBneSym.res.toState s, symRun_sound branchBneSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl

def fallBneWords : List (BitVec 32) := [ 0xf89ff06f#32 ]
shrincs_block fallBneSym := symRun {} fallBneWords 0x126c#64 2
theorem fallBne_at : CodeAt vmImage 0x126c#64 fallBneWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fallBneWords <+: vmCode.drop 155
  decide +kernel
theorem fallBne_spec {image : Image} (hc : CodeAt image 0x126c#64 fallBneWords)
    (s : MachineState) (hpc : s.pc = 0x126c#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x11f4#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : fallBneSym.res.obligs s := by simp [Result.obligs, fallBneSym.res, Oblig.all]
  refine ⟨fallBneSym.res.toState s, symRun_sound fallBneSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl

def branchBgeWords : List (BitVec 32) := [ 0x5c3de63#32 ]
shrincs_block branchBgeSym := symRun {} branchBgeWords 0x12b8#64 2
theorem branchBge_at : CodeAt vmImage 0x12b8#64 branchBgeWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change branchBgeWords <+: vmCode.drop 174
  decide +kernel
theorem branchBge_spec {image : Image} (hc : CodeAt image 0x12b8#64 branchBgeWords)
    (s : MachineState) (hpc : s.pc = 0x12b8#64) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if CmpOp.eval .ge (s.getReg .x7) (s.getReg .x28)
        then 0x1314#64 else 0x12bc#64) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : branchBgeSym.res.obligs s := by simp [Result.obligs, branchBgeSym.res, Oblig.all]
  refine ⟨branchBgeSym.res.toState s, symRun_sound branchBgeSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl

def fallBgeWords : List (BitVec 32) := [ 0xf39ff06f#32 ]
shrincs_block fallBgeSym := symRun {} fallBgeWords 0x12bc#64 2
theorem fallBge_at : CodeAt vmImage 0x12bc#64 fallBgeWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fallBgeWords <+: vmCode.drop 175
  decide +kernel
theorem fallBge_spec {image : Image} (hc : CodeAt image 0x12bc#64 fallBgeWords)
    (s : MachineState) (hpc : s.pc = 0x12bc#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x11f4#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : fallBgeSym.res.obligs s := by simp [Result.obligs, fallBgeSym.res, Oblig.all]
  refine ⟨fallBgeSym.res.toState s, symRun_sound fallBgeSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl

def branchBltuWords : List (BitVec 32) := [ 0x5c3e063#32 ]
shrincs_block branchBltuSym := symRun {} branchBltuWords 0x12d4#64 2
theorem branchBltu_at : CodeAt vmImage 0x12d4#64 branchBltuWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change branchBltuWords <+: vmCode.drop 181
  decide +kernel
theorem branchBltu_spec {image : Image} (hc : CodeAt image 0x12d4#64 branchBltuWords)
    (s : MachineState) (hpc : s.pc = 0x12d4#64) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if CmpOp.eval .ltu (s.getReg .x7) (s.getReg .x28)
        then 0x1314#64 else 0x12d8#64) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : branchBltuSym.res.obligs s := by simp [Result.obligs, branchBltuSym.res, Oblig.all]
  refine ⟨branchBltuSym.res.toState s, symRun_sound branchBltuSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl

def fallBltuWords : List (BitVec 32) := [ 0xf1dff06f#32 ]
shrincs_block fallBltuSym := symRun {} fallBltuWords 0x12d8#64 2
theorem fallBltu_at : CodeAt vmImage 0x12d8#64 fallBltuWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fallBltuWords <+: vmCode.drop 182
  decide +kernel
theorem fallBltu_spec {image : Image} (hc : CodeAt image 0x12d8#64 fallBltuWords)
    (s : MachineState) (hpc : s.pc = 0x12d8#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x11f4#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : fallBltuSym.res.obligs s := by simp [Result.obligs, fallBltuSym.res, Oblig.all]
  refine ⟨fallBltuSym.res.toState s, symRun_sound fallBltuSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl

def branchBgeuWords : List (BitVec 32) := [ 0x3c3f863#32 ]
shrincs_block branchBgeuSym := symRun {} branchBgeuWords 0x12e4#64 2
theorem branchBgeu_at : CodeAt vmImage 0x12e4#64 branchBgeuWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change branchBgeuWords <+: vmCode.drop 185
  decide +kernel
theorem branchBgeu_spec {image : Image} (hc : CodeAt image 0x12e4#64 branchBgeuWords)
    (s : MachineState) (hpc : s.pc = 0x12e4#64) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if CmpOp.eval .geu (s.getReg .x7) (s.getReg .x28)
        then 0x1314#64 else 0x12e8#64) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : branchBgeuSym.res.obligs s := by simp [Result.obligs, branchBgeuSym.res, Oblig.all]
  refine ⟨branchBgeuSym.res.toState s, symRun_sound branchBgeuSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl

def fallBgeuWords : List (BitVec 32) := [ 0xf0dff06f#32 ]
shrincs_block fallBgeuSym := symRun {} fallBgeuWords 0x12e8#64 2
theorem fallBgeu_at : CodeAt vmImage 0x12e8#64 fallBgeuWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change fallBgeuWords <+: vmCode.drop 186
  decide +kernel
theorem fallBgeu_spec {image : Image} (hc : CodeAt image 0x12e8#64 fallBgeuWords)
    (s : MachineState) (hpc : s.pc = 0x12e8#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x11f4#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : fallBgeuSym.res.obligs s := by simp [Result.obligs, fallBgeuSym.res, Oblig.all]
  refine ⟨fallBgeuSym.res.toState s, symRun_sound fallBgeuSym hc s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl

/-! Remaining ordinary control blocks, with register and memory frames. -/
def ctrlLuiWords : List (BitVec 32) := [ 0xe8513#32, 0xfcdff06f#32 ]
shrincs_block ctrlLuiSym := symRun {} ctrlLuiWords 0x121c#64 3
theorem ctrlLui_at : CodeAt vmImage 0x121c#64 ctrlLuiWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ctrlLuiWords <+: vmCode.drop 135
  decide +kernel
theorem ctrlLui_spec {image : Image} (hc : CodeAt image 0x121c#64 ctrlLuiWords)
    (s : MachineState) (hpc : s.pc = 0x121c#64) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = 0x11ec#64 ∧
      t.getReg .x10 = s.getReg .x29 ∧
      (∀ r, r ≠ .x10 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : ctrlLuiSym.res.obligs s := by simp [Result.obligs, ctrlLuiSym.res, Oblig.all]
  refine ⟨ctrlLuiSym.res.toState s, symRun_sound ctrlLuiSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, ctrlLuiSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r h10; cases r <;> simp_all [Result.toState, SymState.toState,
      ctrlLuiSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def ctrlJalWords : List (BitVec 32) := [ 0x98513#32, 0x1d489b3#32, 0xfa9ff06f#32 ]
shrincs_block ctrlJalSym := symRun {} ctrlJalWords 0x123c#64 4
theorem ctrlJal_at : CodeAt vmImage 0x123c#64 ctrlJalWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ctrlJalWords <+: vmCode.drop 143
  decide +kernel
theorem ctrlJal_spec {image : Image} (hc : CodeAt image 0x123c#64 ctrlJalWords)
    (s : MachineState) (hpc : s.pc = 0x123c#64) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x11ec#64 ∧
      t.getReg .x10 = s.getReg .x19 ∧
      t.getReg .x19 = s.getReg .x9 + s.getReg .x29 ∧
      (∀ r, r ≠ .x10 → r ≠ .x19 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : ctrlJalSym.res.obligs s := by simp [Result.obligs, ctrlJalSym.res, Oblig.all]
  refine ⟨ctrlJalSym.res.toState s, symRun_sound ctrlJalSym hc s hpc ho, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, ctrlJalSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · simp [Result.toState, SymState.toState, ctrlJalSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r h10 h19; cases r <;> simp_all [Result.toState, SymState.toState,
      ctrlJalSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def ctrlJalrWords : List (BitVec 32) := [ 0x98513#32, 0x1d389b3#32, 0xffe9f993#32, 0xfb5ff06f#32 ]
shrincs_block ctrlJalrSym := symRun {} ctrlJalrWords 0x122c#64 5
theorem ctrlJalr_at : CodeAt vmImage 0x122c#64 ctrlJalrWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ctrlJalrWords <+: vmCode.drop 139
  decide +kernel
theorem ctrlJalr_spec {image : Image} (hc : CodeAt image 0x122c#64 ctrlJalrWords)
    (s : MachineState) (hpc : s.pc = 0x122c#64) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x11ec#64 ∧
      t.getReg .x10 = s.getReg .x19 ∧
      t.getReg .x19 = (s.getReg .x7 + s.getReg .x29) &&& ~~~1#64 ∧
      (∀ r, r ≠ .x10 → r ≠ .x19 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : ctrlJalrSym.res.obligs s := by simp [Result.obligs, ctrlJalrSym.res, Oblig.all]
  refine ⟨ctrlJalrSym.res.toState s, symRun_sound ctrlJalrSym hc s hpc ho, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, ctrlJalrSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · simp [Result.toState, SymState.toState, ctrlJalrSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r h10 h19; cases r <;> simp_all [Result.toState, SymState.toState,
      ctrlJalrSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def ctrlTakenWords : List (BitVec 32) := [ 0x1d489b3#32, 0xeddff06f#32 ]
shrincs_block ctrlTakenSym := symRun {} ctrlTakenWords 0x1314#64 3
theorem ctrlTaken_at : CodeAt vmImage 0x1314#64 ctrlTakenWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ctrlTakenWords <+: vmCode.drop 197
  decide +kernel
theorem ctrlTaken_spec {image : Image} (hc : CodeAt image 0x1314#64 ctrlTakenWords)
    (s : MachineState) (hpc : s.pc = 0x1314#64) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = 0x11f4#64 ∧
      t.getReg .x19 = s.getReg .x9 + s.getReg .x29 ∧
      (∀ r, r ≠ .x19 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : ctrlTakenSym.res.obligs s := by simp [Result.obligs, ctrlTakenSym.res, Oblig.all]
  refine ⟨ctrlTakenSym.res.toState s, symRun_sound ctrlTakenSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, ctrlTakenSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r h19; cases r <;> simp_all [Result.toState, SymState.toState,
      ctrlTakenSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def ctrlAdvanceWords : List (BitVec 32) := [ 0x98493#32, 0xfa5ff06f#32 ]
shrincs_block ctrlAdvanceSym := symRun {} ctrlAdvanceWords 0x11f4#64 3
theorem ctrlAdvance_at : CodeAt vmImage 0x11f4#64 ctrlAdvanceWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ctrlAdvanceWords <+: vmCode.drop 125
  decide +kernel
theorem ctrlAdvance_spec {image : Image} (hc : CodeAt image 0x11f4#64 ctrlAdvanceWords)
    (s : MachineState) (hpc : s.pc = 0x11f4#64) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = 0x119c#64 ∧
      t.getReg .x9 = s.getReg .x19 ∧
      (∀ r, r ≠ .x9 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : ctrlAdvanceSym.res.obligs s := by simp [Result.obligs, ctrlAdvanceSym.res, Oblig.all]
  refine ⟨ctrlAdvanceSym.res.toState s, symRun_sound ctrlAdvanceSym hc s hpc ho, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, ctrlAdvanceSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval] <;> rfl
  · intro r h9; cases r <;> simp_all [Result.toState, SymState.toState,
      ctrlAdvanceSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl

def ecallArgsWords : List (BitVec 32) := [ 0x2843283#32, 0x5043503#32, 0x5843583#32, 0x6043603#32 ]
shrincs_block ecallArgsSym := symRun {} ecallArgsWords 0x1248#64 5
theorem ecallArgs_at : CodeAt vmImage 0x1248#64 ecallArgsWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ecallArgsWords <+: vmCode.drop 146
  decide +kernel
/-! ECALL argument forwarding stops immediately before ECALL. The actual
oracle query/response step and HALT cases remain separate transport obligations. -/
theorem ecallArgs_spec {image : Image} (hc : CodeAt image 0x1248#64 ecallArgsWords)
    (s : MachineState) (hpc : s.pc = 0x1248#64) (h8 : s.getReg .x8 = registerBase) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x1258#64 ∧
      t.getReg .x5 = s.getMem (registerBase + 40#64) ∧
      t.getReg .x10 = s.getMem (registerBase + 80#64) ∧
      t.getReg .x11 = s.getMem (registerBase + 88#64) ∧
      t.getReg .x12 = s.getMem (registerBase + 96#64) ∧
      (∀ r, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hv40 : accessValid (registerBase + 40#64) 8 = true := by decide
  have hv80 : accessValid (registerBase + 80#64) 8 = true := by decide
  have hv88 : accessValid (registerBase + 88#64) 8 = true := by decide
  have hv96 : accessValid (registerBase + 96#64) 8 = true := by decide
  have h8' : s.regs .x8 = registerBase := h8
  have ho : ecallArgsSym.res.obligs s := by
    simp [Result.obligs, ecallArgsSym.res, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, BinOp.eval, h8, hv40, hv80, hv88, hv96]
  refine ⟨ecallArgsSym.res.toState s, symRun_sound ecallArgsSym hc s hpc ho,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [Result.toState, SymState.toState, ecallArgsSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval, h8, h8']
  · simp [Result.toState, SymState.toState, ecallArgsSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval, h8, h8']
  · simp [Result.toState, SymState.toState, ecallArgsSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval, h8, h8']
  · simp [Result.toState, SymState.toState, ecallArgsSym.res, RegFile.get,
      MachineState.getReg, E.eval, BinOp.eval, h8, h8']
  · intro r h5 h10 h11 h12; cases r <;> simp_all [Result.toState, SymState.toState,
      ecallArgsSym.res, RegFile.get, MachineState.getReg, E.eval]
  · intro a; rfl


end ShrincsGolfCandidate.R50.SemanticVm

#print axioms ShrincsGolfCandidate.R50.SemanticVm.branchBeq_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.branchBeq_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fallBeq_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fallBeq_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.branchBne_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.branchBne_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fallBne_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fallBne_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.branchBge_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.branchBge_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fallBge_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fallBge_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.branchBltu_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.branchBltu_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fallBltu_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fallBltu_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.branchBgeu_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.branchBgeu_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fallBgeu_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.fallBgeu_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ctrlLui_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ctrlLui_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ctrlJal_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ctrlJal_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ctrlJalr_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ctrlJalr_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ctrlTaken_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ctrlTaken_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ctrlAdvance_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ctrlAdvance_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ecallArgs_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.ecallArgs_spec

end R50Bundle_R50VmControl


section R50Bundle_VmNativeCompose

/-! Composition of exact native blocks with the complete guest/host relation.
These lemmas preserve metadata, virtual registers, normalized records and all
external memory. They retain operand and actual-access premises; the final
record classification and original-keygen footprint discharge those premises. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- Native writeback implements a guest register/PC update and returns to fetch. -/
theorem native_writeback (guest host : MachineState) (rd : Reg)
    (frame : VmFrame guest host) (hpc : host.pc = 0x11ec#64)
    (h6 : host.getReg .x6 = registerAddress rd) :
    ∃ out, Steps vmImage host 4 4 out ∧
      VmRelated ((guest.setReg rd (host.getReg .x10)).setPC (host.getReg .x19)) out := by
  have hv : accessValid (host.getReg .x6) 8 = true := by
    rw [h6]
    exact register_address_valid rd
  obtain ⟨out, hs, hp, h9, hf, hm⟩ := writeback_full write_at host hpc frame.base hv
  refine ⟨out, hs, hp, frame_register_write frame rd (host.getReg .x10)
    (host.getReg .x19) (hf .x8 (by decide)) h9 (hf .x18 (by decide))
    (hf .x21 (by decide)) ?_⟩
  intro a
  simpa only [h6] using hm a
#print axioms native_writeback

/-- Every checked ALU handler composes with actual native writeback. -/
theorem native_arithmetic {pc : Word} {cycles : Nat} {op : BinOp} {rhs : Reg}
    (handler : ArithmeticBlock vmImage pc cycles op rhs)
    (guest host : MachineState) (rd : Reg)
    (frame : VmFrame guest host) (hpc : host.pc = pc)
    (h6 : host.getReg .x6 = registerAddress rd) :
    ∃ out, Steps vmImage host 6 (cycles + 4) out ∧
      VmRelated ((guest.setReg rd (op.eval (host.getReg .x7) (host.getReg rhs))).setPC
        (host.getReg .x19)) out := by
  obtain ⟨mid, hs, hp, hv, hf, hm⟩ := handler host hpc
  have fm := frame_unchanged frame (hf .x8 (by decide)) (hf .x9 (by decide))
    (hf .x18 (by decide)) (hf .x21 (by decide)) hm
  obtain ⟨out, hw, hr⟩ := native_writeback guest mid rd fm hp
    ((hf .x6 (by decide)).trans h6)
  refine ⟨out, hs.trans hw, ?_⟩
  simpa only [hv, hf .x19 (by decide)] using hr
#print axioms native_arithmetic

/-- LUI is the stored signed immediate followed by architectural writeback. -/
theorem native_lui (guest host : MachineState) (rd : Reg)
    (frame : VmFrame guest host) (hpc : host.pc = 0x121c#64)
    (h6 : host.getReg .x6 = registerAddress rd) :
    ∃ out, Steps vmImage host 6 6 out ∧
      VmRelated ((guest.setReg rd (host.getReg .x29)).setPC (host.getReg .x19)) out := by
  obtain ⟨mid, hs, hp, hv, hf, hm⟩ := ctrlLui_spec ctrlLui_at host hpc
  have fm := frame_unchanged frame (hf .x8 (by decide)) (hf .x9 (by decide))
    (hf .x18 (by decide)) (hf .x21 (by decide)) hm
  obtain ⟨out, hw, hr⟩ := native_writeback guest mid rd fm hp
    ((hf .x6 (by decide)).trans h6)
  refine ⟨out, hs.trans hw, ?_⟩
  simpa only [hv, hf .x19 (by decide)] using hr
#print axioms native_lui

/-- Actual JAL handler saves next PC and applies its PC-relative target. -/
theorem native_jal (guest host : MachineState) (rd : Reg)
    (frame : VmFrame guest host) (hpc : host.pc = 0x123c#64)
    (h6 : host.getReg .x6 = registerAddress rd) :
    ∃ out, Steps vmImage host 7 7 out ∧
      VmRelated ((guest.setReg rd (host.getReg .x19)).setPC
        (guest.pc + host.getReg .x29)) out := by
  obtain ⟨mid, hs, hp, hv, hn, hf, hm⟩ := ctrlJal_spec ctrlJal_at host hpc
  have fm := frame_unchanged frame (hf .x8 (by decide) (by decide))
    (hf .x9 (by decide) (by decide)) (hf .x18 (by decide) (by decide))
    (hf .x21 (by decide) (by decide)) hm
  obtain ⟨out, hw, hr⟩ := native_writeback guest mid rd fm hp
    ((hf .x6 (by decide) (by decide)).trans h6)
  refine ⟨out, hs.trans hw, ?_⟩
  simpa only [hv, hn, frame.virtualPc] using hr
#print axioms native_jal

/-- Actual JALR handler saves next PC and clears the target's low bit. -/
theorem native_jalr (guest host : MachineState) (rd : Reg)
    (frame : VmFrame guest host) (hpc : host.pc = 0x122c#64)
    (h6 : host.getReg .x6 = registerAddress rd) :
    ∃ out, Steps vmImage host 8 8 out ∧
      VmRelated ((guest.setReg rd (host.getReg .x19)).setPC
        ((host.getReg .x7 + host.getReg .x29) &&& ~~~1#64)) out := by
  obtain ⟨mid, hs, hp, hv, hn, hf, hm⟩ := ctrlJalr_spec ctrlJalr_at host hpc
  have fm := frame_unchanged frame (hf .x8 (by decide) (by decide))
    (hf .x9 (by decide) (by decide)) (hf .x18 (by decide) (by decide))
    (hf .x21 (by decide) (by decide)) hm
  obtain ⟨out, hw, hr⟩ := native_writeback guest mid rd fm hp
    ((hf .x6 (by decide) (by decide)).trans h6)
  refine ⟨out, hs.trans hw, ?_⟩
  simpa only [hv, hn] using hr
#print axioms native_jalr

/-- The shared advance block changes only guest PC and returns to fetch. -/
theorem native_advance (guest host : MachineState)
    (frame : VmFrame guest host) (hpc : host.pc = 0x11f4#64) :
    ∃ out, Steps vmImage host 2 2 out ∧
      VmRelated (guest.setPC (host.getReg .x19)) out := by
  obtain ⟨out, hs, hp, h9, hf, hm⟩ := ctrlAdvance_spec ctrlAdvance_at host hpc
  exact ⟨out, hs, hp, frame_pc_change frame (host.getReg .x19)
    (hf .x8 (by decide)) h9 (hf .x18 (by decide)) (hf .x21 (by decide)) hm⟩
#print axioms native_advance

/-- The shared taken-branch block forms the PC-relative target then advances. -/
theorem native_taken (guest host : MachineState)
    (frame : VmFrame guest host) (hpc : host.pc = 0x1314#64) :
    ∃ out, Steps vmImage host 4 4 out ∧
      VmRelated (guest.setPC (guest.pc + host.getReg .x29)) out := by
  obtain ⟨mid, hs, hp, hn, hf, hm⟩ := ctrlTaken_spec ctrlTaken_at host hpc
  have fm := frame_unchanged frame (hf .x8 (by decide)) (hf .x9 (by decide))
    (hf .x18 (by decide)) (hf .x21 (by decide)) hm
  obtain ⟨out, ha, hr⟩ := native_advance guest mid fm hp
  refine ⟨out, hs.trans ha, ?_⟩
  simpa only [hn, frame.virtualPc] using hr
#print axioms native_taken

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmNativeCompose


section R50Bundle_R50VmMemory

namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! Actual memory handlers. These proofs use the official ordinary-step
semantics directly, so byte loads/stores do not acquire a false 8-byte alignment
premise from the symbolic sub-word helper. The exact width's `accessValid`
premise is retained; all-path guest footprint safety is proved separately. -/
def memoryLbWords : List (BitVec 32) := [ 0x1d38fb3#32, 0xf8503#32, 0xfe9ff06f#32 ]
theorem memoryLb_at : CodeAt vmImage 0x11fc#64 memoryLbWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change memoryLbWords <+: vmCode.drop 127
  decide +kernel

theorem memoryLb_spec {image : Image} (hc : CodeAt image 0x11fc#64 memoryLbWords)
    (s : MachineState) (hpc : s.pc = 0x11fc#64)
    (hv : accessValid (s.getReg .x7 + s.getReg .x29) 1 = true) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x11ec#64 ∧
      t.getReg .x31 = s.getReg .x7 + s.getReg .x29 ∧
      t.getReg .x10 = LoadKind.read s (s.getReg .x7 + s.getReg .x29) .b ∧
      (∀ r, r ≠ .x31 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      (∀ z, t.getMem z = s.getMem z) := by
  have hv' : accessValid (s.regs .x7 + s.regs .x29) 1 = true := hv
  let a := (s.setReg .x31 (s.getReg .x7 + s.getReg .x29)).setPC 0x1200#64
  let b := (a.setReg .x10 (LoadKind.read a (a.getReg .x31) .b)).setPC 0x1204#64
  let t := b.setPC 0x11ec#64
  have hc1 : CodeAt image 0x1200#64 [ 0xf8503#32, 0xfe9ff06f#32 ] := hc.tail
  have hc2 : CodeAt image 0x1204#64 [ 0xfe9ff06f#32 ] := hc1.tail
  have hf0 : fetch image s = some (.base (.ADD .x31 .x7 .x29)) :=
    (hc.fetch s hpc).trans (by rfl)
  have hf1 : fetch image a = some (.base (.LB .x10 .x31 0#12)) :=
    (hc1.fetch a rfl).trans (by rfl)
  have hf2 : fetch image b = some (.base (.JAL .x0 0x1fffe8#21)) :=
    (hc2.fetch b rfl).trans (by rfl)
  have hs0 : ordinaryStep s (.base (.ADD .x31 .x7 .x29)) = some a := by
    rw [classify_sound (m := .alu .x31 .add (.reg .x7) (.reg .x29)) (by rfl)]
    simp [Micro.exec, Src.eval, BinOp.eval, a, hpc]
  have hs1 : ordinaryStep a (.base (.LB .x10 .x31 0#12)) = some b := by
    rw [classify_sound (m := .load .b .x10 .x31 0#64) (by rfl)]
    simp [Micro.exec, LoadKind.width, b, a,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, hv']
  have hs2 : ordinaryStep b (.base (.JAL .x0 0x1fffe8#21)) = some t := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend21, t, b, MachineState.setPC]
  have hsteps : Steps image s 3 3 t :=
    Steps.step hf0 hs0 (Steps.step hf1 hs1 (Steps.step hf2 hs2 (Steps.refl _)))
  refine ⟨t, hsteps, rfl, ?_, ?_, ?_, ?_⟩
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro r hr hx; cases r <;> simp_all [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro z
    simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32, MachineState.getMem, MachineState.getByte,
      MachineState.getHalfword, MachineState.getWord32]

def memoryLhuWords : List (BitVec 32) := [ 0x1d38fb3#32, 0xfd503#32, 0xf41ff06f#32 ]
theorem memoryLhu_at : CodeAt vmImage 0x12a4#64 memoryLhuWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change memoryLhuWords <+: vmCode.drop 169
  decide +kernel

theorem memoryLhu_spec {image : Image} (hc : CodeAt image 0x12a4#64 memoryLhuWords)
    (s : MachineState) (hpc : s.pc = 0x12a4#64)
    (hv : accessValid (s.getReg .x7 + s.getReg .x29) 2 = true) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x11ec#64 ∧
      t.getReg .x31 = s.getReg .x7 + s.getReg .x29 ∧
      t.getReg .x10 = LoadKind.read s (s.getReg .x7 + s.getReg .x29) .hu ∧
      (∀ r, r ≠ .x31 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      (∀ z, t.getMem z = s.getMem z) := by
  have hv' : accessValid (s.regs .x7 + s.regs .x29) 2 = true := hv
  let a := (s.setReg .x31 (s.getReg .x7 + s.getReg .x29)).setPC 0x12a8#64
  let b := (a.setReg .x10 (LoadKind.read a (a.getReg .x31) .hu)).setPC 0x12ac#64
  let t := b.setPC 0x11ec#64
  have hc1 : CodeAt image 0x12a8#64 [ 0xfd503#32, 0xf41ff06f#32 ] := hc.tail
  have hc2 : CodeAt image 0x12ac#64 [ 0xf41ff06f#32 ] := hc1.tail
  have hf0 : fetch image s = some (.base (.ADD .x31 .x7 .x29)) :=
    (hc.fetch s hpc).trans (by rfl)
  have hf1 : fetch image a = some (.base (.LHU .x10 .x31 0#12)) :=
    (hc1.fetch a rfl).trans (by rfl)
  have hf2 : fetch image b = some (.base (.JAL .x0 0x1fff40#21)) :=
    (hc2.fetch b rfl).trans (by rfl)
  have hs0 : ordinaryStep s (.base (.ADD .x31 .x7 .x29)) = some a := by
    rw [classify_sound (m := .alu .x31 .add (.reg .x7) (.reg .x29)) (by rfl)]
    simp [Micro.exec, Src.eval, BinOp.eval, a, hpc]
  have hs1 : ordinaryStep a (.base (.LHU .x10 .x31 0#12)) = some b := by
    rw [classify_sound (m := .load .hu .x10 .x31 0#64) (by rfl)]
    simp [Micro.exec, LoadKind.width, b, a,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, hv']
  have hs2 : ordinaryStep b (.base (.JAL .x0 0x1fff40#21)) = some t := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend21, t, b, MachineState.setPC]
  have hsteps : Steps image s 3 3 t :=
    Steps.step hf0 hs0 (Steps.step hf1 hs1 (Steps.step hf2 hs2 (Steps.refl _)))
  refine ⟨t, hsteps, rfl, ?_, ?_, ?_, ?_⟩
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro r hr hx; cases r <;> simp_all [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro z
    simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32, MachineState.getMem, MachineState.getByte,
      MachineState.getHalfword, MachineState.getWord32]

def memoryLwuWords : List (BitVec 32) := [ 0x1d38fb3#32, 0xfe503#32, 0xf25ff06f#32 ]
theorem memoryLwu_at : CodeAt vmImage 0x12c0#64 memoryLwuWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change memoryLwuWords <+: vmCode.drop 176
  decide +kernel

theorem memoryLwu_spec {image : Image} (hc : CodeAt image 0x12c0#64 memoryLwuWords)
    (s : MachineState) (hpc : s.pc = 0x12c0#64)
    (hv : accessValid (s.getReg .x7 + s.getReg .x29) 4 = true) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x11ec#64 ∧
      t.getReg .x31 = s.getReg .x7 + s.getReg .x29 ∧
      t.getReg .x10 = LoadKind.read s (s.getReg .x7 + s.getReg .x29) .wu ∧
      (∀ r, r ≠ .x31 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      (∀ z, t.getMem z = s.getMem z) := by
  have hv' : accessValid (s.regs .x7 + s.regs .x29) 4 = true := hv
  let a := (s.setReg .x31 (s.getReg .x7 + s.getReg .x29)).setPC 0x12c4#64
  let b := (a.setReg .x10 (LoadKind.read a (a.getReg .x31) .wu)).setPC 0x12c8#64
  let t := b.setPC 0x11ec#64
  have hc1 : CodeAt image 0x12c4#64 [ 0xfe503#32, 0xf25ff06f#32 ] := hc.tail
  have hc2 : CodeAt image 0x12c8#64 [ 0xf25ff06f#32 ] := hc1.tail
  have hf0 : fetch image s = some (.base (.ADD .x31 .x7 .x29)) :=
    (hc.fetch s hpc).trans (by rfl)
  have hf1 : fetch image a = some (.base (.LWU .x10 .x31 0#12)) :=
    (hc1.fetch a rfl).trans (by rfl)
  have hf2 : fetch image b = some (.base (.JAL .x0 0x1fff24#21)) :=
    (hc2.fetch b rfl).trans (by rfl)
  have hs0 : ordinaryStep s (.base (.ADD .x31 .x7 .x29)) = some a := by
    rw [classify_sound (m := .alu .x31 .add (.reg .x7) (.reg .x29)) (by rfl)]
    simp [Micro.exec, Src.eval, BinOp.eval, a, hpc]
  have hs1 : ordinaryStep a (.base (.LWU .x10 .x31 0#12)) = some b := by
    rw [classify_sound (m := .load .wu .x10 .x31 0#64) (by rfl)]
    simp [Micro.exec, LoadKind.width, b, a,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, hv']
  have hs2 : ordinaryStep b (.base (.JAL .x0 0x1fff24#21)) = some t := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend21, t, b, MachineState.setPC]
  have hsteps : Steps image s 3 3 t :=
    Steps.step hf0 hs0 (Steps.step hf1 hs1 (Steps.step hf2 hs2 (Steps.refl _)))
  refine ⟨t, hsteps, rfl, ?_, ?_, ?_, ?_⟩
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro r hr hx; cases r <;> simp_all [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro z
    simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32, MachineState.getMem, MachineState.getByte,
      MachineState.getHalfword, MachineState.getWord32]

def memoryLdWords : List (BitVec 32) := [ 0x1d38fb3#32, 0xfb503#32, 0xf69ff06f#32 ]
theorem memoryLd_at : CodeAt vmImage 0x127c#64 memoryLdWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change memoryLdWords <+: vmCode.drop 159
  decide +kernel

theorem memoryLd_spec {image : Image} (hc : CodeAt image 0x127c#64 memoryLdWords)
    (s : MachineState) (hpc : s.pc = 0x127c#64)
    (hv : accessValid (s.getReg .x7 + s.getReg .x29) 8 = true) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x11ec#64 ∧
      t.getReg .x31 = s.getReg .x7 + s.getReg .x29 ∧
      t.getReg .x10 = LoadKind.read s (s.getReg .x7 + s.getReg .x29) .d ∧
      (∀ r, r ≠ .x31 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      (∀ z, t.getMem z = s.getMem z) := by
  have hv' : accessValid (s.regs .x7 + s.regs .x29) 8 = true := hv
  let a := (s.setReg .x31 (s.getReg .x7 + s.getReg .x29)).setPC 0x1280#64
  let b := (a.setReg .x10 (LoadKind.read a (a.getReg .x31) .d)).setPC 0x1284#64
  let t := b.setPC 0x11ec#64
  have hc1 : CodeAt image 0x1280#64 [ 0xfb503#32, 0xf69ff06f#32 ] := hc.tail
  have hc2 : CodeAt image 0x1284#64 [ 0xf69ff06f#32 ] := hc1.tail
  have hf0 : fetch image s = some (.base (.ADD .x31 .x7 .x29)) :=
    (hc.fetch s hpc).trans (by rfl)
  have hf1 : fetch image a = some (.base (.LD .x10 .x31 0#12)) :=
    (hc1.fetch a rfl).trans (by rfl)
  have hf2 : fetch image b = some (.base (.JAL .x0 0x1fff68#21)) :=
    (hc2.fetch b rfl).trans (by rfl)
  have hs0 : ordinaryStep s (.base (.ADD .x31 .x7 .x29)) = some a := by
    rw [classify_sound (m := .alu .x31 .add (.reg .x7) (.reg .x29)) (by rfl)]
    simp [Micro.exec, Src.eval, BinOp.eval, a, hpc]
  have hs1 : ordinaryStep a (.base (.LD .x10 .x31 0#12)) = some b := by
    rw [classify_sound (m := .load .d .x10 .x31 0#64) (by rfl)]
    simp [Micro.exec, LoadKind.width, b, a,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, hv']
  have hs2 : ordinaryStep b (.base (.JAL .x0 0x1fff68#21)) = some t := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend21, t, b, MachineState.setPC]
  have hsteps : Steps image s 3 3 t :=
    Steps.step hf0 hs0 (Steps.step hf1 hs1 (Steps.step hf2 hs2 (Steps.refl _)))
  refine ⟨t, hsteps, rfl, ?_, ?_, ?_, ?_⟩
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro r hr hx; cases r <;> simp_all [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro z
    simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32, MachineState.getMem, MachineState.getByte,
      MachineState.getHalfword, MachineState.getWord32]

def memorySbWords : List (BitVec 32) := [ 0x1d38fb3#32, 0x1cf8023#32, 0xfe5ff06f#32 ]
theorem memorySb_at : CodeAt vmImage 0x1208#64 memorySbWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change memorySbWords <+: vmCode.drop 130
  decide +kernel

theorem memorySb_spec {image : Image} (hc : CodeAt image 0x1208#64 memorySbWords)
    (s : MachineState) (hpc : s.pc = 0x1208#64)
    (hv : accessValid (s.getReg .x7 + s.getReg .x29) 1 = true) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x11f4#64 ∧
      t.getReg .x31 = s.getReg .x7 + s.getReg .x29 ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ z, t.getMem z = (StoreKind.write s (s.getReg .x7 + s.getReg .x29)
        (s.getReg .x28) .b).getMem z) := by
  have hv' : accessValid (s.regs .x7 + s.regs .x29) 1 = true := hv
  let a := (s.setReg .x31 (s.getReg .x7 + s.getReg .x29)).setPC 0x120c#64
  let b := (StoreKind.write a (a.getReg .x31) (a.getReg .x28) .b).setPC 0x1210#64
  let t := b.setPC 0x11f4#64
  have hc1 : CodeAt image 0x120c#64 [ 0x1cf8023#32, 0xfe5ff06f#32 ] := hc.tail
  have hc2 : CodeAt image 0x1210#64 [ 0xfe5ff06f#32 ] := hc1.tail
  have hf0 : fetch image s = some (.base (.ADD .x31 .x7 .x29)) :=
    (hc.fetch s hpc).trans (by rfl)
  have hf1 : fetch image a = some (.base (.SB .x31 .x28 0#12)) :=
    (hc1.fetch a rfl).trans (by rfl)
  have hf2 : fetch image b = some (.base (.JAL .x0 0x1fffe4#21)) :=
    (hc2.fetch b rfl).trans (by rfl)
  have hs0 : ordinaryStep s (.base (.ADD .x31 .x7 .x29)) = some a := by
    rw [classify_sound (m := .alu .x31 .add (.reg .x7) (.reg .x29)) (by rfl)]
    simp [Micro.exec, Src.eval, BinOp.eval, a, hpc]
  have hs1 : ordinaryStep a (.base (.SB .x31 .x28 0#12)) = some b := by
    rw [classify_sound (m := .store .b .x31 .x28 0#64) (by rfl)]
    simp [Micro.exec, StoreKind.width, b, a,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, hv']
  have hs2 : ordinaryStep b (.base (.JAL .x0 0x1fffe4#21)) = some t := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend21, t, b, MachineState.setPC]
  have hsteps : Steps image s 3 3 t :=
    Steps.step hf0 hs0 (Steps.step hf1 hs1 (Steps.step hf2 hs2 (Steps.refl _)))
  refine ⟨t, hsteps, rfl, ?_, ?_, ?_⟩
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro r hr; cases r <;> simp_all [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro z
    simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32, MachineState.getMem, MachineState.getByte,
      MachineState.getHalfword, MachineState.getWord32]

def memorySwWords : List (BitVec 32) := [ 0x1d38fb3#32, 0x1cfa023#32, 0xf7dff06f#32 ]
theorem memorySw_at : CodeAt vmImage 0x1270#64 memorySwWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change memorySwWords <+: vmCode.drop 156
  decide +kernel

theorem memorySw_spec {image : Image} (hc : CodeAt image 0x1270#64 memorySwWords)
    (s : MachineState) (hpc : s.pc = 0x1270#64)
    (hv : accessValid (s.getReg .x7 + s.getReg .x29) 4 = true) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x11f4#64 ∧
      t.getReg .x31 = s.getReg .x7 + s.getReg .x29 ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ z, t.getMem z = (StoreKind.write s (s.getReg .x7 + s.getReg .x29)
        (s.getReg .x28) .w).getMem z) := by
  have hv' : accessValid (s.regs .x7 + s.regs .x29) 4 = true := hv
  let a := (s.setReg .x31 (s.getReg .x7 + s.getReg .x29)).setPC 0x1274#64
  let b := (StoreKind.write a (a.getReg .x31) (a.getReg .x28) .w).setPC 0x1278#64
  let t := b.setPC 0x11f4#64
  have hc1 : CodeAt image 0x1274#64 [ 0x1cfa023#32, 0xf7dff06f#32 ] := hc.tail
  have hc2 : CodeAt image 0x1278#64 [ 0xf7dff06f#32 ] := hc1.tail
  have hf0 : fetch image s = some (.base (.ADD .x31 .x7 .x29)) :=
    (hc.fetch s hpc).trans (by rfl)
  have hf1 : fetch image a = some (.base (.SW .x31 .x28 0#12)) :=
    (hc1.fetch a rfl).trans (by rfl)
  have hf2 : fetch image b = some (.base (.JAL .x0 0x1fff7c#21)) :=
    (hc2.fetch b rfl).trans (by rfl)
  have hs0 : ordinaryStep s (.base (.ADD .x31 .x7 .x29)) = some a := by
    rw [classify_sound (m := .alu .x31 .add (.reg .x7) (.reg .x29)) (by rfl)]
    simp [Micro.exec, Src.eval, BinOp.eval, a, hpc]
  have hs1 : ordinaryStep a (.base (.SW .x31 .x28 0#12)) = some b := by
    rw [classify_sound (m := .store .w .x31 .x28 0#64) (by rfl)]
    simp [Micro.exec, StoreKind.width, b, a,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, hv']
  have hs2 : ordinaryStep b (.base (.JAL .x0 0x1fff7c#21)) = some t := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend21, t, b, MachineState.setPC]
  have hsteps : Steps image s 3 3 t :=
    Steps.step hf0 hs0 (Steps.step hf1 hs1 (Steps.step hf2 hs2 (Steps.refl _)))
  refine ⟨t, hsteps, rfl, ?_, ?_, ?_⟩
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro r hr; cases r <;> simp_all [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro z
    simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32, MachineState.getMem, MachineState.getByte,
      MachineState.getHalfword, MachineState.getWord32]

def memorySdWords : List (BitVec 32) := [ 0x1d38fb3#32, 0x1cfb023#32, 0xf65ff06f#32 ]
theorem memorySd_at : CodeAt vmImage 0x1288#64 memorySdWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change memorySdWords <+: vmCode.drop 162
  decide +kernel

theorem memorySd_spec {image : Image} (hc : CodeAt image 0x1288#64 memorySdWords)
    (s : MachineState) (hpc : s.pc = 0x1288#64)
    (hv : accessValid (s.getReg .x7 + s.getReg .x29) 8 = true) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x11f4#64 ∧
      t.getReg .x31 = s.getReg .x7 + s.getReg .x29 ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ z, t.getMem z = (StoreKind.write s (s.getReg .x7 + s.getReg .x29)
        (s.getReg .x28) .d).getMem z) := by
  have hv' : accessValid (s.regs .x7 + s.regs .x29) 8 = true := hv
  let a := (s.setReg .x31 (s.getReg .x7 + s.getReg .x29)).setPC 0x128c#64
  let b := (StoreKind.write a (a.getReg .x31) (a.getReg .x28) .d).setPC 0x1290#64
  let t := b.setPC 0x11f4#64
  have hc1 : CodeAt image 0x128c#64 [ 0x1cfb023#32, 0xf65ff06f#32 ] := hc.tail
  have hc2 : CodeAt image 0x1290#64 [ 0xf65ff06f#32 ] := hc1.tail
  have hf0 : fetch image s = some (.base (.ADD .x31 .x7 .x29)) :=
    (hc.fetch s hpc).trans (by rfl)
  have hf1 : fetch image a = some (.base (.SD .x31 .x28 0#12)) :=
    (hc1.fetch a rfl).trans (by rfl)
  have hf2 : fetch image b = some (.base (.JAL .x0 0x1fff64#21)) :=
    (hc2.fetch b rfl).trans (by rfl)
  have hs0 : ordinaryStep s (.base (.ADD .x31 .x7 .x29)) = some a := by
    rw [classify_sound (m := .alu .x31 .add (.reg .x7) (.reg .x29)) (by rfl)]
    simp [Micro.exec, Src.eval, BinOp.eval, a, hpc]
  have hs1 : ordinaryStep a (.base (.SD .x31 .x28 0#12)) = some b := by
    rw [classify_sound (m := .store .d .x31 .x28 0#64) (by rfl)]
    simp [Micro.exec, StoreKind.width, b, a,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, hv']
  have hs2 : ordinaryStep b (.base (.JAL .x0 0x1fff64#21)) = some t := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend21, t, b, MachineState.setPC]
  have hsteps : Steps image s 3 3 t :=
    Steps.step hf0 hs0 (Steps.step hf1 hs1 (Steps.step hf2 hs2 (Steps.refl _)))
  refine ⟨t, hsteps, rfl, ?_, ?_, ?_⟩
  · simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro r hr; cases r <;> simp_all [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32]
  · intro z
    simp [t, b, a, StoreKind.write, LoadKind.read, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.setByte, MachineState.setWord32, MachineState.getMem, MachineState.getByte, MachineState.getHalfword, MachineState.getWord32, MachineState.getMem, MachineState.getByte,
      MachineState.getHalfword, MachineState.getWord32]


end ShrincsGolfCandidate.R50.SemanticVm

#print axioms ShrincsGolfCandidate.R50.SemanticVm.memoryLb_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memoryLb_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memoryLhu_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memoryLhu_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memoryLwu_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memoryLwu_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memoryLd_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memoryLd_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memorySb_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memorySb_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memorySw_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memorySw_spec
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memorySd_at
#print axioms ShrincsGolfCandidate.R50.SemanticVm.memorySd_spec

end R50Bundle_R50VmMemory


section R50Bundle_VmNativeMemory

/-! Complete memory-handler/guest-relation composition under the actual access
width and reserved-range exclusion. These statements perform real native
execution; they do not substitute an assumed memory transformation. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

def NativeLoadBlock (pc : Word) (kind : LoadKind) : Prop :=
  ∀ host, host.pc = pc →
    accessValid (host.getReg .x7 + host.getReg .x29) kind.width = true →
    ∃ out, Steps vmImage host 3 3 out ∧ out.pc = 0x11ec#64 ∧
      out.getReg .x31 = host.getReg .x7 + host.getReg .x29 ∧
      out.getReg .x10 = kind.read host (host.getReg .x7 + host.getReg .x29) ∧
      (∀ r, r ≠ .x31 → r ≠ .x10 → out.getReg r = host.getReg r) ∧
      (∀ a, out.getMem a = host.getMem a)

def NativeStoreBlock (pc : Word) (kind : StoreKind) : Prop :=
  ∀ host, host.pc = pc →
    accessValid (host.getReg .x7 + host.getReg .x29) kind.width = true →
    ∃ out, Steps vmImage host 3 3 out ∧ out.pc = 0x11f4#64 ∧
      out.getReg .x31 = host.getReg .x7 + host.getReg .x29 ∧
      (∀ r, r ≠ .x31 → out.getReg r = host.getReg r) ∧
      (∀ a, out.getMem a =
        (kind.write host (host.getReg .x7 + host.getReg .x29) (host.getReg .x28)).getMem a)

theorem native_lb : NativeLoadBlock 0x11fc#64 .b := memoryLb_spec memoryLb_at
theorem native_lhu : NativeLoadBlock 0x12a4#64 .hu := memoryLhu_spec memoryLhu_at
theorem native_lwu : NativeLoadBlock 0x12c0#64 .wu := memoryLwu_spec memoryLwu_at
theorem native_ld : NativeLoadBlock 0x127c#64 .d := memoryLd_spec memoryLd_at
theorem native_sb : NativeStoreBlock 0x1208#64 .b := memorySb_spec memorySb_at
theorem native_sw : NativeStoreBlock 0x1270#64 .w := memorySw_spec memorySw_at
theorem native_sd : NativeStoreBlock 0x1288#64 .d := memorySd_spec memorySd_at
#print axioms native_lb
#print axioms native_lhu
#print axioms native_lwu
#print axioms native_ld
#print axioms native_sb
#print axioms native_sw
#print axioms native_sd

theorem native_load {pc : Word} {kind : LoadKind}
    (handler : NativeLoadBlock pc kind) (guest host : MachineState) (rd : Reg)
    (frame : VmFrame guest host) (hpc : host.pc = pc)
    (h6 : host.getReg .x6 = registerAddress rd)
    (valid : accessValid (host.getReg .x7 + host.getReg .x29) kind.width = true)
    (away : OutsideReserve (host.getReg .x7 + host.getReg .x29)) :
    ∃ out, Steps vmImage host 7 7 out ∧
      VmRelated ((guest.setReg rd (kind.read guest (host.getReg .x7 + host.getReg .x29))).setPC
        (host.getReg .x19)) out := by
  obtain ⟨mid, hs, hp, ha, hv, hf, hm⟩ := handler host hpc valid
  have fm := frame_unchanged frame (hf .x8 (by decide) (by decide))
    (hf .x9 (by decide) (by decide)) (hf .x18 (by decide) (by decide))
    (hf .x21 (by decide) (by decide)) hm
  obtain ⟨out, hw, hr⟩ := native_writeback guest mid rd fm hp
    ((hf .x6 (by decide) (by decide)).trans h6)
  refine ⟨out, hs.trans hw, ?_⟩
  simpa only [hv, hf .x19 (by decide) (by decide),
    memory_agree_load frame.memory _ away kind] using hr
#print axioms native_load

theorem native_store {pc : Word} {kind : StoreKind}
    (handler : NativeStoreBlock pc kind) (guest host : MachineState)
    (frame : VmFrame guest host) (hpc : host.pc = pc)
    (valid : accessValid (host.getReg .x7 + host.getReg .x29) kind.width = true)
    (away : OutsideReserve (host.getReg .x7 + host.getReg .x29)) :
    ∃ out, Steps vmImage host 5 5 out ∧
      VmRelated ((kind.write guest (host.getReg .x7 + host.getReg .x29)
        (host.getReg .x28)).setPC (host.getReg .x19)) out := by
  obtain ⟨mid, hs, hp, ha, hf, hm⟩ := handler host hpc valid
  have fm := frame_guest_store frame (host.getReg .x7 + host.getReg .x29)
    (host.getReg .x28) guest.pc kind away (hf .x8 (by decide))
    ((hf .x9 (by decide)).trans frame.virtualPc) (hf .x18 (by decide))
    (hf .x21 (by decide)) hm
  obtain ⟨out, hw, hr⟩ := native_advance _ mid fm hp
  refine ⟨out, hs.trans hw, ?_⟩
  simpa only [hf .x19 (by decide), MachineState.setPC] using hr
#print axioms native_store

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmNativeMemory


section R50Bundle_VmNativeBranch

/-! Each branch uses the exact one-instruction predicate block, its immutable
fall-through jump, and the shared taken/advance tails. Both branches have a
constant universal bound; this is not an empirical path measurement. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

def NativeBranchBlock (pc fallPc : Word) (cmp : CmpOp) : Prop :=
  ∀ host, host.pc = pc → ∃ out, Steps vmImage host 1 1 out ∧
    out.pc = (if cmp.eval (host.getReg .x7) (host.getReg .x28)
      then 0x1314#64 else fallPc) ∧
    (∀ r, out.getReg r = host.getReg r) ∧ (∀ a, out.getMem a = host.getMem a)

def NativeFallBlock (pc : Word) : Prop :=
  ∀ host, host.pc = pc → ∃ out, Steps vmImage host 1 1 out ∧ out.pc = 0x11f4#64 ∧
    (∀ r, out.getReg r = host.getReg r) ∧ (∀ a, out.getMem a = host.getMem a)

theorem native_beq_block : NativeBranchBlock 0x1224#64 0x1228#64 .eq := branchBeq_spec branchBeq_at
theorem native_bne_block : NativeBranchBlock 0x1268#64 0x126c#64 .ne := branchBne_spec branchBne_at
theorem native_bge_block : NativeBranchBlock 0x12b8#64 0x12bc#64 .ge := branchBge_spec branchBge_at
theorem native_bltu_block : NativeBranchBlock 0x12d4#64 0x12d8#64 .ltu := branchBltu_spec branchBltu_at
theorem native_bgeu_block : NativeBranchBlock 0x12e4#64 0x12e8#64 .geu := branchBgeu_spec branchBgeu_at
theorem native_beq_fall : NativeFallBlock 0x1228#64 := fallBeq_spec fallBeq_at
theorem native_bne_fall : NativeFallBlock 0x126c#64 := fallBne_spec fallBne_at
theorem native_bge_fall : NativeFallBlock 0x12bc#64 := fallBge_spec fallBge_at
theorem native_bltu_fall : NativeFallBlock 0x12d8#64 := fallBltu_spec fallBltu_at
theorem native_bgeu_fall : NativeFallBlock 0x12e8#64 := fallBgeu_spec fallBgeu_at
#print axioms native_beq_block
#print axioms native_bne_block
#print axioms native_bge_block
#print axioms native_bltu_block
#print axioms native_bgeu_block
#print axioms native_beq_fall
#print axioms native_bne_fall
#print axioms native_bge_fall
#print axioms native_bltu_fall
#print axioms native_bgeu_fall

theorem native_branch {pc fallPc : Word} {cmp : CmpOp}
    (predicate : NativeBranchBlock pc fallPc cmp) (fall : NativeFallBlock fallPc)
    (guest host : MachineState) (frame : VmFrame guest host) (hpc : host.pc = pc) :
    ∃ out k, k ≤ 5 ∧ Steps vmImage host k k out ∧
      VmRelated (guest.setPC (if cmp.eval (host.getReg .x7) (host.getReg .x28)
        then guest.pc + host.getReg .x29 else host.getReg .x19)) out := by
  obtain ⟨mid, hs, hp, hf, hm⟩ := predicate host hpc
  have fm := frame_unchanged frame (hf .x8) (hf .x9) (hf .x18) (hf .x21) hm
  by_cases test : cmp.eval (host.getReg .x7) (host.getReg .x28) = true
  · have mp : mid.pc = 0x1314#64 := by simpa only [test, ite_true] using hp
    obtain ⟨out, ht, hr⟩ := native_taken guest mid fm mp
    refine ⟨out, 5, by decide, hs.trans ht, ?_⟩
    simpa only [test, ite_true, hf .x29] using hr
  · have mp : mid.pc = fallPc := by simpa only [test, Bool.false_eq_true, ite_false] using hp
    obtain ⟨tail, hj, htail, hjf, hjm⟩ := fall mid mp
    have ft := frame_unchanged fm (hjf .x8) (hjf .x9) (hjf .x18) (hjf .x21) hjm
    obtain ⟨out, ha, hr⟩ := native_advance guest tail ft htail
    refine ⟨out, 4, by decide, hs.trans (hj.trans ha), ?_⟩
    simpa only [test, Bool.false_eq_true, ite_false, hjf .x19, hf .x19] using hr
#print axioms native_branch

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmNativeBranch


section R50Bundle_VmDispatch

/-! Boot-written handler offsets dispatch directly to immutable native code.
No dispatch jump table and no RAM instruction execution are used. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

def handlerPC (op : Nat) : Word :=
  match op with
  | 0 => 0x11fc#64
  | 1 => 0x1214#64
  | 2 => 0x1208#64
  | 3 => 0x1214#64
  | 4 => 0x121c#64
  | 5 => 0x1224#64
  | 6 => 0x122c#64
  | 7 => 0x123c#64
  | 8 => 0x1248#64
  | 9 => 0x1260#64
  | 10 => 0x1260#64
  | 11 => 0x1268#64
  | 12 => 0x1270#64
  | 13 => 0x127c#64
  | 14 => 0x1288#64
  | 15 => 0x1294#64
  | 16 => 0x129c#64
  | 17 => 0x12a4#64
  | 18 => 0x12b0#64
  | 19 => 0x12b0#64
  | 20 => 0x12b8#64
  | 21 => 0x12c0#64
  | 22 => 0x12cc#64
  | 23 => 0x12cc#64
  | 24 => 0x12d4#64
  | 25 => 0x12dc#64
  | 26 => 0x12dc#64
  | 27 => 0x12e4#64
  | 28 => 0x12ec#64
  | 29 => 0x12f4#64
  | 30 => 0x12fc#64
  | 31 => 0x1304#64
  | 32 => 0x130c#64
  | _ => 0#64

theorem dispatch_address_exact : ∀ op : Fin 33,
    ((BitVec.ofNat 64 (handlerOffset op.val) <<< (2 : Nat)) + 0x11fc#64) &&& ~~~1#64 =
      handlerPC op.val := by
  decide +kernel
#print axioms dispatch_address_exact

theorem fetch_dispatch (guest host : MachineState) (i : Fin 914)
    (related : VmRelated guest host)
    (hguestpc : guest.pc = BitVec.ofNat 64 (0x1000 + 4 * i.val)) :
    ∃ out, Steps vmImage host 20 20 out ∧ out.pc = handlerPC (recordAt i).op ∧
      out.getReg .x6 = registerAddress (recordReg (recordAt i).rd) ∧
      out.getReg .x7 = guest.getReg (recordReg (recordAt i).rs1) ∧
      out.getReg .x28 = guest.getReg (recordReg (recordAt i).rs2) ∧
      out.getReg .x29 = recordImm (recordAt i) ∧
      out.getReg .x31 = guest.getReg (recordReg (recordAt i).rs2) ||| recordImm (recordAt i) ∧
      out.getReg .x19 = guest.pc + 4#64 ∧ VmFrame guest out := by
  obtain ⟨hpc, frame⟩ := related
  have ha : recAddress host = recordAddressAt i := by
    apply BitVec.eq_of_toNat_eq
    rw [record_address_nat host i (frame.virtualPc.trans hguestpc) frame.indexBase,
      record_address_at_nat]
  have hr : host.getMem (recAddress host) = recordWord (recordAt i) := by
    rw [ha]
    exact frame.records i
  obtain ⟨out, hs, hp, h6, h7, h28, h29, h31, h19, h8, h9, h18, h21, hg, hm⟩ :=
    fetch_operands guest host (recordAt i) (recordAt_mem i) i hpc frame.base
      frame.virtualPc hguestpc frame.indexBase frame.dispatchBase hr frame.registers
  have bound := (record_bounds_mem (recordAt i) (recordAt_mem i)).1
  have pc : out.pc = handlerPC (recordAt i).op :=
    hp.trans (dispatch_address_exact ⟨(recordAt i).op, bound⟩)
  have fm : VmFrame guest out :=
    ⟨h8, h9, h18, h21, hg,
      (fun a ha => (hm a).trans (frame.memory a ha)),
      (fun j => (hm _).trans (frame.records j))⟩
  exact ⟨out, hs, pc, h6, h7, h28, h29, h31, h19, fm⟩
#print axioms fetch_dispatch

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmDispatch


section R50Bundle_VmOperandMerge

/-! The shared arithmetic operand is exact only because the unused encoded
operand is zero. These facts cover every one of the914 original records. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.Records

theorem record_immediate_unused (r : Record) (hr : r ∈ records)
    (op : arithmeticImmediate r.op = true) : r.rs2 = 0 := by
  have all := List.all_eq_true.mp record_unused_arithmetic r hr
  have left := (Bool.and_eq_true_iff.mp all).1
  simpa only [op, ite_true, decide_eq_true_eq] using left
#print axioms record_immediate_unused

theorem record_register_unused (r : Record) (hr : r ∈ records)
    (op : arithmeticRegister r.op = true) : r.imm = 0 := by
  have all := List.all_eq_true.mp record_unused_arithmetic r hr
  have right := (Bool.and_eq_true_iff.mp all).2
  simpa only [op, ite_true, decide_eq_true_eq] using right
#print axioms record_register_unused

theorem combined_immediate (r : Record) (guest : MachineState) (hr : r ∈ records)
    (op : arithmeticImmediate r.op = true) :
    guest.getReg (recordReg r.rs2) ||| recordImm r = recordImm r := by
  rw [record_immediate_unused r hr op]
  change 0#64 ||| recordImm r = recordImm r
  exact BitVec.zero_or
#print axioms combined_immediate

theorem combined_register (r : Record) (guest : MachineState) (hr : r ∈ records)
    (op : arithmeticRegister r.op = true) :
    guest.getReg (recordReg r.rs2) ||| recordImm r = guest.getReg (recordReg r.rs2) := by
  have zero : recordImm r = 0#64 := by
    rw [recordImm, record_register_unused r hr op]
    rfl
  rw [zero]
  exact BitVec.or_zero
#print axioms combined_register

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmOperandMerge


section R50Bundle_VmOrdinary

/-! Whole normalized ordinary-instruction simulation. Each case invokes the
actual frozen native block, with guest operands supplied by exact fetch.
The one-step memory exclusion comes from the original program's safe trace. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.Records

def recordStep (r : Record) (guest : MachineState) : Option MachineState :=
  (recordMicro r).bind (fun m => m.exec guest)

def RecordAvoids (r : Record) (guest : MachineState) : Prop :=
  match recordMicro r with
  | some m => MicroAvoids 0xe00000 0xe05000 guest m
  | none => True

structure FetchedRecord (r : Record) (guest host : MachineState) : Prop where
  frame : VmFrame guest host
  pc : host.pc = handlerPC r.op
  destination : host.getReg .x6 = registerAddress (recordReg r.rd)
  left : host.getReg .x7 = guest.getReg (recordReg r.rs1)
  right : host.getReg .x28 = guest.getReg (recordReg r.rs2)
  immediate : host.getReg .x29 = recordImm r
  combined : host.getReg .x31 = guest.getReg (recordReg r.rs2) ||| recordImm r
  nextPc : host.getReg .x19 = guest.pc + 4#64

/-- Every successfully classified non-ECALL record has at most eight native
instructions and nine ordinary cycles after its fetch/dispatch prefix. -/
theorem record_ordinary (r : Record) (guest host next : MachineState)
    (hr : r ∈ records) (bound : r.op < 33) (fetched : FetchedRecord r guest host)
    (step : recordStep r guest = some next) (away : RecordAvoids r guest) :
    ∃ out n c, Steps vmImage host n c out ∧ n ≤ 8 ∧ c ≤ 9 ∧ VmRelated next out := by
  rcases r with ⟨op, d, a, b, u⟩
  rcases fetched with ⟨frame, hp, h6, h7, h28, h29, h31, h19⟩
  interval_cases op
  · have valid : accessValid (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) (LoadKind.width .b) = true := by
      by_contra invalid
      simp [recordStep, recordMicro, Micro.exec, recordImm, invalid] at step
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec,
      recordImm, valid, ite_true, Option.some.injEq] at step
    subst next
    have safe : OutsideReserve (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) :=
      load_avoids_address .b (recordReg d) (recordReg a)
        ((BitVec.ofNat 32 u).signExtend 64) guest away
    obtain ⟨out, hs, hr⟩ := native_load native_lb guest host (recordReg d) frame hp h6
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using valid)
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using safe)
    refine ⟨out, 7, 7, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19, recordImm] using hr
  · have merged : host.getReg .x31 = recordImm ⟨1, d, a, b, u⟩ :=
      h31.trans (combined_immediate ⟨1, d, a, b, u⟩ guest hr (by change arithmeticImmediate 1 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (aluaddi_spec aluaddi_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have valid : accessValid (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) (StoreKind.width .b) = true := by
      by_contra invalid
      simp [recordStep, recordMicro, Micro.exec, recordImm, invalid] at step
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec,
      recordImm, valid, ite_true, Option.some.injEq] at step
    subst next
    have safe : OutsideReserve (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) :=
      store_avoids_address .b (recordReg a) (recordReg b)
        ((BitVec.ofNat 32 u).signExtend 64) guest away
    obtain ⟨out, hs, hr⟩ := native_store native_sb guest host frame hp
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using valid)
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using safe)
    refine ⟨out, 5, 5, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19, recordImm] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨3, d, a, b, u⟩ guest hr (by change arithmeticRegister 3 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (aluadd_spec aluadd_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval,
      BinOp.eval, BitVec.add_zero, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_lui guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h29, h19] using hr
  · simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, k, hk, hs, hr⟩ := native_branch native_beq_block native_beq_fall
      guest host frame hp
    refine ⟨out, k, k, hs, Nat.le_trans hk (by decide), Nat.le_trans hk (by decide), ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19] using hr
  · simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_jalr guest host (recordReg d) frame hp h6
    refine ⟨out, 8, 8, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, h19] using hr
  · simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_jal guest host (recordReg d) frame hp h6
    refine ⟨out, 7, 7, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, h19] using hr
  · simp [recordStep, recordMicro] at step
  · have merged : host.getReg .x31 = recordImm ⟨9, d, a, b, u⟩ :=
      h31.trans (combined_immediate ⟨9, d, a, b, u⟩ guest hr (by change arithmeticImmediate 9 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (aluslli_spec aluslli_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨10, d, a, b, u⟩ guest hr (by change arithmeticRegister 10 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (alusll_spec alusll_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, k, hk, hs, hr⟩ := native_branch native_bne_block native_bne_fall
      guest host frame hp
    refine ⟨out, k, k, hs, Nat.le_trans hk (by decide), Nat.le_trans hk (by decide), ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19] using hr
  · have valid : accessValid (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) (StoreKind.width .w) = true := by
      by_contra invalid
      simp [recordStep, recordMicro, Micro.exec, recordImm, invalid] at step
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec,
      recordImm, valid, ite_true, Option.some.injEq] at step
    subst next
    have safe : OutsideReserve (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) :=
      store_avoids_address .w (recordReg a) (recordReg b)
        ((BitVec.ofNat 32 u).signExtend 64) guest away
    obtain ⟨out, hs, hr⟩ := native_store native_sw guest host frame hp
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using valid)
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using safe)
    refine ⟨out, 5, 5, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19, recordImm] using hr
  · have valid : accessValid (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) (LoadKind.width .d) = true := by
      by_contra invalid
      simp [recordStep, recordMicro, Micro.exec, recordImm, invalid] at step
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec,
      recordImm, valid, ite_true, Option.some.injEq] at step
    subst next
    have safe : OutsideReserve (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) :=
      load_avoids_address .d (recordReg d) (recordReg a)
        ((BitVec.ofNat 32 u).signExtend 64) guest away
    obtain ⟨out, hs, hr⟩ := native_load native_ld guest host (recordReg d) frame hp h6
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using valid)
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using safe)
    refine ⟨out, 7, 7, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19, recordImm] using hr
  · have valid : accessValid (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) (StoreKind.width .d) = true := by
      by_contra invalid
      simp [recordStep, recordMicro, Micro.exec, recordImm, invalid] at step
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec,
      recordImm, valid, ite_true, Option.some.injEq] at step
    subst next
    have safe : OutsideReserve (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) :=
      store_avoids_address .d (recordReg a) (recordReg b)
        ((BitVec.ofNat 32 u).signExtend 64) guest away
    obtain ⟨out, hs, hr⟩ := native_store native_sd guest host frame hp
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using valid)
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using safe)
    refine ⟨out, 5, 5, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19, recordImm] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨15, d, a, b, u⟩ guest hr (by change arithmeticRegister 15 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (alusltu_spec alusltu_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have merged : host.getReg .x31 = recordImm ⟨16, d, a, b, u⟩ :=
      h31.trans (combined_immediate ⟨16, d, a, b, u⟩ guest hr (by change arithmeticImmediate 16 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (aluxori_spec aluxori_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have valid : accessValid (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) (LoadKind.width .hu) = true := by
      by_contra invalid
      simp [recordStep, recordMicro, Micro.exec, recordImm, invalid] at step
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec,
      recordImm, valid, ite_true, Option.some.injEq] at step
    subst next
    have safe : OutsideReserve (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) :=
      load_avoids_address .hu (recordReg d) (recordReg a)
        ((BitVec.ofNat 32 u).signExtend 64) guest away
    obtain ⟨out, hs, hr⟩ := native_load native_lhu guest host (recordReg d) frame hp h6
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using valid)
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using safe)
    refine ⟨out, 7, 7, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19, recordImm] using hr
  · have merged : host.getReg .x31 = recordImm ⟨18, d, a, b, u⟩ :=
      h31.trans (combined_immediate ⟨18, d, a, b, u⟩ guest hr (by change arithmeticImmediate 18 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (alusrli_spec alusrli_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨19, d, a, b, u⟩ guest hr (by change arithmeticRegister 19 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (alusrl_spec alusrl_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, k, hk, hs, hr⟩ := native_branch native_bge_block native_bge_fall
      guest host frame hp
    refine ⟨out, k, k, hs, Nat.le_trans hk (by decide), Nat.le_trans hk (by decide), ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19] using hr
  · have valid : accessValid (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) (LoadKind.width .wu) = true := by
      by_contra invalid
      simp [recordStep, recordMicro, Micro.exec, recordImm, invalid] at step
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec,
      recordImm, valid, ite_true, Option.some.injEq] at step
    subst next
    have safe : OutsideReserve (guest.getReg (recordReg a) +
        (BitVec.ofNat 32 u).signExtend 64) :=
      load_avoids_address .wu (recordReg d) (recordReg a)
        ((BitVec.ofNat 32 u).signExtend 64) guest away
    obtain ⟨out, hs, hr⟩ := native_load native_lwu guest host (recordReg d) frame hp h6
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using valid)
      (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h29, recordImm] using safe)
    refine ⟨out, 7, 7, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19, recordImm] using hr
  · have merged : host.getReg .x31 = recordImm ⟨22, d, a, b, u⟩ :=
      h31.trans (combined_immediate ⟨22, d, a, b, u⟩ guest hr (by change arithmeticImmediate 22 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (aluori_spec aluori_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨23, d, a, b, u⟩ guest hr (by change arithmeticRegister 23 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (aluor_spec aluor_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, k, hk, hs, hr⟩ := native_branch native_bltu_block native_bltu_fall
      guest host frame hp
    refine ⟨out, k, k, hs, Nat.le_trans hk (by decide), Nat.le_trans hk (by decide), ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19] using hr
  · have merged : host.getReg .x31 = recordImm ⟨25, d, a, b, u⟩ :=
      h31.trans (combined_immediate ⟨25, d, a, b, u⟩ guest hr (by change arithmeticImmediate 25 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (aluandi_spec aluandi_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨26, d, a, b, u⟩ guest hr (by change arithmeticRegister 26 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (aluand_spec aluand_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, k, hk, hs, hr⟩ := native_branch native_bgeu_block native_bgeu_fall
      guest host frame hp
    refine ⟨out, k, k, hs, Nat.le_trans hk (by decide), Nat.le_trans hk (by decide), ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, h28, h29, h19] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨28, d, a, b, u⟩ guest hr (by change arithmeticRegister 28 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (alumul_spec alumul_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 9, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨29, d, a, b, u⟩ guest hr (by change arithmeticRegister 29 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (alumulhu_spec alumulhu_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 9, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨30, d, a, b, u⟩ guest hr (by change arithmeticRegister 30 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (aludivu_spec aludivu_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 9, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨31, d, a, b, u⟩ guest hr (by change arithmeticRegister 31 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (aluremu_spec aluremu_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 9, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
  · have merged : host.getReg .x31 = guest.getReg (recordReg b) :=
      h31.trans (combined_register ⟨32, d, a, b, u⟩ guest hr (by change arithmeticRegister 32 = true; decide))
    simp only [recordStep, recordMicro, Option.bind_some, Micro.exec, Src.eval, Option.some.injEq] at step
    subst next
    obtain ⟨out, hs, hr⟩ := native_arithmetic (alusub_spec alusub_at)
      guest host (recordReg d) frame hp h6
    refine ⟨out, 6, 6, hs, by decide, by decide, ?_⟩
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, h7, merged, h19, recordImm] using hr
#print axioms record_ordinary

/-- Native fetch/dispatch followed by every ordinary handler fits the exact
observed 28-step/29-cycle envelope universally under the stated safe access. -/
theorem record_full_ordinary (guest host next : MachineState) (i : Fin 914)
    (related : VmRelated guest host)
    (hguestpc : guest.pc = BitVec.ofNat 64 (0x1000 + 4 * i.val))
    (step : recordStep (recordAt i) guest = some next)
    (away : RecordAvoids (recordAt i) guest) :
    ∃ out n c, Steps vmImage host n c out ∧ n ≤ 28 ∧ c ≤ 29 ∧ VmRelated next out := by
  obtain ⟨mid, hs, hp, h6, h7, h28, h29, h31, h19, fm⟩ := fetch_dispatch guest host i related hguestpc
  obtain ⟨out, n, c, ht, hn, hc, hr⟩ := record_ordinary (recordAt i) guest mid next (recordAt_mem i)
    (record_bounds_mem (recordAt i) (recordAt_mem i)).1 ⟨fm, hp, h6, h7, h28, h29, h31, h19⟩ step away
  exact ⟨out, 20 + n, 20 + c, hs.trans ht, by omega, by omega, hr⟩
#print axioms record_full_ordinary

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmOrdinary


section R50Bundle_SafeSegment

/-!
# Query-aware guest traces with explicit data-access separation

This companion does not prove the whole keygen footprint. It states exactly the
missing invariant and composes checked ordinary blocks with validated HASH heads.
The transport requires all native handler simulations as separate hypotheses.
-/
namespace YukonR50.SafeSegment

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.Save1Footprint
open YukonR50.VmTransport

/-- Both the complete HASH input range and all 32 output bytes avoid [lo,hi). -/
def HashAvoids (lo hi : Nat) (s : MachineState) : Prop :=
  ((s.getReg .x10).toNat + (s.getReg .x11).toNat ≤ lo ∨ hi ≤ (s.getReg .x10).toNat) ∧
  ((s.getReg .x12).toNat + 32 ≤ lo ∨ hi ≤ (s.getReg .x12).toNat)

inductive SafeSegment (image : Image) (H : Hash) (lo hi : Nat) :
    MachineState → Nat → Nat → List Query → MachineState → Prop where
  | refl (s) : SafeSegment image H lo hi s 0 0 [] s
  | ordinary {s t u i n c qs}
      (fetches : fetch image s = some i)
      (steps : ordinaryStep s i = some t)
      (avoids : InstructionAvoids lo hi s i)
      (tail : SafeSegment image H lo hi t n c qs u) :
      SafeSegment image H lo hi s (n + 1) (instructionCycles i + c) qs u
  | hash {s u n c qs}
      (fetches : fetch image s = some (.base .ECALL))
      (tag : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true)
      (avoids : HashAvoids lo hi s)
      (tail : SafeSegment image H lo hi (writeHash s (H (hashInput s))) n c qs u) :
      SafeSegment image H lo hi s (n + 1)
        (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks + c)
        (hashInput s :: qs) u

theorem SafeSegment.erase {image : Image} {H : Hash} {lo hi : Nat}
    {s t : MachineState} {n c : Nat} {qs : List Query}
    (run : SafeSegment image H lo hi s n c qs t) : Segment image H s n c qs t := by
  induction run with
  | refl => exact .refl _
  | ordinary hf hs ha tail ih => exact .ordinary hf hs ih
  | hash hf ht hv ha tail ih => exact .hash hf ht hv ih

theorem SafeSegment.trans {image : Image} {H : Hash} {lo hi : Nat}
    {s t u : MachineState} {n c m d : Nat} {qs rs : List Query}
    (left : SafeSegment image H lo hi s n c qs t)
    (right : SafeSegment image H lo hi t m d rs u) :
    SafeSegment image H lo hi s (n + m) (c + d) (qs ++ rs) u := by
  induction left with
  | refl => simpa using right
  | ordinary hf hs ha tail ih =>
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        SafeSegment.ordinary hf hs ha (ih right)
  | hash hf ht hv ha tail ih =>
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        SafeSegment.hash hf ht hv ha (ih right)

/-- Every checked ordinary block is a query-free safe segment, for every oracle. -/
theorem SafeSegment.of_safeSteps {image : Image} (H : Hash) {lo hi : Nat}
    {s t : MachineState} {n c : Nat} (run : SafeSteps image lo hi s n c t) :
    SafeSegment image H lo hi s n c [] t := by
  induction run with
  | refl => exact .refl _
  | step hf hs ha tail ih => exact .ordinary hf hs ha ih

/-- Native handler simulations may use the proved access-separation premise.
R need only describe current guest/host states; it need not assert all future
accesses before the guest trace has been checked. -/
structure SafeSimulation (guest host : Image) (H : Hash) (lo hi : Nat)
    (R : MachineState → MachineState → Prop) (K : Nat) : Prop where
  ordinary : ∀ {g g' h i}, R g h → fetch guest g = some i →
    ordinaryStep g i = some g' → InstructionAvoids lo hi g i →
    ∃ h' n c, Segment host H h n c [] h' ∧ n ≤ K ∧ c ≤ K ∧ R g' h'
  hash : ∀ {g h}, R g h → fetch guest g = some (.base .ECALL) →
    g.getReg .x5 = 0 → hashArgumentsValid g = true → HashAvoids lo hi g →
    ∃ h' n c, Segment host H h n c [hashInput g] h' ∧ n ≤ K ∧
      c ≤ K + ORACLE_QUERY_RISCV_CYCLES * (hashInput g).blocks ∧
      R (writeHash g (H (hashInput g))) h'

/-- Exact query order/multiplicity and explicit costs under all handler proofs. -/
theorem SafeSegment.transport {guest host : Image} {H : Hash} {lo hi : Nat}
    {R : MachineState → MachineState → Prop} {K : Nat}
    (simulation : SafeSimulation guest host H lo hi R K)
    {g g' h : MachineState} {n c : Nat} {qs : List Query}
    (run : SafeSegment guest H lo hi g n c qs g') (related : R g h) :
    ∃ h' m d, Segment host H h m d qs h' ∧ m ≤ K * n ∧
      d ≤ K * n + ORACLE_QUERY_RISCV_CYCLES * blocks qs ∧ R g' h' := by
  induction run generalizing h with
  | refl g => exact ⟨h, 0, 0, .refl h, by simp, by simp, related⟩
  | @ordinary g t u i n c qs hf hs ha tail ih =>
      obtain ⟨h1, m1, d1, head, hm1, hd1, hr1⟩ := simulation.ordinary related hf hs ha
      obtain ⟨h2, m2, d2, rest, hm2, hd2, hr2⟩ := ih hr1
      refine ⟨h2, m1 + m2, d1 + d2, ?_, ?_, ?_, hr2⟩
      · simpa using head.trans rest
      · simp only [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [Nat.mul_add, Nat.mul_one]
        omega
  | @hash g u n c qs hf ht hv ha tail ih =>
      obtain ⟨h1, m1, d1, head, hm1, hd1, hr1⟩ := simulation.hash related hf ht hv ha
      obtain ⟨h2, m2, d2, rest, hm2, hd2, hr2⟩ := ih hr1
      refine ⟨h2, m1 + m2, d1 + d2, ?_, ?_, ?_, hr2⟩
      · simpa using head.trans rest
      · simp only [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [blocks_cons, Nat.mul_add, Nat.mul_one]
        omega

#print axioms SafeSegment.erase
#print axioms SafeSegment.trans
#print axioms SafeSegment.of_safeSteps
#print axioms SafeSegment.transport

end YukonR50.SafeSegment

end R50Bundle_SafeSegment


section R50Bundle_VmHashRelation

/-! Exact HASH operand/query and memory preservation. Actual original-program
range exclusion is supplied by SafeSegment.HashAvoids; no whole-program
footprint is inferred from endpoint memory equality. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open YukonR50.VmTransport YukonR50.SafeSegment

theorem hash_valid_facts (s : MachineState) (valid : hashArgumentsValid s = true) :
    (0 < (s.getReg .x11).toNat ∧ (s.getReg .x11).toNat % 64 = 0) ∧
    (s.getReg .x10).toNat + (s.getReg .x11).toNat ≤ MEMORY_BYTES ∧
    (s.getReg .x12).toNat + 32 ≤ MEMORY_BYTES := by
  simp only [hashArgumentsValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact ⟨valid.1.1.1.2, valid.1.1.2, valid.2⟩
#print axioms hash_valid_facts

private theorem full_block_length (n : Nat) (positive : 0 < n) (multiple : n % 64 = 0) :
    64 * (n / 64 - 1 + 1) = n := by
  have division := Nat.mod_add_div n 64
  rw [multiple] at division
  omega

/-- The VM issues the identical complete HASH Query, not just an equal digest. -/
theorem related_hash_input {guest host : MachineState}
    (memory : MemoryAgreeOutside guest host)
    (h10 : host.getReg .x10 = guest.getReg .x10)
    (h11 : host.getReg .x11 = guest.getReg .x11)
    (valid : hashArgumentsValid guest = true)
    (away : HashAvoids 0xe00000 0xe05000 guest) : hashInput host = hashInput guest := by
  have facts := hash_valid_facts guest valid
  have length := full_block_length _ facts.1.1 facts.1.2
  have eqbytes : EqualOutside 0xe00000 0xe05000 host guest :=
    fun a ha => memory_agree_byte memory a ha
  apply EqualOutside.hashInput eqbytes h10 h11
  · simpa only [h10, h11, length] using away.1
  · simpa only [h10, h11, length] using facts.2.1
#print axioms related_hash_input

private theorem output_offset_nat (n off : Nat) (range : n + 32 ≤ 16777216)
    (small : off < 32) :
    off < 2 ^ 64 ∧ n + off < 2 ^ 64 := by omega

private theorem output_offset_away_nat (n off : Nat) (small : off < 32)
    (away : n + 32 ≤ 0xe00000 ∨ 0xe05000 ≤ n) :
    n + off < 0xe00000 ∨ 0xe05000 ≤ n + off := by omega

theorem hash_output_outside (destination : Word) (off : Nat) (small : off < 32)
    (range : destination.toNat + 32 ≤ MEMORY_BYTES)
    (away : destination.toNat + 32 ≤ 0xe00000 ∨ 0xe05000 ≤ destination.toNat) :
    OutsideReserve (destination + BitVec.ofNat 64 off) := by
  have bounds := output_offset_nat destination.toNat off range small
  change (destination + BitVec.ofNat 64 off).toNat < 0xe00000 ∨
    0xe05000 ≤ (destination + BitVec.ofNat 64 off).toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounds.1,
    Nat.mod_eq_of_lt bounds.2]
  exact output_offset_away_nat _ _ small away
#print axioms hash_output_outside

/-- One oracle answer updates exactly the guest external memory, while the VM
private state survives all four actual output words. The virtual PC remains
at its old value until the existing native advance tail runs. -/
theorem frame_hash_write (guest host : MachineState) (frame : VmFrame guest host)
    (h12 : host.getReg .x12 = guest.getReg .x12)
    (valid : hashArgumentsValid guest = true)
    (away : HashAvoids 0xe00000 0xe05000 guest) (answer : BitVec 256) :
    VmFrame ((writeHash guest answer).setPC guest.pc) (writeHash host answer) := by
  have facts := hash_valid_facts guest valid
  have outside (off : Nat) (small : off < 32) :
      OutsideReserve (host.getReg .x12 + BitVec.ofNat 64 off) := by
    rw [h12]
    exact hash_output_outside _ off small facts.2.2 away.2
  have o0 : OutsideReserve (host.getReg .x12) := by simpa using outside 0 (by decide)
  have o8 : OutsideReserve (host.getReg .x12 + 8#64) := outside 8 (by decide)
  have o16 : OutsideReserve (host.getReg .x12 + 16#64) := outside 16 (by decide)
  have o24 : OutsideReserve (host.getReg .x12 + 24#64) := outside 24 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [writeHash_getReg] using frame.base
  · simpa only [writeHash_getReg, MachineState.setPC] using frame.virtualPc
  · simpa only [writeHash_getReg] using frame.indexBase
  · simpa only [writeHash_getReg] using frame.dispatchBase
  · intro r
    simpa only [MachineState.getReg_setPC] using registers_agree_hash frame.registers o0 o8 o16 o24 answer r
  · intro a ha
    simpa only [MachineState.getMem_setPC] using memory_agree_hash frame.memory h12 answer a ha
  · intro i
    have inside := record_address_inside i
    rw [writeHash_getMem_ne host answer (recordAddressAt i)
      (inside_ne_outside _ _ inside o0) (inside_ne_outside _ _ inside o8)
      (inside_ne_outside _ _ inside o16) (inside_ne_outside _ _ inside o24)]
    exact frame.records i
#print axioms frame_hash_write

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmHashRelation


section R50Bundle_VmNativeEcall

/-! Exact native ECALL forwarding, HASH and return tail. The four argument loads
are already checked native blocks; the oracle step below is the unchanged
contest HASH step and retains exactly one original Query. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open YukonR50.VmTransport YukonR50.SafeSegment

def ecallWord : List (BitVec 32) := [0x73#32]
theorem ecall_at : CodeAt vmImage 0x1258#64 ecallWord := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ecallWord <+: vmCode.drop 150
  decide +kernel
#print axioms ecall_at

theorem ecall_fetch (s : MachineState) (hpc : s.pc = 0x1258#64) :
    fetch vmImage s = some (.base .ECALL) := (ecall_at.fetch s hpc).trans (by rfl)
#print axioms ecall_fetch

def ecallTailWords : List (BitVec 32) := [0xf99ff06f#32]
shrincs_block ecallTailSym := symRun {} ecallTailWords 0x125c#64 2

theorem ecallTail_at : CodeAt vmImage 0x125c#64 ecallTailWords := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ecallTailWords <+: vmCode.drop 151
  decide +kernel
#print axioms ecallTail_at

theorem ecallTail_spec (s : MachineState) (hpc : s.pc = 0x125c#64) :
    ∃ t, Steps vmImage s 1 1 t ∧ t.pc = 0x11f4#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : ecallTailSym.res.obligs s := by simp [Result.obligs, ecallTailSym.res, Oblig.all]
  refine ⟨ecallTailSym.res.toState s, symRun_sound ecallTailSym ecallTail_at s hpc ho, ?_, ?_, ?_⟩
  · rfl
  · intro r; cases r <;> rfl
  · intro a; rfl
#print axioms ecallTail_spec

theorem native_ecall_args (guest host : MachineState) (frame : VmFrame guest host)
    (hpc : host.pc = 0x1248#64) :
    ∃ out, Steps vmImage host 4 4 out ∧ out.pc = 0x1258#64 ∧
      out.getReg .x5 = guest.getReg .x5 ∧ out.getReg .x10 = guest.getReg .x10 ∧
      out.getReg .x11 = guest.getReg .x11 ∧ out.getReg .x12 = guest.getReg .x12 ∧
      out.getReg .x19 = host.getReg .x19 ∧ VmFrame guest out := by
  obtain ⟨out, hs, hp, h5, h10, h11, h12, hf, hm⟩ :=
    ecallArgs_spec ecallArgs_at host hpc frame.base
  refine ⟨out, hs, hp, h5.trans (frame.registers .x5), h10.trans (frame.registers .x10),
    h11.trans (frame.registers .x11), h12.trans (frame.registers .x12),
    hf .x19 (by decide) (by decide) (by decide) (by decide), ?_⟩
  exact frame_unchanged frame
    (hf .x8 (by decide) (by decide) (by decide) (by decide))
    (hf .x9 (by decide) (by decide) (by decide) (by decide))
    (hf .x18 (by decide) (by decide) (by decide) (by decide))
    (hf .x21 (by decide) (by decide) (by decide) (by decide)) hm
#print axioms native_ecall_args

theorem native_ecall_tail (guest host : MachineState) (frame : VmFrame guest host)
    (hpc : host.pc = 0x125c#64) :
    ∃ out, Steps vmImage host 3 3 out ∧ VmRelated (guest.setPC (host.getReg .x19)) out := by
  obtain ⟨mid, hs, hp, hf, hm⟩ := ecallTail_spec host hpc
  have fm := frame_unchanged frame (hf .x8) (hf .x9) (hf .x18) (hf .x21) hm
  obtain ⟨out, ht, hr⟩ := native_advance guest mid fm hp
  refine ⟨out, hs.trans ht, ?_⟩
  simpa only [hf .x19] using hr
#print axioms native_ecall_tail

private theorem set_pc_restore (s : MachineState) (p : Word) :
    (s.setPC p).setPC s.pc = s := by cases s; rfl

private theorem hash_cost_add (c : Nat) : 4 + (c + 3) = 7 + c := by omega

/-- The actual ECALL handler makes exactly one original HASH query and returns
with the precise architectural state represented, for every oracle answer. -/
theorem native_hash (H : Hash) (guest host : MachineState) (frame : VmFrame guest host)
    (hpc : host.pc = 0x1248#64) (nextPc : host.getReg .x19 = guest.pc + 4#64)
    (tag : guest.getReg .x5 = 0#64) (valid : hashArgumentsValid guest = true)
    (away : HashAvoids 0xe00000 0xe05000 guest) :
    ∃ out, Segment vmImage H host 8
      (7 + ORACLE_QUERY_RISCV_CYCLES * (hashInput guest).blocks) [hashInput guest] out ∧
      VmRelated (writeHash guest (H (hashInput guest))) out := by
  obtain ⟨arg, ha, hp, h5, h10, h11, h12, h19, fa⟩ := native_ecall_args guest host frame hpc
  have query := related_hash_input fa.memory h10 h11 valid away
  have hostValid : hashArgumentsValid arg = true := by
    simpa only [hashArgumentsValid, h10, h11, h12] using valid
  have fh := frame_hash_write guest arg fa h12 valid away (H (hashInput guest))
  have afterPc : (writeHash arg (H (hashInput guest))).pc = 0x125c#64 := by
    rw [writeHash_pc, hp]
    decide
  obtain ⟨out, ht, hr⟩ := native_ecall_tail _ _ fh afterPc
  have finalState :
      ((writeHash guest (H (hashInput guest))).setPC guest.pc).setPC
        ((writeHash arg (H (hashInput guest))).getReg .x19) =
      writeHash guest (H (hashInput guest)) := by
    rw [writeHash_getReg, h19, nextPc]
    exact set_pc_restore (writeHash guest (H (hashInput guest))) guest.pc
  have tailSegment : Segment vmImage H (writeHash arg (H (hashInput arg))) 3 3 [] out := by
    rw [query]
    exact steps_to_segment H ht
  have hashSegment := Segment.hash (ecall_fetch arg hp) (h5.trans tag) hostValid tailSegment
  have whole := (steps_to_segment H ha).trans hashSegment
  refine ⟨out, ?_, ?_⟩
  · simpa only [query, List.nil_append, hash_cost_add] using whole
  · simpa only [finalState] using hr
#print axioms native_hash

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmNativeEcall


section R50Bundle_VmSimulation

/-! The exact frozen engine's complete per-instruction safe simulation.
This still requires native boot and an all-path original keygen SafeSegment.
The generic OriginalCode premise is discharged once against the original
accepted/pending image definition during final exact-source composition. -/
namespace ShrincsGolfCandidate.R50.SemanticVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open YukonR50.Save1Footprint YukonR50.VmTransport YukonR50.SafeSegment

theorem original_ordinary_simulation {image : Image} (code : OriginalCode image)
    (H : Hash) (guest next host : MachineState) (instruction : Instruction)
    (related : VmRelated guest host) (fetched : fetch image guest = some instruction)
    (step : ordinaryStep guest instruction = some next)
    (away : InstructionAvoids 0xe00000 0xe05000 guest instruction) :
    ∃ out n c, Segment vmImage H host n c [] out ∧ n ≤ 28 ∧ c ≤ 29 ∧ VmRelated next out := by
  obtain ⟨i, hp, hd⟩ := original_fetch_index code guest instruction fetched
  obtain ⟨m, hm, hc, hs⟩ := original_ordinary_record i instruction guest next hd step
  have rs : recordStep (recordAt i) guest = some next := by
    simp only [recordStep, hm, Option.bind_some, hs]
  have ra : RecordAvoids (recordAt i) guest := by
    change (match recordMicro (recordAt i) with | some m => MicroAvoids 0xe00000 0xe05000 guest m | none => True)
    rw [hm]
    exact classify_avoids instruction m guest _ _ hc away
  obtain ⟨out, n, c, run, hn, hcost, hr⟩ := record_full_ordinary guest host next i related hp rs ra
  exact ⟨out, n, c, steps_to_segment H run, hn, hcost, hr⟩
#print axioms original_ordinary_simulation

private theorem hash_prefix_cost (c : Nat) : 20 + (7 + c) = 27 + c := by omega

theorem original_hash_simulation {image : Image} (code : OriginalCode image)
    (H : Hash) (guest host : MachineState) (related : VmRelated guest host)
    (fetched : fetch image guest = some (.base .ECALL))
    (tag : guest.getReg .x5 = 0#64) (valid : hashArgumentsValid guest = true)
    (away : HashAvoids 0xe00000 0xe05000 guest) :
    ∃ out, Segment vmImage H host 28
      (27 + ORACLE_QUERY_RISCV_CYCLES * (hashInput guest).blocks) [hashInput guest] out ∧
      VmRelated (writeHash guest (H (hashInput guest))) out := by
  obtain ⟨i, hp, hd⟩ := original_fetch_index code guest (.base .ECALL) fetched
  have classified : recordMicro (recordAt i) = none := original_classify i (.base .ECALL) hd
  have op := record_micro_none (recordAt i)
    (record_bounds_mem (recordAt i) (recordAt_mem i)).1 classified
  obtain ⟨mid, hs, hm, h6, h7, h28, h29, h31, h19, fm⟩ := fetch_dispatch guest host i related hp
  have handlerPc : mid.pc = 0x1248#64 := by simpa only [op, handlerPC] using hm
  obtain ⟨out, hh, hr⟩ := native_hash H guest mid fm handlerPc h19 tag valid away
  refine ⟨out, ?_, hr⟩
  simpa only [List.nil_append, hash_prefix_cost] using (steps_to_segment H hs).trans hh
#print axioms original_hash_simulation

/-- The exact per-step assumptions required by the safe transport theorem.
The 128 bound is conservative relative to the checked ordinary28/29 and HASH
28/(27+charge) bounds; HASH compression accounting is unchanged. -/
theorem native_safe_simulation {image : Image} (code : OriginalCode image) (H : Hash) :
    SafeSimulation image vmImage H 0xe00000 0xe05000 VmRelated 128 := by
  constructor
  · intro guest next host instruction related fetched step away
    obtain ⟨out, n, c, run, hn, hc, hr⟩ :=
      original_ordinary_simulation code H guest next host instruction related fetched step away
    exact ⟨out, n, c, run, Nat.le_trans hn (by decide), Nat.le_trans hc (by decide), hr⟩
  · intro guest host related fetched tag valid away
    obtain ⟨out, run, hr⟩ := original_hash_simulation code H guest host related fetched tag valid away
    exact ⟨out, 28, 27 + ORACLE_QUERY_RISCV_CYCLES * (hashInput guest).blocks,
      run, by decide, Nat.add_le_add_right (by decide : 27 ≤ 128) _, hr⟩
#print axioms native_safe_simulation

/-- Forward the actual successful HALT after the last translated guest step.
The returned outside-memory relation is enough to read the original output
buffers once final composition supplies their unchanged layout bounds. -/
theorem original_halt_forward {image : Image} (code : OriginalCode image)
    (guest host : MachineState) (related : VmRelated guest host)
    (fetched : fetch image guest = some (.base .ECALL))
    (tag : guest.getReg .x5 = 1#64) (exitCode : guest.getReg .x10 = 0#64) :
    ∃ out, Steps vmImage host 24 24 out ∧ fetch vmImage out = some (.base .ECALL) ∧
      out.getReg .x5 = 1#64 ∧ out.getReg .x10 = 0#64 ∧ MemoryAgreeOutside guest out := by
  obtain ⟨i, hp, hd⟩ := original_fetch_index code guest (.base .ECALL) fetched
  have classified : recordMicro (recordAt i) = none := original_classify i (.base .ECALL) hd
  have op := record_micro_none (recordAt i)
    (record_bounds_mem (recordAt i) (recordAt_mem i)).1 classified
  obtain ⟨mid, hs, hm, h6, h7, h28, h29, h31, h19, fm⟩ := fetch_dispatch guest host i related hp
  have handlerPc : mid.pc = 0x1248#64 := by simpa only [op, handlerPC] using hm
  obtain ⟨out, ht, hout, h5, h10, h11, h12, hnext, fo⟩ := native_ecall_args guest mid fm handlerPc
  exact ⟨out, hs.trans ht, ecall_fetch out hout, h5.trans tag, h10.trans exitCode, fo.memory⟩
#print axioms original_halt_forward

end ShrincsGolfCandidate.R50.SemanticVm

end R50Bundle_VmSimulation


section R50Bundle_TraceSimRun

/-!
# Prefix certificates that retain functional postconditions and every access

This companion to the unchanged upstream SimRun is for mechanically strengthening
its routine proofs. Run records an actual finite SafeSegment for every oracle,
with the exact ideal query sequence, exact block/call counts and the original
functional Post. Endpoint frames are never used to infer intermediate safety.
The combinator statements follow the original shrincs.golf Base/VfCommonHelpers
interfaces (Apache-2.0), so existing value reasoning can travel with the new
trace instead of being guessed from a CPS certificate after the fact.
-/
namespace YukonR50.TraceSimRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open YukonR50.Save1Footprint YukonR50.SafeSegment YukonR50.VmTransport

set_option maxHeartbeats 1000000

theorem queries_bind {α β : Type} (H : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    queries H (p >>= k) = queries H p ++ queries H (k (evalWithAnswerFn H p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q f ih =>
      rw [bind_assoc, evalWithAnswerFn_bind]
      change q :: queries H (f (H q) >>= k) =
        (q :: queries H (f (H q))) ++ queries H (k (evalWithAnswerFn H (f (H q))))
      rw [ih]
      rfl

/-- A real prefix, for each oracle, at the exact state satisfying Post. -/
def Run (image : Image) (s : MachineState) {α : Type}
    (ideal : OracleComp HashSpec α) (maxSteps : Nat)
    (Post : MachineState → α → ExecCost → Prop) : Prop :=
  ∀ H : Hash, ∃ (t : MachineState) (c : ExecCost), c.steps ≤ maxSteps ∧
    SafeSegment image H 0xe00000 0xe05000 s c.steps c.cycles (queries H ideal) t ∧
    c.blocks = blocks (queries H ideal) ∧ c.calls = (queries H ideal).length ∧
    Post t (evalWithAnswerFn H ideal) c

theorem Run.conseq {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
    {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (h : Run image s ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
    Run image s ideal m₂ P₂ := by
  intro H
  obtain ⟨t, c, hc, run, hb, hn, hp⟩ := h H
  exact ⟨t, c, hc.trans hm, run, hb, hn, himp t _ c hp hc⟩

theorem Run.of_steps {image : Image} {s t : MachineState} {k cyc : Nat}
    (h : SafeSteps image 0xe00000 0xe05000 s k cyc t) :
    Run image s (pure ()) k (fun t' _ c => t' = t ∧ c = ⟨k, cyc, 0, 0⟩) := by
  intro H
  exact ⟨t, ⟨k, cyc, 0, 0⟩, le_rfl, SafeSegment.of_safeSteps H h, rfl, rfl, rfl, rfl⟩

theorem Run.of_steps_val {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type}
    (val : α) (h : SafeSteps image 0xe00000 0xe05000 s k cyc t) :
    Run image s (pure val) k
      (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩) := by
  intro H
  exact ⟨t, ⟨k, cyc, 0, 0⟩, le_rfl, SafeSegment.of_safeSteps H h,
    rfl, rfl, rfl, rfl, rfl⟩

theorem Run.of_hash {image : Image} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (ht : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hq : hashInput s = q)
    (ha : HashAvoids 0xe00000 0xe05000 s) :
    Run image s (hQuery q) 1
      (fun t a c => t = writeHash s a ∧
        c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩) := by
  intro H
  have actual : SafeSegment image H 0xe00000 0xe05000 s 1
      (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) [hashInput s]
      (writeHash s (H (hashInput s))) :=
    SafeSegment.hash hf ht hv ha (SafeSegment.refl _)
  rw [hq] at actual
  have htrace : queries H (hQuery q) = [q] := by rfl
  refine ⟨writeHash s (H q), ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩,
    le_rfl, ?_, ?_, rfl, rfl, rfl⟩
  · simpa only [htrace, Nat.add_zero] using actual
  · simp only [htrace, blocks_cons, blocks_nil, Nat.add_zero]

theorem Run.bind {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : Run image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      Run image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    Run image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) := by
  intro H
  obtain ⟨t, c₁, hm₁, first, hb₁, hn₁, hp₁⟩ := h₁ H
  obtain ⟨u, c₂, hm₂, second, hb₂, hn₂, hp₂⟩ := h₂ t _ c₁ hp₁ hm₁ H
  refine ⟨u, c₁.add c₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.add_le_add hm₁ hm₂
  · rw [queries_bind]
    exact first.trans second
  · simp only [ExecCost.add, queries_bind, blocks_append, hb₁, hb₂]
  · simp only [ExecCost.add, queries_bind, List.length_append, hn₁, hn₂]
  · rw [evalWithAnswerFn_bind]
    exact ⟨t, _, c₁, c₂, hp₁, hm₁, hp₂, hm₂, rfl⟩

theorem Run.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : Run image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      Run image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    Run image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by
    rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _
    exact hq)

theorem Run.steps_then {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : SafeSteps image 0xe00000 0xe05000 s k cyc t) (hr : Run image t ideal m P) :
    Run image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c') := by
  intro H
  obtain ⟨u, c, hm, run, hb, hn, hp⟩ := hr H
  refine ⟨u, (ExecCost.mk k cyc 0 0).add c, Nat.add_le_add_left hm k, ?_, ?_, ?_, c, hp, hm, rfl⟩
  · simpa only [ExecCost.add, List.nil_append] using (SafeSegment.of_safeSteps H hs).trans run
  · simpa only [ExecCost.add, Nat.zero_add] using hb
  · simpa only [ExecCost.add, Nat.zero_add] using hn

theorem Run.then_steps_var {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : Run image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ SafeSteps image 0xe00000 0xe05000 t k cyc u ∧
        Q u a (c.add ⟨k, cyc, 0, 0⟩)) : Run image s ideal (m + M) Q := by
  intro H
  obtain ⟨t, c, hm, run, hb, hn, hp⟩ := hr H
  obtain ⟨k, cyc, u, hk, tail, hq⟩ := hs t _ c hp hm
  refine ⟨u, c.add ⟨k, cyc, 0, 0⟩, Nat.add_le_add hm hk, ?_, ?_, ?_, hq⟩
  · simpa only [ExecCost.add, List.append_nil] using run.trans (SafeSegment.of_safeSteps H tail)
  · simpa only [ExecCost.add, Nat.add_zero] using hb
  · simpa only [ExecCost.add, Nat.add_zero] using hn

theorem Run.then_steps {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop} {f : MachineState → MachineState}
    (hr : Run image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      SafeSteps image 0xe00000 0xe05000 t k cyc (f t)) :
    Run image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨k, cyc, 0, 0⟩) :=
  hr.then_steps_var (fun t a c hp hc =>
    ⟨k, cyc, f t, le_rfl, hs t a c hp hc, t, c, hp, hc, rfl, rfl⟩)

theorem Run.map {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : Run image s ideal m P) :
    Run image s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  intro H
  obtain ⟨t, c, hm, run, hb, hn, hp⟩ := h H
  refine ⟨t, c, hm, ?_, ?_, ?_, _, hp, ?_⟩
  · rw [queries_map]
    exact run
  · rw [queries_map]
    exact hb
  · rw [queries_map]
    exact hn
  · rw [evalWithAnswerFn_map]

#print axioms queries_bind
#print axioms Run.conseq
#print axioms Run.of_steps
#print axioms Run.of_steps_val
#print axioms Run.of_hash
#print axioms Run.bind
#print axioms Run.bind_flat
#print axioms Run.steps_then
#print axioms Run.then_steps_var
#print axioms Run.then_steps
#print axioms Run.map
end YukonR50.TraceSimRun

end R50Bundle_TraceSimRun


section R50Bundle_VmKeygenTransport

/-! Query-preserving completion of the frozen semantic interpreter.
This theorem consumes an actual all-access safe guest prefix and an actual
native boot prefix. Neither premise is inferred from endpoint agreement.
The full official initialState and keygen ideal are instantiated separately. -/
namespace YukonR50.VmKeygenTransport
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.VmTransport YukonR50.SafeSegment
set_option maxRecDepth 8000

theorem query_blocks {α : Type} (H : Hash) (p : OracleComp HashSpec α) :
    blocks (queries H p) = ShrincsGolfCandidate.S2795.Scheme.compBlocks H p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
      change q.blocks + blocks (queries H (k (H q))) =
        q.blocks + ShrincsGolfCandidate.S2795.Scheme.compBlocks H (k (H q))
      rw [ih]
#print axioms query_blocks

theorem query_calls {α : Type} (H : Hash) (p : OracleComp HashSpec α) :
    (queries H p).length = hashCalls H p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
      change (queries H (k (H q))).length + 1 = 1 + hashCalls H (k (H q))
      rw [ih, Nat.add_comm]
#print axioms query_calls

private theorem cost_arithmetic (b m d n B N Q : Nat)
    (hb : b ≤ B) (hm : m ≤ 128 * n) (hd : d ≤ 128 * n + 130 * Q)
    (hn : n ≤ N) (limit : B + 128 * N + 130 * Q + 25 < CYCLE_LIMIT) :
    b + m + 24 < CYCLE_LIMIT ∧ b + d + 24 + 1 < CYCLE_LIMIT := by
  have hmul := Nat.mul_le_mul_left 128 hn
  omega

/-- Finish the actual native execution under the unchanged official fuel cap.
The recorded query list is identical, including order and duplicate queries;
compression counts therefore agree for every oracle, not only in expectation. -/
theorem finish_safe_keygen {guestImage : Image} (code : OriginalCode guestImage)
    (H : Hash) (start guestStart guestEnd : MachineState)
    (B N Q n guestCycles : Nat) (qs : List Query)
    (boot : ∃ host k, k ≤ B ∧ Steps vmImage start k k host ∧ VmRelated guestStart host)
    (trace : SafeSegment guestImage H 0xe00000 0xe05000 guestStart n guestCycles qs guestEnd)
    (stepsBound : n ≤ N) (blocksBound : blocks qs ≤ Q)
    (haltFetch : fetch guestImage guestEnd = some (.base .ECALL))
    (haltTag : guestEnd.getReg .x5 = 1#64) (haltCode : guestEnd.getReg .x10 = 0#64)
    (limit : B + 128 * N + ORACLE_QUERY_RISCV_CYCLES * Q + 25 < CYCLE_LIMIT) :
    ∃ out charged,
      evalWithAnswerFn H (Riscv.execute vmImage CYCLE_LIMIT start) =
        { exit := .success, state := out, cycles := charged, compressions := blocks qs } ∧
      queries H (Riscv.execute vmImage CYCLE_LIMIT start) = qs ∧
      readBuffer out 32 16 = readBuffer guestEnd 32 16 ∧ charged < CYCLE_LIMIT := by
  obtain ⟨host, k, hk, bootRun, related⟩ := boot
  obtain ⟨hostEnd, m, d, hostRun, hm, hd, hostRelated⟩ :=
    trace.transport (native_safe_simulation code H) related
  obtain ⟨out, tailRun, outFetch, outTag, outCode, outside⟩ :=
    original_halt_forward code guestEnd hostEnd hostRelated haltFetch haltTag haltCode
  have whole : Segment vmImage H start (k + m + 24) (k + d + 24) qs out := by
    simpa only [List.nil_append, List.append_nil] using
      ((steps_to_segment H bootRun).trans hostRun).trans (steps_to_segment H tailRun)
  have blockCharge := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES blocksBound
  have bounded : k + m + 24 < CYCLE_LIMIT ∧ k + d + 24 + 1 < CYCLE_LIMIT :=
    cost_arithmetic k m d n B N Q hk hm
      (by simpa only [ORACLE_QUERY_RISCV_CYCLES] using hd.trans (Nat.add_le_add_left blockCharge _))
      stepsBound (by simpa only [ORACLE_QUERY_RISCV_CYCLES] using limit)
  let extra := CYCLE_LIMIT - (k + m + 24 + 1)
  have fuel : (extra + 1) + (k + m + 24) = CYCLE_LIMIT := by
    dsimp only [extra]
    omega
  obtain ⟨execution, queryTrace⟩ := whole.finish outFetch outTag outCode extra
  rw [fuel] at execution queryTrace
  have bytesOutside : EqualOutside 0xe00000 0xe05000 out guestEnd := by
    intro a ha
    exact memory_agree_byte outside a ha
  exact ⟨out, k + d + 24 + 1, execution, queryTrace,
    bytesOutside.readBuffer (by decide) (by decide), bounded.2⟩
#print axioms finish_safe_keygen

end YukonR50.VmKeygenTransport

end R50Bundle_VmKeygenTransport


section R50Bundle_PeerSafetyBridge

/-!
# Transport the public #811 guest safety certificate to our smaller reserve

Source API: Layr-Labs/shrincs.golf PR #811, commit
8cfcc364f88f48cf296e447fc328f3b68f4e3e50, VmSafe.lean (Apache-2.0).
The peer predicate uses an access start address. The unchanged machine validates
alignment and widths; those facts are used explicitly to prove separation of
the complete byte interval. This module changes no image or machine semantics.
-/
namespace YukonR50.PeerSafetyBridge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open YukonR50.Save1Footprint YukonR50.SafeSegment

abbrev PeerSafeWord := ShrincsGolfCandidate.S2769.Machine.VmSafe.SafeWord
abbrev PeerSafeInstr := ShrincsGolfCandidate.S2769.Machine.VmSafe.SafeInstr
abbrev PeerSafeHash := ShrincsGolfCandidate.S2769.Machine.VmSafe.SafeHash
abbrev PeerSafeSteps := ShrincsGolfCandidate.S2769.Machine.VmSafe.SafeSteps

set_option maxHeartbeats 1000000

/-- Alignment closes the gap between a safe start and a safe complete access. -/
theorem aligned_interval {a : Word} {w : Nat}
    (hv : accessValid a w = true) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8)
    (ha : PeerSafeWord a) : a.toNat + w ≤ 0xe00000 ∨ 0xe05000 ≤ a.toNat := by
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  change a.toNat < 0xe00000 ∨ 0xe10000 ≤ a.toNat at ha
  rcases ha with hlow | hhigh
  · left
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  · right; omega

theorem access_width {s : MachineState} {i : Instr} {a : Word} {w : Nat} {write : Bool}
    (hm : memAccess s i = some (a, w, write)) : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by
  cases i <;> simp_all [memAccess]

theorem ordinary_valid {s t : MachineState} {i : Instr}
    (hs : ordinaryStep s (.base i) = some t) : memoryArgumentsValid s i = true := by
  by_contra hv
  cases i <;> simp [ordinaryStep, hv] at hs

/-- All successful ordinary memory operations use the full safe interval. -/
theorem instruction_avoids {s t : MachineState} {i : Instruction}
    (hs : ordinaryStep s i = some t) (ha : PeerSafeInstr s i) :
    InstructionAvoids 0xe00000 0xe05000 s i := by
  cases i with
  | base j =>
      have hv := ordinary_valid hs
      cases hm : memAccess s j with
      | none => simp only [InstructionAvoids, hm]
      | some aw =>
          rcases aw with ⟨a, w, write⟩
          have hav : accessValid a w = true := by
            simpa only [memoryArgumentsValid, hm] using hv
          have haw : PeerSafeWord a := by
            simpa only [PeerSafeInstr, ShrincsGolfCandidate.S2769.Machine.VmSafe.SafeInstr, hm] using ha
          simpa only [InstructionAvoids, hm] using aligned_interval hav (access_width hm) haw
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

/-- Source-level conversion preserves every step, endpoint, and cycle count. -/
theorem ordinary_trace {image : Image} {s t : MachineState} {n c : Nat}
    (h : PeerSafeSteps image s n c t) : SafeSteps image 0xe00000 0xe05000 s n c t := by
  induction h with
  | refl => exact .refl _
  | step hf hs ha tail ih => exact .step hf hs (instruction_avoids hs ha) ih

theorem hash_avoids {s : MachineState} (h : PeerSafeHash s) :
    HashAvoids 0xe00000 0xe05000 s := by
  change ((_ ≤ 0xe00000 ∨ 0xe10000 ≤ _) ∧ (_ ≤ 0xe00000 ∨ 0xe10000 ≤ _)) at h
  constructor
  · rcases h.1 with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rcases h.2 with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

#print axioms aligned_interval
#print axioms access_width
#print axioms ordinary_valid
#print axioms instruction_avoids
#print axioms ordinary_trace
#print axioms hash_avoids
end YukonR50.PeerSafetyBridge

end R50Bundle_PeerSafetyBridge


section R50Bundle_PeerTraceBridge

/-!
# Exact all-oracle trace extraction from the public #811 safety derivation

The source certificate is inductive and retains intermediate memory predicates.
This bridge handles its variable-cost bind and ghost-output rule explicitly.
It yields our query-aware finite SafeSegment, with original final values and
exact query order/multiplicity. It does not adopt any peer native VM image.
-/
namespace YukonR50.PeerTraceBridge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base
open YukonR50.VmTransport YukonR50.TraceSimRun YukonR50.PeerSafetyBridge

abbrev PeerRun0 := ShrincsGolfCandidate.S2769.Machine.VmSafe.SafeSimRun0
abbrev PeerRun := ShrincsGolfCandidate.S2769.Machine.VmSafe.SafeSimRun

set_option maxHeartbeats 1000000

theorem pathInv_eval {α : Type} (H : Hash) (p : OracleComp HashSpec α)
    {Q : α → Prop} (h : PathInv Q p) : Q (evalWithAnswerFn H p) := by
  induction p using OracleComp.inductionOn with
  | pure a => exact h
  | query_bind q f ih => exact ih (H q) (h (H q))

theorem out_eval {α : Type} (H : Hash) (p : OracleComp HashSpec α) :
    Out p (evalWithAnswerFn H p) := fun _ h => pathInv_eval H p h

/-- Every public safe derivation gives an actual finite trace for every oracle. -/
theorem safeRun0_trace {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hrun : PeerRun0 image s ideal m P) : Run image s ideal m P := by
  induction hrun with
  | @of_steps_val s t k cyc α val h =>
      exact Run.of_steps_val val (ordinary_trace h)
  | @of_hash s q hf ht hv ha hq =>
      exact Run.of_hash hf ht hv hq (hash_avoids ha)
  | @bind_var s α β ideal₁ ideal₂ m₁ M m₂ P₁ P₂ _ hm hbound _ ih₁ ih₂ =>
      intro H
      obtain ⟨t, c₁, hm₁, first, hb₁, hn₁, hp₁⟩ := ih₁ H
      obtain ⟨u, c₂, hm₂, second, hb₂, hn₂, hp₂⟩ := ih₂ t _ c₁ hp₁ hm₁ H
      refine ⟨u, c₁.add c₂, ?_, ?_, ?_, ?_, ?_⟩
      · have bound := hbound t _ c₁ hp₁ hm₁
        change c₁.steps + c₂.steps ≤ M
        omega
      · rw [queries_bind]
        exact first.trans second
      · simp only [ExecCost.add, queries_bind, blocks_append, hb₁, hb₂]
      · simp only [ExecCost.add, queries_bind, List.length_append, hn₁, hn₂]
      · rw [evalWithAnswerFn_bind]
        exact ⟨t, _, c₁, c₂, hp₁, hm₁, hp₂, hm₂, rfl⟩
  | @ghost s α γ g0 y m P _ ih =>
      intro H
      obtain ⟨t, c, hm, trace, hb, hn, hp⟩ := ih H
      rw [evalWithAnswerFn_map] at hp
      refine ⟨t, c, hm, ?_, ?_, ?_, hp.1, out_eval H y⟩
      · simpa only [queries_map] using trace
      · simpa only [queries_map] using hb
      · simpa only [queries_map] using hn
  | @conseq s α ideal m₁ m₂ P₁ P₂ _ hm himp ih =>
      exact ih.conseq hm himp

/-- Erase only the peer's auxiliary Out conjunct; all actual trace facts remain. -/
theorem safeRun_trace {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hrun : PeerRun image s ideal m P) : Run image s ideal m P :=
  (safeRun0_trace hrun).conseq le_rfl (fun _ _ _ h _ => h.1)

#print axioms pathInv_eval
#print axioms out_eval
#print axioms safeRun0_trace
#print axioms safeRun_trace
end YukonR50.PeerTraceBridge

end R50Bundle_PeerTraceBridge


section R50Bundle_GuestKeygenTrace

/-!
# The frozen 914-word keygen guest has an all-oracle safe execution trace

This final instantiation must be compiled only against the source composition in
peer-safe-adoption, after its compact FoldRun proof and whole KeygenTop closure
have genuinely built. It does not change any guest executable words and does
not certify the native interpreter's handlers or startup.
-/
namespace YukonR50.GuestKeygenTrace

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2795.Machine.Specs
open YukonR50.TraceSimRun YukonR50.PeerTraceBridge

/-- Original functional result and budget, now retaining each actual access. -/
theorem all_keygen_trace (sk : SecretKey) :
    Run keygenImage (initialState submission69 .keygen sk)
      (keygenIdealS searchP sk) KeygenTopP.KG_STEPS (fun t pk c =>
        fetch keygenImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
        readBuffer t 32 16 = pk ∧
        Cost c (trCyc 3 + msCyc 3 + 2300) (trBl 3 + 1)) :=
  safeRun_trace (KeygenTopP.all_run_safe sk)

#print axioms all_keygen_trace
end YukonR50.GuestKeygenTrace

end R50Bundle_GuestKeygenTrace


section R50Bundle_VmKeygen

/-! The exact R50 native keygen refines the original search ideal.
Its native boot, all 33 handlers, original all-access trace and official initial
loading are separately checked premises imported here. Sibling images remain
parameters; only the keygen image is replaced. -/
namespace YukonR50.VmKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.R50.SemanticVm
open YukonR50.BootLoaded YukonR50.VmFullBoot YukonR50.VmImageLink
open YukonR50.VmTransport YukonR50.VmKeygenTransport YukonR50.GuestKeygenTrace
set_option maxRecDepth 8000

/-- All native startup, per-guest-step overhead and final HALT fit the original
2^36 cap even at the original keygen's universal block/step ceilings. -/
theorem keygen_cycle_limit :
    707246 + 128 * KeygenTopP.KG_STEPS + ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 1) + 25 < CYCLE_LIMIT := by
  decide +kernel
#print axioms keygen_cycle_limit

theorem keygen_finished (H : Hash) (sk : SecretKey) :
    ∃ out charged,
      evalWithAnswerFn H (Riscv.execute vmImage CYCLE_LIMIT (vmStart sk)) =
        { exit := .success, state := out, cycles := charged,
          compressions := ShrincsGolfCandidate.S2795.Scheme.compBlocks H (keygenIdealS searchP sk) } ∧
      queries H (Riscv.execute vmImage CYCLE_LIMIT (vmStart sk)) = queries H (keygenIdealS searchP sk) ∧
      readBuffer out 32 16 = evalWithAnswerFn H (keygenIdealS searchP sk) ∧ charged < CYCLE_LIMIT := by
  obtain ⟨guestEnd, c, stepsBound, trace, countedBlocks, countedCalls,
    fetched, tag, exitCode, output, cost⟩ := all_keygen_trace sk H
  rw [original_initial] at trace
  have blockBound : blocks (queries H (keygenIdealS searchP sk)) ≤ trBl 3 + 1 := by
    rw [← countedBlocks]
    exact cost.2
  obtain ⟨out, charged, execution, queryTrace, buffer, bounded⟩ :=
    finish_safe_keygen keygen_code H (vmStart sk) (originalInit sk) guestEnd
      707246 KeygenTopP.KG_STEPS (trBl 3 + 1) c.steps c.cycles
      (queries H (keygenIdealS searchP sk)) (boot_native sk) trace stepsBound blockBound
      fetched tag exitCode keygen_cycle_limit
  rw [query_blocks] at execution
  exact ⟨out, charged, execution, queryTrace, buffer.trans output, bounded⟩
#print axioms keygen_finished

/-- Output, exact compression count, exact hash-call count, and termination for
keygen, under the unchanged layout. The other two images are not modified. -/
theorem keygen_ok (images : Program → Image) :
    ProgOkP layout69 (replaceKeygen images) .keygen := by
  intro H sk
  have initial : initialState (sub69 layout69 (replaceKeygen images)) .keygen sk = vmStart sk :=
    replacement_initial images _ sk
  obtain ⟨out, charged, execution, queryTrace, output, bounded⟩ := keygen_finished H sk
  have ho := eval_run_output (sub69 layout69 (replaceKeygen images)) .keygen sk H
  have hb := eval_run_compressions (sub69 layout69 (replaceKeygen images)) .keygen sk H
  have hy := eval_run_cycles (sub69 layout69 (replaceKeygen images)) .keygen sk H
  have hc := hashCalls_run (sub69 layout69 (replaceKeygen images)) .keygen sk H
  constructor
  · rw [ho]
    change (if (evalWithAnswerFn H (Riscv.execute vmImage CYCLE_LIMIT
      (initialState (sub69 layout69 (replaceKeygen images)) .keygen sk))).exit = .success then
      some (readBuffer (evalWithAnswerFn H (Riscv.execute vmImage CYCLE_LIMIT
        (initialState (sub69 layout69 (replaceKeygen images)) .keygen sk))).state 32 16) else none) =
      evalWithAnswerFn H (some <$> keygenIdealS searchP sk)
    rw [initial, execution, evalWithAnswerFn_map]
    simpa only [if_pos rfl, ite_true] using congrArg some output
  constructor
  · rw [hb]
    change (evalWithAnswerFn H (Riscv.execute vmImage CYCLE_LIMIT
      (initialState (sub69 layout69 (replaceKeygen images)) .keygen sk))).compressions =
      ShrincsGolfCandidate.S2795.Scheme.compBlocks H (some <$> keygenIdealS searchP sk)
    rw [initial, execution, compBlocks_map]
  constructor
  · change hashCalls H ((sub69 layout69 (replaceKeygen images)).run .keygen sk) =
      hashCalls H (some <$> keygenIdealS searchP sk)
    rw [hc]
    change hashCalls H (Riscv.execute vmImage CYCLE_LIMIT
      (initialState (sub69 layout69 (replaceKeygen images)) .keygen sk)) =
      hashCalls H (some <$> keygenIdealS searchP sk)
    rw [initial, ← query_calls, queryTrace, query_calls, hashCalls_map]
  · rw [hy]
    change (evalWithAnswerFn H (Riscv.execute vmImage CYCLE_LIMIT
      (initialState (sub69 layout69 (replaceKeygen images)) .keygen sk))).cycles < CYCLE_LIMIT
    rw [initial, execution]
    exact bounded
#print axioms keygen_ok

end YukonR50.VmKeygen

end R50Bundle_VmKeygen
