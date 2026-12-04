import ShrincsGolfCandidate.Wct5.Machine.GridVerifyFrame

namespace ShrincsGolfCandidate.Wct5.Machine.Unpack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers ShrincsGolfCandidate.Wct5.Machine.GridVerifyBlocks
open ShrincsGolfCandidate.Wct5.Machine.GridVerifyFrame

set_option maxRecDepth 16000

abbrev unpackClobbers : List Reg := [.x7,.x10,.x11,.x12,.x20,.x21,.x22,.x23]

theorem keep_loaded {s u t : MachineState} (h : Loaded s u) (regs : RegsPreserved unpackClobbers u t)
    (mem : ∀ a,t.getMem a = u.getMem a) : Loaded s t :=
  ⟨(regs .x2 (by decide)).trans h.sp, fun a => (mem a).trans (h.mem a), (regs .x8 (by decide)).trans h.a,
    (regs .x9 (by decide)).trans h.b, (regs .x18 (by decide)).trans h.c, (regs .x19 (by decide)).trans h.f,
    (regs .x24 (by decide)).trans h.initialWord, (regs .x25 (by decide)).trans h.zero1,
    (regs .x26 (by decide)).trans h.zero2, (regs .x27 (by decide)).trans h.base⟩

abbrev outState (t : MachineState) := writeState (gapsState t)

theorem gap_word (t : MachineState) :
    (gapsState t).getReg .x20 = t.getReg .x20 - (t.getReg .x20 <<< 8) - 0x0101010100#64 := by
  simp only [gapsState, Result.toState_getReg, gapsSym.res, RegFile.get, E.eval, BinOp.eval]
  rw [BitVec.sub_eq_add_neg _ 0x0101010100#64]
  simp

theorem outSteps {s t : MachineState} (ht : t.pc = 0x179c#64) (h : Loaded s t) :
    Steps verifyImage t (gapsSym.res.steps+writeSym.res.steps) (gapsSym.res.cycles+writeSym.res.cycles)
      (outState t) :=
  (gapsSteps t ht).trans (writeSteps _ rfl h.base)

theorem out_control {s t : MachineState} (h : Loaded s t) :
    (outState t).pc = 0x1004#64 ∧ (outState t).getReg .x5 = 0x1000#64 ∧
      (outState t).getReg .x2 = s.getReg .x2 :=
  ⟨rfl,rfl,h.sp⟩

theorem out_mem {s t : MachineState} (h : Loaded s t) (u : Word) :
    let a := s.getMem 0xdb8#64
    let b := s.getMem 0xdc0#64
    let c := s.getMem 0xdc8#64
    let f := GridWords.fhiWord (publicHigh s)
    let g := (gapsState t).getReg .x20
    (outState t).getMem u =
      if u = 0xdc8#64 then GridWords.verify2 a b c f g
      else if u = 0xdc0#64 then GridWords.verify1 a b c f g
      else if u = 0xdb8#64 then GridWords.verify0 a b c f g else s.getMem u := by
  dsimp only
  let v := gapsState t
  have hbase : v.getReg .x27 = 4096#64 := h.base
  have ha : v.getReg .x8 = s.getMem 0xdb8#64 := h.a
  have hb : v.getReg .x9 = s.getMem 0xdc0#64 := h.b
  have hp : v.getReg .x24 = GridWords.take (s.getMem 0xdb8#64) 0 36 := h.initialWord
  have hz1 : v.getReg .x25 = 0#64 := h.zero1
  have hz2 : v.getReg .x26 = 0#64 := h.zero2
  have hf : v.getReg .x19 = GridWords.fhiWord (publicHigh s) := h.f
  have hm : v.getMem u = s.getMem u := h.mem u
  change (writeState v).getMem u = _
  simp only [writeState, Result.toState_getMem, writeSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
    hbase,ha,hb,hp,hz1,hz2,hf,hm, BitVec.zero_or]
  simp [v, GridWords.verify0, GridWords.verify1, GridWords.verify2, GridWords.field, GridWords.take]

end ShrincsGolfCandidate.Wct5.Machine.Unpack
