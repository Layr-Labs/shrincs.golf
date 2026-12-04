import ShrincsGolfCandidate.Wct5.Machine.Helpers

namespace ShrincsGolfCandidate.Wct5.Machine.PackWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Helpers

def packCode : List (BitVec 32) := [
  0x00001337#32, 0xda833583#32, 0xdb033603#32, 0xdb833683#32, 0x07800713#32, 0x01159793#32,
  0x0347d793#32, 0x0206d813#32, 0x0ff87813#32, 0x02e787b3#32, 0x010787b3#32, 0x0086d813#32,
  0x0ff87813#32, 0x02e787b3#32, 0x010787b3#32, 0x03065813#32, 0x0ff87813#32, 0x02e787b3#32,
  0x010787b3#32, 0x01865813#32, 0x0ff87813#32, 0x02e787b3#32, 0x010787b3#32, 0x0ff67813#32,
  0x02e787b3#32, 0x010787b3#32, 0x01379793#32, 0x02d59813#32, 0x02d85813#32, 0x0107e7b3#32,
  0xdaf33423#32, 0x000108b7#32, 0xfff8889b#32, 0x0135d793#32, 0x0117f7b3#32, 0x0305d813#32,
  0x01081813#32, 0x0107e7b3#32, 0x00865813#32, 0x01187833#32, 0x02081813#32, 0x0107e7b3#32,
  0x02065813#32, 0x03081813#32, 0x0107e7b3#32, 0xdaf33823#32, 0x03865793#32, 0x0ff6f813#32,
  0x00881813#32, 0x0107e7b3#32, 0x0106d813#32, 0x01187833#32, 0x01081813#32, 0x0107e7b3#32,
  0xdaf33c23#32
]

shrincs_block packSym := symRun {} packCode 0x1000#64 55

private theorem packIndependent : allPcIndep packCode = true := rfl

def highPart (a b c : Word) : Word :=
  let fh := (a <<< 17) >>> 52
  let h4 := (c >>> 32) &&& 255#64
  let h3 := (c >>> 8) &&& 255#64
  let h2 := (b >>> 48) &&& 255#64
  let h1 := (b >>> 24) &&& 255#64
  let h0 := b &&& 255#64
  ((((fh * 120#64 + h4) * 120#64 + h3) * 120#64 + h2) * 120#64 + h1) * 120#64 + h0

def word0 (a b c : Word) : Word :=
  (highPart a b c <<< 19) ||| ((a <<< 45) >>> 45)

def word1 (a b : Word) : Word :=
  (((a >>> 19) &&& 65535#64) ||| ((a >>> 48) <<< 16) |||
    (((b >>> 8) &&& 65535#64) <<< 32)) ||| ((b >>> 32) <<< 48)

def word2 (b c : Word) : Word :=
  (b >>> 56) ||| ((c &&& 255#64) <<< 8) ||| (((c >>> 16) &&& 65535#64) <<< 16)

theorem pack_spec {image : Image} {base : Word} (hcode : CodeAt image base packCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState, Steps image s 55 70 t ∧ t.pc = base + 220#64 ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x10 = s.getReg .x10 ∧
      ∀ a, t.getMem a =
        (if a = 0xdb8#64 then word2 (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
         else if a = 0xdb0#64 then word1 (s.getMem 0xda8#64) (s.getMem 0xdb0#64)
         else if a = 0xda8#64 then word0 (s.getMem 0xda8#64) (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
         else s.getMem a) := by
  have ho : packSym.res.obligs s := by
    simp only [Result.obligs, packSym.res, Oblig.all]
  have hs := symRun_reloc packSym packIndependent hcode s hpc ho
  refine ⟨_, hs, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, packSym.res, E.eval]
    exact bv_reloc_pc0 base 220#64
  · rfl
  · rfl
  · intro a
    simp [SymState.toState_getMem, packSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      word0, word1, word2, highPart]

set_option maxRecDepth 8000 in
theorem pack_halt {image : Image} (s : MachineState)
    (hpc : s.pc = 0x12c0#64)
    (hfj : fetch image s = some (.base (.JAL .x0 0x5f4#21)))
    (hcode : CodeAt image 0x18b4#64 packCode)
    (hhalt : CodeAt image 0x1990#64 [0x00000073#32]) :
    ∃ t : MachineState, Steps image s 56 71 t ∧ fetch image t = some (.base .ECALL) ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x10 = s.getReg .x10 ∧
      ∀ a, t.getMem a =
        (if a = 0xdb8#64 then word2 (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
         else if a = 0xdb0#64 then word1 (s.getMem 0xda8#64) (s.getMem 0xdb0#64)
         else if a = 0xda8#64 then word0 (s.getMem 0xda8#64) (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
         else s.getMem a) := by
  set sj := s.setPC (s.pc + signExtend21 0x5f4#21)
  have hstJ : Steps image s 1 1 sj := by
    apply Steps.step hfj _ (Steps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, sj]
  have hpcJ : sj.pc = 0x18b4#64 := by
    change s.pc + signExtend21 0x5f4#21 = _; rw [hpc]; decide
  obtain ⟨t, hpack, htpc, ht5, ht10, htmem⟩ := pack_spec hcode sj hpcJ
  refine ⟨t, Steps.of_eq (hstJ.trans hpack) rfl rfl, ?_, ?_, ?_, ?_⟩
  · exact (CodeAt.fetch hhalt t htpc).trans decode_ecall
  · simpa only [sj, MachineState.getReg_setPC] using ht5
  · simpa only [sj, MachineState.getReg_setPC] using ht10
  · simpa only [sj, MachineState.getMem_setPC] using htmem

end ShrincsGolfCandidate.Wct5.Machine.PackWords
