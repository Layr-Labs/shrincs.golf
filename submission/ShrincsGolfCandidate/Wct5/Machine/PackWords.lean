import ShrincsGolfCandidate.Wct5.Machine.Helpers

namespace ShrincsGolfCandidate.Wct5.Machine.PackWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Helpers

/-- The signer snapshots three legacy words, loads four high counter bytes directly, and
    writes the six little-endian low counters with aligned halfword or byte stores. -/
def packCode : List (BitVec 32) := [
  0x00001337#32, 0xdb833583#32, 0xdc033603#32, 0xdc833683#32, 0x07800713#32, 0x01059793#32,
  0x0347d793#32, 0xdcc34803#32, 0x02e787b3#32, 0x010787b3#32, 0xdc934803#32, 0x02e787b3#32,
  0x010787b3#32, 0xdc634803#32, 0x02e787b3#32, 0x010787b3#32, 0xdc334803#32, 0x02e787b3#32,
  0x010787b3#32, 0x0ff67813#32, 0x02e787b3#32, 0x010787b3#32, 0x01479793#32, 0x02c59813#32,
  0x02c85813#32, 0x0107e7b3#32, 0xdaf33c23#32, 0x0145d793#32, 0xdcf31023#32, 0x0305d793#32,
  0xdcf31123#32, 0x00865793#32, 0xdcf31223#32, 0x02065793#32, 0xdcf31323#32, 0x03865793#32,
  0xdcf30423#32, 0xdcd304a3#32, 0x0106d793#32, 0xdcf31523#32, 0xdc032623#32
]

shrincs_block packSym := symRun {} packCode 0x1000#64 41

private theorem packIndependent : allPcIndep packCode = true := rfl

def highPart (a b c : Word) : Word :=
  let fh := (a <<< 16) >>> 52
  let h4 := (c >>> 32) &&& 255#64
  let h3 := (c >>> 8) &&& 255#64
  let h2 := (b >>> 48) &&& 255#64
  let h1 := (b >>> 24) &&& 255#64
  let h0 := b &&& 255#64
  ((((fh * 120#64 + h4) * 120#64 + h3) * 120#64 + h2) * 120#64 + h1) * 120#64 + h0

def word0 (a b c : Word) : Word :=
  (highPart a b c <<< 20) ||| ((a <<< 44) >>> 44)

def word1 (a b : Word) : Word :=
  (((a >>> 20) &&& 65535#64) ||| ((a >>> 48) <<< 16) |||
    (((b >>> 8) &&& 65535#64) <<< 32)) ||| ((b >>> 32) <<< 48)

def word2 (b c : Word) : Word :=
  (b >>> 56) ||| ((c &&& 255#64) <<< 8) ||| (((c >>> 16) &&& 65535#64) <<< 16)

private theorem loadByte_shift (x : Word) (j : Nat) :
    (UnOp.ld .bu j).eval x = (x >>> (j*8)) &&& 255#64 := by
  change ((x >>> (j*8)).truncate 8).zeroExtend 64 = _
  generalize (x >>> (j*8)) = y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  interval_cases i <;> simp

private theorem lowHalves (a b : Word) :
    StoreKind.h.merge (StoreKind.h.merge
        (StoreKind.h.merge (StoreKind.h.merge b 0 (a >>> 20)) 2 (a >>> 48))
          4 (b >>> 8)) 6 (b >>> 32) = word1 a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [StoreKind.merge, replaceHalfword, word1, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

private theorem finalHalves (b c : Word) :
    StoreKind.w.merge
      (StoreKind.h.merge (StoreKind.b.merge (StoreKind.b.merge c 0 (b >>> 56)) 1 c) 2 (c >>> 16))
      4 0#64 = word2 b c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [StoreKind.merge, replaceWord32, replaceHalfword, replaceByte, word2,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem pack_spec {image : Image} {base : Word} (hcode : CodeAt image base packCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState, Steps image s 41 56 t ∧ t.pc = base + 164#64 ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x10 = s.getReg .x10 ∧
      ∀ a, t.getMem a =
        (if a = 0xdc8#64 then word2 (s.getMem 0xdc0#64) (s.getMem 0xdc8#64)
         else if a = 0xdc0#64 then word1 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64)
         else if a = 0xdb8#64 then word0 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64) (s.getMem 0xdc8#64)
         else s.getMem a) := by
  have ho : packSym.res.obligs s := by
    simp only [Result.obligs, packSym.res, Oblig.all]
  have hs := symRun_reloc packSym packIndependent hcode s hpc ho
  refine ⟨_, hs, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, packSym.res, E.eval]
    exact bv_reloc_pc0 base 164#64
  · rfl
  · rfl
  · intro a
    simp [SymState.toState_getMem, packSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      lowHalves, finalHalves, loadByte_shift, word0, highPart]

set_option maxRecDepth 8000 in
theorem pack_halt {image : Image} (s : MachineState)
    (hpc : s.pc = 0x1340#64)
    (hfj : fetch image s = some (.base (.JAL .x0 0x620#21)))
    (hcode : CodeAt image 0x1960#64 packCode)
    (hhalt : CodeAt image 0x1a04#64 [0x00000073#32]) :
    ∃ t : MachineState, Steps image s 42 57 t ∧ fetch image t = some (.base .ECALL) ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x10 = s.getReg .x10 ∧
      ∀ a, t.getMem a =
        (if a = 0xdc8#64 then word2 (s.getMem 0xdc0#64) (s.getMem 0xdc8#64)
         else if a = 0xdc0#64 then word1 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64)
         else if a = 0xdb8#64 then word0 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64) (s.getMem 0xdc8#64)
         else s.getMem a) := by
  set sj := s.setPC (s.pc + signExtend21 0x620#21)
  have hstJ : Steps image s 1 1 sj := by
    apply Steps.step hfj _ (Steps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, sj]
  have hpcJ : sj.pc = 0x1960#64 := by
    change s.pc + signExtend21 0x620#21 = _; rw [hpc]; decide
  obtain ⟨t, hpack, htpc, ht5, ht10, htmem⟩ := pack_spec hcode sj hpcJ
  refine ⟨t, Steps.of_eq (hstJ.trans hpack) rfl rfl, ?_, ?_, ?_, ?_⟩
  · exact (CodeAt.fetch hhalt t htpc).trans decode_ecall
  · simpa only [sj, MachineState.getReg_setPC] using ht5
  · simpa only [sj, MachineState.getReg_setPC] using ht10
  · simpa only [sj, MachineState.getMem_setPC] using htmem

end ShrincsGolfCandidate.Wct5.Machine.PackWords
