import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchFrame
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBarCounter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open private mul_word from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchChoose

set_option maxRecDepth 8000

private abbrev word := BitVec.ofNat 64

abbrev slot (k : Fin 3) : Fin 4 := ⟨k.val + 1, by omega⟩

private def gapState (k : Fin 3) : SymState :=
  let regs := RegFile.init.set .x5 (.c (word (k.val + 1)))
  let regs := regs.set .x16 (.c 0xfdefd8#64)
  { SymState.init with regs := regs.set .x17 (.c 0x3000#64) }

shrincs_block gap1 := symRunAux {} verify_block_180c 0x180c#64 12 (gapState 0)
shrincs_block gap2 := symRunAux {} verify_block_180c 0x180c#64 12 (gapState 1)
shrincs_block gap3 := symRunAux {} verify_block_180c 0x180c#64 12 (gapState 2)

private def gapResult (k : Fin 3) : Result := [gap1.res, gap2.res, gap3.res][k.val]

private theorem gapRun (k : Fin 3) :
    symRunAux {} verify_block_180c 0x180c#64 12 (gapState k) = some (gapResult k) := by
  fin_cases k
  exacts [gap1, gap2, gap3]

private theorem neg_add (a b : Word) : a + (b ^^^ (-1#64)) = a - (b + 1#64) := by
  have h : b ^^^ (-1#64) = ~~~b := by
    change b ^^^ (~~~(0#64)) = ~~~b
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    simp
  rw [h]
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  omega

private theorem delta (lo limit : Nat) (hl : lo < limit) (hm : limit ≤ 269) :
    word limit + (word lo ^^^ (-1#64)) = word (limit - lo - 1) := by
  rw [neg_add, bv_ofNat_add lo 1, bv_ofNat_sub (by omega) (by omega)]
  congr 1

private theorem sum_word (i : Fin 4) (rem q : Nat) (hr : rem < 2 ^ 31)
    (w : BitVec 32) (hw : w = BitVec.ofNat 32 rem) :
    (word q * word (Simplex.step i) + w.signExtend 64).truncate 32 =
      BitVec.ofNat 32 (q * Simplex.step i + rem) := by
  have hn : w.toNat = rem := by rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs : w.msb = false := by
    rw [BitVec.msb_eq_decide, hn]
    exact decide_eq_false (by omega)
  have he : w.signExtend 64 = word rem := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hs]
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hn]
  rw [he, mul_word, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

abbrev gapClobbers : List Reg := [.x5, .x15, .x16, .x17, .x29, .x30]

/-- Add one reconstructed simplex bucket to its stored counter remainder. -/
theorem gap (s : MachineState) (k : Fin 3) (lo limit rem : Nat) (hl : lo < limit) (hm : limit ≤ 269)
    (hrem : rem < 2 ^ 31) (hpc : s.pc = 0x180c#64) (h5 : s.getReg .x5 = word (k.val + 1))
    (h7 : s.getReg .x7 = word lo) (h15 : s.getReg .x15 = word limit)
    (h16 : s.getReg .x16 = 0xfdefd8#64) (h17 : s.getReg .x17 = 0x3000#64)
    (hro : RodataAt verifyImage s) (hread : s.getWord32 (WireSlots.counterAddr (slot k)) = BitVec.ofNat 32 rem) :
    ∃ t, Steps verifyImage s 11 14 t ∧ t.pc = 0x1838#64 ∧
      t.mem = (s.setWord32 (WireSlots.counterAddr (slot k))
        (BitVec.ofNat 32 ((limit - lo - 1) * Simplex.step (slot k) + rem))).mem ∧
      RegsPreserved gapClobbers s t ∧ t.getReg .x16 = 0xfdefd8#64 ∧ t.getReg .x17 = 0x3000#64 := by
  let r := gapResult k
  let t := r.toState s
  have hStart : (gapState k).toState s 0x180c#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext g
    cases g <;> first | rfl | exact h5.symm | exact h16.symm | exact h17.symm
  have ho : ∀ o ∈ r.st.obl, o.holds s := by
    fin_cases k <;> simp [r, gapResult, gap1.res, gap2.res, gap3.res]
  have hst := (symRunAux_sound {} verifyImage s verify_block_180c 0x180c#64 12 (gapState k)
    r (gapRun k) codeAt_verify_block_180c ho).1
  rw [hStart] at hst
  have hsteps : r.steps = 11 := by fin_cases k <;> rfl
  have hcycles : r.cycles = 14 := by fin_cases k <;> rfl
  refine ⟨t, hst.of_eq hsteps hcycles, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [t, r]
    fin_cases k <;> rfl
  · have hAdd : ((s.getReg .x15 + (s.getReg .x7 ^^^ (-1#64))) *
          (s.getWord32 (stepAddr (slot k))).signExtend 64 +
          (s.getWord32 (WireSlots.counterAddr (slot k))).signExtend 64).truncate 32 =
        BitVec.ofNat 32 ((limit - lo - 1) * Simplex.step (slot k) + rem) := by
      rw [h15, h7, delta lo limit hl hm, step_get s hro]
      exact sum_word _ _ _ hrem _ hread
    funext a
    change memEval s (gapResult k).st.mem a = _
    rw [← hAdd]
    fin_cases k <;>
      simp only [gapResult, gap1.res, gap2.res, gap3.res, memEval, Addr.eval, E.eval, BinOp.eval,
        UnOp.eval, LoadKind.fromWord, StoreKind.merge, MachineState.setWord32, MachineState.setMem,
        MachineState.getWord32, MachineState.getMem, beq_iff_eq] <;> rfl
  · change RegsPreserved gapClobbers s ((gapResult k).toState s)
    apply SymState.regsPreserved
    fin_cases k <;> rfl
  · dsimp only [t, r]
    fin_cases k <;> rfl
  · dsimp only [t, r]
    fin_cases k <;> rfl

structure ChainStart (s : MachineState) : Prop where
  pc : s.pc = 0x1898#64
  mask : s.getReg .x5 = 0x1ff8#64
  digit : s.getReg .x6 = digits
  counterBase : s.getReg .x10 = 0x3000#64
  highMask : s.getReg .x11 = 0x00ffffffffffffff#64
  bitIndex : s.getReg .x12 = 0#64
  index : s.getReg .x13 = 0#64
  shift : s.getReg .x14 = 640#64
  input : s.getReg .x15 = 80#64
  count : s.getReg .x16 = 136#64
  output : s.getReg .x17 = 0x2010#64

shrincs_block lowBlock := symRun {} verify_block_184c 0x184c#64 20

abbrev lowClobbers : List Reg := [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- Finish counter zero and initialize the chain-node unpacking loop. -/
theorem low (s : MachineState) (lo rem : Nat) (hrem : rem < 2 ^ 31)
    (hpc : s.pc = 0x184c#64) (hsp : s.getReg .x2 = stack) (h15 : s.getReg .x15 = word lo)
    (hread : s.getWord32 (WireSlots.counterAddr 0) = BitVec.ofNat 32 rem) :
    ∃ t, Steps verifyImage s 19 22 t ∧ ChainStart t ∧
      t.mem = (s.setWord32 (WireSlots.counterAddr 0) (BitVec.ofNat 32 (lo * Simplex.step 0 + rem))).mem ∧
      RegsPreserved lowClobbers s t := by
  let t := lowBlock.res.toState s
  have ho : lowBlock.res.obligs s := by simp [lowBlock.res, Result.obligs, Oblig.all]
  have hDigit : t.getReg .x6 = digits := by
    change s.getReg .x2 + 11#64 = _
    rw [hsp]
  refine ⟨t, symRun_sound lowBlock codeAt_verify_block_184c s hpc ho,
    ⟨rfl, rfl, hDigit, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
    SymState.regsPreserved (st := lowBlock.res.st) rfl s _⟩
  have hAdd : ((s.getWord32 (WireSlots.counterAddr 0)).signExtend 64 +
        s.getReg .x15 * 26570#64).truncate 32 = BitVec.ofNat 32 (lo * Simplex.step 0 + rem) := by
    rw [BitVec.add_comm, h15]
    exact sum_word 0 _ _ hrem _ hread
  funext a
  change memEval s lowBlock.res.st.mem a = _
  rw [← hAdd]
  simp only [lowBlock.res, memEval, Addr.eval, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord,
    StoreKind.merge, MachineState.setWord32, MachineState.setMem, MachineState.getWord32,
    MachineState.getMem, beq_iff_eq]
  rfl

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBarCounter
