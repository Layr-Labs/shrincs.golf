import ShrincsGolfCandidate.F139_2846.Machine.SignMerge
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop
import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

open private merkleHigh fixed_remu from ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev treeAddress (j : Nat) := BitVec.ofNat 64 (0x4000 + 16 * j)

def NodeAt (s : MachineState) (j : Nat) (node : NodeM) : Prop :=
  s.getMem (treeAddress j) = (packNodeM node).1 ∧ s.getMem (treeAddress j + 8#64) = (packNodeM node).2

abbrev childPtr (j : Nat) := treeAddress (2 * j + 1)
abbrev parentPtr (j : Nat) := treeAddress j + 8#64
abbrev rowOffset (j : Nat) := BitVec.ofNat 64 (2 ^ 16 * j)
abbrev headerBase (l : Fin 4) (h : Nat) := BitVec.ofNat 64 (32 + 256 * l.val + 4096 * h)

structure At (s : MachineState) (l : Fin 4) (tree : Word) (h j n : Nat) : Prop where
  treeWord : s.getReg .x8 = tree
  childReg : s.getReg .x9 = childPtr j
  indexReg : s.getReg .x18 = rowOffset j
  answerReg : s.getReg .x19 = 0x1000#64
  parentReg : s.getReg .x20 = parentPtr j
  radixReg : s.getReg .x22 = 139#64
  strideReg : s.getReg .x23 = 65536#64
  headerReg : s.getReg .x25 = headerBase l h
  limitReg : s.getReg .x27 = rowOffset n

shrincs_block callBlock := symRun {} sign_block_2498 0x2498#64 8
shrincs_block writeBlock := symRun {} sign_block_24b8 0x24b8#64 22

abbrev callClobbers := [Reg.x1, .x10, .x11, .x12, .x13, .x14, .x15]
abbrev writeClobbers := [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x20]
abbrev stepClobbers := Reg.x5 :: callClobbers ++ writeClobbers

abbrev slotRange (j : Nat) : List (Nat × Nat) := [(0x4000 + 16 * j, 0x4000 + 16 * (j + 1))]
abbrev frame (j : Nat) := [(0x1000, 0x1040), (0x1180, 0x11a0)] ++ slotRange j

private theorem slot_valid (j : Nat) (hj : j < 1024) (off : Nat) (ho : off = 0 ∨ off = 8) :
    accessValid (treeAddress j + BitVec.ofNat 64 off) 8 = true := by
  rw [bv_ofNat_add]
  have hNat : (BitVec.ofNat 64 (0x4000 + 16 * j + off)).toNat = 0x4000 + 16 * j + off :=
    bv_ofNat_toNat_of_lt (by rcases ho with rfl | rfl <;> omega)
  apply accessValid_of_nat <;> rw [hNat]
  · unfold MEMORY_BYTES
    rcases ho with rfl | rfl <;> omega
  · rcases ho with rfl | rfl <;> omega

private theorem header (l : Fin 4) (h j : Nat) (hh : h ≤ 10) (hj : j < 512) :
    rowOffset j ||| headerBase l h = w0XmssNode l.val h j := by
  have hl := l.isLt
  have hShift : rowOffset j = BitVec.ofNat 64 j <<< 16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [rowOffset, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mul_comm j]
  rw [hShift, BitVec.or_comm, bv_or_shift_eq_add (k := 16) (by omega) (by decide) (by omega)]
  unfold w0XmssNode
  rw [Nat.mod_eq_of_lt (by omega : l.val < 16), Nat.mod_eq_of_lt (by omega : h < 16),
    Nat.mod_eq_of_lt (by omega : j < 4096)]
  congr 1
  omega

private theorem call (s : MachineState) (l : Fin 4) (tree : Word) (h j n : Nat) (left right : NodeM)
    (hh : h ≤ 10) (hn : n ≤ 512) (hj : j < n) (hpc : s.pc = 0x2498#64)
    (a : At s l tree h j n) (hl : NodeAt s (2 * j) left) (hr : NodeAt s (2 * j + 1) right) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = sign_pc_merge_m ∧ t.getReg .x1 = 0x24b8#64 ∧
      t.getReg .x10 = w0XmssNode l.val h j ∧ t.getReg .x11 = tree ∧
      t.getReg .x12 = (packNodeM left).1 ∧ t.getReg .x13 = (packNodeM left).2 ∧
      t.getReg .x14 = (packNodeM right).1 ∧ t.getReg .x15 = (packNodeM right).2 ∧
      RegsPreserved callClobbers s t ∧ t.mem = s.mem := by
  let t := callBlock.res.toState s
  have hChild₀ : childPtr j + 0xfffffffffffffff0#64 = treeAddress (2 * j) := by
    change treeAddress (2 * j + 1) + 0xfffffffffffffff0#64 = _
    rw [show treeAddress (2 * j + 1) = treeAddress (2 * j) + 16#64 from by
      unfold treeAddress; rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; congr 1,
      BitVec.add_assoc]
    exact BitVec.add_zero _
  have hChild₁ : childPtr j + 0xfffffffffffffff8#64 = treeAddress (2 * j) + 8#64 := by
    rw [← hChild₀, BitVec.add_assoc]
    rfl
  have h0 := slot_valid (2 * j) (by omega) 0 (by decide)
  have h1 := slot_valid (2 * j) (by omega) 8 (by decide)
  have h2 := slot_valid (2 * j + 1) (by omega) 0 (by decide)
  have h3 := slot_valid (2 * j + 1) (by omega) 8 (by decide)
  have ho : callBlock.res.obligs s := by
    simp [Result.obligs, callBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
      a.childReg, hChild₀, hChild₁, h0, h1, h2, h3, childPtr] <;>
      exact ⟨by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h2,
        by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h0⟩
  refine ⟨t, symRun_sound callBlock codeAt_sign_block_2498 s hpc ho, rfl, rfl, ?_, a.treeWord,
    ?_, ?_, ?_, ?_, SymState.regsPreserved (st := callBlock.res.st) rfl s _, rfl⟩
  · change s.getReg .x18 ||| s.getReg .x25 = _
    rw [a.indexReg, a.headerReg]
    exact header l h j hh (by omega)
  · change s.getMem (s.getReg .x9 + 0xfffffffffffffff0#64) = _
    rw [a.childReg, hChild₀]
    exact hl.1
  · change s.getMem (s.getReg .x9 + 0xfffffffffffffff8#64) = _
    rw [a.childReg, hChild₁]
    exact hl.2
  · change s.getMem (s.getReg .x9) = _
    rw [a.childReg]
    exact hr.1
  · change s.getMem (s.getReg .x9 + 8#64) = _
    rw [a.childReg]
    exact hr.2

private theorem write (s : MachineState) (l : Fin 4) (tree : Word) (h j n : Nat) (ans : BitVec 256)
    (hn : n ≤ 512) (hj : j < n) (hpc : s.pc = 0x24b8#64) (ha : AnswerAt s ans)
    (a : At s l tree h j n) :
    ∃ t, Steps signImage s 22 31 t ∧ t.pc = (if j + 1 = n then 0x2510#64 else 0x2498#64) ∧
      At t l tree h (j + 1) n ∧ NodeAt t j (loNodeM ans) ∧
      RegsPreserved writeClobbers s t ∧ MemEqOutside (slotRange j) s t := by
  let t := writeBlock.res.toState s
  have hDst : parentPtr j + 0xfffffffffffffff8#64 = treeAddress j := by
    rw [parentPtr, BitVec.add_assoc]
    exact BitVec.add_zero _
  have h0 := slot_valid j (by omega) 0 (by decide)
  have h1 := slot_valid j (by omega) 8 (by decide)
  have ho : writeBlock.res.obligs s := by
    simp [Result.obligs, writeBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, a.answerReg, a.parentReg,
      hDst, h0, h1]
    exact ⟨by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h0,
      by decide, by decide, by decide, by decide⟩
  have hIdx : t.getReg .x18 = rowOffset (j + 1) := by
    change s.getReg .x18 + s.getReg .x23 = _
    rw [a.indexReg, a.strideReg]
    exact (bv_ofNat_add _ _).trans (congrArg (BitVec.ofNat 64) (by omega))
  have hCh : t.getReg .x9 = childPtr (j + 1) := by
    change s.getReg .x9 + 32#64 = _
    rw [a.childReg, childPtr, childPtr, treeAddress, treeAddress, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    congr 1
  have hPar : t.getReg .x20 = parentPtr (j + 1) := by
    change s.getReg .x20 + 16#64 = _
    rw [a.parentReg]
    change (treeAddress j + 8#64) + 16#64 = treeAddress (j + 1) + 8#64
    rw [BitVec.add_assoc, BitVec.add_comm (8#64 : Word) 16#64, ← BitVec.add_assoc,
      treeAddress, treeAddress, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
    congr 1
  have hPc : t.pc = (if j + 1 = n then 0x2510#64 else 0x2498#64) := by
    have he : rowOffset (j + 1) = rowOffset n ↔ j + 1 = n := by
      constructor
      · intro hh
        have hNat := congrArg BitVec.toNat hh
        rw [rowOffset, rowOffset, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hNat
        omega
      · intro hh
        rw [hh]
    have hBranch : t.pc = (if s.getReg .x27 = t.getReg .x18 then 0x2510#64 else 0x2498#64) := by
      simp [t, writeBlock.res, E.eval, CmpOp.eval] <;> rfl
    rw [hBranch, a.limitReg, hIdx]
    by_cases h : j + 1 = n
    · simp [h]
    · rw [if_neg h, if_neg (fun h₂ => h (he.mp h₂.symm))]
  have hReg : RegsPreserved writeClobbers s t :=
    SymState.regsPreserved (st := writeBlock.res.st) rfl s _
  have hAdd (x y : Word) : treeAddress j + x = treeAddress j + y ↔ x = y :=
    ⟨word_add_cancel_left, congrArg (treeAddress j + ·)⟩
  have hNe : treeAddress j ≠ parentPtr j := by
    intro he
    have he' : treeAddress j + 0#64 = treeAddress j + 8#64 := by simpa [parentPtr] using he
    exact (by decide : (0#64 : Word) ≠ 8#64) (word_add_cancel_left he')
  obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
  have hNode : NodeAt t j (loNodeM ans) := by
    constructor
    · simp (config := {decide := true}) [t, Result.toState_getMem, writeBlock.res, memEval, Addr.eval, E.eval,
        a.parentReg, a.answerReg, BinOp.eval, hDst, hNe, ha0, merkleWords]
      rfl
    · have hwords := merkleHigh ans
      simp (config := {decide := true}) [t, Result.toState_getMem, writeBlock.res, memEval, Addr.eval, E.eval,
        BinOp.eval, a.parentReg, hDst, hNe, a.answerReg, a.radixReg, ha1, ha2, ha3, fixed_remu, digitWord] at *
      exact hwords
  refine ⟨t, symRun_sound writeBlock codeAt_sign_block_24b8 s hpc ho, hPc,
    ⟨a.treeWord, hCh, hIdx, a.answerReg, hPar, a.radixReg, a.strideReg, a.headerReg, a.limitReg⟩,
    hNode, hReg, ?_⟩
  apply SymState.memEqOutside
  intro kv hk addr hout he
  have hOut := hout _ (List.mem_singleton_self _)
  rw [he] at hOut
  simp only [writeBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;>
    simp only [Addr.eval, E.eval, a.parentReg, hDst, parentPtr, treeAddress, BitVec.toNat_add,
      BitVec.toNat_ofNat, Prod.fst, Prod.snd] at hOut <;> omega

/-- Merge a pair from the current row, retain the raw oracle answer and
    publish the reduced parent in the front of the same tree buffer. -/
theorem step (s : MachineState) (l : Fin 4) (tree : Word) (h j n : Nat) (left right : NodeM)
    (hh : h ≤ 10) (hn : n ≤ 512) (hj : j < n) (hpc : s.pc = 0x2498#64)
    (a : At s l tree h j n) (hl : NodeAt s (2 * j) left) (hr : NodeAt s (2 * j + 1) right) :
    SimRun signImage s (qQuery (reqXmssNode l.val h j tree left right)) 45
      (fun t ans c => t.pc = (if j + 1 = n then 0x2510#64 else 0x2498#64) ∧
        At t l tree h (j + 1) n ∧ NodeAt t j (loNodeM ans) ∧ AnswerAt t ans ∧
        RegsPreserved stepClobbers s t ∧ MemEqOutside (frame j) s t ∧ c = ⟨45, 183, 1, 1⟩) := by
  obtain ⟨u, hsu, huPc, huRa, huHdr, huTree, huL0, huL1, huR0, huR1, huReg, huMem⟩ :=
    call s l tree h j n left right hh hn hj hpc a hl hr
  have hMerge := SignMerge.merge u _ tree left right huPc huHdr huTree huL0 huL1 huR0 huR1
  have hRun := hMerge.then_steps_var (M := 22)
    (Q := fun t ans c => t.pc = (if j + 1 = n then 0x2510#64 else 0x2498#64) ∧
      At t l tree h (j + 1) n ∧ NodeAt t j (loNodeM ans) ∧ AnswerAt t ans ∧
      RegsPreserved stepClobbers s t ∧ MemEqOutside (frame j) s t ∧ c = ⟨37, 175, 1, 1⟩) (by
    rintro v ans c ⟨hvPc, _, hvA0, hvA1, hvA2, hvA3, hvReg, hvMem, rfl⟩ _
    have hvPc' : v.pc = 0x24b8#64 := by rw [hvPc, huRa]; rfl
    have hvAns : AnswerAt v ans := ⟨hvA0, hvA1, hvA2, hvA3⟩
    have hvAt : At v l tree h j n := by
      constructor <;> rw [hvReg _ (by decide), huReg _ (by decide)] <;>
        first | exact a.treeWord | exact a.childReg | exact a.indexReg | exact a.answerReg |
          exact a.parentReg | exact a.radixReg | exact a.strideReg | exact a.headerReg | exact a.limitReg
    obtain ⟨t, hvt, htPc, htAt, htNode, htReg, htMem⟩ := write v l tree h j n ans hn hj hvPc' hvAns hvAt
    have htAns : AnswerAt t ans := by
      have ha (off : Nat) (ho : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
          t.getMem (BitVec.ofNat 64 (0x1180 + off)) = v.getMem (BitVec.ofNat 64 (0x1180 + off)) := by
        apply htMem
        intro r hr
        rcases List.mem_singleton.mp hr with rfl
        left; simp only [Prod.fst, BitVec.toNat_ofNat]; omega
      exact ⟨(ha 0 (by decide)).trans hvA0, (ha 8 (by decide)).trans hvA1,
        (ha 16 (by decide)).trans hvA2, (ha 24 (by decide)).trans hvA3⟩
    have hstRegs : RegsPreserved stepClobbers s t :=
      (huReg.trans hvReg (fun _ x => reg_mem_of_subset (by decide) x)
        (fun _ x => reg_mem_of_subset (by decide) x)).trans htReg
          (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    refine ⟨22, 31, t, le_rfl, hvt, htPc, htAt, htNode, htAns, hstRegs, ?_, rfl⟩
    intro b hb
    exact ((hvMem.append htMem) b hb).trans (by simp only [MachineState.getMem, huMem]))
  change SimRun signImage s (qQuery (qBlock1 (w0XmssNode l.val h j) tree
    (packNodeM left).1 (packNodeM left).2 (packNodeM right).1 (packNodeM right).2 0 0)) _ _
  refine (SimRun.steps_then hsu hRun).conseq (m₂ := 45) (by decide) ?_
  rintro t ans c ⟨_, ⟨htPc, htAt, htNode, htAns, htReg, htMem, rfl⟩, _, rfl⟩ _
  exact ⟨htPc, htAt, htNode, htAns, htReg, htMem, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep
