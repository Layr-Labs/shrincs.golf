import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodePop

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRemainder

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory (word32_same word32_other)

set_option maxRecDepth 8000

structure At (s : MachineState) (i : Nat) : Prop where
  pc : s.pc = if i = 4 then 0x16d0#64 else 0x16a8#64
  table : s.getReg .x20 = BitVec.ofNat 64 (0xfdefd8 + 8 * i)
  remaining : s.getReg .x21 = BitVec.ofNat 64 (4 - i)
  output : s.getReg .x22 = BitVec.ofNat 64 (0x2f70 + 4 * i)

abbrev ranges : List (Nat × Nat) := VerifyDecodePop.ranges ++ [(0x2f70, 0x2f80)]

shrincs_block setupBlock := symRun {} verify_block_1690 0x1690#64 7
shrincs_block callBlock := symRun {} verify_block_16a8 0x16a8#64 6
private def writeState (i : Fin 4) : SymState :=
  { SymState.init with regs := RegFile.init.set .x22 (.c (WireSlots.counterAddr i)) }

shrincs_block write0 := symRunAux {} verify_block_16bc 0x16bc#64 6 (writeState 0)
shrincs_block write1 := symRunAux {} verify_block_16bc 0x16bc#64 6 (writeState 1)
shrincs_block write2 := symRunAux {} verify_block_16bc 0x16bc#64 6 (writeState 2)
shrincs_block write3 := symRunAux {} verify_block_16bc 0x16bc#64 6 (writeState 3)

private def writeResult (i : Fin 4) : Result := [write0.res, write1.res, write2.res, write3.res][i.val]

private theorem writeRun (i : Fin 4) :
    symRunAux {} verify_block_16bc 0x16bc#64 6 (writeState i) = some (writeResult i) := by
  fin_cases i
  exacts [write0, write1, write2, write3]

theorem setup (s : MachineState) (hpc : s.pc = 0x1690#64) :
    ∃ t, Steps verifyImage s 6 6 t ∧ At t 0 ∧ t.mem = s.mem ∧
      RegsPreserved [.x10, .x20, .x21, .x22] s t := by
  let t := setupBlock.res.toState s
  exact ⟨t, symRun_sound setupBlock codeAt_verify_block_1690 s hpc
    (by simp [setupBlock.res, Result.obligs, Oblig.all]),
    ⟨rfl, rfl, rfl, rfl⟩, rfl, SymState.regsPreserved (st := setupBlock.res.st) rfl s _⟩

private abbrev callClobbers : List Reg := [.x1, .x10, .x11, .x12]

private theorem call (s : MachineState) (i : Fin 4) (hs : At s i.val)
    (hsp : s.getReg .x2 = stack) (hro : RodataAt verifyImage s) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = verify_pc_tail_pop ∧
      t.getReg .x1 = 0x16bc#64 ∧ t.getReg .x10 = limbs ∧ t.getReg .x11 = count ∧
      t.getReg .x12 = BitVec.ofNat 64 (Simplex.step i) ∧ t.mem = s.mem ∧
      RegsPreserved callClobbers s t := by
  let t := callBlock.res.toState s
  have hp := hs.pc.trans (if_neg (Nat.ne_of_lt i.isLt))
  have hs20 : s.getReg .x20 = stepAddr i := hs.table
  have ho : callBlock.res.obligs s := by
    simp only [callBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs20,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    fin_cases i <;> decide
  refine ⟨t, symRun_sound callBlock codeAt_verify_block_16a8 s hp ho, rfl, rfl, ?_, ?_, ?_, rfl,
    SymState.regsPreserved (st := callBlock.res.st) rfl s _⟩
  · change s.getReg .x2 + 184#64 = _
    rw [hsp]
  · change s.getReg .x2 + 4#64 = _
    rw [hsp]
  · have h := step_get s hro i
    change (extractWord32 (s.getMem (s.getReg .x20)) 0).signExtend 64 = _
    rw [hs20]
    unfold MachineState.getWord32 at h
    rw [show alignToDword (stepAddr i) = stepAddr i by fin_cases i <;> decide,
      show byteOffset (stepAddr i) / 4 = 0 by fin_cases i <;> decide] at h
    exact h

private theorem write (s initial : MachineState) (i : Fin 4) (r : Nat) (hs : At initial i.val)
    (hpc : s.pc = 0x16bc#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 r)
    (h20 : s.getReg .x20 = initial.getReg .x20)
    (h21 : s.getReg .x21 = initial.getReg .x21)
    (h22 : s.getReg .x22 = initial.getReg .x22) :
    ∃ t, Steps verifyImage s 5 5 t ∧ At t (i.val + 1) ∧
      t.mem = (s.setWord32 (WireSlots.counterAddr i) (BitVec.ofNat 32 r)).mem ∧
      RegsPreserved [.x20, .x21, .x22] s t := by
  let t := (writeResult i).toState s
  have hout : s.getReg .x22 = WireSlots.counterAddr i := by
    rw [h22, hs.output]
    fin_cases i <;> rfl
  have hStart : (writeState i).toState s 0x16bc#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hout.symm
  have ho : ∀ o ∈ (writeResult i).st.obl, o.holds s := by
    fin_cases i <;> simp [writeResult, write0.res, write1.res, write2.res, write3.res]
  have hst := (symRunAux_sound {} verifyImage s verify_block_16bc 0x16bc#64 6 (writeState i)
    (writeResult i) (writeRun i) codeAt_verify_block_16bc ho).1
  rw [hStart] at hst
  have hsteps : (writeResult i).steps = 5 := by fin_cases i <;> rfl
  have hcycles : (writeResult i).cycles = 5 := by fin_cases i <;> rfl
  refine ⟨t, hst.of_eq hsteps hcycles, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have he : (writeResult i).pc = .ite .ne (.bin .add (.reg .x21) (.c (-1#64)))
        (.c 0#64) (.c 0x16a8#64) (.c 0x16d0#64) := by fin_cases i <;> rfl
    change ((writeResult i).toState s).pc = _
    simp only [Result.toState_pc, he, E.eval, BinOp.eval, CmpOp.eval, h21, hs.remaining]
    fin_cases i <;> rfl
  · have he : t.getReg .x20 = s.getReg .x20 + 8#64 := by
      dsimp only [t]
      fin_cases i <;> rfl
    rw [he, h20, hs.table]
    fin_cases i <;> rfl
  · have he : t.getReg .x21 = s.getReg .x21 + (-1#64) := by
      dsimp only [t]
      fin_cases i <;> rfl
    rw [he, h21, hs.remaining]
    fin_cases i <;> rfl
  · dsimp only [t]
    fin_cases i <;> rfl
  · have htr : (BitVec.ofNat 64 r).truncate 32 = BitVec.ofNat 32 r := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      exact Nat.mod_mod_of_dvd _ (by decide)
    funext a
    change memEval s (writeResult i).st.mem a = _
    rw [← htr, ← h10]
    fin_cases i <;>
      simp only [writeResult, write0.res, write1.res, write2.res, write3.res, memEval, Addr.eval,
        E.eval, BinOp.eval, StoreKind.merge, MachineState.setWord32, MachineState.setMem,
        MachineState.getMem, beq_iff_eq] <;> rfl
  · apply SymState.regsPreserved
    fin_cases i <;> rfl

/-- Pop a counter remainder, store it, and advance to the next layer or rank gate. -/
theorem one (s : MachineState) (words : List (BitVec 32)) (i : Fin 4)
    (hs : At s i.val) (hwords : VerifyDecodePop.At s words) (hro : RodataAt verifyImage s) :
    ∃ steps cycles t quot, steps ≤ cycles ∧ cycles ≤ 26 * words.length + 29 ∧
      Steps verifyImage s steps cycles t ∧ At t (i.val + 1) ∧
      VerifyDecodePop.At t quot ∧ (words ≠ [] → quot ≠ []) ∧ VerifyTailValue.Normalized quot ∧
      limbValue quot = limbValue words / Simplex.step i ∧ quot.length ≤ words.length ∧
      t.getWord32 (WireSlots.counterAddr i) = BitVec.ofNat 32 (limbValue words % Simplex.step i) ∧
      (∀ j : Fin 4, j ≠ i → t.getWord32 (WireSlots.counterAddr j) = s.getWord32 (WireSlots.counterAddr j)) ∧
      MemEqOutside ranges s t ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 := by
  obtain ⟨u, hsu, huPc, huRet, hu0, hu1, hu2, huMem, huReg⟩ := call s i hs hwords.stackReg hro
  have huWords : VerifyDecodePop.At u words := by
    refine ⟨(huReg .x2 (by decide)).trans hwords.stackReg, hwords.size, ?_, ?_⟩
    · simpa only [MachineState.getWord32, MachineState.getMem, huMem] using hwords.countWord
    · intro j
      simpa only [MachineState.getWord32, MachineState.getMem, huMem] using hwords.wordsAt j
  have hr : 0 < Simplex.step i ∧ Simplex.step i < 2 ^ 31 := by fin_cases i <;> decide
  obtain ⟨k, c, v, quot, hk, hc, huv, hvPc, hv0, hvVal, hvLen, hvNe, hvNorm, hvWords, hvReg, hvFrame⟩ :=
    VerifyDecodePop.run u words (Simplex.step i) 0x16bc#64 huWords huPc hr huRet rfl hu0 hu1 hu2
  have hr (r : Reg) (h₁ : r ∉ VerifyTailDivide.clobbers) (h₂ : r ∉ callClobbers) :
      v.getReg r = s.getReg r := (hvReg r h₁).trans (huReg r h₂)
  obtain ⟨t, hvt, ht, hm, htRegs⟩ :=
    write v s i _ hs hvPc hv0 (hr _ (by decide) (by decide)) (hr _ (by decide) (by decide))
      (hr _ (by decide) (by decide))
  have ha : 0x2f70 ≤ (alignToDword (WireSlots.counterAddr i)).toNat ∧
      (alignToDword (WireSlots.counterAddr i)).toNat < 0x2f80 := by fin_cases i <;> decide
  have hf : MemEqOutside [(0x2f70, 0x2f80)] v t := by
    intro a hb
    have hne : a ≠ alignToDword (WireSlots.counterAddr i) := by
      intro he
      rw [he] at hb
      have hh := hb (0x2f70, 0x2f80) (by simp)
      omega
    simp only [MachineState.getMem, hm, MachineState.setWord32, MachineState.setMem, beq_iff_eq, hne, if_false]
  have hw := hvWords.of_frame (t := t) ((htRegs .x2 (by decide)).trans hvWords.stackReg) hf
    (by decide) (by
      intro a ha _ r hr
      have h := (List.mem_singleton.mp hr)
      subst r
      exact .inr (le_trans (by decide : 0x2f80 ≤ limbs.toNat) ha))
  have hf' : MemEqOutside VerifyDecodePop.ranges s v := fun a hh =>
    (hvFrame a hh).trans (congrFun huMem a)
  have hOther (j : Fin 4) (hj : j ≠ i) :
      t.getWord32 (WireSlots.counterAddr j) = s.getWord32 (WireSlots.counterAddr j) := by
    have hn : WireSlots.counterAddr j ≠ WireSlots.counterAddr i := by
      fin_cases i <;> fin_cases j <;> first | decide | exact (hj rfl).elim
    rw [word32_other v t _ _ hm _ (by fin_cases j <;> decide) (by fin_cases i <;> decide) hn]
    unfold MachineState.getWord32
    rw [hf' _ (by fin_cases j <;> decide)]
  exact ⟨5 + k + 5, 5 + c + 5, t, quot, by omega, by omega, (hsu.trans huv).trans hvt,
    ht, hw, hvNe, hvNorm, hvVal, hvLen, word32_same v t _ _ hm, hOther, hf'.append hf,
    (htRegs .x8 (by decide)).trans (hr _ (by decide) (by decide)),
    (htRegs .x9 (by decide)).trans (hr _ (by decide) (by decide)),
    (htRegs .x18 (by decide)).trans (hr _ (by decide) (by decide)),
    (htRegs .x19 (by decide)).trans (hr _ (by decide) (by decide))⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRemainder
