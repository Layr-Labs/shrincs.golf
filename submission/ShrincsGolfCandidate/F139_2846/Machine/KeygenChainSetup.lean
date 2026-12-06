import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenChainSetup

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainLoop
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

def StackValid (p : Word) : Prop :=
  0x1340 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 48 ≤ MEMORY_BYTES

theorem StackValid.slot {p : Word} (h : StackValid p) : SlotValid p :=
  ⟨le_trans (by decide) h.1, h.2.1, le_trans (Nat.add_le_add_left (by decide) _) h.2.2⟩

theorem StackValid.word {p : Word} (h : StackValid p) (j : Fin 6) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have ⟨_, ha, hr⟩ := h
  have hj := j.isLt
  apply accessValid_of_nat
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at *
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem StackValid.save {p : Word} (h : StackValid p) :
    accessValid (p + 0xfffffffffffffff8#64) 8 = true := by
  have ⟨hl, ha, hr⟩ := h
  have hNat : (p + 0xfffffffffffffff8#64).toNat = p.toNat - 8 :=
    word_sub_offset_toNat p 8 (by omega)
  exact accessValid_of_nat _ 8 (by rw [hNat]; omega) (by rw [hNat]; omega)

shrincs_block chainStart := symRun {} keygen_block_1418 0x1418#64 5
shrincs_block chainSetup := symRun { noAlias := true } keygen_block_1428 0x1428#64 16

def setupRanges (p : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (p.toNat - 8, p.toNat)]

private theorem setupMem (u : MachineState) (w : Word) :
    (chainSetup.res.toState u).getMem w =
      if w = 0x1038#64 then 0#64 else if w = 0x1030#64 then 0#64 else
      if w = 0x1028#64 then 0#64 else if w = 0x1020#64 then 0#64 else
      if w = 0x1008#64 then 0#64 else
      if w = u.getReg .x2 + 0xfffffffffffffff8#64 then u.getReg .x8 else u.getMem w := rfl

private theorem setupSuffix (u : MachineState) (p : Word) (lf ch : Nat) (node : NodeC)
    (huPc : u.pc = 0x1428#64) (hValid : StackValid p) (hSlot : SlotAt u p node)
    (huPtr : u.getReg .x14 = p) (hOut : u.getReg .x15 = p + 24#64)
    (huSp : u.getReg .x2 = p) (hHeader : u.getReg .x12 = w0WotsStep 3 lf ch 0)
    (hStart : u.getReg .x13 = 0#64) (huCtr : u.getReg .x16 = -69#64) :
    ∃ t, Steps keygenImage u 15 15 t ∧ t.pc = 0x1464#64 ∧
      LoopState t p (w0WotsStep 3 lf ch 0) (-69#64) node ∧
      t.getReg .x2 = p + 0xfffffffffffffff0#64 ∧
      t.getReg .x15 = p + 24#64 ∧
      t.getMem (p + 0xfffffffffffffff8#64) = u.getReg .x8 ∧
      RegsPreserved [.x2, .x6, .x7, .x10, .x12, .x13, .x17] u t ∧
      MemEqOutside (setupRanges p) u t := by
  have hv : accessValid (p + 16#64) 8 = true := hValid.word 2
  have hSave := hValid.save
  have hl := hValid.1
  have hSaveAddr : (p + 0xfffffffffffffff8#64).toNat = p.toNat - 8 :=
    word_sub_offset_toNat p 8 (by omega)
  have hr := hValid.2.2
  unfold MEMORY_BYTES at hr
  have hNe (w : Word) (hw : w.toNat < 0x1340) : p + 16#64 ≠ w := by
    intro he
    have he' := congrArg BitVec.toNat he
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at he'
    omega
  have hStackNe : p + 16#64 ≠ p + 0xfffffffffffffff8#64 := by
    intro he
    exact (by decide : (16#64 : Word) ≠ 0xfffffffffffffff8#64) (word_add_cancel_left he)
  let t := chainSetup.res.toState u
  have htObl : chainSetup.res.obligs u := by
    simp (config := {decide := true}) [Result.obligs, chainSetup.res, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, huSp, huPtr, hv, hSave, hStackNe, hNe _ (by decide : (0x1008#64 : Word).toNat < 0x1340),
      hNe _ (by decide : (0x1020#64 : Word).toNat < 0x1340),
      hNe _ (by decide : (0x1028#64 : Word).toNat < 0x1340),
      hNe _ (by decide : (0x1030#64 : Word).toNat < 0x1340),
      hNe _ (by decide : (0x1038#64 : Word).toNat < 0x1340)]
  have hSteps := symRun_sound chainSetup codeAt_keygen_block_1428 u huPc htObl
  have hFrame : MemEqOutside (setupRanges p) u t := by
    intro w hw
    have hReq := hw (0x1000, 0x1040) (by simp [setupRanges])
    have hStack := hw (p.toNat - 8, p.toNat) (by simp [setupRanges])
    have hNeReq (a : Word) (ha : 0x1000 ≤ a.toNat ∧ a.toNat < 0x1040) : w ≠ a := by
      intro he
      rw [he] at hReq
      omega
    have hNeStack : w ≠ p + 0xfffffffffffffff8#64 := by
      intro he
      rw [he, hSaveAddr] at hStack
      omega
    rw [show t = chainSetup.res.toState u from rfl, setupMem, huSp,
      if_neg (hNeReq _ (by decide)), if_neg (hNeReq _ (by decide)),
      if_neg (hNeReq _ (by decide)), if_neg (hNeReq _ (by decide)),
      if_neg (hNeReq _ (by decide)), if_neg hNeStack]
  have hSlot' : SlotAt t p node := by
    have hFrameWord (j : Fin 3) : t.getMem (p + BitVec.ofNat 64 (8 * j.val)) =
        u.getMem (p + BitVec.ofNat 64 (8 * j.val)) := by
      apply hFrame
      intro rng hR
      have hj := j.isLt
      simp only [setupRanges, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl <;> right <;>
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
    obtain ⟨hn0, hn1, hn2⟩ := hSlot
    have hZ := hFrameWord 0
    change t.getMem (p + (0 : Word)) = u.getMem (p + (0 : Word)) at hZ
    rw [show p + (0 : Word) = p from BitVec.add_zero p] at hZ
    exact ⟨hZ.trans hn0, (hFrameWord 1).trans hn1, (hFrameWord 2).trans hn2⟩
  have hPad : QueryPadded t := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [show t = chainSetup.res.toState u from rfl, setupMem] <;> rfl
  have hBit : t.getReg .x10 = (chainSlot node).2.2 := by
    change u.getMem (u.getReg .x14 + 16#64) = _
    rw [huPtr]
    exact hSlot.2.2
  have hHdr : t.getReg .x13 = w0WotsStep 3 lf ch 0 := by
    change (u.getReg .x13 <<< 32) + u.getReg .x12 = _
    simp [hStart, hHeader]
  have hSave8 : t.getMem (p + 0xfffffffffffffff8#64) = u.getReg .x8 := by
    have hAddr (w : Word) (hw : w.toNat < 0x1100) :
        p + 0xfffffffffffffff8#64 ≠ w := by
      intro he
      rw [← he] at hw
      rw [hSaveAddr] at hw
      omega
    rw [show t = chainSetup.res.toState u from rfl, setupMem, huSp,
      if_neg (hAddr _ (by decide)), if_neg (hAddr _ (by decide)),
      if_neg (hAddr _ (by decide)), if_neg (hAddr _ (by decide)),
      if_neg (hAddr _ (by decide)), if_pos rfl]
  refine ⟨t, hSteps, rfl, ⟨huPtr, rfl, rfl, rfl, rfl, hHdr, huCtr, hSlot', hBit, hPad⟩,
    ?_, hOut, hSave8, Base.SymState.regsPreserved (st := chainSetup.res.st) rfl u _, hFrame⟩
  change u.getReg .x2 + 0xfffffffffffffff0#64 = _
  rw [huSp]

/-- Enter the nonempty 69-step chain, saving the one callee-saved register
    used by its radix calculation. -/
theorem setup (s : MachineState) (p : Word) (lf ch : Nat) (node : NodeC)
    (hpc : s.pc = keygen_pc_chain) (hValid : StackValid p) (hSlot : SlotAt s p node)
    (hIn : s.getReg .x11 = p) (hOut : s.getReg .x10 = p + 24#64)
    (hSp : s.getReg .x2 = p) (hHeader : s.getReg .x12 = w0WotsStep 3 lf ch 0)
    (hStart : s.getReg .x13 = 0#64) :
    ∃ t, Steps keygenImage s 19 19 t ∧ t.pc = 0x1464#64 ∧
      LoopState t p (w0WotsStep 3 lf ch 0) (-69#64) node ∧
      t.getReg .x2 = p + 0xfffffffffffffff0#64 ∧
      t.getReg .x15 = p + 24#64 ∧
      t.getMem (p + 0xfffffffffffffff8#64) = s.getReg .x8 ∧
      RegsPreserved [.x2, .x6, .x7, .x10, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside (setupRanges p) s t := by
  let u := chainStart.res.toState s
  have hObl : chainStart.res.obligs s := by simp [Result.obligs, chainStart.res, Oblig.all]
  have hs : Steps keygenImage s 4 4 u :=
    symRun_sound chainStart codeAt_keygen_block_1418 s hpc hObl
  have huPc : u.pc = 0x1428#64 := by
    simp (config := {decide := true}) [u, chainStart.res, E.eval, CmpOp.eval, BinOp.eval, hStart]
  have huCtr : u.getReg .x16 = -69#64 := by
    simp (config := {decide := true}) [u, chainStart.res, RegFile.get, E.eval, BinOp.eval, hStart]
  obtain ⟨t, hSteps, htPc, htLoop, htSp, htOut, htSaved, htReg, htMem⟩ :=
    setupSuffix u p lf ch node huPc hValid hSlot hIn hOut hSp hHeader hStart huCtr
  refine ⟨t, hs.trans hSteps, htPc, htLoop, htSp, htOut, htSaved, ?_, htMem⟩
  exact RegsPreserved.trans
    (Base.SymState.regsPreserved (st := chainStart.res.st) (clob := [.x14, .x15, .x16]) rfl s _)
    htReg (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ hr => reg_mem_of_subset (by decide) hr)

end ShrincsGolfCandidate.F139_2846.Machine.KeygenChainSetup
