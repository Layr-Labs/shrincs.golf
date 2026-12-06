import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterCalls

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Requests Digits DigitsCarry Simplex Spec
open Rv Base Images AutoLayout SignGlue CommonSub
open SignStart (stack)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

abbrev authLowSlot : Word := 0xfff608#64
abbrev authHighSlot : Word := 0xfff600#64
abbrev targetSlot : Word := 0xfff64c#64

theorem Selected.of_frame {s t : MachineState} {l : Fin 4} {pos : Nat} {cs : List Reg}
    (h : Selected s l pos) (hr : RegsPreserved cs s t)
    (h23 : .x23 ∉ cs) (h22 : .x22 ∉ cs) (h19 : .x19 ∉ cs) (h9 : .x9 ∉ cs)
    (h24 : .x24 ∉ cs) (hmLen : t.getMem lengthSlot = s.getMem lengthSlot)
    (hmLast : t.getMem lastSlot = s.getMem lastSlot) : Selected t l pos :=
  ⟨(hr _ h23).trans h.layer, (hr _ h22).trans h.leaf, (hr _ h19).trans h.tree,
    (hr _ h9).trans h.offset, hmLen.trans h.len, hmLast.trans h.last, (hr _ h24).trans h.top⟩

private def stackInit : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }

private theorem stackInit_eq (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (hsp : s.getReg .x2 = stack) : stackInit.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

shrincs_block siblingBlock := symRunAux {} sign_block_1318 0x1318#64 11 stackInit
shrincs_block lowBlock := symRun {} sign_block_1340 0x1340#64 2

abbrev siblingClobbers := [Reg.x1, .x2, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

theorem sibling_call (s : MachineState) (l : Fin 4) (pos : Nat)
    (hp : s.pc = 0x1318#64) (hsp : s.getReg .x2 = stack) (h : Selected s l pos) :
    let t := siblingBlock.res.toState s
    Steps signImage s 10 10 t ∧ t.getReg .x1 = 0x1340#64 ∧
      LeafArgs t l (htLeafIdx pos l ^^^ 1) (treeWord pos l) 0#64 0#64 0#64 ∧
      RegsPreserved siblingClobbers s t ∧ t.mem = s.mem := by
  have hs := (symRunAux_sound {} signImage s sign_block_1318 0x1318#64 11 stackInit
    _ siblingBlock codeAt_sign_block_1318 (by simp [siblingBlock.res])).1
  rw [stackInit_eq s _ hp hsp] at hs
  have hlf : (siblingBlock.res.toState s).getReg .x11 = word (htLeafIdx pos l ^^^ 1) := by
    change s.getReg .x22 ^^^ 1#64 = _
    rw [h.leaf, xor_leaf_word]
  exact ⟨hs, rfl, ⟨rfl, rfl, h.layer, hlf, h.tree, h.len, h.last, rfl, rfl, rfl⟩,
    SymState.regsPreserved (st := siblingBlock.res.st) rfl s _, rfl⟩

theorem save_low (s : MachineState) (hp : s.pc = 0x1340#64) :
    let t := lowBlock.res.toState s
    Steps signImage s 1 1 t ∧ t.pc = 0x1344#64 ∧ t.getReg .x21 = s.getReg .x10 ∧
      RegsPreserved [.x21] s t ∧ t.mem = s.mem := by
  exact ⟨symRun_sound lowBlock codeAt_sign_block_1340 s hp (by simp [Result.obligs, lowBlock.res, Oblig.all]),
    rfl, rfl, SymState.regsPreserved (st := lowBlock.res.st) rfl s _, rfl⟩

private def divInit (l : Fin 4) : SymState := { SymState.init with regs :=
  { RegFile.init with
    r2 := .c stack
    r9 := .c (word (8 * l.val)) } }

shrincs_block div0 := symRunAux {} sign_block_1344 0x1344#64 12 (divInit 0)
shrincs_block div1 := symRunAux {} sign_block_1344 0x1344#64 12 (divInit 1)
shrincs_block div2 := symRunAux {} sign_block_1344 0x1344#64 12 (divInit 2)
shrincs_block div3 := symRunAux {} sign_block_1344 0x1344#64 12 (divInit 3)

private def divResult (l : Fin 4) : Result := ![div0.res, div1.res, div2.res, div3.res] l

private theorem div_cert (l : Fin 4) :
    symRunAux {} sign_block_1344 0x1344#64 12 (divInit l) = some (divResult l) := by
  fin_cases l
  · exact div0
  · exact div1
  · exact div2
  · exact div3

abbrev divClobbers : List Reg :=
  [.x1, .x2, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24]
abbrev divFrame : List (Nat × Nat) := [(0xfff600, 0xfff610), (0xfff648, 0xfff650)]

structure Divided (s : MachineState) (l : Fin 4) (node : NodeM) : Prop where
  pc : s.pc = 0x1370#64
  divisor : s.getReg .x24 = word (htT l)
  quotient : (s.getReg .x11).toNat * 2 ^ 64 + (s.getReg .x10).toNat = (carryQuot l node).val
  target : s.getWord32 targetSlot = BitVec.ofNat 32 (carryTarget l node)
  savedLow : s.getMem authLowSlot = (packNodeM node).1
  savedHigh : s.getMem authHighSlot = (packNodeM node).2

private theorem mask32 (i : Nat) (hi : i < 64) :
    (0xffffffff#64 : Word).getLsbD i = decide (i < 32) := by
  rw [show (0xffffffff#64 : Word) = word (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

private theorem replace32_bit (w : Word) (v : BitVec 32) (a i : Nat) (hi : i < 64) :
    (replaceWord32 w a v).getLsbD i =
      if a * 32 ≤ i ∧ i < a * 32 + 32 then v.getLsbD (i - a * 32) else w.getLsbD i := by
  unfold replaceWord32
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases h₁ : a * 32 ≤ i
  · have hs : i - a * 32 < 64 := by omega
    rw [mask32 _ hs]
    by_cases h₂ : i < a * 32 + 32
    · simp [h₁, h₂, hs, show ¬ i < a * 32 by omega, show i - a * 32 < 32 by omega]
    · have hzero := BitVec.getLsbD_of_ge v (i - a * 32) (by omega)
      simp [h₁, h₂, show ¬ i < a * 32 by omega, show ¬ i - a * 32 < 32 by omega, hzero]
  · simp [h₁, show i < a * 32 by omega]

theorem extract32_store (w : Word) (v : BitVec 32) (a b : Nat)
    (ha : a < 2) (hb : b < 2) :
    extractWord32 (replaceWord32 w a v) b =
      if a = b then v else extractWord32 w b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    unfold extractWord32
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and, Nat.add_comm i]
    rw [replace32_bit _ _ _ _ (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  · rw [if_neg hab]
    unfold extractWord32
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and, Nat.add_comm i]
    rw [replace32_bit _ _ _ _ (by omega), if_neg (by omega)]

private theorem store_target_frame (s : MachineState) (v : BitVec 32) :
    MemEqOutside [(0xfff648, 0xfff650)] s (s.setWord32 targetSlot v) := by
  intro p hp
  have hn : p ≠ alignToDword targetSlot := by
    intro he
    have hh := hp (0xfff648, 0xfff650) (by simp)
    rw [he] at hh
    exact hh.elim (by decide) (by decide)
  unfold MachineState.setWord32
  exact MachineState.getMem_setMem_ne hn

theorem divide_auth (s : MachineState) (l : Fin 4) (node : NodeM)
    (hp : s.pc = 0x1344#64) (hsp : s.getReg .x2 = stack)
    (h9 : s.getReg .x9 = word (8 * l.val)) (hr : RodataAt signImage s)
    (hlo : s.getReg .x21 = (packNodeM node).1) (hhi : s.getReg .x11 = (packNodeM node).2) :
    ∃ t, Steps signImage s 44 68 t ∧ Divided t l node ∧ t.getReg .x2 = stack ∧
      t.getReg .x9 = word (8 * l.val) ∧ RegsPreserved divClobbers s t ∧
      MemEqOutside divFrame s t := by
  let r := divResult l
  let u := r.toState s
  have he : (divInit l).toState s 0x1344#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext a
    cases a <;> first | rfl | exact hsp.symm | exact h9.symm
  have hs := (symRunAux_sound {} signImage s sign_block_1344 0x1344#64 12 (divInit l)
    r (div_cert l) codeAt_sign_block_1344 (by fin_cases l <;> simp [r, divResult, div0.res, div1.res, div2.res, div3.res])).1
  rw [he] at hs
  have hc : r.steps = 11 ∧ r.cycles = 11 := by fin_cases l <;> decide
  rw [hc.1, hc.2] at hs
  have hup : u.pc = sign_pc_divide_node := by fin_cases l <;> rfl
  have hur : u.getReg .x1 = 0x1370#64 := by fin_cases l <;> rfl
  have huLo : u.getReg .x10 = (packNodeM node).1 := by
    exact (show u.getReg .x10 = s.getReg .x21 from by fin_cases l <;> rfl).trans hlo
  have huHi : u.getReg .x11 = (packNodeM node).2 := by
    exact (show u.getReg .x11 = s.getReg .x11 from by fin_cases l <;> rfl).trans hhi
  have huPtr : u.getReg .x13 = targetSlot := by fin_cases l <;> rfl
  have hD : u.getReg .x24 = s.getMem (divisorAddr l) := by fin_cases l <;> rfl
  have hD' : u.getReg .x12 = s.getMem (divisorAddr l) := by fin_cases l <;> rfl
  have hsp' : u.getReg .x2 = stack := by fin_cases l <;> rfl
  have h9' : u.getReg .x9 = word (8 * l.val) := by fin_cases l <;> rfl
  have huSave₀ : u.getMem authLowSlot = (packNodeM node).1 :=
    (show u.getMem authLowSlot = s.getReg .x21 from by fin_cases l <;> rfl).trans hlo
  have huSave₁ : u.getMem authHighSlot = (packNodeM node).2 :=
    (show u.getMem authHighSlot = s.getReg .x11 from by fin_cases l <;> rfl).trans hhi
  have huMem := fixedStores s 0xfff600 0xfff610 (r := r) (by fin_cases l <;> decide)
  have huReg : RegsPreserved divClobbers s u :=
    SymState.regsPreserved (st := r.st) (by fin_cases l <;> decide) s _
  have ht := tables s hr l
  obtain ⟨t, hst, hpc, hq, htMem, htReg⟩ :=
    SignDivideRun.divide u _ _ targetSlot (htT l) (htT_pos l) (by fin_cases l <;> decide)
      hup huLo huHi huPtr (hD'.trans ht.divisor) (fun _ => by decide)
  rw [hur] at hpc
  rw [SignDivideMath.packedNode_value] at hq
  have hmem : t.mem = (u.setWord32 targetSlot (BitVec.ofNat 32 (carryTarget l node))).mem := by
    simpa only [carryTarget, if_neg (show targetSlot ≠ 0#64 by decide), SignDivideMath.packedNode_value]
      using htMem
  have htMem' : MemEqOutside [(0xfff648, 0xfff650)] u t := by
    intro p hp
    rw [MachineState.getMem, hmem, ← MachineState.getMem]
    exact store_target_frame _ _ p hp
  have htTarget : t.getWord32 targetSlot = BitVec.ofNat 32 (carryTarget l node) := by
    rw [show t.getWord32 targetSlot =
        (u.setWord32 targetSlot (BitVec.ofNat 32 (carryTarget l node))).getWord32 targetSlot by
      simp only [MachineState.getWord32, MachineState.getMem, hmem]]
    unfold MachineState.getWord32 MachineState.setWord32
    rw [MachineState.getMem_setMem_eq]
    change extractWord32 (replaceWord32 _ 1 _) 1 = _
    simpa only [if_true] using extract32_store _ _ 1 1 (by decide) (by decide)
  refine ⟨t, (hs.trans hst).of_eq (by decide) (by decide), ⟨hpc, ?_, hq, htTarget, ?_, ?_⟩,
    (htReg _ (by decide)).trans hsp', (htReg _ (by decide)).trans h9',
    huReg.trans htReg (fun _ h => h) (fun _ h => reg_mem_of_subset (by decide) h),
    huMem.append htMem'⟩
  · exact (htReg _ (by decide)).trans (hD.trans ht.divisor)
  · exact (htMem' _ (by decide)).trans huSave₀
  · exact (htMem' _ (by decide)).trans huSave₁

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
