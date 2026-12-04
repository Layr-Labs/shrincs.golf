import ShrincsGolfCandidate.V1.SignCommon

set_option Elab.async false

namespace ShrincsGolfCandidate.V1.SignHtRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon Requests

/-- Set the sum-loop counter to its entry value so the ten branches can be resolved. -/
private def sumEntry : SymState :=
  { hashBases with regs := hashBases.regs.set .x30 (.c 10) }

shrincs_block grindSetup := pathRun {} Images.signImage 0x134c 13 0x131c hashBases
shrincs_block grindRequest := pathRun {} Images.signImage 0 12 0x134c hashBases
shrincs_block grindSumSetup := pathRun {} Images.signImage 0x13a0 10 0x137c hashBases
shrincs_block grindSumLoop := pathRun {} Images.signImage 0x13cc 84 0x13a0 sumEntry
shrincs_block grindFail := pathRun {} Images.signImage 0 3 0x13e0 SymState.init
shrincs_block signHalt := pathRun {} Images.signImage 0 3 0x170c SymState.init

theorem grindFail_steps {s : MachineState} (hpc : s.pc = 0x13e0) :
    Steps Images.signImage s 2 2 (grindFail.res.toState s) :=
  blockSteps grindFail hpc trivial

theorem grindFail_exec {s : MachineState} (hpc : s.pc = 0x13e0) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.failure, grindFail.res.toState s, 3, 0⟩ := by
  rw [show fuel + 3 = fuel + 1 + 2 by omega, (grindFail_steps hpc).execute]
  have hf := (pathRun_sound {} Images.signImage 0 s _ _ _ _ grindFail
    (by simp [grindFail.res])).2.2 rfl
  rw [execute_halt fuel hf (by rfl)]
  have h₁₀ : (grindFail.res.toState s).getReg .x10 = 1 := rfl
  simp [Execution.charge, -Result.toState_getReg, h₁₀]

theorem signHalt_steps {s : MachineState} (hpc : s.pc = 0x170c) :
    Steps Images.signImage s 2 2 (signHalt.res.toState s) :=
  blockSteps signHalt hpc trivial

theorem signHalt_exec {s : MachineState} (hpc : s.pc = 0x170c) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.success, signHalt.res.toState s, 3, 0⟩ := by
  rw [show fuel + 3 = fuel + 1 + 2 by omega, (signHalt_steps hpc).execute]
  have hf := (pathRun_sound {} Images.signImage 0 s _ _ _ _ signHalt
    (by simp [signHalt.res])).2.2 rfl
  rw [execute_halt fuel hf (by rfl)]
  have h₁₀ : (signHalt.res.toState s).getReg .x10 = 0 := rfl
  simp [Execution.charge, -Result.toState_getReg, h₁₀]

private theorem sumEntry_toState (s : MachineState) (pc : Word)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) (h₃₀ : s.getReg .x30 = 10) :
    sumEntry.toState s pc = s.setPC pc := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact h₈.symm | exact h₉.symm | exact h₃₀.symm

theorem grindSumSetup_steps {s : MachineState} (hp : s.pc = 0x137c)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 9 9 (grindSumSetup.res.toState s) :=
  hashBasesSteps grindSumSetup hp h₈ h₉ trivial

theorem grindSumLoop_steps {s : MachineState} (hp : s.pc = 0x13a0)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) (h₃₀ : s.getReg .x30 = 10) :
    Steps Images.signImage s 83 83 (grindSumLoop.res.toState s) := by
  have hh := (pathRun_sound {} Images.signImage 0x13cc s _ _ _ _ grindSumLoop
    (by simp [grindSumLoop.res])).1
  rwa [sumEntry_toState s _ h₈ h₉ h₃₀, ← hp, SignCommon.setPC_self] at hh

private theorem ofNat_sum {ι : Type} [DecidableEq ι] (t : Finset ι) (f : ι → Nat) :
    BitVec.ofNat 64 (∑ i ∈ t, f i) = ∑ i ∈ t, BitVec.ofNat 64 (f i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, ih, BitVec.ofNat_add]

private theorem ushift_add (x : Word) (i j : Nat) :
    x >>> i >>> j = x >>> (i + j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]

private theorem setWidth_word (w : Word) : w.setWidth 64 = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt w.isLt]
private theorem ushift_zero (w : Word) : w >>> 0 = w := by simp

private theorem d20_or_add (lo hi : Word) :
    lo >>> 60 <<< 3 ||| hi >>> 61 = lo >>> 60 <<< 3 + (hi >>> 61 &&& 63#64) := by
  have hand : hi >>> 61 &&& 63#64 = hi >>> 61 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (63#64).toNat = 2^6 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftRight_eq_div_pow]
    have := hi.isLt
    omega
  rw [hand, BitVec.add_eq_or_of_and_eq_zero]
  ext i hi'
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight, BitVec.getElem_zero]
  by_cases h : i < 3
  · simp [h]
  · simp only [h, decide_false, Bool.not_false, Bool.true_and]
    rw [BitVec.getLsbD_of_ge hi (61 + i) (by omega), Bool.and_false]

set_option maxHeartbeats 1600000 in
theorem grindSum_exact (s : MachineState) :
    (grindSumLoop.res.toState (grindSumSetup.res.toState s)).getReg .x23 =
      BitVec.ofNat 64 (Digits.digitSum (s.getMem 0x2200#64) (s.getMem 0x2208#64)) := by
  rw [Digits.digitSum, ofNat_sum]
  simp only [Result.toState_getReg, grindSumLoop.res, grindSumSetup.res, RegFile.get, E.eval, BinOp.eval,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Digits.extractDigit]
  simp only [Fin.val_succ, Fin.val_zero, BitVec.toNat_ofNat, BitVec.ofNat_toNat,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceMod, Nat.reducePow,
    Nat.reduceLT, if_true, if_false, show ((20 : Nat) = 19) = False by decide,
    ushift_add, setWidth_word, ushift_zero]
  rw [d20_or_add]
  let _ : Std.Associative (fun a b : Word => a + b) := ⟨BitVec.add_assoc⟩
  let _ : Std.Commutative (fun a b : Word => a + b) := ⟨BitVec.add_comm⟩
  ac_rfl

private def grindHeader (l f c : Word) : Word :=
  12#64 ||| (l <<< 8) ||| (f <<< 16) ||| (c <<< 32)

private theorem grindHeader_eq (l f c : Word)
    (hl : l < 256#64) (hf : f < 256#64) (hc : c < 65536#64) :
    grindHeader l f c = w0Hdr 0 3 l.toNat f.toNat 0 c.toNat := by
  have hl' : l.toNat < 256 := hl
  have hf' : f.toNat < 256 := hf
  have hc' : c.toNat < 65536 := hc
  have h₁ := headerField_toNat 12#64 l 8 (by decide) (by omega)
  have h₂ := headerField_toNat (12#64 ||| (l <<< 8)) f 16
    (by rw [h₁]; change 12 + l.toNat * 256 < 65536; omega) (by omega)
  have h₃ := headerField_toNat (12#64 ||| (l <<< 8) ||| (f <<< 16)) c 32
    (by rw [h₂, h₁]; change 12 + l.toNat * 256 + f.toNat * 65536 < 4294967296; omega)
    (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [grindHeader, h₃, h₂, h₁, w0Hdr, BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt hl', Nat.mod_eq_of_lt hf', Nat.mod_eq_of_lt hc',
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd]
  omega


theorem grindRequest_steps {s : MachineState} (hpc : s.pc = 0x134c)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 11 11 (grindRequest.res.toState s) :=
  hashBasesSteps grindRequest hpc h₈ h₉ trivial

private theorem grindRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (grindRequest.res.toState s) (0x2000 + 8 * i.val)
      (![grindHeader (s.getReg .x19) (s.getReg .x21) (s.getReg .x22), s.getMem 0x2008,
        s.getMem 0x2010, s.getMem 0x2018, s.getMem 0x2020, s.getMem 0x2028,
        s.getMem 0x2030, s.getMem 0x2038] i) := by
  fin_cases i <;> rfl

theorem grindRequest_hash (h : Hash) (s : MachineState) (tree : Word) (child : Node)
    (h₅ : s.getReg .x5 = 0)
    (hl : s.getReg .x19 < 256#64) (hf : s.getReg .x21 < 256#64) (hc : s.getReg .x22 < 65536#64)
    (htree : s.getMem 0x2008 = tree) (hnode : MemNode s 0x2010 child)
    (hz₀ : s.getMem 0x2020 = 0) (hz₁ : s.getMem 0x2028 = 0)
    (hz₂ : s.getMem 0x2030 = 0) (hz₃ : s.getMem 0x2038 = 0) :
    let q := reqWotsGrind (s.getReg .x19).toNat (s.getReg .x21).toNat (s.getReg .x22).toNat tree child
    Segment h (grindRequest.res.toState s) (writeHash (grindRequest.res.toState s) (h q))
      ⟨1, 130, 1, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall grindRequest s trivial rfl) h₅
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hh := grindRequest_words s i
    obtain ⟨hnode₀, hnode₁⟩ := hnode
    change s.getMem 0x2010 = _ at hnode₀
    change s.getMem 0x2018 = _ at hnode₁
    rw [grindHeader_eq _ _ _ hl hf hc, htree, hnode₀, hnode₁, hz₀, hz₁, hz₂, hz₃] at hh
    exact hh

shrincs_block chainRequest := pathRun {} Images.signImage 0 9 0x1550 hashBases
shrincs_block chainReturn := pathRun {} Images.signImage 0x1538 5 0x1574 hashBases

theorem chainRequest_steps {s : MachineState} (hpc : s.pc = 0x1550)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 8 8 (chainRequest.res.toState s) :=
  hashBasesSteps chainRequest hpc h₈ h₉ trivial

theorem chainReturn_steps {s : MachineState} (hpc : s.pc = 0x1574)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 4 4 (chainReturn.res.toState s) :=
  hashBasesSteps chainReturn hpc h₈ h₉ trivial

theorem chainReturn_regs (s : MachineState) :
    (chainReturn.res.toState s).pc = 0x1538 ∧
    (chainReturn.res.toState s).getReg .x4 = s.getReg .x4 + 1 ∧
    (chainReturn.res.toState s).getReg .x14 = s.getMem 0x2200 ∧
    (chainReturn.res.toState s).getReg .x15 = s.getMem 0x2208 :=
  ⟨rfl, rfl, rfl, rfl⟩

private def chainHeader (s : MachineState) : Word :=
  s.getReg .x28 ||| (s.getReg .x4 <<< 32)

private theorem wotsHeader_step (l f c : Nat) (step : Word) (hs : step < 65536#64) :
    w0Hdr 0 1 l f c 0 ||| (step <<< 32) = w0Hdr 0 1 l f c step.toNat := by
  have hs' : step.toNat < 65536 := hs
  have hbase : (w0Hdr 0 1 l f c 0).toNat =
      4 + 256 * (l % 256) + 65536 * (f % 256) + 16777216 * (c % 256) := by
    unfold w0Hdr
    rw [BitVec.toNat_ofNat]
    omega
  have hh := headerField_toNat (w0Hdr 0 1 l f c 0) step 32 (by rw [hbase]; omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [hh, hbase, w0Hdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs']
  omega

private theorem chainRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (chainRequest.res.toState s) (0x2000 + 8 * i.val)
      (![chainHeader s, s.getMem 0x2008, s.getReg .x14, s.getReg .x15,
        s.getMem 0x2020, s.getMem 0x2028, s.getMem 0x2030, s.getMem 0x2038] i) := by
  fin_cases i <;> simp [MemWord, chainHeader, chainRequest.res, memEval, Addr.eval, E.eval, BinOp.eval]

theorem chainRequest_hash (h : Hash) (s : MachineState) (l f c : Nat) (tree : Word)
    (h₅ : s.getReg .x5 = 0) (hstep : s.getReg .x4 < 65536#64)
    (hhead : s.getReg .x28 = w0Hdr 0 1 l f c 0) (htree : s.getMem 0x2008 = tree)
    (hz₀ : s.getMem 0x2020 = 0) (hz₁ : s.getMem 0x2028 = 0)
    (hz₂ : s.getMem 0x2030 = 0) (hz₃ : s.getMem 0x2038 = 0) :
    let q := reqWotsChain l f c (s.getReg .x4).toNat tree (s.getReg .x14, s.getReg .x15)
    Segment h (chainRequest.res.toState s) (writeHash (chainRequest.res.toState s) (h q))
      ⟨1, 130, 1, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall chainRequest s trivial rfl) h₅
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hh := chainRequest_words s i
    have hh₀ : chainHeader s = w0Hdr 0 1 l f c (s.getReg .x4).toNat := by
      rw [chainHeader, hhead, wotsHeader_step l f c _ hstep]
    rw [hh₀, htree, hz₀, hz₁, hz₂, hz₃] at hh
    exact hh

shrincs_block grindDecide := symRun {} [0x2d600313#32, 0x006b8e63#32] 0x13cc 2
shrincs_block grindAdvance := symRun {} [0x001b0b13#32, 0x00010337#32, 0xf66b68e3#32] 0x13d4 3

private theorem grindDecide_code :
    CodeAt Images.signImage 0x13cc [0x2d600313#32, 0x006b8e63#32] := by
  unfold CodeAt
  decide +kernel

private theorem grindAdvance_code :
    CodeAt Images.signImage 0x13d4 [0x001b0b13#32, 0x00010337#32, 0xf66b68e3#32] := by
  unfold CodeAt
  decide +kernel

theorem grindDecide_steps {s : MachineState} (hp : s.pc = 0x13cc) :
    Steps Images.signImage s 2 2 (grindDecide.res.toState s) :=
  symRun_sound grindDecide grindDecide_code s hp trivial

theorem grindAdvance_steps {s : MachineState} (hp : s.pc = 0x13d4) :
    Steps Images.signImage s 3 3 (grindAdvance.res.toState s) :=
  symRun_sound grindAdvance grindAdvance_code s hp trivial

theorem grindDecide_pc (s : MachineState) :
    (grindDecide.res.toState s).pc = if s.getReg .x23 = 726#64 then 0x13ec else 0x13d4 := by
  simp [grindDecide.res, E.eval, CmpOp.eval]

theorem grindAdvance_pc (s : MachineState) :
    (grindAdvance.res.toState s).pc =
      if s.getReg .x22 + 1#64 < 65536#64 then 0x134c#64 else 0x13e0#64 := by
  change (if BitVec.ult (s.getReg .x22 + 1#64) 65536#64 then _ else _) = _
  simp only [BitVec.ult_iff_lt, E.eval]

def grindPostHash (s : MachineState) : MachineState :=
  grindDecide.res.toState (grindSumLoop.res.toState (grindSumSetup.res.toState s))

theorem grindPostHash_steps {s : MachineState} (hp : s.pc = 0x137c)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 94 94 (grindPostHash s) := by
  let a := grindSumSetup.res.toState s
  let b := grindSumLoop.res.toState a
  have hh₁ : Steps Images.signImage s 9 9 a := grindSumSetup_steps hp h₈ h₉
  have hh₂ : Steps Images.signImage a 83 83 b :=
    grindSumLoop_steps (by rfl) (by rfl) (by rfl) (by rfl)
  have hh₃ : Steps Images.signImage b 2 2 (grindPostHash s) := grindDecide_steps (by rfl)
  exact (hh₁.trans hh₂).trans hh₃

private theorem digitSum_bound (lo hi : Word) : Digits.digitSum lo hi ≤ 1451 := by
  unfold Digits.digitSum
  rw [← Digits.sum_digitMax]
  exact Finset.sum_le_sum (fun i _ => Digits.extractDigit_le_max lo hi i)

theorem grindPostHash_pc (s : MachineState) :
    (grindPostHash s).pc =
      if Digits.digitSum (s.getMem 0x2200#64) (s.getMem 0x2208#64) = Digits.TARGET_SUM
      then 0x13ec else 0x13d4 := by
  rw [grindPostHash, grindDecide_pc, grindSum_exact]
  have hsum := digitSum_bound (s.getMem 0x2200#64) (s.getMem 0x2208#64)
  have hh : BitVec.ofNat 64 (Digits.digitSum (s.getMem 0x2200#64) (s.getMem 0x2208#64)) = 726#64 ↔
      Digits.digitSum (s.getMem 0x2200#64) (s.getMem 0x2208#64) = Digits.TARGET_SUM := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  simp only [hh]

theorem grindPostHash_digest (s : MachineState) :
    ((grindPostHash s).getReg .x26, (grindPostHash s).getReg .x27) =
      (s.getMem 0x2200, s.getMem 0x2208) := rfl

theorem grindPostHash_mem (s : MachineState) (a : Word) :
    (grindPostHash s).getMem a = s.getMem a := rfl

/-- The state invariant at the head of the grind loop. -/
structure GrindReady (s : MachineState) (tree : Word) (child : Node) : Prop where
  pc : s.pc = 0x134c
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = 0x2000
  x9 : s.getReg .x9 = 0x2200
  layerBound : s.getReg .x19 < 256#64
  leafBound : s.getReg .x21 < 256#64
  counterBound : s.getReg .x22 < 65536#64
  treeWord : s.getMem 0x2008 = tree
  childWords : MemNode s 0x2010 child
  zero0 : s.getMem 0x2020 = 0
  zero1 : s.getMem 0x2028 = 0
  zero2 : s.getMem 0x2030 = 0
  zero3 : s.getMem 0x2038 = 0

def grindTrialState (h : Hash) (s : MachineState) (tree : Word) (child : Node) : MachineState :=
  let query := reqWotsGrind (s.getReg .x19).toNat (s.getReg .x21).toNat (s.getReg .x22).toNat tree child
  grindPostHash (writeHash (grindRequest.res.toState s) (h query))

/-- One complete trial, including the branch that either accepts the digit sum or
proceeds to the counter increment. -/
theorem grindTrial (h : Hash) (s : MachineState) (tree : Word) (child : Node)
    (ready : GrindReady s tree child) :
    let query := reqWotsGrind (s.getReg .x19).toNat (s.getReg .x21).toNat (s.getReg .x22).toNat tree child
    let digest := loNode (h query)
    let t := grindTrialState h s tree child
    Segment h s t ⟨106, 235, 1, 1⟩ ∧
    t.pc = (if Digits.digitSum digest.1 digest.2 = Digits.TARGET_SUM then 0x13ec else 0x13d4) ∧
    (t.getReg .x26, t.getReg .x27) = digest := by
  dsimp only
  let a := grindRequest.res.toState s
  let q := reqWotsGrind (s.getReg .x19).toNat (s.getReg .x21).toNat (s.getReg .x22).toNat tree child
  let b := writeHash a (h q)
  have h₁ : Segment h s a ⟨11, 11, 0, 0⟩ :=
    Segment.ordinary h (grindRequest_steps ready.pc ready.x8 ready.x9)
  have h₂ : Segment h a b ⟨1, 130, 1, 1⟩ :=
    grindRequest_hash h s tree child ready.x5 ready.layerBound ready.leafBound ready.counterBound
      ready.treeWord ready.childWords ready.zero0 ready.zero1 ready.zero2 ready.zero3
  have h₃ : Segment h b (grindPostHash b) ⟨94, 94, 0, 0⟩ :=
    Segment.ordinary h (grindPostHash_steps (by rfl) (by rfl) (by rfl))
  have h₁₂ : a.getReg .x12 = 0x2200#64 := rfl
  have hmem₀ : b.getMem 0x2200#64 = (h q).extractLsb' 0 64 := by
    unfold b
    rw [writeHash_getMem, h₁₂]
    rfl
  have hmem₁ : b.getMem 0x2208#64 = (h q).extractLsb' 64 64 := by
    unfold b
    rw [writeHash_getMem, h₁₂]
    rfl
  refine ⟨(h₁.trans h₂).trans h₃, ?_, ?_⟩
  · change (grindPostHash b).pc = _
    rw [grindPostHash_pc, hmem₀, hmem₁]
    rfl
  · change ((grindPostHash b).getReg .x26, (grindPostHash b).getReg .x27) = _
    rw [grindPostHash_digest]
    change (b.getMem 0x2200#64, b.getMem 0x2208#64) = _
    rw [hmem₀, hmem₁]
    rfl

theorem grindTrialState_frame (h : Hash) (s : MachineState) (tree : Word) (child : Node)
    (addr : Word) (ha : 0x2008#64 ≤ addr) (hb : addr ≤ 0x2038#64) :
    (grindTrialState h s tree child).getMem addr = s.getMem addr := by
  unfold grindTrialState
  rw [grindPostHash_mem, writeHash_getMem]
  have h₁₂ : (grindRequest.res.toState s).getReg .x12 = 0x2200#64 := rfl
  rw [h₁₂]
  have hn₀ : addr ≠ 0x2200#64 := by
    apply word_ne_of_toNat_lt
    have hbound : addr.toNat ≤ 8248 := hb
    change addr.toNat < 8704
    omega
  have hn₁ : addr ≠ 0x2208#64 := by
    apply word_ne_of_toNat_lt
    have hbound : addr.toNat ≤ 8248 := hb
    change addr.toNat < 8712
    omega
  have hn₂ : addr ≠ 0x2210#64 := by
    apply word_ne_of_toNat_lt
    have hbound : addr.toNat ≤ 8248 := hb
    change addr.toNat < 8720
    omega
  have hn₃ : addr ≠ 0x2218#64 := by
    apply word_ne_of_toNat_lt
    have hbound : addr.toNat ≤ 8248 := hb
    change addr.toNat < 8728
    omega
  have hn₄ : addr ≠ 0x2000#64 := by
    apply word_ne_of_toNat_gt
    have hbound : addr.toNat ≥ 8200 := ha
    change 8192 < addr.toNat
    omega
  have hframe : (grindRequest.res.toState s).getMem addr = s.getMem addr := by
    change (if addr = 0x2000#64 then _ else _) = _
    rw [if_neg hn₄]
    rfl
  simp only [show (0x2200#64 : Word) + 24 = 0x2218#64 by decide,
    show (0x2200#64 : Word) + 16 = 0x2210#64 by decide,
    show (0x2200#64 : Word) + 8 = 0x2208#64 by decide, hn₀, hn₁, hn₂, hn₃, if_false, hframe]

theorem grindTrialState_counter (h : Hash) (s : MachineState) (tree : Word) (child : Node) :
    (grindTrialState h s tree child).getReg .x22 = s.getReg .x22 := rfl

theorem grindAdvance_counter (s : MachineState) :
    (grindAdvance.res.toState s).getReg .x22 = s.getReg .x22 + 1#64 := rfl

theorem grindAdvance_mem (s : MachineState) (addr : Word) :
    (grindAdvance.res.toState s).getMem addr = s.getMem addr := rfl

def grindNextState (h : Hash) (s : MachineState) (tree : Word) (child : Node) : MachineState :=
  grindAdvance.res.toState (grindTrialState h s tree child)

theorem grindNextState_counter (h : Hash) (s : MachineState) (tree : Word) (child : Node) :
    (grindNextState h s tree child).getReg .x22 = s.getReg .x22 + 1#64 := rfl

theorem grindNextState_layer (h : Hash) (s : MachineState) (tree : Word) (child : Node) :
    (grindNextState h s tree child).getReg .x19 = s.getReg .x19 := rfl

theorem grindNextState_leaf (h : Hash) (s : MachineState) (tree : Word) (child : Node) :
    (grindNextState h s tree child).getReg .x21 = s.getReg .x21 := rfl

theorem grindNextState_ready (h : Hash) (s : MachineState) (tree : Word) (child : Node)
    (ready : GrindReady s tree child) (hn : s.getReg .x22 + 1#64 < 65536#64) :
    GrindReady (grindNextState h s tree child) tree child := by
  let t := grindNextState h s tree child
  have hpc : t.pc = 0x134c := by
    change (grindAdvance.res.toState (grindTrialState h s tree child)).pc = _
    rw [grindAdvance_pc, grindTrialState_counter]
    simp [hn]
  have hw (addr : Word) (h₁ : 0x2008#64 ≤ addr) (h₂ : addr ≤ 0x2038#64) :
      t.getMem addr = s.getMem addr := by
    change (grindAdvance.res.toState _).getMem addr = _
    rw [grindAdvance_mem, grindTrialState_frame h s tree child addr h₁ h₂]
  refine ⟨hpc, ready.x5, rfl, rfl, ready.layerBound, ready.leafBound, hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw 0x2008 (by decide) (by decide)]
    exact ready.treeWord
  · obtain ⟨h₁, h₂⟩ := ready.childWords
    constructor
    · change t.getMem 0x2010 = _
      rw [hw 0x2010 (by decide) (by decide)]
      exact h₁
    · change t.getMem 0x2018 = _
      rw [hw 0x2018 (by decide) (by decide)]
      exact h₂
  · rw [hw 0x2020 (by decide) (by decide)]
    exact ready.zero0
  · rw [hw 0x2028 (by decide) (by decide)]
    exact ready.zero1
  · rw [hw 0x2030 (by decide) (by decide)]
    exact ready.zero2
  · rw [hw 0x2038 (by decide) (by decide)]
    exact ready.zero3

theorem grindTrial_miss (h : Hash) (s : MachineState) (tree : Word) (child : Node)
    (ready : GrindReady s tree child)
    (hmiss : let query := reqWotsGrind (s.getReg .x19).toNat (s.getReg .x21).toNat
                  (s.getReg .x22).toNat tree child
             let digest := loNode (h query)
             Digits.digitSum digest.1 digest.2 ≠ Digits.TARGET_SUM) :
    Segment h s (grindNextState h s tree child) ⟨109, 238, 1, 1⟩ := by
  have hh := grindTrial h s tree child ready
  dsimp only at hmiss hh
  have hp := hh.2.1
  rw [if_neg hmiss] at hp
  exact hh.1.trans (Segment.ordinary h (grindAdvance_steps hp))

def grindCost (misses : Nat) (found : Bool) : Cost :=
  if found then ⟨109 * misses + 106, 238 * misses + 235, misses + 1, misses + 1⟩
  else ⟨109 * misses, 238 * misses, misses, misses⟩

private theorem grindCost_succ (m : Nat) (found : Bool) :
    (⟨109, 238, 1, 1⟩ : Cost).add (grindCost m found) = grindCost (m + 1) found := by
  cases found <;> simp [grindCost, Cost.add, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm]

def GrindExit (t : MachineState) (ctr fuel misses : Nat) : Option (BitVec 16 × Node) → Prop
  | none => t.pc = 0x13e0 ∧ misses = fuel
  | some (c, digest) => t.pc = 0x13ec ∧ t.getReg .x22 = BitVec.ofNat 64 c.toNat ∧
      (t.getReg .x26, t.getReg .x27) = digest ∧ c.toNat = ctr + misses ∧ misses < fuel

private theorem nextCounter_toNat (s : MachineState) (h : s.getReg .x22 < 65536#64) :
    (s.getReg .x22 + 1#64).toNat = (s.getReg .x22).toNat + 1 := by
  have hh : (s.getReg .x22).toNat < 65536 := h
  rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

/-- Registers and memory that survive every trial of the counter search. -/
structure GrindStable (s t : MachineState) : Prop where
  x5 : t.getReg .x5 = s.getReg .x5
  x18 : t.getReg .x18 = s.getReg .x18
  x19 : t.getReg .x19 = s.getReg .x19
  x20 : t.getReg .x20 = s.getReg .x20
  x21 : t.getReg .x21 = s.getReg .x21
  x25 : t.getReg .x25 = s.getReg .x25
  x8 : t.getReg .x8 = 0x2000
  x9 : t.getReg .x9 = 0x2200
  frame : Frame s t (fun a => 0x2000 ≤ a ∧ a < 0x2220)

theorem GrindStable.trans {s t u : MachineState} (h : GrindStable s t) (h' : GrindStable t u) :
    GrindStable s u :=
  ⟨h'.x5.trans h.x5, h'.x18.trans h.x18, h'.x19.trans h.x19, h'.x20.trans h.x20,
    h'.x21.trans h.x21, h'.x25.trans h.x25, h'.x8, h'.x9, h.frame.trans h'.frame⟩

private theorem grindTrial_stable (h : Hash) (s : MachineState) (tree : Word) (child : Node) :
    GrindStable s (grindTrialState h s tree child) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro a ha hout
  let q := reqWotsGrind (s.getReg .x19).toNat (s.getReg .x21).toNat (s.getReg .x22).toNat tree child
  let t := grindRequest.res.toState s
  change (grindPostHash (writeHash t (h q))).getMem _ = _
  rw [grindPostHash_mem, writeHash_getMem, show t.getReg .x12 = 0x2200 by rfl]
  change (if BitVec.ofNat 64 a = BitVec.ofNat 64 0x2218 then _ else
    if BitVec.ofNat 64 a = BitVec.ofNat 64 0x2210 then _ else
    if BitVec.ofNat 64 a = BitVec.ofNat 64 0x2208 then _ else
    if BitVec.ofNat 64 a = BitVec.ofNat 64 0x2200 then _ else _) = _
  have hn (i : Nat) (hi : 0x2000 ≤ i ∧ i < 0x2220) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 i :=
    word_neNat ha (by omega) (by omega)
  rw [if_neg (hn 0x2218 (by decide)), if_neg (hn 0x2210 (by decide)),
    if_neg (hn 0x2208 (by decide)), if_neg (hn 0x2200 (by decide))]
  change (if BitVec.ofNat 64 a = BitVec.ofNat 64 0x2000 then _ else _) = _
  rw [if_neg (hn 0x2000 (by decide))]
  rfl

private theorem grindAdvance_stable (s : MachineState)
    (h8 : s.getReg .x8 = 0x2000) (h9 : s.getReg .x9 = 0x2200) :
    GrindStable s (grindAdvance.res.toState s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, h8, h9, fun a _ _ => grindAdvance_mem s (BitVec.ofNat 64 a)⟩

private theorem grindNext_stable (h : Hash) (s : MachineState) (tree : Word) (child : Node) :
    GrindStable s (grindNextState h s tree child) := by
  have hh := grindTrial_stable h s tree child
  exact hh.trans (grindAdvance_stable _ hh.x8 hh.x9)

private theorem grindLoop_hit (h : Hash) (s : MachineState) (tree : Word) (child : Node)
    (ready : GrindReady s tree child) (n : Nat) :
    let ctr := (s.getReg .x22).toNat
    let digest := loNode (h (reqWotsGrind (s.getReg .x19).toNat (s.getReg .x21).toNat ctr tree child))
    Digits.digitSum digest.1 digest.2 = Digits.TARGET_SUM →
    ∃ t m, Segment h s t (grindCost m true) ∧
      GrindExit t ctr (n + 1) m (some (BitVec.ofNat 16 ctr, digest)) ∧ GrindStable s t := by
  dsimp only
  intro hhit
  obtain ⟨hstep, hpc, hd⟩ := grindTrial h s tree child ready
  have hctr : (s.getReg .x22).toNat < 65536 := ready.counterBound
  have hc : (BitVec.ofNat 16 (s.getReg .x22).toNat).toNat = (s.getReg .x22).toNat :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hctr)
  rw [if_pos hhit] at hpc
  refine ⟨grindTrialState h s tree child, 0, hstep, ⟨hpc, ?_, hd, ?_, by omega⟩, grindTrial_stable h s tree child⟩
  · rw [grindTrialState_counter, hc]
    rw [BitVec.ofNat_toNat, setWidth_word]
  · rw [hc, Nat.add_zero]

set_option linter.constructorNameAsVariable false in
/-- The scan agrees with the functional counter search. Each rejected attempt contributes one
hash call and one compression and the first accepted attempt exits without incrementing. -/
theorem grindLoop_stable (h : Hash) (tree : Word) (child : Node)
    (n : Nat) (s : MachineState) (ready : GrindReady s tree child)
    (limit : (s.getReg .x22).toNat + (n + 1) = 65536) :
    let ctr := (s.getReg .x22).toNat
    let result := Spec.grindCtrAux h (s.getReg .x19).toNat (s.getReg .x21).toNat tree child ctr (n + 1)
    ∃ t m, Segment h s t (grindCost m result.isSome) ∧ GrindExit t ctr (n + 1) m result ∧ GrindStable s t := by
  induction n generalizing s with
  | zero =>
    dsimp only
    rw [Spec.grindCtrAux]
    split
    · rename_i hit
      exact grindLoop_hit h s tree child ready 0 hit
    · rename_i miss
      have hh := grindTrial_miss h s tree child ready miss
      have hn : ¬ (s.getReg .x22 + 1#64 < 65536#64) := by
        change ¬ (s.getReg .x22 + 1#64).toNat < 65536
        rw [nextCounter_toNat s ready.counterBound]
        omega
      refine ⟨grindNextState h s tree child, 1, hh, ⟨?_, rfl⟩, grindNext_stable h s tree child⟩
      change (grindAdvance.res.toState (grindTrialState h s tree child)).pc = _
      rw [grindAdvance_pc, grindTrialState_counter, if_neg hn]
      rfl
  | succ n ih =>
    dsimp only
    rw [Spec.grindCtrAux]
    split
    · rename_i hit
      exact grindLoop_hit h s tree child ready (n + 1) hit
    · rename_i miss
      let a := grindNextState h s tree child
      have hc : (a.getReg .x22).toNat = (s.getReg .x22).toNat + 1 := by
        rw [grindNextState_counter, nextCounter_toNat s ready.counterBound]
      have hnext : s.getReg .x22 + 1#64 < 65536#64 := by
        change (s.getReg .x22 + 1#64).toNat < 65536
        rw [nextCounter_toNat s ready.counterBound]
        omega
      have hready : GrindReady a tree child := grindNextState_ready h s tree child ready hnext
      obtain ⟨t, m, hs, he, hstab⟩ := ih a hready (by omega)
      have hl := grindNextState_layer h s tree child
      have hf := grindNextState_leaf h s tree child
      change a.getReg .x19 = _ at hl
      change a.getReg .x21 = _ at hf
      rw [hl, hf, hc] at hs he
      refine ⟨t, m + 1, ?_, ?_, (grindNext_stable h s tree child).trans hstab⟩
      · rw [← grindCost_succ]
        exact (grindTrial_miss h s tree child ready miss).trans hs
      · generalize hr :
          Spec.grindCtrAux h (s.getReg .x19).toNat (s.getReg .x21).toNat tree child
            ((s.getReg .x22).toNat + 1) (n + 1) = r at he ⊢
        cases r with
        | none =>
          exact ⟨he.1, by have := he.2; omega⟩
        | some res =>
          obtain ⟨c, d⟩ := res
          exact ⟨he.1, he.2.1, he.2.2.1, by have := he.2.2.2.1; omega, by have := he.2.2.2.2; omega⟩

private theorem grindLoop_hit_simple (h : Hash) (s : MachineState) (tree : Word) (child : Node)
    (ready : GrindReady s tree child) (n : Nat) :
    let ctr := (s.getReg .x22).toNat
    let digest := loNode (h (reqWotsGrind (s.getReg .x19).toNat (s.getReg .x21).toNat ctr tree child))
    Digits.digitSum digest.1 digest.2 = Digits.TARGET_SUM →
    ∃ t m, Segment h s t (grindCost m true) ∧
      GrindExit t ctr (n + 1) m (some (BitVec.ofNat 16 ctr, digest)) := by
  dsimp only
  intro hhit
  obtain ⟨hstep, hpc, hd⟩ := grindTrial h s tree child ready
  have hctr : (s.getReg .x22).toNat < 65536 := ready.counterBound
  have hc : (BitVec.ofNat 16 (s.getReg .x22).toNat).toNat = (s.getReg .x22).toNat :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hctr)
  rw [if_pos hhit] at hpc
  refine ⟨grindTrialState h s tree child, 0, hstep, hpc, ?_, hd, ?_, by omega⟩
  · rw [grindTrialState_counter, hc]
    rw [BitVec.ofNat_toNat, setWidth_word]
  · rw [hc, Nat.add_zero]

set_option linter.constructorNameAsVariable false in
/-- The scan agrees with the functional counter search. Each rejected attempt contributes one
hash call and one compression and the first accepted attempt exits without incrementing. -/
theorem grindLoop (h : Hash) (tree : Word) (child : Node)
    (n : Nat) (s : MachineState) (ready : GrindReady s tree child)
    (limit : (s.getReg .x22).toNat + (n + 1) = 65536) :
    let ctr := (s.getReg .x22).toNat
    let result := Spec.grindCtrAux h (s.getReg .x19).toNat (s.getReg .x21).toNat tree child ctr (n + 1)
    ∃ t m, Segment h s t (grindCost m result.isSome) ∧ GrindExit t ctr (n + 1) m result := by
  induction n generalizing s with
  | zero =>
    dsimp only
    rw [Spec.grindCtrAux]
    split
    · rename_i hit
      exact grindLoop_hit_simple h s tree child ready 0 hit
    · rename_i miss
      have hh := grindTrial_miss h s tree child ready miss
      have hn : ¬ (s.getReg .x22 + 1#64 < 65536#64) := by
        change ¬ (s.getReg .x22 + 1#64).toNat < 65536
        rw [nextCounter_toNat s ready.counterBound]
        omega
      refine ⟨grindNextState h s tree child, 1, hh, ?_, rfl⟩
      change (grindAdvance.res.toState (grindTrialState h s tree child)).pc = _
      rw [grindAdvance_pc, grindTrialState_counter, if_neg hn]
      rfl
  | succ n ih =>
    dsimp only
    rw [Spec.grindCtrAux]
    split
    · rename_i hit
      exact grindLoop_hit_simple h s tree child ready (n + 1) hit
    · rename_i miss
      let a := grindNextState h s tree child
      have hc : (a.getReg .x22).toNat = (s.getReg .x22).toNat + 1 := by
        rw [grindNextState_counter, nextCounter_toNat s ready.counterBound]
      have hnext : s.getReg .x22 + 1#64 < 65536#64 := by
        change (s.getReg .x22 + 1#64).toNat < 65536
        rw [nextCounter_toNat s ready.counterBound]
        omega
      have hready : GrindReady a tree child := grindNextState_ready h s tree child ready hnext
      obtain ⟨t, m, hs, he⟩ := ih a hready (by omega)
      have hl := grindNextState_layer h s tree child
      have hf := grindNextState_leaf h s tree child
      change a.getReg .x19 = _ at hl
      change a.getReg .x21 = _ at hf
      rw [hl, hf, hc] at hs he
      refine ⟨t, m + 1, ?_, ?_⟩
      · rw [← grindCost_succ]
        exact (grindTrial_miss h s tree child ready miss).trans hs
      · generalize hr :
          Spec.grindCtrAux h (s.getReg .x19).toNat (s.getReg .x21).toNat tree child
            ((s.getReg .x22).toNat + 1) (n + 1) = r at he ⊢
        cases r with
        | none =>
          exact ⟨he.1, by have := he.2; omega⟩
        | some res =>
          obtain ⟨c, d⟩ := res
          exact ⟨he.1, he.2.1, he.2.2.1, by have := he.2.2.2.1; omega, by have := he.2.2.2.2; omega⟩

def grindCount (fuel : Nat) : Option (BitVec 16 × Node) → Nat
  | none => fuel
  | some (ctr, _) => ctr.toNat + 1

theorem grindExit_cost {t : MachineState} {fuel m : Nat} {r : Option (BitVec 16 × Node)}
    (he : GrindExit t 0 fuel m r) :
    let c := grindCost m r.isSome
    let count := grindCount fuel r
    c.calls = count ∧ c.blocks = count ∧ c.steps ≤ 109 * count ∧ c.cycles ≤ 238 * count := by
  cases r with
  | none => simp [grindCount, grindCost, he.2]
  | some d =>
    obtain ⟨ctr, digest⟩ := d
    have hm : ctr.toNat = m := by simpa only [Nat.zero_add] using he.2.2.2.1
    simp [grindCount, grindCost, hm]
    omega

theorem grindStepsF_eq (h : Hash) (l f : Nat) (tree : Word) (child : Node) :
    Spec.grindStepsF h l f tree child = grindCount 65536 (Spec.grindCtrF h l f tree child) := by
  unfold Spec.grindStepsF
  generalize Spec.grindCtrF h l f tree child = r
  cases r <;> rfl

theorem grindSetup_steps {s : MachineState} (hpc : s.pc = 0x131c)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 12 12 (grindSetup.res.toState s) :=
  hashBasesSteps grindSetup hpc h₈ h₉ trivial

theorem grindSetup_ready {s : MachineState} {child : Node}
    (h₅ : s.getReg .x5 = 0) (hl : s.getReg .x19 < 256#64)
    (hm : MemNode s 0x2240 child) :
    GrindReady (grindSetup.res.toState s) (s.getReg .x18 >>> 8) child ∧
    (grindSetup.res.toState s).getReg .x22 = 0#64 ∧
    (grindSetup.res.toState s).getReg .x21 = s.getReg .x18 &&& 255#64 ∧
    (grindSetup.res.toState s).getReg .x19 = s.getReg .x19 := by
  have hf : s.getReg .x18 &&& 255#64 < 256#64 := by
    change (s.getReg .x18 &&& 255#64).toNat < 2^8
    rw [BitVec.toNat_and]
    exact Nat.and_lt_two_pow _ (by decide : (255#64).toNat < 2^8)
  exact ⟨⟨rfl, h₅, rfl, rfl, hl, hf, by change 0#64 < 65536#64; decide, rfl, hm, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

private abbrev rn (s : MachineState) (r : Reg) (n : Nat) := s.getReg r = BitVec.ofNat 64 n
private abbrev xmssScratch (a : Nat) := 0x2000 ≤ a ∧ a < 0x2460
private abbrev hashScratch (a : Nat) := 0x2000 ≤ a ∧ a < 0x2220
private abbrev slot (base a : Nat) := a = base ∨ a = base+8

private theorem slotAccess {a : Nat} (ha : a % 8 = 0) (hb : a+16 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true ∧
    accessValid (BitVec.ofNat 64 (a+8)) 8 = true :=
  ⟨word_access (by omega) ha, word_access (by omega) (by omega)⟩

private theorem hashAtFrame (s : MachineState) (ans : BitVec 256) (base : Nat)
    (hb : base + 32 < 2 ^ 64) (hr : s.getReg .x12 = BitVec.ofNat 64 base) :
    Frame s (writeHash s ans) (fun a => base ≤ a ∧ a < base+32) := by
  intro a ha hout
  rw [writeHash_getMem, hr]
  change (if BitVec.ofNat 64 a = BitVec.ofNat 64 base + BitVec.ofNat 64 24 then _ else
    if BitVec.ofNat 64 a = BitVec.ofNat 64 base + BitVec.ofNat 64 16 then _ else
    if BitVec.ofNat 64 a = BitVec.ofNat 64 base + BitVec.ofNat 64 8 then _ else
    if BitVec.ofNat 64 a = BitVec.ofNat 64 base then _ else _) = _
  have hn (i : Nat) (hi : i < 32) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (base+i) :=
    word_neNat ha (by omega) (by omega)
  rw [word_addNat, word_addNat, word_addNat, if_neg (hn 24 (by decide)), if_neg (hn 16 (by decide)),
    if_neg (hn 8 (by decide)), if_neg (show BitVec.ofNat 64 a ≠ BitVec.ofNat 64 base from hn 0 (by decide))]

private theorem recordAddr_eq (sig c : Nat) :
    BitVec.ofNat 64 sig + (BitVec.ofNat 64 c <<< (4 : Nat)) = BitVec.ofNat 64 (sig+16*c) := by
  rw [word_shiftNat, word_addNat, Nat.mul_comm c]
  rfl

private structure ChainEnv (s : MachineState) (l f c goal sig : Nat) (tree : Word)
    (digest : Node) (last : Nat) : Prop where
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = 0x2000
  x9 : s.getReg .x9 = 0x2200
  x18 : s.getReg .x18 = tree
  x19 : rn s .x19 l
  x20 : rn s .x20 sig
  x21 : rn s .x21 goal
  x22 : rn s .x22 f
  x25 : s.getReg .x25 = 0x10000
  x26 : s.getReg .x26 = digest.1
  x27 : s.getReg .x27 = digest.2
  x28 : s.getReg .x28 = w0Hdr 0 1 l f c 0
  x30 : rn s .x30 c
  x3 : rn s .x3 last
  treeWord : s.getMem 0x2008 = tree
  z0 : s.getMem 0x2020 = 0
  z1 : s.getMem 0x2028 = 0
  z2 : s.getMem 0x2030 = 0
  z3 : s.getMem 0x2038 = 0

private structure ChainHead (s : MachineState) (l f c goal sig j last recStep : Nat)
    (tree : Word) (digest node : Node) : Prop where
  env : ChainEnv s l f c goal sig tree digest last
  pc : s.pc = 0x1538
  step : rn s .x4 j
  recordReg : rn s .x1 recStep
  lo : s.getReg .x14 = node.1
  hi : s.getReg .x15 = node.2

shrincs_block chainCheckRecord := symRun {} (signSlice 0x1538 1) 0x1538 1
shrincs_block chainSave := pathRun {} Images.signImage 0x154c 5 0x153c SymState.init
shrincs_block chainCheckMax := symRun {} (signSlice 0x154c 1) 0x154c 1

private def recordNodeState (s : MachineState) (j r : Nat) : MachineState :=
  let t := chainCheckRecord.res.toState s
  chainCheckMax.res.toState (if j = r then chainSave.res.toState t else t)

private theorem recordNode_reg (s : MachineState) (j r : Nat) (reg : Reg) (hr : reg ≠ .x6) :
    (recordNodeState s j r).getReg reg = s.getReg reg := by
  unfold recordNodeState
  split <;> cases reg <;> first | rfl | exact False.elim (hr rfl)

private theorem recordNode_mem (s : MachineState) (j r sig c : Nat)
    (hs : rn s .x20 sig) (hc : rn s .x30 c) (a : Word) :
    (recordNodeState s j r).getMem a =
      if j = r then
        if a = BitVec.ofNat 64 (sig+16*c+8) then s.getReg .x15
        else if a = BitVec.ofNat 64 (sig+16*c) then s.getReg .x14 else s.getMem a
      else s.getMem a := by
  have addr₀ : s.getReg .x20 + (s.getReg .x30 <<< (4 : Nat)) = BitVec.ofNat 64 (sig+16*c) := by
    rw [hs, hc, recordAddr_eq]
  have addr₁ : s.getReg .x20 + (s.getReg .x30 <<< (4 : Nat)) + 8#64 =
      BitVec.ofNat 64 (sig+16*c+8) := by rw [addr₀]; exact word_addNat _ _
  unfold recordNodeState
  by_cases he : j = r
  · simp only [if_pos he]
    change (if a = s.getReg .x20 + (s.getReg .x30 <<< (4 : Nat)) + 8#64 then s.getReg .x15
      else if a = s.getReg .x20 + (s.getReg .x30 <<< (4 : Nat)) + 0#64 then s.getReg .x14
      else s.getMem a) = _
    rw [BitVec.add_zero, addr₁, addr₀]
  · simp only [if_neg he]
    rfl

private theorem recordNode (h : Hash) (s : MachineState) (l f c goal sig j last r : Nat)
    (tree : Word) (digest node : Node) (head : ChainHead s l f c goal sig j last r tree digest node)
    (hj : j ≤ 127) (hlast : last ≤ 127) (hr : r ≤ 255)
    (ha : sig % 8 = 0) (hb : sig+16*c+16 ≤ 0x2000) :
    let t := recordNodeState s j r
    ∃ cost, Segment h s t cost ∧ cost.Fits 6 6 0 0 ∧
      t.pc = (if j < last then 0x1550#64 else 0x1584#64) ∧
      ChainEnv t l f c goal sig tree digest last ∧ rn t .x4 j ∧ rn t .x1 r ∧
      t.getReg .x14 = node.1 ∧ t.getReg .x15 = node.2 ∧
      (j = r → MemNode t (sig+16*c) node) ∧
      Frame s t (fun a => j = r ∧ slot (sig+16*c) a) := by
  dsimp only
  let u := chainCheckRecord.res.toState s
  let v := if j = r then chainSave.res.toState u else u
  let t := recordNodeState s j r
  let a := sig+16*c
  have ha₀ : a < 2 ^ 64 := by dsimp [a]; omega
  have ha₁ : a+8 < 2 ^ 64 := by dsimp [a]; omega
  have hp₁ : u.pc = if j = r then 0x153c#64 else 0x154c#64 := by
    change (if s.getReg .x4 != s.getReg .x1 then E.eval s (.c 0x154c) else E.eval s (.c 0x153c)) = _
    rw [head.step, head.recordReg]
    by_cases he : j = r
    · subst r
      simp only [E.eval, bne_self_eq_false, Bool.false_eq_true, if_false, if_true]
      rfl
    · have hne := word_neNat (by omega : j < 2^64) (by omega : r < 2^64) he
      simp [E.eval, he, hne]
  have addr₀ : u.getReg .x20 + (u.getReg .x30 <<< (4 : Nat)) = BitVec.ofNat 64 a := by
    change s.getReg .x20 + (s.getReg .x30 <<< (4 : Nat)) = _
    rw [head.env.x20, head.env.x30, recordAddr_eq]
  have addr₁ : u.getReg .x20 + (u.getReg .x30 <<< (4 : Nat)) + 8#64 =
      BitVec.ofNat 64 (a+8) := by rw [addr₀]; exact word_addNat _ _
  have hfirst : Segment h s u ⟨1, 1, 0, 0⟩ :=
    Segment.ordinary h (symRun_sound chainCheckRecord
      (signSlice_code (by decide) (by decide) (by decide)) s head.pc trivial)
  have hexe : ∃ c, Segment h s t c ∧ c.Fits 6 6 0 0 := by
    by_cases he : j = r
    · rw [if_pos he] at hp₁
      have ob : chainSave.res.obligs u := by
        simp only [Result.obligs, chainSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          BitVec.add_zero, show (4#64).toNat % 64 = 4 by decide, addr₁, addr₀]
        obtain ⟨v₀, v₁⟩ := slotAccess (a := a) (by dsimp [a]; omega) (by unfold MEMORY_BYTES; dsimp [a]; omega)
        change accessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 8) 8 = true ∧ _
        rw [word_addNat]
        exact ⟨v₁, v₀⟩
      have hh := hfirst.trans (Segment.ordinary h (blockSteps chainSave hp₁ ob))
      have hret : Segment h (chainSave.res.toState u) _ ⟨1, 1, 0, 0⟩ :=
        Segment.ordinary h (symRun_sound chainCheckMax
          (signSlice_code (by decide) (by decide) (by decide)) _ (by rfl) trivial)
      refine ⟨⟨6, 6, 0, 0⟩, ?_, by decide⟩
      dsimp only [t, recordNodeState]
      rw [if_pos he]
      exact hh.trans hret
    · rw [if_neg he] at hp₁
      have hret : Segment h u _ ⟨1, 1, 0, 0⟩ :=
        Segment.ordinary h (symRun_sound chainCheckMax
          (signSlice_code (by decide) (by decide) (by decide)) _ hp₁ trivial)
      refine ⟨⟨2, 2, 0, 0⟩, ?_, by decide⟩
      dsimp only [t, recordNodeState]
      rw [if_neg he]
      exact hfirst.trans hret
  obtain ⟨cost, hs, hcost⟩ := hexe
  have hold (reg : Reg) (hne : reg ≠ .x6) : t.getReg reg = s.getReg reg := recordNode_reg s j r reg hne
  have hp : t.pc = if j < last then 0x1550#64 else 0x1584#64 := by
    have vr (reg : Reg) (hne : reg ≠ .x6) : v.getReg reg = s.getReg reg := by
      have eq : t.getReg reg = v.getReg reg := by cases reg <;> rfl
      exact eq.symm.trans (hold reg hne)
    change (if !BitVec.ult (v.getReg .x4) (v.getReg .x3) then E.eval v (.c 0x1584)
        else E.eval v (.c 0x1550)) = _
    rw [vr .x4 (by decide), vr .x3 (by decide), head.step, head.env.x3]
    have hlt : (BitVec.ofNat 64 j).ult (BitVec.ofNat 64 last) = true ↔ j < last :=
      BitVec.ult_iff_lt.trans (word_ltNat (by omega) (by omega))
    cases he : (BitVec.ofNat 64 j).ult (BitVec.ofNat 64 last)
    · have hnot : ¬ j < last := by rw [← hlt, he]; decide
      simp only [E.eval, Bool.not_false, if_true, if_neg hnot]
      rfl
    · have hyes := hlt.mp he
      simp only [E.eval, Bool.not_true, Bool.false_eq_true, if_false, if_pos hyes]
      rfl
  have fm : Frame s t (fun a' => j=r ∧ slot a a') := by
    intro addr haddr hn
    rw [recordNode_mem s j r sig c head.env.x20 head.env.x30]
    split
    · rename_i he
      rw [if_neg (word_neNat haddr ha₁ (fun hh => hn ⟨he, Or.inr hh⟩)),
        if_neg (word_neNat haddr ha₀ (fun hh => hn ⟨he, Or.inl hh⟩))]
    · rfl
  have keep (i : Nat) (hi : 0x2000 ≤ i ∧ i < 0x2040) :
      t.getMem (BitVec.ofNat 64 i) = s.getMem (BitVec.ofNat 64 i) :=
    fm i (by omega) (by dsimp only [slot, a]; omega)
  let env := head.env
  refine ⟨cost, hs, hcost, hp,
    ⟨(hold .x5 (by decide)).trans env.x5, (hold .x8 (by decide)).trans env.x8,
      (hold .x9 (by decide)).trans env.x9, (hold .x18 (by decide)).trans env.x18,
      (hold .x19 (by decide)).trans env.x19, (hold .x20 (by decide)).trans env.x20,
      (hold .x21 (by decide)).trans env.x21, (hold .x22 (by decide)).trans env.x22,
      (hold .x25 (by decide)).trans env.x25, (hold .x26 (by decide)).trans env.x26,
      (hold .x27 (by decide)).trans env.x27, (hold .x28 (by decide)).trans env.x28,
      (hold .x30 (by decide)).trans env.x30, (hold .x3 (by decide)).trans env.x3,
      (keep _ (by decide)).trans env.treeWord, (keep _ (by decide)).trans env.z0,
      (keep _ (by decide)).trans env.z1, (keep _ (by decide)).trans env.z2, (keep _ (by decide)).trans env.z3⟩,
    (hold .x4 (by decide)).trans head.step, (hold .x1 (by decide)).trans head.recordReg,
    (hold .x14 (by decide)).trans head.lo, (hold .x15 (by decide)).trans head.hi, ?_, fm⟩
  intro he
  constructor
  · change t.getMem (BitVec.ofNat 64 a) = _
    rw [recordNode_mem s j r sig c env.x20 env.x30, if_pos he, if_neg (word_neNat ha₀ ha₁ (by omega)), if_pos rfl]
    exact head.lo
  · change t.getMem (BitVec.ofNat 64 (a+8)) = _
    rw [recordNode_mem s j r sig c env.x20 env.x30, if_pos he, if_pos rfl]
    exact head.hi

private theorem chainHashStep (h : Hash) (s : MachineState) (l f c goal sig j last r : Nat)
    (tree : Word) (digest node : Node) (env : ChainEnv s l f c goal sig tree digest last)
    (hp : s.pc = 0x1550) (hj : rn s .x4 j) (hb : j ≤ 127)
    (hr : rn s .x1 r) (hlo : s.getReg .x14 = node.1) (hhi : s.getReg .x15 = node.2) :
    let out := h (reqWotsChain l f c j tree node)
    ∃ t, Segment h s t ⟨13, 142, 1, 1⟩ ∧
      ChainHead t l f c goal sig (j+1) last r tree digest (loNode out) ∧
      t.getReg .x23 = s.getReg .x23 ∧ t.getReg .x24 = s.getReg .x24 ∧
      t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x16 = s.getReg .x16 ∧ t.getReg .x17 = s.getReg .x17 ∧
      Frame s t hashScratch := by
  dsimp only
  let a := chainRequest.res.toState s
  let ans := h (reqWotsChain l f c j tree node)
  let b := writeHash a ans
  let t := chainReturn.res.toState b
  have hj' : (s.getReg .x4).toNat = j := by rw [hj, word_toNat_of_lt _ (by omega)]
  have hs := chainRequest_hash h s l f c tree env.x5 (by change (s.getReg .x4).toNat < 65536; omega)
    env.x28 env.treeWord env.z0 env.z1 env.z2 env.z3
  dsimp only at hs
  rw [hj', hlo, hhi, Prod.mk.eta] at hs
  have hw (i : Nat) (hi : 0x2008 ≤ i ∧ i < 0x2040) (hn₀ : i ≠ 0x2010) (hn₁ : i ≠ 0x2018) :
      t.getMem (BitVec.ofNat 64 i) = s.getMem (BitVec.ofNat 64 i) := by
    have wa : Frame s a (fun i => i = 0x2000 ∨ i = 0x2010 ∨ i = 0x2018) := by
      intro addr haddr hx
      apply Result.toState_getMem_frame
      intro v hv
      simp only [chainRequest.res, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> apply word_neNat haddr (by decide) <;> omega
    exact ((hashAtFrame a ans 0x2200 (by decide) rfl) i (by omega) (by omega)).trans
      (wa i (by omega) (by omega))
  have lo' : t.getReg .x14 = (loNode ans).1 := by
    change (writeHash a ans).getMem 0x2200 = _
    rw [writeHash_getMem, show a.getReg .x12 = 0x2200 by rfl]
    rfl
  have hi' : t.getReg .x15 = (loNode ans).2 := by
    change (writeHash a ans).getMem 0x2208 = _
    rw [writeHash_getMem, show a.getReg .x12 = 0x2200 by rfl]
    rfl
  have hidx : rn t .x4 (j+1) := by
    change s.getReg .x4 + BitVec.ofNat 64 1 = _
    rw [hj, word_addNat]
  refine ⟨t, ((Segment.ordinary h (chainRequest_steps hp env.x8 env.x9)).trans hs).trans
    (Segment.ordinary h (chainReturn_steps (by rfl) (by rfl) (by rfl))),
    ⟨⟨env.x5, rfl, rfl, env.x18, env.x19, env.x20, env.x21, env.x22, env.x25, env.x26, env.x27, env.x28,
      env.x30, env.x3, (hw _ (by decide) (by decide) (by decide)).trans env.treeWord,
      (hw _ (by decide) (by decide) (by decide)).trans env.z0,
      (hw _ (by decide) (by decide) (by decide)).trans env.z1,
      (hw _ (by decide) (by decide) (by decide)).trans env.z2,
      (hw _ (by decide) (by decide) (by decide)).trans env.z3⟩,
      rfl, hidx, hr, lo', hi'⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have ha : Frame s a hashScratch := by
    intro addr haddr hx
    apply Result.toState_getMem_frame
    intro v hv
    simp only [chainRequest.res, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> apply word_neNat haddr (by decide) <;> omega
  exact ha.trans ((hashAtFrame a ans 0x2200 (by decide) rfl).weaken (by intro a ha; omega))

private theorem chainLoop (h : Hash) (l f c goal sig r : Nat) (tree : Word) (digest : Node)
    (hr : r ≤ 255) (ha : sig % 8 = 0) (hsig : sig+16*c+16 ≤ 0x2000) :
    ∀ (remain j : Nat) (s : MachineState) (node : Node), j+remain ≤ 127 →
      ChainHead s l f c goal sig j (j+remain) r tree digest node →
    ∃ t cost, Segment h s t cost ∧ cost.Fits (19*remain+6) (148*remain+6) remain remain ∧
      t.pc = 0x1584 ∧ ChainEnv t l f c goal sig tree digest (j+remain) ∧
      (t.getReg .x14, t.getReg .x15) = Spec.wotsChainF h l f c tree node j remain ∧
      (j ≤ r ∧ r ≤ j+remain →
        MemNode t (sig+16*c) (Spec.wotsChainF h l f c tree node j (r-j))) ∧
      t.getReg .x23 = s.getReg .x23 ∧ t.getReg .x24 = s.getReg .x24 ∧
      t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x16 = s.getReg .x16 ∧
      t.getReg .x17 = s.getReg .x17 ∧
      Frame s t (fun a => hashScratch a ∨ (j ≤ r ∧ r ≤ j+remain) ∧ slot (sig+16*c) a) := by
  intro remain
  induction remain with
  | zero =>
    intro j s node hj ready
    obtain ⟨cost, hs, hc, hp, env, _, _, lo, hi, hsave, hf⟩ :=
      recordNode h s l f c goal sig j (j+0) r tree digest node ready (by omega) hj hr ha hsig
    have hpc : (recordNodeState s j r).pc = 0x1584 := by
      rw [hp, if_neg (by omega)]
      rfl
    refine ⟨_, cost, hs, hc, hpc, env, Prod.ext lo hi, ?_,
      recordNode_reg s j r .x23 (by decide), recordNode_reg s j r .x24 (by decide),
      recordNode_reg s j r .x31 (by decide), recordNode_reg s j r .x16 (by decide),
      recordNode_reg s j r .x17 (by decide), ?_⟩
    · intro he
      have hh : j = r := by omega
      have hzero : r-j = 0 := by omega
      rw [hzero]
      exact hsave hh
    · exact hf.weaken (by intro a hh; exact Or.inr ⟨by omega, hh.2⟩)
  | succ remain ih =>
    intro j s node hj ready
    let a := recordNodeState s j r
    obtain ⟨cost, hs, hc, hp, env, idx, rr, lo, hi, hsave, hf⟩ :=
      recordNode h s l f c goal sig j (j+(remain+1)) r tree digest node ready (by omega) hj hr ha hsig
    rw [if_pos (by omega)] at hp
    obtain ⟨b, hb, hB, h23, h24, h31, h16, h17, hbf⟩ :=
      chainHashStep h a l f c goal sig j (j+(remain+1)) r tree digest node env hp idx (by omega) rr lo hi
    let next := loNode (h (reqWotsChain l f c j tree node))
    have heq : j+(remain+1) = j+1+remain := by omega
    rw [heq] at hB
    obtain ⟨t, d, ht, hd, hpc, henv, hnode, hrec, ht23, ht24, ht31, ht16, ht17, htf⟩ :=
      ih (j+1) b next (by omega) hB
    rw [← heq] at henv
    refine ⟨t, _, (hs.trans hb).trans ht, ?_, hpc, henv, hnode, ?_,
      ht23.trans (h23.trans (recordNode_reg s j r .x23 (by decide))),
      ht24.trans (h24.trans (recordNode_reg s j r .x24 (by decide))),
      ht31.trans (h31.trans (recordNode_reg s j r .x31 (by decide))),
      ht16.trans (h16.trans (recordNode_reg s j r .x16 (by decide))),
      ht17.trans (h17.trans (recordNode_reg s j r .x17 (by decide))), ?_⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
      obtain ⟨g₁, g₂, g₃, g₄⟩ := hd
      exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
        by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩
    · intro he
      by_cases her : j = r
      · have hbmem := hbf.node (by omega) (by omega) (by omega) (hsave her)
        have hmem := htf.node (by omega) (by omega) (by omega) hbmem
        rw [show r-j = 0 by omega]
        exact hmem
      · have hm := hrec (by omega : j+1 ≤ r ∧ r ≤ j+1+remain)
        rw [show r-j = (r-(j+1))+1 by omega, Spec.wotsChainF]
        exact hm
    · refine (hf.weaken ?_).trans ((hbf.weaken (fun _ hw => Or.inl hw)).trans (htf.weaken ?_))
      · intro addr ha
        exact Or.inr ⟨by omega, ha.2⟩
      · intro addr ha
        rcases ha with hx | ⟨hi, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨by omega, hx⟩

private def withRegLit (st : SymState) (r : Reg) (n : Nat) : SymState :=
  { st with regs := st.regs.set r (.c (BitVec.ofNat 64 n)) }

private theorem withChainLit_state (s : MachineState) (pc : Word) (c : Nat)
    (h8 : s.getReg .x8 = 0x2000) (h9 : s.getReg .x9 = 0x2200) (hc : rn s .x30 c) :
    (withRegLit hashBases .x30 c).toState s pc = s.setPC pc := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact h8.symm | exact h9.symm | exact hc.symm

private theorem withHalfLit_state (s : MachineState) (pc : Word) (b : Nat)
    (hb : rn s .x24 b) :
    (withRegLit SymState.init .x24 b).toState s pc = s.setPC pc := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hb.symm

shrincs_block wotsHalf0 := pathRun {} Images.signImage 0x1488 4 0x1474 (withRegLit SymState.init .x24 0)
shrincs_block wotsHalf1 := pathRun {} Images.signImage 0x1488 6 0x1474 (withRegLit SymState.init .x24 1)
shrincs_block wotsTargetBranch := symRun {} (signSlice 0x1488 2) 0x1488 2

shrincs_block wotsDigit0Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 0)
shrincs_block wotsDigit0Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 0)
shrincs_block wotsDigit1Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 1)
shrincs_block wotsDigit1Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 1)
shrincs_block wotsDigit2Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 2)
shrincs_block wotsDigit2Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 2)
shrincs_block wotsDigit3Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 3)
shrincs_block wotsDigit3Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 3)
shrincs_block wotsDigit4Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 4)
shrincs_block wotsDigit4Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 4)
shrincs_block wotsDigit5Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 5)
shrincs_block wotsDigit5Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 5)
shrincs_block wotsDigit6Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 6)
shrincs_block wotsDigit6Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 6)
shrincs_block wotsDigit7Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 7)
shrincs_block wotsDigit7Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 7)
shrincs_block wotsDigit8Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 8)
shrincs_block wotsDigit8Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 8)
shrincs_block wotsDigit9Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 9)
shrincs_block wotsDigit9Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 9)
shrincs_block wotsDigit10Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 10)
shrincs_block wotsDigit10Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 10)
shrincs_block wotsDigit11Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 11)
shrincs_block wotsDigit11Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 11)
shrincs_block wotsDigit12Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 12)
shrincs_block wotsDigit12Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 12)
shrincs_block wotsDigit13Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 13)
shrincs_block wotsDigit13Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 13)
shrincs_block wotsDigit14Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 14)
shrincs_block wotsDigit14Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 14)
shrincs_block wotsDigit15Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 15)
shrincs_block wotsDigit15Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 15)
shrincs_block wotsDigit16Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 16)
shrincs_block wotsDigit16Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 16)
shrincs_block wotsDigit17Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 17)
shrincs_block wotsDigit17Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 17)
shrincs_block wotsDigit18Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 18)
shrincs_block wotsDigit18Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 18)
shrincs_block wotsDigit19Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 19)
shrincs_block wotsDigit19Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 19)
shrincs_block wotsDigit20Hit := pathRun {} Images.signImage 0x1538 32 0x1490 (withRegLit hashBases .x30 20)
shrincs_block wotsDigit20Skip := pathRun {} Images.signImage 0x1538 32 0x14f4 (withRegLit hashBases .x30 20)

private def wotsDigitResult (c : Fin 21) (sign : Bool) : Result :=
  if sign then
    ![
      wotsDigit0Hit.res, wotsDigit1Hit.res, wotsDigit2Hit.res, wotsDigit3Hit.res,
      wotsDigit4Hit.res, wotsDigit5Hit.res, wotsDigit6Hit.res, wotsDigit7Hit.res,
      wotsDigit8Hit.res, wotsDigit9Hit.res, wotsDigit10Hit.res, wotsDigit11Hit.res,
      wotsDigit12Hit.res, wotsDigit13Hit.res, wotsDigit14Hit.res, wotsDigit15Hit.res,
      wotsDigit16Hit.res, wotsDigit17Hit.res, wotsDigit18Hit.res, wotsDigit19Hit.res,
      wotsDigit20Hit.res] c
  else
    ![
      wotsDigit0Skip.res, wotsDigit1Skip.res, wotsDigit2Skip.res, wotsDigit3Skip.res,
      wotsDigit4Skip.res, wotsDigit5Skip.res, wotsDigit6Skip.res, wotsDigit7Skip.res,
      wotsDigit8Skip.res, wotsDigit9Skip.res, wotsDigit10Skip.res, wotsDigit11Skip.res,
      wotsDigit12Skip.res, wotsDigit13Skip.res, wotsDigit14Skip.res, wotsDigit15Skip.res,
      wotsDigit16Skip.res, wotsDigit17Skip.res, wotsDigit18Skip.res, wotsDigit19Skip.res,
      wotsDigit20Skip.res] c

private theorem wotsDigitChecked (c : Fin 21) (sign : Bool) :
    pathRun {} Images.signImage 0x1538 32 (if sign then 0x1490#64 else 0x14f4#64)
      (withRegLit hashBases .x30 c.val) = some (wotsDigitResult c sign) := by
  cases sign
  · fin_cases c
    · exact wotsDigit0Skip
    · exact wotsDigit1Skip
    · exact wotsDigit2Skip
    · exact wotsDigit3Skip
    · exact wotsDigit4Skip
    · exact wotsDigit5Skip
    · exact wotsDigit6Skip
    · exact wotsDigit7Skip
    · exact wotsDigit8Skip
    · exact wotsDigit9Skip
    · exact wotsDigit10Skip
    · exact wotsDigit11Skip
    · exact wotsDigit12Skip
    · exact wotsDigit13Skip
    · exact wotsDigit14Skip
    · exact wotsDigit15Skip
    · exact wotsDigit16Skip
    · exact wotsDigit17Skip
    · exact wotsDigit18Skip
    · exact wotsDigit19Skip
    · exact wotsDigit20Skip
  · fin_cases c
    · exact wotsDigit0Hit
    · exact wotsDigit1Hit
    · exact wotsDigit2Hit
    · exact wotsDigit3Hit
    · exact wotsDigit4Hit
    · exact wotsDigit5Hit
    · exact wotsDigit6Hit
    · exact wotsDigit7Hit
    · exact wotsDigit8Hit
    · exact wotsDigit9Hit
    · exact wotsDigit10Hit
    · exact wotsDigit11Hit
    · exact wotsDigit12Hit
    · exact wotsDigit13Hit
    · exact wotsDigit14Hit
    · exact wotsDigit15Hit
    · exact wotsDigit16Hit
    · exact wotsDigit17Hit
    · exact wotsDigit18Hit
    · exact wotsDigit19Hit
    · exact wotsDigit20Hit

private structure WotsRegs (s : MachineState) (l f goal sig : Nat) (tree : Word) (digest : Node) : Prop where
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = 0x2000
  x9 : s.getReg .x9 = 0x2200
  x18 : s.getReg .x18 = tree
  x19 : rn s .x19 l
  x20 : rn s .x20 sig
  x21 : rn s .x21 goal
  x22 : rn s .x22 f
  x25 : s.getReg .x25 = 0x10000
  x26 : s.getReg .x26 = digest.1
  x27 : s.getReg .x27 = digest.2

private theorem wotsHeader_eq (l f : Nat) (c : Fin 21) (hl : l < 5) (hf : f < 256) :
    4#64 ||| (BitVec.ofNat 64 l <<< 8) ||| (BitVec.ofNat 64 f <<< 16) ||| (BitVec.ofNat 64 c.val <<< 24)
      = w0Hdr 0 1 l f c.val 0 := by
  have hc := c.isLt
  have hl' := word_toNat_of_lt l (by omega)
  have hf' := word_toNat_of_lt f (by omega)
  have hc' := word_toNat_of_lt c.val (by omega)
  have h₁ := headerField_toNat 4#64 (BitVec.ofNat 64 l) 8 (by decide) (by rw [hl']; omega)
  have h₂ := headerField_toNat (4#64 ||| (BitVec.ofNat 64 l <<< 8)) (BitVec.ofNat 64 f) 16
    (by rw [h₁, hl']; change 4 + l * 256 < 65536; omega) (by rw [hf']; omega)
  have h₃ := headerField_toNat (4#64 ||| (BitVec.ofNat 64 l <<< 8) ||| (BitVec.ofNat 64 f <<< 16))
    (BitVec.ofNat 64 c.val) 24
    (by rw [h₂, h₁, hl', hf']; change 4 + l * 256 + f * 65536 < 16777216; omega) (by rw [hc']; omega)
  apply BitVec.eq_of_toNat_eq
  rw [h₃, h₂, h₁, hl', hf', hc']
  simp only [w0Hdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l < 256),
    Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt (by omega : c.val < 256), Nat.reduceMod, Nat.reducePow,
    Nat.reduceMul, Nat.add_zero, Nat.zero_add]
  omega

private theorem wordOfToNat (x : Word) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (word_toNat_of_lt _ x.isLt)

private theorem wotsDigit_regs (s : MachineState) (c : Fin 21) (sign : Bool)
    (digest : Node) (h26 : s.getReg .x26 = digest.1) (h27 : s.getReg .x27 = digest.2)
    (hskip : sign = false → s.getReg .x1 = 255) :
    let t := (wotsDigitResult c sign).toState s
    rn t .x1 (if sign then Digits.extractDigit digest.1 digest.2 c else 255) ∧
    rn t .x3 (Digits.digitMax c) ∧ rn t .x4 0 ∧ t.pc = 0x1538 := by
  cases sign
  · fin_cases c <;> exact ⟨hskip rfl, rfl, rfl, rfl⟩
  · fin_cases c
    all_goals
      refine ⟨?_, rfl, rfl, rfl⟩
      simp only [rn, if_true]
      simp only [Digits.extractDigit]
      try rw [← h26, ← h27]
      try rw [← h26]
      try rw [← h27]
      exact (wordOfToNat _).symm

private def wotsUnchangedRegs : List Reg :=
  [.x5, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x31]

private theorem wotsUnchanged_checked :
    (List.finRange 21).all (fun c => [false, true].all (fun sign =>
      wotsUnchangedRegs.all (fun r => ((wotsDigitResult c sign).st.regs.get r).beq (.reg r)))) = true := by
  decide +kernel

private theorem wotsUnchanged (s : MachineState) (c : Fin 21) (sign : Bool) (r : Reg)
    (hr : r ∈ wotsUnchangedRegs) : ((wotsDigitResult c sign).toState s).getReg r = s.getReg r := by
  have hc := List.all_eq_true.mp wotsUnchanged_checked c (by simp)
  have hs := List.all_eq_true.mp hc sign (by cases sign <;> simp)
  rw [Result.toState_getReg, E.beq_eq (List.all_eq_true.mp hs r hr)]
  rfl

set_option maxHeartbeats 600000 in
private theorem wotsDigit (h : Hash) (s : MachineState) (l f goal sig : Nat)
    (c : Fin 21) (tree : Word) (digest : Node) (hl : l < 5) (hf : f < 256) (hg : goal < 256)
    (regs : WotsRegs s l f goal sig tree digest) (hc : rn s .x30 c.val) (hp : s.pc = 0x1488)
    (node : Node) (h₀ : s.getReg .x14 = node.1) (h₁ : s.getReg .x15 = node.2) :
    let d := if f = goal then Digits.extractDigit digest.1 digest.2 c else 255
    ∃ t cost, Segment h s t cost ∧ cost.Fits 31 31 0 0 ∧
      ChainHead t l f c.val goal sig 0 (Digits.digitMax c) d tree digest node ∧
      t.getReg .x23 = s.getReg .x23 ∧ t.getReg .x24 = s.getReg .x24 ∧
      t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x16 = s.getReg .x16 ∧ t.getReg .x17 = s.getReg .x17 ∧
      Frame s t hashScratch := by
  dsimp only
  let a := wotsTargetBranch.res.toState s
  let sign := decide (f = goal)
  let t := (wotsDigitResult c sign).toState a
  have hsa : Segment h s a ⟨2, 2, 0, 0⟩ := Segment.ordinary h
    (symRun_sound wotsTargetBranch (signSlice_code (by decide) (by decide) (by decide)) s hp trivial)
  have hpc : a.pc = if sign then 0x1490#64 else 0x14f4#64 := by
    change (if s.getReg .x22 != s.getReg .x21 then E.eval s (.c 0x14f4) else E.eval s (.c 0x1490)) = _
    rw [regs.x22, regs.x21]
    by_cases he : f = goal
    · subst goal
      simp [sign, E.eval]
    · have hne := word_neNat (by omega : f < 2 ^ 64) (by omega : goal < 2 ^ 64) he
      simp [sign, E.eval, he, hne]
  have noOb (c : Fin 21) (sign : Bool) : (wotsDigitResult c sign).st.obl = [] := by
    cases sign <;> fin_cases c <;> rfl
  have hb := (pathRun_sound {} Images.signImage 0x1538 a _ _ _ _ (wotsDigitChecked c sign)
    (by simp only [noOb, List.not_mem_nil, false_implies, implies_true])).1
  rw [withChainLit_state a _ _ regs.x8 regs.x9 hc, ← hpc, SignCommon.setPC_self] at hb
  obtain ⟨hd, hmax, hzero, htpc⟩ := wotsDigit_regs a c sign digest regs.x26 regs.x27 (fun _ => rfl)
  have hhead (c : Fin 21) (sign : Bool) :
      ((wotsDigitResult c sign).toState a).getReg .x28 =
        (4#64 ||| (a.getReg .x19 <<< 8) ||| (a.getReg .x22 <<< 16) ||| (BitVec.ofNat 64 c.val <<< 24)) := by
    cases sign <;> fin_cases c <;> rfl
  have hh : t.getReg .x28 = w0Hdr 0 1 l f c.val 0 := by
    have hl' : a.getReg .x19 = BitVec.ofNat 64 l := regs.x19
    have hf' : a.getReg .x22 = BitVec.ofNat 64 f := regs.x22
    change ((wotsDigitResult c sign).toState a).getReg .x28 = _
    rw [hhead, hl', hf', wotsHeader_eq _ _ _ hl hf]
  have cost (c : Fin 21) (sign : Bool) :
      (⟨2+(wotsDigitResult c sign).steps, 2+(wotsDigitResult c sign).cycles, 0, 0⟩ : Cost).Fits
        31 31 0 0 := by cases sign <;> fin_cases c <;> decide
  have memory (c : Fin 21) (sign : Bool) (addr : Word) :
      ((wotsDigitResult c sign).toState a).getMem addr =
        if addr = 0x2038#64 then 0 else
        if addr = 0x2030#64 then 0 else
        if addr = 0x2028#64 then 0 else
        if addr = 0x2020#64 then 0 else
        if addr = 0x2008#64 then s.getReg .x18 else s.getMem addr := by
    cases sign <;> fin_cases c <;> rfl
  have fixed (c : Fin 21) (sign : Bool) :
      ((wotsDigitResult c sign).toState a).getReg .x8 = 0x2000 ∧
      ((wotsDigitResult c sign).toState a).getReg .x9 = 0x2200 ∧
      rn ((wotsDigitResult c sign).toState a) .x30 c.val := by
    cases sign <;> fin_cases c <;> exact ⟨rfl, rfl, rfl⟩
  have hd' : rn t .x1 (if f = goal then Digits.extractDigit digest.1 digest.2 c else 255) := by
    have eq : (if sign then Digits.extractDigit digest.1 digest.2 c else 255) =
        (if f = goal then Digits.extractDigit digest.1 digest.2 c else 255) := by
      by_cases he : f = goal <;> simp [sign, he]
    exact eq ▸ hd
  have preserved (reg : Reg) (hr : reg ∈ wotsUnchangedRegs) :
      t.getReg reg = s.getReg reg := by
    change ((wotsDigitResult c sign).toState a).getReg reg = _
    rw [wotsUnchanged a c sign reg hr]
    cases reg <;> first | rfl | simp [wotsUnchangedRegs] at hr
  have mem (addr : Word) : t.getMem addr =
        if addr = 0x2038#64 then 0 else
        if addr = 0x2030#64 then 0 else
        if addr = 0x2028#64 then 0 else
        if addr = 0x2020#64 then 0 else
        if addr = 0x2008#64 then s.getReg .x18 else s.getMem addr := memory c sign addr
  have tv : t.getMem 0x2008 = tree := (show t.getMem 0x2008 = s.getReg .x18 from mem 0x2008).trans regs.x18
  have ee : ChainEnv t l f c.val goal sig tree digest (Digits.digitMax c) :=
    ⟨(preserved .x5 (by decide)).trans regs.x5, (fixed c sign).1, (fixed c sign).2.1,
      (preserved .x18 (by decide)).trans regs.x18, (preserved .x19 (by decide)).trans regs.x19,
      (preserved .x20 (by decide)).trans regs.x20, (preserved .x21 (by decide)).trans regs.x21,
      (preserved .x22 (by decide)).trans regs.x22, (preserved .x25 (by decide)).trans regs.x25,
      (preserved .x26 (by decide)).trans regs.x26, (preserved .x27 (by decide)).trans regs.x27,
      hh, (fixed c sign).2.2, hmax, tv, mem 0x2020, mem 0x2028, mem 0x2030, mem 0x2038⟩
  have cursor : ChainHead t l f c.val goal sig 0 (Digits.digitMax c)
      (if f = goal then Digits.extractDigit digest.1 digest.2 c else 255) tree digest node :=
    ⟨ee, htpc, hzero, hd', (preserved .x14 (by decide)).trans h₀, (preserved .x15 (by decide)).trans h₁⟩
  have hframe : Frame s t hashScratch := by
    intro addr ha hout
    rw [mem]
    have hn (i : Nat) (hi : 0x2000 ≤ i ∧ i < 0x2220) :
        BitVec.ofNat 64 addr ≠ BitVec.ofNat 64 i := word_neNat ha (by omega) (by omega)
    rw [if_neg (hn 0x2038 (by decide)), if_neg (hn 0x2030 (by decide)),
      if_neg (hn 0x2028 (by decide)), if_neg (hn 0x2020 (by decide)), if_neg (hn 0x2008 (by decide))]
  exact ⟨t, _, hsa.trans (Segment.ordinary h hb), cost c sign, cursor,
    preserved .x23 (by decide), preserved .x24 (by decide), preserved .x31 (by decide),
    preserved .x16 (by decide), preserved .x17 (by decide), hframe⟩

shrincs_block wotsLeafInit := pathRun {} Images.signImage 0x1410 4 0x1404 SymState.init
shrincs_block wotsPairReq := pathRun {} Images.signImage 0 20 0x1410 hashBases
shrincs_block wotsPairLoad := pathRun {} Images.signImage 0x1474 6 0x1460 hashBases
shrincs_block wotsEndSave := symRun {} (signSlice 0x1584 6) 0x1584 6
shrincs_block wotsPairAdvance := symRun {} (signSlice 0x159c 3) 0x159c 3

private abbrev endAddr (c : Nat) := 0x2300 + 16*c

private theorem wotsPrfHeader (l f p : Nat) (hl : l < 5) (hf : f < 256) (hp : p < 11) :
    ((((BitVec.ofNat 64 f <<< 4) ||| BitVec.ofNat 64 p) <<< 24) |||
      (BitVec.ofNat 64 l <<< 16)) ||| 1#64 = w0PrfSecret 0 l (16*f+p) := by
  have hf' := word_toNat_of_lt f (by omega)
  have hp' := word_toNat_of_lt p (by omega)
  have hl' := word_toNat_of_lt l (by omega)
  have pval : (BitVec.ofNat 64 p ||| (BitVec.ofNat 64 f <<< 4)).toNat = p + 16*f := by
    rw [headerField_toNat _ _ 4 (by rw [hp']; omega) (by rw [hf']; omega), hp', hf']
    omega
  rw [BitVec.or_comm (BitVec.ofNat 64 f <<< 4),
    BitVec.or_comm (((BitVec.ofNat 64 p ||| (BitVec.ofNat 64 f <<< 4)) <<< 24)),
    BitVec.or_comm _ 1#64]
  have h₁ := headerField_toNat 1#64 (BitVec.ofNat 64 l) 16 (by decide) (by rw [hl']; omega)
  rw [← BitVec.or_assoc]
  have h₂ := headerField_toNat (1#64 ||| (BitVec.ofNat 64 l <<< 16))
    (BitVec.ofNat 64 p ||| (BitVec.ofNat 64 f <<< 4)) 24
    (by rw [h₁, hl']; change 1 + l * 65536 < 16777216; omega) (by rw [pval]; omega)
  apply BitVec.eq_of_toNat_eq
  rw [h₂, h₁, pval, hl']
  simp only [w0PrfSecret, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l < 256),
    Nat.mod_eq_of_lt (by omega : 16*f+p < 2 ^ 32), Nat.reduceMod, Nat.reducePow,
    Nat.reduceMul, Nat.add_zero, Nat.zero_add]
  omega

private theorem wotsPairLoad_exec (h : Hash) (s : MachineState) (l f goal sig p : Nat)
    (tree : Word) (seed digest : Node) (hl : l < 5) (hf : f < 256) (hp : p < 11)
    (rp : rn s .x23 p) (hpc : s.pc = 0x1410)
    (regs : WotsRegs s l f goal sig tree digest) (mem : MemNode s 0 seed) :
    let ans := h (reqPrfSecret 0 l (16*f+p) tree seed)
    ∃ t, Segment h s t ⟨25, 154, 1, 1⟩ ∧ t.pc = 0x1474 ∧ WotsRegs t l f goal sig tree digest ∧
      rn t .x23 p ∧ rn t .x24 0 ∧ t.getReg .x31 = s.getReg .x31 ∧
      (t.getReg .x14, t.getReg .x15) = loNode ans ∧ (t.getReg .x16, t.getReg .x17) = hiNode ans ∧
      Frame s t hashScratch := by
  dsimp only
  let a := wotsPairReq.res.toState s
  let ans := h (reqPrfSecret 0 l (16*f+p) tree seed)
  let b := writeHash a ans
  let t := wotsPairLoad.res.toState b
  have w (i : Fin 8) : MemWord a (0x2000+8*i.val)
      (![((((s.getReg .x22 <<< 4) ||| s.getReg .x23) <<< 24) |||
        (s.getReg .x19 <<< 16)) ||| 1#64, s.getReg .x18, s.getMem 0, s.getMem 8,
        0, 0, 0, 0] i) := by
    fin_cases i <;> rfl
  have hm₀ : s.getMem 0 = seed.1 := mem.1
  have hm₁ : s.getMem 8 = seed.2 := mem.2
  have w' (i : Fin 8) := w i
  simp only [regs.x22, regs.x19, rp, regs.x18, wotsPrfHeader _ _ _ hl hf hp, hm₀, hm₁] at w'
  have hA : Segment h s a ⟨19, 19, 0, 0⟩ :=
    Segment.ordinary h (hashBasesSteps wotsPairReq hpc regs.x8 regs.x9 trivial)
  have hB : Segment h a b ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall wotsPairReq s trivial rfl) regs.x5
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : a.getReg .x12 = 0x2200) (by decide) (by decide)
    · exact hashInput_one (s := a) (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide) _ w'
  have hT : Segment h b t ⟨5, 5, 0, 0⟩ :=
    Segment.ordinary h (hashBasesSteps wotsPairLoad (by rfl) (by rfl) (by rfl) trivial)
  have hmem (addr : Word) : t.getMem addr = (writeHash a ans).getMem addr := rfl
  have hw (addr : Word) : t.getMem addr =
      if addr = 0x2218 then ans.extractLsb' 192 64 else if addr = 0x2210 then ans.extractLsb' 128 64 else
      if addr = 0x2208 then ans.extractLsb' 64 64 else if addr = 0x2200 then ans.extractLsb' 0 64 else a.getMem addr := by
    rw [hmem, writeHash_getMem, show a.getReg .x12 = 0x2200 by rfl]
    rfl
  have hL : (t.getReg .x14, t.getReg .x15) = loNode ans := by
    apply Prod.ext
    · change t.getMem 0x2200 = _
      rw [hw]
      rfl
    · change t.getMem 0x2208 = _
      rw [hw]
      rfl
  have hH : (t.getReg .x16, t.getReg .x17) = hiNode ans := by
    apply Prod.ext
    · change t.getMem 0x2210 = _
      rw [hw]
      rfl
    · change t.getMem 0x2218 = _
      rw [hw]
      rfl
  refine ⟨t, (hA.trans hB).trans hT, rfl,
    ⟨regs.x5, rfl, rfl, regs.x18, regs.x19, regs.x20, regs.x21, regs.x22, regs.x25, regs.x26, regs.x27⟩,
    rp, rfl, rfl, hL, hH, ?_⟩
  have ha : Frame s a hashScratch := by
    intro addr haddr hout
    apply Result.toState_getMem_frame
    intro v hv
    simp only [wotsPairReq.res, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply word_neNat haddr (by decide) <;> omega
  exact ha.trans ((hashAtFrame a ans 0x2200 (by decide) rfl).weaken (by intro a ha; omega))

private def pickHalfState (s : MachineState) (half : Bool) : MachineState :=
  if half then wotsHalf1.res.toState s else wotsHalf0.res.toState s

private theorem wotsHalfPick (h : Hash) (s : MachineState) (l f goal sig p : Nat) (half : Bool)
    (tree : Word) (digest node : Node) (hp : s.pc = 0x1474) (rp : rn s .x23 p)
    (rb : rn s .x24 (if half then 1 else 0))
    (regs : WotsRegs s l f goal sig tree digest)
    (hn₀ : (if half then s.getReg .x16 else s.getReg .x14) = node.1)
    (hn₁ : (if half then s.getReg .x17 else s.getReg .x15) = node.2) :
    let t := pickHalfState s half
    let c := 2*p + if half then 1 else 0
    ∃ cost, Segment h s t cost ∧ cost.Fits 5 5 0 0 ∧
      t.pc = 0x1488 ∧ WotsRegs t l f goal sig tree digest ∧ rn t .x30 c ∧
      rn t .x23 p ∧ rn t .x24 (if half then 1 else 0) ∧
      t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x14 = node.1 ∧ t.getReg .x15 = node.2 ∧
      t.getReg .x16 = s.getReg .x16 ∧ t.getReg .x17 = s.getReg .x17 ∧
      Frame s t (fun _ => False) := by
  dsimp only
  cases half
  · have hh := (pathRun_sound {} Images.signImage 0x1488 s _ _ _ _ wotsHalf0 (by simp [wotsHalf0.res])).1
    rw [withHalfLit_state s _ 0 rb, ← hp, SignCommon.setPC_self] at hh
    refine ⟨⟨3, 3, 0, 0⟩, Segment.ordinary h hh, by decide, rfl, ?_, ?_, rp, rfl, rfl, hn₀, hn₁, rfl, rfl,
      fun _ _ _ => rfl⟩
    · exact ⟨regs.x5, regs.x8, regs.x9, regs.x18, regs.x19, regs.x20, regs.x21, regs.x22, regs.x25, regs.x26, regs.x27⟩
    · change s.getReg .x23 <<< (1 : Nat) = BitVec.ofNat 64 (2*p)
      rw [rp, word_shiftNat, Nat.mul_comm p]
      rfl
  · have hh := (pathRun_sound {} Images.signImage 0x1488 s _ _ _ _ wotsHalf1 (by simp [wotsHalf1.res])).1
    rw [withHalfLit_state s _ 1 rb, ← hp, SignCommon.setPC_self] at hh
    refine ⟨⟨5, 5, 0, 0⟩, Segment.ordinary h hh, by decide, rfl, ?_, ?_, rp, rfl, rfl, hn₀, hn₁, rfl, rfl,
      fun _ _ _ => rfl⟩
    · exact ⟨regs.x5, regs.x8, regs.x9, regs.x18, regs.x19, regs.x20, regs.x21, regs.x22, regs.x25, regs.x26, regs.x27⟩
    · change (s.getReg .x23 <<< (1 : Nat)) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (2*p+1)
      rw [rp, word_shiftNat, Nat.mul_comm p, word_addNat]
      rfl

private theorem wotsEndpoint (h : Hash) (s : MachineState) (l f goal sig p : Nat) (half : Bool)
    (c : Fin 21) (tree : Word) (digest node : Node)
    (regs : WotsRegs s l f goal sig tree digest) (hp : s.pc = 0x1584) (hp11 : p < 11)
    (hpair : rn s .x23 p) (hhalf : rn s .x24 (if half then 1 else 0))
    (hpnt : rn s .x31 (endAddr c.val)) (hn : (s.getReg .x14, s.getReg .x15) = node) :
    let t := wotsEndSave.res.toState s
    Segment h s t ⟨6, 6, 0, 0⟩ ∧ t.pc = (if half = false ∧ p < 10 then 0x1474#64 else 0x159c#64) ∧
      WotsRegs t l f goal sig tree digest ∧ rn t .x31 (endAddr (c.val+1)) ∧
      rn t .x23 p ∧ rn t .x24 (if half then 2 else 1) ∧
      t.getReg .x16 = s.getReg .x16 ∧ t.getReg .x17 = s.getReg .x17 ∧
      MemNode t (endAddr c.val) node ∧ Frame s t (slot (endAddr c.val)) := by
  dsimp only
  let base := endAddr c.val
  let t := wotsEndSave.res.toState s
  have hC := c.isLt
  have hb₀ : base < 2 ^ 64 := by dsimp [base, endAddr]; omega
  have hb₁ : base + 8 < 2 ^ 64 := by dsimp [base, endAddr]; omega
  have hhi : s.getReg .x31 + 8#64 = BitVec.ofNat 64 (base+8) := by
    rw [hpnt]
    exact word_addNat _ _
  have ob : wotsEndSave.res.obligs s := by
    simp only [Result.obligs, wotsEndSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, hhi, hpnt]
    change accessValid (BitVec.ofNat 64 base + BitVec.ofNat 64 8) 8 = true ∧ _
    rw [word_addNat]
    have hv := slotAccess (a := base) (by dsimp [base, endAddr]; omega)
      (by unfold MEMORY_BYTES; dsimp [base, endAddr]; omega)
    exact ⟨hv.2, hv.1⟩
  have step : Segment h s t ⟨6, 6, 0, 0⟩ :=
    Segment.ordinary h (symRun_sound wotsEndSave
      (signSlice_code (by decide) (by decide) (by decide)) s hp ob)
  have hw (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (base+8) then node.2 else
      if addr = BitVec.ofNat 64 base then node.1 else s.getMem addr := by
    have h₀ : s.getReg .x14 = node.1 := congrArg Prod.fst hn
    have h₁ : s.getReg .x15 = node.2 := congrArg Prod.snd hn
    change (wotsEndSave.res.toState s).getMem addr = _
    simp only [Result.toState_getMem, wotsEndSave.res, memEval, Addr.eval, E.eval, BitVec.add_zero,
      hhi, hpnt, h₀, h₁]
    change (if addr = BitVec.ofNat 64 base + BitVec.ofNat 64 8 then _ else _) = _
    rw [word_addNat]
  have hpc : t.pc = (if half = false ∧ p < 10 then 0x1474#64 else 0x159c#64) := by
    have h23 : s.getReg .x23 = BitVec.ofNat 64 p := hpair
    have h24 : s.getReg .x24 = BitVec.ofNat 64 (if half then 1 else 0) := hhalf
    change E.eval s (E.ite CmpOp.geu (E.bin BinOp.sltu (E.reg Reg.x23) (E.c 10#64))
      (E.bin BinOp.add (E.reg Reg.x24) (E.c 1#64)) (E.c 0x1474#64) (E.c 0x159c#64)) = _
    simp only [E.eval, CmpOp.eval, BinOp.eval, h23, h24]
    interval_cases p <;> cases half <;> decide
  have hptr : rn t .x31 (endAddr (c.val+1)) := by
    change s.getReg .x31 + BitVec.ofNat 64 16 = _
    rw [hpnt, word_addNat]
    congr 1
  have hh : rn t .x24 (if half then 2 else 1) := by
    change s.getReg .x24 + 1#64 = _
    rw [hhalf]
    cases half <;> rfl
  refine ⟨step, hpc, ⟨regs.x5, regs.x8, regs.x9, regs.x18, regs.x19, regs.x20, regs.x21,
    regs.x22, regs.x25, regs.x26, regs.x27⟩, hptr, hpair, hh, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 base) = _
    rw [hw, if_neg (word_neNat hb₀ hb₁ (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (base+8)) = _
    rw [hw, if_pos rfl]
  · intro addr ha hx
    rw [hw, if_neg (word_neNat ha hb₁ (fun he => hx (Or.inr he))),
      if_neg (word_neNat ha hb₀ (fun he => hx (Or.inl he)))]

private def wotsEndF (h : Hash) (sk : SecretKey) (l f : Nat) (tree : Word) (c : Fin 21) : Node :=
  Spec.wotsChainF h l f c.val tree (Spec.wotsSecretF h sk l tree f c) 0 (Digits.digitMax c)

def wotsSigF (h : Hash) (sk : SecretKey) (l f : Nat) (tree : Word) (digest : Node) (c : Fin 21) : Node :=
  Spec.wotsChainF h l f c.val tree (Spec.wotsSecretF h sk l tree f c) 0 (Digits.extractDigit digest.1 digest.2 c)

private theorem halfChain_lt (p : Nat) (half : Bool) (hp : p < 11) (hv : half = true → p < 10) :
    2*p + (if half then 1 else 0) < 21 := by
  cases half
  · simp only [Bool.false_eq_true, if_false]
    omega
  · have := hv rfl
    simp only [if_true]
    omega

private theorem wotsHalf (h : Hash) (sk : SecretKey) (s : MachineState) (l f goal sig p : Nat)
    (half : Bool) (tree : Word) (digest : Node) (hl : l < 5) (hf : f < 256) (hg : goal < 256)
    (hp : p < 11) (hvalid : half = true → p < 10) (ha : sig % 8 = 0) (hSig : sig+336 ≤ 0x2000)
    (regs : WotsRegs s l f goal sig tree digest) (hpc : s.pc = 0x1474)
    (rp : rn s .x23 p) (rb : rn s .x24 (if half then 1 else 0))
    (hptr : rn s .x31 (endAddr (2*p+if half then 1 else 0)))
    (hn₀ : (if half then s.getReg .x16 else s.getReg .x14) =
      (if half then hiNode (h (reqPrfSecret 0 l (16*f+p) tree (Spec.skSeed sk)))
        else loNode (h (reqPrfSecret 0 l (16*f+p) tree (Spec.skSeed sk)))).1)
    (hn₁ : (if half then s.getReg .x17 else s.getReg .x15) =
      (if half then hiNode (h (reqPrfSecret 0 l (16*f+p) tree (Spec.skSeed sk)))
        else loNode (h (reqPrfSecret 0 l (16*f+p) tree (Spec.skSeed sk)))).2) :
    let c : Fin 21 := ⟨2*p+if half then 1 else 0, halfChain_lt p half hp hvalid⟩
    ∃ t cost, Segment h s t cost ∧ cost.Fits 2500 19000 (Digits.digitMax c) (Digits.digitMax c) ∧
      t.pc = (if half = false ∧ p < 10 then 0x1474#64 else 0x159c#64) ∧ WotsRegs t l f goal sig tree digest ∧
      rn t .x23 p ∧ rn t .x24 (if half then 2 else 1) ∧ rn t .x31 (endAddr (c.val+1)) ∧
      t.getReg .x16 = s.getReg .x16 ∧ t.getReg .x17 = s.getReg .x17 ∧
      MemNode t (endAddr c.val) (wotsEndF h sk l f tree c) ∧
      (f = goal → MemNode t (sig+16*c.val) (wotsSigF h sk l f tree digest c)) ∧
      Frame s t (fun a => hashScratch a ∨ slot (endAddr c.val) a ∨ f = goal ∧ slot (sig+16*c.val) a) := by
  dsimp only
  let c : Fin 21 := ⟨2*p+if half then 1 else 0, halfChain_lt p half hp hvalid⟩
  let node := Spec.wotsSecretF h sk l tree f c
  have hn : node = if half then hiNode (h (reqPrfSecret 0 l (16*f+p) tree (Spec.skSeed sk)))
      else loNode (h (reqPrfSecret 0 l (16*f+p) tree (Spec.skSeed sk))) := by
    have cp : c.val / 2 = p := by dsimp [c]; cases half <;> simp <;> omega
    unfold node Spec.wotsSecretF
    rw [cp, Nat.mul_comm f 16]
    cases half
    · have hmod : c.val % 2 = 0 := by dsimp [c]; omega
      rw [if_pos hmod]
      rfl
    · have hmod : c.val % 2 ≠ 0 := by dsimp [c]; omega
      rw [if_neg hmod]
      rfl
  have hi₀ := hn₀.trans (congrArg Prod.fst hn).symm
  have hi₁ := hn₁.trans (congrArg Prod.snd hn).symm
  let a := pickHalfState s half
  obtain ⟨ca, hsa, hca, hap, har, hac, hapair, hahalf, haptr, halo, hahi, ha₁₆, ha₁₇, haf⟩ :=
    wotsHalfPick h s l f goal sig p half tree digest node hpc rp rb regs hi₀ hi₁
  obtain ⟨b, cb, hsb, hcb, hbH, hb23, hb24, hb31, hb16, hb17, hbf⟩ :=
    wotsDigit h a l f goal sig c tree digest hl hf hg har hac hap node halo hahi
  let d := if f = goal then Digits.extractDigit digest.1 digest.2 c else 255
  have hm : Digits.digitMax c ≤ 127 := by unfold Digits.digitMax; split <;> decide
  have hd : d ≤ 255 := by
    unfold d
    split
    · exact (Digits.extractDigit_le_max ..).trans (hm.trans (by decide))
    · exact Nat.le_refl _
  have hC := c.isLt
  obtain ⟨e, ce, hse, hce, hep, heE, hnode, hesig, he23, he24, he31, he16, he17, hef⟩ :=
    chainLoop h l f c.val goal sig d tree digest hd ha (by omega)
      (Digits.digitMax c) 0 b node (by simpa only [Nat.zero_add] using hm)
      (by simpa only [Nat.zero_add] using hbH)
  have heR : WotsRegs e l f goal sig tree digest :=
    ⟨heE.x5, heE.x8, heE.x9, heE.x18, heE.x19, heE.x20, heE.x21, heE.x22, heE.x25, heE.x26, heE.x27⟩
  obtain ⟨hst, htp, htR, htptr, ht23, ht24, ht16, ht17, htEnd, htf⟩ :=
    wotsEndpoint h e l f goal sig p half c tree digest _ heR hep hp
      (he23.trans (hb23.trans hapair)) (he24.trans (hb24.trans hahalf)) (he31.trans (hb31.trans (haptr.trans hptr))) hnode
  change ∃ (t : MachineState) (cost : Cost), _ ∧ cost.Fits 2500 19000 (Digits.digitMax c) (Digits.digitMax c) ∧ _
  refine ⟨_, _, ((hsa.trans hsb).trans hse).trans hst, ?_, htp, htR, ht23, ht24, htptr,
     ht16.trans (he16.trans (hb16.trans ha₁₆)), ht17.trans (he17.trans (hb17.trans ha₁₇)), htEnd, ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hca
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hcb
    obtain ⟨k₁, k₂, k₃, k₄⟩ := hce
    exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
      by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩
  · intro heq
    have hd' : d = Digits.extractDigit digest.1 digest.2 c := if_pos heq
    have hs := hesig ⟨Nat.zero_le _, by rw [hd', Nat.zero_add]; exact Digits.extractDigit_le_max ..⟩
    rw [hd', Nat.sub_zero] at hs
    change MemNode e (sig+16*c.val) (wotsSigF h sk l f tree digest c) at hs
    exact htf.node (a := sig+16*c.val) (by omega) (by dsimp only [slot, endAddr]; omega)
      (by dsimp only [slot, endAddr]; omega) hs
  · refine (haf.weaken (fun _ hw => hw.elim)).trans
      ((hbf.weaken (fun _ hw => Or.inl hw)).trans
      ((hef.weaken ?_).trans (htf.weaken (fun _ hw => Or.inr (Or.inl hw)))))
    intro addr hw
    rcases hw with hw | ⟨h₁, h₂⟩
    · exact Or.inl hw
    · have hfg : f = goal := by
        by_contra hn
        have hbad : d = 255 := if_neg hn
        simp only [Nat.zero_add] at h₁
        omega
      exact Or.inr (Or.inr ⟨hfg, h₂⟩)

private def wotsPairCost (p : Nat) : Nat := if p < 9 then 127 else if p = 9 then 191 else 128

private theorem wotsPair_exec (h : Hash) (sk : SecretKey) (s : MachineState) (l f goal sig p : Nat)
    (tree : Word) (digest : Node) (hl : l < 5) (hf : f < 256) (hg : goal < 256)
    (hp : p < 11) (ha : sig % 8 = 0) (hSig : sig+336 ≤ 0x2000)
    (regs : WotsRegs s l f goal sig tree digest) (hpc : s.pc = 0x1410)
    (rp : rn s .x23 p) (hptr : rn s .x31 (endAddr (2*p))) (hm : MemNode s 0 (Spec.skSeed sk)) :
    ∃ t cost, Segment h s t cost ∧ cost.Fits 5100 38500 (wotsPairCost p) (wotsPairCost p) ∧
      t.pc = (if p+1 < 11 then 0x1410#64 else 0x15a8#64) ∧
      WotsRegs t l f goal sig tree digest ∧ rn t .x23 (p+1) ∧ rn t .x31 (endAddr (min (2*(p+1)) 21)) ∧
      (∀ c : Fin 21, c.val/2 = p → MemNode t (endAddr c.val) (wotsEndF h sk l f tree c)) ∧
      (f = goal → ∀ c : Fin 21, c.val/2 = p →
        MemNode t (sig+16*c.val) (wotsSigF h sk l f tree digest c)) ∧
      Frame s t (fun a => hashScratch a ∨ (endAddr (2*p) ≤ a ∧ a < endAddr (2*(p+1))) ∨
        (f = goal ∧ sig+32*p ≤ a ∧ a < sig+16*(min (2*p+2) 21))) := by
  let v : Fin 21 := ⟨2*p, by omega⟩
  obtain ⟨a, hsa, hapc, haR, ha23, ha24, ha31, haLo, haHi, haf⟩ :=
    wotsPairLoad_exec h s l f goal sig p tree (Spec.skSeed sk) digest hl hf hp rp hpc regs hm
  obtain ⟨b, cb, hsb, hcb, hbpc, hbR, hb23, hb24, hb31, hb16, hb17, hbEnd, hbSig, hbf⟩ :=
    wotsHalf h sk a l f goal sig p false tree digest hl hf hg hp (fun hh => Bool.noConfusion hh) ha hSig
      haR hapc ha23 ha24 (ha31.trans hptr) (congrArg Prod.fst haLo) (congrArg Prod.snd haLo)
  simp only [Bool.false_eq_true, if_false, Nat.add_zero, true_and] at hbf hbEnd hbSig hbpc
  have hvat : v.val = 2*p := rfl
  by_cases hlast : p < 10
  · let w : Fin 21 := ⟨2*p+1, by omega⟩
    rw [if_pos hlast] at hbpc
    obtain ⟨e, ce, hse, hce, hepc, heR, he23, he24, he31, _, _, heEnd, heSig, hef⟩ :=
      wotsHalf h sk b l f goal sig p true tree digest hl hf hg hp (fun _ => hlast) ha hSig hbR hbpc hb23 hb24
        hb31 (hb16.trans (congrArg Prod.fst haHi)) (hb17.trans (congrArg Prod.snd haHi))
    simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero, false_and] at hef heEnd heSig hepc
    let t := wotsPairAdvance.res.toState e
    have step : Segment h e t ⟨3, 3, 0, 0⟩ := Segment.ordinary h
      (symRun_sound wotsPairAdvance (signSlice_code (by decide) (by decide) (by decide)) e hepc trivial)
    have htpc : t.pc = (if p+1 < 11 then 0x1410#64 else 0x15a8#64) := by
      change (if BitVec.ult (e.getReg .x23 + BitVec.ofNat 64 1) 11#64 then
        E.eval e (.c 0x1410) else E.eval e (.c 0x15a8)) = _
      rw [he23, word_addNat]
      simp only [BitVec.ult_iff_lt, word_ltNat (by omega : p+1 < 2 ^ 64) (by decide : 11 < 2 ^ 64), E.eval]
      split <;> rfl
    have htp : rn t .x23 (p+1) := by
      change e.getReg .x23 + BitVec.ofNat 64 1 = _
      rw [he23, word_addNat]
    have htf : Frame e t (fun _ => False) := fun _ _ _ => rfl
    have hsums : 1 + Digits.digitMax v + Digits.digitMax w = wotsPairCost p := by
      unfold wotsPairCost Digits.digitMax
      dsimp [v, w]
      by_cases hlt : p < 9
      · simp [hlt, show 2*p < 19 by omega, show 2*p+1 < 19 by omega]
      · have h9 : p = 9 := by omega
        subst h9
        simp
    have hwat : w.val = 2*p+1 := rfl
    have hPtr : rn t .x31 (endAddr (min (2*(p+1)) 21)) := by
      have heq : 2*p+1+1 = min (2*(p+1)) 21 := by omega
      rw [← heq]
      exact he31
    refine ⟨t, _, ((hsa.trans hsb).trans hse).trans step, ?_, htpc,
      ⟨heR.x5, heR.x8, heR.x9, heR.x18, heR.x19, heR.x20, heR.x21, heR.x22,
        heR.x25, heR.x26, heR.x27⟩, htp, hPtr, ?_, ?_, ?_⟩
    · change cb.Fits 2500 19000 (Digits.digitMax v) (Digits.digitMax v) at hcb
      change ce.Fits 2500 19000 (Digits.digitMax w) (Digits.digitMax w) at hce
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hcb
      obtain ⟨g₁, g₂, g₃, g₄⟩ := hce
      exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
        by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩
    · intro c hc
      by_cases he : c.val = 2*p
      · have hv : c = v := Fin.ext he
        subst c
        have hh := hef.node (a := endAddr v.val) (by dsimp only [endAddr, v]; omega)
          (by dsimp only [slot, endAddr, v]; omega) (by dsimp only [slot, endAddr, v]; omega) hbEnd
        exact htf.node (by dsimp only [endAddr, v]; omega) id id hh
      · have hw : c = w := Fin.ext (by dsimp [w]; omega)
        subst c
        exact htf.node (by dsimp only [endAddr, w]; omega) id id heEnd
    · intro heq c hc
      by_cases he : c.val = 2*p
      · have hv : c = v := Fin.ext he
        subst c
        have hh := hef.node (a := sig+16*v.val) (by dsimp only [v]; omega)
          (by dsimp only [slot, endAddr, v]; omega) (by dsimp only [slot, endAddr, v]; omega) (hbSig heq)
        exact htf.node (by dsimp only [v]; omega) id id hh
      · have hw : c = w := Fin.ext (by dsimp [w]; omega)
        subst c
        exact htf.node (by dsimp only [w]; omega) id id (heSig heq)
    · refine (haf.weaken (fun _ hw => Or.inl hw)).trans
        ((hbf.weaken ?_).trans ((hef.weaken ?_).trans (htf.weaken (fun _ hw => hw.elim))))
      all_goals
        intro addr hw
        dsimp only [slot, endAddr] at *
        omega
  · have h10 : p = 10 := by omega
    rw [if_neg hlast] at hbpc
    let t := wotsPairAdvance.res.toState b
    have step : Segment h b t ⟨3, 3, 0, 0⟩ := Segment.ordinary h
      (symRun_sound wotsPairAdvance (signSlice_code (by decide) (by decide) (by decide)) b hbpc trivial)
    have htpc : t.pc = (if p+1 < 11 then 0x1410#64 else 0x15a8#64) := by
      change (if BitVec.ult (b.getReg .x23 + BitVec.ofNat 64 1) 11#64 then
        E.eval b (.c 0x1410) else E.eval b (.c 0x15a8)) = _
      rw [hb23, word_addNat]
      simp only [BitVec.ult_iff_lt, word_ltNat (by omega : p+1 < 2 ^ 64) (by decide : 11 < 2 ^ 64), E.eval]
      split <;> rfl
    have htp : rn t .x23 (p+1) := by
      change b.getReg .x23 + BitVec.ofNat 64 1 = _
      rw [hb23, word_addNat]
    have htf : Frame b t (fun _ => False) := fun _ _ _ => rfl
    have hPtr : rn t .x31 (endAddr (min (2*(p+1)) 21)) := by
      have heq : 2*p+1 = min (2*(p+1)) 21 := by omega
      rw [← heq]
      exact hb31
    have hcost : 1 + Digits.digitMax v = wotsPairCost p := by
      subst h10
      simp [wotsPairCost, Digits.digitMax, v]
    refine ⟨t, _, (hsa.trans hsb).trans step, ?_, htpc,
      ⟨hbR.x5, hbR.x8, hbR.x9, hbR.x18, hbR.x19, hbR.x20, hbR.x21, hbR.x22,
        hbR.x25, hbR.x26, hbR.x27⟩, htp, hPtr, ?_, ?_, ?_⟩
    · change cb.Fits 2500 19000 (Digits.digitMax v) (Digits.digitMax v) at hcb
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hcb
      exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
        by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩
    · intro c hc
      have hv : c = v := Fin.ext (by have := c.isLt; dsimp [v]; omega)
      subst c
      exact htf.node (by dsimp only [endAddr, v]; omega) id id hbEnd
    · intro heq c hc
      have hv : c = v := Fin.ext (by have := c.isLt; dsimp [v]; omega)
      subst c
      exact htf.node (by dsimp only [v]; omega) id id (hbSig heq)
    · refine (haf.weaken (fun _ hw => Or.inl hw)).trans
        ((hbf.weaken ?_).trans (htf.weaken (fun _ hw => hw.elim)))
      intro addr hw
      dsimp only [slot, endAddr] at *
      omega

private structure PairsInv (h : Hash) (sk : SecretKey) (l f goal sig : Nat)
    (tree : Word) (digest : Node) (start : MachineState) (p : Nat) (s : MachineState) : Prop where
  regs : WotsRegs s l f goal sig tree digest
  pc : s.pc = if p < 11 then 0x1410#64 else 0x15a8#64
  pair : rn s .x23 p
  ptr : rn s .x31 (endAddr (min (2*p) 21))
  ends : ∀ c : Fin 21, c.val/2 < p → MemNode s (endAddr c.val) (wotsEndF h sk l f tree c)
  saved : f = goal → ∀ c : Fin 21, c.val/2 < p →
    MemNode s (sig+16*c.val) (wotsSigF h sk l f tree digest c)
  frame : Frame start s (fun a => xmssScratch a ∨ f = goal ∧ sig ≤ a ∧ a < sig+336)

private theorem pairsAdvance (h : Hash) (sk : SecretKey) (l f goal sig : Nat)
    (tree : Word) (digest : Node) (start s : MachineState) (p : Nat) (hp : p < 11)
    (hl : l < 5) (hf : f < 256) (hg : goal < 256) (ha : sig % 8 = 0) (hSig : sig+336 ≤ 0x2000) (hsigLo : 128 ≤ sig)
    (hm : MemNode start 0 (Spec.skSeed sk)) (hA : PairsInv h sk l f goal sig tree digest start p s) :
    ∃ t c, Segment h s t c ∧ c.Fits 5100 38500 (wotsPairCost p) (wotsPairCost p) ∧
      PairsInv h sk l f goal sig tree digest start (p+1) t := by
  have seed := hA.frame.node (a := 0) (by decide) (by omega) (by omega) hm
  have hpc := hA.pc
  rw [if_pos hp] at hpc
  have hptr : rn s .x31 (endAddr (2*p)) := by
    have hq : min (2*p) 21 = 2*p := by omega
    have := hA.ptr
    rw [hq] at this
    exact this
  obtain ⟨t, c, ht, hc, hp', hr, hpR, hptr', hends, hsig, hframe⟩ :=
    wotsPair_exec h sk s l f goal sig p tree digest hl hf hg hp ha hSig hA.regs hpc hA.pair hptr seed
  refine ⟨t, c, ht, hc, hr, hp', hpR, hptr', ?_, ?_, ?_⟩
  · intro j hj
    have := j.isLt
    by_cases he : j.val/2 = p
    · exact hends j he
    · apply hframe.node _ _ _ (hA.ends j (by omega))
      all_goals dsimp only [endAddr]; omega
  · intro he j hj
    have := j.isLt
    by_cases heq : j.val/2 = p
    · exact hsig he j heq
    · apply hframe.node _ _ _ (hA.saved he j (by omega))
      all_goals (try dsimp only [endAddr]); omega
  · exact hA.frame.trans (hframe.weaken (by intro a ha; dsimp only [endAddr] at *; omega))

private theorem wotsPairs (h : Hash) (sk : SecretKey) (s : MachineState) (l f goal sig : Nat)
    (tree : Word) (digest : Node) (hl : l < 5) (hf : f < 256) (hg : goal < 256)
    (ha : sig % 8 = 0) (hSig : sig+336 ≤ 0x2000) (hsigLo : 128 ≤ sig) (hm : MemNode s 0 (Spec.skSeed sk))
    (hr : WotsRegs s l f goal sig tree digest) (hpc : s.pc = 0x1410)
    (hp : rn s .x23 0) (hptr : rn s .x31 (endAddr 0)) :
    ∃ t c, Segment h s t c ∧ c.Fits 56100 423500 1462 1462 ∧
      PairsInv h sk l f goal sig tree digest s 11 t := by
  have init : PairsInv h sk l f goal sig tree digest s 0 s :=
    ⟨hr, hpc, hp, hptr, fun i hi => by omega, fun _ i hi => by omega, Frame.refl s _⟩
  have step (p : Nat) (a : MachineState) (hp : p < 9) (hA : PairsInv h sk l f goal sig tree digest s p a) :
      ∃ t c, Segment h a t c ∧ c.Fits 5100 38500 127 127 ∧ PairsInv h sk l f goal sig tree digest s (p+1) t := by
    obtain ⟨t, c, ht, hc, hh⟩ := pairsAdvance h sk l f goal sig tree digest s a p (by omega)
      hl hf hg ha hSig hsigLo hm hA
    exact ⟨t, c, ht, by simpa only [wotsPairCost, if_pos hp] using hc, hh⟩
  obtain ⟨a, ca, hsa, hca, hai⟩ := countedLoop h _ 5100 38500 127 127 step s init
  obtain ⟨b, cb, hba, hcb, hb⟩ := pairsAdvance h sk l f goal sig tree digest s a 9 (by decide)
    hl hf hg ha hSig hsigLo hm hai
  obtain ⟨t, ct, htb, hct, ht⟩ := pairsAdvance h sk l f goal sig tree digest s b 10 (by decide)
    hl hf hg ha hSig hsigLo hm hb
  exact ⟨t, _, (hsa.trans hba).trans htb, (hca.add hcb).add hct, ht⟩

private def xmssBase : SymState := withRegLit hashBases .x25 0x10000

private theorem xmssBase_state (s : MachineState) (pc : Word)
    (h8 : s.getReg .x8 = 0x2000) (h9 : s.getReg .x9 = 0x2200) (h25 : s.getReg .x25 = 0x10000) :
    xmssBase.toState s pc = s.setPC pc := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact h8.symm | exact h9.symm | exact h25.symm

shrincs_block wotsCompressSetup := pathRun {} Images.signImage 0 282 0x15a8 hashBases
shrincs_block xmssLeafSave := symRunAux {noAlias := true} (signSlice 0x1604 9) 0x1604 9 xmssBase

private theorem wotsCompressHeader (l f : Nat) (hl : l < 5) (hf : f < 256) :
    8#64 ||| (BitVec.ofNat 64 l <<< 8) ||| (BitVec.ofNat 64 f <<< 16) = w0Hdr 0 2 l f 0 0 := by
  have hl' := word_toNat_of_lt l (by omega)
  have hf' := word_toNat_of_lt f (by omega)
  have h₁ := headerField_toNat 8#64 (BitVec.ofNat 64 l) 8 (by decide) (by rw [hl']; omega)
  have h₂ := headerField_toNat (8#64 ||| (BitVec.ofNat 64 l <<< 8)) (BitVec.ofNat 64 f) 16
    (by rw [h₁, hl']; change 8 + l * 256 < 65536; omega) (by rw [hf']; omega)
  apply BitVec.eq_of_toNat_eq
  rw [h₂, h₁, hl', hf']
  simp only [w0Hdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l < 256),
    Nat.mod_eq_of_lt hf, Nat.reduceMod, Nat.reducePow, Nat.reduceMul, Nat.add_zero, Nat.zero_add]
  omega

private def wotsCompressWords (s : MachineState) (i : Fin 48) : Word :=
  if i.val = 0 then 8#64 ||| (s.getReg .x19 <<< 8) ||| (s.getReg .x22 <<< 16)
  else if i.val = 1 then s.getReg .x18
  else if i.val < 44 then s.getMem (BitVec.ofNat 64 (0x2300+8*(i.val-2)))
  else 0

private theorem wotsCompress (h : Hash) (s : MachineState) (l f goal sig : Nat) (tree : Word)
    (digest : Node) (ends : Fin 21 → Node) (hl : l < 5) (hf : f < 256)
    (hr : WotsRegs s l f goal sig tree digest) (hp : s.pc = 0x15a8)
    (hm : ∀ i, MemNode s (endAddr i.val) (ends i)) :
    let ans := h (reqWotsCompress l f tree ends)
    ∃ t, Segment h s t ⟨187, 966, 6, 1⟩ ∧ t.pc = 0x1604 ∧ WotsRegs t l f goal sig tree digest ∧
      MemNode t 0x2200 (loNode ans) ∧ Frame s t hashScratch := by
  dsimp only
  let a := wotsCompressSetup.res.toState s
  let ans := h (reqWotsCompress l f tree ends)
  let t := writeHash a ans
  have hw (i : Fin 48) : MemWord a (0x2000+8*i.val) (wotsCompressWords s i) := by
    fin_cases i <;> rfl
  have hwords : (⟨5, Requests.packWords 48 (wotsCompressWords s)⟩ : Query) =
      reqWotsCompress l f tree ends := by
    unfold reqWotsCompress qBlock6
    apply congrArg (fun words => (⟨5, Requests.packWords 48 words⟩ : Query))
    funext i
    by_cases h₀ : i.val = 0
    · simp [wotsCompressWords, h₀, hr.x19, hr.x22, wotsCompressHeader _ _ hl hf]
    by_cases h₁ : i.val = 1
    · simp [wotsCompressWords, h₀, h₁, hr.x18]
    by_cases h₂ : i.val < 44
    · simp only [wotsCompressWords, h₀, h₁, h₂, ite_false, ite_true, dite_true]
      let j : Fin 21 := ⟨(i.val-2)/2, by omega⟩
      obtain ⟨hm₀, hm₁⟩ := hm j
      split
      · rename_i heven
        have h : 0x2300+8*(i.val-2) = endAddr j.val := by dsimp [j, endAddr]; omega
        rw [h]
        exact hm₀
      · rename_i hodd
        have h : 0x2300+8*(i.val-2) = endAddr j.val + 8 := by dsimp [j, endAddr]; omega
        rw [h]
        exact hm₁
    · simp [wotsCompressWords, h₀, h₁, h₂]
  have h₁₀ : a.getReg .x10 = 0x2000 := rfl
  have h₁₁ : a.getReg .x11 = 384 := rfl
  have h₁₂ : a.getReg .x12 = 0x2200 := rfl
  have step : Segment h s a ⟨186, 186, 0, 0⟩ :=
    Segment.ordinary h (hashBasesSteps wotsCompressSetup hp hr.x8 hr.x9 trivial)
  have hash : Segment h a t ⟨1, 780, 6, 1⟩ := by
    apply Segment.hash h (blocks_ecall wotsCompressSetup s trivial rfl) hr.x5
    · change hashArgumentsValid a = true
      simp [hashArgumentsValid, h₁₀, h₁₁, h₁₂, rangeValid, MEMORY_BYTES]
    · unfold hashInput
      rw [h₁₀,h₁₁]
      change (⟨5, readBuffer a 0x2000 (8*48)⟩ : Query) = _
      rw [readBuffer_packWords _ _ _ (by decide) (by decide) hw]
      exact hwords
  have hf₁ : Frame s a hashScratch := by
    intro addr haddr hout
    apply Result.toState_getMem_frame
    intro p hp
    simp only [wotsCompressSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (apply word_neNat haddr (by decide); omega)
  refine ⟨t, step.trans hash, rfl,
    ⟨hr.x5, rfl, rfl, hr.x18, hr.x19, hr.x20, hr.x21, hr.x22, hr.x25, hr.x26, hr.x27⟩,
    ⟨?_, ?_⟩, hf₁.trans ((hashAtFrame a ans 0x2200 (by decide) h₁₂).weaken (by intro a ha; omega))⟩
  · change (writeHash a ans).getMem 0x2200 = _
    rw [writeHash_getMem, h₁₂]
    rfl
  · change (writeHash a ans).getMem 0x2208 = _
    rw [writeHash_getMem, h₁₂]
    rfl

private abbrev xmssAddr (i : Nat) := 0x10000+16*i

private theorem xmssLeafCommit (h : Hash) (s : MachineState) (l f goal sig : Nat) (tree : Word)
    (digest leaf : Node) (hf : f < 256) (hr : WotsRegs s l f goal sig tree digest)
    (hp : s.pc = 0x1604) (hm : MemNode s 0x2200 leaf) :
    let t := xmssLeafSave.res.toState s
    Segment h s t ⟨9, 9, 0, 0⟩ ∧ t.pc = (if f+1 < 256 then 0x1404#64 else 0x1628#64) ∧
    WotsRegs t l (f+1) goal sig tree digest ∧ MemNode t (xmssAddr f) leaf ∧
    Frame s t (slot (xmssAddr f)) := by
  dsimp only
  let t := xmssLeafSave.res.toState s
  let base := xmssAddr f
  have hbase : s.getReg .x22 <<< (4 : Nat) + 0x10000#64 = BitVec.ofNat 64 base := by
    rw [hr.x22, word_shiftNat, word_addNat, Nat.mul_comm f, Nat.add_comm]
    rfl
  have hhi : s.getReg .x22 <<< (4 : Nat) + 0x10008#64 = BitVec.ofNat 64 (base+8) := by
    change _ + (0x10000#64 + BitVec.ofNat 64 8) = _
    rw [← BitVec.add_assoc, hbase, word_addNat]
  have hb₀ : base < 2 ^ 64 := by dsimp [base, xmssAddr]; omega
  have hb₁ : base + 8 < 2 ^ 64 := by dsimp [base, xmssAddr]; omega
  have ob : xmssLeafSave.res.obligs s := by
    simp only [Result.obligs, xmssLeafSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, show (4#64).toNat % 64 = 4 by decide, hbase, hhi]
    have hv := slotAccess (a := base) (by dsimp [base, xmssAddr]; omega)
      (by unfold MEMORY_BYTES; dsimp [base, xmssAddr]; omega)
    exact ⟨hv.2, word_neNat (by decide) hb₀ (by dsimp [base, xmssAddr]; omega), hv.1⟩
  have step : Segment h s t ⟨9, 9, 0, 0⟩ :=
    Segment.ordinary h (signBlockSteps xmssLeafSave
      (signSlice_code (by decide) (by decide) (by decide))
      (by rw [xmssBase_state s _ hr.x8 hr.x9 hr.x25, ← hp, SignCommon.setPC_self]) ob)
  have hp' : rn t .x22 (f+1) := by
    change s.getReg .x22 + BitVec.ofNat 64 1 = _
    rw [hr.x22, word_addNat]
  have hpc : t.pc = if f+1 < 256 then 0x1404#64 else 0x1628#64 := by
    change (if BitVec.ult (s.getReg .x22 + BitVec.ofNat 64 1) 256#64 then
      E.eval s (.c 0x1404) else E.eval s (.c 0x1628)) = _
    rw [hr.x22, word_addNat]
    simp only [BitVec.ult_iff_lt, word_ltNat (by omega : f+1 < 2 ^ 64) (by decide : 256 < 2 ^ 64), E.eval]
    split <;> rfl
  have hw (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (base+8) then leaf.2 else if addr = BitVec.ofNat 64 base then leaf.1 else s.getMem addr := by
    have h₀ : s.getMem 0x2200#64 = leaf.1 := hm.1
    have h₁ : s.getMem 0x2208#64 = leaf.2 := hm.2
    change (xmssLeafSave.res.toState s).getMem addr = _
    simp only [Result.toState_getMem, xmssLeafSave.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, show (4#64).toNat % 64 = 4 by decide, hbase, hhi, h₀, h₁]
  refine ⟨step, hpc, ⟨hr.x5, rfl, rfl, hr.x18, hr.x19, hr.x20, hr.x21, hp', rfl, hr.x26, hr.x27⟩,
    ⟨?_, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 base) = _
    rw [hw, if_neg (word_neNat hb₀ hb₁ (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (base+8)) = _
    rw [hw, if_pos rfl]
  · intro addr ha hx
    rw [hw, if_neg (word_neNat ha hb₁ (fun he => hx (Or.inr he))),
      if_neg (word_neNat ha hb₀ (fun he => hx (Or.inl he)))]

private theorem xmssLeaf (h : Hash) (sk : SecretKey) (s : MachineState) (l f goal sig : Nat)
    (tree : Word) (digest : Node) (hl : l < 5) (hf : f < 256) (hg : goal < 256)
    (ha : sig % 8 = 0) (hSig : sig+336 ≤ 0x2000) (hsigLo : 128 ≤ sig) (hm : MemNode s 0 (Spec.skSeed sk))
    (hr : WotsRegs s l f goal sig tree digest) (hpc : s.pc = 0x1404) :
    ∃ t c, Segment h s t c ∧ c.Fits 56299 424478 1468 1463 ∧
      t.pc = (if f+1 < 256 then 0x1404#64 else 0x1628#64) ∧ WotsRegs t l (f+1) goal sig tree digest ∧
      MemNode t (xmssAddr f) (Spec.wotsLeafPkF h sk l tree f) ∧
      (f = goal → ∀ i : Fin 21, MemNode t (sig+16*i.val) (wotsSigF h sk l f tree digest i)) ∧
      Frame s t (fun a => xmssScratch a ∨ slot (xmssAddr f) a ∨ f = goal ∧ sig ≤ a ∧ a < sig+336) := by
  let a := wotsLeafInit.res.toState s
  have hsa : Segment h s a ⟨3, 3, 0, 0⟩ :=
    Segment.ordinary h (blockSteps wotsLeafInit hpc trivial)
  have haR : WotsRegs a l f goal sig tree digest :=
    ⟨hr.x5, hr.x8, hr.x9, hr.x18, hr.x19, hr.x20, hr.x21, hr.x22, hr.x25, hr.x26, hr.x27⟩
  obtain ⟨b, cb, hb, hcb, hbI⟩ :=
    wotsPairs h sk a l f goal sig tree digest hl hf hg ha hSig hsigLo hm haR (by rfl) (by rfl) (by rfl)
  let ends := wotsEndF h sk l f tree
  obtain ⟨e, he, hepc, heR, heNode, hef⟩ :=
    wotsCompress h b l f goal sig tree digest ends hl hf hbI.regs hbI.pc
      (fun i => hbI.ends i (by have := i.isLt; omega))
  obtain ⟨ht, htpc, htR, htNode, htf⟩ := xmssLeafCommit h e l f goal sig tree digest _ hf heR hepc heNode
  refine ⟨_, _, ((hsa.trans hb).trans he).trans ht, ?_, htpc, htR, htNode, ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hcb
    exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
      by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩
  · intro hfg i
    have := i.isLt
    have hh := hef.node (a := sig+16*i.val) (by omega) (by omega) (by omega)
      (hbI.saved hfg i (by omega))
    exact htf.node (a := sig+16*i.val) (by omega) (by dsimp only [slot, xmssAddr]; omega)
      (by dsimp only [slot, xmssAddr]; omega) hh
  · have haf : Frame s a (fun _ => False) := fun _ _ _ => rfl
    refine (haf.weaken (fun _ hw => hw.elim)).trans
      ((hbI.frame.weaken ?_).trans ((hef.weaken ?_).trans (htf.weaken ?_)))
    · intro addr ha
      rcases ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inr ha)
    · intro addr ha
      exact Or.inl (by omega)
    · exact fun _ ha => Or.inr (Or.inl ha)

private structure XmssLeaves (h : Hash) (sk : SecretKey) (l goal sig : Nat) (tree : Word) (digest : Node)
    (start : MachineState) (f : Nat) (s : MachineState) : Prop where
  regs : WotsRegs s l f goal sig tree digest
  pc : s.pc = if f < 256 then 0x1404#64 else 0x1628#64
  leaves : NodeRow s 0x10000 f (Spec.wotsLeafPkF h sk l tree)
  saved : goal < f → ∀ i : Fin 21, MemNode s (sig+16*i.val) (wotsSigF h sk l goal tree digest i)
  frame : Frame start s (fun a => xmssScratch a ∨ (0x10000 ≤ a ∧ a < 0x11000) ∨ (sig ≤ a ∧ a < sig+336))

private theorem xmssLeaves_exec (h : Hash) (sk : SecretKey) (s : MachineState) (l goal sig : Nat)
    (tree : Word) (digest : Node) (hl : l < 5) (hg : goal < 256)
    (ha : sig % 8 = 0) (hSig : sig+336 ≤ 0x2000) (hsigLo : 128 ≤ sig) (hm : MemNode s 0 (Spec.skSeed sk))
    (hr : WotsRegs s l 0 goal sig tree digest) (hpc : s.pc = 0x1404) :
    ∃ t c, Segment h s t c ∧ c.Fits (56299*256) (424478*256) (1468*256) (1463*256) ∧
      XmssLeaves h sk l goal sig tree digest s 256 t := by
  refine countedLoop h (XmssLeaves h sk l goal sig tree digest s) 56299 424478 1468 1463 ?_ s ?_
  · intro f a hf hA
    have hseed := hA.frame.node (a := 0) (by decide) (by omega) (by omega) hm
    have hp := hA.pc
    rw [if_pos hf] at hp
    obtain ⟨t, c, ht, hc, hpc, hr, hleaf, hs, hframe⟩ :=
      xmssLeaf h sk a l f goal sig tree digest hl hf hg ha hSig hsigLo hseed hA.regs hp
    refine ⟨t, c, ht, hc, hr, hpc, ?_, ?_, ?_⟩
    · intro i hi
      by_cases her : i = f
      · subst i
        exact hleaf
      · apply hframe.node _ _ _ (hA.leaves i (by omega))
        all_goals dsimp only [xmssAddr, slot] at *; omega
    · intro hgoal i
      by_cases he : f = goal
      · subst f
        exact hs rfl i
      · have := i.isLt
        apply hframe.node _ _ _ (hA.saved (by omega) i)
        all_goals (try dsimp only [xmssAddr, slot] at *); omega
    · exact hA.frame.trans (hframe.weaken (by intro a ha; dsimp only [xmssAddr, slot] at *; omega))
  · exact ⟨hr, hpc, fun _ hi => by omega, fun hi => by omega, Frame.refl s _⟩

private structure XmssTreeRegs (s : MachineState) (tree : Word) (k sig : Nat) : Prop where
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = 0x2000
  x9 : s.getReg .x9 = 0x2200
  x18 : s.getReg .x18 = tree
  x19 : rn s .x19 k
  x20 : rn s .x20 sig
  x25 : s.getReg .x25 = 0x10000

private theorem xmssWordAddr (n : Nat) :
    (BitVec.ofNat 64 n <<< (4 : Nat)) + 0x10000#64 = BitVec.ofNat 64 (xmssAddr n) := by
  rw [word_shiftNat]
  change BitVec.ofNat 64 (n * 16) + BitVec.ofNat 64 0x10000 = _
  rw [word_addNat, Nat.mul_comm n, Nat.add_comm]

shrincs_block xmssNodeRequest := pathRun { noAlias := true } Images.signImage 0 22 0x1668 xmssBase

private theorem xmssNodeRequest_obligs (s : MachineState)
    (hj : s.getReg .x24 < 128#64) : xmssNodeRequest.res.obligs s := by
  simp [Result.obligs, xmssNodeRequest.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
    BinOp.eval, accessValid, rangeValid, MEMORY_BYTES]
  have hj' : (s.getReg .x24).toNat < 128 := hj
  simp only [Nat.shiftLeft_eq]
  repeat' apply And.intro
  all_goals first
    | omega
    | (intro he
       have hn := congrArg (fun w : Word => w.toNat) he
       simp [Nat.shiftLeft_eq] at hn
       omega)


theorem xmssNodeRequest_steps {s : MachineState} (hpc : s.pc = 0x1668)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200)
    (h₂₅ : s.getReg .x25 = 0x10000) (hj : s.getReg .x24 < 128#64) :
    Steps Images.signImage s 21 21 (xmssNodeRequest.res.toState s) := by
  have hh := (pathRun_sound { noAlias := true } Images.signImage 0 s _ _ _ _ xmssNodeRequest
    ((Oblig.all_iff s _).mp (xmssNodeRequest_obligs s hj))).1
  rwa [xmssBase_state s _ h₈ h₉ h₂₅, ← hpc, SignCommon.setPC_self] at hh

private def xmssNodeHeader (k height j : Word) : Word :=
  16#64 ||| (k <<< 8) ||| (height <<< 16) ||| (j <<< 24)

private theorem xmssNodeHeader_eq (k height j : Word)
    (hk : k < 256#64) (hh : height < 256#64) (hj : j < 256#64) :
    xmssNodeHeader k height j = w0Hdr 0 4 k.toNat height.toNat j.toNat 0 := by
  have hk' : k.toNat < 256 := hk
  have hh' : height.toNat < 256 := hh
  have hj' : j.toNat < 256 := hj
  have h₁ := headerField_toNat 16#64 k 8 (by decide) (by omega)
  have h₂ := headerField_toNat (16#64 ||| (k <<< 8)) height 16
    (by rw [h₁]; change 16 + k.toNat * 256 < 65536; omega) (by omega)
  have h₃ := headerField_toNat (16#64 ||| (k <<< 8) ||| (height <<< 16)) j 24
    (by rw [h₂, h₁]; change 16 + k.toNat * 256 + height.toNat * 65536 < 16777216; omega)
    (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [xmssNodeHeader, h₃, h₂, h₁, w0Hdr, BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hh', Nat.mod_eq_of_lt hj',
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega


private theorem xmssNodeRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (xmssNodeRequest.res.toState s) (0x2000 + 8 * i.val)
      (let tree := s.getReg .x24 <<< 5
       ![xmssNodeHeader (s.getReg .x19) (s.getReg .x22) (s.getReg .x24), s.getMem 0x2008,
        s.getMem (tree + 0x10000), s.getMem (tree + 0x10008),
        s.getMem (tree + 0x10010), s.getMem (tree + 0x10018),
        s.getMem 0x2030, s.getMem 0x2038] i) := by
  fin_cases i <;> rfl

theorem xmssNodeRequest_hash (h : Hash) (s : MachineState) (tree : Word) (left right : Node)
    (h₅ : s.getReg .x5 = 0)
    (hk : s.getReg .x19 < 256#64) (hh : s.getReg .x22 < 256#64)
    (hj : s.getReg .x24 < 128#64)
    (htree : s.getMem 0x2008 = tree)
    (hl₀ : s.getMem ((s.getReg .x24 <<< 5) + 0x10000) = left.1)
    (hl₁ : s.getMem ((s.getReg .x24 <<< 5) + 0x10008) = left.2)
    (hr₀ : s.getMem ((s.getReg .x24 <<< 5) + 0x10010) = right.1)
    (hr₁ : s.getMem ((s.getReg .x24 <<< 5) + 0x10018) = right.2)
    (hz₀ : s.getMem 0x2030 = 0) (hz₁ : s.getMem 0x2038 = 0) :
    let q := reqXmssNode (s.getReg .x19).toNat (s.getReg .x22).toNat (s.getReg .x24).toNat
      tree left right
    Segment h (xmssNodeRequest.res.toState s)
      (writeHash (xmssNodeRequest.res.toState s) (h q)) ⟨1, 130, 1, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall xmssNodeRequest s (xmssNodeRequest_obligs s hj) rfl) h₅
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hh' := xmssNodeRequest_words s i
    dsimp only at hh'
    have hidx : s.getReg .x24 < 256#64 := by
      have hh : (s.getReg .x24).toNat < 128 := hj
      change (s.getReg .x24).toNat < 256
      omega
    rw [xmssNodeHeader_eq _ _ _ hk hh hidx, htree, hl₀, hl₁, hr₀, hr₁, hz₀, hz₁] at hh'
    exact hh'

shrincs_block xmssNodeReturn := pathRun { noAlias := true } Images.signImage 0x16dc 8 0x16c0 xmssBase
shrincs_block xmssNodeBranch := symRun {} [0xf97c66e3#32] 0x16dc 1

private theorem xmssNodeReturn_obligs (s : MachineState) (hj : s.getReg .x24 < 128#64) :
    xmssNodeReturn.res.obligs s := by
  simp [Result.obligs, xmssNodeReturn.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
    BinOp.eval, accessValid, rangeValid, MEMORY_BYTES]
  have hj' : (s.getReg .x24).toNat < 128 := hj
  simp only [Nat.shiftLeft_eq]
  repeat' apply And.intro
  all_goals first
    | omega
    | (intro he
       have hn := congrArg (fun w : Word => w.toNat) he
       simp [Nat.shiftLeft_eq] at hn
       omega)

theorem xmssNodeReturn_steps {s : MachineState} (hp : s.pc = 0x16c0)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200)
    (h₂₅ : s.getReg .x25 = 0x10000) (hj : s.getReg .x24 < 128#64) :
    Steps Images.signImage s 7 7 (xmssNodeReturn.res.toState s) := by
  have hh := (pathRun_sound { noAlias := true } Images.signImage 0x16dc s _ _ _ _ xmssNodeReturn
    ((Oblig.all_iff s _).mp (xmssNodeReturn_obligs s hj))).1
  rwa [xmssBase_state s _ h₈ h₉ h₂₅, ← hp, SignCommon.setPC_self] at hh

theorem xmssNodeReturn_mem (s : MachineState) (a : Word) :
    (xmssNodeReturn.res.toState s).getMem a =
      if a = (s.getReg .x24 <<< 4) + 0x10008 then s.getMem 0x2208
      else if a = (s.getReg .x24 <<< 4) + 0x10000 then s.getMem 0x2200
      else s.getMem a := rfl

theorem xmssNodeReturn_index (s : MachineState) :
    (xmssNodeReturn.res.toState s).getReg .x24 = s.getReg .x24 + 1#64 := rfl

private theorem xmssNodeBranch_code : CodeAt Images.signImage 0x16dc [0xf97c66e3#32] := by
  unfold CodeAt
  decide +kernel

theorem xmssNodeBranch_steps {s : MachineState} (hp : s.pc = 0x16dc) :
    Steps Images.signImage s 1 1 (xmssNodeBranch.res.toState s) :=
  symRun_sound xmssNodeBranch xmssNodeBranch_code s hp trivial

theorem xmssNodeBranch_pc (s : MachineState) :
    (xmssNodeBranch.res.toState s).pc =
      if s.getReg .x24 < s.getReg .x23 then 0x1668#64 else 0x16e0#64 := by
  change (if BitVec.ult (s.getReg .x24) (s.getReg .x23) then _ else _) = _
  simp only [BitVec.ult_iff_lt, E.eval]

structure XmssNodeReady (s : MachineState) (tree : Word) : Prop where
  pc : s.pc = 0x1668
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = 0x2000
  x9 : s.getReg .x9 = 0x2200
  x25 : s.getReg .x25 = 0x10000
  treeIndex : s.getReg .x19 < 256#64
  height : s.getReg .x22 < 256#64
  nodeIndex : s.getReg .x24 < 128#64
  treeWord : s.getMem 0x2008 = tree
  zero0 : s.getMem 0x2030 = 0
  zero1 : s.getMem 0x2038 = 0

def xmssNodeQuery (s : MachineState) (tree : Word) : Query :=
  let a := s.getReg .x24 <<< 5
  reqXmssNode (s.getReg .x19).toNat (s.getReg .x22).toNat (s.getReg .x24).toNat tree
    (s.getMem (a + 0x10000), s.getMem (a + 0x10008))
    (s.getMem (a + 0x10010), s.getMem (a + 0x10018))

private def xmssNodeNext (h : Hash) (s : MachineState) (tree : Word) : MachineState :=
  xmssNodeBranch.res.toState
    (xmssNodeReturn.res.toState
      (writeHash (xmssNodeRequest.res.toState s) (h (xmssNodeQuery s tree))))

private theorem xmssNodeNext_exec (h : Hash) (s : MachineState) (tree : Word)
    (ready : XmssNodeReady s tree) :
    Segment h s (xmssNodeNext h s tree) ⟨30, 159, 1, 1⟩ := by
  let a := xmssNodeRequest.res.toState s
  let b := writeHash a (h (xmssNodeQuery s tree))
  let c := xmssNodeReturn.res.toState b
  have h₁ : Segment h s a ⟨21, 21, 0, 0⟩ :=
    Segment.ordinary h (xmssNodeRequest_steps ready.pc ready.x8 ready.x9 ready.x25 ready.nodeIndex)
  have h₂ : Segment h a b ⟨1, 130, 1, 1⟩ :=
    xmssNodeRequest_hash h s tree _ _ ready.x5 ready.treeIndex ready.height ready.nodeIndex
      ready.treeWord rfl rfl rfl rfl ready.zero0 ready.zero1
  have hb : b.getReg .x24 < 128#64 := ready.nodeIndex
  have h₃ : Segment h b c ⟨7, 7, 0, 0⟩ :=
    Segment.ordinary h (xmssNodeReturn_steps (by rfl) (by rfl) (by rfl) (by rfl) hb)
  exact ((h₁.trans h₂).trans h₃).trans
    (Segment.ordinary h (xmssNodeBranch_steps (by rfl : c.pc = 0x16dc)))

private theorem xmssNodeNext_mem (h : Hash) (s : MachineState) (tree : Word) (j : Nat)
    (hj : rn s .x24 j) (hb : j < 128) :
    let ans := h (xmssNodeQuery s tree)
    let t := xmssNodeNext h s tree
    MemNode t (xmssAddr j) (loNode ans) ∧
    Frame s t (fun a => hashScratch a ∨ slot (xmssAddr j) a) := by
  dsimp only
  let a := xmssNodeRequest.res.toState s
  let ans := h (xmssNodeQuery s tree)
  let b := writeHash a ans
  let t := xmssNodeNext h s tree
  have ha : Frame s a hashScratch := by
    intro addr haddr hout
    apply Result.toState_getMem_frame
    intro p hp
    simp only [xmssNodeRequest.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply word_neNat haddr (by decide) <;> omega
  have hf : Frame s b hashScratch := ha.trans ((hashAtFrame a ans 0x2200 (by decide) rfl).weaken (by intro a ha; omega))
  have hbase : s.getReg .x24 <<< (4 : Nat) + 0x10000#64 = BitVec.ofNat 64 (xmssAddr j) := by
    rw [hj, xmssWordAddr]
  have hend : s.getReg .x24 <<< (4 : Nat) + 0x10008#64 = BitVec.ofNat 64 (xmssAddr j + 8) := by
    change _ + (0x10000#64 + BitVec.ofNat 64 8) = _
    rw [← BitVec.add_assoc, hbase, word_addNat]
  have hw (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (xmssAddr j + 8) then (loNode ans).2
      else if addr = BitVec.ofNat 64 (xmssAddr j) then (loNode ans).1
      else b.getMem addr := by
    change (xmssNodeReturn.res.toState b).getMem addr = _
    rw [xmssNodeReturn_mem, show b.getReg .x24 = s.getReg .x24 by rfl]
    change (if addr = (s.getReg .x24 <<< (4 : Nat)) + 0x10008#64 then _
      else if addr = (s.getReg .x24 <<< (4 : Nat)) + 0x10000#64 then _ else _) = _
    rw [hend, hbase]
    have w₀ : b.getMem 0x2200 = (loNode ans).1 := by
      change (writeHash a ans).getMem 0x2200 = _
      rw [writeHash_getMem, show a.getReg .x12 = 0x2200 by rfl]
      rfl
    have w₁ : b.getMem 0x2208 = (loNode ans).2 := by
      change (writeHash a ans).getMem 0x2208 = _
      rw [writeHash_getMem, show a.getReg .x12 = 0x2200 by rfl]
      rfl
    rw [w₀, w₁]
  have h₀ : xmssAddr j < 2 ^ 64 := by dsimp only [xmssAddr]; omega
  have h₁ : xmssAddr j + 8 < 2 ^ 64 := by dsimp only [xmssAddr]; omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 (xmssAddr j)) = _
    rw [hw, if_neg (word_neNat h₀ h₁ (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (xmssAddr j + 8)) = _
    rw [hw, if_pos rfl]
  · intro addr ha' hout
    change t.getMem _ = _
    rw [hw, if_neg (word_neNat ha' h₁ (by omega)), if_neg (word_neNat ha' h₀ (by omega))]
    exact hf _ ha' (by tauto)

private structure XmssLevelRegs (s : MachineState) (tree : Word) (k sig lvl count idx : Nat) : Prop where
  treeRegs : XmssTreeRegs s tree k sig
  height : rn s .x22 lvl
  countReg : rn s .x23 count
  target : rn s .x21 idx
  treeWord : s.getMem 0x2008 = tree
  zero0 : s.getMem 0x2030 = 0
  zero1 : s.getMem 0x2038 = 0

private def xmssMerkle (h : Hash) (sk : SecretKey) (tree : Word) (k : Fin 5) :=
  Spec.merkleNodeF (Spec.xmssCombineF h k.val tree) (Spec.wotsLeafPkF h sk k.val tree)

private theorem xmssNodeAdvance (h : Hash) (sk : SecretKey) (s : MachineState) (tree : Word)
    (k : Fin 5) (sig lv count idx j : Nat) (hl : lv < 8) (hc : count ≤ 128) (hj : j < count)
    (hr : XmssLevelRegs s tree k.val sig (lv + 1) count idx)
    (hp : s.pc = 0x1668) (hi : rn s .x24 j)
    (children : MemNode s (xmssAddr (2*j)) (xmssMerkle h sk tree k lv (2*j)) ∧
      MemNode s (xmssAddr (2*j+1)) (xmssMerkle h sk tree k lv (2*j+1))) :
    let t := xmssNodeNext h s tree
    Segment h s t ⟨30, 159, 1, 1⟩ ∧ XmssLevelRegs t tree k.val sig (lv + 1) count idx ∧
      rn t .x24 (j + 1) ∧ t.pc = (if j + 1 < count then 0x1668#64 else 0x16e0#64) ∧
      MemNode t (xmssAddr j) (xmssMerkle h sk tree k (lv+1) j) ∧
      Frame s t (fun a => hashScratch a ∨ slot (xmssAddr j) a) := by
  dsimp only
  let t := xmssNodeNext h s tree
  have hk := k.isLt
  have hK : (s.getReg .x19).toNat = k.val := by rw [hr.treeRegs.x19, word_toNat_of_lt _ (by omega)]
  have hL : (s.getReg .x22).toNat = lv + 1 := by rw [hr.height, word_toNat_of_lt _ (by omega)]
  have hJ : (s.getReg .x24).toNat = j := by rw [hi, word_toNat_of_lt _ (by omega)]
  have ready : XmssNodeReady s tree :=
    ⟨hp, hr.treeRegs.x5, hr.treeRegs.x8, hr.treeRegs.x9, hr.treeRegs.x25,
      by change (s.getReg .x19).toNat < 256; omega,
      by change (s.getReg .x22).toNat < 256; omega,
      by change (s.getReg .x24).toNat < 128; omega, hr.treeWord, hr.zero0, hr.zero1⟩
  obtain ⟨hm, hf⟩ := xmssNodeNext_mem h s tree j hi (by omega)
  have hidx : rn t .x24 (j + 1) := by
    change s.getReg .x24 + BitVec.ofNat 64 1 = _
    rw [hi, word_addNat]
  have hpc : t.pc = if j + 1 < count then 0x1668#64 else 0x16e0#64 := by
    change (xmssNodeBranch.res.toState _).pc = _
    rw [xmssNodeBranch_pc]
    have i : (xmssNodeReturn.res.toState
        (writeHash (xmssNodeRequest.res.toState s) (h (xmssNodeQuery s tree)))).getReg .x24 =
          BitVec.ofNat 64 (j + 1) := hidx
    rw [i, show (xmssNodeReturn.res.toState
        (writeHash (xmssNodeRequest.res.toState s) (h (xmssNodeQuery s tree)))).getReg .x23 =
          s.getReg .x23 by rfl, hr.countReg]
    simp only [word_ltNat (by omega : j+1 < 2^64) (by omega : count < 2^64)]
  have hQuery : xmssNodeQuery s tree =
      reqXmssNode k.val (lv + 1) j tree (xmssMerkle h sk tree k lv (2*j))
        (xmssMerkle h sk tree k lv (2*j+1)) := by
    unfold xmssNodeQuery
    dsimp only
    rw [hK, hL, hJ, hi, word_shiftNat]
    have wordAddr (o : Nat) : BitVec.ofNat 64 (j * 2^5) + BitVec.ofNat 64 (0x10000 + o) =
        BitVec.ofNat 64 (xmssAddr (2*j) + o) := by
      rw [word_addNat]
      congr 1
      dsimp only [xmssAddr]
      omega
    change reqXmssNode k.val (lv+1) j tree
      (s.getMem (BitVec.ofNat 64 (j*2^5) + BitVec.ofNat 64 (0x10000+0)),
       s.getMem (BitVec.ofNat 64 (j*2^5) + BitVec.ofNat 64 (0x10000+8)))
      (s.getMem (BitVec.ofNat 64 (j*2^5) + BitVec.ofNat 64 (0x10000+16)),
       s.getMem (BitVec.ofNat 64 (j*2^5) + BitVec.ofNat 64 (0x10000+24))) = _
    rw [wordAddr 0, wordAddr 8, wordAddr 16, wordAddr 24, Nat.add_zero]
    have he₀ : xmssAddr (2*j) + 16 = xmssAddr (2*j+1) := by dsimp only [xmssAddr]; omega
    have he₁ : xmssAddr (2*j) + 24 = xmssAddr (2*j+1) + 8 := by dsimp only [xmssAddr]; omega
    rw [he₀, he₁]
    have m₀ : s.getMem (BitVec.ofNat 64 (xmssAddr (2*j))) = _ := children.1.1
    have m₁ : s.getMem (BitVec.ofNat 64 (xmssAddr (2*j)+8)) = _ := children.1.2
    have m₂ : s.getMem (BitVec.ofNat 64 (xmssAddr (2*j+1))) = _ := children.2.1
    have m₃ : s.getMem (BitVec.ofNat 64 (xmssAddr (2*j+1)+8)) = _ := children.2.2
    simp only [Nat.add_zero, m₀, m₁, m₂, m₃]
  have keep (addr : Nat) (ha : 0x2008 ≤ addr) (hb : addr ≤ 0x2038)
      (hx : addr = 0x2008 ∨ addr = 0x2030 ∨ addr = 0x2038) :
      t.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr) := by
    let a := xmssNodeRequest.res.toState s
    let b := writeHash a (h (xmssNodeQuery s tree))
    change (xmssNodeReturn.res.toState b).getMem _ = _
    rw [xmssNodeReturn_mem]
    have hbase : (b.getReg .x24 <<< (4 : Nat)) + 0x10000 = BitVec.ofNat 64 (xmssAddr j) :=
      (congrArg (fun w : Word => (w <<< (4 : Nat)) + 0x10000) hi).trans (xmssWordAddr j)
    have hend : (b.getReg .x24 <<< (4 : Nat)) + 0x10008 = BitVec.ofNat 64 (xmssAddr j + 8) := by
      change _ + ((0x10000 : Word) + BitVec.ofNat 64 8) = _
      rw [← BitVec.add_assoc, hbase, word_addNat]
    have hne (i : Nat) (hi₀ : 0x10000 ≤ i) (hi₁ : i < 2 ^ 64) :
        BitVec.ofNat 64 addr ≠ BitVec.ofNat 64 i :=
      word_neNat (by omega) hi₁ (by omega)
    rw [hbase, hend, if_neg (hne _ (by dsimp only [xmssAddr]; omega) (by dsimp only [xmssAddr]; omega)),
      if_neg (hne _ (by dsimp only [xmssAddr]; omega) (by dsimp only [xmssAddr]; omega))]
    change (writeHash a _).getMem _ = _
    rw [writeHash_getMem, show a.getReg .x12 = 0x2200 by rfl]
    have hh : a.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr) := by
      apply Result.toState_getMem_frame
      intro p hp
      simp only [xmssNodeRequest.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply word_neNat (by omega) (by decide) <;> omega
    change (if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2218 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2210 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2208 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2200 then _ else _) = _
    have far (i : Nat) (hi : 0x2200 ≤ i ∧ i ≤ 0x2218) :
        BitVec.ofNat 64 addr ≠ BitVec.ofNat 64 i := word_neNat (by omega) (by omega) (by omega)
    rw [if_neg (far 0x2218 (by decide)), if_neg (far 0x2210 (by decide)),
      if_neg (far 0x2208 (by decide)), if_neg (far 0x2200 (by decide))]
    exact hh
  rw [hQuery] at hm
  exact ⟨xmssNodeNext_exec h s tree ready,
    ⟨⟨hr.treeRegs.x5, rfl, rfl, hr.treeRegs.x18, hr.treeRegs.x19, hr.treeRegs.x20, rfl⟩,
      hr.height, hr.countReg, hr.target,
      (keep 0x2008 (by decide) (by decide) (by decide)).trans hr.treeWord,
      (keep 0x2030 (by decide) (by decide) (by decide)).trans hr.zero0,
      (keep 0x2038 (by decide) (by decide) (by decide)).trans hr.zero1⟩,
    hidx, hpc, hm, hf⟩

private structure XmssNodeInv (h : Hash) (sk : SecretKey) (tree : Word) (k : Fin 5)
    (sig lv count idx : Nat) (a : MachineState) (j : Nat) (s : MachineState) : Prop where
  regs : XmssLevelRegs s tree k.val sig (lv + 1) count idx
  pos : rn s .x24 j
  pc : s.pc = if j < count then 0x1668#64 else 0x16e0#64
  row : FoldRow s 0x10000 count j (xmssMerkle h sk tree k lv) (xmssMerkle h sk tree k (lv+1))
  frame : Frame a s (fun a => hashScratch a ∨ 0x10000 ≤ a ∧ a < 0x11000)

private theorem xmssNodes (h : Hash) (sk : SecretKey) (tree : Word) (k : Fin 5)
    (sig lv count idx : Nat) (s : MachineState) (hl : lv < 8) (hc : count ≤ 128)
    (hr : XmssLevelRegs s tree k.val sig (lv + 1) count idx)
    (hp : s.pc = if 0 < count then 0x1668#64 else 0x16e0#64) (hi : rn s .x24 0)
    (nodes : NodeRow s 0x10000 (2*count) (xmssMerkle h sk tree k lv)) :
    ∃ t c, Segment h s t c ∧ c.Fits (30 * count) (159 * count) count count ∧
      XmssLevelRegs t tree k.val sig (lv + 1) count idx ∧ t.pc = 0x16e0 ∧
      NodeRow t 0x10000 count (xmssMerkle h sk tree k (lv+1)) ∧
      Frame s t (fun a => hashScratch a ∨ 0x10000 ≤ a ∧ a < 0x11000) := by
  have init : XmssNodeInv h sk tree k sig lv count idx s 0 s :=
    ⟨hr, hi, hp, fun j hj => by simpa only [if_neg (Nat.not_lt_zero _)] using nodes j hj, Frame.refl s _⟩
  have step (j : Nat) (a : MachineState) (hj : j < count) (ha : XmssNodeInv h sk tree k sig lv count idx s j a) :
      ∃ t c, Segment h a t c ∧ c.Fits 30 159 1 1 ∧ XmssNodeInv h sk tree k sig lv count idx s (j+1) t := by
    obtain ⟨hs, hreg, hidx, hpc, hnode, hf⟩ := xmssNodeAdvance h sk a tree k sig lv count idx j hl hc hj ha.regs
      (by have he := ha.pc; rw [if_pos hj] at he; exact he) ha.pos (ha.row.children hj)
    refine ⟨_, _, hs, by decide, hreg, hidx, hpc,
      ha.row.next hj (by omega) (fun _ _ _ => by omega) hnode hf, ?_⟩
    exact ha.frame.trans (hf.weaken (by intro a hw; dsimp only [slot, xmssAddr] at *; omega))
  obtain ⟨t, c, ht, hcost, hf⟩ := countedLoop h _ 30 159 1 1 step s init
  exact ⟨t, c, ht, by simpa only [Nat.one_mul] using hcost, hf.regs,
    by have he := hf.pc; rw [if_neg (Nat.lt_irrefl _)] at he; exact he, hf.row.finish, hf.frame⟩

shrincs_block xmssAuthSave := pathRun {noAlias := true} Images.signImage 0x1668 11 0x1640 xmssBase
shrincs_block xmssLevelAdvance := symRun {} (signSlice 0x16e0 4) 0x16e0 4

private theorem protectNode {s t : MachineState} {p : Nat → Prop} {a : Nat} {n : Node}
    (h : Frame s t p) (hbound : a + 8 < 2 ^ 64)
    (hNo : ∀ b, a ≤ b → b ≤ a + 8 → ¬ p b) (hm : MemNode s a n) : MemNode t a n :=
  h.node hbound (hNo a (by omega) (by omega)) (hNo (a+8) (by omega) (by omega)) hm

private theorem xmssAuth (h : Hash) (s : MachineState) (tree : Word)
    (k sig lvl count idx : Nat) (hs : sig + 16 ≤ 0x2000) (ha : sig % 8 = 0)
    (hi : idx < 2 * count) (hc : 0 < count) (hb : count ≤ 128)
    (hp : s.pc = 0x1640) (hr : XmssLevelRegs s tree k sig lvl count idx)
    (hsibling : idx ^^^ 1 < 2 * count)
    (node : Node) (hm : MemNode s (xmssAddr (idx ^^^ 1)) node) :
    let t := xmssAuthSave.res.toState s
    Segment h s t ⟨10, 10, 0, 0⟩ ∧ t.pc = (if 0 < count then 0x1668#64 else 0x16e0#64) ∧
    XmssLevelRegs t tree k (sig + 16) lvl count (idx / 2) ∧ rn t .x24 0 ∧ MemNode t sig node ∧
    Frame s t (slot sig) := by
  dsimp only
  let t := xmssAuthSave.res.toState s
  let j := idx ^^^ 1
  have b₀ : xmssAddr j < 2^64 := by dsimp only [xmssAddr, j]; omega
  have b₁ : xmssAddr j + 8 < 2^64 := by dsimp only [xmssAddr, j]; omega
  have hs₀ : sig < 2^64 := by omega
  have hs₁ : sig + 8 < 2^64 := by omega
  have hidx : (s.getReg .x21 ^^^ 1#64) = BitVec.ofNat 64 j := by
    rw [hr.target]
    exact word_xor_ofNat idx 1 (by omega) (by decide)
  have hlo : (s.getReg .x21 ^^^ 1#64) <<< (4 : Nat) + 0x10000#64 =
      BitVec.ofNat 64 (xmssAddr j) := by rw [hidx, xmssWordAddr]
  have hhi : (s.getReg .x21 ^^^ 1#64) <<< (4 : Nat) + 0x10008#64 =
      BitVec.ofNat 64 (xmssAddr j + 8) := by
    change _ + (0x10000#64 + BitVec.ofNat 64 8) = _
    rw [← BitVec.add_assoc, hlo, word_addNat]
  have sigHi : s.getReg .x20 + 8#64 = BitVec.ofNat 64 (sig+8) := by
    rw [hr.treeRegs.x20]
    exact word_addNat sig 8
  have ob : xmssAuthSave.res.obligs s := by
    simp only [Result.obligs, xmssAuthSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, show (4#64).toNat % 64 = 4 by decide, hlo, hhi, sigHi, hr.treeRegs.x20]
    obtain ⟨v₀, v₁⟩ := slotAccess (a := sig) ha (by unfold MEMORY_BYTES; omega)
    obtain ⟨q₀, q₁⟩ := slotAccess (a := xmssAddr j) (by dsimp only [xmssAddr]; omega)
      (by unfold MEMORY_BYTES; dsimp only [xmssAddr, j]; omega)
    change accessValid (BitVec.ofNat 64 sig + BitVec.ofNat 64 8) 8 = true ∧ _
    rw [word_addNat]
    exact ⟨v₁, word_neNat b₁ hs₀ (by dsimp only [xmssAddr]; omega), q₁, v₀, q₀⟩
  have hsteps := (pathRun_sound {noAlias := true} Images.signImage 0x1668 s _ _ _ _ xmssAuthSave
    ((Oblig.all_iff s _).mp ob)).1
  rw [xmssBase_state s _ hr.treeRegs.x8 hr.treeRegs.x9 hr.treeRegs.x25, ← hp, SignCommon.setPC_self] at hsteps
  have mem (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 (sig+8) then node.2
      else if a = BitVec.ofNat 64 sig then node.1 else s.getMem a := by
    have hm₀ : s.getMem (BitVec.ofNat 64 (xmssAddr j)) = node.1 := hm.1
    have hm₁ : s.getMem (BitVec.ofNat 64 (xmssAddr j + 8)) = node.2 := hm.2
    change (xmssAuthSave.res.toState s).getMem a = _
    simp only [Result.toState_getMem, xmssAuthSave.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, show (4#64).toNat % 64 = 4 by decide, hlo, hhi, sigHi, hr.treeRegs.x20, hm₀, hm₁, show BitVec.ofNat 64 sig + 8#64 = BitVec.ofNat 64 (sig+8) from word_addNat sig 8]
  have hf : Frame s t (slot sig) := by
    intro a ha hn
    rw [mem, if_neg (word_neNat ha hs₁ (fun he => hn (Or.inr he))),
      if_neg (word_neNat ha hs₀ (fun he => hn (Or.inl he)))]
  have hs' : rn t .x20 (sig+16) := by
    change s.getReg .x20 + BitVec.ofNat 64 16 = _
    rw [hr.treeRegs.x20, word_addNat]
  have hi' : rn t .x21 (idx/2) := by
    change s.getReg .x21 >>> (1 : Nat) = _
    rw [hr.target, word_ushift_ofNat idx 1 (by omega)]
    rfl
  refine ⟨Segment.ordinary h hsteps, by rw [if_pos hc]; rfl,
    ⟨⟨hr.treeRegs.x5, rfl, rfl, hr.treeRegs.x18, hr.treeRegs.x19, hs', rfl⟩,
      hr.height, hr.countReg, hi', ?_, ?_, ?_⟩, rfl, ⟨?_, ?_⟩, hf⟩
  · exact (hf 0x2008 (by decide) (by dsimp only [slot]; omega)).trans hr.treeWord
  · exact (hf 0x2030 (by decide) (by dsimp only [slot]; omega)).trans hr.zero0
  · exact (hf 0x2038 (by decide) (by dsimp only [slot]; omega)).trans hr.zero1
  · change t.getMem (BitVec.ofNat 64 sig) = _
    rw [mem, if_neg (word_neNat hs₀ hs₁ (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (sig+8)) = _
    rw [mem, if_pos rfl]

private theorem xmssLevel (h : Hash) (sk : SecretKey) (s : MachineState) (tree : Word) (k : Fin 5)
    (sig lv rem idx : Nat) (hl : lv < 8) (hrm : rem ≤ 7) (hi : idx < 2 ^ (rem + 1))
    (hs : sig + 16 ≤ 0x2000) (ha : sig % 8 = 0) (hp : s.pc = 0x1640)
    (hr : XmssLevelRegs s tree k.val sig (lv+1) (2^rem) idx)
    (nodes : NodeRow s 0x10000 (2^(rem+1)) (xmssMerkle h sk tree k lv)) :
    ∃ t c, Segment h s t c ∧ c.Fits (14 + 30 * 2^rem) (14 + 159 * 2^rem) (2^rem) (2^rem) ∧
      t.pc = (if lv + 1 < 8 then 0x1640#64 else 0x16f0#64) ∧
      XmssLevelRegs t tree k.val (sig+16) (lv+2) (2^rem/2) (idx/2) ∧
      NodeRow t 0x10000 (2^rem) (xmssMerkle h sk tree k (lv+1)) ∧
      MemNode t sig (xmssMerkle h sk tree k lv (idx ^^^ 1)) ∧
      Frame s t (fun a => hashScratch a ∨ (0x10000 ≤ a ∧ a < 0x11000) ∨ slot sig a) := by
  have hc : 2^rem ≤ 128 := Nat.pow_le_pow_right (by decide) hrm
  have hcp : 0 < 2^rem := Nat.two_pow_pos _
  have hn : 2 ^ (rem + 1) = 2 * 2^rem := by rw [pow_succ, Nat.mul_comm]
  have hsib := sibling_lt hi
  have aidx : idx < 2 * 2^rem := hn ▸ hi
  have asib : idx ^^^ 1 < 2 * 2^rem := hn ▸ hsib
  obtain ⟨hstep, hpc, har, haidx, hsave, haf⟩ := xmssAuth h s tree k.val sig (lv+1) (2^rem) idx
    hs ha aidx hcp hc hp hr asib _ (nodes (idx ^^^ 1) hsib)
  let a := xmssAuthSave.res.toState s
  have anodes : NodeRow a 0x10000 (2*2^rem) (xmssMerkle h sk tree k lv) := by
    intro i hi'
    exact protectNode haf (by omega) (by intro j hj hj' hbad; dsimp only [slot] at hbad; omega)
      (nodes i (hn.symm ▸ hi'))
  obtain ⟨b, cb, hsb, hcb, hbr, hbpc, hbn, hbf⟩ :=
    xmssNodes h sk tree k (sig+16) lv (2^rem) (idx/2) a hl hc har hpc haidx anodes
  let t := xmssLevelAdvance.res.toState b
  have hst : Segment h b t ⟨4, 4, 0, 0⟩ := Segment.ordinary h (symRun_sound xmssLevelAdvance
    (signSlice_code (by decide) (by decide) (by decide)) b hbpc trivial)
  have htl : rn t .x22 (lv+2) := by
    change b.getReg .x22 + BitVec.ofNat 64 1 = _
    rw [hbr.height, word_addNat]
  have htc : rn t .x23 (2^rem/2) := by
    change b.getReg .x23 >>> (1 : Nat) = _
    rw [hbr.countReg, word_ushift_ofNat _ _ (by omega)]
    rfl
  have htpc : t.pc = if lv+1 < 8 then 0x1640#64 else 0x16f0#64 := by
    change (if BitVec.ult (b.getReg .x22 + BitVec.ofNat 64 1) 9#64 then
      E.eval b (.c 0x1640) else E.eval b (.c 0x16f0)) = _
    rw [hbr.height, word_addNat]
    have hlt : lv + 1 + 1 < 9 ↔ lv + 1 < 8 := by omega
    simp only [E.eval, BitVec.ult_iff_lt, word_ltNat (by omega : lv+1+1 < 2^64) (by decide : 9 < 2^64), hlt]
    split <;> rfl
  refine ⟨t, _, (hstep.trans hsb).trans hst, ?_, htpc,
    ⟨⟨hbr.treeRegs.x5, hbr.treeRegs.x8, hbr.treeRegs.x9, hbr.treeRegs.x18, hbr.treeRegs.x19,
      hbr.treeRegs.x20, hbr.treeRegs.x25⟩, htl, htc, hbr.target, hbr.treeWord, hbr.zero0, hbr.zero1⟩,
    hbn, protectNode hbf (by omega) (by intro j hj hj' hbad; omega) hsave, ?_⟩
  · obtain ⟨hs', hc', hblocks, hcalls⟩ := hcb
    exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
      by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩
  · apply (haf.weaken ?_).trans (hbf.weaken ?_)
    · exact fun _ hh => Or.inr (Or.inr hh)
    · intro a ha
      rcases ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)

private theorem xmssLevels (h : Hash) (sk : SecretKey) (tree : Word) (k : Fin 5)
    (sig target : Nat) (htarget : target < 256) (hs : sig + 128 ≤ 0x2000) (ha : sig % 8 = 0) :
    ∀ (rem lv : Nat) (s : MachineState), lv + rem = 8 →
    let idx := target / 2^lv
    let pos := sig + 16*lv
    s.pc = (if lv < 8 then 0x1640#64 else 0x16f0#64) →
    XmssLevelRegs s tree k.val pos (lv+1) (2^rem / 2) idx →
    NodeRow s 0x10000 (2^rem) (xmssMerkle h sk tree k lv) →
    ∃ t c, Segment h s t c ∧
      c.Fits (14*rem + 30*(2^rem-1)) (14*rem + 159*(2^rem-1)) (2^rem-1) (2^rem-1) ∧
      t.pc = 0x16f0 ∧ XmssTreeRegs t tree k.val (sig+128) ∧
      MemNode t 0x10000 (xmssMerkle h sk tree k 8 0) ∧
      (∀ i : Fin 8, lv ≤ i.val → MemNode t (sig + 16*i.val)
        (xmssMerkle h sk tree k i.val ((target / 2^i.val) ^^^ 1))) ∧
      Frame s t (fun a => hashScratch a ∨ (0x10000 ≤ a ∧ a < 0x11000) ∨
        (sig + 16*lv ≤ a ∧ a < sig + 128)) := by
  intro rem
  induction rem with
  | zero =>
    intro lv s hl
    have hv : lv = 8 := by omega
    subst lv
    dsimp only
    intro hp hr hn
    exact ⟨s, _, Segment.refl h s, by decide, hp, hr.treeRegs, hn 0 (by decide),
      fun i hi => by have := i.isLt; omega, Frame.refl s _⟩
  | succ rem ih =>
    intro lv s hl
    dsimp only
    intro hp hr hn
    have hlv : lv < 8 := by omega
    have hrm : rem ≤ 7 := by omega
    have hpw : 2 ^ (rem+1) / 2 = 2^rem := by
      rw [pow_succ]
      omega
    have hidx : target / 2^lv < 2^(rem+1) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      rw [← pow_add, show rem+1+lv = 8 by omega]
      exact htarget
    rw [if_pos hlv] at hp
    have hr' : XmssLevelRegs s tree k.val (sig + 16*lv) (lv+1) (2^rem) (target / 2^lv) := by
      rwa [hpw] at hr
    obtain ⟨a, c, hsa, hca, hpc, hreg, hnodes, hsave, hframe⟩ :=
      xmssLevel h sk s tree k (sig+16*lv) lv rem (target/2^lv) hlv hrm hidx (by omega) (by omega) hp hr' hn
    have htarg : target / 2^lv / 2 = target / 2^(lv+1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have hsig : sig + 16*lv + 16 = sig + 16*(lv+1) := by omega
    rw [htarg, hsig] at hreg
    obtain ⟨t, d, hsd, hcd, htp, htr, hroot, hauth, htf⟩ :=
      ih (lv+1) a (by omega) hpc hreg hnodes
    refine ⟨t, _, hsa.trans hsd, ?_, htp, htr, hroot, ?_, ?_⟩
    · have hpos := Nat.two_pow_pos rem
      have hh := hca.add hcd
      simp only [Nat.mul_succ, pow_succ]
      have hcount : 2^rem + (2^rem - 1) = 2^rem * 2 - 1 := by omega
      refine ⟨?_, ?_, hh.2.2.1.trans hcount, hh.2.2.2.trans hcount⟩
      · have := hh.1
        omega
      · have := hh.2.1
        omega
    · intro i hi
      by_cases he : i.val = lv
      · rw [he]
        exact protectNode htf (by omega) (by intro addr ha hb hd; omega) hsave
      · exact hauth i (by omega)
    · apply (hframe.weaken ?_).trans (htf.weaken ?_)
      all_goals intro a ha; dsimp only [slot] at *; omega



private abbrev htSigAddr (l : Nat) := 0xa20 + 464*l
private abbrev ctrWord (l : Nat) := if l < 4 then 4912 else 4920
private abbrev ctrOffset (l : Nat) := if l < 4 then 2*l else 0

def HtCounter (s : MachineState) (l : Fin 5) (counter : BitVec 16) : Prop :=
  readBuffer s (4912+2*l.val) 2 = counter

private theorem readCounter_word (s : MachineState) (l : Fin 5) :
    readBuffer s (4912 + 2*l.val) 2 =
      (s.getMem (BitVec.ofNat 64 (ctrWord l.val))).extractLsb' (8*ctrOffset l.val) 16 := by
  have h := l.isLt
  have hsum : ctrWord l.val + ctrOffset l.val = 4912+2*l.val := by
    dsimp only [ctrWord, ctrOffset]
    split <;> simp_all <;> omega
  have hs : ctrOffset l.val + 2 ≤ 8 := by dsimp only [ctrOffset]; split <;> omega
  have ha : ctrWord l.val % 8 = 0 := by dsimp only [ctrWord]; split <;> decide
  have hb : ctrWord l.val + 8 ≤ 2 ^ 64 := by dsimp only [ctrWord]; split <;> decide
  rw [← hsum, ← readBuffer_extract s (ctrWord l.val) 8 (ctrOffset l.val) 2 hs, readBuffer_word s _ ha hb]

private theorem counter_frame {s t : MachineState} {p : Nat → Prop} (hf : Frame s t p)
    (l : Fin 5) (hn : ¬ p (ctrWord l.val)) (ctr : BitVec 16)
    (hs : HtCounter s l ctr) : HtCounter t l ctr := by
  unfold HtCounter at hs ⊢
  rw [readCounter_word] at hs ⊢
  have hw : ctrWord l.val < 2 ^ 64 := by dsimp only [ctrWord]; split <;> decide
  rw [hf _ hw hn]
  exact hs

private theorem replacedCounter (old : Word) (ctr : BitVec 16) (i j : Nat)
    (hi : i < 4) (hj : j < 4) :
    (replaceHalfword old i ctr).extractLsb' (16*j) 16 =
      if i = j then ctr else old.extractLsb' (16*j) 16 := by
  have mask (k : Nat) (hk : k < 64) : (65535#64).getLsbD k = decide (k < 16) := by
    interval_cases k <;> decide
  have inv (k : Nat) (hk : 16 ≤ k) : ctr.getLsbD k = false := by
    have hh : ctr.toNat >>> k = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (ctr.isLt.trans_le (Nat.pow_le_pow_right (by decide) hk))
    simp [BitVec.getLsbD, Nat.testBit, hh]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  by_cases hh : i = j
  · subst j
    rw [if_pos rfl]
    simp [replaceHalfword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hb, hi, Nat.mul_comm i 16, show 16*i+b<64 by omega, show 16*i+b-16*i=b by omega, mask b (by omega)]
  · rw [if_neg hh]
    have hn : ¬ (16*i ≤ 16*j+b ∧ 16*j+b < 16*i+16) := by omega
    by_cases hlt : 16*j+b < 16*i
    · simp [replaceHalfword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, hb, hlt, Nat.mul_comm i 16, show 16*j+b<64 by omega]
    · have hge : 16 ≤ 16*j+b-16*i := by omega
      have hm := mask (16*j+b-16*i) (by omega)
      simp [replaceHalfword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, hb, hlt, hge, Nat.mul_comm i 16, show ¬16*j+b-16*i<16 by omega,
        show 16*j+b<64 by omega, hm, inv _ hge]
      intro _
      change (65535#64).getLsbD (16*j+b-16*i) = false
      rw [hm, decide_eq_false (by omega)]

private theorem withLayerLit_state (s : MachineState) (pc : Word) (l : Nat)
    (hl : rn s .x19 l) :
    (withRegLit SymState.init .x19 l).toState s pc = s.setPC pc := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hl.symm

shrincs_block ctrSave0 := pathRun {} Images.signImage 0x1404 7 0x13ec (withRegLit SymState.init .x19 0)
shrincs_block ctrSave1 := pathRun {} Images.signImage 0x1404 7 0x13ec (withRegLit SymState.init .x19 1)
shrincs_block ctrSave2 := pathRun {} Images.signImage 0x1404 7 0x13ec (withRegLit SymState.init .x19 2)
shrincs_block ctrSave3 := pathRun {} Images.signImage 0x1404 7 0x13ec (withRegLit SymState.init .x19 3)
shrincs_block ctrSave4 := pathRun {} Images.signImage 0x1404 7 0x13ec (withRegLit SymState.init .x19 4)
private def ctrSaveResult (l : Fin 5) : Result :=
  ![ctrSave0.res, ctrSave1.res, ctrSave2.res, ctrSave3.res, ctrSave4.res] l

private theorem ctrSaveChecked (l : Fin 5) :
    pathRun {} Images.signImage 0x1404 7 0x13ec (withRegLit SymState.init .x19 l.val) = some (ctrSaveResult l) := by
  fin_cases l
  · exact ctrSave0
  · exact ctrSave1
  · exact ctrSave2
  · exact ctrSave3
  · exact ctrSave4

private theorem saveCounter (h : Hash) (s : MachineState) (l : Fin 5) (lft sig : Nat)
    (tree : Word) (ctr : BitVec 16) (d : Node)
    (r₅ : s.getReg .x5 = 0) (r₈ : s.getReg .x8 = 0x2000) (r₉ : s.getReg .x9 = 0x2200)
    (r₁₈ : s.getReg .x18 = tree) (r₁₉ : rn s .x19 l.val) (r₂₀ : rn s .x20 sig)
    (r₂₁ : rn s .x21 lft) (r₂₂ : rn s .x22 ctr.toNat) (r₂₅ : s.getReg .x25 = 0x10000)
    (rD : (s.getReg .x26, s.getReg .x27) = d) (hp : s.pc = 0x13ec) :
    let t := (ctrSaveResult l).toState s
    Segment h s t ⟨6, 6, 0, 0⟩ ∧ t.pc = 0x1404 ∧ WotsRegs t l.val 0 lft sig tree d ∧
    HtCounter t l ctr ∧
    (∀ i : Fin 5, i ≠ l → ∀ c, HtCounter s i c → HtCounter t i c) ∧
    Frame s t (fun a => a = ctrWord l.val) := by
  dsimp only
  let t := (ctrSaveResult l).toState s
  have hNo (l : Fin 5) : (ctrSaveResult l).st.obl = [] := by fin_cases l <;> rfl
  have hStep := (pathRun_sound {} Images.signImage 0x1404 s _ _ _ _ (ctrSaveChecked l)
    (by simp only [hNo, List.not_mem_nil, false_implies, implies_true])).1
  rw [withLayerLit_state s _ _ r₁₉, ← hp, SignCommon.setPC_self] at hStep
  have hlo : s.getReg .x26 = d.1 := congrArg Prod.fst rD
  have hhi : s.getReg .x27 = d.2 := congrArg Prod.snd rD
  have hMem (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 (ctrWord l.val) then
        replaceHalfword (s.getMem a) (ctrOffset l.val / 2) ctr
      else s.getMem a := by
    have hc : (s.getReg .x22).truncate 16 = ctr := by
      rw [r₂₂, BitVec.truncate]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ctr.isLt]
    have raw (l : Fin 5) : ((ctrSaveResult l).toState s).getMem a =
        if a = BitVec.ofNat 64 (ctrWord l.val) then
          replaceHalfword (s.getMem (BitVec.ofNat 64 (ctrWord l.val))) (ctrOffset l.val / 2)
            ((s.getReg .x22).truncate 16)
        else s.getMem a := by
      fin_cases l <;> rfl
    change ((ctrSaveResult l).toState s).getMem a = _
    rw [raw, hc]
    split
    · rename_i he
      rw [he]
    · rfl
  have hf : Frame s t (fun a => a = ctrWord l.val) := by
    intro a ha hn
    rw [hMem, if_neg (word_neNat ha (by dsimp only [ctrWord]; split <;> decide) hn)]
  have hs : HtCounter t l ctr := by
    unfold HtCounter
    rw [readCounter_word, hMem, if_pos rfl]
    have he : 8*ctrOffset l.val = 16*(ctrOffset l.val/2) := by
      dsimp only [ctrOffset]; split <;> omega
    rw [he, replacedCounter, if_pos rfl]
    all_goals dsimp only [ctrOffset]; split <;> omega
  have hother (i : Fin 5) (hne : i ≠ l) (c : BitVec 16) (hs : HtCounter s i c) : HtCounter t i c := by
    by_cases he : ctrWord i.val = ctrWord l.val
    · unfold HtCounter at hs ⊢
      rw [readCounter_word] at hs ⊢
      rw [hMem, he, if_pos rfl]
      have hI := i.isLt
      have hL := l.isLt
      have e : 8*ctrOffset i.val = 16*(ctrOffset i.val/2) := by dsimp only [ctrOffset]; split <;> omega
      have hh : ctrOffset l.val / 2 ≠ ctrOffset i.val / 2 := by
        intro heq
        have hne' : i.val ≠ l.val := fun h => hne (Fin.ext h)
        dsimp only [ctrWord, ctrOffset] at *
        split at he <;> split at he <;> simp_all <;> omega
      rw [e, replacedCounter, if_neg hh, ← e, ← he]
      · exact hs
      all_goals dsimp only [ctrOffset]; split <;> omega
    · exact counter_frame hf i he c hs
  have regs : WotsRegs t l.val 0 lft sig tree d := by
    fin_cases l <;> exact ⟨r₅, r₈, r₉, r₁₈, rfl, r₂₀, r₂₁, rfl, r₂₅, hlo, hhi⟩
  have step : Segment h s t ⟨6, 6, 0, 0⟩ := by fin_cases l <;> exact Segment.ordinary h hStep
  exact ⟨step, by fin_cases l <;> rfl, regs, hs, hother, hf⟩

shrincs_block xmssLevelsInit := pathRun {} Images.signImage 0x1640 7 0x1628 hashBases
shrincs_block xmssRootSave := symRunAux {} (signSlice 0x16f0 7) 0x16f0 7 xmssBase

private theorem xmssLevelsStart (h : Hash) (s : MachineState) (tree : Word)
    (l sig idx : Nat) (digest : Node) (hr : WotsRegs s l 256 idx sig tree digest) (hp : s.pc = 0x1628) :
    let t := xmssLevelsInit.res.toState s
    Segment h s t ⟨6, 6, 0, 0⟩ ∧ t.pc = 0x1640 ∧
      XmssLevelRegs t tree l (sig+336) 1 128 idx ∧ Frame s t hashScratch := by
  dsimp only
  have hsig : rn (xmssLevelsInit.res.toState s) .x20 (sig+336) := by
    change s.getReg .x20 + BitVec.ofNat 64 336 = _
    rw [hr.x20, word_addNat]
  refine ⟨Segment.ordinary h (hashBasesSteps xmssLevelsInit hp hr.x8 hr.x9 trivial), rfl,
    ⟨⟨hr.x5, rfl, rfl, hr.x18, hr.x19, hsig, hr.x25⟩, rfl, rfl, hr.x21, hr.x18, rfl, rfl⟩, ?_⟩
  intro a ha hout
  apply Result.toState_getMem_frame
  intro p hp
  simp only [xmssLevelsInit.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> apply word_neNat ha (by decide) <;> omega

private theorem xmssRootCommit (h : Hash) (s : MachineState) (tree : Word) (l : Fin 5) (sig : Nat)
    (hp : s.pc = 0x16f0) (hr : XmssTreeRegs s tree l.val sig)
    (root : Node) (hm : MemNode s 0x10000 root) :
    let t := xmssRootSave.res.toState s
    Segment h s t ⟨7, 7, 0, 0⟩ ∧ XmssTreeRegs t tree (l.val+1) sig ∧
      t.pc = (if l.val+1 < 5 then 0x131c#64 else 0x170c#64) ∧
      MemNode t 0x2240 root ∧ Frame s t (slot 0x2240) := by
  dsimp only
  let t := xmssRootSave.res.toState s
  have hl := l.isLt
  have hstep : Segment h s t ⟨7, 7, 0, 0⟩ := Segment.ordinary h
    (signBlockSteps xmssRootSave (signSlice_code (by decide) (by decide) (by decide))
      (by rw [xmssBase_state s _ hr.x8 hr.x9 hr.x25, ← hp, SignCommon.setPC_self]) trivial)
  have hl' : rn t .x19 (l.val+1) := by
    change s.getReg .x19 + BitVec.ofNat 64 1 = _
    rw [hr.x19, word_addNat]
  have hpc : t.pc = if l.val+1 < 5 then 0x131c#64 else 0x170c#64 := by
    change (if BitVec.ult (s.getReg .x19 + BitVec.ofNat 64 1) 5#64 then
      E.eval s (.c 0x131c) else E.eval s (.c 0x170c)) = _
    rw [hr.x19, word_addNat]
    simp only [BitVec.ult_iff_lt, E.eval, word_ltNat (by omega : l.val+1 < 2^64) (by decide : 5 < 2^64)]
    split <;> rfl
  have hmem (a : Word) : t.getMem a =
      if a = 0x2248#64 then root.2 else if a = 0x2240#64 then root.1 else s.getMem a := by
    have hm₀ : s.getMem 0x10000#64 = root.1 := hm.1
    have hm₁ : s.getMem 0x10008#64 = root.2 := hm.2
    change (xmssRootSave.res.toState s).getMem a = _
    simp only [Result.toState_getMem, xmssRootSave.res, memEval, Addr.eval, E.eval, hm₀, hm₁]
  refine ⟨hstep, ⟨hr.x5, rfl, rfl, hr.x18, hl', hr.x20, rfl⟩, hpc, ⟨?_, ?_⟩, ?_⟩
  · change t.getMem 0x2240#64 = _
    rw [hmem]
    rfl
  · change t.getMem 0x2248#64 = _
    rw [hmem]
    rfl
  · intro a ha hn
    rw [hmem, if_neg (word_neNat ha (by decide) (fun he => hn (Or.inr he))),
      if_neg (word_neNat ha (by decide) (fun he => hn (Or.inl he)))]

def htLayerTree (tree : Word) (l : Nat) : Word := tree >>> (8*(l+1))

def htLeaf (tree : Word) (l : Nat) : Nat := ((tree >>> (8*l)) &&& 255#64).toNat

def htChild (h : Hash) (sk : SecretKey) (tree : Word) (l : Nat) : Node :=
  if l = 0 then Spec.forsRootF h sk tree
  else Spec.xmssRootF h sk (l-1) (tree >>> (8*l))

@[irreducible] def htGrind (h : Hash) (sk : SecretKey) (tree : Word) (l : Nat) : Option (BitVec 16 × Node) :=
  Spec.grindCtrF h l (htLeaf tree l) (htLayerTree tree l) (htChild h sk tree l)

theorem htGrind_eq (h : Hash) (sk : SecretKey) (tree : Word) (l : Nat) :
    htGrind h sk tree l = Spec.grindCtrF h l (htLeaf tree l) (htLayerTree tree l) (htChild h sk tree l) := by
  rw [htGrind]

def htGrindCount (h : Hash) (sk : SecretKey) (tree : Word) (l : Nat) : Nat :=
  grindCount 65536 (htGrind h sk tree l)

def layerSigF (h : Hash) (sk : SecretKey) (tree : Word) (l : Fin 5) (g : BitVec 16 × Node) : Spec.LayerSig :=
  let t := htLayerTree tree l.val
  let f := htLeaf tree l.val
  ⟨wotsSigF h sk l.val f t g.2,
    Spec.merkleAuthF (Spec.xmssCombineF h l.val t) (Spec.wotsLeafPkF h sk l.val t) 8 f,
    g.1⟩

structure HtLayerEntry (h : Hash) (sk : SecretKey) (tree : Word) (l : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x131c
  regs : XmssTreeRegs s (tree >>> (8*l)) l (htSigAddr l)
  seed : MemNode s 0 (Spec.skSeed sk)
  child : MemNode s 0x2240 (htChild h sk tree l)

private abbrev layerChanges (l addr : Nat) : Prop :=
  xmssScratch addr ∨ (0x10000 ≤ addr ∧ addr < 0x11000) ∨
    (htSigAddr l ≤ addr ∧ addr < htSigAddr (l+1)) ∨ addr = ctrWord l

private theorem builtLayer (h : Hash) (sk : SecretKey) (tree : Word) (l : Fin 5)
    (s : MachineState) (g : BitVec 16 × Node)
    (r₅ : s.getReg .x5 = 0) (r₈ : s.getReg .x8 = 0x2000) (r₉ : s.getReg .x9 = 0x2200)
    (r₁₈ : s.getReg .x18 = htLayerTree tree l.val) (r₁₉ : rn s .x19 l.val) (r₂₀ : rn s .x20 (htSigAddr l.val))
    (r₂₁ : rn s .x21 (htLeaf tree l.val)) (r₂₂ : rn s .x22 g.1.toNat) (r₂₅ : s.getReg .x25 = 0x10000)
    (rD : (s.getReg .x26, s.getReg .x27) = g.2) (hp : s.pc = 0x13ec)
    (hseed : MemNode s 0 (Spec.skSeed sk)) :
    let want := layerSigF h sk tree l g
    ∃ t c, Segment h s t c ∧ c.Fits 14600000 109400000 376063 374783 ∧
      t.pc = (if l.val+1 < 5 then 0x131c#64 else 0x170c#64) ∧
      XmssTreeRegs t (tree >>> (8*(l.val+1))) (l.val+1) (htSigAddr (l.val+1)) ∧
      MemNode t 0x2240 (htChild h sk tree (l.val+1)) ∧
      (∀ i : Fin 21, MemNode t (htSigAddr l.val + 16*i.val) (want.wots i)) ∧
      (∀ i : Fin 8, MemNode t (htSigAddr l.val + 336 + 16*i.val) (want.auth i)) ∧
      HtCounter t l want.ctr ∧
      (∀ i : Fin 5, i ≠ l → ∀ c, HtCounter s i c → HtCounter t i c) ∧
      Frame s t (layerChanges l.val) := by
  dsimp only
  let gtree := htLayerTree tree l.val
  let target := htLeaf tree l.val
  let sig := htSigAddr l.val
  have hL := l.isLt
  have hg : target < 256 := by
    change ((tree >>> (8*l.val)) &&& 255#64).toNat < 2 ^ 8
    rw [BitVec.toNat_and]
    exact Nat.and_lt_two_pow _ (by decide : (255#64).toNat < 2^8)
  have hSig : sig+464 ≤ 4912 := by dsimp [sig, htSigAddr]; omega
  have hAlign : sig % 8 = 0 := by dsimp [sig, htSigAddr]; omega
  obtain ⟨ha, hapc, haR, hctr, hother, haf⟩ :=
    saveCounter h s l target sig gtree g.1 g.2 r₅ r₈ r₉ r₁₈ r₁₉ r₂₀ r₂₁ r₂₂ r₂₅ rD hp
  let a := (ctrSaveResult l).toState s
  have hsa : MemNode a 0 (Spec.skSeed sk) :=
    haf.node (by decide) (by dsimp only [ctrWord]; split <;> decide)
      (by dsimp only [ctrWord]; split <;> decide) hseed
  obtain ⟨b, cb, hb, hcb, hbi⟩ := xmssLeaves_exec h sk a l.val target sig gtree g.2 hL hg hAlign
    (by omega) (by dsimp only [sig, htSigAddr]; omega) hsa haR hapc
  obtain ⟨he, hepc, heR, hef⟩ := xmssLevelsStart h b gtree l.val sig target g.2 hbi.regs hbi.pc
  let e := xmssLevelsInit.res.toState b
  have hnodes : NodeRow e 0x10000 (2^8) (xmssMerkle h sk gtree l 0) := by
    intro i hi
    exact hef.node (by omega) (by omega) (by omega) (hbi.leaves i hi)
  obtain ⟨u, cu, hu, hcu, hup, huR, huRoot, huAuth, huf⟩ :=
    xmssLevels h sk gtree l (sig+336) target hg (by omega) (by omega) 8 0 e rfl hepc
      (by simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, pow_zero, Nat.div_one,
        show 2^8/2 = 128 by decide] using heR) hnodes
  obtain ⟨ht, htR, htp, hroot, htf⟩ :=
    xmssRootCommit h u gtree l (sig+336+128) hup huR _ huRoot
  let t := xmssRootSave.res.toState u
  have hsig : sig+336+128 = htSigAddr (l.val+1) := by dsimp [sig, htSigAddr]; omega
  rw [hsig] at htR
  have hchild : MemNode t 0x2240 (htChild h sk tree (l.val+1)) := by
    unfold htChild
    rw [if_neg (by omega)]
    exact hroot
  have wots : ∀ i : Fin 21, MemNode t (sig + 16*i.val) (wotsSigF h sk l.val target gtree g.2 i) := by
    intro i
    have := i.isLt
    have ha := hbi.saved hg i
    have hb := hef.node (by omega) (by omega) (by omega) ha
    have hc := huf.node (by omega) (by omega) (by omega) hb
    exact htf.node (by omega) (by dsimp only [slot]; omega) (by dsimp only [slot]; omega) hc
  have auth : ∀ i : Fin 8, MemNode t (sig+336+16*i.val)
      (xmssMerkle h sk gtree l i.val ((target / 2^i.val) ^^^ 1)) := by
    intro i
    have := i.isLt
    exact htf.node (by omega) (by dsimp only [slot]; omega) (by dsimp only [slot]; omega)
      (huAuth i (by omega))
  have ct (i : Fin 5) (k : BitVec 16) (mem : HtCounter a i k) : HtCounter t i k := by
    have hLow : 4912 ≤ ctrWord i.val := by dsimp only [ctrWord]; split <;> decide
    have hHigh : ctrWord i.val ≤ 5000 := by dsimp only [ctrWord]; split <;> decide
    exact counter_frame htf i (by dsimp only [slot]; omega) k
      (counter_frame huf i (by omega) k
        (counter_frame hef i (by omega) k
          (counter_frame hbi.frame i (by omega) k mem)))
  refine ⟨t, _, (((ha.trans hb).trans he).trans hu).trans ht, ?_, htp, htR, hchild,
    wots, auth, ct l g.1 hctr, ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hcb
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hcu
    exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
      by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩
  · intro i hi c hC
    exact ct i c (hother i hi c hC)
  · refine (haf.weaken ?_).trans ((hbi.frame.weaken ?_).trans
      ((hef.weaken ?_).trans ((huf.weaken ?_).trans (htf.weaken ?_))))
    all_goals intro addr ha; dsimp only [layerChanges, htSigAddr, slot, sig] at *; omega

private theorem grindLayer (h : Hash) (sk : SecretKey) (tree : Word) (l : Fin 5)
    (s : MachineState) (head : HtLayerEntry h sk tree l.val s) :
    let g := htGrind h sk tree l.val
    let n := htGrindCount h sk tree l.val
    ∃ t c, Segment h s t c ∧ c.Fits (12+109*n) (12+238*n) n n ∧
      (∃ m, GrindExit t 0 65536 m g) ∧
      XmssTreeRegs t (htLayerTree tree l.val) l.val (htSigAddr l.val) ∧
      rn t .x21 (htLeaf tree l.val) ∧ Frame s t hashScratch := by
  dsimp only
  let a := grindSetup.res.toState s
  let child := htChild h sk tree l.val
  let tr := htLayerTree tree l.val
  have hl := l.isLt
  have he₁₉ : (s.getReg .x19).toNat = l.val :=
    (congrArg BitVec.toNat head.regs.x19).trans (word_toNat_of_lt _ (by omega))
  have h₁₉ : s.getReg .x19 < 256#64 := by change (s.getReg .x19).toNat < 256; omega
  obtain ⟨ha, hctr, hleaf, hlay⟩ := grindSetup_ready head.regs.x5 h₁₉ head.child
  have htree : s.getReg .x18 >>> 8 = tr := by
    rw [head.regs.x18, ushift_add]
    unfold tr htLayerTree
    have hh : 8*l.val+8 = 8*(l.val+1) := by omega
    rw [hh]
  rw [htree] at ha
  have hlev : (a.getReg .x19).toNat = l.val := by change (s.getReg .x19).toNat = _; exact he₁₉
  have hlf : (a.getReg .x21).toNat = htLeaf tree l.val := by rw [hleaf, head.regs.x18]; rfl
  have hco : (a.getReg .x22).toNat = 0 := (congrArg BitVec.toNat hctr).trans rfl
  obtain ⟨t, m, hs, he, hf⟩ := grindLoop_stable h tr child 65535 a ha (by rw [hco])
  rw [hco, hlev, hlf] at hs he
  have hG : Spec.grindCtrAux h l.val (htLeaf tree l.val) tr child 0 (65535+1) =
      htGrind h sk tree l.val := by rw [htGrind, Spec.grindCtrF]
  rw [hG] at hs he
  have hst : Segment h s a ⟨12, 12, 0, 0⟩ :=
    Segment.ordinary h (grindSetup_steps head.pc head.regs.x8 head.regs.x9)
  have hcost := grindExit_cost he
  have haf : Frame s a hashScratch := by
    intro addr haddr hout
    apply Result.toState_getMem_frame
    intro p hp
    simp only [grindSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply word_neNat haddr (by decide) <;> omega
  refine ⟨t, _, hst.trans hs, ?_, ⟨m, he⟩,
    ⟨hf.x5.trans head.regs.x5, hf.x8, hf.x9, hf.x18.trans htree, hf.x19.trans head.regs.x19,
      hf.x20.trans head.regs.x20, hf.x25.trans head.regs.x25⟩, ?_, haf.trans hf.frame⟩
  · let count := htGrindCount h sk tree l.val
    have hc : (grindCost m (htGrind h sk tree l.val).isSome).Fits
        (109*count) (238*count) count count :=
      ⟨hcost.2.2.1, hcost.2.2.2, hcost.2.1, hcost.1⟩
    simpa only [Nat.zero_add] using (by decide : (⟨12, 12, 0, 0⟩ : Cost).Fits 12 12 0 0).add hc
  · exact hf.x21.trans ((wordOfToNat _).symm.trans (congrArg (BitVec.ofNat 64) hlf))

def htLayerSig (h : Hash) (sk : SecretKey) (tree : Word) (l : Fin 5) : Spec.LayerSig :=
  layerSigF h sk tree l ((htGrind h sk tree l.val).getD (0, (0, 0)))

def htPlan (h : Hash) (sk : SecretKey) (tree : Word) : Nat → Nat → Cost × Bool
  | _, 0 => (⟨0, 0, 0, 0⟩, true)
  | l, rem+1 =>
    let n := htGrindCount h sk tree l
    let grind : Cost := ⟨12+109*n, 12+238*n, n, n⟩
    match htGrind h sk tree l with
    | none => (grind, false)
    | some _ =>
      let tail := htPlan h sk tree (l+1) rem
      ((grind.add ⟨14600000, 109400000, 376063, 374783⟩).add tail.1, tail.2)

private abbrev htWrites (a : Nat) : Prop :=
  xmssScratch a ∨ (0x10000 ≤ a ∧ a < 0x11000) ∨ (0xa20 ≤ a ∧ a < 5008)

structure HtReady (h : Hash) (sk : SecretKey) (tree : Word) (l : Nat) (s : MachineState) : Prop where
  pc : s.pc = if l < 5 then 0x131c#64 else 0x170c#64
  regs : XmssTreeRegs s (tree >>> (8*l)) l (htSigAddr l)
  seed : MemNode s 0 (Spec.skSeed sk)
  child : MemNode s 0x2240 (htChild h sk tree l)

structure HtSaved (h : Hash) (sk : SecretKey) (tree : Word) (l : Nat) (s : MachineState) : Prop where
  wots : ∀ i : Fin 5, i.val < l → ∀ j : Fin 21,
    MemNode s (htSigAddr i.val + 16*j.val) ((htLayerSig h sk tree i).wots j)
  auth : ∀ i : Fin 5, i.val < l → ∀ j : Fin 8,
    MemNode s (htSigAddr i.val + 336 + 16*j.val) ((htLayerSig h sk tree i).auth j)
  ctr : ∀ i : Fin 5, i.val < l → HtCounter s i (htLayerSig h sk tree i).ctr

theorem htReady_init (h : Hash) (sk : SecretKey) (tree : Word) (s : MachineState)
    (pc : s.pc = 0x131c) (x5 : s.getReg .x5 = 0) (x8 : s.getReg .x8 = 0x2000)
    (x9 : s.getReg .x9 = 0x2200) (x18 : s.getReg .x18 = tree) (x19 : s.getReg .x19 = 0)
    (x20 : s.getReg .x20 = 0xa20) (x25 : s.getReg .x25 = 0x10000)
    (seed : MemNode s 0 (Spec.skSeed sk))
    (child : MemNode s 0x2240 (Spec.forsRootF h sk tree)) :
    HtReady h sk tree 0 s := by
  refine ⟨pc, ⟨x5, x8, x9, ?_, x19, x20, x25⟩, seed, child⟩
  simpa using x18

private theorem htOne (h : Hash) (sk : SecretKey) (tree : Word) (l : Fin 5) (s : MachineState)
    (head : HtReady h sk tree l.val s) (saved : HtSaved h sk tree l.val s) :
    let n := htGrindCount h sk tree l.val
    let base : Cost := ⟨12+109*n, 12+238*n, n, n⟩
    ∃ t c, Segment h s t c ∧ Frame s t htWrites ∧
      match htGrind h sk tree l.val with
      | none => t.pc = 0x13e0 ∧ c.Fits base.steps base.cycles base.blocks base.calls
      | some _ =>
        let bound := base.add ⟨14600000, 109400000, 376063, 374783⟩
        c.Fits bound.steps bound.cycles bound.blocks bound.calls ∧
          HtReady h sk tree (l.val+1) t ∧ HtSaved h sk tree (l.val+1) t := by
  dsimp only
  have hp := head.pc
  rw [if_pos l.isLt] at hp
  obtain ⟨a, ca, hsa, hca, ⟨m, ha⟩, regs, leaf, haf⟩ :=
    grindLayer h sk tree l s ⟨hp, head.regs, head.seed, head.child⟩
  have hk := l.isLt
  have hh : Frame s a htWrites := haf.weaken (by intro a ha; exact Or.inl (by omega))
  generalize he : htGrind h sk tree l.val = g at ha ⊢
  cases g with
  | none => exact ⟨a, ca, hsa, hh, ha.1, hca⟩
  | some g =>
    have hseed : MemNode a 0 (Spec.skSeed sk) := haf.node (by decide) (by omega) (by omega) head.seed
    obtain ⟨t, cb, hb, hcb, htp, htR, hroot, hw, hu, hctr, hbefore, htf⟩ :=
      builtLayer h sk tree l a g regs.x5 regs.x8 regs.x9 regs.x18 regs.x19 regs.x20 leaf
        ha.2.1 regs.x25 ha.2.2.1 ha.1 hseed
    have htseed : MemNode t 0 (Spec.skSeed sk) := htf.node (by decide)
      (by dsimp only [layerChanges, htSigAddr, ctrWord]; split <;> omega)
      (by dsimp only [layerChanges, htSigAddr, ctrWord]; split <;> omega) hseed
    have hframe : Frame s t htWrites :=
      hh.trans (htf.weaken (by
        intro a ha
        dsimp only [layerChanges, htWrites, htSigAddr, ctrWord] at *
        split at ha <;> omega))
    have hsig : htLayerSig h sk tree l = layerSigF h sk tree l g := by rw [htLayerSig, he]; rfl
    have keep {addr : Nat} {n : Node} (hb : addr+8 < htSigAddr l.val)
        (ha : addr+8 < 2 ^ 64) (hm : MemNode s addr n) : MemNode t addr n := by
      have hfloor (c : Nat) : 4912 ≤ ctrWord c := by dsimp only [ctrWord]; split <;> decide
      have hflo := hfloor l.val
      dsimp only [htSigAddr] at hb
      exact htf.node ha
        (by dsimp only [layerChanges, htSigAddr]; omega)
        (by dsimp only [layerChanges, htSigAddr]; omega)
        (haf.node ha (by omega) (by omega) hm)
    refine ⟨t, _, hsa.trans hb, hframe, hca.add hcb, ⟨htp, htR, htseed, hroot⟩, ?_, ?_, ?_⟩
    · intro i hi j
      have hJ := j.isLt
      by_cases her : i = l
      · subst i
        rw [hsig]
        exact hw j
      · have hv : i.val < l.val := by
          have hp : i.val ≠ l.val := fun h => her (Fin.ext h)
          omega
        exact keep (by dsimp only [htSigAddr]; omega) (by dsimp [htSigAddr]; omega)
          (saved.wots i hv j)
    · intro i hi j
      have hJ := j.isLt
      by_cases her : i = l
      · subst i
        rw [hsig]
        exact hu j
      · have hv : i.val < l.val := by
          have hp : i.val ≠ l.val := fun h => her (Fin.ext h)
          omega
        exact keep (by dsimp only [htSigAddr]; omega) (by dsimp [htSigAddr]; omega)
          (saved.auth i hv j)
    · intro i hi
      by_cases her : i = l
      · subst i
        rw [hsig]
        exact hctr
      · have hv : i.val < l.val := by
          have hp : i.val ≠ l.val := fun h => her (Fin.ext h)
          omega
        exact hbefore i her _ (counter_frame haf i (by dsimp only [ctrWord]; split <;> omega)
          _ (saved.ctr i hv))

theorem htExecution (h : Hash) (sk : SecretKey) (tree : Word) :
    ∀ (remain l : Nat) (s : MachineState), l+remain = 5 →
      HtReady h sk tree l s → HtSaved h sk tree l s →
    let plan := htPlan h sk tree l remain
    ∃ t c, Segment h s t c ∧ c.Fits plan.1.steps plan.1.cycles plan.1.blocks plan.1.calls ∧
      (if plan.2 then t.pc = 0x170c ∧ HtSaved h sk tree 5 t else t.pc = 0x13e0) ∧
      Frame s t htWrites := by
  intro remain
  induction remain with
  | zero =>
    intro l s hl hh hs
    have he : l = 5 := by omega
    subst l
    exact ⟨s, ⟨0, 0, 0, 0⟩, Segment.refl h s, ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩, ⟨hh.pc, hs⟩, Frame.refl s _⟩
  | succ remain ih =>
    intro l s hl hh hs
    let i : Fin 5 := ⟨l, by omega⟩
    obtain ⟨a, c, ha, hf, he⟩ := htOne h sk tree i s hh hs
    dsimp only [i] at he
    dsimp only
    rw [htPlan]
    generalize hg : htGrind h sk tree l = g at he ⊢
    cases g with
    | none => exact ⟨a, c, ha, he.2, he.1, hf⟩
    | some g =>
      obtain ⟨t, d, ht, hd, hres, htf⟩ := ih (l+1) a (by omega) he.2.1 he.2.2
      exact ⟨t, _, ha.trans ht, he.1.add hd, hres, hf.trans htf⟩

theorem hypertreeExecution (h : Hash) (sk : SecretKey) (tree : Word) (s : MachineState)
    (head : HtReady h sk tree 0 s) :
    let plan := htPlan h sk tree 0 5
    ∃ t c, Segment h s t c ∧ c.Fits plan.1.steps plan.1.cycles plan.1.blocks plan.1.calls ∧
      (if plan.2 then t.pc = 0x170c ∧ HtSaved h sk tree 5 t else t.pc = 0x13e0) ∧
      Frame s t htWrites :=
  htExecution h sk tree 5 0 s rfl head
    ⟨fun _ hi => by omega, fun _ hi => by omega, fun _ hi => by omega⟩

theorem htGrindCount_eq (h : Hash) (sk : SecretKey) (tree : Word) (l : Nat) :
    htGrindCount h sk tree l =
      Spec.grindStepsF h l (htLeaf tree l) (htLayerTree tree l) (htChild h sk tree l) := by
  rw [htGrindCount, htGrind_eq, grindStepsF_eq]

theorem htPlan_bound (h : Hash) (sk : SecretKey) (tree : Word) (l rem : Nat) :
    let c := (htPlan h sk tree l rem).1
    c.steps ≤ 22000000*rem ∧ c.cycles ≤ 126000000*rem ∧
    c.blocks ≤ 376063*rem + ∑ j ∈ Finset.range rem, htGrindCount h sk tree (l+j) := by
  induction rem generalizing l with
  | zero => simp [htPlan]
  | succ rem ih =>
    have hb : htGrindCount h sk tree l ≤ 65536 := by
      unfold htGrindCount
      generalize htGrind h sk tree l = g
      cases g with
      | none => exact Nat.le_refl _
      | some g => have := g.1.isLt; exact this
    have hsum : (∑ j ∈ Finset.range (rem+1), htGrindCount h sk tree (l+j)) =
        htGrindCount h sk tree l + ∑ j ∈ Finset.range rem, htGrindCount h sk tree (l+1+j) := by
      rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
      apply congrArg (fun sum => htGrindCount h sk tree l + sum)
      apply Finset.sum_congr rfl
      intro j _
      rw [show l + (j + 1) = l + 1 + j by omega]
    have ht := ih (l+1)
    dsimp only at ht ⊢
    rw [htPlan, hsum]
    generalize hg : htGrind h sk tree l = g
    cases g with
    | none => simp only [Nat.mul_succ]; exact ⟨by omega, by omega, by omega⟩
    | some g =>
      obtain ⟨hs, hc, hb'⟩ := ht
      exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
        by dsimp [Cost.add]; omega⟩

theorem htFrame_fors {s t : MachineState} (hf : Frame s t htWrites) {a : Nat} {node : Node}
    (ha : a+8 < 0xa20) (hn : MemNode s a node) : MemNode t a node :=
  hf.node (by omega) (by omega) (by omega) hn

end ShrincsGolfCandidate.V1.SignHtRefinement
