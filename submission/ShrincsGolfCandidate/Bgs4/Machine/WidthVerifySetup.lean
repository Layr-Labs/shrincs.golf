import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyPublic
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifySetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire CodebookHelpers TablesAndCtrs WidthImages
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n := bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

def InputsIntact (s₀ s : MachineState) : Prop := ∀ a : Word, a.toNat < 0x1000 → s.getMem a = s₀.getMem a
private theorem InputsIntact.refl (s₀ : MachineState) : InputsIntact s₀ s₀ := fun _ _ => rfl

private theorem InputsIntact.of_memEqOutside {ranges : List (Nat × Nat)} {s₀ s t : MachineState}
    (h1 : InputsIntact s₀ s) (h2 : MemEqOutside ranges s t)
    (hlo : ∀ rng ∈ ranges, 0x1000 ≤ rng.1) : InputsIntact s₀ t :=
  fun a ha => (h2 a fun rng hrng => Or.inl (lt_of_lt_of_le ha (hlo rng hrng))).trans (h1 a ha)

private theorem InputsIntact.getByte {s₀ s : MachineState} (h : InputsIntact s₀ s)
    (a : Word) (ha : a.toNat < 0x1000) : s.getByte a = s₀.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]

private theorem InputsIntact.jal {s₀ s : MachineState} (h : InputsIntact s₀ s) (v p : Word) :
    InputsIntact s₀ ((s.setReg .x1 v).setPC p) := fun a ha => by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact h a ha

private theorem memEq_jal (s : MachineState) (v p : Word) :
    ∀ a, ((s.setReg .x1 v).setPC p).getMem a = s.getMem a := fun a => by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
private theorem htParams_word_toNat (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (Images.ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k).toNat = 0x2c00 + 128 * l + k := by
  rw [show Images.ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add,
    bv_ofNat_toNat_small (by omega)]

private theorem htParams_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (hpar : HtParamsTableAt s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) : HtParamsTableAt t := by
  intro l hl
  have hw : ∀ k, k < 128 → t.getMem (Images.ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) =
      s.getMem (Images.ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) := fun k hk =>
    hm _ (fun rng hrng => by
      have := hs rng hrng
      rw [htParams_word_toNat l k hl hk]; omega)
  have hw0 : t.getMem (Images.ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) =
      s.getMem (Images.ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) := by
    have h0 := hw 0 (by decide)
    rwa [BitVec.add_zero] at h0
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hpar l hl
  exact ⟨hw0.trans h0, (hw 8 (by decide)).trans h1, (hw 16 (by decide)).trans h2,
    (hw 24 (by decide)).trans h3, (hw 32 (by decide)).trans h4, (hw 40 (by decide)).trans h5,
    (hw 48 (by decide)).trans h6, (hw 56 (by decide)).trans h7, (hw 64 (by decide)).trans h8,
    (hw 72 (by decide)).trans h9⟩
private theorem ccap_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : CCapTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1320 ∨ 0x1328 ≤ rng.1) : CCapTableAt t := by
  intro j hj
  rw [hm.getByte hal (Images.ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
    have := hs rng hrng
    rw [show Images.ADDR_CCAP = BitVec.ofNat 64 0x1320 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
    omega)]
  exact h j hj

private theorem dp_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : BgsDpTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1400) : BgsDpTableAt t := by
  intro m hm7 rem hrem
  have hrem' : rem ≤ BGS_E := hrem
  unfold BGS_E at hrem'
  rw [hm.getHalfword hal (Images.ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * rem)) (fun rng hrng => by
    have := hs rng hrng
    rw [show Images.ADDR_DP = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1400 + (32 * m + 2 * rem)) (by omega)]
    omega)]
  exact h m hm7 rem hrem

private theorem ccap_of_memEq {s t : MachineState} (h : CCapTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : CCapTableAt t := fun j hj => by
  unfold MachineState.getByte; rw [hm]; exact h j hj

private theorem dp_of_memEq {s t : MachineState} (h : BgsDpTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : BgsDpTableAt t := fun m hm7 rem hrem => by
  unfold MachineState.getHalfword; rw [hm]; exact h m hm7 rem hrem

private theorem htParams_of_memEq {s t : MachineState} (h : HtParamsTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : HtParamsTableAt t :=
  htParams_of_memEqOutside (ranges := []) h (fun a _ => hm a) (fun _ h => by simp at h)

theorem tables : CodeAt verifyImage 0x1504 initTablesCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem dp : CodeAt verifyImage 0x17d0 bgsBuildDpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

structure Setup (s₀ s : MachineState) : Prop where
  pc : s.pc=0x1008
  sp : s.getReg .x2=s₀.getReg .x2
  inputs : InputsIntact s₀ s
  ccap : CCapTableAt s
  ht : HtParamsTableAt s
  dpTable : BgsDpTableAt s

theorem establish (s₀ : MachineState) (hpc₀ : s₀.pc=0x1000#64) :
    ∃ (k c : Nat) (t : MachineState), k≤6681 ∧ c≤6681 ∧ Steps verifyImage s₀ k c t ∧ Setup s₀ t := by
  have hfIT : fetch verifyImage s₀ = some (.base (.JAL .x1 0x504#21)) := by
    change fetch verifyImage (initialMachine.setPC s₀.pc)=_;rw [hpc₀];rfl
  have hstJIT := Steps.of_jal_ra hfIT
  set sA := (s₀.setReg .x1 (s₀.pc + 4#64)).setPC (s₀.pc + signExtend21 0x504#21) with hsA_def
  have hpcA : sA.pc = 0x1504#64 := by
    change s₀.pc + signExtend21 0x504#21 = _; rw [hpc₀]; decide
  have hraA : sA.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    rw [hsA_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc₀]
  obtain ⟨s1, hst1, hpc1, hccap1, hpar1, hregs1, hmem1⟩ :=
    initTables_spec tables sA hpcA
  have hpc1' : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by rw [hpc1, hraA]; decide
  -- (b) jal bgs_build_dp + bgs_build_dp (≤ 6500 steps)
  have hfDp : fetch verifyImage s1 = some (.base (.JAL .x1 0x7cc#21)) := by
    change fetch verifyImage (initialMachine.setPC s1.pc)=_;rw [hpc1'];rfl
  have hstJDp := Steps.of_jal_ra hfDp
  set sB := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x7cc#21) with hsB_def
  have hpcB : sB.pc = 0x17d0#64 := by
    change s1.pc + signExtend21 0x7cc#21 = _; rw [hpc1']; decide
  have hraB : sB.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
    rw [hsB_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1']; decide
  have hccapB : CCapTableAt sB := ccap_of_memEq hccap1 (memEq_jal s1 _ _)
  obtain ⟨kDp, cDp, s2, hkDp, hcDp, hst2, hpc2, hdp2, hregs2, hmem2⟩ :=
    bgsBuildDp_spec dp sB hpcB hccapB
  have hpc2' : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by rw [hpc2, hraB]; decide
  have hinp1 : InputsIntact s₀ s1 :=
    ((InputsIntact.refl s₀).jal _ _).of_memEqOutside hmem1 (by unfold initTablesMem; decide)
  have hinp2 : InputsIntact s₀ s2 :=
    (hinp1.jal _ _).of_memEqOutside hmem2 (by unfold bgsBuildDpMem; decide)
  have hcap2 := ccap_of_memEqOutside hccapB hmem2 (by decide) (by decide)
  have hpar2 := htParams_of_memEqOutside (htParams_of_memEq hpar1 (memEq_jal s1 _ _)) hmem2 (by decide)
  refine ⟨_,_,s2,?_,?_,((hstJIT.trans hst1).trans hstJDp).trans hst2,⟨hpc2',?_,hinp2,hcap2,hpar2,hdp2⟩⟩
  · omega
  · omega
  · rw [hregs2 .x2 (by decide)]
    change s1.getReg .x2=_
    rw [hregs1 .x2 (by decide)]
    rfl

shrincs_block call_code := pathRun {noAlias:=true} verifyImage 0x2834 4 0x1008 SymState.init
theorem call_init (s : MachineState) (pc : s.pc=0x1008) : Steps verifyImage s 3 3 (call_code.res.toState s) :=
  WidthInit.fromBlock call_code s pc (by simp [call_code.res])
shrincs_block resume_code := pathRun {noAlias:=true} verifyImage 0x100c 4 0x1e44 SymState.init
theorem resume (s : MachineState) (pc : s.pc=0x1e44) : Steps verifyImage s 3 3 (resume_code.res.toState s) :=
  WidthInit.fromBlock resume_code s pc (by simp [resume_code.res])
shrincs_block fail_code := pathRun {noAlias:=true} verifyImage 0x1e40 2 0x1e3c SymState.init
theorem fail (s : MachineState) (pc : s.pc=0x1e3c) : Steps verifyImage s 1 1 (fail_code.res.toState s) :=
  WidthInit.fromBlock fail_code s pc (by simp [fail_code.res])

theorem hook_branch (s : MachineState) (pc : s.pc=0x1e38) :
    Steps verifyImage s 1 1 (s.setPC (if s.getReg .x10=0 then 0x1e44 else 0x1e3c)) := by
  have hf : fetch verifyImage s = some (.base (.BEQ .x10 .x0 12#13)) := by
    change fetch verifyImage (initialMachine.setPC s.pc)=_;rw [pc];rfl
  apply Steps.step hf _ (Steps.refl _)
  have hz : s.getReg .x0 = 0#64 := rfl
  by_cases yes : s.getReg .x10=0#64 <;> simp [hz,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,yes,signExtend13]

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifySetup
