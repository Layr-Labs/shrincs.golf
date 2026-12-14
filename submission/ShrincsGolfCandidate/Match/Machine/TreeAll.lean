import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.IfaceSign

section E1TreeAllBlocks

/-! # Lane T2: straight-line cold guest blocks of the leaf loop of `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def trA : List (BitVec 32) := (CODE_ht_tree.drop 20).take 3
def trB : List (BitVec 32) := (CODE_ht_tree.drop 23).take 4
def trC : List (BitVec 32) := (CODE_ht_tree.drop 27).take 5
def trD : List (BitVec 32) := (treeC1.drop 0).take 1
def trE : List (BitVec 32) := (treeC1.drop 1).take 6
def trF : List (BitVec 32) := (treeC1.drop 7).take 2
def trG : List (BitVec 32) := (treeC1.drop 9).take 1
def trH : List (BitVec 32) := (treeC1.drop 10).take 7
def trR : List (BitVec 32) := (treeC2.drop 0).take 5
def trS : List (BitVec 32) := (treeC3.drop 0).take 13
shrincs_block trASym := symRun {} trA 0x1000#64 40
shrincs_block trBSym := symRun {} trB 0x1000#64 40
shrincs_block trCSym := symRun {} trC 0x1000#64 40
shrincs_block trDSym := symRun {} trD 0x1000#64 40
shrincs_block trESym := symRun {} trE 0x1000#64 40
shrincs_block trFSym := symRun {} trF 0x1000#64 40
shrincs_block trGSym := symRun {} trG 0x1000#64 40
shrincs_block trHSym := symRun {} trH 0x1000#64 40
shrincs_block trRSym := symRun {} trR 0x1000#64 40
shrincs_block trSSym := symRun { noAlias := true } trS 0x1000#64 40

/-- Registers that `ht_tree` keeps in its leaf loop: frame `F`, heap `H`, metadata row `M`, next leaf `i`. -/
structure TreeRegs (t : MachineState) (F l tree H M : Nat) (pr op : Word) (i : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 H
  r19 : t.getReg .x19 = pr
  r20 : t.getReg .x20 = op
  r21 : t.getReg .x21 = BitVec.ofNat 64 M
  r22 : t.getReg .x22 = BitVec.ofNat 64 i

theorem TreeRegs.keep {s t : MachineState} {F l tree H M : Nat} {pr op : Word} {i : Nat} (h : TreeRegs s F l tree H M pr op i)
    {cl : List Reg} (hr : RegsPreserved cl s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ cl) : TreeRegs t F l tree H M pr op i := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  exact ⟨(hr _ h1).trans h.r2, (hr _ h2).trans h.r8, (hr _ h3).trans h.r9, (hr _ h4).trans h.r18, (hr _ h5).trans h.r19, (hr _ h6).trans h.r20,
    (hr _ h7).trans h.r21, (hr _ h8).trans h.r22⟩

/-- The entries of the metadata row that `ht_tree` reads. -/
structure MetaR (t : MachineState) (M l : Nat) : Prop where
  m0 : t.getMem (BitVec.ofNat 64 M) = BitVec.ofNat 64 (htHeight l)
  m8 : t.getMem (BitVec.ofNat 64 M + 8#64) = BitVec.ofNat 64 (htN l)
  m24 : t.getMem (BitVec.ofNat 64 M + 24#64) = BitVec.ofNat 64 (htL l)
  m32 : t.getMem (BitVec.ofNat 64 M + 32#64) = BitVec.ofNat 64 (htW l)
  m104 : t.getMem (BitVec.ofNat 64 M + 104#64) = BitVec.ofNat 64 (htDeep l)
  m112 : t.getMem (BitVec.ofNat 64 M + 112#64) = BitVec.ofNat 64 (slotA (1 + htChainOff l))

theorem shr_ofNat (n k : Nat) (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n >>> k : Word) = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

section
variable {F l tree H M : Nat} {pr op : Word} {i : Nat}

private theorem sg_tree_s0' : CodeAt signImage (SG_PC_ht_tree + 0#64) (CODE_ht_tree.take 32) := by
  simpa only [BitVec.add_zero] using sg_tree_s0

theorem trA_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0x50#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) :
    ∃ t, ColdSteps s 3 6 t ∧ t.pc = SG_PC_ht_tree + (if i % 12 = 0 then 0x5c#64 else 0x84#64) ∧ RegsPreserved [.x5, .x6] s t ∧ t.getReg .x6 = 12#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  have hc : CodeAt signImage (SG_PC_ht_tree + 0x50#64) trA := by
    have h1 := piece (off' := 0x50#64) sg_tree_s0' 20 3 (by decide) rfl
    have h2 : ((CODE_ht_tree.take 32).drop 20).take 3 = trA := by decide +kernel
    rwa [h2] at h1
  refine ⟨_, symRun_cold_reloc trASym rfl hc s hpc (by simp [Result.obligsSafe, trASym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, rfl, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trASym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, VfCommonHelpers.rv64_remu_ofNat i 12 hi (by decide) (by decide)]
  by_cases h0 : i % 12 = 0
  · rw [h0]; exact bv_reloc_off _ _ _ _ rfl
  · have : (BitVec.ofNat 64 (i % 12) != 0#64) = true := bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) h0)
    rw [this, if_neg h0]; exact bv_reloc_off _ _ _ _ rfl

theorem trB_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0x5c#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) (h6 : s.getReg .x6 = 12#64) :
    ∃ t, ColdSteps s 4 10 t ∧ t.pc = SG_PC_ht_tree + (if BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64 then 0x84#64 else 0x6c#64) ∧ RegsPreserved [.x5, .x12, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x12 = BitVec.ofNat 64 (i / 12) ∧ t.getReg .x23 = coefBufB := by
  have hc : CodeAt signImage (SG_PC_ht_tree + 0x5c#64) trB := by
    have h1 := piece (off' := 0x5c#64) sg_tree_s0' 23 4 (by decide) rfl
    have h2 : ((CODE_ht_tree.take 32).drop 23).take 4 = trB := by decide +kernel
    rwa [h2] at h1
  have e : rv64_divu (BitVec.ofNat 64 i) 12#64 = BitVec.ofNat 64 (i / 12) :=
    VfCommonHelpers.rv64_divu_ofNat i 12 hi (by decide) (by decide)
  refine ⟨_, symRun_cold_reloc trBSym rfl hc s hpc (by simp [Result.obligsSafe, trBSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, rfl⟩
  · simp only [SymState.toState_pc, trBSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r19, h6, e]
    by_cases h0 : BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64
    · rw [if_pos h0, if_pos (beq_iff_eq.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl
    · rw [if_neg h0, if_neg (fun h => h0 (beq_iff_eq.mp h))]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, trBSym.res, RegFile.get, E.eval, BinOp.eval, h.r22, h6, e]

theorem trC_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0x6c#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) (h23 : s.getReg .x23 = coefBufB) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = SG_PC_ht_tree + 0x80#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      t.getReg .x14 = coefBufA ∧ t.getReg .x23 = coefBufA := by
  have hc : CodeAt signImage (SG_PC_ht_tree + 0x6c#64) trC := by
    have h1 := piece (off' := 0x6c#64) sg_tree_s0' 27 5 (by decide) rfl
    have h2 : ((CODE_ht_tree.take 32).drop 27).take 5 = trC := by decide +kernel
    rwa [h2] at h1
  unfold MEMORY_BYTES at hMhi
  have hMlo' := hMlo; unfold VM_HI at hMlo'
  refine ⟨_, symRun_cold_reloc trCSym rfl hc s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trCSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, trCSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]
    oblwSafe
  · simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m8]
  all_goals
    simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h23]
    decide

theorem trD_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0x84#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = SG_PC_ht_tree + (if BitVec.ofNat 64 i = pr then 0x88#64 else 0xa0#64) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_cold_reloc trDSym rfl (piece (off' := 0x84#64) sg_tree_s1 0 1 (by decide) rfl) s hpc (by simp [Result.obligsSafe, trDSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trDSym.res, E.eval, CmpOp.eval, h.r22, h.r19]
  by_cases h0 : BitVec.ofNat 64 i = pr
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trE_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0x88#64) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = SG_PC_ht_tree + 0xcc#64 ∧ RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem ADDR_AUTH0 ∧ t.getReg .x11 = s.getMem (ADDR_AUTH0 + 8#64) ∧ t.getReg .x12 = s.getMem (ADDR_AUTH0 + 16#64) := by
  refine ⟨_, symRun_cold_reloc trESym rfl (piece (off' := 0x88#64) sg_tree_s1 1 6 (by decide) rfl) s hpc (by simp [Result.obligsSafe, trESym.res, Oblig.allSafe]),
    bv_reloc_off _ _ _ _ (by simp [trESym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩ <;>
  simp only [SymState.toState_getReg, trESym.res, RegFile.get, E.eval] <;> rfl

theorem trF_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0xa0#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_ht_tree + (if BitVec.ofNat 64 i = op then 0xa8#64 else 0xac#64) ∧ RegsPreserved [.x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = BitVec.ofNat 64 0 := by
  refine ⟨_, symRun_cold_reloc trFSym rfl (piece (off' := 0xa0#64) sg_tree_s1 7 2 (by decide) rfl) s hpc (by simp [Result.obligsSafe, trFSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩
  simp only [SymState.toState_pc, trFSym.res, E.eval, CmpOp.eval, h.r22, h.r20]
  by_cases h0 : BitVec.ofNat 64 i = op
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trG_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0xa8#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = SG_PC_ht_tree + 0xac#64 ∧ RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
  unfold MEMORY_BYTES at hMhi
  have hMlo' := hMlo; unfold VM_HI at hMlo'
  refine ⟨_, symRun_cold_reloc trGSym rfl (piece (off' := 0xa8#64) sg_tree_s1 9 1 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.obligsSafe, trGSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]
    oblwSafe
  · simp only [SymState.toState_getReg, trGSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m112]

theorem trH_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0xac#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = SG_PC_ht_tree + 0xc8#64 ∧ RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = BitVec.ofNat 64 i ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x16 = s.getReg .x23 := by
  unfold MEMORY_BYTES at hMhi
  have hMlo' := hMlo; unfold VM_HI at hMlo'
  refine ⟨_, symRun_cold_reloc trHSym rfl (piece (off' := 0xac#64) sg_tree_s1 10 7 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trHSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, h.r22, ?_, ?_, rfl⟩
  · simp only [Result.obligsSafe, trHSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]
    oblwSafe
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m24]
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m32]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem trR_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0xcc#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = SG_PC_ht_tree + 0xe0#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 i ∧ t.getReg .x11 = BitVec.ofNat 64 (htDeep l) ∧ t.getReg .x13 = s.getReg .x10 ∧ t.getReg .x14 = s.getReg .x11 ∧
      t.getReg .x15 = s.getReg .x12 := by
  unfold MEMORY_BYTES at hMhi
  have hMlo' := hMlo; unfold VM_HI at hMlo'
  refine ⟨_, symRun_cold_reloc trRSym rfl (piece (off' := 0xcc#64) sg_tree_s2 0 5 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trRSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r22, ?_, rfl, rfl, rfl⟩
  · simp only [Result.obligsSafe, trRSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]
    oblwSafe
  · simp only [SymState.toState_getReg, trRSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m104]

/-- Heap slot of leaf `i`. -/
def leafSlot (l i : Nat) : Nat := 2 ^ (htHeight l - shallow l i) + leafIdx l i

theorem trS_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0xe4#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) (hH8 : H % 8 = 0) (hH : H + 0x10000 ≤ 0x200000) (hq : leafSlot l i < 2048)
    (hhb : htHeight l ≤ 10) (hh : shallow l i ≤ htHeight l) (hi : i < 1000) (hN : htN l ≤ 992)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (leafIdx l i)) (h11 : s.getReg .x11 = BitVec.ofNat 64 (shallow l i)) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = SG_PC_ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧ RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] s t ∧ t.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i)) = s.getReg .x13 ∧ t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i) + 8#64) = s.getReg .x14 ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i) + 16#64) = s.getReg .x15 := by
  unfold MEMORY_BYTES at hMhi
  have hMlo' := hMlo; unfold VM_HI at hMlo'
  have e1 : (1#64 <<< ((BitVec.ofNat 64 (htHeight l) - BitVec.ofNat 64 (shallow l i) : Word).toNat % 64) : Word) = BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) := by
    rw [bv_ofNat_sub hh (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : htHeight l - shallow l i < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, shl_ofNat, Nat.one_mul]
  have e2 : (BitVec.ofNat 64 H + (BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) + BitVec.ofNat 64 (leafIdx l i)) <<< ((5#64 : Word).toNat % 64) : Word) =
      BitVec.ofNat 64 (H + 32 * leafSlot l i) := by
    rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl, shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm _ (2 ^ 5)]; rfl
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  generalize leafSlot l i = q at *
  refine ⟨_, symRun_cold_reloc trSSym rfl (piece (off' := 0xe4#64) sg_tree_s3 0 13 (by decide) rfl) s hpc ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, trSSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2]
    oblwSafe
  · simp only [SymState.toState_pc, trSSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r21, hm.m8, e4, ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htN l < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < htN l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [trSSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
  · exact (congrArg (· + 1#64) h.r22).trans e4
  all_goals
    simp only [SymState.toState_getMem, trSSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2, BitVec.add_zero]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeAllBlocks

section E1TreeAllFrame

/-! # Lane T2: entry, exit, and search-call setup of `ht_tree` (straight-line guest VM) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def trP : List (BitVec 32) := CODE_ht_tree.take 20
def trT : List (BitVec 32) := (treeC3.drop 13).take 3
def trX : List (BitVec 32) := (CODE_ht_tree.drop 74).take 12
shrincs_block trPSym := symRun {} trP 0x1000#64 40
shrincs_block trTSym := symRun {} trT 0x1000#64 40
shrincs_block trXSym := symRun {} trX 0x1000#64 40

def treeSave : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x23, 64), (.x24, 72), (.x25, 80)]
/-- Registers that `ht_tree` changes before it restores them. -/
def treeAll : List Reg := callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]

theorem treeFrame (F : Nat) :
    (BitVec.ofNat 64 (F + 112) + 18446744073709551504#64 : Word) = BitVec.ofNat 64 (F + 0) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551512#64 : Word) = BitVec.ofNat 64 (F + 8) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551520#64 : Word) = BitVec.ofNat 64 (F + 16) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551528#64 : Word) = BitVec.ofNat 64 (F + 24) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551536#64 : Word) = BitVec.ofNat 64 (F + 32) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (F + 40) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551552#64 : Word) = BitVec.ofNat 64 (F + 48) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551560#64 : Word) = BitVec.ofNat 64 (F + 56) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551568#64 : Word) = BitVec.ofNat 64 (F + 64) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551576#64 : Word) = BitVec.ofNat 64 (F + 72) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551584#64 : Word) = BitVec.ofNat 64 (F + 80) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551600#64 : Word) = BitVec.ofNat 64 (F + 96) :=
  ⟨below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num)⟩

section
variable {F l tree H M : Nat} {pr op : Word} {i : Nat}

theorem trP_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t, ColdSteps s 20 20 t ∧ t.pc = SG_PC_ht_tree + 0x50#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16 := by
  unfold MEMORY_BYTES at hFhi
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := treeFrame F
  have hc : CodeAt signImage SG_PC_ht_tree trP := by
    have h1 := codeAt_SG_ht_tree.piece 0 20 (by decide +kernel)
    rwa [BitVec.add_zero] at h1
  refine ⟨_, symRun_cold_reloc trPSym rfl hc s hpc ?_,
    bv_reloc_eq _ _ _ (by simp [trPSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ⟨?_, ha0, ha1, ha2, ha3, ha4, ha5, rfl⟩, ?_, ?_⟩
  · simp only [Result.obligsSafe, trPSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
    oblwSafe
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [trPSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, trPSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  · simp only [Saved, treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, trPSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] <;> memw
  · simp only [SymState.toState_getMem, trPSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
    memw

/-- Exit (`CODE_ht_tree[74..86]`, 13 straight-line cold steps). -/
theorem trX_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0x128#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  have hc : CodeAt signImage (SG_PC_ht_tree + 0x128#64) trX := by
    have h1 := piece (off' := 0x128#64) sg_tree_s4 0 12 (by decide) rfl
    have h2 : ((CODE_ht_tree.drop 74).drop 0).take 12 = trX := by decide +kernel
    rwa [h2] at h1
  have st1 := symRun_cold_reloc trXSym rfl hc s hpc (by
    simp only [Result.obligsSafe, trXSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp]
    oblwSafe)
  have pc1 := bv_reloc_off SG_PC_ht_tree 0x128#64 (trXSym.res.pc.eval s) 0x158#64 (by simp [trXSym.res, E.eval])
  have hpc_ret : (trXSym.res.st.toState s (trXSym.res.pc.eval s + (SG_PC_ht_tree + 0x128#64 - 0x1000#64))).pc =
      (SG_PC_ht_tree + 0x128#64) + BitVec.ofNat 64 (4 * 12) := by
    rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl
  have st2 := PSteps.of_ret (P := ColdPC) sg_tree_s4 12 rfl
    (trXSym.res.st.toState s (trXSym.res.pc.eval s + (SG_PC_ht_tree + 0x128#64 - 0x1000#64)))
    hpc_ret (by rw [hpc_ret]; exact htTree_cold_all 86 (by decide))
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: treeSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, trXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  · simp only [treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, trXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

/-- Arguments of the search. -/
theorem trT_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_tree + 0x118#64) (h : TreeRegs s F l tree H M pr op i)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_ht_tree + 0x124#64 ∧ RegsPreserved [.x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem (BitVec.ofNat 64 (F + 96)) ∧ t.getReg .x11 = BitVec.ofNat 64 H ∧ t.getReg .x12 = BitVec.ofNat 64 tree := by
  unfold MEMORY_BYTES at hFhi
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  refine ⟨_, symRun_cold_reloc trTSym rfl (piece (off' := 0x118#64) sg_tree_s3 13 3 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trTSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, trTSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r2]
    oblwSafe
  · simp only [SymState.toState_getReg, trTSym.res, RegFile.get, E.eval, BinOp.eval, h.r2, BitVec.ofNat_add]
  · exact h.r18
  · exact h.r9

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeAllFrame

section E1TreeAllOne

/-! # Lane T2: one leaf of `ht_tree` (hybrid VM) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- `∀ rng ∈ [..], ..` as a conjunction. -/
macro "rngs" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] $(loc)?)

/-- Where the opened leaf goes. -/
def opR (l : Nat) (opn : Option Nat) : Nat × Nat := if opn = none then (0, 0) else (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1)))

/-- What holds at the entry of `ht_tree`; `s` is the state there, `F` the new frame. -/
structure TreeCtx (s : MachineState) (F l tree H M : Nat) (pr op : Word) (seed : BitVec 128) (pre : Option Pre) (opn : Option Nat) (ds : List Nat) : Prop where
  hl : l < 4
  F8 : F % 8 = 0
  Flo : 0xfe00a0 ≤ F
  Fhi : F + 112 ≤ MEMORY_BYTES
  M8 : M % 8 = 0
  Mlo : F + 112 ≤ M
  Mhi : M + 128 ≤ MEMORY_BYTES
  hH : H = 0x50000 ∨ H = 0x100000
  row : MetaR s M l
  seedm : SkSeedInMem s seed
  hpre : ∀ p, pre = some p → p.lf < htN l ∧ InLeaf l p.nd ∧ NodeAt s ADDR_AUTH0 p.nd ∧ CoefAt s coefBufB p.coefs
  hopn : ∀ lf, opn = some lf → lf < htN l ∧ (∀ p, pre = some p → p.lf ≠ lf) ∧ WDigs s ds (htL l)
  hds : ∀ c, ds.getD c 0 < htW l
  hpr : ∀ i < 1000, BitVec.ofNat 64 i = pr ↔ ∃ p, pre = some p ∧ p.lf = i
  hprg : ∀ g < 1000, BitVec.ofNat 64 g = rv64_divu pr 12#64 ↔ ∃ p, pre = some p ∧ p.lf / 12 = g
  hop : ∀ i < 1000, BitVec.ofNat 64 i = op ↔ opn = some i

/-- Memory that the leaf loop may change. -/
def treeW (F l H : Nat) (opn : Option Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), opR l opn, (H + 64, H + 64 * 2 ^ htHeight l), (F - 160, F + 112)]

/-- Before leaf `i`; `xs` are the leaves that are done. -/
structure LeavesInv (F l tree H M : Nat) (pr op : Word) (opn : Option Nat) (s : MachineState) (i : Nat) (xs : List (Node × List Node)) (t : MachineState) : Prop where
  regs : TreeRegs t F l tree H M pr op i
  keep : RegsPreserved treeAll s t
  mem : MemEqOutside (treeW F l H opn) s t
  saved : Saved treeSave F s t
  tab : t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16
  len : xs.length = i
  lt : ∀ x ∈ xs, InLeaf l x.1
  nodes : ∀ j < i, NodeAt t (BitVec.ofNat 64 (H + 32 * leafSlot l j)) (xs.getD j (0, [])).1
  opened : ∀ lf, opn = some lf → lf < i → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((xs.getD lf (0, [])).2.getD c 0)

theorem opR_bd {l : Nat} (hl : l < 4) (opn : Option Nat) : opn = none ∧ opR l opn = (0, 0) ∨
    0x2000 ≤ (opR l opn).1 ∧ (opR l opn).2 ≤ 0x30a0 ∧ opR l opn = (slotA (1 + htChainOff l), slotA (1 + htChainOff l) + 32 * htL l) ∧ opn ≠ none := by
  by_cases h : opn = none
  · left; exact ⟨h, if_pos h⟩
  · right
    simp only [opR, h, if_false]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp [slotA, htChainOff, htL, h]

theorem leafSlot_bd {l i : Nat} (hl : l < 4) (hi : i < htN l) : 2 ≤ leafSlot l i ∧ leafSlot l i < 2 * 2 ^ htHeight l ∧ leafSlot l i < 2048 ∧ shallow l i ≤ htHeight l := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp only [htN, leafSlot, leafIdx, shallow, htHeight, htDeep] at * <;> split_ifs <;> norm_num <;> omega

theorem leafSlot_inj {l i j : Nat} (hl : l < 4) (hi : i < htN l) (hj : j < htN l) (h : i ≠ j) : leafSlot l i ≠ leafSlot l j := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp only [htN, leafSlot, leafIdx, shallow, htHeight, htDeep] at * <;> split_ifs <;> norm_num <;> omega

section
variable {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
  {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
include C

/-- What the context says stays true in the loop. -/
theorem TreeCtx.still {t : MachineState} (hm : MemEqOutside (treeW F l H opn) s t) : MetaR t M l ∧ SkSeedInMem t seed ∧
    (∀ p, pre = some p → NodeAt t ADDR_AUTH0 p.nd ∧ CoefAt t coefBufB p.coefs) ∧ (opn ≠ none → WDigs t ds (htL l)) := by
  have h1 := opR_bd C.hl opn
  have hL := (htL_bd C.hl).2.1
  have h2 : 2 ^ htHeight l ≤ 1024 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi; have hH := C.hH
  unfold MEMORY_BYTES at hMh
  have K : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat ∧ a.toNat < 0x1600 ∨ 0x6000 ≤ a.toNat ∧ a.toNat < 0x50000 ∨ F + 112 ≤ a.toNat) →
      t.getMem a = s.getMem a := fun a ha => hm a (by
    simp only [treeW]; rngs
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
    rcases h1 with ⟨_, e⟩ | ⟨e1, e2, _⟩
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega)
  refine ⟨?_, ⟨?_, ?_⟩, fun p hp => ⟨?_, ?_⟩, fun h => ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := C.row
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · rw [K _ (by natw; omega)]; exact C.seedm.1
  · rw [K _ (by natw; omega)]; exact C.seedm.2
  · obtain ⟨g1, g2, g3⟩ := (C.hpre p hp).2.2.1
    refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · have hc := (C.hpre p hp).2.2.2
    have hl9 := hc.len
    refine ⟨hc.pos, hc.len, hc.lt, fun i hi => ?_, (K _ (by natw; omega)).trans hc.last⟩
    obtain ⟨g1, g2, g3⟩ := hc.mem i hi
    refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · obtain ⟨lf, hlf⟩ := Option.ne_none_iff_exists'.mp h
    intro c hc
    rw [K _ (by natw; omega)]
    exact (C.hopn lf hlf).2.2 c hc

/-- Leaf `i` of the ideal tree. -/
def leaf1M (l tree : Nat) (pre : Option Pre) (ds co : List Nat) (i : Nat) : OracleComp HashSpec (Node × List Node) :=
  match pre with
  | some p => if p.lf = i then pure (p.nd, []) else htLeafM l tree i co ds
  | none => htLeafM l tree i co ds

/-- Node of leaf `i` in registers: the known one, or a call of `ht_leaf` (hybrid VM). -/
theorem getLeaf_spec (route : FullRoute l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = SG_PC_ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    HybRun t (leaf1M l tree pre ds co i) (87600 + if opn = some i then 18500 else 0) (fun u a c => u.pc = SG_PC_ht_tree + 0xcc#64 ∧ NodeRegs u .x10 .x11 .x12 a.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if opn = some i then opR l opn else (0, 0), (F - 160, F)] t u ∧ InLeaf l a.1 ∧
      (opn = some i → ∀ c < htL l, NodeAt u (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (a.2.getD c 0)) ∧ Cost c (104224 + if opn = some i then 19200 else 0) (htL l * (htW l - 1) + 2 + dblN l)) := by
  obtain ⟨S1, S2, S3, S4⟩ := C.still I.mem
  have hN := htN_bd C.hl
  have hMlo : VM_HI ≤ M := by have := C.Flo; have := C.Mlo; unfold VM_HI; omega
  obtain ⟨t1, a1, p1, r1, m1⟩ := trD_spec t hpc I.regs
  by_cases hp : ∃ p, pre = some p ∧ p.lf = i
  · rw [if_pos ((C.hpr i (by omega)).mpr hp)] at p1
    obtain ⟨p, hp, hpi⟩ := hp
    obtain ⟨t2, a2, p2, r2, m2, v0, v1, v2⟩ := trE_spec t1 p1
    rw [show leaf1M l tree pre ds co i = pure (p.nd, []) by rw [hp]; exact if_pos hpi]
    refine (HybRun.of_cold_steps_val27 (a1.trans a2) (p.nd, [])).conseq (by split_ifs <;> decide) ?_
    rintro u a c ⟨rfl, rfl, _, hcy, hbl, _⟩ _
    obtain ⟨g1, g2, g3⟩ := (S3 p hp).1
    exact ⟨p2, ⟨v0.trans ((m1 _).trans g1), v1.trans ((m1 _).trans g2), v2.trans ((m1 _).trans g3)⟩, r1.trans r2 (by decide) (by decide),
      fun a _ => (m2 a).trans (m1 a), (C.hpre p hp).2.1, fun h => absurd hpi ((C.hopn i h).2.1 p hp), ⟨by omega, by omega⟩⟩
  · rw [if_neg (fun h => hp ((C.hpr i (by omega)).mp h))] at p1
    have hM : leaf1M l tree pre ds co i = htLeafM l tree i co ds := by
      unfold leaf1M
      cases pre with
      | none => rfl
      | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    have R1 := I.regs.keep r1 (by decide)
    obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trF_spec t1 p1 R1
    have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M l := fun hv =>
      ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
    obtain ⟨t3, kk, sv, hkk, a3, p3, r3, m3, y13, hsv⟩ : ∃ t3 kk sv, kk ≤ 1 ∧ ColdSteps t2 kk kk t3 ∧ t3.pc = SG_PC_ht_tree + 0xac#64 ∧ RegsPreserved [.x13] t2 t3 ∧
        (∀ a, t3.getMem a = t2.getMem a) ∧ t3.getReg .x13 = BitVec.ofNat 64 sv ∧ sv = if opn = some i then slotA (1 + htChainOff l) else 0 := by
      by_cases ho : opn = some i
      · rw [if_pos ((C.hop i (by omega)).mpr ho)] at p2
        obtain ⟨t3, h1, h2, h3, h4, h5⟩ := trG_spec t2 p2 (R1.keep r2 (by decide)) (mk fun a => (m2 a).trans (m1 a)) C.M8 hMlo C.Mhi
        exact ⟨t3, 1, _, le_rfl, h1, h2, h3, h4, h5, (if_pos ho).symm⟩
      · rw [if_neg (fun h => ho ((C.hop i (by omega)).mp h))] at p2
        exact ⟨t2, 0, 0, by decide, PSteps.refl _, p2, RegsPreserved.refl _ _, fun _ => rfl, x13, (if_neg ho).symm⟩
    have M3 : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
    have R3 : RegsPreserved [.x13] t t3 := (r1.trans r2 (by decide) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
    obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trH_spec t3 p3 (I.regs.keep R3 (by decide)) (mk M3) C.hl C.M8 hMlo C.Mhi
    obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := cold_call_step sg_tree_c1 (htTree_cold_all 50 (by decide)) t4 p4
    have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3 a))
    have R5 : RegsPreserved callerClob t t5 := (R3.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
    have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
    have hF := C.Flo; have hFh := C.Fhi; have hF8 := C.F8
    have hmb : MEMORY_BYTES = 16777216 := rfl
    have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have hs0 : slotA (1 + htChainOff l) ≠ 0 := by simp [slotA]
    have run := htLeaf_hyb t5 p5 l tree i co ds cb sv C.hl route hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp)) C.hds
      (by
        rw [hsv]
        by_cases ho : opn = some i
        · right; exact ⟨if_pos ho, fun c hc => (M5 _).trans (S4 (by rw [ho]; simp) c hc)⟩
        · left; exact if_neg ho)
      ⟨by rw [sp5]; exact hF8, by rw [sp5]; omega, by rw [sp5]; omega⟩ (by rw [sp5]; unfold VM_HI; omega)
      ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
      ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans y13)) ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15)
      ((k5 _ (by decide)).trans (x16.trans ((R3 _ (by decide)).trans h23)))
    refine (hybPre ((((a1.trans a2).trans a3).trans a4).trans a5) run fun u a c0 c' _ hc0 hbl0 _ ⟨⟨q1, q2, q3⟩, q4, q5, q6, q7⟩ => ?_).conseq
      (by rw [hsv]; by_cases ho : opn = some i <;> simp [ho, hs0] <;> omega) (fun _ _ _ h _ => h)
    refine ⟨by rw [q1, ra5]; decide, q4, R5.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => ?_, q5, fun ho c hc => ?_, ?_⟩
    · rw [q3 b, M5]
      rngs at hb ⊢
      refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by rw [stk, sp5]; exact hb.2.2.2.2⟩
      have hb3 := hb.2.2.2.1
      by_cases ho : opn = some i
      · rw [if_pos ho] at hb3 hsv
        rcases opR_bd C.hl opn with ⟨e, _⟩ | ⟨_, _, e, _⟩
        · rw [ho] at e; exact absurd e (by simp)
        · rw [e] at hb3; rw [hsv, if_neg hs0]; exact hb3
      · rw [if_neg ho] at hb3 hsv
        rw [if_pos hsv]; exact hb3
    · rw [if_pos ho] at hsv
      have := q6 (by rw [hsv]; exact hs0) c hc
      rwa [hsv, show slotA (1 + htChainOff l) + 32 * c = slotA (1 + htChainOff l + c) by simp only [slotA]; omega] at this
    · have h7c := q7.1; have h7b := q7.2
      have hite : (if sv = 0 then 103900 else 123100) = 103900 + if opn = some i then 19200 else 0 := by
        rw [hsv]; by_cases ho : opn = some i <;> simp [ho, hs0]
      exact ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeAllOne

section E1TreeAllLeaves

/-! # Lane T2: the leaf loop of `ht_tree` (hybrid VM) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- Sequence loop where at most one special iteration `sp` incurs extra `(Em, EK)` cost. -/
private theorem hyb_seqM_run1 {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop}
    {n sp m K B Em EK : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s →
      HybRun s (f i) (m + if i = sp then Em else 0)
        (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c (K + if i = sp then EK else 0) B)) :
    ∀ k i xs s, i + k = n → I i xs s →
      HybRun s (seqM f k i) (k * m + if i ≤ sp ∧ sp < n then Em else 0)
        (fun t as c => I n (xs ++ as) t ∧ Cost c (k * K + if i ≤ sp ∧ sp < n then EK else 0) (k * B)) := by
  intro k
  induction k with
  | zero =>
    intro i xs s hi hI
    refine (HybRun.ret ([] : List α)).conseq (Nat.zero_le _) ?_
    rintro t _ c ⟨rfl, rfl, rfl⟩ _
    exact ⟨by simpa [show i = n by omega] using hI, by simp [Cost]⟩
  | succ k ih =>
    intro i xs s hi hI
    rw [seqM]
    refine (HybRun.bind_flat (m₂ := k * m + if i + 1 ≤ sp ∧ sp < n then Em else 0) (hstep i xs s (by omega) hI) ?_).conseq
      (by rw [Nat.succ_mul]; split_ifs <;> omega) (fun _ _ _ h _ => h)
    rintro t a c ⟨h1, h2⟩ _
    have h3 := (ih (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
    rw [map_eq_bind_pure_comp] at h3
    refine h3.conseq le_rfl ?_
    rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
    exact ⟨by simpa using h4, cost_mono (cost_add h2 h5) (by rw [Nat.succ_mul]; split_ifs <;> omega) (by rw [Nat.succ_mul]; omega)⟩

section
variable {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
  {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
include C

/-- Leaf `i`, from `tr_have` to the next round (hybrid VM). -/
theorem leaf_step (route : FullRoute l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = SG_PC_ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    HybRun t (leaf1M l tree pre ds co i) (88250 + if opn = some i then 18500 else 0) (fun u a c => u.pc = SG_PC_ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧
      LeavesInv F l tree H M pr op opn s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧ Cost c (104926 + if opn = some i then 19200 else 0) (htL l * (htW l - 1) + 2 + dblN l)) := by
  have hN := htN_bd C.hl
  have hb := leafSlot_bd C.hl hi
  have hoR := opR_bd C.hl opn
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hmb] at hMh
  have hMlo : VM_HI ≤ M := by unfold VM_HI; omega
  have hhb : htHeight l ≤ 10 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  refine (HybRun.then_steps_var27 (M := 26) (getLeaf_spec C route co cb hcb i xs t hi I hpc h23 hco) ?_).conseq (by split_ifs <;> decide) (fun _ _ _ h _ => h)
  rintro t1 a c ⟨p1, v1, r1, m1, lt1, o1, c1⟩ _
  have hiR : (if opn = some i then opR l opn else (0, 0)) = (0, 0) ∨ 0x2000 ≤ (if opn = some i then opR l opn else (0, 0)).1 ∧
      (if opn = some i then opR l opn else (0, 0)).2 ≤ 0x30a0 ∧ (if opn = some i then opR l opn else (0, 0)) = opR l opn ∧ opn = some i := by
    by_cases ho : opn = some i
    · rw [if_pos ho]
      rcases hoR with ⟨e, _⟩ | ⟨e1, e2, _⟩
      · rw [ho] at e; exact absurd e (by simp)
      · exact Or.inr ⟨e1, e2, rfl, ho⟩
    · exact Or.inl (if_neg ho)
  generalize (if opn = some i then opR l opn else (0, 0)) = iR at m1 hiR
  have kR : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ callerClob := by decide
  have mem1 : MemEqOutside (treeW F l H opn) s t1 := fun b hb => by
    rw [m1 b, I.mem b hb]
    simp only [treeW] at hb; rngs at hb ⊢
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by omega⟩
    rcases hiR with e | ⟨_, _, e, _⟩
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · rw [e]; exact hb.2.2.2.2.2.1
  have R1 := I.regs.keep r1 kR
  obtain ⟨t2, a2, p2, r2, m2, x10, x11, x13, x14, x15⟩ := trR_spec t1 p1 R1 (C.still mem1).1 C.M8 hMlo C.Mhi
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := cold_call_step sg_tree_c2 (htTree_cold_all 56 (by decide)) t2 p2
  obtain ⟨t4, a4, y10, y11, p4, r4, m4⟩ := leafPos_cold t3 p3 l i C.hl hi ((r3 _ (by decide)).trans x10) ((r3 _ (by decide)).trans x11)
  have M4 : ∀ b, t4.getMem b = t1.getMem b := fun b => (m4 b (by simp)).trans ((m3 b).trans (m2 b))
  have R4 : RegsPreserved callerClob t1 t4 := (r2.trans r3 (c := callerClob) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)
  obtain ⟨t5, a5, p5, r5, m5, z22, g0, g8, g16⟩ := trS_spec t4 (by rw [p4, ra3]; decide) (R1.keep R4 kR)
    (C.still (fun b hb => (M4 b).trans (mem1 b hb))).1 C.M8 hMlo C.Mhi (by omega) (by omega) hb.2.2.1 hhb hb.2.2.2 (by omega) hN y10 y11
  have k4 : ∀ r ∈ [Reg.x13, .x14, .x15], t4.getReg r = t2.getReg r := by
    intro r hr
    have h1 : ∀ r ∈ [Reg.x13, .x14, .x15], r ∉ [Reg.x5, .x10, .x11] ∧ r ∉ [Reg.x1] := by decide
    exact (r4 r (h1 r hr).1).trans (r3 r (h1 r hr).2)
  have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
    ((r1.trans R4 (fun _ h => h) (fun _ h => h)).trans r5 (c := .x22 :: callerClob) (fun _ h => List.mem_cons_of_mem _ h) (by decide))
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), iR, (F - 160, F), (H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] t t5 := fun b hb => by
    rngs at hb
    rw [m5 b (by rngs; exact hb.2.2.2.2.2), M4, m1 b (by rngs; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩)]
  have hlen := I.len
  have hiR' : iR = (0, 0) ∨ 0x2000 ≤ iR.1 ∧ iR.2 ≤ 0x30a0 := hiR.imp id fun h => ⟨h.1, h.2.1⟩
  have K : ∀ b : Word, (0x1780 ≤ b.toNat ∧ b.toNat < 0x2000 ∨ 0x30a0 ≤ b.toNat ∧ b.toNat < 0x3600 ∨ 0x38d0 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) →
      (b.toNat < H + 32 * leafSlot l i ∨ H + 32 * leafSlot l i + 32 ≤ b.toNat) → t5.getMem b = t.getMem b := fun b h1 h2 h3 => M5 b (by
    rngs
    refine ⟨by omega, by omega, by omega, ?_, h2, h3⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega)
  refine ⟨26, 26, t5, le_rfl, PSteps.of_eq (((a2.trans a3).trans a4).trans a5) rfl rfl, fun hk hc_s _ hcy_s => ⟨p5, ?_, (R5 _ (by decide)).trans h23, ?_, ?_⟩⟩
  · have S := I.regs
    refine ⟨⟨(R5 _ (by decide)).trans S.r2, (R5 _ (by decide)).trans S.r8, (R5 _ (by decide)).trans S.r9, (R5 _ (by decide)).trans S.r18,
      (R5 _ (by decide)).trans S.r19, (R5 _ (by decide)).trans S.r20, (R5 _ (by decide)).trans S.r21, z22⟩,
      I.keep.trans R5 (fun _ h => h) (by decide), fun b hb' => ?_, fun p hp => ?_, ?_, by simp [hlen], ?_, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb'
      simp only [treeW] at hb''; rngs at hb''
      rw [m5 b (by rngs; omega), M4, mem1 b hb']
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.tab
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact I.lt x h
      · rw [List.mem_singleton.mp h]; exact lt1
    · rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · have hne := leafSlot_inj C.hl (by omega : j < htN l) hi (by omega)
        have hbj := leafSlot_bd C.hl (by omega : j < htN l)
        obtain ⟨e0, e8, e16⟩ := I.nodes j h
        refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans ((k4 _ (by decide)).trans (x13.trans v1.1)), g8.trans ((k4 _ (by decide)).trans (x14.trans v1.2.1)),
          g16.trans ((k4 _ (by decide)).trans (x15.trans v1.2.2))⟩
    · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · have e : iR = (0, 0) := by
          rcases hiR with e | ⟨_, _, _, e⟩
          · exact e
          · rw [hlf] at e; exact absurd (Option.some.inj e) (by omega)
        refine (I.opened lf hlf h c hc).of_memEqOutside M5 ?_ ?_ ?_ <;> rw [hsl, e] <;> rngs <;> natw <;> omega
      · obtain rfl : lf = i := by omega
        refine (o1 hlf c hc).of_memEqOutside (fun b hb => (m5 b hb).trans (M4 b)) ?_ ?_ ?_ <;> rw [hsl] <;> rngs <;> natw <;> omega
  · have hcl := hco.len
    have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
    refine coef_keep M5 hco (cbuf hcb) ?_
    rngs
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega
  · have h1c := c1.1; have h1b := c1.2
    exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩

/-- Coefficients of a group: the known ones, or a call of `coefs`. -/
def coM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (g : Nat) : OracleComp HashSpec (List Nat) :=
  match pre with
  | some p => if p.lf / 12 = g then pure p.coefs else coefsM seed l tree g
  | none => coefsM seed l tree g

theorem group_head (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (12 * g) xs t)
    (hpc : t.pc = SG_PC_ht_tree + 0x50#64) :
    HybRun t (coM seed l tree pre g) 216885 (fun u co c => u.pc = SG_PC_ht_tree + 0x84#64 ∧ LeavesInv F l tree H M pr op opn s (12 * g) xs u ∧
      (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ∧ Cost c 216911 13) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hMlo : VM_HI ≤ M := by unfold VM_HI; omega
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x5c00, 0x5f28), (F - 160, F)] t u → LeavesInv F l tree H M pr op opn s (12 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x5f28 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by rngs; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len, I.lt, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb
      simp only [treeW] at hb''; rngs at hb''
      rw [hm b (by rngs; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega)]
      exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega)]
      exact I.tab
    · have hbj := leafSlot_bd C.hl (by omega : j < htN l)
      obtain ⟨e0, e8, e16⟩ := I.nodes j hj
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
    · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      have e := I.opened lf hlf hj c hc
      rw [hsl] at e ⊢
      obtain ⟨e0, e8, e16⟩ := e
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
  obtain ⟨t1, a1, p1, r1, x6, m1⟩ := trA_spec t hpc I.regs (by omega)
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trB_spec t1 p1 R1 (by omega) x6
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  by_cases hp : ∃ p, pre = some p ∧ p.lf / 12 = g
  · rw [if_pos ((C.hprg g (by omega)).mpr hp)] at p2
    obtain ⟨p, hp, hpg⟩ := hp
    rw [show coM seed l tree pre g = pure p.coefs by rw [hp]; exact if_pos hpg]
    refine (HybRun.of_cold_steps_val27 (a1.trans a2) p.coefs).conseq (by decide) ?_
    rintro u a c ⟨rfl, rfl, _, hcy, hbl, _⟩ _
    exact ⟨p2, I2, ⟨_, Or.inr rfl, x23, ((C.still I2.mem).2.2.1 p hp).2⟩, ⟨by omega, by omega⟩⟩
  · rw [if_neg (fun h => hp ((C.hprg g (by omega)).mp h))] at p2
    have hM : coM seed l tree pre g = coefsM seed l tree g := by
      unfold coM
      cases pre with
      | none => rfl
      | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trC_spec t2 p2 I2.regs (C.still I2.mem).1 C.M8 hMlo C.Mhi x23
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := cold_call_step sg_tree_c0 (htTree_cold_all 32 (by decide)) t3 p3
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
    have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
    have I4 := keepI t4 R4 (fun b _ => M4 b)
    have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
    have run := SgNat.hyb_coefs_nat t4 p4 seed l tree g coefBufA C.hl (by unfold nGrps; omega) (Or.inl rfl)
      ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ (by rw [sp4]; unfold VM_HI; omega)
      (C.still I4.mem).2.1 ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11)
      ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12)) ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
    refine (hybPre (((a1.trans a2).trans a3).trans a4) run fun u co c0 c' _ hc0 hbl0 _ ⟨⟨q1, q2, q3⟩, q4, _, q6⟩ => ?_).conseq
      (by decide) (fun _ _ _ h _ => h)
    refine ⟨by rw [q1, ra4]; decide, keepI u (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
      ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, ?_⟩
    · rw [q3 b, M4]
      rngs at hb ⊢
      rw [stk, sp4, show coefBufA.toNat = 0x5c00 from rfl]
      omega
    · have h6c := q6.1; have h6b := q6.2
      exact ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩

/-- One group of up to twelve leaves (hybrid VM). -/
theorem group_step (route : FullRoute l) (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (12 * g) xs t)
    (hpc : t.pc = SG_PC_ht_tree + 0x50#64) :
    HybRun t (coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0)
      (1276785 + if opn.map (· / 12) = some g then 18500 else 0) (fun u ys c =>
      u.pc = SG_PC_ht_tree + (if 12 * g + grpLeaves l g < htN l then 0x50#64 else 0x118#64) ∧ LeavesInv F l tree H M pr op opn s (12 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost c (1476995 + if opn.map (· / 12) = some g then 19200 else 0) (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13)) := by
  have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
  let sp : Nat := match opn with | some lf => if lf / 12 = g then lf % 12 else 12 | none => 12
  have hsp_eq : ∀ j < grpLeaves l g, (opn = some (12 * g + j)) ↔ j = sp := fun j hj => by
    cases opn with
    | none => simp [sp]; omega
    | some lf =>
      dsimp only [sp]
      by_cases hd : lf / 12 = g
      · rw [if_pos hd]; simp only [Option.some.injEq]; omega
      · rw [if_neg hd]; simp only [Option.some.injEq]; omega
  have hsp_lt : (0 ≤ sp ∧ sp < grpLeaves l g) → opn.map (· / 12) = some g := by
    cases opn with
    | none => simp [sp]; omega
    | some lf =>
      dsimp only [sp, Option.map_some]
      by_cases hd : lf / 12 = g
      · intro _; rw [hd]
      · rw [if_neg hd]; omega
  refine (HybRun.bind_flat (m₂ := 12 * 88325 + if opn.map (· / 12) = some g then 18500 else 0) (group_head C g xs t hg I hpc) ?_).conseq
    (by split_ifs <;> decide) (fun _ _ _ h _ => h)
  rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
  have loop := hyb_seqM_run1 (f := fun j => leaf1M l tree pre ds co (12 * g + j)) (n := grpLeaves l g) (sp := sp)
    (m := 88325) (K := 105007) (B := htL l * (htW l - 1) + 2 + dblN l) (Em := 18500) (EK := 19200)
    (I := fun j ys u => u.pc = SG_PC_ht_tree + (if j < grpLeaves l g then 0x84#64 else if 12 * g + j < htN l then 0x50#64 else 0x118#64) ∧
      LeavesInv F l tree H M pr op opn s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
    (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  · have hb1 : grpLeaves l g * 88325 ≤ 12 * 88325 := Nat.mul_le_mul_right _ (by omega)
    have hite_m : (if 0 ≤ sp ∧ sp < grpLeaves l g then 18500 else 0) ≤ if opn.map (· / 12) = some g then 18500 else 0 := by
      split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | exact absurd (hsp_lt ‹_›) ‹_›
    refine loop.conseq (Nat.add_le_add hb1 hite_m) ?_
    rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
    rw [if_neg (by omega)] at q1
    have hb2 : grpLeaves l g * 105007 ≤ 12 * 105007 := Nat.mul_le_mul_right _ (by omega)
    have hite_k : (if 0 ≤ sp ∧ sp < grpLeaves l g then 19200 else 0) ≤ if opn.map (· / 12) = some g then 19200 else 0 := by
      split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | exact absurd (hsp_lt ‹_›) ‹_›
    have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 2 + dblN l) ≤ 12 * (htL l * (htW l - 1) + 2 + dblN l) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by clear * - hb2 hite_k; omega) (by clear * - hb3; omega)⟩
  · rintro j ys u hj ⟨q1, q2, q3, q4⟩
    rw [if_pos hj] at q1
    have heq := hsp_eq j hj
    refine (HybRun.then_steps_var27 (M := 3) (leaf_step C route co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq
      (by simp only [heq]; omega) (fun _ _ _ h _ => h)
    rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
    rw [List.append_assoc] at e2
    by_cases hj' : j + 1 < grpLeaves l g
    · rw [if_pos (by omega)] at e1
      obtain ⟨w, b1, b2, b3, _, b4⟩ := trA_spec v e1 e2.regs (by have := htN_bd C.hl; omega)
      rw [if_neg (by omega)] at b2
      refine ⟨3, 6, w, le_rfl, b1, fun hk hc_a _ hcy_a => ⟨⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩, ?_⟩⟩
      · have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
        exact ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb), fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab,
          e2.len, e2.lt, fun j hj => nk (e2.nodes j hj), fun lf h1 h2 c hc => nk (e2.opened lf h1 h2 c hc)⟩
      · have h5c := e5.1; have h5b := e5.2
        have hite : (if opn = some (12 * g + j) then 19200 else 0) = if j = sp then 19200 else 0 := by simp only [heq]
        exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩
    · refine ⟨0, 0, v, by decide, PSteps.refl _, fun hk hc_a _ hcy_a => ⟨⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, ?_⟩⟩
      have h5c := e5.1; have h5b := e5.2
      have hite : (if opn = some (12 * g + j) then 19200 else 0) = if j = sp then 19200 else 0 := by simp only [heq]
      exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩

theorem leaves_run (route : FullRoute l) (t : MachineState) (I : LeavesInv F l tree H M pr op opn s 0 [] t) (hpc : t.pc = SG_PC_ht_tree + 0x50#64) :
    HybRun t (htLeavesM seed l tree pre ds) (nGrps l * 1276785 + 18500) (fun u xs c => u.pc = SG_PC_ht_tree + 0x118#64 ∧
      LeavesInv F l tree H M pr op opn s (htN l) xs u ∧ Cost c (nGrps l * 1476995 + 19200) (nGrps l * (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13))) := by
  have e : htLeavesM seed l tree pre ds = List.flatten <$> seqM (fun g => coM seed l tree pre g >>= fun co =>
      seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]
    cases pre with
    | none => rfl
    | some p =>
      unfold htLeavesM
      refine congrArg (fun f => seqM f (nGrps l) 0 >>= pure ∘ List.flatten) (funext fun g => ?_)
      simp only [coM, leaf1M]
      split_ifs <;> rfl
  have hN0 : 0 < htN l := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 11) / 12 := rfl
  let spg : Nat := match opn with | some lf => lf / 12 | none => nGrps l
  have hspg : ∀ g < nGrps l, (opn.map (· / 12) = some g) ↔ g = spg := fun g hg => by
    cases opn with
    | none => simp [spg]; omega
    | some lf => simp [spg, eq_comm]
  have loop := hyb_seqM_run1 (n := nGrps l) (sp := spg) (m := 1276785) (K := 1476995) (B := 12 * (htL l * (htW l - 1) + 2 + dblN l) + 13)
    (Em := 18500) (EK := 19200)
    (f := fun g => coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = SG_PC_ht_tree + (if 12 * g < htN l then 0x50#64 else 0x118#64) ∧ LeavesInv F l tree H M pr op opn s (min (12 * g) (htN l)) xss.flatten u) ?_
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  · rw [e]
    refine (loop.map List.flatten).conseq (by split_ifs <;> omega) ?_
    rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
    rw [if_neg (by omega)] at q1
    rw [Nat.min_eq_right (by omega), List.nil_append] at q2
    exact ⟨q1, q2, cost_mono q3 (by split_ifs <;> omega) le_rfl⟩
  · rintro g xss u hg ⟨q1, q2⟩
    have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
    have heqg := hspg g hg
    rw [if_pos (by omega)] at q1
    rw [Nat.min_eq_left (by omega)] at q2
    refine (group_step C route g _ u (by omega) q2 q1).conseq (by simp only [heqg]; omega) ?_
    rintro v ys c ⟨e1, e2, e3⟩ _
    refine ⟨⟨?_, ?_⟩, cost_mono e3 (by simp only [heqg]; omega) le_rfl⟩
    · rw [e1]
      by_cases h : 12 * g + grpLeaves l g < htN l
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · rw [List.flatten_append, List.flatten_singleton, show min (12 * (g + 1)) (htN l) = 12 * g + grpLeaves l g by omega]
      exact e2

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeAllLeaves

section E1TreeAllRun

/-! # Pure Merkle tree helpers and hybrid VM tree cycle budget -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat

set_option maxRecDepth 8000

/-- Hybrid VM own-cycle bound for the leaf construction of tree `l` (`l < 3`). -/
def trCycHyb (l : Nat) : Nat := nGrps l * 1476995 + 30000

/-- Hybrid VM own-cycle bound for the layer-3 sparse tree leaf construction (`412` leaves + `35` groups). -/
def trCyc3Hyb : Nat := 98000000

theorem wdigs_safe' {s t : MachineState} {ds : List Nat} {n : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hn : n ≤ 22) (hwd : WDigs s ds n) : WDigs t ds n := fun c hc => by
  have hsf : SafeWord (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) := Or.inl (by
    simp only [ADDR_WOTS_DIGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega)
  exact (hmem _ hsf).trans (hwd c hc)

theorem metaAt_safe' {s t : MachineState} {m : Word} {l : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : VM_HI ≤ m.toNat) (hhi : m.toNat + 128 ≤ MEMORY_BYTES) (hm : MetaAt s m l) :
    MetaAt t m l := fun i hi =>
  (hmem _ (Or.inr (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]
    have : MEMORY_BYTES = 2 ^ 24 := rfl; unfold VM_HI at hlo ⊢; omega))).trans (hm i hi)

theorem msTabAt_safe' {s t : MachineState} {tab : Word} {k : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : VM_HI ≤ tab.toNat) (hhi : tab.toNat + 640 ≤ MEMORY_BYTES) (ht : MsTabAt s tab k) :
    MsTabAt t tab k := fun i hi =>
  (hmem _ (Or.inr (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]
    have : MEMORY_BYTES = 2 ^ 24 := rfl; unfold VM_HI at hlo ⊢; omega))).trans (ht i hi)

def maxHT : Tr → Nat → Nat
  | .tip _, i => i
  | .join _ _ l r, i => max (maxHT l (2 * i)) (maxHT r (2 * i + 1))

theorem maxHT_ge : ∀ (t : Tr) (i : Nat), i ≤ maxHT t i
  | .tip _, _ => le_rfl
  | .join _ _ l _, i => Nat.le_trans (by omega) (Nat.le_trans (maxHT_ge l (2 * i)) (Nat.le_max_left _ _))

private theorem maxHT_shape (l nd n d i j : Nat) :
    maxHT (shape l nd n d i) j < (j+1) * 2^n := by
  induction n generalizing d i j with
  | zero => simp [shape, maxHT]
  | succ n ih =>
    rw [shape]
    split
    · rw [maxHT]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by positivity))
    · rw [maxHT, pow_succ]
      apply max_lt
      · apply lt_of_lt_of_le (ih (d+1) (2*i) (2*j))
        exact le_trans (Nat.mul_le_mul_right (2^n) (Nat.le_succ (2*j+1))) (le_of_eq (by rw [Nat.succ_eq_add_one]; ring))
      · apply lt_of_lt_of_eq (ih (d+1) (2*i+1) (2*j+1))
        ring

theorem maxHT_ht : ∀ l < 4, maxHT (htShape l) 1 < 4 * tip0 l := by
  intro l hl
  exact lt_of_lt_of_le (maxHT_shape l (htDeep l / 2) (htHeight l - 1) 0 0 1) (by interval_cases l <;> decide)

theorem vtAt_safe' {s t : MachineState} {heap : Word} {lim : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hhi : heap.toNat + 32 * lim ≤ VM_LO) :
    ∀ {tr : Tr} {x : VT} {i : Nat}, Fit tr x → maxHT tr i < lim → VTAt s heap x i → VTAt t heap x i
  | .tip _, .low v n, i, _, hmax, ⟨hnd, hword⟩ => by
    simp only [maxHT] at hmax
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    have h2 : SafeWord (heap + BitVec.ofNat 64 (32 * i + 24)) := Or.inl (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega)
    exact ⟨nodeAt_safe' hmem h1 hnd, (hmem _ h2).trans hword⟩
  | .join b n l r, .up v x y, i, ⟨_, hfl, hfr⟩, hmax, ⟨hnd, hvx, hvy⟩ => by
    have hi : i ≤ maxHT (.join b n l r) i := maxHT_ge (.join b n l r) i
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    exact ⟨nodeAt_safe' hmem h1 hnd,
      vtAt_safe' hmem hhi hfl (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax) hvx,
      vtAt_safe' hmem hhi hfr (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax) hvy⟩
  | .tip _, .up .., _, hfit, _, _ => False.elim hfit
  | .join .., .low .., _, hfit, _, _ => False.elim hfit

theorem pairAt_safe' {s t : MachineState} {heap : Word} {tr : Tr} {p : VT × VT} {lim : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hhi : heap.toNat + 32 * lim ≤ VM_LO)
    (hmax : maxHT tr 1 < lim) (hp : PairAt s heap tr p) : PairAt t heap tr p := by
  cases tr with
  | tip _ => exact False.elim hp.fit
  | join _ _ l r =>
    exact ⟨hp.fit,
      vtAt_safe' hmem hhi hp.fit.1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax) hp.left,
      vtAt_safe' hmem hhi hp.fit.2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax) hp.right⟩

theorem VTAt.congr {s t : MachineState} {heap : Word} (hm : ∀ a, t.getMem a = s.getMem a) : ∀ (x : VT) (i : Nat), VTAt s heap x i → VTAt t heap x i
  | .low _ _, _, h => ⟨⟨(hm _).trans h.1.1, (hm _).trans h.1.2.1, (hm _).trans h.1.2.2⟩, (hm _).trans h.2⟩
  | .up _ x y, _, h => ⟨⟨(hm _).trans h.1.1, (hm _).trans h.1.2.1, (hm _).trans h.1.2.2⟩, VTAt.congr hm x _ h.2.1, VTAt.congr hm y _ h.2.2⟩
theorem PairAt.congr {s t : MachineState} {heap : Word} {T : Tr} {p : VT × VT} (hm : ∀ a, t.getMem a = s.getMem a) (h : PairAt s heap T p) : PairAt t heap T p :=
  ⟨h.fit, VTAt.congr hm _ _ h.left, VTAt.congr hm _ _ h.right⟩

namespace TreeT

/-- Numbers of the four trees. -/
theorem tree_nums {l : Nat} (hl : l < 4) : 2 * tip0 l ≤ 2 ^ htHeight l ∧ 128 * tip0 l ≤ 0x10000 ∧ 1 ≤ tip0 l := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
theorem leafSlot_tip {l i : Nat} (hl : l < 4) (hi : i < htN l) : 2 * tip0 l ≤ leafSlot l i := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp only [htN, leafSlot, leafIdx, shallow, htHeight, htDeep, tip0] at * <;> split_ifs <;> norm_num <;> omega

/-- The leaf below input `j` of the nonce node `i`. -/
def tipLeaf (l i j : Nat) : Nat := leafAtIdx l (htHeight l - Nat.log2 i - 1) (2 * (i - 2 ^ Nat.log2 i) + j)
def tipChk (l : Nat) : Bool := (List.range 1024).all fun i => if tip0 l ≤ i ∧ i < 2 * tip0 l then
  decide (tipLeaf l i 0 < htN l) && leafSlot l (tipLeaf l i 0) == 2 * i && decide (tipLeaf l i 1 < htN l) && leafSlot l (tipLeaf l i 1) == 2 * i + 1 else true
theorem tipChk_ok : ∀ l < 4, tipChk l = true := by decide +kernel
theorem tipLeaf_slot {l i : Nat} (hl : l < 4) (h1 : tip0 l ≤ i) (h2 : i < 2 * tip0 l) :
    (tipLeaf l i 0 < htN l ∧ leafSlot l (tipLeaf l i 0) = 2 * i) ∧ tipLeaf l i 1 < htN l ∧ leafSlot l (tipLeaf l i 1) = 2 * i + 1 := by
  have h := List.all_eq_true.mp (tipChk_ok l hl) i (List.mem_range.mpr (by have := tree_nums hl; omega))
  rw [if_pos ⟨h1, h2⟩] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem fst_getD (xs : List (Node × List Node)) (i : Nat) : (xs.map Prod.fst).getD i 0 = (xs.getD i (0, [])).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases xs[i]? <;> rfl
theorem snd_getD (xs : List (Node × List Node)) (i : Nat) : (xs.map Prod.snd).getD i [] = (xs.getD i (0, [])).2 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases xs[i]? <;> rfl

end TreeT

end ShrincsGolfCandidate.S2769.Machine

end E1TreeAllRun
