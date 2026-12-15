import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.IfaceSign

section E1TreeAllBlocks

/-! # Lane T2: straight-line blocks of the leaf loop of `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def trA : List (BitVec 32) := (treeC0.drop 20).take 3
def trB : List (BitVec 32) := (treeC0.drop 23).take 2
def trC : List (BitVec 32) := (treeC0.drop 25).take 5
def trF : List (BitVec 32) := (treeC1.drop 0).take 2
def trG : List (BitVec 32) := (treeC1.drop 2).take 1
def trH : List (BitVec 32) := (treeC1.drop 3).take 7
def trR : List (BitVec 32) := (treeC2.drop 0).take 1
def trS : List (BitVec 32) := (treeC3.drop 10).take 3
shrincs_block trASym := symRun {} trA 0x1000#64 40
shrincs_block trBSym := symRun {} trB 0x1000#64 40
shrincs_block trCSym := symRun {} trC 0x1000#64 40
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
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) [hC : TreeCode image T] {F l tree H M : Nat} {pr op : Word} {i : Nat}
include hT hC

theorem trA_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x50#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) :
    ∃ t, Steps image s 3 6 t ∧ t.pc = T.ht_tree + (if i % 12 = 0 then 0x5c#64 else 0x7c#64) ∧ RegsPreserved [.x5, .x6] s t ∧ t.getReg .x6 = 12#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc trASym rfl (piece (off' := 0x50#64) hC.ht_tree_s0 20 3 (by decide) rfl) s hpc (by simp [Result.obligs, trASym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, rfl, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trASym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, VfCommonHelpers.rv64_remu_ofNat i 12 hi (by decide) (by decide)]
  by_cases h0 : i % 12 = 0
  · rw [h0]; exact bv_reloc_off _ _ _ _ rfl
  · have : (BitVec.ofNat 64 (i % 12) != 0#64) = true := bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) h0)
    rw [this, if_neg h0]; exact bv_reloc_off _ _ _ _ rfl

theorem trB_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x5c#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) (h6 : s.getReg .x6 = 12#64) :
    ∃ t, Steps image s 2 5 t ∧ t.pc = T.ht_tree + (if BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64 then 0x64#64 else 0x64#64) ∧ RegsPreserved [.x5, .x12, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x12 = BitVec.ofNat 64 (i / 12) ∧ t.getReg .x23 = coefBufB := by
  have e : rv64_divu (BitVec.ofNat 64 i) 12#64 = BitVec.ofNat 64 (i / 12) :=
    VfCommonHelpers.rv64_divu_ofNat i 12 hi (by decide) (by decide)
  refine ⟨_, symRun_reloc trBSym rfl (piece (off' := 0x5c#64) hC.ht_tree_s0 23 2 (by decide) rfl) s hpc (by simp [Result.obligs, trBSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, rfl⟩
  · -- the group of `pr` is not tested any more: both cases continue with the coefficients
    by_cases h0 : BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64
    · rw [if_pos h0]; exact bv_reloc_off _ _ _ _ (by simp [trBSym.res, E.eval])
    · rw [if_neg h0]; exact bv_reloc_off _ _ _ _ (by simp [trBSym.res, E.eval])
  · simp only [SymState.toState_getReg, trBSym.res, RegFile.get, E.eval, BinOp.eval, h.r22, h6, e]

theorem trC_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x64#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) (h23 : s.getReg .x23 = coefBufB) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = T.ht_tree + 0x78#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      t.getReg .x14 = coefBufA ∧ t.getReg .x23 = coefBufA := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trCSym rfl (piece (off' := 0x64#64) hC.ht_tree_s0 25 5 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trCSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, ?_, ?_, ?_⟩
  · simp only [Result.obligs, trCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m8]
  all_goals
    simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h23]
    decide

/-- The loop head. The test for the precomputed leaf `pr` is gone, so no instruction runs here. -/
theorem trD_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x7c#64) (_h : TreeRegs s F l tree H M pr op i) :
    ∃ t, Steps image s 0 0 t ∧ t.pc = T.ht_tree + (if BitVec.ofNat 64 i = pr then 0x7c#64 else 0x7c#64) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨s, Steps.refl _, ?_, fun _ _ => rfl, fun _ => rfl⟩
  by_cases h0 : BitVec.ofNat 64 i = pr
  · rw [if_pos h0]; exact hpc
  · rw [if_neg h0]; exact hpc

theorem trF_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x7c#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = T.ht_tree + (if BitVec.ofNat 64 i = op then 0x84#64 else 0x88#64) ∧ RegsPreserved [.x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = BitVec.ofNat 64 0 := by
  refine ⟨_, symRun_reloc trFSym rfl (piece (off' := 0x7c#64) hC.ht_tree_s1 0 2 (by decide) rfl) s hpc (by simp [Result.obligs, trFSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩
  simp only [SymState.toState_pc, trFSym.res, E.eval, CmpOp.eval, h.r22, h.r20]
  by_cases h0 : BitVec.ofNat 64 i = op
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trG_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x84#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_tree + 0x88#64 ∧ RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trGSym rfl (piece (off' := 0x84#64) hC.ht_tree_s1 2 1 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.obligs, trGSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trGSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m112]

theorem trH_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x88#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = T.ht_tree + 0xa4#64 ∧ RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = BitVec.ofNat 64 i ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x16 = s.getReg .x23 := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trHSym rfl (piece (off' := 0x88#64) hC.ht_tree_s1 3 7 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trHSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, h.r22, ?_, ?_, rfl⟩
  · simp only [Result.obligs, trHSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m24]
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m32]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

/-- After staging, jump directly to the loop increment. -/
theorem trR_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xa8#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_tree + 0xe8#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc trRSym rfl (piece (off' := 0xa8#64) hC.ht_tree_s2 0 1 (by decide) rfl) s hpc (by simp [Result.obligs, trRSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [trRSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem trS_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xe8#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) (hi : i < 1000) (hN : htN l ≤ 992) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = T.ht_tree + (if i + 1 < htN l then 0x50#64 else 0xf4#64) ∧ RegsPreserved [.x5, .x22] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x22 = BitVec.ofNat 64 (i + 1) := by
  unfold MEMORY_BYTES at hMhi
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  refine ⟨_, symRun_reloc trSSym rfl (piece (off' := 0xe8#64) hC.ht_tree_s3 0 3 (by decide) rfl) s hpc ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.obligs, trSSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_pc, trSSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r21, hm.m8, e4, ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htN l < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < htN l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · exact (congrArg (· + 1#64) h.r22).trans e4

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeAllBlocks

section E1TreeAllFrame

/-! # Lane T2: entry, exit, and the blocks of the level loops of `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def trP : List (BitVec 32) := (treeC0.drop 0).take 20
def trT : List (BitVec 32) := (treeC3.drop 13).take 3
def trX : List (BitVec 32) := (treeC4.drop 0).take 12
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
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) [hC : TreeCode image T] {F l tree H M : Nat} {pr op : Word} {i : Nat}
include hT hC

theorem trP_spec (s : MachineState) (hpc : s.pc = T.ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t, Steps image s 20 20 t ∧ t.pc = T.ht_tree + 0x50#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16 := by
  unfold MEMORY_BYTES at hFhi
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := treeFrame F
  refine ⟨_, symRun_reloc trPSym rfl (piece (off' := 0#64) hC.ht_tree_s0 0 20 (by decide) rfl) s (by rw [hpc, BitVec.add_zero]) ?_,
    bv_reloc_off _ _ _ _ (by simp [trPSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ⟨?_, ha0, ha1, ha2, ha3, ha4, ha5, rfl⟩, ?_, ?_⟩
  · simp only [Result.obligs, trPSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
    oblw
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [trPSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] <;>
      rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, trPSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  · simp only [Saved, treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, trPSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] <;> memw
  · simp only [SymState.toState_getMem, trPSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
    memw

/-- Exit. -/
theorem trX_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x104#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc trXSym rfl (piece (off' := 0x104#64) hC.ht_tree_s4 0 12 (by decide) rfl) s hpc (by
    simp only [Result.obligs, trXSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off T.ht_tree 0x104#64 (trXSym.res.pc.eval s) 0x134#64 (by simp [trXSym.res, E.eval])
  have st2 := Steps.of_ret hC.ht_tree_s4 12 rfl (trXSym.res.st.toState s (trXSym.res.pc.eval s + (T.ht_tree + 0x104#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: treeSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, trXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  · simp only [treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, trXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

/-- Arguments of the search. -/
theorem trT_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xf4#64) (h : TreeRegs s F l tree H M pr op i) (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = T.ht_tree + 0x100#64 ∧ RegsPreserved [.x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem (BitVec.ofNat 64 (F + 96)) ∧ t.getReg .x11 = BitVec.ofNat 64 H ∧ t.getReg .x12 = BitVec.ofNat 64 tree := by
  unfold MEMORY_BYTES at hFhi
  refine ⟨_, symRun_reloc trTSym rfl (piece (off' := 0xf4#64) hC.ht_tree_s3 3 3 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trTSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [Result.obligs, trTSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r2]
    oblw
  · simp only [SymState.toState_getReg, trTSym.res, RegFile.get, E.eval, BinOp.eval, h.r2, BitVec.ofNat_add]
  · exact h.r18
  · exact h.r9

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeAllFrame

section E1TreeAllOne

/-! # Lane T2: context and invariant of the leaf loop of `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000


/-- `∀ rng ∈ [..], ..` as a conjunction. -/
macro "rngs" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] $(loc)?)

/-- What holds at the entry of `ht_tree`; `s` is the state there, `F` the new frame. -/
structure TreeCtx (s : MachineState) (F l tree H M : Nat) (pr op : Word) (seed : BitVec 128) : Prop where
  hl : l < 4
  F8 : F % 8 = 0
  Flo : 0xdd30a0 ≤ F
  Fhi : F + 112 ≤ MEMORY_BYTES
  M8 : M % 8 = 0
  Mlo : F + 112 ≤ M
  Mhi : M + 128 ≤ MEMORY_BYTES
  hH : H = 0x50000 ∨ H = 0x100000
  row : MetaR s M l
  seedm : SkSeedInMem s seed
  hpr : ∀ i < 1000, BitVec.ofNat 64 i ≠ pr
  hprg : ∀ g < 1000, BitVec.ofNat 64 g ≠ rv64_divu pr 12#64
  hop : ∀ i < 1000, BitVec.ofNat 64 i ≠ op

def treeW (F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x70000, 0x87400), (F - 160, F + 112)]

/-- Before leaf `i`; `xs` are the leaves that are done. -/
structure LeavesInv (F l tree H M : Nat) (pr op : Word) (s : MachineState) (i : Nat) (xs : List (List Node × Active)) (t : MachineState) : Prop where
  regs : TreeRegs t F l tree H M pr op i
  keep : RegsPreserved treeAll s t
  mem : MemEqOutside (treeW F) s t
  saved : Saved treeSave F s t
  tab : t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16
  len : xs.length = i
  nodes : ∀ j < i, staged t j (xs.getD j ([], [])).1 ∧ ∀ x ∈ (xs.getD j ([], [])).1, InChain x

section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128}
  (C : TreeCtx s F l tree H M pr op seed)
include C

/-- What the context says stays true in the loop. -/
theorem TreeCtx.still {t : MachineState} (hm : MemEqOutside (treeW F) s t) : MetaR t M l ∧ SkSeedInMem t seed := by
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi
  unfold MEMORY_BYTES at hMh
  have K : ∀ a : Word, (a.toNat < 0x1000 ∨ F + 112 ≤ a.toNat) → t.getMem a = s.getMem a :=
    fun a ha => hm a (by simp only [treeW]; rngs; omega)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := C.row
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · rw [K _ (by natw; omega)]; exact C.seedm.1
  · rw [K _ (by natw; omega)]; exact C.seedm.2

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeAllOne

section E1TreeAllLeaves

/-! # Lane T2: the coefficients of a group of leaves -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000


section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) [hC : TreeCode image T] {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128}
  (C : TreeCtx s F l tree H M pr op seed)
include C hT hC

theorem group_head (g : Nat) (xs : List (List Node × Active)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInv F l tree H M pr op s (12 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (coefsM seed l tree g) 210022 (fun u co c => u.pc = T.ht_tree + 0x7c#64 ∧ LeavesInv F l tree H M pr op s (12 * g) xs u ∧
      (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ∧ Cost c 210022 13) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  -- the invariant only needs registers and untouched memory
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x5c00, 0x5f28), (F - 160, F)] t u → LeavesInv F l tree H M pr op s (12 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x5f28 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by rngs; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len, fun j hj => ?_⟩
    · have hb'' := hb
      simp only [treeW] at hb''; rngs at hb''
      rw [hm b (by rngs; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega)]
      exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega)]
      exact I.tab
    · obtain ⟨⟨size, mem⟩, lt⟩ := I.nodes j hj
      refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
      obtain ⟨e0, e8, e16⟩ := mem k hk
      have addr : 0x70000 + 96*j + 32*k < 2 ^ 64 := by omega
      have addr8 : 458752+96*j+32*k+8 < 18446744073709551616 := by omega
      have addr16 : 458752+96*j+32*k+16 < 18446744073709551616 := by omega
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; simp only [Nat.mod_eq_of_lt (show 458752 + 96*j + 32*k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16]; omega) (by natw; simp only [Nat.mod_eq_of_lt (show 458752 + 96*j + 32*k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16]; omega)] <;> assumption
  obtain ⟨t1, a1, p1, r1, x6, m1⟩ := trA_spec hT t hpc I.regs (by omega)
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trB_spec hT t1 p1 R1 (by omega) x6
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  rw [if_neg (C.hprg g (by omega))] at p2
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trC_spec hT t2 p2 I2.regs (C.still I2.mem).1 C.M8 C.Mhi x23
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hC.ht_tree_c0 t3 p3
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
  have I4 := keepI t4 R4 (fun b _ => M4 b)
  have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
  have run := coefs_spec hT.field t4 p4 seed l tree g coefBufA C.hl (by unfold nGrps; omega) (Or.inl rfl)
    ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ (C.still I4.mem).2 ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11)
    ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12)) ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
  refine steps_run (((a1.trans a2).trans a3).trans a4) (run.conseq (m₂ := 210000) le_rfl ?_) (by decide)
  rintro u co c ⟨⟨q1, q2, q3⟩, q4, _, q6⟩ _
  refine ⟨by rw [q1, ra4, BitVec.add_assoc]; rfl, keepI u (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
    ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, cost_mono (cost_add (cost_steps _ _) q6) (by decide) (by decide)⟩
  rw [q3 b, M4]
  rngs at hb ⊢
  rw [stk, sp4, show coefBufA.toNat = 0x5c00 from rfl]
  omega

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeAllLeaves

section E1TreeAllRun

/-! # Memory facts for the search result -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

theorem VTAt.congr {s t : MachineState} {heap : Word} (hm : ∀ a, t.getMem a = s.getMem a) : ∀ (x : VT) (i : Nat), VTAt s heap x i → VTAt t heap x i
  | .low _ _ _, _, h => ⟨⟨(hm _).trans h.1.1, (hm _).trans h.1.2.1, (hm _).trans h.1.2.2⟩, (hm _).trans h.2⟩
  | .up _ x y _, _, h => ⟨⟨(hm _).trans h.1.1, (hm _).trans h.1.2.1, (hm _).trans h.1.2.2⟩, VTAt.congr hm x _ h.2.1, VTAt.congr hm y _ h.2.2⟩
theorem PairAt.congr {s t : MachineState} {heap : Word} {T : Tr} {p : VT × VT} (hm : ∀ a, t.getMem a = s.getMem a) (h : PairAt s heap T p) : PairAt t heap T p :=
  ⟨h.fit, VTAt.congr hm _ _ h.left, VTAt.congr hm _ _ h.right⟩

end ShrincsGolfCandidate.S2769.Machine

end E1TreeAllRun
