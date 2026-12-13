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
def trB : List (BitVec 32) := (treeC0.drop 23).take 4
def trC : List (BitVec 32) := (treeC0.drop 27).take 5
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
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree H M : Nat} {pr op : Word} {i : Nat}
include hT

theorem trA_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x50#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) :
    ∃ t, Steps image s 3 6 t ∧ t.pc = T.ht_tree + (if i % 12 = 0 then 0x5c#64 else 0x84#64) ∧ RegsPreserved [.x5, .x6] s t ∧ t.getReg .x6 = 12#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc trASym rfl (piece (off' := 0x50#64) hT.ht_tree_s0 20 3 (by decide) rfl) s hpc (by simp [Result.obligs, trASym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, rfl, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trASym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, VfCommonHelpers.rv64_remu_ofNat i 12 hi (by decide) (by decide)]
  by_cases h0 : i % 12 = 0
  · rw [h0]; exact bv_reloc_off _ _ _ _ rfl
  · have : (BitVec.ofNat 64 (i % 12) != 0#64) = true := bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) h0)
    rw [this, if_neg h0]; exact bv_reloc_off _ _ _ _ rfl

theorem trB_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x5c#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) (h6 : s.getReg .x6 = 12#64) :
    ∃ t, Steps image s 4 10 t ∧ t.pc = T.ht_tree + (if BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64 then 0x84#64 else 0x6c#64) ∧ RegsPreserved [.x5, .x12, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x12 = BitVec.ofNat 64 (i / 12) ∧ t.getReg .x23 = coefBufB := by
  have e : rv64_divu (BitVec.ofNat 64 i) 12#64 = BitVec.ofNat 64 (i / 12) :=
    VfCommonHelpers.rv64_divu_ofNat i 12 hi (by decide) (by decide)
  refine ⟨_, symRun_reloc trBSym rfl (piece (off' := 0x5c#64) hT.ht_tree_s0 23 4 (by decide) rfl) s hpc (by simp [Result.obligs, trBSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, rfl⟩
  · simp only [SymState.toState_pc, trBSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r19, h6, e]
    by_cases h0 : BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64
    · rw [if_pos h0, if_pos (beq_iff_eq.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl
    · rw [if_neg h0, if_neg (fun h => h0 (beq_iff_eq.mp h))]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, trBSym.res, RegFile.get, E.eval, BinOp.eval, h.r22, h6, e]

theorem trC_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x6c#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) (h23 : s.getReg .x23 = coefBufB) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = T.ht_tree + 0x80#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      t.getReg .x14 = coefBufA ∧ t.getReg .x23 = coefBufA := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trCSym rfl (piece (off' := 0x6c#64) hT.ht_tree_s0 27 5 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trCSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, ?_, ?_, ?_⟩
  · simp only [Result.obligs, trCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m8]
  all_goals
    simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h23]
    decide

theorem trD_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x84#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_tree + (if BitVec.ofNat 64 i = pr then 0x88#64 else 0xa0#64) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc trDSym rfl (piece (off' := 0x84#64) hT.ht_tree_s1 0 1 (by decide) rfl) s hpc (by simp [Result.obligs, trDSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trDSym.res, E.eval, CmpOp.eval, h.r22, h.r19]
  by_cases h0 : BitVec.ofNat 64 i = pr
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trE_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x88#64) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = T.ht_tree + 0xcc#64 ∧ RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem ADDR_AUTH0 ∧ t.getReg .x11 = s.getMem (ADDR_AUTH0 + 8#64) ∧ t.getReg .x12 = s.getMem (ADDR_AUTH0 + 16#64) := by
  refine ⟨_, symRun_reloc trESym rfl (piece (off' := 0x88#64) hT.ht_tree_s1 1 6 (by decide) rfl) s hpc (by simp [Result.obligs, trESym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [trESym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩ <;>
  simp only [SymState.toState_getReg, trESym.res, RegFile.get, E.eval] <;> rfl

theorem trF_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xa0#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = T.ht_tree + (if BitVec.ofNat 64 i = op then 0xa8#64 else 0xac#64) ∧ RegsPreserved [.x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = BitVec.ofNat 64 0 := by
  refine ⟨_, symRun_reloc trFSym rfl (piece (off' := 0xa0#64) hT.ht_tree_s1 7 2 (by decide) rfl) s hpc (by simp [Result.obligs, trFSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩
  simp only [SymState.toState_pc, trFSym.res, E.eval, CmpOp.eval, h.r22, h.r20]
  by_cases h0 : BitVec.ofNat 64 i = op
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trG_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xa8#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_tree + 0xac#64 ∧ RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trGSym rfl (piece (off' := 0xa8#64) hT.ht_tree_s1 9 1 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.obligs, trGSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trGSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m112]

theorem trH_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xac#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = T.ht_tree + 0xc8#64 ∧ RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = BitVec.ofNat 64 i ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x16 = s.getReg .x23 := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trHSym rfl (piece (off' := 0xac#64) hT.ht_tree_s1 10 7 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trHSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, h.r22, ?_, ?_, rfl⟩
  · simp only [Result.obligs, trHSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m24]
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m32]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem trR_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xcc#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = T.ht_tree + 0xe0#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 i ∧ t.getReg .x11 = BitVec.ofNat 64 (htDeep l) ∧ t.getReg .x13 = s.getReg .x10 ∧ t.getReg .x14 = s.getReg .x11 ∧
      t.getReg .x15 = s.getReg .x12 := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trRSym rfl (piece (off' := 0xcc#64) hT.ht_tree_s2 0 5 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trRSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r22, ?_, rfl, rfl, rfl⟩
  · simp only [Result.obligs, trRSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trRSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m104]

/-- Heap slot of leaf `i`. -/
def leafSlot (l i : Nat) : Nat := 2 ^ (htHeight l - shallow l i) + leafIdx l i

theorem trS_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xe4#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : 0x200000 ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) (hH8 : H % 8 = 0) (hH : H + 0x10000 ≤ 0x200000) (hq : leafSlot l i < 2048)
    (hhb : htHeight l ≤ 10) (hh : shallow l i ≤ htHeight l) (hi : i < 1000) (hN : htN l ≤ 992)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (leafIdx l i)) (h11 : s.getReg .x11 = BitVec.ofNat 64 (shallow l i)) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = T.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧ RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] s t ∧ t.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i)) = s.getReg .x13 ∧ t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i) + 8#64) = s.getReg .x14 ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i) + 16#64) = s.getReg .x15 := by
  unfold MEMORY_BYTES at hMhi
  have e1 : (1#64 <<< ((BitVec.ofNat 64 (htHeight l) - BitVec.ofNat 64 (shallow l i) : Word).toNat % 64) : Word) = BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) := by
    rw [bv_ofNat_sub hh (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : htHeight l - shallow l i < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, shl_ofNat, Nat.one_mul]
  have e2 : (BitVec.ofNat 64 H + (BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) + BitVec.ofNat 64 (leafIdx l i)) <<< ((5#64 : Word).toNat % 64) : Word) =
      BitVec.ofNat 64 (H + 32 * leafSlot l i) := by
    rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl, shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm _ (2 ^ 5)]; rfl
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  generalize leafSlot l i = q at *
  refine ⟨_, symRun_reloc trSSym rfl (piece (off' := 0xe4#64) hT.ht_tree_s3 0 13 (by decide) rfl) s hpc ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, trSSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2]
    oblw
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

def trT : List (BitVec 32) := (treeC3.drop 13).take 3
shrincs_block trCall := symRun {} ((leafExitCode.drop 4).take 1) 0x230c#64 40
shrincs_block trArgs := symRun {} ((leafExitCode.drop 5).take 7) 0x2310#64 40
shrincs_block trPop := symRun {} (treeC4.take 1) 0x2454#64 40
shrincs_block trRestore := symRun {} ((leafStartCode.drop 3).take 10) 0x2184#64 40
shrincs_block trLeave := symRun {} ((treeC4.drop 1).take 4) 0x2458#64 40
shrincs_block trPush := symRun {} (treeC0.take 2) 0x232c#64 40
shrincs_block trSaveTen := symRun {} treeSaveCode 0x2a50#64 40
shrincs_block trBack := symRun {} ((treeC0.drop 2).take 1) 0x2334#64 40
shrincs_block trSetup := symRun {} ((treeC0.drop 17).take 3) 0x2370#64 40
shrincs_block trTSym := symRun {} trT 0x1000#64 40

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
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree H M : Nat} {pr op : Word} {i : Nat}
include hT

theorem trP_spec (s : MachineState) (hpc : s.pc = T.ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t, Steps image s 25 25 t ∧ t.pc = T.ht_tree + 0x50#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16 := by
  unfold MEMORY_BYTES at hFhi
  have h0 : CodeAt image 0x232c#64 treeC0 := by
    simpa only [hT.ht_addr, BitVec.add_zero] using hT.ht_tree_s0
  have st1 := symRun_sound trPush (h0.piece 0 2 (by decide)) s (hpc.trans hT.ht_addr) trivial
  let u := trPush.res.toState s
  have usp : u.getReg .x2 = BitVec.ofNat 64 F := by
    change s.getReg .x2 + 18446744073709551504#64 = _
    rw [hsp, (treeFrame F).1, Nat.add_zero]
  obtain ⟨q, stQ, qpc, qr, qm, qs, q8, q9, q18, q19, q20, q21⟩ :=
    tenEnter hT u rfl usp hF8 hFlo (by unfold MEMORY_BYTES; omega)
  have qsp : q.getReg .x2 = BitVec.ofNat 64 F := (qr _ (by decide)).trans usp
  have st3 := symRun_sound trBack (h0.piece 2 1 (by decide)) q (qpc.trans (by change (0x2334#64 &&& ~~~1#64 : Word) = _; decide)) trivial
  let w := trBack.res.toState q
  have wsp : w.getReg .x2 = BitVec.ofNat 64 F := qsp
  have st4 := symRun_sound trSetup (h0.piece 17 3 (by decide)) w rfl (by
    simp only [Result.obligs, trSetup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, wsp, bv_ofNat_add]
    oblw)
  let t := trSetup.res.toState w
  have storeV : MemEqOutside [(F, F + 112)] s w := by
    intro a ha
    apply qm
    intro r hr
    have := ha _ List.mem_cons_self
    simp only [List.mem_singleton] at hr; subst r; dsimp at *; omega
  have savedQ : Saved tenSaved F s q := by
    intro p hp
    refine (qs p hp).trans ?_
    simp only [tenSaved, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have q16 : q.getReg .x16 = s.getReg .x16 := qr _ (by decide)
  have storeT : MemEqOutside [(F, F + 112)] w t := by
    apply SymState.memEqOutside w _
    intro kv hkv a ha
    simp only [trSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;>
      simp only [Addr.eval, E.eval, wsp, bv_ofNat_add] <;> rintro rfl <;> natw at ha' <;> omega
  refine ⟨t, ((st1.trans stQ).trans st3).trans st4, by rw [hT.ht_addr]; rfl,
    ?_, fun a ha => (storeT a ha).trans (storeV a ha), ⟨wsp, q8.trans ha0, q9.trans ha1, q18.trans ha2, q19.trans ha3, q20.trans ha4, q21.trans ha5, rfl⟩, ?_, ?_⟩
  · intro r hr; cases r <;> first | exact absurd (by decide) hr | exact qr .x3 (by decide) | exact qr .x4 (by decide) | exact qr .x23 (by decide) | exact qr .x25 (by decide) | exact qr .x26 (by decide) | exact qr .x27 (by decide) | rfl
  · simp only [Saved, treeSave, tenSaved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at savedQ ⊢
    obtain ⟨sv1, sv8, sv9, sv18, sv19, sv20, sv21, sv22, sv23, sv24⟩ := savedQ
    have qz : q.getReg .x25 = s.getReg .x25 := qr _ (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [t, w, Result.toState_getMem, trSetup.res, trBack.res,
        memEval, Addr.eval, E.eval, Result.toState_getReg, RegFile.get, qsp, bv_ofNat_add] <;> memw <;> assumption
  · simp only [t, Result.toState_getMem, trSetup.res, memEval, Addr.eval, E.eval, wsp, bv_ofNat_add]
    memw
    exact q16

/-- Exit. -/
theorem trX_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x128#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 15 15 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x5 :: .x2 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have hx : CodeAt image 0x2454#64 treeC4 := by
    have hh := hT.ht_tree_s4; rw [hT.ht_addr] at hh; exact hh
  have hl : CodeAt image 0x2178#64 leafStartCode := by
    simpa only [hT.leaf_addr, BitVec.add_zero] using hT.ht_leaf_s0
  have st1 := symRun_sound trPop (hx.piece 0 1 (by decide)) s (by rw [hpc,hT.ht_addr]; rfl) trivial
  let u := trPop.res.toState s
  have hu : u.getReg .x2 = BitVec.ofNat 64 F := hsp
  have st2 := symRun_sound trRestore (hl.piece 3 10 (by decide)) u rfl (by
    simp only [Result.obligs, trRestore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu]
    oblw)
  let v := trRestore.res.toState u
  have hv : v.getReg .x2 = BitVec.ofNat 64 F := hsp
  have st3 := symRun_sound trLeave (hx.piece 1 4 (by decide)) v (by
    simp only [v,u,Result.toState_pc,trRestore.res,trPop.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,hpc,hT.ht_addr]; try decide) (by
    simp only [Result.obligs, trLeave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv]
    oblw)
  refine ⟨_, (st1.trans st2).trans st3, rfl, fun r hr => ?_, fun _ => rfl, ?_, ?_⟩
  · cases r <;> first | exact absurd (by decide) hr | rfl
  · simp only [Result.toState_getReg, trLeave.res, RegFile.get, E.eval, BinOp.eval, hv, BitVec.ofNat_add]
  · simp only [treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      v, u, Result.toState_getReg, Result.toState_getMem, trLeave.res, trRestore.res, trPop.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsp, BitVec.ofNat_add, BitVec.add_zero, memEval]

/-- Arguments of the search. -/
theorem trT_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x118#64) (h : TreeRegs s F l tree H M pr op i) (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = T.ht_tree + 0x124#64 ∧ RegsPreserved [.x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem (BitVec.ofNat 64 (F + 96)) ∧ t.getReg .x11 = BitVec.ofNat 64 H ∧ t.getReg .x12 = BitVec.ofNat 64 tree := by
  unfold MEMORY_BYTES at hFhi
  refine ⟨_, symRun_reloc trTSym rfl (piece (off' := 0x118#64) hT.ht_tree_s3 13 3 (by decide) rfl) s hpc ?_,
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

/-! # Lane T2: one leaf of `ht_tree` -/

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
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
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

include hT

/-- Node of leaf `i` in registers: the known one, or a call of `ht_leaf`. -/
theorem getLeaf_spec (route : FullRoute image T l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = T.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun image t (leaf1M l tree pre ds co i) 58012 (fun u a c => u.pc = T.ht_tree + 0xcc#64 ∧ NodeRegs u .x10 .x11 .x12 a.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if opn = some i then opR l opn else (0, 0), (F - 160, F)] t u ∧ InLeaf l a.1 ∧
      (opn = some i → ∀ c < htL l, NodeAt u (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (a.2.getD c 0)) ∧ Cost c 74012 (htL l * (htW l - 1) + 2 + dblN l)) := by
  obtain ⟨S1, S2, S3, S4⟩ := C.still I.mem
  have hN := htN_bd C.hl
  obtain ⟨t1, a1, p1, r1, m1⟩ := trD_spec hT t hpc I.regs
  by_cases hp : ∃ p, pre = some p ∧ p.lf = i
  · rw [if_pos ((C.hpr i (by omega)).mpr hp)] at p1
    obtain ⟨p, hp, hpi⟩ := hp
    obtain ⟨t2, a2, p2, r2, m2, v0, v1, v2⟩ := trE_spec hT t1 p1
    rw [show leaf1M l tree pre ds co i = pure (p.nd, []) by rw [hp]; exact if_pos hpi]
    refine (SimRun.of_steps_val _ (a1.trans a2)).conseq (by decide) ?_
    rintro u a c ⟨rfl, rfl, rfl⟩ _
    obtain ⟨g1, g2, g3⟩ := (S3 p hp).1
    exact ⟨p2, ⟨v0.trans ((m1 _).trans g1), v1.trans ((m1 _).trans g2), v2.trans ((m1 _).trans g3)⟩, r1.trans r2 (by decide) (by decide),
      fun a _ => (m2 a).trans (m1 a), (C.hpre p hp).2.1, fun h => absurd hpi ((C.hopn i h).2.1 p hp), cost_mono (cost_steps _ _) (by decide) (Nat.zero_le _)⟩
  · rw [if_neg (fun h => hp ((C.hpr i (by omega)).mp h))] at p1
    have hM : leaf1M l tree pre ds co i = htLeafM l tree i co ds := by
      unfold leaf1M
      cases pre with
      | none => rfl
      | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    have R1 := I.regs.keep r1 (by decide)
    obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trF_spec hT t1 p1 R1
    have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M l := fun hv =>
      ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
    -- where to save
    obtain ⟨t3, kk, sv, hkk, a3, p3, r3, m3, y13, hsv⟩ : ∃ t3 kk sv, kk ≤ 1 ∧ Steps image t2 kk kk t3 ∧ t3.pc = T.ht_tree + 0xac#64 ∧ RegsPreserved [.x13] t2 t3 ∧
        (∀ a, t3.getMem a = t2.getMem a) ∧ t3.getReg .x13 = BitVec.ofNat 64 sv ∧ sv = if opn = some i then slotA (1 + htChainOff l) else 0 := by
      by_cases ho : opn = some i
      · rw [if_pos ((C.hop i (by omega)).mpr ho)] at p2
        obtain ⟨t3, h1, h2, h3, h4, h5⟩ := trG_spec hT t2 p2 (R1.keep r2 (by decide)) (mk fun a => (m2 a).trans (m1 a)) C.M8 C.Mhi
        exact ⟨t3, 1, _, le_rfl, h1, h2, h3, h4, h5, (if_pos ho).symm⟩
      · rw [if_neg (fun h => ho ((C.hop i (by omega)).mp h))] at p2
        exact ⟨t2, 0, 0, by decide, Steps.refl _, p2, RegsPreserved.refl _ _, fun _ => rfl, x13, (if_neg ho).symm⟩
    have M3 : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
    have R3 : RegsPreserved [.x13] t t3 := (r1.trans r2 (by decide) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
    obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trH_spec hT t3 p3 (I.regs.keep R3 (by decide)) (mk M3) C.hl C.M8 C.Mhi
    obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step hT.ht_tree_c1 t4 p4
    have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3 a))
    have R5 : RegsPreserved callerClob t t5 := (R3.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
    have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
    have hF := C.Flo; have hFh := C.Fhi; have hF8 := C.F8
    have hmb : MEMORY_BYTES = 16777216 := rfl
    have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have hs0 : slotA (1 + htChainOff l) ≠ 0 := by simp [slotA]
    have run := htLeaf_layout hT t5 p5 l tree i co ds cb sv C.hl route hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp)) C.hds
      (by
        rw [hsv]
        by_cases ho : opn = some i
        · right
          exact ⟨if_pos ho, fun c hc => (M5 _).trans (S4 (by rw [ho]; simp) c hc)⟩
        · left; exact if_neg ho)
      ⟨by rw [sp5]; exact hF8, by rw [sp5]; omega, by rw [sp5]; omega⟩ ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
      ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans y13)) ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15)
      ((k5 _ (by decide)).trans (x16.trans ((R3 _ (by decide)).trans h23)))
    refine steps_run ((((a1.trans a2).trans a3).trans a4).trans a5) (run.conseq (m₂ := 58000) le_rfl ?_) (by omega)
    rintro u a c ⟨⟨q1, q2, q3⟩, q4, q5, q6, q7⟩ _
    refine ⟨by rw [q1, ra5, BitVec.add_assoc]; rfl, q4, R5.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => ?_, q5, fun ho c hc => ?_,
      cost_mono (cost_add (cost_steps _ _) q7) (by omega) (by omega)⟩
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

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeAllOne

section E1TreeAllLeaves

/-! # Lane T2: the leaf loop of `ht_tree` -/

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
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
  {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
include C hT

/-- Leaf `i`, from `tr_have` to the next round. -/
theorem leaf_step (route : FullRoute image T l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = T.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun image t (leaf1M l tree pre ds co i) 58038 (fun u a c => u.pc = T.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧
      LeavesInv F l tree H M pr op opn s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧ Cost c 74038 (htL l * (htW l - 1) + 2 + dblN l)) := by
  have hN := htN_bd C.hl
  have hb := leafSlot_bd C.hl hi
  have hoR := opR_bd C.hl opn
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hmb] at hMh
  have hhb : htHeight l ≤ 10 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  refine (SimRun.then_steps_var (M := 26) (getLeaf_spec hT C route co cb hcb i xs t hi I hpc h23 hco) ?_).conseq le_rfl (fun _ _ _ h _ => h)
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
  obtain ⟨t2, a2, p2, r2, m2, x10, x11, x13, x14, x15⟩ := trR_spec hT t1 p1 R1 (C.still mem1).1 C.M8 C.Mhi
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := call_step hT.ht_tree_c2 t2 p2
  obtain ⟨t4, a4, y10, y11, p4, r4, m4⟩ := leafPos_spec hT.leaf_pos t3 p3 l i C.hl hi ((r3 _ (by decide)).trans x10) ((r3 _ (by decide)).trans x11)
  have M4 : ∀ b, t4.getMem b = t1.getMem b := fun b => (m4 b (by simp)).trans ((m3 b).trans (m2 b))
  have R4 : RegsPreserved callerClob t1 t4 := (r2.trans r3 (c := callerClob) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)
  obtain ⟨t5, a5, p5, r5, m5, z22, g0, g8, g16⟩ := trS_spec hT t4 (by rw [p4, ra3, BitVec.add_assoc]; rfl) (R1.keep R4 kR)
    (C.still (fun b hb => (M4 b).trans (mem1 b hb))).1 C.M8 (by omega) C.Mhi (by omega) (by omega) hb.2.2.1 hhb hb.2.2.2 (by omega) hN y10 y11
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
  -- addresses that this round leaves alone
  have K : ∀ b : Word, (0x1780 ≤ b.toNat ∧ b.toNat < 0x2000 ∨ 0x30a0 ≤ b.toNat ∧ b.toNat < 0x3600 ∨ 0x38d0 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) →
      (b.toNat < H + 32 * leafSlot l i ∨ H + 32 * leafSlot l i + 32 ≤ b.toNat) → t5.getMem b = t.getMem b := fun b h1 h2 h3 => M5 b (by
    rngs
    refine ⟨by omega, by omega, by omega, ?_, h2, h3⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega)
  refine ⟨26, 26, t5, le_rfl, Steps.of_eq (((a2.trans a3).trans a4).trans a5) rfl rfl, p5, ?_, (R5 _ (by decide)).trans h23, ?_,
    cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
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

/-- Coefficients of a group: the known ones, or a call of `coefs`. -/
def coM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (g : Nat) : OracleComp HashSpec (List Nat) :=
  match pre with
  | some p => if p.lf / 12 = g then pure p.coefs else coefsM seed l tree g
  | none => coefsM seed l tree g

theorem group_head (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (12 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (coM seed l tree pre g) 210022 (fun u co c => u.pc = T.ht_tree + 0x84#64 ∧ LeavesInv F l tree H M pr op opn s (12 * g) xs u ∧
      (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ∧ Cost c 210022 13) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  -- the invariant only needs registers and untouched memory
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
  obtain ⟨t1, a1, p1, r1, x6, m1⟩ := trA_spec hT t hpc I.regs (by omega)
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trB_spec hT t1 p1 R1 (by omega) x6
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  by_cases hp : ∃ p, pre = some p ∧ p.lf / 12 = g
  · rw [if_pos ((C.hprg g (by omega)).mpr hp)] at p2
    obtain ⟨p, hp, hpg⟩ := hp
    rw [show coM seed l tree pre g = pure p.coefs by rw [hp]; exact if_pos hpg]
    refine (SimRun.of_steps_val _ (a1.trans a2)).conseq (by decide) ?_
    rintro u a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨p2, I2, ⟨_, Or.inr rfl, x23, ((C.still I2.mem).2.2.1 p hp).2⟩, cost_mono (cost_steps _ _) (by decide) (Nat.zero_le _)⟩
  · rw [if_neg (fun h => hp ((C.hprg g (by omega)).mp h))] at p2
    have hM : coM seed l tree pre g = coefsM seed l tree g := by
      unfold coM
      cases pre with
      | none => rfl
      | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trC_spec hT t2 p2 I2.regs (C.still I2.mem).1 C.M8 C.Mhi x23
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hT.ht_tree_c0 t3 p3
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
    have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
    have I4 := keepI t4 R4 (fun b _ => M4 b)
    have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
    have run := coefs_spec hT.field t4 p4 seed l tree g coefBufA C.hl (by unfold nGrps; omega) (Or.inl rfl)
      ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ (C.still I4.mem).2.1 ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11)
      ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12)) ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
    refine steps_run (((a1.trans a2).trans a3).trans a4) (run.conseq (m₂ := 210000) le_rfl ?_) (by decide)
    rintro u co c ⟨⟨q1, q2, q3⟩, q4, _, q6⟩ _
    refine ⟨by rw [q1, ra4, BitVec.add_assoc]; rfl, keepI u (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
      ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, cost_mono (cost_add (cost_steps _ _) q6) (by decide) (by decide)⟩
    rw [q3 b, M4]
    rngs at hb ⊢
    rw [stk, sp4, show coefBufA.toNat = 0x5c00 from rfl]
    omega

/-- One group of up to twelve leaves. -/
theorem group_step (route : FullRoute image T l) (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (12 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0) 906514 (fun u ys c =>
      u.pc = T.ht_tree + (if 12 * g + grpLeaves l g < htN l then 0x50#64 else 0x118#64) ∧ LeavesInv F l tree H M pr op opn s (12 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost c 1098550 (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13)) := by
  have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
  refine (VfCommonHelpers.SimRun.bind_flat (m₂ := 12 * 58041) (group_head hT C g xs t hg I hpc) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
  have loop := seqM_run (image := image) (f := fun j => leaf1M l tree pre ds co (12 * g + j)) (n := grpLeaves l g) (m := 58041) (K := 74044) (B := htL l * (htW l - 1) + 2 + dblN l)
    (I := fun j ys u => u.pc = T.ht_tree + (if j < grpLeaves l g then 0x84#64 else if 12 * g + j < htN l then 0x50#64 else 0x118#64) ∧
      LeavesInv F l tree H M pr op opn s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
    (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  · have hb1 : grpLeaves l g * 58041 ≤ 12 * 58041 := Nat.mul_le_mul_right _ (by omega)
    refine loop.conseq hb1 ?_
    rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
    rw [if_neg (by omega)] at q1
    have hb2 : grpLeaves l g * 74044 ≤ 12 * 74044 := Nat.mul_le_mul_right _ (by omega)
    have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 2 + dblN l) ≤ 12 * (htL l * (htW l - 1) + 2 + dblN l) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by omega) (by omega)⟩
  · rintro j ys u hj ⟨q1, q2, q3, q4⟩
    rw [if_pos hj] at q1
    refine (SimRun.then_steps_var (M := 3) (leaf_step hT C route co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq le_rfl (fun _ _ _ h _ => h)
    rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
    rw [List.append_assoc] at e2
    by_cases hj' : j + 1 < grpLeaves l g
    · rw [if_pos (by omega)] at e1
      obtain ⟨w, b1, b2, b3, _, b4⟩ := trA_spec hT v e1 e2.regs (by have := htN_bd C.hl; omega)
      rw [if_neg (by omega)] at b2
      refine ⟨3, 6, w, le_rfl, b1, ⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩,
        cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩
      have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
      exact ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb), fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab,
        e2.len, e2.lt, fun j hj => nk (e2.nodes j hj), fun lf h1 h2 c hc => nk (e2.opened lf h1 h2 c hc)⟩
    · exact ⟨0, 0, v, by decide, Steps.refl _, ⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩

theorem leaves_run (route : FullRoute image T l) (t : MachineState) (I : LeavesInv F l tree H M pr op opn s 0 [] t) (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (htLeavesM seed l tree pre ds) (nGrps l * 906514) (fun u xs c => u.pc = T.ht_tree + 0x118#64 ∧
      LeavesInv F l tree H M pr op opn s (htN l) xs u ∧ Cost c (nGrps l * 1098550) (nGrps l * (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13))) := by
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
  have loop := seqM_run (image := image) (n := nGrps l) (m := 906514) (K := 1098550) (B := 12 * (htL l * (htW l - 1) + 2 + dblN l) + 13)
    (f := fun g => coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = T.ht_tree + (if 12 * g < htN l then 0x50#64 else 0x118#64) ∧ LeavesInv F l tree H M pr op opn s (min (12 * g) (htN l)) xss.flatten u) ?_
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  · rw [e]
    refine (loop.map List.flatten).conseq le_rfl ?_
    rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
    rw [if_neg (by omega)] at q1
    rw [Nat.min_eq_right (by omega), List.nil_append] at q2
    exact ⟨q1, q2, q3⟩
  · rintro g xss u hg ⟨q1, q2⟩
    have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
    rw [if_pos (by omega)] at q1
    rw [Nat.min_eq_left (by omega)] at q2
    refine (group_step hT C route g _ u (by omega) q2 q1).conseq le_rfl ?_
    rintro v ys c ⟨e1, e2, e3⟩ _
    refine ⟨⟨?_, ?_⟩, e3⟩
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

/-! # All of `ht_tree`: the leaves, then the search, which is taken as `MsSpec3` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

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

theorem tree_run {image : Image} {T : TreeEnt} (hT : TreeAt image T) (hMs : MsSpec3 image T.ms_search) {s : MachineState} {F l tree H M : Nat} {pr op tab : Word}
    {seed : BitVec 128} {pre : Option Pre} {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds) (hl3 : 3 ≤ l) (htr : tree < 2 ^ 64)
    (hpc : s.pc = T.ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112)) (htab : MsTabAt s tab l) (ht8 : tab.toNat % 8 = 0) (htlo : F + 112 ≤ tab.toNat)
    (hthi : tab.toNat + 640 ≤ MEMORY_BYTES) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 H) (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) (ha6 : s.getReg .x16 = tab) :
    SimRun image s (htTreeS searchP seed l tree pre ds) (trCyc l + msCyc l + trBl l) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), opR l opn, (H + 64, H + 64 * 2 ^ htHeight l),
        (MS_STATE, MS_TAB_END), (F - 160, F + 112)] ∧
      Cost c (trCyc l + msCyc l) (trBl l) ∧ LeavesAt t (BitVec.ofNat 64 H) l r.nds ∧
      (∀ lf, opn = some lf → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD lf []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 H) (htShape l) p) := by
  obtain ⟨n1, n2, n3⟩ := tree_nums C.hl
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hoR := opR_bd C.hl opn
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_spec hT s hpc hsp C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  have I1 : LeavesInv F l tree H M pr op opn s 0 [] t1 := ⟨R1, r1, fun b hb => m1 b (by
      simp only [treeW] at hb; rngs at hb ⊢; omega), S1, z1, rfl, by simp, fun j hj => absurd hj (by omega), fun _ _ h => absurd h (by omega)⟩
  unfold htTreeS
  refine steps_run (m := nGrps l * 906514 + (4 + (msCyc l + (htShape l).hard + 15))) a1 ?_ (by unfold trCyc trBl; omega)
  refine VfCommonHelpers.SimRun.bind_flat (leaves_run hT C (fun u hp _ => directEntry hT.ht_leaf_c3 u hp 3) t1 I1 p1) ?_
  rintro t2 xs c2 ⟨p2, I2, hc2⟩ _
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_spec hT t2 p2 I2.regs C.F8 C.Fhi
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hT.ht_tree_c3 t3 p3
  have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
  have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
  have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
  have hlen := I2.len
  obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
  have hnl : nds.length = htN l := by rw [← hnds, List.length_map, hlen]
  have hnt : ∀ x ∈ nds, InLeaf l x := by
    rw [← hnds]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact I2.lt y hy
  have hnd : ∀ i < htN l, NodeAt t4 (BitVec.ofNat 64 (H + 32 * leafSlot l i)) (nds.getD i 0) := fun i hi => by
    have h := I2.nodes i hi
    rw [← fst_getD, hnds] at h
    exact ⟨(M4 _).trans h.1, (M4 _).trans h.2.1, (M4 _).trans h.2.2⟩
  have hHn : (BitVec.ofNat 64 H).toNat = H := by rw [BitVec.toNat_ofNat]; omega
  have htab4 : MsTabAt t4 tab l := fun i hi => by
    have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [M4, I2.mem _ (by
      simp only [treeW]; rngs; rw [hn]
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
      · rcases hoR with ⟨_, e⟩ | ⟨e1, e2, _⟩
        · rw [e]; exact Or.inr (Nat.zero_le _)
        · omega
      · have : 2 ^ htHeight l ≤ 1024 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
        omega)]
    exact htab i hi
  have run := hMs t4 (htCtx l tree nds) (htShape l) (htHeight l) l tree tab (BitVec.ofNat 64 H) p4 (.ht l tree nds C.hl htr) (by have := C.hl; omega) htab4 ht8 (by rw [sp4n]; omega) hthi
    (by rw [hHn]; omega) (by rw [hHn]; omega) (by rw [hHn]; simp only [MS_STATE]; omega)
    (fun i h1 h2 => by
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot C.hl h1 h2
      have g1 := hnd _ b1
      have g2 := hnd _ b3
      rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
      rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
      exact ⟨g1, g2⟩)
    ⟨by rw [sp4n]; exact hF8, by rw [sp4n]; omega, by rw [sp4n]; omega⟩
    ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
  simp only [hnds]
  refine steps_run (m := msCyc l + (htShape l).hard + 15) (a3.trans a4) ?_ (by omega)
  have run' := run.map (fun t => (⟨nds, xs.map Prod.snd, t⟩ : TreeOut))
  rw [map_eq_bind_pure_comp] at run'
  refine (SimRun.then_steps_var (M := 15) run' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t5 r c5 ⟨top, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, rfl⟩ _
  rw [hHn, stk, sp4n] at m5
  obtain ⟨t6, a6, p6, r6, m6, z2, zs⟩ := trX_spec hT t5 (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ (by decide)).trans sp4) C.F8 C.Fhi
  -- memory since the end of the leaf loop
  have M6 : MemEqOutside [(0x1000, 0x1060), (H + 64, H + 64 * tip0 l), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t6 := fun b hb => by rw [m6, m5 b hb, M4]
  simp only [MS_STATE, MS_TAB_END] at M6 ⊢
  have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    rw [zs p hp, ← m6, M6 _ (by rngs; natw; omega)]
    exact I2.saved p hp
  refine ⟨15, 15, t6, le_rfl, a6, ⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ⟨hnl, hnt, fun i hi => ?_⟩, fun lf hlf c hc => ?_, ?_⟩
  · rw [p6, sv (.x1, 0) (by decide)]
  · by_cases h2 : r = .x2
    · rw [h2, z2, hsp]
    by_cases hs : r ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
      rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨fun h => hr (by rw [h]; decide),h2, hs⟩), r5 r hr, R4 r hr, I2.keep r hA]
  · have hb' := hb
    rngs at hb'
    rw [M6 b (by rngs; omega), I2.mem b (by simp only [treeW]; rngs; exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1, hb'.2.2.2.2.2.1, hb'.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2⟩)]
  · refine cost_mono (cost_add (cost_steps _ _) (cost_add hc2 (cost_add (cost_steps _ _) (cost_add hc5 (cost_steps _ _))))) ?_ ?_ <;> (try unfold trCyc) <;> (try unfold trBl) <;> omega
  · have hb := leafSlot_bd C.hl hi
    have hb2 := leafSlot_tip C.hl hi
    have h := I2.nodes i hi
    rw [← fst_getD, hnds] at h
    rw [← BitVec.ofNat_add, show 2 ^ (htHeight l - shallow l i) + leafIdx l i = leafSlot l i from rfl]
    refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rngs <;> natw <;> omega
  · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
    have hsA : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
    have h := I2.opened lf hlf (C.hopn lf hlf).1 c hc
    rw [snd_getD]
    refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rw [hsA] <;> rngs <;> natw <;> omega
  · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
    cases top with
    | none => exact x6.trans q5
    | some p => exact ⟨x6.trans q5.1, q5.2.congr m6⟩

end TreeT

end ShrincsGolfCandidate.S2769.Machine

end E1TreeAllRun

section E1TreeAll

/-! # Lane T2: `ht_tree` (keygen and sign) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- `ht_tree` for the top tree: all its leaves and matched nodes. -/
theorem htTree_spec {image : Image} {E : TreeEnt} (hT : TreeAt image E) (hMs : MsSpec3 image E.ms_search) : HtTreeSpec3 image E.ht_tree := by
  intro s seed l tree pre opn ds heap m tab hpc hl3 htr hheap hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hpre hopn hds hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hpre : ∀ p, pre = some p → p.lf < htN l ∧ InLeaf l p.nd ∧ NodeAt s ADDR_AUTH0 p.nd ∧ CoefAt s coefBufB p.coefs := fun p hp =>
    let ⟨a, b, c, d⟩ := hpre p hp
    ⟨a, b, c, d.pos, d.len, fun x hx => lt_of_lt_of_le (d.lt x hx) (by norm_num [P_F, S2795.P_F]), d.mem, d.last⟩
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hHe : BitVec.ofNat 64 heap.toNat = heap := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ optR none := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, show (optR none).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : TreeT.TreeCtx s F l tree heap.toNat m.toNat (optR (pre.map Pre.lf)) (optR opn) seed pre opn ds := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, ?_, ?_, hseed, hpre, hopn, hds, fun i hi => ?_, fun g hg => ?_, fun i hi => ?_⟩
    · rcases hheap with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · cases pre with
      | none => exact ⟨fun h => absurd h (hng i hi), by rintro ⟨p, h, _⟩; cases h⟩
      | some p =>
        have hp := (hpre p rfl).1
        refine ⟨fun h => ⟨p, rfl, ?_⟩, ?_⟩
        · by_contra hne
          exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
        · rintro ⟨q, h, rfl⟩; cases h; rfl
    · cases pre with
      | none =>
        refine ⟨fun h => ?_, by rintro ⟨p, h, _⟩; cases h⟩
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (rv64_divu (optR (Option.map Pre.lf none)) 12#64).toNat = 1537228672809129301 from rfl] at this
        omega
      | some p =>
        have hp := (hpre p rfl).1
        have e : rv64_divu (optR (Option.map Pre.lf (some p))) 12#64 = BitVec.ofNat 64 (p.lf / 12) := VfCommonHelpers.rv64_divu_ofNat p.lf 12 (by omega) (by decide) (by decide)
        rw [e]
        refine ⟨fun h => ⟨p, rfl, ?_⟩, ?_⟩
        · by_contra hne
          exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
        · rintro ⟨q, h, rfl⟩; cases h; rfl
    · cases opn with
      | none => exact ⟨fun h => absurd h (hng i hi), by rintro ⟨⟩⟩
      | some lf =>
        have hp := (hopn lf rfl).1
        refine ⟨fun h => ?_, by rintro ⟨⟩; rfl⟩
        by_contra hne
        exact TreeT.ofNat_ne (by omega) (by omega) (fun e => hne (congrArg some e.symm)) h
  refine (TreeT.tree_run hT hMs C (by omega) htr hpc hx2 htab ht8 (by omega) hthi ha0 ha1 (ha2.trans hHe.symm) ha3 ha4 (ha5.trans hMe.symm) ha6).conseq le_rfl ?_
  rintro t r c ⟨h1, h2⟩ _
  rw [hHe] at h2
  refine ⟨?_, h2⟩
  rw [stk, hF, show F + 112 - 272 = F - 160 by omega]
  exact h1

end ShrincsGolfCandidate.S2769.Machine

end E1TreeAll
