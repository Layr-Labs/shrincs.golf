-- Modified 2026-12-18 (Yukon, K5a: keygen fold set-up from registers already set, keygen code from 0x15ac moves -8; keygen fold set-up: RKursatV, submission b9562a43): the fold set-up builds x12 and x22 from x26 and x19 (21 words, 21 steps); keygen code from 0x15ac moves -8.
-- Modified 2026-12-17 (Yukon, PR 998 keygen on PR 1006): key generation replaced by RKursatV's PR 998 version (61aa268a).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line and the two PiHiker header lines below, which PR 998 had dropped.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Key generation shares one pair of chain walks, layer 3 only.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Use the shortened NTT section size. Account for the reduced NTT area in the tree image.
import ShrincsGolfCandidate.S2795.Machine.RodInit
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
def trR : List (BitVec 32) := (treeC2.drop 0).take 1
def trS : List (BitVec 32) := (treeC3.drop 10).take 3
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

/-- After staging, jump directly to the loop increment. -/
theorem trR_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xcc#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_tree + 0x10c#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc trRSym rfl (piece (off' := 0xcc#64) hT.ht_tree_s2 0 1 (by decide) rfl) s hpc (by simp [Result.obligs, trRSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [trRSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem trS_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x10c#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) (hi : i < 1000) (hN : htN l ≤ 992) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = T.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧ RegsPreserved [.x5, .x22] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x22 = BitVec.ofNat 64 (i + 1) := by
  unfold MEMORY_BYTES at hMhi
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  refine ⟨_, symRun_reloc trSSym rfl (piece (off' := 0x10c#64) hT.ht_tree_s3 10 3 (by decide) rfl) s hpc ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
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
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree H M : Nat} {pr op : Word} {i : Nat}
include hT

theorem trP_spec (s : MachineState) (hpc : s.pc = T.ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t, Steps image s 20 20 t ∧ t.pc = T.ht_tree + 0x50#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16 := by
  unfold MEMORY_BYTES at hFhi
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := treeFrame F
  refine ⟨_, symRun_reloc trPSym rfl (piece (off' := 0#64) hT.ht_tree_s0 0 20 (by decide) rfl) s (by rw [hpc, BitVec.add_zero]) ?_,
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
theorem trX_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x128#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc trXSym rfl (piece (off' := 0x128#64) hT.ht_tree_s4 0 12 (by decide) rfl) s hpc (by
    simp only [Result.obligs, trXSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off T.ht_tree 0x128#64 (trXSym.res.pc.eval s) 0x158#64 (by simp [trXSym.res, E.eval])
  have st2 := Steps.of_ret hT.ht_tree_s4 12 rfl (trXSym.res.st.toState s (trXSym.res.pc.eval s + (T.ht_tree + 0x128#64 - 0x1000#64)))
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

include hT

theorem getLeaf_spec (route : FullRoute image T l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (List Node × Active)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op s i xs t) (hpc : t.pc = T.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun image t (legacyLeafM l tree i co false) 58012 (fun u a c => u.pc = T.ht_tree + 0xcc#64 ∧ staged u i a.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96*i, 0x70000 + 96*i+96), (F - 160, F)] t u ∧
      (∀ x ∈ a.1, InChain x) ∧ Cost c 74012 (htL l * (htW l - 1))) := by
  have S1 := (C.still I.mem).1
  have hN := htN_bd C.hl
  obtain ⟨t1, a1, p1, r1, m1⟩ := trD_spec hT t hpc I.regs
  rw [if_neg (C.hpr i (by omega))] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trF_spec hT t1 p1 R1
  have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M l := fun hv =>
    ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
  rw [if_neg (C.hop i (by omega))] at p2
  have M3 : ∀ a, t2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
  have R3 : RegsPreserved [.x13] t t2 := r1.trans r2 (by decide) (fun _ h => h)
  obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trH_spec hT t2 p2 (I.regs.keep R3 (by decide)) (mk M3) C.hl C.M8 C.Mhi
  obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step hT.ht_tree_c1 t4 p4
  have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3 a))
  have R5 : RegsPreserved callerClob t t5 := (R3.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
  have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
  have hF := C.Flo; have hFh := C.Fhi; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega
  have run := htLeaf_layout hT t5 p5 l tree i co cb C.hl route hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp))
    ⟨by rw [sp5]; exact hF8, by rw [sp5]; omega, by rw [sp5]; omega⟩ ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
    ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans x13)) ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15)
    ((k5 _ (by decide)).trans (x16.trans ((R3 _ (by decide)).trans h23)))
  refine steps_run (((a1.trans a2).trans a4).trans a5) (run.conseq (m₂ := 58000) le_rfl ?_) (by omega)
  rintro u a c ⟨⟨q1, q2, q3⟩, q4, q5, _, q7⟩ _
  refine ⟨by rw [q1, ra5, BitVec.add_assoc]; rfl, q4, R5.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => ?_, q5,
    cost_mono (cost_add (cost_steps _ _) q7) (by omega) (by omega)⟩
  rw [q3 b, M5]
  rwa [stk, sp5]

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
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128}
  (C : TreeCtx s F l tree H M pr op seed)
include C hT

/-- Leaf `i`, from `tr_have` to the next round. -/
theorem leaf_step (route : FullRoute image T l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (List Node × Active)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op s i xs t) (hpc : t.pc = T.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun image t (legacyLeafM l tree i co false) 58038 (fun u a c => u.pc = T.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧
      LeavesInv F l tree H M pr op s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧ Cost c 74038 (htL l * (htW l - 1) + 1)) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hFh := C.Fhi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  refine (SimRun.then_steps_var (M := 26) (getLeaf_spec hT C route co cb hcb i xs t hi I hpc h23 hco) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t1 a c ⟨p1, v1, r1, m1, lt1, c1⟩ _
  have mem1 : MemEqOutside (treeW F) s t1 := fun b hb => by
    rw [m1 b, I.mem b hb]
    simp only [treeW] at hb; rngs at hb ⊢
    omega
  obtain ⟨t2, a2, p2, r2, m2⟩ := trR_spec hT t1 p1
  obtain ⟨t5, a5, p5, r5, m5, z22⟩ := trS_spec hT t2 p2 ((I.regs.keep r1 (by decide)).keep r2 (by decide))
    (C.still (fun b hb => (m2 b).trans (mem1 b hb))).1 C.M8 C.Mhi (by omega) hN
  have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
    (r1.trans r2 (c := callerClob) (fun _ h => h) (by decide)).trans r5 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000+96*i, 0x70000+96*i+96), (F - 160, F)] t t5 :=
    fun b hb => (m5 b).trans ((m2 b).trans (m1 b hb))
  have hlen := I.len
  refine ⟨4, 4, t5, by decide, a2.trans a5, p5, ?_, (R5 _ (by decide)).trans h23, ?_,
    cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
  · have S := I.regs
    refine ⟨⟨(R5 _ (by decide)).trans S.r2, (R5 _ (by decide)).trans S.r8, (R5 _ (by decide)).trans S.r9, (R5 _ (by decide)).trans S.r18,
      (R5 _ (by decide)).trans S.r19, (R5 _ (by decide)).trans S.r20, (R5 _ (by decide)).trans S.r21, z22⟩,
      I.keep.trans R5 (fun _ h => h) (by decide), fun b hb => (m5 b).trans ((m2 b).trans (mem1 b hb)), fun p hp => ?_, ?_, by simp [hlen], fun j hj => ?_⟩
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [M5 _ (by rngs; natw; omega)]
      exact I.saved p hp
    · rw [M5 _ (by rngs; natw; omega)]
      exact I.tab
    · rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · obtain ⟨⟨size, mem⟩, lt⟩ := I.nodes j h
        refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
        have addr : 0x70000 + 96*j + 32*k < 2 ^ 64 := by omega
        have addr8 : 458752+96*j+32*k+8 < 18446744073709551616 := by omega
        have addr16 : 458752+96*j+32*k+16 < 18446744073709551616 := by omega
        refine (mem k hk).of_memEqOutside M5 ?_ ?_ ?_ <;> rngs <;> natw <;> simp only [Nat.mod_eq_of_lt (show 458752 + 96*j + 32*k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16] <;> omega
      · obtain rfl : j = i := by omega
        refine ⟨⟨v1.1, fun k hk => ?_⟩, lt1⟩
        obtain ⟨e0, e8, e16⟩ := v1.2 k hk
        exact ⟨(m5 _).trans ((m2 _).trans e0), (m5 _).trans ((m2 _).trans e8), (m5 _).trans ((m2 _).trans e16)⟩
  · have hcl := hco.len
    have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
    refine coef_keep M5 hco (cbuf hcb) ?_
    rngs
    omega

theorem group_head (g : Nat) (xs : List (List Node × Active)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInv F l tree H M pr op s (12 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (legacyCoefsM seed l tree g) 210022 (fun u co c => u.pc = T.ht_tree + 0x84#64 ∧ LeavesInv F l tree H M pr op s (12 * g) xs u ∧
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
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hT.ht_tree_c0 t3 p3
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
  have I4 := keepI t4 R4 (fun b _ => M4 b)
  have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
  have run := coefs_spec hT.field t4 p4 seed l tree g coefBufA C.hl (by unfold legacyNGrps; omega) (Or.inl rfl)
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

/-! # Preservation of selected heaps -/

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

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.TreeT (seqM_run cost_steps cost_add steps_run)
open ShrincsGolfCandidate.S2795.Scheme (seqM)
open ShrincsGolfCandidate.S2769.Scheme
open Ntt.Pass (w)
open TreeT (leafSrc leafDst StartsAt)
open Fold91
set_option maxRecDepth 8000

/-- Set the table base and the two leaf cursors. Reset the query pad
after using the same area for the coefficient seed. Load `x31 = 2^28` for the chain headers. -/
-- Yukon K5a (keygen fold set-up: RKursatV, submission b9562a43): x12 and x22 are built from x26 = 0x1000 and x19 = 0x3000.
def foldSetup : List (BitVec 32) :=
  [0x00000293#32,0x000d44b7#32,0x04000593#32,0x00050ab7#32,0x01000bb7#32,
   0x9f0b8b93#32,0x00100c93#32,0x021c9c93#32,0x00001d37#32,0x040d0613#32,
   0x08700d93#32,0x00000913#32,0x000039b7#32,0x60098b13#32,0x19c00a13#32,
   0x000d3423#32,0x020d3023#32,0x020d3423#32,0x020d3823#32,0x020d3c23#32,
   0x10000fb7#32]
def foldHeader : List (BitVec 32) := [0x01091c13#32,0x0189ec33#32]
def foldNext : List (BitVec 32) := [0x00190913#32,0xf74912e3#32]
/-- After the last leaf: a jump over the two shared chain headers, then the headers. -/
def kgMid : List (BitVec 32) := [0x08c0006f#32] ++ kgHdrs7Code

shrincs_block foldSetupBlock := symRun {} foldSetup 0x15a8#64 21
shrincs_block foldHeaderBlock := symRun {} foldHeader 0x15fc#64 2
shrincs_block foldNextBlock := symRun {} foldNext 0x1694#64 2

abbrev ready (s : MachineState) := BuffersBase 0xfff9f0 3 0 0 (fun _ _ => 0) s
abbrev atLeaf (i : Nat) : Word := if i = 412 then 0x169c else 0x15fc

structure Args (ro i : Nat) (s : MachineState) : Prop where
  sp : s.getReg .x2 = w ro
  z : s.getReg .x5 = 0#64
  out : s.getReg .x9 = w (leafDst i)
  len : s.getReg .x11 = 64#64
  dest : s.getReg .x12 = ADDR_HOUT
  idx : s.getReg .x18 = w i
  layer : s.getReg .x19 = 0x3000#64
  limit : s.getReg .x20 = w 412
  src : s.getReg .x21 = w (leafSrc 3 i)
  pairs : s.getReg .x22 = 0x3600#64
  tab : s.getReg .x23 = 0xfff9f0#64
  mode : s.getReg .x25 = 1#64 <<< 33
  hash : s.getReg .x26 = 0x1000#64
  radix : s.getReg .x27 = 135#64

variable {im : Image} {s t : MachineState} {ro i X : Nat}

theorem Args.keep (a : Args ro i s) (h : RegsPreserved (.x4 :: .x24 :: walkRegs) s t) :
    Args ro i t :=
  ⟨(h _ (by decide)).trans a.sp,(h _ (by decide)).trans a.z,(h _ (by decide)).trans a.out,
   (h _ (by decide)).trans a.len,(h _ (by decide)).trans a.dest,(h _ (by decide)).trans a.idx,
   (h _ (by decide)).trans a.layer,(h _ (by decide)).trans a.limit,(h _ (by decide)).trans a.src,
   (h _ (by decide)).trans a.pairs,(h _ (by decide)).trans a.tab,(h _ (by decide)).trans a.mode,
   (h _ (by decide)).trans a.hash,(h _ (by decide)).trans a.radix⟩

theorem ready_same (h : ready s) (m : ∀ a, t.getMem a = s.getMem a) : ready t := by
  refine ⟨fun i hi => (m _).trans (h.ro i hi),(m _).trans h.treeWord,
    fun hc i hi => (m _).trans (h.zeros hc i hi),?_⟩
  intro i hi
  have p := h.pairs i hi
  refine ⟨(m _).trans p.treeWord,?_,?_,fun a => (m _).trans (p.bits a)⟩
  · intro a
    exact ⟨(m _).trans (p.fst a).1,(m _).trans (p.fst a).2⟩
  · intro a
    exact ⟨(m _).trans (p.snd a).1,(m _).trans (p.snd a).2⟩

theorem fold_header (hc : CodeAt im 0x15fc foldHeader) (pc : s.pc = 0x15fc) (a : Args ro i s) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x1604 ∧ Args ro i t ∧
      t.getReg .x24 = (w 3 <<< 12) ||| (w i <<< 16) ∧ t.getReg .x31 = s.getReg .x31 ∧
      ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_sound foldHeaderBlock hc s pc trivial,rfl,
    a.keep ((SymState.regsPreserved (clob := [.x24]) rfl s _).mono (by decide)),
    ?_,rfl,SymState.memEq_of_nil rfl s _⟩
  change s.getReg .x19 ||| (s.getReg .x18 <<< 16) = _
  rw [a.layer,a.idx]; rfl

/-- The leaf body has already moved `x21` to the next leaf's starts and `x9` to its output. -/
theorem fold_next (hc : CodeAt im 0x1694 foldNext) (pc : s.pc = 0x1694)
    (a : Args ro i ((s.setReg .x21 (w (leafSrc 3 i))).setReg .x9 (w (leafDst i))))
    (src : s.getReg .x21 = w (leafSrc 3 (i+1))) (out : s.getReg .x9 = w (leafDst (i+1)))
    (hi : i < 412) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = atLeaf (i+1) ∧ Args ro (i+1) t ∧ t.getReg .x31 = s.getReg .x31 ∧
      ∀ p, t.getMem p = s.getMem p := by
  have idx : s.getReg .x18 = w i := a.idx
  have limit : s.getReg .x20 = w 412 := a.limit
  refine ⟨_,symRun_sound foldNextBlock hc s pc trivial,?_,
    ⟨a.sp,a.z,out,a.len,a.dest,?_,a.layer,a.limit,src,a.pairs,a.tab,a.mode,a.hash,a.radix⟩,
    rfl,SymState.memEq_of_nil rfl s _⟩
  · have eq : w i + 1#64 = w 412 ↔ i+1 = 412 := by
      change w i + w 1 = w 412 ↔ _
      rw [w,w,w,bv_ofNat_add,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by decide)]
    rw [Result.toState,SymState.toState_pc]
    simp only [foldNextBlock.res,E.eval,BinOp.eval,CmpOp.eval,idx,limit,bne_iff_ne,ne_eq,eq,ite_not]
    rfl
  · change s.getReg .x18 + w 1 = _
    rw [idx,w,w,bv_ofNat_add]

/-- After a leaf body: every argument except `x21` and `x9` is back (`x8` is not an argument). -/
theorem Args.keep5 (a : Args ro i s)
    (h : RegsPreserved (.x4 :: .x8 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t) :
    Args ro i ((t.setReg .x21 (w (leafSrc 3 i))).setReg .x9 (w (leafDst i))) :=
  ⟨(h _ (by decide)).trans a.sp,(h _ (by decide)).trans a.z,MachineState.getReg_setReg_eq (by decide),
   (h _ (by decide)).trans a.len,(h _ (by decide)).trans a.dest,(h _ (by decide)).trans a.idx,
   (h _ (by decide)).trans a.layer,(h _ (by decide)).trans a.limit,
   (MachineState.getReg_setReg_ne _ _ _ _ (by decide)).trans (MachineState.getReg_setReg_eq (by decide)),
   (h _ (by decide)).trans a.pairs,(h _ (by decide)).trans a.tab,(h _ (by decide)).trans a.mode,
   (h _ (by decide)).trans a.hash,(h _ (by decide)).trans a.radix⟩

abbrev zeroPairs (s : MachineState) := ∀ n : Nat, 0x3600 ≤ n → n < 0x38d0 → s.getMem (w n) = 0
abbrev tabLoaded (s : MachineState) := DataAt (paddedFoldTable (row91 3)) 0xfff9f0 s
abbrev setupFrame : List (Nat × Nat) := [(0x1000,0x1040)]

theorem tab_keep (h : tabLoaded s) (m : ∀ a : Word, 0xfff9f0 ≤ a.toNat → t.getMem a = s.getMem a) :
    tabLoaded t := by
  intro i hi
  refine (m _ ?_).trans (h i hi)
  rw [table_size] at hi
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem fold_setup (hc : CodeAt im 0x15a8 foldSetup) (pc : s.pc = 0x15a8)
    (sp : s.getReg .x2 = w ro) (tab : tabLoaded s) (pairs : zeroPairs s) :
    ∃ t, Steps im s 21 21 t ∧ t.pc = 0x15fc ∧ Args ro 0 t ∧ t.getReg .x31 = 0x10000000#64 ∧
      ready t ∧ MemEqOutside setupFrame s t := by
  have st := symRun_sound foldSetupBlock hc s pc (by simp only [Result.obligs,foldSetupBlock.res,Oblig.all])
  let t := foldSetupBlock.res.toState s
  have read (off : Word) (hv : readMem {} ⟨none,off⟩ foldSetupBlock.res.st.mem = some (.c 0#64,[])) :
      t.getMem off = 0#64 := by
    unfold t
    rw [Result.toState,SymState.toState_getMem]
    exact readMem_sound hv s (by simp)
  have f : MemEqOutside setupFrame s t := by
    apply SymState.memEqOutside s _
    intro kv hk p hp
    have low := hp _ (List.mem_cons_self ..)
    simp only [foldSetupBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp only [Addr.eval] at low <;> exact absurd low (by decide)
  refine ⟨t,st,rfl,⟨sp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,f⟩
  have high (p : Word) (hp : 0x1040 ≤ p.toNat) := f p (by simp [setupFrame,hp])
  have zero (n : Nat) (lo : 0x3600 ≤ n) (hi : n < 0x38d0) : t.getMem (w n) = 0 := by
    rw [high _ (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega),pairs n lo hi]
  apply BuffersBase.init (tab_keep tab fun p hp => high p (by omega)) (read _ rfl)
  · intro j hj
    interval_cases j <;> exact read _ rfl
  · intro j hj
    change j < 10 at hj
    exact zero _ (by unfold pairA; omega) (by unfold pairA; omega)
  · intro j hj _
    change j < 10 at hj
    exact ⟨zero _ (by unfold pairA; omega) (by unfold pairA; omega),
      zero _ (by unfold pairA; omega) (by unfold pairA; omega)⟩

abbrev leafFrame : List (Nat × Nat) := (0xd4000,leafDst 412) :: chRng

def RowAt (s : MachineState) (i : Nat) (ys : List Node) :=
  ys.length = 3 ∧ ∀ j < 3, NodeAt s (w (leafDst i+24*j)) (ys.getD j 0)

/-- At each iteration the earlier rows and the entire start matrix are live. -/
structure Live (s : MachineState) (ro X i : Nat) (xs : List (List Node × Active))
    (t : MachineState) : Prop where
  pc : t.pc = atLeaf i
  regs : Args ro i t
  big : t.getReg .x31 = 0x10000000#64
  buf : ready t
  frame : MemEqOutside leafFrame s t
  starts : StartsAt 3 X 18 t
  len : xs.length = i
  rows : ∀ j < i, RowAt t j (xs.getD j ([],[])).1

private theorem nodes_keep {n : Nat} {x : Node} (h : NodeAt s (w n) x)
    (bound : n + 24 ≤ MEMORY_BYTES) (m : ∀ a : Word, n ≤ a.toNat → a.toNat < n+24 →
      t.getMem a = s.getMem a) : NodeAt t (w n) x := by
  unfold MEMORY_BYTES at bound
  unfold NodeAt at *
  rw [m,m,m] <;> first | exact h |
    (simp only [w,bv_ofNat_add,BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)] <;> omega)

private theorem starts_keep (h : StartsAt 3 X 18 s)
    (m : ∀ p : Word, 0x50000 ≤ p.toNat → p.toNat < 0xd4000 → t.getMem p = s.getMem p) :
    StartsAt 3 X 18 t := by
  intro x hx
  have bound : CosetNTT.ix x < 18*512 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 512)).mp hx
  exact nodes_keep (h x hx) (by unfold MEMORY_BYTES; omega) fun p a b => m p (by omega) (by omega)


structure FoldLink (im : Image) : Prop where
  setup : CodeAt im 0x15a8 foldSetup
  header : CodeAt im 0x15fc foldHeader
  body : CodeAt im 0x1604 leafCode6
  tail : CodeAt im 0x1694 foldNext
  skip : CodeAt im 0x169c [0x08c0006f#32]
  bodies : KgHdrs7 im

variable {xs : List (List Node × Active)} {u v : MachineState}

theorem Live.push (I : Live s ro X i xs t) (hi : i < 412) (y : List Node × Active)
    (pc : v.pc = atLeaf (i+1)) (reg : Args ro (i+1) v) (big : v.getReg .x31 = 0x10000000#64)
    (buf : ready v)
    (row : RowAt v i y.1) (mem : MemEqOutside (genRange (leafDst i)) t v) :
    Live s ro X (i+1) (xs++[y]) v := by
  have keep (p : Word) (lo : 0x50000 ≤ p.toNat) (lt : p.toNat < leafDst i) :
      v.getMem p = t.getMem p := by
    apply mem
    simp [genRange,chRng]; omega
  refine ⟨pc,reg,big,buf,?_,starts_keep I.starts (fun p a b => keep p a (by unfold leafDst; omega)),
    by rw [List.length_append,I.len]; rfl,?_⟩
  · intro p hp
    refine (mem p ?_).trans (I.frame p hp)
    simp only [genRange,leafFrame,chRng,leafDst,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true] at hp ⊢
    omega
  · intro j hj
    rw [TreeT.getD_snoc _ _ _ _ (by rw [I.len]; exact hj),I.len]
    split_ifs with h
    · have r := I.rows j h
      refine ⟨r.1,fun k hk => nodes_keep (r.2 k hk) ?_ ?_⟩
      · unfold leafDst MEMORY_BYTES; omega
      · intro p a b
        apply keep <;> unfold leafDst at * <;> omega
    · rwa [show j = i by omega]

theorem leaf_step (link : FoldLink im) (hi : i < 412) (I : Live s ro X i xs t) :
    SimRun im t (htLeafM 3 0 i (coefsOf (htCoefs 3) X) false) 20365 fun v y c =>
      Live s ro X (i+1) (xs++[y]) v ∧ Cost c 22213 924 := by
  obtain ⟨a,ta,ap,ar,hdr,a31,am⟩ := fold_header link.header (I.pc.trans (if_neg (by omega))) I.regs
  have mat := starts_keep (t := a) I.starts fun p _ _ => am p
  let lf : Fin (CosetNTT.leaves 3) := ⟨i,hi⟩
  have buf := ready_same I.buf am
  have big : a.getReg .x31 = 0x10000000#64 := a31.trans I.big
  have run := leaf_run_keygen7 (co := coefsOf (htCoefs 3) X) (tree := 0)
    (TreeT.leafSpace lf) (lf := i) (by omega) link.bodies link.body ap
    ⟨mat.row lf,buf,buf.zeros (by decide),fun j hj => by omega,ar.z,ar.out,
      ar.len,ar.dest,ar.src,ar.pairs,ar.tab,hdr,ar.mode,ar.hash,ar.radix⟩ big
  rw [leaf_steps7,leaf_charge7] at run
  refine steps_run (m := 20363) ta (SimRun.then_steps_var (M := 2) run ?_) (by decide)
  rintro b y c ⟨bp,len,_,row,buff,reg,b21,b9,b31,mem,cost⟩ _
  have br := ar.keep5 reg
  have src : b.getReg .x21 = w (leafSrc 3 (i+1)) := by
    rw [b21,w]
    congr 1
    unfold leafSrc
    rw [show lf.val = i from rfl,show CosetNTT.chains 3 = 22 from rfl]; omega
  have out : b.getReg .x9 = w (leafDst (i+1)) := by
    rw [b9,w]
    congr 1
  obtain ⟨v,bv,vp,vr,v31,vm⟩ := fold_next link.tail bp br src out hi
  have vbig : v.getReg .x31 = 0x10000000#64 := v31.trans b31
  refine ⟨2,2,v,le_rfl,bv,I.push hi y vp vr vbig (ready_same buff vm) ⟨len,?_⟩ ?_,?_⟩
  · intro j hj
    obtain ⟨a,b,c⟩ := row j hj
    exact ⟨(vm _).trans a,(vm _).trans b,(vm _).trans c⟩
  · exact fun p hp => (vm p).trans ((mem p hp).trans (am p))
  · rw [cost]; unfold Cost; decide



abbrev allFrame : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x3600,0x38d0),(0x40000,0x100000)]

def Ends (t : MachineState) (ys : List (List Node)) :=
  ys.length = 412 ∧ ∀ j < 412, RowAt t j (ys.getD j [])

private theorem skip_step (hc : CodeAt im 0x169c [0x08c0006f#32]) (pc : s.pc = 0x169c) :
    Steps im s 1 1 (s.setPC 0x1728) := by
  have hf : fetch im s = some (.base (.JAL .x0 140#21)) :=
    (CodeAt.fetch_at hc 0 _ rfl s (by rw [pc]; rfl)).trans rfl
  have hp : s.pc + signExtend21 140#21 = 0x1728 := by rw [pc]; rfl
  have hs : ordinaryStep s (.base (.JAL .x0 140#21)) = some (s.setPC 0x1728) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

theorem leaves_loop (link : FoldLink im) (pc : s.pc = 0x15a8)
    (sp : s.getReg .x2 = w ro) (tab : tabLoaded s) (pairs : zeroPairs s)
    (mat : StartsAt 3 X 18 s) :
    SimRun im s (seqM (fun i => htLeafM 3 0 i (coefsOf (htCoefs 3) X) false) 412 0)
      (23+412*20365+1) fun t xs c =>
      t.pc = 0x1728 ∧ t.getReg .x2 = w ro ∧ MemEqOutside leafFrame s t ∧
        Ends t (xs.map Prod.fst) ∧ Cost c (23+412*22213+1) (412*924) := by
  obtain ⟨a,sa,ap,ar,big,buf,am⟩ := fold_setup link.setup pc sp tab pairs
  have init : Live s ro X 0 [] a := by
    refine ⟨ap,ar,big,buf,?_,starts_keep mat ?_,rfl,fun _ hj => absurd hj (by omega)⟩
    · intro p hp
      apply am
      simp only [leafFrame,chRng,setupFrame,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hp ⊢
      omega
    · intro p hp _
      apply am
      simp only [setupFrame,List.forall_mem_singleton]; omega
  have loop := seqM_run (image := im) (I := Live s ro X)
    (f := fun i => htLeafM 3 0 i (coefsOf (htCoefs 3) X) false)
    (n := 412) (m := 20365) (K := 22213) (B := 924)
    (fun _ _ _ hi I => leaf_step link hi I) 412 0 [] a rfl init
  have out := loop.then_steps (k := 1) (cyc := 1) (f := fun t => t.setPC 0x1728)
    (fun _ _ _ h _ => skip_step link.skip h.1.pc)
  refine steps_run sa (out.conseq le_rfl ?_) (by omega)
  rintro u xs c ⟨t,c',⟨I,price⟩,_,rfl,rfl⟩ _
  rw [List.nil_append] at I
  refine ⟨rfl,I.regs.sp,I.frame,⟨by rw [List.length_map,I.len],?_⟩,
    ShrincsGolfCandidate.S2795.Machine.TreeT.cost_mono
      (cost_add (cost_steps 21 21) (cost_add price (cost_steps 1 1))) (by omega) (by omega)⟩
  intro j hj
  have r := I.rows j hj
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map,I.len]; exact hj),List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by rw [I.len]; exact hj)] at r
  exact r



abbrev leafSteps := (4+(17+6*TreeField.prfCalls 3)+17294637)+(23+412*20365+1)
abbrev leafOwn := 17295488+(23+412*22213+1)
abbrev leafBlocks := 166+412*924

/-- All 412 top leaves, including the last partial coset. -/
theorem leaves_run (core : CodeAt im 0x1004 Ntt.code)
    (hc : CodeAt im 0x13dc startCode) (link : FoldLink im) (addr : Table ro)
    (d : DataAt Ntt.data ro s) (tab : tabLoaded s) (pairs : zeroPairs s)
    (pc : s.pc = 0x13dc) (sp : s.getReg .x2 = w ro) (seed : BitVec 128)
    (lo : s.getMem 16 = seed.extractLsb' 0 64) (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    SimRun im s (htLeavesM seed 3 0 none) leafSteps fun t lv c =>
      t.pc = 0x1728 ∧ t.getReg .x2 = w ro ∧ MemEqOutside allFrame s t ∧
        Ends t lv.1 ∧ Cost c leafOwn leafBlocks := by
  unfold htLeavesM
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat
    (m₂ := 23+412*20365+1) (starts_run core hc addr d pc sp seed lo hi) ?_
  rintro a cs c ⟨ap,asp,am,⟨X,rfl,mat⟩,cyc,blocks,_⟩ _
  have table := tab_keep tab (t := a) fun p hp => am p (by simp [startFrame,offset]; omega)
  have zero : zeroPairs a := by
    intro n hn h
    refine (am _ ?_).trans (pairs n hn h)
    simp only [startFrame,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,w]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have loop := (leaves_loop link ap asp table zero mat).map
    (fun xs => (xs.map Prod.fst,xs.flatMap Prod.snd))
  rw [map_eq_bind_pure_comp] at loop
  refine loop.conseq le_rfl ?_
  rintro t lv k ⟨xs,⟨tp,tsp,tm,ends,price⟩,rfl⟩ _
  have charge : Cost c 17295488 166 := by
    unfold Cost
    rw [cyc,blocks]; decide
  refine ⟨tp,tsp,?_,ends,cost_add charge price⟩
  intro p hp
  rw [tm p,am p] <;> simp only [allFrame,leafFrame,chRng,leafDst,startFrame,offset,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢ <;> omega


/-- The suffix starts immediately after the final loop branch. -/
def treeImage (tail : List (BitVec 32)) (extra : List Byte) :=
  image (startCode ++ foldSetup ++ foldHeader) (foldNext ++ (kgMid ++ tail)) extra

variable (tail : List (BitVec 32)) (extra : List Byte)

theorem tree_size :
    (treeImage tail extra).byteSize = 78008 + 4*tail.length + extra.length := by
  rw [treeImage,size]
  have pre : (startCode ++ foldSetup ++ foldHeader).length = 138 := rfl
  rw [pre,List.length_append,List.length_append,show foldNext.length = 2 from rfl,
    show kgMid.length = 35 from rfl]
  omega

theorem tree_link (room : tail.length ≤ MAX_PROGRAM_BYTES) :
    CodeAt (treeImage tail extra) 0x1000 [0x3dc0006f#32] ∧
    CodeAt (treeImage tail extra) 0x13dc startCode ∧
    FoldLink (treeImage tail extra) ∧ CodeAt (treeImage tail extra) 0x1728 tail := by
  have ntt : (0x3dc0006f#32 :: Ntt.code).length = 247 := by
    rw [List.length_cons,Ntt.code_length]
  have first : CodeAt (treeImage tail extra) 0x1000 [0x3dc0006f#32] := by
    apply CodeAt.of_append (pre := []) (post :=
      Ntt.code ++ ((startCode ++ foldSetup ++ foldHeader) ++ leafCode6) ++ (foldNext ++ (kgMid ++ tail)))
    · simp only [treeImage,image,List.append_assoc,List.cons_append,List.nil_append]
    · rfl
    · decide
  have pre : CodeAt (treeImage tail extra) 0x13dc (startCode ++ foldSetup ++ foldHeader) := by
    apply CodeAt.of_append (pre := 0x3dc0006f#32 :: Ntt.code)
      (post := leafCode6 ++ (foldNext ++ (kgMid ++ tail)))
    · simp only [treeImage,image,List.append_assoc]
    · rw [ntt]; rfl
    · rw [ntt,show (startCode ++ foldSetup ++ foldHeader).length = 138 from rfl]; decide
  have post : CodeAt (treeImage tail extra) 0x1694 (foldNext ++ (kgMid ++ tail)) := by
    apply CodeAt.of_append (pre := (0x3dc0006f#32 :: Ntt.code) ++
      ((startCode ++ foldSetup ++ foldHeader) ++ leafCode6)) (post := [])
    · rw [List.append_nil]; rfl
    · rw [List.length_append,ntt,List.length_append,
        show (startCode ++ foldSetup ++ foldHeader).length = 138 from rfl,leaf_length6]; rfl
    · unfold MAX_PROGRAM_BYTES at room
      rw [List.length_append,ntt,List.length_append,
        show (startCode ++ foldSetup ++ foldHeader).length = 138 from rfl,
        leaf_length6,List.length_append,show foldNext.length = 2 from rfl,
        List.length_append,show kgMid.length = 35 from rfl]
      omega
  obtain ⟨mid,hd⟩ := split_code pre
  obtain ⟨start,setup⟩ := split_code mid
  obtain ⟨back,rest⟩ := split_code post
  obtain ⟨gap,rest⟩ := split_code rest
  rw [kgMid] at gap
  obtain ⟨jump,bodies⟩ := split_code gap
  refine ⟨first,start,⟨setup,hd,?_,back,jump,kgHdrs7_of bodies⟩,rest⟩
  · exact keygen_fold_code (startCode ++ foldSetup ++ foldHeader) (foldNext ++ (kgMid ++ tail)) extra
      (by rw [show (startCode ++ foldSetup ++ foldHeader).length = 138 from rfl]; decide)


open ShrincsGolfCandidate.S2795.Machine.RodInit (dataSt)
open ShrincsGolfCandidate.S2795.Machine.RodInit (load_ne load_word load_bytes seed_lo seed_hi len_bytes)

theorem data_layout (al : extra.length%16 = 0) (room : extra.length ≤ MAX_PROGRAM_BYTES) :
    let im := treeImage tail extra
    Table (dataBase im) ∧ dataBase im+im.data.length = MEMORY_BYTES := by
  have len : (treeImage tail extra).data.length = 76176+extra.length := by
    simp only [treeImage,image,List.length_append,List.length_replicate,Ntt.data_length,table_size]
    omega
  dsimp only [dataBase]
  rw [len]
  unfold MAX_PROGRAM_BYTES at room
  unfold MEMORY_BYTES
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> (try unfold MEMORY_BYTES) <;> omega

theorem read_initial (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (code : sub.image .keygen = im) (bound : dataBase im+im.data.length = MEMORY_BYTES)
    (lo : 0x100000 ≤ dataBase im) :
    let s := initialState sub .keygen sk
    s.pc = 0x1000 ∧ s.getReg .x2 = w (dataBase im) ∧
      DataAt im.data (dataBase im) s ∧ zeroPairs s ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  let base := dataBase im
  let a := dataSt base im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  have init : initialState sub .keygen sk = b.setReg .x2 (w base) := by
    simp only [initialState,code,inputBuffers,hk,List.foldl_cons,List.foldl_nil]
    rfl
  change base+im.data.length = MEMORY_BYTES at bound
  change 0x100000 ≤ base at lo
  unfold MEMORY_BYTES at bound
  have keep (p : Word) (hp : 32 ≤ p.toNat) : b.getMem p = a.getMem p :=
    load_ne a 0 32 _ p (len_bytes sk) (by decide) (Or.inr hp)
  dsimp only
  rw [init]
  refine ⟨?_,MachineState.getReg_setReg_eq (by decide),?_,?_,
    (load_bytes a 0 sk rfl (by decide) 2 (by decide)).trans (seed_lo sk),
    (load_bytes a 0 sk rfl (by decide) 3 (by decide)).trans (seed_hi sk)⟩
  · simp only [b,a,dataSt,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    exact (keep (w (base+8*j)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)).trans
      (load_word im.data j base initialMachine (by omega) hj)
  · intro n hn h
    have e : (w n).toNat = n := bv_ofNat_toNat_of_lt (by omega)
    exact (keep (w n) (by omega)).trans (load_ne initialMachine base _ _ (w n) rfl
      (by omega) (Or.inl (by omega)))

shrincs_block launchBlock := symRun {} [0x3dc0006f#32] 0x1000#64 1

private theorem launch (hc : CodeAt im 0x1000 [0x3dc0006f#32]) (pc : s.pc = 0x1000) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x13dc ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_sound launchBlock hc s pc trivial,rfl,rfl,SymState.memEq_of_nil rfl s _⟩


private theorem ntt_data (d : DataAt (treeImage tail extra).data ro s) :
    DataAt Ntt.data ro s := by
  change DataAt (Ntt.data ++ List.replicate 8 0 ++ extra ++ paddedFoldTable (row91 3)) ro s at d
  intro i hi
  have read := d i (by simp only [List.length_append]; omega)
  rw [List.append_assoc,List.append_assoc,Machine.drop_take_left
    (by rw [Ntt.data_length] at hi ⊢; omega)] at read
  exact read

/-- The suffix receives the exact three nodes of every leaf at the addresses
used in the packed search rows, with all other caller memory framed. -/
theorem initial_leaves (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (code : sub.image .keygen = treeImage tail extra)
    (al : extra.length%16 = 0) (room : extra.length ≤ MAX_PROGRAM_BYTES)
    (fit : tail.length ≤ MAX_PROGRAM_BYTES) :
    let im := treeImage tail extra
    let s := initialState sub .keygen sk
    SimRun im s (htLeavesM (S2795.skSeedOf sk) 3 0 none) (1+leafSteps) fun t lv c =>
      t.pc = 0x1728 ∧ t.getReg .x2 = w (dataBase im) ∧ MemEqOutside allFrame s t ∧
        Ends t lv.1 ∧ Cost c (1+leafOwn) leafBlocks := by
  obtain ⟨addr,bound⟩ := data_layout tail extra al room
  obtain ⟨pc,sp,data,pairs,lo,hi⟩ := read_initial sub sk hk code bound addr.above
  obtain ⟨first,hc,link,_⟩ := tree_link tail extra fit
  obtain ⟨a,sa,ap,asp,am⟩ := launch first pc
  have d : DataAt (treeImage tail extra).data (dataBase (treeImage tail extra)) a :=
    fun i hi => (am _).trans (data i hi)
  have run := leaves_run (keygen_ntt_code _ _ _) hc link addr (ntt_data tail extra d)
    (keygen_fold_table al room d) (fun n hn h => (am _).trans (pairs n hn h))
    ap (asp.trans sp) _ ((am _).trans lo) ((am _).trans hi)
  refine steps_run sa (run.conseq le_rfl ?_) le_rfl
  rintro t lv c ⟨tp,tsp,tm,e,p⟩ _
  exact ⟨tp,tsp,fun a ha => (tm a ha).trans (am a),e,
    by simpa only [Nat.zero_add] using cost_add (cost_steps 1 1) p⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Keygen

