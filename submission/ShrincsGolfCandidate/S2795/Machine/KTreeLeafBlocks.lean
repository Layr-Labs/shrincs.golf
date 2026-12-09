import ShrincsGolfCandidate.S2795.Machine.KTreeLeafBase

/-! # Lane T1: straight-line blocks of `ht_leaf` -/

namespace ShrincsGolfCandidate.S2795.Machine.TreeK

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

def lfA : List (BitVec 32) := (CODE_kt_leaf_s0.drop 27).take 6
def lfB : List (BitVec 32) := (CODE_kt_leaf_s1.drop 0).take 6
def lfC : List (BitVec 32) := (CODE_kt_leaf_s1.drop 6).take 12
def lfE : List (BitVec 32) := (CODE_kt_leaf_s3.drop 0).take 1
def lfG : List (BitVec 32) := (CODE_kt_leaf_s3.drop 1).take 4
def lfH : List (BitVec 32) := (CODE_kt_leaf_s4.drop 0).take 10
shrincs_block lfASym := symRun {} lfA 0x1000#64 30
shrincs_block lfBSym := symRun {} lfB 0x1000#64 30
shrincs_block lfCSym := symRun { noAlias := true } lfC 0x1000#64 30
shrincs_block lfDSym := symRun { noAlias := true } CODE_kt_leaf_s2 0x1000#64 30
shrincs_block lfESym := symRun {} lfE 0x1000#64 30
shrincs_block lfGSym := symRun {} lfG 0x1000#64 30
shrincs_block lfHSym := symRun {} lfH 0x1000#64 30
-- keygen's variants of the two blocks whose branch crosses the opened-leaf path
shrincs_block lfBKSym := symRun {} CODE_kt_leaf_s1K 0x1000#64 30
shrincs_block lfHKSym := symRun {} CODE_kt_leaf_s4K 0x1000#64 30

/-- Addresses as numbers. -/
macro "natw" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] $(loc)?)

/-- Obligations of a block once the registers are rewritten: valid accesses and different addresses. -/
macro "oblw" : tactic => `(tactic| (
  repeat' with_reducible apply And.intro
  all_goals first
    | exact True.intro
    | (apply accessValid_of_nat <;> natw <;> omega)
    | (intro h; have h' := congrArg BitVec.toNat h; natw at h'; omega)))

/-- Read back from a list of stores. -/
macro "memw" : tactic => `(tactic| (
  repeat first
    | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; natw; (try omega); done))
    | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; natw at h'; omega))
  try rfl))

theorem shl_ofNat (n k : Nat) : (BitVec.ofNat 64 n <<< k : Word) = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- Addresses below the old stack pointer, without arithmetic on numbers near `2 ^ 64`. -/
theorem below_sp (F n m k : Nat) (h : n + m = 2 ^ 64 + k) : (BitVec.ofNat 64 (F + n) + BitVec.ofNat 64 m : Word) = BitVec.ofNat 64 (F + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.ofNat_add, Nat.add_assoc, h, Nat.add_left_comm, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_left]

/-- Registers that `ht_leaf` keeps during its loop. `F` is its stack frame. -/
structure LeafRegs (t : MachineState) (F l tree lf sv : Nat) (cb : Word) (c : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 lf
  r19 : t.getReg .x19 = BitVec.ofNat 64 sv
  r20 : t.getReg .x20 = BitVec.ofNat 64 (htL l)
  r21 : t.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  r22 : t.getReg .x22 = cb
  r27 : t.getReg .x27 = BitVec.ofNat 64 c

theorem LeafRegs.keep {s t : MachineState} {F l tree lf sv : Nat} {cb : Word} {c : Nat} (h : LeafRegs s F l tree lf sv cb c)
    (hr : RegsPreserved callerClob s t) : LeafRegs t F l tree lf sv cb c :=
  ⟨(hr _ (by decide)).trans h.r2, (hr _ (by decide)).trans h.r8, (hr _ (by decide)).trans h.r9, (hr _ (by decide)).trans h.r18,
    (hr _ (by decide)).trans h.r19, (hr _ (by decide)).trans h.r20, (hr _ (by decide)).trans h.r21, (hr _ (by decide)).trans h.r22,
    (hr _ (by decide)).trans h.r27⟩

section
variable {image : Image} {T : TreeEnt} (hT : TreeAtK image T) {F l tree lf sv : Nat} {cb : Word} {c : Nat}
include hT

/-- Argument of `poly_at`. -/
theorem lfA_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x6c#64) (h : LeafRegs s F l tree lf sv cb c) (hlf : lf < 4096) (hc : c < 22) :
    ∃ t, Steps image s 6 9 t ∧ t.pc = T.ht_leaf + 0x84#64 ∧ RegsPreserved callerClob s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (L_MAX * (lf % 4) + c + 1) ∧ t.getReg .x11 = cb := by
  refine ⟨_, symRun_reloc lfASym rfl (piece (off' := 0x6c#64) hT.ht_leaf_s0 27 6 (by decide) rfl) s hpc (by simp [Result.obligs, lfASym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [lfASym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, h.r22⟩
  simp only [SymState.toState_getReg, lfASym.res, RegFile.get, E.eval, BinOp.eval, h.r18, h.r27]
  have e : (BitVec.ofNat 64 lf &&& 3#64 : Word) = BitVec.ofNat 64 (lf % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change lf % 2 ^ 64 &&& (2 ^ 2 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, L_MAX]
  omega

/-- Chain address, and the branch on `sv`. -/
theorem lfB_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x88#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < 22)
    (hsv : sv < 2 ^ 64) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = (if sv = 0 then T.ht_leaf2 else T.ht_leaf + 0xa0#64) ∧ RegsPreserved [.x5, .x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
  have hz : sv ≠ 0 → (BitVec.ofNat 64 sv == 0#64) = false := fun h0 => by
    rw [beq_eq_false_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this; simp at this; omega
  rcases hT.ht_leaf_var with ⟨e, h1, -⟩ | ⟨e, h1, -⟩
  · refine ⟨_, symRun_reloc lfBSym rfl (piece (off' := 0x88#64) h1 0 6 (by decide) rfl) s hpc (by simp [Result.obligs, lfBSym.res, Oblig.all]),
      ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
    · simp only [SymState.toState_pc, lfBSym.res, E.eval, CmpOp.eval, h.r19]
      by_cases h0 : sv = 0
      · subst h0; rw [if_pos rfl, e]; exact bv_reloc_off _ _ _ _ rfl
      · simp only [hz h0, h0, if_false, Bool.false_eq_true]
        exact bv_reloc_off _ _ _ _ rfl
    · simp only [SymState.toState_getReg, lfBSym.res, RegFile.get, E.eval, BinOp.eval, h.r8, h.r18, h.r27]
      exact packHdr0_fHt l lf c (by omega) hlf (by omega)
  · refine ⟨_, symRun_reloc lfBKSym rfl h1 s hpc (by simp [Result.obligs, lfBKSym.res, Oblig.all]),
      ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
    · simp only [SymState.toState_pc, lfBKSym.res, E.eval, CmpOp.eval, h.r19]
      by_cases h0 : sv = 0
      · subst h0; rw [if_pos rfl, e]; exact bv_reloc_off _ _ _ _ rfl
      · simp only [hz h0, h0, if_false, Bool.false_eq_true]
        exact bv_reloc_off _ _ _ _ rfl
    · simp only [SymState.toState_getReg, lfBKSym.res, RegFile.get, E.eval, BinOp.eval, h.r8, h.r18, h.r27]
      exact packHdr0_fHt l lf c (by omega) hlf (by omega)

/-- Arguments of the first part of an opened chain. -/
theorem lfC_spec (hS : LeafSignK image T) (s : MachineState) (hpc : s.pc = T.ht_leaf + 0xa0#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (d : Nat) (hd : d ≤ htW l - 1) (hw : htW l ≤ 55)
    (hdig : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, Steps image s 12 12 t ∧ t.pc = T.ht_leaf + 0xd0#64 ∧ RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(F + 104, F + 128)] s t ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧
      t.getReg .x16 = BitVec.ofNat 64 (htW l - 1 - d) ∧ t.getReg .x17 = 0#64 ∧ t.getMem (BitVec.ofNat 64 (F + 104)) = s.getReg .x13 ∧
      t.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 d ∧ t.getMem (BitVec.ofNat 64 (F + 120)) = BitVec.ofNat 64 (htW l - 1 - d) := by
  have e1 : (BitVec.ofNat 64 c <<< 3 + 4704#64 : Word) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c]; rfl
  have e2 : (BitVec.ofNat 64 (htW l - 1) - BitVec.ofNat 64 d : Word) = BitVec.ofNat 64 (htW l - 1 - d) := (bv_ofNat_sub hd (by omega))
  have hs : (3#64 : Word).toNat % 64 = 3 := rfl
  refine ⟨_, symRun_reloc lfCSym rfl (piece (off' := 0xa0#64) hS.2.1 6 12 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfCSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, h.r9, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r2, h.r27]
    unfold MEMORY_BYTES at hFhi
    oblw
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfCSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    unfold MEMORY_BYTES at hFhi
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h.r2] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, h.r27, hs, e1, hdig, e2]
  all_goals
    simp only [SymState.toState_getMem, lfCSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r2, h.r21, h.r27, hs, e1, hdig, e2]
    memw

/-- Save the opened value, then the arguments of the rest of the chain. -/
theorem lfD_spec (hS : LeafSignK image T) (s : MachineState) (hpc : s.pc = T.ht_leaf + 0xd4#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x4000) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = T.ht_leaf + 0xfc#64 ∧ RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(sv + 32 * c, sv + 32 * c + 32)] s t ∧ t.getReg .x13 = s.getMem (BitVec.ofNat 64 (F + 104)) ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧
      t.getReg .x15 = s.getMem (BitVec.ofNat 64 (F + 120)) ∧ t.getReg .x16 = s.getMem (BitVec.ofNat 64 (F + 112)) ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 8#64) = s.getReg .x11 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 16#64) = s.getReg .x12 := by
  have e1 : (BitVec.ofNat 64 sv + BitVec.ofNat 64 c <<< 5 : Word) = BitVec.ofNat 64 (sv + 32 * c) := by
    rw [shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm c]; rfl
  have hs : (5#64 : Word).toNat % 64 = 5 := rfl
  refine ⟨_, symRun_reloc lfDSym rfl hS.2.2.2.1 s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfDSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ?_, h.r9, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfDSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r2, h.r27, h.r19, hs, e1]
    unfold MEMORY_BYTES at hFhi
    oblw
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfDSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r19, h.r27, hs, e1] <;> rintro rfl <;> natw at ha' <;> omega
  all_goals simp only [SymState.toState_getReg, SymState.toState_getMem, lfDSym.res, RegFile.get, memEval, Addr.eval, E.eval, BinOp.eval, h.r2,
    h.r19, h.r27, hs, e1, BitVec.ofNat_add, BitVec.add_zero]
  all_goals memw

theorem lfE_spec (hS : LeafSignK image T) (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x100#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_leaf + 0x118#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_reloc lfESym rfl (piece (off' := 0x100#64) hS.2.2.2.2.2.1 0 1 (by decide) rfl) s hpc (by simp [Result.obligs, lfESym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [lfESym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- Arguments of a whole chain. -/
theorem lfG_spec (s : MachineState) (hpc : s.pc = T.ht_leaf2) (h : LeafRegs s F l tree lf sv cb c) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = T.ht_leaf2 + 0x10#64 ∧ RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x17 = 0#64 :=
  ⟨_, symRun_reloc lfGSym rfl (piece (off' := 0x0#64) hT.ht_leaf_s3b 0 4 (by decide) rfl) s (by rw [hpc, BitVec.add_zero]) (by simp [Result.obligs, lfGSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [lfGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r9, rfl, h.r21, rfl⟩

/-- Store the end of a chain, next round. -/
theorem lfH_spec (s : MachineState) (hpc : s.pc = T.ht_leaf2 + 0x14#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < htL l) (hL : htL l ≤ 22) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = (if c + 1 < htL l then T.ht_leaf + 0x6c#64 else T.ht_leaf2 + 0x3c#64) ∧ RegsPreserved [.x5, .x6, .x24, .x27] s t ∧
      MemEqOutside [(0x1610 + 16 * c, 0x1620 + 16 * c)] s t ∧ t.getReg .x27 = BitVec.ofNat 64 (c + 1) ∧
      t.getReg .x24 = s.getReg .x24 ||| (s.getReg .x12 <<< c) ∧
      t.getMem (BitVec.ofNat 64 (0x1610 + 16 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * c)) = s.getReg .x11 := by
  have e1 : (BitVec.ofNat 64 c <<< 4 + 5648#64 : Word) = BitVec.ofNat 64 (0x1610 + 16 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c, BitVec.ofNat_add]; rfl
  have e2 : (BitVec.ofNat 64 c <<< 4 + 5656#64 : Word) = BitVec.ofNat 64 (0x1618 + 16 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c, BitVec.ofNat_add]; rfl
  have e3 : (BitVec.ofNat 64 c).toNat % 64 = c := by rw [BitVec.toNat_ofNat]; omega
  have e4 : (BitVec.ofNat 64 c + 1#64 : Word) = BitVec.ofNat 64 (c + 1) := (BitVec.ofNat_add _ _).symm
  have hs : (4#64 : Word).toNat % 64 = 4 := rfl
  rcases hT.ht_leaf_var with ⟨e, -, -, -, -, -, h4⟩ | ⟨e, -, h4⟩
  · have hpc' : s.pc = T.ht_leaf + 0x118#64 := by rw [hpc, e, BitVec.add_assoc]; rfl
    refine ⟨_, symRun_reloc lfHSym rfl (piece (off' := 0x118#64) h4 0 10 (by decide) rfl) s hpc' ?_,
      ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Result.obligs, lfHSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
      oblw
    · simp only [SymState.toState_pc, lfHSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r27, h.r20, e4]
      have : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL l)) = decide (c + 1 < htL l) := by
        rw [VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]
      by_cases h0 : c + 1 < htL l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      · exact bv_reloc_off _ _ _ _ rfl
      · rw [e, BitVec.add_assoc]; exact bv_reloc_off _ _ _ _ rfl
    · apply SymState.memEqOutside s _
      intro kv hkv a ha
      simp only [lfHSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      have ha' := ha _ List.mem_cons_self
      rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
    · exact (congrArg (· + 1#64) h.r27).trans e4
    · simp only [SymState.toState_getReg, lfHSym.res, RegFile.get, E.eval, BinOp.eval, h.r27, e3]
    all_goals
      simp only [SymState.toState_getMem, lfHSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
      memw
  · have hpc' : s.pc = T.ht_leaf + 0xb4#64 := by rw [hpc, e, BitVec.add_assoc]; rfl
    refine ⟨_, symRun_reloc lfHKSym rfl h4 s hpc' ?_,
      ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Result.obligs, lfHKSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
      oblw
    · simp only [SymState.toState_pc, lfHKSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r27, h.r20, e4]
      have : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL l)) = decide (c + 1 < htL l) := by
        rw [VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]
      by_cases h0 : c + 1 < htL l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      · exact bv_reloc_off _ _ _ _ rfl
      · rw [e, BitVec.add_assoc]; exact bv_reloc_off _ _ _ _ rfl
    · apply SymState.memEqOutside s _
      intro kv hkv a ha
      simp only [lfHKSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      have ha' := ha _ List.mem_cons_self
      rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
    · exact (congrArg (· + 1#64) h.r27).trans e4
    · simp only [SymState.toState_getReg, lfHKSym.res, RegFile.get, E.eval, BinOp.eval, h.r27, e3]
    all_goals
      simp only [SymState.toState_getMem, lfHKSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
      memw
end

end ShrincsGolfCandidate.S2795.Machine.TreeK
