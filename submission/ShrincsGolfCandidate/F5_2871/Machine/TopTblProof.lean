import ShrincsGolfCandidate.F5_2871.Machine.HtSignProof

/-!
# 2869 top-tree table (`topb`, `SG_PC_topb`)

Before the salt walk the signer builds the whole layer-3 tree (tree address 0, `h = 8`) into a heap
table at `ADDR_TBL`: slot `256 + p` holds leaf `p`, slot `2^(8-k) + p` holds node `(k, p)` for
`1 ≤ k ≤ 7`. The walk reads the two level-7 nodes (slots 2, 3) for the gate target, and layer 3
reads its whole authentication path from the table instead of recomputing the tree.

- `topTblIdeal`: the queries in machine order (256 leaves, then levels 1..7).
- `evalWithAnswerFn_topTblIdeal`: slot `2^(8-k) + p` evaluates to `xmssNodeMF h skSeed 3 0 k p`.
- `topb_spec`: the RV64IM routine refines `topTblIdeal`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.HtSignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.WotsLeafSignProof
open ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: The ideal and its value -/

/-- Heap-indexed top-tree table. -/
abbrev TopTbl := Nat → NodeM

/-- The layer-3 index. -/
abbrev L3 : Fin 4 := ⟨3, by decide⟩

def topLeafIdeal (skSeed : Node) : Nat → Nat → TopTbl → OracleComp HashSpec TopTbl
  | 0, _, T => pure T
  | rem + 1, p, T =>
    wotsLeafSignIdeal skSeed L3 p 0#64 false (fun _ => 0) >>= fun res =>
    topLeafIdeal skSeed rem (p + 1) (Function.update T (256 + p) res.1)

def topNodeIdeal (k : Nat) : Nat → Nat → TopTbl → OracleComp HashSpec TopTbl
  | 0, _, T => pure T
  | rem + 1, p, T =>
    qQuery (reqXmssNode 3 k p 0#64 (T (2 * (2 ^ (8 - k) + p))) (T (2 * (2 ^ (8 - k) + p) + 1))) >>= fun ans =>
    topNodeIdeal k rem (p + 1) (Function.update T (2 ^ (8 - k) + p) (loNodeM ans))

def topLevelIdeal : Nat → Nat → TopTbl → OracleComp HashSpec TopTbl
  | 0, _, T => pure T
  | rem + 1, k, T => topNodeIdeal k (2 ^ (8 - k)) 0 T >>= fun T' => topLevelIdeal rem (k + 1) T'

def topTblIdeal (skSeed : Node) : OracleComp HashSpec TopTbl :=
  topLeafIdeal skSeed 256 0 (fun _ => zeroNodeM) >>= fun T => topLevelIdeal 7 1 T

abbrev TOP_TBL_BLOCKS : Nat := 256 * wotsLeafBlocks L3 + 254
abbrev TOP_TBL_CALLS : Nat := 256 * wotsLeafCalls L3 + 254

theorem top_tbl_blocks_eq : TOP_TBL_BLOCKS = 355070 := by decide
theorem top_tbl_calls_eq : TOP_TBL_CALLS = 353790 := by decide

private theorem eval_topLeafIdeal (h : Hash) (skSeed : Node) :
    ∀ (rem p : Nat) (T : TopTbl),
      let R := evalWithAnswerFn h (topLeafIdeal skSeed rem p T)
      (∀ q, p ≤ q → q < p + rem → R (256 + q) = wotsLeafF h skSeed L3 0#64 q) ∧
      (∀ i, (i < 256 + p ∨ 256 + p + rem ≤ i) → R i = T i) := by
  intro rem; induction rem with
  | zero => intro p T; simp only [topLeafIdeal, evalWithAnswerFn_pure]; exact ⟨fun q h1 h2 => by omega, fun _ _ => trivial⟩
  | succ rem ih =>
    intro p T
    simp only [topLeafIdeal, evalWithAnswerFn_bind]
    have hleaf := (evalWithAnswerFn_wotsLeafSignIdeal h skSeed L3 p 0#64 false (fun _ => 0) (fun h => by cases h)).1
    obtain ⟨h1, h2⟩ := ih (p + 1) (Function.update T (256 + p)
      (evalWithAnswerFn h (wotsLeafSignIdeal skSeed L3 p 0#64 false fun _ => 0)).1)
    refine ⟨fun q hq1 hq2 => ?_, fun i hi => ?_⟩
    · by_cases hqp : q = p
      · subst hqp
        rw [h2 (256 + q) (Or.inl (by omega)), Function.update_self, hleaf]
      · exact h1 q (by omega) (by omega)
    · rw [h2 i (by omega), Function.update_of_ne (by omega)]

private theorem eval_topNodeIdeal (h : Hash) (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 7) :
    ∀ (rem p : Nat) (T : TopTbl), p + rem ≤ 2 ^ (8 - k) →
      let R := evalWithAnswerFn h (topNodeIdeal k rem p T)
      (∀ q, p ≤ q → q < p + rem → R (2 ^ (8 - k) + q) =
        loNodeM (h (reqXmssNode 3 k q 0#64 (T (2 * (2 ^ (8 - k) + q))) (T (2 * (2 ^ (8 - k) + q) + 1))))) ∧
      (∀ i, (i < 2 ^ (8 - k) + p ∨ 2 ^ (8 - k) + p + rem ≤ i) → R i = T i) := by
  have hpos : 0 < 2 ^ (8 - k) := by positivity
  intro rem; induction rem with
  | zero => intro p T _; simp only [topNodeIdeal, evalWithAnswerFn_pure]; exact ⟨fun q h1 h2 => by omega, fun _ _ => trivial⟩
  | succ rem ih =>
    intro p T hle
    simp only [topNodeIdeal, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    set ans := h (reqXmssNode 3 k p 0#64 (T (2 * (2 ^ (8 - k) + p))) (T (2 * (2 ^ (8 - k) + p) + 1)))
    obtain ⟨h1, h2⟩ := ih (p + 1) (Function.update T (2 ^ (8 - k) + p) (loNodeM ans)) (by omega)
    refine ⟨fun q hq1 hq2 => ?_, fun i hi => ?_⟩
    · by_cases hqp : q = p
      · subst hqp
        rw [h2 (2 ^ (8 - k) + q) (Or.inl (by omega)), Function.update_self]
      · rw [h1 q (by omega) (by omega)]
        have hc1 : 2 * (2 ^ (8 - k) + q) ≠ 2 ^ (8 - k) + p := by omega
        have hc2 : 2 * (2 ^ (8 - k) + q) + 1 ≠ 2 ^ (8 - k) + p := by omega
        rw [Function.update_of_ne hc1, Function.update_of_ne hc2]
    · rw [h2 i (by omega), Function.update_of_ne (by omega)]

private theorem pow8_succ (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 7) : 2 ^ (8 - (k - 1)) = 2 * 2 ^ (8 - k) := by
  have : 8 - (k - 1) = (8 - k) + 1 := by omega
  rw [this, pow_succ]; ring

/-- After levels `1 .. k0 - 1` (and the leaves), every slot of level `k < k0` holds `xmssNodeMF`. -/
private theorem eval_topLevelIdeal (h : Hash) (skSeed : Node) :
    ∀ (rem k0 : Nat) (T : TopTbl), 1 ≤ k0 → k0 + rem = 8 →
      (∀ k p, k < k0 → p < 2 ^ (8 - k) → T (2 ^ (8 - k) + p) = xmssNodeMF h skSeed L3 0#64 k p) →
      let R := evalWithAnswerFn h (topLevelIdeal rem k0 T)
      ∀ k p, k ≤ 7 → p < 2 ^ (8 - k) → R (2 ^ (8 - k) + p) = xmssNodeMF h skSeed L3 0#64 k p := by
  intro rem; induction rem with
  | zero =>
    intro k0 T hk0 hsum hT
    simp only [topLevelIdeal, evalWithAnswerFn_pure]
    intro k p hk hp; exact hT k p (by omega) hp
  | succ rem ih =>
    intro k0 T hk0 hsum hT
    simp only [topLevelIdeal, evalWithAnswerFn_bind]
    have hk07 : k0 ≤ 7 := by omega
    obtain ⟨h1, h2⟩ := eval_topNodeIdeal h k0 hk0 hk07 (2 ^ (8 - k0)) 0 T (by omega)
    apply ih (k0 + 1) _ (by omega) (by omega)
    intro k p hk hp
    by_cases hkk : k = k0
    · subst hkk
      rw [h1 p (Nat.zero_le _) (by omega)]
      -- children are level `k - 1`, untouched by this level and correct by hypothesis
      cases k with
      | zero => omega
      | succ k' =>
        have hpw := pow8_succ (k' + 1) hk0 hk07
        simp only [Nat.add_sub_cancel] at hpw
        have hl := hT k' (2 * p) (by omega) (by rw [hpw]; omega)
        have hr := hT k' (2 * p + 1) (by omega) (by rw [hpw]; omega)
        rw [show 2 * (2 ^ (8 - (k' + 1)) + p) = 2 ^ (8 - k') + 2 * p by rw [hpw]; ring,
          show 2 ^ (8 - k') + 2 * p + 1 = 2 ^ (8 - k') + (2 * p + 1) by ring, hl, hr]
        rfl
    · have hlt : k < k0 := by omega
      rw [h2 (2 ^ (8 - k) + p) ?_]
      · exact hT k p hlt hp
      · -- level `k < k0` lies above level `k0` in the heap
        have hge : 2 ^ (8 - k0) + 2 ^ (8 - k0) ≤ 2 ^ (8 - k) := by
          have : 2 ^ (8 - k0) * 2 ≤ 2 ^ (8 - k) := by
            rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
        right; omega

/-- The table's value: slot `2^(8-k) + p` holds node `(k, p)` of the top tree. -/
theorem evalWithAnswerFn_topTblIdeal (h : Hash) (skSeed : Node) :
    ∀ k p, k ≤ 7 → p < 2 ^ (8 - k) →
      evalWithAnswerFn h (topTblIdeal skSeed) (2 ^ (8 - k) + p) = xmssNodeMF h skSeed L3 0#64 k p := by
  unfold topTblIdeal
  simp only [evalWithAnswerFn_bind]
  obtain ⟨hl1, _⟩ := eval_topLeafIdeal h skSeed 256 0 (fun _ => zeroNodeM)
  apply eval_topLevelIdeal h skSeed 7 1 _ (le_refl 1) rfl
  intro k p hk hp
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Nat.sub_zero, show (2 : Nat) ^ 8 = 256 from rfl] at hp ⊢
  rw [hl1 p (Nat.zero_le _) (by omega)]
  rfl

private theorem topLeafIdeal_bounded (skSeed : Node) :
    ∀ rem p T, AllQueriesBounded (topLeafIdeal skSeed rem p T) := by
  intro rem; induction rem with
  | zero => intro _ _; exact trivial
  | succ rem ih =>
    intro p T; unfold topLeafIdeal
    exact allQueriesBounded_bind (wotsLeafSignIdeal_bounded ..) fun _ => ih _ _

private theorem topNodeIdeal_bounded (k : Nat) :
    ∀ rem p T, AllQueriesBounded (topNodeIdeal k rem p T) := by
  intro rem; induction rem with
  | zero => intro _ _; exact trivial
  | succ rem ih =>
    intro p T; unfold topNodeIdeal
    exact allQueriesBounded_bind ⟨by simp [reqXmssNode, qBlock1], fun _ => trivial⟩ fun _ => ih _ _

private theorem topLevelIdeal_bounded :
    ∀ rem k T, AllQueriesBounded (topLevelIdeal rem k T) := by
  intro rem; induction rem with
  | zero => intro _ _; exact trivial
  | succ rem ih =>
    intro k T; unfold topLevelIdeal
    exact allQueriesBounded_bind (topNodeIdeal_bounded ..) fun _ => ih _ _

theorem topTblIdeal_bounded (skSeed : Node) : AllQueriesBounded (topTblIdeal skSeed) :=
  allQueriesBounded_bind (topLeafIdeal_bounded ..) fun _ => topLevelIdeal_bounded ..

/-! ### Section 2: The machine routine `topb` (`SG_PC_topb`, 56 insns) -/

private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

/-- Slots `a ≤ i < b` of the table hold `T i`. -/
def TblRange (s : MachineState) (T : TopTbl) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → TblSlot s i (T i)

theorem TblRange.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {T : TopTbl} {a b : Nat}
    (h : TblRange s T a b) (hm : MemEqOutside ranges s t) (hb : b ≤ 512)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ ADDR_TBL.toNat + 32 * a ∨ ADDR_TBL.toNat + 32 * b ≤ rng.1) :
    TblRange t T a b := by
  intro i hi1 hi2
  have hget : ∀ off : Nat, off < 32 → t.getMem (ADDR_TBL + BitVec.ofNat 64 (32 * i + off)) =
      s.getMem (ADDR_TBL + BitVec.ofNat 64 (32 * i + off)) := fun off hoff =>
    hm _ (fun rng hrng => by
      have hto : (ADDR_TBL + BitVec.ofNat 64 (32 * i + off)).toNat = 0x100000 + 32 * i + off := by
        simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; rcases hr rng hrng with h12 | h12 <;> simp only [ADDR_TBL, BitVec.toNat_ofNat] at h12 <;> omega)
  have h0 := h i hi1 hi2
  exact ⟨by simpa using (hget 0 (by decide)).trans (by simpa using h0.1),
    (hget 8 (by decide)).trans h0.2.1, (hget 16 (by decide)).trans h0.2.2⟩

private def topbBlkProl : List (BitVec 32) := SG_CODE_topb.take 5
private def topbBlkL1 : List (BitVec 32) := (SG_CODE_topb.drop 5).take 4
private def topbBlkL2 : List (BitVec 32) := (SG_CODE_topb.drop 10).take 8
private def topbBlkL3 : List (BitVec 32) := (SG_CODE_topb.drop 18).take 1
private def topbBlkK : List (BitVec 32) := (SG_CODE_topb.drop 19).take 5
private def topbBlkN1 : List (BitVec 32) := (SG_CODE_topb.drop 24).take 15
private def topbBlkN2 : List (BitVec 32) := (SG_CODE_topb.drop 41).take 8
private def topbBlkKN : List (BitVec 32) := (SG_CODE_topb.drop 49).take 3
private def topbBlkEp : List (BitVec 32) := (SG_CODE_topb.drop 52).take 3

shrincs_block topbSymProl := symRun {} topbBlkProl 0x1000#64 8
shrincs_block topbSymL1 := symRun {} topbBlkL1 0x1000#64 6
shrincs_block topbSymL2 := symRun {} topbBlkL2 0x1000#64 10
shrincs_block topbSymL3 := symRun {} topbBlkL3 0x1000#64 3
shrincs_block topbSymK := symRun {} topbBlkK 0x1000#64 8
shrincs_block topbSymN1 := symRun {} topbBlkN1 0x1000#64 18
shrincs_block topbSymN2 := symRun {} topbBlkN2 0x1000#64 10
shrincs_block topbSymKN := symRun {} topbBlkKN 0x1000#64 5
shrincs_block topbSymEp := symRun {} topbBlkEp 0x1000#64 5

private theorem topbIndepProl : allPcIndep topbBlkProl = true := by decide
private theorem topbIndepL1 : allPcIndep topbBlkL1 = true := by decide
private theorem topbIndepL2 : allPcIndep topbBlkL2 = true := by decide
private theorem topbIndepL3 : allPcIndep topbBlkL3 = true := by decide
private theorem topbIndepK : allPcIndep topbBlkK = true := by decide
private theorem topbIndepN1 : allPcIndep topbBlkN1 = true := by decide
private theorem topbIndepN2 : allPcIndep topbBlkN2 = true := by decide
private theorem topbIndepKN : allPcIndep topbBlkKN = true := by decide
private theorem topbIndepEp : allPcIndep topbBlkEp = true := by decide
private theorem topbMemNilL1 : topbSymL1.res.st.mem = [] := rfl
private theorem topbMemNilL3 : topbSymL3.res.st.mem = [] := rfl
private theorem topbMemNilK : topbSymK.res.st.mem = [] := rfl
private theorem topbMemNilN1 : topbSymN1.res.st.mem = [] := rfl
private theorem topbMemNilKN : topbSymKN.res.st.mem = [] := rfl
private theorem topbMemNilEp : topbSymEp.res.st.mem = [] := rfl

private theorem topbSub (k n : Nat) (blk : List (BitVec 32))
    (h : blk = (SG_CODE_topb.drop k).take n) (hle : k + n ≤ 56) :
    CodeAt signImage (SG_PC_topb + BitVec.ofNat 64 (4 * k)) blk := by
  rw [h]; exact CodeAt.sub codeAt_SG_topb k n hle

theorem wotsLeafSteps_L3 : wotsLeafSteps L3 = 38530 := by decide
theorem wotsLeafCycles_L3 : wotsLeafCycles L3 = 231580 := by decide
theorem wotsLeafBlocks_L3 : wotsLeafBlocks L3 = 1386 := by decide
theorem wotsLeafCalls_L3 : wotsLeafCalls L3 = 1381 := by decide

/-- Per-leaf bounds: `[5..8]` + `jal` + `wots_leaf_sign` + `[10..17]`. -/
abbrev TOPB_LEAF_STEPS : Nat := 38543
abbrev TOPB_LEAF_CYCLES : Nat := 231593
abbrev TOPB_MAX_STEPS : Nat := 9882060
abbrev TOPB_MAX_CYCLES : Nat := 59337912

def topbLeafClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def topbNodeClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28]
def topbLevelClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x20, .x28]
def topbClob : List Reg :=
  [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20,
   .x28, .x29, .x30, .x31]

def topbLeafRanges : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat), tblRange]
def topbMemRanges : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (WL_SP_FRAME.toNat, DATA_BASE.toNat), tblRange]

private theorem w0Top_rv64 (k p : Nat) (hk : k < 16) (hp : p < 4096) :
    (0x320#64 ||| (BitVec.ofNat 64 k <<< 12)) ||| (BitVec.ofNat 64 p <<< 16) = w0XmssNode 3 k p := by
  have h1 : (0x320#64 : Word) ||| (BitVec.ofNat 64 k <<< 12) = BitVec.ofNat 64 (800 + k * 2 ^ 12) :=
    bv_or_shift_eq_add (a := 800) (by decide) (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (800 + k * 2 ^ 12) ||| (BitVec.ofNat 64 p <<< 16) =
      BitVec.ofNat 64 (800 + k * 2 ^ 12 + p * 2 ^ 16) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  rw [h1, h2]
  unfold w0XmssNode
  congr 1
  omega

private theorem tbl_slot_ne (i j o1 o2 : Nat) (hi : i < 512) (hj : j < 512) (ho1 : o1 < 32) (ho2 : o2 < 32)
    (hne : 32 * i + o1 ≠ 32 * j + o2) :
    ADDR_TBL + BitVec.ofNat 64 (32 * i + o1) ≠ ADDR_TBL + BitVec.ofNat 64 (32 * j + o2) := by
  intro h; have hto := congrArg BitVec.toNat h
  simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega

/-- The leaf loop `tbl1` (`[5..17]`): leaves `p .. 255` into slots `256 + p ..`. -/
private theorem topb_leaf_loop (skSeed : Node) :
    ∀ (rem p : Nat), p + rem = 256 → 0 < rem → ∀ (T : TopTbl) (s : MachineState),
      s.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 5) →
      s.getReg .x2 = HS_SP_FRAME →
      s.getReg .x8 = BitVec.ofNat 64 p →
      s.getReg .x9 = ADDR_TBL →
      s.getReg .x18 = BitVec.ofNat 64 256 →
      SkSeedInMem s skSeed → RodataAt s →
      TblRange s T 256 (256 + p) →
      SimRun signImage s (topLeafIdeal skSeed rem p T) (rem * TOPB_LEAF_STEPS)
        (fun t T' c =>
          t.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 18) ∧
          t.getReg .x2 = HS_SP_FRAME ∧ t.getReg .x9 = ADDR_TBL ∧
          TblRange t T' 256 512 ∧
          RegsPreserved topbLeafClob s t ∧
          MemEqOutside topbLeafRanges s t ∧
          c.steps ≤ rem * TOPB_LEAF_STEPS ∧ c.cycles ≤ rem * TOPB_LEAF_CYCLES ∧
          c.blocks = rem * 1386 ∧ c.calls = rem * 1381) := by
  intro rem
  induction rem with
  | zero => intro p _ h0; omega
  | succ rem ih =>
    intro p hsum _ T s hpc hsp h8 h9 h18 hsk hro htbl
    have hp256 : p < 256 := by omega
    -- `[5..8]`: `a0..a3 = (3, p, 0, 0)`
    have hst1 := symRun_reloc topbSymL1 topbIndepL1 (topbSub 5 4 topbBlkL1 rfl (by decide)) s hpc
      (by simp [Result.obligs, topbSymL1.res, Oblig.all])
    set s1 := topbSymL1.res.st.toState s (topbSymL1.res.pc.eval s + ((SG_PC_topb + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 9) := by
      rw [hs1, SymState.toState_pc]; simp only [topbSymL1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil topbMemNilL1 s _
    -- `[9]`: `jal wots_leaf_sign`
    have hfj : fetch signImage s1 = some (.base (.JAL .x1 (-1604#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_topb 9 0x9bdff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s1j := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-1604#21)) with hs1j
    have hs1j_pc : s1j.pc = SG_WL_BASE := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hwl := wotsLeafSign_spec skSeed L3 p (by omega) 0#64 (by decide) false (fun _ => 0) (fun h => by cases h) s1j hs1j_pc
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hreg1 .x2 (by decide), hsp])
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymL1.res, RegFile.get, E.eval]; try rfl)
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymL1.res, RegFile.get, E.eval, h8])
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymL1.res, RegFile.get, E.eval])
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymL1.res, RegFile.get, E.eval]; try rfl)
      ⟨by rw [hs1j, jal_getMem, hmem1]; exact hsk.1, by rw [hs1j, jal_getMem, hmem1]; exact hsk.2⟩
      (hro.of_getMem_eq fun a _ => by rw [hs1j, jal_getMem, hmem1])
      (fun h => by cases h)
    rw [show topLeafIdeal skSeed (rem + 1) p T =
        (wotsLeafSignIdeal skSeed L3 p 0#64 false (fun _ => 0) >>= fun res =>
          topLeafIdeal skSeed rem (p + 1) (Function.update T (256 + p) res.1)) from rfl]
    refine (SimRun.bind_flat (SimRun.steps_then (hst1.trans hstJ) hwl) (m₂ := 8 + rem * TOPB_LEAF_STEPS)
      (fun s2 res c1 hP1 _ => ?_)).conseq
      (by simp only [topbSymL1.res, wotsLeafSteps_L3, TOPB_LEAF_STEPS]; omega) (fun _ _ _ h _ => h)
    obtain ⟨c1', ⟨hs2_pc, hs2_sp, hs2_10, hs2_11, hs2_12, _, hreg2, hmem2, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩ := hP1
    have hs2_pc' : s2.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 10) := by
      rw [hs2_pc, hs1j, jal_getReg_x1, hs1_pc]; decide
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 p := by
      rw [hreg2 .x8 (by decide), hs1j, jal_getReg_ne _ _ _ (by decide), hreg1 .x8 (by decide), h8]
    have hs2_9 : s2.getReg .x9 = ADDR_TBL := by
      rw [hreg2 .x9 (by decide), hs1j, jal_getReg_ne _ _ _ (by decide), hreg1 .x9 (by decide), h9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 256 := by
      rw [hreg2 .x18 (by decide), hs1j, jal_getReg_ne _ _ _ (by decide), hreg1 .x18 (by decide), h18]
    have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have ha0 : ((BitVec.ofNat 64 p + BitVec.ofNat 64 256) <<< 5) + ADDR_TBL = ADDR_TBL + BitVec.ofNat 64 (32 * (256 + p)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have ha8 : ADDR_TBL + BitVec.ofNat 64 (32 * (256 + p)) + 8#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (256 + p) + 8) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have ha16 : ADDR_TBL + BitVec.ofNat 64 (32 * (256 + p)) + 16#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (256 + p) + 16) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    -- `[10..17]`: store the leaf into slot `256 + p`, `s0 += 1`, `bltu s0, s2`
    have hst3 := symRun_reloc topbSymL2 topbIndepL2 (topbSub 10 8 topbBlkL2 rfl (by decide)) s2 hs2_pc'
      (by simp only [Result.obligs, topbSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs2_8, hs2_9, hs2_18, hsh5, ha0, ha8, ha16, BitVec.add_zero]
          refine ⟨?_, ?_, ?_⟩ <;>
            (apply accessValid_of_nat <;> (simp only [ADDR_TBL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s3 := topbSymL2.res.st.toState s2 (topbSymL2.res.pc.eval s2 + ((SG_PC_topb + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hs3
    have hreg3 : RegsPreserved [.x5, .x8] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmem3 : MemEqOutside [(ADDR_TBL.toNat + 32 * (256 + p), ADDR_TBL.toNat + 32 * (256 + p + 1))] s2 s3 := by
      rw [hs3]; apply SymState.memEqOutside s2 _
      intro kv hkv a ha; have h0 := ha (ADDR_TBL.toNat + 32 * (256 + p), ADDR_TBL.toNat + 32 * (256 + p + 1)) (by simp)
      simp only [topbSymL2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs2_8, hs2_9, hs2_18, hsh5, ha0, ha8, ha16, BitVec.add_zero] at heq
         have hto := congrArg BitVec.toNat heq; simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega)
    have hslot3 : TblSlot s3 (256 + p) res.1 := by
      have hne08 := tbl_slot_ne (256 + p) (256 + p) 0 8 (by omega) (by omega) (by decide) (by decide) (by omega)
      have hne016 := tbl_slot_ne (256 + p) (256 + p) 0 16 (by omega) (by omega) (by decide) (by decide) (by omega)
      have hne816 := tbl_slot_ne (256 + p) (256 + p) 8 16 (by omega) (by omega) (by decide) (by decide) (by omega)
      simp only [Nat.add_zero] at hne08 hne016
      refine ⟨?_, ?_, ?_⟩
      · rw [hs3, SymState.toState_getMem]
        simp only [topbSymL2.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_8, hs2_9, hs2_18, hsh5, ha0, ha8, ha16,
          BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, hs2_10]
      · rw [hs3, SymState.toState_getMem]
        simp only [topbSymL2.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_8, hs2_9, hs2_18, hsh5, ha0, ha8, ha16,
          BitVec.add_zero, if_neg hne816, ↓reduceIte, hs2_11]
      · rw [hs3, SymState.toState_getMem]
        simp only [topbSymL2.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_8, hs2_9, hs2_18, hsh5, ha0, ha8, ha16,
          BitVec.add_zero, ↓reduceIte, hs2_12]
    set T1 := Function.update T (256 + p) res.1 with hT1
    have hmem13 : MemEqOutside topbLeafRanges s s3 := fun a ha => by
      have hT := ha tblRange (by simp [topbLeafRanges])
      rw [hmem3 a (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng
            simp only [tblRange, ADDR_TBL, BitVec.toNat_ofNat] at hT ⊢; omega),
        hmem2 a (fun rng hrng => by
            unfold wotsLeafSignMemRanges at hrng
            simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> exact ha _ (by simp [topbLeafRanges])),
        hs1j, jal_getMem, hmem1]
    have htbl2 : TblRange s2 T 256 (256 + p) :=
      htbl.of_memEqOutside (ranges := wotsLeafSignMemRanges L3 false)
        (fun a ha => (hmem2 a ha).trans (by rw [hs1j, jal_getMem, hmem1])) (by omega) (fun rng hrng => by
          unfold wotsLeafSignMemRanges at hrng
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl
          · left; simp only [ADDR_TBL, BitVec.toNat_ofNat]; omega
          · left; simp only [ADDR_TBL, BitVec.toNat_ofNat]; omega
          · right; simp only [ADDR_TBL, WL_SP_FRAME, BitVec.toNat_ofNat]; omega)
    have htbl3' : TblRange s3 T 256 (256 + p) := htbl2.of_memEqOutside hmem3 (by omega) (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_TBL, BitVec.toNat_ofNat]; omega)
    have htbl3 : TblRange s3 T1 256 (256 + (p + 1)) := by
      intro i hi1 hi2
      by_cases hip : i = 256 + p
      · subst hip; rw [hT1, Function.update_self]; exact hslot3
      · rw [hT1, Function.update_of_ne hip]
        exact htbl3' i hi1 (by omega)
    have hreg13 : RegsPreserved topbLeafClob s s3 := fun r hr => by
      rw [hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs1j, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)), hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hk1 : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := bv_ofNat_add p 1
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (p + 1) := by
      rw [hs3, SymState.toState_getReg]; simp only [topbSymL2.res, RegFile.get, E.eval, BinOp.eval, hs2_8, hk1]
    have hs3_2 : s3.getReg .x2 = HS_SP_FRAME := (hreg3 .x2 (by decide)).trans hs2_sp
    have hs3_9 : s3.getReg .x9 = ADDR_TBL := (hreg3 .x9 (by decide)).trans hs2_9
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 256 := (hreg3 .x18 (by decide)).trans hs2_18
    have eS := wotsLeafSteps_L3; have eC := wotsLeafCycles_L3; have eB := wotsLeafBlocks_L3; have eK := wotsLeafCalls_L3
    rcases Nat.eq_zero_or_pos rem with h0 | hpos
    · subst h0
      have hp255 : p = 255 := by omega
      have hult : BitVec.ult (BitVec.ofNat 64 (p + 1)) (BitVec.ofNat 64 256) = false := by subst hp255; decide
      have hs3_pc : s3.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 18) := by
        rw [hs3, SymState.toState_pc]
        simp only [topbSymL2.res, E.eval, BinOp.eval, CmpOp.eval, hs2_8, hs2_18, hk1, hult, Bool.false_eq_true, ↓reduceIte]; decide
      refine (SimRun.of_steps_val T1 hst3).conseq (by simp only [topbSymL2.res]; omega) ?_
      rintro t' T' c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨hs3_pc, hs3_2, hs3_9, fun i hi1 hi2 => htbl3 i hi1 (by omega), hreg13, hmem13, ?_, ?_, ?_, ?_⟩ <;>
        (rw [hc1_eq]; simp only [ExecCost.add, topbSymL1.res, topbSymL2.res, TOPB_LEAF_STEPS, TOPB_LEAF_CYCLES]; try omega)
    · have hult : BitVec.ult (BitVec.ofNat 64 (p + 1)) (BitVec.ofNat 64 256) = true := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp only [decide_eq_true_eq]; omega
      have hs3_pc : s3.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 5) := by
        rw [hs3, SymState.toState_pc]
        simp only [topbSymL2.res, E.eval, BinOp.eval, CmpOp.eval, hs2_8, hs2_18, hk1, hult, ↓reduceIte]; decide
      have hsk3 : SkSeedInMem s3 skSeed := hsk.of_memEqOutside hmem13 (fun rng hrng => by
        simp only [topbLeafRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl <;> decide)
      have hro3 : RodataAt s3 := hro.of_memEqOutside hmem13 (fun rng hrng => by
        simp only [topbLeafRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl <;> decide)
      refine (SimRun.steps_then hst3 (ih (p + 1) (by omega) hpos T1 s3 hs3_pc hs3_2 hs3_8 hs3_9 hs3_18 hsk3 hro3 htbl3)).conseq
        (by simp only [topbSymL2.res, TOPB_LEAF_STEPS]; omega) ?_
      rintro t' T' c2 ⟨c2', ⟨ht_pc, ht_sp, ht_9, ht_tbl, ht_reg, ht_mem, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ _
      simp only [TOPB_LEAF_STEPS, TOPB_LEAF_CYCLES] at hc2_st hc2_cyc
      refine ⟨ht_pc, ht_sp, ht_9, ht_tbl, fun r hr => (ht_reg r hr).trans (hreg13 r hr),
        fun a ha => (ht_mem a ha).trans (hmem13 a ha), ?_, ?_, ?_, ?_⟩ <;>
        (rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, topbSymL1.res, topbSymL2.res, TOPB_LEAF_STEPS, TOPB_LEAF_CYCLES]; try omega)

/-- One level `k` of the merge loop `tbp` (`[24..48]`): nodes `p .. P - 1` into slots `P + p ..`. -/
private theorem topb_node_loop (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (P : Nat) (hP : P = 2 ^ (8 - k)) :
    ∀ (rem p : Nat), p + rem = P → 0 < rem → ∀ (T : TopTbl) (s : MachineState),
      s.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 24) →
      s.getReg .x8 = BitVec.ofNat 64 p →
      s.getReg .x9 = ADDR_TBL →
      s.getReg .x19 = BitVec.ofNat 64 k →
      s.getReg .x20 = BitVec.ofNat 64 P →
      TblRange s T (2 * P) 512 →
      TblRange s T P (P + p) →
      SimRun signImage s (topNodeIdeal k rem p T) (59 * rem)
        (fun t T' c =>
          t.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 49) ∧
          t.getReg .x9 = ADDR_TBL ∧ t.getReg .x19 = BitVec.ofNat 64 k ∧
          TblRange t T' P 512 ∧
          RegsPreserved topbNodeClob s t ∧
          MemEqOutside [(0x1000, 0x1060), tblRange] s t ∧
          c.steps = 59 * rem ∧ c.cycles = 197 * rem ∧ c.blocks = rem ∧ c.calls = rem) := by
  have hPb : 2 ≤ P ∧ P ≤ 128 := by
    subst hP; constructor
    · calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (8 - k) := Nat.pow_le_pow_right (by decide) (by omega)
    · calc 2 ^ (8 - k) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 128 := rfl
  intro rem
  induction rem with
  | zero => intro p _ h0; omega
  | succ rem ih =>
    intro p hsum _ T s hpc h8 h9 h19 h20 htblHi htblLo
    have hpP : p < P := by omega
    rw [show topNodeIdeal k (rem + 1) p T =
        (qQuery (reqXmssNode 3 k p 0#64 (T (2 * (P + p))) (T (2 * (P + p) + 1))) >>= fun ans =>
          topNodeIdeal k rem (p + 1) (Function.update T (P + p) (loNodeM ans))) by rw [hP]; rfl]
    have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have hc0 : ((BitVec.ofNat 64 P + BitVec.ofNat 64 p) <<< 6) + ADDR_TBL = ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p))) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hc8 : ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p))) + 8#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p)) + 8) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hc16 : ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p))) + 16#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p)) + 16) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hc32 : ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p))) + 32#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p) + 1)) := by
      rw [BitVec.add_assoc, bv_ofNat_add, show 32 * (2 * (P + p)) + 32 = 32 * (2 * (P + p) + 1) by ring]
    have hc40 : ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p))) + 40#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p) + 1) + 8) := by
      rw [BitVec.add_assoc, bv_ofNat_add, show 32 * (2 * (P + p)) + 40 = 32 * (2 * (P + p) + 1) + 8 by ring]
    have hc48 : ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p))) + 48#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (2 * (P + p) + 1) + 16) := by
      rw [BitVec.add_assoc, bv_ofNat_add, show 32 * (2 * (P + p)) + 48 = 32 * (2 * (P + p) + 1) + 16 by ring]
    obtain ⟨hL0, hL8, hL16⟩ := htblHi (2 * (P + p)) (by omega) (by omega)
    obtain ⟨hR0, hR8, hR16⟩ := htblHi (2 * (P + p) + 1) (by omega) (by omega)
    -- `[24..38]`: load both children, `a0 = w0XmssNode 3 k p`, `a1 = 0`
    have hstN1 := symRun_reloc topbSymN1 topbIndepN1 (topbSub 24 15 topbBlkN1 rfl (by decide)) s hpc
      (by simp only [Result.obligs, topbSymN1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            h8, h9, h20, hsh6, hc0, hc8, hc16, hc32, hc40, hc48, BitVec.add_zero]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (apply accessValid_of_nat <;> (simp only [ADDR_TBL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s1 := topbSymN1.res.st.toState s (topbSymN1.res.pc.eval s + ((SG_PC_topb + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 39) := by
      rw [hs1, SymState.toState_pc]; simp only [topbSymN1.res, E.eval]; decide
    have hregN1 : RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28] s s1 :=
      SymState.regsPreserved (by decide) s _
    have hmemN1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil topbMemNilN1 s _
    have hfj1 : fetch signImage s1 = some (.base (.JAL .x1 (-5712#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_topb 39 0x9b1fe0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ1 := Steps.of_jal_ra hfj1
    set s1j := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-5712#21)) with hs1j
    have hhm := hashMergeM_spec codeAt_SG_hash_merge_m s1j (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (w0XmssNode 3 k p) 0#64 (T (2 * (P + p))) (T (2 * (P + p) + 1))
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymN1.res, RegFile.get, E.eval, BinOp.eval, h8, h19, hsh12, hsh16]
          exact w0Top_rv64 k p (by omega) (by omega))
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymN1.res, RegFile.get, E.eval])
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymN1.res, RegFile.get, E.eval, BinOp.eval, h8, h9, h20, hsh6, hc0, hL0])
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymN1.res, RegFile.get, E.eval, BinOp.eval, h8, h9, h20, hsh6, hc0, hc8, hL8])
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymN1.res, RegFile.get, E.eval, BinOp.eval, h8, h9, h20, hsh6, hc0, hc16, hL16])
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymN1.res, RegFile.get, E.eval, BinOp.eval, h8, h9, h20, hsh6, hc0, hc32, hR0])
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymN1.res, RegFile.get, E.eval, BinOp.eval, h8, h9, h20, hsh6, hc0, hc40, hR8])
      (by rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [topbSymN1.res, RegFile.get, E.eval, BinOp.eval, h8, h9, h20, hsh6, hc0, hc48, hR16])
    refine (SimRun.bind_flat (SimRun.steps_then (hstN1.trans hstJ1) hhm) (m₂ := 23 + 59 * rem)
      (fun s2 ans c1 hP1 _ => ?_)).conseq (by simp only [topbSymN1.res]; omega) (fun _ _ _ h _ => h)
    obtain ⟨c1', ⟨hs2_pc, hm0, hm8, hm16, hm24, hreg2, hmem2, rfl⟩, _, hc1_eq⟩ := hP1
    have hs2_pc' : s2.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 40) := by
      rw [hs2_pc, hs1j, jal_getReg_x1, hs1_pc]; decide
    have hfj2 : fetch signImage s2 = some (.base (.JAL .x1 (-5836#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_topb 40 0x935fe0ef#32 rfl s2 hs2_pc']; rfl
    have hstJ2 := Steps.of_jal_ra hfj2
    set s2j := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 (-5836#21)) with hs2j
    obtain ⟨s3, hstH, hs3_pc, hs3_10, hs3_11, hs3_12, hregH, hmemH⟩ :=
      houtNodeM_spec codeAt_SG_hout_nodem s2j (by change s2.pc + _ = _; rw [hs2_pc']; decide) ans
        (by rw [hs2j, jal_getMem]; exact hm0) (by rw [hs2j, jal_getMem]; exact hm8)
        (by rw [hs2j, jal_getMem]; exact hm16) (by rw [hs2j, jal_getMem]; exact hm24)
    have hs3_pc' : s3.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 41) := by
      rw [hs3_pc, hs2j, jal_getReg_x1, hs2_pc']; decide
    have hreg03 : ∀ r : Reg, r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28] →
        s3.getReg r = s.getReg r := fun r hr => by
      rw [hregH r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2j, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
        hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs1j, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
        hregN1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 p := (hreg03 .x8 (by decide)).trans h8
    have hs3_9 : s3.getReg .x9 = ADDR_TBL := (hreg03 .x9 (by decide)).trans h9
    have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 k := (hreg03 .x19 (by decide)).trans h19
    have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 P := (hreg03 .x20 (by decide)).trans h20
    have hmem03 : MemEqOutside [(0x1000, 0x1060)] s s3 := fun a ha => by
      rw [hmemH a, hs2j, jal_getMem, hmem2 a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact ha _ (by simp)),
        hs1j, jal_getMem, hmemN1 a]
    -- `[41..48]`: store the node into slot `P + p`, `s0 += 1`, `bltu s0, s4`
    have hn0 : ((BitVec.ofNat 64 P + BitVec.ofNat 64 p) <<< 5) + ADDR_TBL = ADDR_TBL + BitVec.ofNat 64 (32 * (P + p)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hn8 : ADDR_TBL + BitVec.ofNat 64 (32 * (P + p)) + 8#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (P + p) + 8) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hn16 : ADDR_TBL + BitVec.ofNat 64 (32 * (P + p)) + 16#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (P + p) + 16) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hstN2 := symRun_reloc topbSymN2 topbIndepN2 (topbSub 41 8 topbBlkN2 rfl (by decide)) s3 hs3_pc'
      (by simp only [Result.obligs, topbSymN2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs3_8, hs3_9, hs3_20, hsh5, hn0, hn8, hn16, BitVec.add_zero]
          refine ⟨?_, ?_, ?_⟩ <;>
            (apply accessValid_of_nat <;> (simp only [ADDR_TBL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s4 := topbSymN2.res.st.toState s3 (topbSymN2.res.pc.eval s3 + ((SG_PC_topb + BitVec.ofNat 64 (4 * 41)) - 0x1000#64)) with hs4
    have hreg4 : RegsPreserved [.x6, .x8] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmem4 : MemEqOutside [(ADDR_TBL.toNat + 32 * (P + p), ADDR_TBL.toNat + 32 * (P + p + 1))] s3 s4 := by
      rw [hs4]; apply SymState.memEqOutside s3 _
      intro kv hkv a ha; have h0 := ha (ADDR_TBL.toNat + 32 * (P + p), ADDR_TBL.toNat + 32 * (P + p + 1)) (by simp)
      simp only [topbSymN2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs3_8, hs3_9, hs3_20, hsh5, hn0, hn8, hn16, BitVec.add_zero] at heq
         have hto := congrArg BitVec.toNat heq; simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega)
    have hslot4 : TblSlot s4 (P + p) (loNodeM ans) := by
      have hne08 := tbl_slot_ne (P + p) (P + p) 0 8 (by omega) (by omega) (by decide) (by decide) (by omega)
      have hne016 := tbl_slot_ne (P + p) (P + p) 0 16 (by omega) (by omega) (by decide) (by decide) (by omega)
      have hne816 := tbl_slot_ne (P + p) (P + p) 8 16 (by omega) (by omega) (by decide) (by decide) (by omega)
      simp only [Nat.add_zero] at hne08 hne016
      refine ⟨?_, ?_, ?_⟩
      · rw [hs4, SymState.toState_getMem]
        simp only [topbSymN2.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3_8, hs3_9, hs3_20, hsh5, hn0, hn8, hn16,
          BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, hs3_10]
      · rw [hs4, SymState.toState_getMem]
        simp only [topbSymN2.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3_8, hs3_9, hs3_20, hsh5, hn0, hn8, hn16,
          BitVec.add_zero, if_neg hne816, ↓reduceIte, hs3_11]
      · rw [hs4, SymState.toState_getMem]
        simp only [topbSymN2.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3_8, hs3_9, hs3_20, hsh5, hn0, hn8, hn16,
          BitVec.add_zero, ↓reduceIte, hs3_12]
    set T1 := Function.update T (P + p) (loNodeM ans) with hT1
    have hmem04 : MemEqOutside [(0x1000, 0x1060), tblRange] s s4 := fun a ha => by
      have hT := ha tblRange (by simp)
      rw [hmem4 a (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng
            simp only [tblRange, ADDR_TBL, BitVec.toNat_ofNat] at hT ⊢; omega),
        hmem03 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact ha _ (by simp))]
    have hdisj : ∀ (a b : Nat), b ≤ P + p ∨ P + p + 1 ≤ a →
        ∀ rng ∈ [(ADDR_TBL.toNat + 32 * (P + p), ADDR_TBL.toNat + 32 * (P + p + 1))],
          rng.2 ≤ ADDR_TBL.toNat + 32 * a ∨ ADDR_TBL.toNat + 32 * b ≤ rng.1 := by
      intro a b hab rng hrng
      simp only [List.mem_singleton] at hrng; subst hrng
      simp only [ADDR_TBL, BitVec.toNat_ofNat]; omega
    have hHi4 : TblRange s4 T (2 * P) 512 := by
      have h3 : TblRange s3 T (2 * P) 512 := htblHi.of_memEqOutside hmem03 le_rfl (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_TBL, BitVec.toNat_ofNat]; omega)
      exact h3.of_memEqOutside hmem4 le_rfl (hdisj _ _ (Or.inr (by omega)))
    have hLo4 : TblRange s4 T P (P + p) := by
      have h3 : TblRange s3 T P (P + p) := htblLo.of_memEqOutside hmem03 (by omega) (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_TBL, BitVec.toNat_ofNat]; omega)
      exact h3.of_memEqOutside hmem4 (by omega) (hdisj _ _ (Or.inl le_rfl))
    have hHi4' : TblRange s4 T1 (2 * P) 512 := fun i hi1 hi2 => by
      rw [hT1, Function.update_of_ne (by omega)]; exact hHi4 i hi1 hi2
    have hLo4' : TblRange s4 T1 P (P + (p + 1)) := fun i hi1 hi2 => by
      by_cases hip : i = P + p
      · subst hip; rw [hT1, Function.update_self]; exact hslot4
      · rw [hT1, Function.update_of_ne hip]; exact hLo4 i hi1 (by omega)
    have hreg04 : RegsPreserved topbNodeClob s s4 := fun r hr => by
      rw [hreg4 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg03 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hk1 : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := bv_ofNat_add p 1
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (p + 1) := by
      rw [hs4, SymState.toState_getReg]; simp only [topbSymN2.res, RegFile.get, E.eval, BinOp.eval, hs3_8, hk1]
    have hs4_9 : s4.getReg .x9 = ADDR_TBL := (hreg4 .x9 (by decide)).trans hs3_9
    have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 k := (hreg4 .x19 (by decide)).trans hs3_19
    have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 P := (hreg4 .x20 (by decide)).trans hs3_20
    have hstT := hstJ2.trans (hstH.trans hstN2)
    rcases Nat.eq_zero_or_pos rem with h0 | hpos
    · subst h0
      have hult : BitVec.ult (BitVec.ofNat 64 (p + 1)) (BitVec.ofNat 64 P) = false := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp only [decide_eq_false_iff_not]; omega
      have hs4_pc : s4.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 49) := by
        rw [hs4, SymState.toState_pc]
        simp only [topbSymN2.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8, hs3_20, hk1, hult, Bool.false_eq_true, ↓reduceIte]; decide
      refine (SimRun.of_steps_val T1 hstT).conseq (by simp only [topbSymN2.res]; omega) ?_
      rintro t' T' c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨hs4_pc, hs4_9, hs4_19, fun i hi1 hi2 => ?_, hreg04, hmem04, ?_, ?_, ?_, ?_⟩
      · by_cases hlo : i < 2 * P
        · exact hLo4' i hi1 (by omega)
        · exact hHi4' i (by omega) hi2
      all_goals (rw [hc1_eq]; simp only [ExecCost.add, topbSymN1.res, topbSymN2.res, ORACLE_QUERY_RISCV_CYCLES]; try omega)
    · have hult : BitVec.ult (BitVec.ofNat 64 (p + 1)) (BitVec.ofNat 64 P) = true := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp only [decide_eq_true_eq]; omega
      have hs4_pc : s4.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 24) := by
        rw [hs4, SymState.toState_pc]
        simp only [topbSymN2.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8, hs3_20, hk1, hult, ↓reduceIte]; decide
      refine (SimRun.steps_then hstT (ih (p + 1) (by omega) hpos T1 s4 hs4_pc hs4_8 hs4_9 hs4_19 hs4_20 hHi4' hLo4')).conseq
        (by simp only [topbSymN2.res]; omega) ?_
      rintro t' T' c2 ⟨c2', ⟨ht_pc, ht_9, ht_19, ht_tbl, ht_reg, ht_mem, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ _
      refine ⟨ht_pc, ht_9, ht_19, ht_tbl, fun r hr => (ht_reg r hr).trans (hreg04 r hr),
        fun a ha => (ht_mem a ha).trans (hmem04 a ha), ?_, ?_, ?_, ?_⟩ <;>
        (rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, topbSymN1.res, topbSymN2.res, ORACLE_QUERY_RISCV_CYCLES]; try omega)

private theorem pow8_two (k : Nat) (hk : k < 8) : 2 ^ (8 - k) = 2 * 2 ^ (8 - (k + 1)) := by
  rw [show 8 - k = (8 - (k + 1)) + 1 by omega, pow_succ]; ring

/-- The level loop `tbk` (`[19..51]`): levels `k0 .. 7`. -/
private theorem topb_level_loop :
    ∀ (rem k0 Q : Nat), 1 ≤ k0 → k0 + rem = 8 → 0 < rem → Q = 2 ^ (8 - k0) → ∀ (T : TopTbl) (s : MachineState),
      s.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 19) →
      s.getReg .x9 = ADDR_TBL →
      s.getReg .x19 = BitVec.ofNat 64 k0 →
      TblRange s T (2 * Q) 512 →
      SimRun signImage s (topLevelIdeal rem k0 T) (8 * rem + 59 * (2 * Q - 2))
        (fun t T' c =>
          t.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 52) ∧
          TblRange t T' 2 512 ∧
          RegsPreserved topbLevelClob s t ∧
          MemEqOutside [(0x1000, 0x1060), tblRange] s t ∧
          c.steps ≤ 8 * rem + 59 * (2 * Q - 2) ∧ c.cycles ≤ 8 * rem + 197 * (2 * Q - 2) ∧
          c.blocks = 2 * Q - 2 ∧ c.calls = 2 * Q - 2) := by
  intro rem
  induction rem with
  | zero => intro k0 _ _ _ h0; omega
  | succ rem ih =>
    intro k0 Q hk0 hsum _ hQ T s hpc h9 h19 htbl
    have hk7 : k0 ≤ 7 := by omega
    have hQb : 2 ≤ Q ∧ Q ≤ 128 := by
      subst hQ; constructor
      · calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (8 - k0) := Nat.pow_le_pow_right (by decide) (by omega)
      · calc 2 ^ (8 - k0) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 128 := rfl
    -- `[19..23]`: `s4 = 1 << (8 - s3)`, `s0 = 0`
    have hstK := symRun_reloc topbSymK topbIndepK (topbSub 19 5 topbBlkK rfl (by decide)) s hpc
      (by simp [Result.obligs, topbSymK.res, Oblig.all])
    set s1 := topbSymK.res.st.toState s (topbSymK.res.pc.eval s + ((SG_PC_topb + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 24) := by
      rw [hs1, SymState.toState_pc]; simp only [topbSymK.res, E.eval]; decide
    have hregK : RegsPreserved [.x5, .x8, .x20] s s1 := SymState.regsPreserved (by decide) s _
    have hmemK : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil topbMemNilK s _
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 0 := by
      rw [hs1, SymState.toState_getReg]; simp only [topbSymK.res, RegFile.get, E.eval]
    have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 Q := by
      rw [hs1, SymState.toState_getReg]; simp only [topbSymK.res, RegFile.get, E.eval, BinOp.eval, h19]
      rw [hQ]; clear * - hk0 hk7; interval_cases k0 <;> decide
    have htbl1 : TblRange s1 T (2 * Q) 512 :=
      htbl.of_memEqOutside (ranges := []) (fun a _ => hmemK a) le_rfl (fun _ h => by cases h)
    rw [show topLevelIdeal (rem + 1) k0 T = (topNodeIdeal k0 Q 0 T >>= fun T' => topLevelIdeal rem (k0 + 1) T') by
      rw [hQ]; rfl]
    have hnode := topb_node_loop k0 hk0 hk7 Q hQ Q 0 (by omega) (by omega) T s1 hs1_pc hs1_8
      ((hregK .x9 (by decide)).trans h9) ((hregK .x19 (by decide)).trans h19) hs1_20 htbl1
      (fun i h1 h2 => absurd h2 (by omega))
    refine (SimRun.bind_flat (SimRun.steps_then hstK hnode) (m₂ := 3 + (8 * rem + 59 * (Q - 2)))
      (fun s2 T1 c1 hP1 _ => ?_)).conseq (by simp only [topbSymK.res]; omega) (fun _ _ _ h _ => h)
    obtain ⟨c1', ⟨hs2_pc, hs2_9, hs2_19, hs2_tbl, hreg2, hmem2, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩ := hP1
    -- `[49..51]`: `s3 += 1`, `bltu s3, 8`
    have hstKN := symRun_reloc topbSymKN topbIndepKN (topbSub 49 3 topbBlkKN rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, topbSymKN.res, Oblig.all])
    set s3 := topbSymKN.res.st.toState s2 (topbSymKN.res.pc.eval s2 + ((SG_PC_topb + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hs3
    have hregKN : RegsPreserved [.x5, .x19] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemKN : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil topbMemNilKN s2 _
    have hk1 : BitVec.ofNat 64 k0 + 1#64 = BitVec.ofNat 64 (k0 + 1) := bv_ofNat_add k0 1
    have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 (k0 + 1) := by
      rw [hs3, SymState.toState_getReg]; simp only [topbSymKN.res, RegFile.get, E.eval, BinOp.eval, hs2_19, hk1]
    have hreg13 : RegsPreserved topbLevelClob s s3 := fun r hr => by
      rw [hregKN r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregK r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem13 : MemEqOutside [(0x1000, 0x1060), tblRange] s s3 := fun a ha => by
      rw [hmemKN a, hmem2 a ha, hmemK a]
    have htbl3 : TblRange s3 T1 Q 512 := hs2_tbl.of_memEqOutside (ranges := []) (fun a _ => hmemKN a) le_rfl (fun _ h => by cases h)
    rcases Nat.eq_zero_or_pos rem with h0 | hpos
    · subst h0
      have hk7' : k0 = 7 := by omega
      subst hk7'
      have hQ2 : Q = 2 := by rw [hQ]; rfl
      subst hQ2
      have hult : BitVec.ult (BitVec.ofNat 64 (7 + 1)) 8#64 = false := by decide
      have hs3_pc : s3.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 52) := by
        rw [hs3, SymState.toState_pc]
        simp only [topbSymKN.res, E.eval, BinOp.eval, CmpOp.eval, hs2_19, hk1, hult, Bool.false_eq_true, ↓reduceIte]; decide
      refine (SimRun.of_steps_val T1 hstKN).conseq (by simp only [topbSymKN.res]; omega) ?_
      rintro t' T' c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨hs3_pc, htbl3, hreg13, hmem13, ?_, ?_, ?_, ?_⟩ <;>
        (rw [hc1_eq]; simp only [ExecCost.add, topbSymK.res, topbSymKN.res]; try omega)
    · obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = 2 ^ (8 - (k0 + 1)) := ⟨_, rfl⟩
      have hQQ : Q = 2 * Q' := by rw [hQ, hQ']; exact pow8_two k0 (by omega)
      have hult : BitVec.ult (BitVec.ofNat 64 (k0 + 1)) 8#64 = true := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; simp only [decide_eq_true_eq]; show k0 + 1 < 8; omega
      have hs3_pc : s3.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 19) := by
        rw [hs3, SymState.toState_pc]
        simp only [topbSymKN.res, E.eval, BinOp.eval, CmpOp.eval, hs2_19, hk1, hult, ↓reduceIte]; decide
      have hs3_9 : s3.getReg .x9 = ADDR_TBL := (hregKN .x9 (by decide)).trans hs2_9
      have htbl3' : TblRange s3 T1 (2 * Q') 512 := by rw [← hQQ]; exact htbl3
      refine (SimRun.steps_then hstKN (ih (k0 + 1) Q' (by omega) (by omega) hpos hQ' T1 s3 hs3_pc hs3_9 hs3_19 htbl3')).conseq
        (by simp only [topbSymKN.res]; omega) ?_
      rintro t' T' c2 ⟨c2', ⟨ht_pc, ht_tbl, ht_reg, ht_mem, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ _
      refine ⟨ht_pc, ht_tbl, fun r hr => (ht_reg r hr).trans (hreg13 r hr),
        fun a ha => (ht_mem a ha).trans (hmem13 a ha), ?_, ?_, ?_, ?_⟩ <;>
        (rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, topbSymK.res, topbSymKN.res]; try omega)

/-- `topb`: build the whole top table, return with `t0 = 0x1000` (the replaced `lui t0, 0x1`). -/
theorem topb_spec (skSeed : Node) (s : MachineState)
    (hpc : s.pc = SG_PC_topb) (hsp : s.getReg .x2 = DATA_BASE)
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s) :
    SimRun signImage s (topTblIdeal skSeed) TOPB_MAX_STEPS
      (fun t T c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = DATA_BASE ∧
        t.getReg .x5 = 0x1000#64 ∧
        TblInMem t T ∧
        RegsPreserved topbClob s t ∧
        MemEqOutside topbMemRanges s t ∧
        c.steps ≤ TOPB_MAX_STEPS ∧ c.cycles ≤ TOPB_MAX_CYCLES ∧
        c.blocks = TOP_TBL_BLOCKS ∧ c.calls = TOP_TBL_CALLS) := by
  have hpc' : s.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; rfl
  -- `[0..4]`: frame, save `ra`, `s0 = 0`, `s1 = ADDR_TBL`, `s2 = 256`
  have hst0 := symRun_reloc topbSymProl topbIndepProl (topbSub 0 5 topbBlkProl rfl (by decide)) s hpc'
    (by simp only [Result.obligs, topbSymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]; decide)
  set s0 := topbSymProl.res.st.toState s (topbSymProl.res.pc.eval s + ((SG_PC_topb + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs0
  have hs0_pc : s0.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 5) := by
    rw [hs0, SymState.toState_pc]; simp only [topbSymProl.res, E.eval]; decide
  have hreg0 : RegsPreserved [.x2, .x8, .x9, .x18] s s0 := SymState.regsPreserved (by decide) s _
  have hs0_2 : s0.getReg .x2 = HS_SP_FRAME := by
    rw [hs0, SymState.toState_getReg]; simp only [topbSymProl.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
  have hs0_8 : s0.getReg .x8 = BitVec.ofNat 64 0 := by
    rw [hs0, SymState.toState_getReg]; simp only [topbSymProl.res, RegFile.get, E.eval]
  have hs0_9 : s0.getReg .x9 = ADDR_TBL := by
    rw [hs0, SymState.toState_getReg]; simp only [topbSymProl.res, RegFile.get, E.eval]
  have hs0_18 : s0.getReg .x18 = BitVec.ofNat 64 256 := by
    rw [hs0, SymState.toState_getReg]; simp only [topbSymProl.res, RegFile.get, E.eval]
  have hmem0 : MemEqOutside [(HS_SP_FRAME.toNat, HS_SP_FRAME.toNat + 8)] s s0 := by
    rw [hs0]; apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha (HS_SP_FRAME.toNat, HS_SP_FRAME.toNat + 8) (by simp)
    simp only [topbSymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval, hsp] at heq; subst heq; revert h0; decide
  have hra0 : s0.getMem HS_SP_FRAME = s.getReg .x1 := by
    rw [hs0, SymState.toState_getMem]; simp [topbSymProl.res, memEval, Addr.eval, E.eval, hsp, DATA_BASE, HS_SP_FRAME]
  have hsk0 : SkSeedInMem s0 skSeed := hsk.of_memEqOutside hmem0 (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hro0 : RodataAt s0 := hro.of_memEqOutside hmem0 (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; decide)
  unfold topTblIdeal
  have hleaf := topb_leaf_loop skSeed 256 0 rfl (by decide) (fun _ => zeroNodeM) s0 hs0_pc hs0_2 hs0_8 hs0_9 hs0_18
    hsk0 hro0 (fun i h1 h2 => absurd h2 (by omega))
  refine (SimRun.bind_flat (SimRun.steps_then hst0 hleaf) (m₂ := topbSymL3.res.steps + (8 * 7 + 59 * (2 * 128 - 2)) + 4)
    (fun s1 T1 c1 hP1 _ => ?_)).conseq (by simp only [topbSymProl.res, topbSymL3.res, TOPB_LEAF_STEPS, TOPB_MAX_STEPS]; omega)
    (fun _ _ _ h _ => h)
  obtain ⟨c1', ⟨hs1_pc, hs1_sp, hs1_9, hs1_tbl, hreg1, hmem1, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩ := hP1
  -- `[18]`: `s3 = 1`
  have hstL3 := symRun_reloc topbSymL3 topbIndepL3 (topbSub 18 1 topbBlkL3 rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, topbSymL3.res, Oblig.all])
  set s2 := topbSymL3.res.st.toState s1 (topbSymL3.res.pc.eval s1 + ((SG_PC_topb + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 19) := by
    rw [hs2, SymState.toState_pc]; simp only [topbSymL3.res, E.eval]; decide
  have hreg2 : RegsPreserved [.x19] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil topbMemNilL3 s1 _
  have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 1 := by
    rw [hs2, SymState.toState_getReg]; simp only [topbSymL3.res, RegFile.get, E.eval]
  have hlev := topb_level_loop 7 1 128 le_rfl rfl (by decide) rfl T1 s2 hs2_pc
    ((hreg2 .x9 (by decide)).trans hs1_9) hs2_19
    (hs1_tbl.of_memEqOutside (ranges := []) (fun a _ => hmem2 a) le_rfl (fun _ h => by cases h))
  refine (SimRun.then_steps_var (SimRun.steps_then hstL3 hlev) (M := 4) (fun s3 T2 c2 hP2 _ => ?_))
  obtain ⟨c2', ⟨hs3_pc, hs3_tbl, hreg3, hmem3, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ := hP2
  -- `[52..54]` + `ret`
  have hs3_2 : s3.getReg .x2 = HS_SP_FRAME := by
    rw [hreg3 .x2 (by decide), hreg2 .x2 (by decide), hs1_sp]
  have hstEp := symRun_reloc topbSymEp topbIndepEp (topbSub 52 3 topbBlkEp rfl (by decide)) s3 hs3_pc
    (by simp only [Result.obligs, topbSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_2, BitVec.add_zero]; decide)
  set s4 := topbSymEp.res.st.toState s3 (topbSymEp.res.pc.eval s3 + ((SG_PC_topb + BitVec.ofNat 64 (4 * 52)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = SG_PC_topb + BitVec.ofNat 64 (4 * 55) := by
    rw [hs4, SymState.toState_pc]; simp only [topbSymEp.res, E.eval]; decide
  have hregEp : RegsPreserved [.x1, .x2, .x5] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmemEp : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil topbMemNilEp s3 _
  have hstR := Steps.of_ret codeAt_SG_topb 55 rfl s4 hs4_pc
  have hra3 : s3.getMem HS_SP_FRAME = s.getReg .x1 := by
    rw [hmem3 _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> decide),
      hmem2, hmem1 _ (fun rng hrng => by
          simp only [topbLeafRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl <;> decide),
      hra0]
  have hs4_1 : s4.getReg .x1 = s.getReg .x1 := by
    rw [hs4, SymState.toState_getReg]; simp only [topbSymEp.res, RegFile.get, E.eval, hs3_2]; exact hra3
  have hs4_2 : s4.getReg .x2 = DATA_BASE := by
    rw [hs4, SymState.toState_getReg]; simp only [topbSymEp.res, RegFile.get, E.eval, BinOp.eval, hs3_2]; decide
  have hs4_5 : s4.getReg .x5 = 0x1000#64 := by
    rw [hs4, SymState.toState_getReg]; simp only [topbSymEp.res, RegFile.get, E.eval]
  have eB := wotsLeafBlocks_L3; have eK := wotsLeafCalls_L3
  have eLS : TOPB_LEAF_STEPS = 38543 := rfl
  have eLC : TOPB_LEAF_CYCLES = 231593 := rfl
  refine ⟨4, 4, s4.setPC (s4.getReg .x1 &&& ~~~1#64), le_rfl,
    (hstEp.trans hstR).of_eq (by simp only [topbSymEp.res]) (by simp only [topbSymEp.res]), ?_⟩
  refine ⟨by show s4.getReg .x1 &&& ~~~1#64 = _; rw [hs4_1],
    by rw [MachineState.getReg_setPC, hs4_2], by rw [MachineState.getReg_setPC, hs4_5], hs3_tbl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  all_goals first
    | (rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, topbSymProl.res, topbSymL3.res, TOP_TBL_BLOCKS, TOP_TBL_CALLS,
        TOPB_MAX_STEPS, TOPB_MAX_CYCLES]; omega)
    | skip
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases h1 : r = .x1
    · subst h1; exact hs4_1
    by_cases h2 : r = .x2
    · subst h2; rw [hs4_2, hsp]
    have hnot : r ∉ (.x1 :: .x2 :: topbClob) := by
      intro hm; simp only [topbClob, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1 rfl | exact h2 rfl | exact hr (by decide)
    rw [hregEp r (fun hm => hnot (reg_mem_of_subset rfl hm)), hreg3 r (fun hm => hnot (reg_mem_of_subset rfl hm)),
      hreg2 r (fun hm => hnot (reg_mem_of_subset rfl hm)), hreg1 r (fun hm => hnot (reg_mem_of_subset rfl hm)),
      hreg0 r (fun hm => hnot (reg_mem_of_subset rfl hm))]
  · intro a ha
    have hH := ha (0x1000, 0x1060) (by simp [topbMemRanges])
    have hW := ha (0x1600, 0x1780) (by simp [topbMemRanges])
    have hS := ha (WL_SP_FRAME.toNat, DATA_BASE.toNat) (by simp [topbMemRanges])
    have hT := ha tblRange (by simp [topbMemRanges])
    rw [MachineState.getMem_setPC, hmemEp, hmem3 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact hH
          · exact hT),
      hmem2, hmem1 a (fun rng hrng => by
          simp only [topbLeafRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl
          · exact hH
          · exact hW
          · simp only [WL_SP_FRAME, HS_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega
          · exact hT),
      hmem0 a (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          simp only [WL_SP_FRAME, HS_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega)]

end ShrincsGolfCandidate.F5_2871.Machine.HtSignProof
