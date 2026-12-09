import ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves

/-!
# `M167_2832` L3 Heap Method P2 Merkle Level Reduction (`L3HeapLevels.lean`)

Proves `bl3LvlLoop_spec` for the 54-insn Method P2 level reduction loop (`CODE_sg_bl3_levels_p2` /
`CODE_kg_bl3_levels_p2`), shared by BOTH `signImage` and `keygenImage` via `Bl3Code`:
- Reduces `h = 0..7` from `l3LevelLen 0 = 422` leaves through `[422, 212, 106, 54, 28, 14, 8, 4, 2]`
- Uses `rep1` (`e = 1`) for `h < 6` and `rep2` (`e = 2`) for `h ∈ {6, 7}`
- Appends `ht_pad_subtree(3, 0, h, m)` whenever `m = l3LevelLen h / 2` is odd (`h ∈ {0, 2, 3, 5}`)
- Exact oracle cost: `l3LvlCost 8 0 = 866` blocks = `866` calls.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.L3HeapLevels

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
open ShrincsGolfCandidate.M167_2832.Machine.HtPadSubtreeProof
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Basic Blocks of `bl3_levels_p2` (54i) -/

private def p2PreLoop  : List (BitVec 32) := (CODE_sg_bl3_levels_p2.drop 3).take 2
private def p2IdxPrep  : List (BitVec 32) := (CODE_sg_bl3_levels_p2.drop 5).take 16
private def p2Br       : List (BitVec 32) := (CODE_sg_bl3_levels_p2.drop 22).take 2
private def p2IdxStore : List (BitVec 32) := (CODE_sg_bl3_levels_p2.drop 27).take 8
private def p2OddChk   : List (BitVec 32) := (CODE_sg_bl3_levels_p2.drop 35).take 2
private def p2PadPrep  : List (BitVec 32) := (CODE_sg_bl3_levels_p2.drop 37).take 4
private def p2PadStore : List (BitVec 32) := (CODE_sg_bl3_levels_p2.drop 42).take 7
private def p2Next     : List (BitVec 32) := (CODE_sg_bl3_levels_p2.drop 49).take 4

shrincs_block p2PreLoopSym  := symRun {} p2PreLoop  0x1000#64 5
shrincs_block p2IdxPrepSym  := symRun {} p2IdxPrep  0x1000#64 20
shrincs_block p2BrSym       := symRun {} p2Br       0x1000#64 5
shrincs_block p2IdxStoreSym := symRun {} p2IdxStore 0x1000#64 12
shrincs_block p2OddChkSym   := symRun {} p2OddChk   0x1000#64 5
shrincs_block p2PadPrepSym  := symRun {} p2PadPrep  0x1000#64 8
shrincs_block p2PadStoreSym := symRun {} p2PadStore 0x1000#64 10
shrincs_block p2NextSym     := symRun {} p2Next     0x1000#64 8

private theorem p2IndepPreLoop  : allPcIndep p2PreLoop  = true := rfl
private theorem p2IndepIdxPrep  : allPcIndep p2IdxPrep  = true := rfl
private theorem p2IndepBr       : allPcIndep p2Br       = true := rfl
private theorem p2IndepIdxStore : allPcIndep p2IdxStore = true := rfl
private theorem p2IndepOddChk   : allPcIndep p2OddChk   = true := rfl
private theorem p2IndepPadPrep  : allPcIndep p2PadPrep  = true := rfl
private theorem p2IndepPadStore : allPcIndep p2PadStore = true := rfl
private theorem p2IndepNext     : allPcIndep p2Next     = true := rfl

def bl3IdxClob : List Reg := .x19 :: callerClob
def bl3LvlClob : List Reg := .x9 :: .x18 :: .x19 :: .x21 :: callerClob

private theorem p2PresPreLoop  : regFilePreserved [.x19, .x21]     p2PreLoopSym.res.st.regs  = true := rfl
private theorem p2PresIdxPrep  : regFilePreserved callerClob       p2IdxPrepSym.res.st.regs  = true := rfl
private theorem p2PresBr       : regFilePreserved [.x5]            p2BrSym.res.st.regs       = true := rfl
private theorem p2PresIdxStore : regFilePreserved [.x5, .x19, .x31] p2IdxStoreSym.res.st.regs = true := rfl
private theorem p2PresOddChk   : regFilePreserved [.x5]            p2OddChkSym.res.st.regs   = true := rfl
private theorem p2PresPadPrep  : regFilePreserved callerClob       p2PadPrepSym.res.st.regs  = true := rfl
private theorem p2PresPadStore : regFilePreserved [.x5, .x21, .x31] p2PadStoreSym.res.st.regs = true := rfl
private theorem p2PresNext     : regFilePreserved [.x5, .x9, .x18] p2NextSym.res.st.regs     = true := rfl

private theorem p2MemPreLoop : p2PreLoopSym.res.st.mem = [] := rfl
private theorem p2MemIdxPrep : p2IdxPrepSym.res.st.mem = [] := rfl
private theorem p2MemBr      : p2BrSym.res.st.mem      = [] := rfl
private theorem p2MemOddChk  : p2OddChkSym.res.st.mem  = [] := rfl
private theorem p2MemPadPrep : p2PadPrepSym.res.st.mem = [] := rfl
private theorem p2MemNext    : p2NextSym.res.st.mem    = [] := rfl

/-! ### Exact Method P2 Level Cost Helpers -/

def l3LvlCost : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, h =>
      let m := l3LevelLen h / 2
      m * (1 + htNodeExtra 3 h) + (if m % 2 = 1 then 2 + htNodeExtra 3 h else 0) + l3LvlCost rem (h + 1)

def l3LvlSteps : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, h =>
      let m := l3LevelLen h / 2
      2 + m * 100 + (if m % 2 = 1 then 144 else 2) + 4 + l3LvlSteps rem (h + 1)

def l3LvlCycles : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, h =>
      let m := l3LevelLen h / 2
      2 + m * (102 + (1 + htNodeExtra 3 h) * ORACLE_QUERY_RISCV_CYCLES) +
        (if m % 2 = 1 then 150 + (2 + htNodeExtra 3 h) * ORACLE_QUERY_RISCV_CYCLES else 2) + 4 +
        l3LvlCycles rem (h + 1)

theorem l3LvlCost_8 : l3LvlCost 8 0 = 866 := by decide
theorem l3LvlSteps_8_le : l3LvlSteps 8 0 ≤ 45000 := by decide
theorem l3LvlCycles_8_le : l3LvlCycles 8 0 ≤ 46000 + 866 * ORACLE_QUERY_RISCV_CYCLES := by
  simp [l3LvlCycles, l3LevelLen, htN, htNodeExtra, htHeight]
  omega

theorem l3LvlLen_eq_l3LevelLen (k : Nat) (hk : k < 9) : l3LvlLen k = l3LevelLen k := by
  interval_cases k <;> decide

private theorem l3LevelLen_half_pos (h : Nat) (hh : h < 8) : 0 < l3LevelLen h / 2 := by
  interval_cases h <;> decide

private theorem l3LevelLen_half_le_pow (h : Nat) (hh : h < 8) : l3LevelLen h / 2 ≤ 2 ^ (8 - h) := by
  interval_cases h <;> decide

private theorem l3LevelLen_even_lt8 (h : Nat) (hh : h < 8) : l3LevelLen h % 2 = 0 := by
  interval_cases h <;> decide

private theorem l3LevelLen_le_pow9 (k : Nat) (hk : k < 9) : l3LevelLen k ≤ 2 ^ (9 - k) := by
  interval_cases k <;> decide

private theorem htNodeExtra_l3_ite (h : Nat) (hh : h < 8) :
    htNodeExtra 3 h = if h < 6 then 1 else 2 := by
  interval_cases h <;> decide

private theorem htNodeHashM_l3_rep1 (idx h : Nat) (l r : Node) (he : htNodeExtra 3 h = 1) :
    htNodeHashM 3 0 idx h l r =
      (hQuery (wireCircuit 1 le_rfl KIND_H_HT 3 0 idx h 0 [l, r]) >>= fun x =>
        hQuery (wireRep KIND_H_HT 3 0 idx h 0 x)) := by
  simp [htNodeHashM, wireH, wireHRep, he, repHashM, repStepsM, bind_pure]

private theorem htNodeHashM_l3_rep2 (idx h : Nat) (l r : Node) (he : htNodeExtra 3 h = 2) :
    htNodeHashM 3 0 idx h l r =
      (hQuery (wireCircuit 1 le_rfl KIND_H_HT 3 0 idx h 0 [l, r]) >>= fun x =>
        hQuery (wireRep KIND_H_HT 3 0 idx h 0 x) >>= fun y =>
          hQuery (wireRep KIND_H_HT 3 0 idx h 1 y)) := by
  simp [htNodeHashM, wireH, wireHRep, he, repHashM, repStepsM, bind_pure]

private theorem lvlPre_sub {image : Image} {baseHnm lvlBase : Word}
    (bc : Bl3Code image baseHnm lvlBase) (a b : Nat) (hab : a + b ≤ 21) :
    CodeAt image (lvlBase + BitVec.ofNat 64 (4 * a)) ((CODE_sg_bl3_levels_p2.drop a).take b) := by
  have h1 := CodeAt.sub bc.lvlPre a b (by simp [CODE_sg_bl3_levels_p2]; omega)
  have heq : ((CODE_sg_bl3_levels_p2.take 21).drop a).take b = (CODE_sg_bl3_levels_p2.drop a).take b := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rwa [heq] at h1

private theorem lvlMid_sub {image : Image} {baseHnm lvlBase : Word}
    (bc : Bl3Code image baseHnm lvlBase) (a b : Nat) (hab : a + b ≤ 14) :
    CodeAt image (lvlBase + BitVec.ofNat 64 (4 * (27 + a))) ((CODE_sg_bl3_levels_p2.drop (27 + a)).take b) := by
  have h1 := CodeAt.sub bc.lvlMid a b (by simp [CODE_sg_bl3_levels_p2]; omega)
  have heq : (((CODE_sg_bl3_levels_p2.drop 27).take 14).drop a).take b =
      (CODE_sg_bl3_levels_p2.drop (27 + a)).take b := by
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  rw [heq, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 27) + BitVec.ofNat 64 (4 * a) =
    BitVec.ofNat 64 (4 * (27 + a)) from by rw [bv_ofNat_add]; congr 1; omega] at h1
  exact h1

private theorem lvlPost_sub {image : Image} {baseHnm lvlBase : Word}
    (bc : Bl3Code image baseHnm lvlBase) (a b : Nat) (hab : a + b ≤ 11) :
    CodeAt image (lvlBase + BitVec.ofNat 64 (4 * (42 + a))) ((CODE_sg_bl3_levels_p2.drop (42 + a)).take b) := by
  have h1 := CodeAt.sub bc.lvlPost a b (by simp [CODE_sg_bl3_levels_p2]; omega)
  have heq : (((CODE_sg_bl3_levels_p2.drop 42).take 11).drop a).take b =
      (CODE_sg_bl3_levels_p2.drop (42 + a)).take b := by
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  rw [heq, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 42) + BitVec.ofNat 64 (4 * a) =
    BitVec.ofNat 64 (4 * (42 + a)) from by rw [bv_ofNat_add]; congr 1; omega] at h1
  exact h1

private theorem repRange_hbuf_p2 {a : Word}
    (ha : ∀ rng ∈ hashBufRange, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    ∀ rng ∈ repRange ADDR_HBUF, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr
  simp only [repRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
  have h1 : ADDR_HBUF.toNat = 4096 := rfl
  rcases hr with rfl | rfl
  · dsimp only at h0 ⊢; rw [h1]; rcases h0 with h | h <;> [left; right] <;> omega
  · dsimp only at h0 ⊢; rcases h0 with h | h <;> [left; right] <;> omega

/-! ### Helper 1: Single Inner-Loop Node Merge (`5..34`, `htNodeHashM 3 0 idx h l r`) -/

private theorem p2IdxStore_spec {image : Image} {baseHnm lvlBase : Word}
    (bc : Bl3Code image baseHnm lvlBase)
    (cnt m idx : Nat) (hcnt : cnt ≤ 256) (hm : m ≤ cnt) (hidx : idx < m) (nd : Node)
    (u : MachineState)
    (hupc : u.pc = lvlBase + BitVec.ofNat 64 (4 * 27))
    (hu18 : u.getReg .x18 = BitVec.ofNat 64 cnt)
    (hu19 : u.getReg .x19 = BitVec.ofNat 64 idx)
    (hu20 : u.getReg .x20 = ADDR_L3_HEAP)
    (hu21 : u.getReg .x21 = BitVec.ofNat 64 m)
    (hu10 : u.getReg .x10 = nodeLo0 nd)
    (hu11 : u.getReg .x11 = nodeLo1 nd)
    (hu12 : u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ v : MachineState,
      Steps image u 8 8 v ∧
      v.pc = lvlBase + BitVec.ofNat 64 (4 * (if idx + 1 < m then 5 else 35)) ∧
      v.getReg .x19 = BitVec.ofNat 64 (idx + 1) ∧
      NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (cnt + idx))) nd ∧
      RegsPreserved [.x5, .x19, .x31] u v ∧
      MemEqOutside [(0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + idx + 1))] u v := by
  have hsubIS : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 27)) p2IdxStore := by
    simpa [p2IdxStore] using lvlMid_sub bc 0 8 (by decide)
  have hdst_add : BitVec.ofNat 64 cnt + BitVec.ofNat 64 idx = BitVec.ofNat 64 (cnt + idx) := by rw [bv_ofNat_add]
  have hdst_slot : ADDR_L3_HEAP + ((BitVec.ofNat 64 cnt + BitVec.ofNat 64 idx) <<< ((5#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 (0x50000 + 32 * (cnt + idx)) := by rw [hdst_add]; exact bv_l3_slot (cnt + idx) (by omega)
  have hoblIS : p2IdxStoreSym.res.obligs u := by
    dsimp only [Result.obligs, p2IdxStoreSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [hu18, hu19, hu20, hdst_slot]
    exact ⟨l3_slot_valid (cnt + idx) 16 (by omega) (by decide) (by decide) (by omega),
      l3_slot_valid (cnt + idx) 8 (by omega) (by decide) (by decide) (by omega),
      by simpa using l3_slot_valid (cnt + idx) 0 (by omega) (by decide) (by decide) (by omega)⟩
  have hstIS := symRun_reloc p2IdxStoreSym p2IndepIdxStore hsubIS u hupc hoblIS
  set v := p2IdxStoreSym.res.st.toState u (p2IdxStoreSym.res.pc.eval u + ((lvlBase + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with hv
  have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  refine ⟨v, Steps.of_eq hstIS rfl rfl, ?_, ?_, ?_, SymState.regsPreserved p2PresIdxStore u _, ?_⟩
  · rw [hv, SymState.toState_pc]; dsimp only [p2IdxStoreSym.res, E.eval, CmpOp.eval, BinOp.eval]
    simp only [hu19, hu21, hidx1]
    by_cases hlt : idx + 1 < m
    · have hult : (BitVec.ofNat 64 (idx + 1)).ult (BitVec.ofNat 64 m) = true := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true hlt]
      simp only [hlt, hult, ↓reduceIte]; exact bv_reloc_off lvlBase _ _ _ rfl
    · have hult : (BitVec.ofNat 64 (idx + 1)).ult (BitVec.ofNat 64 m) = false := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_false hlt]
      simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off lvlBase _ _ _ rfl
  · rw [hv, SymState.toState_getReg]; dsimp only [p2IdxStoreSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu19, hidx1]
  · apply nodeAt_store3 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    intro a
    rw [hv, SymState.toState_getMem]; dsimp only [p2IdxStoreSym.res, memEval, Addr.eval, E.eval, BinOp.eval]
    simp only [hu18, hu19, hu20, hu10, hu11, hu12, hdst_slot, BitVec.add_zero]
    split_ifs with h16 h8 h0 <;> rfl
  · apply SymState.memEqOutside u _
    intro kv hkv a ha
    have h0 := ha (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + idx + 1)) (by simp)
    dsimp only [p2IdxStoreSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have htn := congrArg BitVec.toNat heq;
       dsimp only [Addr.eval, E.eval, BinOp.eval] at htn;
       rw [hu18, hu19, hu20, hdst_slot] at htn;
       first
         | rw [BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega)] at htn
         | (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at htn)
         | (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at htn);
       omega)

private theorem p2OneIdx_spec {image : Image} {baseHnm lvlBase : Word}
    (bc : Bl3Code image baseHnm lvlBase)
    (h : Nat) (hh : h < 8) (idx : Nat) (hidx : idx < l3LevelLen h / 2)
    (l r : Node) (s : MachineState)
    (hpc : s.pc = lvlBase + BitVec.ofNat 64 (4 * 5))
    (hs1 : s.getReg .x9  = BitVec.ofNat 64 h)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - h)))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 idx)
    (hs4 : s.getReg .x20 = ADDR_L3_HEAP)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (l3LevelLen h / 2))
    (hl : NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 * 2 ^ (8 - h) + 2 * idx))) l)
    (hr : NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 * 2 ^ (8 - h) + 2 * idx + 1))) r) :
    let cnt := 2 ^ (8 - h)
    let m := l3LevelLen h / 2
    let e := htNodeExtra 3 h
    SimRun image s (htNodeHashM 3 0 idx h l r) 100
      (fun v ans c1 =>
        v.pc = lvlBase + BitVec.ofNat 64 (4 * (if idx + 1 < m then 5 else 35)) ∧
        v.getReg .x19 = BitVec.ofNat 64 (idx + 1) ∧
        NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (cnt + idx))) (merkleNodeOf e ans) ∧
        RegsPreserved bl3IdxClob s v ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + idx + 1))] s v ∧
        c1.steps ≤ 100 ∧
        c1.cycles ≤ 102 + (1 + e) * ORACLE_QUERY_RISCV_CYCLES ∧
        c1.blocks = 1 + e ∧ c1.calls = 1 + e) := by
  intro cnt m e
  have hcnt_le : cnt ≤ 256 := by show 2 ^ (8 - h) ≤ 2 ^ 8; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm_le : m ≤ cnt := l3LevelLen_half_le_pow h hh
  have hsubIP : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 5)) p2IdxPrep := by
    simpa [p2IdxPrep] using lvlPre_sub bc 5 16 (by decide)
  have hsubBr : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 22)) p2Br := by
    simpa [p2Br] using bc.lvlBr
  have hdst_add : BitVec.ofNat 64 cnt + BitVec.ofNat 64 idx = BitVec.ofNat 64 (cnt + idx) := by rw [bv_ofNat_add]
  have hch_base : ADDR_L3_HEAP + ((BitVec.ofNat 64 cnt + BitVec.ofNat 64 idx) <<< ((6#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx)) := by
    rw [hdst_add, bv_l3_slot2 (cnt + idx) (by omega)]; congr 1; omega
  have hch_r : BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx)) + 32#64 =
      BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx + 1)) := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hch_r8 : BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx)) + 40#64 =
      BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx + 1)) + 8#64 := by
    rw [← hch_r, BitVec.add_assoc]; exact congrArg (_ + ·) (by decide)
  have hch_r16 : BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx)) + 48#64 =
      BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx + 1)) + 16#64 := by
    rw [← hch_r, BitVec.add_assoc]; exact congrArg (_ + ·) (by decide)
  have hoblIP : p2IdxPrepSym.res.obligs s := by
    dsimp only [Result.obligs, p2IdxPrepSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [hs2, hs3, hs4, hch_base]
    exact ⟨l3_slot_valid (2 * cnt + 2 * idx) 48 (by omega) (by decide) (by decide) (by omega),
      l3_slot_valid (2 * cnt + 2 * idx) 40 (by omega) (by decide) (by decide) (by omega),
      l3_slot_valid (2 * cnt + 2 * idx) 32 (by omega) (by decide) (by decide) (by omega),
      l3_slot_valid (2 * cnt + 2 * idx) 16 (by omega) (by decide) (by decide) (by omega),
      l3_slot_valid (2 * cnt + 2 * idx) 8  (by omega) (by decide) (by decide) (by omega),
      by simpa using l3_slot_valid (2 * cnt + 2 * idx) 0 (by omega) (by decide) (by decide) (by omega)⟩
  have hstIP := symRun_reloc p2IdxPrepSym p2IndepIdxPrep hsubIP s hpc hoblIP
  set u0 := p2IdxPrepSym.res.st.toState s (p2IdxPrepSym.res.pc.eval s + ((lvlBase + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hu0
  have hu0pc : u0.pc = lvlBase + BitVec.ofNat 64 (4 * 21) := by
    rw [hu0, SymState.toState_pc]; dsimp only [p2IdxPrepSym.res, E.eval]; exact bv_reloc_off lvlBase _ _ _ rfl
  have hregIP : RegsPreserved callerClob s u0 := SymState.regsPreserved p2PresIdxPrep s _
  have hmemIP : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil p2MemIdxPrep s _
  obtain ⟨offM, hfjM, htgtM⟩ := bc.lvlHmm u0 hu0pc
  have hcallM := Steps.of_jal_ra hfjM
  set u1 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 offM) with hu1
  have hu1pc : u1.pc = baseHnm + 0x34#64 := htgtM
  have hu1_ra : u1.getReg .x1 &&& ~~~1#64 = lvlBase + BitVec.ofNat 64 (4 * 22) := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc,
      BitVec.add_assoc, show BitVec.ofNat 64 (4 * 21) + 4#64 = BitVec.ofNat 64 (4 * 22) from by decide]
    exact bv_ret_align bc.lvlPre 22
  have hhdr : u1.getReg .x10 = packHdr0 0 KIND_H_HT 3 idx h 0 0 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu0, SymState.toState_getReg]; dsimp only [p2IdxPrepSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs1, hs3, show (16#64 : Word).toNat % 64 = 16 from rfl, show (28#64 : Word).toNat % 64 = 28 from rfl]
    exact packHdr0_hHt3 idx h (by omega) (by omega)
  have hmerge := hashMergeM_spec_buf bc.hc.hmm u1 hu1pc KIND_H_HT 3 0 idx h l r hhdr
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; rfl)
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; dsimp only [p2IdxPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hs2, hs3, hs4]; exact hch_base ▸ hl.1)
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; dsimp only [p2IdxPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hs2, hs3, hs4, hch_base]; exact hl.2.1)
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; dsimp only [p2IdxPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hs2, hs3, hs4, hch_base]; exact hl.2.2)
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; dsimp only [p2IdxPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hs2, hs3, hs4, hch_base, hch_r]; exact hr.1)
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; dsimp only [p2IdxPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hs2, hs3, hs4, hch_base, hch_r8]; exact hr.2.1)
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; dsimp only [p2IdxPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hs2, hs3, hs4, hch_base, hch_r16]; exact hr.2.2)
  have hrunM := SimRun.steps_then (hstIP.trans hcallM) hmerge
  have heIte := htNodeExtra_l3_ite h hh
  by_cases hlt6 : h < 6
  · have he1 : e = 1 := by dsimp only [e]; rw [heIte, if_pos hlt6]
    rw [htNodeHashM_l3_rep1 idx h l r he1]
    obtain ⟨rep1Base, hrep1, hrep1J⟩ := bc.lvlRep1
    have hbindR := hrunM.bind (ideal₂ := fun x => hQuery (wireRep KIND_H_HT 3 0 idx h 0 x)) (m₂ := 50)
      (P₂ := fun u2 x _ v ans c2 =>
        v.pc = lvlBase + BitVec.ofNat 64 (4 * (if idx + 1 < m then 5 else 35)) ∧
        v.getReg .x19 = BitVec.ofNat 64 (idx + 1) ∧
        NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (cnt + idx))) (merkleNodeOf e ans) ∧
        RegsPreserved bl3IdxClob s v ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + idx + 1))] s v ∧
        c2.steps ≤ 50 ∧ c2.cycles ≤ 52 + ORACLE_QUERY_RISCV_CYCLES ∧ c2.blocks = 1 ∧ c2.calls = 1)
      (fun u2 x _ hu2 _ => by
        obtain ⟨c', ⟨hu2pc, hm0, hm8, hm16, hm24, hregM, hmemM, h10, h12, hb0, hb8, rfl⟩, _, rfl⟩ := hu2
        rw [hu1_ra] at hu2pc
        have hreg_s_u2 : RegsPreserved callerClob s u2 := fun r hr => by
          rw [hregM r (fun h => hr (by simp only [hashMergeMClob, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
            hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide)),
            hregIP r hr]
        have hstBr := symRun_reloc p2BrSym p2IndepBr hsubBr u2 hu2pc (by simp [Result.obligs, p2BrSym.res, Oblig.all])
        set u3 := p2BrSym.res.st.toState u2 (p2BrSym.res.pc.eval u2 + ((lvlBase + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hu3
        have hult6 : (BitVec.ofNat 64 h).ult 6#64 = true := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (6#64 : Word).toNat = 6 from rfl, decide_eq_true hlt6]
        have hu3pc : u3.pc = lvlBase + BitVec.ofNat 64 (4 * 26) := by
          rw [hu3, SymState.toState_pc]; dsimp only [p2BrSym.res, E.eval, CmpOp.eval]
          simp only [hreg_s_u2 .x9 (by decide), hs1, hult6, ↓reduceIte]; exact bv_reloc_off lvlBase _ _ _ rfl
        have hregBr : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved p2PresBr u2 _
        have hmemBr : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil p2MemBr u2 _
        obtain ⟨off1, hfj1, htgt1⟩ := hrep1J u3 hu3pc
        have hrep := rep1Jal_spec hrep1 u3 hfj1 htgt1 ADDR_HBUF (Or.inl rfl)
          KIND_H_HT 3 0 idx h _ (by decide) x
          ((hregBr .x10 (by decide)).trans h10) ((hregBr .x12 (by decide)).trans h12)
          ((hmemBr _).trans hb0) ((hmemBr _).trans hb8)
          ((hmemBr _).trans hm0) ((hmemBr _).trans hm8) ((hmemBr _).trans hm16) ((hmemBr _).trans hm24)
        refine (SimRun.then_exists_steps (SimRun.steps_then hstBr hrep) (k := 8)
          (fun u4 ans _ hu4 _ => by
            obtain ⟨c'', ⟨hu4pc, hu4_10, hu4_11, hu4_12, hregR, hmemR, hstR, hcycR, hblkR, hcalR⟩, _, rfl⟩ := hu4
            have hu4pc' : u4.pc = lvlBase + BitVec.ofNat 64 (4 * 27) := by
              rw [hu4pc, hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 26) + 4#64 = BitVec.ofNat 64 (4 * 27) from by decide]
              exact bv_ret_align bc.lvlPre 27
            have hreg_s_u4 : RegsPreserved callerClob s u4 := fun r hr => by
              rw [hregR r (fun h => hr (by simp only [List.mem_cons, houtNodeC1Clob, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
                hregBr r (fun h => hr (by simp at h; subst h; decide)), hreg_s_u2 r hr]
            obtain ⟨v, hstIS, hvpc, hv19, hnd, hregIS, hmemIS⟩ := p2IdxStore_spec bc cnt m idx hcnt_le hm_le hidx
              (merkleNodeOf e ans) u4 hu4pc'
              ((hreg_s_u4 .x18 (by decide)).trans hs2) ((hreg_s_u4 .x19 (by decide)).trans hs3)
              ((hreg_s_u4 .x20 (by decide)).trans hs4) ((hreg_s_u4 .x21 (by decide)).trans hs5)
              (by rw [he1]; exact hu4_10) (by rw [he1]; exact hu4_11) (by rw [he1]; exact hu4_12)
            refine ⟨v, 8, 8, le_rfl, hstIS, hvpc, hv19, hnd, ?_, ?_,
              by simp only [ExecCost.add, p2BrSym.res]; omega,
              by simp only [ExecCost.add, p2BrSym.res]; omega,
              by simp only [ExecCost.add, hblkR], by simp only [ExecCost.add, hcalR]⟩
            · intro r hr
              rw [hregIS r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide)),
                hreg_s_u4 r (fun h => hr (List.mem_cons_of_mem _ h))]
            · intro a ha
              rw [hmemIS a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
                hmemR a (repRange_hbuf_p2 (fun r hr => by simp [hashBufRange] at hr; subst hr; exact ha (0x1000, 0x1060) (by simp))),
                hmemBr a, hmemM a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact ha (0x1000, 0x1060) (by simp)),
                hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemIP a])).conseq
          (by dsimp only [p2BrSym.res]; decide) (fun _ _ _ h _ => h))
    refine hbindR.conseq (by decide) ?_
    rintro v ans c ⟨u2, x, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
      ⟨h1, h2, h3, h4, h5, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5,
      by simp only [ExecCost.add, p2IdxPrepSym.res]; omega,
      by simp only [ExecCost.add, p2IdxPrepSym.res, he1]; omega,
      by simp only [ExecCost.add, hblk2, he1], by simp only [ExecCost.add, hcal2, he1]⟩
  · have he2 : e = 2 := by dsimp only [e]; rw [heIte, if_neg hlt6]
    rw [htNodeHashM_l3_rep2 idx h l r he2]
    obtain ⟨rep2Base, hrep2, hrep2J⟩ := bc.lvlRep2
    have hbindR := hrunM.bind (ideal₂ := fun x =>
        hQuery (wireRep KIND_H_HT 3 0 idx h 0 x) >>= fun y =>
          hQuery (wireRep KIND_H_HT 3 0 idx h 1 y)) (m₂ := 62)
      (P₂ := fun u2 x _ v ans c2 =>
        v.pc = lvlBase + BitVec.ofNat 64 (4 * (if idx + 1 < m then 5 else 35)) ∧
        v.getReg .x19 = BitVec.ofNat 64 (idx + 1) ∧
        NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (cnt + idx))) (merkleNodeOf e ans) ∧
        RegsPreserved bl3IdxClob s v ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + idx + 1))] s v ∧
        c2.steps ≤ 62 ∧ c2.cycles ≤ 64 + 2 * ORACLE_QUERY_RISCV_CYCLES ∧ c2.blocks = 2 ∧ c2.calls = 2)
      (fun u2 x _ hu2 _ => by
        obtain ⟨c', ⟨hu2pc, hm0, hm8, hm16, hm24, hregM, hmemM, h10, h12, hb0, hb8, rfl⟩, _, rfl⟩ := hu2
        rw [hu1_ra] at hu2pc
        have hreg_s_u2 : RegsPreserved callerClob s u2 := fun r hr => by
          rw [hregM r (fun h => hr (by simp only [hashMergeMClob, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
            hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide)),
            hregIP r hr]
        have hstBr := symRun_reloc p2BrSym p2IndepBr hsubBr u2 hu2pc (by simp [Result.obligs, p2BrSym.res, Oblig.all])
        set u3 := p2BrSym.res.st.toState u2 (p2BrSym.res.pc.eval u2 + ((lvlBase + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hu3
        have hult6 : (BitVec.ofNat 64 h).ult 6#64 = false := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (6#64 : Word).toNat = 6 from rfl, decide_eq_false hlt6]
        have hu3pc : u3.pc = lvlBase + BitVec.ofNat 64 (4 * 24) := by
          rw [hu3, SymState.toState_pc]; dsimp only [p2BrSym.res, E.eval, CmpOp.eval]
          simp only [hreg_s_u2 .x9 (by decide), hs1, hult6, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off lvlBase _ _ _ rfl
        have hregBr : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved p2PresBr u2 _
        have hmemBr : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil p2MemBr u2 _
        obtain ⟨off2, hfj2, htgt2⟩ := hrep2J u3 hu3pc
        have hrep := rep2Jal_spec hrep2 u3 hfj2 htgt2 ADDR_HBUF (Or.inl rfl)
          KIND_H_HT 3 0 idx h _ (by decide) x
          ((hregBr .x10 (by decide)).trans h10) ((hregBr .x12 (by decide)).trans h12)
          ((hmemBr _).trans hb0) ((hmemBr _).trans hb8)
          ((hmemBr _).trans hm0) ((hmemBr _).trans hm8) ((hmemBr _).trans hm16) ((hmemBr _).trans hm24)
        refine (SimRun.then_exists_steps (SimRun.steps_then hstBr hrep) (k := 9)
          (fun u4 ans _ hu4 _ => by
            obtain ⟨c'', ⟨hu4pc, hu4_10, hu4_11, hu4_12, hregR, hmemR, rfl⟩, _, rfl⟩ := hu4
            have hu4pc' : u4.pc = lvlBase + BitVec.ofNat 64 (4 * 25) := by
              rw [hu4pc, hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 24) + 4#64 = BitVec.ofNat 64 (4 * 25) from by decide]
              exact bv_ret_align bc.lvlPre 25
            have hf_j27 : fetch image u4 = some (.base (.JAL .x0 8#21)) := by
              rw [CodeAt.fetch_at bc.lvlJ25 0 0x0080006f#32 rfl u4 (by simpa using hu4pc')]; rfl
            have hj27 := Steps.of_j hf_j27
            set u4' := u4.setPC (u4.pc + signExtend21 8#21) with hu4'
            have hu4'pc : u4'.pc = lvlBase + BitVec.ofNat 64 (4 * 27) := by
              change u4.pc + signExtend21 8#21 = lvlBase + BitVec.ofNat 64 (4 * 27)
              rw [hu4pc', BitVec.add_assoc]; exact congrArg (lvlBase + ·) (by decide)
            have hreg_s_u4' : RegsPreserved callerClob s u4' := fun r hr => by
              rw [hu4', MachineState.getReg_setPC,
                hregR r (fun h => hr (by simp only [List.mem_cons, houtNodeC1Clob, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
                hregBr r (fun h => hr (by simp at h; subst h; decide)), hreg_s_u2 r hr]
            obtain ⟨v, hstIS, hvpc, hv19, hnd, hregIS, hmemIS⟩ := p2IdxStore_spec bc cnt m idx hcnt_le hm_le hidx
              (merkleNodeOf e ans) u4' hu4'pc
              ((hreg_s_u4' .x18 (by decide)).trans hs2) ((hreg_s_u4' .x19 (by decide)).trans hs3)
              ((hreg_s_u4' .x20 (by decide)).trans hs4) ((hreg_s_u4' .x21 (by decide)).trans hs5)
              (by rw [hu4', MachineState.getReg_setPC, he2]; exact hu4_10)
              (by rw [hu4', MachineState.getReg_setPC, he2]; exact hu4_11)
              (by rw [hu4', MachineState.getReg_setPC, he2]; exact hu4_12)
            refine ⟨v, 9, 9, le_rfl, Steps.of_eq (hj27.trans hstIS) rfl rfl, hvpc, hv19, hnd, ?_, ?_,
              by simp only [ExecCost.add, p2BrSym.res]; omega,
              by simp only [ExecCost.add, p2BrSym.res]; omega,
              by simp only [ExecCost.add], by simp only [ExecCost.add]⟩
            · intro r hr
              rw [hregIS r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide)),
                hreg_s_u4' r (fun h => hr (List.mem_cons_of_mem _ h))]
            · intro a ha
              rw [hmemIS a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
                hu4', MachineState.getMem_setPC,
                hmemR a (repRange_hbuf_p2 (fun r hr => by simp [hashBufRange] at hr; subst hr; exact ha (0x1000, 0x1060) (by simp))),
                hmemBr a, hmemM a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact ha (0x1000, 0x1060) (by simp)),
                hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemIP a])).conseq
          (by dsimp only [p2BrSym.res]; decide) (fun _ _ _ h _ => h))
    refine hbindR.conseq (by decide) ?_
    rintro v ans c ⟨u2, x, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
      ⟨h1, h2, h3, h4, h5, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5,
      by simp only [ExecCost.add, p2IdxPrepSym.res]; omega,
      by simp only [ExecCost.add, p2IdxPrepSym.res, he2]; omega,
      by simp only [ExecCost.add, hblk2, he2], by simp only [ExecCost.add, hcal2, he2]⟩

/-! ### Helper 2: Full Inner Loop (`5..34`, `htMerklePairL3M`) -/

private theorem p2IdxLoop_spec {image : Image} {baseHnm lvlBase : Word}
    (bc : Bl3Code image baseHnm lvlBase) (h : Nat) (hh : h < 8) :
    let cnt := 2 ^ (8 - h)
    let m := l3LevelLen h / 2
    let e := htNodeExtra 3 h
    ∀ (rem : Nat) (idx : Nat) (rest acc : List Node) (s : MachineState),
      idx + (rem + 1) = m →
      rest.length = 2 * (rem + 1) →
      acc.length = idx →
      s.pc = lvlBase + BitVec.ofNat 64 (4 * 5) →
      s.getReg .x9  = BitVec.ofNat 64 h →
      s.getReg .x18 = BitVec.ofNat 64 cnt →
      s.getReg .x19 = BitVec.ofNat 64 idx →
      s.getReg .x20 = ADDR_L3_HEAP →
      s.getReg .x21 = BitVec.ofNat 64 m →
      (∀ k < 2 * (rem + 1), NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx + k))) (rest.getD k 0)) →
      (∀ j < idx, NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (cnt + j))) (acc.reverse.getD j 0) ∧
        InMerkle e (acc.reverse.getD j 0)) →
      SimRun image s (htMerklePairL3M h idx rest acc) ((rem + 1) * 100)
        (fun t nxt c =>
          t.pc = lvlBase + BitVec.ofNat 64 (4 * 35) ∧
          nxt.length = m ∧
          (∀ j < m, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (cnt + j))) (nxt.getD j 0) ∧
            InMerkle e (nxt.getD j 0)) ∧
          RegsPreserved bl3IdxClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + m))] s t ∧
          c.steps ≤ (rem + 1) * 100 ∧
          c.cycles ≤ (rem + 1) * (102 + (1 + e) * ORACLE_QUERY_RISCV_CYCLES) ∧
          c.blocks = (rem + 1) * (1 + e) ∧
          c.calls = (rem + 1) * (1 + e)) := by
  intro cnt m e
  have hcnt_le : cnt ≤ 256 := by show 2 ^ (8 - h) ≤ 2 ^ 8; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm_le : m ≤ cnt := l3LevelLen_half_le_pow h hh
  intro rem
  induction rem with
  | zero =>
    intro idx rest acc s hidx hlen hacc hpc hs1 hs2 hs3 hs4 hs5 hch hpar
    rcases rest with _ | ⟨l, _ | ⟨r, rest'⟩⟩
    · simp at hlen
    · simp at hlen
    have hrest_nil : rest' = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
    subst hrest_nil
    rw [htMerklePairL3M]
    have hstep := p2OneIdx_spec bc h hh idx (by omega) l r s hpc hs1 hs2 hs3 hs4 hs5
      (by simpa using hch 0 (by decide)) (by simpa using hch 1 (by decide))
    have hbind := hstep.bind (ideal₂ := fun ans => htMerklePairL3M h (idx + 1) [] (merkleNodeOf e ans :: acc)) (m₂ := 0)
      (P₂ := fun u ans _ t nxt c0 => t = u ∧ nxt = (merkleNodeOf e ans :: acc).reverse ∧ c0 = ExecCost.zero)
      (fun u ans _ _ _ => SimRun.of_steps_val _ (Steps.refl u))
    refine hbind.conseq (by omega) ?_
    rintro t nxt c ⟨u, ans, c1, c0, ⟨hupc, _, hnd, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    have hnotlt : ¬(idx + 1 < m) := by omega
    rw [if_neg hnotlt] at hupc
    have hmem' : MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + m))] s t := by
      simpa [cnt, show 2 ^ (8 - h) + idx + 1 = 2 ^ (8 - h) + m by omega] using hmem
    refine ⟨hupc, by simp [hacc]; omega, ?_, hreg, hmem',
      by dsimp only [ExecCost.add, ExecCost.zero]; omega,
      by dsimp only [ExecCost.add, ExecCost.zero, e] at hcyc ⊢; rw [Nat.zero_add, Nat.one_mul]; omega,
      by dsimp only [ExecCost.add, ExecCost.zero, e] at hblk ⊢; rw [Nat.zero_add, Nat.one_mul]; omega,
      by dsimp only [ExecCost.add, ExecCost.zero, e] at hcal ⊢; rw [Nat.zero_add, Nat.one_mul]; omega⟩
    intro j hj
    rw [List.reverse_cons]
    by_cases hji : j < idx
    · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hacc]; exact hji)]
      refine ⟨(hpar j hji).1.of_memEqOutside hmem'
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;>
                          (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;>
                          (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
        (hpar j hji).2⟩
    · have hjeq : j = idx := by omega
      rw [hjeq]
      have hget : (acc.reverse ++ [merkleNodeOf e ans]).getD idx 0 = merkleNodeOf e ans := by
        have hlenR : acc.reverse.length = idx := by rw [List.length_reverse, hacc]
        rw [← hlenR, list_getD_append_eq]
      rw [hget]; exact ⟨hnd, inMerkle_merkleNodeOf e ans⟩
  | succ rem' ih =>
    intro idx rest acc s hidx hlen hacc hpc hs1 hs2 hs3 hs4 hs5 hch hpar
    rcases rest with _ | ⟨l, _ | ⟨r, rest'⟩⟩
    · simp at hlen
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    simp only [List.length_cons] at hlen
    rw [htMerklePairL3M]
    have hstep := p2OneIdx_spec bc h hh idx (by omega) l r s hpc hs1 hs2 hs3 hs4 hs5
      (by simpa using hch 0 (by omega)) (by simpa using hch 1 (by omega))
    have hbind := hstep.bind
      (ideal₂ := fun ans => htMerklePairL3M h (idx + 1) rest' (merkleNodeOf e ans :: acc))
      (m₂ := (rem' + 1) * 100)
      (P₂ := fun u _ _ t nxt c2 =>
        t.pc = lvlBase + BitVec.ofNat 64 (4 * 35) ∧
        nxt.length = m ∧
        (∀ j < m, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (cnt + j))) (nxt.getD j 0) ∧
          InMerkle e (nxt.getD j 0)) ∧
        RegsPreserved bl3IdxClob u t ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + (idx + 1)), 0x50000 + 32 * (cnt + m))] u t ∧
        c2.steps ≤ (rem' + 1) * 100 ∧
        c2.cycles ≤ (rem' + 1) * (102 + (1 + e) * ORACLE_QUERY_RISCV_CYCLES) ∧
        c2.blocks = (rem' + 1) * (1 + e) ∧ c2.calls = (rem' + 1) * (1 + e))
      (fun u ans _ hP1 _ => by
        obtain ⟨hupc, hu19, hnd, hreg1, hmem1, _, _, _, _⟩ := hP1
        rw [if_pos (by omega : idx + 1 < m)] at hupc
        exact ih (idx + 1) rest' (merkleNodeOf e ans :: acc) u (by omega) (by omega) (by simp [hacc]) hupc
          (by rw [hreg1 .x9 (by decide), hs1])
          (by rw [hreg1 .x18 (by decide), hs2]) hu19
          (by rw [hreg1 .x20 (by decide), hs4])
          (by rw [hreg1 .x21 (by decide), hs5])
          (fun k hk => by
            have hck := hch (k + 2) (by omega)
            have hget : (l :: r :: rest').getD (k + 2) 0 = rest'.getD k 0 := rfl
            rw [hget, show 2 * cnt + 2 * idx + (k + 2) = 2 * cnt + 2 * (idx + 1) + k by omega] at hck
            exact hck.of_memEqOutside hmem1
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl <;>
                                (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl <;>
                                (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)))
          (fun j hj => by
            rw [List.reverse_cons]
            by_cases hji : j < idx
            · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hacc]; exact hji)]
              refine ⟨(hpar j hji).1.of_memEqOutside hmem1
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl <;>
                                  (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl <;>
                                  (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
                (hpar j hji).2⟩
            · have hjeq : j = idx := by omega
              rw [hjeq]
              have hget : (acc.reverse ++ [merkleNodeOf e ans]).getD idx 0 = merkleNodeOf e ans := by
                have hlenR : acc.reverse.length = idx := by rw [List.length_reverse, hacc]
                rw [← hlenR, list_getD_append_eq]
              rw [hget]; exact ⟨hnd, inMerkle_merkleNodeOf e ans⟩))
    refine hbind.conseq (by simp only [Nat.add_mul, Nat.one_mul]; omega) ?_
    rintro t nxt c ⟨u, ans, c1, c2, ⟨_, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
      ⟨htpc, hlen', hnds', hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    refine ⟨htpc, hlen', hnds', fun r hr => (hreg2 r hr).trans (hreg1 r hr), fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem2 a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h := ha (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + m)) (by simp)
              rcases h with h | h <;> [left; right] <;> omega),
        hmem1 a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h := ha (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + m)) (by simp)
              rcases h with h | h <;> [left; right] <;> omega)]
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hst2 ⊢; omega
    · dsimp only [ExecCost.add, e] at hcyc1 hcyc2 ⊢; simp only [Nat.add_mul, Nat.one_mul] at hcyc1 hcyc2 ⊢; omega
    · dsimp only [ExecCost.add, e] at hblk1 hblk2 ⊢; simp only [Nat.add_mul, Nat.one_mul] at hblk1 hblk2 ⊢; omega
    · dsimp only [ExecCost.add, e] at hcal1 hcal2 ⊢; simp only [Nat.add_mul, Nat.one_mul] at hcal1 hcal2 ⊢; omega

/-! ### Helper 3: Odd-Length Check & Optional `ht_pad_subtree` (`35..48`) -/

private theorem p2OddPad_spec {image : Image} {baseHnm lvlBase : Word}
    (bc : Bl3Code image baseHnm lvlBase)
    (skSeed : BitVec 128) (sp : Word) (hsp8 : sp.toNat % 8 = 0)
    (hspLo : 0x100100 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (h : Nat) (hh : h < 8) (nxt : List Node) (hnxtL : nxt.length = l3LevelLen h / 2)
    (u : MachineState)
    (hupc : u.pc = lvlBase + BitVec.ofNat 64 (4 * 35))
    (husp : u.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 64))
    (hu9  : u.getReg .x9 = BitVec.ofNat 64 h)
    (hu18 : u.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - h)))
    (hu20 : u.getReg .x20 = ADDR_L3_HEAP)
    (hu21 : u.getReg .x21 = BitVec.ofNat 64 (l3LevelLen h / 2))
    (hsk : SkSeedInMem u skSeed)
    (hnxtM : ∀ j < l3LevelLen h / 2,
      NodeAt u (BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (8 - h) + j))) (nxt.getD j 0) ∧
      InMerkle (htNodeExtra 3 h) (nxt.getD j 0)) :
    let cnt := 2 ^ (8 - h)
    let m := l3LevelLen h / 2
    let e := htNodeExtra 3 h
    SimRun image u
      (if nxt.length % 2 = 1 then do
         let raw ← htPadSubtreeM skSeed 3 0 h nxt.length
         pure (nxt ++ [merkleNodeOf e raw])
       else pure nxt)
      (if m % 2 = 1 then 144 else 2)
      (fun v nxt' c =>
        v.pc = lvlBase + BitVec.ofNat 64 (4 * 49) ∧
        v.getReg .x21 = BitVec.ofNat 64 (l3LevelLen (h + 1)) ∧
        nxt'.length = l3LevelLen (h + 1) ∧
        (∀ j < l3LevelLen (h + 1), NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (cnt + j))) (nxt'.getD j 0) ∧
          InMerkle e (nxt'.getD j 0)) ∧
        RegsPreserved (.x21 :: callerClob) u v ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + m), 0x50000 + 32 * (cnt + l3LevelLen (h + 1))),
          (sp.toNat - 80, sp.toNat - 64)] u v ∧
        c.steps ≤ (if m % 2 = 1 then 144 else 2) ∧
        c.cycles ≤ (if m % 2 = 1 then 150 + (2 + e) * ORACLE_QUERY_RISCV_CYCLES else 2) ∧
        c.blocks = (if m % 2 = 1 then 2 + e else 0) ∧
        c.calls = (if m % 2 = 1 then 2 + e else 0)) := by
  intro cnt m e
  have hcnt_le : cnt ≤ 256 := by show 2 ^ (8 - h) ≤ 2 ^ 8; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm_le : m ≤ cnt := l3LevelLen_half_le_pow h hh
  have hsubOdd : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 35)) p2OddChk := by
    simpa [p2OddChk] using lvlMid_sub bc 8 2 (by decide)
  have hstOdd := symRun_reloc p2OddChkSym p2IndepOddChk hsubOdd u hupc
    (by simp [Result.obligs, p2OddChkSym.res, Oblig.all])
  set u1 := p2OddChkSym.res.st.toState u (p2OddChkSym.res.pc.eval u + ((lvlBase + BitVec.ofNat 64 (4 * 35)) - 0x1000#64)) with hu1
  have hregOdd : RegsPreserved [.x5] u u1 := SymState.regsPreserved p2PresOddChk u _
  have hmemOdd : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil p2MemOddChk u _
  have hbit : BitVec.ofNat 64 (l3LevelLen h / 2) &&& 1#64 = BitVec.ofNat 64 (m % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
      bv_ofNat_toNat_of_lt (by omega), Nat.and_one_is_mod]
  by_cases hodd : m % 2 = 1
  · have hoddNxt : nxt.length % 2 = 1 := by rwa [hnxtL]
    simp only [hoddNxt, hodd, ↓reduceIte]
    have hlenNext : l3LevelLen (h + 1) = m + 1 := by simp [l3LevelLen, m, hodd]
    have hm1_le : m + 1 ≤ cnt := by
      have : l3LevelLen (h + 1) ≤ 2 ^ (9 - (h + 1)) := l3LevelLen_le_pow9 (h + 1) (by omega)
      rw [show 9 - (h + 1) = 8 - h by omega] at this; omega
    have hu1pc : u1.pc = lvlBase + BitVec.ofNat 64 (4 * 37) := by
      rw [hu1, SymState.toState_pc]; dsimp only [p2OddChkSym.res, E.eval, CmpOp.eval, BinOp.eval]
      simp only [hu21, hbit, hodd, show (BitVec.ofNat 64 1 == 0#64) = false from by decide, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off lvlBase _ _ _ rfl
    have hsubPP : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 37)) p2PadPrep := by
      simpa [p2PadPrep] using lvlMid_sub bc 10 4 (by decide)
    have hstPP := symRun_reloc p2PadPrepSym p2IndepPadPrep hsubPP u1 hu1pc
      (by simp [Result.obligs, p2PadPrepSym.res, Oblig.all])
    set u2 := p2PadPrepSym.res.st.toState u1 (p2PadPrepSym.res.pc.eval u1 + ((lvlBase + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hu2
    have hu2pc : u2.pc = lvlBase + BitVec.ofNat 64 (4 * 41) := by
      rw [hu2, SymState.toState_pc]; dsimp only [p2PadPrepSym.res, E.eval]; exact bv_reloc_off lvlBase _ _ _ rfl
    have hregPP : RegsPreserved callerClob u1 u2 := SymState.regsPreserved p2PresPadPrep u1 _
    have hmemPP : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil p2MemPadPrep u1 _
    obtain ⟨offH, hfjH, htgtH⟩ := bc.lvlHps u2 hu2pc
    have hcallH := Steps.of_jal_ra hfjH
    set u3 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 offH) with hu3
    have hu3pc : u3.pc = baseHnm + 0x438#64 := htgtH
    have hu3_ra : u3.getReg .x1 &&& ~~~1#64 = lvlBase + BitVec.ofNat 64 (4 * 42) := by
      rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu2pc,
        BitVec.add_assoc, show BitVec.ofNat 64 (4 * 41) + 4#64 = BitVec.ofNat 64 (4 * 42) from by decide]
      exact bv_ret_align bc.lvlPre 42
    have hm_base : m * 2 ^ (h + 1) < 4096 := by
      have h1 : m * 2 ^ (h + 1) ≤ 2 ^ (8 - h) * 2 ^ (h + 1) := Nat.mul_le_mul_right _ hm_le
      rw [← pow_add, show 8 - h + (h + 1) = 9 by omega] at h1; omega
    have hps := htPadSubtree_spec bc.hc skSeed 3 0 h m (by decide) hh hm_base (by omega)
      (BitVec.ofNat 64 (sp.toNat - 64))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) u3 hu3pc
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hregPP .x2 (by decide), hregOdd .x2 (by decide), husp])
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu2, SymState.toState_getReg]; rfl)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu2, SymState.toState_getReg]; rfl)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu2, SymState.toState_getReg]; dsimp only [p2PadPrepSym.res, RegFile.get, E.eval]
          rw [hregOdd .x9 (by decide), hu9])
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu2, SymState.toState_getReg]; dsimp only [p2PadPrepSym.res, RegFile.get, E.eval]
          rw [hregOdd .x21 (by decide), hu21])
      ⟨by rw [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPP, hmemOdd]; exact hsk.1,
       by rw [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPP, hmemOdd]; exact hsk.2⟩
    have hrunP := SimRun.steps_then ((hstOdd.trans hstPP).trans hcallH) hps
    have hsubPS : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 42)) p2PadStore := by
      simpa [p2PadStore] using lvlPost_sub bc 0 7 (by decide)
    have hfin := SimRun.then_exists_steps hrunP (k := 7)
      (Q := fun v raw c =>
        v.pc = lvlBase + BitVec.ofNat 64 (4 * 49) ∧
        v.getReg .x21 = BitVec.ofNat 64 (m + 1) ∧
        NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (cnt + m))) (merkleNodeOf e raw) ∧
        RegsPreserved (.x21 :: callerClob) u v ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + m), 0x50000 + 32 * (cnt + (m + 1))),
          (sp.toNat - 80, sp.toNat - 64)] u v ∧
        c.steps ≤ 144 ∧ c.cycles ≤ 150 + (2 + e) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 2 + e ∧ c.calls = 2 + e)
      (fun u4 raw c1 hP1 _ => by
        obtain ⟨c1', ⟨hu4pc, hu4_10, hu4_11, hu4_12, hregH, hmemH, hstH, hcycH, hblkH, hcalH⟩, _, rfl⟩ := hP1
        rw [hu3_ra] at hu4pc
        have hreg_u_u4 : RegsPreserved callerClob u u4 := fun r hr => by
          rw [hregH r hr, hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide)),
            hregPP r hr, hregOdd r (fun h => hr (by simp at h; subst h; decide))]
        have hu4_18 : u4.getReg .x18 = BitVec.ofNat 64 cnt := (hreg_u_u4 .x18 (by decide)).trans hu18
        have hu4_20 : u4.getReg .x20 = ADDR_L3_HEAP := (hreg_u_u4 .x20 (by decide)).trans hu20
        have hu4_21 : u4.getReg .x21 = BitVec.ofNat 64 m := (hreg_u_u4 .x21 (by decide)).trans hu21
        have haddM : BitVec.ofNat 64 cnt + BitVec.ofNat 64 m = BitVec.ofNat 64 (cnt + m) := by rw [bv_ofNat_add]
        have hslotM : ADDR_L3_HEAP + ((BitVec.ofNat 64 cnt + BitVec.ofNat 64 m) <<< ((5#64 : Word).toNat % 64)) =
            BitVec.ofNat 64 (0x50000 + 32 * (cnt + m)) := by rw [haddM]; exact bv_l3_slot (cnt + m) (by omega)
        have hoblPS : p2PadStoreSym.res.obligs u4 := by
          dsimp only [Result.obligs, p2PadStoreSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [hu4_18, hu4_20, hu4_21, hslotM]
          exact ⟨l3_slot_valid (cnt + m) 16 (by omega) (by decide) (by decide) (by omega),
            l3_slot_valid (cnt + m) 8 (by omega) (by decide) (by decide) (by omega),
            by simpa using l3_slot_valid (cnt + m) 0 (by omega) (by decide) (by decide) (by omega)⟩
        have hstPS := symRun_reloc p2PadStoreSym p2IndepPadStore hsubPS u4 hu4pc hoblPS
        set v := p2PadStoreSym.res.st.toState u4 (p2PadStoreSym.res.pc.eval u4 + ((lvlBase + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hv
        have hm1 : BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        have hregPS : RegsPreserved [.x5, .x21, .x31] u4 v := SymState.regsPreserved p2PresPadStore u4 _
        refine ⟨v, 7, 7, le_rfl, Steps.of_eq hstPS rfl rfl, ?_, ?_, ?_, ?_, ?_,
          by simp only [ExecCost.add, p2OddChkSym.res, p2PadPrepSym.res]; omega,
          by simp only [ExecCost.add, p2OddChkSym.res, p2PadPrepSym.res, e] at hcycH ⊢; omega,
          by simp only [ExecCost.add, hblkH, e]; omega,
          by simp only [ExecCost.add, hcalH, e]; omega⟩
        · rw [hv, SymState.toState_pc]; dsimp only [p2PadStoreSym.res, E.eval]; exact bv_reloc_off lvlBase _ _ _ rfl
        · rw [hv, SymState.toState_getReg]; dsimp only [p2PadStoreSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu4_21, hm1]
        · apply nodeAt_store3 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          intro a
          rw [hv, SymState.toState_getMem]; dsimp only [p2PadStoreSym.res, memEval, Addr.eval, E.eval, BinOp.eval]
          simp only [hu4_18, hu4_20, hu4_21, hu4_10, hu4_11, hu4_12, hslotM, BitVec.add_zero]
          split_ifs with h16 h8 h0 <;> rfl
        · intro r hr
          rw [hregPS r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide)),
            hreg_u_u4 r (fun h => hr (List.mem_cons_of_mem _ h))]
        · have hmemPS : MemEqOutside [(0x50000 + 32 * (cnt + m), 0x50000 + 32 * (cnt + (m + 1)))] u4 v := by
            apply SymState.memEqOutside u4 _
            intro kv hkv a ha
            have h0 := ha (0x50000 + 32 * (cnt + m), 0x50000 + 32 * (cnt + (m + 1))) (by simp)
            dsimp only [p2PadStoreSym.res] at hkv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;>
              (intro heq; have htn := congrArg BitVec.toNat heq;
               dsimp only [Addr.eval, E.eval, BinOp.eval] at htn;
               rw [hu4_18, hu4_20, hu4_21, hslotM] at htn;
               first
                 | rw [BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega)] at htn
                 | (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at htn)
                 | (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at htn);
               omega)
          intro a ha
          rw [hmemPS a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
            hmemH a (fun r hr => by
              simp only [hpsRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · have hsp_out := ha (sp.toNat - 80, sp.toNat - 64) (by simp)
                rw [bv_ofNat_toNat_of_lt (by omega)] at *; exact hsp_out
              · exact ha (0x1000, 0x1060) (by simp)),
            hu3, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPP a, hmemOdd a])
    rw [hnxtL]
    have hbind := hfin.bind (ideal₂ := fun raw => pure (nxt ++ [merkleNodeOf e raw])) (m₂ := 0)
      (P₂ := fun v raw _ t nxt' c0 => t = v ∧ nxt' = nxt ++ [merkleNodeOf e raw] ∧ c0 = ExecCost.zero)
      (fun v raw _ _ _ => SimRun.of_steps_val _ (Steps.refl v))
    refine hbind.conseq (by dsimp only [p2OddChkSym.res, p2PadPrepSym.res]; decide) ?_
    rintro t nxt' c ⟨v, raw, c1, c0, ⟨hvpc, hv21, hndM, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    rw [hlenNext]
    refine ⟨hvpc, hv21, by simp [hnxtL, m], ?_, hreg, hmem,
      by simp only [ExecCost.add, ExecCost.zero]; omega,
      by simp only [ExecCost.add, ExecCost.zero]; omega,
      by simp only [ExecCost.add, ExecCost.zero, hblk]; omega,
      by simp only [ExecCost.add, ExecCost.zero, hcal]; omega⟩
    intro j hj
    by_cases hjm : j < m
    · rw [list_getD_append_lt _ _ _ _ (by rw [hnxtL]; exact hjm)]
      refine ⟨(hnxtM j hjm).1.of_memEqOutside hmem
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl <;>
                          (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl <;>
                          (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
        (hnxtM j hjm).2⟩
    · have hjeq : j = m := by omega
      subst hjeq
      have hget : (nxt ++ [merkleNodeOf e raw]).getD m 0 = merkleNodeOf e raw := by
        change (nxt ++ [merkleNodeOf e raw]).getD (l3LevelLen h / 2) 0 = _
        rw [← hnxtL, list_getD_append_eq]
      rw [hget]
      exact ⟨hndM, inMerkle_merkleNodeOf e raw⟩
  · have hoddNxt : ¬(nxt.length % 2 = 1) := by rwa [hnxtL]
    simp only [hoddNxt, hodd, ↓reduceIte]
    have hlenNext : l3LevelLen (h + 1) = m := by simp [l3LevelLen, m, hodd]
    have hm0 : m % 2 = 0 := by omega
    have hu1pc : u1.pc = lvlBase + BitVec.ofNat 64 (4 * 49) := by
      rw [hu1, SymState.toState_pc]; dsimp only [p2OddChkSym.res, E.eval, CmpOp.eval, BinOp.eval]
      simp only [hu21, hbit, hm0, beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_off lvlBase _ _ _ rfl
    refine (SimRun.of_steps_val nxt (Steps.of_eq hstOdd rfl rfl)).conseq le_rfl ?_
    rintro v nxt' c ⟨rfl, rfl, rfl⟩ _
    rw [hlenNext]
    refine ⟨hu1pc, by rw [hregOdd .x21 (by decide), hu21], hnxtL, ?_,
      fun r hr => hregOdd r (fun h => hr (by simp at h; subst h; decide)),
      fun a _ => hmemOdd a, le_rfl, le_rfl, rfl, rfl⟩
    intro j hj
    have h0 := hnxtM j hj
    exact ⟨⟨(hmemOdd _).trans h0.1.1, (hmemOdd _).trans h0.1.2.1, (hmemOdd _).trans h0.1.2.2⟩, h0.2⟩

private theorem buildL3LevelsM_succ_eq (skSeed : BitVec 128) (rem h : Nat) (cur : List Node) (acc : List (List Node)) :
    buildL3LevelsM skSeed (rem + 1) h cur acc =
      (do let nxt' ←
            (do let nxt ← htMerklePairL3M h 0 cur []
                if nxt.length % 2 = 1 then do
                  let raw ← htPadSubtreeM skSeed 3 0 h nxt.length
                  pure (nxt ++ [merkleNodeOf (htNodeExtra 3 h) raw])
                else pure nxt)
          buildL3LevelsM skSeed rem (h + 1) nxt' (nxt' :: acc)) := by
  rw [buildL3LevelsM]; simp only [bind_assoc]
  apply congrArg (Bind.bind _); funext nxt
  split_ifs <;> simp [bind_assoc, pure_bind]

/-! ### Top-Level Method P2 Outer Loop (`3..52`, `buildL3LevelsM`) -/

theorem bl3LvlLoop_spec {image : Image} {baseHnm lvlBase : Word}
    (bc : Bl3Code image baseHnm lvlBase)
    (skSeed : BitVec 128) (sp : Word) (hsp8 : sp.toNat % 8 = 0)
    (hspLo : 0x100100 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000) :
    ∀ (rem : Nat) (h : Nat) (cur : List Node) (acc : List (List Node)) (s : MachineState),
      h + (rem + 1) = 8 →
      cur.length = l3LevelLen h →
      acc.length = h + 1 →
      s.pc = lvlBase + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x2  = BitVec.ofNat 64 (sp.toNat - 64) →
      s.getReg .x9  = BitVec.ofNat 64 h →
      s.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - h)) →
      s.getReg .x20 = ADDR_L3_HEAP →
      s.getReg .x21 = BitVec.ofNat 64 (l3LevelLen h) →
      SkSeedInMem s skSeed →
      (∀ j < l3LevelLen h, NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (9 - h) + j))) (cur.getD j 0)) →
      (∀ k ≤ h, (acc.reverse.getD k []).length = l3LevelLen k ∧
        ∀ j < l3LevelLen k, NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (9 - k) + j))) ((acc.reverse.getD k []).getD j 0) ∧
          InMerkle (l3LvlExtra k) ((acc.reverse.getD k []).getD j 0)) →
      SimRun image s (buildL3LevelsM skSeed (rem + 1) h cur acc) (l3LvlSteps (rem + 1) h)
        (fun t lvls c =>
          t.pc = lvlBase + BitVec.ofNat 64 (4 * 53) ∧
          (L3HeapInMem t ⟨lvls⟩ ∧ L3HeapInMerkle ⟨lvls⟩) ∧
          RegsPreserved bl3LvlClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x50000, 0x50000 + 32 * (2 ^ (9 - h))),
            (sp.toNat - 80, sp.toNat - 64)] s t ∧
          c.steps ≤ l3LvlSteps (rem + 1) h ∧
          c.cycles ≤ l3LvlCycles (rem + 1) h ∧
          c.blocks = l3LvlCost (rem + 1) h ∧
          c.calls = l3LvlCost (rem + 1) h) := by
  have hsubPL : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 3)) p2PreLoop := by
    simpa [p2PreLoop] using lvlPre_sub bc 3 2 (by decide)
  have hsubNext : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 49)) p2Next := by
    simpa [p2Next] using lvlPost_sub bc 7 4 (by decide)
  -- Helper: execute ONE outer level (`3..52`), landing at `3` (if `h + 1 < 8`) or `53` (if `h = 7`)
  have hOneLvl : ∀ (h : Nat) (hh : h < 8) (cur : List Node) (s : MachineState),
      cur.length = l3LevelLen h →
      s.pc = lvlBase + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x2  = BitVec.ofNat 64 (sp.toNat - 64) →
      s.getReg .x9  = BitVec.ofNat 64 h →
      s.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - h)) →
      s.getReg .x20 = ADDR_L3_HEAP →
      s.getReg .x21 = BitVec.ofNat 64 (l3LevelLen h) →
      SkSeedInMem s skSeed →
      (∀ j < l3LevelLen h, NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (9 - h) + j))) (cur.getD j 0)) →
      let m := l3LevelLen h / 2
      let e := htNodeExtra 3 h
      SimRun image s
        (do let nxt ← htMerklePairL3M h 0 cur []
            if nxt.length % 2 = 1 then do
              let raw ← htPadSubtreeM skSeed 3 0 h nxt.length
              pure (nxt ++ [merkleNodeOf e raw])
            else pure nxt)
        (2 + m * 100 + (if m % 2 = 1 then 144 else 2) + 4)
        (fun v nxt' c =>
          v.pc = lvlBase + BitVec.ofNat 64 (4 * (if h + 1 < 8 then 3 else 53)) ∧
          v.getReg .x9  = BitVec.ofNat 64 (h + 1) ∧
          v.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - h) / 2) ∧
          v.getReg .x21 = BitVec.ofNat 64 (l3LevelLen (h + 1)) ∧
          nxt'.length = l3LevelLen (h + 1) ∧
          (∀ j < l3LevelLen (h + 1), NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (8 - h) + j))) (nxt'.getD j 0) ∧
            InMerkle e (nxt'.getD j 0)) ∧
          RegsPreserved bl3LvlClob s v ∧
          MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * 2 ^ (8 - h), 0x50000 + 32 * 2 ^ (9 - h)),
            (sp.toNat - 80, sp.toNat - 64)] s v ∧
          c.steps ≤ 2 + m * 100 + (if m % 2 = 1 then 144 else 2) + 4 ∧
          c.cycles ≤ 2 + m * (102 + (1 + e) * ORACLE_QUERY_RISCV_CYCLES) +
            (if m % 2 = 1 then 150 + (2 + e) * ORACLE_QUERY_RISCV_CYCLES else 2) + 4 ∧
          c.blocks = m * (1 + e) + (if m % 2 = 1 then 2 + e else 0) ∧
          c.calls = m * (1 + e) + (if m % 2 = 1 then 2 + e else 0)) := by
    intro h hh cur s hcur hpc hsp hs1 hs2 hs4 hs5 hsk hcurM m e
    have hcnt_le : 2 ^ (8 - h) ≤ 256 := by show 2 ^ (8 - h) ≤ 2 ^ 8; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hcur_le : l3LevelLen h ≤ 512 := le_trans (l3LevelLen_le_pow9 h (by omega)) (by show 2 ^ (9 - h) ≤ 2 ^ 9; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hm_pos : 0 < m := l3LevelLen_half_pos h hh
    have hm_le : m ≤ 2 ^ (8 - h) := l3LevelLen_half_le_pow h hh
    have hnext_le : l3LevelLen (h + 1) ≤ 2 ^ (8 - h) := by
      have := l3LevelLen_le_pow9 (h + 1) (by omega); rwa [show 9 - (h + 1) = 8 - h by omega] at this
    have hev : l3LevelLen h % 2 = 0 := l3LevelLen_even_lt8 h hh
    have hpow2 : 2 ^ (9 - h) = 2 * 2 ^ (8 - h) := by rw [show 9 - h = (8 - h) + 1 by omega, pow_succ']
    -- 1. `p2PreLoop` (`3..4`, 2 steps): `s5 = s5 >>> 1 (= m)`, `s3 = 0`
    have hstPL := symRun_reloc p2PreLoopSym p2IndepPreLoop hsubPL s hpc (by simp [Result.obligs, p2PreLoopSym.res, Oblig.all])
    set u0 := p2PreLoopSym.res.st.toState s (p2PreLoopSym.res.pc.eval s + ((lvlBase + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with hu0
    have hu0pc : u0.pc = lvlBase + BitVec.ofNat 64 (4 * 5) := by
      rw [hu0, SymState.toState_pc]; dsimp only [p2PreLoopSym.res, E.eval]; exact bv_reloc_off lvlBase _ _ _ rfl
    have hregPL : RegsPreserved [.x19, .x21] s u0 := SymState.regsPreserved p2PresPreLoop s _
    have hmemPL : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil p2MemPreLoop s _
    have hu0_21 : u0.getReg .x21 = BitVec.ofNat 64 m := by
      rw [hu0, SymState.toState_getReg]; dsimp only [p2PreLoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs5, show ((1#64 : Word).toNat % 64) = 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1 = 2 by decide]
    -- 2. `p2IdxLoop_spec` (`5..34`, `m` pairs)
    have hidx := p2IdxLoop_spec bc h hh (m - 1) 0 cur [] u0 (by omega) (by omega) rfl hu0pc
      ((hregPL .x9 (by decide)).trans hs1) ((hregPL .x18 (by decide)).trans hs2)
      (by rw [hu0, SymState.toState_getReg]; rfl)
      ((hregPL .x20 (by decide)).trans hs4) hu0_21
      (fun k hk => by
        have h0 := hcurM k (by omega)
        rw [show 2 * 2 ^ (8 - h) + 2 * 0 + k = 2 ^ (9 - h) + k by omega]
        exact ⟨(hmemPL _).trans h0.1, (hmemPL _).trans h0.2.1, (hmemPL _).trans h0.2.2⟩)
      (fun j hj => by omega)
    have hrun1 := SimRun.steps_then hstPL hidx
    -- 3. Bind `nxt` -> `p2OddPad_spec` (`35..48`) -> `p2Next` (`49..52`)
    have hbind := hrun1.bind
      (ideal₂ := fun nxt =>
        if nxt.length % 2 = 1 then do
          let raw ← htPadSubtreeM skSeed 3 0 h nxt.length
          pure (nxt ++ [merkleNodeOf e raw])
        else pure nxt)
      (m₂ := (if m % 2 = 1 then 144 else 2) + 4)
      (P₂ := fun u1 _ _ v nxt' c2 =>
        v.pc = lvlBase + BitVec.ofNat 64 (4 * (if h + 1 < 8 then 3 else 53)) ∧
        v.getReg .x9  = BitVec.ofNat 64 (h + 1) ∧
        v.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - h) / 2) ∧
        v.getReg .x21 = BitVec.ofNat 64 (l3LevelLen (h + 1)) ∧
        nxt'.length = l3LevelLen (h + 1) ∧
        (∀ j < l3LevelLen (h + 1), NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (8 - h) + j))) (nxt'.getD j 0) ∧
          InMerkle e (nxt'.getD j 0)) ∧
        RegsPreserved bl3LvlClob u1 v ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (2 ^ (8 - h) + m), 0x50000 + 32 * (2 ^ (8 - h) + l3LevelLen (h + 1))),
          (sp.toNat - 80, sp.toNat - 64)] u1 v ∧
        c2.steps ≤ (if m % 2 = 1 then 144 else 2) + 4 ∧
        c2.cycles ≤ (if m % 2 = 1 then 150 + (2 + e) * ORACLE_QUERY_RISCV_CYCLES else 2) + 4 ∧
        c2.blocks = (if m % 2 = 1 then 2 + e else 0) ∧
        c2.calls = (if m % 2 = 1 then 2 + e else 0))
      (fun u1 nxt _ hP1 _ => by
        obtain ⟨c1', ⟨hu1pc, hnxtL, hnxtM, hreg1, hmem1, _, _, _, _⟩, _, rfl⟩ := hP1
        have hu1_9 : u1.getReg .x9 = BitVec.ofNat 64 h := (hreg1 .x9 (by decide)).trans ((hregPL .x9 (by decide)).trans hs1)
        have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - h)) := (hreg1 .x18 (by decide)).trans ((hregPL .x18 (by decide)).trans hs2)
        have hu1_20 : u1.getReg .x20 = ADDR_L3_HEAP := (hreg1 .x20 (by decide)).trans ((hregPL .x20 (by decide)).trans hs4)
        have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 m := (hreg1 .x21 (by decide)).trans hu0_21
        have hu1_sp : u1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 64) := (hreg1 .x2 (by decide)).trans ((hregPL .x2 (by decide)).trans hsp)
        have hu1_sk : SkSeedInMem u1 skSeed :=
          ⟨by rw [hmem1 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (left; simp only [BitVec.reduceToNat]; omega)), hmemPL]; exact hsk.1,
           by rw [hmem1 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (left; simp only [BitVec.reduceToNat]; omega)), hmemPL]; exact hsk.2⟩
        have hpad := p2OddPad_spec bc skSeed sp hsp8 hspLo hspHi h hh nxt hnxtL u1 hu1pc hu1_sp hu1_9 hu1_18 hu1_20 hu1_21 hu1_sk hnxtM
        refine SimRun.then_exists_steps hpad (k := 4) (fun u2 nxt' _ hP2 _ => by
          obtain ⟨hu2pc, hu2_21, hnxt'L, hnxt'M, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ := hP2
          have hstN := symRun_reloc p2NextSym p2IndepNext hsubNext u2 hu2pc (by simp [Result.obligs, p2NextSym.res, Oblig.all])
          set v := p2NextSym.res.st.toState u2 (p2NextSym.res.pc.eval u2 + ((lvlBase + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hv
          have hregN : RegsPreserved [.x5, .x9, .x18] u2 v := SymState.regsPreserved p2PresNext u2 _
          have hmemN : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil p2MemNext u2 _
          have hu2_9 : u2.getReg .x9 = BitVec.ofNat 64 h := (hreg2 .x9 (by decide)).trans hu1_9
          have hu2_18 : u2.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - h)) := (hreg2 .x18 (by decide)).trans hu1_18
          have hh1 : BitVec.ofNat 64 h + 1#64 = BitVec.ofNat 64 (h + 1) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          have hcnt_half : BitVec.ofNat 64 (2 ^ (8 - h)) >>> ((1#64 : Word).toNat % 64) =
              BitVec.ofNat 64 (2 ^ (8 - h) / 2) := by
            rw [show ((1#64 : Word).toNat % 64) = 1 from rfl]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
              Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1 = 2 by decide]
          refine ⟨v, 4, 4, le_rfl, Steps.of_eq hstN rfl rfl, ?_, ?_, ?_,
            (hregN .x21 (by decide)).trans hu2_21, hnxt'L, ?_, ?_,
            fun a ha => (hmemN a).trans (hmem2 a ha),
            by simp only [ExecCost.add, m] at hst2 ⊢; omega,
            by simp only [ExecCost.add, m, e] at hcyc2 ⊢; omega,
            by simp only [ExecCost.add, m, e] at hblk2 ⊢; omega,
            by simp only [ExecCost.add, m, e] at hcal2 ⊢; omega⟩
          · rw [hv, SymState.toState_pc]; dsimp only [p2NextSym.res, E.eval, CmpOp.eval, BinOp.eval]
            simp only [hu2_9, hh1]
            by_cases hlt8 : h + 1 < 8
            · have hult : (BitVec.ofNat 64 (h + 1)).ult 8#64 = true := by
                rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl, decide_eq_true hlt8]
              simp only [hlt8, hult, ↓reduceIte]; exact bv_reloc_off lvlBase _ _ _ rfl
            · have hult : (BitVec.ofNat 64 (h + 1)).ult 8#64 = false := by
                rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl, decide_eq_false hlt8]
              simp only [hlt8, hult, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off lvlBase _ _ _ rfl
          · rw [hv, SymState.toState_getReg]; dsimp only [p2NextSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu2_9, hh1]
          · rw [hv, SymState.toState_getReg]; dsimp only [p2NextSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu2_18, hcnt_half]
          · intro j hj; have h0 := hnxt'M j hj
            exact ⟨⟨(hmemN _).trans h0.1.1, (hmemN _).trans h0.1.2.1, (hmemN _).trans h0.1.2.2⟩, h0.2⟩
          · intro r hr
            rw [hregN r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide)),
              hreg2 r (fun h => hr (by simp only [bl3LvlClob, List.mem_cons] at h ⊢; rcases h with rfl | h; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))))]))
    refine hbind.conseq (by dsimp only [p2PreLoopSym.res]; rw [show m - 1 + 1 = m by omega]; omega) ?_
    rintro v nxt' c ⟨u1, nxt, c1, c2, ⟨c1', ⟨_, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
      ⟨hvpc, hv9, hv18, hv21, hnxt'L, hnxt'M, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq] at hst1 hcyc1 hblk1 hcal1
    refine ⟨hvpc, hv9, hv18, hv21, hnxt'L, hnxt'M, ?_, fun a ha => ?_,
      by dsimp only [ExecCost.add, p2PreLoopSym.res, m, e] at hst1 hst2 ⊢; omega,
      by dsimp only [ExecCost.add, p2PreLoopSym.res, m, e] at hcyc1 hcyc2 ⊢; omega,
      by dsimp only [ExecCost.add, m, e] at hblk1 hblk2 ⊢; omega,
      by dsimp only [ExecCost.add, m, e] at hcal1 hcal2 ⊢; omega⟩
    · intro r hr
      rw [hreg2 r hr,
        hreg1 r (fun h => hr (by simp only [bl3IdxClob, bl3LvlClob, List.mem_cons] at h ⊢; rcases h with rfl | h; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inr h))))),
        hregPL r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide))]
    · rw [hmem2 a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h := ha (0x50000 + 32 * 2 ^ (8 - h), 0x50000 + 32 * 2 ^ (9 - h)) (by simp)
              rcases h with h | h <;> [left; right] <;> omega
            · exact ha (sp.toNat - 80, sp.toNat - 64) (by simp)),
        hmem1 a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h := ha (0x50000 + 32 * 2 ^ (8 - h), 0x50000 + 32 * 2 ^ (9 - h)) (by simp)
              rcases h with h | h <;> [left; right] <;> omega),
        hmemPL a]
  -- Induction on `rem` (`0..7`)
  intro rem
  induction rem with
  | zero =>
    intro h cur acc s hh hcur hacc hpc hsp hs1 hs2 hs4 hs5 hsk hcurM haccM
    have hh7 : h = 7 := by omega
    subst hh7
    rw [buildL3LevelsM_succ_eq]
    have hstep := hOneLvl 7 (by decide) cur s hcur hpc hsp hs1 hs2 hs4 hs5 hsk hcurM
    have hbind := hstep.bind
      (ideal₂ := fun nxt' => buildL3LevelsM skSeed 0 8 nxt' (nxt' :: acc)) (m₂ := 0)
      (P₂ := fun v nxt' _ t lvls c0 => t = v ∧ lvls = (nxt' :: acc).reverse ∧ c0 = ExecCost.zero)
      (fun v nxt' _ _ _ => SimRun.of_steps_val _ (Steps.refl v))
    refine hbind.conseq (m₂ := l3LvlSteps 1 7) (by decide) ?_
    rintro t lvls c ⟨v, nxt', c1, c0, ⟨hvpc, _, _, _, hnxt'L, hnxt'M, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
      ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    have hmem' : MemEqOutside [(0x1000, 0x1060), (0x50000, 0x50000 + 32 * 2 ^ (9 - 7)), (sp.toNat - 80, sp.toNat - 64)] s t :=
      fun a ha => hmem1 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ha (0x1000, 0x1060) (by simp)
        · have h := ha (0x50000, 0x50000 + 32 * 2 ^ (9 - 7)) (by simp); rcases h with h | h <;> [left; right] <;> omega
        · exact ha (sp.toNat - 80, sp.toNat - 64) (by simp))
    refine ⟨by simpa using hvpc, ?_, hreg1, hmem',
      by dsimp only [ExecCost.add, ExecCost.zero, l3LvlSteps]; omega,
      by dsimp only [ExecCost.add, ExecCost.zero, l3LvlCycles]; omega,
      by dsimp only [ExecCost.add, ExecCost.zero, l3LvlCost]; omega,
      by dsimp only [ExecCost.add, ExecCost.zero, l3LvlCost]; omega⟩
    refine ⟨⟨by simp [hacc], fun k hk => ?_⟩, ⟨by simp [hacc], fun k hk => ?_⟩⟩
    · rw [L3Heap.level]; dsimp only; rw [List.reverse_cons, l3LvlLen_eq_l3LevelLen k hk]
      by_cases hk8 : k < 8
      · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hacc]; exact hk8)]
        obtain ⟨hlk, hmk⟩ := haccM k (by omega)
        refine ⟨hlk, fun j hj => ?_⟩
        have hpow : 4 ≤ 2 ^ (9 - k) := by show 2 ^ 2 ≤ 2 ^ (9 - k); exact Nat.pow_le_pow_right (by decide) (by omega)
        have hpow_le : 2 ^ (9 - k) ≤ 512 := by show 2 ^ (9 - k) ≤ 2 ^ 9; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hj_le : j < 2 ^ (9 - k) := lt_of_lt_of_le hj (l3LevelLen_le_pow9 k hk)
        have hslot_eq : ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)) =
            BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (9 - k) + j)) := by
          rw [show ADDR_L3_HEAP = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add]
        rw [hslot_eq]
        exact (hmk j hj).1.of_memEqOutside hmem'
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                          rcases hr with rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                          rcases hr with rfl | rfl | rfl <;>
                            (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                          rcases hr with rfl | rfl | rfl <;>
                            (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
      · have hkeq : k = 8 := by omega
        subst hkeq
        have hget : (acc.reverse ++ [nxt']).getD 8 [] = nxt' := by
          have hlenR : acc.reverse.length = 8 := by rw [List.length_reverse, hacc]
          rw [← hlenR, list_getD_append_eq]
        rw [hget]
        refine ⟨hnxt'L, fun j hj => ?_⟩
        have hslot_eq : ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 8) + j)) =
            BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (8 - 7) + j)) := by
          rw [show ADDR_L3_HEAP = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add]
        rw [hslot_eq]; exact (hnxt'M j hj).1
    · rw [L3Heap.level]; dsimp only; rw [List.reverse_cons]
      by_cases hk8 : k < 8
      · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hacc]; exact hk8)]
        obtain ⟨hlk, hmk⟩ := haccM k (by omega)
        exact ⟨hlk, fun j hj => (hmk j hj).2⟩
      · have hkeq : k = 8 := by omega
        subst hkeq
        have hget : (acc.reverse ++ [nxt']).getD 8 [] = nxt' := by
          have hlenR : acc.reverse.length = 8 := by rw [List.length_reverse, hacc]
          rw [← hlenR, list_getD_append_eq]
        rw [hget]; exact ⟨hnxt'L, fun j hj => by simpa [l3LvlExtra] using (hnxt'M j hj).2⟩
  | succ rem' ih =>
    intro h cur acc s hh hcur hacc hpc hsp hs1 hs2 hs4 hs5 hsk hcurM haccM
    have hh_lt : h < 7 := by omega
    have hpow_half : 2 ^ (8 - h) / 2 = 2 ^ (8 - (h + 1)) := by
      rw [show 8 - h = (8 - (h + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]
    rw [buildL3LevelsM_succ_eq]
    have hstep := hOneLvl h (by omega) cur s hcur hpc hsp hs1 hs2 hs4 hs5 hsk hcurM
    have hbind := hstep.bind
      (ideal₂ := fun nxt' => buildL3LevelsM skSeed (rem' + 1) (h + 1) nxt' (nxt' :: acc))
      (m₂ := l3LvlSteps (rem' + 1) (h + 1))
      (P₂ := fun v _ _ t lvls c2 =>
        t.pc = lvlBase + BitVec.ofNat 64 (4 * 53) ∧
        (L3HeapInMem t ⟨lvls⟩ ∧ L3HeapInMerkle ⟨lvls⟩) ∧
        RegsPreserved bl3LvlClob v t ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000, 0x50000 + 32 * 2 ^ (9 - (h + 1))),
          (sp.toNat - 80, sp.toNat - 64)] v t ∧
        c2.steps ≤ l3LvlSteps (rem' + 1) (h + 1) ∧
        c2.cycles ≤ l3LvlCycles (rem' + 1) (h + 1) ∧
        c2.blocks = l3LvlCost (rem' + 1) (h + 1) ∧
        c2.calls = l3LvlCost (rem' + 1) (h + 1))
      (fun v nxt' _ hP1 _ => by
        obtain ⟨hvpc, hv9, hv18, hv21, hnxt'L, hnxt'M, hreg1, hmem1, _, _, _, _⟩ := hP1
        rw [if_pos (by omega : h + 1 < 8)] at hvpc
        rw [hpow_half] at hv18
        exact ih (h + 1) nxt' (nxt' :: acc) v (by omega) hnxt'L (by simp [hacc]) hvpc
          ((hreg1 .x2 (by decide)).trans hsp) hv9 hv18 ((hreg1 .x20 (by decide)).trans hs4) hv21
          ⟨by rw [hmem1 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (left; simp only [BitVec.reduceToNat]; omega))]; exact hsk.1,
           by rw [hmem1 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (left; simp only [BitVec.reduceToNat]; omega))]; exact hsk.2⟩
          (fun j hj => by rw [show 9 - (h + 1) = 8 - h by omega]; exact (hnxt'M j hj).1)
          (fun k hk => by
            rw [List.reverse_cons]
            by_cases hkh : k ≤ h
            · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hacc]; omega)]
              obtain ⟨hlk, hmk⟩ := haccM k hkh
              refine ⟨hlk, fun j hj => ?_⟩
              have hpow : 2 ^ (9 - h) ≤ 2 ^ (9 - k) := Nat.pow_le_pow_right (by decide) (by omega)
              have hpow_le : 2 ^ (9 - k) ≤ 512 := by show 2 ^ (9 - k) ≤ 2 ^ 9; exact Nat.pow_le_pow_right (by decide) (by omega)
              have hj_le : j < 2 ^ (9 - k) := lt_of_lt_of_le hj (l3LevelLen_le_pow9 k (by omega))
              refine ⟨(hmk j hj).1.of_memEqOutside hmem1
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl | rfl <;>
                                  (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl | rfl <;>
                                  (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
                (hmk j hj).2⟩
            · have hkeq : k = h + 1 := by omega
              subst hkeq
              have hget : (acc.reverse ++ [nxt']).getD (h + 1) [] = nxt' := by
                have hlenR : acc.reverse.length = h + 1 := by rw [List.length_reverse, hacc]
                rw [← hlenR, list_getD_append_eq]
              rw [hget, show 9 - (h + 1) = 8 - h by omega]
              exact ⟨hnxt'L, fun j hj => ⟨(hnxt'M j hj).1, by simpa [l3LvlExtra] using (hnxt'M j hj).2⟩⟩))
    refine hbind.conseq (m₂ := l3LvlSteps (rem' + 1 + 1) h) (by dsimp only [l3LvlSteps]; omega) ?_
    rintro t lvls c ⟨v, nxt', c1, c2, ⟨_, _, _, _, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
      ⟨htpc, hhp, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    have hpow_le : 2 ^ (9 - (h + 1)) = 2 ^ (8 - h) := by congr 1; omega
    have hpow2 : 2 ^ (8 - h) ≤ 2 ^ (9 - h) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨htpc, hhp, fun r hr => (hreg2 r hr).trans (hreg1 r hr), fun a ha => ?_,
      by dsimp only [ExecCost.add, l3LvlSteps] at hst2 ⊢; omega,
      by dsimp only [ExecCost.add, l3LvlCycles] at hcyc2 ⊢; omega,
      by dsimp only [ExecCost.add, l3LvlCost] at hblk2 ⊢; omega,
      by dsimp only [ExecCost.add, l3LvlCost] at hcal2 ⊢; omega⟩
    rw [hmem2 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact ha (0x1000, 0x1060) (by simp)
          · have h := ha (0x50000, 0x50000 + 32 * 2 ^ (9 - h)) (by simp); rcases h with h | h <;> [left; right] <;> omega
          · exact ha (sp.toNat - 80, sp.toNat - 64) (by simp)),
      hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact ha (0x1000, 0x1060) (by simp)
          · have h := ha (0x50000, 0x50000 + 32 * 2 ^ (9 - h)) (by simp); rcases h with h | h <;> [left; right] <;> omega
          · exact ha (sp.toNat - 80, sp.toNat - 64) (by simp))]

end ShrincsGolfCandidate.M167_2832.Machine.L3HeapLevels
