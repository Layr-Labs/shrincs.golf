import ShrincsGolfCandidate.M167_2832.Machine.HtPadSubtreeProof
import ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
import ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

/-!
# `M167_2832` L3 Heap Leaf Loop & Shared Code Predicate (`L3HeapLeaves.lean`)

Method P2: builds ONLY the `htN 3 = 422` real leaves (`0..421`) at L3 heap slots `512..933`
(`422 * 933 = 393,726` blocks, `422 * 928 = 391,616` calls), then jumps at idx `34` to `bl3_levels_p2`.
Shared by BOTH `signImage` and `keygenImage` via `Bl3Code`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves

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
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.HtPadSubtreeProof
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Shared `Bl3Code` Predicate (`signImage` & `keygenImage`) -/

/-- Shared code predicate for `build_l3_heap` + Method P2 `bl3_levels_p2` in both `signImage` and `keygenImage`. -/
structure Bl3Code (image : Image) (baseHnm lvlBase : Word) : Prop where
  hc      : HtLeafCode image baseHnm
  bl3Pre  : CodeAt image (baseHnm + 0x520#64) (CODE_build_l3_heap.take 34)
  bl3Jmp  : ∀ s : MachineState, s.pc = baseHnm + 0x520#64 + BitVec.ofNat 64 (4 * 34) →
              ∃ off, fetch image s = some (.base (.JAL .x0 off)) ∧ s.pc + signExtend21 off = lvlBase
  bl3Post : CodeAt image (baseHnm + 0x520#64 + BitVec.ofNat 64 (4 * 66)) (CODE_build_l3_heap.drop 66)
  lvlPre  : CodeAt image lvlBase (CODE_sg_bl3_levels_p2.take 21)
  lvlBr   : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 22)) ((CODE_sg_bl3_levels_p2.drop 22).take 2)
  lvlJ25  : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 25)) ((CODE_sg_bl3_levels_p2.drop 25).take 1)
  lvlMid  : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 27)) ((CODE_sg_bl3_levels_p2.drop 27).take 14)
  lvlPost : CodeAt image (lvlBase + BitVec.ofNat 64 (4 * 42)) ((CODE_sg_bl3_levels_p2.drop 42).take 11)
  lvlHmm  : ∀ s : MachineState, s.pc = lvlBase + BitVec.ofNat 64 (4 * 21) →
              ∃ off, fetch image s = some (.base (.JAL .x1 off)) ∧ s.pc + signExtend21 off = baseHnm + 0x34#64
  lvlRep2 : ∃ rep2Base, Rep2At image rep2Base ∧
              ∀ s : MachineState, s.pc = lvlBase + BitVec.ofNat 64 (4 * 24) →
                ∃ off, fetch image s = some (.base (.JAL .x1 off)) ∧ s.pc + signExtend21 off = rep2Base
  lvlRep1 : ∃ rep1Base, Rep1At image rep1Base ∧
              ∀ s : MachineState, s.pc = lvlBase + BitVec.ofNat 64 (4 * 26) →
                ∃ off, fetch image s = some (.base (.JAL .x1 off)) ∧ s.pc + signExtend21 off = rep1Base
  lvlHps  : ∀ s : MachineState, s.pc = lvlBase + BitVec.ofNat 64 (4 * 41) →
              ∃ off, fetch image s = some (.base (.JAL .x1 off)) ∧ s.pc + signExtend21 off = baseHnm + 0x438#64
  lvlBack : ∀ s : MachineState, s.pc = lvlBase + BitVec.ofNat 64 (4 * 53) →
              ∃ off, fetch image s = some (.base (.JAL .x0 off)) ∧
                s.pc + signExtend21 off = baseHnm + 0x520#64 + BitVec.ofNat 64 (4 * 66)

theorem bl3Pre_sub {image : Image} {baseHnm lvlBase : Word} (bc : Bl3Code image baseHnm lvlBase)
    (a b : Nat) (hab : a + b ≤ 34) :
    CodeAt image (baseHnm + 0x520#64 + BitVec.ofNat 64 (4 * a)) ((CODE_build_l3_heap.drop a).take b) := by
  have h1 := CodeAt.sub bc.bl3Pre a b (by simp [CODE_build_l3_heap]; omega)
  have heq : ((CODE_build_l3_heap.take 34).drop a).take b = (CODE_build_l3_heap.drop a).take b := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rwa [heq] at h1

private def bl3LeafBranch : List (BitVec 32) := (CODE_build_l3_heap.drop 13).take 1
private def bl3LeafPrep   : List (BitVec 32) := (CODE_build_l3_heap.drop 14).take 6
private def bl3StoreLeaf  : List (BitVec 32) := (CODE_build_l3_heap.drop 26).take 8

shrincs_block bl3LeafBranchSym := symRun {} bl3LeafBranch 0x1000#64 5
shrincs_block bl3LeafPrepSym   := symRun {} bl3LeafPrep   0x1000#64 10
shrincs_block bl3StoreLeafSym  := symRun {} bl3StoreLeaf  0x1000#64 15

private theorem bl3IndepLeafBranch : allPcIndep bl3LeafBranch = true := rfl
private theorem bl3IndepLeafPrep   : allPcIndep bl3LeafPrep   = true := rfl
private theorem bl3IndepStoreLeaf  : allPcIndep bl3StoreLeaf  = true := rfl

def bl3LeafClob : List Reg := .x9 :: callerClob

private theorem bl3PresLeafBranch : regFilePreserved []         bl3LeafBranchSym.res.st.regs = true := rfl
private theorem bl3PresLeafPrep   : regFilePreserved callerClob bl3LeafPrepSym.res.st.regs   = true := rfl
private theorem bl3PresStoreLeaf  : regFilePreserved [.x5, .x9] bl3StoreLeafSym.res.st.regs  = true := rfl

private theorem bl3MemLeafBranch : bl3LeafBranchSym.res.st.mem = [] := rfl
private theorem bl3MemLeafPrep   : bl3LeafPrepSym.res.st.mem   = [] := rfl

/-! ### Exact Cost Helpers & Memory Ranges -/

def bl3Range (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000, 0x58000), (sp.toNat - 256, sp.toNat)]

/-- Per-leaf step/cycle upper bounds (`ht_leaf` at layer 3, `L = 22, W = 43, e = 1`). -/
def BL3_LEAF_STEPS  : Nat := 26200
def BL3_LEAF_CYCLES : Nat := 28100 + 933 * ORACLE_QUERY_RISCV_CYCLES

/-- Total `build_l3_heap` step/cycle upper bounds (Method P2: `422` leaves + `8` P2 levels + optional root). -/
def BL3_MAX_STEPS  : Nat := 422 * BL3_LEAF_STEPS + 50000
def BL3_MAX_CYCLES : Nat := 422 * BL3_LEAF_CYCLES + 50000 + 1000 * ORACLE_QUERY_RISCV_CYCLES

/-! ### BitVec & Memory Helpers -/

theorem bv_l3_slot (slot : Nat) (hs : slot < 1024) :
    ADDR_L3_HEAP + (BitVec.ofNat 64 slot <<< ((5#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 (0x50000 + 32 * slot) := by
  have h1 : BitVec.ofNat 64 slot <<< ((5#64 : Word).toNat % 64) = BitVec.ofNat 64 (32 * slot) := by
    rw [show ((5#64 : Word).toNat % 64) = 5 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, show (2 : Nat) ^ 5 = 32 by decide, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [h1, show ADDR_L3_HEAP = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add]

theorem bv_l3_slot2 (dst : Nat) (hd : dst < 512) :
    ADDR_L3_HEAP + (BitVec.ofNat 64 dst <<< ((6#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 (0x50000 + 64 * dst) := by
  have h1 : BitVec.ofNat 64 dst <<< ((6#64 : Word).toNat % 64) = BitVec.ofNat 64 (64 * dst) := by
    rw [show ((6#64 : Word).toNat % 64) = 6 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, show (2 : Nat) ^ 6 = 64 by decide, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [h1, show ADDR_L3_HEAP = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add]

theorem l3_slot_valid (slot off : Nat) (_hs : slot < 1024) (_ho : off ≤ 56) (ho8 : off % 8 = 0)
    (hhi : 0x50000 + 32 * slot + off + 8 ≤ 0x58000) :
    accessValid (BitVec.ofNat 64 (0x50000 + 32 * slot) + BitVec.ofNat 64 off) 8 = true := by
  rw [bv_ofNat_add]
  exact accessValid_of_nat _ 8
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

theorem nodeAt_store3 {s : MachineState} {baseAddr : Word} {nd : Node}
    (_hb : baseAddr.toNat + 24 ≤ 0x1000000)
    (hm : ∀ a, s.getMem a =
      if a = baseAddr + 16#64 then BitVec.ofNat 64 (nodeHiBit nd)
      else if a = baseAddr + 8#64 then nodeLo1 nd
      else if a = baseAddr then nodeLo0 nd
      else s.getMem a) :
    NodeAt s baseAddr nd := by
  have h0_8 : baseAddr ≠ baseAddr + 8#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at this; omega
  have h0_16 : baseAddr ≠ baseAddr + 16#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)] at this; omega
  have h8_16 : baseAddr + 8#64 ≠ baseAddr + 16#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl,
      show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hm baseAddr, if_neg h0_16, if_neg h0_8, if_pos rfl]
  · rw [hm (baseAddr + 8#64), if_neg h8_16, if_pos rfl]
  · rw [hm (baseAddr + 16#64), if_pos rfl]

theorem list_getD_append_lt {α : Type} (xs : List α) (x : α) (j : Nat) (d : α) (hj : j < xs.length) :
    (xs ++ [x]).getD j d = xs.getD j d := by
  simp [List.getD, List.getElem?_append_left hj]

theorem list_getD_append_eq {α : Type} (xs : List α) (x : α) (d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp [List.getD]

/-! ### Phase 1: Leaf Loop (`13..33`, `422` real leaves -> `buildL3LeavesM`) -/

theorem bl3LeafLoop_spec {image : Image} {baseHnm lvlBase : Word}
    (bc : Bl3Code image baseHnm lvlBase)
    (skSeed : BitVec 128)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100100 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000) :
    ∀ (rem : Nat) (acc : List Node) (s : MachineState),
      rem + 1 ≤ 422 →
      acc.length = 422 - (rem + 1) →
      s.pc = baseHnm + 0x520#64 + BitVec.ofNat 64 (4 * 13) →
      s.getReg .x2  = BitVec.ofNat 64 (sp.toNat - 64) →
      s.getReg .x9  = BitVec.ofNat 64 (422 - (rem + 1)) →
      s.getReg .x18 = 422#64 →
      s.getReg .x19 = 422#64 →
      s.getReg .x20 = ADDR_L3_HEAP →
      SkSeedInMem s skSeed →
      (∀ j < 422 - (rem + 1), NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) (acc.reverse.getD j 0) ∧
        InMerkle 1 (acc.reverse.getD j 0)) →
      SimRun image s (buildL3LeavesM skSeed (rem + 1) acc) ((rem + 1) * BL3_LEAF_STEPS)
        (fun t lvl0 c =>
          t.pc = baseHnm + 0x520#64 + BitVec.ofNat 64 (4 * 34) ∧
          lvl0.length = 422 ∧
          (∀ j < 422, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) (lvl0.getD j 0) ∧
            InMerkle 1 (lvl0.getD j 0)) ∧
          RegsPreserved bl3LeafClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000 + 32 * (512 + (422 - (rem + 1))), 0x58000),
            (sp.toNat - 256, sp.toNat - 64)] s t ∧
          c.steps ≤ (rem + 1) * BL3_LEAF_STEPS ∧
          c.cycles ≤ (rem + 1) * BL3_LEAF_CYCLES ∧
          c.blocks = (rem + 1) * 933 ∧
          c.calls = (rem + 1) * 928) := by
  set base := baseHnm + 0x520#64 with hbase
  have hcode : CodeAt image base (CODE_build_l3_heap.take 34) := bc.bl3Pre
  have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) bl3LeafBranch := by
    simpa [bl3LeafBranch, hbase] using bl3Pre_sub bc 13 1 (by decide)
  have hsubLP : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) bl3LeafPrep := by
    simpa [bl3LeafPrep, hbase] using bl3Pre_sub bc 14 6 (by decide)
  have hsubSL : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) bl3StoreLeaf := by
    simpa [bl3StoreLeaf, hbase] using bl3Pre_sub bc 26 8 (by decide)
  -- Helper: execute `bl3StoreLeaf` (`26..33`) storing `nd` at slot `512 + i`
  have hStoreLeaf : ∀ (i : Nat) (hi : i < 422) (nd : Node) (u : MachineState),
      u.pc = base + BitVec.ofNat 64 (4 * 26) →
      u.getReg .x9  = BitVec.ofNat 64 i →
      u.getReg .x18 = 422#64 →
      u.getReg .x20 = ADDR_L3_HEAP →
      u.getReg .x10 = nodeLo0 nd →
      u.getReg .x11 = nodeLo1 nd →
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) →
      ∃ v : MachineState,
        Steps image u 8 8 v ∧
        v.pc = base + BitVec.ofNat 64 (4 * (if i + 1 < 422 then 13 else 34)) ∧
        v.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
        NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (512 + i))) nd ∧
        RegsPreserved [.x5, .x9] u v ∧
        MemEqOutside [(0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1))] u v := by
    intro i hi nd u hupc hu9 hu18 hu20 hu10 hu11 hu12
    have hadd512 : BitVec.ofNat 64 i + 512#64 = BitVec.ofNat 64 (512 + i) := by
      rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, bv_ofNat_add]; congr 1; omega
    have hslot : ADDR_L3_HEAP + ((BitVec.ofNat 64 i + 512#64) <<< ((5#64 : Word).toNat % 64)) =
        BitVec.ofNat 64 (0x50000 + 32 * (512 + i)) := by
      rw [hadd512]; exact bv_l3_slot (512 + i) (by omega)
    have hoblSL : bl3StoreLeafSym.res.obligs u := by
      dsimp only [Result.obligs, bl3StoreLeafSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
      rw [hu9, hu20, hslot]
      exact ⟨l3_slot_valid (512 + i) 16 (by omega) (by decide) (by decide) (by omega),
        l3_slot_valid (512 + i) 8 (by omega) (by decide) (by decide) (by omega),
        by simpa using l3_slot_valid (512 + i) 0 (by omega) (by decide) (by decide) (by omega)⟩
    have hstSL := symRun_reloc bl3StoreLeafSym bl3IndepStoreLeaf hsubSL u hupc hoblSL
    set v := bl3StoreLeafSym.res.st.toState u (bl3StoreLeafSym.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)) with hv
    have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    refine ⟨v, Steps.of_eq hstSL rfl rfl, ?_, ?_, ?_, SymState.regsPreserved bl3PresStoreLeaf u _, ?_⟩
    · rw [hv, SymState.toState_pc]; dsimp only [bl3StoreLeafSym.res, E.eval, CmpOp.eval, BinOp.eval]
      simp only [hu9, hu18, hi1]
      by_cases hlt : i + 1 < 422
      · have hult : (BitVec.ofNat 64 (i + 1)).ult 422#64 = true := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (422#64 : Word).toNat = 422 from rfl, decide_eq_true hlt]
        simp only [hlt, hult, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · have hult : (BitVec.ofNat 64 (i + 1)).ult 422#64 = false := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (422#64 : Word).toNat = 422 from rfl, decide_eq_false hlt]
        simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · rw [hv, SymState.toState_getReg]; dsimp only [bl3StoreLeafSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hu9, hi1]
    · apply nodeAt_store3 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      intro a
      rw [hv, SymState.toState_getMem]; dsimp only [bl3StoreLeafSym.res, memEval, Addr.eval, E.eval, BinOp.eval]
      simp only [hu9, hu20, hu10, hu11, hu12, hslot, BitVec.add_zero]
      split_ifs with h16 h8 h0 <;> rfl
    · apply SymState.memEqOutside u _
      intro kv hkv a ha
      have h0 := ha (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)) (by simp)
      dsimp only [bl3StoreLeafSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; have htn := congrArg BitVec.toNat heq;
         dsimp only [Addr.eval, E.eval, BinOp.eval] at htn;
         rw [hu9, hu20, hslot] at htn;
         first
           | rw [BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega)] at htn
           | (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at htn)
           | (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at htn);
         omega)
  -- Helper: ONE real leaf iteration (`13..21, 26..33`) for any `i < 422`
  have hOneLeaf : ∀ (i : Nat) (hi : i < 422) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 13) →
      s.getReg .x2  = BitVec.ofNat 64 (sp.toNat - 64) →
      s.getReg .x9  = BitVec.ofNat 64 i →
      s.getReg .x18 = 422#64 →
      s.getReg .x19 = 422#64 →
      s.getReg .x20 = ADDR_L3_HEAP →
      SkSeedInMem s skSeed →
      SimRun image s (htLeafM skSeed 3 0 i none) BL3_LEAF_STEPS
        (fun v rm c1 =>
          v.pc = base + BitVec.ofNat 64 (4 * (if i + 1 < 422 then 13 else 34)) ∧
          v.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
          NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (512 + i))) (merkleNodeOf 1 rm.1) ∧
          RegsPreserved bl3LeafClob s v ∧
          MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780),
            (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)),
            (sp.toNat - 256, sp.toNat - 64)] s v ∧
          c1.steps ≤ BL3_LEAF_STEPS ∧
          c1.cycles ≤ BL3_LEAF_CYCLES ∧
          c1.blocks = 933 ∧ c1.calls = 928) := by
    intro i hi s hpc hsp hs1 hs2 hs3 hs4 hsk
    have hstBr := symRun_reloc bl3LeafBranchSym bl3IndepLeafBranch hsubBr s hpc
      (by dsimp only [Result.obligs, bl3LeafBranchSym.res, Oblig.all])
    set u0 := bl3LeafBranchSym.res.st.toState s (bl3LeafBranchSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hu0
    have hregBr : RegsPreserved [] s u0 := SymState.regsPreserved bl3PresLeafBranch s _
    have hmemBr : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil bl3MemLeafBranch s _
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 14) := by
      rw [hu0, SymState.toState_pc]; dsimp only [bl3LeafBranchSym.res, E.eval, CmpOp.eval]
      simp only [hs1, hs3]
      have hge : (!((BitVec.ofNat 64 i).ult 422#64)) = false := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (422#64 : Word).toNat = 422 from rfl,
          decide_eq_true hi]; rfl
      simp only [hge, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    have hstLP := symRun_reloc bl3LeafPrepSym bl3IndepLeafPrep hsubLP u0 hu0pc
      (by dsimp only [Result.obligs, bl3LeafPrepSym.res, Oblig.all])
    set u1 := bl3LeafPrepSym.res.st.toState u0 (bl3LeafPrepSym.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 20) := by
      rw [hu1, SymState.toState_pc]; dsimp only [bl3LeafPrepSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregLP : RegsPreserved callerClob u0 u1 := SymState.regsPreserved bl3PresLeafPrep u0 _
    have hmemLP : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil bl3MemLeafPrep u0 _
    have hf_hcall : fetch image u1 = some (.base (.JAL .x1 0x1ffbc8#21)) := by
      rw [CodeAt.fetch_at hcode 20 0xbc9ff0ef#32 rfl u1 hu1pc]; rfl
    have hcall := Steps.of_jal_ra hf_hcall
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffbc8#21) with hu2
    have hu2pc : u2.pc = baseHnm + 0x138#64 := by
      change u1.pc + signExtend21 0x1ffbc8#21 = baseHnm + 0x138#64
      rw [hu1pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (baseHnm + ·) (by decide)
    have hleaf := htLeaf_spec bc.hc skSeed 3 0 i none (by decide) (by omega)
      (BitVec.ofNat 64 (sp.toNat - 64))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) u2 hu2pc
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hregLP .x2 (by decide), hregBr .x2 (by decide), hsp])
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu1, SymState.toState_getReg]; rfl)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu1, SymState.toState_getReg]; rfl)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu1, SymState.toState_getReg]; dsimp only [bl3LeafPrepSym.res, RegFile.get, E.eval]
          rw [hregBr .x9 (by decide), hs1])
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu1, SymState.toState_getReg]; rfl)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu1, SymState.toState_getReg]; rfl)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu1, SymState.toState_getReg]; rfl)
      ⟨by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemLP, hmemBr]; exact hsk.1,
       by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemLP, hmemBr]; exact hsk.2⟩
      (fun _ h => by cases h)
    have hrunL := SimRun.steps_then ((hstBr.trans hstLP).trans hcall) hleaf
    have hfinL := SimRun.then_exists_steps hrunL (k := 9)
      (Q := fun v rm c1 =>
        v.pc = base + BitVec.ofNat 64 (4 * (if i + 1 < 422 then 13 else 34)) ∧
        v.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
        NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (512 + i))) (merkleNodeOf 1 rm.1) ∧
        RegsPreserved bl3LeafClob s v ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780),
          (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)),
          (sp.toNat - 256, sp.toNat - 64)] s v ∧
        c1.steps ≤ BL3_LEAF_STEPS ∧ c1.cycles ≤ BL3_LEAF_CYCLES ∧
        c1.blocks = 933 ∧ c1.calls = 928)
      (fun u3 rm c1 hP1 _ => by
        obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, _, _, hregL, hmemL, hstL, hcycL, hblkL, hcalL⟩, _, rfl⟩ := hP1
        rw [show htLeafExtra 3 = 1 from rfl] at hu3_10 hu3_11 hu3_12 hcycL hblkL hcalL
        have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 21) := by
          rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc,
            BitVec.add_assoc, show BitVec.ofNat 64 (4 * 20) + 4#64 = BitVec.ofNat 64 (4 * 21) from by decide,
            bv_ret_align hcode 21]
        have hf_j26 : fetch image u3 = some (.base (.JAL .x0 0x000014#21)) := by
          rw [CodeAt.fetch_at hcode 21 0x0140006f#32 rfl u3 hu3pc']; rfl
        have hj26 := Steps.of_j hf_j26
        set u4 := u3.setPC (u3.pc + signExtend21 0x000014#21) with hu4
        have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 26) := by
          change u3.pc + signExtend21 0x000014#21 = base + BitVec.ofNat 64 (4 * 26)
          rw [hu3pc', BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
        have hreg_s_u3 : RegsPreserved callerClob s u3 := fun r hr => by
          have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
          rw [hregL r hr, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1,
            hregLP r hr, hregBr r (by simp)]
        obtain ⟨v, hstSL, hvpc, hv9, hndi, hregSL, hmemSL⟩ := hStoreLeaf i hi (merkleNodeOf 1 rm.1) u4
          hu4pc (by rw [hu4, MachineState.getReg_setPC, hreg_s_u3 .x9 (by decide), hs1])
          (by rw [hu4, MachineState.getReg_setPC, hreg_s_u3 .x18 (by decide), hs2])
          (by rw [hu4, MachineState.getReg_setPC, hreg_s_u3 .x20 (by decide), hs4])
          (by rw [hu4, MachineState.getReg_setPC]; exact hu3_10)
          (by rw [hu4, MachineState.getReg_setPC]; exact hu3_11)
          (by rw [hu4, MachineState.getReg_setPC]; exact hu3_12)
        refine ⟨v, 9, 9, le_rfl, Steps.of_eq (hj26.trans hstSL) rfl rfl,
          hvpc, hv9, hndi, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr
          have hrSL : r ∉ [Reg.x5, Reg.x9] := fun h => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)
          have hr0 : r ∉ callerClob := fun h => hr (List.mem_cons_of_mem _ h)
          rw [hregSL r hrSL, hu4, MachineState.getReg_setPC, hreg_s_u3 r hr0]
        · intro a ha
          rw [hmemSL a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
                exact ha (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)) (by simp)),
            hu4, MachineState.getMem_setPC,
            hmemL a (fun r hr => by
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, htlRange,
                List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ha (0x1000, 0x1060) (by simp)
              · exact ha (0x1600, 0x1780) (by simp)
              · have hsp_out := ha (sp.toNat - 256, sp.toNat - 64) (by simp)
                rw [bv_ofNat_toNat_of_lt (by omega)] at *
                rcases hsp_out with h | h <;> [left; right] <;> omega),
            hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemLP, hmemBr]
        · dsimp only [ExecCost.add, bl3LeafBranchSym.res, bl3LeafPrepSym.res, BL3_LEAF_STEPS]
          simp only [htL, htW] at hstL; omega
        · dsimp only [ExecCost.add, bl3LeafBranchSym.res, bl3LeafPrepSym.res, BL3_LEAF_CYCLES]
          simp only [htL, htW, Nat.mul_add, Nat.add_mul] at hcycL ⊢; omega
        · dsimp only [ExecCost.add]; simp only [htL, htW] at hblkL; omega
        · dsimp only [ExecCost.add]; simp only [htL, htW] at hcalL; omega)
    exact hfinL.conseq (by dsimp only [bl3LeafBranchSym.res, bl3LeafPrepSym.res, BL3_LEAF_STEPS]; simp only [htL, htW]; omega)
      (fun _ _ _ h _ => h)
  -- Main induction on `rem`
  intro rem
  induction rem with
  | zero =>
    intro acc s _ hlen hpc hsp hs1 hs2 hs3 hs4 hsk hnodes
    have hi_eq : 422 - (0 + 1) = 421 := rfl
    rw [hi_eq] at hlen hs1 hnodes ⊢
    rw [buildL3LeavesM]; dsimp only
    have h1 := hOneLeaf 421 (by decide) s hpc hsp hs1 hs2 hs3 hs4 hsk
    have hbind := h1.bind (ideal₂ := fun rm => buildL3LeavesM skSeed 0 (merkleNodeOf (htLeafExtra 3) rm.1 :: acc)) (m₂ := 0)
      (P₂ := fun u rm _ t lvl0 c0 => t = u ∧ lvl0 = (merkleNodeOf 1 rm.1 :: acc).reverse ∧ c0 = ExecCost.zero)
      (fun u rm _ _ _ => SimRun.of_steps_val _ (Steps.refl u))
    refine hbind.conseq (by simp) ?_
    rintro t lvl0 c ⟨u, rm, c1, c0, ⟨hupc, _, hnd421, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    have hmem' : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000 + 32 * (512 + 421), 0x58000),
        (sp.toNat - 256, sp.toNat - 64)] s t := fun a ha =>
      hmem1 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ha (0x1000, 0x1060) (by simp)
        · exact ha (0x1600, 0x1780) (by simp)
        · have h := ha (0x50000 + 32 * (512 + 421), 0x58000) (by simp); rcases h with h | h <;> [left; right] <;> omega
        · exact ha (sp.toNat - 256, sp.toNat - 64) (by simp))
    refine ⟨by simpa using hupc, by simp [hlen], ?_, hreg1, hmem',
      by simp [ExecCost.add, ExecCost.zero]; omega,
      by simp [ExecCost.add, ExecCost.zero]; omega,
      by simp [ExecCost.add, ExecCost.zero, hblk1],
      by simp [ExecCost.add, ExecCost.zero, hcal1]⟩
    intro j hj
    rw [List.reverse_cons]
    by_cases hj421 : j < 421
    · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hlen]; exact hj421)]
      refine ⟨(hnodes j hj421).1.of_memEqOutside hmem'
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl <;>
                          (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl <;>
                          (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
        (hnodes j hj421).2⟩
    · have hjeq : j = 421 := by omega
      subst hjeq
      have hget : (acc.reverse ++ [merkleNodeOf 1 rm.1]).getD 421 0 = merkleNodeOf 1 rm.1 := by
        have hlenR : acc.reverse.length = 421 := by rw [List.length_reverse, hlen]
        rw [← hlenR, list_getD_append_eq]
      rw [hget]; exact ⟨hnd421, inMerkle_merkleNodeOf 1 rm.1⟩
  | succ rem' ih =>
    intro acc s hrem hlen hpc hsp hs1 hs2 hs3 hs4 hsk hnodes
    set i := 422 - (rem' + 1 + 1) with hi_def
    have hi_lt : i < 421 := by omega
    have hi1_eq : 422 - (rem' + 1) = i + 1 := by omega
    rw [buildL3LeavesM]; dsimp only
    rw [show htN 3 - (rem' + 1 + 1) = i from hi_def.symm]
    have h1 := hOneLeaf i (by omega) s hpc hsp hs1 hs2 hs3 hs4 hsk
    have hbind := h1.bind
      (ideal₂ := fun rm => buildL3LeavesM skSeed (rem' + 1) (merkleNodeOf (htLeafExtra 3) rm.1 :: acc))
      (m₂ := (rem' + 1) * BL3_LEAF_STEPS)
      (P₂ := fun u _ _ t lvl0 c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 34) ∧
        lvl0.length = 422 ∧
        (∀ j < 422, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) (lvl0.getD j 0) ∧
          InMerkle 1 (lvl0.getD j 0)) ∧
        RegsPreserved bl3LeafClob u t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000 + 32 * (512 + (i + 1)), 0x58000),
          (sp.toNat - 256, sp.toNat - 64)] u t ∧
        c2.steps ≤ (rem' + 1) * BL3_LEAF_STEPS ∧
        c2.cycles ≤ (rem' + 1) * BL3_LEAF_CYCLES ∧
        c2.blocks = (rem' + 1) * 933 ∧
        c2.calls = (rem' + 1) * 928)
      (fun u rm _ hP1 _ => by
        obtain ⟨hupc, hu9, hndi, hreg1, hmem1, _, _, _, _⟩ := hP1
        have hrec := ih (merkleNodeOf 1 rm.1 :: acc) u (by omega)
          (by simp [hlen, hi1_eq]) (by simpa [show i + 1 < 422 by omega] using hupc)
          (by rw [hreg1 .x2 (by decide), hsp])
          (by rw [hi1_eq]; exact hu9)
          (by rw [hreg1 .x18 (by decide), hs2])
          (by rw [hreg1 .x19 (by decide), hs3])
          (by rw [hreg1 .x20 (by decide), hs4])
          (hsk.of_memEqOutside hmem1
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl <;> (left; omega))
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl <;> (left; omega)))
          (fun j hj => by
            rw [List.reverse_cons]
            by_cases hji : j < i
            · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hlen]; exact hji)]
              refine ⟨(hnodes j hji).1.of_memEqOutside hmem1
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl | rfl | rfl <;>
                                  (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl | rfl | rfl <;>
                                  (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
                (hnodes j hji).2⟩
            · have hjeq : j = i := by omega
              subst hjeq
              have hget : (acc.reverse ++ [merkleNodeOf 1 rm.1]).getD i 0 = merkleNodeOf 1 rm.1 := by
                have hlenR : acc.reverse.length = i := by rw [List.length_reverse, hlen]
                rw [← hlenR, list_getD_append_eq]
              rw [hget]; exact ⟨hndi, inMerkle_merkleNodeOf 1 rm.1⟩)
        simpa only [hi1_eq, htLeafExtra] using hrec)
    refine hbind.conseq (by simp only [Nat.add_mul, Nat.one_mul]; omega) ?_
    rintro t lvl0 c ⟨u, rm, c1, c2, ⟨_, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
      ⟨htpc, hlen', hnds', hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    refine ⟨htpc, hlen', hnds', fun r hr => (hreg2 r hr).trans (hreg1 r hr), fun a ha => ?_,
      (by dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hst2 ⊢; omega),
      (by dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hcyc2 ⊢; omega),
      (by dsimp only [ExecCost.add]; omega),
      (by dsimp only [ExecCost.add]; omega)⟩
    rw [hmem2 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ha (0x1000, 0x1060) (by simp)
          · exact ha (0x1600, 0x1780) (by simp)
          · have h := ha (0x50000 + 32 * (512 + i), 0x58000) (by simp); rcases h with h | h <;> [left; right] <;> omega
          · exact ha (sp.toNat - 256, sp.toNat - 64) (by simp)),
      hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ha (0x1000, 0x1060) (by simp)
          · exact ha (0x1600, 0x1780) (by simp)
          · have h := ha (0x50000 + 32 * (512 + i), 0x58000) (by simp); rcases h with h | h <;> [left; right] <;> omega
          · exact ha (sp.toNat - 256, sp.toNat - 64) (by simp))]

end ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
