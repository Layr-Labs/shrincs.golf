import ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
import ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
import ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

/-!
# `M167_2832` L3 Heap Leaf Loop (`L3HeapLeaves.lean`)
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
open ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def bl3LeafHead  : List (BitVec 32) := (CODE_build_l3_heap.drop 7).take 4
private def bl3LeafPrep  : List (BitVec 32) := (CODE_build_l3_heap.drop 11).take 3
private def bl3StoreLeaf : List (BitVec 32) := (CODE_build_l3_heap.drop 17).take 6

shrincs_block bl3LeafHeadSym  := symRun {} bl3LeafHead  0x1000#64 8
shrincs_block bl3LeafPrepSym  := symRun {} bl3LeafPrep  0x1000#64 6
shrincs_block bl3StoreLeafSym := symRun {} bl3StoreLeaf 0x1000#64 12

private theorem bl3IndepLeafHead  : allPcIndep bl3LeafHead  = true := rfl
private theorem bl3IndepLeafPrep  : allPcIndep bl3LeafPrep  = true := rfl
private theorem bl3IndepStoreLeaf : allPcIndep bl3StoreLeaf = true := rfl

def bl3LeafClob : List Reg := .x9 :: .x21 :: callerClob

private theorem bl3PresLeafHead  : regFilePreserved callerClob          bl3LeafHeadSym.res.st.regs  = true := rfl
private theorem bl3PresLeafPrep  : regFilePreserved [.x13, .x14, .x15]  bl3LeafPrepSym.res.st.regs  = true := rfl
private theorem bl3PresStoreLeaf : regFilePreserved [.x9, .x21]         bl3StoreLeafSym.res.st.regs = true := rfl

private theorem bl3MemLeafHead : bl3LeafHeadSym.res.st.mem = [] := rfl
private theorem bl3MemLeafPrep : bl3LeafPrepSym.res.st.mem = [] := rfl

/-! ### Exact Cost Helpers & Memory Ranges -/

def bl3Range (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000, 0x58000), (sp.toNat - 256, sp.toNat)]

def l3LeafBlocks : Nat → Nat
  | 0 => 0
  | rem + 1 => (if 512 - (rem + 1) < htN 3 then 932 else 7) + l3LeafBlocks rem

def l3LeafCalls : Nat → Nat
  | 0 => 0
  | rem + 1 => (if 512 - (rem + 1) < htN 3 then 927 else 2) + l3LeafCalls rem

theorem l3LeafBlocks_512 : l3LeafBlocks 512 = 393934 := by decide
theorem l3LeafCalls_512  : l3LeafCalls  512 = 391374 := by decide

/-- Per-leaf cycle upper bound (`ht_leaf` at layer 3 dominates `ht_pad_leaf`). -/
def BL3_LEAF_STEPS  : Nat := 26192
def BL3_LEAF_CYCLES : Nat := 8633 + (462 + 22 * ORACLE_QUERY_RISCV_CYCLES) * 42 + 8 * ORACLE_QUERY_RISCV_CYCLES

/-- Total `build_l3_heap` step/cycle upper bounds. -/
def BL3_MAX_STEPS  : Nat := 512 * BL3_LEAF_STEPS + 510 * 82 + 120
def BL3_MAX_CYCLES : Nat := 512 * BL3_LEAF_CYCLES + 510 * (85 + 2 * ORACLE_QUERY_RISCV_CYCLES) + 120 + ORACLE_QUERY_RISCV_CYCLES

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


/-! ### Phase 1: Leaf Loop (`7..22`, `rem' + 1` leaves -> `buildL3LeavesM`) -/

theorem bl3LeafLoop_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100100 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000) :
    ∀ (rem : Nat) (acc : List Node) (s : MachineState),
      rem + 1 ≤ 512 →
      acc.length = 512 - (rem + 1) →
      s.pc = baseHnm + 0x3bc#64 + BitVec.ofNat 64 (4 * 7) →
      s.getReg .x2  = BitVec.ofNat 64 (sp.toNat - 64) →
      s.getReg .x9  = BitVec.ofNat 64 (512 - (rem + 1)) →
      s.getReg .x18 = 512#64 →
      s.getReg .x19 = 422#64 →
      s.getReg .x21 = BitVec.ofNat 64 (0x50000 + 32 * (512 + (512 - (rem + 1)))) →
      SkSeedInMem s skSeed →
      (∀ j < 512 - (rem + 1), NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) (acc.reverse.getD j 0) ∧
        InMerkle 0 (acc.reverse.getD j 0)) →
      SimRun image s (buildL3LeavesM skSeed (rem + 1) acc) ((rem + 1) * BL3_LEAF_STEPS)
        (fun t lvl0 c =>
          t.pc = baseHnm + 0x3bc#64 + BitVec.ofNat 64 (4 * 23) ∧
          lvl0.length = 512 ∧
          (∀ j < 512, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) (lvl0.getD j 0) ∧
            InMerkle 0 (lvl0.getD j 0)) ∧
          RegsPreserved bl3LeafClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000 + 32 * (512 + (512 - (rem + 1))), 0x58000),
            (sp.toNat - 256, sp.toNat - 64)] s t ∧
          c.steps ≤ (rem + 1) * BL3_LEAF_STEPS ∧
          c.cycles ≤ (rem + 1) * BL3_LEAF_CYCLES ∧
          c.blocks = l3LeafBlocks (rem + 1) ∧
          c.calls = l3LeafCalls (rem + 1)) := by
  set base := baseHnm + 0x3bc#64 with hbase
  have hcode : CodeAt image base CODE_build_l3_heap := hc.bl3
  have hsubHd : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) bl3LeafHead := by
    simpa [bl3LeafHead] using CodeAt.sub hcode 7 4 (by decide)
  have hsubLP : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) bl3LeafPrep := by
    simpa [bl3LeafPrep] using CodeAt.sub hcode 11 3 (by decide)
  have hsubSL : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) bl3StoreLeaf := by
    simpa [bl3StoreLeaf] using CodeAt.sub hcode 17 6 (by decide)
  -- Helper: execute `bl3StoreLeaf` (`17..22`) storing `nd` at slot `512 + i` through `s5`
  have hStoreLeaf : ∀ (i : Nat) (hi : i < 512) (nd : Node) (u : MachineState),
      u.pc = base + BitVec.ofNat 64 (4 * 17) →
      u.getReg .x9  = BitVec.ofNat 64 i →
      u.getReg .x18 = 512#64 →
      u.getReg .x21 = BitVec.ofNat 64 (0x50000 + 32 * (512 + i)) →
      u.getReg .x10 = nodeLo0 nd →
      u.getReg .x11 = nodeLo1 nd →
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) →
      ∃ v : MachineState,
        Steps image u 6 6 v ∧
        v.pc = base + BitVec.ofNat 64 (4 * (if i + 1 < 512 then 7 else 23)) ∧
        v.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
        v.getReg .x21 = BitVec.ofNat 64 (0x50000 + 32 * (512 + (i + 1))) ∧
        NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (512 + i))) nd ∧
        RegsPreserved [.x9, .x21] u v ∧
        MemEqOutside [(0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1))] u v := by
    intro i hi nd u hupc hu9 hu18 hu21 hu10 hu11 hu12
    have hoblSL : bl3StoreLeafSym.res.obligs u := by
      dsimp only [Result.obligs, bl3StoreLeafSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
      rw [hu21]
      exact ⟨l3_slot_valid (512 + i) 16 (by omega) (by decide) (by decide) (by omega),
        l3_slot_valid (512 + i) 8 (by omega) (by decide) (by decide) (by omega),
        by simpa using l3_slot_valid (512 + i) 0 (by omega) (by decide) (by decide) (by omega)⟩
    have hstSL := symRun_reloc bl3StoreLeafSym bl3IndepStoreLeaf hsubSL u hupc hoblSL
    set v := bl3StoreLeafSym.res.st.toState u (bl3StoreLeafSym.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hv
    have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hs32 : BitVec.ofNat 64 (0x50000 + 32 * (512 + i)) + 32#64 = BitVec.ofNat 64 (0x50000 + 32 * (512 + (i + 1))) := by
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    refine ⟨v, Steps.of_eq hstSL rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved bl3PresStoreLeaf u _, ?_⟩
    · rw [hv, SymState.toState_pc]; dsimp only [bl3StoreLeafSym.res, E.eval, CmpOp.eval, BinOp.eval]
      simp only [hu9, hu18, hi1]
      by_cases hlt : i + 1 < 512
      · have hult : (BitVec.ofNat 64 (i + 1)).ult 512#64 = true := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (512#64 : Word).toNat = 512 from rfl, decide_eq_true hlt]
        simp only [hlt, hult, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · have hult : (BitVec.ofNat 64 (i + 1)).ult 512#64 = false := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (512#64 : Word).toNat = 512 from rfl, decide_eq_false hlt]
        simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · rw [hv, SymState.toState_getReg]; dsimp only [bl3StoreLeafSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hu9, hi1]
    · rw [hv, SymState.toState_getReg]; dsimp only [bl3StoreLeafSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hu21, hs32]
    · apply nodeAt_store3 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      intro a
      rw [hv, SymState.toState_getMem]; dsimp only [bl3StoreLeafSym.res, memEval, Addr.eval, E.eval, BinOp.eval]
      simp only [hu21, hu10, hu11, hu12, BitVec.add_zero]
      split_ifs with h16 h8 h0 <;> rfl
    · apply SymState.memEqOutside u _
      intro kv hkv a ha
      have h0 := ha (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)) (by simp)
      dsimp only [bl3StoreLeafSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; have htn := congrArg BitVec.toNat heq;
         dsimp only [Addr.eval, E.eval, BinOp.eval] at htn;
         rw [hu21] at htn;
         first
           | rw [BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega)] at htn
           | (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at htn)
           | (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at htn)
           | rw [bv_ofNat_toNat_of_lt (by omega)] at htn;
         omega)
  -- Main induction on `rem`
  intro rem
  induction rem with
  | zero =>
    -- Last leaf `i = 511` (`≥ 422 = htN 3`, so pad leaf)
    intro acc s _ hlen hpc hsp hs1 hs2 hs3 hs5 hsk hnodes
    have hi_eq : 512 - (0 + 1) = 511 := rfl
    rw [hi_eq] at hlen hs1 hs5 hnodes ⊢
    rw [buildL3LeavesM]; dsimp only; rw [if_neg (by decide : ¬511 < htN 3)]
    -- Head `7..10` (args + branch) -> `16` (`511 ≥ 422`)
    have hstBr := symRun_reloc bl3LeafHeadSym bl3IndepLeafHead hsubHd s hpc
      (by dsimp only [Result.obligs, bl3LeafHeadSym.res, Oblig.all])
    set u0 := bl3LeafHeadSym.res.st.toState s (bl3LeafHeadSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hu0
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 16) := by
      rw [hu0, SymState.toState_pc]; dsimp only [bl3LeafHeadSym.res, E.eval, CmpOp.eval]
      simp only [hs1, hs3, show (!((511#64 : Word).ult 422#64)) = true from by decide, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hregBr : RegsPreserved callerClob s u0 := SymState.regsPreserved bl3PresLeafHead s _
    have hmemBr : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil bl3MemLeafHead s _
    -- `jal ht_pad_leaf` (`16`)
    have hf_hcall : fetch image u0 = some (.base (.JAL .x1 0x1fff50#21)) := by
      rw [CodeAt.fetch_at hcode 16 0xf51ff0ef#32 rfl u0 hu0pc]; rfl
    have hcall := Steps.of_jal_ra hf_hcall
    set u2 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 0x1fff50#21) with hu2
    have hu2pc : u2.pc = baseHnm + 0x34c#64 := by
      change u0.pc + signExtend21 0x1fff50#21 = baseHnm + 0x34c#64
      rw [hu0pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (baseHnm + ·) (by decide)
    have hpad := htPadLeaf_spec hc skSeed 3 0 511 (by decide) (by decide) u2
      (BitVec.ofNat 64 (sp.toNat - 64))
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hregBr .x2 (by decide), hsp])
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) hu2pc
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu0, SymState.toState_getReg]; rfl)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu0, SymState.toState_getReg]; rfl)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu0, SymState.toState_getReg]; dsimp only [bl3LeafHeadSym.res, RegFile.get, E.eval]
          rw [hs1])
      ⟨by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemBr]; exact hsk.1,
       by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemBr]; exact hsk.2⟩
    have hrunPad := SimRun.steps_then (hstBr.trans hcall) hpad
    have hfin := SimRun.then_exists_steps hrunPad (k := 6)
      (Q := fun v raw c =>
        v.pc = base + BitVec.ofNat 64 (4 * 23) ∧
        (merkleNodeOf 0 raw :: acc).reverse.length = 512 ∧
        (∀ j < 512, NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) ((merkleNodeOf 0 raw :: acc).reverse.getD j 0) ∧
          InMerkle 0 ((merkleNodeOf 0 raw :: acc).reverse.getD j 0)) ∧
        RegsPreserved bl3LeafClob s v ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000 + 32 * (512 + 511), 0x58000),
          (sp.toNat - 256, sp.toNat - 64)] s v ∧
        c.steps ≤ BL3_LEAF_STEPS ∧
        c.cycles ≤ BL3_LEAF_CYCLES ∧
        c.blocks = 7 ∧ c.calls = 2)
      (fun u3 raw c1 hP1 _ => by
        obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, hregPad, hmemPad, hstP, hcycP, hblkP, hcalP⟩, _, rfl⟩ := hP1
        rw [show htLeafExtra 3 = 0 from rfl] at hu3_10 hu3_11 hu3_12 hcycP hblkP hcalP
        have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 17) := by
          rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc,
            BitVec.add_assoc, show BitVec.ofNat 64 (4 * 16) + 4#64 = BitVec.ofNat 64 (4 * 17) from by decide,
            bv_ret_align hcode 17]
        have hreg_s_u3 : RegsPreserved callerClob s u3 := fun r hr => by
          have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
          rw [hregPad r hr, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1,
            hregBr r hr]
        obtain ⟨v, hstSL, hvpc, _, _, hnd511, hregSL, hmemSL⟩ := hStoreLeaf 511 (by decide) (merkleNodeOf 0 raw) u3
          hu3pc' (by rw [hreg_s_u3 .x9 (by decide), hs1])
          (by rw [hreg_s_u3 .x18 (by decide), hs2]) (by rw [hreg_s_u3 .x21 (by decide), hs5])
          hu3_10 hu3_11 hu3_12
        have hmem_s_u3 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (sp.toNat - 256, sp.toNat - 64)] s u3 := fun a ha => by
          rw [hmemPad a (fun r hr => by
            simp only [hplRange, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · exact ha (0x1600, 0x1780) (by simp)
            · have hsp_out := ha (sp.toNat - 256, sp.toNat - 64) (by simp)
              rw [bv_ofNat_toNat_of_lt (by omega)] at *
              rcases hsp_out with h | h <;> [left; right] <;> omega),
            hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemBr]
        have hmem_s_v : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000 + 32 * (512 + 511), 0x58000),
            (sp.toNat - 256, sp.toNat - 64)] s v := fun a ha => by
          rw [hmemSL a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
            exact ha (0x50000 + 32 * (512 + 511), 0x58000) (by simp)),
            hmem_s_u3 a (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ha (0x1000, 0x1060) (by simp)
              · exact ha (0x1600, 0x1780) (by simp)
              · exact ha (sp.toNat - 256, sp.toNat - 64) (by simp))]
        refine ⟨v, 6, 6, le_rfl, hstSL, by simpa using hvpc, by simp [hlen], ?_, ?_, hmem_s_v, ?_, ?_,
          by dsimp only [ExecCost.add]; omega, by dsimp only [ExecCost.add]; omega⟩
        · intro j hj
          rw [List.reverse_cons]
          by_cases hj511 : j < 511
          · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hlen]; exact hj511)]
            refine ⟨(hnodes j hj511).1.of_memEqOutside hmem_s_v
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;>
                                (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;>
                                (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
              (hnodes j hj511).2⟩
          · have hjeq : j = 511 := by omega
            subst hjeq
            have hget : (acc.reverse ++ [merkleNodeOf 0 raw]).getD 511 0 = merkleNodeOf 0 raw := by
              have hlenR : acc.reverse.length = 511 := by rw [List.length_reverse, hlen]
              rw [← hlenR, list_getD_append_eq]
            rw [hget]; exact ⟨hnd511, inMerkle_merkleNodeOf 0 raw⟩
        · intro r hr
          have hrSL : r ∉ [Reg.x9, Reg.x21] := fun h => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> decide)
          have hr0 : r ∉ callerClob := fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          rw [hregSL r hrSL, hreg_s_u3 r hr0]
        · dsimp only [ExecCost.add, bl3LeafHeadSym.res, BL3_LEAF_STEPS]; omega
        · dsimp only [ExecCost.add, bl3LeafHeadSym.res, BL3_LEAF_CYCLES]; omega)
    have hbind := hfin.bind (ideal₂ := fun raw => buildL3LeavesM skSeed 0 (merkleNodeOf 0 raw :: acc)) (m₂ := 0)
      (P₂ := fun u raw _ t res c0 => t = u ∧ res = (merkleNodeOf 0 raw :: acc).reverse ∧ c0 = ExecCost.zero)
      (fun u raw _ _ _ => SimRun.of_steps_val _ (Steps.refl u))
    refine hbind.conseq (by dsimp only [bl3LeafHeadSym.res, BL3_LEAF_STEPS]; omega) ?_
    rintro t lvl0 c ⟨u, raw, c1, c0, ⟨hvpc, hlen', hnds', hreg', hmem', hst', hcyc', hblk', hcal'⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    exact ⟨hvpc, hlen', hnds', hreg', hmem',
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero, l3LeafBlocks]; simp [htN, hblk']),
      (by dsimp only [ExecCost.add, ExecCost.zero, l3LeafCalls]; simp [htN, hcal'])⟩
  | succ rem' ih =>
    intro acc s hrem hlen hpc hsp hs1 hs2 hs3 hs5 hsk hnodes
    set i := 512 - (rem' + 1 + 1) with hi_def
    have hi_lt : i < 511 := by omega
    have hi1_eq : 512 - (rem' + 1) = i + 1 := by omega
    have hBuild : buildL3LeavesM skSeed (rem' + 1 + 1) acc =
        (do let raw ← (if i < htN 3 then do let (r, _) ← htLeafM skSeed 3 0 i none; pure r else htPadLeafM skSeed 3 0 i)
            buildL3LeavesM skSeed (rem' + 1) (merkleNodeOf 0 raw :: acc)) := by
      rw [buildL3LeavesM]; by_cases h : i < htN 3 <;> simp [← hi_def, h, htLeafExtra, bind_assoc, pure_bind]
    rw [hBuild]
    -- Compute one leaf (`i < 422` -> `htLeafM`, else `htPadLeafM`), store at `512 + i`, loop back to `7`
    have hOneLeaf : SimRun image s
        (if i < htN 3 then do let (r, _) ← htLeafM skSeed 3 0 i none; pure r else htPadLeafM skSeed 3 0 i)
        BL3_LEAF_STEPS
        (fun u raw c1 =>
          u.pc = base + BitVec.ofNat 64 (4 * 7) ∧
          u.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
          u.getReg .x21 = BitVec.ofNat 64 (0x50000 + 32 * (512 + (i + 1))) ∧
          NodeAt u (BitVec.ofNat 64 (0x50000 + 32 * (512 + i))) (merkleNodeOf 0 raw) ∧
          RegsPreserved bl3LeafClob s u ∧
          MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780),
            (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)),
            (sp.toNat - 256, sp.toNat - 64)] s u ∧
          c1.steps ≤ BL3_LEAF_STEPS ∧
          c1.cycles ≤ BL3_LEAF_CYCLES ∧
          c1.blocks = (if i < htN 3 then 932 else 7) ∧
          c1.calls = (if i < htN 3 then 927 else 2)) := by
      have hstBr := symRun_reloc bl3LeafHeadSym bl3IndepLeafHead hsubHd s hpc
        (by dsimp only [Result.obligs, bl3LeafHeadSym.res, Oblig.all])
      set u0 := bl3LeafHeadSym.res.st.toState s (bl3LeafHeadSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hu0
      have hregBr : RegsPreserved callerClob s u0 := SymState.regsPreserved bl3PresLeafHead s _
      have hmemBr : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil bl3MemLeafHead s _
      have hu0_10 : u0.getReg .x10 = 3#64 := by rw [hu0, SymState.toState_getReg]; rfl
      have hu0_11 : u0.getReg .x11 = 0#64 := by rw [hu0, SymState.toState_getReg]; rfl
      have hu0_12 : u0.getReg .x12 = BitVec.ofNat 64 i := by
        rw [hu0, SymState.toState_getReg]; dsimp only [bl3LeafHeadSym.res, RegFile.get, E.eval]
        rw [hs1]
      by_cases hiN : i < htN 3
      · rw [if_pos hiN]
        have hi416 : i < 422 := by simpa [htN] using hiN
        have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 11) := by
          rw [hu0, SymState.toState_pc]; dsimp only [bl3LeafHeadSym.res, E.eval, CmpOp.eval]
          simp only [hs1, hs3]
          have hge : (!((BitVec.ofNat 64 i).ult 422#64)) = false := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (422#64 : Word).toNat = 422 from rfl,
              decide_eq_true hi416]; rfl
          simp only [hge, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        have hstLP := symRun_reloc bl3LeafPrepSym bl3IndepLeafPrep hsubLP u0 hu0pc
          (by dsimp only [Result.obligs, bl3LeafPrepSym.res, Oblig.all])
        set u1 := bl3LeafPrepSym.res.st.toState u0 (bl3LeafPrepSym.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hu1
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
          rw [hu1, SymState.toState_pc]; dsimp only [bl3LeafPrepSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregLP : RegsPreserved [.x13, .x14, .x15] u0 u1 := SymState.regsPreserved bl3PresLeafPrep u0 _
        have hmemLP : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil bl3MemLeafPrep u0 _
        have hf_hcall : fetch image u1 = some (.base (.JAL .x1 0x1ffd44#21)) := by
          rw [CodeAt.fetch_at hcode 14 0xd45ff0ef#32 rfl u1 hu1pc]; rfl
        have hcall := Steps.of_jal_ra hf_hcall
        set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffd44#21) with hu2
        have hu2pc : u2.pc = baseHnm + 0x138#64 := by
          change u1.pc + signExtend21 0x1ffd44#21 = baseHnm + 0x138#64
          rw [hu1pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
          exact congrArg (baseHnm + ·) (by decide)
        have hleaf := htLeaf_spec hc skSeed 3 0 i none (by decide) (by omega)
          (BitVec.ofNat 64 (sp.toNat - 64))
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) u2 hu2pc
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hregLP .x2 (by decide), hregBr .x2 (by decide), hsp])
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hregLP .x10 (by decide)]; exact hu0_10)
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hregLP .x11 (by decide)]; exact hu0_11)
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hregLP .x12 (by decide)]; exact hu0_12)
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
        have hfinL := SimRun.then_exists_steps hrunL (k := 7)
          (Q := fun v rm c1 =>
            v.pc = base + BitVec.ofNat 64 (4 * 7) ∧
            v.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
            v.getReg .x21 = BitVec.ofNat 64 (0x50000 + 32 * (512 + (i + 1))) ∧
            NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (512 + i))) (merkleNodeOf 0 rm.1) ∧
            RegsPreserved bl3LeafClob s v ∧
            MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780),
              (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)),
              (sp.toNat - 256, sp.toNat - 64)] s v ∧
            c1.steps ≤ BL3_LEAF_STEPS ∧ c1.cycles ≤ BL3_LEAF_CYCLES ∧
            c1.blocks = 932 ∧ c1.calls = 927)
          (fun u3 rm c1 hP1 _ => by
            obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, _, _, hregL, hmemL, hstL, hcycL, hblkL, hcalL⟩, _, rfl⟩ := hP1
            rw [show htLeafExtra 3 = 0 from rfl] at hu3_10 hu3_11 hu3_12 hcycL hblkL hcalL
            have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 15) := by
              rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc,
                BitVec.add_assoc, show BitVec.ofNat 64 (4 * 14) + 4#64 = BitVec.ofNat 64 (4 * 15) from by decide,
                bv_ret_align hcode 15]
            have hf_j17 : fetch image u3 = some (.base (.JAL .x0 0x000008#21)) := by
              rw [CodeAt.fetch_at hcode 15 0x0080006f#32 rfl u3 hu3pc']; rfl
            have hj17 := Steps.of_j hf_j17
            set u4 := u3.setPC (u3.pc + signExtend21 0x000008#21) with hu4
            have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 17) := by
              change u3.pc + signExtend21 0x000008#21 = base + BitVec.ofNat 64 (4 * 17)
              rw [hu3pc', BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
            have hreg_s_u3 : RegsPreserved callerClob s u3 := fun r hr => by
              have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
              have hrLP : r ∉ [Reg.x13, Reg.x14, Reg.x15] := fun h => hr (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl | rfl <;> decide)
              rw [hregL r hr, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1,
                hregLP r hrLP, hregBr r hr]
            obtain ⟨v, hstSL, hvpc, hv9, hv21, hndi, hregSL, hmemSL⟩ := hStoreLeaf i (by omega) (merkleNodeOf 0 rm.1) u4
              hu4pc (by rw [hu4, MachineState.getReg_setPC, hreg_s_u3 .x9 (by decide), hs1])
              (by rw [hu4, MachineState.getReg_setPC, hreg_s_u3 .x18 (by decide), hs2])
              (by rw [hu4, MachineState.getReg_setPC, hreg_s_u3 .x21 (by decide), hs5])
              (by rw [hu4, MachineState.getReg_setPC]; exact hu3_10)
              (by rw [hu4, MachineState.getReg_setPC]; exact hu3_11)
              (by rw [hu4, MachineState.getReg_setPC]; exact hu3_12)
            refine ⟨v, 7, 7, le_rfl, Steps.of_eq (hj17.trans hstSL) rfl rfl,
              by simpa [show i + 1 < 512 by omega] using hvpc, hv9, hv21, hndi, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro r hr
              have hrSL : r ∉ [Reg.x9, Reg.x21] := fun h => hr (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)
              have hr0 : r ∉ callerClob := fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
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
            · dsimp only [ExecCost.add, bl3LeafHeadSym.res, bl3LeafPrepSym.res, BL3_LEAF_STEPS]
              simp only [htL, htW] at hstL; omega
            · dsimp only [ExecCost.add, bl3LeafHeadSym.res, bl3LeafPrepSym.res, BL3_LEAF_CYCLES]
              simp only [htL, htW] at hcycL; omega
            · dsimp only [ExecCost.add]; simp only [htL, htW] at hblkL; omega
            · dsimp only [ExecCost.add]; simp only [htL, htW] at hcalL; omega)
        have hbindL := hfinL.bind (ideal₂ := fun rm => pure rm.1) (m₂ := 0)
          (P₂ := fun u rm _ t raw c0 => t = u ∧ raw = rm.1 ∧ c0 = ExecCost.zero)
          (fun u rm _ _ _ => SimRun.of_steps_val rm.1 (Steps.refl u))
        refine hbindL.conseq (by dsimp only [bl3LeafHeadSym.res, bl3LeafPrepSym.res, BL3_LEAF_STEPS]; simp only [htL, htW]; omega) ?_
        rintro t raw c1 ⟨u, rm, c1a, c0, ⟨hvpc, hv9, hv21, hndi, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
        exact ⟨hvpc, hv9, hv21, hndi, hreg, hmem,
          (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
          (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
          (by dsimp only [ExecCost.add, ExecCost.zero]; rw [if_pos hiN]; exact hblk),
          (by dsimp only [ExecCost.add, ExecCost.zero]; rw [if_pos hiN]; exact hcal)⟩
      · rw [if_neg hiN]
        have hi416 : 422 ≤ i := by simpa [htN] using hiN
        have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 16) := by
          rw [hu0, SymState.toState_pc]; dsimp only [bl3LeafHeadSym.res, E.eval, CmpOp.eval]
          simp only [hs1, hs3]
          have hge : (!((BitVec.ofNat 64 i).ult 422#64)) = true := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (422#64 : Word).toNat = 422 from rfl,
              decide_eq_false (by omega)]; rfl
          simp only [hge, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        have hf_hcall : fetch image u0 = some (.base (.JAL .x1 0x1fff50#21)) := by
          rw [CodeAt.fetch_at hcode 16 0xf51ff0ef#32 rfl u0 hu0pc]; rfl
        have hcall := Steps.of_jal_ra hf_hcall
        set u2 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 0x1fff50#21) with hu2
        have hu2pc : u2.pc = baseHnm + 0x34c#64 := by
          change u0.pc + signExtend21 0x1fff50#21 = baseHnm + 0x34c#64
          rw [hu0pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
          exact congrArg (baseHnm + ·) (by decide)
        have hpad := htPadLeaf_spec hc skSeed 3 0 i (by decide) (by omega) u2
          (BitVec.ofNat 64 (sp.toNat - 64))
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hregBr .x2 (by decide), hsp])
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) hu2pc
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu0_10)
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu0_11)
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu0_12)
          ⟨by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemBr]; exact hsk.1,
           by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemBr]; exact hsk.2⟩
        have hrunP := SimRun.steps_then (hstBr.trans hcall) hpad
        have hfinP := SimRun.then_exists_steps hrunP (k := 6)
          (Q := fun v raw c1 =>
            v.pc = base + BitVec.ofNat 64 (4 * 7) ∧
            v.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
            v.getReg .x21 = BitVec.ofNat 64 (0x50000 + 32 * (512 + (i + 1))) ∧
            NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (512 + i))) (merkleNodeOf 0 raw) ∧
            RegsPreserved bl3LeafClob s v ∧
            MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780),
              (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)),
              (sp.toNat - 256, sp.toNat - 64)] s v ∧
            c1.steps ≤ BL3_LEAF_STEPS ∧ c1.cycles ≤ BL3_LEAF_CYCLES ∧
            c1.blocks = (if i < htN 3 then 932 else 7) ∧ c1.calls = (if i < htN 3 then 927 else 2))
          (fun u3 raw c1 hP1 _ => by
            obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, hregPad, hmemPad, hstP, hcycP, hblkP, hcalP⟩, _, rfl⟩ := hP1
            rw [show htLeafExtra 3 = 0 from rfl] at hu3_10 hu3_11 hu3_12 hcycP hblkP hcalP
            have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 17) := by
              rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc,
                BitVec.add_assoc, show BitVec.ofNat 64 (4 * 16) + 4#64 = BitVec.ofNat 64 (4 * 17) from by decide,
                bv_ret_align hcode 17]
            have hreg_s_u3 : RegsPreserved callerClob s u3 := fun r hr => by
              have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
              rw [hregPad r hr, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1,
                hregBr r hr]
            obtain ⟨v, hstSL, hvpc, hv9, hv21, hndi, hregSL, hmemSL⟩ := hStoreLeaf i (by omega) (merkleNodeOf 0 raw) u3
              hu3pc' (by rw [hreg_s_u3 .x9 (by decide), hs1])
              (by rw [hreg_s_u3 .x18 (by decide), hs2]) (by rw [hreg_s_u3 .x21 (by decide), hs5])
              hu3_10 hu3_11 hu3_12
            refine ⟨v, 6, 6, le_rfl, hstSL, by simpa [show i + 1 < 512 by omega] using hvpc, hv9, hv21, hndi, ?_, ?_, ?_, ?_,
              (by dsimp only [ExecCost.add]; rw [if_neg hiN]; omega), (by dsimp only [ExecCost.add]; rw [if_neg hiN]; omega)⟩
            · intro r hr
              have hrSL : r ∉ [Reg.x9, Reg.x21] := fun h => hr (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)
              have hr0 : r ∉ callerClob := fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
              rw [hregSL r hrSL, hreg_s_u3 r hr0]
            · intro a ha
              rw [hmemSL a (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
                    exact ha (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)) (by simp)),
                hmemPad a (fun r hr => by
                  simp only [hplRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl
                  · exact ha (0x1000, 0x1060) (by simp)
                  · exact ha (0x1600, 0x1780) (by simp)
                  · have hsp_out := ha (sp.toNat - 256, sp.toNat - 64) (by simp)
                    rw [bv_ofNat_toNat_of_lt (by omega)] at *
                    rcases hsp_out with h | h <;> [left; right] <;> omega),
                hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemBr]
            · dsimp only [ExecCost.add, bl3LeafHeadSym.res, BL3_LEAF_STEPS]; omega
            · dsimp only [ExecCost.add, bl3LeafHeadSym.res, BL3_LEAF_CYCLES]; omega)
        exact hfinP.conseq (by dsimp only [bl3LeafHeadSym.res, BL3_LEAF_STEPS]; omega)
          (fun _ _ _ h _ => h)
    -- Bind one leaf with recursive `ih`
    have hbind := hOneLeaf.bind
      (ideal₂ := fun raw => buildL3LeavesM skSeed (rem' + 1) (merkleNodeOf 0 raw :: acc))
      (m₂ := (rem' + 1) * BL3_LEAF_STEPS)
      (P₂ := fun u _ _ t lvl0 c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 23) ∧
        lvl0.length = 512 ∧
        (∀ j < 512, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) (lvl0.getD j 0) ∧
          InMerkle 0 (lvl0.getD j 0)) ∧
        RegsPreserved bl3LeafClob u t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000 + 32 * (512 + (i + 1)), 0x58000),
          (sp.toNat - 256, sp.toNat - 64)] u t ∧
        c2.steps ≤ (rem' + 1) * BL3_LEAF_STEPS ∧
        c2.cycles ≤ (rem' + 1) * BL3_LEAF_CYCLES ∧
        c2.blocks = l3LeafBlocks (rem' + 1) ∧
        c2.calls = l3LeafCalls (rem' + 1))
      (fun u raw _ hP1 _ => by
        obtain ⟨hupc, hu9, hu21, hndi, hreg1, hmem1, _, _, _, _⟩ := hP1
        have hrec := ih (merkleNodeOf 0 raw :: acc) u (by omega)
          (by simp [hlen, hi1_eq]) hupc
          (by rw [hreg1 .x2 (by decide), hsp])
          (by rw [hi1_eq]; exact hu9)
          (by rw [hreg1 .x18 (by decide), hs2])
          (by rw [hreg1 .x19 (by decide), hs3])
          (by rw [hi1_eq]; exact hu21)
          (hsk.of_memEqOutside hmem1
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> left <;> omega)
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> left <;> omega))
          (fun j hj => by
            rw [hi1_eq] at hj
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
              have hget : (acc.reverse ++ [merkleNodeOf 0 raw]).getD i 0 = merkleNodeOf 0 raw := by
                have hlenR : acc.reverse.length = i := by rw [List.length_reverse, hlen]
                rw [← hlenR, list_getD_append_eq]
              rw [hget]; exact ⟨hndi, inMerkle_merkleNodeOf 0 raw⟩)
        exact hrec.conseq le_rfl (fun t lvl0 c2 hQ _ => by rwa [hi1_eq] at hQ))
    refine hbind.conseq (m₂ := (rem' + 1 + 1) * BL3_LEAF_STEPS) (by simp only [Nat.add_mul, Nat.one_mul]; omega) ?_
    rintro t lvl0 c ⟨u, raw, c1, c2, ⟨_, _, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
      ⟨htpc, hlen', hnds', hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    refine ⟨htpc, hlen', hnds', fun r hr => (hreg2 r hr).trans (hreg1 r hr), fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem2 a (fun r hr => by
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
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hst2 ⊢; omega
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hcyc2 ⊢; omega
    · dsimp only [ExecCost.add]; rw [l3LeafBlocks, ← hi_def]; omega
    · dsimp only [ExecCost.add]; rw [l3LeafCalls, ← hi_def]; omega


end ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
