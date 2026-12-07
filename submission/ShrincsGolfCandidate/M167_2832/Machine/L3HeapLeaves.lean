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

private def bl3LeafBranch : List (BitVec 32) := (CODE_build_l3_heap.drop 13).take 1
private def bl3LeafPrep   : List (BitVec 32) := (CODE_build_l3_heap.drop 14).take 6
private def bl3PadPrep    : List (BitVec 32) := (CODE_build_l3_heap.drop 22).take 3
private def bl3StoreLeaf  : List (BitVec 32) := (CODE_build_l3_heap.drop 26).take 8

shrincs_block bl3LeafBranchSym := symRun {} bl3LeafBranch 0x1000#64 5
shrincs_block bl3LeafPrepSym   := symRun {} bl3LeafPrep   0x1000#64 10
shrincs_block bl3PadPrepSym    := symRun {} bl3PadPrep    0x1000#64 10
shrincs_block bl3StoreLeafSym  := symRun {} bl3StoreLeaf  0x1000#64 15

private theorem bl3IndepLeafBranch : allPcIndep bl3LeafBranch = true := rfl
private theorem bl3IndepLeafPrep   : allPcIndep bl3LeafPrep   = true := rfl
private theorem bl3IndepPadPrep    : allPcIndep bl3PadPrep    = true := rfl
private theorem bl3IndepStoreLeaf  : allPcIndep bl3StoreLeaf  = true := rfl

def bl3LeafClob : List Reg := .x9 :: callerClob

private theorem bl3PresLeafBranch : regFilePreserved []         bl3LeafBranchSym.res.st.regs = true := rfl
private theorem bl3PresLeafPrep   : regFilePreserved callerClob bl3LeafPrepSym.res.st.regs   = true := rfl
private theorem bl3PresPadPrep    : regFilePreserved callerClob bl3PadPrepSym.res.st.regs    = true := rfl
private theorem bl3PresStoreLeaf  : regFilePreserved [.x5, .x9] bl3StoreLeafSym.res.st.regs  = true := rfl

private theorem bl3MemLeafBranch : bl3LeafBranchSym.res.st.mem = [] := rfl
private theorem bl3MemLeafPrep   : bl3LeafPrepSym.res.st.mem   = [] := rfl
private theorem bl3MemPadPrep    : bl3PadPrepSym.res.st.mem    = [] := rfl

/-! ### Exact Cost Helpers & Memory Ranges -/

def bl3Range (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000, 0x58000), (sp.toNat - 256, sp.toNat)]

def l3LeafBlocks : Nat → Nat
  | 0 => 0
  | rem + 1 => (if 512 - (rem + 1) < htN 3 then 941 else 7) + l3LeafBlocks rem

def l3LeafCalls : Nat → Nat
  | 0 => 0
  | rem + 1 => (if 512 - (rem + 1) < htN 3 then 936 else 2) + l3LeafCalls rem

theorem l3LeafBlocks_512 : l3LeafBlocks 512 = 392128 := by decide
theorem l3LeafCalls_512  : l3LeafCalls  512 = 389568 := by decide

/-- Per-leaf cycle upper bound (`ht_leaf` at layer 3 dominates `ht_pad_leaf`). -/
def BL3_LEAF_STEPS  : Nat := 20680
def BL3_LEAF_CYCLES : Nat := 3120 + (462 + 22 * ORACLE_QUERY_RISCV_CYCLES) * 42 + 17 * ORACLE_QUERY_RISCV_CYCLES

/-- Total `build_l3_heap` step/cycle upper bounds. -/
def BL3_MAX_STEPS  : Nat := 512 * BL3_LEAF_STEPS + 510 * 58 + 120
def BL3_MAX_CYCLES : Nat := 512 * BL3_LEAF_CYCLES + 510 * (62 + ORACLE_QUERY_RISCV_CYCLES) + 120 + ORACLE_QUERY_RISCV_CYCLES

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


/-! ### Phase 1: Leaf Loop (`13..33`, `rem' + 1` leaves -> `buildL3LeavesM`) -/

theorem bl3LeafLoop_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100100 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000) :
    ∀ (rem : Nat) (acc : List Node) (s : MachineState),
      rem + 1 ≤ 512 →
      acc.length = 512 - (rem + 1) →
      s.pc = baseHnm + 0x414#64 + BitVec.ofNat 64 (4 * 13) →
      s.getReg .x2  = BitVec.ofNat 64 (sp.toNat - 64) →
      s.getReg .x9  = BitVec.ofNat 64 (512 - (rem + 1)) →
      s.getReg .x18 = 512#64 →
      s.getReg .x19 = 416#64 →
      s.getReg .x20 = ADDR_L3_HEAP →
      SkSeedInMem s skSeed →
      (∀ j < 512 - (rem + 1), NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) (acc.reverse.getD j 0) ∧
        InMerkle (acc.reverse.getD j 0)) →
      SimRun image s (buildL3LeavesM skSeed (rem + 1) acc) ((rem + 1) * BL3_LEAF_STEPS)
        (fun t lvl0 c =>
          t.pc = baseHnm + 0x414#64 + BitVec.ofNat 64 (4 * 34) ∧
          lvl0.length = 512 ∧
          (∀ j < 512, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) (lvl0.getD j 0) ∧
            InMerkle (lvl0.getD j 0)) ∧
          RegsPreserved bl3LeafClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000 + 32 * (512 + (512 - (rem + 1))), 0x58000),
            (sp.toNat - 256, sp.toNat - 64)] s t ∧
          c.steps ≤ (rem + 1) * BL3_LEAF_STEPS ∧
          c.cycles ≤ (rem + 1) * BL3_LEAF_CYCLES ∧
          c.blocks = l3LeafBlocks (rem + 1) ∧
          c.calls = l3LeafCalls (rem + 1)) := by
  set base := baseHnm + 0x414#64 with hbase
  have hcode : CodeAt image base CODE_build_l3_heap := hc.bl3
  have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) bl3LeafBranch := by
    simpa [bl3LeafBranch] using CodeAt.sub hcode 13 1 (by decide)
  have hsubLP : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) bl3LeafPrep := by
    simpa [bl3LeafPrep] using CodeAt.sub hcode 14 6 (by decide)
  have hsubPP : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) bl3PadPrep := by
    simpa [bl3PadPrep] using CodeAt.sub hcode 22 3 (by decide)
  have hsubSL : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) bl3StoreLeaf := by
    simpa [bl3StoreLeaf] using CodeAt.sub hcode 26 8 (by decide)
  -- Helper: execute `bl3StoreLeaf` (`26..33`) storing `nd` at slot `512 + i`
  have hStoreLeaf : ∀ (i : Nat) (hi : i < 512) (nd : Node) (u : MachineState),
      u.pc = base + BitVec.ofNat 64 (4 * 26) →
      u.getReg .x9  = BitVec.ofNat 64 i →
      u.getReg .x18 = 512#64 →
      u.getReg .x20 = ADDR_L3_HEAP →
      u.getReg .x10 = nodeLo0 nd →
      u.getReg .x11 = nodeLo1 nd →
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) →
      ∃ v : MachineState,
        Steps image u 8 8 v ∧
        v.pc = base + BitVec.ofNat 64 (4 * (if i + 1 < 512 then 13 else 34)) ∧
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
      by_cases hlt : i + 1 < 512
      · have hult : (BitVec.ofNat 64 (i + 1)).ult 512#64 = true := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (512#64 : Word).toNat = 512 from rfl, decide_eq_true hlt]
        simp only [hlt, hult, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · have hult : (BitVec.ofNat 64 (i + 1)).ult 512#64 = false := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (512#64 : Word).toNat = 512 from rfl, decide_eq_false hlt]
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
  -- Main induction on `rem`
  intro rem
  induction rem with
  | zero =>
    -- Last leaf `i = 511` (`≥ 416 = htN 3`, so pad leaf)
    intro acc s _ hlen hpc hsp hs1 hs2 hs3 hs4 hsk hnodes
    have hi_eq : 512 - (0 + 1) = 511 := rfl
    rw [hi_eq] at hlen hs1 hnodes ⊢
    rw [buildL3LeavesM]; dsimp only; rw [if_neg (by decide : ¬511 < htN 3)]
    -- Branch at `13` -> `22` (`511 ≥ 416`)
    have hstBr := symRun_reloc bl3LeafBranchSym bl3IndepLeafBranch hsubBr s hpc
      (by dsimp only [Result.obligs, bl3LeafBranchSym.res, Oblig.all])
    set u0 := bl3LeafBranchSym.res.st.toState s (bl3LeafBranchSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hu0
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 22) := by
      rw [hu0, SymState.toState_pc]; dsimp only [bl3LeafBranchSym.res, E.eval, CmpOp.eval]
      simp only [hs1, hs3, show (!((511#64 : Word).ult 416#64)) = true from by decide, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hregBr : RegsPreserved [] s u0 := SymState.regsPreserved bl3PresLeafBranch s _
    have hmemBr : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil bl3MemLeafBranch s _
    -- PadPrep `22..24` + `jal ht_pad_leaf` (`25`)
    have hstPP := symRun_reloc bl3PadPrepSym bl3IndepPadPrep hsubPP u0 hu0pc
      (by dsimp only [Result.obligs, bl3PadPrepSym.res, Oblig.all])
    set u1 := bl3PadPrepSym.res.st.toState u0 (bl3PadPrepSym.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 25) := by
      rw [hu1, SymState.toState_pc]; dsimp only [bl3PadPrepSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregPP : RegsPreserved callerClob u0 u1 := SymState.regsPreserved bl3PresPadPrep u0 _
    have hmemPP : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil bl3MemPadPrep u0 _
    have hf_hcall : fetch image u1 = some (.base (.JAL .x1 0x1ffecc#21)) := by
      rw [CodeAt.fetch_at hcode 25 0xecdff0ef#32 rfl u1 hu1pc]; rfl
    have hcall := Steps.of_jal_ra hf_hcall
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffecc#21) with hu2
    have hu2pc : u2.pc = baseHnm + 0x344#64 := by
      change u1.pc + signExtend21 0x1ffecc#21 = baseHnm + 0x344#64
      rw [hu1pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (baseHnm + ·) (by decide)
    have hpad := htPadLeaf_spec hc skSeed 3 0 511 (by decide) (by decide) u2
      (BitVec.ofNat 64 (sp.toNat - 64))
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hregPP .x2 (by decide), hregBr .x2 (by decide), hsp])
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) hu2pc
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu1, SymState.toState_getReg]; rfl)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu1, SymState.toState_getReg]; rfl)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu1, SymState.toState_getReg]; dsimp only [bl3PadPrepSym.res, RegFile.get, E.eval]
          rw [hregBr .x9 (by decide), hs1])
      ⟨by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPP, hmemBr]; exact hsk.1,
       by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPP, hmemBr]; exact hsk.2⟩
    have hrunPad := SimRun.steps_then ((hstBr.trans hstPP).trans hcall) hpad
    have hfin := SimRun.then_exists_steps hrunPad (k := 8)
      (Q := fun v raw c =>
        v.pc = base + BitVec.ofNat 64 (4 * 34) ∧
        (merkleNodeOf raw :: acc).reverse.length = 512 ∧
        (∀ j < 512, NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) ((merkleNodeOf raw :: acc).reverse.getD j 0) ∧
          InMerkle ((merkleNodeOf raw :: acc).reverse.getD j 0)) ∧
        RegsPreserved bl3LeafClob s v ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000 + 32 * (512 + 511), 0x58000),
          (sp.toNat - 256, sp.toNat - 64)] s v ∧
        c.steps ≤ BL3_LEAF_STEPS ∧
        c.cycles ≤ BL3_LEAF_CYCLES ∧
        c.blocks = 7 ∧ c.calls = 2)
      (fun u3 raw c1 hP1 _ => by
        obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, _, _, _, _, hregPad, hmemPad, rfl⟩, _, rfl⟩ := hP1
        have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 26) := by
          rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc,
            BitVec.add_assoc, show BitVec.ofNat 64 (4 * 25) + 4#64 = BitVec.ofNat 64 (4 * 26) from by decide,
            bv_ret_align hcode 26]
        have hreg_s_u3 : RegsPreserved callerClob s u3 := fun r hr => by
          have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
          rw [hregPad r hr, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1,
            hregPP r hr, hregBr r (by simp)]
        obtain ⟨v, hstSL, hvpc, _, hnd511, hregSL, hmemSL⟩ := hStoreLeaf 511 (by decide) (merkleNodeOf raw) u3
          hu3pc' (by rw [hreg_s_u3 .x9 (by decide), hs1])
          (by rw [hreg_s_u3 .x18 (by decide), hs2]) (by rw [hreg_s_u3 .x20 (by decide), hs4])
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
            hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPP, hmemBr]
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
        refine ⟨v, 8, 8, le_rfl, hstSL, by simpa using hvpc, by simp [hlen], ?_, ?_, hmem_s_v, ?_, ?_, rfl, rfl⟩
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
            have hget : (acc.reverse ++ [merkleNodeOf raw]).getD 511 0 = merkleNodeOf raw := by
              have hlenR : acc.reverse.length = 511 := by rw [List.length_reverse, hlen]
              rw [← hlenR, list_getD_append_eq]
            rw [hget]; exact ⟨hnd511, inMerkle_merkleNodeOf raw⟩
        · intro r hr
          have hrSL : r ∉ [Reg.x5, Reg.x9] := fun h => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> decide)
          have hr0 : r ∉ callerClob := fun h => hr (List.mem_cons_of_mem _ h)
          rw [hregSL r hrSL, hreg_s_u3 r hr0]
        · dsimp only [ExecCost.add, bl3LeafBranchSym.res, bl3PadPrepSym.res, BL3_LEAF_STEPS]; omega
        · dsimp only [ExecCost.add, bl3LeafBranchSym.res, bl3PadPrepSym.res, BL3_LEAF_CYCLES]; omega)
    have hbind := hfin.bind (ideal₂ := fun raw => buildL3LeavesM skSeed 0 (merkleNodeOf raw :: acc)) (m₂ := 0)
      (P₂ := fun u raw _ t res c0 => t = u ∧ res = (merkleNodeOf raw :: acc).reverse ∧ c0 = ExecCost.zero)
      (fun u raw _ _ _ => SimRun.of_steps_val _ (Steps.refl u))
    refine hbind.conseq (by dsimp only [bl3LeafBranchSym.res, bl3PadPrepSym.res, BL3_LEAF_STEPS]; omega) ?_
    rintro t lvl0 c ⟨u, raw, c1, c0, ⟨hvpc, hlen', hnds', hreg', hmem', hst', hcyc', hblk', hcal'⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    exact ⟨hvpc, hlen', hnds', hreg', hmem',
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero, l3LeafBlocks]; simp [htN, hblk']),
      (by dsimp only [ExecCost.add, ExecCost.zero, l3LeafCalls]; simp [htN, hcal'])⟩
  | succ rem' ih =>
    intro acc s hrem hlen hpc hsp hs1 hs2 hs3 hs4 hsk hnodes
    set i := 512 - (rem' + 1 + 1) with hi_def
    have hi_lt : i < 511 := by omega
    have hi1_eq : 512 - (rem' + 1) = i + 1 := by omega
    have hBuild : buildL3LeavesM skSeed (rem' + 1 + 1) acc =
        (do let raw ← (if i < htN 3 then do let (r, _) ← htLeafM skSeed 3 0 i none; pure r else htPadLeafM skSeed 3 0 i)
            buildL3LeavesM skSeed (rem' + 1) (merkleNodeOf raw :: acc)) := by
      rw [buildL3LeavesM]; by_cases h : i < htN 3 <;> simp [← hi_def, h, bind_assoc, pure_bind]
    rw [hBuild]
    -- Compute one leaf (`i < 416` -> `htLeafM`, else `htPadLeafM`), store at `512 + i`, loop back to `13`
    have hOneLeaf : SimRun image s
        (if i < htN 3 then do let (r, _) ← htLeafM skSeed 3 0 i none; pure r else htPadLeafM skSeed 3 0 i)
        BL3_LEAF_STEPS
        (fun u raw c1 =>
          u.pc = base + BitVec.ofNat 64 (4 * 13) ∧
          u.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
          NodeAt u (BitVec.ofNat 64 (0x50000 + 32 * (512 + i))) (merkleNodeOf raw) ∧
          RegsPreserved bl3LeafClob s u ∧
          MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780),
            (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)),
            (sp.toNat - 256, sp.toNat - 64)] s u ∧
          c1.steps ≤ BL3_LEAF_STEPS ∧
          c1.cycles ≤ BL3_LEAF_CYCLES ∧
          c1.blocks = (if i < htN 3 then 941 else 7) ∧
          c1.calls = (if i < htN 3 then 936 else 2)) := by
      have hstBr := symRun_reloc bl3LeafBranchSym bl3IndepLeafBranch hsubBr s hpc
        (by dsimp only [Result.obligs, bl3LeafBranchSym.res, Oblig.all])
      set u0 := bl3LeafBranchSym.res.st.toState s (bl3LeafBranchSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hu0
      have hregBr : RegsPreserved [] s u0 := SymState.regsPreserved bl3PresLeafBranch s _
      have hmemBr : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil bl3MemLeafBranch s _
      by_cases hiN : i < htN 3
      · rw [if_pos hiN]
        have hi416 : i < 416 := by simpa [htN] using hiN
        have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 14) := by
          rw [hu0, SymState.toState_pc]; dsimp only [bl3LeafBranchSym.res, E.eval, CmpOp.eval]
          simp only [hs1, hs3]
          have hge : (!((BitVec.ofNat 64 i).ult 416#64)) = false := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (416#64 : Word).toNat = 416 from rfl,
              decide_eq_true hi416]; rfl
          simp only [hge, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        have hstLP := symRun_reloc bl3LeafPrepSym bl3IndepLeafPrep hsubLP u0 hu0pc
          (by dsimp only [Result.obligs, bl3LeafPrepSym.res, Oblig.all])
        set u1 := bl3LeafPrepSym.res.st.toState u0 (bl3LeafPrepSym.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hu1
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 20) := by
          rw [hu1, SymState.toState_pc]; dsimp only [bl3LeafPrepSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregLP : RegsPreserved callerClob u0 u1 := SymState.regsPreserved bl3PresLeafPrep u0 _
        have hmemLP : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil bl3MemLeafPrep u0 _
        have hf_hcall : fetch image u1 = some (.base (.JAL .x1 0x1ffcc8#21)) := by
          rw [CodeAt.fetch_at hcode 20 0xcc9ff0ef#32 rfl u1 hu1pc]; rfl
        have hcall := Steps.of_jal_ra hf_hcall
        set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffcc8#21) with hu2
        have hu2pc : u2.pc = baseHnm + 0x12c#64 := by
          change u1.pc + signExtend21 0x1ffcc8#21 = baseHnm + 0x12c#64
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
            v.pc = base + BitVec.ofNat 64 (4 * 13) ∧
            v.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
            NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (512 + i))) (merkleNodeOf rm.1) ∧
            RegsPreserved bl3LeafClob s v ∧
            MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780),
              (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)),
              (sp.toNat - 256, sp.toNat - 64)] s v ∧
            c1.steps ≤ BL3_LEAF_STEPS ∧ c1.cycles ≤ BL3_LEAF_CYCLES ∧
            c1.blocks = 941 ∧ c1.calls = 936)
          (fun u3 rm c1 hP1 _ => by
            obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, _, _, _, _, _, _, hregL, hmemL, hstL, hcycL, hblkL, hcalL⟩, _, rfl⟩ := hP1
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
            obtain ⟨v, hstSL, hvpc, hv9, hndi, hregSL, hmemSL⟩ := hStoreLeaf i (by omega) (merkleNodeOf rm.1) u4
              hu4pc (by rw [hu4, MachineState.getReg_setPC, hreg_s_u3 .x9 (by decide), hs1])
              (by rw [hu4, MachineState.getReg_setPC, hreg_s_u3 .x18 (by decide), hs2])
              (by rw [hu4, MachineState.getReg_setPC, hreg_s_u3 .x20 (by decide), hs4])
              (by rw [hu4, MachineState.getReg_setPC]; exact hu3_10)
              (by rw [hu4, MachineState.getReg_setPC]; exact hu3_11)
              (by rw [hu4, MachineState.getReg_setPC]; exact hu3_12)
            refine ⟨v, 9, 9, le_rfl, Steps.of_eq (hj26.trans hstSL) rfl rfl,
              by simpa [show i + 1 < 512 by omega] using hvpc, hv9, hndi, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
              simp only [htW] at hstL; omega
            · dsimp only [ExecCost.add, bl3LeafBranchSym.res, bl3LeafPrepSym.res, BL3_LEAF_CYCLES]
              simp only [htW] at hcycL; omega
            · dsimp only [ExecCost.add]; simp only [htL, htW] at hblkL; omega
            · dsimp only [ExecCost.add]; simp only [htL, htW] at hcalL; omega)
        have hbindL := hfinL.bind (ideal₂ := fun rm => pure rm.1) (m₂ := 0)
          (P₂ := fun u rm _ t raw c0 => t = u ∧ raw = rm.1 ∧ c0 = ExecCost.zero)
          (fun u rm _ _ _ => SimRun.of_steps_val rm.1 (Steps.refl u))
        refine hbindL.conseq (by dsimp only [bl3LeafBranchSym.res, bl3LeafPrepSym.res, BL3_LEAF_STEPS]; simp only [htW]; omega) ?_
        rintro t raw c1 ⟨u, rm, c1a, c0, ⟨hvpc, hv9, hndi, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
        exact ⟨hvpc, hv9, hndi, hreg, hmem,
          (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
          (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
          (by dsimp only [ExecCost.add, ExecCost.zero]; rw [if_pos hiN]; exact hblk),
          (by dsimp only [ExecCost.add, ExecCost.zero]; rw [if_pos hiN]; exact hcal)⟩
      · rw [if_neg hiN]
        have hi416 : 416 ≤ i := by simpa [htN] using hiN
        have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 22) := by
          rw [hu0, SymState.toState_pc]; dsimp only [bl3LeafBranchSym.res, E.eval, CmpOp.eval]
          simp only [hs1, hs3]
          have hge : (!((BitVec.ofNat 64 i).ult 416#64)) = true := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (416#64 : Word).toNat = 416 from rfl,
              decide_eq_false (by omega)]; rfl
          simp only [hge, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        have hstPP := symRun_reloc bl3PadPrepSym bl3IndepPadPrep hsubPP u0 hu0pc
          (by dsimp only [Result.obligs, bl3PadPrepSym.res, Oblig.all])
        set u1 := bl3PadPrepSym.res.st.toState u0 (bl3PadPrepSym.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hu1
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 25) := by
          rw [hu1, SymState.toState_pc]; dsimp only [bl3PadPrepSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregPP : RegsPreserved callerClob u0 u1 := SymState.regsPreserved bl3PresPadPrep u0 _
        have hmemPP : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil bl3MemPadPrep u0 _
        have hf_hcall : fetch image u1 = some (.base (.JAL .x1 0x1ffecc#21)) := by
          rw [CodeAt.fetch_at hcode 25 0xecdff0ef#32 rfl u1 hu1pc]; rfl
        have hcall := Steps.of_jal_ra hf_hcall
        set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffecc#21) with hu2
        have hu2pc : u2.pc = baseHnm + 0x344#64 := by
          change u1.pc + signExtend21 0x1ffecc#21 = baseHnm + 0x344#64
          rw [hu1pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
          exact congrArg (baseHnm + ·) (by decide)
        have hpad := htPadLeaf_spec hc skSeed 3 0 i (by decide) (by omega) u2
          (BitVec.ofNat 64 (sp.toNat - 64))
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hregPP .x2 (by decide), hregBr .x2 (by decide), hsp])
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) hu2pc
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hu1, SymState.toState_getReg]; rfl)
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hu1, SymState.toState_getReg]; rfl)
          (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hu1, SymState.toState_getReg]; dsimp only [bl3PadPrepSym.res, RegFile.get, E.eval]
              rw [hregBr .x9 (by decide), hs1])
          ⟨by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPP, hmemBr]; exact hsk.1,
           by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPP, hmemBr]; exact hsk.2⟩
        have hrunP := SimRun.steps_then ((hstBr.trans hstPP).trans hcall) hpad
        have hfinP := SimRun.then_exists_steps hrunP (k := 8)
          (Q := fun v raw c1 =>
            v.pc = base + BitVec.ofNat 64 (4 * 13) ∧
            v.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
            NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (512 + i))) (merkleNodeOf raw) ∧
            RegsPreserved bl3LeafClob s v ∧
            MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780),
              (0x50000 + 32 * (512 + i), 0x50000 + 32 * (512 + i + 1)),
              (sp.toNat - 256, sp.toNat - 64)] s v ∧
            c1.steps ≤ BL3_LEAF_STEPS ∧ c1.cycles ≤ BL3_LEAF_CYCLES ∧
            c1.blocks = (if i < htN 3 then 941 else 7) ∧ c1.calls = (if i < htN 3 then 936 else 2))
          (fun u3 raw c1 hP1 _ => by
            obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, _, _, _, _, hregPad, hmemPad, rfl⟩, _, rfl⟩ := hP1
            have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 26) := by
              rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc,
                BitVec.add_assoc, show BitVec.ofNat 64 (4 * 25) + 4#64 = BitVec.ofNat 64 (4 * 26) from by decide,
                bv_ret_align hcode 26]
            have hreg_s_u3 : RegsPreserved callerClob s u3 := fun r hr => by
              have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
              rw [hregPad r hr, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1,
                hregPP r hr, hregBr r (by simp)]
            obtain ⟨v, hstSL, hvpc, hv9, hndi, hregSL, hmemSL⟩ := hStoreLeaf i (by omega) (merkleNodeOf raw) u3
              hu3pc' (by rw [hreg_s_u3 .x9 (by decide), hs1])
              (by rw [hreg_s_u3 .x18 (by decide), hs2]) (by rw [hreg_s_u3 .x20 (by decide), hs4])
              hu3_10 hu3_11 hu3_12
            refine ⟨v, 8, 8, le_rfl, hstSL, by simpa [show i + 1 < 512 by omega] using hvpc, hv9, hndi, ?_, ?_, ?_, ?_,
              (by dsimp only [ExecCost.add]; rw [if_neg hiN]), (by dsimp only [ExecCost.add]; rw [if_neg hiN])⟩
            · intro r hr
              have hrSL : r ∉ [Reg.x5, Reg.x9] := fun h => hr (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)
              have hr0 : r ∉ callerClob := fun h => hr (List.mem_cons_of_mem _ h)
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
                hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPP, hmemBr]
            · dsimp only [ExecCost.add, bl3LeafBranchSym.res, bl3PadPrepSym.res, BL3_LEAF_STEPS]; omega
            · dsimp only [ExecCost.add, bl3LeafBranchSym.res, bl3PadPrepSym.res, BL3_LEAF_CYCLES]; omega)
        exact hfinP.conseq (by dsimp only [bl3LeafBranchSym.res, bl3PadPrepSym.res, BL3_LEAF_STEPS]; omega)
          (fun _ _ _ h _ => h)
    -- Bind one leaf with recursive `ih`
    have hbind := hOneLeaf.bind
      (ideal₂ := fun raw => buildL3LeavesM skSeed (rem' + 1) (merkleNodeOf raw :: acc))
      (m₂ := (rem' + 1) * BL3_LEAF_STEPS)
      (P₂ := fun u _ _ t lvl0 c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 34) ∧
        lvl0.length = 512 ∧
        (∀ j < 512, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (512 + j))) (lvl0.getD j 0) ∧
          InMerkle (lvl0.getD j 0)) ∧
        RegsPreserved bl3LeafClob u t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x50000 + 32 * (512 + (i + 1)), 0x58000),
          (sp.toNat - 256, sp.toNat - 64)] u t ∧
        c2.steps ≤ (rem' + 1) * BL3_LEAF_STEPS ∧
        c2.cycles ≤ (rem' + 1) * BL3_LEAF_CYCLES ∧
        c2.blocks = l3LeafBlocks (rem' + 1) ∧
        c2.calls = l3LeafCalls (rem' + 1))
      (fun u raw _ hP1 _ => by
        obtain ⟨hupc, hu9, hndi, hreg1, hmem1, _, _, _, _⟩ := hP1
        have hrec := ih (merkleNodeOf raw :: acc) u (by omega)
          (by simp [hlen, hi1_eq]) hupc
          (by rw [hreg1 .x2 (by decide), hsp])
          (by rw [hi1_eq]; exact hu9)
          (by rw [hreg1 .x18 (by decide), hs2])
          (by rw [hreg1 .x19 (by decide), hs3])
          (by rw [hreg1 .x20 (by decide), hs4])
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
              have hget : (acc.reverse ++ [merkleNodeOf raw]).getD i 0 = merkleNodeOf raw := by
                have hlenR : acc.reverse.length = i := by rw [List.length_reverse, hlen]
                rw [← hlenR, list_getD_append_eq]
              rw [hget]; exact ⟨hndi, inMerkle_merkleNodeOf raw⟩)
        exact hrec.conseq le_rfl (fun t lvl0 c2 hQ _ => by rwa [hi1_eq] at hQ))
    refine hbind.conseq (m₂ := (rem' + 1 + 1) * BL3_LEAF_STEPS) (by simp only [Nat.add_mul, Nat.one_mul]; omega) ?_
    rintro t lvl0 c ⟨u, raw, c1, c2, ⟨_, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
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
