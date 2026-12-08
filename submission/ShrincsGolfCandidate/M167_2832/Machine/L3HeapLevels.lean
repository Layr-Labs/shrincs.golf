import ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
import ShrincsGolfCandidate.M167_2832.Machine.SgShared

/-!
# `M167_2832` L3 Heap Merkle Level Reduction (`L3HeapLevels.lean`)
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
open ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

private def bl3Zero36     : List (BitVec 32) := (CODE_build_l3_heap.drop 25).take 1
private def bl3IdxPre     : List (BitVec 32) := (CODE_build_l3_heap.drop 26).take 3
private def bl3IdxPost    : List (BitVec 32) := (CODE_build_l3_heap.drop 30).take 7
private def bl3IdxStA     : List (BitVec 32) := (CODE_build_l3_heap.drop 39).take 2
private def bl3IdxStB     : List (BitVec 32) := (CODE_build_l3_heap.drop 42).take 2
private def bl3LvlNext    : List (BitVec 32) := (CODE_build_l3_heap.drop 44).take 4

shrincs_block bl3Zero36Sym     := symRun {} bl3Zero36     0x1000#64 5
shrincs_block bl3IdxPreSym     := symRun {} bl3IdxPre     0x1000#64 5
shrincs_block bl3IdxPostSym    := symRun {} bl3IdxPost    0x1000#64 10
shrincs_block bl3IdxStASym     := symRun {} bl3IdxStA     0x1000#64 5
shrincs_block bl3IdxStBSym     := symRun {} bl3IdxStB     0x1000#64 5
shrincs_block bl3LvlNextSym    := symRun {} bl3LvlNext    0x1000#64 10

private theorem bl3IndepZero36     : allPcIndep bl3Zero36     = true := rfl
private theorem bl3IndepIdxPre     : allPcIndep bl3IdxPre     = true := rfl
private theorem bl3IndepIdxPost    : allPcIndep bl3IdxPost    = true := rfl
private theorem bl3IndepIdxStA     : allPcIndep bl3IdxStA     = true := rfl
private theorem bl3IndepIdxStB     : allPcIndep bl3IdxStB     = true := rfl
private theorem bl3IndepLvlNext    : allPcIndep bl3LvlNext    = true := rfl

def bl3IdxClob : List Reg := .x19 :: .x21 :: callerClob
def bl3LvlClob : List Reg := .x9 :: .x18 :: .x19 :: .x21 :: callerClob

private theorem bl3PresZero36   : regFilePreserved [.x19]               bl3Zero36Sym.res.st.regs   = true := rfl
private theorem bl3PresIdxPre  : regFilePreserved [.x5, .x21]           bl3IdxPreSym.res.st.regs   = true := rfl
private theorem bl3PresIdxPost : regFilePreserved [.x6, .x10, .x11]     bl3IdxPostSym.res.st.regs  = true := rfl
private theorem bl3PresIdxStA  : regFilePreserved [.x5]                 bl3IdxStASym.res.st.regs   = true := rfl
private theorem bl3PresIdxStB  : regFilePreserved [.x19]                bl3IdxStBSym.res.st.regs   = true := rfl
private theorem bl3PresLvlNext  : regFilePreserved [.x5, .x9, .x18]     bl3LvlNextSym.res.st.regs  = true := rfl

private theorem bl3MemZero36  : bl3Zero36Sym.res.st.mem  = [] := rfl
private theorem bl3MemIdxPre  : bl3IdxPreSym.res.st.mem  = [] := rfl
private theorem bl3MemIdxPost : bl3IdxPostSym.res.st.mem = [] := rfl
private theorem bl3MemIdxStA  : bl3IdxStASym.res.st.mem  = [] := rfl
private theorem bl3MemIdxStB  : bl3IdxStBSym.res.st.mem  = [] := rfl
private theorem bl3MemLvlNext : bl3LvlNextSym.res.st.mem = [] := rfl

/-! ### Phase 2: Merkle Reduction (`26..50` -> `htMerklePairL3M`, `25..54` -> `buildL3LevelsM`) -/

private theorem bl3IdxLoop_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (h : Nat) (hh : h < 8) :
    let cnt := 2 ^ (8 - h)
    ∀ (rem : Nat) (idx : Nat) (rest acc : List Node) (s : MachineState),
      idx + (rem + 1) = cnt →
      rest.length = 2 * (rem + 1) →
      acc.length = idx →
      s.pc = baseHnm + 0x3bc#64 + BitVec.ofNat 64 (4 * 26) →
      s.getReg .x9  = BitVec.ofNat 64 h →
      s.getReg .x18 = BitVec.ofNat 64 cnt →
      s.getReg .x19 = BitVec.ofNat 64 idx →
      s.getReg .x20 = ADDR_L3_HEAP →
      (∀ k < 2 * (rem + 1), NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx + k))) (rest.getD k 0)) →
      (∀ j < idx, NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (cnt + j))) (acc.reverse.getD j 0) ∧
        InMerkle 1 (acc.reverse.getD j 0)) →
      SimRun image s (htMerklePairL3M h idx rest acc) ((rem + 1) * 82)
        (fun t nxt c =>
          t.pc = baseHnm + 0x3bc#64 + BitVec.ofNat 64 (4 * 44) ∧
          nxt.length = cnt ∧
          (∀ j < cnt, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (cnt + j))) (nxt.getD j 0) ∧
            InMerkle 1 (nxt.getD j 0)) ∧
          RegsPreserved bl3IdxClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (2 * cnt))] s t ∧
          c.steps = (rem + 1) * 82 ∧
          c.cycles = (rem + 1) * (83 + 2 * ORACLE_QUERY_RISCV_CYCLES) ∧
          c.blocks = 2 * (rem + 1) ∧
          c.calls = 2 * (rem + 1)) := by
  set base := baseHnm + 0x3bc#64 with hbase
  have hcode : CodeAt image base CODE_build_l3_heap := hc.bl3
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) bl3IdxPre := by
    simpa [bl3IdxPre] using CodeAt.sub hcode 26 3 (by decide)
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) bl3IdxPost := by
    simpa [bl3IdxPost] using CodeAt.sub hcode 30 7 (by decide)
  have hsubSA : CodeAt image (base + BitVec.ofNat 64 (4 * 39)) bl3IdxStA := by
    simpa [bl3IdxStA] using CodeAt.sub hcode 39 2 (by decide)
  have hsubSB : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) bl3IdxStB := by
    simpa [bl3IdxStB] using CodeAt.sub hcode 42 2 (by decide)
  intro cnt
  have hcnt_le : cnt ≤ 256 := by
    have : 8 - h ≤ 8 := by omega
    exact Nat.pow_le_pow_right (by decide) this
  -- Helper for ONE iteration (`26..50`)
  have hOneIdx : ∀ (idx : Nat) (hidx : idx < cnt) (l r : Node) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 26) →
      s.getReg .x9  = BitVec.ofNat 64 h →
      s.getReg .x18 = BitVec.ofNat 64 cnt →
      s.getReg .x19 = BitVec.ofNat 64 idx →
      s.getReg .x20 = ADDR_L3_HEAP →
      NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx))) l →
      NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx + 1))) r →
      SimRun image s (htNodeHashM 3 0 idx h l r) 82
        (fun v ans c1 =>
          v.pc = base + BitVec.ofNat 64 (4 * (if idx + 1 < cnt then 26 else 44)) ∧
          v.getReg .x19 = BitVec.ofNat 64 (idx + 1) ∧
          NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (cnt + idx))) (merkleNodeOf 1 ans) ∧
          RegsPreserved bl3IdxClob s v ∧
          MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + idx + 1))] s v ∧
          c1.steps = 82 ∧
          c1.cycles = 83 + 2 * ORACLE_QUERY_RISCV_CYCLES ∧
          c1.blocks = 2 ∧ c1.calls = 2) := by
    intro idx hidx l r s hpc hs1 hs2 hs3 hs4 hl hr
    have hdst_add : BitVec.ofNat 64 cnt + BitVec.ofNat 64 idx = BitVec.ofNat 64 (cnt + idx) := by
      rw [bv_ofNat_add]
    have hch_base : ADDR_L3_HEAP + ((BitVec.ofNat 64 cnt + BitVec.ofNat 64 idx) <<< ((6#64 : Word).toNat % 64)) =
        BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx)) := by
      rw [hdst_add, bv_l3_slot2 (cnt + idx) (by omega)]; congr 1; omega
    have hch_r : BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx)) + 32#64 =
        BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx + 1)) := by
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hch_r8 : BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx)) + 40#64 =
        BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx + 1)) + 8#64 := by
      rw [← hch_r, BitVec.add_assoc]; exact congrArg (_ + ·) (by decide)
    have hch_r16 : BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx)) + 48#64 =
        BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx + 1)) + 16#64 := by
      rw [← hch_r, BitVec.add_assoc]; exact congrArg (_ + ·) (by decide)
    -- `bl3IdxPre` (`26..28`): `s5 = cnt + idx`, `t0 = HEAP + (s5 << 6)`
    have hstP := symRun_reloc bl3IdxPreSym bl3IndepIdxPre hsubPre s hpc
      (by dsimp only [Result.obligs, bl3IdxPreSym.res, Oblig.all])
    set p0 := bl3IdxPreSym.res.st.toState s (bl3IdxPreSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)) with hp0
    have hp0pc : p0.pc = base + BitVec.ofNat 64 (4 * 29) := by
      rw [hp0, SymState.toState_pc]; dsimp only [bl3IdxPreSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregP : RegsPreserved [.x5, .x21] s p0 := SymState.regsPreserved bl3PresIdxPre s _
    have hmemP : ∀ a, p0.getMem a = s.getMem a := SymState.memEq_of_nil bl3MemIdxPre s _
    have hp0_5 : p0.getReg .x5 = BitVec.ofNat 64 (0x50000 + 32 * (2 * cnt + 2 * idx)) := by
      rw [hp0, SymState.toState_getReg]; dsimp only [bl3IdxPreSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs2, hs3, hs4, hch_base]
    have hp0_21 : p0.getReg .x21 = BitVec.ofNat 64 (cnt + idx) := by
      rw [hp0, SymState.toState_getReg]; dsimp only [bl3IdxPreSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs2, hs3, hdst_add]
    -- `jal t4, ld6` (`29`): `a2..a7` = the two child nodes
    have hf_ld6 : fetch image p0 = some (.base (.JAL .x29 0x173c#21)) := by
      rw [CodeAt.fetch_at hcode 29 0x73c01eef#32 rfl p0 hp0pc]; rfl
    obtain ⟨p1, hstL, hp1pc, _, hregL, hmemL, hp1_12, hp1_13, hp1_14, hp1_15, hp1_16, hp1_17⟩ :=
      SgShared.ld6_spec hc.ld6 p0 hf_ld6
        (by rw [hp0pc, hbase, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide))
        (by rw [hp0_5, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [hp0_5, bv_ofNat_toNat_of_lt (by omega), show MEMORY_BYTES = 0x1000000 from rfl]; omega)
    have hp1pc' : p1.pc = base + BitVec.ofNat 64 (4 * 30) := by rw [hp1pc, hp0pc, SgMilli.milli_pc_next]
    have hp1_9 : p1.getReg .x9 = BitVec.ofNat 64 h := by
      rw [hregL .x9 (by decide), hregP .x9 (by decide), hs1]
    have hp1_19 : p1.getReg .x19 = BitVec.ofNat 64 idx := by
      rw [hregL .x19 (by decide), hregP .x19 (by decide), hs3]
    -- `bl3IdxPost` (`30..36`): header in `a0`, `a1 = 0`
    have hstQ := symRun_reloc bl3IdxPostSym bl3IndepIdxPost hsubPost p1 hp1pc'
      (by dsimp only [Result.obligs, bl3IdxPostSym.res, Oblig.all])
    set u0 := bl3IdxPostSym.res.st.toState p1 (bl3IdxPostSym.res.pc.eval p1 + ((base + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hu0
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 37) := by
      rw [hu0, SymState.toState_pc]; dsimp only [bl3IdxPostSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregQ : RegsPreserved [.x6, .x10, .x11] p1 u0 := SymState.regsPreserved bl3PresIdxPost p1 _
    have hmemQ : ∀ a, u0.getMem a = p1.getMem a := SymState.memEq_of_nil bl3MemIdxPost p1 _
    have hregIP : RegsPreserved (.x21 :: callerClob) s u0 := fun r hr => by
      rw [hregQ r (fun h => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide)),
        hregL r (fun h => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
        hregP r (fun h => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide))]
    have hmemIP : ∀ a, u0.getMem a = s.getMem a := fun a => by rw [hmemQ, hmemL, hmemP]
    -- `jal ra, hash_merge_m` (`37`)
    have hf_hcallM : fetch image u0 = some (.base (.JAL .x1 0x1ffbe4#21)) := by
      rw [CodeAt.fetch_at hcode 37 0xbe5ff0ef#32 rfl u0 hu0pc]; rfl
    have hcallM := Steps.of_jal_ra hf_hcallM
    set u1 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 0x1ffbe4#21) with hu1
    have hu1pc : u1.pc = baseHnm + 0x34#64 := by
      change u0.pc + signExtend21 0x1ffbe4#21 = baseHnm + 0x34#64
      rw [hu0pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (baseHnm + ·) (by decide)
    have hhdr : u1.getReg .x10 = packHdr0 0 KIND_H_HT 3 idx h 0 0 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; dsimp only [bl3IdxPostSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hp1_9, hp1_19, show (16#64 : Word).toNat % 64 = 16 from rfl, show (28#64 : Word).toNat % 64 = 28 from rfl]
      exact packHdr0_hHt3 idx h (by omega) (by omega)
    have hu1r : ∀ r, Reg.x1 ≠ r → r ∉ [Reg.x6, Reg.x10, Reg.x11] → u1.getReg r = p1.getReg r := fun r h1 h2 => by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1, hregQ r h2]
    have hmerge := mergeRep_spec (ret := base + BitVec.ofNat 64 (4 * 38)) hc.rep hc.hmm u1 hu1pc
      (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc,
            BitVec.add_assoc, show BitVec.ofNat 64 (4 * 37) + 4#64 = BitVec.ofNat 64 (4 * 38) from by decide,
            bv_ret_align hcode 38])
      (off := 0x1558#21)
      (fun u hu => by rw [CodeAt.fetch_at hcode 38 0x558010ef#32 rfl u hu]; rfl)
      (by rw [hbase, BitVec.add_assoc, BitVec.add_assoc]
          exact congrArg (baseHnm + ·) (by decide))
      KIND_H_HT 3 0 idx h (by decide) l r hhdr
      (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu0, SymState.toState_getReg]; rfl)
      (by rw [hu1r .x12 (by decide) (by decide), hp1_12, hp0_5, hmemP]; exact hl.1)
      (by rw [hu1r .x13 (by decide) (by decide), hp1_13, hp0_5, hmemP]; exact hl.2.1)
      (by rw [hu1r .x14 (by decide) (by decide), hp1_14, hp0_5, hmemP]; exact hl.2.2)
      (by rw [hu1r .x15 (by decide) (by decide), hp1_15, hp0_5, hmemP, hch_r]; exact hr.1)
      (by rw [hu1r .x16 (by decide) (by decide), hp1_16, hp0_5, hmemP, hch_r8]; exact hr.2.1)
      (by rw [hu1r .x17 (by decide) (by decide), hp1_17, hp0_5, hmemP, hch_r16]; exact hr.2.2)
    have hrunM := SimRun.steps_then (((hstP.trans hstL).trans hstQ).trans hcallM) hmerge
    rw [show (hQuery (wireCircuit 1 le_rfl KIND_H_HT 3 0 idx h 0 [l, r]) >>= fun x =>
        hQuery (wireRep KIND_H_HT 3 0 idx h 0 x)) = htNodeHashM 3 0 idx h l r from
      (htNodeHashM_L3 (by omega) 0 idx l r).symm] at hrunM
    have hfin := SimRun.then_exists_steps hrunM (k := 9)
      (Q := fun v ans c1 =>
        v.pc = base + BitVec.ofNat 64 (4 * (if idx + 1 < cnt then 26 else 44)) ∧
        v.getReg .x19 = BitVec.ofNat 64 (idx + 1) ∧
        NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (cnt + idx))) (merkleNodeOf 1 ans) ∧
        RegsPreserved bl3IdxClob s v ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + idx + 1))] s v ∧
        c1.steps = 82 ∧ c1.cycles = 83 + 2 * ORACLE_QUERY_RISCV_CYCLES ∧
        c1.blocks = 2 ∧ c1.calls = 2)
      (fun u4 ans c1 hP1 _ => by
        obtain ⟨c1', ⟨hu4pc, hu4_10, hu4_11, hu4_12, hregM, hmemM, rfl⟩, _, rfl⟩ := hP1
        have hu4pc' : u4.pc = base + BitVec.ofNat 64 (4 * 39) := by
          rw [hu4pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 38) + 4#64 = BitVec.ofNat 64 (4 * 39) from by decide,
            bv_ret_align hcode 39]
        have hreg_u0_u4 : RegsPreserved callerClob u0 u4 := fun r hr => by
          have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
          have hrN : r ∉ houtNodeC1Clob := fun h => hr (by
            simp only [houtNodeC1Clob, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          rw [hregM r (by simp only [List.mem_cons, not_or]; exact ⟨hr1.symm, by simpa using hrN⟩),
            hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1]
        have hu4_18 : u4.getReg .x18 = BitVec.ofNat 64 cnt := by
          rw [hreg_u0_u4 .x18 (by decide), hregIP .x18 (by decide), hs2]
        have hu4_19 : u4.getReg .x19 = BitVec.ofNat 64 idx := by
          rw [hreg_u0_u4 .x19 (by decide), hregIP .x19 (by decide), hs3]
        have hu4_20 : u4.getReg .x20 = ADDR_L3_HEAP := by
          rw [hreg_u0_u4 .x20 (by decide), hregIP .x20 (by decide), hs4]
        have hu4_21 : u4.getReg .x21 = BitVec.ofNat 64 (cnt + idx) := by
          rw [hreg_u0_u4 .x21 (by decide), hregQ .x21 (by decide), hregL .x21 (by decide), hp0_21]
        have hdst_slot : ADDR_L3_HEAP + (BitVec.ofNat 64 (cnt + idx) <<< ((5#64 : Word).toNat % 64)) =
            BitVec.ofNat 64 (0x50000 + 32 * (cnt + idx)) := bv_l3_slot (cnt + idx) (by omega)
        -- `bl3IdxStA` (`39..40`): `t0 = HEAP + (s5 << 5)`
        have hstA := symRun_reloc bl3IdxStASym bl3IndepIdxStA hsubSA u4 hu4pc'
          (by dsimp only [Result.obligs, bl3IdxStASym.res, Oblig.all])
        set q0 := bl3IdxStASym.res.st.toState u4 (bl3IdxStASym.res.pc.eval u4 + ((base + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hq0
        have hq0pc : q0.pc = base + BitVec.ofNat 64 (4 * 41) := by
          rw [hq0, SymState.toState_pc]; dsimp only [bl3IdxStASym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregA : RegsPreserved [.x5] u4 q0 := SymState.regsPreserved bl3PresIdxStA u4 _
        have hmemA : ∀ a, q0.getMem a = u4.getMem a := SymState.memEq_of_nil bl3MemIdxStA u4 _
        have hq0_5 : q0.getReg .x5 = BitVec.ofNat 64 (0x50000 + 32 * (cnt + idx)) := by
          rw [hq0, SymState.toState_getReg]; dsimp only [bl3IdxStASym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hu4_20, hu4_21, hdst_slot]
        -- `jal t4, st3` (`41`)
        have hf_st3 : fetch image q0 = some (.base (.JAL .x29 0x16fc#21)) := by
          rw [CodeAt.fetch_at hcode 41 0x6fc01eef#32 rfl q0 hq0pc]; rfl
        obtain ⟨q1, hstS, hq1pc, _, hregS, hmemS, hndS⟩ :=
          SgShared.st3_node hc.st3 q0 hf_st3
            (by rw [hq0pc, hbase, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide))
            (by rw [hq0_5, bv_ofNat_toNat_of_lt (by omega)]; omega)
            (by rw [hq0_5, bv_ofNat_toNat_of_lt (by omega), show MEMORY_BYTES = 0x1000000 from rfl]; omega)
            (merkleNodeOf 1 ans)
            (by rw [hregA .x10 (by decide), hu4_10]) (by rw [hregA .x11 (by decide), hu4_11])
            (by rw [hregA .x12 (by decide), hu4_12])
        rw [hq0_5] at hndS hmemS
        have hq1pc' : q1.pc = base + BitVec.ofNat 64 (4 * 42) := by rw [hq1pc, hq0pc, SgMilli.milli_pc_next]
        -- `bl3IdxStB` (`42..43`): `s3 += 1 ; bltu s3, s2, 26`
        have hstB := symRun_reloc bl3IdxStBSym bl3IndepIdxStB hsubSB q1 hq1pc'
          (by dsimp only [Result.obligs, bl3IdxStBSym.res, Oblig.all])
        set v := bl3IdxStBSym.res.st.toState q1 (bl3IdxStBSym.res.pc.eval q1 + ((base + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hv
        have hregB : RegsPreserved [.x19] q1 v := SymState.regsPreserved bl3PresIdxStB q1 _
        have hmemB : ∀ a, v.getMem a = q1.getMem a := SymState.memEq_of_nil bl3MemIdxStB q1 _
        have hq1_18 : q1.getReg .x18 = BitVec.ofNat 64 cnt := by
          rw [hregS .x18 (by decide), hregA .x18 (by decide), hu4_18]
        have hq1_19 : q1.getReg .x19 = BitVec.ofNat 64 idx := by
          rw [hregS .x19 (by decide), hregA .x19 (by decide), hu4_19]
        have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        refine ⟨v, 9, 9, le_rfl, Steps.of_eq ((hstA.trans hstS).trans hstB) rfl rfl, ?_, ?_, ?_, ?_, ?_,
          rfl, (by dsimp only [ExecCost.add, bl3IdxPreSym.res, bl3IdxPostSym.res]; omega), rfl, rfl⟩
        · rw [hv, SymState.toState_pc]; dsimp only [bl3IdxStBSym.res, E.eval, CmpOp.eval, BinOp.eval]
          simp only [hq1_18, hq1_19, hidx1]
          by_cases hlt : idx + 1 < cnt
          · have hult : (BitVec.ofNat 64 (idx + 1)).ult (BitVec.ofNat 64 cnt) = true := by
              rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true hlt]
            simp only [hlt, hult, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
          · have hult : (BitVec.ofNat 64 (idx + 1)).ult (BitVec.ofNat 64 cnt) = false := by
              rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_false hlt]
            simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        · rw [hv, SymState.toState_getReg]; dsimp only [bl3IdxStBSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hq1_19, hidx1]
        · exact ⟨(hmemB _).trans hndS.1, (hmemB _).trans hndS.2.1, (hmemB _).trans hndS.2.2⟩
        · intro r hr
          have hrB : r ∉ [Reg.x19] := fun h => hr (by simp at h; subst h; decide)
          have hrS : r ∉ [Reg.x29] := fun h => hr (by simp at h; subst h; decide)
          have hrA : r ∉ [Reg.x5] := fun h => hr (by simp at h; subst h; decide)
          have hr0 : r ∉ callerClob := fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          have hrIP : r ∉ Reg.x21 :: callerClob := fun h => hr (List.mem_cons_of_mem _ h)
          rw [hregB r hrB, hregS r hrS, hregA r hrA, hreg_u0_u4 r hr0, hregIP r hrIP]
        · intro a ha
          have hsl := ha (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (cnt + idx + 1)) (by simp)
          rw [hmemB, hmemS a (fun rr hrr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrr; subst hrr
                rw [bv_ofNat_toNat_of_lt (by omega)]; dsimp only at hsl ⊢; omega),
            hmemA,
            hmemM a (fun r hr => by simp only [hashBufRange, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha (0x1000, 0x1060) (by simp)),
            hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemIP])
    exact hfin.conseq (by dsimp only [bl3IdxPreSym.res, bl3IdxPostSym.res]; decide) (fun _ _ _ h _ => h)
  -- Induction on `rem`
  intro rem
  induction rem with
  | zero =>
    intro idx rest acc s hidx hlen hacc hpc hs1 hs2 hs3 hs4 hch hpar
    rcases rest with _ | ⟨l, _ | ⟨r, rest'⟩⟩
    · simp at hlen
    · simp at hlen
    have hrest_nil : rest' = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
    subst hrest_nil
    rw [htMerklePairL3M, show htNodeExtra 3 h = 1 from htNodeExtra_l3 (by omega)]
    have hstep := hOneIdx idx (by omega) l r s hpc hs1 hs2 hs3 hs4
      (by simpa using hch 0 (by decide)) (by simpa using hch 1 (by decide))
    have hbind := hstep.bind (ideal₂ := fun ans => htMerklePairL3M h (idx + 1) [] (merkleNodeOf 1 ans :: acc)) (m₂ := 0)
      (P₂ := fun u ans _ t nxt c0 => t = u ∧ nxt = (merkleNodeOf 1 ans :: acc).reverse ∧ c0 = ExecCost.zero)
      (fun u ans _ _ _ => SimRun.of_steps_val _ (Steps.refl u))
    refine hbind.conseq (by omega) ?_
    rintro t nxt c ⟨u, ans, c1, c0, ⟨hupc, _, hnd, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    have hnotlt : ¬(idx + 1 < cnt) := by omega
    rw [if_neg hnotlt] at hupc
    have hmem' : MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (2 * cnt))] s t := by
      simpa [show cnt + idx + 1 = 2 * cnt by omega] using hmem
    refine ⟨hupc, by simp [hacc]; omega, ?_, hreg, hmem',
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega)⟩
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
      have hget : (acc.reverse ++ [merkleNodeOf 1 ans]).getD idx 0 = merkleNodeOf 1 ans := by
        have hlenR : acc.reverse.length = idx := by rw [List.length_reverse, hacc]
        rw [← hlenR, list_getD_append_eq]
      rw [hget]; exact ⟨hnd, inMerkle_merkleNodeOf 1 ans⟩
  | succ rem' ih =>
    intro idx rest acc s hidx hlen hacc hpc hs1 hs2 hs3 hs4 hch hpar
    rcases rest with _ | ⟨l, _ | ⟨r, rest'⟩⟩
    · simp at hlen
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    simp only [List.length_cons] at hlen
    rw [htMerklePairL3M, show htNodeExtra 3 h = 1 from htNodeExtra_l3 (by omega)]
    have hstep := hOneIdx idx (by omega) l r s hpc hs1 hs2 hs3 hs4
      (by simpa using hch 0 (by omega)) (by simpa using hch 1 (by omega))
    have hbind := hstep.bind
      (ideal₂ := fun ans => htMerklePairL3M h (idx + 1) rest' (merkleNodeOf 1 ans :: acc))
      (m₂ := (rem' + 1) * 82)
      (P₂ := fun u _ _ t nxt c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 44) ∧
        nxt.length = cnt ∧
        (∀ j < cnt, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (cnt + j))) (nxt.getD j 0) ∧
          InMerkle 1 (nxt.getD j 0)) ∧
        RegsPreserved bl3IdxClob u t ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (cnt + (idx + 1)), 0x50000 + 32 * (2 * cnt))] u t ∧
        c2.steps = (rem' + 1) * 82 ∧
        c2.cycles = (rem' + 1) * (83 + 2 * ORACLE_QUERY_RISCV_CYCLES) ∧
        c2.blocks = 2 * (rem' + 1) ∧ c2.calls = 2 * (rem' + 1))
      (fun u ans _ hP1 _ => by
        obtain ⟨hupc, hu19, hnd, hreg1, hmem1, _, _, _, _⟩ := hP1
        rw [if_pos (by omega : idx + 1 < cnt)] at hupc
        exact ih (idx + 1) rest' (merkleNodeOf 1 ans :: acc) u (by omega) (by omega) (by simp [hacc]) hupc
          (by rw [hreg1 .x9 (by decide), hs1])
          (by rw [hreg1 .x18 (by decide), hs2])
          hu19
          (by rw [hreg1 .x20 (by decide), hs4])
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
              have hget : (acc.reverse ++ [merkleNodeOf 1 ans]).getD idx 0 = merkleNodeOf 1 ans := by
                have hlenR : acc.reverse.length = idx := by rw [List.length_reverse, hacc]
                rw [← hlenR, list_getD_append_eq]
              rw [hget]; exact ⟨hnd, inMerkle_merkleNodeOf 1 ans⟩))
    refine hbind.conseq (by simp only [Nat.add_mul, Nat.one_mul]; omega) ?_
    rintro t nxt c ⟨u, ans, c1, c2, ⟨_, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
      ⟨htpc, hlen', hnds', hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    refine ⟨htpc, hlen', hnds', fun r hr => (hreg2 r hr).trans (hreg1 r hr), fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem2 a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h := ha (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (2 * cnt)) (by simp)
              rcases h with h | h <;> [left; right] <;> omega),
        hmem1 a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h := ha (0x50000 + 32 * (cnt + idx), 0x50000 + 32 * (2 * cnt)) (by simp)
              rcases h with h | h <;> [left; right] <;> omega)]
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hst2 ⊢; omega
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hcyc2 ⊢; omega
    · dsimp only [ExecCost.add]; omega
    · dsimp only [ExecCost.add]; omega

theorem bl3LvlLoop_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm) :
    ∀ (rem : Nat) (h : Nat) (cur : List Node) (acc : List (List Node)) (s : MachineState),
      h + (rem + 1) = 8 →
      cur.length = 2 ^ (9 - h) →
      acc.length = h + 1 →
      s.pc = baseHnm + 0x3bc#64 + BitVec.ofNat 64 (4 * 25) →
      s.getReg .x9  = BitVec.ofNat 64 h →
      s.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - h)) →
      s.getReg .x20 = ADDR_L3_HEAP →
      (∀ j < 2 ^ (9 - h), NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (9 - h) + j))) (cur.getD j 0)) →
      (∀ k ≤ h, (acc.reverse.getD k []).length = 2 ^ (9 - k) ∧
        ∀ j < 2 ^ (9 - k), NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (9 - k) + j))) ((acc.reverse.getD k []).getD j 0) ∧
          InMerkle (l3LvlExtra k) ((acc.reverse.getD k []).getD j 0)) →
      SimRun image s (buildL3LevelsM (rem + 1) h cur acc) ((2 ^ (rem + 2) - 2) * 82 + (rem + 1) * 5)
        (fun t lvls c =>
          t.pc = baseHnm + 0x3bc#64 + BitVec.ofNat 64 (4 * 48) ∧
          (L3HeapInMem t ⟨lvls⟩ ∧ L3HeapInMerkle ⟨lvls⟩) ∧
          RegsPreserved bl3LvlClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x50000, 0x50000 + 32 * (2 ^ (9 - h)))] s t ∧
          c.steps = (2 ^ (rem + 2) - 2) * 82 + (rem + 1) * 5 ∧
          c.cycles = (2 ^ (rem + 2) - 2) * (83 + 2 * ORACLE_QUERY_RISCV_CYCLES) + (rem + 1) * 5 ∧
          c.blocks = 2 * (2 ^ (rem + 2) - 2) ∧
          c.calls = 2 * (2 ^ (rem + 2) - 2)) := by
  set base := baseHnm + 0x3bc#64 with hbase
  have hcode : CodeAt image base CODE_build_l3_heap := hc.bl3
  have hsubZ36 : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) bl3Zero36 := by
    simpa [bl3Zero36] using CodeAt.sub hcode 25 1 (by decide)
  have hsubLN : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) bl3LvlNext := by
    simpa [bl3LvlNext] using CodeAt.sub hcode 44 4 (by decide)
  -- Single-insn `li s3, 0` (`25`)
  have hStep36 : ∀ (s : MachineState), s.pc = base + BitVec.ofNat 64 (4 * 25) →
      ∃ u : MachineState, Steps image s 1 1 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * 26) ∧
        u.getReg .x19 = 0#64 ∧ RegsPreserved [.x19] s u ∧ ∀ a, u.getMem a = s.getMem a := by
    intro s hpc
    have hst := symRun_reloc bl3Zero36Sym bl3IndepZero36 hsubZ36 s hpc
      (by dsimp only [Result.obligs, bl3Zero36Sym.res, Oblig.all])
    set u := bl3Zero36Sym.res.st.toState s (bl3Zero36Sym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hu
    refine ⟨u, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved bl3PresZero36 s _,
      SymState.memEq_of_nil bl3MemZero36 s _⟩
    · rw [hu, SymState.toState_pc]; dsimp only [bl3Zero36Sym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    · rw [hu, SymState.toState_getReg]; rfl
  intro rem
  induction rem with
  | zero =>
    intro h cur acc s hh hcur hacc hpc hs1 hs2 hs4 hcurM haccM
    have hh7 : h = 7 := by omega
    subst hh7
    rw [buildL3LevelsM]
    obtain ⟨u0, hst36, hu0pc, hu0_19, hreg36, hmem36⟩ := hStep36 s hpc
    have hidx := bl3IdxLoop_spec hc 7 (by decide) 1 0 cur [] u0 (by decide) (by simpa using hcur) rfl hu0pc
      (by rw [hreg36 .x9 (by decide), hs1])
      (by rw [hreg36 .x18 (by decide), hs2]) hu0_19
      (by rw [hreg36 .x20 (by decide), hs4])
      (fun k hk => by
        have h0 := hcurM k (by omega)
        have hidx0 : 2 * 2 ^ (8 - 7) + 2 * 0 + k = 2 ^ (9 - 7) + k := by omega
        rw [hidx0]; exact ⟨(hmem36 _).trans h0.1, (hmem36 _).trans h0.2.1, (hmem36 _).trans h0.2.2⟩)
      (fun j hj => by omega)
    have hrun := SimRun.steps_then hst36 hidx
    have hfin := SimRun.then_exists_steps hrun (k := 4)
      (Q := fun v nxt c =>
        v.pc = base + BitVec.ofNat 64 (4 * 48) ∧
        (L3HeapInMem v ⟨(nxt :: acc).reverse⟩ ∧ L3HeapInMerkle ⟨(nxt :: acc).reverse⟩) ∧
        RegsPreserved bl3LvlClob s v ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000, 0x50000 + 32 * 4)] s v ∧
        c.steps = 2 * 82 + 5 ∧
        c.cycles = 2 * (83 + 2 * ORACLE_QUERY_RISCV_CYCLES) + 5 ∧
        c.blocks = 4 ∧ c.calls = 4)
      (fun u1 nxt c1 hP1 _ => by
        obtain ⟨c1', ⟨hu1pc, hnxtL, hnxtM, hregI, hmemI, hstI, hcycI, hblkI, hcalI⟩, _, rfl⟩ := hP1
        have hstLN := symRun_reloc bl3LvlNextSym bl3IndepLvlNext hsubLN u1 hu1pc
          (by dsimp only [Result.obligs, bl3LvlNextSym.res, Oblig.all])
        set v := bl3LvlNextSym.res.st.toState u1 (bl3LvlNextSym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 44)) - 0x1000#64)) with hv
        have hregLN : RegsPreserved [.x5, .x9, .x18] u1 v := SymState.regsPreserved bl3PresLvlNext u1 _
        have hmemLN : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil bl3MemLvlNext u1 _
        have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 48) := by
          rw [hv, SymState.toState_pc]; dsimp only [bl3LvlNextSym.res, E.eval, CmpOp.eval, BinOp.eval]
          simp only [hregI .x9 (by decide), hreg36 .x9 (by decide), hs1,
            show (BitVec.ofNat 64 7 + 1#64 : Word).ult 8#64 = false from by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hmem_s_v : MemEqOutside [(0x1000, 0x1060), (0x50000, 0x50000 + 32 * 4)] s v := fun a ha => by
          rw [hmemLN, hmemI a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h := ha (0x50000, 0x50000 + 32 * 4) (by simp); rcases h with h | h <;> [left; right] <;> omega),
            hmem36]
        refine ⟨v, 4, 4, le_rfl, Steps.of_eq hstLN rfl rfl, hvpc, ?_, ?_, hmem_s_v,
          (by dsimp only [ExecCost.add]; omega), (by dsimp only [ExecCost.add]; omega),
          (by dsimp only [ExecCost.add]; omega), (by dsimp only [ExecCost.add]; omega)⟩
        · refine ⟨⟨by simp [hacc], fun k hk => ?_⟩, ⟨by simp [hacc], fun k hk => ?_⟩⟩
          · rw [L3Heap.level]; dsimp only; rw [List.reverse_cons]
            by_cases hk8 : k < 8
            · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hacc]; exact hk8)]
              obtain ⟨hlk, hmk⟩ := haccM k (by omega)
              refine ⟨hlk, fun j hj => ?_⟩
              have hpow : 4 ≤ 2 ^ (9 - k) := by
                show 2 ^ 2 ≤ 2 ^ (9 - k); exact Nat.pow_le_pow_right (by decide) (by omega)
              have hslot_eq : ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)) =
                  BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (9 - k) + j)) := by
                rw [show ADDR_L3_HEAP = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add]
              rw [hslot_eq]
              have hpow_le : 2 ^ (9 - k) ≤ 512 := by
                show 2 ^ (9 - k) ≤ 2 ^ 9; exact Nat.pow_le_pow_right (by decide) (by omega)
              exact (hmk j hj).1.of_memEqOutside hmem_s_v
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl <;>
                                  (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl <;>
                                  (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
            · have hk_eq : k = 8 := by omega
              subst hk_eq
              have hget : (acc.reverse ++ [nxt]).getD 8 [] = nxt := by
                have hlenR : acc.reverse.length = 8 := by rw [List.length_reverse, hacc]
                rw [← hlenR, list_getD_append_eq]
              rw [hget]
              refine ⟨by simpa using hnxtL, fun j hj => ?_⟩
              have hslot_eq : ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 8) + j)) =
                  BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (8 - 7) + j)) := by
                rw [show ADDR_L3_HEAP = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add]
              rw [hslot_eq]
              have h := (hnxtM j hj).1
              exact ⟨(hmemLN _).trans h.1, (hmemLN _).trans h.2.1, (hmemLN _).trans h.2.2⟩
          · rw [L3Heap.level]; dsimp only; rw [List.reverse_cons]
            by_cases hk8 : k < 8
            · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hacc]; exact hk8)]
              obtain ⟨hlk, hmk⟩ := haccM k (by omega)
              exact ⟨hlk, fun j hj => (hmk j hj).2⟩
            · have hk_eq : k = 8 := by omega
              subst hk_eq
              have hget : (acc.reverse ++ [nxt]).getD 8 [] = nxt := by
                have hlenR : acc.reverse.length = 8 := by rw [List.length_reverse, hacc]
                rw [← hlenR, list_getD_append_eq]
              rw [hget]
              exact ⟨by simpa using hnxtL, fun j hj => (hnxtM j hj).2⟩
        · intro r hr
          have hrLN : r ∉ [Reg.x5, Reg.x9, Reg.x18] := fun h => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide)
          have hrI : r ∉ bl3IdxClob := fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          have hr36 : r ∉ [Reg.x19] := fun h => hr (by simp at h; subst h; decide)
          rw [hregLN r hrLN, hregI r hrI, hreg36 r hr36])
    have hbind := hfin.bind (ideal₂ := fun nxt => buildL3LevelsM 0 8 nxt (nxt :: acc)) (m₂ := 0)
      (P₂ := fun u nxt _ t lvls c0 => t = u ∧ lvls = (nxt :: acc).reverse ∧ c0 = ExecCost.zero)
      (fun u nxt _ _ _ => SimRun.of_steps_val _ (Steps.refl u))
    refine hbind.conseq (by decide) ?_
    rintro t lvls c ⟨u, nxt, c1, c0, ⟨hvpc, hhp, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    exact ⟨hvpc, hhp, hreg, hmem,
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega)⟩
  | succ rem' ih =>
    intro h cur acc s hh hcur hacc hpc hs1 hs2 hs4 hcurM haccM
    have hh_lt : h < 7 := by omega
    have hcnt_pos : 1 ≤ 2 ^ (8 - h) := Nat.one_le_pow _ _ (by decide)
    have hcnt_eq : 2 ^ (8 - h) = 2 ^ (rem' + 2) := by congr 1; omega
    have hcur_eq : 2 ^ (9 - h) = 2 * 2 ^ (8 - h) := by
      rw [show 9 - h = (8 - h) + 1 by omega, pow_succ']
    have hcnt_half : (BitVec.ofNat 64 (2 ^ (8 - h))) >>> ((1#64 : Word).toNat % 64) =
        BitVec.ofNat 64 (2 ^ (8 - (h + 1))) := by
      rw [show ((1#64 : Word).toNat % 64) = 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      have hle256 : 2 ^ (8 - h) ≤ 256 := by
        show 2 ^ (8 - h) ≤ 2 ^ 8; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hle128 : 2 ^ (8 - (h + 1)) ≤ 256 := by
        show 2 ^ (8 - (h + 1)) ≤ 2 ^ 8; exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1 = 2 by decide,
        show 8 - h = (8 - (h + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]
    rw [buildL3LevelsM]
    obtain ⟨u0, hst36, hu0pc, hu0_19, hreg36, hmem36⟩ := hStep36 s hpc
    have hidx := bl3IdxLoop_spec hc h (by omega) (2 ^ (8 - h) - 1) 0 cur [] u0 (by omega)
      (by rw [hcur, hcur_eq]; omega) rfl hu0pc
      (by rw [hreg36 .x9 (by decide), hs1])
      (by rw [hreg36 .x18 (by decide), hs2]) hu0_19
      (by rw [hreg36 .x20 (by decide), hs4])
      (fun k hk => by
        have hk' : k < 2 ^ (9 - h) := by omega
        have h0 := hcurM k hk'
        have hidx0 : 2 * 2 ^ (8 - h) + 2 * 0 + k = 2 ^ (9 - h) + k := by omega
        rw [hidx0]; exact ⟨(hmem36 _).trans h0.1, (hmem36 _).trans h0.2.1, (hmem36 _).trans h0.2.2⟩)
      (fun j hj => by omega)
    have hrun := SimRun.steps_then hst36 hidx
    have hfin := SimRun.then_exists_steps hrun (k := 4)
      (Q := fun v nxt c1 =>
        v.pc = base + BitVec.ofNat 64 (4 * 25) ∧
        v.getReg .x9 = BitVec.ofNat 64 (h + 1) ∧
        v.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - (h + 1))) ∧
        nxt.length = 2 ^ (8 - h) ∧
        (∀ j < 2 ^ (8 - h), NodeAt v (BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (8 - h) + j))) (nxt.getD j 0) ∧
          InMerkle 1 (nxt.getD j 0)) ∧
        RegsPreserved bl3LvlClob s v ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (2 ^ (8 - h)), 0x50000 + 32 * (2 ^ (9 - h)))] s v ∧
        c1.steps = 2 ^ (8 - h) * 82 + 5 ∧
        c1.cycles = 2 ^ (8 - h) * (83 + 2 * ORACLE_QUERY_RISCV_CYCLES) + 5 ∧
        c1.blocks = 2 * 2 ^ (8 - h) ∧ c1.calls = 2 * 2 ^ (8 - h))
      (fun u1 nxt c1 hP1 _ => by
        obtain ⟨c1', ⟨hu1pc, hnxtL, hnxtM, hregI, hmemI, hstI, hcycI, hblkI, hcalI⟩, _, rfl⟩ := hP1
        have hstLN := symRun_reloc bl3LvlNextSym bl3IndepLvlNext hsubLN u1 hu1pc
          (by dsimp only [Result.obligs, bl3LvlNextSym.res, Oblig.all])
        set v := bl3LvlNextSym.res.st.toState u1 (bl3LvlNextSym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 44)) - 0x1000#64)) with hv
        have hregLN : RegsPreserved [.x5, .x9, .x18] u1 v := SymState.regsPreserved bl3PresLvlNext u1 _
        have hmemLN : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil bl3MemLvlNext u1 _
        have hu1_9 : u1.getReg .x9 = BitVec.ofNat 64 h := by rw [hregI .x9 (by decide), hreg36 .x9 (by decide), hs1]
        have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 (2 ^ (8 - h)) := by rw [hregI .x18 (by decide), hreg36 .x18 (by decide), hs2]
        have hh1 : BitVec.ofNat 64 h + 1#64 = BitVec.ofNat 64 (h + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        refine ⟨v, 4, 4, le_rfl, Steps.of_eq hstLN rfl rfl, ?_, ?_, ?_, hnxtL, ?_, ?_, ?_,
          (by dsimp only [ExecCost.add]; rw [show 2 ^ (8 - h) - 1 + 1 = 2 ^ (8 - h) by omega] at hstI; omega),
          (by dsimp only [ExecCost.add]; rw [show 2 ^ (8 - h) - 1 + 1 = 2 ^ (8 - h) by omega] at hcycI; omega),
          (by dsimp only [ExecCost.add]; omega), (by dsimp only [ExecCost.add]; omega)⟩
        · rw [hv, SymState.toState_pc]; dsimp only [bl3LvlNextSym.res, E.eval, CmpOp.eval, BinOp.eval]
          have hult : (BitVec.ofNat 64 (h + 1)).ult 8#64 = true := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl, decide_eq_true (by omega)]
          simp only [hu1_9, hh1, hult, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        · rw [hv, SymState.toState_getReg]; dsimp only [bl3LvlNextSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hu1_9, hh1]
        · rw [hv, SymState.toState_getReg]; dsimp only [bl3LvlNextSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hu1_18, hcnt_half]
        · intro j hj; have h0 := (hnxtM j hj).1
          exact ⟨⟨(hmemLN _).trans h0.1, (hmemLN _).trans h0.2.1, (hmemLN _).trans h0.2.2⟩, (hnxtM j hj).2⟩
        · intro r hr
          have hrLN : r ∉ [Reg.x5, Reg.x9, Reg.x18] := fun h => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide)
          have hrI : r ∉ bl3IdxClob := fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          have hr36 : r ∉ [Reg.x19] := fun h => hr (by simp at h; subst h; decide)
          rw [hregLN r hrLN, hregI r hrI, hreg36 r hr36]
        · intro a ha
          rw [hmemLN, hmemI a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · simpa [Nat.add_zero, hcur_eq] using ha (0x50000 + 32 * (2 ^ (8 - h)), 0x50000 + 32 * (2 ^ (9 - h))) (by simp)), hmem36])
    have hbind := hfin.bind
      (ideal₂ := fun nxt => buildL3LevelsM (rem' + 1) (h + 1) nxt (nxt :: acc))
      (m₂ := (2 ^ (rem' + 2) - 2) * 82 + (rem' + 1) * 5)
      (P₂ := fun v _ _ t lvls c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 48) ∧
        (L3HeapInMem t ⟨lvls⟩ ∧ L3HeapInMerkle ⟨lvls⟩) ∧
        RegsPreserved bl3LvlClob v t ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000, 0x50000 + 32 * (2 ^ (9 - (h + 1))))] v t ∧
        c2.steps = (2 ^ (rem' + 2) - 2) * 82 + (rem' + 1) * 5 ∧
        c2.cycles = (2 ^ (rem' + 2) - 2) * (83 + 2 * ORACLE_QUERY_RISCV_CYCLES) + (rem' + 1) * 5 ∧
        c2.blocks = 2 * (2 ^ (rem' + 2) - 2) ∧ c2.calls = 2 * (2 ^ (rem' + 2) - 2))
      (fun v nxt _ hP1 _ => by
        obtain ⟨hvpc, hv9, hv18, hnxtL, hnxtM, hreg1, hmem1, _, _, _, _⟩ := hP1
        have h9eq : 9 - (h + 1) = 8 - h := by omega
        exact ih (h + 1) nxt (nxt :: acc) v (by omega) (by rw [h9eq]; exact hnxtL) (by simp [hacc])
          hvpc hv9 hv18 (by rw [hreg1 .x20 (by decide), hs4])
          (by rw [h9eq]; exact fun j hj => (hnxtM j hj).1)
          (fun k hk => by
            rw [List.reverse_cons]
            by_cases hkh : k ≤ h
            · rw [list_getD_append_lt _ _ _ _ (by rw [List.length_reverse, hacc]; omega)]
              obtain ⟨hlk, hmk⟩ := haccM k hkh
              refine ⟨hlk, fun j hj => ?_⟩
              have hpow : 2 ^ (9 - h) ≤ 2 ^ (9 - k) := Nat.pow_le_pow_right (by decide) (by omega)
              have hpow_le : 2 ^ (9 - k) ≤ 512 := by
                show 2 ^ (9 - k) ≤ 2 ^ 9; exact Nat.pow_le_pow_right (by decide) (by omega)
              exact ⟨(hmk j hj).1.of_memEqOutside hmem1
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl <;>
                                  (rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl <;>
                                  (rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
                (hmk j hj).2⟩
            · have hk_eq : k = h + 1 := by omega
              subst hk_eq
              have hget : (acc.reverse ++ [nxt]).getD (h + 1) [] = nxt := by
                have hlenR : acc.reverse.length = h + 1 := by rw [List.length_reverse, hacc]
                rw [← hlenR, list_getD_append_eq]
              rw [hget, h9eq]
              exact ⟨hnxtL, hnxtM⟩))
    have hpow_sum : 2 ^ (8 - h) + (2 ^ (rem' + 2) - 2) = 2 ^ (rem' + 1 + 2) - 2 := by
      set P := 2 ^ (rem' + 2)
      have hge2 : 2 ≤ P := by
        calc (2 : Nat) = 2 ^ 1 := by decide
          _ ≤ 2 ^ (rem' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hP2 : 2 ^ (rem' + 1 + 2) = 2 * P := by
        rw [show rem' + 1 + 2 = (rem' + 2) + 1 by omega, pow_succ']
      rw [hcnt_eq, hP2]; omega
    refine hbind.conseq (by
      have hm : (2 ^ (8 - h) - 1 + 1) * 82 = 2 ^ (8 - h) * 82 := by congr 1; omega
      have hmul : 2 ^ (8 - h) * 82 + (2 ^ (rem' + 2) - 2) * 82 = (2 ^ (rem' + 1 + 2) - 2) * 82 := by
        rw [← Nat.add_mul, hpow_sum]
      omega) ?_
    rintro t lvls c ⟨v, nxt, c1, c2, ⟨_, _, _, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
      ⟨htpc, hhp, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    have h9eq : 9 - (h + 1) = 8 - h := by omega
    refine ⟨htpc, hhp, fun r hr => (hreg2 r hr).trans (hreg1 r hr), fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem2 a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h0 := ha (0x50000, 0x50000 + 32 * (2 ^ (9 - h))) (by simp)
              rw [h9eq]; rcases h0 with h0 | h0 <;> [left; right] <;> omega),
        hmem1 a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h0 := ha (0x50000, 0x50000 + 32 * (2 ^ (9 - h))) (by simp)
              rcases h0 with h0 | h0 <;> [left; right] <;> omega)]
    · dsimp only [ExecCost.add]
      have hmul : 2 ^ (8 - h) * 82 + (2 ^ (rem' + 2) - 2) * 82 = (2 ^ (rem' + 1 + 2) - 2) * 82 := by
        rw [← Nat.add_mul, hpow_sum]
      omega
    · dsimp only [ExecCost.add]
      have hmul : 2 ^ (8 - h) * (83 + 2 * ORACLE_QUERY_RISCV_CYCLES) +
          (2 ^ (rem' + 2) - 2) * (83 + 2 * ORACLE_QUERY_RISCV_CYCLES) =
          (2 ^ (rem' + 1 + 2) - 2) * (83 + 2 * ORACLE_QUERY_RISCV_CYCLES) := by
        rw [← Nat.add_mul, hpow_sum]
      omega
    · dsimp only [ExecCost.add]; omega
    · dsimp only [ExecCost.add]; omega


end ShrincsGolfCandidate.M167_2832.Machine.L3HeapLevels
