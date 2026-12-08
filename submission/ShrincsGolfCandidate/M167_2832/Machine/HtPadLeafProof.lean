import ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
import ShrincsGolfCandidate.M167_2832.Machine.SgHdrHash

/-!
# `M167_2832` Secret-Pad Leaf Proof (`HtPadLeafProof.lean`)

Proves `htPadLeaf_spec` (`CODE_ht_pad_leaf`, 28 insns + 30 NOPs, 7 blocks, 2 hash calls, one more of each on layers 0 to 2) via
`HtLeafCode`, matching `Scheme.htPadLeafM`: PRF query through the shared `hdr_hash` helper (`SgHdrHash.lean`), no frame,
tail jump to `rep_leaf + 4`. `leafCall_spec` (the leaf hash and the call of `rep_leaf`) also serves `ht_leaf`;
`leafJump_spec` is its tail-jump form.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli
open ShrincsGolfCandidate.M167_2832.Machine.SgHdrHash

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def hplA     : List (BitVec 32) := CODE_ht_pad_leaf.take 6
private def hplZInit : List (BitVec 32) := (CODE_ht_pad_leaf.drop 7).take 3
private def hplHash  : List (BitVec 32) := (CODE_ht_pad_leaf.drop 13).take 13

shrincs_block hplASym     := symRun {} hplA     0x1000#64 8
shrincs_block hplZInitSym := symRun {} hplZInit 0x1000#64 6
shrincs_block hplHashSym  := symRun {} hplHash  0x1000#64 16

private theorem hplIndepA     : allPcIndep hplA     = true := rfl
private theorem hplIndepZInit : allPcIndep hplZInit = true := rfl
private theorem hplIndepHash  : allPcIndep hplHash  = true := rfl

private theorem hplPresA     : regFilePreserved [.x6, .x7, .x13, .x14] hplASym.res.st.regs = true := rfl
private theorem hplPresZInit : regFilePreserved [.x5, .x6, .x28] hplZInitSym.res.st.regs = true := rfl
private theorem hplPresHash  : regFilePreserved [.x5, .x7, .x10, .x11, .x29, .x30, .x31] hplHashSym.res.st.regs = true := rfl
private theorem hplMemA      : hplASym.res.st.mem = [] := rfl
private theorem hplMemZInit  : hplZInitSym.res.st.mem = [] := rfl
private theorem hplZLoopEq   : (CODE_ht_pad_leaf.drop 10).take 3 = CODE_zeroLoop := by decide

/-- Registers written by `ht_pad_leaf` before the tail jump to `rep_leaf`. -/
private def hplClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31]

/-- Memory footprint allowed to `ht_pad_leaf`: `HBUF/HOUT`, `WBUF`, and 16 B below `sp` (no longer written). -/
def hplRange (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (sp.toNat - 16, sp.toNat)]

theorem htLeafExtra_le (ly : Nat) : htLeafExtra ly ≤ 1 := by unfold htLeafExtra; split_ifs <;> decide

/-- The leaf hash of layer `layer` with its packet at `ADDR_WBUF`, then `jal ra` to `rep_leaf` (`ht_leaf`, layer in `s0`) or
    to its second word (`ht_pad_leaf`, layer in `a3`): back with the leaf node in `a0..a2`. -/
theorem leafCall_spec {image : Image} {b : Word} (hc : HtLeafCode image b) (layer tree lf : Nat) (hly : layer < 4)
    (ends : List Node) (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base .ECALL)) (h5 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hq : hashInput s = wireWotsLeaf layer tree lf ends)
    (hj : ∀ u : MachineState, u.pc = s.pc + 4#64 → fetch image u = some (.base (.JAL .x1 off)))
    (hto : (s.pc + 4#64 + signExtend21 off = b + 0x199c#64 ∧ s.getReg .x8 = BitVec.ofNat 64 layer) ∨
      (s.pc + 4#64 + signExtend21 off = b + 0x19a0#64 ∧ s.getReg .x13 = BitVec.ofNat 64 layer))
    (m : Nat) (ha0 : s.getReg .x10 = ADDR_WBUF) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem 0x1600#64 = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 m)
    (hb8 : s.getMem 0x1608#64 = BitVec.ofNat 64 tree) :
    SimRun image s (htLeafHashM layer tree lf ends) 38
      (fun t ans c =>
        t.pc = (s.pc + 4#64 + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) ans)) ∧
        RegsPreserved (.x1 :: .x13 :: houtNodeC1Clob) s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1640)] s t ∧
        c.steps ≤ 38 ∧ c.cycles ≤ 39 + (6 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 6 + htLeafExtra layer ∧ c.calls = 1 + htLeafExtra layer) := by
  rw [RepSpecs.htLeafHashM_second]
  have hne : ∀ a : Word, (a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat) → ∀ x, (writeHash s x).getMem a = s.getMem a := by
    intro a ha x
    apply writeHash_getMem_ne <;>
      (rw [ha2]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  have hb := (SimRun.of_hash hf h5 hv hq).bind
    (ideal₂ := RepSpecs.secondM (htLeafExtra layer) (wireWotsLeafRep layer tree lf 0)) (m₂ := 37)
    (P₂ := fun u x _ t ans c =>
        t.pc = (s.pc + 4#64 + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) ans)) ∧
        RegsPreserved (.x1 :: .x13 :: houtNodeC1Clob) u t ∧
        MemEqOutside (RepSpecs.repRange ADDR_WBUF) u t ∧
        c.steps ≤ 37 ∧ c.cycles ≤ 39 + htLeafExtra layer * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = htLeafExtra layer ∧ c.calls = htLeafExtra layer)
    (fun u x c hu _ => by
      obtain ⟨rfl, _⟩ := hu
      have hpc : (writeHash s x).pc = s.pc + 4#64 := writeHash_pc s x
      have hst := Steps.of_jal_ra (hj _ hpc)
      set v := ((writeHash s x).setReg .x1 ((writeHash s x).pc + 4#64)).setPC ((writeHash s x).pc + signExtend21 off) with hv'
      have hvm : ∀ a, v.getMem a = (writeHash s x).getMem a := fun a => by
        rw [hv', MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hvr : ∀ r, Reg.x1 ≠ r → v.getReg r = s.getReg r := fun r hr => by
        rw [hv', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr, writeHash_getReg]
      have hv1 : v.getReg .x1 = s.pc + 4#64 + 4#64 := by
        rw [hv', MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
      have hvpc : v.pc = s.pc + 4#64 + signExtend21 off := by rw [← hpc]; rfl
      have hw := writeHash_getMem_words s x
      rw [ha2] at hw
      have htail := RepSpecs.leafTail_spec hc layer hly v
        (by rw [hvpc, hvr _ (by decide), hvr _ (by decide)]; exact hto) tree lf m x
        ((hvr _ (by decide)).trans ha0) ((hvr _ (by decide)).trans ha2)
        ((hvm _).trans ((hne _ (by decide) x).trans hb0)) ((hvm _).trans ((hne _ (by decide) x).trans hb8))
        ((hvm _).trans hw.1) ((hvm _).trans hw.2.1) ((hvm _).trans hw.2.2.1) ((hvm _).trans hw.2.2.2)
      have he := RepSpecs.htLeafExtra_cases layer
      refine (SimRun.steps_then hst htail).conseq (by omega) ?_
      rintro t ans c ⟨c', ⟨h1, h2, h3, h4, hr, hm, hs, hcy, hbl, hca⟩, _, rfl⟩ _
      refine ⟨by rw [h1, hv1], h2, h3, h4, fun r hr' => ?_, fun a ha => (hm a ha).trans (hvm a), ?_, ?_, ?_, ?_⟩
      · rw [hr r hr', hvr r (fun h => hr' (h ▸ List.mem_cons_self)), writeHash_getReg]
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]
        rcases he with h | h <;> rw [h] at hcy ⊢ <;> omega
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega)
  refine hb.conseq (by decide) ?_
  rintro t ans c ⟨u, x, c1, c2, ⟨rfl, rfl⟩, _, ⟨h1, h2, h3, h4, hr, hm, hs, hcy, hbl, hca⟩, _, rfl⟩ _
  refine ⟨h1, h2, h3, h4, fun r hr' => (hr r hr').trans (writeHash_getReg ..), fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := ha (0x1000, 0x1060) (by simp)
    have h6 := ha (0x1600, 0x1640) (by simp)
    rw [hm a (fun r hr => by
      simp only [RepSpecs.repRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h6
      · change a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat; omega), hne a (by omega)]
  · dsimp only [ExecCost.add]; omega
  · dsimp only [ExecCost.add]; simp only [blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS]
    rw [Nat.add_mul]; omega
  · dsimp only [ExecCost.add]; simp only [blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS]; omega
  · dsimp only [ExecCost.add]; omega


/-- `leafCall_spec` with a tail jump `jal x0` to the second word of `rep_leaf` (layer in `a3`): back to the caller's `ra`. -/
theorem leafJump_spec {image : Image} {b : Word} (hc : HtLeafCode image b) (layer tree lf : Nat) (hly : layer < 4)
    (ends : List Node) (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base .ECALL)) (h5 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hq : hashInput s = wireWotsLeaf layer tree lf ends)
    (hj : ∀ u : MachineState, u.pc = s.pc + 4#64 → fetch image u = some (.base (.JAL .x0 off)))
    (hto : s.pc + 4#64 + signExtend21 off = b + 0x19a0#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 layer)
    (m : Nat) (ha0 : s.getReg .x10 = ADDR_WBUF) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem 0x1600#64 = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 m)
    (hb8 : s.getMem 0x1608#64 = BitVec.ofNat 64 tree) :
    SimRun image s (htLeafHashM layer tree lf ends) 38
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) ans)) ∧
        RegsPreserved (.x1 :: .x13 :: houtNodeC1Clob) s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1640)] s t ∧
        c.steps ≤ 38 ∧ c.cycles ≤ 39 + (6 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 6 + htLeafExtra layer ∧ c.calls = 1 + htLeafExtra layer) := by
  rw [RepSpecs.htLeafHashM_second]
  have hne : ∀ a : Word, (a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat) → ∀ x, (writeHash s x).getMem a = s.getMem a := by
    intro a ha x
    apply writeHash_getMem_ne <;>
      (rw [ha2]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  have hb := (SimRun.of_hash hf h5 hv hq).bind
    (ideal₂ := RepSpecs.secondM (htLeafExtra layer) (wireWotsLeafRep layer tree lf 0)) (m₂ := 37)
    (P₂ := fun u x _ t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) ans)) ∧
        RegsPreserved (.x1 :: .x13 :: houtNodeC1Clob) u t ∧
        MemEqOutside (RepSpecs.repRange ADDR_WBUF) u t ∧
        c.steps ≤ 37 ∧ c.cycles ≤ 39 + htLeafExtra layer * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = htLeafExtra layer ∧ c.calls = htLeafExtra layer)
    (fun u x c hu _ => by
      obtain ⟨rfl, _⟩ := hu
      have hpc : (writeHash s x).pc = s.pc + 4#64 := writeHash_pc s x
      have hst := Steps.of_jal_x0 (hj _ hpc)
      set v := (writeHash s x).setPC ((writeHash s x).pc + signExtend21 off) with hv'
      have hvm : ∀ a, v.getMem a = (writeHash s x).getMem a := fun a => by
        rw [hv', MachineState.getMem_setPC]
      have hvr : ∀ r, v.getReg r = s.getReg r := fun r => by
        rw [hv', MachineState.getReg_setPC, writeHash_getReg]
      have hvpc : v.pc = s.pc + 4#64 + signExtend21 off := by rw [← hpc]; rfl
      have hw := writeHash_getMem_words s x
      rw [ha2] at hw
      have htail := RepSpecs.leafTail_spec hc layer hly v
        (Or.inr ⟨by rw [hvpc]; exact hto, (hvr _).trans h13⟩) tree lf m x
        ((hvr _).trans ha0) ((hvr _).trans ha2)
        ((hvm _).trans ((hne _ (by decide) x).trans hb0)) ((hvm _).trans ((hne _ (by decide) x).trans hb8))
        ((hvm _).trans hw.1) ((hvm _).trans hw.2.1) ((hvm _).trans hw.2.2.1) ((hvm _).trans hw.2.2.2)
      have he := RepSpecs.htLeafExtra_cases layer
      refine (SimRun.steps_then hst htail).conseq (by omega) ?_
      rintro t ans c ⟨c', ⟨h1, h2, h3, h4, hr, hm, hs, hcy, hbl, hca⟩, _, rfl⟩ _
      refine ⟨by rw [h1, hvr], h2, h3, h4, fun r hr' => ?_, fun a ha => (hm a ha).trans (hvm a), ?_, ?_, ?_, ?_⟩
      · rw [hr r hr', hvr r, writeHash_getReg]
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]
        rcases he with h | h <;> rw [h] at hcy ⊢ <;> omega
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega)
  refine hb.conseq (by decide) ?_
  rintro t ans c ⟨u, x, c1, c2, ⟨rfl, rfl⟩, _, ⟨h1, h2, h3, h4, hr, hm, hs, hcy, hbl, hca⟩, _, rfl⟩ _
  refine ⟨h1, h2, h3, h4, fun r hr' => (hr r hr').trans (writeHash_getReg ..), fun a ha => ?_,
    ?_, ?_, ?_, ?_⟩
  · have h0 := ha (0x1000, 0x1060) (by simp)
    have h6 := ha (0x1600, 0x1640) (by simp)
    rw [hm a (fun r hr => by
      simp only [RepSpecs.repRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h6
      · change a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat; omega), hne a (by omega)]
  · dsimp only [ExecCost.add]; omega
  · dsimp only [ExecCost.add]; simp only [blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS]
    rw [Nat.add_mul]; omega
  · dsimp only [ExecCost.add]; simp only [blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS]; omega
  · dsimp only [ExecCost.add]; omega

theorem htPadLeaf_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128) (layer tree lf : Nat)
    (hly : layer < 4) (hlf : lf < 4096)
    (s : MachineState) (sp : Word)
    (hsp_eq : s.getReg .x2 = sp)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hpc : s.pc = baseHnm + 0x34c#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 layer)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (hsk : SkSeedInMem s skSeed) :
    SimRun image s (htPadLeafM skSeed layer tree lf) 217
      (fun t raw c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) raw) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) raw) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) raw)) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (hplRange sp) s t ∧
        c.steps ≤ 217 ∧ c.cycles ≤ 218 + (7 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 7 + htLeafExtra layer ∧ c.calls = 2 + htLeafExtra layer) := by
  set base := baseHnm + 0x34c#64 with hbase
  have hcode : CodeAt image base CODE_ht_pad_leaf := hc.hpl
  set H := baseHnm + 0x1b1c#64 with hH
  have hhc : CodeAt image H CODE_hdr_hash := hc.hh
  -- 1a. Header word and copies (`0..5`): `a3 = layer`, `a4 = tree`, `t1 = PRF header`
  have hsubA : CodeAt image base hplA := by
    simpa [hplA] using CodeAt.sub hcode 0 6 (by decide)
  have hstA := symRun_reloc hplASym hplIndepA hsubA s hpc (by simp [Result.obligs, hplASym.res, Oblig.all])
  set u0 := hplASym.res.st.toState s (hplASym.res.pc.eval s + (base - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu0, SymState.toState_pc, hplASym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregA : RegsPreserved [.x6, .x7, .x13, .x14] s u0 := SymState.regsPreserved hplPresA s _
  have hmemA : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil hplMemA s _
  have hu0_6 : u0.getReg .x6 = packHdr0 TAG_PRF 0 layer lf 0 0 0 := by
    rw [hu0, SymState.toState_getReg]
    dsimp only [hplASym.res, RegFile.get, E.eval, BinOp.eval]
    rw [ha0, ha2]
    exact hdr_prf_or layer lf (by omega) hlf
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 tree := by rw [hregA .x11 (by decide), ha1]
  have hu0_13 : u0.getReg .x13 = BitVec.ofNat 64 layer := by rw [hu0, SymState.toState_getReg]; exact ha0
  have hu0_14 : u0.getReg .x14 = BitVec.ofNat 64 tree := by rw [hu0, SymState.toState_getReg]; exact ha1
  have hu0_sk : SkSeedInMem u0 skSeed := ⟨(hmemA _).trans hsk.1, (hmemA _).trans hsk.2⟩
  -- 1b. `jal t6, hdr_hash` (`6`) and the helper up to its `ecall`
  have hjal : fetch image u0 = some (.base (.JAL .x31 0x17b8#21)) := by
    rw [CodeAt.fetch_at hcode 6 0x7b801fef#32 rfl u0 hu0pc]; rfl
  have hto1 : u0.pc + signExtend21 0x17b8#21 = H := by
    rw [hu0pc, hbase, hH]; simp only [BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide)
  obtain ⟨u1, hstC, hu1pc, hu1_31, hregC, hmemC, hu1_5, hu1_10, hu1_11, hu1_12,
    hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hf_ec1, hv1⟩ := hdrHash_call hhc u0 hjal hto1
  have hq1 : hashInput u1 = wirePrfHt layer tree lf 0 skSeed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery u1 ADDR_HBUF 1 le_rfl _ hu1_10 hu1_11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 from by decide, hm0, hu0_6]; simp
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 from by decide, hm1, hu0_11]; simp
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 from by decide, hm2, hu0_sk.1]; simp
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 from by decide, hm3, hu0_sk.2]; simp
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 from by decide, hm4]; simp
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 from by decide, hm5]; simp
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 from by decide, hm6]; simp
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from by decide, hm7]; simp
  have hhash1 := SimRun.steps_then (hstA.trans hstC) (SimRun.of_hash hf_ec1 hu1_5 hv1 hq1)
  -- 2. Bind PRF output -> return -> zero WBUF[48..383] -> hash wireWotsLeaf -> tail jump to `rep_leaf + 4`
  unfold htPadLeafM
  have hbind := hhash1.bind
    (ideal₂ := fun prf => htLeafHashM layer tree lf
      [seedNode (prf.extractLsb' 0 128), seedNode (prf.extractLsb' 128 128)])
    (m₂ := 190)
    (P₂ := fun _ _ _ t raw c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) raw) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) raw) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) raw)) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (hplRange sp) s t ∧
      c2.steps ≤ 190 ∧ c2.cycles ≤ 192 + (6 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
      c2.blocks = 6 + htLeafExtra layer ∧ c2.calls = 1 + htLeafExtra layer)
    (fun v1 prf c1 hP1 _ => by
      obtain ⟨c1', ⟨rfl, _⟩, _, _⟩ := hP1
      set w1 := writeHash u1 prf with hw1
      have hw1pc : w1.pc = H + BitVec.ofNat 64 (4 * 15) := by
        rw [hw1, writeHash_pc, hu1pc]; exact milli_pc_next H 14
      have hw1_out := writeHash_getMem_words u1 prf
      rw [hu1_12] at hw1_out
      have hmem_w1 : MemEqOutside (hplRange sp) s w1 := fun a ha => by
        have h0 := ha (0x1000, 0x1060) (by simp [hplRange])
        rw [hw1, writeHash_getMem_ne u1 prf a]
        · rw [hmemC a (fun r hr => by simp at hr; subst hr; dsimp only; omega), hmemA a]
        all_goals (rw [hu1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
      -- 2a. `jalr x0, 0(t6)` back to word `7`
      have hret := hdrHash_ret hhc w1 hw1pc
      set w2 := w1.setPC (w1.getReg .x31 &&& ~~~1#64) with hw2
      have hw2pc : w2.pc = base + BitVec.ofNat 64 (4 * 7) := by
        rw [hw2]
        change w1.getReg .x31 &&& ~~~1#64 = _
        rw [hw1, writeHash_getReg, hu1_31, hu0pc, milli_pc_next base 6]
        exact bv_ret_align hcode 7
      have hw2r : ∀ r, w2.getReg r = u1.getReg r := fun r => by
        rw [hw2, MachineState.getReg_setPC, hw1, writeHash_getReg]
      have hw2m : ∀ a, w2.getMem a = w1.getMem a := fun a => by rw [hw2, MachineState.getMem_setPC]
      -- 2b. ZInit (`7..9`): `t0 = 0x1630`, `t3 = leaf header`, `t1 = 0x1780`
      have hsubZI : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) hplZInit := by
        simpa [hplZInit] using CodeAt.sub hcode 7 3 (by decide)
      have hstZI := symRun_reloc hplZInitSym hplIndepZInit hsubZI w2 hw2pc
        (by simp [Result.obligs, hplZInitSym.res, Oblig.all])
      set u2 := hplZInitSym.res.st.toState w2 (hplZInitSym.res.pc.eval w2 + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hu2
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [hu2, SymState.toState_pc, hplZInitSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregZI : RegsPreserved [.x5, .x6, .x28] w2 u2 := SymState.regsPreserved hplPresZInit w2 _
      have hmemZI : ∀ a, u2.getMem a = w2.getMem a := SymState.memEq_of_nil hplMemZInit w2 _
      have hw2_10 : w2.getReg .x10 = ADDR_HBUF := (hw2r _).trans hu1_10
      have hw2_6 : w2.getReg .x6 = packHdr0 TAG_PRF 0 layer lf 0 0 0 := by
        rw [hw2r, hregC .x6 (by decide), hu0_6]
      have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 0x1630 := by
        rw [hu2, SymState.toState_getReg]
        dsimp only [hplZInitSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hw2_10] <;> rfl
      have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 0x1780 := by
        rw [hu2, SymState.toState_getReg]
        dsimp only [hplZInitSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hw2_10] <;> rfl
      have hu2_28 : u2.getReg .x28 = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 0 := by
        rw [hu2, SymState.toState_getReg]
        dsimp only [hplZInitSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hw2_6]
        exact hdr_leaf_of_prf layer lf (by omega) hlf
      -- 2c. Zero loop (`10..12`, 42 * 3 = 126 steps)
      have hsubZL : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) CODE_zeroLoop := by
        simpa [hplZLoopEq] using CodeAt.sub hcode 10 3 (by decide)
      obtain ⟨u3, hstZL, hu3pc, hregZL, hzero3, hmemZL⟩ :=
        zeroLoop_spec hsubZL 0x1630 0x1780 (by decide) (by decide) (by decide) (by decide)
          41 0x1630 (by decide) le_rfl (by decide) u2 hu2pc hu2_5 hu2_6
      have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 13) := by
        rw [hu3pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
      have hu3_6 : u3.getReg .x6 = BitVec.ofNat 64 0x1780 := by rw [hregZL .x6 (by decide), hu2_6]
      have hu3_12 : u3.getReg .x12 = ADDR_HOUT := by
        rw [hregZL .x12 (by decide), hregZI .x12 (by decide), hw2r, hu1_12]
      have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 layer := by
        rw [hregZL .x13 (by decide), hregZI .x13 (by decide), hw2r, hregC .x13 (by decide), hu0_13]
      have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 tree := by
        rw [hregZL .x14 (by decide), hregZI .x14 (by decide), hw2r, hregC .x14 (by decide), hu0_14]
      have hu3_28 : u3.getReg .x28 = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 0 := by
        rw [hregZL .x28 (by decide), hu2_28]
      -- 2d. Leaf packet (`13..25`): `WBUF[0..48)` = header, tree, PRF output; `a0 = WBUF`, `a1 = 384`, `t0 = 0`
      have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) hplHash := by
        simpa [hplHash] using CodeAt.sub hcode 13 13 (by decide)
      have hoblH : hplHashSym.res.obligs u3 := by
        dsimp only [Result.obligs, hplHashSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
        rw [hu3_6, hu3_12]; decide
      have hstH := symRun_reloc hplHashSym hplIndepHash hsubH u3 hu3pc' hoblH
      set u4 := hplHashSym.res.st.toState u3 (hplHashSym.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hu4
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 26) := by
        simp only [hu4, SymState.toState_pc, hplHashSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregH : RegsPreserved [.x5, .x7, .x10, .x11, .x29, .x30, .x31] u3 u4 :=
        SymState.regsPreserved hplPresHash u3 _
      have hmemH : MemEqOutside [(0x1600, 0x1630)] u3 u4 := by
        apply SymState.memEqOutside u3 _
        intro kv hkv a ha
        have h0 := ha (0x1600, 0x1630) (by simp)
        simp only [hplHashSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hu3_6] at this; omega)
      have hmem_u3_out : ∀ off : Word, off.toNat < 32 → u3.getMem (ADDR_HOUT + off) = w1.getMem (ADDR_HOUT + off) := by
        intro off hoff
        rw [hmemZL (ADDR_HOUT + off) (fun r hr => by simp at hr; subst hr; left; rw [BitVec.toNat_add]; simp [ADDR_HOUT]; omega),
          hmemZI, hw2m]
      have hu4_5  : u4.getReg .x5  = 0#64      := by rw [hu4, SymState.toState_getReg]; rfl
      have hu4_10 : u4.getReg .x10 = ADDR_WBUF := by
        rw [hu4, SymState.toState_getReg]
        dsimp only [hplHashSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hu3_6] <;> rfl
      have hu4_11 : u4.getReg .x11 = 384#64    := by rw [hu4, SymState.toState_getReg]; rfl
      have hu4_12 : u4.getReg .x12 = ADDR_HOUT := by rw [hregH .x12 (by decide), hu3_12]
      have hu4_13 : u4.getReg .x13 = BitVec.ofNat 64 layer := by rw [hregH .x13 (by decide), hu3_13]
      have hf_ec2 : fetch image u4 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at hcode 26 0x00000073#32 rfl u4 hu4pc, decode_ecall]
      have hv2 : hashArgumentsValid u4 = true :=
        hashArgumentsValid_of u4 ADDR_WBUF ADDR_HOUT 6 hu4_10 hu4_11 hu4_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      set s0 := seedNode (prf.extractLsb' 0 128)
      set s1 := seedNode (prf.extractLsb' 128 128)
      have hs0p := seedNode_extract256_lo prf
      have hs1p := seedNode_extract256_hi prf
      have hhdr : u4.getMem 0x1600#64 = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 0 := by
        rw [hu4, SymState.toState_getMem]
        dsimp only [hplHashSym.res, memEval, Addr.eval, E.eval]
        simp only [hu3_6, hu3_12, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
        exact hu3_28
      have hhdr8 : u4.getMem 0x1608#64 = BitVec.ofNat 64 tree := by
        rw [hu4, SymState.toState_getMem]
        dsimp only [hplHashSym.res, memEval, Addr.eval, E.eval]
        simp only [hu3_6, hu3_12, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
        exact hu3_14
      have hq2 : hashInput u4 = wireWotsLeaf layer tree lf [s0, s1] := by
        unfold wireWotsLeaf wireCircuit
        apply hashInput_eq_mkQuery u4 ADDR_WBUF 6 (by decide) _ hu4_10 hu4_11 (by decide) (by decide)
        intro j hj
        by_cases hj6 : j < 6
        · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · have hhi : hiMaskOf [s0, s1] = 0 := by rw [hiMaskOf_pair, hs0p.2.2, hs1p.2.2]
            rw [hhi]; exact hhdr
          · exact hhdr8
          · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 2) = 0x1610#64 from by decide, hu4, SymState.toState_getMem]
            dsimp only [hplHashSym.res, memEval, Addr.eval, E.eval, nodesPayloadWord, List.getElem?_cons_zero]
            simp only [hu3_6, hu3_12, ADDR_WBUF, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq,
              show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ↓reduceIte]
            change u3.getMem ADDR_HOUT = nodeLo0 s0
            rw [show u3.getMem ADDR_HOUT = w1.getMem ADDR_HOUT from by simpa using hmem_u3_out 0#64 (by decide),
              hw1_out.1, hs0p.1]
          · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 3) = 0x1618#64 from by decide, hu4, SymState.toState_getMem]
            dsimp only [hplHashSym.res, memEval, Addr.eval, E.eval, nodesPayloadWord, List.getElem?_cons_zero]
            simp only [hu3_6, hu3_12, ADDR_WBUF, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq,
              show (3 : Nat) ≠ 0 from by decide, show (3 : Nat) ≠ 1 from by decide, ↓reduceIte]
            change u3.getMem (ADDR_HOUT + 8#64) = nodeLo1 s0
            rw [hmem_u3_out 8#64 (by decide), hw1_out.2.1, hs0p.2.1]
          · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 4) = 0x1620#64 from by decide, hu4, SymState.toState_getMem]
            dsimp only [hplHashSym.res, memEval, Addr.eval, E.eval, nodesPayloadWord, List.getElem?_cons_succ, List.getElem?_cons_zero]
            simp only [hu3_6, hu3_12, ADDR_WBUF, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq,
              show (4 : Nat) ≠ 0 from by decide, show (4 : Nat) ≠ 1 from by decide, ↓reduceIte]
            change u3.getMem (ADDR_HOUT + 16#64) = nodeLo0 s1
            rw [hmem_u3_out 16#64 (by decide), hw1_out.2.2.1, hs1p.1]
          · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 5) = 0x1628#64 from by decide, hu4, SymState.toState_getMem]
            dsimp only [hplHashSym.res, memEval, Addr.eval, E.eval, nodesPayloadWord, List.getElem?_cons_succ, List.getElem?_cons_zero]
            simp only [hu3_6, hu3_12, ADDR_WBUF, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq,
              show (5 : Nat) ≠ 0 from by decide, show (5 : Nat) ≠ 1 from by decide, ↓reduceIte]
            change u3.getMem (ADDR_HOUT + 24#64) = nodeLo1 s1
            rw [hmem_u3_out 24#64 (by decide), hw1_out.2.2.2, hs1p.2.1]
        · have hne0 : j ≠ 0 := by omega
          have hne1 : j ≠ 1 := by omega
          have hnone : ([s0, s1] : List Node)[(j - 2) / 2]? = none := List.getElem?_eq_none (by simp; omega)
          simp only [hne0, hne1, ↓reduceIte, nodesPayloadWord, hnone]
          have hadd : ADDR_WBUF + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x1600 + 8 * j) := by
            rw [show ADDR_WBUF = BitVec.ofNat 64 0x1600 from rfl, bv_ofNat_add]
          rw [hadd,
            hmemH _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact hzero3 (0x1600 + 8 * j) (by omega) (by omega) (by omega)
      -- 2e. Leaf hash, `j rep_leaf + 4` (`26..27`) and `rep_leaf` back to the caller
      have hto : u4.pc + 4#64 + signExtend21 0x15e8#21 = baseHnm + 0x19a0#64 := by
        rw [hu4pc, hbase]; simp only [BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide)
      have hcall := leafJump_spec hc layer tree lf hly [s0, s1] u4 hf_ec2 hu4_5 hv2 hq2
        (off := 0x15e8#21)
        (fun u hu => by
          rw [CodeAt.fetch_at hcode 27 0x5e80106f#32 rfl u
            (by rw [hu, hu4pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide))]; rfl)
        hto hu4_13 0 hu4_10 hu4_12 hhdr hhdr8
      have hR : RegsPreserved hplClob s u4 := fun r hr => by
        have h' : ∀ l : List Reg, (∀ x ∈ l, x ∈ hplClob) → r ∉ l := fun l hl h => hr (hl r h)
        rw [hregH r (h' _ (by decide)), hregZL r (h' _ (by decide)), hregZI r (h' _ (by decide)), hw2r,
          hregC r (h' _ (by decide)), hregA r (h' _ (by decide))]
      have hall := SimRun.steps_then (hret.trans (hstZI.trans (hstZL.trans hstH))) hcall
      refine hall.conseq (by dsimp only [hplZInitSym.res, hplHashSym.res]; decide) ?_
      rintro t raw c ⟨c', ⟨h1, h2, h3, h4, hr, hm, hs, hcy, hbl, hca⟩, _, rfl⟩ _
      refine ⟨by rw [h1, hR .x1 (by decide)], h2, h3, h4, fun r hr' => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
      · have hsC : ∀ x ∈ (Reg.x1 :: .x13 :: houtNodeC1Clob), x ∈ callerClob := by decide
        have hsH : ∀ x ∈ hplClob, x ∈ callerClob := by decide
        rw [hr r (fun h => hr' (hsC r h)), hR r (fun h => hr' (hsH r h))]
      · have h0 := ha (0x1000, 0x1060) (by simp [hplRange])
        have h1' := ha (0x1600, 0x1780) (by simp [hplRange])
        rw [hm a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> dsimp only <;> omega),
          hmemH a (fun r hr => by simp at hr; subst hr; omega),
          hmemZL a (fun r hr => by simp at hr; subst hr; omega),
          hmemZI, hw2m, hmem_w1 a ha]
      · dsimp only [ExecCost.add, hplZInitSym.res, hplHashSym.res]; omega
      · dsimp only [ExecCost.add, hplZInitSym.res, hplHashSym.res]; omega
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega)
  refine hbind.conseq (by dsimp only [hplASym.res]; decide) ?_
  rintro t raw c ⟨_, _, _, _, ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨htpc, h10, h11, h12, hreg, hmem, hst, hcy, hbl, hca⟩, _, rfl⟩ _
  refine ⟨htpc, h10, h11, h12, hreg, hmem, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [ExecCost.add, hplASym.res] <;> try simp only [blocks_wirePrfHt]
  · omega
  · rw [Nat.add_mul] at hcy ⊢; omega
  · omega
  · omega

end ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
