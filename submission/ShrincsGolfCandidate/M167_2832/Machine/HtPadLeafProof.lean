import ShrincsGolfCandidate.M167_2832.Machine.RepSpecs

/-!
# `M167_2832` Secret-Pad Leaf Proof (`HtPadLeafProof.lean`)

Proves `htPadLeaf_spec` (`CODE_ht_pad_leaf`, 58 insns, 2 blocks, 2 hash calls, one more of each on layers 0 to 2) via
`HtLeafCode`, matching `Scheme.htPadLeafM`. `leafCall_spec` (the leaf hash and the call of `rep_leaf`) also serves `ht_leaf`.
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

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def hplPro   : List (BitVec 32) := CODE_ht_pad_leaf.take 2
private def hplPrf   : List (BitVec 32) := (CODE_ht_pad_leaf.drop 2).take 24
private def hplZInit : List (BitVec 32) := (CODE_ht_pad_leaf.drop 27).take 4
private def hplHashA : List (BitVec 32) := (CODE_ht_pad_leaf.drop 34).take 9
private def hplHashB : List (BitVec 32) := (CODE_ht_pad_leaf.drop 43).take 10
private def hplEp    : List (BitVec 32) := (CODE_ht_pad_leaf.drop 55).take 2

shrincs_block hplProSym   := symRun {} hplPro   0x1000#64 6
shrincs_block hplPrfSym   := symRun {} hplPrf   0x1000#64 30
shrincs_block hplZInitSym := symRun {} hplZInit 0x1000#64 8
shrincs_block hplHashASym := symRun {} hplHashA 0x1000#64 14
shrincs_block hplHashBSym := symRun {} hplHashB 0x1000#64 14
shrincs_block hplEpSym    := symRun {} hplEp    0x1000#64 6

private theorem hplIndepPro   : allPcIndep hplPro   = true := rfl
private theorem hplIndepPrf   : allPcIndep hplPrf   = true := rfl
private theorem hplIndepZInit : allPcIndep hplZInit = true := rfl
private theorem hplIndepHashA : allPcIndep hplHashA = true := rfl
private theorem hplIndepHashB : allPcIndep hplHashB = true := rfl
private theorem hplIndepEp    : allPcIndep hplEp    = true := rfl

private theorem hplPresPro   : regFilePreserved [.x2]      hplProSym.res.st.regs   = true := rfl
private theorem hplPresPrf   : regFilePreserved callerClob hplPrfSym.res.st.regs   = true := rfl
private theorem hplPresZInit : regFilePreserved callerClob hplZInitSym.res.st.regs = true := rfl
private theorem hplPresHashA : regFilePreserved callerClob hplHashASym.res.st.regs = true := rfl
private theorem hplPresHashB : regFilePreserved callerClob hplHashBSym.res.st.regs = true := rfl
private theorem hplPresEp    : regFilePreserved [.x1, .x2] hplEpSym.res.st.regs    = true := rfl
private theorem hplMemZInit  : hplZInitSym.res.st.mem = [] := rfl
private theorem hplMemEp     : hplEpSym.res.st.mem    = [] := rfl
private theorem hplZLoopEq   : (CODE_ht_pad_leaf.drop 31).take 3 = CODE_zeroLoop := by decide

/-- Memory footprint modified by `ht_pad_leaf`: `HBUF/HOUT`, `WBUF`, and 16 B stack frame. -/
def hplRange (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (sp.toNat - 16, sp.toNat)]

theorem htLeafExtra_le (ly : Nat) : htLeafExtra ly ≤ 1 := by unfold htLeafExtra; split_ifs <;> decide

/-- A leaf hash of `nb` blocks for layer `layer` with its packet at `ADDR_WBUF`, then `jal ra` to `rep_leaf` (`ht_leaf`, layer in
    `s0`) or to its second word (`ht_pad_leaf`, layer in `a3`): back with the leaf node in `a0..a2`. -/
theorem leafQueryCall_spec {image : Image} {b : Word} (hc : HtLeafCode image b) (layer tree lf : Nat) (hly : layer < 4)
    (q : Query) (nb : Nat) (hqb : q.blocks = nb) (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base .ECALL)) (h5 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hq : hashInput s = q)
    (hj : ∀ u : MachineState, u.pc = s.pc + 4#64 → fetch image u = some (.base (.JAL .x1 off)))
    (hto : (s.pc + 4#64 + signExtend21 off = b + 0x2218#64 ∧ s.getReg .x8 = BitVec.ofNat 64 layer) ∨
      (s.pc + 4#64 + signExtend21 off = b + 0x221c#64 ∧ s.getReg .x13 = BitVec.ofNat 64 layer))
    (m : Nat) (ha0 : s.getReg .x10 = ADDR_WBUF) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem 0x1600#64 = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 m)
    (hb8 : s.getMem 0x1608#64 = BitVec.ofNat 64 tree) :
    SimRun image s (hQuery q >>= RepSpecs.secondM (htLeafExtra layer) (wireWotsLeafRep layer tree lf 0)) 38
      (fun t ans c =>
        t.pc = (s.pc + 4#64 + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) ans)) ∧
        RegsPreserved (.x1 :: .x13 :: houtNodeC1Clob) s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1640)] s t ∧
        c.steps ≤ 38 ∧ c.cycles ≤ 39 + (nb + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = nb + htLeafExtra layer ∧ c.calls = 1 + htLeafExtra layer) := by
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
  · dsimp only [ExecCost.add]; have := Nat.mul_comm ORACLE_QUERY_RISCV_CYCLES nb; rw [hqb, Nat.add_mul]; omega
  · dsimp only [ExecCost.add]; rw [hqb]; omega
  · dsimp only [ExecCost.add]; omega

/-- `leafQueryCall_spec` for the 6-block WOTS+C leaf packet (`ht_leaf`). -/
theorem leafCall_spec {image : Image} {b : Word} (hc : HtLeafCode image b) (layer tree lf : Nat) (hly : layer < 4)
    (ends : List Node) (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base .ECALL)) (h5 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hq : hashInput s = wireWotsLeaf layer tree lf ends)
    (hj : ∀ u : MachineState, u.pc = s.pc + 4#64 → fetch image u = some (.base (.JAL .x1 off)))
    (hto : (s.pc + 4#64 + signExtend21 off = b + 0x2218#64 ∧ s.getReg .x8 = BitVec.ofNat 64 layer) ∨
      (s.pc + 4#64 + signExtend21 off = b + 0x221c#64 ∧ s.getReg .x13 = BitVec.ofNat 64 layer))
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
  exact leafQueryCall_spec hc layer tree lf hly _ 6 (by rw [blocks_wireWotsLeaf]) s hf h5 hv hq hj hto m ha0 ha2 hb0 hb8

theorem htPadLeaf_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128) (layer tree lf : Nat)
    (hly : layer < 4) (hlf : lf < 4096)
    (s : MachineState) (sp : Word)
    (hsp_eq : s.getReg .x2 = sp)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hpc : s.pc = baseHnm + 0x438#64)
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
        c.steps ≤ 217 ∧ c.cycles ≤ 218 + (2 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 2 + htLeafExtra layer ∧ c.calls = 2 + htLeafExtra layer) := by
  set base := baseHnm + 0x438#64 with hbase
  have hcode : CodeAt image base CODE_ht_pad_leaf := hc.hpl
  have hsp16 : sp + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (sp.toNat - 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - 16 < 2 ^ 64)]
    have h1 : (0xfffffffffffffff0#64 : Word).toNat = 2 ^ 64 - 16 := by decide
    rw [h1]
    have h2 : sp.toNat + (2 ^ 64 - 16) = (sp.toNat - 16) + 2 ^ 64 := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsp16_back : BitVec.ofNat 64 (sp.toNat - 16) + 16#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - 16 < 2 ^ 64)]
    have h1 : (16#64 : Word).toNat = 16 := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  -- 1a. Prologue (`0..1`)
  have hsubPro : CodeAt image base hplPro := by
    simpa [hplPro] using CodeAt.sub hcode 0 2 (by decide)
  have hoblPro : hplProSym.res.obligs s := by
    simp only [Result.obligs, hplProSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsp_eq, hsp16, BitVec.add_zero, and_true]
    exact accessValid_of_nat (BitVec.ofNat 64 (sp.toNat - 16)) 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hstPro := symRun_reloc hplProSym hplIndepPro hsubPro s hpc hoblPro
  set u0 := hplProSym.res.st.toState s (hplProSym.res.pc.eval s + (base - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [hu0, SymState.toState_pc, hplProSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregPro : RegsPreserved [.x2] s u0 := SymState.regsPreserved hplPresPro s _
  have hmemPro : MemEqOutside [(sp.toNat - 16, sp.toNat)] s u0 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (sp.toNat - 16, sp.toNat) (by simp)
    simp only [hplProSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, BinOp.eval, hsp_eq, hsp16, BitVec.add_zero,
      bv_ofNat_toNat_of_lt (by omega : sp.toNat - 16 < 2 ^ 64)] at this; omega
  have hu0_sp : u0.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16) := by
    rw [hu0, SymState.toState_getReg]; dsimp only [hplProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp_eq, hsp16]
  have hu0_ra : u0.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = s.getReg .x1 := by
    rw [hu0, SymState.toState_getMem]
    simp only [hplProSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp_eq, hsp16, BitVec.add_zero, ↓reduceIte]
  have hu0_sk : SkSeedInMem u0 skSeed :=
    hsk.of_memEqOutside hmemPro (fun r hr => by simp at hr; subst hr; left; omega)
      (fun r hr => by simp at hr; subst hr; left; omega)
  have hu0_10 : u0.getReg .x10 = BitVec.ofNat 64 layer := by rw [hregPro .x10 (by decide), ha0]
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 tree  := by rw [hregPro .x11 (by decide), ha1]
  have hu0_12 : u0.getReg .x12 = BitVec.ofNat 64 lf    := by rw [hregPro .x12 (by decide), ha2]
  -- 1b. PRF query setup (`2..25`)
  have hsubPrf : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) hplPrf := by
    simpa [hplPrf] using CodeAt.sub hcode 2 24 (by decide)
  have hoblPrf : hplPrfSym.res.obligs u0 := by
    dsimp only [Result.obligs, hplPrfSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstPrf := symRun_reloc hplPrfSym hplIndepPrf hsubPrf u0 hu0pc hoblPrf
  set u1 := hplPrfSym.res.st.toState u0 (hplPrfSym.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 26) := by
    simp only [hu1, SymState.toState_pc, hplPrfSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregPrf : RegsPreserved callerClob u0 u1 := SymState.regsPreserved hplPresPrf u0 _
  have hmemPrf : MemEqOutside [(0x1000, 0x1060)] u0 u1 := by
    apply SymState.memEqOutside u0 _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp)
    simp only [hplPrfSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hu1_ra : u1.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = s.getReg .x1 := by
    rw [hmemPrf _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hu0_ra]
  have hu1_5  : u1.getReg .x5  = 0#64      := by rw [hu1, SymState.toState_getReg]; rfl
  have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by rw [hu1, SymState.toState_getReg]; rfl
  have hu1_11 : u1.getReg .x11 = 64#64     := by rw [hu1, SymState.toState_getReg]; rfl
  have hu1_12 : u1.getReg .x12 = ADDR_HOUT := by rw [hu1, SymState.toState_getReg]; rfl
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 layer := by rw [hu1, SymState.toState_getReg]; exact hu0_10
  have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 tree  := by rw [hu1, SymState.toState_getReg]; exact hu0_11
  have hu1_15 : u1.getReg .x15 = BitVec.ofNat 64 lf    := by rw [hu1, SymState.toState_getReg]; exact hu0_12
  have hf_ec1 : fetch image u1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 26 0x00000073#32 rfl u1 hu1pc, decode_ecall]
  have hv1 : hashArgumentsValid u1 = true :=
    hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq1 : hashInput u1 = wirePrfHt layer tree lf 0 skSeed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery u1 ADDR_HBUF 1 le_rfl _ hu1_10 hu1_11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [hplPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, ↓reduceIte]
      dsimp only [E.eval, BinOp.eval]
      rw [hu0_10, hu0_12, show (12#64 : Word).toNat % 64 = 12 from by decide,
        show (16#64 : Word).toNat % 64 = 16 from by decide]
      have hp := packHdr0_prfHt layer lf 0 (by omega) hlf (by decide)
      simpa using hp
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [hplPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte]
      exact hu0_11
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [hplPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ↓reduceIte]
      dsimp only [E.eval]
      exact hu0_sk.1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [hplPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (3 : Nat) ≠ 0 from by decide, show (3 : Nat) ≠ 1 from by decide,
        show (3 : Nat) ≠ 2 from by decide, ↓reduceIte]
      dsimp only [E.eval]
      exact hu0_sk.2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [hplPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (4 : Nat) ≠ 0 from by decide, show (4 : Nat) ≠ 1 from by decide,
        show (4 : Nat) ≠ 2 from by decide, show (4 : Nat) ≠ 3 from by decide, ↓reduceIte]
      rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [hplPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (5 : Nat) ≠ 0 from by decide, show (5 : Nat) ≠ 1 from by decide,
        show (5 : Nat) ≠ 2 from by decide, show (5 : Nat) ≠ 3 from by decide, ↓reduceIte]
      rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [hplPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (6 : Nat) ≠ 0 from by decide, show (6 : Nat) ≠ 1 from by decide,
        show (6 : Nat) ≠ 2 from by decide, show (6 : Nat) ≠ 3 from by decide, ↓reduceIte]
      rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [hplPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (7 : Nat) ≠ 0 from by decide, show (7 : Nat) ≠ 1 from by decide,
        show (7 : Nat) ≠ 2 from by decide, show (7 : Nat) ≠ 3 from by decide, ↓reduceIte]
      rfl
  have hhash1 := SimRun.steps_then (hstPro.trans hstPrf) (SimRun.of_hash hf_ec1 hu1_5 hv1 hq1)
  -- 2. Bind PRF output -> zero WBUF[48..383] -> hash wirePadLeaf (1 block) -> rep_leaf -> epilogue
  unfold htPadLeafM
  simp only [RepSpecs.htPadLeafHashM_second]
  have hbind := hhash1.bind
    (ideal₂ := fun prf => hQuery (wirePadLeaf layer tree lf
      [seedNode (prf.extractLsb' 0 128), seedNode (prf.extractLsb' 128 128)]) >>=
        RepSpecs.secondM (htLeafExtra layer) (wireWotsLeafRep layer tree lf 0))
    (m₂ := 190)
    (P₂ := fun _ _ _ t raw c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) raw) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) raw) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) raw)) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (hplRange sp) s t ∧
      c2.steps ≤ 190 ∧ c2.cycles ≤ 192 + (1 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
      c2.blocks = 1 + htLeafExtra layer ∧ c2.calls = 1 + htLeafExtra layer)
    (fun v1 prf c1 hP1 _ => by
      obtain ⟨c1', ⟨rfl, _⟩, _, _⟩ := hP1
      set w1 := writeHash u1 prf with hw1
      have hw1pc : w1.pc = base + BitVec.ofNat 64 (4 * 27) := by
        rw [hw1, writeHash_pc, hu1pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
      have hw1_out := writeHash_getMem_words u1 prf
      rw [hu1_12] at hw1_out
      have hmem_w1 : MemEqOutside (hplRange sp) s w1 := fun a ha => by
        have h0 := ha (0x1000, 0x1060) (by simp [hplRange])
        have h2 := ha (sp.toNat - 16, sp.toNat) (by simp [hplRange])
        rw [hw1, writeHash_getMem_ne u1 prf a]
        · rw [hmemPrf a (fun r hr => by simp at hr; subst hr; exact h0),
            hmemPro a (fun r hr => by simp at hr; subst hr; exact h2)]
        all_goals (rw [hu1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
      -- 2a. ZInit (`27..30`, 4 steps)
      have hsubZI : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) hplZInit := by
        simpa [hplZInit] using CodeAt.sub hcode 27 4 (by decide)
      have hstZI := symRun_reloc hplZInitSym hplIndepZInit hsubZI w1 hw1pc
        (by simp [Result.obligs, hplZInitSym.res, Oblig.all])
      set u2 := hplZInitSym.res.st.toState w1 (hplZInitSym.res.pc.eval w1 + ((base + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with hu2
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 31) := by
        simp only [hu2, SymState.toState_pc, hplZInitSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregZI : RegsPreserved callerClob w1 u2 := SymState.regsPreserved hplPresZInit w1 _
      have hmemZI : ∀ a, u2.getMem a = w1.getMem a := SymState.memEq_of_nil hplMemZInit w1 _
      -- 2b. Zero loop (`31..33`, 42 * 3 = 126 steps)
      have hsubZL : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) CODE_zeroLoop := by
        simpa [hplZLoopEq] using CodeAt.sub hcode 31 3 (by decide)
      obtain ⟨u3, hstZL, hu3pc, hregZL, hzero3, hmemZL⟩ :=
        zeroLoop_spec hsubZL 0x1630 0x1780 (by decide) (by decide) (by decide) (by decide)
          41 0x1630 (by decide) le_rfl (by decide) u2 hu2pc
          (by simp [hu2, hplZInitSym.res, RegFile.get, E.eval])
          (by simp [hu2, hplZInitSym.res, RegFile.get, E.eval])
      have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 34) := by
        rw [hu3pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
      have hu3_12 : u3.getReg .x12 = ADDR_HOUT := by
        rw [hregZL .x12 (by decide), hu2, SymState.toState_getReg]; dsimp only [hplZInitSym.res, RegFile.get, E.eval]; rw [hw1, writeHash_getReg, hu1_12]
      have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 layer := by
        rw [hregZL .x13 (by decide), hu2, SymState.toState_getReg]; dsimp only [hplZInitSym.res, RegFile.get, E.eval]; rw [hw1, writeHash_getReg, hu1_13]
      have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 tree := by
        rw [hregZL .x14 (by decide), hu2, SymState.toState_getReg]; dsimp only [hplZInitSym.res, RegFile.get, E.eval]; rw [hw1, writeHash_getReg, hu1_14]
      have hu3_15 : u3.getReg .x15 = BitVec.ofNat 64 lf := by
        rw [hregZL .x15 (by decide), hu2, SymState.toState_getReg]; dsimp only [hplZInitSym.res, RegFile.get, E.eval]; rw [hw1, writeHash_getReg, hu1_15]
      -- 2c. HashA (`34..42`, 9 steps: writes WBUF[0..8])
      have hsubHA : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) hplHashA := by
        simpa [hplHashA] using CodeAt.sub hcode 34 9 (by decide)
      have hoblHA : hplHashASym.res.obligs u3 := by
        dsimp only [Result.obligs, hplHashASym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      have hstHA := symRun_reloc hplHashASym hplIndepHashA hsubHA u3 hu3pc' hoblHA
      set u4a := hplHashASym.res.st.toState u3 (hplHashASym.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with hu4a
      have hu4apc : u4a.pc = base + BitVec.ofNat 64 (4 * 43) := by
        simp only [hu4a, SymState.toState_pc, hplHashASym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregHA : RegsPreserved callerClob u3 u4a := SymState.regsPreserved hplPresHashA u3 _
      have hmemHA : MemEqOutside [(0x1600, 0x1610)] u3 u4a := by
        apply SymState.memEqOutside u3 _
        intro kv hkv a ha
        have h0 := ha (0x1600, 0x1610) (by simp)
        simp only [hplHashASym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;>
          (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
      have hu4a_10 : u4a.getReg .x10 = ADDR_WBUF := by rw [hu4a, SymState.toState_getReg]; rfl
      have hu4a_12 : u4a.getReg .x12 = ADDR_HOUT := by rw [hu4a, SymState.toState_getReg]; exact hu3_12
      -- 2d. HashB (`43..52`, 10 steps: loads HOUT[0..24], stores WBUF[16..40])
      have hsubHB : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) hplHashB := by
        simpa [hplHashB] using CodeAt.sub hcode 43 10 (by decide)
      have hoblHB : hplHashBSym.res.obligs u4a := by
        dsimp only [Result.obligs, hplHashBSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
        rw [hu4a_10, hu4a_12]; decide
      have hstHB := symRun_reloc hplHashBSym hplIndepHashB hsubHB u4a hu4apc hoblHB
      set u4 := hplHashBSym.res.st.toState u4a (hplHashBSym.res.pc.eval u4a + ((base + BitVec.ofNat 64 (4 * 43)) - 0x1000#64)) with hu4
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 53) := by
        simp only [hu4, SymState.toState_pc, hplHashBSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregHB : RegsPreserved callerClob u4a u4 := SymState.regsPreserved hplPresHashB u4a _
      have hmemHB : MemEqOutside [(0x1610, 0x1630)] u4a u4 := by
        apply SymState.memEqOutside u4a _
        intro kv hkv a ha
        have h0 := ha (0x1610, 0x1630) (by simp)
        simp only [hplHashBSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl <;>
          (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hu4a_10, ADDR_WBUF] at this; omega)
      have hmem_u4a_out : ∀ off : Word, off.toNat < 32 → u4a.getMem (ADDR_HOUT + off) = w1.getMem (ADDR_HOUT + off) := by
        intro off hoff
        rw [hmemHA (ADDR_HOUT + off) (fun r hr => by simp at hr; subst hr; left; rw [BitVec.toNat_add]; simp [ADDR_HOUT]; omega),
          hmemZL (ADDR_HOUT + off) (fun r hr => by simp at hr; subst hr; left; rw [BitVec.toNat_add]; simp [ADDR_HOUT]; omega),
          hmemZI]
      have hu4_5  : u4.getReg .x5  = 0#64      := by rw [hu4, SymState.toState_getReg]; rfl
      have hu4_10 : u4.getReg .x10 = ADDR_WBUF := by rw [hu4, SymState.toState_getReg]; exact hu4a_10
      have hu4_11 : u4.getReg .x11 = 64#64     := by rw [hu4, SymState.toState_getReg]; rfl
      have hu4_12 : u4.getReg .x12 = ADDR_HOUT := by rw [hu4, SymState.toState_getReg]; exact hu4a_12
      have hf_ec2 : fetch image u4 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at hcode 53 0x00000073#32 rfl u4 hu4pc, decode_ecall]
      have hv2 : hashArgumentsValid u4 = true :=
        hashArgumentsValid_of u4 ADDR_WBUF ADDR_HOUT 1 hu4_10 hu4_11 hu4_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      set s0 := seedNode (prf.extractLsb' 0 128)
      set s1 := seedNode (prf.extractLsb' 128 128)
      have hs0p := seedNode_extract256_lo prf
      have hs1p := seedNode_extract256_hi prf
      have hhdr : u4.getMem 0x1600#64 = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 0 := by
        rw [hmemHB 0x1600#64 (fun r hr => by simp at hr; subst hr; left; decide), hu4a, SymState.toState_getMem]
        dsimp only [hplHashASym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, ↓reduceIte]
        dsimp only [E.eval, BinOp.eval]
        rw [hu3_13, hu3_15, show (12#64 : Word).toNat % 64 = 12 from by decide,
          show (16#64 : Word).toNat % 64 = 16 from by decide]
        have hp := packHdr0_wotsLeaf layer lf 0 (by omega) hlf (by decide)
        simpa using hp
      have hhdr8 : u4.getMem 0x1608#64 = BitVec.ofNat 64 tree := by
        rw [hmemHB 0x1608#64 (fun r hr => by simp at hr; subst hr; left; decide), hu4a, SymState.toState_getMem]
        dsimp only [hplHashASym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, ↓reduceIte]
        exact hu3_14
      have hq2 : hashInput u4 = wirePadLeaf layer tree lf [s0, s1] := by
        unfold wirePadLeaf wireCircuit
        apply hashInput_eq_mkQuery u4 ADDR_WBUF 1 (by decide) _ hu4_10 hu4_11 (by decide) (by decide)
        intro j hj
        by_cases hj6 : j < 6
        · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · have hhi : hiMaskOf [s0, s1] = 0 := by rw [hiMaskOf_pair, hs0p.2.2, hs1p.2.2]
            rw [hhi]; exact hhdr
          · exact hhdr8
          · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 2) = 0x1610#64 from by decide, hu4, SymState.toState_getMem]
            dsimp only [hplHashBSym.res, memEval, Addr.eval, E.eval, nodesPayloadWord, List.getElem?_cons_zero]
            simp only [hu4a_10, hu4a_12, ADDR_WBUF, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq,
              show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ↓reduceIte]
            change u4a.getMem ADDR_HOUT = nodeLo0 s0
            rw [show u4a.getMem ADDR_HOUT = w1.getMem ADDR_HOUT from by simpa using hmem_u4a_out 0#64 (by decide),
              hw1_out.1, hs0p.1]
          · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 3) = 0x1618#64 from by decide, hu4, SymState.toState_getMem]
            dsimp only [hplHashBSym.res, memEval, Addr.eval, E.eval, nodesPayloadWord, List.getElem?_cons_zero]
            simp only [hu4a_10, hu4a_12, ADDR_WBUF, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq,
              show (3 : Nat) ≠ 0 from by decide, show (3 : Nat) ≠ 1 from by decide, ↓reduceIte]
            change u4a.getMem (ADDR_HOUT + 8#64) = nodeLo1 s0
            rw [hmem_u4a_out 8#64 (by decide), hw1_out.2.1, hs0p.2.1]
          · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 4) = 0x1620#64 from by decide, hu4, SymState.toState_getMem]
            dsimp only [hplHashBSym.res, memEval, Addr.eval, E.eval, nodesPayloadWord, List.getElem?_cons_succ, List.getElem?_cons_zero]
            simp only [hu4a_10, hu4a_12, ADDR_WBUF, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq,
              show (4 : Nat) ≠ 0 from by decide, show (4 : Nat) ≠ 1 from by decide, ↓reduceIte]
            change u4a.getMem (ADDR_HOUT + 16#64) = nodeLo0 s1
            rw [hmem_u4a_out 16#64 (by decide), hw1_out.2.2.1, hs1p.1]
          · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 5) = 0x1628#64 from by decide, hu4, SymState.toState_getMem]
            dsimp only [hplHashBSym.res, memEval, Addr.eval, E.eval, nodesPayloadWord, List.getElem?_cons_succ, List.getElem?_cons_zero]
            simp only [hu4a_10, hu4a_12, ADDR_WBUF, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq,
              show (5 : Nat) ≠ 0 from by decide, show (5 : Nat) ≠ 1 from by decide, ↓reduceIte]
            change u4a.getMem (ADDR_HOUT + 24#64) = nodeLo1 s1
            rw [hmem_u4a_out 24#64 (by decide), hw1_out.2.2.2, hs1p.2.1]
        · have hne0 : j ≠ 0 := by omega
          have hne1 : j ≠ 1 := by omega
          have hnone : ([s0, s1] : List Node)[(j - 2) / 2]? = none := List.getElem?_eq_none (by simp; omega)
          simp only [hne0, hne1, ↓reduceIte, nodesPayloadWord, hnone]
          have hadd : ADDR_WBUF + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x1600 + 8 * j) := by
            rw [show ADDR_WBUF = BitVec.ofNat 64 0x1600 from rfl, bv_ofNat_add]
          rw [hadd,
            hmemHB _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hmemHA _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact hzero3 (0x1600 + 8 * j) (by omega) (by omega) (by omega)
      have hu4_13 : u4.getReg .x13 = BitVec.ofNat 64 layer := by
        rw [hu4, SymState.toState_getReg]; change u4a.getReg .x13 = _
        rw [hu4a, SymState.toState_getReg]; exact hu3_13
      have hto : u4.pc + 4#64 + signExtend21 0x1d0c#21 = baseHnm + 0x221c#64 := by
        rw [hu4pc, hbase]; simp only [BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide)
      have hcall := leafQueryCall_spec hc layer tree lf hly _ 1 (blocks_wirePadLeaf _ _ _ _) u4 hf_ec2 hu4_5 hv2 hq2
        (off := 0x1d0c#21)
        (fun u hu => by
          rw [CodeAt.fetch_at hcode 54 0x50d010ef#32 rfl u
            (by rw [hu, hu4pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide))]; rfl)
        (Or.inr ⟨hto, hu4_13⟩) 0 hu4_10 hu4_12 hhdr hhdr8
      have hhash2 := SimRun.steps_then (hstZI.trans (hstZL.trans (hstHA.trans hstHB))) hcall
      -- 2e. Epilogue (2 steps) + `ret` (1 step)
      have hfin := SimRun.then_exists_steps hhash2 (k := 3)
        (Q := fun t raw c2 =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) raw) ∧
          t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) raw) ∧
          t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) raw)) ∧
          RegsPreserved callerClob s t ∧
          MemEqOutside (hplRange sp) s t ∧
          c2.steps ≤ 190 ∧ c2.cycles ≤ 192 + (1 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
          c2.blocks = 1 + htLeafExtra layer ∧ c2.calls = 1 + htLeafExtra layer)
        (fun u7 raw c2 hP2 _ => by
          obtain ⟨c2', ⟨hu7pc, hu7_10, hu7_11, hu7_12, hregC, hmemC, hcst, hccy, hcbl, hcca⟩, _, rfl⟩ := hP2
          have hu7pc' : u7.pc = base + BitVec.ofNat 64 (4 * 55) := by
            rw [hu7pc, hu4pc, show base + BitVec.ofNat 64 (4 * 53) + 4#64 + 4#64 = base + BitVec.ofNat 64 (4 * 55) from by
              simp only [BitVec.add_assoc]; exact congrArg (base + ·) (by decide)]
            exact bv_ret_align hcode 55
          have hmem_s_to_u7 : MemEqOutside (hplRange sp) s u7 := fun a ha => by
            have h0 := ha (0x1000, 0x1060) (by simp [hplRange])
            have h1 := ha (0x1600, 0x1780) (by simp [hplRange])
            rw [hmemC a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> dsimp only <;> omega),
              hmemHB a (fun r hr => by simp at hr; subst hr; omega),
              hmemHA a (fun r hr => by simp at hr; subst hr; omega),
              hmemZL a (fun r hr => by simp at hr; subst hr; omega),
              hmemZI, hmem_w1 a ha]
          have hreg_u0_to_u7 : ∀ r, r ∉ callerClob → u7.getReg r = u0.getReg r := fun r hr => by
            have hrC : r ∉ Reg.x1 :: .x13 :: houtNodeC1Clob := by revert hr; cases r <;> decide
            have hr5 : r ∉ [Reg.x5] := fun h => hr (by simp at h; subst h; decide)
            rw [hregC r hrC, hregHB r hr, hregHA r hr, hregZL r hr5, hregZI r hr, hw1, writeHash_getReg, hregPrf r hr]
          have hu7_sp : u7.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16) := by
            rw [hreg_u0_to_u7 .x2 (by decide), hu0_sp]
          have hu7_ra_slot : u7.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = s.getReg .x1 := by
            have hnot_out : ∀ k : Nat, k < 4 → BitVec.ofNat 64 (sp.toNat - 16) ≠ ADDR_HOUT + BitVec.ofNat 64 (8 * k) := fun k hk heq => by
              have := congrArg BitVec.toNat heq
              rw [bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)] at this
              simp [ADDR_HOUT] at this; omega
            rw [hmemC _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
              hmemHB _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              hmemHA _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              hmemZL _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              hmemZI, hw1,
              writeHash_getMem_ne u1 prf _ (by rw [hu1_12]; simpa using hnot_out 0 (by decide))
                (by rw [hu1_12]; exact hnot_out 1 (by decide))
                (by rw [hu1_12]; exact hnot_out 2 (by decide))
                (by rw [hu1_12]; exact hnot_out 3 (by decide)),
              hu1_ra]
          have hsubEp : CodeAt image (base + BitVec.ofNat 64 (4 * 55)) hplEp := by
            simpa [hplEp] using CodeAt.sub hcode 55 2 (by decide)
          have hoblEp : hplEpSym.res.obligs u7 := by
            simp only [Result.obligs, hplEpSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu7_sp,
              BitVec.add_zero, and_true]
            exact accessValid_of_nat (BitVec.ofNat 64 (sp.toNat - 16)) 8
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          have hstEp := symRun_reloc hplEpSym hplIndepEp hsubEp u7 hu7pc' hoblEp
          set u8 := hplEpSym.res.st.toState u7 (hplEpSym.res.pc.eval u7 + ((base + BitVec.ofNat 64 (4 * 55)) - 0x1000#64)) with hu8
          have hu8pc : u8.pc = base + BitVec.ofNat 64 (4 * 57) := by
            simp only [hu8, SymState.toState_pc, hplEpSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
          have hret := Steps.of_ret hcode 57 rfl u8 hu8pc
          have hregEp : RegsPreserved [.x1, .x2] u7 u8 := SymState.regsPreserved hplPresEp u7 _
          have hmemEp : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil hplMemEp u7 _
          refine ⟨_, 3, 3, le_rfl, Steps.of_eq (hstEp.trans hret)
            (by simp [hplEpSym.res]) (by simp [hplEpSym.res]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change u8.getReg .x1 &&& ~~~1#64 = _
            rw [hu8, SymState.toState_getReg]; dsimp only [hplEpSym.res, RegFile.get, E.eval, Addr.eval]
            rw [hu7_sp, hu7_ra_slot]
          · rw [MachineState.getReg_setPC, hregEp .x10 (by decide), hu7_10]
          · rw [MachineState.getReg_setPC, hregEp .x11 (by decide), hu7_11]
          · rw [MachineState.getReg_setPC, hregEp .x12 (by decide), hu7_12]
          · intro r hr
            rw [MachineState.getReg_setPC]
            by_cases hr2 : r = .x2
            · subst hr2
              rw [hu8, SymState.toState_getReg]; dsimp only [hplEpSym.res, RegFile.get, E.eval, BinOp.eval]
              rw [hu7_sp, hsp16_back, hsp_eq]
            · have hr12 : r ∉ [Reg.x1, Reg.x2] := fun h => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl
                · exact hr (by decide)
                · exact hr2 rfl
              rw [hregEp r hr12, hreg_u0_to_u7 r hr, hregPro r (by simp [hr2])]
          · intro a ha; rw [MachineState.getMem_setPC, hmemEp]; exact hmem_s_to_u7 a ha
          · dsimp only [ExecCost.add, hplZInitSym.res, hplHashASym.res, hplHashBSym.res]; omega
          · dsimp only [ExecCost.add, hplZInitSym.res, hplHashASym.res, hplHashBSym.res]; omega
          · dsimp only [ExecCost.add]; omega
          · dsimp only [ExecCost.add]; omega)
      exact hfin.conseq (by dsimp only [hplZInitSym.res, hplHashASym.res, hplHashBSym.res]; decide) (fun t raw c hQ _ => hQ))
  refine hbind.conseq (by dsimp only [hplProSym.res, hplPrfSym.res]; decide) ?_
  rintro t raw c ⟨_, _, _, _, ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨htpc, h10, h11, h12, hreg, hmem, hst, hcy, hbl, hca⟩, _, rfl⟩ _
  refine ⟨htpc, h10, h11, h12, hreg, hmem, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [ExecCost.add, hplProSym.res, hplPrfSym.res] <;> try simp only [blocks_wirePrfHt]
  · omega
  · rw [Nat.add_mul] at hcy ⊢; omega
  · omega
  · omega

end ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
