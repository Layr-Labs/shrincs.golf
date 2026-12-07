import ShrincsGolfCandidate.M167_2832.Machine.SgTrialLoop
import ShrincsGolfCandidate.M167_2832.Machine.GolfInitMem

/-!
# `M167_2832` Compact Sign Core Refinement (`GolfSignCore.lean`)

Proves `golfSign_execSim_of`, composing:
- `sign_pack_init_mem` (`rodataPack` loaded at `PACK_DATA_BASE = 0xfffeb0`)
- `[0]` at `0x1000`: `jal ra, roUnpBase` calling `CODE_rodata_unpack_sub` (`rodataUnpackSub_spec`, 4,686 cycles)
- Untouched `CODE_sg_start[1..177]` at `0x1004..0x12c8` (`build_l3_heap`, `sg_setup_mid`, `ecall(wirePrfMsg)`,
  `sgSet6`, `sg_prep_hbuf_spec`, `sg_trial_loop_spec` using generalized `SignCode` / `HtSignContract`)
- `[178]` at `0x12c8`: `jal ra, packBase` calling any `PackSigContract` (`st ≤ 150000`, `cyc ≤ 200000`)
- Untouched `CODE_sg_start[179..181]` at `0x12cc..0x12d8` (halt `ecall`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfSignCore

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialLoop
open ShrincsGolfCandidate.M167_2832.Machine.RodataUnpack
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.GolfInitMem

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

/-! ### 1. Abstract `pack_sig` Contract & Basic Blocks -/

def CODE_sg_start_tail3 : List (BitVec 32) := (CODE_sg_start.drop 179).take 3

def PackSigContract (image : Image) (packBase : Word) : Prop :=
  ∀ (p : ParsedSig) (s : MachineState),
    s.pc = packBase →
    s.getReg .x2 = DATA_BASE →
    RodataAt s →
    ParsedSigInMem s p →
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 150000 ∧ cyc ≤ 200000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      (Encodable p → readBuffer t 0x50 2824 = encodeSig p)

private def gsgSet1Blk  : List (BitVec 32) := (CODE_sg_start.drop 2).take 9
private def gsgSet2aBlk : List (BitVec 32) := (CODE_sg_start.drop 12).take 3
private def gsgSet2bBlk : List (BitVec 32) := (CODE_sg_start.drop 15).take 3
private def gsgSet3Blk  : List (BitVec 32) := (CODE_sg_start.drop 19).take 7
private def gsgSet4Blk  : List (BitVec 32) := (CODE_sg_start.drop 27).take 4
private def gsgSet5Blk  : List (BitVec 32) := (CODE_sg_start.drop 33).take 20
private def gsgSet6Blk  : List (BitVec 32) := (CODE_sg_start.drop 54).take 11
private def gsgFailBlk  : List (BitVec 32) := (CODE_sg_start.drop 175).take 2
private def gsgSuccBlk  : List (BitVec 32) := (CODE_sg_start.drop 179).take 2

shrincs_block gsgSet1Sym  := symRun {} gsgSet1Blk  0x1000#64 14
shrincs_block gsgSet2aSym := symRun {} gsgSet2aBlk 0x1000#64 6
shrincs_block gsgSet2bSym := symRun {} gsgSet2bBlk 0x1000#64 6
shrincs_block gsgSet3Sym  := symRun {} gsgSet3Blk  0x1000#64 12
shrincs_block gsgSet4Sym  := symRun {} gsgSet4Blk  0x1000#64 8
shrincs_block gsgSet5Sym  := symRun {} gsgSet5Blk  0x1000#64 25
shrincs_block gsgSet6Sym  := symRun {} gsgSet6Blk  0x1000#64 16
shrincs_block gsgFailSym  := symRun {} gsgFailBlk  0x1000#64 6
shrincs_block gsgSuccSym  := symRun {} gsgSuccBlk  0x1000#64 6

private theorem gsgIndepSet1  : allPcIndep gsgSet1Blk  = true := rfl
private theorem gsgIndepSet2a : allPcIndep gsgSet2aBlk = true := rfl
private theorem gsgIndepSet2b : allPcIndep gsgSet2bBlk = true := rfl
private theorem gsgIndepSet3  : allPcIndep gsgSet3Blk  = true := rfl
private theorem gsgIndepSet4  : allPcIndep gsgSet4Blk  = true := rfl
private theorem gsgIndepSet5  : allPcIndep gsgSet5Blk  = true := rfl
private theorem gsgIndepSet6  : allPcIndep gsgSet6Blk  = true := rfl
private theorem gsgIndepFail  : allPcIndep gsgFailBlk  = true := rfl
private theorem gsgIndepSucc  : allPcIndep gsgSuccBlk  = true := rfl

private theorem gsgPresSet1  : regFilePreserved [.x8, .x9, .x10, .x11, .x12, .x18, .x19] gsgSet1Sym.res.st.regs = true := rfl
private theorem gsgPresSet2a : regFilePreserved [] gsgSet2aSym.res.st.regs = true := rfl
private theorem gsgPresSet2b : regFilePreserved [.x10, .x11, .x12] gsgSet2bSym.res.st.regs = true := rfl
private theorem gsgPresSet3  : regFilePreserved [.x10, .x11, .x12, .x13] gsgSet3Sym.res.st.regs = true := rfl
private theorem gsgPresSet4  : regFilePreserved [.x10, .x11, .x12, .x13] gsgSet4Sym.res.st.regs = true := rfl
private theorem gsgPresSet5  : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] gsgSet5Sym.res.st.regs = true := rfl
private theorem gsgPresSet6  : regFilePreserved [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] gsgSet6Sym.res.st.regs = true := rfl
private theorem gsgPresFail  : regFilePreserved [.x5, .x10] gsgFailSym.res.st.regs = true := rfl
private theorem gsgPresSucc  : regFilePreserved [.x5, .x10] gsgSuccSym.res.st.regs = true := rfl

private theorem gsgMemSet1  : gsgSet1Sym.res.st.mem  = [] := rfl
private theorem gsgMemSet2b : gsgSet2bSym.res.st.mem = [] := rfl
private theorem gsgMemSet4  : gsgSet4Sym.res.st.mem  = [] := rfl
private theorem gsgMemSet6  : gsgSet6Sym.res.st.mem  = [] := rfl
private theorem gsgMemFail  : gsgFailSym.res.st.mem  = [] := rfl
private theorem gsgMemSucc  : gsgSuccSym.res.st.mem  = [] := rfl

/-! ### 2. Pure Helpers -/

private theorem dp0Zeroed_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {dpBase : Word}
    (h : Dp0Zeroed s dpBase) (hm : MemEqOutside rs s t) (hhi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES)
    (hdisj : ∀ r ∈ rs, dpBase.toNat + 0x18000 ≤ r.1 ∨ r.2 ≤ dpBase.toNat) :
    Dp0Zeroed t dpBase := fun off hoff => by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have ha : (dpBase + BitVec.ofNat 64 (8 * off)).toNat = dpBase.toNat + 8 * off := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hm _ (fun r hr => by rw [ha]; rcases hdisj r hr with h1 | h2; left; omega; right; omega)]
  exact h off hoff

private theorem node_lo_hi_toNat {nd : Node} (h128 : nd.toNat < 2 ^ 128) :
    (nd.extractLsb' 0 64).toNat + (nd.extractLsb' 64 64).toNat * 2 ^ 64 = nd.toNat := by
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : nd.toNat / 2 ^ 64 < 2 ^ 64)]
  omega

private theorem rOfAns_words (ans : BitVec 256) :
    ans.extractLsb' 0 64 = BitVec.ofNat 64 ((rOfAns ans).toNat % 2 ^ 64) ∧
    (((ans.extractLsb' 64 64) <<< ((32#64 : Word).toNat % 64)) >>> ((32#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 ((rOfAns ans).toNat / 2 ^ 64) := by
  have hrN : (rOfAns ans).toNat = ans.toNat % 2 ^ 96 := by
    unfold rOfAns R_BITS; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), hrN,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 64 ≤ 96))]
  · apply BitVec.eq_of_toNat_eq
    rw [show (32#64 : Word).toNat % 64 = 32 from rfl, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
      BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (by have := (rOfAns ans).isLt; omega), hrN]
    set q := ans.toNat / 2 ^ 64
    have hL : (q % 2 ^ 64 * 2 ^ 32 % 2 ^ 64) / 2 ^ 32 = q % 2 ^ 32 := by
      have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
      have hm : (q % 2 ^ 64 * 2 ^ 32) % 2 ^ 64 = ((q % 2 ^ 64) % 2 ^ 32) * 2 ^ 32 := by
        rw [show (q % 2 ^ 64 * 2 ^ 32) % 2 ^ 64 = (q % 2 ^ 64 * 2 ^ 32) % (2 ^ 32 * 2 ^ 32) by rw [h64]]
        exact Nat.mul_mod_mul_right (2 ^ 32) (q % 2 ^ 64) (2 ^ 32)
      rw [hm, Nat.mul_div_cancel _ (by decide), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    have hR : ans.toNat % 2 ^ 96 / 2 ^ 64 = q % 2 ^ 32 := by
      rw [show (2 : Nat) ^ 96 = 2 ^ 32 * 2 ^ 64 by decide, Nat.mod_mul_left_div_self]
    exact hL.trans hR.symm

private theorem execSim_map_right {α β : Type} (f : α → β)
    {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec α}
    (h : ExecSim (fun e a blks calls => R e (f a) blks calls) exec ideal) :
    ExecSim R exec (f <$> ideal) := by
  have aux : ∀ (R' : Execution → α → Nat → Nat → Prop) (ex : OracleComp HashSpec Execution) (id : OracleComp HashSpec α),
      ExecSim R' ex id → ∀ (R0 : Execution → β → Nat → Nat → Prop),
        (∀ e a blks calls, R' e a blks calls → R0 e (f a) blks calls) →
        ExecSim R0 ex (f <$> id) := by
    intro R' ex id hsim
    induction hsim with
    | pure hr => intro R0 himp; simpa using ExecSim.pure (himp _ _ _ _ hr)
    | query_bind _ ih =>
      intro R0 himp
      rw [map_bind]
      exact ExecSim.query_bind fun a => ih a _ fun e x blks calls h' => himp e x _ _ h'
  exact aux _ _ _ h R (fun _ _ _ _ h' => h')

/-! ### 3. Deterministic Setup Mid-Section (`CODE_sg_start[2..52]`) -/

private theorem gsg_setup_mid {image : Image} (hc : SignCode image)
    (skPrf skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (hl3M : L3HeapInMerkle l3Heap)
    (s : MachineState) (hpc : s.pc = 0x1008#64) (hsp : s.getReg .x2 = 0xfffbf0#64)
    (hro : RodataAt s) (hprf : GolfInitMem.SkPrfInMem s skPrf) (hsk : SkSeedInMem s skSeed) (hmsg : MsgInMem s msg)
    (hl3 : L3HeapInMem s l3Heap) (hzA : Dp0Zeroed s ADDR_DP0_A) (hzB : Dp0Zeroed s ADDR_DP0_B)
    (hb3 : BadL3InMem s []) (hb2 : BadL2InMem s []) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 130000 ∧ cyc ≤ 130000 ∧
      t.pc = 0x10d4#64 ∧ t.getReg .x2 = 0xfffbf0#64 ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      hashInput t = wirePrfMsg skPrf msg ∧
      RodataAt t ∧ SkSeedInMem t skSeed ∧ MsgInMem t msg ∧ L3HeapInMem t l3Heap ∧ TopTargetInMem t l3Heap ∧
      Dp0TableAt t ADDR_DP0_A 11 43 419 ∧ Dp0TableAt t ADDR_DP0_B 11 53 471 ∧ CumATableAt t ∧
      BadL3InMem t [] ∧ BadL2InMem t [] := by
  have hL : NodeAt s 0x50040#64 l3Heap.topLeft := by
    have h := (hl3.2 8 (by decide)).2 0 (by decide)
    simpa [L3Heap.topLeft, ADDR_L3_HEAP] using h
  have hR : NodeAt s 0x50060#64 l3Heap.topRight := by
    have h := (hl3.2 8 (by decide)).2 1 (by decide)
    simpa [L3Heap.topRight, ADDR_L3_HEAP] using h
  have hTmRo : s.getMem 0xfffe20#64 = BitVec.ofNat 64 HMSG_T_MSG := by
    have h := hro.hmsgConsts.2.2.2.2.2.2.1; simpa [DATA_BASE, RO_HMSG_CONSTS] using h
  have hst1 := symRun_reloc gsgSet1Sym gsgIndepSet1 (sgSub hc.sg 2 9 (by decide) (by decide)) s (by rw [hpc]; decide) (by trivial)
  set s1 := gsgSet1Sym.res.st.toState s (gsgSet1Sym.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64))
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil gsgMemSet1 s _
  have hs1pr : RegsPreserved [.x8, .x9, .x10, .x11, .x12, .x18, .x19] s s1 := regsPreserved_of_sym gsgPresSet1 s _
  have hs1pc : s1.pc = 0x102c#64 := by rw [SymState.toState_pc]; dsimp only [gsgSet1Sym.res, E.eval]; decide
  have hjal1 := sg_jal_mid hc.sg 11 0x1cd000ef#32 0x9cc#21 (by decide) (by decide) rfl rfl s1 (by rw [hs1pc]; decide)
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x9cc#21)
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m]
  have hs2r : RegsPreserved [.x1] s1 s2 := fun r hr => by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨s3, stD1, cycD1, hstD1Le, hcycD1Le, hstD1, hs3pc, hs3_10, hs3_11, hs3_12, hs3pr2, hs3m2⟩ :=
    divmod128_64_spec hc.dm128 s2 (by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide)
      (l3Heap.topLeft.extractLsb' 0 64) (l3Heap.topLeft.extractLsb' 64 64) HMSG_T_MSG (by decide) (by decide)
      (by rw [hs2r .x10 (by simp), SymState.toState_getReg]; dsimp only [gsgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hL.1)
      (by rw [hs2r .x11 (by simp), SymState.toState_getReg]; dsimp only [gsgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hL.2.1)
      (by rw [hs2r .x12 (by simp), SymState.toState_getReg]; dsimp only [gsgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hTmRo)
  rw [node_lo_hi_toNat (inMerkle_lt128 hl3M.topLeft_inMerkle)] at hs3_10 hs3_11 hs3_12
  have hs3pc' : s3.pc = 0x1030#64 := by
    rw [hs3pc]; dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs3m : ∀ a, s3.getMem a = s.getMem a := fun a => (hs3m2 a).trans (hs2m a)
  have hs3_8 : s3.getReg .x8 = 0x50000#64 := (hs3pr2 .x8 (by decide)).trans ((hs2r .x8 (by simp)).trans (by rw [SymState.toState_getReg]; rfl))
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 HMSG_T_MSG :=
    (hs3pr2 .x18 (by decide)).trans ((hs2r .x18 (by simp)).trans (by rw [SymState.toState_getReg]; dsimp only [gsgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hTmRo))
  have hs3_19 : s3.getReg .x19 = 0x1380#64 := (hs3pr2 .x19 (by decide)).trans ((hs2r .x19 (by simp)).trans (by rw [SymState.toState_getReg]; rfl))
  have hst2a := symRun_reloc gsgSet2aSym gsgIndepSet2a (sgSub hc.sg 12 3 (by decide) (by decide)) s3 (by rw [hs3pc']; decide)
    (by dsimp only [Result.obligs, Oblig.all, gsgSet2aSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs3_19]; decide)
  set s4a := gsgSet2aSym.res.st.toState s3 (gsgSet2aSym.res.pc.eval s3 + ((0x1000#64 + BitVec.ofNat 64 (4 * 12)) - 0x1000#64))
  have hs4apc : s4a.pc = 0x103c#64 := by rw [SymState.toState_pc]; dsimp only [gsgSet2aSym.res, E.eval]; decide
  have hs4apr : RegsPreserved [] s3 s4a := regsPreserved_of_sym gsgPresSet2a s3 _
  have hs4am3 : MemEqOutside [(0x1380, 0x13a0)] s3 s4a := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [gsgSet2aSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (dsimp only [Addr.eval, E.eval]; rw [hs3_19]; intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  have hs4a_8 : s4a.getReg .x8 = 0x50000#64 := (hs4apr .x8 (by simp)).trans hs3_8
  have hst2b := symRun_reloc gsgSet2bSym gsgIndepSet2b (sgSub hc.sg 15 3 (by decide) (by decide)) s4a (by rw [hs4apc]; decide)
    (by dsimp only [Result.obligs, Oblig.all, gsgSet2bSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs4a_8]; decide)
  set s4 := gsgSet2bSym.res.st.toState s4a (gsgSet2bSym.res.pc.eval s4a + ((0x1000#64 + BitVec.ofNat 64 (4 * 15)) - 0x1000#64))
  have hst2 := hst2a.trans hst2b
  have hs4pc : s4.pc = 0x1048#64 := by rw [SymState.toState_pc]; dsimp only [gsgSet2bSym.res, E.eval]; decide
  have hs4pr3 : RegsPreserved [.x10, .x11, .x12] s3 s4 :=
    (hs4apr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym gsgPresSet2b s4a _)
  have hs4m4a : ∀ a, s4.getMem a = s4a.getMem a := SymState.memEq_of_nil gsgMemSet2b s4a _
  have hs4m3 : MemEqOutside [(0x1380, 0x13a0)] s3 s4 := fun a ha => (hs4m4a a).trans (hs4am3 a ha)
  have hs4_t1 : s4.getMem 0x1380#64 = BitVec.ofNat 64 (authTopStrip l3Heap.topLeft).2 ∧
      s4.getMem 0x1390#64 = BitVec.ofNat 64 ((authTopStrip l3Heap.topLeft).1 % 2 ^ 64) ∧
      s4.getMem 0x1398#64 = BitVec.ofNat 64 ((authTopStrip l3Heap.topLeft).1 / 2 ^ 64) := by
    refine ⟨(hs4m4a _).trans ?_, (hs4m4a _).trans ?_, (hs4m4a _).trans ?_⟩
    · rw [SymState.toState_getMem]; simp only [gsgSet2aSym.res, memEval, Addr.eval, E.eval, hs3_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs3_12
    · rw [SymState.toState_getMem]; simp only [gsgSet2aSym.res, memEval, Addr.eval, E.eval, hs3_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs3_10
    · rw [SymState.toState_getMem]; simp only [gsgSet2aSym.res, memEval, Addr.eval, E.eval, hs3_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs3_11
  have hjal2 := sg_jal_mid hc.sg 18 0x1b1000ef#32 0x9b0#21 (by decide) (by decide) rfl rfl s4 (by rw [hs4pc]; decide)
  set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x9b0#21)
  have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := fun a => by dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs5r : RegsPreserved [.x1] s4 s5 := fun r hr => by
    dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨s6, stD2, cycD2, hstD2Le, hcycD2Le, hstD2, hs6pc, hs6_10, hs6_11, hs6_12, hs6pr5, hs6m5⟩ :=
    divmod128_64_spec hc.dm128 s5 (by dsimp only [s5, MachineState.setPC]; rw [hs4pc]; decide)
      (l3Heap.topRight.extractLsb' 0 64) (l3Heap.topRight.extractLsb' 64 64) HMSG_T_MSG (by decide) (by decide)
      (by rw [hs5r .x10 (by simp), SymState.toState_getReg]; dsimp only [gsgSet2bSym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs4a_8, hs4am3 _ (fun r hr => by simp at hr; subst hr; right; decide), hs3m]; exact hR.1)
      (by rw [hs5r .x11 (by simp), SymState.toState_getReg]; dsimp only [gsgSet2bSym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs4a_8, hs4am3 _ (fun r hr => by simp at hr; subst hr; right; decide), hs3m]; exact hR.2.1)
      (by rw [hs5r .x12 (by simp), SymState.toState_getReg]; dsimp only [gsgSet2bSym.res, RegFile.get, E.eval]
          exact (hs4apr .x18 (by simp)).trans hs3_18)
  rw [node_lo_hi_toNat (inMerkle_lt128 hl3M.topRight_inMerkle)] at hs6_10 hs6_11 hs6_12
  have hs6pc' : s6.pc = 0x104c#64 := by
    rw [hs6pc]; dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs4pc]; decide
  have hs6m4 : ∀ a, s6.getMem a = s4.getMem a := fun a => (hs6m5 a).trans (hs5m4 a)
  have hs6_19 : s6.getReg .x19 = 0x1380#64 := (hs6pr5 .x19 (by decide)).trans ((hs5r .x19 (by simp)).trans ((hs4pr3 .x19 (by simp)).trans hs3_19))
  have hst3 := symRun_reloc gsgSet3Sym gsgIndepSet3 (sgSub hc.sg 19 7 (by decide) (by decide)) s6 (by rw [hs6pc']; decide)
    (by dsimp only [Result.obligs, Oblig.all, gsgSet3Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs6_19]; decide)
  set s7 := gsgSet3Sym.res.st.toState s6 (gsgSet3Sym.res.pc.eval s6 + ((0x1000#64 + BitVec.ofNat 64 (4 * 19)) - 0x1000#64))
  have hs7pc : s7.pc = 0x1068#64 := by rw [SymState.toState_pc]; dsimp only [gsgSet3Sym.res, E.eval]; decide
  have hs7pr6 : RegsPreserved [.x10, .x11, .x12, .x13] s6 s7 := regsPreserved_of_sym gsgPresSet3 s6 _
  have hs7m6 : MemEqOutside [(0x1388, 0x1390), (0x13a0, 0x13b0)] s6 s7 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [gsgSet3Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs6_19]; intro heq; subst heq; rcases ha (0x13a0, 0x13b0) (by simp) with h | h <;> (dsimp only at h; simp at h)
    · dsimp only [Addr.eval, E.eval]; rw [hs6_19]; intro heq; subst heq; rcases ha (0x13a0, 0x13b0) (by simp) with h | h <;> (dsimp only at h; simp at h)
    · dsimp only [Addr.eval, E.eval]; rw [hs6_19]; intro heq; subst heq; rcases ha (0x1388, 0x1390) (by simp) with h | h <;> (dsimp only at h; simp at h)
  have hs7m : MemEqOutside [(0x1380, 0x13b0)] s s7 := fun a ha => by
    have ha' := ha (0x1380, 0x13b0) (by simp)
    rw [hs7m6 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact Or.elim ha' (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
      hs6m4 a, hs4m3 a (fun r hr => by simp at hr; subst hr; exact Or.elim ha' (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), hs3m a]
  have hs7_top : TopTargetInMem s7 l3Heap := by
    refine ⟨(hs7m6 0x1380#64 (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (left; decide))).trans ((hs6m4 _).trans hs4_t1.1), ?_,
      (hs7m6 0x1390#64 (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)).trans ((hs6m4 _).trans hs4_t1.2.1),
      (hs7m6 0x1398#64 (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)).trans ((hs6m4 _).trans hs4_t1.2.2), ?_, ?_⟩
    · rw [SymState.toState_getMem]; simp only [gsgSet3Sym.res, memEval, Addr.eval, E.eval, hs6_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs6_12
    · rw [SymState.toState_getMem]; simp only [gsgSet3Sym.res, memEval, Addr.eval, E.eval, hs6_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs6_10
    · rw [SymState.toState_getMem]; simp only [gsgSet3Sym.res, memEval, Addr.eval, E.eval, hs6_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs6_11
  have hs7_sp : s7.getReg .x2 = 0xfffbf0#64 :=
    (hs7pr6 .x2 (by simp)).trans ((hs6pr5 .x2 (by decide)).trans ((hs5r .x2 (by simp)).trans ((hs4pr3 .x2 (by simp)).trans ((hs3pr2 .x2 (by decide)).trans ((hs2r .x2 (by simp)).trans ((hs1pr .x2 (by simp)).trans hsp))))))
  have hjalA := sg_jal_mid hc.sg 26 0x4ad000ef#32 0xcac#21 (by decide) (by decide) rfl rfl s7 (by rw [hs7pc]; decide)
  set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0xcac#21)
  have hs8m7 : ∀ a, s8.getMem a = s7.getMem a := fun a => by dsimp only [s8]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs8r : RegsPreserved [.x1] s7 s8 := fun r hr => by
    dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨stA, cycA, s9, hstA, hcycA, hs9pc, hs9pr8, hs9m8, hs9_dpA⟩ :=
    buildDp0Only_spec hc.dp0 11 43 419 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s8 (by dsimp only [s8, MachineState.setPC]; rw [hs7pc]; decide)
      (dp0Zeroed_of_memEqOutside hzA (fun a ha => (hs8m7 a).trans (hs7m a ha)) (by decide) (fun r hr => by simp at hr; subst hr; right; decide))
      (by rw [hs8r .x10 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs8r .x11 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs8r .x12 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs8r .x13 (by simp), SymState.toState_getReg]; rfl)
  have hstA_le : stA ≤ cycA := steps_le_cycles hstA
  have hs9pc' : s9.pc = 0x106c#64 := by
    rw [hs9pc]; dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs7pc]; decide
  have hs9m7 : MemEqOutside [dp0Range ADDR_DP0_A] s7 s9 := fun a ha => (hs9m8 a ha).trans (hs8m7 a)
  have hst4 := symRun_reloc gsgSet4Sym gsgIndepSet4 (sgSub hc.sg 27 4 (by decide) (by decide)) s9 (by rw [hs9pc']; decide) (by trivial)
  set s10 := gsgSet4Sym.res.st.toState s9 (gsgSet4Sym.res.pc.eval s9 + ((0x1000#64 + BitVec.ofNat 64 (4 * 27)) - 0x1000#64))
  have hs10pc : s10.pc = 0x107c#64 := by rw [SymState.toState_pc]; dsimp only [gsgSet4Sym.res, E.eval]; decide
  have hs10m9 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil gsgMemSet4 s9 _
  have hs10pr9 : RegsPreserved [.x10, .x11, .x12, .x13] s9 s10 := regsPreserved_of_sym gsgPresSet4 s9 _
  have hjalB := sg_jal_mid hc.sg 31 0x499000ef#32 0xc98#21 (by decide) (by decide) rfl rfl s10 (by rw [hs10pc]; decide)
  set s11 := (s10.setReg .x1 (s10.pc + 4#64)).setPC (s10.pc + signExtend21 0xc98#21)
  have hs11m9 : ∀ a, s11.getMem a = s9.getMem a := fun a => by dsimp only [s11]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs10m9]
  have hs11r : RegsPreserved [.x1] s10 s11 := fun r hr => by
    dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨stB, cycB, s12, hstB, hcycB, hs12pc, hs12pr11, hs12m11, hs12_dpB⟩ :=
    buildDp0Only_spec hc.dp0 11 53 471 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s11 (by dsimp only [s11, MachineState.setPC]; rw [hs10pc]; decide)
      (dp0Zeroed_of_memEqOutside
        (dp0Zeroed_of_memEqOutside hzB hs7m (by decide) (fun r hr => by simp at hr; subst hr; right; decide))
        (fun a ha => (hs11m9 a).trans (hs9m7 a ha)) (by decide) (fun r hr => by simp at hr; subst hr; right; decide))
      (by rw [hs11r .x10 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs11r .x11 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs11r .x12 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs11r .x13 (by simp), SymState.toState_getReg]; rfl)
  have hstB_le : stB ≤ cycB := steps_le_cycles hstB
  have hs12pc' : s12.pc = 0x1080#64 := by
    rw [hs12pc]; dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs10pc]; decide
  have hs12m9 : MemEqOutside [dp0Range ADDR_DP0_B] s9 s12 := fun a ha => (hs12m11 a ha).trans (hs11m9 a)
  have hs12_dpA : Dp0TableAt s12 ADDR_DP0_A 11 43 419 :=
    hs9_dpA.of_memEqOutside hs12m9 le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; left; decide)
  have hjalC := sg_jal_mid hc.sg 32 0x571000ef#32 0xd70#21 (by decide) (by decide) rfl rfl s12 (by rw [hs12pc']; decide)
  set s13 := (s12.setReg .x1 (s12.pc + 4#64)).setPC (s12.pc + signExtend21 0xd70#21)
  have hs13m12 : ∀ a, s13.getMem a = s12.getMem a := fun a => by dsimp only [s13]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs13r : RegsPreserved [.x1] s12 s13 := fun r hr => by
    dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨stC, cycC, s14, hstC, hcycC, hs14pc, hs14pr13, hs14m13, hs14_cum⟩ :=
    buildCumA_spec hc.cuma s13 (by dsimp only [s13, MachineState.setPC]; rw [hs12pc']; decide)
      (hs12_dpA.of_memEqOutside (ranges := []) (fun a _ => hs13m12 a) le_rfl (by decide) (by decide) (by simp))
  have hstC_le : stC ≤ cycC := steps_le_cycles hstC
  have hs14pc' : s14.pc = 0x1084#64 := by
    rw [hs14pc]; dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs12pc']; decide
  have hs14m12 : MemEqOutside [cumARange] s12 s14 := fun a ha => (hs14m13 a ha).trans (hs13m12 a)
  have hs14m7 : MemEqOutside [dp0Range ADDR_DP0_A, dp0Range ADDR_DP0_B, cumARange] s7 s14 := fun a ha => by
    rw [hs14m12 a (fun r hr => by simp at hr; subst hr; exact ha cumARange (by simp)),
      hs12m9 a (fun r hr => by simp at hr; subst hr; exact ha (dp0Range ADDR_DP0_B) (by simp)),
      hs9m7 a (fun r hr => by simp at hr; subst hr; exact ha (dp0Range ADDR_DP0_A) (by simp))]
  have hs14m : MemEqOutside [(0x1380, 0x13b0), dp0Range ADDR_DP0_A, dp0Range ADDR_DP0_B, cumARange] s s14 := fun a ha => by
    rw [hs14m7 a (fun r hr => ha r (by simp at hr ⊢; tauto)),
      hs7m a (fun r hr => by simp at hr; subst hr; exact ha (0x1380, 0x13b0) (by simp))]
  have hs14_prf : GolfInitMem.SkPrfInMem s14 skPrf :=
    skPrfInMem_of_memEqOutside hprf hs14m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)
  have hs14_msg : MsgInMem s14 msg :=
    msgInMem_of_memEqOutside hmsg hs14m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide))
  have hst5 := symRun_reloc gsgSet5Sym gsgIndepSet5 (sgSub hc.sg 33 20 (by decide) (by decide)) s14 (by rw [hs14pc']; decide) (by trivial)
  set s15 := gsgSet5Sym.res.st.toState s14 (gsgSet5Sym.res.pc.eval s14 + ((0x1000#64 + BitVec.ofNat 64 (4 * 33)) - 0x1000#64))
  have hs15pc : s15.pc = 0x10d4#64 := by rw [SymState.toState_pc]; dsimp only [gsgSet5Sym.res, E.eval]; decide
  have hs15pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s14 s15 := regsPreserved_of_sym gsgPresSet5 s14 _
  have hs15m14 : MemEqOutside [(0x1000, 0x1040)] s14 s15 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [gsgSet5Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  have hs15m : MemEqOutside [(0x1000, 0x1040), (0x1380, 0x13b0), dp0Range ADDR_DP0_A, dp0Range ADDR_DP0_B, cumARange] s s15 := fun a ha => by
    rw [hs15m14 a (fun r hr => by simp at hr; subst hr; exact ha (0x1000, 0x1040) (by simp)),
      hs14m a (fun r hr => ha r (by simp at hr ⊢; tauto))]
  have hs15_10 : s15.getReg .x10 = 0x1000#64 := by rw [SymState.toState_getReg]; rfl
  have hs15_11 : s15.getReg .x11 = 64#64 := by rw [SymState.toState_getReg]; rfl
  have hq : hashInput s15 = wirePrfMsg skPrf msg := by
    unfold wirePrfMsg
    refine hashInput_eq_mkQuery s15 0x1000#64 1 le_rfl _ hs15_10 hs15_11 (by decide) (by decide) (fun j hj => ?_)
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j'
    · rw [SymState.toState_getMem]; dsimp only [gsgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte]; rfl
    · rw [SymState.toState_getMem]; dsimp only [gsgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_prf.1
    · rw [SymState.toState_getMem]; dsimp only [gsgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_prf.2
    · rw [SymState.toState_getMem]; dsimp only [gsgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_msg.1
    · rw [SymState.toState_getMem]; dsimp only [gsgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_msg.2.1
    · rw [SymState.toState_getMem]; dsimp only [gsgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_msg.2.2.1
    · rw [SymState.toState_getMem]; dsimp only [gsgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_msg.2.2.2
    · rw [show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from rfl, SymState.toState_getMem]
      simp only [gsgSet5Sym.res, memEval, Addr.eval, BitVec.reduceEq, ↓reduceIte]; rfl
    · omega
  have hs15_sp : s15.getReg .x2 = 0xfffbf0#64 :=
    (hs15pr .x2 (by simp)).trans ((hs14pr13 .x2 (by decide)).trans ((hs13r .x2 (by simp)).trans ((hs12pr11 .x2 (by decide)).trans ((hs11r .x2 (by simp)).trans ((hs10pr9 .x2 (by simp)).trans ((hs9pr8 .x2 (by decide)).trans ((hs8r .x2 (by simp)).trans hs7_sp)))))))
  have hs15m7 : MemEqOutside [(0x1000, 0x1040), dp0Range ADDR_DP0_A, dp0Range ADDR_DP0_B, cumARange] s7 s15 := fun a ha => by
    rw [hs15m14 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha (0x1000, 0x1040) (by simp)),
      hs14m7 a (fun r hr => ha r (List.mem_cons_of_mem _ hr))]
  have hs15m12 : MemEqOutside [(0x1000, 0x1040), cumARange] s12 s15 := fun a ha => by
    rw [hs15m14 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha (0x1000, 0x1040) (by simp)),
      hs14m12 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha cumARange (by simp))]
  have hall := (((((((((((hst1.trans hjal1).trans hstD1).trans hst2).trans hjal2).trans hstD2).trans hst3).trans hjalA).trans hstA).trans hst4).trans hjalB).trans hstB).trans hjalC
  refine ⟨_, _, s15, (hall.trans hstC).trans hst5,
    by dsimp only [gsgSet1Sym.res, gsgSet2aSym.res, gsgSet2bSym.res, gsgSet3Sym.res, gsgSet4Sym.res, gsgSet5Sym.res]; omega,
    by dsimp only [gsgSet1Sym.res, gsgSet2aSym.res, gsgSet2bSym.res, gsgSet3Sym.res, gsgSet4Sym.res, gsgSet5Sym.res]; omega,
    hs15pc, hs15_sp, by rw [SymState.toState_getReg]; rfl, hs15_10, hs15_11, by rw [SymState.toState_getReg]; rfl, hq,
    hro.of_memEqOutside hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide),
    hsk.of_memEqOutside hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (left; decide))
      (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (left; decide)),
    msgInMem_of_memEqOutside hmsg hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (left; decide)),
    l3HeapInMem_of_memEqOutside hl3 hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (right; decide)),
    topTargetInMem_of_memEqOutside hs7_top hs15m7
      (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)),
    hs12_dpA.of_memEqOutside hs15m12 le_rfl (by decide) (by decide)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide),
    hs12_dpB.of_memEqOutside hs15m12 le_rfl (by decide) (by decide)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide),
    hs14_cum.of_memEqOutside hs15m14 (fun r hr => by simp at hr; subst hr; right; decide),
    badL3InMem_of_memEqOutside hb3 hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (right; decide)),
    badL2InMem_of_memEqOutside hb2 hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (right; decide))⟩

/-! ### 4. Top-Level Parameterized `golfSign_execSim_of` -/

private def GSG_REST_STEPS  : Nat := 130025 + SG_LOOP_MAX_STEPS M_FTS 0 + 150005
private def GSG_REST_CYCLES : Nat := 130160 + SG_LOOP_MAX_CYCLES M_FTS 0 + 200005

private theorem golfSign_execSim_parsed_of (imgs : Program → Image)
    (hdata : (imgs .sign).data = rodataPack)
    (roUnpBase : Word) (roUnpImm : BitVec 21)
    (hjalRo : fetch (imgs .sign) { initialMachine with pc := 0x1000#64 } =
      some (.base (.JAL .x1 roUnpImm)))
    (hroPc : 0x1000#64 + signExtend21 roUnpImm = roUnpBase)
    (hcodeRo : CodeAt (imgs .sign) roUnpBase CODE_rodata_unpack_sub)
    (packBase : Word) (packImm : BitVec 21)
    (hjalPs : fetch (imgs .sign) { initialMachine with pc := 0x12c8#64 } =
      some (.base (.JAL .x1 packImm)))
    (hpsPc : 0x12c8#64 + signExtend21 packImm = packBase)
    (htail3 : CodeAt (imgs .sign) 0x12cc#64 CODE_sg_start_tail3)
    (hc : SignCode (imgs .sign))
    (hpsC : PackSigContract (imgs .sign) packBase)
    (sk : SecretKey) (msg : Message) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    ExecSim
      (fun e opt blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        match opt with
        | none => e.exit = .failure
        | some ps => e.exit = .success ∧
            (Encodable ps → readOutput sub.sizes sub.layout .sign e.state = encodeSig ps))
      (Riscv.execute (imgs .sign) CYCLE_LIMIT (initialState sub .sign (sk, msg)))
      (signIdealParsed sk msg) := by
  intro sub
  set image := imgs .sign
  set sInit := initialState sub .sign (sk, msg) with hsInit
  obtain ⟨hsI_pc, hsI_sp, hsI_a0, hsI_pack, hsI_prf, hsI_sk, hsI_msg, hsI_zero⟩ :=
    sign_pack_init_mem sub rfl rfl hdata sk msg
  -- Step 0 (`0x1000`): `jal ra, roUnpBase` -> `CODE_rodata_unpack_sub` (4,686 steps / 4,686 cycles)
  have hfRo : fetch image sInit = some (.base (.JAL .x1 roUnpImm)) := by
    unfold fetch at hjalRo ⊢; rw [hsI_pc]; exact hjalRo
  have hstJRo := Steps.of_jal_ra hfRo
  set sR := (sInit.setReg .x1 (sInit.pc + 4#64)).setPC (sInit.pc + signExtend21 roUnpImm) with hsR
  have hsR_pc : sR.pc = roUnpBase := by dsimp only [sR, MachineState.setPC]; rw [hsI_pc]; exact hroPc
  have hsR_sp : sR.getReg .x2 = PACK_DATA_BASE := by rw [hsR, jal_getReg_ne _ _ _ (by decide), hsI_sp]
  have hsR_a0 : sR.getReg .x10 = 0#64 := by rw [hsR, jal_getReg_ne _ _ _ (by decide), hsI_a0]
  have hsR_pack : PackLoadedAt sR := (hsI_pack.setReg _ _).setPC _
  obtain ⟨u0, hstUnp, hu0pc', hu0sp, hu0ro, hu0reg, hu0mem⟩ :=
    rodataUnpackSub_spec hcodeRo sR hsR_pc hsR_sp hsR_pack
  have hu0pc : u0.pc = 0x1004#64 := by
    rw [hu0pc', hsR, jal_getReg_x1, hsI_pc]; decide
  have hu0a0 : u0.getReg .x10 = 0#64 := (hu0reg .x10 (by decide)).trans hsR_a0
  have hu0mLo : ∀ a : Word, a.toNat < RODATA_LO → u0.getMem a = sInit.getMem a := fun a ha => by
    rw [hu0mem a (by intro r hr; simp at hr; subst hr; left; exact ha), hsR, jal_getMem]
  have hu0_prf : GolfInitMem.SkPrfInMem u0 (skPrfOf sk) :=
    ⟨(hu0mLo 0x0#64 (by decide)).trans hsI_prf.1, (hu0mLo 0x8#64 (by decide)).trans hsI_prf.2⟩
  have hu0_sk : SkSeedInMem u0 (skSeedOf sk) :=
    ⟨(hu0mLo 0x10#64 (by decide)).trans hsI_sk.1, (hu0mLo 0x18#64 (by decide)).trans hsI_sk.2⟩
  have hu0_msg : MsgInMem u0 msg :=
    ⟨(hu0mLo 0x30#64 (by decide)).trans hsI_msg.1, (hu0mLo 0x38#64 (by decide)).trans hsI_msg.2.1,
     (hu0mLo 0x40#64 (by decide)).trans hsI_msg.2.2.1, (hu0mLo 0x48#64 (by decide)).trans hsI_msg.2.2.2⟩
  have hu0_zero : ∀ a : Word, 0x50 ≤ a.toNat → a.toNat < RODATA_LO → u0.getMem a = 0#64 := fun a h1 h2 =>
    (hu0mLo a h2).trans (hsI_zero a h1 h2)
  have hu0_zA : Dp0Zeroed u0 ADDR_DP0_A := fun off hoff =>
    hu0_zero _ (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_DP0_A]; omega)
      (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_DP0_A, RODATA_LO]; omega)
  have hu0_zB : Dp0Zeroed u0 ADDR_DP0_B := fun off hoff =>
    hu0_zero _ (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_DP0_B]; omega)
      (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_DP0_B, RODATA_LO]; omega)
  have hu0_b3 : BadL3InMem u0 [] := fun i hi => by
    rw [hu0_zero _ (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, RODATA_LO]; omega)]; simp
  have hu0_b2 : BadL2InMem u0 [] := fun l3 h3 l2 h2 => by
    rw [hu0_zero _ (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, RODATA_LO]; omega)]; simp
  -- 1. `jal build_l3_heap(false)` (`1`, `0x1004`)
  have hjalL3 := sg_jal_mid hc.sg 1 0x025000ef#32 0x824#21 (by decide) (by decide) rfl rfl u0 (by rw [hu0pc]; decide)
  set u1 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 0x824#21)
  have hu1m : ∀ a, u1.getMem a = u0.getMem a := fun a => by dsimp only [u1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu1r : RegsPreserved [.x1] u0 u1 := fun r hr => by
    dsimp only [u1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  have hbl3 := buildL3Heap_spec hc.htl (skSeedOf sk) false 0xfffbf0#64 (by decide) (by decide) (by decide)
    u1 (by dsimp only [u1, MachineState.setPC]; rw [hu0pc]; decide)
    (by rw [hu1r .x2 (by simp), hu0sp])
    (by rw [hu1r .x10 (by simp), hu0a0]; rfl)
    ⟨(hu1m _).trans hu0_sk.1, (hu1m _).trans hu0_sk.2⟩
  have hrun1 := SimRun.steps_then ((hstJRo.trans hstUnp).trans hjalL3) hbl3
  -- 2. Bind `buildL3HeapM` -> `gsg_setup_mid` + `ecall(wirePrfMsg)` + `gsgSet6` + `sg_prep_hbuf` + `sg_trial_loop` + `pack_sig` + halt
  unfold signIdealParsed
  have hrunAll := hrun1.bind
    (ideal₂ := fun res => do
      let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signTryLoopParsed (skSeedOf sk) msg res.1 (rOfAns prfR) M_FTS 0 0 [] [])
    (m₂ := GSG_REST_STEPS)
    (P₂ := fun _ _ _ t opt c2 =>
      c2.steps ≤ GSG_REST_STEPS ∧ c2.cycles ≤ GSG_REST_CYCLES ∧
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      match opt with
      | none => t.getReg .x10 = 1#64
      | some ps => t.getReg .x10 = 0#64 ∧
          (Encodable ps → readOutput sub.sizes sub.layout .sign t = encodeSig ps))
    (fun u2 res _ hPu2 _ => by
      obtain ⟨c1', ⟨hu2pc, ⟨hu2_l3, hu2_l3M⟩, _, hu2pr1, hu2m1, _, _, _, _⟩, _, rfl⟩ := hPu2
      have hu2pc' : u2.pc = 0x1008#64 := by
        rw [hu2pc]; dsimp only [u1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc]; decide
      have hu2m : MemEqOutside (bl3Range 0xfffbf0#64) u0 u2 := fun a ha => (hu2m1 a ha).trans (hu1m a)
      have hu2sp : u2.getReg .x2 = 0xfffbf0#64 := (hu2pr1 .x2 (by decide)).trans ((hu1r .x2 (by simp)).trans hu0sp)
      obtain ⟨stM, cycM, u3, hstM, hstMLe, hcycMLe, hu3pc, hu3sp, hu3_5, hu3_10, hu3_11, hu3_12, hu3q,
        hu3_ro, hu3_sk, hu3_msg, hu3_l3, hu3_top, hu3_dpA, hu3_dpB, hu3_cum, hu3_b3, hu3_b2⟩ :=
        gsg_setup_mid hc (skPrfOf sk) (skSeedOf sk) msg res.1 hu2_l3M u2 hu2pc' hu2sp
          (hu0ro.of_memEqOutside hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide))
          (skPrfInMem_of_memEqOutside hu0_prf hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide))
          (hu0_sk.of_memEqOutside hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide))
            (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide)))
          (msgInMem_of_memEqOutside hu0_msg hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide)))
          hu2_l3
          (dp0Zeroed_of_memEqOutside hu0_zA hu2m (by decide) (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
          (dp0Zeroed_of_memEqOutside hu0_zB hu2m (by decide) (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
          (badL3InMem_of_memEqOutside hu0_b3 hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> first | (right; decide) | (left; decide)))
          (badL2InMem_of_memEqOutside hu0_b2 hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> first | (right; decide) | (left; decide)))
      have hf_prf : fetch image u3 = some (.base .ECALL) := by
        rw [sgFetch hc.sg 53 0x00000073#32 (by decide) (by decide) rfl u3 (by rw [hu3pc]; decide), decode_ecall]
      have hval_prf : hashArgumentsValid u3 = true :=
        hashArgumentsValid_of u3 0x1000#64 0x1040#64 1 hu3_10 hu3_11 hu3_12 le_rfl (by decide) (by decide) (by decide) (by decide)
      have hrunP := SimRun.steps_then hstM (SimRun.of_hash hf_prf hu3_5 hval_prf hu3q)
      have hblksP : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := blocks_wirePrfMsg _ _
      have hbindP := hrunP.bind
        (ideal₂ := fun prfR => signTryLoopParsed (skSeedOf sk) msg res.1 (rOfAns prfR) M_FTS 0 0 [] [])
        (m₂ := 24 + SG_LOOP_MAX_STEPS M_FTS 0 + 150005)
        (P₂ := fun _ _ _ t opt c3 =>
          c3.steps ≤ 24 + SG_LOOP_MAX_STEPS M_FTS 0 + 150005 ∧
          c3.cycles ≤ 24 + SG_LOOP_MAX_CYCLES M_FTS 0 + 200005 ∧
          fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
          match opt with
          | none => t.getReg .x10 = 1#64
          | some ps => t.getReg .x10 = 0#64 ∧
              (Encodable ps → readOutput sub.sizes sub.layout .sign t = encodeSig ps))
        (fun u4 prfR _ hPu4 _ => by
          obtain ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ := hPu4
          set u4' := writeHash u3 prfR
          have hu4pc : u4'.pc = 0x10d8#64 := by dsimp only [u4']; rw [writeHash_pc, hu3pc]; decide
          have hu4m : MemEqOutside [(0x1040, 0x1060)] u3 u4' := fun a ha => by
            have hne := ha (0x1040, 0x1060) (by simp)
            exact writeHash_getMem_ne u3 prfR a
              (by rw [hu3_12]; intro h; subst h; simp at hne) (by rw [hu3_12]; intro h; subst h; simp at hne)
              (by rw [hu3_12]; intro h; subst h; simp at hne) (by rw [hu3_12]; intro h; subst h; simp at hne)
          have hu4_12 : u4'.getReg .x12 = 0x1040#64 := (writeHash_getReg u3 prfR .x12).trans hu3_12
          have hu4_out : u4'.getMem 0x1040#64 = prfR.extractLsb' 0 64 ∧ u4'.getMem 0x1048#64 = prfR.extractLsb' 64 64 := by
            have hw := writeHash_getMem_words u3 prfR; rw [hu3_12] at hw; exact ⟨hw.1, hw.2.1⟩
          have hu4_top : TopTargetInMem u4' res.1 :=
            topTargetInMem_of_memEqOutside hu3_top hu4m (fun r hr => by simp at hr; subst hr; right; decide)
          have hst6 := symRun_reloc gsgSet6Sym gsgIndepSet6 (sgSub hc.sg 54 11 (by decide) (by decide)) u4' (by rw [hu4pc]; decide)
            (by dsimp only [Result.obligs, Oblig.all, gsgSet6Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hu4_12]; decide)
          set u5 := gsgSet6Sym.res.st.toState u4' (gsgSet6Sym.res.pc.eval u4' + ((0x1000#64 + BitVec.ofNat 64 (4 * 54)) - 0x1000#64))
          have hu5pc : u5.pc = 0x1104#64 := by rw [SymState.toState_pc]; dsimp only [gsgSet6Sym.res, E.eval]; decide
          have hu5m4 : ∀ a, u5.getMem a = u4'.getMem a := SymState.memEq_of_nil gsgMemSet6 u4' _
          have hu5m : MemEqOutside [(0x1040, 0x1060)] u3 u5 := fun a ha => (hu5m4 a).trans (hu4m a ha)
          have hu5pr : RegsPreserved [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u4' u5 := regsPreserved_of_sym gsgPresSet6 u4' _
          have hrW := rOfAns_words prfR
          have hu5_env : SgLoopEnv u5 (skSeedOf sk) msg res.1 (rOfAns prfR) 0 0 [] [] :=
            { ro   := hu3_ro.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; decide)
              sk   := hu3_sk.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; left; decide)
              msgM := msgInMem_of_memEqOutside hu3_msg hu5m (fun r hr => by simp at hr; subst hr; left; decide)
              l3   := l3HeapInMem_of_memEqOutside hu3_l3 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              topT := topTargetInMem_of_memEqOutside hu4_top (rs := []) (fun a _ => hu5m4 a) (by simp)
              dpA  := hu3_dpA.of_memEqOutside hu5m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; right; decide)
              dpB  := hu3_dpB.of_memEqOutside hu5m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; right; decide)
              cum  := hu3_cum.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              bL3  := badL3InMem_of_memEqOutside hu3_b3 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              bL2  := badL2InMem_of_memEqOutside hu3_b2 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              sp   := (hu5pr .x2 (by simp)).trans ((writeHash_getReg u3 prfR .x2).trans hu3sp)
              s0   := by rw [SymState.toState_getReg]; dsimp only [gsgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hu4_12, hu4_out.1]; exact hrW.1
              s1   := by rw [SymState.toState_getReg]; dsimp only [gsgSet6Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; rw [hu4_12, show (0x1040#64 : Word) + 8#64 = 0x1048#64 from rfl, hu4_out.2]; exact hrW.2
              s2   := by rw [SymState.toState_getReg]; rfl
              s3   := by rw [SymState.toState_getReg]; rfl
              s4   := by rw [SymState.toState_getReg]; rfl
              s5   := by rw [SymState.toState_getReg]; rfl
              s6   := by rw [SymState.toState_getReg]; dsimp only [gsgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; exact hu4_top.1
              s7   := by rw [SymState.toState_getReg]; dsimp only [gsgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; exact hu4_top.2.1 }
          obtain ⟨u6, hstPH, hu6pc, hu6pr, hu6m, hu6buf⟩ := sg_prep_hbuf_spec hc.sg msg u5 hu5pc hu5_env.msgM
          have hu6_env : SgLoopEnv u6 (skSeedOf sk) msg res.1 (rOfAns prfR) 0 0 [] [] :=
            hu5_env.preserve hu6pr (by decide) hu6m (fun r hr => by simp at hr; subst hr; decide)
              (fun r hr => by simp at hr; subst hr; decide) (fun r hr => by simp at hr; subst hr; right; decide)
              (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
          have hloop := sg_trial_loop_spec hc (skSeedOf sk) msg res.1 hu2_l3M (rOfAns prfR) (M_FTS - 1)
            0 0 [] [] u6 (by decide) (by decide) hu6pc hu6_env hu6buf
          have hmf : M_FTS - 1 + 1 = M_FTS := by decide
          rw [hmf] at hloop
          have hrunL := SimRun.steps_then (hst6.trans hstPH) hloop
          have hfin := hrunL.bind
            (ideal₂ := fun opt => pure opt)
            (m₂ := 150005)
            (P₂ := fun _ opt _ t opt' c4 =>
              opt' = opt ∧ c4.steps ≤ 150005 ∧ c4.cycles ≤ 200005 ∧
              fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
              match opt with
              | none => t.getReg .x10 = 1#64
              | some ps => t.getReg .x10 = 0#64 ∧
                  (Encodable ps → readOutput sub.sizes sub.layout .sign t = encodeSig ps))
            (fun u7 opt _ hPu7 _ => by
              obtain ⟨_, ⟨_, _, hpost⟩, _, rfl⟩ := hPu7
              cases opt with
              | none =>
                have hstF := symRun_reloc gsgFailSym gsgIndepFail (sgSub hc.sg 175 2 (by decide) (by decide)) u7 (by rw [hpost]; decide) (by trivial)
                set t := gsgFailSym.res.st.toState u7 (gsgFailSym.res.pc.eval u7 + ((0x1000#64 + BitVec.ofNat 64 (4 * 175)) - 0x1000#64))
                have htpc : t.pc = 0x12c4#64 := by rw [SymState.toState_pc]; dsimp only [gsgFailSym.res, E.eval]; decide
                have hft : fetch image t = some (.base .ECALL) := by
                  rw [sgFetch hc.sg 177 0x00000073#32 (by decide) (by decide) rfl t (by rw [htpc]; decide), decode_ecall]
                refine (SimRun.of_steps_val none hstF).conseq (by dsimp only [gsgFailSym.res]; decide) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                exact ⟨rfl, by dsimp only [gsgFailSym.res]; decide, by dsimp only [gsgFailSym.res]; decide, hft,
                  by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl⟩
              | some ps =>
                obtain ⟨hu7pc, hu7sp, hu7ro, hu7pm⟩ := hpost
                have hfPS : fetch image u7 = some (.base (.JAL .x1 packImm)) := by
                  unfold fetch at hjalPs ⊢; rw [hu7pc]; exact hjalPs
                have hjalPS := Steps.of_jal_ra hfPS
                set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 packImm)
                have hu8m : ∀ a, u8.getMem a = u7.getMem a := fun a => by dsimp only [u8]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
                have hu8r : RegsPreserved [.x1] u7 u8 := fun r hr => by
                  dsimp only [u8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
                obtain ⟨stP, cycP, u9, hstP, hstPLe, hcycPLe, hu9pc, _, hu9buf⟩ :=
                  hpsC ps u8
                    (by dsimp only [u8, MachineState.setPC]; rw [hu7pc]; exact hpsPc)
                    ((hu8r .x2 (by simp)).trans hu7sp)
                    (hu7ro.of_memEqOutside (ranges := []) (fun a _ => hu8m a) (by simp))
                    (hu7pm.of_memEqOutside (rs := []) (fun a _ => hu8m a) (by simp) (by simp) (by simp) (by simp))
                have hu9pc' : u9.pc = 0x12cc#64 := by
                  rw [hu9pc]; dsimp only [u8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu7pc]; decide
                have hsubS : CodeAt image 0x12cc#64 gsgSuccBlk := by
                  have h := CodeAt.sub htail3 0 2 (by decide)
                  have htake : (CODE_sg_start_tail3.drop 0).take 2 = gsgSuccBlk := by decide
                  simpa only [htake, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] using h
                have hstS := symRun_reloc gsgSuccSym gsgIndepSucc hsubS u9 hu9pc' (by trivial)
                set t := gsgSuccSym.res.st.toState u9 (gsgSuccSym.res.pc.eval u9 + (0x12cc#64 - 0x1000#64))
                have htpc : t.pc = 0x12d4#64 := by rw [SymState.toState_pc]; dsimp only [gsgSuccSym.res, E.eval]; decide
                have htm : ∀ a, t.getMem a = u9.getMem a := SymState.memEq_of_nil gsgMemSucc u9 _
                have hft : fetch image t = some (.base .ECALL) := by
                  have hw2 : CODE_sg_start_tail3[2]? = some 0x00000073#32 := by decide
                  rw [CodeAt.fetch_at htail3 2 0x00000073#32 hw2 t (by rw [htpc]; decide), decode_ecall]
                have htbuf : Encodable ps → readOutput sub.sizes sub.layout .sign t = encodeSig ps := fun henc => by
                  have hrb : readBuffer t 0x50 2824 = readBuffer u9 0x50 2824 := by
                    unfold readBuffer; apply congrArg (BitVec.ofNat _)
                    apply Finset.sum_congr rfl; intro i _
                    unfold MachineState.getByte; rw [htm]
                  exact hrb.trans (hu9buf henc)
                refine (SimRun.of_steps_val (some ps) ((hjalPS.trans hstP).trans hstS)).conseq
                  (by dsimp only [gsgSuccSym.res]; omega) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                exact ⟨rfl, by dsimp only [gsgSuccSym.res]; omega, by dsimp only [gsgSuccSym.res]; omega, hft,
                  by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl, htbuf⟩)
          rw [bind_pure] at hfin
          exact hfin.conseq (by dsimp only [gsgSet6Sym.res]; omega) (by
            rintro t opt c3 ⟨_, _, _, _, ⟨_, ⟨hstL, hcycL, _⟩, _, rfl⟩, _, ⟨rfl, hst4, hcyc4, hft, ht5, hres⟩, _, rfl⟩ _
            exact ⟨by dsimp only [ExecCost.add, gsgSet6Sym.res]; omega,
              by dsimp only [ExecCost.add, gsgSet6Sym.res]; omega, hft, ht5, hres⟩))
      have hleRest : stM + 1 + (24 + SG_LOOP_MAX_STEPS M_FTS 0 + 150005) ≤ GSG_REST_STEPS := by
        unfold GSG_REST_STEPS; generalize SG_LOOP_MAX_STEPS M_FTS 0 = L; clear *- hstMLe; omega
      exact hbindP.conseq hleRest (by
        rintro t opt c2 ⟨_, _, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨hst3, hcyc3, hft, ht5, hres⟩, _, rfl⟩ _
        exact ⟨by dsimp only [ExecCost.add]; unfold GSG_REST_STEPS; generalize SG_LOOP_MAX_STEPS M_FTS 0 = L at hst3 ⊢; clear *- hstMLe hst3; omega,
          by dsimp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; unfold GSG_REST_CYCLES; rw [hblksP]; generalize SG_LOOP_MAX_CYCLES M_FTS 0 = L at hcyc3 ⊢; clear *- hcycMLe hcyc3; omega,
          hft, ht5, hres⟩))
  have htotSteps : 1 + (UNPACK_STEPS + 1) + 1 + BL3_MAX_STEPS + GSG_REST_STEPS + 1 ≤ CYCLE_LIMIT := by
    unfold GSG_REST_STEPS BL3_MAX_STEPS BL3_LEAF_STEPS SG_LOOP_MAX_STEPS M_FTS CYCLE_LIMIT UNPACK_STEPS
    omega
  have htotCycles : 1 + (UNPACK_CYCLES + 1) + 1 + BL3_MAX_CYCLES + GSG_REST_CYCLES + 1 < CYCLE_LIMIT := by
    unfold GSG_REST_CYCLES BL3_MAX_CYCLES BL3_LEAF_CYCLES SG_LOOP_MAX_CYCLES ORACLE_QUERY_RISCV_CYCLES M_FTS CYCLE_LIMIT UNPACK_CYCLES
    omega
  exact hrunAll.halt htotSteps (by
    rintro t opt c ⟨_, _, _, _, ⟨_, ⟨_, _, _, _, _, _, hcyc1, _, _⟩, _, rfl⟩, _,
      ⟨_, hcyc2, hft, ht5, hres⟩, _, rfl⟩ _
    refine ⟨hft, ht5, ?_, rfl, ?_⟩
    · dsimp only [ExecCost.add] at *; omega
    · cases opt with
      | none => simp [hres]
      | some ps => simp [hres.1]; exact hres.2)

theorem golfSign_execSim_of (imgs : Program → Image)
    (hdata : (imgs .sign).data = rodataPack)
    (roUnpBase : Word) (roUnpImm : BitVec 21)
    (hjalRo : fetch (imgs .sign) { initialMachine with pc := 0x1000#64 } =
      some (.base (.JAL .x1 roUnpImm)))
    (hroPc : 0x1000#64 + signExtend21 roUnpImm = roUnpBase)
    (hcodeRo : CodeAt (imgs .sign) roUnpBase CODE_rodata_unpack_sub)
    (packBase : Word) (packImm : BitVec 21)
    (hjalPs : fetch (imgs .sign) { initialMachine with pc := 0x12c8#64 } =
      some (.base (.JAL .x1 packImm)))
    (hpsPc : 0x12c8#64 + signExtend21 packImm = packBase)
    (htail3 : CodeAt (imgs .sign) 0x12cc#64 CODE_sg_start_tail3)
    (hc : SignCode (imgs .sign))
    (hpsC : PackSigContract (imgs .sign) packBase)
    (sk : SecretKey) (msg : Message) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    ExecSim
      (fun e opt blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        match opt with
        | none => e.exit = .failure
        | some sig => e.exit = .success ∧
            readOutput sub.sizes sub.layout .sign e.state = sig)
      (Riscv.execute (imgs .sign) CYCLE_LIMIT (initialState sub .sign (sk, msg)))
      (signIdeal sk msg) := by
  intro sub
  have h1 := SgIdealInv.ExecSim.with_idealInv
    (golfSign_execSim_parsed_of imgs hdata roUnpBase roUnpImm hjalRo hroPc hcodeRo
      packBase packImm hjalPs hpsPc htail3 hc hpsC sk msg)
    (idealInv_signIdealParsed sk msg)
  have h2 : ExecSim
      (fun e opt blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        match Option.map encodeSig opt with
        | none => e.exit = .failure
        | some sig => e.exit = .success ∧
            readOutput sub.sizes sub.layout .sign e.state = sig)
      (Riscv.execute (imgs .sign) CYCLE_LIMIT (initialState sub .sign (sk, msg)))
      (signIdealParsed sk msg) :=
    h1.conseq fun e opt blks calls ⟨⟨hcyc, hblks, hmatch⟩, hinv⟩ => by
      refine ⟨hcyc, hblks, ?_⟩
      cases opt with
      | none => exact hmatch
      | some ps => exact ⟨hmatch.1, hmatch.2 (hinv ps rfl)⟩
  rw [← signIdeal_eq_map_parsed sk msg]
  exact execSim_map_right (Option.map encodeSig) h2

end ShrincsGolfCandidate.M167_2832.Machine.GolfSignCore
