import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers

/-!
# `M167_2832` HT WOTS+C Chains & Leaf Hash Proof (`VfHtVerifyChains.lean`)

Proves lockstep `SimRun` refinement for `[104..174]` of `CODE_ht_verify`:
1. `hv_zbuf` (`[104..110]`): zeroing the 384-byte `ADDR_WBUF` via `MemPreds.zeroLoop_spec`.
2. `hv_chain_loop` (`[111..154]`): reconstructing all `htL ly` WOTS+C chain endpoints via
   `runChain_spec` + `MemPreds.hiMaskOf_or_append`, matching `Scheme.htVerifyChainsM`.
3. `wireWotsLeaf` 6-block ECALL + `hout_nodem` (`[155..174]`), leaving `merkleNodeOf leafRaw`
   in `(s4, s5, s6)` and advancing to `[175]`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyChains

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open scoped BigOperators
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks for `[104..174]` -/

private def hvZInit : List (BitVec 32) := sliceCode CODE_ht_verify 104 4
shrincs_block hvSymZInit := symRun {} hvZInit 0x1000#64 8
private theorem hvIndepZInit : allPcIndep hvZInit = true := rfl
private theorem hvMemZInit   : hvSymZInit.res.st.mem = [] := rfl
private theorem hvPresZInit  : regFilePreserved [.x5, .x6] hvSymZInit.res.st.regs = true := rfl

private def hvChInit : List (BitVec 32) := sliceCode CODE_ht_verify 111 9
shrincs_block hvSymChInit := symRun {} hvChInit 0x1000#64 16
private theorem hvIndepChInit : allPcIndep hvChInit = true := rfl
private theorem hvMemChInit   : hvSymChInit.res.st.mem = [] := rfl
private theorem hvPresChInit  :
    regFilePreserved [.x5, .x20, .x21, .x22, .x23, .x24, .x25] hvSymChInit.res.st.regs = true := rfl

private theorem hv_insn_120 : CODE_ht_verify[120]? = some 0x690000ef#32 := by decide
private theorem hv_dec_120  : decodeInstruction 0x690000ef#32 = some (.base (.JAL .x1 0x690#21)) := rfl

private def hvChNops : List (BitVec 32) := sliceCode CODE_ht_verify 121 4
shrincs_block hvSymChNops := symRun {} hvChNops 0x1000#64 8
private theorem hvIndepChNops : allPcIndep hvChNops = true := rfl
private theorem hvMemChNops   : hvSymChNops.res.st.mem = [] := rfl
private theorem hvPresChNops  : regFilePreserved [] hvSymChNops.res.st.regs = true := rfl

private def slB0  : List (BitVec 32) := sliceCode CODE_ht_vf_slot_c2_VF 0 1
shrincs_block slSymB0  := symRun {} slB0 0x1000#64 4
private def slHit0 : List (BitVec 32) := sliceCode CODE_ht_vf_slot_c2_VF 1 2
shrincs_block slSymHit0 := symRun {} slHit0 0x1000#64 6
private def slChk1 : List (BitVec 32) := sliceCode CODE_ht_vf_slot_c2_VF 4 4
shrincs_block slSymChk1 := symRun {} slChk1 0x1000#64 8
private def slHit1 : List (BitVec 32) := sliceCode CODE_ht_vf_slot_c2_VF 8 2
shrincs_block slSymHit1 := symRun {} slHit1 0x1000#64 6
private def slReg  : List (BitVec 32) := sliceCode CODE_ht_vf_slot_c2_VF 11 2
shrincs_block slSymReg  := symRun {} slReg 0x1000#64 6

private theorem slIndepB0   : allPcIndep slB0 = true := rfl
private theorem slMemB0     : slSymB0.res.st.mem = [] := rfl
private theorem slPresB0    : regFilePreserved [] slSymB0.res.st.regs = true := rfl
private theorem slIndepHit0 : allPcIndep slHit0 = true := rfl
private theorem slMemHit0   : slSymHit0.res.st.mem = [] := rfl
private theorem slPresHit0  : regFilePreserved [.x5] slSymHit0.res.st.regs = true := rfl
private theorem slIndepChk1 : allPcIndep slChk1 = true := rfl
private theorem slMemChk1   : slSymChk1.res.st.mem = [] := rfl
private theorem slPresChk1  : regFilePreserved [.x5, .x6] slSymChk1.res.st.regs = true := rfl
private theorem slIndepHit1 : allPcIndep slHit1 = true := rfl
private theorem slMemHit1   : slSymHit1.res.st.mem = [] := rfl
private theorem slPresHit1  : regFilePreserved [.x5] slSymHit1.res.st.regs = true := rfl
private theorem slIndepReg  : allPcIndep slReg = true := rfl
private theorem slMemReg    : slSymReg.res.st.mem = [] := rfl
private theorem slPresReg   : regFilePreserved [.x5, .x23] slSymReg.res.st.regs = true := rfl

private theorem ht_vf_slot_c2_spec {image : Image} {sbase : Word}
    (hslot : CodeAt image sbase CODE_ht_vf_slot_c2_VF)
    (ly c s1i0 s1i1 off : Nat) (hly : ly < 4) (hc : c < 22)
    (hs1i0 : s1i0 < 22) (hs1i1 : s1i1 < 22) (hoff : 9 + off ≤ 134)
    (s : MachineState) (hpc : s.pc = sbase)
    (hx8  : s.getReg .x8  = BitVec.ofNat 64 ly)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 s1i0)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (9 + off))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 c)
    (hm184 : s.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 s1i1) :
    let slotIdx := if c = s1i0 then 1 + 2 * ly else if c = s1i1 then 2 + 2 * ly else 9 + off
    let off'    := if c = s1i0 then off else if c = s1i1 then off else off + 1
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 8 ∧ cyc ≤ 8 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x5 = BitVec.ofNat 64 slotIdx ∧
      t.getReg .x23 = BitVec.ofNat 64 (9 + off') ∧
      RegsPreserved [.x5, .x6, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro slotIdx off'
  have hsub0 : CodeAt image (sbase + BitVec.ofNat 64 (4 * 0)) slB0 := by
    simpa [slB0, sliceCode] using CodeAt.sub hslot 0 1 (by decide)
  have hst0 := symRun_reloc slSymB0 slIndepB0 hsub0 s (by rw [hpc]; simp)
    (by simp [Result.obligs, slSymB0.res, Oblig.all])
  set u0 := slSymB0.res.st.toState s _ with hu0
  have hreg0 : ∀ r, u0.getReg r = s.getReg r := fun r => SymState.regsPreserved slPresB0 s _ r (by simp)
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil slMemB0 s _
  have hsh1 : (BitVec.ofNat 64 ly <<< 1) = BitVec.ofNat 64 (2 * ly) := by
    rw [bv_shl_ofNat_eq ly 1 (by decide) (by omega)]; congr 1; omega
  by_cases h0 : c = s1i0
  · have hu0pc : u0.pc = sbase + BitVec.ofNat 64 (4 * 1) := by
      simp only [hu0, SymState.toState_pc, slSymB0.res, E.eval, CmpOp.eval, bne,
        hx25, hx22, h0, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off sbase _ _ _ rfl
    have hsubH0 : CodeAt image (sbase + BitVec.ofNat 64 (4 * 1)) slHit0 := by
      simpa [slHit0, sliceCode] using CodeAt.sub hslot 1 2 (by decide)
    have hstH0 := symRun_reloc slSymHit0 slIndepHit0 hsubH0 u0 hu0pc
      (by simp [Result.obligs, slSymHit0.res, Oblig.all])
    set u1 := slSymHit0.res.st.toState u0 _ with hu1
    have hu1pc : u1.pc = sbase + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu1, SymState.toState_pc, slSymHit0.res, E.eval]; exact bv_reloc_off sbase _ _ _ rfl
    have hret := Steps.of_ret hslot 3 rfl u1 hu1pc
    have hregH0 : RegsPreserved [.x5] u0 u1 := SymState.regsPreserved slPresHit0 u0 _
    refine ⟨_, _, _, by decide, by decide, (hst0.trans hstH0).trans hret,
      by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hregH0 .x1 (by decide), hreg0],
      by change u1.getReg .x5 = _; simp only [hu1, SymState.toState_getReg, slSymHit0.res, RegFile.get, E.eval, BinOp.eval,
           hreg0, hx8, show (1#64 : Word).toNat % 64 = 1 from rfl, hsh1, slotIdx, h0, ↓reduceIte]
         rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega,
      by change u1.getReg .x23 = _; rw [hregH0 .x23 (by decide), hreg0, hx23]; simp only [off', h0, ↓reduceIte],
      fun r hr => by change u1.getReg r = _; rw [hregH0 r (by intro h; apply hr; simp at h ⊢; exact Or.inl h), hreg0],
      fun a => by change u1.getMem a = _; rw [SymState.memEq_of_nil slMemHit0, hmem0]⟩
  · have hne0 : (BitVec.ofNat 64 c == BitVec.ofNat 64 s1i0) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hu0pc : u0.pc = sbase + BitVec.ofNat 64 (4 * 4) := by
      simp only [hu0, SymState.toState_pc, slSymB0.res, E.eval, CmpOp.eval, bne,
        hx25, hx22, hne0, Bool.not_false, ↓reduceIte]
      exact bv_reloc_off sbase _ _ _ rfl
    have hsubC1 : CodeAt image (sbase + BitVec.ofNat 64 (4 * 4)) slChk1 := by
      simpa [slChk1, sliceCode] using CodeAt.sub hslot 4 4 (by decide)
    have hstC1 := symRun_reloc slSymChk1 slIndepChk1 hsubC1 u0 hu0pc
      (by simp only [Result.obligs, slSymChk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
    set u1 := slSymChk1.res.st.toState u0 _ with hu1
    have hregC1 : RegsPreserved [.x5, .x6] u0 u1 := SymState.regsPreserved slPresChk1 u0 _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil slMemChk1, hmem0]
    have hu0m184 : u0.getMem (4888#64 : Word) = BitVec.ofNat 64 s1i1 := by
      rw [hmem0, show (4888#64 : Word) = ADDR_WOTS_DIGS + 184#64 from rfl, hm184]
    by_cases h1 : c = s1i1
    · have hu1pc : u1.pc = sbase + BitVec.ofNat 64 (4 * 8) := by
        simp only [hu1, SymState.toState_pc, slSymChk1.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval, bne,
          hreg0, hx25, show (4704#64 : Word) + 184#64 = 4888#64 from rfl, hu0m184, h1,
          beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off sbase _ _ _ rfl
      have hsubH1 : CodeAt image (sbase + BitVec.ofNat 64 (4 * 8)) slHit1 := by
        simpa [slHit1, sliceCode] using CodeAt.sub hslot 8 2 (by decide)
      have hstH1 := symRun_reloc slSymHit1 slIndepHit1 hsubH1 u1 hu1pc
        (by simp [Result.obligs, slSymHit1.res, Oblig.all])
      set u2 := slSymHit1.res.st.toState u1 _ with hu2
      have hu2pc : u2.pc = sbase + BitVec.ofNat 64 (4 * 10) := by
        simp only [hu2, SymState.toState_pc, slSymHit1.res, E.eval]; exact bv_reloc_off sbase _ _ _ rfl
      have hret := Steps.of_ret hslot 10 rfl u2 hu2pc
      have hregH1 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved slPresHit1 u1 _
      refine ⟨_, _, _, by decide, by decide, ((hst0.trans hstC1).trans hstH1).trans hret,
        by change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregH1 .x1 (by decide), hregC1 .x1 (by decide), hreg0],
        by change u2.getReg .x5 = _; dsimp only [slotIdx]; rw [if_neg h0, if_pos h1]
           simp only [hu2, SymState.toState_getReg, slSymHit1.res, RegFile.get, E.eval, BinOp.eval,
             hregC1 .x8 (by decide), hreg0, hx8, show (1#64 : Word).toNat % 64 = 1 from rfl, hsh1]
           rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add]; congr 1; omega,
        by change u2.getReg .x23 = _; dsimp only [off']; rw [if_neg h0, if_pos h1]
           rw [hregH1 .x23 (by decide), hregC1 .x23 (by decide), hreg0, hx23],
        fun r hr => by
          change u2.getReg r = _
          rw [hregH1 r (by intro h; apply hr; simp at h ⊢; exact Or.inl h),
              hregC1 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> simp), hreg0],
        fun a => by change u2.getMem a = _; rw [SymState.memEq_of_nil slMemHit1, hmem1]⟩
    · have hne1 : (BitVec.ofNat 64 c == BitVec.ofNat 64 s1i1) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have hu1pc : u1.pc = sbase + BitVec.ofNat 64 (4 * 11) := by
        simp only [hu1, SymState.toState_pc, slSymChk1.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval, bne,
          hreg0, hx25, show (4704#64 : Word) + 184#64 = 4888#64 from rfl, hu0m184, hne1,
          Bool.not_false, ↓reduceIte]
        exact bv_reloc_off sbase _ _ _ rfl
      have hsubRg : CodeAt image (sbase + BitVec.ofNat 64 (4 * 11)) slReg := by
        simpa [slReg, sliceCode] using CodeAt.sub hslot 11 2 (by decide)
      have hstRg := symRun_reloc slSymReg slIndepReg hsubRg u1 hu1pc
        (by simp [Result.obligs, slSymReg.res, Oblig.all])
      set u2 := slSymReg.res.st.toState u1 _ with hu2
      have hu2pc : u2.pc = sbase + BitVec.ofNat 64 (4 * 13) := by
        simp only [hu2, SymState.toState_pc, slSymReg.res, E.eval]; exact bv_reloc_off sbase _ _ _ rfl
      have hret := Steps.of_ret hslot 13 rfl u2 hu2pc
      have hregRg : RegsPreserved [.x5, .x23] u1 u2 := SymState.regsPreserved slPresReg u1 _
      refine ⟨_, _, _, by decide, by decide, ((hst0.trans hstC1).trans hstRg).trans hret,
        by change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregRg .x1 (by decide), hregC1 .x1 (by decide), hreg0],
        by change u2.getReg .x5 = _; simp only [hu2, SymState.toState_getReg, slSymReg.res, RegFile.get, E.eval, BinOp.eval,
             hregC1 .x23 (by decide), hreg0, hx23, BitVec.add_zero, slotIdx, h0, h1, ↓reduceIte],
        by change u2.getReg .x23 = _; dsimp only [off']; rw [if_neg h0, if_neg h1]
           simp only [hu2, SymState.toState_getReg, slSymReg.res, RegFile.get, E.eval, BinOp.eval,
             hregC1 .x23 (by decide), hreg0, hx23]
           rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1,
        fun r hr => by
          change u2.getReg r = _
          rw [hregRg r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> simp),
              hregC1 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> simp), hreg0],
        fun a => by change u2.getMem a = _; rw [SymState.memEq_of_nil slMemReg, hmem1]⟩

private def hvChLoad : List (BitVec 32) := sliceCode CODE_ht_verify 125 19
shrincs_block hvSymChLoad := symRun {} hvChLoad 0x1000#64 26
private theorem hvIndepChLoad : allPcIndep hvChLoad = true := rfl
private theorem hvMemChLoad   : hvSymChLoad.res.st.mem = [] := rfl
private theorem hvPresChLoad  :
    regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] hvSymChLoad.res.st.regs = true := rfl

private def hvChPost : List (BitVec 32) := sliceCode CODE_ht_verify 145 10
shrincs_block hvSymChPost := symRun {} hvChPost 0x1000#64 16
private theorem hvIndepChPost : allPcIndep hvChPost = true := rfl
private theorem hvPresChPost  : regFilePreserved [.x5, .x6, .x24, .x25] hvSymChPost.res.st.regs = true := rfl

private def hvLeafPre : List (BitVec 32) := sliceCode CODE_ht_verify 155 15
shrincs_block hvSymLeafPre := symRun {} hvLeafPre 0x1000#64 22
private theorem hvIndepLeafPre : allPcIndep hvLeafPre = true := rfl
private theorem hvPresLeafPre  :
    regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] hvSymLeafPre.res.st.regs = true := rfl

private def hvLeafPost : List (BitVec 32) := sliceCode CODE_ht_verify 172 3
shrincs_block hvSymLeafPost := symRun {} hvLeafPost 0x1000#64 8
private theorem hvIndepLeafPost : allPcIndep hvLeafPost = true := rfl
private theorem hvMemLeafPost   : hvSymLeafPost.res.st.mem = [] := rfl
private theorem hvPresLeafPost  : regFilePreserved [.x20, .x21, .x22] hvSymLeafPost.res.st.regs = true := rfl

def hvChainsClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x20, .x21, .x22, .x23, .x24, .x25, .x28, .x29, .x30, .x31]

private def hvChIterClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x23, .x24, .x25, .x28, .x29, .x30, .x31]

/-! ### Single Chain Iteration (`[120..154]`) -/

private theorem hv_chain_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hrc : CodeAt image (base - 0x1250#64) CODE_run_chain)
    (hslot : CodeAt image (base + 0x870#64) CODE_ht_vf_slot_c2_VF)
    (ly tree lf s1i0 s1i1 c off : Nat) (wdigs : WotsDigits) (p : ParsedSig) (endsAcc : List Node)
    (hly : ly < 4) (hlf : lf < 4096) (hc : c < htL ly)
    (hlen : endsAcc.length = c) (hv : wotsValid ly wdigs)
    (hoff : c ≠ s1i0 → c ≠ s1i1 → off < N_CHAINS)
    (s : MachineState) (hsig : SigInMem s p) (hwd : WotsDigsInMem s wdigs (htL ly))
    (hs1i1Mem : s.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 s1i1)
    (hbuf : WotsEndsInBuf s endsAcc)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 120))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 lf)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (htL ly))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (htW ly - 1))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 s1i0)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (9 + off))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsAcc))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 c)
    (hs1i0 : s1i0 < 22) (hs1i1 : s1i1 < 22) (hoff_bd : 9 + off ≤ 134) :
    let mid := if c = s1i0 then p.step1 ⟨1 + 2 * ly, by unfold N_STEP1; omega⟩
               else if c = s1i1 then p.step1 ⟨2 + 2 * ly, by unfold N_STEP1; omega⟩
               else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0
    let off' := if c = s1i0 then off else if c = s1i1 then off else off + 1
    let d := wotsNat wdigs c
    let pre := (htW ly - 1) - d
    SimRun image s (htChainM ly tree lf c pre d mid) (69 + 19 * d)
      (fun t e c1 =>
        t.pc = (if c + 1 < htL ly then base + BitVec.ofNat 64 (4 * 120) else base + BitVec.ofNat 64 (4 * 155)) ∧
        t.getReg .x23 = BitVec.ofNat 64 (9 + off') ∧
        t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsAcc ++ [e])) ∧
        t.getReg .x25 = BitVec.ofNat 64 (c + 1) ∧
        WotsEndsInBuf t (endsAcc ++ [e]) ∧
        RegsPreserved hvChIterClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
        c1.steps ≤ 69 + 19 * d ∧
        c1.cycles ≤ 69 + 151 * d ∧
        c1.blocks = d ∧ c1.calls = d) := by
  intro mid off' d pre
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hW64 : htW ly ≤ 66 := (by rcases ly with _ | _ | _ | _ | k <;> simp [htW] at hly ⊢)
  have hW2 : 2 ≤ htW ly := htW_ge_2 ly
  have hd_lt : d < htW ly := wotsValid_digit_lt hv hc
  have hsubNops : CodeAt image (base + BitVec.ofNat 64 (4 * 121)) hvChNops := by
    simpa [hvChNops, sliceCode] using CodeAt.sub hcode 121 4 (by decide)
  have hsubLoad : CodeAt image (base + BitVec.ofNat 64 (4 * 125)) hvChLoad := by
    simpa [hvChLoad, sliceCode] using CodeAt.sub hcode 125 19 (by decide)
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 145)) hvChPost := by
    simpa [hvChPost, sliceCode] using CodeAt.sub hcode 145 10 (by decide)
  -- `[120..124]` `jal ra, ht_vf_slot_c2` + 4 NOPs: select `slotIdx` in `x5` and update `x23`
  set slotIdx := if c = s1i0 then 1 + 2 * ly else if c = s1i1 then 2 + 2 * ly else 9 + off
  have hslot_lt : slotIdx < 134 := by
    dsimp only [slotIdx]
    split_ifs with h0 h1
    · omega
    · omega
    · have := hoff h0 h1; unfold N_CHAINS at this; omega
  have hf120 : fetch image s = some (.base (.JAL .x1 0x690#21)) := by
    rw [CodeAt.fetch_at hcode 120 0x690000ef#32 hv_insn_120 s hpc, hv_dec_120]
  have hj120 := Steps.of_jal_ra hf120
  set u0j := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x690#21) with hu0j
  have hu0jpc : u0j.pc = base + 0x870#64 := by
    rw [hu0j]; change s.pc + signExtend21 0x690#21 = _
    rw [hpc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
  have hu0j_ra : u0j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 121) := by
    rw [hu0j, jal_getReg_x1, hpc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 120) + 4#64 = BitVec.ofNat 64 (4 * 121) from rfl]
    exact bv_ret_align hcode 121
  obtain ⟨u0s, stSl, cycSl, hstSlLe, hcycSlLe, hstSl, hu0spc, hu0s_5, hu0s_23, hregSl, hmemSl⟩ :=
    ht_vf_slot_c2_spec hslot ly c s1i0 s1i1 off hly (by omega) hs1i0 hs1i1 hoff_bd u0j hu0jpc
      (by rw [hu0j, jal_getReg_ne _ _ _ (by decide), hx8])
      (by rw [hu0j, jal_getReg_ne _ _ _ (by decide), hx22])
      (by rw [hu0j, jal_getReg_ne _ _ _ (by decide), hx23])
      (by rw [hu0j, jal_getReg_ne _ _ _ (by decide), hx25])
      (by rw [hu0j, jal_getMem, hs1i1Mem])
  rw [hu0j_ra] at hu0spc
  have hstNops := symRun_reloc hvSymChNops hvIndepChNops hsubNops u0s hu0spc
    (by simp [Result.obligs, hvSymChNops.res, Oblig.all])
  set u1 := hvSymChNops.res.st.toState u0s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 125) := by
    simp only [hu1, SymState.toState_pc, hvSymChNops.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregNops : ∀ r, u1.getReg r = u0s.getReg r := fun r => SymState.regsPreserved hvPresChNops u0s _ r (by simp)
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 slotIdx := by rw [hregNops, hu0s_5]
  have hu1_23 : u1.getReg .x23 = BitVec.ofNat 64 (9 + off') := by rw [hregNops, hu0s_23]
  have hreg1 : RegsPreserved [.x1, .x5, .x6, .x23] s u1 := fun r hr => by
    rw [hregNops, hregSl r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> simp)]
    rw [hu0j, jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])]
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by
    rw [SymState.memEq_of_nil hvMemChNops, hmemSl, hu0j, jal_getMem]
  have hstSel := (hj120.trans hstSl).trans hstNops
  have hnaAddr : (8192#64 : Word) + (BitVec.ofNat 64 slotIdx <<< 5) = ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx) := by
    rw [bv_shl_ofNat_eq slotIdx 5 (by decide) (by omega)]
    exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega)
  have hnaAddr' : (BitVec.ofNat 64 slotIdx <<< 5) + (8192#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx) := by
    rw [BitVec.add_comm]; exact hnaAddr
  have hnaAddr8 : (BitVec.ofNat 64 slotIdx <<< 5) + (8200#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx) + 8#64 := by
    rw [show (8200#64 : Word) = 8192#64 + 8#64 from rfl, ← BitVec.add_assoc, hnaAddr']
  have hnaAddr16 : (BitVec.ofNat 64 slotIdx <<< 5) + (8208#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx) + 16#64 := by
    rw [show (8208#64 : Word) = 8192#64 + 16#64 from rfl, ← BitVec.add_assoc, hnaAddr']
  have hna_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx)).toNat = 0x2000 + 32 * slotIdx := by
    rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hna_v0 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hna_toNat]; unfold MEMORY_BYTES; omega) (by rw [hna_toNat]; omega)
  have hna_v8 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx) + 8#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, hna_toNat, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES; omega)
      (by rw [BitVec.toNat_add, hna_toNat, show (8#64 : Word).toNat = 8 from rfl]; omega)
  have hna_v16 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx) + 16#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, hna_toNat, show (16#64 : Word).toNat = 16 from rfl]; unfold MEMORY_BYTES; omega)
      (by rw [BitVec.toNat_add, hna_toNat, show (16#64 : Word).toNat = 16 from rfl]; omega)
  have hdigAddr : (4704#64 : Word) + (BitVec.ofNat 64 c <<< 3) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
    rw [bv_shl_ofNat_eq c 3 (by decide) (by omega)]
    exact congrArg (ADDR_WOTS_DIGS + BitVec.ofNat 64 ·) (by omega)
  have hdigAddr' : (BitVec.ofNat 64 c <<< 3) + (4704#64 : Word) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
    rw [BitVec.add_comm]; exact hdigAddr
  have hdig_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
    rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hdig_v : accessValid (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdig_toNat]; omega)
  have hmidNode : NodeAt u1 (ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx)) mid := by
    have hsm : NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx)) mid := by
      by_cases h0 : c = s1i0
      · simp only [slotIdx, mid, h0, ↓reduceIte]; exact hsig.step1 ⟨1 + 2 * ly, by unfold N_STEP1; omega⟩
      · by_cases h1 : c = s1i1
        · dsimp only [slotIdx, mid]; rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]
          exact hsig.step1 ⟨2 + 2 * ly, by unfold N_STEP1; omega⟩
        · have ho : off < N_CHAINS := hoff h0 h1
          dsimp only [slotIdx, mid]; rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1, dif_pos ho]
          exact hsig.chains ⟨off, ho⟩
    exact ⟨(hmem1 _).trans hsm.1, (hmem1 _).trans hsm.2.1, (hmem1 _).trans hsm.2.2⟩
  have hstLoad := symRun_reloc hvSymChLoad hvIndepChLoad hsubLoad u1 hu1pc
    (by simp only [Result.obligs, hvSymChLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_5, hreg1 .x25 (by decide), hx25, show (5#64 : Word).toNat % 64 = 5 from rfl,
          show (3#64 : Word).toNat % 64 = 3 from rfl, hnaAddr, hnaAddr', hnaAddr8, hnaAddr16,
          hdigAddr, hdigAddr', BitVec.add_zero, hna_v0, hna_v8, hna_v16, hdig_v, and_self])
  set u2 := hvSymChLoad.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 144) := by
    simp only [hu2, SymState.toState_pc, hvSymChLoad.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregLoad : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u1 u2 :=
    SymState.regsPreserved hvPresChLoad u1 _
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil hvMemChLoad, hmem1]
  have hf144 : fetch image u2 = some (.base (.JAL .x1 (-5264#21))) := by
    rw [CodeAt.fetch_at hcode 144 0xb71fe0ef#32 hv_insn_144 u2 hu2pc]; rfl
  have hj144 := Steps.of_jal_ra hf144
  set u2j := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 (-5264#21)) with hu2j
  have hu2jpc : u2j.pc = base - 0x1250#64 := by
    rw [hu2j]; change u2.pc + signExtend21 (-5264#21) = _
    rw [hu2pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 144) + signExtend21 (-5264#21) = -0x1250#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu2j_ra : u2j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 145) := by
    rw [hu2j, jal_getReg_x1, hu2pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 144) + 4#64 = BitVec.ofNat 64 (4 * 145) from rfl]
    exact bv_ret_align hcode 145
  have hrcSim := runChain_spec hrc u2j hu2jpc KIND_F_HT ly lf c tree pre d true mid (by omega)
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, hvSymChLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu1_5, show (5#64 : Word).toNat % 64 = 5 from rfl, hnaAddr, hnaAddr', BitVec.add_zero]; exact hmidNode.1)
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, hvSymChLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu1_5, show (5#64 : Word).toNat % 64 = 5 from rfl, hnaAddr8]; exact hmidNode.2.1)
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, hvSymChLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu1_5, show (5#64 : Word).toNat % 64 = 5 from rfl, hnaAddr16]; exact hmidNode.2.2)
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, hvSymChLoad.res, RegFile.get, E.eval, BinOp.eval,
          hreg1 .x8 (by decide), hreg1 .x19 (by decide), hreg1 .x25 (by decide), hx8, hx19, hx25,
          show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
          show (28#64 : Word).toNat % 64 = 28 from rfl]
        exact packHdr0_fHt ly lf c (by omega) hlf (by omega))
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp [hu2, hvSymChLoad.res, RegFile.get, E.eval, hreg1 .x18 (by decide), hx18])
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, hvSymChLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hreg1 .x21 (by decide), hreg1 .x25 (by decide), hx21, hx25,
          show (3#64 : Word).toNat % 64 = 3 from rfl, hdigAddr, hdigAddr', BitVec.add_zero, hmem1, hwd c hc]
        exact bv_sub_ofNat (by omega))
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, hvSymChLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hreg1 .x25 (by decide), hx25, show (3#64 : Word).toNat % 64 = 3 from rfl, hdigAddr, hdigAddr',
          BitVec.add_zero, hmem1, hwd c hc]; rfl)
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]; simp [hu2, hvSymChLoad.res, RegFile.get, E.eval])
  rw [chainIdeal_eq_htChainM] at hrcSim
  have hstPre := hstSel.trans (hstLoad.trans hj144)
  have hstPre_st : 1 + stSl + hvSymChNops.res.steps + (hvSymChLoad.res.steps + 1) ≤ 33 := by
    have h1 : hvSymChNops.res.steps = 4 := rfl
    have h2 : hvSymChLoad.res.steps = 19 := rfl
    omega
  have hstPre_cyc : 1 + cycSl + hvSymChNops.res.cycles + (hvSymChLoad.res.cycles + 1) ≤ 33 := by
    have h1 : hvSymChNops.res.cycles = 4 := rfl
    have h2 : hvSymChLoad.res.cycles = 19 := rfl
    omega
  have hregJ : RegsPreserved [.x1] u2 u2j := fun r hr => by rw [hu2j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  -- `[145..154]` store endpoint into `ADDR_WBUF + 16 + 16*c`, OR hi-bit into `s8`, increment `s9`
  have hwb0 : (5648#64 : Word) + (BitVec.ofNat 64 c <<< 4) = ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * c) := by
    rw [bv_shl_ofNat_eq c 4 (by decide) (by omega), show (5648#64 : Word) = ADDR_WBUF + 16#64 from rfl,
      BitVec.add_assoc ADDR_WBUF, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
    exact congrArg (ADDR_WBUF + BitVec.ofNat 64 ·) (by omega)
  have hwb0' : (BitVec.ofNat 64 c <<< 4) + (5648#64 : Word) = ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * c) := by
    rw [BitVec.add_comm]; exact hwb0
  have hwb8 : (BitVec.ofNat 64 c <<< 4) + (5656#64 : Word) = ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * c) := by
    rw [show (5656#64 : Word) = 5648#64 + 8#64 from rfl, ← BitVec.add_assoc, hwb0',
      BitVec.add_assoc ADDR_WBUF, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg (ADDR_WBUF + BitVec.ofNat 64 ·) (by omega)
  have hwb0_toNat : (ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * c)).toNat = 0x1600 + 16 + 16 * c := by
    rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hwb8_toNat : (ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * c)).toNat = 0x1600 + 24 + 16 * c := by
    rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hwb_v0 : accessValid (ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * c)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hwb0_toNat]; unfold MEMORY_BYTES; omega) (by rw [hwb0_toNat]; omega)
  have hwb_v8 : accessValid (ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * c)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hwb8_toNat]; unfold MEMORY_BYTES; omega) (by rw [hwb8_toNat]; omega)
  have hwb_ne : ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * c) ≠ ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * c) := by
    intro h; have := congrArg BitVec.toNat h; rw [hwb0_toNat, hwb8_toNat] at this; omega
  have hadd1 : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := bv_ofNat_add c 1
  have hult : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL ly)) = decide (c + 1 < htL ly) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  rw [← bind_pure (htChainM ly tree lf c pre d mid)]
  refine SimRun.bind_to (SimRun.steps_then hstPre hrcSim) (k2 := 10) (fun u3 e c1 hP1 _ => by
    obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, hregRC, hmemRC, hst1, hcyc1, hblk1, hcal1⟩, _, hc1_eq⟩ := hP1
    rw [hu2j_ra] at hu3pc
    have hreg_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
        .x23, .x28, .x29, .x30, .x31] s u3 :=
      (((hreg1.mono (by decide)).trans (hregLoad.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregJ.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregRC.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu3_23 : u3.getReg .x23 = BitVec.ofNat 64 (9 + off') := by
      rw [hregRC .x23 (by decide), hu2j, jal_getReg_ne _ _ _ (by decide), hregLoad .x23 (by decide), hu1_23]
    have hmem3_s : MemEqOutside [(0x1000, 0x1060)] s u3 := fun a ha => by
      rw [hmemRC a (by simpa [hashBufRange] using ha), hu2j, jal_getMem, hmem2]
    have hstPost := symRun_reloc hvSymChPost hvIndepChPost hsubPost u3 hu3pc
      (by simp only [Result.obligs, hvSymChPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s3 .x25 (by decide), hx25, show (4#64 : Word).toNat % 64 = 4 from rfl,
            hwb0, hwb0', hwb8, BitVec.add_zero, hwb_v0, hwb_v8, and_self])
    set t := hvSymChPost.res.st.toState u3 _ with ht
    have hregPost : RegsPreserved [.x5, .x6, .x24, .x25] u3 t := SymState.regsPreserved hvPresChPost u3 _
    have hmemPost : MemEqOutside [(0x1600, 0x1780)] u3 t := by
      apply SymState.memEqOutside u3 _
      intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
      simp only [hvSymChPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hreg_s3 .x25 (by decide), hx25,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hwb0, hwb0', hwb8, BitVec.add_zero] at this
        try rw [hwb0_toNat] at this
        try rw [hwb8_toNat] at this
        omega)
    have hbufT : WotsEndsInBuf t (endsAcc ++ [e]) := by
      have hwb_ne_at : ∀ addr : Word, addr ≠ ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * c) →
          addr ≠ ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * c) → t.getMem addr = u3.getMem addr := fun addr h1 h2 => by
        simp only [ht, SymState.toState_getMem, hvSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hreg_s3 .x25 (by decide), hx25, show (4#64 : Word).toNat % 64 = 4 from rfl,
          hwb0, hwb0', hwb8, BitVec.add_zero, beq_iff_eq, h1, h2, h1.symm, h2.symm, ↓reduceIte]
      have ht_c0 : t.getMem (ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * c)) = nodeLo0 e := by
        simp only [ht, SymState.toState_getMem, hvSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hreg_s3 .x25 (by decide), hx25, hu3_10, show (4#64 : Word).toNat % 64 = 4 from rfl,
          hwb0, hwb0', hwb8, BitVec.add_zero, beq_iff_eq, hwb_ne, hwb_ne.symm, ↓reduceIte]
      have ht_c8 : t.getMem (ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * c)) = nodeLo1 e := by
        simp only [ht, SymState.toState_getMem, hvSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hreg_s3 .x25 (by decide), hx25, hu3_11, show (4#64 : Word).toNat % 64 = 4 from rfl,
          hwb0, hwb0', hwb8, BitVec.add_zero, beq_iff_eq, ↓reduceIte]
      refine ⟨fun i hi => ?_, fun j hj1 hj2 => ?_⟩
      · rw [List.length_append, List.length_singleton, hlen] at hi
        by_cases hic : i < c
        · have hget : (endsAcc ++ [e])[i] = endsAcc[i]'(by omega) := List.getElem_append_left (by omega)
          rw [hget]
          have ha0 : (ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * i)).toNat = 0x1600 + 16 + 16 * i := by
            rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          have ha8 : (ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * i)).toNat = 0x1600 + 24 + 16 * i := by
            rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          have hp := hbuf.1 i (by omega)
          exact ⟨by rw [hwb_ne_at _ (fun h => by have := congrArg BitVec.toNat h; rw [ha0, hwb0_toNat] at this; omega)
                        (fun h => by have := congrArg BitVec.toNat h; rw [ha0, hwb8_toNat] at this; omega),
                        hmem3_s _ (by intro r hr; simp at hr; subst hr; rw [ha0]; omega)]; exact hp.1,
                 by rw [hwb_ne_at _ (fun h => by have := congrArg BitVec.toNat h; rw [ha8, hwb0_toNat] at this; omega)
                        (fun h => by have := congrArg BitVec.toNat h; rw [ha8, hwb8_toNat] at this; omega),
                        hmem3_s _ (by intro r hr; simp at hr; subst hr; rw [ha8]; omega)]; exact hp.2⟩
        · have hEq : i = c := by omega
          subst hEq
          have hget : (endsAcc ++ [e])[i] = e := by simp [List.getElem_append_right, hlen]
          rw [hget]; exact ⟨ht_c0, ht_c8⟩
      · rw [List.length_append, List.length_singleton, hlen] at hj1
        have ha : (ADDR_WBUF + BitVec.ofNat 64 (8 * j)).toNat = 0x1600 + 8 * j := by
          rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [hwb_ne_at _ (fun h => by have := congrArg BitVec.toNat h; rw [ha, hwb0_toNat] at this; omega)
            (fun h => by have := congrArg BitVec.toNat h; rw [ha, hwb8_toNat] at this; omega),
            hmem3_s _ (by intro r hr; simp at hr; subst hr; rw [ha]; omega)]
        exact hbuf.2 j (by omega) hj2
    refine (SimRun.of_steps_val e (Steps.of_eq hstPost (show hvSymChPost.res.steps = 10 from rfl) (show hvSymChPost.res.cycles = 10 from rfl))).conseq le_rfl ?_
    rintro t' e' c2 ⟨rfl, rfl, rfl⟩ _
    have hregAll : RegsPreserved hvChIterClob s t :=
      (hreg_s3.mono (by decide)).trans (hregPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
    refine ⟨?_,
      by rw [hregPost .x23 (by decide), hu3_23],
      by simp only [ht, SymState.toState_getReg, hvSymChPost.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s3 .x24 (by decide), hreg_s3 .x25 (by decide), hx24, hx25, hu3_12,
           bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 64)]
         simpa only [hlen] using hiMaskOf_or_append endsAcc e' (by omega),
      by simp only [ht, SymState.toState_getReg, hvSymChPost.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s3 .x25 (by decide), hx25, hadd1],
      hbufT, hregAll,
      fun a ha => by
        rw [hmemPost a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp)),
            hmem3_s a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp))],
      by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
      by simp only [hc1_eq, ExecCost.add, ExecCost.zero, ORACLE_QUERY_RISCV_CYCLES] at hcyc1 ⊢; omega,
      by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hblk1]; omega,
      by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hcal1]; omega⟩
    · simp only [ht, SymState.toState_pc, hvSymChPost.res, E.eval, BinOp.eval, CmpOp.eval,
        hreg_s3 .x25 (by decide), hreg_s3 .x20 (by decide), hx25, hx20, hadd1, hult]
      by_cases hn : c + 1 < htL ly
      · simp only [hn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
    (by omega)

/-! ### Full Chain Loop (`[120..154]`) by Induction on `rem` -/

private theorem hv_chain_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hrc : CodeAt image (base - 0x1250#64) CODE_run_chain)
    (hslot : CodeAt image (base + 0x870#64) CODE_ht_vf_slot_c2_VF)
    (ly tree lf s1i0 s1i1 chainOff : Nat) (wdigs : WotsDigits) (p : ParsedSig)
    (hly : ly < 4) (hlf : lf < 4096) (hv : wotsValid ly wdigs)
    (hs1i01 : s1i0 < s1i1) (hs1i1 : s1i1 < htL ly) (hchOff : chainOff = htChainOff ly) :
    ∀ rem c off (endsAcc : List Node),
      c + (rem + 1) = htL ly →
      endsAcc.length = c →
      off = chainOff + (c - (if s1i0 < c then 1 else 0) - (if s1i1 < c then 1 else 0)) →
      ∀ s : MachineState, SigInMem s p → WotsDigsInMem s wdigs (htL ly) →
        s.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 s1i1 →
        WotsEndsInBuf s endsAcc →
        s.pc = base + BitVec.ofNat 64 (4 * 120) →
        s.getReg .x8 = BitVec.ofNat 64 ly →
        s.getReg .x18 = BitVec.ofNat 64 tree →
        s.getReg .x19 = BitVec.ofNat 64 lf →
        s.getReg .x20 = BitVec.ofNat 64 (htL ly) →
        s.getReg .x21 = BitVec.ofNat 64 (htW ly - 1) →
        s.getReg .x22 = BitVec.ofNat 64 s1i0 →
        s.getReg .x23 = BitVec.ofNat 64 (9 + off) →
        s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsAcc) →
        s.getReg .x25 = BitVec.ofNat 64 c →
        let dSum := ∑ j ∈ Finset.range (rem + 1), wotsNat wdigs (c + j)
        SimRun image s
          (htVerifyChainsM ly tree lf s1i0 s1i1 chainOff wdigs p (rem + 1) c off endsAcc.reverse)
          (69 * (rem + 1) + 19 * dSum)
          (fun t ends c1 =>
            t.pc = base + BitVec.ofNat 64 (4 * 155) ∧
            ends.length = htL ly ∧
            t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ends) ∧
            WotsEndsInBuf t ends ∧
            RegsPreserved hvChIterClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
            c1.steps ≤ 69 * (rem + 1) + 19 * dSum ∧
            c1.cycles ≤ 69 * (rem + 1) + 151 * dSum ∧
            c1.blocks = dSum ∧ c1.calls = dSum) := by
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hoff_lt_chains : ∀ c' off', c' < htL ly → c' ≠ s1i0 → c' ≠ s1i1 →
      off' = htChainOff ly + (c' - (if s1i0 < c' then 1 else 0) - (if s1i1 < c' then 1 else 0)) → off' < N_CHAINS := by
    intro c' off' hc' hne0 hne1 ho'
    have hlt_sub : (c' - (if s1i0 < c' then 1 else 0) - (if s1i1 < c' then 1 else 0)) + 2 < htL ly := by
      split_ifs <;> omega
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [htL, htChainOff, N_CHAINS] at hc' hlt_sub ho' ⊢; omega)
  have hoff_bd134 : ∀ c' off', c' < htL ly →
      off' = htChainOff ly + (c' - (if s1i0 < c' then 1 else 0) - (if s1i1 < c' then 1 else 0)) → 9 + off' ≤ 134 := by
    intro c' off' hc' ho'
    have hle_sub : (c' - (if s1i0 < c' then 1 else 0) - (if s1i1 < c' then 1 else 0)) + 2 ≤ htL ly := by
      split_ifs <;> omega
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [htL, htChainOff] at hc' hle_sub ho' ⊢; omega)
  intro rem; induction rem with
  | zero =>
    intro c off endsAcc hcrem hlen hoff_eq s hsig hwd hm184 hbuf hpc hx8 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25
    have hstep := hv_chain_iter_spec hcode hrc hslot ly tree lf s1i0 s1i1 c off wdigs p endsAcc hly hlf (by omega) hlen hv
      (fun hne0 hne1 => hoff_lt_chains c off (by omega) hne0 hne1 (by omega))
      s hsig hwd hm184 hbuf hpc hx8 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 (by omega) (by omega)
      (hoff_bd134 c off (by omega) (by omega))
    have hcomp : htVerifyChainsM ly tree lf s1i0 s1i1 chainOff wdigs p 1 c off endsAcc.reverse =
        (fun e => endsAcc ++ [e]) <$>
          htChainM ly tree lf c ((htW ly - 1) - wotsNat wdigs c) (wotsNat wdigs c)
            (if c = s1i0 then p.step1 ⟨1 + 2 * ly, by unfold N_STEP1; omega⟩
             else if c = s1i1 then p.step1 ⟨2 + 2 * ly, by unfold N_STEP1; omega⟩
             else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0) := by
      unfold htVerifyChainsM
      have hly1 : 1 + 2 * ly < N_STEP1 := by unfold N_STEP1; omega
      have hly2 : 2 + 2 * ly < N_STEP1 := by unfold N_STEP1; omega
      simp only [htVerifyChainsM, hly1, hly2, ↓reduceDIte, map_eq_bind_pure_comp, Function.comp,
        List.reverse_cons, List.reverse_reverse]
      split_ifs <;> rfl
    rw [hcomp, map_eq_bind_pure_comp]
    refine SimRun.bind_to hstep (k2 := 0) (fun t e c1 hP1 _ => by
      obtain ⟨htpc, _, ht24, _, hbufT, hreg, hmem, hst, hcyc, hblk, hcal⟩ := hP1
      rw [if_neg (by omega : ¬(c + 1 < htL ly))] at htpc
      refine (SimRun.of_steps_val (endsAcc ++ [e]) (Steps.refl t)).conseq le_rfl ?_
      rintro t' res c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨htpc, by simp [hlen]; omega, ht24, hbufT, hreg, hmem, ?_, ?_, ?_, ?_⟩
      all_goals (simp only [ExecCost.add, ExecCost.zero, Nat.zero_add, Nat.add_zero, Finset.sum_range_one, Nat.mul_one]; omega))
      (by simp only [Nat.zero_add, Finset.sum_range_one, Nat.add_zero, Nat.mul_one]; omega)
  | succ rem ih =>
    intro c off endsAcc hcrem hlen hoff_eq s hsig hwd hm184 hbuf hpc hx8 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25
    have hstep := hv_chain_iter_spec hcode hrc hslot ly tree lf s1i0 s1i1 c off wdigs p endsAcc hly hlf (by omega) hlen hv
      (fun hne0 hne1 => hoff_lt_chains c off (by omega) hne0 hne1 (by omega))
      s hsig hwd hm184 hbuf hpc hx8 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 (by omega) (by omega)
      (hoff_bd134 c off (by omega) (by omega))
    set off' := if c = s1i0 then off else if c = s1i1 then off else off + 1
    have hcomp : htVerifyChainsM ly tree lf s1i0 s1i1 chainOff wdigs p (rem + 2) c off endsAcc.reverse =
        htChainM ly tree lf c ((htW ly - 1) - wotsNat wdigs c) (wotsNat wdigs c)
          (if c = s1i0 then p.step1 ⟨1 + 2 * ly, by unfold N_STEP1; omega⟩
           else if c = s1i1 then p.step1 ⟨2 + 2 * ly, by unfold N_STEP1; omega⟩
           else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0) >>= fun e =>
          htVerifyChainsM ly tree lf s1i0 s1i1 chainOff wdigs p (rem + 1) (c + 1) off' (endsAcc ++ [e]).reverse := by
      conv_lhs => unfold htVerifyChainsM
      have hly1 : 1 + 2 * ly < N_STEP1 := by unfold N_STEP1; omega
      have hly2 : 2 + 2 * ly < N_STEP1 := by unfold N_STEP1; omega
      simp only [hly1, hly2, ↓reduceDIte, List.reverse_append, List.reverse_singleton, List.singleton_append, off']
      split_ifs <;> rfl
    rw [hcomp]
    set dTail := ∑ j ∈ Finset.range (rem + 1), wotsNat wdigs (c + 1 + j)
    have hdSum := htChains_sum_succ wdigs c (rem + 1)
    refine SimRun.bind_to hstep (k2 := 69 * (rem + 1) + 19 * dTail) (fun u e c1 hP1 _ => by
      obtain ⟨hupc, hu23, hu24, hu25, hbufU, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
      rw [if_pos (by omega : c + 1 < htL ly)] at hupc
      have hsigU : SigInMem u p := hsig.of_memEqOutside hmem1
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
      have hwdU : WotsDigsInMem u wdigs (htL ly) := hwd.of_memEqOutside hmem1 (fun i hi r hr => by
        have ha : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
          rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        simp at hr; rcases hr with rfl | rfl <;> (rw [ha]; omega))
      have hoff'_eq : off' = chainOff + ((c + 1) - (if s1i0 < c + 1 then 1 else 0) - (if s1i1 < c + 1 then 1 else 0)) := by
        dsimp only [off']; rw [hoff_eq]; split_ifs <;> omega
      have hm184U : u.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 s1i1 := by
        rw [hmem1 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide), hm184]
      have htail := ih (c + 1) off' (endsAcc ++ [e]) (by omega) (by simp [hlen]) hoff'_eq u hsigU hwdU hm184U hbufU hupc
        (by rw [hreg1 .x8 (by decide), hx8]) (by rw [hreg1 .x18 (by decide), hx18])
        (by rw [hreg1 .x19 (by decide), hx19]) (by rw [hreg1 .x20 (by decide), hx20])
        (by rw [hreg1 .x21 (by decide), hx21]) (by rw [hreg1 .x22 (by decide), hx22])
        hu23 hu24 hu25
      refine htail.conseq le_rfl ?_
      rintro t ends c2 ⟨htpc, hlenE, ht24, hbufT, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
      refine ⟨htpc, hlenE, ht24, hbufT, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
      all_goals (simp only [ExecCost.add]; clear * - hst1 hst2 hcyc1 hcyc2 hblk1 hblk2 hcal1 hcal2 hdSum; omega))
      (by clear * - hdSum; omega)

/-! ### Combined `[104..174]` Spec (`hv_zbuf` + `hv_chain_loop` + `wireWotsLeaf` + `hout_nodem`) -/

theorem hv_chains_leaf_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hrc : CodeAt image (base - 0x1250#64) CODE_run_chain)
    (hhnm : CodeAt image (base - 0x12d4#64) CODE_hout_nodem)
    (hslot : CodeAt image (base + 0x870#64) CODE_ht_vf_slot_c2_VF)
    (ly tree lf : Nat) (wdigs : WotsDigits) (p : ParsedSig)
    (hly : ly < 4) (hlf : lf < 4096) (hv : wotsValid ly wdigs)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p)
    (hwd : WotsDigsInMem s wdigs (htL ly))
    (hs1iMem : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly wdigs))
    (hs1i1Mem : s.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly wdigs))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 104))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 lf) :
    SimRun image s
      (do let ends ← htVerifyChainsM ly tree lf (step1Idx0 ly wdigs) (step1Idx1 ly wdigs) (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []
          let leafRaw ← hQuery (wireWotsLeaf ly tree lf ends)
          pure (merkleNodeOf leafRaw))
      (190 + 69 * htL ly + 19 * htV ly)
      (fun t leafM c =>
        t.pc = base + BitVec.ofNat 64 (4 * 175) ∧
        t.getReg .x20 = nodeLo0 leafM ∧
        t.getReg .x21 = nodeLo1 leafM ∧
        t.getReg .x22 = BitVec.ofNat 64 (nodeHiBit leafM) ∧
        RegsPreserved hvChainsClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
        c.steps ≤ 190 + 69 * htL ly + 19 * htV ly ∧
        c.cycles ≤ 972 + 69 * htL ly + 151 * htV ly ∧
        c.blocks = htV ly + 6 ∧ c.calls = htV ly + 1) := by
  have hL_pos : 1 ≤ htL ly := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hW64 : htW ly ≤ 66 := (by rcases ly with _ | _ | _ | _ | k <;> simp [htW] at hly ⊢)
  have hW2 : 2 ≤ htW ly := htW_ge_2 ly
  have hs1i01 : step1Idx0 ly wdigs < step1Idx1 ly wdigs := step1Idx0_lt_step1Idx1 ly wdigs
  have hs1i1_lt : step1Idx1 ly wdigs < htL ly := step1Idx1_lt ly wdigs
  -- `[104..107]` hvZInit + `[108..110]` zeroLoop
  have hsubZI : CodeAt image (base + BitVec.ofNat 64 (4 * 104)) hvZInit := by
    simpa [hvZInit, sliceCode] using CodeAt.sub hcode 104 4 (by decide)
  have hstZI := symRun_reloc hvSymZInit hvIndepZInit hsubZI s hpc
    (by simp [Result.obligs, hvSymZInit.res, Oblig.all])
  set u1 := hvSymZInit.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 108) := by
    simp only [hu1, SymState.toState_pc, hvSymZInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregZI : RegsPreserved [.x5, .x6] s u1 := SymState.regsPreserved hvPresZInit s _
  have hmemZI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil hvMemZInit s _
  have hsubZL : CodeAt image (base + BitVec.ofNat 64 (4 * 108)) CODE_zeroLoop := by
    rw [← hv_zloop_eq]; exact CodeAt.sub hcode 108 3 (by decide)
  obtain ⟨u2, hstZL, hu2pc', hregZL, hzBuf, hmemZL⟩ :=
    zeroLoop_spec hsubZL 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide) 47 0x1600
      (by decide) (by decide) (by decide) u1 hu1pc
      (by simp [hu1, hvSymZInit.res, RegFile.get, E.eval])
      (by simp [hu1, hvSymZInit.res, RegFile.get, E.eval])
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 111) := by
    rw [hu2pc', BitVec.add_assoc]; rfl
  have hmem2_s : MemEqOutside [(0x1600, 0x1780)] s u2 := fun a ha => by
    rw [hmemZL a ha, hmemZI]
  have hro2 : RodataAt u2 := hro.of_memEqOutside hmem2_s (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; decide)
  have hmeta := hro2.htMeta ly hly
  have hmeta_v : ∀ off, off % 8 = 0 → off < 128 →
      accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off) 8 = true := fun off h8 hlt => by
    have h1 : DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off =
        DATA_BASE + BitVec.ofNat 64 (128 * ly + off) := by rw [BitVec.add_assoc, bv_ofNat_add]
    have htn : (DATA_BASE + BitVec.ofNat 64 (128 * ly + off)).toNat = 16774592 + (128 * ly + off) := by
      rw [BitVec.toNat_add, show DATA_BASE.toNat = 16774592 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [h1]; exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
  -- `[111..119]` hvChInit
  have hsubCI : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) hvChInit := by
    simpa [hvChInit, sliceCode] using CodeAt.sub hcode 111 9 (by decide)
  have hstCI := symRun_reloc hvSymChInit hvIndepChInit hsubCI u2 hu2pc
    (by simp only [Result.obligs, hvSymChInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregZL .x9 (by decide), hregZI .x9 (by decide), hx9,
          hmeta_v 24 (by decide) (by decide), hmeta_v 32 (by decide) (by decide),
          hmeta_v 112 (by decide) (by decide), show accessValid 4880#64 8 = true by decide, and_self])
  set u3 := hvSymChInit.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 120) := by
    simp only [hu3, SymState.toState_pc, hvSymChInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregCI : RegsPreserved [.x5, .x20, .x21, .x22, .x23, .x24, .x25] u2 u3 :=
    SymState.regsPreserved hvPresChInit u2 _
  have hmemCI : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil hvMemChInit u2 _
  have hmem3_s : MemEqOutside [(0x1600, 0x1780)] s u3 := fun a ha => by rw [hmemCI, hmem2_s a ha]
  have hreg_s3 : RegsPreserved [.x5, .x6, .x20, .x21, .x22, .x23, .x24, .x25] s u3 :=
    ((hregZI.mono (by decide)).trans (hregZL.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregCI.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hsig3 : SigInMem u3 p := hsig.of_memEqOutside hmem3_s
    (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
  have hwd3 : WotsDigsInMem u3 wdigs (htL ly) := hwd.of_memEqOutside hmem3_s (fun i hi r hr => by
    have ha : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    simp at hr; subst hr; rw [ha]; omega)
  have hbuf3 : WotsEndsInBuf u3 [] :=
    wotsEndsInBuf_of_zero fun j hj1 hj2 hj8 => by rw [hmemCI]; exact hzBuf j hj1 hj2 hj8
  have hu3_21 : u3.getReg .x21 = BitVec.ofNat 64 (htW ly - 1) := by
    simp only [hu3, SymState.toState_getReg, hvSymChInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hregZL .x9 (by decide), hregZI .x9 (by decide), hx9, hmeta.2.2.2.2.1,
      show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl]
    rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have hu3_22 : u3.getReg .x22 = BitVec.ofNat 64 (step1Idx0 ly wdigs) := by
    simp only [hu3, SymState.toState_getReg, hvSymChInit.res, RegFile.get, E.eval, Addr.eval]
    rw [show (4880#64 : Word) = ADDR_WOTS_DIGS + 176#64 from rfl, hmem2_s _ (by intro r hr; simp at hr; subst hr; decide), hs1iMem]
  have hu3_23 : u3.getReg .x23 = BitVec.ofNat 64 (9 + htChainOff ly) := by
    simp only [hu3, SymState.toState_getReg, hvSymChInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hregZL .x9 (by decide), hregZI .x9 (by decide), hx9, hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htChainNarrOff_eq ly hly]
  have hm184_3 : u3.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly wdigs) := by
    rw [hmem3_s _ (by intro r hr; simp at hr; subst hr; decide), hs1i1Mem]
  -- `[120..154]` full chain loop
  have hloop := hv_chain_loop_spec hcode hrc hslot ly tree lf (step1Idx0 ly wdigs) (step1Idx1 ly wdigs) (htChainOff ly) wdigs p
    hly hlf hv hs1i01 hs1i1_lt rfl (htL ly - 1) 0 (htChainOff ly) [] (by omega) rfl (by simp) u3 hsig3 hwd3 hm184_3 hbuf3 hu3pc
    (by rw [hreg_s3 .x8 (by decide), hx8]) (by rw [hreg_s3 .x18 (by decide), hx18])
    (by rw [hreg_s3 .x19 (by decide), hx19])
    (by simp only [hu3, SymState.toState_getReg, hvSymChInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregZL .x9 (by decide), hregZI .x9 (by decide), hx9, hmeta.2.2.2.1])
    hu3_21 hu3_22 hu3_23 (by simp [hu3, hvSymChInit.res, RegFile.get, E.eval, hiMaskOf])
    (by simp [hu3, hvSymChInit.res, RegFile.get, E.eval])
  rw [show htL ly - 1 + 1 = htL ly by omega, List.reverse_nil] at hloop
  have hdSum_eq : (∑ j ∈ Finset.range (htL ly), wotsNat wdigs (0 + j)) = htV ly := by
    simpa only [Nat.zero_add] using wotsValid_sum_range hv
  rw [hdSum_eq] at hloop
  have hstPre : Steps image s 157 157 u3 :=
    Steps.of_eq (hstZI.trans (hstZL.trans hstCI)) (by simp [hvSymZInit.res, hvSymChInit.res])
      (by simp [hvSymZInit.res, hvSymChInit.res])
  have hsubLP : CodeAt image (base + BitVec.ofNat 64 (4 * 155)) hvLeafPre := by
    simpa [hvLeafPre, sliceCode] using CodeAt.sub hcode 155 15 (by decide)
  have hsubLPo : CodeAt image (base + BitVec.ofNat 64 (4 * 172)) hvLeafPost := by
    simpa [hvLeafPost, sliceCode] using CodeAt.sub hcode 172 3 (by decide)
  refine SimRun.bind_to (SimRun.steps_then hstPre hloop) (k2 := 33) (fun u4 ends c1 hP1 _ => by
    obtain ⟨c1', ⟨hu4pc, hlenE, hu4_24, hbuf4, hregLoop, hmemLoop, hst1, hcyc1, hblk1, hcal1⟩, _, hc1_eq⟩ := hP1
    have hreg_s4 : RegsPreserved hvChainsClob s u4 :=
      (hreg_s3.mono (by decide)).trans (hregLoop.mono (by decide)) (fun _ h => h) (fun _ h => h)
    -- `[155..169]` write header `(w0, w1)` to `ADDR_WBUF[0..15]`, setup 6-block ECALL
    have hstLP := symRun_reloc hvSymLeafPre hvIndepLeafPre hsubLP u4 hu4pc
      (by simp only [Result.obligs, hvSymLeafPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            show accessValid 5632#64 8 = true by decide, show accessValid 5640#64 8 = true by decide, and_self])
    set u5 := hvSymLeafPre.res.st.toState u4 _ with hu5
    have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 170) := by
      simp only [hu5, SymState.toState_pc, hvSymLeafPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregLP : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] u4 u5 :=
      SymState.regsPreserved hvPresLeafPre u4 _
    have hmemLP : MemEqOutside [(0x1600, 0x1610)] u4 u5 := by
      apply SymState.memEqOutside u4 _
      intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
      simp only [hvSymLeafPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
    have hbuf5 : WotsEndsInBuf u5 ends := by
      refine ⟨fun i hi => ?_, fun j hj1 hj2 => ?_⟩
      · have h0 : (ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * i)).toNat = 0x1600 + 16 + 16 * i := by
          rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have h8 : (ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * i)).toNat = 0x1600 + 24 + 16 * i := by
          rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        exact ⟨(hmemLP _ (by intro r hr; simp at hr; subst hr; rw [h0]; omega)).trans (hbuf4.1 i hi).1,
               (hmemLP _ (by intro r hr; simp at hr; subst hr; rw [h8]; omega)).trans (hbuf4.1 i hi).2⟩
      · have ha : (ADDR_WBUF + BitVec.ofNat 64 (8 * j)).toNat = 0x1600 + 8 * j := by
          rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        exact (hmemLP _ (by intro r hr; simp at hr; subst hr; rw [ha]; omega)).trans (hbuf4.2 j hj1 hj2)
    have hhiLt : hiMaskOf ends < 2 ^ 24 := lt_of_lt_of_le (hiMaskOf_lt_pow ends)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hu5_w0 : u5.getMem ADDR_WBUF = packHdr0 0 KIND_WOTS_LEAF ly lf 0 0 (hiMaskOf ends) := by
      simp only [hu5, SymState.toState_getMem, hvSymLeafPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_WBUF, BitVec.reduceEq, ↓reduceIte, hreg_s4 .x8 (by decide), hreg_s4 .x19 (by decide),
        hx8, hx19, hu4_24, show (12#64 : Word).toNat % 64 = 12 from rfl,
        show (16#64 : Word).toNat % 64 = 16 from rfl, show (40#64 : Word).toNat % 64 = 40 from rfl]
      exact packHdr0_wotsLeaf ly lf (hiMaskOf ends) (by omega) hlf hhiLt
    have hu5_w1 : u5.getMem (ADDR_WBUF + 8#64) = BitVec.ofNat 64 tree := by
      rw [show ADDR_WBUF + 8#64 = 5640#64 from rfl]
      simp only [hu5, SymState.toState_getMem, hvSymLeafPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, ↓reduceIte, hreg_s4 .x18 (by decide), hx18]
    have hu5_5 : u5.getReg .x5 = 0#64 := by simp [hu5, hvSymLeafPre.res, RegFile.get, E.eval]
    have hu5_10 : u5.getReg .x10 = ADDR_WBUF := by simp [hu5, hvSymLeafPre.res, RegFile.get, E.eval, ADDR_WBUF]
    have hu5_11 : u5.getReg .x11 = 384#64 := by simp [hu5, hvSymLeafPre.res, RegFile.get, E.eval]
    have hu5_12 : u5.getReg .x12 = ADDR_HOUT := by simp [hu5, hvSymLeafPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hf170 : fetch image u5 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hcode 170 0x00000073#32 hv_insn_170 u5 hu5pc, decode_ecall]
    have hvEc : hashArgumentsValid u5 = true :=
      hashArgumentsValid_of u5 ADDR_WBUF ADDR_HOUT 6 hu5_10 hu5_11 hu5_12 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hqEc : hashInput u5 = wireWotsLeaf ly tree lf ends :=
      wotsBuf_hashInput_eq_wireWotsLeaf u5 ly tree lf ends (by omega) hu5_10 hu5_11 hu5_w0 hu5_w1 hbuf5
    have hstLP15 : Steps image u4 15 15 u5 :=
      Steps.of_eq hstLP (show hvSymLeafPre.res.steps = 15 from rfl) (show hvSymLeafPre.res.cycles = 15 from rfl)
    have hEc := SimRun.steps_then hstLP15 (SimRun.of_hash hf170 hu5_5 hvEc hqEc)
    -- `[171..174]` jal hout_nodem + save `(a0, a1, a2)` into `(s4, s5, s6)`
    refine SimRun.bind_to hEc (k2 := 17) (fun u6 leafRaw c2 hP2 _ => by
      obtain ⟨c2', ⟨rfl, hc2'_eq⟩, _, hc2_eq⟩ := hP2
      set u6s := writeHash u5 leafRaw with hu6s
      have hu6pc : u6s.pc = base + BitVec.ofNat 64 (4 * 171) := by
        rw [hu6s, writeHash_pc, hu5pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
      have hregEc : ∀ r, u6s.getReg r = u5.getReg r := fun r => by rw [hu6s, writeHash_getReg]
      have hmemEc : MemEqOutside [(0x1040, 0x1060)] u5 u6s := fun a ha => by
        rw [hu6s, writeHash_getMem_ne u5 leafRaw a]
        all_goals (rw [hu5_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; rcases ha _ List.mem_cons_self with h | h <;> omega)
      have hho := writeHash_getMem_words u5 leafRaw
      rw [hu5_12] at hho
      have hm0 : u6s.getMem ADDR_HOUT = leafRaw.extractLsb' 0 64 := hho.1
      have hm8 : u6s.getMem (ADDR_HOUT + 8#64) = leafRaw.extractLsb' 64 64 := hho.2.1
      have hm16 : u6s.getMem (ADDR_HOUT + 16#64) = leafRaw.extractLsb' 128 64 := hho.2.2.1
      have hf171 : fetch image u6s = some (.base (.JAL .x1 (-5504#21))) := by
        rw [CodeAt.fetch_at hcode 171 0xa81fe0ef#32 hv_insn_171 u6s hu6pc]; rfl
      have hj171 := Steps.of_jal_ra hf171
      set u6j := (u6s.setReg .x1 (u6s.pc + 4#64)).setPC (u6s.pc + signExtend21 (-5504#21)) with hu6j
      have hu6jpc : u6j.pc = base - 0x12d4#64 := by
        rw [hu6j]; change u6s.pc + signExtend21 (-5504#21) = _
        rw [hu6pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 171) + signExtend21 (-5504#21) = -0x12d4#64 by decide,
          BitVec.sub_eq_add_neg]
      have hu6j_ra : u6j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 172) := by
        rw [hu6j, jal_getReg_x1, hu6pc, BitVec.add_assoc,
          show BitVec.ofNat 64 (4 * 171) + 4#64 = BitVec.ofNat 64 (4 * 172) from rfl]
        exact bv_ret_align hcode 172
      obtain ⟨u7, hstHnm, hu7pc, hu7_10, hu7_11, hu7_12, hregHnm, hmemHnm⟩ :=
        houtNodeM_spec hhnm u6j hu6jpc leafRaw
          (by rw [hu6j, jal_getMem, hm0]) (by rw [hu6j, jal_getMem, hm8]) (by rw [hu6j, jal_getMem, hm16])
      rw [hu6j_ra] at hu7pc
      have hstLPo := symRun_reloc hvSymLeafPost hvIndepLeafPost hsubLPo u7 hu7pc
        (by simp [Result.obligs, hvSymLeafPost.res, Oblig.all])
      set t := hvSymLeafPost.res.st.toState u7 _ with ht
      have hregLPo : RegsPreserved [.x20, .x21, .x22] u7 t := SymState.regsPreserved hvPresLeafPost u7 _
      have hstTail : Steps image u6s 17 20 t :=
        Steps.of_eq (hj171.trans (hstHnm.trans hstLPo)) (by simp [hvSymLeafPost.res]) (by simp [hvSymLeafPost.res])
      refine (SimRun.of_steps_val (merkleNodeOf leafRaw) hstTail).conseq le_rfl ?_
      rintro t' nd' c3 ⟨rfl, rfl, rfl⟩ _
      have hregEc' : RegsPreserved hvChainsClob u5 u6s := fun r _ => hregEc r
      have hregJ6 : RegsPreserved [.x1] u6s u6j := fun r hr => by rw [hu6j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
      have hregAll : RegsPreserved hvChainsClob s t :=
        ((((hreg_s4.trans (hregLP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          hregEc' (fun _ h => h) (fun _ h => h)).trans
          (hregJ6.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregHnm.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregLPo.mono (by decide)) (fun _ h => h) (fun _ h => h)
      refine ⟨by simp only [ht, SymState.toState_pc, hvSymLeafPost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [ht, hvSymLeafPost.res, RegFile.get, E.eval, hu7_10],
        by simp [ht, hvSymLeafPost.res, RegFile.get, E.eval, hu7_11],
        by simp [ht, hvSymLeafPost.res, RegFile.get, E.eval, hu7_12],
        hregAll,
        fun a ha => by
          rw [SymState.memEq_of_nil hvMemLeafPost, hmemHnm, hu6j, jal_getMem,
              hmemEc a (by intro r hr; simp at hr; subst hr; rcases ha (0x1000, 0x1060) (by simp) with h | h <;> omega),
              hmemLP a (by intro r hr; simp at hr; subst hr; rcases ha (0x1600, 0x1780) (by simp) with h | h <;> omega),
              hmemLoop a ha, hmem3_s a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp))],
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, ExecCost.zero, blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS,
             ORACLE_QUERY_RISCV_CYCLES] at hcyc1 ⊢; omega,
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, ExecCost.zero, blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS, hblk1]; omega,
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, ExecCost.zero, hcal1]; omega⟩)
      (by omega))
    (by omega)

end ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyChains
