import ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerifyHelpers

/-!
# Compact HT Verification Parts (`GolfHtVerifyParts.lean`)

Proves lockstep `SimRun` refinements for the two heavy phases of `CODE_golf_ht_verify` (`178` insns):
1. `ghv_chains_leaf_spec` (`[73..120]`): 4-word `ADDR_WBUF` tail zeroing, WOTS+C chain loop,
   `wireWotsLeaf` via `CODE_hash_merge_m[16..19]`, and `hout_nodem`.
2. `ghv_climb_finish_spec` (`[121..175]`): climb initialization, `hv_mk_loop`, and layer exit /
   top-pair register handoff into `(a0..a2, a3..a5)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerifyParts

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
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerifyHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: WOTS+C Chains & Leaf Hash (`[73..120]`)
    ============================================================================ -/

private def ghvZTail : List (BitVec 32) := sliceCode CODE_golf_ht_verify 73 4
shrincs_block ghvSymZTail := symRun {} ghvZTail 0x1000#64 8
private theorem ghvIndepZTail : allPcIndep ghvZTail = true := rfl
private theorem ghvPresZTail  : regFilePreserved [] ghvSymZTail.res.st.regs = true := rfl

private def ghvChInit : List (BitVec 32) := sliceCode CODE_golf_ht_verify 77 4
shrincs_block ghvSymChInit := symRun {} ghvChInit 0x1000#64 8
private theorem ghvIndepChInit : allPcIndep ghvChInit = true := rfl
private theorem ghvMemChInit   : ghvSymChInit.res.st.mem = [] := rfl
private theorem ghvPresChInit  :
    regFilePreserved [.x21, .x22, .x24, .x27] ghvSymChInit.res.st.regs = true := rfl

private def ghvChCmp : List (BitVec 32) := sliceCode CODE_golf_ht_verify 81 2
shrincs_block ghvSymChCmp := symRun {} ghvChCmp 0x1000#64 6
private theorem ghvIndepChCmp : allPcIndep ghvChCmp = true := rfl
private theorem ghvMemChCmp   : ghvSymChCmp.res.st.mem = [] := rfl
private theorem ghvPresChCmp  : regFilePreserved [.x5] ghvSymChCmp.res.st.regs = true := rfl

private def ghvChStep1 : List (BitVec 32) := sliceCode CODE_golf_ht_verify 83 2
shrincs_block ghvSymChStep1 := symRun {} ghvChStep1 0x1000#64 6
private theorem ghvIndepChStep1 : allPcIndep ghvChStep1 = true := rfl
private theorem ghvMemChStep1   : ghvSymChStep1.res.st.mem = [] := rfl
private theorem ghvPresChStep1  : regFilePreserved [.x5] ghvSymChStep1.res.st.regs = true := rfl

private def ghvChReg : List (BitVec 32) := sliceCode CODE_golf_ht_verify 85 2
shrincs_block ghvSymChReg := symRun {} ghvChReg 0x1000#64 6
private theorem ghvIndepChReg : allPcIndep ghvChReg = true := rfl
private theorem ghvMemChReg   : ghvSymChReg.res.st.mem = [] := rfl
private theorem ghvPresChReg  : regFilePreserved [.x5, .x27] ghvSymChReg.res.st.regs = true := rfl

private def ghvChLoad : List (BitVec 32) := sliceCode CODE_golf_ht_verify 87 15
shrincs_block ghvSymChLoad := symRun {} ghvChLoad 0x1000#64 22
private theorem ghvIndepChLoad : allPcIndep ghvChLoad = true := rfl
private theorem ghvMemChLoad   : ghvSymChLoad.res.st.mem = [] := rfl
private theorem ghvPresChLoad  :
    regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] ghvSymChLoad.res.st.regs = true := rfl

private def ghvChPost : List (BitVec 32) := sliceCode CODE_golf_ht_verify 103 8
shrincs_block ghvSymChPost := symRun {} ghvChPost 0x1000#64 14
private theorem ghvIndepChPost : allPcIndep ghvChPost = true := rfl
private theorem ghvPresChPost  : regFilePreserved [.x5, .x6, .x21, .x22] ghvSymChPost.res.st.regs = true := rfl

private def ghvLeafPre : List (BitVec 32) := sliceCode CODE_golf_ht_verify 111 8
shrincs_block ghvSymLeafPre := symRun {} ghvLeafPre 0x1000#64 14
private theorem ghvIndepLeafPre : allPcIndep ghvLeafPre = true := rfl
private theorem ghvPresLeafPre  :
    regFilePreserved [.x5, .x6, .x7, .x10, .x11] ghvSymLeafPre.res.st.regs = true := rfl

def ghvChainsClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x21, .x22, .x24, .x27, .x28, .x29, .x30, .x31]

private def ghvChIterClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x21, .x22, .x27, .x28, .x29, .x30, .x31]

private theorem rodata_valid8_p (ly off : Nat) (hly : ly < 4) (h8 : off % 8 = 0) (hlt : off < 128) :
    accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off) 8 = true := by
  have h1 : DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off =
      DATA_BASE + BitVec.ofNat 64 (128 * ly + off) := by rw [BitVec.add_assoc, bv_ofNat_add]
  have htn : (DATA_BASE + BitVec.ofNat 64 (128 * ly + off)).toNat = 16776176 + (128 * ly + off) := by
    rw [BitVec.toNat_add, show DATA_BASE.toNat = 16776176 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [h1]; exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)

/-! ### Single Chain Iteration (`[81..110]`) -/

private theorem ghv_chain_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hrc : CodeAt image (base - 0x990#64) CODE_run_chain)
    (ly tree lf s1i c off : Nat) (wdigs : WotsDigits) (p : ParsedSig) (endsAcc : List Node)
    (hly : ly < 4) (hlf : lf < 4096) (hc : c < htL ly)
    (hlen : endsAcc.length = c) (hv : wotsValid ly wdigs)
    (hoff : c ≠ s1i → off < N_CHAINS)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p) (hwd : WotsDigsInMem s wdigs (htL ly))
    (hs1iMem : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 s1i)
    (hbuf : WotsEndsInBufTail s endsAcc)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 81))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx19 : s.getReg .x19 = lyLfPack ly lf)
    (hx20 : s.getReg .x20 = 0x1000#64)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 c)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (hiMaskOf endsAcc))
    (hx23 : s.getReg .x23 = 0x2000#64)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (htL ly))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (5 + off))
    (hs1i : s1i < 22) (hoff_bd : 5 + off ≤ 134) :
    let mid := if c = s1i then p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩
               else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0
    let off' := if c = s1i then off else off + 1
    let d := wotsNat wdigs c
    let pre := (htW ly - 1) - d
    SimRun image s (htChainM ly tree lf c pre d mid) (54 + 19 * d)
      (fun t e c1 =>
        t.pc = (if c + 1 < htL ly then base + BitVec.ofNat 64 (4 * 81) else base + BitVec.ofNat 64 (4 * 111)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (c + 1) ∧
        t.getReg .x22 = BitVec.ofNat 64 (hiMaskOf (endsAcc ++ [e])) ∧
        t.getReg .x27 = BitVec.ofNat 64 (5 + off') ∧
        WotsEndsInBufTail t (endsAcc ++ [e]) ∧
        RegsPreserved ghvChIterClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
        c1.steps ≤ 54 + 19 * d ∧
        c1.cycles ≤ 54 + 151 * d ∧
        c1.blocks = d ∧ c1.calls = d) := by
  intro mid off' d pre
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hW64 : htW ly ≤ 64 := htW_le_64 ly
  have hW2 : 2 ≤ htW ly := htW_ge_2 ly
  have hd_lt : d < htW ly := wotsValid_digit_lt hv hc
  have hmeta := hro.htMeta ly hly
  have hsubCmp : CodeAt image (base + BitVec.ofNat 64 (4 * 81)) ghvChCmp := by
    simpa [ghvChCmp, sliceCode] using CodeAt.sub hcode 81 2 (by decide)
  have hsubS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 83)) ghvChStep1 := by
    simpa [ghvChStep1, sliceCode] using CodeAt.sub hcode 83 2 (by decide)
  have hsubReg : CodeAt image (base + BitVec.ofNat 64 (4 * 85)) ghvChReg := by
    simpa [ghvChReg, sliceCode] using CodeAt.sub hcode 85 2 (by decide)
  have hsubLoad : CodeAt image (base + BitVec.ofNat 64 (4 * 87)) ghvChLoad := by
    simpa [ghvChLoad, sliceCode] using CodeAt.sub hcode 87 15 (by decide)
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 103)) ghvChPost := by
    simpa [ghvChPost, sliceCode] using CodeAt.sub hcode 103 8 (by decide)
  -- `[81..86]` select `slotIdx` in `x5` and update `x27`
  set slotIdx := if c = s1i then 1 + ly else 5 + off
  have hslot_lt : slotIdx < 134 := by
    dsimp only [slotIdx]
    split_ifs with hcs
    · omega
    · have := hoff hcs; unfold N_CHAINS at this; omega
  have hs1iAddr : (4096#64 : Word) + 784#64 = ADDR_WOTS_DIGS + 176#64 := by decide
  have hstCmp := symRun_reloc ghvSymChCmp ghvIndepChCmp hsubCmp s hpc
    (by simp only [Result.obligs, ghvSymChCmp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx20, show accessValid (4096#64 + 784#64) 8 = true by decide, and_self])
  set u0 := ghvSymChCmp.res.st.toState s _ with hu0
  have hregCmp : RegsPreserved [.x5] s u0 := SymState.regsPreserved ghvPresChCmp s _
  have hmemCmp : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil ghvMemChCmp s _
  have hsel : ∃ u1 : MachineState, Steps image s 4 4 u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 87) ∧
      u1.getReg .x5 = BitVec.ofNat 64 slotIdx ∧
      u1.getReg .x27 = BitVec.ofNat 64 (5 + off') ∧
      RegsPreserved [.x5, .x27] s u1 ∧ (∀ a, u1.getMem a = s.getMem a) := by
    by_cases hcs : c = s1i
    · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 83) := by
        simp only [hu0, SymState.toState_pc, ghvSymChCmp.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, bne,
          hx20, hx21, hs1iAddr, hs1iMem, hcs, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstS1 := symRun_reloc ghvSymChStep1 ghvIndepChStep1 hsubS1 u0 hu0pc
        (by simp [Result.obligs, ghvSymChStep1.res, Oblig.all])
      set u1 := ghvSymChStep1.res.st.toState u0 _ with hu1
      have hregS1 : RegsPreserved [.x5] u0 u1 := SymState.regsPreserved ghvPresChStep1 u0 _
      refine ⟨u1, Steps.of_eq (hstCmp.trans hstS1) (by simp [ghvSymChCmp.res, ghvSymChStep1.res])
          (by simp [ghvSymChCmp.res, ghvSymChStep1.res]),
        by simp only [hu1, SymState.toState_pc, ghvSymChStep1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [hu1, SymState.toState_getReg, ghvSymChStep1.res, RegFile.get, E.eval, BinOp.eval,
             hregCmp .x8 (by decide), hx8, slotIdx, hcs, ↓reduceIte,
             show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
           exact congrArg (BitVec.ofNat 64) (by omega),
        by rw [hregS1 .x27 (by decide), hregCmp .x27 (by decide), hx27]; simp [off', hcs],
        (hregCmp.mono (by decide)).trans (hregS1.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil ghvMemChStep1, hmemCmp]⟩
    · have hne : (BitVec.ofNat 64 c == BitVec.ofNat 64 s1i) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hcs this
      have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 85) := by
        simp only [hu0, SymState.toState_pc, ghvSymChCmp.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, bne,
          hx20, hx21, hs1iAddr, hs1iMem, hne, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstReg := symRun_reloc ghvSymChReg ghvIndepChReg hsubReg u0 hu0pc
        (by simp [Result.obligs, ghvSymChReg.res, Oblig.all])
      set u1 := ghvSymChReg.res.st.toState u0 _ with hu1
      have hregR : RegsPreserved [.x5, .x27] u0 u1 := SymState.regsPreserved ghvPresChReg u0 _
      refine ⟨u1, Steps.of_eq (hstCmp.trans hstReg) (by simp [ghvSymChCmp.res, ghvSymChReg.res])
          (by simp [ghvSymChCmp.res, ghvSymChReg.res]),
        by simp only [hu1, SymState.toState_pc, ghvSymChReg.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [hu1, SymState.toState_getReg, ghvSymChReg.res, RegFile.get, E.eval, BinOp.eval,
             hregCmp .x27 (by decide), hx27, BitVec.add_zero, slotIdx, hcs, ↓reduceIte],
        by simp only [hu1, SymState.toState_getReg, ghvSymChReg.res, RegFile.get, E.eval, BinOp.eval,
             hregCmp .x27 (by decide), hx27, off', hcs, ↓reduceIte,
             show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
           exact congrArg (BitVec.ofNat 64) (by omega),
        (hregCmp.mono (by decide)).trans hregR (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil ghvMemChReg, hmemCmp]⟩
  obtain ⟨u1, hstSel, hu1pc, hu1_5, hu1_27, hreg1, hmem1⟩ := hsel
  -- `[87..101]` load `mid`, build header, load `d`, compute `pre = (W-1) - d`, call `run_chain`
  have hnaAddr : (8192#64 : Word) + (BitVec.ofNat 64 slotIdx <<< 5) = ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx) := by
    rw [bv_shl_ofNat_eq slotIdx 5 (by decide) (by omega)]
    exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega)
  have hnaAddr8 : (8192#64 : Word) + (BitVec.ofNat 64 slotIdx <<< 5) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx) + 8#64 := by
    rw [hnaAddr]
  have hnaAddr16 : (8192#64 : Word) + (BitVec.ofNat 64 slotIdx <<< 5) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx) + 16#64 := by
    rw [hnaAddr]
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
  have hdigAddr : (4096#64 : Word) + (BitVec.ofNat 64 c <<< 3) + 608#64 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
    rw [bv_shl_ofNat_eq c 3 (by decide) (by omega), BitVec.add_assoc, BitVec.add_comm _ 608#64, ← BitVec.add_assoc,
      show (4096#64 : Word) + 608#64 = ADDR_WOTS_DIGS from rfl]
    exact congrArg (ADDR_WOTS_DIGS + BitVec.ofNat 64 ·) (by omega)
  have hdigAddr' : (BitVec.ofNat 64 c <<< 3) + (4704#64 : Word) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
    rw [show (4704#64 : Word) = 4096#64 + 608#64 from rfl, ← BitVec.add_assoc, BitVec.add_comm _ 4096#64]; exact hdigAddr
  have hdig_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
    rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hdig_v : accessValid (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdig_toNat]; omega)
  have hmidNode : NodeAt u1 (ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx)) mid := by
    have hsm : NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * slotIdx)) mid := by
      by_cases hcs : c = s1i
      · simp only [slotIdx, mid, hcs, ↓reduceIte]; exact hsig.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩
      · have ho : off < N_CHAINS := hoff hcs
        simp only [slotIdx, mid, hcs, ↓reduceIte, dif_pos ho]; exact hsig.chains ⟨off, ho⟩
    exact ⟨(hmem1 _).trans hsm.1, (hmem1 _).trans hsm.2.1, (hmem1 _).trans hsm.2.2⟩
  have hstLoad := symRun_reloc ghvSymChLoad ghvIndepChLoad hsubLoad u1 hu1pc
    (by simp only [Result.obligs, ghvSymChLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_5, hreg1 .x9 (by decide), hreg1 .x20 (by decide), hreg1 .x21 (by decide), hreg1 .x23 (by decide),
          hx9, hx20, hx21, hx23, show (5#64 : Word).toNat % 64 = 5 from rfl,
          show (3#64 : Word).toNat % 64 = 3 from rfl, hnaAddr, hnaAddr8, hnaAddr16,
          hdigAddr, hdigAddr', BitVec.add_zero, hna_v0, hna_v8, hna_v16, hdig_v,
          rodata_valid8_p ly 32 hly (by decide) (by decide), and_self])
  set u2 := ghvSymChLoad.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 102) := by
    simp only [hu2, SymState.toState_pc, ghvSymChLoad.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregLoad : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u1 u2 :=
    SymState.regsPreserved ghvPresChLoad u1 _
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil ghvMemChLoad, hmem1]
  have hf102 : fetch image u2 = some (.base (.JAL .x1 (-2856#21))) := by
    rw [CodeAt.fetch_at hcode 102 0xcd8ff0ef#32 ghv_insn_102 u2 hu2pc]; rfl
  have hj102 := Steps.of_jal_ra hf102
  set u2j := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 (-2856#21)) with hu2j
  have hu2jpc : u2j.pc = base - 0x990#64 := by
    rw [hu2j]; change u2.pc + signExtend21 (-2856#21) = _
    rw [hu2pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 102) + signExtend21 (-2856#21) = -0x990#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu2j_ra : u2j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 103) := by
    rw [hu2j, jal_getReg_x1, hu2pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 102) + 4#64 = BitVec.ofNat 64 (4 * 103) from rfl]
    exact bv_ret_align hcode 103
  have hwSub1 : BitVec.ofNat 64 (htW ly) + 18446744073709551615#64 = BitVec.ofNat 64 (htW ly - 1) := by
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have hrcSim := runChain_spec hrc u2j hu2jpc KIND_F_HT ly lf c tree pre d true mid (by omega)
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, ghvSymChLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu1_5, hreg1 .x23 (by decide), hx23, show (5#64 : Word).toNat % 64 = 5 from rfl, hnaAddr, BitVec.add_zero]
        exact hmidNode.1)
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, ghvSymChLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu1_5, hreg1 .x23 (by decide), hx23, show (5#64 : Word).toNat % 64 = 5 from rfl, hnaAddr8]
        exact hmidNode.2.1)
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, ghvSymChLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu1_5, hreg1 .x23 (by decide), hx23, show (5#64 : Word).toNat % 64 = 5 from rfl, hnaAddr16]
        exact hmidNode.2.2)
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, ghvSymChLoad.res, RegFile.get, E.eval, BinOp.eval,
          hreg1 .x19 (by decide), hreg1 .x21 (by decide), hx19, hx21,
          show (28#64 : Word).toNat % 64 = 28 from rfl]
        exact lyLfPack_fHt ly lf c hly hlf (by omega))
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp [hu2, ghvSymChLoad.res, RegFile.get, E.eval, hreg1 .x18 (by decide), hx18])
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, ghvSymChLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hreg1 .x9 (by decide), hreg1 .x20 (by decide), hreg1 .x21 (by decide), hx9, hx20, hx21,
          show (3#64 : Word).toNat % 64 = 3 from rfl, hdigAddr, hdigAddr', hmem1, hwd c hc,
          hmeta.2.2.2.2.1, hwSub1]
        exact bv_sub_ofNat (by omega))
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu2, SymState.toState_getReg, ghvSymChLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hreg1 .x20 (by decide), hreg1 .x21 (by decide), hx20, hx21,
          show (3#64 : Word).toNat % 64 = 3 from rfl, hdigAddr, hdigAddr', hmem1, hwd c hc]; rfl)
    (by rw [hu2j, jal_getReg_ne _ _ _ (by decide)]; simp [hu2, ghvSymChLoad.res, RegFile.get, E.eval])
  rw [chainIdeal_eq_htChainM] at hrcSim
  have hstPre : Steps image s 20 20 u2j :=
    Steps.of_eq (hstSel.trans (hstLoad.trans hj102)) (by simp [ghvSymChLoad.res]) (by simp [ghvSymChLoad.res])
  have hregJ : RegsPreserved [.x1] u2 u2j := fun r hr => by rw [hu2j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  -- `[103..110]` store endpoint into `ADDR_WBUF + 16 + 16*c`, OR hi-bit into `s6`, increment `s5`
  have hwb0 : (4096#64 : Word) + (BitVec.ofNat 64 c <<< 4) + 1552#64 = ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * c) := by
    rw [bv_shl_ofNat_eq c 4 (by decide) (by omega), BitVec.add_assoc, BitVec.add_comm _ 1552#64, ← BitVec.add_assoc,
      show (4096#64 : Word) + 1552#64 = ADDR_WBUF + 16#64 from rfl,
      BitVec.add_assoc ADDR_WBUF, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
    exact congrArg (ADDR_WBUF + BitVec.ofNat 64 ·) (by omega)
  have hwb8 : (4096#64 : Word) + (BitVec.ofNat 64 c <<< 4) + 1560#64 = ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * c) := by
    rw [bv_shl_ofNat_eq c 4 (by decide) (by omega), BitVec.add_assoc, BitVec.add_comm _ 1560#64, ← BitVec.add_assoc,
      show (4096#64 : Word) + 1560#64 = ADDR_WBUF + 24#64 from rfl,
      BitVec.add_assoc ADDR_WBUF, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]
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
  refine SimRun.bind_to (SimRun.steps_then hstPre hrcSim) (k2 := 8) (fun u3 e c1 hP1 _ => by
    obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, hregRC, hmemRC, hst1, hcyc1, hblk1, hcal1⟩, _, hc1_eq⟩ := hP1
    rw [hu2j_ra] at hu3pc
    have hreg_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
        .x27, .x28, .x29, .x30, .x31] s u3 :=
      (((hreg1.mono (by decide)).trans (hregLoad.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregJ.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregRC.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu3_27 : u3.getReg .x27 = BitVec.ofNat 64 (5 + off') := by
      rw [hregRC .x27 (by decide), hu2j, jal_getReg_ne _ _ _ (by decide), hregLoad .x27 (by decide), hu1_27]
    have hmem3_s : MemEqOutside [(0x1000, 0x1060)] s u3 := fun a ha => by
      rw [hmemRC a (by simpa [hashBufRange] using ha), hu2j, jal_getMem, hmem2]
    have hstPost := symRun_reloc ghvSymChPost ghvIndepChPost hsubPost u3 hu3pc
      (by simp only [Result.obligs, ghvSymChPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s3 .x20 (by decide), hreg_s3 .x21 (by decide), hx20, hx21,
            show (4#64 : Word).toNat % 64 = 4 from rfl, hwb0, hwb8, hwb_v0, hwb_v8, and_self])
    set t := ghvSymChPost.res.st.toState u3 _ with ht
    have hregPost : RegsPreserved [.x5, .x6, .x21, .x22] u3 t := SymState.regsPreserved ghvPresChPost u3 _
    have hmemPost : MemEqOutside [(0x1600, 0x1780)] u3 t := by
      apply SymState.memEqOutside u3 _
      intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
      simp only [ghvSymChPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hreg_s3 .x20 (by decide), hreg_s3 .x21 (by decide),
          hx20, hx21, show (4#64 : Word).toNat % 64 = 4 from rfl, hwb0, hwb8] at this
        try rw [hwb0_toNat] at this
        try rw [hwb8_toNat] at this
        omega)
    have hbufT : WotsEndsInBufTail t (endsAcc ++ [e]) := by
      have hwb_ne_at : ∀ addr : Word, addr ≠ ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * c) →
          addr ≠ ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * c) → t.getMem addr = u3.getMem addr := fun addr h1 h2 => by
        simp only [ht, SymState.toState_getMem, ghvSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hreg_s3 .x20 (by decide), hreg_s3 .x21 (by decide), hx20, hx21,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hwb0, hwb8, beq_iff_eq, h1, h2, h1.symm, h2.symm, ↓reduceIte]
      have ht_c0 : t.getMem (ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * c)) = nodeLo0 e := by
        simp only [ht, SymState.toState_getMem, ghvSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hreg_s3 .x20 (by decide), hreg_s3 .x21 (by decide), hx20, hx21, hu3_10,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hwb0, hwb8, beq_iff_eq, hwb_ne, hwb_ne.symm, ↓reduceIte]
      have ht_c8 : t.getMem (ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * c)) = nodeLo1 e := by
        simp only [ht, SymState.toState_getMem, ghvSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hreg_s3 .x20 (by decide), hreg_s3 .x21 (by decide), hx20, hx21, hu3_11,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hwb0, hwb8, beq_iff_eq, ↓reduceIte]
      refine ⟨fun i hi => ?_, fun j hj44 hj1 hj2 => ?_⟩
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
        exact hbuf.2 j hj44 (by omega) hj2
    refine (SimRun.of_steps_val e (Steps.of_eq hstPost (show ghvSymChPost.res.steps = 8 from rfl) (show ghvSymChPost.res.cycles = 8 from rfl))).conseq le_rfl ?_
    rintro t' e' c2 ⟨rfl, rfl, rfl⟩ _
    have hregAll : RegsPreserved ghvChIterClob s t :=
      (hreg_s3.mono (by decide)).trans (hregPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
    refine ⟨?_,
      by simp only [ht, SymState.toState_getReg, ghvSymChPost.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s3 .x21 (by decide), hx21, hadd1],
      by simp only [ht, SymState.toState_getReg, ghvSymChPost.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s3 .x22 (by decide), hreg_s3 .x21 (by decide), hx22, hx21, hu3_12,
           bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 64)]
         simpa only [hlen] using hiMaskOf_or_append endsAcc e' (by omega),
      by rw [hregPost .x27 (by decide), hu3_27],
      hbufT, hregAll,
      fun a ha => by
        rw [hmemPost a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp)),
            hmem3_s a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp))],
      by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
      by simp only [hc1_eq, ExecCost.add, ExecCost.zero, ORACLE_QUERY_RISCV_CYCLES] at hcyc1 ⊢; omega,
      by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hblk1]; omega,
      by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hcal1]; omega⟩
    · simp only [ht, SymState.toState_pc, ghvSymChPost.res, E.eval, BinOp.eval, CmpOp.eval,
        hreg_s3 .x21 (by decide), hreg_s3 .x24 (by decide), hx21, hx24, hadd1, hult]
      by_cases hn : c + 1 < htL ly
      · simp only [hn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
    (by omega)

/-! ### Full Chain Loop (`[81..110]`) by Induction on `rem` -/

private theorem ghv_chain_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hrc : CodeAt image (base - 0x990#64) CODE_run_chain)
    (ly tree lf s1i chainOff : Nat) (wdigs : WotsDigits) (p : ParsedSig)
    (hly : ly < 4) (hlf : lf < 4096) (hv : wotsValid ly wdigs)
    (hs1i : s1i < htL ly) (hchOff : chainOff = htChainOff ly) :
    ∀ rem c off (endsAcc : List Node),
      c + (rem + 1) = htL ly →
      endsAcc.length = c →
      off = chainOff + (if s1i < c then c - 1 else c) →
      ∀ s : MachineState, RodataAt s → SigInMem s p → WotsDigsInMem s wdigs (htL ly) →
        s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 s1i →
        WotsEndsInBufTail s endsAcc →
        s.pc = base + BitVec.ofNat 64 (4 * 81) →
        s.getReg .x8 = BitVec.ofNat 64 ly →
        s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly) →
        s.getReg .x18 = BitVec.ofNat 64 tree →
        s.getReg .x19 = lyLfPack ly lf →
        s.getReg .x20 = 0x1000#64 →
        s.getReg .x21 = BitVec.ofNat 64 c →
        s.getReg .x22 = BitVec.ofNat 64 (hiMaskOf endsAcc) →
        s.getReg .x23 = 0x2000#64 →
        s.getReg .x24 = BitVec.ofNat 64 (htL ly) →
        s.getReg .x27 = BitVec.ofNat 64 (5 + off) →
        let dSum := ∑ j ∈ Finset.range (rem + 1), wotsNat wdigs (c + j)
        SimRun image s
          (htVerifyChainsM ly tree lf s1i chainOff wdigs p (rem + 1) c off endsAcc.reverse)
          (54 * (rem + 1) + 19 * dSum)
          (fun t ends c1 =>
            t.pc = base + BitVec.ofNat 64 (4 * 111) ∧
            ends.length = htL ly ∧
            t.getReg .x22 = BitVec.ofNat 64 (hiMaskOf ends) ∧
            WotsEndsInBufTail t ends ∧
            RegsPreserved ghvChIterClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
            c1.steps ≤ 54 * (rem + 1) + 19 * dSum ∧
            c1.cycles ≤ 54 * (rem + 1) + 151 * dSum ∧
            c1.blocks = dSum ∧ c1.calls = dSum) := by
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hoff_lt_chains : ∀ c' off', c' < htL ly → c' ≠ s1i →
      off' = htChainOff ly + (if s1i < c' then c' - 1 else c') → off' < N_CHAINS := by
    intro c' off' hc' hne ho'
    have hlt_sub : (if s1i < c' then c' - 1 else c') + 1 < htL ly := by split_ifs <;> omega
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [htL, htChainOff, N_CHAINS] at hc' hlt_sub ho' ⊢; omega)
  have hoff_bd134 : ∀ c' off', c' < htL ly →
      off' = htChainOff ly + (if s1i < c' then c' - 1 else c') → 5 + off' ≤ 134 := by
    intro c' off' hc' ho'
    have hle_sub : (if s1i < c' then c' - 1 else c') < htL ly := by split_ifs <;> omega
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [htL, htChainOff] at hc' hle_sub ho' ⊢; omega)
  intro rem; induction rem with
  | zero =>
    intro c off endsAcc hcrem hlen hoff_eq s hro hsig hwd hs1iM hbuf hpc hx8 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx27
    have hstep := ghv_chain_iter_spec hcode hrc ly tree lf s1i c off wdigs p endsAcc hly hlf (by omega) hlen hv
      (fun hne => hoff_lt_chains c off (by omega) hne (by omega))
      s hro hsig hwd hs1iM hbuf hpc hx8 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx27 (by omega)
      (hoff_bd134 c off (by omega) (by omega))
    have hcomp : htVerifyChainsM ly tree lf s1i chainOff wdigs p 1 c off endsAcc.reverse =
        (fun e => endsAcc ++ [e]) <$>
          htChainM ly tree lf c ((htW ly - 1) - wotsNat wdigs c) (wotsNat wdigs c)
            (if c = s1i then p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩
             else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0) := by
      unfold htVerifyChainsM
      have hly5 : 1 + ly < N_STEP1 := by unfold N_STEP1; omega
      simp only [htVerifyChainsM, hly5, ↓reduceDIte, map_eq_bind_pure_comp, Function.comp,
        List.reverse_cons, List.reverse_reverse]
      split_ifs <;> rfl
    rw [hcomp, map_eq_bind_pure_comp]
    refine SimRun.bind_to hstep (k2 := 0) (fun t e c1 hP1 _ => by
      obtain ⟨htpc, _, ht22, _, hbufT, hreg, hmem, hst, hcyc, hblk, hcal⟩ := hP1
      rw [if_neg (by omega : ¬(c + 1 < htL ly))] at htpc
      refine (SimRun.of_steps_val (endsAcc ++ [e]) (Steps.refl t)).conseq le_rfl ?_
      rintro t' res c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨htpc, by simp [hlen]; omega, ht22, hbufT, hreg, hmem, ?_, ?_, ?_, ?_⟩
      all_goals (simp only [ExecCost.add, ExecCost.zero, Nat.zero_add, Nat.add_zero, Finset.sum_range_one, Nat.mul_one]; omega))
      (by simp only [Nat.zero_add, Finset.sum_range_one, Nat.add_zero, Nat.mul_one]; omega)
  | succ rem ih =>
    intro c off endsAcc hcrem hlen hoff_eq s hro hsig hwd hs1iM hbuf hpc hx8 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx27
    have hstep := ghv_chain_iter_spec hcode hrc ly tree lf s1i c off wdigs p endsAcc hly hlf (by omega) hlen hv
      (fun hne => hoff_lt_chains c off (by omega) hne (by omega))
      s hro hsig hwd hs1iM hbuf hpc hx8 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx27 (by omega)
      (hoff_bd134 c off (by omega) (by omega))
    set off' := if c = s1i then off else off + 1
    have hcomp : htVerifyChainsM ly tree lf s1i chainOff wdigs p (rem + 2) c off endsAcc.reverse =
        htChainM ly tree lf c ((htW ly - 1) - wotsNat wdigs c) (wotsNat wdigs c)
          (if c = s1i then p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩
           else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0) >>= fun e =>
          htVerifyChainsM ly tree lf s1i chainOff wdigs p (rem + 1) (c + 1) off' (endsAcc ++ [e]).reverse := by
      conv_lhs => unfold htVerifyChainsM
      have hly5 : 1 + ly < N_STEP1 := by unfold N_STEP1; omega
      simp only [hly5, ↓reduceDIte, List.reverse_append, List.reverse_singleton, List.singleton_append, off']
      split_ifs <;> rfl
    rw [hcomp]
    set dTail := ∑ j ∈ Finset.range (rem + 1), wotsNat wdigs (c + 1 + j)
    have hdSum := htChains_sum_succ wdigs c (rem + 1)
    refine SimRun.bind_to hstep (k2 := 54 * (rem + 1) + 19 * dTail) (fun u e c1 hP1 _ => by
      obtain ⟨hupc, hu21, hu22, hu27, hbufU, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
      rw [if_pos (by omega : c + 1 < htL ly)] at hupc
      have hroU : RodataAt u := hro.of_memEqOutside hmem1
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> unfold RODATA_LO <;> decide)
      have hsigU : SigInMem u p := hsig.of_memEqOutside hmem1
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
      have hwdU : WotsDigsInMem u wdigs (htL ly) := hwd.of_memEqOutside hmem1 (fun i hi r hr => by
        have ha : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
          rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        simp at hr; rcases hr with rfl | rfl <;> (rw [ha]; omega))
      have hs1iU : u.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 s1i :=
        (hmem1 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)).trans hs1iM
      have hoff'_eq : off' = chainOff + (if s1i < c + 1 then c + 1 - 1 else c + 1) := by
        dsimp only [off']; rw [hoff_eq]; split_ifs <;> omega
      have htail := ih (c + 1) off' (endsAcc ++ [e]) (by omega) (by simp [hlen]) hoff'_eq u hroU hsigU hwdU hs1iU hbufU hupc
        (by rw [hreg1 .x8 (by decide), hx8]) (by rw [hreg1 .x9 (by decide), hx9])
        (by rw [hreg1 .x18 (by decide), hx18]) (by rw [hreg1 .x19 (by decide), hx19])
        (by rw [hreg1 .x20 (by decide), hx20]) hu21 hu22
        (by rw [hreg1 .x23 (by decide), hx23]) (by rw [hreg1 .x24 (by decide), hx24]) hu27
      refine htail.conseq le_rfl ?_
      rintro t ends c2 ⟨htpc, hlenE, ht22, hbufT, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
      refine ⟨htpc, hlenE, ht22, hbufT, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
      all_goals (simp only [ExecCost.add]; clear * - hst1 hst2 hcyc1 hcyc2 hblk1 hblk2 hcal1 hcal2 hdSum; omega))
      (by clear * - hdSum; omega)

/-! ### Combined `[73..120]` Spec (`ghvZTail` + `ghv_chain_loop` + `wireWotsLeaf` + `hout_nodem`) -/

theorem ghv_chains_leaf_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hrc : CodeAt image (base - 0x990#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0x9e0#64) CODE_hash_merge_m)
    (hhnm : CodeAt image (base - 0xa14#64) CODE_hout_nodem)
    (ly tree lf : Nat) (wdigs : WotsDigits) (p : ParsedSig)
    (hly : ly < 4) (hlf : lf < 4096) (hv : wotsValid ly wdigs)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p)
    (hwd : WotsDigsInMem s wdigs (htL ly))
    (hs1iMem : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 73))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx19 : s.getReg .x19 = lyLfPack ly lf)
    (hx20 : s.getReg .x20 = 0x1000#64)
    (hx23 : s.getReg .x23 = 0x2000#64) :
    SimRun image s
      (do let ends ← htVerifyChainsM ly tree lf (step1Idx ly wdigs) (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []
          let leafRaw ← hQuery (wireWotsLeaf ly tree lf ends)
          pure (merkleNodeOf leafRaw))
      (35 + 54 * htL ly + 19 * htV ly)
      (fun t leafM c =>
        t.pc = base + BitVec.ofNat 64 (4 * 121) ∧
        t.getReg .x10 = nodeLo0 leafM ∧
        t.getReg .x11 = nodeLo1 leafM ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit leafM) ∧
        nodeHiBit leafM = 0 ∧
        RegsPreserved ghvChainsClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
        c.steps ≤ 35 + 54 * htL ly + 19 * htV ly ∧
        c.cycles ≤ 817 + 54 * htL ly + 151 * htV ly ∧
        c.blocks = htV ly + 6 ∧ c.calls = htV ly + 1) := by
  have hL_ge21 : 21 ≤ htL ly := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hs1i_lt : step1Idx ly wdigs < htL ly := step1Idx_lt ly wdigs
  -- `[73..76]` zero tail words 44..47 (`0x1760..0x1778`)
  have hsubZT : CodeAt image (base + BitVec.ofNat 64 (4 * 73)) ghvZTail := by
    simpa [ghvZTail, sliceCode] using CodeAt.sub hcode 73 4 (by decide)
  have hstZT := symRun_reloc ghvSymZTail ghvIndepZTail hsubZT s hpc
    (by simp only [Result.obligs, ghvSymZTail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx20, show accessValid (4096#64 + 1888#64) 8 = true by decide,
          show accessValid (4096#64 + 1896#64) 8 = true by decide,
          show accessValid (4096#64 + 1904#64) 8 = true by decide,
          show accessValid (4096#64 + 1912#64) 8 = true by decide, and_self])
  set u1 := ghvSymZTail.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 77) := by
    simp only [hu1, SymState.toState_pc, ghvSymZTail.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregZT : ∀ r, u1.getReg r = s.getReg r := fun r => SymState.regsPreserved ghvPresZTail s _ r (by simp)
  have hmemZT : MemEqOutside [(0x1600, 0x1780)] s u1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
    simp only [ghvSymZTail.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, BinOp.eval, hx20] at this; omega)
  have hbuf0 : WotsEndsInBufTail u1 [] := by
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun j hj44 _ hj48 => ?_⟩
    rcases (show j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 by omega) with rfl | rfl | rfl | rfl
    · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 44) = 5984#64 from rfl]
      simp only [hu1, SymState.toState_getMem, ghvSymZTail.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx20, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
    · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 45) = 5992#64 from rfl]
      simp only [hu1, SymState.toState_getMem, ghvSymZTail.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx20, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
    · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 46) = 6000#64 from rfl]
      simp only [hu1, SymState.toState_getMem, ghvSymZTail.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx20, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
    · rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 47) = 6008#64 from rfl]
      simp only [hu1, SymState.toState_getMem, ghvSymZTail.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx20, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
  have hro1 : RodataAt u1 := hro.of_memEqOutside hmemZT (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; decide)
  have hmeta := hro1.htMeta ly hly
  -- `[77..80]` ghvChInit
  have hsubCI : CodeAt image (base + BitVec.ofNat 64 (4 * 77)) ghvChInit := by
    simpa [ghvChInit, sliceCode] using CodeAt.sub hcode 77 4 (by decide)
  have hstCI := symRun_reloc ghvSymChInit ghvIndepChInit hsubCI u1 hu1pc
    (by simp only [Result.obligs, ghvSymChInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregZT, hx9, rodata_valid8_p ly 24 hly (by decide) (by decide),
          rodata_valid8_p ly 112 hly (by decide) (by decide), and_self])
  set u2 := ghvSymChInit.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 81) := by
    simp only [hu2, SymState.toState_pc, ghvSymChInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregCI : RegsPreserved [.x21, .x22, .x24, .x27] u1 u2 := SymState.regsPreserved ghvPresChInit u1 _
  have hmemCI : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil ghvMemChInit u1 _
  have hmem2_s : MemEqOutside [(0x1600, 0x1780)] s u2 := fun a ha => by rw [hmemCI, hmemZT a ha]
  have hreg_s2 : RegsPreserved [.x21, .x22, .x24, .x27] s u2 := fun r hr => by rw [hregCI r hr, hregZT]
  have hro2 : RodataAt u2 := hro.of_memEqOutside hmem2_s (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; decide)
  have hsig2 : SigInMem u2 p := hsig.of_memEqOutside hmem2_s
    (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
  have hwd2 : WotsDigsInMem u2 wdigs (htL ly) := hwd.of_memEqOutside hmem2_s (fun i hi r hr => by
    have ha : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    simp at hr; subst hr; rw [ha]; omega)
  have hs1i2 : u2.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs) :=
    (hmem2_s _ (by intro r hr; simp at hr; subst hr; decide)).trans hs1iMem
  have hbuf2 : WotsEndsInBufTail u2 [] :=
    ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun j h1 h2 h3 => (hmemCI _).trans (hbuf0.2 j h1 h2 h3)⟩
  -- `[81..110]` full chain loop
  have hloop := ghv_chain_loop_spec hcode hrc ly tree lf (step1Idx ly wdigs) (htChainOff ly) wdigs p
    hly hlf hv hs1i_lt rfl (htL ly - 1) 0 (htChainOff ly) [] (by omega) rfl (by simp)
    u2 hro2 hsig2 hwd2 hs1i2 hbuf2 hu2pc
    (by rw [hreg_s2 .x8 (by decide), hx8]) (by rw [hreg_s2 .x9 (by decide), hx9])
    (by rw [hreg_s2 .x18 (by decide), hx18]) (by rw [hreg_s2 .x19 (by decide), hx19])
    (by rw [hreg_s2 .x20 (by decide), hx20])
    (by simp [hu2, ghvSymChInit.res, RegFile.get, E.eval])
    (by simp [hu2, ghvSymChInit.res, RegFile.get, E.eval, hiMaskOf])
    (by rw [hreg_s2 .x23 (by decide), hx23])
    (by simp only [hu2, SymState.toState_getReg, ghvSymChInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregZT, hx9]; exact hmeta.2.2.2.1)
    (by simp only [hu2, SymState.toState_getReg, ghvSymChInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregZT, hx9, hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htChainNarrOff_eq ly hly])
  have hsumV : (∑ j ∈ Finset.range (htL ly), wotsNat wdigs (0 + j)) = htV ly := by
    simpa only [Nat.zero_add] using wotsValid_sum_range hv
  dsimp only at hloop
  rw [show htL ly - 1 + 1 = htL ly by omega, hsumV] at hloop
  have hstPre : Steps image s 8 8 u2 :=
    Steps.of_eq (hstZT.trans hstCI) (by simp [ghvSymZTail.res, ghvSymChInit.res])
      (by simp [ghvSymZTail.res, ghvSymChInit.res])
  have hsimLoop := SimRun.steps_then hstPre hloop
  -- `[111..120]` wireWotsLeaf ECALL via `CODE_hash_merge_m[16..19]` + `hout_nodem`
  have hsubLP : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) ghvLeafPre := by
    simpa [ghvLeafPre, sliceCode] using CodeAt.sub hcode 111 8 (by decide)
  refine SimRun.bind_to hsimLoop (k2 := 27) (fun u3 ends c1 hP1 _ => by
    obtain ⟨c1', ⟨hu3pc, hlenE, hu3_22, hbufU3, hregL, hmemL, hstL, hcycL, hblkL, hcalL⟩, _, hc1_eq⟩ := hP1
    have hreg_s3 : RegsPreserved ghvChainsClob s u3 :=
      (hreg_s2.mono (by decide)).trans (hregL.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem3_s : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s u3 := fun a ha => by
      rw [hmemL a ha, hmem2_s a (by intro r hr; simp at hr; subst hr; exact ha (0x1600, 0x1780) (by simp))]
    have hstLP := symRun_reloc ghvSymLeafPre ghvIndepLeafPre hsubLP u3 hu3pc
      (by simp only [Result.obligs, ghvSymLeafPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s3 .x20 (by decide), hx20,
            show accessValid (4096#64 + 1536#64) 8 = true by decide,
            show accessValid (4096#64 + 1544#64) 8 = true by decide, and_self])
    set u4 := ghvSymLeafPre.res.st.toState u3 _ with hu4
    have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 119) := by
      simp only [hu4, SymState.toState_pc, ghvSymLeafPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregLP : RegsPreserved [.x5, .x6, .x7, .x10, .x11] u3 u4 := SymState.regsPreserved ghvPresLeafPre u3 _
    have hmemLP : MemEqOutside [(0x1600, 0x1610)] u3 u4 := by
      apply SymState.memEqOutside u3 _
      intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
      simp only [ghvSymLeafPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, BinOp.eval, hreg_s3 .x20 (by decide), hx20] at this; omega)
    have hhi_lt24 : hiMaskOf ends < 2 ^ 24 :=
      lt_of_lt_of_le (hiMaskOf_lt_pow ends) (Nat.pow_le_pow_right (by decide) (by omega))
    have hbuf4 : WotsEndsInBuf u4 ends := by
      have hbuf3_full : WotsEndsInBuf u3 ends := wotsEndsInBuf_of_tail hbufU3 (by omega)
      refine ⟨fun i hi => ?_, fun j hj1 hj2 => ?_⟩
      · have h0 : (ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * i)).toNat = 0x1600 + 16 + 16 * i := by
          rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have h8 : (ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * i)).toNat = 0x1600 + 24 + 16 * i := by
          rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        exact ⟨(hmemLP _ (by intro r hr; simp at hr; subst hr; rw [h0]; omega)).trans (hbuf3_full.1 i hi).1,
               (hmemLP _ (by intro r hr; simp at hr; subst hr; rw [h8]; omega)).trans (hbuf3_full.1 i hi).2⟩
      · have hj : (ADDR_WBUF + BitVec.ofNat 64 (8 * j)).toNat = 0x1600 + 8 * j := by
          rw [BitVec.toNat_add, show ADDR_WBUF.toNat = 0x1600 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        exact (hmemLP _ (by intro r hr; simp at hr; subst hr; rw [hj]; omega)).trans (hbuf3_full.2 j hj1 hj2)
    have hu4_w0 : u4.getMem ADDR_WBUF = packHdr0 0 KIND_WOTS_LEAF ly lf 0 0 (hiMaskOf ends) := by
      simp only [hu4, SymState.toState_getMem, ghvSymLeafPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hreg_s3 .x19 (by decide), hreg_s3 .x20 (by decide), hx19, hx20, hu3_22, ADDR_WBUF,
        show (4096#64 : Word) + 1536#64 = 5632#64 from rfl,
        show (5632#64 : Word) + 8#64 = 5640#64 from rfl,
        show ((5640#64 : Word) == 5632#64) = false from rfl, beq_self_eq_true, ↓reduceIte,
        show (40#64 : Word).toNat % 64 = 40 from rfl]
      exact lyLfPack_wotsLeaf ly lf (hiMaskOf ends) hly hlf hhi_lt24
    have hu4_w1 : u4.getMem (ADDR_WBUF + 8#64) = BitVec.ofNat 64 tree := by
      simp only [hu4, SymState.toState_getMem, ghvSymLeafPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hreg_s3 .x18 (by decide), hreg_s3 .x20 (by decide), hx18, hx20, ADDR_WBUF,
        show (4096#64 : Word) + 1544#64 = 5632#64 + 8#64 from rfl, beq_self_eq_true, ↓reduceIte]
    have hf119 : fetch image u4 = some (.base (.JAL .x1 (-2940#21))) := by
      rw [CodeAt.fetch_at hcode 119 0xc84ff0ef#32 ghv_insn_119 u4 hu4pc]; rfl
    have hj119 := Steps.of_jal_ra hf119
    set u4j := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 (-2940#21)) with hu4j
    have hu4jpc : u4j.pc = (base - 0x9e0#64) + 64#64 := by
      rw [hu4j]; change u4.pc + signExtend21 (-2940#21) = _
      rw [hu4pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 119) + signExtend21 (-2940#21) = -0x9a0#64 by decide,
        BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
    have hu4j_ra : u4j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 120) := by
      rw [hu4j, jal_getReg_x1, hu4pc, BitVec.add_assoc,
        show BitVec.ofNat 64 (4 * 119) + 4#64 = BitVec.ofNat 64 (4 * 120) from rfl]
      exact bv_ret_align hcode 120
    have hregJ4 : RegsPreserved [.x1] u4 u4j := fun r hr => by rw [hu4j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
    have hecSim := hashMergeM_ecall_wotsLeaf_spec hhmm u4j hu4jpc ly tree lf ends (by omega)
      (by rw [hu4j, jal_getReg_ne _ _ _ (by decide)]; simp [hu4, ghvSymLeafPre.res, RegFile.get, E.eval])
      (by rw [hu4j, jal_getReg_ne _ _ _ (by decide)]; simp [hu4, ghvSymLeafPre.res, RegFile.get, E.eval, BinOp.eval, hreg_s3 .x20 (by decide), hx20, ADDR_WBUF])
      (by rw [hu4j, jal_getReg_ne _ _ _ (by decide)]; simp [hu4, ghvSymLeafPre.res, RegFile.get, E.eval])
      (by rw [hu4j, jal_getMem]; exact hu4_w0)
      (by rw [hu4j, jal_getMem]; exact hu4_w1)
      ⟨fun i hi => ⟨by rw [hu4j, jal_getMem]; exact (hbuf4.1 i hi).1, by rw [hu4j, jal_getMem]; exact (hbuf4.1 i hi).2⟩,
       fun j hj1 hj2 => by rw [hu4j, jal_getMem]; exact hbuf4.2 j hj1 hj2⟩
    have hstPre4 : Steps image u3 9 9 u4j :=
      Steps.of_eq (hstLP.trans hj119) (by simp [ghvSymLeafPre.res]) (by simp [ghvSymLeafPre.res])
    refine SimRun.bind_to (SimRun.steps_then hstPre4 hecSim) (k2 := 14) (fun u5 leafRaw c2 hP2 _ => by
      obtain ⟨c2', ⟨hu5pc, hm0, hm8, hm16, _, hregEc, hmemEc, hc2'_eq⟩, _, hc2_eq⟩ := hP2
      rw [hu4j_ra] at hu5pc
      have hf120 : fetch image u5 = some (.base (.JAL .x1 (-3060#21))) := by
        rw [CodeAt.fetch_at hcode 120 0xc0cff0ef#32 ghv_insn_120 u5 hu5pc]; rfl
      have hj120 := Steps.of_jal_ra hf120
      set u5j := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 (-3060#21)) with hu5j
      have hu5jpc : u5j.pc = base - 0xa14#64 := by
        rw [hu5j]; change u5.pc + signExtend21 (-3060#21) = _
        rw [hu5pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 120) + signExtend21 (-3060#21) = -0xa14#64 by decide,
          BitVec.sub_eq_add_neg]
      have hu5j_ra : u5j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 121) := by
        rw [hu5j, jal_getReg_x1, hu5pc, BitVec.add_assoc,
          show BitVec.ofNat 64 (4 * 120) + 4#64 = BitVec.ofNat 64 (4 * 121) from rfl]
        exact bv_ret_align hcode 121
      obtain ⟨t, hstHnm, htpc, ht10, ht11, ht12, hregHnm, hmemHnm⟩ :=
        houtNodeM_spec hhnm u5j hu5jpc leafRaw
          (by rw [hu5j, jal_getMem, hm0]) (by rw [hu5j, jal_getMem, hm8]) (by rw [hu5j, jal_getMem, hm16])
      rw [hu5j_ra] at htpc
      have hregJ5 : RegsPreserved [.x1] u5 u5j := fun r hr => by rw [hu5j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
      have hregAll : RegsPreserved ghvChainsClob s t :=
        ((((hreg_s3.trans (hregLP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregJ4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregEc.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregJ5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregHnm.mono (by decide)) (fun _ h => h) (fun _ h => h)
      refine (SimRun.of_steps_val (merkleNodeOf leafRaw) (Steps.of_eq (hj120.trans hstHnm) rfl rfl)).conseq le_rfl ?_
      rintro t' res' c3 ⟨rfl, rfl, rfl⟩ _
      refine ⟨htpc, ht10, ht11, ht12, inMerkle_nodeHiBit_zero (inMerkle_merkleNodeOf leafRaw), hregAll,
        fun a ha => by
          rw [hmemHnm, hu5j, jal_getMem,
              hmemEc a (by intro r hr; simp at hr; subst hr; rcases ha (0x1000, 0x1060) (by simp) with h | h <;> omega),
              hu4j, jal_getMem,
              hmemLP a (by intro r hr; simp at hr; subst hr; rcases ha (0x1600, 0x1780) (by simp) with h | h <;> omega),
              hmem3_s a ha],
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, ExecCost.zero, ORACLE_QUERY_RISCV_CYCLES]; omega,
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, ExecCost.zero, hblkL]; omega,
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, ExecCost.zero, hcalL]; omega⟩)
      (by omega))
    (by omega)

/-! ============================================================================
    SECTION 2: HT Merkle Climb Loop (`[128..161]`) & Top-Pair Exit (`[121..175]`)
    ============================================================================ -/

private def ghvMkInit : List (BitVec 32) := sliceCode CODE_golf_ht_verify 121 7
shrincs_block ghvSymMkInit := symRun {} ghvMkInit 0x1000#64 12
private theorem ghvIndepMkInit : allPcIndep ghvMkInit = true := rfl
private theorem ghvMemMkInit   : ghvSymMkInit.res.st.mem = [] := rfl
private theorem ghvPresMkInit  :
    regFilePreserved [.x5, .x19, .x21, .x22, .x24] ghvSymMkInit.res.st.regs = true := rfl

private def ghvSib0 : List (BitVec 32) := sliceCode CODE_golf_ht_verify 128 2
shrincs_block ghvSymSib0 := symRun {} ghvSib0 0x1000#64 6
private theorem ghvIndepSib0 : allPcIndep ghvSib0 = true := rfl
private theorem ghvMemSib0   : ghvSymSib0.res.st.mem = [] := rfl
private theorem ghvPresSib0  : regFilePreserved [.x5] ghvSymSib0.res.st.regs = true := rfl

private def ghvSibTop : List (BitVec 32) := sliceCode CODE_golf_ht_verify 130 5
shrincs_block ghvSymSibTop := symRun {} ghvSibTop 0x1000#64 10
private theorem ghvIndepSibTop : allPcIndep ghvSibTop = true := rfl
private theorem ghvMemSibTop   : ghvSymSibTop.res.st.mem = [] := rfl
private theorem ghvPresSibTop  : regFilePreserved [.x5, .x6, .x7] ghvSymSibTop.res.st.regs = true := rfl

private def ghvSibNarr : List (BitVec 32) := sliceCode CODE_golf_ht_verify 135 2
shrincs_block ghvSymSibNarr := symRun {} ghvSibNarr 0x1000#64 6
private theorem ghvIndepSibNarr : allPcIndep ghvSibNarr = true := rfl
private theorem ghvMemSibNarr   : ghvSymSibNarr.res.st.mem = [] := rfl
private theorem ghvPresSibNarr  : regFilePreserved [.x5, .x22] ghvSymSibNarr.res.st.regs = true := rfl

private def ghvMkOrdPre : List (BitVec 32) := sliceCode CODE_golf_ht_verify 137 8
shrincs_block ghvSymMkOrdPre := symRun {} ghvMkOrdPre 0x1000#64 14
private theorem ghvIndepMkOrdPre : allPcIndep ghvMkOrdPre = true := rfl
private theorem ghvMemMkOrdPre   : ghvSymMkOrdPre.res.st.mem = [] := rfl
private theorem ghvPresMkOrdPre  :
    regFilePreserved [.x6, .x12, .x13, .x14, .x15, .x16, .x17] ghvSymMkOrdPre.res.st.regs = true := rfl

private def ghvMkOrdSwap : List (BitVec 32) := sliceCode CODE_golf_ht_verify 145 6
shrincs_block ghvSymMkOrdSwap := symRun {} ghvMkOrdSwap 0x1000#64 10
private theorem ghvIndepMkOrdSwap : allPcIndep ghvMkOrdSwap = true := rfl
private theorem ghvMemMkOrdSwap   : ghvSymMkOrdSwap.res.st.mem = [] := rfl
private theorem ghvPresMkOrdSwap  :
    regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] ghvSymMkOrdSwap.res.st.regs = true := rfl

private def ghvMkHash : List (BitVec 32) := sliceCode CODE_golf_ht_verify 151 7
shrincs_block ghvSymMkHash := symRun {} ghvMkHash 0x1000#64 12
private theorem ghvIndepMkHash : allPcIndep ghvMkHash = true := rfl
private theorem ghvMemMkHash   : ghvSymMkHash.res.st.mem = [] := rfl
private theorem ghvPresMkHash  : regFilePreserved [.x5, .x10, .x11, .x19] ghvSymMkHash.res.st.regs = true := rfl

private def ghvMkEnd : List (BitVec 32) := sliceCode CODE_golf_ht_verify 160 2
shrincs_block ghvSymMkEnd := symRun {} ghvMkEnd 0x1000#64 6
private theorem ghvIndepMkEnd : allPcIndep ghvMkEnd = true := rfl
private theorem ghvMemMkEnd   : ghvSymMkEnd.res.st.mem = [] := rfl
private theorem ghvPresMkEnd  : regFilePreserved [.x21] ghvSymMkEnd.res.st.regs = true := rfl

private def ghvTopChk : List (BitVec 32) := sliceCode CODE_golf_ht_verify 162 3
shrincs_block ghvSymTopChk := symRun {} ghvTopChk 0x1000#64 8
private theorem ghvIndepTopChk : allPcIndep ghvTopChk = true := rfl
private theorem ghvMemTopChk   : ghvSymTopChk.res.st.mem = [] := rfl
private theorem ghvPresTopChk  : regFilePreserved [.x5, .x8] ghvSymTopChk.res.st.regs = true := rfl

private def ghvTopBr : List (BitVec 32) := sliceCode CODE_golf_ht_verify 165 2
shrincs_block ghvSymTopBr := symRun {} ghvTopBr 0x1000#64 6
private theorem ghvIndepTopBr : allPcIndep ghvTopBr = true := rfl
private theorem ghvMemTopBr   : ghvSymTopBr.res.st.mem = [] := rfl
private theorem ghvPresTopBr  : regFilePreserved [.x15] ghvSymTopBr.res.st.regs = true := rfl

private def ghvTopEven : List (BitVec 32) := sliceCode CODE_golf_ht_verify 167 3
shrincs_block ghvSymTopEven := symRun {} ghvTopEven 0x1000#64 8
private theorem ghvIndepTopEven : allPcIndep ghvTopEven = true := rfl
private theorem ghvMemTopEven   : ghvSymTopEven.res.st.mem = [] := rfl
private theorem ghvPresTopEven  : regFilePreserved [.x13, .x14] ghvSymTopEven.res.st.regs = true := rfl

private def ghvTopOdd : List (BitVec 32) := sliceCode CODE_golf_ht_verify 170 4
shrincs_block ghvSymTopOdd := symRun {} ghvTopOdd 0x1000#64 8
private theorem ghvIndepTopOdd : allPcIndep ghvTopOdd = true := rfl
private theorem ghvMemTopOdd   : ghvSymTopOdd.res.st.mem = [] := rfl
private theorem ghvPresTopOdd  : regFilePreserved [.x10, .x11, .x13, .x14] ghvSymTopOdd.res.st.regs = true := rfl

private def ghvNextLy : List (BitVec 32) := sliceCode CODE_golf_ht_verify 174 2
shrincs_block ghvSymNextLy := symRun {} ghvNextLy 0x1000#64 6
private theorem ghvIndepNextLy : allPcIndep ghvNextLy = true := rfl
private theorem ghvMemNextLy   : ghvSymNextLy.res.st.mem = [] := rfl
private theorem ghvPresNextLy  : regFilePreserved [.x9] ghvSymNextLy.res.st.regs = true := rfl

private def ghvMkIterClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x21, .x22]

def ghvClimbFinishClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x21, .x22, .x24]

/-! ### Single Climb Iteration (`[128..161]`) -/

private theorem ghv_mk_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hhmm : CodeAt image (base - 0x9e0#64) CODE_hash_merge_m)
    (hhnm : CodeAt image (base - 0xa14#64) CODE_hout_nodem)
    (ly tree k idx : Nat) (p : ParsedSig) (auth0 authTop cur : Node)
    (hly : ly < 4) (hk : k < htClimbN ly) (hidx : idx < 1024)
    (hcurHi : nodeHiBit cur = 0)
    (s : MachineState) (hsig : SigInMem s p)
    (ha0 : NodeAt s ADDR_AUTH0 auth0) (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 128))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx10 : s.getReg .x10 = nodeLo0 cur)
    (hx11 : s.getReg .x11 = nodeLo1 cur)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx)
    (hx20 : s.getReg .x20 = 0x1000#64)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 k)
    (hx22 : s.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * (htMerkleNarrOff ly + (if k = 0 then 0 else k - 1))))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (htClimbN ly))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 ly <<< 12) :
    let sib := (htAuthList p auth0 authTop ly).getD k 0
    let left := if idx % 2 = 0 then cur else sib
    let right := if idx % 2 = 0 then sib else cur
    let s6' := htMerkleNarrOff ly + (if k = 0 ∨ (ly = 3 ∧ k = 8) then (if k = 0 then 0 else k - 1) else k)
    SimRun image s
      (do let hv ← hQuery (wireH ly tree (idx / 2) k left right)
          pure (merkleNodeOf hv, hv)) 67
      (fun t res c =>
        t.pc = (if k + 1 < htClimbN ly then base + BitVec.ofNat 64 (4 * 128) else base + BitVec.ofNat 64 (4 * 162)) ∧
        t.getReg .x10 = nodeLo0 res.1 ∧ t.getReg .x11 = nodeLo1 res.1 ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        nodeHiBit res.1 = 0 ∧
        t.getReg .x19 = BitVec.ofNat 64 (idx / 2) ∧
        t.getReg .x21 = BitVec.ofNat 64 (k + 1) ∧
        t.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * s6') ∧
        t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = res.2.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = res.2.extractLsb' 192 64 ∧
        RegsPreserved ghvMkIterClob s t ∧
        MemEqOutside [(0x1000, 0x1060)] s t ∧
        c.steps ≤ 67 ∧ c.cycles ≤ 199 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  intro sib left right s6'
  have hcl9 : htClimbN ly ≤ 9 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hsubS0 : CodeAt image (base + BitVec.ofNat 64 (4 * 128)) ghvSib0 := by
    simpa [ghvSib0, sliceCode] using CodeAt.sub hcode 128 2 (by decide)
  have hsubST : CodeAt image (base + BitVec.ofNat 64 (4 * 130)) ghvSibTop := by
    simpa [ghvSibTop, sliceCode] using CodeAt.sub hcode 130 5 (by decide)
  have hsubSN : CodeAt image (base + BitVec.ofNat 64 (4 * 135)) ghvSibNarr := by
    simpa [ghvSibNarr, sliceCode] using CodeAt.sub hcode 135 2 (by decide)
  have hsubOP : CodeAt image (base + BitVec.ofNat 64 (4 * 137)) ghvMkOrdPre := by
    simpa [ghvMkOrdPre, sliceCode] using CodeAt.sub hcode 137 8 (by decide)
  have hsubOS : CodeAt image (base + BitVec.ofNat 64 (4 * 145)) ghvMkOrdSwap := by
    simpa [ghvMkOrdSwap, sliceCode] using CodeAt.sub hcode 145 6 (by decide)
  have hsubMH : CodeAt image (base + BitVec.ofNat 64 (4 * 151)) ghvMkHash := by
    simpa [ghvMkHash, sliceCode] using CodeAt.sub hcode 151 7 (by decide)
  have hsubME : CodeAt image (base + BitVec.ofNat 64 (4 * 160)) ghvMkEnd := by
    simpa [ghvMkEnd, sliceCode] using CodeAt.sub hcode 160 2 (by decide)
  -- Step 1: `[128..136]` resolve sibling pointer `sibAddr` in `x5` and update `x22`
  have hsibSel : ∃ u1 : MachineState, ∃ stS : Nat, ∃ sibAddr : Word,
      stS ≤ 9 ∧ Steps image s stS stS u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 137) ∧
      u1.getReg .x5 = sibAddr ∧
      u1.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * s6') ∧
      NodeAt s sibAddr sib ∧
      accessValid sibAddr 8 = true ∧ accessValid (sibAddr + 8#64) 8 = true ∧ accessValid (sibAddr + 16#64) 8 = true ∧
      RegsPreserved [.x5, .x6, .x7, .x22] s u1 ∧ (∀ a, u1.getMem a = s.getMem a) := by
    have hstS0 := symRun_reloc ghvSymSib0 ghvIndepSib0 hsubS0 s hpc
      (by simp [Result.obligs, ghvSymSib0.res, Oblig.all])
    set u0 := ghvSymSib0.res.st.toState s _ with hu0
    have hregS0 : RegsPreserved [.x5] s u0 := SymState.regsPreserved ghvPresSib0 s _
    have hmemS0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil ghvMemSib0 s _
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨u0, 2, ADDR_AUTH0, by decide,
        Steps.of_eq hstS0 (by simp [ghvSymSib0.res]) (by simp [ghvSymSib0.res]),
        by simp only [hu0, SymState.toState_pc, ghvSymSib0.res, E.eval, CmpOp.eval, hx21,
             show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        by simp [hu0, ghvSymSib0.res, RegFile.get, E.eval, BinOp.eval, hx20, ADDR_AUTH0],
        by rw [hregS0 .x22 (by decide), hx22]; simp [s6'],
        by simpa only [sib, htAuthList_getD_0] using ha0,
        by decide, by decide, by decide, hregS0.mono (by decide), hmemS0⟩
    · have hk_ne0 : (BitVec.ofNat 64 k == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hk0 this
      have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 130) := by
        simp only [hu0, SymState.toState_pc, ghvSymSib0.res, E.eval, CmpOp.eval, hx21,
          hk_ne0, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstST := symRun_reloc ghvSymSibTop ghvIndepSibTop hsubST u0 hu0pc
        (by simp [Result.obligs, ghvSymSibTop.res, Oblig.all])
      set u0a := ghvSymSibTop.res.st.toState u0 _ with hu0a
      have hregST : RegsPreserved [.x5, .x6, .x7] u0 u0a := SymState.regsPreserved ghvPresSibTop u0 _
      have hmemST : ∀ a, u0a.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil ghvMemSibTop, hmemS0]
      have hcmp := bv_or_sub3_sub8_eq_zero ly k hly (by omega)
      by_cases htop : ly = 3 ∧ k = 8
      · obtain ⟨rfl, rfl⟩ := htop
        refine ⟨u0a, 7, ADDR_AUTH_TOP, by decide,
          Steps.of_eq (hstS0.trans hstST) (by simp [ghvSymSib0.res, ghvSymSibTop.res])
            (by simp [ghvSymSib0.res, ghvSymSibTop.res]),
          by simp only [hu0a, SymState.toState_pc, ghvSymSibTop.res, E.eval, BinOp.eval, CmpOp.eval,
               hregS0 .x8 (by decide), hregS0 .x21 (by decide), hx8, hx21, hcmp, decide_true, ↓reduceIte]
             exact bv_reloc_off base _ _ _ rfl,
          by simp [hu0a, ghvSymSibTop.res, RegFile.get, E.eval, BinOp.eval, hregS0 .x20 (by decide), hx20, ADDR_AUTH_TOP],
          by rw [hregST .x22 (by decide), hregS0 .x22 (by decide), hx22]; simp [s6'],
          by simpa only [sib, htAuthList_getD_top3] using haT,
          by decide, by decide, by decide,
          (hregS0.mono (by decide)).trans (hregST.mono (by decide)) (fun _ h => h) (fun _ h => h),
          hmemST⟩
      · have hu0apc : u0a.pc = base + BitVec.ofNat 64 (4 * 135) := by
          simp only [hu0a, SymState.toState_pc, ghvSymSibTop.res, E.eval, BinOp.eval, CmpOp.eval,
            hregS0 .x8 (by decide), hregS0 .x21 (by decide), hx8, hx21, hcmp, htop,
            decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hstSN := symRun_reloc ghvSymSibNarr ghvIndepSibNarr hsubSN u0a hu0apc
          (by simp [Result.obligs, ghvSymSibNarr.res, Oblig.all])
        set u1 := ghvSymSibNarr.res.st.toState u0a _ with hu1
        have hregSN : RegsPreserved [.x5, .x22] u0a u1 := SymState.regsPreserved ghvPresSibNarr u0a _
        set slot := htMerkleNarrOff ly + (k - 1)
        have hslot_eq : slot = 134 + (htMerkleOff ly + (k - 1)) := by
          dsimp only [slot]; rw [htMerkleNarrOff_eq ly hly]; omega
        have hidx_lt : htMerkleOff ly + (k - 1) < N_MERKLE_UNCARRY := by
          rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
            (simp [htClimbN, htHeight, htMerkleOff, N_MERKLE_UNCARRY] at hk htop ⊢; omega)
        have hslot_lt : slot < 171 := by unfold N_MERKLE_UNCARRY at hidx_lt; omega
        have htoNat : (ADDR_NARR + BitVec.ofNat 64 (32 * slot)).toNat = 0x2000 + 32 * slot := by
          rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have hnode : NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * slot)) sib := by
          dsimp only [sib]; rw [htAuthList_getD_mid p auth0 authTop hly (by omega) hk htop, hslot_eq]
          exact hsig.merkle ⟨htMerkleOff ly + (k - 1), hidx_lt⟩
        have hs6_eq : s6' = slot + 1 := by simp [s6', slot, hk0, htop]; omega
        refine ⟨u1, 9, ADDR_NARR + BitVec.ofNat 64 (32 * slot), le_rfl,
          Steps.of_eq (hstS0.trans (hstST.trans hstSN))
            (by simp [ghvSymSib0.res, ghvSymSibTop.res, ghvSymSibNarr.res])
            (by simp [ghvSymSib0.res, ghvSymSibTop.res, ghvSymSibNarr.res]),
          by simp only [hu1, SymState.toState_pc, ghvSymSibNarr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hu1, SymState.toState_getReg, ghvSymSibNarr.res, RegFile.get, E.eval, BinOp.eval,
               hregST .x22 (by decide), hregS0 .x22 (by decide), hx22, hk0, ↓reduceIte, BitVec.add_zero]; rfl,
          by simp only [hu1, SymState.toState_getReg, ghvSymSibNarr.res, RegFile.get, E.eval, BinOp.eval,
               hregST .x22 (by decide), hregS0 .x22 (by decide), hx22, hk0, ↓reduceIte, hs6_eq, slot]
             rw [BitVec.add_assoc, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
             exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega),
          hnode,
          accessValid_of_nat _ 8 (by rw [htoNat]; unfold MEMORY_BYTES; omega) (by rw [htoNat]; omega),
          accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, htoNat, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES; omega)
            (by rw [BitVec.toNat_add, htoNat, show (8#64 : Word).toNat = 8 from rfl]; omega),
          accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, htoNat, show (16#64 : Word).toNat = 16 from rfl]; unfold MEMORY_BYTES; omega)
            (by rw [BitVec.toNat_add, htoNat, show (16#64 : Word).toNat = 16 from rfl]; omega),
          ((hregS0.mono (by decide)).trans (hregST.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
            (hregSN.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil ghvMemSibNarr, hmemST]⟩
  obtain ⟨u1, stS, sibAddr, hstS_le, hstS, hu1pc, hu1_5, hu1_22, hsibNode, hv0, hv8, hv16, hreg1, hmem1⟩ := hsibSel
  -- Step 2: `[137..150]` order `(left, right)` into `a2..a7`
  have hstOP := symRun_reloc ghvSymMkOrdPre ghvIndepMkOrdPre hsubOP u1 hu1pc
    (by simp only [Result.obligs, ghvSymMkOrdPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_5, BitVec.add_zero, hv0, hv8, hv16, and_self])
  set u1p := ghvSymMkOrdPre.res.st.toState u1 _ with hu1p
  have hregOP : RegsPreserved [.x6, .x12, .x13, .x14, .x15, .x16, .x17] u1 u1p :=
    SymState.regsPreserved ghvPresMkOrdPre u1 _
  have hmemOP : ∀ a, u1p.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil ghvMemMkOrdPre, hmem1]
  have hord : ∃ u2 : MachineState, ∃ stO : Nat, stO ≤ 14 ∧
      Steps image u1 stO stO u2 ∧ u2.pc = base + BitVec.ofNat 64 (4 * 151) ∧
      u2.getReg .x12 = nodeLo0 left ∧ u2.getReg .x13 = nodeLo1 left ∧ u2.getReg .x14 = BitVec.ofNat 64 (nodeHiBit left) ∧
      u2.getReg .x15 = nodeLo0 right ∧ u2.getReg .x16 = nodeLo1 right ∧ u2.getReg .x17 = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x6, .x12, .x13, .x14, .x15, .x16, .x17] u1 u2 ∧ (∀ a, u2.getMem a = s.getMem a) := by
    by_cases hev : idx % 2 = 0
    · refine ⟨u1p, 8, by decide, Steps.of_eq hstOP (by simp [ghvSymMkOrdPre.res]) (by simp [ghvSymMkOrdPre.res]),
        by simp only [hu1p, SymState.toState_pc, ghvSymMkOrdPre.res, E.eval, BinOp.eval, CmpOp.eval,
             hreg1 .x19 (by decide), hx19, bv_ofNat_and1_eq0 idx (by omega), hev, decide_true, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        by simp [hu1p, ghvSymMkOrdPre.res, RegFile.get, E.eval, hreg1 .x10 (by decide), hx10, left, hev],
        by simp [hu1p, ghvSymMkOrdPre.res, RegFile.get, E.eval, hreg1 .x11 (by decide), hx11, left, hev],
        by simp [hu1p, ghvSymMkOrdPre.res, RegFile.get, E.eval, left, hev, hcurHi],
        by simp [hu1p, ghvSymMkOrdPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.1, right, hev],
        by simp [hu1p, ghvSymMkOrdPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.2.1, right, hev],
        by simp [hu1p, ghvSymMkOrdPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.2.2, right, hev],
        hregOP, hmemOP⟩
    · have hu1ppc : u1p.pc = base + BitVec.ofNat 64 (4 * 145) := by
        simp only [hu1p, SymState.toState_pc, ghvSymMkOrdPre.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg1 .x19 (by decide), hx19, bv_ofNat_and1_eq0 idx (by omega), hev, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstOS := symRun_reloc ghvSymMkOrdSwap ghvIndepMkOrdSwap hsubOS u1p hu1ppc
        (by simp [Result.obligs, ghvSymMkOrdSwap.res, Oblig.all])
      set u2 := ghvSymMkOrdSwap.res.st.toState u1p _ with hu2
      have hregOS : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u1p u2 :=
        SymState.regsPreserved ghvPresMkOrdSwap u1p _
      have hu1p_15 : u1p.getReg .x15 = nodeLo0 sib := by
        simp [hu1p, ghvSymMkOrdPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.1]
      have hu1p_16 : u1p.getReg .x16 = nodeLo1 sib := by
        simp [hu1p, ghvSymMkOrdPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.2.1]
      have hu1p_17 : u1p.getReg .x17 = BitVec.ofNat 64 (nodeHiBit sib) := by
        simp [hu1p, ghvSymMkOrdPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.2.2]
      refine ⟨u2, 14, le_rfl, Steps.of_eq (hstOP.trans hstOS)
          (by simp [ghvSymMkOrdPre.res, ghvSymMkOrdSwap.res]) (by simp [ghvSymMkOrdPre.res, ghvSymMkOrdSwap.res]),
        by simp only [hu2, SymState.toState_pc, ghvSymMkOrdSwap.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu2, ghvSymMkOrdSwap.res, RegFile.get, E.eval, hu1p_15, left, hev],
        by simp [hu2, ghvSymMkOrdSwap.res, RegFile.get, E.eval, hu1p_16, left, hev],
        by simp [hu2, ghvSymMkOrdSwap.res, RegFile.get, E.eval, hu1p_17, left, hev],
        by simp [hu2, ghvSymMkOrdSwap.res, RegFile.get, E.eval, hregOP .x10 (by decide), hreg1 .x10 (by decide), hx10, right, hev],
        by simp [hu2, ghvSymMkOrdSwap.res, RegFile.get, E.eval, hregOP .x11 (by decide), hreg1 .x11 (by decide), hx11, right, hev],
        by simp [hu2, ghvSymMkOrdSwap.res, RegFile.get, E.eval, right, hev, hcurHi],
        hregOP.trans (hregOS.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil ghvMemMkOrdSwap, hmemOP]⟩
  obtain ⟨u2, stO, hstO_le, hstO, hu2pc, hu2_12, hu2_13, hu2_14, hu2_15, hu2_16, hu2_17, hregO, hmemO⟩ := hord
  -- Step 3: `[151..157]` build `wireH` header + `[158]` jal hash_merge_m
  have hstMH := symRun_reloc ghvSymMkHash ghvIndepMkHash hsubMH u2 hu2pc
    (by simp [Result.obligs, ghvSymMkHash.res, Oblig.all])
  set u3 := ghvSymMkHash.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 158) := by
    simp only [hu3, SymState.toState_pc, ghvSymMkHash.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregMH : RegsPreserved [.x5, .x10, .x11, .x19] u2 u3 := SymState.regsPreserved ghvPresMkHash u2 _
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil ghvMemMkHash, hmemO]
  have hu3_19 : u3.getReg .x19 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu3, SymState.toState_getReg, ghvSymMkHash.res, RegFile.get, E.eval, BinOp.eval,
      hregO .x19 (by decide), hreg1 .x19 (by decide), hx19, show (1#64 : Word).toNat % 64 = 1 from rfl]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  have hf158 : fetch image u3 = some (.base (.JAL .x1 (-3160#21))) := by
    rw [CodeAt.fetch_at hcode 158 0xba8ff0ef#32 ghv_insn_158 u3 hu3pc]; rfl
  have hj158 := Steps.of_jal_ra hf158
  set u3j := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 (-3160#21)) with hu3j
  have hu3jpc : u3j.pc = base - 0x9e0#64 := by
    rw [hu3j]; change u3.pc + signExtend21 (-3160#21) = _
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 158) + signExtend21 (-3160#21) = -0x9e0#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu3j_ra : u3j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 159) := by
    rw [hu3j, jal_getReg_x1, hu3pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 158) + 4#64 = BitVec.ofNat 64 (4 * 159) from rfl]
    exact bv_ret_align hcode 159
  have hhmm_sim := hashMergeM_spec hhmm u3j hu3jpc KIND_H_HT ly tree (idx / 2) k left right
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu3, SymState.toState_getReg, ghvSymMkHash.res, RegFile.get, E.eval, BinOp.eval,
          hregO .x19 (by decide), hregO .x21 (by decide), hregO .x25 (by decide),
          hreg1 .x19 (by decide), hreg1 .x21 (by decide), hreg1 .x25 (by decide),
          hx19, hx21, hx25, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (16#64 : Word).toNat % 64 = 16 from rfl, show (28#64 : Word).toNat % 64 = 28 from rfl,
          bv_shr_ofNat_eq idx 1 (by omega)]
        exact packHdr0_hHt_golf ly (idx / 2) k hly (by omega) (by omega))
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]
        simp [hu3, ghvSymMkHash.res, RegFile.get, E.eval, hregO .x18 (by decide), hreg1 .x18 (by decide), hx18])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x12 (by decide), hu2_12])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x13 (by decide), hu2_13])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x14 (by decide), hu2_14])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x15 (by decide), hu2_15])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x16 (by decide), hu2_16])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x17 (by decide), hu2_17])
  have hstPre : Steps image s (stS + stO + 8) (stS + stO + 8) u3j :=
    Steps.of_eq (hstS.trans (hstO.trans (hstMH.trans hj158)))
      (by simp [ghvSymMkHash.res]; omega) (by simp [ghvSymMkHash.res]; omega)
  have hregJ3 : RegsPreserved [.x1] u3 u3j := fun r hr => by rw [hu3j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  -- Step 4: `[159..161]` jal hout_nodem + ghvMkEnd
  refine SimRun.bind_to (SimRun.steps_then hstPre hhmm_sim) (k2 := 16) (fun u4 hv c1 hP1 _ => by
    obtain ⟨c1', ⟨hu4pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, hc1'_eq⟩, _, hc1_eq⟩ := hP1
    rw [hu3j_ra] at hu4pc
    have hreg_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x22] s u4 :=
      ((((hreg1.mono (by decide)).trans (hregO.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregMH.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregJ3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregHM.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hf159 : fetch image u4 = some (.base (.JAL .x1 (-3216#21))) := by
      rw [CodeAt.fetch_at hcode 159 0xb70ff0ef#32 ghv_insn_159 u4 hu4pc]; rfl
    have hj159 := Steps.of_jal_ra hf159
    set u4j := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 (-3216#21)) with hu4j
    have hu4jpc : u4j.pc = base - 0xa14#64 := by
      rw [hu4j]; change u4.pc + signExtend21 (-3216#21) = _
      rw [hu4pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 159) + signExtend21 (-3216#21) = -0xa14#64 by decide,
        BitVec.sub_eq_add_neg]
    have hu4j_ra : u4j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 160) := by
      rw [hu4j, jal_getReg_x1, hu4pc, BitVec.add_assoc,
        show BitVec.ofNat 64 (4 * 159) + 4#64 = BitVec.ofNat 64 (4 * 160) from rfl]
      exact bv_ret_align hcode 160
    obtain ⟨u5, hstHnm, hu5pc, hu5_10, hu5_11, hu5_12, hregHnm, hmemHnm⟩ :=
      houtNodeM_spec hhnm u4j hu4jpc hv
        (by rw [hu4j, jal_getMem, hm0]) (by rw [hu4j, jal_getMem, hm8]) (by rw [hu4j, jal_getMem, hm16])
    rw [hu4j_ra] at hu5pc
    have hstME := symRun_reloc ghvSymMkEnd ghvIndepMkEnd hsubME u5 hu5pc
      (by simp [Result.obligs, ghvSymMkEnd.res, Oblig.all])
    set t := ghvSymMkEnd.res.st.toState u5 _ with ht
    have hregME : RegsPreserved [.x21] u5 t := SymState.regsPreserved ghvPresMkEnd u5 _
    have hmemT4 : ∀ a, t.getMem a = u4.getMem a := fun a => by
      rw [SymState.memEq_of_nil ghvMemMkEnd, hmemHnm, hu4j, jal_getMem]
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
    have hult : (BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 (htClimbN ly)) = decide (k + 1 < htClimbN ly) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hstPost : Steps image u4 16 19 t :=
      Steps.of_eq (hj159.trans (hstHnm.trans hstME)) (by simp [ghvSymMkEnd.res]) (by simp [ghvSymMkEnd.res])
    have hregJ4 : RegsPreserved [.x1] u4 u4j := fun r hr => by rw [hu4j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
    have hregAll : RegsPreserved ghvMkIterClob s t :=
      (((hreg_s4.mono (by decide)).trans (hregJ4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregHnm.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregME.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu4j_21 : u4j.getReg .x21 = u4.getReg .x21 := by rw [hu4j]; exact jal_getReg_ne _ _ _ (by decide)
    have hu4j_24 : u4j.getReg .x24 = u4.getReg .x24 := by rw [hu4j]; exact jal_getReg_ne _ _ _ (by decide)
    refine (SimRun.of_steps_val (merkleNodeOf hv, hv) hstPost).conseq le_rfl ?_
    rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_,
      by rw [hregME .x10 (by decide), hu5_10],
      by rw [hregME .x11 (by decide), hu5_11],
      by rw [hregME .x12 (by decide), hu5_12],
      inMerkle_nodeHiBit_zero (inMerkle_merkleNodeOf hv),
      by rw [hregME .x19 (by decide), hregHnm .x19 (by decide), hu4j, jal_getReg_ne _ _ _ (by decide),
             hregHM .x19 (by decide), hu3j, jal_getReg_ne _ _ _ (by decide), hu3_19],
      by simp only [ht, SymState.toState_getReg, ghvSymMkEnd.res, RegFile.get, E.eval, BinOp.eval,
           hregHnm .x21 (by decide), hu4j_21, hreg_s4 .x21 (by decide), hx21, hadd1],
      by rw [hregME .x22 (by decide), hregHnm .x22 (by decide), hu4j, jal_getReg_ne _ _ _ (by decide),
             hregHM .x22 (by decide), hu3j, jal_getReg_ne _ _ _ (by decide),
             hregMH .x22 (by decide), hregO .x22 (by decide), hu1_22],
      by rw [hmemT4]; exact hm0,
      by rw [hmemT4]; exact hm8,
      by rw [hmemT4]; exact hm16,
      by rw [hmemT4]; exact hm24,
      hregAll,
      fun a ha => by rw [hmemT4, hmemHM a (by simpa [hashBufRange] using ha), hu3j, jal_getMem, hmem3],
      by simp only [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero]; omega,
      by simp only [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero, ORACLE_QUERY_RISCV_CYCLES]; omega,
      by simp only [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero],
      by simp only [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero]⟩
    · simp only [ht, SymState.toState_pc, ghvSymMkEnd.res, E.eval, BinOp.eval, CmpOp.eval,
        hregHnm .x21 (by decide), hregHnm .x24 (by decide), hu4j_21, hu4j_24,
        hreg_s4 .x21 (by decide), hreg_s4 .x24 (by decide), hx21, hx24, hadd1, hult]
      by_cases hn : k + 1 < htClimbN ly
      · simp only [hn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
    (by omega)

/-! ### Full Climb Loop (`[128..161]`) by Induction on `rem` -/

private theorem ghv_mk_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hhmm : CodeAt image (base - 0x9e0#64) CODE_hash_merge_m)
    (hhnm : CodeAt image (base - 0xa14#64) CODE_hout_nodem)
    (ly tree : Nat) (p : ParsedSig) (auth0 authTop : Node) (hly : ly < 4) :
    ∀ rem k idx (cur : Node) (lastRaw : BitVec 256),
      k + (rem + 1) = htClimbN ly → idx < 1024 → nodeHiBit cur = 0 →
      ∀ s : MachineState, SigInMem s p → NodeAt s ADDR_AUTH0 auth0 → NodeAt s ADDR_AUTH_TOP authTop →
        s.pc = base + BitVec.ofNat 64 (4 * 128) →
        s.getReg .x8 = BitVec.ofNat 64 ly →
        s.getReg .x10 = nodeLo0 cur →
        s.getReg .x11 = nodeLo1 cur →
        s.getReg .x18 = BitVec.ofNat 64 tree →
        s.getReg .x19 = BitVec.ofNat 64 idx →
        s.getReg .x20 = 0x1000#64 →
        s.getReg .x21 = BitVec.ofNat 64 k →
        s.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * (htMerkleNarrOff ly + (if k = 0 then 0 else k - 1))) →
        s.getReg .x24 = BitVec.ofNat 64 (htClimbN ly) →
        s.getReg .x25 = BitVec.ofNat 64 ly <<< 12 →
        SimRun image s (htVerifyClimbM ly tree (htAuthList p auth0 authTop ly) (rem + 1) k idx cur lastRaw)
          (67 * (rem + 1))
          (fun t res c =>
            t.pc = base + BitVec.ofNat 64 (4 * 162) ∧
            t.getReg .x10 = nodeLo0 res.1 ∧ t.getReg .x11 = nodeLo1 res.1 ∧
            t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            nodeHiBit res.1 = 0 ∧
            t.getReg .x19 = BitVec.ofNat 64 (idx / 2 ^ (rem + 1)) ∧
            t.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * (htMerkleNarrOff ly + (if ly = 3 then 7 else htHeight ly - 2))) ∧
            t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
            t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64 ∧
            t.getMem (ADDR_HOUT + 16#64) = res.2.extractLsb' 128 64 ∧
            t.getMem (ADDR_HOUT + 24#64) = res.2.extractLsb' 192 64 ∧
            RegsPreserved ghvMkIterClob s t ∧
            MemEqOutside [(0x1000, 0x1060)] s t ∧
            c.steps ≤ 67 * (rem + 1) ∧ c.cycles ≤ 199 * (rem + 1) ∧
            c.blocks = rem + 1 ∧ c.calls = rem + 1) := by
  intro rem; induction rem with
  | zero =>
    intro k idx cur lastRaw hk hidx hcurHi s hsig ha0 haT hpc hx8 hx10 hx11 hx18 hx19 hx20 hx21 hx22 hx24 hx25
    have hstep := ghv_mk_iter_spec hcode hhmm hhnm ly tree k idx p auth0 authTop cur hly (by omega) hidx hcurHi
      s hsig ha0 haT hpc hx8 hx10 hx11 hx18 hx19 hx20 hx21 hx22 hx24 hx25
    have hcomp : htVerifyClimbM ly tree (htAuthList p auth0 authTop ly) 1 k idx cur lastRaw =
        (do let hv ← hQuery (wireH ly tree (idx / 2) k
              (if idx % 2 = 0 then cur else (htAuthList p auth0 authTop ly).getD k 0)
              (if idx % 2 = 0 then (htAuthList p auth0 authTop ly).getD k 0 else cur))
            pure (merkleNodeOf hv, hv)) := by
      simp [htVerifyClimbM]
    rw [hcomp]
    refine hstep.conseq (by omega) ?_
    rintro t res c ⟨htpc, h10, h11, h12, hhi, h19, _, h22, hm0, hm8, hm16, hm24, hreg, hmem, hst, hcyc, hblk, hcal⟩ _
    rw [if_neg (by omega : ¬(k + 1 < htClimbN ly))] at htpc
    have hs6_fin : (if k = 0 ∨ ly = 3 ∧ k = 8 then if k = 0 then 0 else k - 1 else k) =
        (if ly = 3 then 7 else htHeight ly - 2) := by
      rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl
      · have hk8 : k = 8 := by change k + 1 = 9 at hk; omega
        subst hk8; decide
      · have hk8 : k = 8 := by change k + 1 = 9 at hk; omega
        subst hk8; decide
      · have hk7 : k = 7 := by change k + 1 = 8 at hk; omega
        subst hk7; decide
      · have hk8 : k = 8 := by change k + 1 = 9 at hk; omega
        subst hk8; decide
    rw [hs6_fin] at h22
    refine ⟨htpc, h10, h11, h12, hhi, by simpa using h19, h22, hm0, hm8, hm16, hm24, hreg, hmem,
      by omega, by omega, hblk, hcal⟩
  | succ rem ih =>
    intro k idx cur lastRaw hk hidx hcurHi s hsig ha0 haT hpc hx8 hx10 hx11 hx18 hx19 hx20 hx21 hx22 hx24 hx25
    have hstep := ghv_mk_iter_spec hcode hhmm hhnm ly tree k idx p auth0 authTop cur hly (by omega) hidx hcurHi
      s hsig ha0 haT hpc hx8 hx10 hx11 hx18 hx19 hx20 hx21 hx22 hx24 hx25
    have hcomp : htVerifyClimbM ly tree (htAuthList p auth0 authTop ly) (rem + 2) k idx cur lastRaw =
        (do let hv ← hQuery (wireH ly tree (idx / 2) k
              (if idx % 2 = 0 then cur else (htAuthList p auth0 authTop ly).getD k 0)
              (if idx % 2 = 0 then (htAuthList p auth0 authTop ly).getD k 0 else cur))
            pure (merkleNodeOf hv, hv)) >>= fun r =>
          htVerifyClimbM ly tree (htAuthList p auth0 authTop ly) (rem + 1) (k + 1) (idx / 2) r.1 r.2 := by
      simp [htVerifyClimbM, bind_assoc]
    rw [hcomp]
    refine SimRun.bind_to hstep (k2 := 67 * (rem + 1)) (fun u r c1 hP1 _ => by
      obtain ⟨hupc, hu10, hu11, _, hrHi, hu19, hu21, hu22, _, _, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
      rw [if_pos (by omega : k + 1 < htClimbN ly)] at hupc
      have hsigU : SigInMem u p := hsig.of_memEqOutside hmem1
        (by intro rng hr; simp at hr; subst hr; decide) (by intro rng hr; simp at hr; subst hr; decide)
      have ha0U : NodeAt u ADDR_AUTH0 auth0 := ha0.of_memEqOutside hmem1
        (by intro rng hr; simp at hr; subst hr; decide)
        (by intro rng hr; simp at hr; subst hr; decide)
        (by intro rng hr; simp at hr; subst hr; decide)
      have haTU : NodeAt u ADDR_AUTH_TOP authTop := haT.of_memEqOutside hmem1
        (by intro rng hr; simp at hr; subst hr; decide)
        (by intro rng hr; simp at hr; subst hr; decide)
        (by intro rng hr; simp at hr; subst hr; decide)
      have hs6_nxt : (if k = 0 ∨ ly = 3 ∧ k = 8 then if k = 0 then 0 else k - 1 else k) =
          (if k + 1 = 0 then 0 else k + 1 - 1) := by
        have hnot8 : ¬(ly = 3 ∧ k = 8) := by
          rintro ⟨rfl, rfl⟩; simp [htClimbN] at hk; omega
        simp [hnot8]; split_ifs <;> omega
      rw [hs6_nxt] at hu22
      have htail := ih (k + 1) (idx / 2) r.1 r.2 (by omega) (by omega) hrHi u hsigU ha0U haTU hupc
        (by rw [hreg1 .x8 (by decide), hx8]) hu10 hu11
        (by rw [hreg1 .x18 (by decide), hx18]) hu19
        (by rw [hreg1 .x20 (by decide), hx20]) hu21 hu22
        (by rw [hreg1 .x24 (by decide), hx24]) (by rw [hreg1 .x25 (by decide), hx25])
      refine htail.conseq le_rfl ?_
      rintro t res c2 ⟨htpc, h10, h11, h12, hhi, h19, h22, hm0, hm8, hm16, hm24, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
      have hdiv : (idx / 2) / 2 ^ (rem + 1) = idx / 2 ^ (rem + 2) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hdiv] at h19
      refine ⟨htpc, h10, h11, h12, hhi, h19, h22, hm0, hm8, hm16, hm24,
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2,
        by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add, hblk1, hblk2]; omega, by simp only [ExecCost.add, hcal1, hcal2]; omega⟩)
      (by omega)

/-! ### Complete `[121..175]` Spec (`ghvMkInit` + `ghv_mk_loop` + top pair / `hv_ret`) -/

theorem ghv_climb_finish_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hhmm : CodeAt image (base - 0x9e0#64) CODE_hash_merge_m)
    (hhnm : CodeAt image (base - 0xa14#64) CODE_hout_nodem)
    (ly tree lf : Nat) (p : ParsedSig) (auth0 authTop leafM : Node)
    (hly : ly < 4) (hlf : lf < 2 ^ (htHeight ly)) (hleafHi : nodeHiBit leafM = 0)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p)
    (ha0 : NodeAt s ADDR_AUTH0 auth0) (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 121))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx10 : s.getReg .x10 = nodeLo0 leafM)
    (hx11 : s.getReg .x11 = nodeLo1 leafM)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx19 : s.getReg .x19 = lyLfPack ly lf)
    (hx20 : s.getReg .x20 = 0x1000#64)
    (hx23 : s.getReg .x23 = 0x2000#64)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 ly <<< 12)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (htHeight ly)) :
    let comp : OracleComp HashSpec ((Node × Node) × BitVec 256) :=
      if ly < 3 then do
        let h := htHeight ly
        let midAuth := sliceMerkle p (htMerkleOff ly) (h - 2)
        let authList := auth0 :: midAuth
        let (curH, _) ← htVerifyClimbM ly tree authList (h - 1) 0 lf leafM 0
        let topIdx := htMerkleOff ly + (h - 2)
        let topS := if ht : topIdx < N_MERKLE_UNCARRY then p.merkle ⟨topIdx, ht⟩ else 0
        let topBit := (lf / 2 ^ (h - 1)) % 2
        let pair := if topBit = 0 then (curH, topS) else (topS, curH)
        pure (pair, 0)
      else do
        let midAuth := sliceMerkle p (htMerkleOff 3) 7
        let authList := auth0 :: midAuth ++ [authTop]
        let (_, finalRaw) ← htVerifyClimbM 3 tree authList 9 0 lf leafM 0
        pure ((0, 0), finalRaw)
    SimRun image s comp (18 + 67 * htClimbN ly)
      (fun t res c =>
        t.pc = (if ly < 3 then base + BitVec.ofNat 64 (4 * 19) else base + BitVec.ofNat 64 (4 * 176)) ∧
        (ly < 3 →
          t.getReg .x8 = BitVec.ofNat 64 (ly + 1) ∧
          t.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (ly + 1)) ∧
          t.getReg .x10 = nodeLo0 res.1.1 ∧ t.getReg .x11 = nodeLo1 res.1.1 ∧
          t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
          t.getReg .x13 = nodeLo0 res.1.2 ∧ t.getReg .x14 = nodeLo1 res.1.2 ∧
          t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit res.1.2)) ∧
        (ly = 3 →
          t.getReg .x8 = 4#64 ∧
          t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = res.2.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = res.2.extractLsb' 192 64) ∧
        RegsPreserved ghvClimbFinishClob s t ∧
        MemEqOutside [(0x1000, 0x1060)] s t ∧
        c.steps ≤ 18 + 67 * htClimbN ly ∧
        c.cycles ≤ 18 + 199 * htClimbN ly ∧
        c.blocks = htClimbN ly ∧ c.calls = htClimbN ly) := by
  intro comp
  have hlf1024 : lf < 1024 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp [htHeight] at hlf; omega)
  have hclPos : 1 ≤ htClimbN ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly hly
  -- `[121..127]` ghvMkInit
  have hsubMI : CodeAt image (base + BitVec.ofNat 64 (4 * 121)) ghvMkInit := by
    simpa [ghvMkInit, sliceCode] using CodeAt.sub hcode 121 7 (by decide)
  have hstMI := symRun_reloc ghvSymMkInit ghvIndepMkInit hsubMI s hpc
    (by simp only [Result.obligs, ghvSymMkInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx9, rodata_valid8_p ly 120 hly (by decide) (by decide), and_self])
  set u1 := ghvSymMkInit.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 128) := by
    simp only [hu1, SymState.toState_pc, ghvSymMkInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregMI : RegsPreserved [.x5, .x19, .x21, .x22, .x24] s u1 := SymState.regsPreserved ghvPresMkInit s _
  have hmemMI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil ghvMemMkInit s _
  have hmno_lt : htMerkleNarrOff ly < 200 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hu1_22 : u1.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly) := by
    simp only [hu1, SymState.toState_getReg, ghvSymMkInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hx9, hx23, hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, show (5#64 : Word).toNat % 64 = 5 from rfl]
    rw [BitVec.add_comm, bv_shl_ofNat_eq _ 5 (by decide) (by omega)]
    exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega)
  -- `[128..161]` full Merkle climb loop
  have hloop := ghv_mk_loop_spec hcode hhmm hhnm ly tree p auth0 authTop hly
    (htClimbN ly - 1) 0 lf leafM 0 (by omega) hlf1024 hleafHi u1
    (hsig.of_memEqOutside (show MemEqOutside [] s u1 from fun a _ => hmemMI a) (fun _ h => by cases h) (fun _ h => by cases h))
    (ha0.of_memEqOutside (show MemEqOutside [] s u1 from fun a _ => hmemMI a) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    (haT.of_memEqOutside (show MemEqOutside [] s u1 from fun a _ => hmemMI a) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    hu1pc
    (by rw [hregMI .x8 (by decide), hx8])
    (by rw [hregMI .x10 (by decide), hx10])
    (by rw [hregMI .x11 (by decide), hx11])
    (by rw [hregMI .x18 (by decide), hx18])
    (by simp only [hu1, SymState.toState_getReg, ghvSymMkInit.res, RegFile.get, E.eval, BinOp.eval, hx19,
          show (16#64 : Word).toNat % 64 = 16 from rfl]; exact lyLfPack_shr16 ly lf hly (by omega))
    (by rw [hregMI .x20 (by decide), hx20])
    (by simp [hu1, ghvSymMkInit.res, RegFile.get, E.eval])
    (by simpa using hu1_22)
    (by simp only [hu1, SymState.toState_getReg, ghvSymMkInit.res, RegFile.get, E.eval, BinOp.eval, hx8, hx26]
        exact htClimbN_eq_sub_sltiu ly hly)
    (by rw [hregMI .x25 (by decide), hx25])
  rw [show htClimbN ly - 1 + 1 = htClimbN ly by omega] at hloop
  have hstPre : Steps image s 7 7 u1 := Steps.of_eq hstMI (by simp [ghvSymMkInit.res]) (by simp [ghvSymMkInit.res])
  have hsimLoop := SimRun.steps_then hstPre hloop
  set postFn : Node × BitVec 256 → ((Node × Node) × BitVec 256) := fun r =>
    if ly < 3 then
      let h := htHeight ly
      let topIdx := htMerkleOff ly + (h - 2)
      let topS := if ht : topIdx < N_MERKLE_UNCARRY then p.merkle ⟨topIdx, ht⟩ else 0
      let topBit := (lf / 2 ^ (h - 1)) % 2
      (if topBit = 0 then (r.1, topS) else (topS, r.1), 0)
    else ((0, 0), r.2)
  have hcomp_eq : comp =
      htVerifyClimbM ly tree (htAuthList p auth0 authTop ly) (htClimbN ly) 0 lf leafM 0 >>= fun r =>
        pure (postFn r) := by
    dsimp only [comp, postFn]
    by_cases h3 : ly < 3
    · have hne3 : ly ≠ 3 := by omega
      simp only [h3, ↓reduceIte, htAuthList, htClimbN, hne3]
    · have hly3 : ly = 3 := by omega
      subst hly3
      simp only [show ¬(3 < 3) by decide, ↓reduceIte, htAuthList, htClimbN]
  rw [hcomp_eq]
  have hsubTC : CodeAt image (base + BitVec.ofNat 64 (4 * 162)) ghvTopChk := by
    simpa [ghvTopChk, sliceCode] using CodeAt.sub hcode 162 3 (by decide)
  have hsubTB : CodeAt image (base + BitVec.ofNat 64 (4 * 165)) ghvTopBr := by
    simpa [ghvTopBr, sliceCode] using CodeAt.sub hcode 165 2 (by decide)
  have hsubTE : CodeAt image (base + BitVec.ofNat 64 (4 * 167)) ghvTopEven := by
    simpa [ghvTopEven, sliceCode] using CodeAt.sub hcode 167 3 (by decide)
  have hsubTO : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) ghvTopOdd := by
    simpa [ghvTopOdd, sliceCode] using CodeAt.sub hcode 170 4 (by decide)
  have hsubNL : CodeAt image (base + BitVec.ofNat 64 (4 * 174)) ghvNextLy := by
    simpa [ghvNextLy, sliceCode] using CodeAt.sub hcode 174 2 (by decide)
  -- `[162..175]` post-climb exit
  refine SimRun.bind_to hsimLoop (k2 := 11) (fun u2 r c1 hP1 _ => by
    obtain ⟨c1', ⟨hu2pc, hu2_10, hu2_11, hu2_12, hrHi, hu2_19, hu2_22, hm0, hm8, hm16, hm24, hregL, hmemL, hstL, hcycL, hblkL, hcalL⟩, _, hc1_eq⟩ := hP1
    have hreg_s2 : RegsPreserved ghvClimbFinishClob s u2 :=
      (hregMI.mono (by decide)).trans (hregL.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem2_s : MemEqOutside [(0x1000, 0x1060)] s u2 := fun a ha => by rw [hmemL a ha, hmemMI]
    have hstTC := symRun_reloc ghvSymTopChk ghvIndepTopChk hsubTC u2 hu2pc
      (by simp [Result.obligs, ghvSymTopChk.res, Oblig.all])
    set u2c := ghvSymTopChk.res.st.toState u2 _ with hu2c
    have hregTC : RegsPreserved [.x5, .x8] u2 u2c := SymState.regsPreserved ghvPresTopChk u2 _
    have hmemTC : ∀ a, u2c.getMem a = u2.getMem a := SymState.memEq_of_nil ghvMemTopChk u2 _
    have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 ly := by rw [hregL .x8 (by decide), hregMI .x8 (by decide), hx8]
    have hlyAdd1 : BitVec.ofNat 64 ly + 1#64 = BitVec.ofNat 64 (ly + 1) := bv_ofNat_add ly 1
    have hu2c_8 : u2c.getReg .x8 = BitVec.ofNat 64 (ly + 1) := by
      simp only [hu2c, SymState.toState_getReg, ghvSymTopChk.res, RegFile.get, E.eval, BinOp.eval, hu2_8, hlyAdd1]
    by_cases h3 : ly < 3
    · have hne3 : ly ≠ 3 := by omega
      have hne4 : (BitVec.ofNat 64 (ly + 1) == 4#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      have hu2cpc : u2c.pc = base + BitVec.ofNat 64 (4 * 165) := by
        simp only [hu2c, SymState.toState_pc, ghvSymTopChk.res, E.eval, BinOp.eval, CmpOp.eval,
          hu2_8, hlyAdd1, hne4, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstTB := symRun_reloc ghvSymTopBr ghvIndepTopBr hsubTB u2c hu2cpc
        (by simp [Result.obligs, ghvSymTopBr.res, Oblig.all])
      set u3 := ghvSymTopBr.res.st.toState u2c _ with hu3
      have hregTB : RegsPreserved [.x15] u2c u3 := SymState.regsPreserved ghvPresTopBr u2c _
      have hmemTB : ∀ a, u3.getMem a = u2.getMem a := fun a => by rw [SymState.memEq_of_nil ghvMemTopBr, hmemTC]
      set topIdx := htMerkleOff ly + (htHeight ly - 2)
      have htopIdx_lt : topIdx < N_MERKLE_UNCARRY := by
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
      set topSlot := htMerkleNarrOff ly + (htHeight ly - 2)
      have htopSlot_eq : topSlot = 134 + topIdx := by
        dsimp only [topSlot, topIdx]; rw [htMerkleNarrOff_eq ly hly]; omega
      have htopSlot_lt : topSlot < 171 := by unfold N_MERKLE_UNCARRY at htopIdx_lt; omega
      have htop_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot)).toNat = 0x2000 + 32 * topSlot := by
        rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have htv0 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot)) 8 = true :=
        accessValid_of_nat _ 8 (by rw [htop_toNat]; unfold MEMORY_BYTES; omega) (by rw [htop_toNat]; omega)
      have htv8 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) + 8#64) 8 = true :=
        accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, htop_toNat, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES; omega)
          (by rw [BitVec.toNat_add, htop_toNat, show (8#64 : Word).toNat = 8 from rfl]; omega)
      set topS := p.merkle ⟨topIdx, htopIdx_lt⟩
      have htopHi : nodeHiBit topS = 0 := inMerkle_nodeHiBit_zero (hsig.enc.2.2.2.2.2 ⟨topIdx, htopIdx_lt⟩)
      have htopNode : NodeAt u3 (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot)) topS := by
        have hsn := hsig.merkle ⟨topIdx, htopIdx_lt⟩
        rw [htopSlot_eq]
        have htoNat' : (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + topIdx))).toNat = 0x2000 + 32 * (134 + topIdx) := by
          rw [← htopSlot_eq]; exact htop_toNat
        exact ⟨by rw [hmemTB, hmem2_s _ (by intro rng hr; simp at hr; subst hr; rw [htoNat']; omega)]; exact hsn.1,
               by rw [hmemTB, hmem2_s _ (by intro rng hr; simp at hr; subst hr; rw [BitVec.toNat_add, htoNat', show (8#64 : Word).toNat = 8 from rfl]; omega)]; exact hsn.2.1,
               by rw [hmemTB, hmem2_s _ (by intro rng hr; simp at hr; subst hr; rw [BitVec.toNat_add, htoNat', show (16#64 : Word).toNat = 16 from rfl]; omega)]; exact hsn.2.2⟩
      have hu3_22 : u3.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) := by
        rw [hregTB .x22 (by decide), hregTC .x22 (by decide), hu2_22, if_neg hne3]
      have hu3_10 : u3.getReg .x10 = nodeLo0 r.1 := by rw [hregTB .x10 (by decide), hregTC .x10 (by decide), hu2_10]
      have hu3_11 : u3.getReg .x11 = nodeLo1 r.1 := by rw [hregTB .x11 (by decide), hregTC .x11 (by decide), hu2_11]
      have hu3_12 : u3.getReg .x12 = 0#64 := by rw [hregTB .x12 (by decide), hregTC .x12 (by decide), hu2_12, hrHi]
      have hu3_15 : u3.getReg .x15 = 0#64 := by simp [hu3, ghvSymTopBr.res, RegFile.get, E.eval]
      -- `s3 = lf / 2 ^ (htHeight ly - 1) < 2`, so `s3 = 0 ↔ s3 % 2 = 0`!
      set topQ := lf / 2 ^ (htHeight ly - 1)
      have hdiv2 : topQ < 2 := by
        have hp : 2 ^ (htHeight ly) = 2 * 2 ^ (htHeight ly - 1) := by
          rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
        dsimp only [topQ]; rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
      have htopQ01 : topQ = 0 ∨ topQ = 1 := by
        cases hq : topQ with
        | zero => exact Or.inl rfl
        | succ m =>
          cases m with
          | zero => exact Or.inr rfl
          | succ k => rw [hq] at hdiv2; exact absurd hdiv2 (by omega)
      have hu2c_19 : u2c.getReg .x19 = BitVec.ofNat 64 topQ := by
        rw [hregTC .x19 (by decide), hu2_19]; simp [htClimbN, hne3, topQ]
      set pair := if topQ % 2 = 0 then (r.1, topS) else (topS, r.1)
      have hpairSt : ∃ u4 : MachineState, ∃ stP : Nat, stP ≤ 4 ∧
          Steps image u3 stP stP u4 ∧ u4.pc = base + BitVec.ofNat 64 (4 * 174) ∧
          u4.getReg .x10 = nodeLo0 pair.1 ∧ u4.getReg .x11 = nodeLo1 pair.1 ∧
          u4.getReg .x12 = BitVec.ofNat 64 (nodeHiBit pair.1) ∧
          u4.getReg .x13 = nodeLo0 pair.2 ∧ u4.getReg .x14 = nodeLo1 pair.2 ∧
          u4.getReg .x15 = BitVec.ofNat 64 (nodeHiBit pair.2) ∧
          RegsPreserved [.x10, .x11, .x13, .x14] u3 u4 ∧ (∀ a, u4.getMem a = u2.getMem a) := by
        by_cases hev : topQ % 2 = 0
        · have hzero : topQ = 0 := htopQ01.resolve_right (fun h => by rw [h] at hev; exact absurd hev (by decide))
          have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 167) := by
            simp only [hu3, SymState.toState_pc, ghvSymTopBr.res, E.eval, CmpOp.eval, bne,
              hu2c_19, hzero, show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hstTE := symRun_reloc ghvSymTopEven ghvIndepTopEven hsubTE u3 hu3pc
            (by simp only [Result.obligs, ghvSymTopEven.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hu3_22, BitVec.add_zero, htv0, htv8, and_self])
          set u4 := ghvSymTopEven.res.st.toState u3 _ with hu4
          have hregTE : RegsPreserved [.x13, .x14] u3 u4 := SymState.regsPreserved ghvPresTopEven u3 _
          refine ⟨u4, 3, by decide, Steps.of_eq hstTE (by simp [ghvSymTopEven.res]) (by simp [ghvSymTopEven.res]),
            by simp only [hu4, SymState.toState_pc, ghvSymTopEven.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            by rw [hregTE .x10 (by decide), hu3_10]; simp [pair, hev],
            by rw [hregTE .x11 (by decide), hu3_11]; simp [pair, hev],
            by rw [hregTE .x12 (by decide), hu3_12]; simp [pair, hev, hrHi],
            by simp [hu4, ghvSymTopEven.res, RegFile.get, E.eval, Addr.eval, hu3_22, htopNode.1, pair, hev],
            by simp [hu4, ghvSymTopEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu3_22, htopNode.2.1, pair, hev],
            by rw [hregTE .x15 (by decide), hu3_15]; simp [pair, hev, htopHi],
            hregTE.mono (by decide), fun a => by rw [SymState.memEq_of_nil ghvMemTopEven, hmemTB]⟩
        · have hone : topQ = 1 := htopQ01.resolve_left (fun h => hev (by rw [h]))
          have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 170) := by
            simp only [hu3, SymState.toState_pc, ghvSymTopBr.res, E.eval, CmpOp.eval, bne,
              hu2c_19, hone, show (BitVec.ofNat 64 1 == 0#64) = false from rfl, Bool.not_false, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hstTO := symRun_reloc ghvSymTopOdd ghvIndepTopOdd hsubTO u3 hu3pc
            (by simp only [Result.obligs, ghvSymTopOdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hu3_22, BitVec.add_zero, htv0, htv8, and_self])
          set u4 := ghvSymTopOdd.res.st.toState u3 _ with hu4
          have hregTO : RegsPreserved [.x10, .x11, .x13, .x14] u3 u4 := SymState.regsPreserved ghvPresTopOdd u3 _
          refine ⟨u4, 4, le_rfl, Steps.of_eq hstTO (by simp [ghvSymTopOdd.res]) (by simp [ghvSymTopOdd.res]),
            by simp only [hu4, SymState.toState_pc, ghvSymTopOdd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            by simp [hu4, ghvSymTopOdd.res, RegFile.get, E.eval, Addr.eval, hu3_22, htopNode.1, pair, hev],
            by simp [hu4, ghvSymTopOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu3_22, htopNode.2.1, pair, hev],
            by rw [hregTO .x12 (by decide), hu3_12]; simp [pair, hev, htopHi],
            by simp [hu4, ghvSymTopOdd.res, RegFile.get, E.eval, hu3_10, pair, hev],
            by simp [hu4, ghvSymTopOdd.res, RegFile.get, E.eval, hu3_11, pair, hev],
            by rw [hregTO .x15 (by decide), hu3_15]; simp [pair, hev, hrHi],
            hregTO, fun a => by rw [SymState.memEq_of_nil ghvMemTopOdd, hmemTB]⟩
      obtain ⟨u4, stP, hstP_le, hstP, hu4pc, hp10, hp11, hp12, hp13, hp14, hp15, hregP, hmemP⟩ := hpairSt
      have hstNL := symRun_reloc ghvSymNextLy ghvIndepNextLy hsubNL u4 hu4pc
        (by simp [Result.obligs, ghvSymNextLy.res, Oblig.all])
      set t := ghvSymNextLy.res.st.toState u4 _ with ht
      have hregNL : RegsPreserved [.x9] u4 t := SymState.regsPreserved ghvPresNextLy u4 _
      have hmemNL : ∀ a, t.getMem a = u2.getMem a := fun a => by rw [SymState.memEq_of_nil ghvMemNextLy, hmemP]
      have hstTail : Steps image u2 (3 + 2 + stP + 2) (3 + 2 + stP + 2) t :=
        Steps.of_eq (hstTC.trans (hstTB.trans (hstP.trans hstNL)))
          (by simp [ghvSymTopChk.res, ghvSymTopBr.res, ghvSymNextLy.res]; omega)
          (by simp [ghvSymTopChk.res, ghvSymTopBr.res, ghvSymNextLy.res]; omega)
      refine (SimRun.of_steps_val (postFn r) hstTail).conseq (by omega) ?_
      rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
      have hres_eq : postFn r = (pair, 0) := by
        simp only [postFn, h3, ↓reduceIte, topIdx, dif_pos htopIdx_lt, topS, pair, topQ]
      have hregAll : RegsPreserved ghvClimbFinishClob s t :=
        (((hreg_s2.trans (hregTC.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregTB.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregNL.mono (by decide)) (fun _ h => h) (fun _ h => h)
      refine ⟨by rw [if_pos h3]; simp only [ht, SymState.toState_pc, ghvSymNextLy.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        fun _ => ⟨by rw [hregNL .x8 (by decide), hregP .x8 (by decide), hregTB .x8 (by decide), hu2c_8],
          by simp only [ht, SymState.toState_getReg, ghvSymNextLy.res, RegFile.get, E.eval, BinOp.eval,
               hregP .x9 (by decide), hregTB .x9 (by decide), hregTC .x9 (by decide), hregL .x9 (by decide),
               hregMI .x9 (by decide), hx9]
             rw [BitVec.add_assoc, show (128#64 : Word) = BitVec.ofNat 64 128 from rfl, bv_ofNat_add]
             exact congrArg (DATA_BASE + BitVec.ofNat 64 ·) (by omega),
          by rw [hres_eq, hregNL .x10 (by decide)]; exact hp10,
          by rw [hres_eq, hregNL .x11 (by decide)]; exact hp11,
          by rw [hres_eq, hregNL .x12 (by decide)]; exact hp12,
          by rw [hres_eq, hregNL .x13 (by decide)]; exact hp13,
          by rw [hres_eq, hregNL .x14 (by decide)]; exact hp14,
          by rw [hres_eq, hregNL .x15 (by decide)]; exact hp15⟩,
        fun hly3 => absurd hly3 hne3,
        hregAll,
        fun a ha => by rw [hmemNL, hmem2_s a ha],
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hblkL]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hcalL]; omega⟩
    · have hly3 : ly = 3 := by omega
      subst hly3
      have hu2cpc : u2c.pc = base + BitVec.ofNat 64 (4 * 176) := by
        simp only [hu2c, SymState.toState_pc, ghvSymTopChk.res, E.eval, BinOp.eval, CmpOp.eval,
          hu2_8, show BitVec.ofNat 64 3 + 1#64 = 4#64 from rfl, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstTC3 : Steps image u2 3 3 u2c := Steps.of_eq hstTC rfl rfl
      refine (SimRun.of_steps_val (postFn r) hstTC3).conseq (by omega) ?_
      rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
      have hres_eq : postFn r = ((0, 0), r.2) := by simp [postFn]
      refine ⟨by rw [if_neg h3]; exact hu2cpc,
        fun h => absurd h h3,
        fun _ => by rw [hres_eq]; exact ⟨hu2c_8, (hmemTC _).trans hm0, (hmemTC _).trans hm8, (hmemTC _).trans hm16, (hmemTC _).trans hm24⟩,
        hreg_s2.trans (hregTC.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a ha => by rw [hmemTC, hmem2_s a ha],
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hblkL]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hcalL]; omega⟩)
    (by omega)

end ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerifyParts
