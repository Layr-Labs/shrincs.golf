import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers

/-!
# `M167_2832` HT WOTS+C Chains & Leaf Hash Proof (`VfHtVerifyChains.lean`)

Proves lockstep `SimRun` refinement for `[104..174]` of `CODE_ht_verify`:
1. `hv_zbuf` (`[104..110]`): zeroing the 384-byte `ADDR_WBUF` via `MemPreds.zeroLoop_spec`.
2. `hv_chain_loop` (`[111..154]`): reconstructing all `htL ly` WOTS+C chain endpoints via
   `runChain_spec` + `MemPreds.hiMaskOf_or_append`, matching `Scheme.htVerifyChainsM`.
3. `wireWotsLeaf` 6-block ECALL + `hout_nodem` (`[155..174]`), leaving `merkleNodeOf 0 leafRaw`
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

private def hvChJmp : List (BitVec 32) := sliceCode CODE_ht_verify 120 1
shrincs_block hvSymChJmp := symRun {} hvChJmp 0x1000#64 4
private theorem hvIndepChJmp : allPcIndep hvChJmp = true := rfl
private theorem hvMemChJmp   : hvSymChJmp.res.st.mem = [] := rfl
private theorem hvPresChJmp  : regFilePreserved [] hvSymChJmp.res.st.regs = true := rfl

private def hvPcA    : List (BitVec 32) := CODE_VF_hv_pick_ch.take 4
private def hvPcHitA : List (BitVec 32) := (CODE_VF_hv_pick_ch.drop 4).take 1
private def hvPcChkB : List (BitVec 32) := (CODE_VF_hv_pick_ch.drop 5).take 4
private def hvPcHitB : List (BitVec 32) := (CODE_VF_hv_pick_ch.drop 9).take 2
private def hvPcReg  : List (BitVec 32) := (CODE_VF_hv_pick_ch.drop 11).take 3
shrincs_block hvSymPcA    := symRun {} hvPcA    0x1000#64 8
shrincs_block hvSymPcHitA := symRun {} hvPcHitA 0x1000#64 4
shrincs_block hvSymPcChkB := symRun {} hvPcChkB 0x1000#64 8
shrincs_block hvSymPcHitB := symRun {} hvPcHitB 0x1000#64 6
shrincs_block hvSymPcReg  := symRun {} hvPcReg  0x1000#64 6
private theorem hvIndepPcA    : allPcIndep hvPcA    = true := rfl
private theorem hvIndepPcHitA : allPcIndep hvPcHitA = true := rfl
private theorem hvIndepPcChkB : allPcIndep hvPcChkB = true := rfl
private theorem hvIndepPcHitB : allPcIndep hvPcHitB = true := rfl
private theorem hvIndepPcReg  : allPcIndep hvPcReg  = true := rfl
private theorem hvMemPcA      : hvSymPcA.res.st.mem    = [] := rfl
private theorem hvMemPcHitA   : hvSymPcHitA.res.st.mem = [] := rfl
private theorem hvMemPcChkB   : hvSymPcChkB.res.st.mem = [] := rfl
private theorem hvMemPcHitB   : hvSymPcHitB.res.st.mem = [] := rfl
private theorem hvMemPcReg    : hvSymPcReg.res.st.mem  = [] := rfl
private theorem hvPresPcA     : regFilePreserved [.x5, .x6] hvSymPcA.res.st.regs = true := rfl
private theorem hvPresPcHitA  : regFilePreserved [] hvSymPcHitA.res.st.regs = true := rfl
private theorem hvPresPcChkB  : regFilePreserved [.x6] hvSymPcChkB.res.st.regs = true := rfl
private theorem hvPresPcHitB  : regFilePreserved [.x5] hvSymPcHitB.res.st.regs = true := rfl
private theorem hvPresPcReg   : regFilePreserved [.x5, .x23] hvSymPcReg.res.st.regs = true := rfl

private theorem hv_step1Off_rv64 : ∀ ly < 4,
    (BitVec.ofNat 64 ly <<< 1) + (if (BitVec.ofNat 64 ly).ult 3#64 then 1#64 else 0#64) =
      BitVec.ofNat 64 (htStep1Off ly) := by
  decide

private theorem htStep1Off_lt (ly : Nat) (hly : ly < 4) : htStep1Off ly < N_STEP1 := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem htStep1Off_succ_lt (ly : Nat) (hly : ly < 4) : htStep1Off ly + 1 < N_STEP1 := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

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
    (hpick : CodeAt image (base + 0xb7c#64) CODE_VF_hv_pick_ch)
    (ly tree lf s1a s1b c off : Nat) (wdigs : WotsDigits) (p : ParsedSig) (endsAcc : List Node)
    (hly : ly < 4) (hlf : lf < 4096) (hc : c < htL ly)
    (hlen : endsAcc.length = c) (hv : wotsValid ly wdigs)
    (hoff : c ≠ s1a → c ≠ s1b → off < N_CHAINS)
    (s : MachineState) (hsig : SigInMem s p) (hwd : WotsDigsInMem s wdigs (htL ly))
    (hs1bMem : s.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 s1b)
    (hbuf : WotsEndsInBuf s endsAcc)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 120))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 lf)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (htL ly))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (htW ly - 1))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 s1a)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (8 + off))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsAcc))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 c)
    (hs1a : s1a < 22) (hs1b : s1b ≤ 22) (hoff_bd : 8 + off ≤ 133) :
    let mid := if c = s1a then p.step1 ⟨htStep1Off ly, htStep1Off_lt ly hly⟩
               else if c = s1b then p.step1 ⟨htStep1Off ly + 1, htStep1Off_succ_lt ly hly⟩
               else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0
    let off' := if c = s1a ∨ c = s1b then off else off + 1
    let d := wotsNat wdigs c
    let pre := (htW ly - 1) - d
    SimRun image s (htChainM ly tree lf c pre d mid) (68 + 19 * d)
      (fun t e c1 =>
        t.pc = (if c + 1 < htL ly then base + BitVec.ofNat 64 (4 * 120) else base + BitVec.ofNat 64 (4 * 155)) ∧
        t.getReg .x23 = BitVec.ofNat 64 (8 + off') ∧
        t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsAcc ++ [e])) ∧
        t.getReg .x25 = BitVec.ofNat 64 (c + 1) ∧
        WotsEndsInBuf t (endsAcc ++ [e]) ∧
        RegsPreserved hvChIterClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
        c1.steps ≤ 68 + 19 * d ∧
        c1.cycles ≤ 68 + 151 * d ∧
        c1.blocks = d ∧ c1.calls = d) := by
  intro mid off' d pre
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hW64 : htW ly ≤ 128 := htW_le_128 ly
  have hW2 : 2 ≤ htW ly := htW_ge_2 ly
  have hd_lt : d < htW ly := wotsValid_digit_lt hv hc
  have hsubJmp : CodeAt image (base + BitVec.ofNat 64 (4 * 120)) hvChJmp := by
    simpa [hvChJmp, sliceCode] using CodeAt.sub hcode 120 1 (by decide)
  have hsubPcA : CodeAt image (base + 0xb7c#64) hvPcA := by
    simpa [hvPcA] using CodeAt.sub hpick 0 4 (by decide)
  have hsubHitA : CodeAt image (base + 0xb8c#64) hvPcHitA := by
    have h := CodeAt.sub hpick 4 1 (by decide); rwa [BitVec.add_assoc] at h
  have hsubChkB : CodeAt image (base + 0xb90#64) hvPcChkB := by
    have h := CodeAt.sub hpick 5 4 (by decide); rwa [BitVec.add_assoc] at h
  have hsubHitB : CodeAt image (base + 0xba0#64) hvPcHitB := by
    have h := CodeAt.sub hpick 9 2 (by decide); rwa [BitVec.add_assoc] at h
  have hsubReg : CodeAt image (base + 0xba8#64) hvPcReg := by
    have h := CodeAt.sub hpick 11 3 (by decide); rwa [BitVec.add_assoc] at h
  have hsubLoad : CodeAt image (base + BitVec.ofNat 64 (4 * 125)) hvChLoad := by
    simpa [hvChLoad, sliceCode] using CodeAt.sub hcode 125 19 (by decide)
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 145)) hvChPost := by
    simpa [hvChPost, sliceCode] using CodeAt.sub hcode 145 10 (by decide)
  -- `[120]` + `hv_pick_ch`: select slot index `slotIdx` in `x5` and update `x23`
  set slotIdx := if c = s1a then htStep1Off ly else if c = s1b then htStep1Off ly + 1 else 8 + off
  have hslot_lt : slotIdx < 133 := by
    dsimp only [slotIdx]
    split_ifs with ha hb
    · have := htStep1Off_lt ly hly; unfold N_STEP1 at this; omega
    · have := htStep1Off_succ_lt ly hly; unfold N_STEP1 at this; omega
    · have := hoff ha hb; unfold N_CHAINS at this; omega
  have hstJmp := symRun_reloc hvSymChJmp hvIndepChJmp hsubJmp s hpc
    (by simp [Result.obligs, hvSymChJmp.res, Oblig.all])
  set u0j := hvSymChJmp.res.st.toState s _ with hu0j
  have hu0jpc : u0j.pc = base + 0xb7c#64 := by
    simp only [hu0j, SymState.toState_pc, hvSymChJmp.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregJmp : ∀ r, u0j.getReg r = s.getReg r := fun r => SymState.regsPreserved hvPresChJmp s _ r (by simp)
  have hmemJmp : ∀ a, u0j.getMem a = s.getMem a := SymState.memEq_of_nil hvMemChJmp s _
  have hstPcA := symRun_reloc hvSymPcA hvIndepPcA hsubPcA u0j hu0jpc
    (by simp [Result.obligs, hvSymPcA.res, Oblig.all])
  set u0 := hvSymPcA.res.st.toState u0j _ with hu0
  have hregPcA : RegsPreserved [.x5, .x6] s u0 := fun r hr => by
    rw [SymState.regsPreserved hvPresPcA u0j _ r hr, hregJmp]
  have hmemPcA : ∀ a, u0.getMem a = s.getMem a := fun a => by
    rw [SymState.memEq_of_nil hvMemPcA, hmemJmp]
  have hu0_5 : u0.getReg .x5 = BitVec.ofNat 64 (htStep1Off ly) := by
    simp only [hu0, SymState.toState_getReg, hvSymPcA.res, RegFile.get, E.eval, BinOp.eval,
      hregJmp, hx8, show (1#64 : Word).toNat % 64 = 1 from rfl]
    exact hv_step1Off_rv64 ly hly
  have hsel : ∃ u1 : MachineState, ∃ stSel : Nat, stSel ≤ 12 ∧ Steps image s stSel stSel u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 125) ∧
      u1.getReg .x5 = BitVec.ofNat 64 slotIdx ∧
      u1.getReg .x23 = BitVec.ofNat 64 (8 + off') ∧
      RegsPreserved [.x5, .x6, .x23] s u1 ∧ (∀ a, u1.getMem a = s.getMem a) := by
    by_cases hca : c = s1a
    · have hu0pc : u0.pc = base + 0xb8c#64 := by
        simp only [hu0, SymState.toState_pc, hvSymPcA.res, E.eval, CmpOp.eval, bne,
          hregJmp, hx25, hx22, hca, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstHitA := symRun_reloc hvSymPcHitA hvIndepPcHitA hsubHitA u0 hu0pc
        (by simp [Result.obligs, hvSymPcHitA.res, Oblig.all])
      set u1 := hvSymPcHitA.res.st.toState u0 _ with hu1
      have hregHitA : ∀ r, u1.getReg r = u0.getReg r := fun r => SymState.regsPreserved hvPresPcHitA u0 _ r (by simp)
      refine ⟨u1, 6, by decide, Steps.of_eq ((hstJmp.trans hstPcA).trans hstHitA)
          (by simp [hvSymChJmp.res, hvSymPcA.res, hvSymPcHitA.res])
          (by simp [hvSymChJmp.res, hvSymPcA.res, hvSymPcHitA.res]),
        by simp only [hu1, SymState.toState_pc, hvSymPcHitA.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by rw [hregHitA .x5, hu0_5]; simp [slotIdx, hca],
        by rw [hregHitA .x23, hregPcA .x23 (by decide), hx23]; simp [off', hca],
        fun r hr => by rw [hregHitA r, hregPcA r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)],
        fun a => by rw [SymState.memEq_of_nil hvMemPcHitA, hmemPcA]⟩
    · have hneA : (BitVec.ofNat 64 c == BitVec.ofNat 64 s1a) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hca this
      have hu0pc : u0.pc = base + 0xb90#64 := by
        simp only [hu0, SymState.toState_pc, hvSymPcA.res, E.eval, CmpOp.eval, bne,
          hregJmp, hx25, hx22, hneA, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstChkB := symRun_reloc hvSymPcChkB hvIndepPcChkB hsubChkB u0 hu0pc
        (by simp [Result.obligs, hvSymPcChkB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
      set u0b := hvSymPcChkB.res.st.toState u0 _ with hu0b
      have hregChkB : RegsPreserved [.x6] u0 u0b := SymState.regsPreserved hvPresPcChkB u0 _
      have hmemChkB : ∀ a, u0b.getMem a = s.getMem a := fun a => by
        rw [SymState.memEq_of_nil hvMemPcChkB, hmemPcA]
      have hu0b_s1b : u0.getMem 4888#64 = BitVec.ofNat 64 s1b := by
        rw [hmemPcA, show (4888#64 : Word) = ADDR_WOTS_DIGS + 184#64 from rfl, hs1bMem]
      by_cases hcb : c = s1b
      · have hu0bpc : u0b.pc = base + 0xba0#64 := by
          simp only [hu0b, SymState.toState_pc, hvSymPcChkB.res, E.eval, BinOp.eval, Addr.eval, CmpOp.eval, bne,
            hregPcA .x25 (by decide), hx25, hu0b_s1b, hcb, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hstHitB := symRun_reloc hvSymPcHitB hvIndepPcHitB hsubHitB u0b hu0bpc
          (by simp [Result.obligs, hvSymPcHitB.res, Oblig.all])
        set u1 := hvSymPcHitB.res.st.toState u0b _ with hu1
        have hregHitB : RegsPreserved [.x5] u0b u1 := SymState.regsPreserved hvPresPcHitB u0b _
        refine ⟨u1, 11, by decide, Steps.of_eq (((hstJmp.trans hstPcA).trans hstChkB).trans hstHitB)
            (by simp [hvSymChJmp.res, hvSymPcA.res, hvSymPcChkB.res, hvSymPcHitB.res])
            (by simp [hvSymChJmp.res, hvSymPcA.res, hvSymPcChkB.res, hvSymPcHitB.res]),
          by simp only [hu1, SymState.toState_pc, hvSymPcHitB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hu1, SymState.toState_getReg, hvSymPcHitB.res, RegFile.get, E.eval, BinOp.eval,
               hregChkB .x5 (by decide), hu0_5, slotIdx, if_neg hca, if_pos hcb,
               show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
          by rw [hregHitB .x23 (by decide), hregChkB .x23 (by decide), hregPcA .x23 (by decide), hx23]; simp [off', hcb],
          fun r hr => by
            rw [hregHitB r (by intro h; apply hr; simp at h ⊢; subst h; decide),
                hregChkB r (by intro h; apply hr; simp at h ⊢; subst h; decide),
                hregPcA r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)],
          fun a => by rw [SymState.memEq_of_nil hvMemPcHitB, hmemChkB]⟩
      · have hneB : (BitVec.ofNat 64 c == BitVec.ofNat 64 s1b) = false := by
          rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hcb this
        have hu0bpc : u0b.pc = base + 0xba8#64 := by
          simp only [hu0b, SymState.toState_pc, hvSymPcChkB.res, E.eval, BinOp.eval, Addr.eval, CmpOp.eval, bne,
            hregPcA .x25 (by decide), hx25, hu0b_s1b, hneB, Bool.not_false, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hstReg := symRun_reloc hvSymPcReg hvIndepPcReg hsubReg u0b hu0bpc
          (by simp [Result.obligs, hvSymPcReg.res, Oblig.all])
        set u1 := hvSymPcReg.res.st.toState u0b _ with hu1
        have hregR : RegsPreserved [.x5, .x23] u0b u1 := SymState.regsPreserved hvPresPcReg u0b _
        refine ⟨u1, 12, le_rfl, Steps.of_eq (((hstJmp.trans hstPcA).trans hstChkB).trans hstReg)
            (by simp [hvSymChJmp.res, hvSymPcA.res, hvSymPcChkB.res, hvSymPcReg.res])
            (by simp [hvSymChJmp.res, hvSymPcA.res, hvSymPcChkB.res, hvSymPcReg.res]),
          by simp only [hu1, SymState.toState_pc, hvSymPcReg.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hu1, SymState.toState_getReg, hvSymPcReg.res, RegFile.get, E.eval, BinOp.eval,
               hregChkB .x23 (by decide), hregPcA .x23 (by decide), hx23, BitVec.add_zero, slotIdx, hca, hcb, ↓reduceIte],
          by simp only [hu1, SymState.toState_getReg, hvSymPcReg.res, RegFile.get, E.eval, BinOp.eval,
               hregChkB .x23 (by decide), hregPcA .x23 (by decide), hx23, off', hca, hcb, or_self, ↓reduceIte,
               show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
             exact congrArg (BitVec.ofNat 64) (by omega),
          fun r hr => by
            rw [hregR r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide),
                hregChkB r (by intro h; apply hr; simp at h ⊢; subst h; decide),
                hregPcA r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)],
          fun a => by rw [SymState.memEq_of_nil hvMemPcReg, hmemChkB]⟩
  obtain ⟨u1, stSel, hstSel_le, hstSel, hu1pc, hu1_5, hu1_23, hreg1, hmem1⟩ := hsel
  -- `[125..143]` load `mid` from `ADDR_NARR[slotIdx]`, build header + `d` + `pre`, call `run_chain`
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
      by_cases hca : c = s1a
      · simp only [slotIdx, mid, hca, ↓reduceIte]; exact hsig.step1 ⟨htStep1Off ly, htStep1Off_lt ly hly⟩
      · by_cases hcb : c = s1b
        · simp only [slotIdx, mid, if_neg hca, if_pos hcb]; exact hsig.step1 ⟨htStep1Off ly + 1, htStep1Off_succ_lt ly hly⟩
        · have ho : off < N_CHAINS := hoff hca hcb
          simp only [slotIdx, mid, if_neg hca, if_neg hcb, dif_pos ho]; exact hsig.chains ⟨off, ho⟩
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
  have hstPre : Steps image s (stSel + 20) (stSel + 20) u2j :=
    Steps.of_eq (hstSel.trans (hstLoad.trans hj144)) (by simp [hvSymChLoad.res]) (by simp [hvSymChLoad.res])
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
    have hu3_23 : u3.getReg .x23 = BitVec.ofNat 64 (8 + off') := by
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
    (hpick : CodeAt image (base + 0xb7c#64) CODE_VF_hv_pick_ch)
    (ly tree lf s1a s1b chainOff : Nat) (wdigs : WotsDigits) (p : ParsedSig)
    (hly : ly < 4) (hlf : lf < 4096) (hv : wotsValid ly wdigs)
    (hs1a : s1a < htL ly)
    (hs1b : if ly = 2 then s1b = htL 2 else s1b < htL ly)
    (hs1_ne : s1a ≠ s1b)
    (hchOff : chainOff = htChainOff ly) :
    ∀ rem c off (endsAcc : List Node),
      c + (rem + 1) = htL ly →
      endsAcc.length = c →
      off = chainOff + (c - (if s1a < c then 1 else 0) - (if s1b < c then 1 else 0)) →
      ∀ s : MachineState, SigInMem s p → WotsDigsInMem s wdigs (htL ly) →
        s.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 s1b →
        WotsEndsInBuf s endsAcc →
        s.pc = base + BitVec.ofNat 64 (4 * 120) →
        s.getReg .x8 = BitVec.ofNat 64 ly →
        s.getReg .x18 = BitVec.ofNat 64 tree →
        s.getReg .x19 = BitVec.ofNat 64 lf →
        s.getReg .x20 = BitVec.ofNat 64 (htL ly) →
        s.getReg .x21 = BitVec.ofNat 64 (htW ly - 1) →
        s.getReg .x22 = BitVec.ofNat 64 s1a →
        s.getReg .x23 = BitVec.ofNat 64 (8 + off) →
        s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsAcc) →
        s.getReg .x25 = BitVec.ofNat 64 c →
        let dSum := ∑ j ∈ Finset.range (rem + 1), wotsNat wdigs (c + j)
        SimRun image s
          (htVerifyChainsM ly tree lf s1a s1b chainOff wdigs p (rem + 1) c off endsAcc.reverse)
          (68 * (rem + 1) + 19 * dSum)
          (fun t ends c1 =>
            t.pc = base + BitVec.ofNat 64 (4 * 155) ∧
            ends.length = htL ly ∧
            t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ends) ∧
            WotsEndsInBuf t ends ∧
            RegsPreserved hvChIterClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
            c1.steps ≤ 68 * (rem + 1) + 19 * dSum ∧
            c1.cycles ≤ 68 * (rem + 1) + 151 * dSum ∧
            c1.blocks = dSum ∧ c1.calls = dSum) := by
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hs1b_le22 : s1b ≤ 22 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp [htL] at hs1b; omega)
  have hoff_lt_chains : ∀ c' off', c' < htL ly → c' ≠ s1a → c' ≠ s1b →
      off' = htChainOff ly + (c' - (if s1a < c' then 1 else 0) - (if s1b < c' then 1 else 0)) →
      off' < N_CHAINS := by
    intro c' off' hc' hnea hneb ho'
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp [htL, htChainOff, N_CHAINS] at hc' hs1a hs1b ho' ⊢; split_ifs at ho' <;> omega)
  have hoff_bd133 : ∀ c' off', c' < htL ly →
      off' = htChainOff ly + (c' - (if s1a < c' then 1 else 0) - (if s1b < c' then 1 else 0)) →
      8 + off' ≤ 133 := by
    intro c' off' hc' ho'
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp [htL, htChainOff] at hc' hs1a hs1b ho' ⊢; split_ifs at ho' <;> omega)
  intro rem; induction rem with
  | zero =>
    intro c off endsAcc hcrem hlen hoff_eq s hsig hwd hs1bMem hbuf hpc hx8 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25
    have hstep := hv_chain_iter_spec hcode hrc hpick ly tree lf s1a s1b c off wdigs p endsAcc hly hlf (by omega) hlen hv
      (fun hnea hneb => hoff_lt_chains c off (by omega) hnea hneb (by rw [← hchOff]; exact hoff_eq))
      s hsig hwd hs1bMem hbuf hpc hx8 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 (by omega) hs1b_le22
      (hoff_bd133 c off (by omega) (by rw [← hchOff]; exact hoff_eq))
    have hcomp : htVerifyChainsM ly tree lf s1a s1b chainOff wdigs p 1 c off endsAcc.reverse =
        (fun e => endsAcc ++ [e]) <$>
          htChainM ly tree lf c ((htW ly - 1) - wotsNat wdigs c) (wotsNat wdigs c)
            (if c = s1a then p.step1 ⟨htStep1Off ly, htStep1Off_lt ly hly⟩
             else if c = s1b then p.step1 ⟨htStep1Off ly + 1, htStep1Off_succ_lt ly hly⟩
             else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0) := by
      unfold htVerifyChainsM
      have h1 : htStep1Off ly < N_STEP1 := htStep1Off_lt ly hly
      have h2 : htStep1Off ly + 1 < N_STEP1 := htStep1Off_succ_lt ly hly
      simp only [htVerifyChainsM, h1, h2, ↓reduceDIte, map_eq_bind_pure_comp, Function.comp,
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
    intro c off endsAcc hcrem hlen hoff_eq s hsig hwd hs1bMem hbuf hpc hx8 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25
    have hstep := hv_chain_iter_spec hcode hrc hpick ly tree lf s1a s1b c off wdigs p endsAcc hly hlf (by omega) hlen hv
      (fun hnea hneb => hoff_lt_chains c off (by omega) hnea hneb (by rw [← hchOff]; exact hoff_eq))
      s hsig hwd hs1bMem hbuf hpc hx8 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 (by omega) hs1b_le22
      (hoff_bd133 c off (by omega) (by rw [← hchOff]; exact hoff_eq))
    set off' := if c = s1a ∨ c = s1b then off else off + 1
    have hcomp : htVerifyChainsM ly tree lf s1a s1b chainOff wdigs p (rem + 2) c off endsAcc.reverse =
        htChainM ly tree lf c ((htW ly - 1) - wotsNat wdigs c) (wotsNat wdigs c)
          (if c = s1a then p.step1 ⟨htStep1Off ly, htStep1Off_lt ly hly⟩
           else if c = s1b then p.step1 ⟨htStep1Off ly + 1, htStep1Off_succ_lt ly hly⟩
           else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0) >>= fun e =>
          htVerifyChainsM ly tree lf s1a s1b chainOff wdigs p (rem + 1) (c + 1) off' (endsAcc ++ [e]).reverse := by
      conv_lhs => unfold htVerifyChainsM
      have h1 : htStep1Off ly < N_STEP1 := htStep1Off_lt ly hly
      have h2 : htStep1Off ly + 1 < N_STEP1 := htStep1Off_succ_lt ly hly
      simp only [h1, h2, ↓reduceDIte, List.reverse_append, List.reverse_singleton, List.singleton_append, off']
      split_ifs <;> first | rfl | omega
    rw [hcomp]
    set dTail := ∑ j ∈ Finset.range (rem + 1), wotsNat wdigs (c + 1 + j)
    have hdSum := htChains_sum_succ wdigs c (rem + 1)
    refine SimRun.bind_to hstep (k2 := 68 * (rem + 1) + 19 * dTail) (fun u e c1 hP1 _ => by
      obtain ⟨hupc, hu23, hu24, hu25, hbufU, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
      rw [if_pos (by omega : c + 1 < htL ly)] at hupc
      have hsigU : SigInMem u p := hsig.of_memEqOutside hmem1
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
      have hwdU : WotsDigsInMem u wdigs (htL ly) := hwd.of_memEqOutside hmem1 (fun i hi r hr => by
        have ha : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
          rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        simp at hr; rcases hr with rfl | rfl <;> (rw [ha]; omega))
      have hs1bU : u.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 s1b := by
        rw [hmem1 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide), hs1bMem]
      have hoff'_eq : off' = chainOff + (c + 1 - (if s1a < c + 1 then 1 else 0) - (if s1b < c + 1 then 1 else 0)) := by
        dsimp only [off']; rw [hoff_eq]; split_ifs <;> omega
      have htail := ih (c + 1) off' (endsAcc ++ [e]) (by omega) (by simp [hlen]) hoff'_eq u hsigU hwdU hs1bU hbufU hupc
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

/-! ### Combined `[104..174]` Spec (`hv_zbuf` + `hv_chain_loop` + `wireWotsLeaf` + `rep_sel`) -/

theorem hv_chains_leaf_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hrc : CodeAt image (base - 0x1250#64) CODE_run_chain)
    (hhnm : HvRepCode image base)
    (ly tree lf : Nat) (wdigs : WotsDigits) (p : ParsedSig)
    (hly : ly < 4) (hlf : lf < 4096) (hv : wotsValid ly wdigs)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p)
    (hwd : WotsDigsInMem s wdigs (htL ly))
    (hs1iMem : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs))
    (hs1bMem : s.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly wdigs))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 104))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 lf) :
    SimRun image s
      (do let ends ← htVerifyChainsM ly tree lf (step1Idx ly wdigs) (step1Idx2 ly wdigs) (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []
          let leafRaw ← htLeafHashM ly tree lf ends
          pure (merkleNodeOf (htLeafExtra ly) leafRaw))
      (194 + 20 * htLeafExtra ly + 68 * htL ly + 19 * htV ly)
      (fun t leafM c =>
        t.pc = base + BitVec.ofNat 64 (4 * 175) ∧
        t.getReg .x20 = nodeLo0 leafM ∧
        t.getReg .x21 = nodeLo1 leafM ∧
        t.getReg .x22 = BitVec.ofNat 64 (nodeHiBit leafM) ∧
        RegsPreserved hvChainsClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
        c.steps ≤ 194 + 20 * htLeafExtra ly + 68 * htL ly + 19 * htV ly ∧
        c.cycles ≤ 976 + 150 * htLeafExtra ly + 68 * htL ly + 151 * htV ly ∧
        c.blocks = htV ly + 6 + htLeafExtra ly ∧ c.calls = htV ly + 1 + htLeafExtra ly) := by
  have hL_pos : 1 ≤ htL ly := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hW64 : htW ly ≤ 128 := htW_le_128 ly
  have hW2 : 2 ≤ htW ly := htW_ge_2 ly
  have hs1i_lt : step1Idx ly wdigs < htL ly := step1Idx_lt ly wdigs
  have hs1b_cond : if ly = 2 then step1Idx2 ly wdigs = htL 2 else step1Idx2 ly wdigs < htL ly := by
    by_cases h2 : ly = 2
    · subst h2; rw [if_pos rfl]; exact step1Idx2_eq_htL 2 wdigs (by decide)
    · rw [if_neg h2]; exact step1Idx2_lt ly wdigs (by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 3 by omega) with rfl | rfl | rfl <;> decide)
  have hs1_ne : step1Idx ly wdigs ≠ step1Idx2 ly wdigs := step1Idx_ne_step1Idx2 ly wdigs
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
    have htn : (DATA_BASE + BitVec.ofNat 64 (128 * ly + off)).toNat = 16774912 + (128 * ly + off) := by
      rw [BitVec.toNat_add, show DATA_BASE.toNat = 16774912 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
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
  have hu3_22 : u3.getReg .x22 = BitVec.ofNat 64 (step1Idx ly wdigs) := by
    simp only [hu3, SymState.toState_getReg, hvSymChInit.res, RegFile.get, E.eval, Addr.eval]
    rw [show (4880#64 : Word) = ADDR_WOTS_DIGS + 176#64 from rfl, hmem2_s _ (by intro r hr; simp at hr; subst hr; decide), hs1iMem]
  have hu3_23 : u3.getReg .x23 = BitVec.ofNat 64 (8 + htChainOff ly) := by
    simp only [hu3, SymState.toState_getReg, hvSymChInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hregZL .x9 (by decide), hregZI .x9 (by decide), hx9, hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htChainNarrOff_eq ly hly]
  have hs1b3 : u3.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly wdigs) := by
    rw [hmem3_s _ (by intro r hr; simp at hr; subst hr; decide), hs1bMem]
  -- `[120..154]` full chain loop
  have hloop := hv_chain_loop_spec hcode hrc hhnm.pickCh ly tree lf (step1Idx ly wdigs) (step1Idx2 ly wdigs)
    (htChainOff ly) wdigs p hly hlf hv hs1i_lt hs1b_cond hs1_ne rfl (htL ly - 1) 0 (htChainOff ly) []
    (by omega) rfl (by simp) u3 hsig3 hwd3 hs1b3 hbuf3 hu3pc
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
  refine SimRun.bind_to (SimRun.steps_then hstPre hloop) (k2 := 37 + 20 * htLeafExtra ly) (fun u4 ends c1 hP1 _ => by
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
    -- `[171..174]` jal rep_sel, the second call (or not), save `(a0, a1, a2)` into `(s4, s5, s6)`
    have hsplitM : (do
          let leafRaw ← htLeafHashM ly tree lf ends
          pure (merkleNodeOf (htLeafExtra ly) leafRaw) : OracleComp HashSpec Node) =
        hQuery (wireWotsLeaf ly tree lf ends) >>= fun x =>
          merkleNodeOf (htLeafExtra ly) <$> RepSpecs.secondM (htLeafExtra ly) (wireWotsLeafRep ly tree lf 0) x := by
      simp only [RepSpecs.htLeafHashM_second, bind_assoc, map_eq_bind_pure_comp, Function.comp_def]
    rw [hsplitM]
    refine SimRun.bind_to hEc (k2 := 21 + 20 * htLeafExtra ly) (fun u6 leafRaw c2 hP2 _ => by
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
      have hm24 : u6s.getMem (ADDR_HOUT + 24#64) = leafRaw.extractLsb' 192 64 := hho.2.2.2
      have hf171 : fetch image u6s = some (.base (.JAL .x1 504#21)) := by
        rw [CodeAt.fetch_at hcode 171 0x1f8000ef#32 hv_insn_171 u6s hu6pc]; rfl
      have hj171 := Steps.of_jal_ra hf171
      set u6j := (u6s.setReg .x1 (u6s.pc + 4#64)).setPC (u6s.pc + signExtend21 504#21) with hu6j
      have hu6jpc : u6j.pc = base + 0x4a4#64 := by
        rw [hu6j]; change u6s.pc + signExtend21 504#21 = _
        rw [hu6pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 171) + signExtend21 504#21 = 0x4a4#64 by decide]
      have hu6j_ra : u6j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 172) := by
        rw [hu6j, jal_getReg_x1, hu6pc, BitVec.add_assoc,
          show BitVec.ofNat 64 (4 * 171) + 4#64 = BitVec.ofNat 64 (4 * 172) from rfl]
        exact bv_ret_align hcode 172
      have hreg_s6 : RegsPreserved hvChainsClob s u6s := fun r hr => by
        rw [hregEc]; exact hreg_s4.trans (hregLP.mono (by decide)) (fun _ h => h) (fun _ h => h) r hr
      obtain ⟨u6c, n, hn, hstB, hu6cpc, hregC, hmemC⟩ := repSel_spec hhnm ly hly u6j
        (by rw [hu6j, jal_getReg_ne _ _ _ (by decide), hreg_s6 .x8 (by decide), hx8]) hu6jpc
      have hred := (RepSpecs.bufTail_spec hhnm.rep hhnm.red (htLeafExtra ly) (RepSpecs.htLeafExtra_cases ly) u6s u6c
        (1 + n) (hj171.trans hstB) hu6cpc ADDR_WBUF (Or.inr rfl)
        (fun r hr => by
          rw [hregC r (fun h => hr (by simp at h; subst h; decide)), hu6j,
            jal_getReg_ne _ _ _ (fun h => hr (by rw [h]; exact List.mem_cons_self))])
        (fun a => by rw [hmemC, hu6j, jal_getMem]) KIND_WOTS_LEAF ly tree lf 0 (hiMaskOf ends) (by decide) leafRaw
        (by rw [hregEc, hu5_10]) (by rw [hregEc, hu5_12])
        (by rw [hmemEc _ (by decide), hu5_w0]) (by rw [hmemEc _ (by decide), hu5_w1])
        hm0 hm8 hm16 hm24).map (merkleNodeOf (htLeafExtra ly))
      rw [hregC .x1 (by decide), hu6j_ra] at hred
      refine (hred.then_steps_var (M := 3) (Q := fun t leafM c =>
          t.pc = base + BitVec.ofNat 64 (4 * 175) ∧
          t.getReg .x20 = nodeLo0 leafM ∧
          t.getReg .x21 = nodeLo1 leafM ∧
          t.getReg .x22 = BitVec.ofNat 64 (nodeHiBit leafM) ∧
          RegsPreserved hvChainsClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
          (c1.add (c2.add c)).steps ≤ 194 + 20 * htLeafExtra ly + 68 * htL ly + 19 * htV ly ∧
          (c1.add (c2.add c)).cycles ≤ 976 + 150 * htLeafExtra ly + 68 * htL ly + 151 * htV ly ∧
          (c1.add (c2.add c)).blocks = htV ly + 6 + htLeafExtra ly ∧
          (c1.add (c2.add c)).calls = htV ly + 1 + htLeafExtra ly) ?_).conseq (by omega) (fun _ _ _ h _ => h)
      rintro u7 _ c3 ⟨ans, ⟨hu7pc, hu7_10, hu7_11, hu7_12, _, hregR, hmemR, hc3⟩, rfl⟩ _
      have hstR : c3.steps ≤ 18 + 20 * htLeafExtra ly := by rw [hc3]; dsimp only; omega
      have hcycR : c3.cycles ≤ 21 + 150 * htLeafExtra ly := by
        rw [hc3]; dsimp only [ORACLE_QUERY_RISCV_CYCLES]; omega
      have hblkR : c3.blocks = htLeafExtra ly := by rw [hc3]
      have hcalR : c3.calls = htLeafExtra ly := by rw [hc3]
      have hstLPo := symRun_reloc hvSymLeafPost hvIndepLeafPost hsubLPo u7 hu7pc
        (by simp [Result.obligs, hvSymLeafPost.res, Oblig.all])
      set t := hvSymLeafPost.res.st.toState u7 _ with ht
      have hregLPo : RegsPreserved [.x20, .x21, .x22] u7 t := SymState.regsPreserved hvPresLeafPost u7 _
      refine ⟨3, 3, t, le_rfl, Steps.of_eq hstLPo rfl rfl,
        by simp only [ht, SymState.toState_pc, hvSymLeafPost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [ht, hvSymLeafPost.res, RegFile.get, E.eval, hu7_10],
        by simp [ht, hvSymLeafPost.res, RegFile.get, E.eval, hu7_11],
        by simp [ht, hvSymLeafPost.res, RegFile.get, E.eval, hu7_12],
        (hreg_s6.trans (hregR.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregLPo.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a ha => by
          have h1 := ha (0x1000, 0x1060) (by simp)
          have h2 := ha (0x1600, 0x1780) (by simp)
          rw [SymState.memEq_of_nil hvMemLeafPost,
              hmemR a (by intro r hr; simp [RepSpecs.repRange, ADDR_WBUF] at hr; rcases hr with rfl | rfl <;> dsimp only at h1 h2 ⊢ <;> omega),
              hmemEc a (by intro r hr; simp at hr; subst hr; rcases h1 with h | h <;> omega),
              hmemLP a (by intro r hr; simp at hr; subst hr; rcases h2 with h | h <;> omega),
              hmemLoop a ha, hmem3_s a (by intro r hr; simp at hr; subst hr; exact h2)],
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add]; omega,
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS,
             ORACLE_QUERY_RISCV_CYCLES] at hcyc1 ⊢; omega,
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS, hblk1, hblkR]; omega,
        by simp only [hc1_eq, hc2_eq, hc2'_eq, ExecCost.add, hcal1, hcalR]; omega⟩)
      (by omega))
    (by omega)

end ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyChains
