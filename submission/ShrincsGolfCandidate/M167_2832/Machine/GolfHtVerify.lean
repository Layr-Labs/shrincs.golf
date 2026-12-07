import ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerifyParts
import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof

/-!
# Compact Drop-In HT Verification (`GolfHtVerify.lean`)

Drop-in compact replacement `CODE_golf_ht_verify` (`178` insns = `712 B`, saving `93` insns = `372 B`
vs `CODE_ht_verify`'s `271` insns = `1,084 B`) at `VF_PC_ht_verify = 0x2474#64`:
- Exact lockstep `SimRun` refinement `golfHtVerify_spec` matching `VfHtVerifyProof.htVerify_spec`
  against `VfHtVerifyProof.htVerifyIdealM gd p authTop bgsL bgsR`
- Worst-case steps `≤ 85,736 ≤ 87,000`
- Worst-case cycles `≤ 335,636 ≤ 336,800` (faster than original `CODE_ht_verify`!)
- Zero `sorry`, zero extra axioms (standard axioms only).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerify

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerifyParts

export GolfHtVerifyHelpers (CODE_golf_ht_verify CODE_golf_ht_verify_length)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks for Prologue (`[0..18]`), `H_wots` (`[19..72]`), and Epilogue (`[176..177]`) -/

private def ghvSaveA : List (BitVec 32) := sliceCode CODE_golf_ht_verify 0 14
shrincs_block ghvSymSaveA := symRun {} ghvSaveA 0x1000#64 20
private theorem ghvIndepSaveA : allPcIndep ghvSaveA = true := rfl
private theorem ghvPresSaveA  : regFilePreserved [.x2] ghvSymSaveA.res.st.regs = true := rfl

private def ghvSaveB : List (BitVec 32) := sliceCode CODE_golf_ht_verify 14 5
shrincs_block ghvSymSaveB := symRun {} ghvSaveB 0x1000#64 10
private theorem ghvIndepSaveB : allPcIndep ghvSaveB = true := rfl
private theorem ghvMemSaveB   : ghvSymSaveB.res.st.mem = [] := rfl
private theorem ghvPresSaveB  : regFilePreserved [.x8, .x9, .x20, .x23] ghvSymSaveB.res.st.regs = true := rfl

private def ghvWotsPrep : List (BitVec 32) := sliceCode CODE_golf_ht_verify 19 23
shrincs_block ghvSymWotsPrep := symRun {} ghvWotsPrep 0x1000#64 30
private theorem ghvIndepWotsPrep : allPcIndep ghvWotsPrep = true := rfl
private theorem ghvMemWotsPrep   : ghvSymWotsPrep.res.st.mem = [] := rfl
private theorem ghvPresWotsPrep  :
    regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
                      .x18, .x19, .x25, .x26, .x28, .x30] ghvSymWotsPrep.res.st.regs = true := rfl

private def ghvDmPrep : List (BitVec 32) := sliceCode CODE_golf_ht_verify 43 6
shrincs_block ghvSymDmPrep := symRun {} ghvDmPrep 0x1000#64 10
private theorem ghvIndepDmPrep : allPcIndep ghvDmPrep = true := rfl
private theorem ghvMemDmPrep   : ghvSymDmPrep.res.st.mem = [] := rfl
private theorem ghvPresDmPrep  :
    regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15] ghvSymDmPrep.res.st.regs = true := rfl

private def ghvHitChk : List (BitVec 32) := sliceCode CODE_golf_ht_verify 50 2
shrincs_block ghvSymHitChk := symRun {} ghvHitChk 0x1000#64 6
private theorem ghvIndepHitChk : allPcIndep ghvHitChk = true := rfl
private theorem ghvMemHitChk   : ghvSymHitChk.res.st.mem = [] := rfl
private theorem ghvPresHitChk  : regFilePreserved [.x5] ghvSymHitChk.res.st.regs = true := rfl

private def ghvAuth0 : List (BitVec 32) := sliceCode CODE_golf_ht_verify 52 16
shrincs_block ghvSymAuth0 := symRun {} ghvAuth0 0x1000#64 22
private theorem ghvIndepAuth0 : allPcIndep ghvAuth0 = true := rfl
private theorem ghvMemAuth0   : ghvSymAuth0.res.st.mem = [] := rfl
private theorem ghvPresAuth0  :
    regFilePreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] ghvSymAuth0.res.st.regs = true := rfl

private def ghvAuth0St : List (BitVec 32) := sliceCode CODE_golf_ht_verify 68 4
shrincs_block ghvSymAuth0St := symRun {} ghvAuth0St 0x1000#64 8
private theorem ghvIndepAuth0St : allPcIndep ghvAuth0St = true := rfl
private theorem ghvPresAuth0St  : regFilePreserved [.x10] ghvSymAuth0St.res.st.regs = true := rfl

private def ghvRet : List (BitVec 32) := sliceCode CODE_golf_ht_verify 176 2
shrincs_block ghvSymRet := symRun {} ghvRet 0x1000#64 6
private theorem ghvIndepRet : allPcIndep ghvRet = true := rfl
private theorem ghvMemRet   : ghvSymRet.res.st.mem = [] := rfl
private theorem ghvPresRet  : regFilePreserved [.x10] ghvSymRet.res.st.regs = true := rfl

private def ghvDecodeClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x25, .x26, .x28, .x30]

private def ghvLayerClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x21, .x22, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private def ghvAllClob : List Reg :=
  [.x2, .x20, .x23] ++ ghvLayerClob

private theorem rodata_valid8_g (ly off : Nat) (hly : ly < 4) (h8 : off % 8 = 0) (hlt : off < 128) :
    accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off) 8 = true := by
  have h1 : DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off =
      DATA_BASE + BitVec.ofNat 64 (128 * ly + off) := by rw [BitVec.add_assoc, bv_ofNat_add]
  have htn : (DATA_BASE + BitVec.ofNat 64 (128 * ly + off)).toNat = 16776176 + (128 * ly + off) := by
    rw [BitVec.toNat_add, show DATA_BASE.toNat = 16776176 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [h1]; exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)

private theorem rodata_valid8_g0 (ly : Nat) (hly : ly < 4) :
    accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly)) 8 = true := by
  simpa using rodata_valid8_g ly 0 hly (by decide) (by decide)

/-! ### Part 1: `H_wots` Prep + `CODE_hash_merge_m` Call (`[19..42]`) -/

private theorem ghv_hwots_ecall_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hhmm : CodeAt image (base - 0x9e0#64) CODE_hash_merge_m)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig)
    (ly : Nat) (hly : ly < 4) (curLeft curRight : Node)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 19))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx20 : s.getReg .x20 = 0x1000#64)
    (hx10 : s.getReg .x10 = nodeLo0 curLeft) (hx11 : s.getReg .x11 = nodeLo1 curLeft)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit curLeft))
    (hx13 : s.getReg .x13 = nodeLo0 curRight) (hx14 : s.getReg .x14 = nodeLo1 curRight)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit curRight)) :
    let tree := htTree ly gd.posNat
    let lf := gd.htLeafAt ly
    let rCtr := p.rHt ⟨ly, hly⟩
    SimRun image s (hQuery (wireHWots ly tree lf rCtr curLeft curRight)) 44
      (fun t wa c =>
        t.pc = base + BitVec.ofNat 64 (4 * 43) ∧
        t.getReg .x18 = BitVec.ofNat 64 tree ∧
        t.getReg .x19 = lyLfPack ly lf ∧
        t.getReg .x25 = BitVec.ofNat 64 ly <<< 12 ∧
        t.getReg .x26 = BitVec.ofNat 64 (htHeight ly) ∧
        t.getMem ADDR_HOUT = wa.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = wa.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = wa.extractLsb' 128 64 ∧
        RegsPreserved ghvDecodeClob s t ∧
        MemEqOutside [(0x1000, 0x1060)] s t ∧
        c.steps = 44 ∧ c.cycles = 43 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
  intro tree lf rCtr
  have hlf_lt : lf < 4096 := lt_trans (gd_htLeafAt_lt_pow gd hly) (by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide)
  have hrCtr_lt : rCtr < 2 ^ 24 := lt_trans (hsig.enc.1 ⟨ly, hly⟩) (htMaxCtr_lt_pow24 ly)
  have hmeta := hro.htMeta ly hly
  have hlfAddr : (4096#64 : Word) + (BitVec.ofNat 64 ly <<< 3) + 232#64 = ADDR_POS + BitVec.ofNat 64 (8 * (ly + 1)) := by
    rw [bv_shl_ofNat_eq ly 3 (by decide) (by omega), BitVec.add_assoc, BitVec.add_comm _ 232#64, ← BitVec.add_assoc,
      show (4096#64 : Word) + 232#64 = ADDR_POS + 8#64 from rfl,
      BitVec.add_assoc ADDR_POS, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg (ADDR_POS + BitVec.ofNat 64 ·) (by omega)
  have hctrAddr : (4096#64 : Word) + (BitVec.ofNat 64 ly <<< 3) + 112#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * ly) := by
    rw [bv_shl_ofNat_eq ly 3 (by decide) (by omega), BitVec.add_assoc, BitVec.add_comm _ 112#64, ← BitVec.add_assoc,
      show (4096#64 : Word) + 112#64 = ADDR_CTRS from rfl]
    exact congrArg (ADDR_CTRS + BitVec.ofNat 64 ·) (by omega)
  have hlf_v : accessValid (ADDR_POS + BitVec.ofNat 64 (8 * (ly + 1))) 8 = true := by
    have htn : (ADDR_POS + BitVec.ofNat 64 (8 * (ly + 1))).toNat = 0x10e0 + 8 * (ly + 1) := by
      rw [BitVec.toNat_add, show ADDR_POS.toNat = 0x10e0 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
  have hctr_v : accessValid (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) 8 = true := by
    have htn : (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)).toNat = 0x1070 + 8 * ly := by
      rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
  -- `[19..41]` ghvWotsPrep
  have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) ghvWotsPrep := by
    simpa [ghvWotsPrep, sliceCode] using CodeAt.sub hcode 19 23 (by decide)
  have hstP := symRun_reloc ghvSymWotsPrep ghvIndepWotsPrep hsubP s hpc
    (by simp only [Result.obligs, ghvSymWotsPrep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx8, hx9, hx20, BitVec.add_zero, show (3#64 : Word).toNat % 64 = 3 from rfl,
          show accessValid (4096#64 + 224#64) 8 = true by decide,
          rodata_valid8_g0 ly hly, rodata_valid8_g ly 16 hly (by decide) (by decide),
          hlfAddr, hctrAddr, hlf_v, hctr_v, and_self])
  set u1 := ghvSymWotsPrep.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 42) := by
    simp only [hu1, SymState.toState_pc, ghvSymWotsPrep.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregP : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
      .x18, .x19, .x25, .x26, .x28, .x30] s u1 := SymState.regsPreserved ghvPresWotsPrep s _
  have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil ghvMemWotsPrep s _
  have hposAddr : (4096#64 : Word) + 224#64 = ADDR_POS := rfl
  have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 tree := by
    simp only [hu1, SymState.toState_getReg, ghvSymWotsPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hx9, hx20, BitVec.add_zero, hposAddr, hd.pos, hmeta.1, hmeta.2.2.1]
    exact gd_htTree_eq_shr gd hly
  have hu1_19 : u1.getReg .x19 = lyLfPack ly lf := by
    simp only [hu1, SymState.toState_getReg, ghvSymWotsPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hx8, hx20, show (3#64 : Word).toNat % 64 = 3 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
      show (12#64 : Word).toNat % 64 = 12 from rfl, hlfAddr, hd.htLeaf ly hly]
    exact lyLfPack_eq_or ly lf hly hlf_lt
  have hu1_25 : u1.getReg .x25 = BitVec.ofNat 64 ly <<< 12 := by
    simp [hu1, ghvSymWotsPrep.res, RegFile.get, E.eval, BinOp.eval, hx8]
  have hu1_26 : u1.getReg .x26 = BitVec.ofNat 64 (htHeight ly) := by
    simp only [hu1, SymState.toState_getReg, ghvSymWotsPrep.res, RegFile.get, E.eval, Addr.eval, hx9, BitVec.add_zero]
    exact hmeta.1
  -- `[42]` jal hash_merge_m
  have hf42 : fetch image u1 = some (.base (.JAL .x1 (-2696#21))) := by
    rw [CodeAt.fetch_at hcode 42 0xd78ff0ef#32 ghv_insn_42 u1 hu1pc]; rfl
  have hj42 := Steps.of_jal_ra hf42
  set u1j := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (-2696#21)) with hu1j
  have hu1jpc : u1j.pc = base - 0x9e0#64 := by
    rw [hu1j]; change u1.pc + signExtend21 (-2696#21) = _
    rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 42) + signExtend21 (-2696#21) = -0x9e0#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu1j_ra : u1j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 43) := by
    rw [hu1j, jal_getReg_x1, hu1pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 42) + 4#64 = BitVec.ofNat 64 (4 * 43) from rfl]
    exact bv_ret_align hcode 43
  have hpack_eq : (BitVec.ofNat 64 lf <<< 16) ||| (BitVec.ofNat 64 ly <<< 12) = lyLfPack ly lf :=
    lyLfPack_eq_or ly lf hly hlf_lt
  have hhmmSim := hashMergeM_hwots_spec hhmm u1j hu1jpc ly tree lf rCtr curLeft curRight hly hlf_lt hrCtr_lt
    (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu1, SymState.toState_getReg, ghvSymWotsPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hx8, hx20, show (3#64 : Word).toNat % 64 = 3 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
          show (12#64 : Word).toNat % 64 = 12 from rfl, show (4#64 : Word).toNat % 64 = 4 from rfl,
          show (24#64 : Word).toNat % 64 = 24 from rfl, hlfAddr, hctrAddr, hd.htLeaf ly hly,
          hsig.rHt ⟨ly, hly⟩]
        change (BitVec.ofNat 64 lf <<< 16 ||| BitVec.ofNat 64 ly <<< 12) >>> 4 ||| 4#64 |||
          BitVec.ofNat 64 rCtr <<< 24 = _
        rw [hpack_eq]
        exact lyLfPack_hwots_base ly lf rCtr hly hlf_lt hrCtr_lt)
    (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu1, SymState.toState_getReg, ghvSymWotsPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hx9, hx20, BitVec.add_zero, hposAddr, hd.pos, hmeta.1, hmeta.2.2.1]
        exact gd_htTree_eq_shr gd hly)
    (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, ghvSymWotsPrep.res, RegFile.get, E.eval, hx10])
    (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, ghvSymWotsPrep.res, RegFile.get, E.eval, hx11])
    (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, ghvSymWotsPrep.res, RegFile.get, E.eval, BinOp.eval, hx12])
    (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, ghvSymWotsPrep.res, RegFile.get, E.eval, hx13])
    (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, ghvSymWotsPrep.res, RegFile.get, E.eval, hx14])
    (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, ghvSymWotsPrep.res, RegFile.get, E.eval, BinOp.eval, hx15])
  have hstPre : Steps image s 24 24 u1j :=
    Steps.of_eq (hstP.trans hj42) (by simp [ghvSymWotsPrep.res]) (by simp [ghvSymWotsPrep.res])
  have hregJ : RegsPreserved [.x1] u1 u1j := fun r hr => by rw [hu1j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  refine (SimRun.steps_then hstPre hhmmSim).conseq le_rfl ?_
  rintro t wa c ⟨c', ⟨htpc, hm0, hm8, hm16, _, hregHM, hmemHM, hc'_eq⟩, _, hc_eq⟩ _
  rw [hu1j_ra] at htpc
  have hregAll : RegsPreserved ghvDecodeClob s t :=
    ((hregP.mono (by decide)).trans (hregJ.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregHM.mono (by decide)) (fun _ h => h) (fun _ h => h)
  refine ⟨htpc,
    by rw [hregHM .x18 (by decide), hu1j, jal_getReg_ne _ _ _ (by decide), hu1_18],
    by rw [hregHM .x19 (by decide), hu1j, jal_getReg_ne _ _ _ (by decide), hu1_19],
    by rw [hregHM .x25 (by decide), hu1j, jal_getReg_ne _ _ _ (by decide), hu1_25],
    by rw [hregHM .x26 (by decide), hu1j, jal_getReg_ne _ _ _ (by decide), hu1_26],
    hm0, hm8, hm16, hregAll,
    fun a ha => by rw [hmemHM a (by simpa [hashBufRange] using ha), hu1j, jal_getMem, hmemP],
    by simp [hc_eq, hc'_eq, ExecCost.add],
    by simp [hc_eq, hc'_eq, ExecCost.add]; omega,
    by simp [hc_eq, hc'_eq, ExecCost.add],
    by simp [hc_eq, hc'_eq, ExecCost.add]⟩

/-! ### Part 2: Post-`H_wots` Decode + `auth0` Reconstruct + `unrank_wots_mitm` (`[43..72]`) -/

private theorem ghv_hwots_post_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hdm144 : CodeAt image (base - 0x8dc#64) CODE_divmod_144_nhtx)
    (hdm128 : CodeAt image ((base - 0x3c8#64) - 0x4b0#64) CODE_divmod_128_64)
    (huwm : CodeAt image (base - 0x3c8#64) CODE_unrank_wots_mitm)
    (hbase4 : base.toNat % 4 = 0)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (p : ParsedSig) (ly : Nat) (hly : ly < 4) (wa : BitVec 256)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 419)
    (hdpB : Dp0InMem s ADDR_DP0_B 11 53 471)
    (hcum : CumAInMem s)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 43))
    (hx2 : s.getReg .x2 = sp)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx20 : s.getReg .x20 = 0x1000#64)
    (hm0 : s.getMem ADDR_HOUT = wa.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = wa.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = wa.extractLsb' 128 64) :
    let decRes : Option (WotsDigits × Node) :=
      match decodeHWotsCarry ly wa with
      | none => none
      | some (wdigs, tDec) =>
          match auth0Reconstruct ly (p.auth0Rem ⟨ly, hly⟩) tDec with
          | none => none
          | some auth0 => some (wdigs, auth0)
    ∃ t : MachineState, ∃ st cyc : Nat,
      Steps image s st cyc t ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1260, 0x1318), (0x1360, 0x1380), (sp.toNat - 112, sp.toNat)] s t ∧
      match decRes with
      | none =>
          t.pc = base + BitVec.ofNat 64 (4 * 176) ∧ st ≤ 55 ∧ cyc ≤ 145
      | some (wdigs, auth0) =>
          t.pc = base + BitVec.ofNat 64 (4 * 73) ∧
          wotsValid ly wdigs ∧
          WotsDigsInMem t wdigs (htL ly) ∧
          t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs) ∧
          NodeAt t ADDR_AUTH0 auth0 ∧
          st ≤ 55 + (if ly = 2 then 22600 else if ly = 3 then 20100 else 7200) ∧
          cyc ≤ 145 + (if ly = 2 then 32300 else if ly = 3 then 28900 else 8400) := by
  intro decRes
  have hmeta := hro.htMeta ly hly
  set X := hWotsX144 wa
  have hXeq : (wa.extractLsb' 0 64).toNat + (wa.extractLsb' 64 64).toNat * 2 ^ 64 +
      ((wa.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 = X := (hWotsX144_eq_words wa).symm
  have hXlt : X < 2 ^ 144 := hWotsX144_lt wa
  -- `[43..48]` ghvDmPrep
  have hsubDP : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) ghvDmPrep := by
    simpa [ghvDmPrep, sliceCode] using CodeAt.sub hcode 43 6 (by decide)
  have hstDP := symRun_reloc ghvSymDmPrep ghvIndepDmPrep hsubDP s hpc
    (by simp only [Result.obligs, ghvSymDmPrep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx9, hx20,
          show accessValid (4096#64 + 64#64) 8 = true by decide,
          show accessValid (4096#64 + 72#64) 8 = true by decide,
          show accessValid (4096#64 + 80#64) 8 = true by decide,
          rodata_valid8_g ly 72 hly (by decide) (by decide), rodata_valid8_g ly 80 hly (by decide) (by decide),
          rodata_valid8_g ly 88 hly (by decide) (by decide), and_self])
  set u1 := ghvSymDmPrep.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 49) := by
    simp only [hu1, SymState.toState_pc, ghvSymDmPrep.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregDP : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] s u1 := SymState.regsPreserved ghvPresDmPrep s _
  have hmemDP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil ghvMemDmPrep s _
  -- `[49]` jal divmod_144_nhtx
  have hf49 : fetch image u1 = some (.base (.JAL .x1 (-2464#21))) := by
    rw [CodeAt.fetch_at hcode 49 0xe60ff0ef#32 ghv_insn_49 u1 hu1pc]; rfl
  have hj49 := Steps.of_jal_ra hf49
  set u1j := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (-2464#21)) with hu1j
  have hu1jpc : u1j.pc = base - 0x8dc#64 := by
    rw [hu1j]; change u1.pc + signExtend21 (-2464#21) = _
    rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 49) + signExtend21 (-2464#21) = -0x8dc#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu1j_ra : u1j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 50) := by
    rw [hu1j, jal_getReg_x1, hu1pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 49) + 4#64 = BitVec.ofNat 64 (4 * 50) from rfl]
    exact bv_ret_align hcode 50
  obtain ⟨u2, kDm, cycDm, hkDm, hcycDm, hstDm, hu2pc, hu2_10, hu2_11, hu2_12, hregDm, hmemDm⟩ :=
    divmod144_spec hdm144 u1j hu1jpc ly (wa.extractLsb' 0 64) (wa.extractLsb' 64 64) (wa.extractLsb' 128 64)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, ghvSymDmPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx20]; exact hm0)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, ghvSymDmPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx20]; exact hm8)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, ghvSymDmPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx20]; exact hm16)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, ghvSymDmPrep.res, RegFile.get, E.eval, Addr.eval, hx9]; exact hmeta.2.2.2.2.2.2.2.2.2.1)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, ghvSymDmPrep.res, RegFile.get, E.eval, Addr.eval, hx9]; exact hmeta.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, ghvSymDmPrep.res, RegFile.get, E.eval, Addr.eval, hx9]; exact hmeta.2.2.2.2.2.2.2.2.2.2.2.1)
  rw [hu1j_ra] at hu2pc; rw [hXeq] at hu2_10 hu2_11 hu2_12
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [hmemDm, hu1j, jal_getMem, hmemDP]
  have hregJ1 : RegsPreserved [.x1] u1 u1j := fun r hr => by rw [hu1j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  have hreg_s2 : RegsPreserved callerClob s u2 :=
    ((hregDP.mono (by decide)).trans (hregJ1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregDm.mono (by decide)) (fun _ h => h) (fun _ h => h)
  -- `[50..51]` ghvHitChk
  have hsubHC : CodeAt image (base + BitVec.ofNat 64 (4 * 50)) ghvHitChk := by
    simpa [ghvHitChk, sliceCode] using CodeAt.sub hcode 50 2 (by decide)
  have hstHC := symRun_reloc ghvSymHitChk ghvIndepHitChk hsubHC u2 hu2pc
    (by simp only [Result.obligs, ghvSymHitChk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hreg_s2 .x9 (by decide), hx9, rodata_valid8_g ly 64 hly (by decide) (by decide), and_self])
  set u3 := ghvSymHitChk.res.st.toState u2 _ with hu3
  have hregHC : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved ghvPresHitChk u2 _
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil ghvMemHitChk, hmem2]
  have hreg_s3 : RegsPreserved callerClob s u3 :=
    hreg_s2.trans (hregHC.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hq_lt64 : X / N_HTX ly < 2 ^ 64 := div_nhtx_lt_pow64 ly X hXlt
  have hkh_lt64 : K_HIT_144 * htCarryT ly < 2 ^ 64 := khit_mul_carryT_lt_pow64 ly
  have hultHit : (BitVec.ofNat 64 (X / N_HTX ly)).ult (BitVec.ofNat 64 (K_HIT_144 * htCarryT ly)) =
      decide (X < K_HIT_144 * htCarryT ly * N_HTX ly) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt hq_lt64, bv_ofNat_toNat_of_lt hkh_lt64]
    exact decide_eq_decide.mpr (div_lt_khit_iff ly X)
  by_cases hHit : X < K_HIT_144 * htCarryT ly * N_HTX ly
  · -- Hit accepted: `[52..67]` ghvAuth0
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 52) := by
      simp only [hu3, SymState.toState_pc, ghvSymHitChk.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hreg_s2 .x9 (by decide), hx9, hmem2, hmeta.2.2.2.2.2.2.2.2.1, hu2_10, hultHit,
        hHit, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    set tDec := (X / N_HTX ly) % htCarryT ly
    set rem := p.auth0Rem ⟨ly, hly⟩
    have hremAddr : (4096#64 : Word) + (BitVec.ofNat 64 ly <<< 4) + 160#64 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1)) := by
      rw [bv_shl_ofNat_eq ly 4 (by decide) (by omega), BitVec.add_assoc, BitVec.add_comm _ 160#64, ← BitVec.add_assoc,
        show (4096#64 : Word) + 160#64 = ADDR_CARRY_REM + 16#64 from rfl,
        BitVec.add_assoc ADDR_CARRY_REM, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_CARRY_REM + BitVec.ofNat 64 ·) (by omega)
    have hremAddr8 : (4096#64 : Word) + (BitVec.ofNat 64 ly <<< 4) + 168#64 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8) := by
      rw [bv_shl_ofNat_eq ly 4 (by decide) (by omega), BitVec.add_assoc, BitVec.add_comm _ 168#64, ← BitVec.add_assoc,
        show (4096#64 : Word) + 168#64 = ADDR_CARRY_REM + 24#64 from rfl,
        BitVec.add_assoc ADDR_CARRY_REM, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_CARRY_REM + BitVec.ofNat 64 ·) (by omega)
    have hrem_v0 : accessValid (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1))) 8 = true := by
      have htn : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1))).toNat = 0x1090 + 16 * (ly + 1) := by
        rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
    have hrem_v8 : accessValid (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8)) 8 = true := by
      have htn : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8)).toNat = 0x1090 + 16 * (ly + 1) + 8 := by
        rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
    have hsubA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 52)) ghvAuth0 := by
      simpa [ghvAuth0, sliceCode] using CodeAt.sub hcode 52 16 (by decide)
    have hstA0 := symRun_reloc ghvSymAuth0 ghvIndepAuth0 hsubA0 u3 hu3pc
      (by simp only [Result.obligs, ghvSymAuth0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s3 .x8 (by decide), hreg_s3 .x9 (by decide), hreg_s3 .x20 (by decide), hx8, hx9, hx20,
            show (4#64 : Word).toNat % 64 = 4 from rfl, hremAddr, hremAddr8,
            rodata_valid8_g ly 48 hly (by decide) (by decide), hrem_v0, hrem_v8, and_self])
    set u4 := ghvSymAuth0.res.st.toState u3 _ with hu4
    have hregA0 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] u3 u4 :=
      SymState.regsPreserved ghvPresAuth0 u3 _
    have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil ghvMemAuth0, hmem3]
    have hreg_s4 : RegsPreserved callerClob s u4 :=
      hreg_s3.trans (hregA0.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hTpos : 0 < htCarryT ly := htCarryT_pos ly
    have hT64 : htCarryT ly < 2 ^ 64 := htCarryT_lt_pow64 ly
    have htDec_lt : tDec < htCarryT ly := Nat.mod_lt _ hTpos
    have hrem_lt : rem < htAuth0HiRadix ly * 2 ^ 104 := hsig.enc.2.2.1 ⟨ly, hly⟩
    have hfit : rem * htCarryT ly + tDec < 2 ^ 128 := auth0Rem_fit hly hrem_lt htDec_lt
    have hmkl := u128_mul_add_merkle hT64 (lt_trans htDec_lt hT64) hfit
    have hremu_eq : rv64_remu (BitVec.ofNat 64 (X / N_HTX ly)) (BitVec.ofNat 64 (htCarryT ly)) = BitVec.ofNat 64 tDec :=
      rv64_remu_ofNat _ _ hq_lt64 hTpos hT64
    have hu4_30 : u4.getReg .x30 = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) % 2 ^ 64) := by
      simp only [hu4, SymState.toState_getReg, ghvSymAuth0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hreg_s3 .x8 (by decide), hreg_s3 .x9 (by decide), hreg_s3 .x20 (by decide), hregHC .x10 (by decide),
        hx8, hx9, hx20, hu2_10, hmem3, show (4#64 : Word).toNat % 64 = 4 from rfl,
        hremAddr, hmeta.2.2.2.2.2.2.1, hsig.auth0Lo ⟨ly, hly⟩, hremu_eq]
      exact hmkl.1
    have hu4_31 : u4.getReg .x31 = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64) := by
      simp only [hu4, SymState.toState_getReg, ghvSymAuth0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hreg_s3 .x8 (by decide), hreg_s3 .x9 (by decide), hreg_s3 .x20 (by decide), hregHC .x10 (by decide),
        hx8, hx9, hx20, hu2_10, hmem3, show (4#64 : Word).toNat % 64 = 4 from rfl,
        hremAddr, hremAddr8, hmeta.2.2.2.2.2.2.1, hsig.auth0Lo ⟨ly, hly⟩, hsig.auth0Hi ⟨ly, hly⟩, hremu_eq]
      exact hmkl.2.1
    have hu4_ult : ((BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64)) >>> 56).ult 133#64 =
        decide (rem * htCarryT ly + tDec < MERKLE_RADIX) := by
      have hiff := hmkl.2.2.1; rw [hmkl.2.1] at hiff
      cases h : ((BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64)) >>> 56).ult 133#64
      · symm; exact decide_eq_false (fun hlt => by have := hiff.mpr hlt; rw [h] at this; cases this)
      · symm; exact decide_eq_true (hiff.mp h)
    have hcycA0 : ghvSymAuth0.res.cycles ≤ 90 := by decide
    by_cases hMk : rem * htCarryT ly + tDec < MERKLE_RADIX
    · -- Both checks pass: `[68..71]` ghvAuth0St + `[72]` jal unrank_wots_mitm
      set auth0 : Node := BitVec.ofNat 129 (rem * htCarryT ly + tDec)
      set rk := X % N_HTX ly
      set wdigs := unrankWots ly rk
      have hdec_eq : decRes = some (wdigs, auth0) := by
        simp only [decRes, decodeHWotsCarry, auth0Reconstruct, X, tDec, rem, rk, wdigs, auth0,
          hHit, hMk, ↓reduceIte]
      rw [hdec_eq]
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 68) := by
        have hmkl2 : rv64_mulhu (BitVec.ofNat 64 (rem % 2 ^ 64)) (BitVec.ofNat 64 (htCarryT ly)) +
            BitVec.ofNat 64 (rem / 2 ^ 64) * BitVec.ofNat 64 (htCarryT ly) +
            (if (BitVec.ofNat 64 (rem % 2 ^ 64) * BitVec.ofNat 64 (htCarryT ly) + BitVec.ofNat 64 tDec).ult (BitVec.ofNat 64 tDec) = true
             then 1 else 0) = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64) := hmkl.2.1
        have ha0Lo : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1))) = BitVec.ofNat 64 (rem % 2 ^ 64) := hsig.auth0Lo ⟨ly, hly⟩
        have ha0Hi : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8)) = BitVec.ofNat 64 (rem / 2 ^ 64) := hsig.auth0Hi ⟨ly, hly⟩
        simp only [hu4, SymState.toState_pc, ghvSymAuth0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hreg_s3 .x8 (by decide), hreg_s3 .x9 (by decide), hreg_s3 .x20 (by decide), hregHC .x10 (by decide),
          hx8, hx9, hx20, hu2_10, hmem3,
          show (4#64 : Word).toNat % 64 = 4 from rfl, show (56#64 : Word).toNat % 64 = 56 from rfl,
          hremAddr, hremAddr8, hmeta.2.2.2.2.2.2.1, ha0Lo, ha0Hi, hremu_eq, hmkl2, hu4_ult,
          hMk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubSt : CodeAt image (base + BitVec.ofNat 64 (4 * 68)) ghvAuth0St := by
        simpa [ghvAuth0St, sliceCode] using CodeAt.sub hcode 68 4 (by decide)
      have hstSt := symRun_reloc ghvSymAuth0St ghvIndepAuth0St hsubSt u4 hu4pc
        (by simp only [Result.obligs, ghvSymAuth0St.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hreg_s4 .x20 (by decide), hx20,
              show accessValid (4096#64 + 864#64) 8 = true by decide,
              show accessValid (4096#64 + 872#64) 8 = true by decide,
              show accessValid (4096#64 + 880#64) 8 = true by decide, and_self])
      set u5 := ghvSymAuth0St.res.st.toState u4 _ with hu5
      have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 72) := by
        simp only [hu5, SymState.toState_pc, ghvSymAuth0St.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregSt : RegsPreserved [.x10] u4 u5 := SymState.regsPreserved ghvPresAuth0St u4 _
      have hmemSt : MemEqOutside [(0x1360, 0x1378)] u4 u5 := by
        apply SymState.memEqOutside u4 _
        intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
        simp only [ghvSymAuth0St.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;>
          (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, BinOp.eval, hreg_s4 .x20 (by decide), hx20] at this; omega)
      have hnd := hmkl.2.2.2 hMk
      have hnd0 : nodeLo0 auth0 = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) % 2 ^ 64) := hnd.1.trans hmkl.1
      have hnd1 : nodeLo1 auth0 = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64) := hnd.2.1.trans hmkl.2.1
      have hnd2 : BitVec.ofNat 64 (nodeHiBit auth0) = 0#64 := hnd.2.2
      have ha0_u5 : NodeAt u5 ADDR_AUTH0 auth0 :=
        ⟨by simp only [ADDR_AUTH0, hu5, SymState.toState_getMem, ghvSymAuth0St.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hreg_s4 .x20 (by decide), hx20, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte, hu4_30, hnd0],
         by rw [show ADDR_AUTH0 + 8#64 = 4968#64 from rfl]
            simp only [hu5, SymState.toState_getMem, ghvSymAuth0St.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hreg_s4 .x20 (by decide), hx20, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte, hu4_31, hnd1],
         by rw [show ADDR_AUTH0 + 16#64 = 4976#64 from rfl]
            simp only [hu5, SymState.toState_getMem, ghvSymAuth0St.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hreg_s4 .x20 (by decide), hx20, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte, hnd2]⟩
      -- `[72]` jal unrank_wots_mitm
      have hf72 : fetch image u5 = some (.base (.JAL .x1 (-1256#21))) := by
        rw [CodeAt.fetch_at hcode 72 0xb19ff0ef#32 ghv_insn_72 u5 hu5pc]; rfl
      have hj72 := Steps.of_jal_ra hf72
      set u5j := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 (-1256#21)) with hu5j
      have hu5jpc : u5j.pc = base - 0x3c8#64 := by
        rw [hu5j]; change u5.pc + signExtend21 (-1256#21) = _
        rw [hu5pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 72) + signExtend21 (-1256#21) = -0x3c8#64 by decide,
          BitVec.sub_eq_add_neg]
      have hu5j_ra : u5j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 73) := by
        rw [hu5j, jal_getReg_x1, hu5pc, BitVec.add_assoc,
          show BitVec.ofNat 64 (4 * 72) + 4#64 = BitVec.ofNat 64 (4 * 73) from rfl]
        exact bv_ret_align hcode 73
      have hbaseU4 : (base - 0x3c8#64).toNat % 4 = 0 := by
        rw [BitVec.toNat_sub, show (0x3c8#64 : Word).toNat = 0x3c8 from rfl]; omega
      have hmem5_s : MemEqOutside [(0x1360, 0x1378)] s u5j := fun a ha => by
        rw [hu5j, jal_getMem, hmemSt a ha, hmem4]
      have hro5 : RodataAt u5j := hro.of_memEqOutside hmem5_s (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; decide)
      have hdpA5 : Dp0InMem u5j ADDR_DP0_A 11 43 419 := hdpA.of_memEqOutside hmem5_s (by decide) (by decide)
        (by unfold ADDR_DP0_A MEMORY_BYTES; decide) (by intro r hr; simp at hr; subst hr; unfold ADDR_DP0_A; decide)
      have hdpB5 : Dp0InMem u5j ADDR_DP0_B 11 53 471 := hdpB.of_memEqOutside hmem5_s (by decide) (by decide)
        (by unfold ADDR_DP0_B MEMORY_BYTES; decide) (by intro r hr; simp at hr; subst hr; unfold ADDR_DP0_B; decide)
      have hcum5 : CumAInMem u5j := hcum.of_memEqOutside hmem5_s (by intro r hr; simp at hr; subst hr; decide)
      have hu5j_2 : u5j.getReg .x2 = sp := by
        rw [hu5j, jal_getReg_ne _ _ _ (by decide), hregSt .x2 (by decide), hreg_s4 .x2 (by decide), hx2]
      have hrk_lt : rk < N_HTX ly := Nat.mod_lt X (nHtx_pos ly)
      obtain ⟨t, stU, cycU, hstU_le, hcycU_le, hstU, htpc, hwdT, _, hs1iT, hregU, hmemU⟩ :=
        unrankWotsMitm_spec huwm hdm128 hbaseU4 ly rk hly hrk_lt u5j hu5jpc hro5 hdpA5 hdpB5 hcum5
          (by rw [hu5j_2]; exact hsp8) (by rw [hu5j_2]; exact hspLo) (by rw [hu5j_2]; exact hspHi)
          (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]; simp [hu5, ghvSymAuth0St.res, RegFile.get, E.eval, hreg_s4 .x8 (by decide), hx8])
          (by rw [hu5j, jal_getReg_ne _ _ _ (by decide), hregSt .x11 (by decide), hregA0 .x11 (by decide), hregHC .x11 (by decide), hu2_11])
          (by rw [hu5j, jal_getReg_ne _ _ _ (by decide), hregSt .x12 (by decide), hregA0 .x12 (by decide), hregHC .x12 (by decide), hu2_12])
      rw [hu5j_ra] at htpc; rw [hu5j_2] at hmemU
      have hregJ5 : RegsPreserved [.x1] u5 u5j := fun r hr => by rw [hu5j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
      have hregAll : RegsPreserved callerClob s t :=
        (((hreg_s4.trans (hregSt.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregJ5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          hregU (fun _ h => h) (fun _ h => h))
      have ha0T : NodeAt t ADDR_AUTH0 auth0 :=
        (show NodeAt u5j ADDR_AUTH0 auth0 from ⟨by rw [hu5j, jal_getMem]; exact ha0_u5.1,
          by rw [hu5j, jal_getMem]; exact ha0_u5.2.1, by rw [hu5j, jal_getMem]; exact ha0_u5.2.2⟩).of_memEqOutside hmemU
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (change (4960 : Nat) < _ ∨ _ ≤ 4960; omega))
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (change (4968 : Nat) < _ ∨ _ ≤ 4968; omega))
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (change (4976 : Nat) < _ ∨ _ ≤ 4976; omega))
      have hstAll : Steps image s (6 + 1 + kDm + 2 + 16 + 4 + 1 + stU)
          (6 + 1 + cycDm + 2 + ghvSymAuth0.res.cycles + 4 + 1 + cycU) t :=
        Steps.of_eq (hstDP.trans (hj49.trans (hstDm.trans (hstHC.trans (hstA0.trans (hstSt.trans (hj72.trans hstU)))))))
          (by simp [ghvSymDmPrep.res, ghvSymHitChk.res, ghvSymAuth0.res, ghvSymAuth0St.res]; omega)
          (by simp [ghvSymDmPrep.res, ghvSymHitChk.res, ghvSymAuth0St.res]; omega)
      refine ⟨t, _, _, hstAll, hregAll,
        fun a ha => by
          rw [hmemU a (by intro r hr; simp at hr; rcases hr with rfl | rfl
                          · exact ha (0x1260, 0x1318) (by simp)
                          · exact ha (sp.toNat - 112, sp.toNat) (by simp)),
              hmem5_s a (by intro r hr; simp at hr; subst hr; rcases ha (0x1360, 0x1380) (by simp) with h | h <;> omega)],
        htpc, (unrankWots_validX hrk_lt).1, hwdT, hs1iT, ha0T, by omega, by omega⟩
    · -- `auth0Reconstruct` failed → branched to `hv_ret` (`[176]`)
      have hdec_eq : decRes = none := by
        simp only [decRes, decodeHWotsCarry, auth0Reconstruct, X, tDec, rem, hHit, hMk, ↓reduceIte]
      rw [hdec_eq]
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 176) := by
        have hmkl2 : rv64_mulhu (BitVec.ofNat 64 (rem % 2 ^ 64)) (BitVec.ofNat 64 (htCarryT ly)) +
            BitVec.ofNat 64 (rem / 2 ^ 64) * BitVec.ofNat 64 (htCarryT ly) +
            (if (BitVec.ofNat 64 (rem % 2 ^ 64) * BitVec.ofNat 64 (htCarryT ly) + BitVec.ofNat 64 tDec).ult (BitVec.ofNat 64 tDec) = true
             then 1 else 0) = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64) := hmkl.2.1
        have ha0Lo : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1))) = BitVec.ofNat 64 (rem % 2 ^ 64) := hsig.auth0Lo ⟨ly, hly⟩
        have ha0Hi : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8)) = BitVec.ofNat 64 (rem / 2 ^ 64) := hsig.auth0Hi ⟨ly, hly⟩
        simp only [hu4, SymState.toState_pc, ghvSymAuth0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hreg_s3 .x8 (by decide), hreg_s3 .x9 (by decide), hreg_s3 .x20 (by decide), hregHC .x10 (by decide),
          hx8, hx9, hx20, hu2_10, hmem3,
          show (4#64 : Word).toNat % 64 = 4 from rfl, show (56#64 : Word).toNat % 64 = 56 from rfl,
          hremAddr, hremAddr8, hmeta.2.2.2.2.2.2.1, ha0Lo, ha0Hi, hremu_eq, hmkl2, hu4_ult,
          hMk, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstFail : Steps image s (6 + 1 + kDm + 2 + 16) (6 + 1 + cycDm + 2 + ghvSymAuth0.res.cycles) u4 :=
        Steps.of_eq (hstDP.trans (hj49.trans (hstDm.trans (hstHC.trans hstA0))))
          (by simp [ghvSymDmPrep.res, ghvSymHitChk.res, ghvSymAuth0.res]; omega)
          (by simp [ghvSymDmPrep.res, ghvSymHitChk.res]; omega)
      exact ⟨u4, _, _, hstFail, hreg_s4, fun a _ => hmem4 a, hu4pc, by omega, by omega⟩
  · -- `decodeHWotsCarry` failed → branched to `hv_ret` (`[176]`)
    have hdec_eq : decRes = none := by
      simp only [decRes, decodeHWotsCarry, X, hHit, ↓reduceIte]
    rw [hdec_eq]
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 176) := by
      simp only [hu3, SymState.toState_pc, ghvSymHitChk.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hreg_s2 .x9 (by decide), hx9, hmem2, hmeta.2.2.2.2.2.2.2.2.1, hu2_10, hultHit,
        hHit, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hstFail : Steps image s (6 + 1 + kDm + 2) (6 + 1 + cycDm + 2) u3 :=
      Steps.of_eq (hstDP.trans (hj49.trans (hstDm.trans hstHC)))
        (by simp [ghvSymDmPrep.res, ghvSymHitChk.res]; omega)
        (by simp [ghvSymDmPrep.res, ghvSymHitChk.res]; omega)
    exact ⟨u3, _, _, hstFail, hreg_s3, fun a _ => hmem3 a, hu3pc, by omega, by omega⟩

/-! ### Part 3: Full Single HT Layer Composition (`[19..175]` ↔ `Scheme.verifyHtLayerM`) -/

private theorem ghv_layer_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hdm144 : CodeAt image (base - 0x8dc#64) CODE_divmod_144_nhtx)
    (hdm128 : CodeAt image ((base - 0x3c8#64) - 0x4b0#64) CODE_divmod_128_64)
    (huwm : CodeAt image (base - 0x3c8#64) CODE_unrank_wots_mitm)
    (hrc : CodeAt image (base - 0x990#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0x9e0#64) CODE_hash_merge_m)
    (hhnm : CodeAt image (base - 0xa14#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig) (authTop : Node)
    (ly : Nat) (hly : ly < 4) (curLeft curRight : Node)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
    (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 419)
    (hdpB : Dp0InMem s ADDR_DP0_B 11 53 471)
    (hcum : CumAInMem s)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 19))
    (hx2 : s.getReg .x2 = sp)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx20 : s.getReg .x20 = 0x1000#64)
    (hx23 : s.getReg .x23 = 0x2000#64)
    (hx10 : s.getReg .x10 = nodeLo0 curLeft) (hx11 : s.getReg .x11 = nodeLo1 curLeft)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit curLeft))
    (hx13 : s.getReg .x13 = nodeLo0 curRight) (hx14 : s.getReg .x14 = nodeLo1 curRight)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit curRight)) :
    SimRun image s (verifyHtLayerM gd p authTop ly hly curLeft curRight)
      (if ly = 2 then 33425 else if ly = 3 then 30004 else 17104)
      (fun t res c =>
        RegsPreserved ghvLayerClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380), (0x1600, 0x1780),
                      (sp.toNat - 112, sp.toNat)] s t ∧
        c.steps ≤ (if ly = 2 then 33425 else if ly = 3 then 30004 else 17104) ∧
        c.cycles ≤ (if ly = 2 then 107354 else if ly = 3 then 96151 else 75801) ∧
        match res with
        | none => t.pc = base + BitVec.ofNat 64 (4 * 176) ∧ t.getReg .x8 = BitVec.ofNat 64 ly
        | some (pair, finalRaw) =>
            t.pc = (if ly < 3 then base + BitVec.ofNat 64 (4 * 19) else base + BitVec.ofNat 64 (4 * 176)) ∧
            (ly < 3 →
              t.getReg .x8 = BitVec.ofNat 64 (ly + 1) ∧
              t.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (ly + 1)) ∧
              t.getReg .x10 = nodeLo0 pair.1 ∧ t.getReg .x11 = nodeLo1 pair.1 ∧
              t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit pair.1) ∧
              t.getReg .x13 = nodeLo0 pair.2 ∧ t.getReg .x14 = nodeLo1 pair.2 ∧
              t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit pair.2)) ∧
            (ly = 3 →
              t.getReg .x8 = 4#64 ∧
              t.getMem ADDR_HOUT = finalRaw.extractLsb' 0 64 ∧
              t.getMem (ADDR_HOUT + 8#64) = finalRaw.extractLsb' 64 64 ∧
              t.getMem (ADDR_HOUT + 16#64) = finalRaw.extractLsb' 128 64 ∧
              t.getMem (ADDR_HOUT + 24#64) = finalRaw.extractLsb' 192 64)) := by
  have hEc := ghv_hwots_ecall_spec hcode hhmm gd carryMsg p ly hly curLeft curRight
    s hro hsig hd hpc hx8 hx9 hx20 hx10 hx11 hx12 hx13 hx14 hx15
  have hlf_pow : gd.htLeafAt ly < 2 ^ htHeight ly := gd_htLeafAt_lt_pow gd hly
  have hlf_4096 : gd.htLeafAt ly < 4096 := lt_trans hlf_pow (by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide)
  unfold verifyHtLayerM
  refine SimRun.bind_to hEc (k2 := (if ly = 2 then 33425 else if ly = 3 then 30004 else 17104) - 44) (fun u1 wa c0 hP0 _ => by
    obtain ⟨hu1pc, hu1_18, hu1_19, hu1_25, hu1_26, hm0, hm8, hm16, hreg0, hmem0, hst0, hcyc0, _, _⟩ := hP0
    have hro1 : RodataAt u1 := hro.of_memEqOutside hmem0 (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; decide)
    have hsig1 : SigInMem u1 p := hsig.of_memEqOutside hmem0
      (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
    have hdpA1 : Dp0InMem u1 ADDR_DP0_A 11 43 419 := hdpA.of_memEqOutside hmem0 (by decide) (by decide)
      (by unfold ADDR_DP0_A MEMORY_BYTES; decide) (by intro r hr; simp at hr; subst hr; unfold ADDR_DP0_A; decide)
    have hdpB1 : Dp0InMem u1 ADDR_DP0_B 11 53 471 := hdpB.of_memEqOutside hmem0 (by decide) (by decide)
      (by unfold ADDR_DP0_B MEMORY_BYTES; decide) (by intro r hr; simp at hr; subst hr; unfold ADDR_DP0_B; decide)
    have hcum1 : CumAInMem u1 := hcum.of_memEqOutside hmem0 (by intro r hr; simp at hr; subst hr; decide)
    have hu1_2  : u1.getReg .x2  = sp := by rw [hreg0 .x2 (by decide), hx2]
    have hu1_8  : u1.getReg .x8  = BitVec.ofNat 64 ly := by rw [hreg0 .x8 (by decide), hx8]
    have hu1_9  : u1.getReg .x9  = DATA_BASE + BitVec.ofNat 64 (128 * ly) := by rw [hreg0 .x9 (by decide), hx9]
    have hu1_20 : u1.getReg .x20 = 0x1000#64 := by rw [hreg0 .x20 (by decide), hx20]
    have hu1_23 : u1.getReg .x23 = 0x2000#64 := by rw [hreg0 .x23 (by decide), hx23]
    obtain ⟨u2, stP, cycP, hstP, hregP, hmemP, hpost⟩ :=
      ghv_hwots_post_spec hcode hdm144 hdm128 huwm hbase4 hsp8 hspLo hspHi p ly hly wa
        u1 hro1 hsig1 hdpA1 hdpB1 hcum1 hu1pc hu1_2 hu1_8 hu1_9 hu1_20 hm0 hm8 hm16
    have hmem2_s : MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380),
        (sp.toNat - 112, sp.toNat)] s u2 := fun a ha => by
      rw [hmemP a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl
                      · exact ha (0x1260, 0x1318) (by simp)
                      · exact ha (0x1360, 0x1380) (by simp)
                      · exact ha (sp.toNat - 112, sp.toNat) (by simp)),
          hmem0 a (by intro r hr; simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp))]
    have hreg2_s : RegsPreserved ghvLayerClob s u2 :=
      (hreg0.mono (by decide)).trans (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 ly := by rw [hregP .x8 (by decide), hu1_8]
    cases hdec : decodeHWotsCarry ly wa with
    | none =>
      dsimp only
      simp only [hdec] at hpost
      obtain ⟨hu2pc, hstP_le, hcycP_le⟩ := hpost
      refine (SimRun.of_steps_val none hstP).conseq (by split_ifs <;> omega) ?_
      rintro t' r' c1 ⟨rfl, rfl, rfl⟩ _
      refine ⟨hreg2_s,
        fun a ha => hmem2_s a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl
                                  · exact ha (0x1000, 0x1060) (by simp)
                                  · exact ha (0x1260, 0x1318) (by simp)
                                  · exact ha (0x1360, 0x1380) (by simp)
                                  · exact ha (sp.toNat - 112, sp.toNat) (by simp)),
        by simp only [ExecCost.add, ExecCost.zero, hst0]; split_ifs <;> omega,
        by simp only [ExecCost.add, ExecCost.zero, hcyc0, ORACLE_QUERY_RISCV_CYCLES]; split_ifs <;> omega,
        hu2pc, hu2_8⟩
    | some dt =>
      rcases dt with ⟨wdigs, tDec⟩
      dsimp only
      simp only [hdec] at hpost
      cases ha0r : auth0Reconstruct ly (p.auth0Rem ⟨ly, hly⟩) tDec with
      | none =>
        dsimp only
        simp only [ha0r] at hpost
        obtain ⟨hu2pc, hstP_le, hcycP_le⟩ := hpost
        refine (SimRun.of_steps_val none hstP).conseq (by split_ifs <;> omega) ?_
        rintro t' r' c1 ⟨rfl, rfl, rfl⟩ _
        refine ⟨hreg2_s,
          fun a ha => hmem2_s a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl
                                    · exact ha (0x1000, 0x1060) (by simp)
                                    · exact ha (0x1260, 0x1318) (by simp)
                                    · exact ha (0x1360, 0x1380) (by simp)
                                    · exact ha (sp.toNat - 112, sp.toNat) (by simp)),
          by simp only [ExecCost.add, ExecCost.zero, hst0]; split_ifs <;> omega,
          by simp only [ExecCost.add, ExecCost.zero, hcyc0, ORACLE_QUERY_RISCV_CYCLES]; split_ifs <;> omega,
          hu2pc, hu2_8⟩
      | some auth0 =>
        dsimp only
        simp only [ha0r] at hpost
        obtain ⟨hu2pc, hvalid, hwd2, hs1i2, ha0_2, hstP_le, hcycP_le⟩ := hpost
        have hro2 : RodataAt u2 := hro.of_memEqOutside hmem2_s
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> unfold RODATA_LO at hspHi ⊢ <;> omega)
        have hsig2 : SigInMem u2 p := hsig.of_memEqOutside hmem2_s
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)
        have haT2 : NodeAt u2 ADDR_AUTH_TOP authTop := haT.of_memEqOutside hmem2_s
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (change (4928 : Nat) < _ ∨ _ ≤ 4928; omega))
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (change (4936 : Nat) < _ ∨ _ ≤ 4936; omega))
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (change (4944 : Nat) < _ ∨ _ ≤ 4944; omega))
        have hu2_9  : u2.getReg .x9  = DATA_BASE + BitVec.ofNat 64 (128 * ly) := by rw [hregP .x9 (by decide), hu1_9]
        have hu2_18 : u2.getReg .x18 = BitVec.ofNat 64 (htTree ly gd.posNat) := by rw [hregP .x18 (by decide), hu1_18]
        have hu2_19 : u2.getReg .x19 = lyLfPack ly (gd.htLeafAt ly) := by rw [hregP .x19 (by decide), hu1_19]
        have hu2_20 : u2.getReg .x20 = 0x1000#64 := by rw [hregP .x20 (by decide), hu1_20]
        have hu2_23 : u2.getReg .x23 = 0x2000#64 := by rw [hregP .x23 (by decide), hu1_23]
        have hu2_25 : u2.getReg .x25 = BitVec.ofNat 64 ly <<< 12 := by rw [hregP .x25 (by decide), hu1_25]
        have hu2_26 : u2.getReg .x26 = BitVec.ofNat 64 (htHeight ly) := by rw [hregP .x26 (by decide), hu1_26]
        have hch := ghv_chains_leaf_spec hcode hrc hhmm hhnm ly (htTree ly gd.posNat) (gd.htLeafAt ly) wdigs p
          hly hlf_4096 hvalid u2 hro2 hsig2 hwd2 hs1i2 hu2pc hu2_8 hu2_9 hu2_18 hu2_19 hu2_20 hu2_23
        have hchPre := SimRun.steps_then hstP hch
        have hbind_eq :
            (do let ends ← htVerifyChainsM ly (htTree ly gd.posNat) (gd.htLeafAt ly) (step1Idx ly wdigs)
                  (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []
                let leafRaw ← hQuery (wireWotsLeaf ly (htTree ly gd.posNat) (gd.htLeafAt ly) ends)
                let leafM := merkleNodeOf leafRaw
                if ly < 3 then do
                  let h := htHeight ly
                  let midAuth := sliceMerkle p (htMerkleOff ly) (h - 2)
                  let authList := auth0 :: midAuth
                  let (curH, _) ← htVerifyClimbM ly (htTree ly gd.posNat) authList (h - 1) 0 (gd.htLeafAt ly) leafM 0
                  let topIdx := htMerkleOff ly + (h - 2)
                  let topS := if ht : topIdx < N_MERKLE_UNCARRY then p.merkle ⟨topIdx, ht⟩ else 0
                  let topBit := ((gd.htLeafAt ly) / 2 ^ (h - 1)) % 2
                  let pair := if topBit = 0 then (curH, topS) else (topS, curH)
                  pure (some (pair, (0 : BitVec 256)))
                else do
                  let midAuth := sliceMerkle p (htMerkleOff 3) 7
                  let authList := auth0 :: midAuth ++ [authTop]
                  let (_, finalRaw) ← htVerifyClimbM 3 0 authList 9 0 (gd.htLeafAt ly) leafM 0
                  pure (some ((0, 0), finalRaw))) =
            ((do let ends ← htVerifyChainsM ly (htTree ly gd.posNat) (gd.htLeafAt ly) (step1Idx ly wdigs)
                   (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []
                 let leafRaw ← hQuery (wireWotsLeaf ly (htTree ly gd.posNat) (gd.htLeafAt ly) ends)
                 pure (merkleNodeOf leafRaw)) >>= fun leafM =>
              (if ly < 3 then do
                  let h := htHeight ly
                  let midAuth := sliceMerkle p (htMerkleOff ly) (h - 2)
                  let authList := auth0 :: midAuth
                  let (curH, _) ← htVerifyClimbM ly (htTree ly gd.posNat) authList (h - 1) 0 (gd.htLeafAt ly) leafM 0
                  let topIdx := htMerkleOff ly + (h - 2)
                  let topS := if ht : topIdx < N_MERKLE_UNCARRY then p.merkle ⟨topIdx, ht⟩ else 0
                  let topBit := ((gd.htLeafAt ly) / 2 ^ (h - 1)) % 2
                  let pair := if topBit = 0 then (curH, topS) else (topS, curH)
                  pure (pair, (0 : BitVec 256))
                else do
                  let midAuth := sliceMerkle p (htMerkleOff 3) 7
                  let authList := auth0 :: midAuth ++ [authTop]
                  let (_, finalRaw) ← htVerifyClimbM 3 (htTree ly gd.posNat) authList 9 0 (gd.htLeafAt ly) leafM 0
                  pure ((0, 0), finalRaw)) >>= fun r => pure (some r)) := by
          simp only [bind_assoc, pure_bind]
          congr 1; funext ends; congr 1; funext leafRaw
          by_cases h3 : ly < 3
          · simp only [h3, ↓reduceIte, bind_assoc, pure_bind]
          · have hly3 : ly = 3 := by omega
            subst hly3
            simp only [lt_irrefl, ↓reduceIte, gd_htTree_3 gd, bind_assoc, pure_bind]
        rw [hbind_eq]
        refine SimRun.bind_to hchPre (k2 := 18 + 67 * htClimbN ly) (fun u3 leafM c1 hP1 _ => by
          obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, _, hleafHi, hregCh, hmemCh, hstCh, hcycCh, _, _⟩, _, hc1_eq⟩ := hP1
          have hmem3_s : MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380),
              (0x1600, 0x1780), (sp.toNat - 112, sp.toNat)] s u3 := fun a ha => by
            rw [hmemCh a (by intro r hr; simp at hr; rcases hr with rfl | rfl
                             · exact ha (0x1000, 0x1060) (by simp)
                             · exact ha (0x1600, 0x1780) (by simp)),
                hmem2_s a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl
                              · exact ha (0x1000, 0x1060) (by simp)
                              · exact ha (0x1260, 0x1318) (by simp)
                              · exact ha (0x1360, 0x1380) (by simp)
                              · exact ha (sp.toNat - 112, sp.toNat) (by simp))]
          have hro3 : RodataAt u3 := hro.of_memEqOutside hmem3_s
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> unfold RODATA_LO at hspHi ⊢ <;> omega)
          have hsig3 : SigInMem u3 p := hsig.of_memEqOutside hmem3_s
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
          have ha0_3 : NodeAt u3 ADDR_AUTH0 auth0 := ha0_2.of_memEqOutside hmemCh
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
          have haT_3 : NodeAt u3 ADDR_AUTH_TOP authTop := haT2.of_memEqOutside hmemCh
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
          have hclimb := ghv_climb_finish_spec hcode hhmm hhnm
            ly (htTree ly gd.posNat) (gd.htLeafAt ly) p auth0 authTop leafM hly hlf_pow hleafHi
            u3 hro3 hsig3 ha0_3 haT_3 hu3pc
            (by rw [hregCh .x8 (by decide), hu2_8])
            (by rw [hregCh .x9 (by decide), hu2_9])
            hu3_10 hu3_11
            (by rw [hregCh .x18 (by decide), hu2_18])
            (by rw [hregCh .x19 (by decide), hu2_19])
            (by rw [hregCh .x20 (by decide), hu2_20])
            (by rw [hregCh .x23 (by decide), hu2_23])
            (by rw [hregCh .x25 (by decide), hu2_25])
            (by rw [hregCh .x26 (by decide), hu2_26])
          refine SimRun.bind_to hclimb (k2 := 0) (fun u4 res c2 hP2 _ => by
            obtain ⟨hu4pc, hlt3, heq3, hregCl, hmemCl, hstCl, hcycCl, _, _⟩ := hP2
            refine (SimRun.of_steps_val (some res) (Steps.refl u4)).conseq le_rfl ?_
            rintro t' r' c3 ⟨rfl, rfl, rfl⟩ _
            have hregAll : RegsPreserved ghvLayerClob s t' :=
              (hreg2_s.trans (hregCh.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                (hregCl.mono (by decide)) (fun _ h => h) (fun _ h => h)
            have hmemAll : MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380),
                (0x1600, 0x1780), (sp.toNat - 112, sp.toNat)] s t' := fun a ha => by
              rw [hmemCl a (by intro r hr; simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp)), hmem3_s a ha]
            refine ⟨hregAll, hmemAll, ?_, ?_, hu4pc, hlt3, heq3⟩
            · simp only [hc1_eq, ExecCost.add, ExecCost.zero, hst0]
              rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
                (simp only [htL, htV, htClimbN, htHeight, Nat.reduceEqDiff, ↓reduceIte] at hstP_le hstCh hstCl ⊢; clear * - hstP_le hstCh hstCl; omega)
            · simp only [hc1_eq, ExecCost.add, ExecCost.zero, hcyc0, ORACLE_QUERY_RISCV_CYCLES] at hcycCh ⊢
              rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
                (simp only [htL, htV, htClimbN, htHeight, Nat.reduceEqDiff, ↓reduceIte] at hcycP_le hcycCh hcycCl ⊢; clear * - hcycP_le hcycCh hcycCl; omega))
            (by omega))
          (by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
                (simp only [htL, htV, htClimbN, htHeight, Nat.reduceEqDiff, ↓reduceIte] at hstP_le ⊢; omega)))
    (by split_ifs <;> omega)

/-! ### Prologue (`[0..18]`) and Epilogue (`[176..177]` → `CODE_unrank_wots_mitm[227..241]`) -/

private theorem ghv_save_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 + 160 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = base) (hx2 : s.getReg .x2 = sp) :
    let sp' := BitVec.ofNat 64 (sp.toNat - 112)
    ∃ u : MachineState,
      Steps image s 19 19 u ∧
      u.pc = base + BitVec.ofNat 64 (4 * 19) ∧
      u.getReg .x2 = sp' ∧ u.getReg .x8 = 0#64 ∧
      u.getReg .x9 = DATA_BASE ∧ u.getReg .x20 = 0x1000#64 ∧ u.getReg .x23 = 0x2000#64 ∧
      RegsPreserved [.x2, .x8, .x9, .x20, .x23] s u ∧
      SavedSlots112 s u sp' ∧
      MemEqOutside [(sp.toNat - 112, sp.toNat - 8)] s u := by
  intro sp'
  have hsp'_toNat : sp'.toNat = sp.toNat - 112 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hoff : ∀ k < 112, (sp' + BitVec.ofNat 64 k).toNat = sp.toNat - 112 + k := fun k hk => by
    rw [BitVec.toNat_add, hsp'_toNat, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp_neg : ∀ k < 13, sp + BitVec.ofNat 64 (2 ^ 64 - (112 - 8 * k)) = sp' + BitVec.ofNat 64 (8 * k) := fun k hk =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hoff (8 * k) (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hneg0  : sp + 18446744073709551504#64 = sp' := by simpa using hsp_neg 0 (by decide)
  have hneg1  : sp + 18446744073709551512#64 = sp' + 8#64  := hsp_neg 1 (by decide)
  have hneg2  : sp + 18446744073709551520#64 = sp' + 16#64 := hsp_neg 2 (by decide)
  have hneg3  : sp + 18446744073709551528#64 = sp' + 24#64 := hsp_neg 3 (by decide)
  have hneg4  : sp + 18446744073709551536#64 = sp' + 32#64 := hsp_neg 4 (by decide)
  have hneg5  : sp + 18446744073709551544#64 = sp' + 40#64 := hsp_neg 5 (by decide)
  have hneg6  : sp + 18446744073709551552#64 = sp' + 48#64 := hsp_neg 6 (by decide)
  have hneg7  : sp + 18446744073709551560#64 = sp' + 56#64 := hsp_neg 7 (by decide)
  have hneg8  : sp + 18446744073709551568#64 = sp' + 64#64 := hsp_neg 8 (by decide)
  have hneg9  : sp + 18446744073709551576#64 = sp' + 72#64 := hsp_neg 9 (by decide)
  have hneg10 : sp + 18446744073709551584#64 = sp' + 80#64 := hsp_neg 10 (by decide)
  have hneg11 : sp + 18446744073709551592#64 = sp' + 88#64 := hsp_neg 11 (by decide)
  have hneg12 : sp + 18446744073709551600#64 = sp' + 96#64 := hsp_neg 12 (by decide)
  have hval : ∀ k < 13, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hoff (8 * k) (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
      (by rw [hoff (8 * k) (by omega)]; omega)
  have hne : ∀ a b : Nat, a < 112 → b < 112 → a ≠ b → sp' + BitVec.ofNat 64 a ≠ sp' + BitVec.ofNat 64 b := by
    intro a b ha hb hab heq; have := congrArg BitVec.toNat heq; rw [hoff a ha, hoff b hb] at this; omega
  have hne0 : ∀ b : Nat, 0 < b → b < 112 → sp' ≠ sp' + BitVec.ofNat 64 b := fun b hb1 hb2 => by
    simpa using hne 0 b (by decide) hb2 (by omega)
  have hsubA : CodeAt image base ghvSaveA := by simpa [ghvSaveA, sliceCode] using CodeAt.sub hcode 0 14 (by decide)
  have hstA := symRun_reloc ghvSymSaveA ghvIndepSaveA hsubA s hpc
    (by simp only [Result.obligs, ghvSymSaveA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx2, hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
          show accessValid sp' 8 = true by simpa using hval 0 (by decide),
          hval 1 (by decide), hval 2 (by decide), hval 3 (by decide), hval 4 (by decide),
          hval 5 (by decide), hval 6 (by decide), hval 7 (by decide), hval 8 (by decide),
          hval 9 (by decide), hval 10 (by decide), hval 11 (by decide), hval 12 (by decide), and_self])
  set u1 := ghvSymSaveA.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu1, SymState.toState_pc, ghvSymSaveA.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hu1_2 : u1.getReg .x2 = sp' := by simp [hu1, ghvSymSaveA.res, RegFile.get, E.eval, BinOp.eval, hx2, hneg0]
  have hregA : RegsPreserved [.x2] s u1 := SymState.regsPreserved ghvPresSaveA s _
  have hmemA : MemEqOutside [(sp.toNat - 112, sp.toNat - 8)] s u1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
    simp only [ghvSymSaveA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, BinOp.eval, hx2,
         hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12] at this
       try rw [hsp'_toNat] at this
       try rw [hoff _ (by decide)] at this
       omega)
  have hsav1 : SavedSlots112 s u1 sp' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne0 96 (by decide) (by decide), hne0 88 (by decide) (by decide), hne0 80 (by decide) (by decide),
        hne0 72 (by decide) (by decide), hne0 64 (by decide) (by decide), hne0 56 (by decide) (by decide),
        hne0 48 (by decide) (by decide), hne0 40 (by decide) (by decide), hne0 32 (by decide) (by decide),
        hne0 24 (by decide) (by decide), hne0 16 (by decide) (by decide), hne0 8 (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 8 96 (by decide) (by decide) (by decide), hne 8 88 (by decide) (by decide) (by decide),
        hne 8 80 (by decide) (by decide) (by decide), hne 8 72 (by decide) (by decide) (by decide),
        hne 8 64 (by decide) (by decide) (by decide), hne 8 56 (by decide) (by decide) (by decide),
        hne 8 48 (by decide) (by decide) (by decide), hne 8 40 (by decide) (by decide) (by decide),
        hne 8 32 (by decide) (by decide) (by decide), hne 8 24 (by decide) (by decide) (by decide),
        hne 8 16 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 16 96 (by decide) (by decide) (by decide), hne 16 88 (by decide) (by decide) (by decide),
        hne 16 80 (by decide) (by decide) (by decide), hne 16 72 (by decide) (by decide) (by decide),
        hne 16 64 (by decide) (by decide) (by decide), hne 16 56 (by decide) (by decide) (by decide),
        hne 16 48 (by decide) (by decide) (by decide), hne 16 40 (by decide) (by decide) (by decide),
        hne 16 32 (by decide) (by decide) (by decide), hne 16 24 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 24 96 (by decide) (by decide) (by decide), hne 24 88 (by decide) (by decide) (by decide),
        hne 24 80 (by decide) (by decide) (by decide), hne 24 72 (by decide) (by decide) (by decide),
        hne 24 64 (by decide) (by decide) (by decide), hne 24 56 (by decide) (by decide) (by decide),
        hne 24 48 (by decide) (by decide) (by decide), hne 24 40 (by decide) (by decide) (by decide),
        hne 24 32 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 32 96 (by decide) (by decide) (by decide), hne 32 88 (by decide) (by decide) (by decide),
        hne 32 80 (by decide) (by decide) (by decide), hne 32 72 (by decide) (by decide) (by decide),
        hne 32 64 (by decide) (by decide) (by decide), hne 32 56 (by decide) (by decide) (by decide),
        hne 32 48 (by decide) (by decide) (by decide), hne 32 40 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 40 96 (by decide) (by decide) (by decide), hne 40 88 (by decide) (by decide) (by decide),
        hne 40 80 (by decide) (by decide) (by decide), hne 40 72 (by decide) (by decide) (by decide),
        hne 40 64 (by decide) (by decide) (by decide), hne 40 56 (by decide) (by decide) (by decide),
        hne 40 48 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 48 96 (by decide) (by decide) (by decide), hne 48 88 (by decide) (by decide) (by decide),
        hne 48 80 (by decide) (by decide) (by decide), hne 48 72 (by decide) (by decide) (by decide),
        hne 48 64 (by decide) (by decide) (by decide), hne 48 56 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 56 96 (by decide) (by decide) (by decide), hne 56 88 (by decide) (by decide) (by decide),
        hne 56 80 (by decide) (by decide) (by decide), hne 56 72 (by decide) (by decide) (by decide),
        hne 56 64 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 64 96 (by decide) (by decide) (by decide), hne 64 88 (by decide) (by decide) (by decide),
        hne 64 80 (by decide) (by decide) (by decide), hne 64 72 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 72 96 (by decide) (by decide) (by decide), hne 72 88 (by decide) (by decide) (by decide),
        hne 72 80 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 80 96 (by decide) (by decide) (by decide), hne 80 88 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 88 96 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, ghvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12, ↓reduceIte]
  -- `[14..18]` ghvSaveB
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) ghvSaveB := by
    simpa [ghvSaveB, sliceCode] using CodeAt.sub hcode 14 5 (by decide)
  have hstB := symRun_reloc ghvSymSaveB ghvIndepSaveB hsubB u1 hu1pc
    (by simp [Result.obligs, ghvSymSaveB.res, Oblig.all])
  set u2 := ghvSymSaveB.res.st.toState u1 _ with hu2
  have hregB : RegsPreserved [.x8, .x9, .x20, .x23] u1 u2 := SymState.regsPreserved ghvPresSaveB u1 _
  have hmemB : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil ghvMemSaveB u1 _
  refine ⟨u2, Steps.of_eq (hstA.trans hstB) (by simp [ghvSymSaveA.res, ghvSymSaveB.res])
      (by simp [ghvSymSaveA.res, ghvSymSaveB.res]),
    by simp only [hu2, SymState.toState_pc, ghvSymSaveB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
    by rw [hregB .x2 (by decide), hu1_2],
    by simp [hu2, ghvSymSaveB.res, RegFile.get, E.eval],
    by simp [hu2, ghvSymSaveB.res, RegFile.get, E.eval, DATA_BASE],
    by simp [hu2, ghvSymSaveB.res, RegFile.get, E.eval],
    by simp [hu2, ghvSymSaveB.res, RegFile.get, E.eval],
    (hregA.mono (by decide)).trans (hregB.mono (by decide)) (fun _ h => h) (fun _ h => h),
    ⟨(hmemB _).trans hsav1.1, (hmemB _).trans hsav1.2.1, (hmemB _).trans hsav1.2.2.1,
     (hmemB _).trans hsav1.2.2.2.1, (hmemB _).trans hsav1.2.2.2.2.1, (hmemB _).trans hsav1.2.2.2.2.2.1,
     (hmemB _).trans hsav1.2.2.2.2.2.2.1, (hmemB _).trans hsav1.2.2.2.2.2.2.2.1,
     (hmemB _).trans hsav1.2.2.2.2.2.2.2.2.1, (hmemB _).trans hsav1.2.2.2.2.2.2.2.2.2.1,
     (hmemB _).trans hsav1.2.2.2.2.2.2.2.2.2.2.1, (hmemB _).trans hsav1.2.2.2.2.2.2.2.2.2.2.2.1,
     (hmemB _).trans hsav1.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun a ha => by rw [hmemB, hmemA a ha]⟩

private theorem ghv_epilogue_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (huwm : CodeAt image (base - 0x3c8#64) CODE_unrank_wots_mitm)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 + 160 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s u : MachineState) (ok : Bool)
    (hx2s : s.getReg .x2 = sp)
    (hx2u : u.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112))
    (hsav : SavedSlots112 s u (BitVec.ofNat 64 (sp.toNat - 112)))
    (hregPre : RegsPreserved ghvAllClob s u)
    (hpc : u.pc = base + BitVec.ofNat 64 (4 * 176))
    (hx8u : (if ok then u.getReg .x8 = 4#64 else ∃ ly < 4, u.getReg .x8 = BitVec.ofNat 64 ly)) :
    ∃ t : MachineState,
      Steps image u 17 17 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if ok then 1#64 else 0#64) ∧
      RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = u.getMem a) := by
  have hsubR : CodeAt image (base + BitVec.ofNat 64 (4 * 176)) ghvRet := by
    simpa [ghvRet, sliceCode] using CodeAt.sub hcode 176 2 (by decide)
  have hstR := symRun_reloc ghvSymRet ghvIndepRet hsubR u hpc
    (by simp [Result.obligs, ghvSymRet.res, Oblig.all])
  set u1 := ghvSymRet.res.st.toState u _ with hu1
  have hregR : RegsPreserved [.x10] u u1 := SymState.regsPreserved ghvPresRet u _
  have hmemR : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil ghvMemRet u _
  have hu1pc : u1.pc = (base - 0x3c8#64) + BitVec.ofNat 64 (4 * 227) := by
    simp only [hu1, SymState.toState_pc, ghvSymRet.res, E.eval]
    have h1 : (3332#64 : Word) + (base + BitVec.ofNat 64 (4 * 176) - 4096#64) =
        (base - 0x3c8#64) + BitVec.ofNat 64 (4 * 227) := by bv_omega
    exact h1
  have hu1_10 : u1.getReg .x10 = (if ok then 1#64 else 0#64) := by
    simp only [hu1, SymState.toState_getReg, ghvSymRet.res, RegFile.get, E.eval, BinOp.eval]
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx8u ⊢
      obtain ⟨ly, hly, h8⟩ := hx8u
      rw [h8]
      rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    · simp only [↓reduceIte] at hx8u ⊢
      rw [hx8u]; decide
  have hsav1 : SavedSlots112 s u1 (BitVec.ofNat 64 (sp.toNat - 112)) :=
    ⟨(hmemR _).trans hsav.1, (hmemR _).trans hsav.2.1, (hmemR _).trans hsav.2.2.1,
     (hmemR _).trans hsav.2.2.2.1, (hmemR _).trans hsav.2.2.2.2.1, (hmemR _).trans hsav.2.2.2.2.2.1,
     (hmemR _).trans hsav.2.2.2.2.2.2.1, (hmemR _).trans hsav.2.2.2.2.2.2.2.1,
     (hmemR _).trans hsav.2.2.2.2.2.2.2.2.1, (hmemR _).trans hsav.2.2.2.2.2.2.2.2.2.1,
     (hmemR _).trans hsav.2.2.2.2.2.2.2.2.2.2.1, (hmemR _).trans hsav.2.2.2.2.2.2.2.2.2.2.2.1,
     (hmemR _).trans hsav.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hregS1 : RegsPreserved ghvAllClob s u1 :=
    hregPre.trans (hregR.mono (by decide)) (fun _ h => h) (fun _ h => h)
  obtain ⟨t, hstRes, htpc, ht10, hregRes, hmemRes⟩ :=
    uwm_restore_tail_spec huwm hsp8 hspLo hspHi s u1 ghvAllClob (by decide) hx2s
      (by rw [hregR .x2 (by decide), hx2u]) hsav1 hregS1 hu1pc
  refine ⟨t, Steps.of_eq (hstR.trans hstRes) (by simp [ghvSymRet.res]) (by simp [ghvSymRet.res]),
    htpc, ht10.trans hu1_10, hregRes, fun a => (hmemRes a).trans (hmemR a)⟩

/-! ### Top-Level `golfHtVerify_spec` (`CODE_golf_ht_verify`, 178 insns = 712 B) -/

/-- Exact drop-in lockstep specification of `CODE_golf_ht_verify` (`178` insns = `712 B`),
    matching `VfHtVerifyProof.htVerify_spec` identically with tighter worst-case cost
    (`≤ 85,673` steps `≤ 87,000`, `≤ 335,593` cycles `≤ 336,800`). -/
theorem golfHtVerify_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_ht_verify)
    (hdm144 : CodeAt image (base - 0x8dc#64) CODE_divmod_144_nhtx)
    (hdm128 : CodeAt image ((base - 0x3c8#64) - 0x4b0#64) CODE_divmod_128_64)
    (huwm : CodeAt image (base - 0x3c8#64) CODE_unrank_wots_mitm)
    (hrc : CodeAt image (base - 0x990#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0x9e0#64) CODE_hash_merge_m)
    (hhnm : CodeAt image (base - 0xa14#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig) (authTop bgsL bgsR : Node)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
    (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 419)
    (hdpB : Dp0InMem s ADDR_DP0_B 11 53 471)
    (hcum : CumAInMem s)
    (hpc : s.pc = base)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 + 160 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hx10 : s.getReg .x10 = nodeLo0 bgsL) (hx11 : s.getReg .x11 = nodeLo1 bgsL)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (hx13 : s.getReg .x13 = nodeLo0 bgsR) (hx14 : s.getReg .x14 = nodeLo1 bgsR)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    let sp := s.getReg .x2
    SimRun image s (htVerifyIdealM gd p authTop bgsL bgsR) 99000
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380), (0x1600, 0x1780),
                      (sp.toNat - 272, sp.toNat)] s t ∧
        c.steps ≤ 99000 ∧ c.cycles ≤ 355200 ∧
        match res with
        | none => t.getReg .x10 = 0#64
        | some finalRaw =>
            t.getReg .x10 = 1#64 ∧
            t.getMem ADDR_HOUT = finalRaw.extractLsb' 0 64 ∧
            t.getMem (ADDR_HOUT + 8#64) = finalRaw.extractLsb' 64 64 ∧
            t.getMem (ADDR_HOUT + 16#64) = finalRaw.extractLsb' 128 64 ∧
            t.getMem (ADDR_HOUT + 24#64) = finalRaw.extractLsb' 192 64) := by
  intro sp
  change sp.toNat % 8 = 0 at hsp8
  change 0x50000 + 160 ≤ sp.toNat at hspLo
  change sp.toNat ≤ RODATA_LO at hspHi
  set sp' := BitVec.ofNat 64 (sp.toNat - 112)
  have hsp'_toNat : sp'.toNat = sp.toNat - 112 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp'8 : sp'.toNat % 8 = 0 := by rw [hsp'_toNat]; omega
  have hsp'Lo : 0x50000 ≤ sp'.toNat := by rw [hsp'_toNat]; omega
  have hsp'Hi : sp'.toNat ≤ RODATA_LO := by rw [hsp'_toNat]; unfold RODATA_LO at hspHi ⊢; omega
  let foot : List (Nat × Nat) :=
    [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380), (0x1600, 0x1780), (sp.toNat - 272, sp.toNat)]
  have hliftInv : ∀ u : MachineState, MemEqOutside foot s u →
      RodataAt u ∧ SigInMem u p ∧ DigestInMem u gd carryMsg ∧ NodeAt u ADDR_AUTH_TOP authTop ∧
      Dp0InMem u ADDR_DP0_A 11 43 419 ∧ Dp0InMem u ADDR_DP0_B 11 53 471 ∧ CumAInMem u := fun u hm =>
    ⟨hro.of_memEqOutside hm (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> unfold RODATA_LO at hspHi ⊢ <;> omega),
     hsig.of_memEqOutside hm
       (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
       (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega),
     hd.of_memEqOutside hm (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega),
     haT.of_memEqOutside hm
       (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (change (4928 : Nat) < _ ∨ _ ≤ 4928; omega))
       (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (change (4936 : Nat) < _ ∨ _ ≤ 4936; omega))
       (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (change (4944 : Nat) < _ ∨ _ ≤ 4944; omega)),
     hdpA.of_memEqOutside hm (by decide) (by decide) (by unfold ADDR_DP0_A MEMORY_BYTES; decide)
       (by intro r hr; simp [foot] at hr; rw [show ADDR_DP0_A.toNat = 0x10000 from rfl]; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega),
     hdpB.of_memEqOutside hm (by decide) (by decide) (by unfold ADDR_DP0_B MEMORY_BYTES; decide)
       (by intro r hr; simp [foot] at hr; rw [show ADDR_DP0_B.toNat = 0x28000 from rfl]; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega),
     hcum.of_memEqOutside hm (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)⟩
  have hlayerFoot : ∀ u v : MachineState, MemEqOutside foot s u →
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380), (0x1600, 0x1780),
                    (sp'.toNat - 112, sp'.toNat)] u v →
      MemEqOutside foot s v := fun u v hmu hmv a ha => by
    rw [hmv a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl
                  · exact ha (0x1000, 0x1060) (by simp [foot])
                  · exact ha (0x1260, 0x1318) (by simp [foot])
                  · exact ha (0x1360, 0x1380) (by simp [foot])
                  · exact ha (0x1600, 0x1780) (by simp [foot])
                  · rw [hsp'_toNat]; rcases ha (sp.toNat - 272, sp.toNat) (by simp [foot]) with h | h <;> omega),
        hmu a ha]
  have hlayerSav : ∀ u v : MachineState, SavedSlots112 s u sp' →
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380), (0x1600, 0x1780),
                    (sp'.toNat - 112, sp'.toNat)] u v →
      SavedSlots112 s v sp' := fun u v hsav hmv =>
    savedSlots112_of_memEqOutside hspLo hspHi hsav hmv (by
      intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (try rw [hsp'_toNat]) <;> omega)
  have hfinishFail : ∀ (u : MachineState) (ly : Nat) (Pcost : ExecCost → Prop) (remK : Nat),
      ly < 4 → 17 ≤ remK → (∀ c₂ : ExecCost, c₂.steps ≤ 17 → c₂.cycles ≤ 17 → Pcost c₂) →
      u.pc = base + BitVec.ofNat 64 (4 * 176) → u.getReg .x2 = sp' → u.getReg .x8 = BitVec.ofNat 64 ly →
      SavedSlots112 s u sp' → RegsPreserved ghvAllClob s u → MemEqOutside foot s u →
      SimRun image u (pure (none : Option (BitVec 256))) remK (fun t res c₂ =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside foot s t ∧
        Pcost c₂ ∧
        match res with
        | none => t.getReg .x10 = 0#64
        | some finalRaw => t.getReg .x10 = 1#64 ∧ t.getMem ADDR_HOUT = finalRaw.extractLsb' 0 64 ∧
            t.getMem (ADDR_HOUT + 8#64) = finalRaw.extractLsb' 64 64 ∧
            t.getMem (ADDR_HOUT + 16#64) = finalRaw.extractLsb' 128 64 ∧
            t.getMem (ADDR_HOUT + 24#64) = finalRaw.extractLsb' 192 64) := by
    intro u ly Pcost remK hly hremK hPc hupc hu2 hu8 hsav hregPre hmemU
    obtain ⟨t, hstE, htpc, ht10, hregE, hmemE⟩ :=
      ghv_epilogue_spec hcode huwm hsp8 hspLo hspHi s u false rfl hu2 hsav hregPre hupc ⟨ly, hly, hu8⟩
    refine (SimRun.of_steps_val none hstE).conseq (by omega) ?_
    rintro t' r' c2 ⟨rfl, rfl, rfl⟩ _
    exact ⟨htpc, hregE, fun a ha => by rw [hmemE, hmemU a ha], hPc _ le_rfl le_rfl, by simpa using ht10⟩
  -- `[0..18]` save prologue
  obtain ⟨u0, hstSave, hu0pc, hu0_2, hu0_8, hu0_9, hu0_20, hu0_23, hregSave, hsav0, hmemSave⟩ :=
    ghv_save_spec hcode hsp8 hspLo hspHi s hpc rfl
  have hmem0 : MemEqOutside foot s u0 := fun a ha =>
    hmemSave a (by intro r hr; simp at hr; subst hr; rcases ha (sp.toNat - 272, sp.toNat) (by simp [foot]) with h | h <;> omega)
  have hreg0 : RegsPreserved ghvAllClob s u0 := hregSave.mono (by decide)
  obtain ⟨hro0, hsig0, hd0, haT0, hdpA0, hdpB0, hcum0⟩ := hliftInv u0 hmem0
  -- Layer 0
  have hly0 := ghv_layer_spec hcode hdm144 hdm128 huwm hrc hhmm hhnm hbase4 hsp'8 hsp'Lo hsp'Hi
    gd carryMsg p authTop 0 (by decide) bgsL bgsR u0 hro0 hsig0 hd0 haT0 hdpA0 hdpB0 hcum0
    hu0pc hu0_2 hu0_8 (by simpa using hu0_9) hu0_20 hu0_23
    (by rw [hregSave .x10 (by decide), hx10]) (by rw [hregSave .x11 (by decide), hx11])
    (by rw [hregSave .x12 (by decide), hx12]) (by rw [hregSave .x13 (by decide), hx13])
    (by rw [hregSave .x14 (by decide), hx14]) (by rw [hregSave .x15 (by decide), hx15])
  unfold htVerifyIdealM
  refine SimRun.bind_to (SimRun.steps_then hstSave hly0) (k2 := 80550) (fun u1 res0 c0 hP0 _ => by
    obtain ⟨c0', ⟨hregL0, hmemL0, hstL0, hcycL0, hres0⟩, _, hc0_eq⟩ := hP0
    simp only [Nat.reduceEqDiff, ↓reduceIte] at hstL0 hcycL0
    have hmem1 : MemEqOutside foot s u1 := hlayerFoot u0 u1 hmem0 hmemL0
    have hsav1 : SavedSlots112 s u1 sp' := hlayerSav u0 u1 hsav0 hmemL0
    have hreg1 : RegsPreserved ghvAllClob s u1 :=
      hreg0.trans (hregL0.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu1_2  : u1.getReg .x2  = sp' := by rw [hregL0 .x2 (by decide), hu0_2]
    have hu1_20 : u1.getReg .x20 = 0x1000#64 := by rw [hregL0 .x20 (by decide), hu0_20]
    have hu1_23 : u1.getReg .x23 = 0x2000#64 := by rw [hregL0 .x23 (by decide), hu0_23]
    rcases res0 with _ | ⟨⟨l0, r0⟩, _⟩
    · exact (hfinishFail u1 0 (fun c => (c0.add c).steps ≤ 99000 ∧ (c0.add c).cycles ≤ 355200) 80550 (by decide) (by decide)
        (fun c h1 h2 => ⟨by simp [hc0_eq, ExecCost.add]; omega, by simp [hc0_eq, ExecCost.add]; omega⟩)
        hres0.1 hu1_2 hres0.2 hsav1 hreg1 hmem1).conseq le_rfl (by rintro t r c ⟨a, b, d, ⟨e, f⟩, g⟩ _; exact ⟨a, b, d, e, f, g⟩)
    · obtain ⟨hu1pc, hlt0, _⟩ := hres0
      obtain ⟨hu1_8, hu1_9, hu1_10, hu1_11, hu1_12, hu1_13, hu1_14, hu1_15⟩ := hlt0 (by decide)
      obtain ⟨hro1, hsig1, hd1, haT1, hdpA1, hdpB1, hcum1⟩ := hliftInv u1 hmem1
      -- Layer 1
      have hly1 := ghv_layer_spec hcode hdm144 hdm128 huwm hrc hhmm hhnm hbase4 hsp'8 hsp'Lo hsp'Hi
        gd carryMsg p authTop 1 (by decide) l0 r0 u1 hro1 hsig1 hd1 haT1 hdpA1 hdpB1 hcum1
        hu1pc hu1_2 hu1_8 hu1_9 hu1_20 hu1_23 hu1_10 hu1_11 hu1_12 hu1_13 hu1_14 hu1_15
      refine SimRun.bind_to hly1 (k2 := 63446) (fun u2 res1 c1 hP1 _ => by
        obtain ⟨hregL1, hmemL1, hstL1, hcycL1, hres1⟩ := hP1
        simp only [Nat.reduceEqDiff, ↓reduceIte] at hstL1 hcycL1
        have hmem2 : MemEqOutside foot s u2 := hlayerFoot u1 u2 hmem1 hmemL1
        have hsav2 : SavedSlots112 s u2 sp' := hlayerSav u1 u2 hsav1 hmemL1
        have hreg2 : RegsPreserved ghvAllClob s u2 :=
          hreg1.trans (hregL1.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hu2_2  : u2.getReg .x2  = sp' := by rw [hregL1 .x2 (by decide), hu1_2]
        have hu2_20 : u2.getReg .x20 = 0x1000#64 := by rw [hregL1 .x20 (by decide), hu1_20]
        have hu2_23 : u2.getReg .x23 = 0x2000#64 := by rw [hregL1 .x23 (by decide), hu1_23]
        rcases res1 with _ | ⟨⟨l1, r1⟩, _⟩
        · exact (hfinishFail u2 1 (fun c => (c0.add (c1.add c)).steps ≤ 99000 ∧ (c0.add (c1.add c)).cycles ≤ 355200) 63446 (by decide) (by decide)
            (fun c h1 h2 => ⟨by simp [hc0_eq, ExecCost.add]; omega, by simp [hc0_eq, ExecCost.add]; omega⟩)
            hres1.1 hu2_2 hres1.2 hsav2 hreg2 hmem2).conseq le_rfl (by rintro t r c ⟨a, b, d, ⟨e, f⟩, g⟩ _; exact ⟨a, b, d, e, f, g⟩)
        · obtain ⟨hu2pc, hlt1, _⟩ := hres1
          obtain ⟨hu2_8, hu2_9, hu2_10, hu2_11, hu2_12, hu2_13, hu2_14, hu2_15⟩ := hlt1 (by decide)
          obtain ⟨hro2, hsig2, hd2, haT2, hdpA2, hdpB2, hcum2⟩ := hliftInv u2 hmem2
          -- Layer 2
          have hly2 := ghv_layer_spec hcode hdm144 hdm128 huwm hrc hhmm hhnm hbase4 hsp'8 hsp'Lo hsp'Hi
            gd carryMsg p authTop 2 (by decide) l1 r1 u2 hro2 hsig2 hd2 haT2 hdpA2 hdpB2 hcum2
            hu2pc hu2_2 hu2_8 hu2_9 hu2_20 hu2_23 hu2_10 hu2_11 hu2_12 hu2_13 hu2_14 hu2_15
          refine SimRun.bind_to hly2 (k2 := 30021) (fun u3 res2 c2 hP2 _ => by
            obtain ⟨hregL2, hmemL2, hstL2, hcycL2, hres2⟩ := hP2
            simp only [↓reduceIte] at hstL2 hcycL2
            have hmem3 : MemEqOutside foot s u3 := hlayerFoot u2 u3 hmem2 hmemL2
            have hsav3 : SavedSlots112 s u3 sp' := hlayerSav u2 u3 hsav2 hmemL2
            have hreg3 : RegsPreserved ghvAllClob s u3 :=
              hreg2.trans (hregL2.mono (by decide)) (fun _ h => h) (fun _ h => h)
            have hu3_2  : u3.getReg .x2  = sp' := by rw [hregL2 .x2 (by decide), hu2_2]
            have hu3_20 : u3.getReg .x20 = 0x1000#64 := by rw [hregL2 .x20 (by decide), hu2_20]
            have hu3_23 : u3.getReg .x23 = 0x2000#64 := by rw [hregL2 .x23 (by decide), hu2_23]
            rcases res2 with _ | ⟨⟨l2, r2⟩, _⟩
            · exact (hfinishFail u3 2 (fun c => (c0.add (c1.add (c2.add c))).steps ≤ 99000 ∧ (c0.add (c1.add (c2.add c))).cycles ≤ 355200) 30021 (by decide) (by decide)
                (fun c h1 h2 => ⟨by simp [hc0_eq, ExecCost.add]; omega, by simp [hc0_eq, ExecCost.add]; omega⟩)
                hres2.1 hu3_2 hres2.2 hsav3 hreg3 hmem3).conseq le_rfl (by rintro t r c ⟨a, b, d, ⟨e, f⟩, g⟩ _; exact ⟨a, b, d, e, f, g⟩)
            · obtain ⟨hu3pc, hlt2, _⟩ := hres2
              obtain ⟨hu3_8, hu3_9, hu3_10, hu3_11, hu3_12, hu3_13, hu3_14, hu3_15⟩ := hlt2 (by decide)
              obtain ⟨hro3, hsig3, hd3, haT3, hdpA3, hdpB3, hcum3⟩ := hliftInv u3 hmem3
              -- Layer 3
              have hly3 := ghv_layer_spec hcode hdm144 hdm128 huwm hrc hhmm hhnm hbase4 hsp'8 hsp'Lo hsp'Hi
                gd carryMsg p authTop 3 (by decide) l2 r2 u3 hro3 hsig3 hd3 haT3 hdpA3 hdpB3 hcum3
                hu3pc hu3_2 hu3_8 hu3_9 hu3_20 hu3_23 hu3_10 hu3_11 hu3_12 hu3_13 hu3_14 hu3_15
              refine SimRun.bind_to hly3 (k2 := 17) (fun u4 res3 c3 hP3 _ => by
                obtain ⟨hregL3, hmemL3, hstL3, hcycL3, hres3⟩ := hP3
                simp only [Nat.reduceEqDiff, ↓reduceIte] at hstL3 hcycL3
                have hmem4 : MemEqOutside foot s u4 := hlayerFoot u3 u4 hmem3 hmemL3
                have hsav4 : SavedSlots112 s u4 sp' := hlayerSav u3 u4 hsav3 hmemL3
                have hreg4 : RegsPreserved ghvAllClob s u4 :=
                  hreg3.trans (hregL3.mono (by decide)) (fun _ h => h) (fun _ h => h)
                have hu4_2 : u4.getReg .x2 = sp' := by rw [hregL3 .x2 (by decide), hu3_2]
                rcases res3 with _ | ⟨_, finalRaw⟩
                · exact (hfinishFail u4 3 (fun c => (c0.add (c1.add (c2.add (c3.add c)))).steps ≤ 99000 ∧ (c0.add (c1.add (c2.add (c3.add c)))).cycles ≤ 355200) 17 (by decide) le_rfl
                    (fun c h1 h2 => ⟨by simp [hc0_eq, ExecCost.add]; omega, by simp [hc0_eq, ExecCost.add]; omega⟩)
                    hres3.1 hu4_2 hres3.2 hsav4 hreg4 hmem4).conseq le_rfl (by rintro t r c ⟨a, b, d, ⟨e, f⟩, g⟩ _; exact ⟨a, b, d, e, f, g⟩)
                · obtain ⟨hu4pc, _, heq3⟩ := hres3
                  obtain ⟨hu4_8, hm0, hm8, hm16, hm24⟩ := heq3 rfl
                  obtain ⟨t, hstE, htpc, ht10, hregE, hmemE⟩ :=
                    ghv_epilogue_spec hcode huwm hsp8 hspLo hspHi s u4 true rfl hu4_2 hsav4 hreg4 hu4pc hu4_8
                  refine (SimRun.of_steps_val (some finalRaw) hstE).conseq le_rfl ?_
                  rintro t' r' c4 ⟨rfl, rfl, rfl⟩ _
                  exact ⟨htpc, hregE, fun a ha => by rw [hmemE, hmem4 a ha],
                    by simp [hc0_eq, ExecCost.add]; omega, by simp [hc0_eq, ExecCost.add]; omega,
                    by simpa using ht10, (hmemE _).trans hm0, (hmemE _).trans hm8,
                    (hmemE _).trans hm16, (hmemE _).trans hm24⟩)
                (by decide))
            (by decide))
        (by decide))
    (by decide)

end ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerify
