import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers
import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimbLoop

/-!
# `M167_2832` HT Merkle Climb, Top-Pair Update & Layer-3 PK Check Proof (`VfHtVerifyClimb.lean`)

Proves lockstep `SimRun` refinement for:
1. `[175..252]` of `CODE_ht_verify`:
   - `hv_mk_init` (`[175..181]`): straight-line initialization `s7 = htClimbN ly = htHeight ly - 1`,
     `s8 = htMerkleNarrOff ly`, `s9 = lf`, `s10 = 0`.
   - `hv_mk_loop` (`[182..227]`): imported via `VfHtVerifyClimbLoop.hv_mk_loop_spec`.
   - Top-pair update / layer exit (`[228..252]`): for `ly = 3`, branches to `CODE_vf_hv_l3_pk_check`
     (`base + 0xb70#64`) leaving `(curH, lf / 256)` in `(s4, s5, s6, s9)`; for `ly < 3`, loads
     `topSib` from `ADDR_NARR[htMerkleNarrOff ly + htHeight ly - 2]`, writes the ordered
     `(nextLeft, nextRight)` pair to `104..144(sp)`, increments `s0`, and jumps to `[21]`.
2. `hv_l3_pk_check_spec` (`CODE_vf_hv_l3_pk_check` @ `base + 0xb70#64`, 58 insns):
   - Branch-free `b_omit_top = 1` layer-3 root verification: computes `raw0` (`authTop`) and
     `raw1` (`authTop ||| 1#129`) via two `hash_merge_m` calls at height `8`, compares low 128 bits
     against `pk` at `32(zero), 40(zero)`, and jumps to `hv_ok` (`[253]`) or `hv_fail` (`[255]`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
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
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimbLoop

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks for `[175..181]` and `[228..252]` -/

private def hvMkInit : List (BitVec 32) := sliceCode CODE_ht_verify 175 7
shrincs_block hvSymMkInit := symRun {} hvMkInit 0x1000#64 12
private theorem hvIndepMkInit : allPcIndep hvMkInit = true := rfl
private theorem hvMemMkInit   : hvSymMkInit.res.st.mem = [] := rfl
private theorem hvPresMkInit  :
    regFilePreserved [.x5, .x23, .x24, .x25, .x26] hvSymMkInit.res.st.regs = true := rfl

private def hvTopChk3 : List (BitVec 32) := sliceCode CODE_ht_verify 228 2
shrincs_block hvSymTopChk3 := symRun {} hvTopChk3 0x1000#64 6
private theorem hvIndepTopChk3 : allPcIndep hvTopChk3 = true := rfl
private theorem hvMemTopChk3   : hvSymTopChk3.res.st.mem = [] := rfl
private theorem hvPresTopChk3  : regFilePreserved [.x5] hvSymTopChk3.res.st.regs = true := rfl

private def hvTopLoad : List (BitVec 32) := sliceCode CODE_ht_verify 230 8
shrincs_block hvSymTopLoad := symRun {} hvTopLoad 0x1000#64 14
private theorem hvIndepTopLoad : allPcIndep hvTopLoad = true := rfl
private theorem hvMemTopLoad   : hvSymTopLoad.res.st.mem = [] := rfl
private theorem hvPresTopLoad  : regFilePreserved [.x5, .x6, .x7, .x28, .x29] hvSymTopLoad.res.st.regs = true := rfl

private def hvTopEven : List (BitVec 32) := sliceCode CODE_ht_verify 238 7
shrincs_block hvSymTopEven := symRun {} hvTopEven 0x1000#64 12
private theorem hvIndepTopEven : allPcIndep hvTopEven = true := rfl
private theorem hvPresTopEven  : regFilePreserved [] hvSymTopEven.res.st.regs = true := rfl

private def hvTopOdd : List (BitVec 32) := sliceCode CODE_ht_verify 245 6
shrincs_block hvSymTopOdd := symRun {} hvTopOdd 0x1000#64 10
private theorem hvIndepTopOdd : allPcIndep hvTopOdd = true := rfl
private theorem hvPresTopOdd  : regFilePreserved [] hvSymTopOdd.res.st.regs = true := rfl

private def hvNextLy : List (BitVec 32) := sliceCode CODE_ht_verify 251 2
shrincs_block hvSymNextLy := symRun {} hvNextLy 0x1000#64 6
private theorem hvIndepNextLy : allPcIndep hvNextLy = true := rfl
private theorem hvMemNextLy   : hvSymNextLy.res.st.mem = [] := rfl
private theorem hvPresNextLy  : regFilePreserved [.x8] hvSymNextLy.res.st.regs = true := rfl

def hvClimbFinishClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29]

/-! ### Complete `[175..252]` Spec (`hv_mk_init` + `hv_mk_loop` + top pair / `l3_pk_check`) -/

theorem hv_climb_finish_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hhmm : CodeAt image (base - 0x12a0#64) CODE_hash_merge_m)
    (hhnm : HvRepCode image base)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 160 ≤ sp.toNat) (hspHi : sp.toNat + 160 ≤ RODATA_LO)
    (ly tree lf : Nat) (p : ParsedSig) (auth0 authTop leafM : Node)
    (hly : ly < 4) (hlf : lf < 2 ^ (htHeight ly))
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p)
    (ha0 : NodeAt s ADDR_AUTH0 auth0)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 175))
    (hx2 : s.getReg .x2 = sp)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 lf)
    (hx20 : s.getReg .x20 = nodeLo0 leafM)
    (hx21 : s.getReg .x21 = nodeLo1 leafM)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (nodeHiBit leafM)) :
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
        let authList := auth0 :: midAuth
        let (curH, _) ← htVerifyClimbM 3 tree authList 8 0 lf leafM 0
        pure ((curH, authTop), 0)
    SimRun image s comp (26 + 80 * htClimbN ly + 13 * htClimbEx ly (htClimbN ly))
      (fun t res c =>
        t.pc = (if ly < 3 then base + BitVec.ofNat 64 (4 * 21) else base + 0xb70#64) ∧
        (ly < 3 →
          t.getReg .x8 = BitVec.ofNat 64 (ly + 1) ∧
          NodeAt t (sp + 104#64) res.1.1 ∧ NodeAt t (sp + 128#64) res.1.2) ∧
        (ly = 3 →
          res.1.2 = authTop ∧
          t.getReg .x20 = nodeLo0 res.1.1 ∧
          t.getReg .x21 = nodeLo1 res.1.1 ∧
          t.getReg .x22 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
          t.getReg .x25 = BitVec.ofNat 64 (lf / 256)) ∧
        RegsPreserved hvClimbFinishClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp.toNat + 104, sp.toNat + 152)] s t ∧
        c.steps ≤ 26 + 80 * htClimbN ly + 13 * htClimbEx ly (htClimbN ly) ∧
        c.cycles ≤ 26 + (81 + ORACLE_QUERY_RISCV_CYCLES) * htClimbN ly +
          (13 + ORACLE_QUERY_RISCV_CYCLES) * htClimbEx ly (htClimbN ly) ∧
        c.blocks = htClimbN ly + htClimbEx ly (htClimbN ly) ∧
        c.calls = htClimbN ly + htClimbEx ly (htClimbN ly)) := by
  intro comp
  have hlf1024 : lf < 1024 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp [htHeight] at hlf; omega)
  have hclPos : 1 ≤ htClimbN ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hhPos : 1 ≤ htHeight ly ∧ htHeight ly ≤ 10 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly hly
  have hmv0 : accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly)) 8 = true := by
    have htn : (DATA_BASE + BitVec.ofNat 64 (128 * ly)).toNat = 16774912 + 128 * ly := by
      rw [BitVec.toNat_add, show DATA_BASE.toNat = 16774912 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
  have hmv120 : accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 120#64) 8 = true := by
    have h1 : DATA_BASE + BitVec.ofNat 64 (128 * ly) + 120#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly + 120) := by
      rw [BitVec.add_assoc, show (120#64 : Word) = BitVec.ofNat 64 120 from rfl, bv_ofNat_add]
    have htn : (DATA_BASE + BitVec.ofNat 64 (128 * ly + 120)).toNat = 16774912 + (128 * ly + 120) := by
      rw [BitVec.toNat_add, show DATA_BASE.toNat = 16774912 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [h1]; exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
  -- `[175..181]` straight-line init `s7 = htClimbN ly`, `s8 = htMerkleNarrOff ly`, `s9 = lf`, `s10 = 0`
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 175)) hvMkInit := by
    simpa [hvMkInit, sliceCode] using CodeAt.sub hcode 175 7 (by decide)
  have hstI := symRun_reloc hvSymMkInit hvIndepMkInit hsubI s hpc
    (by simp only [Result.obligs, hvSymMkInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx9, BitVec.add_zero, hmv0, hmv120, and_self])
  set u2 := hvSymMkInit.res.st.toState s _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 182) := by
    simp only [hu2, SymState.toState_pc, hvSymMkInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg_s2 : RegsPreserved [.x5, .x23, .x24, .x25, .x26] s u2 :=
    SymState.regsPreserved hvPresMkInit s _
  have hmemI2 : ∀ a, u2.getMem a = s.getMem a := SymState.memEq_of_nil hvMemMkInit s _
  have hu2_23 : u2.getReg .x23 = BitVec.ofNat 64 (htClimbN ly) := by
    simp only [hu2, SymState.toState_getReg, hvSymMkInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hx9, BitVec.add_zero, hmeta.1, show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl]
    rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
    rfl
  -- `[182..227]` full Merkle climb loop
  have hloop := hv_mk_loop_spec hcode hhmm hhnm ly tree p auth0 hly
    (htClimbN ly - 1) 0 lf leafM 0 (by omega) hlf1024 u2
    (hsig.of_memEqOutside (show MemEqOutside [] s u2 from fun a _ => hmemI2 a) (fun _ h => by cases h) (fun _ h => by cases h))
    (ha0.of_memEqOutside (show MemEqOutside [] s u2 from fun a _ => hmemI2 a) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    hu2pc (by rw [hreg_s2 .x8 (by decide), hx8]) (by rw [hreg_s2 .x18 (by decide), hx18])
    (by rw [hreg_s2 .x20 (by decide), hx20]) (by rw [hreg_s2 .x21 (by decide), hx21])
    (by rw [hreg_s2 .x22 (by decide), hx22]) hu2_23
    (by simp only [hu2, SymState.toState_getReg, hvSymMkInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hx9, ↓reduceIte, Nat.add_zero]
        exact hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (by simp [hu2, hvSymMkInit.res, RegFile.get, E.eval, hx19])
    (by simp [hu2, hvSymMkInit.res, RegFile.get, E.eval])
  rw [show htClimbN ly - 1 + 1 = htClimbN ly by omega] at hloop
  have hstPre : Steps image s 7 7 u2 :=
    Steps.of_eq hstI (by simp [hvSymMkInit.res]) (by simp [hvSymMkInit.res])
  have hsimLoop := SimRun.steps_then hstPre hloop
  -- Align `comp` with `htVerifyClimbM ly tree (htAuthList p auth0 ly) (htClimbN ly) 0 lf leafM 0 >>= ...`
  set postFn : Node × BitVec 256 → ((Node × Node) × BitVec 256) := fun r =>
    if ly < 3 then
      let h := htHeight ly
      let topIdx := htMerkleOff ly + (h - 2)
      let topS := if ht : topIdx < N_MERKLE_UNCARRY then p.merkle ⟨topIdx, ht⟩ else 0
      let topBit := (lf / 2 ^ (h - 1)) % 2
      (if topBit = 0 then (r.1, topS) else (topS, r.1), 0)
    else ((r.1, authTop), 0)
  have hcomp_eq : comp =
      htVerifyClimbM ly tree (htAuthList p auth0 ly) (htClimbN ly) 0 lf leafM 0 >>= fun r =>
        pure (postFn r) := by
    dsimp only [comp, postFn]
    by_cases h3 : ly < 3
    · simp only [h3, ↓reduceIte, htAuthList, htClimbN]
    · have hly3 : ly = 3 := by omega
      subst hly3
      simp only [show ¬(3 < 3) by decide, ↓reduceIte, htAuthList, htClimbN, htHeight]
  rw [hcomp_eq]
  have hsubTC : CodeAt image (base + BitVec.ofNat 64 (4 * 228)) hvTopChk3 := by
    simpa [hvTopChk3, sliceCode] using CodeAt.sub hcode 228 2 (by decide)
  have hsubTL : CodeAt image (base + BitVec.ofNat 64 (4 * 230)) hvTopLoad := by
    simpa [hvTopLoad, sliceCode] using CodeAt.sub hcode 230 8 (by decide)
  have hsubTE : CodeAt image (base + BitVec.ofNat 64 (4 * 238)) hvTopEven := by
    simpa [hvTopEven, sliceCode] using CodeAt.sub hcode 238 7 (by decide)
  have hsubTO : CodeAt image (base + BitVec.ofNat 64 (4 * 245)) hvTopOdd := by
    simpa [hvTopOdd, sliceCode] using CodeAt.sub hcode 245 6 (by decide)
  have hsubNL : CodeAt image (base + BitVec.ofNat 64 (4 * 251)) hvNextLy := by
    simpa [hvNextLy, sliceCode] using CodeAt.sub hcode 251 2 (by decide)
  -- `[228..252]` post-climb exit (`ly = 3` → `CODE_vf_hv_l3_pk_check`, `ly < 3` → write next pair & loop)
  refine SimRun.bind_to hsimLoop (k2 := 19) (fun u3 r c1 hP1 _ => by
    obtain ⟨c1', ⟨hu3pc, hu3_20, hu3_21, hu3_22, hu3_24, hu3_25, hregL, hmemL, hstL, hcycL, hblkL, hcalL⟩, _, hc1_eq⟩ := hP1
    have hreg_s3 : RegsPreserved hvClimbFinishClob s u3 :=
      (hreg_s2.mono (by decide)).trans (hregL.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem3_s : MemEqOutside [(0x1000, 0x1060)] s u3 := fun a ha => by rw [hmemL a ha, hmemI2]
    have hstTC := symRun_reloc hvSymTopChk3 hvIndepTopChk3 hsubTC u3 hu3pc
      (by simp [Result.obligs, hvSymTopChk3.res, Oblig.all])
    set u3c := hvSymTopChk3.res.st.toState u3 _ with hu3c
    have hregTC : RegsPreserved [.x5] u3 u3c := SymState.regsPreserved hvPresTopChk3 u3 _
    have hmemTC : ∀ a, u3c.getMem a = u3.getMem a := SymState.memEq_of_nil hvMemTopChk3 u3 _
    by_cases h3 : ly < 3
    · have hne3 : ly ≠ 3 := by omega
      have hly_ne3 : (BitVec.ofNat 64 ly == 3#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hne3 this
      have hu3cpc : u3c.pc = base + BitVec.ofNat 64 (4 * 230) := by
        simp only [hu3c, SymState.toState_pc, hvSymTopChk3.res, E.eval, CmpOp.eval,
          hregL .x8 (by decide), hreg_s2 .x8 (by decide), hx8, hly_ne3, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      set topIdx := htMerkleOff ly + (htHeight ly - 2)
      have htopIdx_lt : topIdx < N_MERKLE_UNCARRY := by
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
      set topSlot := htMerkleNarrOff ly + (htHeight ly - 2)
      have htopSlot_eq : topSlot = 133 + topIdx := by
        dsimp only [topSlot, topIdx]; rw [htMerkleNarrOff_eq ly hly]; omega
      have htopSlot_lt : topSlot < 170 := by unfold N_MERKLE_UNCARRY at htopIdx_lt; omega
      have htopAddr : (8192#64 : Word) + (BitVec.ofNat 64 topSlot <<< 5) = ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) := by
        rw [bv_shl_ofNat_eq topSlot 5 (by decide) (by omega)]; exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega)
      have htopAddr' : (BitVec.ofNat 64 topSlot <<< 5) + (8192#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) := by
        rw [BitVec.add_comm]; exact htopAddr
      have htopAddr8 : (8192#64 : Word) + (BitVec.ofNat 64 topSlot <<< 5) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) + 8#64 := by
        rw [htopAddr]
      have htopAddr16 : (8192#64 : Word) + (BitVec.ofNat 64 topSlot <<< 5) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) + 16#64 := by
        rw [htopAddr]
      have htopAddr8' : (BitVec.ofNat 64 topSlot <<< 5) + (8200#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) + 8#64 := by
        rw [show (8200#64 : Word) = 8192#64 + 8#64 from rfl, ← BitVec.add_assoc, htopAddr']
      have htopAddr16' : (BitVec.ofNat 64 topSlot <<< 5) + (8208#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) + 16#64 := by
        rw [show (8208#64 : Word) = 8192#64 + 16#64 from rfl, ← BitVec.add_assoc, htopAddr']
      have htop_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot)).toNat = 0x2000 + 32 * topSlot := by
        rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have htv0 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot)) 8 = true :=
        accessValid_of_nat _ 8 (by rw [htop_toNat]; unfold MEMORY_BYTES; omega) (by rw [htop_toNat]; omega)
      have htv8 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) + 8#64) 8 = true :=
        accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, htop_toNat, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES; omega)
          (by rw [BitVec.toNat_add, htop_toNat, show (8#64 : Word).toNat = 8 from rfl]; omega)
      have htv16 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) + 16#64) 8 = true :=
        accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, htop_toNat, show (16#64 : Word).toNat = 16 from rfl]; unfold MEMORY_BYTES; omega)
          (by rw [BitVec.toNat_add, htop_toNat, show (16#64 : Word).toNat = 16 from rfl]; omega)
      have hu3c_24 : u3c.getReg .x24 = BitVec.ofNat 64 topSlot := by
        rw [hregTC .x24 (by decide), hu3_24]
      have hstTL := symRun_reloc hvSymTopLoad hvIndepTopLoad hsubTL u3c hu3cpc
        (by simp only [Result.obligs, hvSymTopLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu3c_24, show (5#64 : Word).toNat % 64 = 5 from rfl, htopAddr, htopAddr', htopAddr8, htopAddr16,
              htopAddr8', htopAddr16', BitVec.add_zero, htv0, htv8, htv16, and_self])
      set u4 := hvSymTopLoad.res.st.toState u3c _ with hu4
      have hregTL : RegsPreserved [.x5, .x6, .x7, .x28, .x29] u3c u4 := SymState.regsPreserved hvPresTopLoad u3c _
      have hmemTL : ∀ a, u4.getMem a = u3.getMem a := fun a => by rw [SymState.memEq_of_nil hvMemTopLoad, hmemTC]
      set topS := p.merkle ⟨topIdx, htopIdx_lt⟩
      have htopNode : NodeAt u3c (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot)) topS := by
        have hsn := hsig.merkle ⟨topIdx, htopIdx_lt⟩
        rw [htopSlot_eq]
        have htoNat' : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + topIdx))).toNat = 0x2000 + 32 * (133 + topIdx) := by
          rw [← htopSlot_eq]; exact htop_toNat
        exact ⟨by rw [hmemTC, hmem3_s _ (by intro rng hr; simp at hr; subst hr; rw [htoNat']; omega)]; exact hsn.1,
               by rw [hmemTC, hmem3_s _ (by intro rng hr; simp at hr; subst hr; rw [BitVec.toNat_add, htoNat', show (8#64 : Word).toNat = 8 from rfl]; omega)]; exact hsn.2.1,
               by rw [hmemTC, hmem3_s _ (by intro rng hr; simp at hr; subst hr; rw [BitVec.toNat_add, htoNat', show (16#64 : Word).toNat = 16 from rfl]; omega)]; exact hsn.2.2⟩
      have hu4_6 : u4.getReg .x6 = nodeLo0 topS := by
        simp only [hu4, SymState.toState_getReg, hvSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu3c_24, show (5#64 : Word).toNat % 64 = 5 from rfl, htopAddr, htopAddr', BitVec.add_zero]; exact htopNode.1
      have hu4_7 : u4.getReg .x7 = nodeLo1 topS := by
        simp only [hu4, SymState.toState_getReg, hvSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu3c_24, show (5#64 : Word).toNat % 64 = 5 from rfl, htopAddr, htopAddr', htopAddr8, htopAddr8']; exact htopNode.2.1
      have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 (nodeHiBit topS) := by
        simp only [hu4, SymState.toState_getReg, hvSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu3c_24, show (5#64 : Word).toNat % 64 = 5 from rfl, htopAddr, htopAddr', htopAddr16, htopAddr16']; exact htopNode.2.2
      have hspOff : ∀ off < 160, (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := fun off hoff => by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
      have hspV : ∀ off, off % 8 = 0 → off < 152 → accessValid (sp + BitVec.ofNat 64 off) 8 = true := fun off h8 hlt =>
        accessValid_of_nat _ 8 (by rw [hspOff off (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
          (by rw [hspOff off (by omega)]; omega)
      have hspNe : ∀ a b : Nat, a < 152 → b < 152 → a ≠ b → sp + BitVec.ofNat 64 a ≠ sp + BitVec.ofNat 64 b := by
        intro a b ha hb hab heq
        have := congrArg BitVec.toNat heq; rw [hspOff a (by omega), hspOff b (by omega)] at this; omega
      have hu4_2 : u4.getReg .x2 = sp := by
        rw [hregTL .x2 (by decide), hregTC .x2 (by decide), hreg_s3 .x2 (by decide), hx2]
      have hu3c_25 : u3c.getReg .x25 = BitVec.ofNat 64 (lf / 2 ^ (htHeight ly - 1)) := by
        rw [hregTC .x25 (by decide), hu3_25]; rfl
      set pair := if (lf / 2 ^ (htHeight ly - 1)) % 2 = 0 then (r.1, topS) else (topS, r.1)
      have hdiv_lt : lf / 2 ^ (htHeight ly - 1) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hpairSt : ∃ u5 : MachineState, ∃ stP : Nat, stP ≤ 7 ∧
          Steps image u4 stP stP u5 ∧ u5.pc = base + BitVec.ofNat 64 (4 * 251) ∧
          NodeAt u5 (sp + 104#64) pair.1 ∧ NodeAt u5 (sp + 128#64) pair.2 ∧
          (∀ reg, u5.getReg reg = u4.getReg reg) ∧
          MemEqOutside [(sp.toNat + 104, sp.toNat + 152)] u4 u5 := by
        by_cases hev : (lf / 2 ^ (htHeight ly - 1)) % 2 = 0
        · have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 238) := by
            simp only [hu4, SymState.toState_pc, hvSymTopLoad.res, E.eval, BinOp.eval, CmpOp.eval, bne,
              hu3c_25, bv_ofNat_and1_eq0 _ hdiv_lt, hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hstTE := symRun_reloc hvSymTopEven hvIndepTopEven hsubTE u4 hu4pc
            (by simp only [Result.obligs, hvSymTopEven.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hu4_2, hspV 104 (by decide) (by decide), hspV 112 (by decide) (by decide),
                  hspV 120 (by decide) (by decide), hspV 128 (by decide) (by decide),
                  hspV 136 (by decide) (by decide), hspV 144 (by decide) (by decide), and_self])
          set u5 := hvSymTopEven.res.st.toState u4 _ with hu5
          refine ⟨u5, 7, le_rfl, Steps.of_eq hstTE (by simp [hvSymTopEven.res]) (by simp [hvSymTopEven.res]),
            by simp only [hu5, SymState.toState_pc, hvSymTopEven.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, pair, hev, ↓reduceIte,
                  hspNe 104 144 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide),
                  hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide),
                  hspNe 104 112 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 8#64 = sp + 112#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, pair, hev, ↓reduceIte,
                  hspNe 112 144 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide),
                  hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 16#64 = sp + 120#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, pair, hev, ↓reduceIte,
                  hspNe 120 144 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide),
                  hspNe 120 128 (by decide) (by decide) (by decide)]⟩,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_6, pair, hev, ↓reduceIte,
                  hspNe 128 144 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 8#64 = sp + 136#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_7, pair, hev, ↓reduceIte, hspNe 136 144 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 16#64 = sp + 144#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_28, pair, hev, ↓reduceIte]⟩,
            fun reg => SymState.regsPreserved hvPresTopEven u4 _ reg (by simp),
            by apply SymState.memEqOutside u4 _
               intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
               simp only [hvSymTopEven.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
               rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> (
                 intro heq; have := congrArg BitVec.toNat heq
                 simp only [Addr.eval, E.eval, BinOp.eval, hu4_2] at this
                 rw [hspOff _ (by decide)] at this; omega)⟩
        · have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 245) := by
            simp only [hu4, SymState.toState_pc, hvSymTopLoad.res, E.eval, BinOp.eval, CmpOp.eval, bne,
              hu3c_25, bv_ofNat_and1_eq0 _ hdiv_lt, hev, decide_false, Bool.not_false, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hstTO := symRun_reloc hvSymTopOdd hvIndepTopOdd hsubTO u4 hu4pc
            (by simp only [Result.obligs, hvSymTopOdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hu4_2, hspV 104 (by decide) (by decide), hspV 112 (by decide) (by decide),
                  hspV 120 (by decide) (by decide), hspV 128 (by decide) (by decide),
                  hspV 136 (by decide) (by decide), hspV 144 (by decide) (by decide), and_self])
          set u5 := hvSymTopOdd.res.st.toState u4 _ with hu5
          refine ⟨u5, 6, by decide, Steps.of_eq hstTO (by simp [hvSymTopOdd.res]) (by simp [hvSymTopOdd.res]),
            by simp only [hu5, SymState.toState_pc, hvSymTopOdd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_6, pair, hev, ↓reduceIte,
                  hspNe 104 144 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide),
                  hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide),
                  hspNe 104 112 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 8#64 = sp + 112#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_7, pair, hev, ↓reduceIte,
                  hspNe 112 144 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide),
                  hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 16#64 = sp + 120#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_28, pair, hev, ↓reduceIte,
                  hspNe 120 144 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide),
                  hspNe 120 128 (by decide) (by decide) (by decide)]⟩,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, pair, hev, ↓reduceIte,
                  hspNe 128 144 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 8#64 = sp + 136#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, pair, hev, ↓reduceIte,
                  hspNe 136 144 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 16#64 = sp + 144#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, pair, hev, ↓reduceIte]⟩,
            fun reg => SymState.regsPreserved hvPresTopOdd u4 _ reg (by simp),
            by apply SymState.memEqOutside u4 _
               intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
               simp only [hvSymTopOdd.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
               rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> (
                 intro heq; have := congrArg BitVec.toNat heq
                 simp only [Addr.eval, E.eval, BinOp.eval, hu4_2] at this
                 rw [hspOff _ (by decide)] at this; omega)⟩
      obtain ⟨u5, stP, hstP_le, hstP, hu5pc, hp1, hp2, hregP, hmemP⟩ := hpairSt
      have hstNL := symRun_reloc hvSymNextLy hvIndepNextLy hsubNL u5 hu5pc
        (by simp [Result.obligs, hvSymNextLy.res, Oblig.all])
      set t := hvSymNextLy.res.st.toState u5 _ with ht
      have hregNL : RegsPreserved [.x8] u5 t := SymState.regsPreserved hvPresNextLy u5 _
      have hmemNL : ∀ a, t.getMem a = u5.getMem a := SymState.memEq_of_nil hvMemNextLy u5 _
      have hstTail : Steps image u3 (2 + 8 + stP + 2) (2 + 8 + stP + 2) t :=
        Steps.of_eq (hstTC.trans (hstTL.trans (hstP.trans hstNL)))
          (by simp [hvSymTopChk3.res, hvSymTopLoad.res, hvSymNextLy.res]; omega)
          (by simp [hvSymTopChk3.res, hvSymTopLoad.res, hvSymNextLy.res]; omega)
      refine (SimRun.of_steps_val (postFn r) hstTail).conseq (by omega) ?_
      rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
      have hres_eq : postFn r = (pair, 0) := by
        simp only [postFn, h3, ↓reduceIte, topIdx, dif_pos htopIdx_lt, topS, pair]
      have hregP' : RegsPreserved hvClimbFinishClob u4 u5 := fun reg _ => hregP reg
      have hregAll : RegsPreserved hvClimbFinishClob s t :=
        (((hreg_s3.trans (hregTC.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregTL.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          hregP' (fun _ h => h) (fun _ h => h)).trans
          (hregNL.mono (by decide)) (fun _ h => h) (fun _ h => h)
      refine ⟨by rw [if_pos h3]; simp only [ht, SymState.toState_pc, hvSymNextLy.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        fun _ => ⟨by simp only [ht, SymState.toState_getReg, hvSymNextLy.res, RegFile.get, E.eval, BinOp.eval,
                       hregP, hregTL .x8 (by decide), hregTC .x8 (by decide), hregL .x8 (by decide),
                       hreg_s2 .x8 (by decide), hx8, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
          by rw [hres_eq]; exact ⟨(hmemNL _).trans hp1.1, (hmemNL _).trans hp1.2.1, (hmemNL _).trans hp1.2.2⟩,
          by rw [hres_eq]; exact ⟨(hmemNL _).trans hp2.1, (hmemNL _).trans hp2.2.1, (hmemNL _).trans hp2.2.2⟩⟩,
        fun hly3 => absurd hly3 hne3,
        hregAll,
        fun a ha => by
          rw [hmemNL, hmemP a (by intro rng hr; simp at hr; subst hr; exact ha (sp.toNat + 104, sp.toNat + 152) (by simp)),
              hmemTL, hmem3_s a (by intro rng hr; simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp))],
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hblkL]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hcalL]; omega⟩
    · have hly3 : ly = 3 := by omega
      subst hly3
      have hu3cpc : u3c.pc = base + 0xb70#64 := by
        simp only [hu3c, SymState.toState_pc, hvSymTopChk3.res, E.eval, CmpOp.eval,
          hregL .x8 (by decide), hreg_s2 .x8 (by decide), hx8, show BitVec.ofNat 64 3 = 3#64 from rfl,
          beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstTC2 : Steps image u3 2 2 u3c := Steps.of_eq hstTC rfl rfl
      refine (SimRun.of_steps_val (postFn r) hstTC2).conseq (by omega) ?_
      rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
      have hres_eq : postFn r = ((r.1, authTop), 0) := by simp [postFn]
      refine ⟨by rw [if_neg h3]; exact hu3cpc,
        fun h => absurd h h3,
        fun _ => by
          rw [hres_eq]
          refine ⟨rfl, by rw [hregTC .x20 (by decide), hu3_20],
            by rw [hregTC .x21 (by decide), hu3_21],
            by rw [hregTC .x22 (by decide), hu3_22],
            by rw [hregTC .x25 (by decide), hu3_25]; rfl⟩,
        hreg_s3.trans (hregTC.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a ha => by rw [hmemTC, hmem3_s a (by intro rng hr; simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp))],
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hblkL]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hcalL]; omega⟩)
    (by omega)

/-! ### Layer-3 Branch-Free PK Check (`CODE_vf_hv_l3_pk_check` @ `base + 0xb70#64`, 58 insns) -/

private def l3Prep  : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 0 12
private def l3Ev0   : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 12 7
private def l3Od0   : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 19 6
private def l3Call0 : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 25 2
private def l3Mid   : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 28 4
private def l3Ev1   : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 32 7
private def l3Od1   : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 39 6
private def l3Call1 : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 45 2
private def l3Cmp0A : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 48 3
private def l3Cmp0B : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 51 1
private def l3Cmp1A : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 52 3
private def l3Cmp1B : List (BitVec 32) := sliceCode CODE_vf_hv_l3_pk_check 55 1

shrincs_block l3SymPrep  := symRun {} l3Prep  0x1000#64 16
shrincs_block l3SymEv0   := symRun {} l3Ev0   0x1000#64 10
shrincs_block l3SymOd0   := symRun {} l3Od0   0x1000#64 10
shrincs_block l3SymCall0 := symRun {} l3Call0 0x1000#64 6
shrincs_block l3SymMid   := symRun {} l3Mid   0x1000#64 8
shrincs_block l3SymEv1   := symRun {} l3Ev1   0x1000#64 10
shrincs_block l3SymOd1   := symRun {} l3Od1   0x1000#64 10
shrincs_block l3SymCall1 := symRun {} l3Call1 0x1000#64 6
shrincs_block l3SymCmp0A := symRun {} l3Cmp0A 0x1000#64 6
shrincs_block l3SymCmp0B := symRun {} l3Cmp0B 0x1000#64 4
shrincs_block l3SymCmp1A := symRun {} l3Cmp1A 0x1000#64 6
shrincs_block l3SymCmp1B := symRun {} l3Cmp1B 0x1000#64 4

private theorem l3IndepPrep  : allPcIndep l3Prep  = true := rfl
private theorem l3IndepEv0   : allPcIndep l3Ev0   = true := rfl
private theorem l3IndepOd0   : allPcIndep l3Od0   = true := rfl
private theorem l3IndepCall0 : allPcIndep l3Call0 = true := rfl
private theorem l3IndepMid   : allPcIndep l3Mid   = true := rfl
private theorem l3IndepEv1   : allPcIndep l3Ev1   = true := rfl
private theorem l3IndepOd1   : allPcIndep l3Od1   = true := rfl
private theorem l3IndepCall1 : allPcIndep l3Call1 = true := rfl
private theorem l3IndepCmp0A : allPcIndep l3Cmp0A = true := rfl
private theorem l3IndepCmp0B : allPcIndep l3Cmp0B = true := rfl
private theorem l3IndepCmp1A : allPcIndep l3Cmp1A = true := rfl
private theorem l3IndepCmp1B : allPcIndep l3Cmp1B = true := rfl

private theorem l3MemPrep  : l3SymPrep.res.st.mem  = [] := rfl
private theorem l3MemEv0   : l3SymEv0.res.st.mem   = [] := rfl
private theorem l3MemOd0   : l3SymOd0.res.st.mem   = [] := rfl
private theorem l3MemCall0 : l3SymCall0.res.st.mem = [] := rfl
private theorem l3MemMid   : l3SymMid.res.st.mem   = [] := rfl
private theorem l3MemEv1   : l3SymEv1.res.st.mem   = [] := rfl
private theorem l3MemOd1   : l3SymOd1.res.st.mem   = [] := rfl
private theorem l3MemCall1 : l3SymCall1.res.st.mem = [] := rfl
private theorem l3MemCmp0A : l3SymCmp0A.res.st.mem = [] := rfl
private theorem l3MemCmp0B : l3SymCmp0B.res.st.mem = [] := rfl
private theorem l3MemCmp1A : l3SymCmp1A.res.st.mem = [] := rfl
private theorem l3MemCmp1B : l3SymCmp1B.res.st.mem = [] := rfl

private theorem l3PresPrep  : regFilePreserved [.x5, .x9, .x18, .x19, .x23, .x26] l3SymPrep.res.st.regs = true := rfl
private theorem l3PresEv0   : regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] l3SymEv0.res.st.regs = true := rfl
private theorem l3PresOd0   : regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] l3SymOd0.res.st.regs = true := rfl
private theorem l3PresCall0 : regFilePreserved [.x10, .x11] l3SymCall0.res.st.regs = true := rfl
private theorem l3PresMid   : regFilePreserved [.x9, .x24, .x25] l3SymMid.res.st.regs = true := rfl
private theorem l3PresEv1   : regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] l3SymEv1.res.st.regs = true := rfl
private theorem l3PresOd1   : regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] l3SymOd1.res.st.regs = true := rfl
private theorem l3PresCall1 : regFilePreserved [.x10, .x11] l3SymCall1.res.st.regs = true := rfl
private theorem l3PresCmp0A : regFilePreserved [.x28, .x29] l3SymCmp0A.res.st.regs = true := rfl
private theorem l3PresCmp0B : regFilePreserved [] l3SymCmp0B.res.st.regs = true := rfl
private theorem l3PresCmp1A : regFilePreserved [.x6, .x7] l3SymCmp1A.res.st.regs = true := rfl
private theorem l3PresCmp1B : regFilePreserved [] l3SymCmp1B.res.st.regs = true := rfl

private theorem l3_insn_27 : CODE_vf_hv_l3_pk_check[27]? = some 0x984fe0ef#32 := by decide
private theorem l3_insn_47 : CODE_vf_hv_l3_pk_check[47]? = some 0x934fe0ef#32 := by decide
private theorem l3_insn_56 : CODE_vf_hv_l3_pk_check[56]? = some 0xfacff06f#32 := by decide
private theorem l3_insn_57 : CODE_vf_hv_l3_pk_check[57]? = some 0xfa0ff06f#32 := by decide

def hvL3PkClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x23, .x24, .x25, .x26, .x28, .x29]

private theorem node_or_one_parts (a : Node) :
    nodeLo0 (a ||| 1#129) = nodeLo0 a ||| 1#64 ∧
    nodeLo1 (a ||| 1#129) = nodeLo1 a ∧
    BitVec.ofNat 64 (nodeHiBit (a ||| 1#129)) = BitVec.ofNat 64 (nodeHiBit a) := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeLo0, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and]
    cases i with
    | zero => simp
    | succ k =>
      have h1 : (1#129 : Node).getLsbD (k + 1) = false := by
        rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 2 ≤ 2 ^ (k + 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt (by omega)]; simp
      have h2 : (1#64 : Word).getLsbD (k + 1) = false := by
        rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 2 ≤ 2 ^ (k + 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt (by omega)]; simp
      rw [h1, h2]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeLo1, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    have h1 : (1#129 : Node).getLsbD (64 + i) = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 2 ≤ 2 ^ (64 + i) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt (by omega)]; simp
    rw [h1, Bool.or_false]
  · congr 1; unfold nodeHiBit
    simp [BitVec.getLsbD_or, show (1#129 : Node).getLsbD 128 = false by decide]

private theorem pkRootOf_eq_iff_l3 (raw : BitVec 256) (pk : PublicKey) :
    (raw.extractLsb' 0 64 = pk.extractLsb' 0 64 ∧ raw.extractLsb' 64 64 = pk.extractLsb' 64 64) ↔
      pkRootOf raw = pk := by
  constructor
  · rintro ⟨h0, h1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h64 : i < 64
    · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
      simpa [pkRootOf, hi, h64] using this
    · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
      simpa [pkRootOf, hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this
  · intro heq; subst heq
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [pkRootOf, hi, show 64 + i < 128 by omega])

private theorem htNodeHashM_l3_top (l r : Node) :
    htNodeHashM 3 0 0 8 l r = hQuery (wireCircuit 1 le_rfl KIND_H_HT 3 0 0 8 0 [l, r]) := by
  unfold htNodeHashM repHashM
  have h0 : htNodeExtra 3 8 = 0 := rfl
  rw [h0]
  simp only [repStepsM, bind_pure, wireH]

private theorem l3_hdr0_eq :
    ((8#64 : Word) <<< 28) ||| (12288#64 + 512#64) = packHdr0 0 KIND_H_HT 3 0 8 0 0 := by decide

/-- Branch-free `b_omit_top = 1` layer-3 top-root check (`CODE_vf_hv_l3_pk_check` @ `base + 0xb70#64`). -/
theorem hv_l3_pk_check_spec {image : Image} {base : Word}
    (hl3 : CodeAt image (base + 0xb70#64) CODE_vf_hv_l3_pk_check)
    (hhmm : CodeAt image (base - 0x12a0#64) CODE_hash_merge_m)
    (pk : PublicKey) (lf : Nat) (hlf : lf < 512) (curH authTop : Node)
    (s : MachineState) (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hpk0 : s.getMem 0x20#64 = pk.extractLsb' 0 64)
    (hpk8 : s.getMem 0x28#64 = pk.extractLsb' 64 64)
    (hpc : s.pc = base + 0xb70#64)
    (hx20 : s.getReg .x20 = nodeLo0 curH)
    (hx21 : s.getReg .x21 = nodeLo1 curH)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (nodeHiBit curH))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 (lf / 256)) :
    let topBit := (lf / 256) % 2
    let aTop1 := authTop ||| 1#129
    let comp : OracleComp HashSpec Bool := do
      let raw0 ← htNodeHashM 3 0 0 8
        (if topBit = 0 then curH else authTop) (if topBit = 0 then authTop else curH)
      let raw1 ← htNodeHashM 3 0 0 8
        (if topBit = 0 then curH else aTop1) (if topBit = 0 then aTop1 else curH)
      pure (pkRootOf raw0 == pk || pkRootOf raw1 == pk)
    SimRun image s comp 100
      (fun t ok c =>
        t.pc = (if ok then base + BitVec.ofNat 64 (4 * 253) else base + BitVec.ofNat 64 (4 * 255)) ∧
        RegsPreserved hvL3PkClob s t ∧
        MemEqOutside [(0x1000, 0x1060)] s t ∧
        c.steps ≤ 100 ∧ c.cycles ≤ 100 + 2 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 2 ∧ c.calls = 2) := by
  intro topBit aTop1 comp
  set lBase := base + 0xb70#64 with hlBase
  have hsubPrep  : CodeAt image lBase l3Prep := by simpa [l3Prep, sliceCode] using CodeAt.sub hl3 0 12 (by decide)
  have hsubEv0   : CodeAt image (lBase + BitVec.ofNat 64 (4 * 12)) l3Ev0 := by simpa [l3Ev0, sliceCode] using CodeAt.sub hl3 12 7 (by decide)
  have hsubOd0   : CodeAt image (lBase + BitVec.ofNat 64 (4 * 19)) l3Od0 := by simpa [l3Od0, sliceCode] using CodeAt.sub hl3 19 6 (by decide)
  have hsubCall0 : CodeAt image (lBase + BitVec.ofNat 64 (4 * 25)) l3Call0 := by simpa [l3Call0, sliceCode] using CodeAt.sub hl3 25 2 (by decide)
  have hsubMid   : CodeAt image (lBase + BitVec.ofNat 64 (4 * 28)) l3Mid := by simpa [l3Mid, sliceCode] using CodeAt.sub hl3 28 4 (by decide)
  have hsubEv1   : CodeAt image (lBase + BitVec.ofNat 64 (4 * 32)) l3Ev1 := by simpa [l3Ev1, sliceCode] using CodeAt.sub hl3 32 7 (by decide)
  have hsubOd1   : CodeAt image (lBase + BitVec.ofNat 64 (4 * 39)) l3Od1 := by simpa [l3Od1, sliceCode] using CodeAt.sub hl3 39 6 (by decide)
  have hsubCall1 : CodeAt image (lBase + BitVec.ofNat 64 (4 * 45)) l3Call1 := by simpa [l3Call1, sliceCode] using CodeAt.sub hl3 45 2 (by decide)
  have hsubCmp0A : CodeAt image (lBase + BitVec.ofNat 64 (4 * 48)) l3Cmp0A := by simpa [l3Cmp0A, sliceCode] using CodeAt.sub hl3 48 3 (by decide)
  have hsubCmp0B : CodeAt image (lBase + BitVec.ofNat 64 (4 * 51)) l3Cmp0B := by simpa [l3Cmp0B, sliceCode] using CodeAt.sub hl3 51 1 (by decide)
  have hsubCmp1A : CodeAt image (lBase + BitVec.ofNat 64 (4 * 52)) l3Cmp1A := by simpa [l3Cmp1A, sliceCode] using CodeAt.sub hl3 52 3 (by decide)
  have hsubCmp1B : CodeAt image (lBase + BitVec.ofNat 64 (4 * 55)) l3Cmp1B := by simpa [l3Cmp1B, sliceCode] using CodeAt.sub hl3 55 1 (by decide)
  -- `[0..11]` load `authTop`, build `s10 = hdr0`, extract `s7 = topBit`, branch
  have hstPrep := symRun_reloc l3SymPrep l3IndepPrep hsubPrep s hpc
    (by simp [Result.obligs, l3SymPrep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
  set u1 := l3SymPrep.res.st.toState s _ with hu1
  have hreg1 : RegsPreserved [.x5, .x9, .x18, .x19, .x23, .x26] s u1 := SymState.regsPreserved l3PresPrep s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil l3MemPrep s _
  have hu1_9 : u1.getReg .x9 = nodeLo0 authTop := by
    simp only [hu1, SymState.toState_getReg, l3SymPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.add_zero]
    exact haT.1
  have hu1_18 : u1.getReg .x18 = nodeLo1 authTop := by
    simp only [hu1, SymState.toState_getReg, l3SymPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    exact haT.2.1
  have hu1_19 : u1.getReg .x19 = BitVec.ofNat 64 (nodeHiBit authTop) := by
    simp only [hu1, SymState.toState_getReg, l3SymPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    exact haT.2.2
  have hu1_26 : u1.getReg .x26 = packHdr0 0 KIND_H_HT 3 0 8 0 0 := by
    simp only [hu1, SymState.toState_getReg, l3SymPrep.res, RegFile.get, E.eval, BinOp.eval,
      show (28#64 : Word).toNat % 64 = 28 from rfl]
    exact l3_hdr0_eq
  have hu1_23 : u1.getReg .x23 = BitVec.ofNat 64 (lf / 256) &&& 1#64 := by
    simp only [hu1, SymState.toState_getReg, l3SymPrep.res, RegFile.get, E.eval, BinOp.eval, hx25]
  have htop_eq0 : ((BitVec.ofNat 64 (lf / 256) &&& 1#64) == 0#64) = decide (topBit = 0) :=
    bv_ofNat_and1_eq0 (lf / 256) (by omega)
  -- `[12..24]` order `(curH, authTop)` according to `topBit`
  set L0 := if topBit = 0 then curH else authTop
  set R0 := if topBit = 0 then authTop else curH
  have hord0 : ∃ u2 : MachineState, ∃ st0 : Nat, st0 ≤ 7 ∧ Steps image u1 st0 st0 u2 ∧
      u2.pc = lBase + BitVec.ofNat 64 (4 * 25) ∧
      u2.getReg .x12 = nodeLo0 L0 ∧ u2.getReg .x13 = nodeLo1 L0 ∧
      u2.getReg .x14 = BitVec.ofNat 64 (nodeHiBit L0) ∧
      u2.getReg .x15 = nodeLo0 R0 ∧ u2.getReg .x16 = nodeLo1 R0 ∧
      u2.getReg .x17 = BitVec.ofNat 64 (nodeHiBit R0) ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u1 u2 ∧ (∀ a, u2.getMem a = s.getMem a) := by
    by_cases htb : topBit = 0
    · have hu1pc : u1.pc = lBase + BitVec.ofNat 64 (4 * 12) := by
        simp only [hu1, SymState.toState_pc, l3SymPrep.res, E.eval, BinOp.eval, CmpOp.eval, bne,
          hx25, htop_eq0, htb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq lBase _ _ rfl
      have hst := symRun_reloc l3SymEv0 l3IndepEv0 hsubEv0 u1 hu1pc (by simp [Result.obligs, l3SymEv0.res, Oblig.all])
      set u2 := l3SymEv0.res.st.toState u1 _ with hu2
      refine ⟨u2, 7, le_rfl, Steps.of_eq hst (by simp [l3SymEv0.res]) (by simp [l3SymEv0.res]),
        by simp only [hu2, SymState.toState_pc, l3SymEv0.res, E.eval]; exact bv_reloc_off lBase _ _ _ rfl,
        by simp [hu2, l3SymEv0.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x20 (by decide), hx20, L0, htb],
        by simp [hu2, l3SymEv0.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x21 (by decide), hx21, L0, htb],
        by simp [hu2, l3SymEv0.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x22 (by decide), hx22, L0, htb],
        by simp [hu2, l3SymEv0.res, RegFile.get, E.eval, BinOp.eval, hu1_9, R0, htb],
        by simp [hu2, l3SymEv0.res, RegFile.get, E.eval, BinOp.eval, hu1_18, R0, htb],
        by simp [hu2, l3SymEv0.res, RegFile.get, E.eval, BinOp.eval, hu1_19, R0, htb],
        SymState.regsPreserved l3PresEv0 u1 _, fun a => (SymState.memEq_of_nil l3MemEv0 u1 _ a).trans (hmem1 a)⟩
    · have hu1pc : u1.pc = lBase + BitVec.ofNat 64 (4 * 19) := by
        simp only [hu1, SymState.toState_pc, l3SymPrep.res, E.eval, BinOp.eval, CmpOp.eval, bne,
          hx25, htop_eq0, htb, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_eq lBase _ _ rfl
      have hst := symRun_reloc l3SymOd0 l3IndepOd0 hsubOd0 u1 hu1pc (by simp [Result.obligs, l3SymOd0.res, Oblig.all])
      set u2 := l3SymOd0.res.st.toState u1 _ with hu2
      refine ⟨u2, 6, by decide, Steps.of_eq hst (by simp [l3SymOd0.res]) (by simp [l3SymOd0.res]),
        by simp only [hu2, SymState.toState_pc, l3SymOd0.res, E.eval]; exact bv_reloc_off lBase _ _ _ rfl,
        by simp [hu2, l3SymOd0.res, RegFile.get, E.eval, BinOp.eval, hu1_9, L0, htb],
        by simp [hu2, l3SymOd0.res, RegFile.get, E.eval, BinOp.eval, hu1_18, L0, htb],
        by simp [hu2, l3SymOd0.res, RegFile.get, E.eval, BinOp.eval, hu1_19, L0, htb],
        by simp [hu2, l3SymOd0.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x20 (by decide), hx20, R0, htb],
        by simp [hu2, l3SymOd0.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x21 (by decide), hx21, R0, htb],
        by simp [hu2, l3SymOd0.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x22 (by decide), hx22, R0, htb],
        SymState.regsPreserved l3PresOd0 u1 _, fun a => (SymState.memEq_of_nil l3MemOd0 u1 _ a).trans (hmem1 a)⟩
  obtain ⟨u2, st0, hst0_le, hst0, hu2pc, hu2_12, hu2_13, hu2_14, hu2_15, hu2_16, hu2_17, hreg2, hmem2⟩ := hord0
  -- `[25..27]` set `a0, a1` and `jal hash_merge_m` → `raw0`
  have hstC0 := symRun_reloc l3SymCall0 l3IndepCall0 hsubCall0 u2 hu2pc (by simp [Result.obligs, l3SymCall0.res, Oblig.all])
  set u3 := l3SymCall0.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = lBase + BitVec.ofNat 64 (4 * 27) := by
    simp only [hu3, SymState.toState_pc, l3SymCall0.res, E.eval]; exact bv_reloc_off lBase _ _ _ rfl
  have hreg3 : RegsPreserved [.x10, .x11] u2 u3 := SymState.regsPreserved l3PresCall0 u2 _
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil l3MemCall0 u2 _ a).trans (hmem2 a)
  have hf27 : fetch image u3 = some (.base (.JAL .x1 (-7804#21))) := by
    rw [CodeAt.fetch_at hl3 27 0x984fe0ef#32 l3_insn_27 u3 hu3pc]; rfl
  have hj27 := Steps.of_jal_ra hf27
  set u3j := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 (-7804#21)) with hu3j
  have hu3jpc : u3j.pc = base - 0x12a0#64 := by
    rw [hu3j]; change u3.pc + signExtend21 (-7804#21) = _
    rw [hu3pc, hlBase, BitVec.add_assoc, BitVec.add_assoc,
      show 0xb70#64 + (BitVec.ofNat 64 (4 * 27) + signExtend21 (-7804#21)) = -0x12a0#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu3j_ra : u3j.getReg .x1 &&& ~~~1#64 = lBase + BitVec.ofNat 64 (4 * 28) := by
    rw [hu3j, jal_getReg_x1, hu3pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 27) + 4#64 = BitVec.ofNat 64 (4 * 28) from rfl]
    exact bv_ret_align hl3 28
  have hregJ0 : RegsPreserved [.x1] u3 u3j := fun r hr => by rw [hu3j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  have hreg_s3j : RegsPreserved hvL3PkClob s u3j :=
    (((hreg1.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregJ0.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmm0 := hashMergeM_spec_buf hhmm u3j hu3jpc KIND_H_HT 3 0 0 8 L0 R0
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]
        simp [hu3, l3SymCall0.res, RegFile.get, E.eval, BinOp.eval, hreg2 .x26 (by decide), hu1_26])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, l3SymCall0.res, RegFile.get, E.eval])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hreg3 .x12 (by decide), hu2_12])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hreg3 .x13 (by decide), hu2_13])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hreg3 .x14 (by decide), hu2_14])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hreg3 .x15 (by decide), hu2_15])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hreg3 .x16 (by decide), hu2_16])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hreg3 .x17 (by decide), hu2_17])
  have hstPre0 : Steps image s (12 + st0 + 3) (12 + st0 + 3) u3j :=
    Steps.of_eq (hstPrep.trans (hst0.trans (hstC0.trans hj27)))
      (by simp [l3SymPrep.res, l3SymCall0.res]; omega) (by simp [l3SymPrep.res, l3SymCall0.res]; omega)
  have hsim0 := SimRun.steps_then hstPre0 hmm0
  dsimp only [comp]
  rw [htNodeHashM_l3_top L0 R0]
  refine SimRun.bind_to hsim0 (k2 := 58) (fun u4 raw0 c0 hP0 _ => by
    obtain ⟨c0', ⟨hu4pc, hm0_0, hm0_8, _, _, hregM0, hmemM0, _, hu4_12, _, _, hc0'_eq⟩, _, hc0_eq⟩ := hP0
    rw [hu3j_ra] at hu4pc
    have hreg_s4 : RegsPreserved hvL3PkClob s u4 :=
      hreg_s3j.trans (hregM0.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem_s4 : MemEqOutside [(0x1000, 0x1060)] s u4 := fun a ha => by
      rw [hmemM0 a ha, hu3j, jal_getMem, hmem3]
    have hu4_9 : u4.getReg .x9 = nodeLo0 authTop := by
      rw [hregM0 .x9 (by decide), hregJ0 .x9 (by decide), hreg3 .x9 (by decide), hreg2 .x9 (by decide), hu1_9]
    have hu4_18 : u4.getReg .x18 = nodeLo1 authTop := by
      rw [hregM0 .x18 (by decide), hregJ0 .x18 (by decide), hreg3 .x18 (by decide), hreg2 .x18 (by decide), hu1_18]
    have hu4_19 : u4.getReg .x19 = BitVec.ofNat 64 (nodeHiBit authTop) := by
      rw [hregM0 .x19 (by decide), hregJ0 .x19 (by decide), hreg3 .x19 (by decide), hreg2 .x19 (by decide), hu1_19]
    have hu4_20 : u4.getReg .x20 = nodeLo0 curH := by rw [hreg_s4 .x20 (by decide), hx20]
    have hu4_21 : u4.getReg .x21 = nodeLo1 curH := by rw [hreg_s4 .x21 (by decide), hx21]
    have hu4_22 : u4.getReg .x22 = BitVec.ofNat 64 (nodeHiBit curH) := by rw [hreg_s4 .x22 (by decide), hx22]
    have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 (lf / 256) &&& 1#64 := by
      rw [hregM0 .x23 (by decide), hregJ0 .x23 (by decide), hreg3 .x23 (by decide), hreg2 .x23 (by decide), hu1_23]
    have hu4_26 : u4.getReg .x26 = packHdr0 0 KIND_H_HT 3 0 8 0 0 := by
      rw [hregM0 .x26 (by decide), hregJ0 .x26 (by decide), hreg3 .x26 (by decide), hreg2 .x26 (by decide), hu1_26]
    -- `[28..31]` save `raw0[0..128)` into `(s8, s9)`, `s1 |= 1`, branch on `s7`
    have hstMid := symRun_reloc l3SymMid l3IndepMid hsubMid u4 hu4pc
      (by simp [Result.obligs, l3SymMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu4_12, ADDR_HOUT]; decide)
    set u5 := l3SymMid.res.st.toState u4 _ with hu5
    have hreg5 : RegsPreserved [.x9, .x24, .x25] u4 u5 := SymState.regsPreserved l3PresMid u4 _
    have hmem5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil l3MemMid u4 _
    have haTop1_p := node_or_one_parts authTop
    have hu5_9 : u5.getReg .x9 = nodeLo0 aTop1 := by
      simp only [hu5, SymState.toState_getReg, l3SymMid.res, RegFile.get, E.eval, BinOp.eval, hu4_9]
      exact haTop1_p.1.symm
    have hu5_18 : u5.getReg .x18 = nodeLo1 aTop1 := by rw [hreg5 .x18 (by decide), hu4_18, haTop1_p.2.1]
    have hu5_19 : u5.getReg .x19 = BitVec.ofNat 64 (nodeHiBit aTop1) := by
      rw [hreg5 .x19 (by decide), hu4_19, haTop1_p.2.2]
    have hu5_24 : u5.getReg .x24 = raw0.extractLsb' 0 64 := by
      simp only [hu5, SymState.toState_getReg, l3SymMid.res, RegFile.get, E.eval, Addr.eval, hu4_12, BitVec.add_zero]
      exact hm0_0
    have hu5_25 : u5.getReg .x25 = raw0.extractLsb' 64 64 := by
      simp only [hu5, SymState.toState_getReg, l3SymMid.res, RegFile.get, E.eval, Addr.eval, hu4_12]
      exact hm0_8
    -- `[32..44]` order `(curH, aTop1)` according to `topBit`
    set L1 := if topBit = 0 then curH else aTop1
    set R1 := if topBit = 0 then aTop1 else curH
    have hord1 : ∃ u6 : MachineState, ∃ st1 : Nat, st1 ≤ 7 ∧ Steps image u5 st1 st1 u6 ∧
        u6.pc = lBase + BitVec.ofNat 64 (4 * 45) ∧
        u6.getReg .x12 = nodeLo0 L1 ∧ u6.getReg .x13 = nodeLo1 L1 ∧
        u6.getReg .x14 = BitVec.ofNat 64 (nodeHiBit L1) ∧
        u6.getReg .x15 = nodeLo0 R1 ∧ u6.getReg .x16 = nodeLo1 R1 ∧
        u6.getReg .x17 = BitVec.ofNat 64 (nodeHiBit R1) ∧
        RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u5 u6 ∧ (∀ a, u6.getMem a = u4.getMem a) := by
      by_cases htb : topBit = 0
      · have hu5pc : u5.pc = lBase + BitVec.ofNat 64 (4 * 32) := by
          simp only [hu5, SymState.toState_pc, l3SymMid.res, E.eval, CmpOp.eval, bne,
            hu4_23, htop_eq0, htb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off lBase _ _ _ rfl
        have hst := symRun_reloc l3SymEv1 l3IndepEv1 hsubEv1 u5 hu5pc (by simp [Result.obligs, l3SymEv1.res, Oblig.all])
        set u6 := l3SymEv1.res.st.toState u5 _ with hu6
        refine ⟨u6, 7, le_rfl, Steps.of_eq hst (by simp [l3SymEv1.res]) (by simp [l3SymEv1.res]),
          by simp only [hu6, SymState.toState_pc, l3SymEv1.res, E.eval]; exact bv_reloc_off lBase _ _ _ rfl,
          by simp [hu6, l3SymEv1.res, RegFile.get, E.eval, BinOp.eval, hreg5 .x20 (by decide), hu4_20, L1, htb],
          by simp [hu6, l3SymEv1.res, RegFile.get, E.eval, BinOp.eval, hreg5 .x21 (by decide), hu4_21, L1, htb],
          by simp [hu6, l3SymEv1.res, RegFile.get, E.eval, BinOp.eval, hreg5 .x22 (by decide), hu4_22, L1, htb],
          by simp [hu6, l3SymEv1.res, RegFile.get, E.eval, BinOp.eval, hu5_9, R1, htb],
          by simp [hu6, l3SymEv1.res, RegFile.get, E.eval, BinOp.eval, hu5_18, R1, htb],
          by simp [hu6, l3SymEv1.res, RegFile.get, E.eval, BinOp.eval, hu5_19, R1, htb],
          SymState.regsPreserved l3PresEv1 u5 _, fun a => (SymState.memEq_of_nil l3MemEv1 u5 _ a).trans (hmem5 a)⟩
      · have hu5pc : u5.pc = lBase + BitVec.ofNat 64 (4 * 39) := by
          simp only [hu5, SymState.toState_pc, l3SymMid.res, E.eval, CmpOp.eval, bne,
            hu4_23, htop_eq0, htb, decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_off lBase _ _ _ rfl
        have hst := symRun_reloc l3SymOd1 l3IndepOd1 hsubOd1 u5 hu5pc (by simp [Result.obligs, l3SymOd1.res, Oblig.all])
        set u6 := l3SymOd1.res.st.toState u5 _ with hu6
        refine ⟨u6, 6, by decide, Steps.of_eq hst (by simp [l3SymOd1.res]) (by simp [l3SymOd1.res]),
          by simp only [hu6, SymState.toState_pc, l3SymOd1.res, E.eval]; exact bv_reloc_off lBase _ _ _ rfl,
          by simp [hu6, l3SymOd1.res, RegFile.get, E.eval, BinOp.eval, hu5_9, L1, htb],
          by simp [hu6, l3SymOd1.res, RegFile.get, E.eval, BinOp.eval, hu5_18, L1, htb],
          by simp [hu6, l3SymOd1.res, RegFile.get, E.eval, BinOp.eval, hu5_19, L1, htb],
          by simp [hu6, l3SymOd1.res, RegFile.get, E.eval, BinOp.eval, hreg5 .x20 (by decide), hu4_20, R1, htb],
          by simp [hu6, l3SymOd1.res, RegFile.get, E.eval, BinOp.eval, hreg5 .x21 (by decide), hu4_21, R1, htb],
          by simp [hu6, l3SymOd1.res, RegFile.get, E.eval, BinOp.eval, hreg5 .x22 (by decide), hu4_22, R1, htb],
          SymState.regsPreserved l3PresOd1 u5 _, fun a => (SymState.memEq_of_nil l3MemOd1 u5 _ a).trans (hmem5 a)⟩
    obtain ⟨u6, st1, hst1_le, hst1, hu6pc, hu6_12, hu6_13, hu6_14, hu6_15, hu6_16, hu6_17, hreg6, hmem6⟩ := hord1
    -- `[45..47]` set `a0, a1` and `jal hash_merge_m` → `raw1`
    have hstC1 := symRun_reloc l3SymCall1 l3IndepCall1 hsubCall1 u6 hu6pc (by simp [Result.obligs, l3SymCall1.res, Oblig.all])
    set u7 := l3SymCall1.res.st.toState u6 _ with hu7
    have hu7pc : u7.pc = lBase + BitVec.ofNat 64 (4 * 47) := by
      simp only [hu7, SymState.toState_pc, l3SymCall1.res, E.eval]; exact bv_reloc_off lBase _ _ _ rfl
    have hreg7 : RegsPreserved [.x10, .x11] u6 u7 := SymState.regsPreserved l3PresCall1 u6 _
    have hmem7 : ∀ a, u7.getMem a = u4.getMem a := fun a => (SymState.memEq_of_nil l3MemCall1 u6 _ a).trans (hmem6 a)
    have hf47 : fetch image u7 = some (.base (.JAL .x1 (-7884#21))) := by
      rw [CodeAt.fetch_at hl3 47 0x934fe0ef#32 l3_insn_47 u7 hu7pc]; rfl
    have hj47 := Steps.of_jal_ra hf47
    set u7j := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 (-7884#21)) with hu7j
    have hu7jpc : u7j.pc = base - 0x12a0#64 := by
      rw [hu7j]; change u7.pc + signExtend21 (-7884#21) = _
      rw [hu7pc, hlBase, BitVec.add_assoc, BitVec.add_assoc,
        show 0xb70#64 + (BitVec.ofNat 64 (4 * 47) + signExtend21 (-7884#21)) = -0x12a0#64 by decide,
        BitVec.sub_eq_add_neg]
    have hu7j_ra : u7j.getReg .x1 &&& ~~~1#64 = lBase + BitVec.ofNat 64 (4 * 48) := by
      rw [hu7j, jal_getReg_x1, hu7pc, BitVec.add_assoc,
        show BitVec.ofNat 64 (4 * 47) + 4#64 = BitVec.ofNat 64 (4 * 48) from rfl]
      exact bv_ret_align hl3 48
    have hregJ1 : RegsPreserved [.x1] u7 u7j := fun r hr => by rw [hu7j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
    have hreg_s7j : RegsPreserved hvL3PkClob s u7j :=
      (((hreg_s4.trans (hreg5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hreg6.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hreg7.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregJ1.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmm1 := hashMergeM_spec_buf hhmm u7j hu7jpc KIND_H_HT 3 0 0 8 L1 R1
      (by rw [hu7j, jal_getReg_ne _ _ _ (by decide)]
          simp [hu7, l3SymCall1.res, RegFile.get, E.eval, BinOp.eval, hreg6 .x26 (by decide), hreg5 .x26 (by decide), hu4_26])
      (by rw [hu7j, jal_getReg_ne _ _ _ (by decide)]; simp [hu7, l3SymCall1.res, RegFile.get, E.eval])
      (by rw [hu7j, jal_getReg_ne _ _ _ (by decide), hreg7 .x12 (by decide), hu6_12])
      (by rw [hu7j, jal_getReg_ne _ _ _ (by decide), hreg7 .x13 (by decide), hu6_13])
      (by rw [hu7j, jal_getReg_ne _ _ _ (by decide), hreg7 .x14 (by decide), hu6_14])
      (by rw [hu7j, jal_getReg_ne _ _ _ (by decide), hreg7 .x15 (by decide), hu6_15])
      (by rw [hu7j, jal_getReg_ne _ _ _ (by decide), hreg7 .x16 (by decide), hu6_16])
      (by rw [hu7j, jal_getReg_ne _ _ _ (by decide), hreg7 .x17 (by decide), hu6_17])
    have hstPre1 : Steps image u4 (4 + st1 + 3) (4 + st1 + 3) u7j :=
      Steps.of_eq (hstMid.trans (hst1.trans (hstC1.trans hj47)))
        (by simp [l3SymMid.res, l3SymCall1.res]; omega) (by simp [l3SymMid.res, l3SymCall1.res]; omega)
    have hsim1 := SimRun.steps_then hstPre1 hmm1
    rw [htNodeHashM_l3_top L1 R1]
    refine SimRun.bind_to hsim1 (k2 := 9) (fun u8 raw1 c1 hP1 _ => by
      obtain ⟨c1', ⟨hu8pc, hm1_0, hm1_8, _, _, hregM1, hmemM1, _, hu8_12, _, _, hc1'_eq⟩, _, hc1_eq⟩ := hP1
      rw [hu7j_ra] at hu8pc
      have hreg_s8 : RegsPreserved hvL3PkClob s u8 :=
        hreg_s7j.trans (hregM1.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hmem_s8 : MemEqOutside [(0x1000, 0x1060)] s u8 := fun a ha => by
        rw [hmemM1 a ha, hu7j, jal_getMem, hmem7, hmem_s4 a ha]
      have hu8_24 : u8.getReg .x24 = raw0.extractLsb' 0 64 := by
        rw [hregM1 .x24 (by decide), hregJ1 .x24 (by decide), hreg7 .x24 (by decide), hreg6 .x24 (by decide), hu5_24]
      have hu8_25 : u8.getReg .x25 = raw0.extractLsb' 64 64 := by
        rw [hregM1 .x25 (by decide), hregJ1 .x25 (by decide), hreg7 .x25 (by decide), hreg6 .x25 (by decide), hu5_25]
      have hu8_pk0 : u8.getMem 32#64 = pk.extractLsb' 0 64 :=
        (hmem_s8 32#64 (by intro r hr; simp at hr; subst hr; decide)).trans hpk0
      have hu8_pk8 : u8.getMem 40#64 = pk.extractLsb' 64 64 :=
        (hmem_s8 40#64 (by intro r hr; simp at hr; subst hr; decide)).trans hpk8
      -- Helpers for `[56]` (`hv_fail`) and `[57]` (`hv_ok`) tail jumps
      have hfinOk : ∀ (v : MachineState), v.pc = lBase + BitVec.ofNat 64 (4 * 57) →
          Steps image v 1 1 (v.setPC (base + BitVec.ofNat 64 (4 * 253))) := fun v hvpc => by
        have hf : fetch image v = some (.base (.JAL .x0 (-2144#21))) := by
          rw [CodeAt.fetch_at hl3 57 0xfa0ff06f#32 l3_insn_57 v hvpc]; rfl
        have hs : ordinaryStep v (.base (.JAL .x0 (-2144#21))) =
            some (v.setPC (v.pc + signExtend21 (-2144#21))) := by
          simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
        have hstep := Steps.step hf hs (Steps.refl _)
        have hdst : v.pc + signExtend21 (-2144#21) = base + BitVec.ofNat 64 (4 * 253) := by
          rw [hvpc, hlBase, BitVec.add_assoc, BitVec.add_assoc]
          exact congrArg (base + ·) (by decide)
        rwa [hdst] at hstep
      have hfinFail : ∀ (v : MachineState), v.pc = lBase + BitVec.ofNat 64 (4 * 56) →
          Steps image v 1 1 (v.setPC (base + BitVec.ofNat 64 (4 * 255))) := fun v hvpc => by
        have hf : fetch image v = some (.base (.JAL .x0 (-2132#21))) := by
          rw [CodeAt.fetch_at hl3 56 0xfacff06f#32 l3_insn_56 v hvpc]; rfl
        have hs : ordinaryStep v (.base (.JAL .x0 (-2132#21))) =
            some (v.setPC (v.pc + signExtend21 (-2132#21))) := by
          simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
        have hstep := Steps.step hf hs (Steps.refl _)
        have hdst : v.pc + signExtend21 (-2132#21) = base + BitVec.ofNat 64 (4 * 255) := by
          rw [hvpc, hlBase, BitVec.add_assoc, BitVec.add_assoc]
          exact congrArg (base + ·) (by decide)
        rwa [hdst] at hstep
      -- `[48..57]` compare `raw0` and `raw1` against `pk`
      have hstC0A := symRun_reloc l3SymCmp0A l3IndepCmp0A hsubCmp0A u8 hu8pc
        (by simp [Result.obligs, l3SymCmp0A.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
      set u9 := l3SymCmp0A.res.st.toState u8 _ with hu9
      have hreg9 : RegsPreserved [.x28, .x29] u8 u9 := SymState.regsPreserved l3PresCmp0A u8 _
      have hmem9 : ∀ a, u9.getMem a = u8.getMem a := SymState.memEq_of_nil l3MemCmp0A u8 _
      have hu9_28 : u9.getReg .x28 = pk.extractLsb' 0 64 := by
        simp only [hu9, SymState.toState_getReg, l3SymCmp0A.res, RegFile.get, E.eval, Addr.eval]; exact hu8_pk0
      have hu9_29 : u9.getReg .x29 = pk.extractLsb' 64 64 := by
        simp only [hu9, SymState.toState_getReg, l3SymCmp0A.res, RegFile.get, E.eval, Addr.eval]; exact hu8_pk8
      -- Helper for checking `raw1` from `[52]` when `raw0` does not match `pk`
      have hchk1 : ∀ (v : MachineState) (stPre : Nat), stPre ≤ 4 → Steps image u8 stPre stPre v →
          v.pc = lBase + BitVec.ofNat 64 (4 * 52) →
          v.getReg .x12 = ADDR_HOUT → v.getReg .x28 = pk.extractLsb' 0 64 → v.getReg .x29 = pk.extractLsb' 64 64 →
          RegsPreserved [.x28, .x29] u8 v → (∀ a, v.getMem a = u8.getMem a) →
          pkRootOf raw0 ≠ pk →
          ∃ t : MachineState, ∃ st : Nat, st ≤ 9 ∧ Steps image u8 st st t ∧
            t.pc = (if (pkRootOf raw0 == pk || pkRootOf raw1 == pk) then base + BitVec.ofNat 64 (4 * 253) else base + BitVec.ofNat 64 (4 * 255)) ∧
            RegsPreserved hvL3PkClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t := by
        intro v stPre hstPre_le hstPre hvpc hv12 hv28 hv29 hregV hmemV hne0
        have hst1A := symRun_reloc l3SymCmp1A l3IndepCmp1A hsubCmp1A v hvpc
          (by simp [Result.obligs, l3SymCmp1A.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv12, ADDR_HOUT]; decide)
        set v1 := l3SymCmp1A.res.st.toState v _ with hv1
        have hregV1 : RegsPreserved [.x6, .x7] v v1 := SymState.regsPreserved l3PresCmp1A v _
        have hmemV1 : ∀ a, v1.getMem a = u8.getMem a := fun a => (SymState.memEq_of_nil l3MemCmp1A v _ a).trans (hmemV a)
        have hne0_b : (pkRootOf raw0 == pk) = false := beq_false_of_ne hne0
        by_cases heq10 : raw1.extractLsb' 0 64 = pk.extractLsb' 0 64
        · have hv1pc : v1.pc = lBase + BitVec.ofNat 64 (4 * 55) := by
            simp only [hv1, SymState.toState_pc, l3SymCmp1A.res, E.eval, CmpOp.eval, Addr.eval, bne,
              hv12, hv28, BitVec.add_zero, hmemV, hm1_0, heq10, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off lBase _ _ _ rfl
          have hst1B := symRun_reloc l3SymCmp1B l3IndepCmp1B hsubCmp1B v1 hv1pc (by simp [Result.obligs, l3SymCmp1B.res, Oblig.all])
          set v2 := l3SymCmp1B.res.st.toState v1 _ with hv2
          have hregV2 : ∀ r, v2.getReg r = v1.getReg r := fun r => SymState.regsPreserved l3PresCmp1B v1 _ r (by simp)
          have hmemV2 : ∀ a, v2.getMem a = u8.getMem a := fun a => (SymState.memEq_of_nil l3MemCmp1B v1 _ a).trans (hmemV1 a)
          have hv1_7 : v1.getReg .x7 = raw1.extractLsb' 64 64 := by
            simp only [hv1, SymState.toState_getReg, l3SymCmp1A.res, RegFile.get, E.eval, Addr.eval, hv12, hmemV]; exact hm1_8
          by_cases heq11 : raw1.extractLsb' 64 64 = pk.extractLsb' 64 64
          · have hok : (pkRootOf raw0 == pk || pkRootOf raw1 == pk) = true := by
              rw [hne0_b, Bool.false_or, beq_iff_eq]; exact (pkRootOf_eq_iff_l3 raw1 pk).mp ⟨heq10, heq11⟩
            have hv2pc : v2.pc = lBase + BitVec.ofNat 64 (4 * 57) := by
              simp only [hv2, SymState.toState_pc, l3SymCmp1B.res, E.eval, CmpOp.eval, hv1_7,
                hregV1 .x29 (by decide), hv29, heq11, beq_self_eq_true, ↓reduceIte]
              exact bv_reloc_off lBase _ _ _ rfl
            refine ⟨v2.setPC (base + BitVec.ofNat 64 (4 * 253)), stPre + 5, by omega,
              Steps.of_eq (hstPre.trans (hst1A.trans (hst1B.trans (hfinOk v2 hv2pc))))
                (by simp [l3SymCmp1A.res, l3SymCmp1B.res]) (by simp [l3SymCmp1A.res, l3SymCmp1B.res]),
              by rw [hok]; rfl,
              fun r hr => by
                rw [MachineState.getReg_setPC, hregV2,
                  hregV1 r (by intro h; apply hr; simp [hvL3PkClob] at h ⊢; rcases h with rfl | rfl <;> decide),
                  hregV r (by intro h; apply hr; simp [hvL3PkClob] at h ⊢; rcases h with rfl | rfl <;> decide),
                  hreg_s8 r hr],
              fun a ha => by rw [MachineState.getMem_setPC, hmemV2, hmem_s8 a ha]⟩
          · have hne1 : pkRootOf raw1 ≠ pk := fun h => heq11 ((pkRootOf_eq_iff_l3 raw1 pk).mpr h).2
            have hok : (pkRootOf raw0 == pk || pkRootOf raw1 == pk) = false := by
              rw [hne0_b, beq_false_of_ne hne1]; rfl
            have hne11_b : (raw1.extractLsb' 64 64 == pk.extractLsb' 64 64) = false := beq_false_of_ne heq11
            have hv2pc : v2.pc = lBase + BitVec.ofNat 64 (4 * 56) := by
              simp only [hv2, SymState.toState_pc, l3SymCmp1B.res, E.eval, CmpOp.eval, hv1_7,
                hregV1 .x29 (by decide), hv29, hne11_b, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off lBase _ _ _ rfl
            refine ⟨v2.setPC (base + BitVec.ofNat 64 (4 * 255)), stPre + 5, by omega,
              Steps.of_eq (hstPre.trans (hst1A.trans (hst1B.trans (hfinFail v2 hv2pc))))
                (by simp [l3SymCmp1A.res, l3SymCmp1B.res]) (by simp [l3SymCmp1A.res, l3SymCmp1B.res]),
              by rw [hok]; rfl,
              fun r hr => by
                rw [MachineState.getReg_setPC, hregV2,
                  hregV1 r (by intro h; apply hr; simp [hvL3PkClob] at h ⊢; rcases h with rfl | rfl <;> decide),
                  hregV r (by intro h; apply hr; simp [hvL3PkClob] at h ⊢; rcases h with rfl | rfl <;> decide),
                  hreg_s8 r hr],
              fun a ha => by rw [MachineState.getMem_setPC, hmemV2, hmem_s8 a ha]⟩
        · have hne1 : pkRootOf raw1 ≠ pk := fun h => heq10 ((pkRootOf_eq_iff_l3 raw1 pk).mpr h).1
          have hok : (pkRootOf raw0 == pk || pkRootOf raw1 == pk) = false := by
            rw [hne0_b, beq_false_of_ne hne1]; rfl
          have hne10_b : (raw1.extractLsb' 0 64 == pk.extractLsb' 0 64) = false := beq_false_of_ne heq10
          have hv1pc : v1.pc = lBase + BitVec.ofNat 64 (4 * 56) := by
            simp only [hv1, SymState.toState_pc, l3SymCmp1A.res, E.eval, CmpOp.eval, Addr.eval, bne,
              hv12, hv28, BitVec.add_zero, hmemV, hm1_0, hne10_b, Bool.not_false, ↓reduceIte]
            exact bv_reloc_off lBase _ _ _ rfl
          refine ⟨v1.setPC (base + BitVec.ofNat 64 (4 * 255)), stPre + 4, by omega,
            Steps.of_eq (hstPre.trans (hst1A.trans (hfinFail v1 hv1pc)))
              (by simp [l3SymCmp1A.res]) (by simp [l3SymCmp1A.res]),
            by rw [hok]; rfl,
            fun r hr => by
              rw [MachineState.getReg_setPC,
                hregV1 r (by intro h; apply hr; simp [hvL3PkClob] at h ⊢; rcases h with rfl | rfl <;> decide),
                hregV r (by intro h; apply hr; simp [hvL3PkClob] at h ⊢; rcases h with rfl | rfl <;> decide),
                hreg_s8 r hr],
            fun a ha => by rw [MachineState.getMem_setPC, hmemV1, hmem_s8 a ha]⟩
      have htail : ∃ t : MachineState, ∃ st : Nat, st ≤ 9 ∧ Steps image u8 st st t ∧
          t.pc = (if (pkRootOf raw0 == pk || pkRootOf raw1 == pk) then base + BitVec.ofNat 64 (4 * 253) else base + BitVec.ofNat 64 (4 * 255)) ∧
          RegsPreserved hvL3PkClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t := by
        by_cases heq00 : raw0.extractLsb' 0 64 = pk.extractLsb' 0 64
        · have hu9pc : u9.pc = lBase + BitVec.ofNat 64 (4 * 51) := by
            simp only [hu9, SymState.toState_pc, l3SymCmp0A.res, E.eval, CmpOp.eval, Addr.eval, bne,
              hu8_24, hu8_pk0, heq00, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off lBase _ _ _ rfl
          have hstC0B := symRun_reloc l3SymCmp0B l3IndepCmp0B hsubCmp0B u9 hu9pc (by simp [Result.obligs, l3SymCmp0B.res, Oblig.all])
          set u10 := l3SymCmp0B.res.st.toState u9 _ with hu10
          have hreg10 : ∀ r, u10.getReg r = u9.getReg r := fun r => SymState.regsPreserved l3PresCmp0B u9 _ r (by simp)
          have hmem10 : ∀ a, u10.getMem a = u8.getMem a := fun a => (SymState.memEq_of_nil l3MemCmp0B u9 _ a).trans (hmem9 a)
          by_cases heq01 : raw0.extractLsb' 64 64 = pk.extractLsb' 64 64
          · have hok : (pkRootOf raw0 == pk || pkRootOf raw1 == pk) = true := by
              rw [show (pkRootOf raw0 == pk) = true by rw [beq_iff_eq]; exact (pkRootOf_eq_iff_l3 raw0 pk).mp ⟨heq00, heq01⟩]
              rfl
            have hu10pc : u10.pc = lBase + BitVec.ofNat 64 (4 * 57) := by
              simp only [hu10, SymState.toState_pc, l3SymCmp0B.res, E.eval, CmpOp.eval,
                hreg9 .x25 (by decide), hu8_25, hu9_29, heq01, beq_self_eq_true, ↓reduceIte]
              exact bv_reloc_off lBase _ _ _ rfl
            refine ⟨u10.setPC (base + BitVec.ofNat 64 (4 * 253)), 5, by decide,
              Steps.of_eq (hstC0A.trans (hstC0B.trans (hfinOk u10 hu10pc)))
                (by simp [l3SymCmp0A.res, l3SymCmp0B.res]) (by simp [l3SymCmp0A.res, l3SymCmp0B.res]),
              by rw [hok]; rfl,
              fun r hr => by
                rw [MachineState.getReg_setPC, hreg10,
                  hreg9 r (by intro h; apply hr; simp [hvL3PkClob] at h ⊢; rcases h with rfl | rfl <;> decide),
                  hreg_s8 r hr],
              fun a ha => by rw [MachineState.getMem_setPC, hmem10, hmem_s8 a ha]⟩
          · have hne0 : pkRootOf raw0 ≠ pk := fun h => heq01 ((pkRootOf_eq_iff_l3 raw0 pk).mpr h).2
            have hne01_b : (raw0.extractLsb' 64 64 == pk.extractLsb' 64 64) = false := beq_false_of_ne heq01
            have hu10pc : u10.pc = lBase + BitVec.ofNat 64 (4 * 52) := by
              simp only [hu10, SymState.toState_pc, l3SymCmp0B.res, E.eval, CmpOp.eval,
                hreg9 .x25 (by decide), hu8_25, hu9_29, hne01_b, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off lBase _ _ _ rfl
            exact hchk1 u10 4 le_rfl (Steps.of_eq (hstC0A.trans hstC0B)
                (by simp [l3SymCmp0A.res, l3SymCmp0B.res]) (by simp [l3SymCmp0A.res, l3SymCmp0B.res]))
              hu10pc (by rw [hreg10, hreg9 .x12 (by decide), hu8_12])
              (by rw [hreg10, hu9_28]) (by rw [hreg10, hu9_29])
              (fun r hr => by rw [hreg10, hreg9 r hr]) hmem10 hne0
        · have hne0 : pkRootOf raw0 ≠ pk := fun h => heq00 ((pkRootOf_eq_iff_l3 raw0 pk).mpr h).1
          have hne00_b : (raw0.extractLsb' 0 64 == pk.extractLsb' 0 64) = false := beq_false_of_ne heq00
          have hu9pc : u9.pc = lBase + BitVec.ofNat 64 (4 * 52) := by
            simp only [hu9, SymState.toState_pc, l3SymCmp0A.res, E.eval, CmpOp.eval, Addr.eval, bne,
              hu8_24, hu8_pk0, hne00_b, Bool.not_false, ↓reduceIte]
            exact bv_reloc_off lBase _ _ _ rfl
          exact hchk1 u9 3 (by decide) (Steps.of_eq hstC0A (by simp [l3SymCmp0A.res]) (by simp [l3SymCmp0A.res]))
            hu9pc (by rw [hreg9 .x12 (by decide), hu8_12]) hu9_28 hu9_29 hreg9 hmem9 hne0
      obtain ⟨t, stT, hstT_le, hstT, htpc, hregT, hmemT⟩ := htail
      refine (SimRun.of_steps_val (pkRootOf raw0 == pk || pkRootOf raw1 == pk) hstT).conseq (by omega) ?_
      rintro t' ok' c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨htpc, hregT, hmemT, ?_, ?_, ?_, ?_⟩
      · simp only [hc0_eq, hc1_eq, hc0'_eq, hc1'_eq, ExecCost.add, ExecCost.zero]; omega
      · simp only [hc0_eq, hc1_eq, hc0'_eq, hc1'_eq, ExecCost.add, ExecCost.zero]; omega
      · simp only [hc0_eq, hc1_eq, hc0'_eq, hc1'_eq, ExecCost.add, ExecCost.zero]
      · simp only [hc0_eq, hc1_eq, hc0'_eq, hc1'_eq, ExecCost.add, ExecCost.zero])
      (by omega))
    (by omega)

end ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimb
