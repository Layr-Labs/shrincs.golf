import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers
import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimbLoop

/-!
# `M167_2832` HT Merkle Climb & Top-Pair Update Proof (`VfHtVerifyClimb.lean`)

Proves lockstep `SimRun` refinement for `[175..252]` of `CODE_ht_verify`:
1. `hv_mk_init` (`[175..181]`): initialize climb count `s7 = htClimbN ly`, `s8 = htMerkleNarrOff ly`,
   `s9 = lf`, `s10 = 0`.
2. `hv_mk_loop` (`[182..227]`): imported via `VfHtVerifyClimbLoop.hv_mk_loop_spec`.
3. Top-pair update / layer exit (`[228..252]`): for `ly = 3`, branches to `hv_ok` (`[253]`);
   for `ly < 3`, loads `topSib` from `ADDR_NARR[htMerkleNarrOff ly + htHeight ly - 2]`, writes
   the ordered `(nextLeft, nextRight)` pair to `104..144(sp)`, increments `s0`, and jumps to `[21]`.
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

private def hvMkInitA : List (BitVec 32) := sliceCode CODE_ht_verify 145 3
shrincs_block hvSymMkInitA := symRun {} hvMkInitA 0x1000#64 8
private theorem hvIndepMkInitA : allPcIndep hvMkInitA = true := rfl
private theorem hvMemMkInitA   : hvSymMkInitA.res.st.mem = [] := rfl
private theorem hvPresMkInitA  : regFilePreserved [.x5, .x23] hvSymMkInitA.res.st.regs = true := rfl

private def hvMkInitDec : List (BitVec 32) := sliceCode CODE_ht_verify 148 1
shrincs_block hvSymMkInitDec := symRun {} hvMkInitDec 0x1000#64 4
private theorem hvIndepMkInitDec : allPcIndep hvMkInitDec = true := rfl
private theorem hvMemMkInitDec   : hvSymMkInitDec.res.st.mem = [] := rfl
private theorem hvPresMkInitDec  : regFilePreserved [.x23] hvSymMkInitDec.res.st.regs = true := rfl

private def hvMkInitB : List (BitVec 32) := sliceCode CODE_ht_verify 149 3
shrincs_block hvSymMkInitB := symRun {} hvMkInitB 0x1000#64 8
private theorem hvIndepMkInitB : allPcIndep hvMkInitB = true := rfl
private theorem hvMemMkInitB   : hvSymMkInitB.res.st.mem = [] := rfl
private theorem hvPresMkInitB  : regFilePreserved [.x24, .x25, .x26] hvSymMkInitB.res.st.regs = true := rfl

private def hvTopChk3 : List (BitVec 32) := sliceCode CODE_ht_verify 197 2
shrincs_block hvSymTopChk3 := symRun {} hvTopChk3 0x1000#64 6
private theorem hvIndepTopChk3 : allPcIndep hvTopChk3 = true := rfl
private theorem hvMemTopChk3   : hvSymTopChk3.res.st.mem = [] := rfl
private theorem hvPresTopChk3  : regFilePreserved [.x5] hvSymTopChk3.res.st.regs = true := rfl

private def hvTopLoad : List (BitVec 32) := sliceCode CODE_ht_verify 199 11
shrincs_block hvSymTopLoad := symRun {} hvTopLoad 0x1000#64 18
private theorem hvIndepTopLoad : allPcIndep hvTopLoad = true := rfl
private theorem hvMemTopLoad   : hvSymTopLoad.res.st.mem = [] := rfl
private theorem hvPresTopLoad  :
    regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29] hvSymTopLoad.res.st.regs = true := rfl

private def hvTopStore : List (BitVec 32) := sliceCode CODE_ht_verify 210 6
shrincs_block hvSymTopStore := symRun {} hvTopStore 0x1000#64 10
private theorem hvIndepTopStore : allPcIndep hvTopStore = true := rfl
private theorem hvPresTopStore  : regFilePreserved [] hvSymTopStore.res.st.regs = true := rfl

/-- Value of the low bit of a word, as a word. -/
private theorem bv_ofNat_and1_val (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl,
    bv_and_mask_toNat _ 1 (by decide), bv_ofNat_toNat_of_lt hn,
    bv_ofNat_toNat_of_lt (show n % 2 < 2 ^ 64 by omega)]
  rfl

private theorem bv_add_lit_zero (w x : Word) (hx : x = 0#64) : w + x = w := by rw [hx, BitVec.add_zero]
private theorem bv_sub_lit_zero (w x : Word) (hx : x = 0#64) : w - x = w := by rw [hx, BitVec.sub_zero]

private def hvNextLy : List (BitVec 32) := sliceCode CODE_ht_verify 216 2
shrincs_block hvSymNextLy := symRun {} hvNextLy 0x1000#64 6
private theorem hvIndepNextLy : allPcIndep hvNextLy = true := rfl
private theorem hvMemNextLy   : hvSymNextLy.res.st.mem = [] := rfl
private theorem hvPresNextLy  : regFilePreserved [.x8] hvSymNextLy.res.st.regs = true := rfl

def hvClimbFinishClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29]

/-! ### Complete `[175..252]` Spec (`hv_mk_init` + `hv_mk_loop` + top pair / `hv_ok`) -/

theorem hv_climb_finish_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hhmm : CodeAt image (base - 0x1054#64) CODE_hash_merge_m)
    (hhnm : HvRepCode image base)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 160 ≤ sp.toNat) (hspHi : sp.toNat + 160 ≤ RODATA_LO)
    (ly tree lf : Nat) (p : ParsedSig) (auth0 authTop leafM : Node)
    (hly : ly < 4) (hlf : lf < 2 ^ (htHeight ly))
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p)
    (ha0 : NodeAt s ADDR_AUTH0 auth0) (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 145))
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
        let authList := auth0 :: midAuth ++ [authTop]
        let (_, finalRaw) ← htVerifyClimbM 3 tree authList 9 0 lf leafM 0
        pure ((0, 0), finalRaw)
    SimRun image s comp (28 + 73 * htClimbN ly + 21 * htClimbEx ly (htClimbN ly))
      (fun t res c =>
        t.pc = (if ly < 3 then base + BitVec.ofNat 64 (4 * 20) else base + BitVec.ofNat 64 (4 * 218)) ∧
        (ly < 3 →
          t.getReg .x8 = BitVec.ofNat 64 (ly + 1) ∧
          NodeAt t (sp + 104#64) res.1.1 ∧ NodeAt t (sp + 128#64) res.1.2) ∧
        (ly = 3 →
          t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = res.2.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = res.2.extractLsb' 192 64) ∧
        RegsPreserved hvClimbFinishClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp.toNat + 104, sp.toNat + 152)] s t ∧
        c.steps ≤ 28 + 73 * htClimbN ly + 21 * htClimbEx ly (htClimbN ly) ∧
        c.cycles ≤ 28 + 205 * htClimbN ly + 150 * htClimbEx ly (htClimbN ly) ∧
        c.blocks = htClimbN ly + htClimbEx ly (htClimbN ly) ∧ c.calls = htClimbN ly + htClimbEx ly (htClimbN ly)) := by
  intro comp
  have hlf1024 : lf < 1024 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp [htHeight] at hlf; omega)
  have hclPos : 1 ≤ htClimbN ly := by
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
  -- `[175..181]` initialize `s7 = htClimbN ly`, `s8 = htMerkleNarrOff ly`, `s9 = lf`, `s10 = 0`
  have hsubIA : CodeAt image (base + BitVec.ofNat 64 (4 * 145)) hvMkInitA := by
    simpa [hvMkInitA, sliceCode] using CodeAt.sub hcode 145 3 (by decide)
  have hsubID : CodeAt image (base + BitVec.ofNat 64 (4 * 148)) hvMkInitDec := by
    simpa [hvMkInitDec, sliceCode] using CodeAt.sub hcode 148 1 (by decide)
  have hsubIB : CodeAt image (base + BitVec.ofNat 64 (4 * 149)) hvMkInitB := by
    simpa [hvMkInitB, sliceCode] using CodeAt.sub hcode 149 3 (by decide)
  have hstIA := symRun_reloc hvSymMkInitA hvIndepMkInitA hsubIA s hpc
    (by simp only [Result.obligs, hvSymMkInitA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx9,
          BitVec.add_zero, hmv0, and_self])
  set u0 := hvSymMkInitA.res.st.toState s _ with hu0
  have hregIA : RegsPreserved [.x5, .x23] s u0 := SymState.regsPreserved hvPresMkInitA s _
  have hmemIA : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil hvMemMkInitA s _
  have hu0_23 : u0.getReg .x23 = BitVec.ofNat 64 (htHeight ly) := by
    simp only [hu0, SymState.toState_getReg, hvSymMkInitA.res, RegFile.get, E.eval, Addr.eval, hx9, BitVec.add_zero]
    exact hmeta.1
  have hinit1 : ∃ u1 : MachineState, ∃ stI : Nat, stI ≤ 4 ∧ Steps image s stI stI u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 149) ∧ u1.getReg .x23 = BitVec.ofNat 64 (htClimbN ly) ∧
      RegsPreserved [.x5, .x23] s u1 ∧ (∀ a, u1.getMem a = s.getMem a) := by
    by_cases h3 : ly = 3
    · subst h3
      refine ⟨u0, 3, by decide, Steps.of_eq hstIA (by simp [hvSymMkInitA.res]) (by simp [hvSymMkInitA.res]),
        by simp only [hu0, SymState.toState_pc, hvSymMkInitA.res, E.eval, CmpOp.eval, hx8,
             show BitVec.ofNat 64 3 = 3#64 from rfl, beq_self_eq_true, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        by simpa [htClimbN, htHeight] using hu0_23, hregIA, hmemIA⟩
    · have hne3 : (BitVec.ofNat 64 ly == 3#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact h3 this
      have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 148) := by
        simp only [hu0, SymState.toState_pc, hvSymMkInitA.res, E.eval, CmpOp.eval, hx8, hne3,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstID := symRun_reloc hvSymMkInitDec hvIndepMkInitDec hsubID u0 hu0pc
        (by simp [Result.obligs, hvSymMkInitDec.res, Oblig.all])
      set u1 := hvSymMkInitDec.res.st.toState u0 _ with hu1
      have hregID : RegsPreserved [.x23] u0 u1 := SymState.regsPreserved hvPresMkInitDec u0 _
      have hhpos : 1 ≤ htHeight ly ∧ htHeight ly ≤ 10 := by
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      refine ⟨u1, 4, le_rfl, Steps.of_eq (hstIA.trans hstID)
          (by simp [hvSymMkInitA.res, hvSymMkInitDec.res]) (by simp [hvSymMkInitA.res, hvSymMkInitDec.res]),
        by simp only [hu1, SymState.toState_pc, hvSymMkInitDec.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [hu1, SymState.toState_getReg, hvSymMkInitDec.res, RegFile.get, E.eval, BinOp.eval, hu0_23,
             htClimbN, h3, ↓reduceIte, show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl]
           rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)],
        hregIA.trans (hregID.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil hvMemMkInitDec, hmemIA]⟩
  obtain ⟨u1, stI, hstI_le, hstI, hu1pc, hu1_23, hregI1, hmemI1⟩ := hinit1
  have hstIB := symRun_reloc hvSymMkInitB hvIndepMkInitB hsubIB u1 hu1pc
    (by simp only [Result.obligs, hvSymMkInitB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregI1 .x9 (by decide), hx9, hmv120, and_self])
  set u2 := hvSymMkInitB.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 152) := by
    simp only [hu2, SymState.toState_pc, hvSymMkInitB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregIB : RegsPreserved [.x24, .x25, .x26] u1 u2 := SymState.regsPreserved hvPresMkInitB u1 _
  have hmemI2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil hvMemMkInitB, hmemI1]
  have hreg_s2 : RegsPreserved [.x5, .x23, .x24, .x25, .x26] s u2 :=
    (hregI1.mono (by decide)).trans (hregIB.mono (by decide)) (fun _ h => h) (fun _ h => h)
  -- `[182..227]` full Merkle climb loop
  have hloop := hv_mk_loop_spec hcode hhmm hhnm ly tree p auth0 authTop hly
    (htClimbN ly - 1) 0 lf leafM 0 (by omega) hlf1024 u2
    (hsig.of_memEqOutside (show MemEqOutside [] s u2 from fun a _ => hmemI2 a) (fun _ h => by cases h) (fun _ h => by cases h))
    (ha0.of_memEqOutside (show MemEqOutside [] s u2 from fun a _ => hmemI2 a) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    (haT.of_memEqOutside (show MemEqOutside [] s u2 from fun a _ => hmemI2 a) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    hu2pc (by rw [hreg_s2 .x8 (by decide), hx8]) (by rw [hreg_s2 .x18 (by decide), hx18])
    (by rw [hreg_s2 .x20 (by decide), hx20]) (by rw [hreg_s2 .x21 (by decide), hx21])
    (by rw [hreg_s2 .x22 (by decide), hx22]) (by rw [hregIB .x23 (by decide), hu1_23])
    (by simp only [hu2, SymState.toState_getReg, hvSymMkInitB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregI1 .x9 (by decide), hx9, hmemI1, ↓reduceIte, Nat.add_zero]
        exact hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (by simp [hu2, hvSymMkInitB.res, RegFile.get, E.eval, hregI1 .x19 (by decide), hx19])
    (by simp [hu2, hvSymMkInitB.res, RegFile.get, E.eval])
  rw [show htClimbN ly - 1 + 1 = htClimbN ly by omega] at hloop
  have hstPre : Steps image s (stI + 3) (stI + 3) u2 :=
    Steps.of_eq (hstI.trans hstIB) (by simp [hvSymMkInitB.res]) (by simp [hvSymMkInitB.res])
  have hsimLoop := SimRun.steps_then hstPre hloop
  -- Align `comp` with `htVerifyClimbM ly tree (htAuthList ...) (htClimbN ly) 0 lf leafM 0 >>= ...`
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
  have hsubTC : CodeAt image (base + BitVec.ofNat 64 (4 * 197)) hvTopChk3 := by
    simpa [hvTopChk3, sliceCode] using CodeAt.sub hcode 197 2 (by decide)
  have hsubTL : CodeAt image (base + BitVec.ofNat 64 (4 * 199)) hvTopLoad := by
    simpa [hvTopLoad, sliceCode] using CodeAt.sub hcode 199 11 (by decide)
  have hsubTS : CodeAt image (base + BitVec.ofNat 64 (4 * 210)) hvTopStore := by
    simpa [hvTopStore, sliceCode] using CodeAt.sub hcode 210 6 (by decide)
  have hsubNL : CodeAt image (base + BitVec.ofNat 64 (4 * 216)) hvNextLy := by
    simpa [hvNextLy, sliceCode] using CodeAt.sub hcode 216 2 (by decide)
  -- `[228..252]` post-climb exit (`ly = 3` → `hv_ok`, `ly < 3` → write next pair & loop)
  refine SimRun.bind_to hsimLoop (k2 := 21) (fun u3 r c1 hP1 _ => by
    obtain ⟨c1', ⟨hu3pc, hu3_20, hu3_21, hu3_22, hu3_24, hu3_25, hout, hregL, hmemL, hstL, hcycL, hblkL, hcalL⟩, _, hc1_eq⟩ := hP1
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
      have hu3cpc : u3c.pc = base + BitVec.ofNat 64 (4 * 199) := by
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
        rw [hregTC .x24 (by decide), hu3_24, if_neg hne3]
      have hstTL := symRun_reloc hvSymTopLoad hvIndepTopLoad hsubTL u3c hu3cpc
        (by simp only [Result.obligs, hvSymTopLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu3c_24, show (5#64 : Word).toNat % 64 = 5 from rfl, htopAddr, htopAddr', htopAddr8, htopAddr16,
              htopAddr8', htopAddr16', BitVec.add_zero, htv0, htv8, htv16, and_self])
      set u4 := hvSymTopLoad.res.st.toState u3c _ with hu4
      have hregTL : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29] u3c u4 := SymState.regsPreserved hvPresTopLoad u3c _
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
        rw [hregTC .x25 (by decide), hu3_25]; simp [htClimbN, hne3]
      set pair := if (lf / 2 ^ (htHeight ly - 1)) % 2 = 0 then (r.1, topS) else (topS, r.1)
      have hdiv_lt : lf / 2 ^ (htHeight ly - 1) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hu3c_2 : u3c.getReg .x2 = sp := by
        rw [hregTC .x2 (by decide), hreg_s3 .x2 (by decide), hx2]
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 210) := by
        simp only [hu4, SymState.toState_pc, hvSymTopLoad.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hand1 : BitVec.ofNat 64 (lf / 2 ^ (htHeight ly - 1)) &&& 1#64 =
          BitVec.ofNat 64 ((lf / 2 ^ (htHeight ly - 1)) % 2) := bv_ofNat_and1_val _ hdiv_lt
      -- the pair is stored through `a0 = sp + d`, `a1 = sp - d` with `d = 24 * (bit of the leaf index)`
      have hpairSt : ∃ u5 : MachineState, ∃ stP : Nat, stP ≤ 6 ∧
          Steps image u4 stP stP u5 ∧ u5.pc = base + BitVec.ofNat 64 (4 * 216) ∧
          NodeAt u5 (sp + 104#64) pair.1 ∧ NodeAt u5 (sp + 128#64) pair.2 ∧
          (∀ reg, u5.getReg reg = u4.getReg reg) ∧
          MemEqOutside [(sp.toNat + 104, sp.toNat + 152)] u4 u5 := by
        by_cases hev : (lf / 2 ^ (htHeight ly - 1)) % 2 = 0
        · have hand0 : BitVec.ofNat 64 (lf / 2 ^ (htHeight ly - 1)) &&& 1#64 = BitVec.ofNat 64 0 := by
            rw [hand1, hev]
          have hu4_10 : u4.getReg .x10 = sp := by
            simp only [hu4, SymState.toState_getReg, hvSymTopLoad.res, RegFile.get, E.eval, BinOp.eval,
              hu3c_2, hu3c_25, hand0]
            exact bv_add_lit_zero sp _ rfl
          have hu4_11 : u4.getReg .x11 = sp := by
            simp only [hu4, SymState.toState_getReg, hvSymTopLoad.res, RegFile.get, E.eval, BinOp.eval,
              hu3c_2, hu3c_25, hand0]
            exact bv_sub_lit_zero sp _ rfl
          have hstTS := symRun_reloc hvSymTopStore hvIndepTopStore hsubTS u4 hu4pc
            (by simp only [Result.obligs, hvSymTopStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hu4_10, hu4_11, hspV 104 (by decide) (by decide), hspV 112 (by decide) (by decide),
                  hspV 120 (by decide) (by decide), hspV 128 (by decide) (by decide),
                  hspV 136 (by decide) (by decide), hspV 144 (by decide) (by decide), and_self])
          set u5 := hvSymTopStore.res.st.toState u4 _ with hu5
          refine ⟨u5, 6, le_rfl, Steps.of_eq hstTS (by simp [hvSymTopStore.res]) (by simp [hvSymTopStore.res]),
            by simp only [hu5, SymState.toState_pc, hvSymTopStore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 8#64 = sp + 112#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 16#64 = sp + 120#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)]⟩,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 8#64 = sp + 136#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 16#64 = sp + 144#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)]⟩,
            fun reg => SymState.regsPreserved hvPresTopStore u4 _ reg (by simp),
            by apply SymState.memEqOutside u4 _
               intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
               simp only [hvSymTopStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
               rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> (
                 intro heq; have := congrArg BitVec.toNat heq
                 simp only [Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11] at this
                 rw [hspOff _ (by decide)] at this; omega)⟩
        · have hand0 : BitVec.ofNat 64 (lf / 2 ^ (htHeight ly - 1)) &&& 1#64 = BitVec.ofNat 64 1 := by
            rw [hand1, show (lf / 2 ^ (htHeight ly - 1)) % 2 = 1 by omega]
          have hu4_10 : u4.getReg .x10 = sp + 24#64 := by
            simp only [hu4, SymState.toState_getReg, hvSymTopLoad.res, RegFile.get, E.eval, BinOp.eval,
              hu3c_2, hu3c_25, hand0]
            rfl
          have hu4_11 : u4.getReg .x11 = sp + 18446744073709551592#64 := by
            simp only [hu4, SymState.toState_getReg, hvSymTopLoad.res, RegFile.get, E.eval, BinOp.eval,
              hu3c_2, hu3c_25, hand0]
            rw [BitVec.sub_eq_add_neg]; rfl
          have e1 : sp + 24#64 + 104#64 = sp + 128#64 := by rw [BitVec.add_assoc]; rfl
          have e2 : sp + 24#64 + 112#64 = sp + 136#64 := by rw [BitVec.add_assoc]; rfl
          have e3 : sp + 24#64 + 120#64 = sp + 144#64 := by rw [BitVec.add_assoc]; rfl
          have f1 : sp + 18446744073709551592#64 + 128#64 = sp + 104#64 := by rw [BitVec.add_assoc]; rfl
          have f2 : sp + 18446744073709551592#64 + 136#64 = sp + 112#64 := by rw [BitVec.add_assoc]; rfl
          have f3 : sp + 18446744073709551592#64 + 144#64 = sp + 120#64 := by rw [BitVec.add_assoc]; rfl
          have hstTS := symRun_reloc hvSymTopStore hvIndepTopStore hsubTS u4 hu4pc
            (by simp only [Result.obligs, hvSymTopStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hu4_10, hu4_11, e1, e2, e3, f1, f2, f3, hspV 104 (by decide) (by decide), hspV 112 (by decide) (by decide),
                  hspV 120 (by decide) (by decide), hspV 128 (by decide) (by decide),
                  hspV 136 (by decide) (by decide), hspV 144 (by decide) (by decide), and_self])
          set u5 := hvSymTopStore.res.st.toState u4 _ with hu5
          refine ⟨u5, 6, le_rfl, Steps.of_eq hstTS (by simp [hvSymTopStore.res]) (by simp [hvSymTopStore.res]),
            by simp only [hu5, SymState.toState_pc, hvSymTopStore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11, e1, e2, e3, f1, f2, f3,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 8#64 = sp + 112#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11, e1, e2, e3, f1, f2, f3,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 16#64 = sp + 120#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11, e1, e2, e3, f1, f2, f3,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)]⟩,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11, e1, e2, e3, f1, f2, f3,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 8#64 = sp + 136#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11, e1, e2, e3, f1, f2, f3,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 16#64 = sp + 144#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11, e1, e2, e3, f1, f2, f3,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, hu4_6, hu4_7, hu4_28, pair, hev, ↓reduceIte,
                  hspNe 104 112 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide), hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide), hspNe 104 144 (by decide) (by decide) (by decide), hspNe 112 104 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide), hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide), hspNe 112 144 (by decide) (by decide) (by decide), hspNe 120 104 (by decide) (by decide) (by decide), hspNe 120 112 (by decide) (by decide) (by decide), hspNe 120 128 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide), hspNe 120 144 (by decide) (by decide) (by decide), hspNe 128 104 (by decide) (by decide) (by decide), hspNe 128 112 (by decide) (by decide) (by decide), hspNe 128 120 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide), hspNe 128 144 (by decide) (by decide) (by decide), hspNe 136 104 (by decide) (by decide) (by decide), hspNe 136 112 (by decide) (by decide) (by decide), hspNe 136 120 (by decide) (by decide) (by decide), hspNe 136 128 (by decide) (by decide) (by decide), hspNe 136 144 (by decide) (by decide) (by decide), hspNe 144 104 (by decide) (by decide) (by decide), hspNe 144 112 (by decide) (by decide) (by decide), hspNe 144 120 (by decide) (by decide) (by decide), hspNe 144 128 (by decide) (by decide) (by decide), hspNe 144 136 (by decide) (by decide) (by decide)]⟩,
            fun reg => SymState.regsPreserved hvPresTopStore u4 _ reg (by simp),
            by apply SymState.memEqOutside u4 _
               intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
               simp only [hvSymTopStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
               rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> (
                 intro heq; have := congrArg BitVec.toNat heq
                 simp only [Addr.eval, E.eval, BinOp.eval, hu4_10, hu4_11, e1, e2, e3, f1, f2, f3] at this
                 rw [hspOff _ (by decide)] at this; omega)⟩
      obtain ⟨u5, stP, hstP_le, hstP, hu5pc, hp1, hp2, hregP, hmemP⟩ := hpairSt
      have hstNL := symRun_reloc hvSymNextLy hvIndepNextLy hsubNL u5 hu5pc
        (by simp [Result.obligs, hvSymNextLy.res, Oblig.all])
      set t := hvSymNextLy.res.st.toState u5 _ with ht
      have hregNL : RegsPreserved [.x8] u5 t := SymState.regsPreserved hvPresNextLy u5 _
      have hmemNL : ∀ a, t.getMem a = u5.getMem a := SymState.memEq_of_nil hvMemNextLy u5 _
      have hstTail : Steps image u3 (2 + 11 + stP + 2) (2 + 11 + stP + 2) t :=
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
      have hu3cpc : u3c.pc = base + BitVec.ofNat 64 (4 * 218) := by
        simp only [hu3c, SymState.toState_pc, hvSymTopChk3.res, E.eval, CmpOp.eval,
          hregL .x8 (by decide), hreg_s2 .x8 (by decide), hx8, show BitVec.ofNat 64 3 = 3#64 from rfl,
          beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstTC2 : Steps image u3 2 2 u3c := Steps.of_eq hstTC rfl rfl
      refine (SimRun.of_steps_val (postFn r) hstTC2).conseq (by omega) ?_
      rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
      have hres_eq : postFn r = ((0, 0), r.2) := by simp [postFn]
      refine ⟨by rw [if_neg h3]; exact hu3cpc,
        fun h => absurd h h3,
        fun _ => by
          obtain ⟨hm0, hm8, hm16, hm24⟩ := hout rfl
          rw [hres_eq]; exact ⟨(hmemTC _).trans hm0, (hmemTC _).trans hm8, (hmemTC _).trans hm16, (hmemTC _).trans hm24⟩,
        hreg_s3.trans (hregTC.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a ha => by rw [hmemTC, hmem3_s a (by intro rng hr; simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp))],
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hblkL]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hcalL]; omega⟩)
    (by omega)

end ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimb
