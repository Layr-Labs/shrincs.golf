import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyLayer

/-!
# `M167_2832` Complete 4-Layer HT Verification Proof (`VfHtVerifyProof.lean`)

Composes prologue (`[0..20]`), four iterations of `hv_layer_spec` (`ly = 0, 1, 2, 3`),
the branch-free layer-3 PK check (`hv_l3_pk_check_spec` @ `base + 0xb70#64`),
and epilogue (`[253..270]`) of `CODE_ht_verify` (`0x2474`, 271 insns) into `htVerify_spec`:
- Exact lockstep `SimRun` against `htVerifyIdealM pk gd p authTop bgsL bgsR`
- `c.steps ≤ 99200`, `c.cycles ≤ 368500`
- `RegsPreserved callerClob s t`
- `MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1320), (0x1360, 0x1380), (0x1600, 0x1780), (sp.toNat - 272, sp.toNat)] s t`
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof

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
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimb
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyLayer

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Ideal 4-Layer HT + Layer-3 PK Check Composition -/

/-- Chained 4-layer HT verification + branch-free `b_omit_top = 1` layer-3 PK check
    matching lines `930..948` of `Scheme.verifyIdeal`. -/
def htVerifyIdealM (pk : PublicKey) (gd : GoodDigest) (p : ParsedSig) (authTop bgsL bgsR : Node) :
    OracleComp HashSpec Bool := do
  match ← verifyHtLayerM gd p authTop 0 (by decide) bgsL bgsR with
  | none => pure false
  | some ((l0, r0), _) =>
    match ← verifyHtLayerM gd p authTop 1 (by decide) l0 r0 with
    | none => pure false
    | some ((l1, r1), _) =>
      match ← verifyHtLayerM gd p authTop 2 (by decide) l1 r1 with
      | none => pure false
      | some ((l2, r2), _) =>
        match ← verifyHtLayerM gd p authTop 3 (by decide) l2 r2 with
        | none => pure false
        | some ((curH, aTop), _) => do
            let topBit := (gd.lf3.val / 256) % 2
            let raw0 ← htNodeHashM 3 0 0 8
              (if topBit = 0 then curH else aTop) (if topBit = 0 then aTop else curH)
            let aTop1 := aTop ||| 1#129
            let raw1 ← htNodeHashM 3 0 0 8
              (if topBit = 0 then curH else aTop1) (if topBit = 0 then aTop1 else curH)
            pure (pkRootOf raw0 == pk || pkRootOf raw1 == pk)

/-! ### Straight-Line Blocks for Prologue (`[0..20]`) and Epilogue (`[253..270]`) -/

private def hvSaveA : List (BitVec 32) := sliceCode CODE_ht_verify 0 14
shrincs_block hvSymSaveA := symRun {} hvSaveA 0x1000#64 20
private theorem hvIndepSaveA : allPcIndep hvSaveA = true := rfl
private theorem hvPresSaveA  : regFilePreserved [.x2] hvSymSaveA.res.st.regs = true := rfl

private def hvSaveB : List (BitVec 32) := sliceCode CODE_ht_verify 14 7
shrincs_block hvSymSaveB := symRun {} hvSaveB 0x1000#64 12
private theorem hvIndepSaveB : allPcIndep hvSaveB = true := rfl
private theorem hvPresSaveB  : regFilePreserved [.x8] hvSymSaveB.res.st.regs = true := rfl

private def hvOk : List (BitVec 32) := sliceCode CODE_ht_verify 253 2
shrincs_block hvSymOk := symRun {} hvOk 0x1000#64 6
private theorem hvIndepOk : allPcIndep hvOk = true := rfl
private theorem hvMemOk   : hvSymOk.res.st.mem = [] := rfl
private theorem hvPresOk  : regFilePreserved [.x10] hvSymOk.res.st.regs = true := rfl

private def hvFail : List (BitVec 32) := sliceCode CODE_ht_verify 255 1
shrincs_block hvSymFail := symRun {} hvFail 0x1000#64 4
private theorem hvIndepFail : allPcIndep hvFail = true := rfl
private theorem hvMemFail   : hvSymFail.res.st.mem = [] := rfl
private theorem hvPresFail  : regFilePreserved [.x10] hvSymFail.res.st.regs = true := rfl

private def hvRestore : List (BitVec 32) := sliceCode CODE_ht_verify 256 14
shrincs_block hvSymRestore := symRun {} hvRestore 0x1000#64 20
private theorem hvIndepRestore : allPcIndep hvRestore = true := rfl
private theorem hvMemRestore   : hvSymRestore.res.st.mem = [] := rfl
private theorem hvPresRestore  :
    regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
      hvSymRestore.res.st.regs = true := rfl

/-! ### Prologue (`[0..20]`) & Epilogue (`[253..270]`) Helpers -/

private def SavedSlots (s u : MachineState) (sp' : Word) : Prop :=
  u.getMem sp' = s.getReg .x1 ∧ u.getMem (sp' + 8#64) = s.getReg .x8 ∧
  u.getMem (sp' + 16#64) = s.getReg .x9 ∧ u.getMem (sp' + 24#64) = s.getReg .x18 ∧
  u.getMem (sp' + 32#64) = s.getReg .x19 ∧ u.getMem (sp' + 40#64) = s.getReg .x20 ∧
  u.getMem (sp' + 48#64) = s.getReg .x21 ∧ u.getMem (sp' + 56#64) = s.getReg .x22 ∧
  u.getMem (sp' + 64#64) = s.getReg .x23 ∧ u.getMem (sp' + 72#64) = s.getReg .x24 ∧
  u.getMem (sp' + 80#64) = s.getReg .x25 ∧ u.getMem (sp' + 88#64) = s.getReg .x26 ∧
  u.getMem (sp' + 96#64) = s.getReg .x27

private theorem savedSlots_of_memEqOutside {ranges : List (Nat × Nat)} {s u v : MachineState} {sp : Word}
    (hspLo : 0x50000 + 160 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (hsav : SavedSlots s u (BitVec.ofNat 64 (sp.toNat - 160)))
    (hm : MemEqOutside ranges u v)
    (hout : ∀ r ∈ ranges, r.2 ≤ sp.toNat - 160 ∨ sp.toNat - 56 ≤ r.1) :
    SavedSlots s v (BitVec.ofNat 64 (sp.toNat - 160)) := by
  set sp' := BitVec.ofNat 64 (sp.toNat - 160)
  have hsp'_toNat : sp'.toNat = sp.toNat - 160 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hget : ∀ k < 13, v.getMem (sp' + BitVec.ofNat 64 (8 * k)) = u.getMem (sp' + BitVec.ofNat 64 (8 * k)) := fun k hk => by
    have htn : (sp' + BitVec.ofNat 64 (8 * k)).toNat = sp.toNat - 160 + 8 * k := by
      rw [BitVec.toNat_add, hsp'_toNat, bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
    exact hm _ fun r hr => by rw [htn]; rcases hout r hr with h | h <;> omega
  refine ⟨(show v.getMem sp' = u.getMem sp' by simpa using hget 0 (by decide)).trans hsav.1,
    (hget 1 (by decide)).trans hsav.2.1, (hget 2 (by decide)).trans hsav.2.2.1,
    (hget 3 (by decide)).trans hsav.2.2.2.1, (hget 4 (by decide)).trans hsav.2.2.2.2.1,
    (hget 5 (by decide)).trans hsav.2.2.2.2.2.1, (hget 6 (by decide)).trans hsav.2.2.2.2.2.2.1,
    (hget 7 (by decide)).trans hsav.2.2.2.2.2.2.2.1, (hget 8 (by decide)).trans hsav.2.2.2.2.2.2.2.2.1,
    (hget 9 (by decide)).trans hsav.2.2.2.2.2.2.2.2.2.1, (hget 10 (by decide)).trans hsav.2.2.2.2.2.2.2.2.2.2.1,
    (hget 11 (by decide)).trans hsav.2.2.2.2.2.2.2.2.2.2.2.1, (hget 12 (by decide)).trans hsav.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem hv_save_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 + 160 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (bgsL bgsR : Node) (s : MachineState) (hpc : s.pc = base) (hx2 : s.getReg .x2 = sp)
    (hx10 : s.getReg .x10 = nodeLo0 bgsL) (hx11 : s.getReg .x11 = nodeLo1 bgsL)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (hx13 : s.getReg .x13 = nodeLo0 bgsR) (hx14 : s.getReg .x14 = nodeLo1 bgsR)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    let sp' := BitVec.ofNat 64 (sp.toNat - 160)
    ∃ u : MachineState,
      Steps image s 21 21 u ∧
      u.pc = base + BitVec.ofNat 64 (4 * 21) ∧
      u.getReg .x2 = sp' ∧ u.getReg .x8 = 0#64 ∧
      RegsPreserved [.x2, .x8] s u ∧
      SavedSlots s u sp' ∧
      NodeAt u (sp' + 104#64) bgsL ∧ NodeAt u (sp' + 128#64) bgsR ∧
      MemEqOutside [(sp.toNat - 160, sp.toNat - 8)] s u := by
  intro sp'
  have hsp'_toNat : sp'.toNat = sp.toNat - 160 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hoff : ∀ k < 160, (sp' + BitVec.ofNat 64 k).toNat = sp.toNat - 160 + k := fun k hk => by
    rw [BitVec.toNat_add, hsp'_toNat, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp_neg : ∀ k < 13, sp + BitVec.ofNat 64 (2 ^ 64 - (160 - 8 * k)) = sp' + BitVec.ofNat 64 (8 * k) := fun k hk =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hoff (8 * k) (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hneg0  : sp + 18446744073709551456#64 = sp' := by simpa using hsp_neg 0 (by decide)
  have hneg1  : sp + 18446744073709551464#64 = sp' + 8#64  := hsp_neg 1 (by decide)
  have hneg2  : sp + 18446744073709551472#64 = sp' + 16#64 := hsp_neg 2 (by decide)
  have hneg3  : sp + 18446744073709551480#64 = sp' + 24#64 := hsp_neg 3 (by decide)
  have hneg4  : sp + 18446744073709551488#64 = sp' + 32#64 := hsp_neg 4 (by decide)
  have hneg5  : sp + 18446744073709551496#64 = sp' + 40#64 := hsp_neg 5 (by decide)
  have hneg6  : sp + 18446744073709551504#64 = sp' + 48#64 := hsp_neg 6 (by decide)
  have hneg7  : sp + 18446744073709551512#64 = sp' + 56#64 := hsp_neg 7 (by decide)
  have hneg8  : sp + 18446744073709551520#64 = sp' + 64#64 := hsp_neg 8 (by decide)
  have hneg9  : sp + 18446744073709551528#64 = sp' + 72#64 := hsp_neg 9 (by decide)
  have hneg10 : sp + 18446744073709551536#64 = sp' + 80#64 := hsp_neg 10 (by decide)
  have hneg11 : sp + 18446744073709551544#64 = sp' + 88#64 := hsp_neg 11 (by decide)
  have hneg12 : sp + 18446744073709551552#64 = sp' + 96#64 := hsp_neg 12 (by decide)
  have hval : ∀ k < 19, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hoff (8 * k) (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
      (by rw [hoff (8 * k) (by omega)]; omega)
  have hne : ∀ a b : Nat, a < 160 → b < 160 → a ≠ b → sp' + BitVec.ofNat 64 a ≠ sp' + BitVec.ofNat 64 b := by
    intro a b ha hb hab heq; have := congrArg BitVec.toNat heq; rw [hoff a ha, hoff b hb] at this; omega
  have hne0 : ∀ b : Nat, 0 < b → b < 160 → sp' ≠ sp' + BitVec.ofNat 64 b := fun b hb1 hb2 => by
    simpa using hne 0 b (by decide) hb2 (by omega)
  -- `[0..13]` hvSaveA
  have hsubA : CodeAt image base hvSaveA := by simpa [hvSaveA, sliceCode] using CodeAt.sub hcode 0 14 (by decide)
  have hstA := symRun_reloc hvSymSaveA hvIndepSaveA hsubA s hpc
    (by simp only [Result.obligs, hvSymSaveA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx2, hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
          show accessValid sp' 8 = true by simpa using hval 0 (by decide),
          hval 1 (by decide), hval 2 (by decide), hval 3 (by decide), hval 4 (by decide),
          hval 5 (by decide), hval 6 (by decide), hval 7 (by decide), hval 8 (by decide),
          hval 9 (by decide), hval 10 (by decide), hval 11 (by decide), hval 12 (by decide), and_self])
  set u1 := hvSymSaveA.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu1, SymState.toState_pc, hvSymSaveA.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hu1_2 : u1.getReg .x2 = sp' := by simp [hu1, hvSymSaveA.res, RegFile.get, E.eval, BinOp.eval, hx2, hneg0]
  have hregA : RegsPreserved [.x2] s u1 := SymState.regsPreserved hvPresSaveA s _
  have hmemA : MemEqOutside [(sp.toNat - 160, sp.toNat - 56)] s u1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
    simp only [hvSymSaveA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, BinOp.eval, hx2,
         hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12] at this
       try rw [hsp'_toNat] at this
       try rw [hoff _ (by decide)] at this
       omega)
  have hsav1 : SavedSlots s u1 sp' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne0 96 (by decide) (by decide), hne0 88 (by decide) (by decide), hne0 80 (by decide) (by decide),
        hne0 72 (by decide) (by decide), hne0 64 (by decide) (by decide), hne0 56 (by decide) (by decide),
        hne0 48 (by decide) (by decide), hne0 40 (by decide) (by decide), hne0 32 (by decide) (by decide),
        hne0 24 (by decide) (by decide), hne0 16 (by decide) (by decide), hne0 8 (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 8 96 (by decide) (by decide) (by decide), hne 8 88 (by decide) (by decide) (by decide),
        hne 8 80 (by decide) (by decide) (by decide), hne 8 72 (by decide) (by decide) (by decide),
        hne 8 64 (by decide) (by decide) (by decide), hne 8 56 (by decide) (by decide) (by decide),
        hne 8 48 (by decide) (by decide) (by decide), hne 8 40 (by decide) (by decide) (by decide),
        hne 8 32 (by decide) (by decide) (by decide), hne 8 24 (by decide) (by decide) (by decide),
        hne 8 16 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 16 96 (by decide) (by decide) (by decide), hne 16 88 (by decide) (by decide) (by decide),
        hne 16 80 (by decide) (by decide) (by decide), hne 16 72 (by decide) (by decide) (by decide),
        hne 16 64 (by decide) (by decide) (by decide), hne 16 56 (by decide) (by decide) (by decide),
        hne 16 48 (by decide) (by decide) (by decide), hne 16 40 (by decide) (by decide) (by decide),
        hne 16 32 (by decide) (by decide) (by decide), hne 16 24 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 24 96 (by decide) (by decide) (by decide), hne 24 88 (by decide) (by decide) (by decide),
        hne 24 80 (by decide) (by decide) (by decide), hne 24 72 (by decide) (by decide) (by decide),
        hne 24 64 (by decide) (by decide) (by decide), hne 24 56 (by decide) (by decide) (by decide),
        hne 24 48 (by decide) (by decide) (by decide), hne 24 40 (by decide) (by decide) (by decide),
        hne 24 32 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 32 96 (by decide) (by decide) (by decide), hne 32 88 (by decide) (by decide) (by decide),
        hne 32 80 (by decide) (by decide) (by decide), hne 32 72 (by decide) (by decide) (by decide),
        hne 32 64 (by decide) (by decide) (by decide), hne 32 56 (by decide) (by decide) (by decide),
        hne 32 48 (by decide) (by decide) (by decide), hne 32 40 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 40 96 (by decide) (by decide) (by decide), hne 40 88 (by decide) (by decide) (by decide),
        hne 40 80 (by decide) (by decide) (by decide), hne 40 72 (by decide) (by decide) (by decide),
        hne 40 64 (by decide) (by decide) (by decide), hne 40 56 (by decide) (by decide) (by decide),
        hne 40 48 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 48 96 (by decide) (by decide) (by decide), hne 48 88 (by decide) (by decide) (by decide),
        hne 48 80 (by decide) (by decide) (by decide), hne 48 72 (by decide) (by decide) (by decide),
        hne 48 64 (by decide) (by decide) (by decide), hne 48 56 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 56 96 (by decide) (by decide) (by decide), hne 56 88 (by decide) (by decide) (by decide),
        hne 56 80 (by decide) (by decide) (by decide), hne 56 72 (by decide) (by decide) (by decide),
        hne 56 64 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 64 96 (by decide) (by decide) (by decide), hne 64 88 (by decide) (by decide) (by decide),
        hne 64 80 (by decide) (by decide) (by decide), hne 64 72 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 72 96 (by decide) (by decide) (by decide), hne 72 88 (by decide) (by decide) (by decide),
        hne 72 80 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 80 96 (by decide) (by decide) (by decide), hne 80 88 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
        hne 88 96 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, hvSymSaveA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12, ↓reduceIte]
  -- `[14..20]` hvSaveB
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) hvSaveB := by
    simpa [hvSaveB, sliceCode] using CodeAt.sub hcode 14 7 (by decide)
  have hstB := symRun_reloc hvSymSaveB hvIndepSaveB hsubB u1 hu1pc
    (by simp only [Result.obligs, hvSymSaveB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_2, hval 13 (by decide), hval 14 (by decide), hval 15 (by decide),
          hval 16 (by decide), hval 17 (by decide), hval 18 (by decide), and_self])
  set u2 := hvSymSaveB.res.st.toState u1 _ with hu2
  have hregB : RegsPreserved [.x8] u1 u2 := SymState.regsPreserved hvPresSaveB u1 _
  have hmemB : MemEqOutside [(sp.toNat - 56, sp.toNat - 8)] u1 u2 := by
    apply SymState.memEqOutside u1 _
    intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
    simp only [hvSymSaveB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, BinOp.eval, hu1_2] at this
       rw [hoff _ (by decide)] at this; omega)
  refine ⟨u2, Steps.of_eq (hstA.trans hstB) (by simp [hvSymSaveA.res, hvSymSaveB.res])
      (by simp [hvSymSaveA.res, hvSymSaveB.res]),
    by simp only [hu2, SymState.toState_pc, hvSymSaveB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
    by rw [hregB .x2 (by decide), hu1_2],
    by simp [hu2, hvSymSaveB.res, RegFile.get, E.eval],
    (hregA.mono (by decide)).trans (hregB.mono (by decide)) (fun _ h => h) (fun _ h => h),
    savedSlots_of_memEqOutside hspLo hspHi hsav1 hmemB (by intro r hr; simp at hr; subst hr; omega),
    ⟨by simp only [hu2, SymState.toState_getMem, hvSymSaveB.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1_2,
          hregA .x10 (by decide), hx10,
          hne 104 144 (by decide) (by decide) (by decide), hne 104 136 (by decide) (by decide) (by decide),
          hne 104 128 (by decide) (by decide) (by decide), hne 104 120 (by decide) (by decide) (by decide),
          hne 104 112 (by decide) (by decide) (by decide), ↓reduceIte],
     by rw [show sp' + 104#64 + 8#64 = sp' + 112#64 by rw [BitVec.add_assoc]; rfl]
        simp only [hu2, SymState.toState_getMem, hvSymSaveB.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1_2,
          hregA .x11 (by decide), hx11,
          hne 112 144 (by decide) (by decide) (by decide), hne 112 136 (by decide) (by decide) (by decide),
          hne 112 128 (by decide) (by decide) (by decide), hne 112 120 (by decide) (by decide) (by decide), ↓reduceIte],
     by rw [show sp' + 104#64 + 16#64 = sp' + 120#64 by rw [BitVec.add_assoc]; rfl]
        simp only [hu2, SymState.toState_getMem, hvSymSaveB.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1_2,
          hregA .x12 (by decide), hx12,
          hne 120 144 (by decide) (by decide) (by decide), hne 120 136 (by decide) (by decide) (by decide),
          hne 120 128 (by decide) (by decide) (by decide), ↓reduceIte]⟩,
    ⟨by simp only [hu2, SymState.toState_getMem, hvSymSaveB.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1_2,
          hregA .x13 (by decide), hx13,
          hne 128 144 (by decide) (by decide) (by decide), hne 128 136 (by decide) (by decide) (by decide), ↓reduceIte],
     by rw [show sp' + 128#64 + 8#64 = sp' + 136#64 by rw [BitVec.add_assoc]; rfl]
        simp only [hu2, SymState.toState_getMem, hvSymSaveB.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1_2,
          hregA .x14 (by decide), hx14, hne 136 144 (by decide) (by decide) (by decide), ↓reduceIte],
     by rw [show sp' + 128#64 + 16#64 = sp' + 144#64 by rw [BitVec.add_assoc]; rfl]
        simp only [hu2, SymState.toState_getMem, hvSymSaveB.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1_2,
          hregA .x15 (by decide), hx15, ↓reduceIte]⟩,
    fun a ha => by
      rw [hmemB a (by intro r hr; simp at hr; subst hr; rcases ha _ List.mem_cons_self with h | h <;> omega),
          hmemA a (by intro r hr; simp at hr; subst hr; rcases ha _ List.mem_cons_self with h | h <;> omega)]⟩

private theorem hv_epilogue_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 + 160 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s u : MachineState) (ok : Bool)
    (hx2s : s.getReg .x2 = sp)
    (hx2u : u.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 160))
    (hsav : SavedSlots s u (BitVec.ofNat 64 (sp.toNat - 160)))
    (hregPre : RegsPreserved (.x2 :: hvLayerClob) s u)
    (hpc : u.pc = if ok then base + BitVec.ofNat 64 (4 * 253) else base + BitVec.ofNat 64 (4 * 255)) :
    ∃ t : MachineState, ∃ st : Nat,
      st ≤ 17 ∧ Steps image u st st t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if ok then 1#64 else 0#64) ∧
      RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = u.getMem a) := by
  set sp' := BitVec.ofNat 64 (sp.toNat - 160)
  have hsp'_toNat : sp'.toNat = sp.toNat - 160 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hoff : ∀ k < 104, (sp' + BitVec.ofNat 64 k).toNat = sp.toNat - 160 + k := fun k hk => by
    rw [BitVec.toNat_add, hsp'_toNat, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hval : ∀ k < 13, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hoff (8 * k) (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
      (by rw [hoff (8 * k) (by omega)]; omega)
  have hsetA0 : ∃ u1 : MachineState, ∃ st0 : Nat, st0 ≤ 2 ∧ Steps image u st0 st0 u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 256) ∧
      u1.getReg .x10 = (if ok then 1#64 else 0#64) ∧
      RegsPreserved [.x10] u u1 ∧ (∀ a, u1.getMem a = u.getMem a) := by
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpc ⊢
      have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 255)) hvFail := by
        simpa [hvFail, sliceCode] using CodeAt.sub hcode 255 1 (by decide)
      have hstF := symRun_reloc hvSymFail hvIndepFail hsubF u hpc (by simp [Result.obligs, hvSymFail.res, Oblig.all])
      set u1 := hvSymFail.res.st.toState u _ with hu1
      exact ⟨u1, 1, by decide, Steps.of_eq hstF (by simp [hvSymFail.res]) (by simp [hvSymFail.res]),
        by simp only [hu1, SymState.toState_pc, hvSymFail.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu1, hvSymFail.res, RegFile.get, E.eval],
        SymState.regsPreserved hvPresFail u _, SymState.memEq_of_nil hvMemFail u _⟩
    · simp only [↓reduceIte] at hpc ⊢
      have hsubO : CodeAt image (base + BitVec.ofNat 64 (4 * 253)) hvOk := by
        simpa [hvOk, sliceCode] using CodeAt.sub hcode 253 2 (by decide)
      have hstO := symRun_reloc hvSymOk hvIndepOk hsubO u hpc (by simp [Result.obligs, hvSymOk.res, Oblig.all])
      set u1 := hvSymOk.res.st.toState u _ with hu1
      exact ⟨u1, 2, le_rfl, Steps.of_eq hstO (by simp [hvSymOk.res]) (by simp [hvSymOk.res]),
        by simp only [hu1, SymState.toState_pc, hvSymOk.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu1, hvSymOk.res, RegFile.get, E.eval],
        SymState.regsPreserved hvPresOk u _, SymState.memEq_of_nil hvMemOk u _⟩
  obtain ⟨u1, st0, hst0_le, hst0, hu1pc, hu1_10, hreg0, hmem0⟩ := hsetA0
  have hu1_2 : u1.getReg .x2 = sp' := by rw [hreg0 .x2 (by decide), hx2u]
  have hsubRes : CodeAt image (base + BitVec.ofNat 64 (4 * 256)) hvRestore := by
    simpa [hvRestore, sliceCode] using CodeAt.sub hcode 256 14 (by decide)
  have hstRes := symRun_reloc hvSymRestore hvIndepRestore hsubRes u1 hu1pc
    (by simp only [Result.obligs, hvSymRestore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_2, BitVec.add_zero, show accessValid sp' 8 = true by simpa using hval 0 (by decide),
          hval 1 (by decide), hval 2 (by decide), hval 3 (by decide), hval 4 (by decide),
          hval 5 (by decide), hval 6 (by decide), hval 7 (by decide), hval 8 (by decide),
          hval 9 (by decide), hval 10 (by decide), hval 11 (by decide), hval 12 (by decide), and_self])
  set u2 := hvSymRestore.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 270) := by
    simp only [hu2, SymState.toState_pc, hvSymRestore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 270 hv_insn_270 u2 hu2pc
  set t := u2.setPC (u2.getReg .x1 &&& ~~~1#64) with ht
  have hregRes : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u1 u2 :=
    SymState.regsPreserved hvPresRestore u1 _
  have hu2_ra : u2.getReg .x1 = s.getReg .x1 := by
    simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval,
      hu1_2, BitVec.add_zero, hmem0]; exact hsav.1
  refine ⟨t, st0 + 15, by omega,
    Steps.of_eq (hst0.trans (hstRes.trans hret)) (by simp [hvSymRestore.res]) (by simp [hvSymRestore.res]),
    by rw [ht, hu2_ra]; rfl,
    by rw [ht, MachineState.getReg_setPC, hregRes .x10 (by decide), hu1_10],
    ?_,
    fun a => by rw [ht, MachineState.getMem_setPC, SymState.memEq_of_nil hvMemRestore, hmem0]⟩
  intro r hr; rw [ht, MachineState.getReg_setPC]
  by_cases hr2 : r = .x2
  · subst hr2; simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu1_2]
    rw [hx2s]; exact bv_sub_add_cancel_nat (by omega)
  · by_cases hrs : r ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
      rcases hrs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.2.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, hvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu1_2, hmem0]; exact hsav.2.2.2.2.2.2.2.2.2.2.2.2
    · have hnotR : r ∉ ([.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg) := by
        intro h; simp at h; rcases h with rfl | rfl | h
        · exact hr (by decide)
        · exact hr2 rfl
        · exact hrs (by simp [h])
      have hnotL : r ∉ (.x2 :: hvLayerClob) := by
        intro h; simp [hvLayerClob] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hr2 rfl | exact hr (by decide) | exact hrs (by decide)
      rw [hregRes r hnotR, hreg0 r (by intro h; simp at h; subst h; exact hr (by decide)), hregPre r hnotL]

/-! ### Top-Level `htVerify_spec` (`CODE_ht_verify` @ `0x2474`, 271 insns) -/

/-- Full lockstep specification of `CODE_ht_verify` (`0x2474`, 271 insns) + `CODE_vf_hv_l3_pk_check` (`0x2fe4`, 58 insns). -/
theorem htVerify_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hdm144 : CodeAt image (base - 0x119c#64) CODE_divmod_144_nhtx)
    (hdm128 : CodeAt image ((base - 0xc88#64) - 0x4b0#64) CODE_divmod_128_64)
    (huwm : CodeAt image (base - 0xc88#64) CODE_unrank_wots_mitm)
    (hsplit : CodeAt image ((base - 0xc88#64) + 0x1234#64) CODE_wots_mitm_split_c2)
    (hleft  : CodeAt image ((base - 0xc88#64) + 0x13fc#64) CODE_wots_unrank_left_c2)
    (hright : CodeAt image ((base - 0xc88#64) + 0x14c8#64) CODE_wots_unrank_right_c2)
    (hs1    : CodeAt image ((base - 0xc88#64) + 0x1598#64) CODE_wots_s1_idxs)
    (hslot  : CodeAt image (base + 0x978#64) CODE_ht_vf_slot_c2_VF)
    (hl3    : CodeAt image (base + 0xb70#64) CODE_vf_hv_l3_pk_check)
    (hrc : CodeAt image (base - 0x1250#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0x12a0#64) CODE_hash_merge_m)
    (hhnm : HvRepCode image base)
    (hbase4 : base.toNat % 4 = 0)
    (pk : PublicKey) (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig) (authTop bgsL bgsR : Node)
    (s : MachineState) (hro : RodataAt s) (hck : CkptAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
    (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hpk0 : s.getMem 0x20#64 = pk.extractLsb' 0 64)
    (hpk8 : s.getMem 0x28#64 = pk.extractLsb' 64 64)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 397)
    (hdpB : Dp0InMem s ADDR_DP0_B 10 65 520)
    (hpc : s.pc = base)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 + 160 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ CKPT_LO)
    (hx10 : s.getReg .x10 = nodeLo0 bgsL) (hx11 : s.getReg .x11 = nodeLo1 bgsL)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (hx13 : s.getReg .x13 = nodeLo0 bgsR) (hx14 : s.getReg .x14 = nodeLo1 bgsR)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    let sp := s.getReg .x2
    SimRun image s (htVerifyIdealM pk gd p authTop bgsL bgsR) 99200
      (fun t ok c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1320), (0x1360, 0x1380), (0x1600, 0x1780),
                      (sp.toNat - 272, sp.toNat)] s t ∧
        c.steps ≤ 99200 ∧ c.cycles ≤ 368500 ∧
        t.getReg .x10 = (if ok then 1#64 else 0#64)) := by
  intro sp
  change sp.toNat % 8 = 0 at hsp8
  change 0x50000 + 160 ≤ sp.toNat at hspLo
  change sp.toNat ≤ CKPT_LO at hspHi
  have hspRo : sp.toNat ≤ RODATA_LO := by unfold CKPT_LO at hspHi; unfold RODATA_LO; omega
  set sp' := BitVec.ofNat 64 (sp.toNat - 160)
  have hsp'_toNat : sp'.toNat = sp.toNat - 160 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspRo; omega)
  have hsp'8 : sp'.toNat % 8 = 0 := by rw [hsp'_toNat]; omega
  have hsp'Lo : 0x50000 ≤ sp'.toNat := by rw [hsp'_toNat]; omega
  have hsp'Hi : sp'.toNat + 160 ≤ CKPT_LO := by rw [hsp'_toNat]; unfold CKPT_LO at hspHi ⊢; omega
  -- Helper to lift all invariants across any `MemEqOutside` into the 5-range footprint
  let foot : List (Nat × Nat) :=
    [(0x1000, 0x1060), (0x1260, 0x1320), (0x1360, 0x1380), (0x1600, 0x1780), (sp.toNat - 272, sp.toNat)]
  have hliftInv : ∀ u : MachineState, MemEqOutside foot s u →
      RodataAt u ∧ CkptAt u ∧ SigInMem u p ∧ DigestInMem u gd carryMsg ∧ NodeAt u ADDR_AUTH_TOP authTop ∧
      Dp0InMem u ADDR_DP0_A 11 43 397 ∧ Dp0InMem u ADDR_DP0_B 10 65 520 ∧
      u.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ u.getMem 0x28#64 = pk.extractLsb' 64 64 := fun u hm =>
    ⟨hro.of_memEqOutside hm (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> unfold RODATA_LO at hspRo ⊢ <;> omega),
     hck.of_memEqOutside hm (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> unfold CKPT_LO at hspHi ⊢ <;> omega),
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
     (hm 0x20#64 (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (change (32 : Nat) < _ ∨ _ ≤ 32; omega))).trans hpk0,
     (hm 0x28#64 (by intro r hr; simp [foot] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (change (40 : Nat) < _ ∨ _ ≤ 40; omega))).trans hpk8⟩
  have hlayerFoot : ∀ u v : MachineState, MemEqOutside foot s u →
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1320), (0x1360, 0x1380), (0x1600, 0x1780),
                    (sp'.toNat - 112, sp'.toNat), (sp'.toNat + 104, sp'.toNat + 152)] u v →
      MemEqOutside foot s v := fun u v hmu hmv a ha => by
    rw [hmv a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ha (0x1000, 0x1060) (by simp [foot])
                  · exact ha (0x1260, 0x1320) (by simp [foot])
                  · exact ha (0x1360, 0x1380) (by simp [foot])
                  · exact ha (0x1600, 0x1780) (by simp [foot])
                  · rw [hsp'_toNat]; rcases ha (sp.toNat - 272, sp.toNat) (by simp [foot]) with h | h <;> omega
                  · rw [hsp'_toNat]; rcases ha (sp.toNat - 272, sp.toNat) (by simp [foot]) with h | h <;> omega),
        hmu a ha]
  have hlayerSav : ∀ u v : MachineState, SavedSlots s u sp' →
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1320), (0x1360, 0x1380), (0x1600, 0x1780),
                    (sp'.toNat - 112, sp'.toNat), (sp'.toNat + 104, sp'.toNat + 152)] u v →
      SavedSlots s v sp' := fun u v hsav hmv =>
    savedSlots_of_memEqOutside hspLo hspRo hsav hmv (by
      intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (try rw [hsp'_toNat]) <;> omega)
  -- Helper to close any failure branch (`pc = [255]` → `pure false`)
  have hfinishFail : ∀ (u : MachineState) (Pcost : ExecCost → Prop) (remK : Nat),
      17 ≤ remK → (∀ c₂ : ExecCost, c₂.steps ≤ 17 → c₂.cycles ≤ 17 → Pcost c₂) →
      u.pc = base + BitVec.ofNat 64 (4 * 255) → u.getReg .x2 = sp' →
      SavedSlots s u sp' → RegsPreserved (.x2 :: hvLayerClob) s u → MemEqOutside foot s u →
      SimRun image u (pure false) remK (fun t ok c₂ =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside foot s t ∧
        Pcost c₂ ∧ t.getReg .x10 = (if ok then 1#64 else 0#64)) := by
    intro u Pcost remK hremK hPc hupc hu2 hsav hregPre hmemU
    obtain ⟨t, stE, hstE_le, hstE, htpc, ht10, hregE, hmemE⟩ :=
      hv_epilogue_spec hcode hsp8 hspLo hspRo s u false rfl hu2 hsav hregPre (by simpa using hupc)
    refine (SimRun.of_steps_val false hstE).conseq (by omega) ?_
    rintro t' r' c2 ⟨rfl, rfl, rfl⟩ _
    exact ⟨htpc, hregE, fun a ha => by rw [hmemE, hmemU a ha], hPc _ hstE_le hstE_le, ht10⟩
  -- `[0..20]` save prologue
  obtain ⟨u0, hstSave, hu0pc, hu0_2, hu0_8, hregSave, hsav0, hL0, hR0, hmemSave⟩ :=
    hv_save_spec hcode hsp8 hspLo hspRo bgsL bgsR s hpc rfl hx10 hx11 hx12 hx13 hx14 hx15
  have hmem0 : MemEqOutside foot s u0 := fun a ha =>
    hmemSave a (by intro r hr; simp at hr; subst hr; rcases ha (sp.toNat - 272, sp.toNat) (by simp [foot]) with h | h <;> omega)
  have hreg0 : RegsPreserved (.x2 :: hvLayerClob) s u0 := hregSave.mono (by decide)
  obtain ⟨hro0, hck0, hsig0, hd0, _, hdpA0, hdpB0, _, _⟩ := hliftInv u0 hmem0
  -- Layer 0
  have hly0 := hv_layer_spec hcode hdm144 hdm128 huwm hsplit hleft hright hs1 hslot hrc hhmm hhnm
    hbase4 hsp'8 hsp'Lo hsp'Hi
    gd carryMsg p authTop 0 (by decide) bgsL bgsR u0 hro0 hck0 hsig0 hd0 hdpA0 hdpB0 hL0 hR0 hu0pc hu0_2 hu0_8
  unfold htVerifyIdealM
  refine SimRun.bind_to (SimRun.steps_then hstSave hly0) (k2 := 76179) (fun u1 res0 c0 hP0 _ => by
    obtain ⟨c0', ⟨hregL0, hmemL0, hstL0, hcycL0, hres0⟩, _, hc0_eq⟩ := hP0
    simp only [Nat.reduceEqDiff, ↓reduceIte] at hstL0 hcycL0
    have hmem1 : MemEqOutside foot s u1 := hlayerFoot u0 u1 hmem0 hmemL0
    have hsav1 : SavedSlots s u1 sp' := hlayerSav u0 u1 hsav0 hmemL0
    have hreg1 : RegsPreserved (.x2 :: hvLayerClob) s u1 :=
      hreg0.trans (hregL0.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu1_2 : u1.getReg .x2 = sp' := by rw [hregL0 .x2 (by decide), hu0_2]
    rcases res0 with _ | ⟨⟨l0, r0⟩, _⟩
    · exact (hfinishFail u1 (fun c => (c0.add c).steps ≤ 99200 ∧ (c0.add c).cycles ≤ 368500) 76179 (by decide)
        (fun c h1 h2 => ⟨by simp [hc0_eq, ExecCost.add]; omega, by simp [hc0_eq, ExecCost.add]; omega⟩)
        hres0 hu1_2 hsav1 hreg1 hmem1).conseq le_rfl (by rintro t r c ⟨a, b, d, ⟨e, f⟩, g⟩ _; exact ⟨a, b, d, e, f, g⟩)
    · obtain ⟨hu1pc, hlt0, _⟩ := hres0
      obtain ⟨hu1_8, hL1, hR1⟩ := hlt0 (by decide)
      obtain ⟨hro1, hck1, hsig1, hd1, _, hdpA1, hdpB1, _, _⟩ := hliftInv u1 hmem1
      -- Layer 1
      have hly1 := hv_layer_spec hcode hdm144 hdm128 huwm hsplit hleft hright hs1 hslot hrc hhmm hhnm
        hbase4 hsp'8 hsp'Lo hsp'Hi
        gd carryMsg p authTop 1 (by decide) l0 r0 u1 hro1 hck1 hsig1 hd1 hdpA1 hdpB1 hL1 hR1 hu1pc hu1_2 hu1_8
      refine SimRun.bind_to hly1 (k2 := 53179) (fun u2 res1 c1 hP1 _ => by
        obtain ⟨hregL1, hmemL1, hstL1, hcycL1, hres1⟩ := hP1
        simp only [Nat.reduceEqDiff, ↓reduceIte] at hstL1 hcycL1
        have hmem2 : MemEqOutside foot s u2 := hlayerFoot u1 u2 hmem1 hmemL1
        have hsav2 : SavedSlots s u2 sp' := hlayerSav u1 u2 hsav1 hmemL1
        have hreg2 : RegsPreserved (.x2 :: hvLayerClob) s u2 :=
          hreg1.trans (hregL1.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hu2_2 : u2.getReg .x2 = sp' := by rw [hregL1 .x2 (by decide), hu1_2]
        rcases res1 with _ | ⟨⟨l1, r1⟩, _⟩
        · exact (hfinishFail u2 (fun c => (c0.add (c1.add c)).steps ≤ 99200 ∧ (c0.add (c1.add c)).cycles ≤ 368500) 53179 (by decide)
            (fun c h1 h2 => ⟨by simp [hc0_eq, ExecCost.add]; omega, by simp [hc0_eq, ExecCost.add]; omega⟩)
            hres1 hu2_2 hsav2 hreg2 hmem2).conseq le_rfl (by rintro t r c ⟨a, b, d, ⟨e, f⟩, g⟩ _; exact ⟨a, b, d, e, f, g⟩)
        · obtain ⟨hu2pc, hlt1, _⟩ := hres1
          obtain ⟨hu2_8, hL2, hR2⟩ := hlt1 (by decide)
          obtain ⟨hro2, hck2, hsig2, hd2, _, hdpA2, hdpB2, _, _⟩ := hliftInv u2 hmem2
          -- Layer 2
          have hly2 := hv_layer_spec hcode hdm144 hdm128 huwm hsplit hleft hright hs1 hslot hrc hhmm hhnm
            hbase4 hsp'8 hsp'Lo hsp'Hi
            gd carryMsg p authTop 2 (by decide) l1 r1 u2 hro2 hck2 hsig2 hd2 hdpA2 hdpB2 hL2 hR2 hu2pc hu2_2 hu2_8
          refine SimRun.bind_to hly2 (k2 := 23179) (fun u3 res2 c2 hP2 _ => by
            obtain ⟨hregL2, hmemL2, hstL2, hcycL2, hres2⟩ := hP2
            simp only [↓reduceIte] at hstL2 hcycL2
            have hmem3 : MemEqOutside foot s u3 := hlayerFoot u2 u3 hmem2 hmemL2
            have hsav3 : SavedSlots s u3 sp' := hlayerSav u2 u3 hsav2 hmemL2
            have hreg3 : RegsPreserved (.x2 :: hvLayerClob) s u3 :=
              hreg2.trans (hregL2.mono (by decide)) (fun _ h => h) (fun _ h => h)
            have hu3_2 : u3.getReg .x2 = sp' := by rw [hregL2 .x2 (by decide), hu2_2]
            rcases res2 with _ | ⟨⟨l2, r2⟩, _⟩
            · exact (hfinishFail u3 (fun c => (c0.add (c1.add (c2.add c))).steps ≤ 99200 ∧ (c0.add (c1.add (c2.add c))).cycles ≤ 368500) 23179 (by decide)
                (fun c h1 h2 => ⟨by simp [hc0_eq, ExecCost.add]; omega, by simp [hc0_eq, ExecCost.add]; omega⟩)
                hres2 hu3_2 hsav3 hreg3 hmem3).conseq le_rfl (by rintro t r c ⟨a, b, d, ⟨e, f⟩, g⟩ _; exact ⟨a, b, d, e, f, g⟩)
            · obtain ⟨hu3pc, hlt2, _⟩ := hres2
              obtain ⟨hu3_8, hL3, hR3⟩ := hlt2 (by decide)
              obtain ⟨hro3, hck3, hsig3, hd3, _, hdpA3, hdpB3, _, _⟩ := hliftInv u3 hmem3
              -- Layer 3
              have hly3 := hv_layer_spec hcode hdm144 hdm128 huwm hsplit hleft hright hs1 hslot hrc hhmm hhnm
                hbase4 hsp'8 hsp'Lo hsp'Hi
                gd carryMsg p authTop 3 (by decide) l2 r2 u3 hro3 hck3 hsig3 hd3 hdpA3 hdpB3 hL3 hR3 hu3pc hu3_2 hu3_8
              refine SimRun.bind_to hly3 (k2 := 179) (fun u4 res3 c3 hP3 _ => by
                obtain ⟨hregL3, hmemL3, hstL3, hcycL3, hres3⟩ := hP3
                simp only [Nat.reduceEqDiff, ↓reduceIte] at hstL3 hcycL3
                have hmem4 : MemEqOutside foot s u4 := hlayerFoot u3 u4 hmem3 hmemL3
                have hsav4 : SavedSlots s u4 sp' := hlayerSav u3 u4 hsav3 hmemL3
                have hreg4 : RegsPreserved (.x2 :: hvLayerClob) s u4 :=
                  hreg3.trans (hregL3.mono (by decide)) (fun _ h => h) (fun _ h => h)
                have hu4_2 : u4.getReg .x2 = sp' := by rw [hregL3 .x2 (by decide), hu3_2]
                rcases res3 with _ | ⟨⟨curH, aTop⟩, _⟩
                · exact (hfinishFail u4 (fun c => (c0.add (c1.add (c2.add (c3.add c)))).steps ≤ 99200 ∧ (c0.add (c1.add (c2.add (c3.add c)))).cycles ≤ 368500) 179 (by decide)
                    (fun c h1 h2 => ⟨by simp [hc0_eq, ExecCost.add]; omega, by simp [hc0_eq, ExecCost.add]; omega⟩)
                    hres3 hu4_2 hsav4 hreg4 hmem4).conseq le_rfl (by rintro t r c ⟨a, b, d, ⟨e, f⟩, g⟩ _; exact ⟨a, b, d, e, f, g⟩)
                · obtain ⟨hu4pc, _, heq3⟩ := hres3
                  obtain ⟨haTop_eq, hu4_20, hu4_21, hu4_22, hu4_25⟩ := heq3 rfl
                  dsimp only at haTop_eq hu4_20 hu4_21 hu4_22
                  subst haTop_eq
                  obtain ⟨_, _, _, _, haT4, _, _, hpk4_0, hpk4_8⟩ := hliftInv u4 hmem4
                  have hlf3 : gd.lf3.val < 512 := lt_trans gd.lf3.isLt (by decide)
                  have hl3Sim := hv_l3_pk_check_spec hl3 hhmm pk gd.lf3.val hlf3 curH aTop u4
                    haT4 hpk4_0 hpk4_8 (by simpa using hu4pc) hu4_20 hu4_21 hu4_22 hu4_25
                  dsimp only at hl3Sim
                  let l3Comp := (do
                    let raw0 ← htNodeHashM 3 0 0 8
                      (if gd.lf3.val / 256 % 2 = 0 then curH else aTop) (if gd.lf3.val / 256 % 2 = 0 then aTop else curH)
                    let raw1 ← htNodeHashM 3 0 0 8
                      (if gd.lf3.val / 256 % 2 = 0 then curH else aTop ||| 1#129)
                      (if gd.lf3.val / 256 % 2 = 0 then aTop ||| 1#129 else curH)
                    pure (pkRootOf raw0 == pk || pkRootOf raw1 == pk))
                  suffices h : SimRun image u4 (l3Comp >>= pure) 179 _ by
                    rwa [bind_pure] at h
                  refine SimRun.bind_to hl3Sim (k2 := 79) (fun u5 ok c4 hP4 _ => by
                    obtain ⟨hu5pc, hregPk, hmemPk, hstPk, hcycPk, _, _⟩ := hP4
                    have hmem5 : MemEqOutside foot s u5 := fun a ha => by
                      rw [hmemPk a (by intro r hr; simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp [foot])),
                          hmem4 a ha]
                    have hsav5 : SavedSlots s u5 sp' :=
                      savedSlots_of_memEqOutside hspLo hspRo hsav4 hmemPk (by intro r hr; simp at hr; subst hr; omega)
                    have hreg5 : RegsPreserved (.x2 :: hvLayerClob) s u5 :=
                      hreg4.trans (hregPk.mono (by decide)) (fun _ h => h) (fun _ h => h)
                    have hu5_2 : u5.getReg .x2 = sp' := by rw [hregPk .x2 (by decide), hu4_2]
                    obtain ⟨t, stE, hstE_le, hstE, htpc, ht10, hregE, hmemE⟩ :=
                      hv_epilogue_spec hcode hsp8 hspLo hspRo s u5 ok rfl hu5_2 hsav5 hreg5 hu5pc
                    refine (SimRun.of_steps_val ok hstE).conseq (by omega) ?_
                    rintro t' ok' c5 ⟨rfl, rfl, rfl⟩ _
                    refine ⟨htpc, hregE, fun a ha => by rw [hmemE, hmem5 a ha], ?_, ?_, ht10⟩
                    · simp only [hc0_eq, ExecCost.add, ExecCost.zero]; omega
                    · simp only [hc0_eq, ExecCost.add, ExecCost.zero, ORACLE_QUERY_RISCV_CYCLES] at hcycPk ⊢; omega)
                    (by decide))
                (by decide))
            (by decide))
        (by decide))
    (by decide)

end ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof
