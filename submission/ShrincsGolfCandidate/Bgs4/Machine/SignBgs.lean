import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwner
import ShrincsGolfCandidate.Bgs4.Machine.BgsMerkleReduce

/-!
# `S = 2,883 B` signer: the BGS-CC forest phase of `_start` (`SignBgs.lean`)

`signCode[96..154)` (`0x1180..0x1268`): the layer loop `sign_bgs_layer` (`s0 = 8 .. 0`: unrank the layer's
codeword, extract the open owner / target leaf via the `9L5` butterfly decoder) around the owner loop
`sign_bgs_tau` (`gp = 0 .. s8 - 1`: `bgs_build_owner`, store `merkleNodeOf root` at `s5 + 32 gp`),
alternating the root arrays `RCUR` (`0x7000`) / `RNEXT` (`0x6000`).

- `tau_loop`: `sign_bgs_tau` against `Scheme.bgsBuildLayerOwnersM`;
- `layer_body` / `layer_loop`: `sign_bgs_layer` against `Scheme.bgsSignLayersM`;
- `fts_spec`: `sign_bgs_layer` + `BgsMerkleReduce` against `Scheme.bgsSignFtsM`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignBgs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.SignMemo
open ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
  (SkSeedAt CCapAt RootArrayAt ownerSlot ownerNarr bgsBuildOwnerMem bgsBuildOwnerScratchMem bgsBuildOwnerClob
    bgsBuildOwnerMaxSteps bgsBuildOwnerMaxCycles narrAt_keep)
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. Blocks (`signCode[96..154)`) -/

shrincs_block fSymAddr := symRun {} (sb 129 4) 0x1000#64 8
shrincs_block fSymBr := symRun {} (sb 135 1) 0x1000#64 4
shrincs_block fSymChk1 := symRun {} (sb 136 2) 0x1000#64 6
shrincs_block fSymGe2 := symRun {} (sb 138 12) 0x1000#64 16
shrincs_block fSymL1 := symRun {} (sb 150 7) 0x1000#64 12
shrincs_block fSymTop := symRun {} (sb 157 2) 0x1000#64 6
shrincs_block fSymLf := symRun {} (sb 159 6) 0x1000#64 10
shrincs_block fSymTau := symRun {} (sb 165 4) 0x1000#64 8
shrincs_block fSymMv := symRun {} (sb 169 1) 0x1000#64 4
shrincs_block fSymPost := symRun {} (sb 171 7) 0x1000#64 12
shrincs_block fSymSwap := symRun {} (sb 178 3) 0x1000#64 6
shrincs_block fSymNxt := symRun {} (sb 181 2) 0x1000#64 6
shrincs_block fSymCur := symRun {} (sb 183 1) 0x1000#64 4
shrincs_block fSymNext := symRun {} (sb 184 3) 0x1000#64 8

theorem fIndepAddr : allPcIndep (sb 129 4) = true := rfl
theorem fIndepBr : allPcIndep (sb 135 1) = true := rfl
theorem fIndepChk1 : allPcIndep (sb 136 2) = true := rfl
theorem fIndepGe2 : allPcIndep (sb 138 12) = true := rfl
theorem fIndepL1 : allPcIndep (sb 150 7) = true := rfl
theorem fIndepTop : allPcIndep (sb 157 2) = true := rfl
theorem fIndepLf : allPcIndep (sb 159 6) = true := rfl
theorem fIndepTau : allPcIndep (sb 165 4) = true := rfl
theorem fIndepMv : allPcIndep (sb 169 1) = true := rfl
theorem fIndepPost : allPcIndep (sb 171 7) = true := rfl
theorem fIndepSwap : allPcIndep (sb 178 3) = true := rfl
theorem fIndepNxt : allPcIndep (sb 181 2) = true := rfl
theorem fIndepCur : allPcIndep (sb 183 1) = true := rfl
theorem fIndepNext : allPcIndep (sb 184 3) = true := rfl

theorem fPresAddr : regFilePreserved [.x5, .x6] fSymAddr.res.st.regs = true := rfl
theorem fPresBr : regFilePreserved [] fSymBr.res.st.regs = true := rfl
theorem fPresChk1 : regFilePreserved [.x5] fSymChk1.res.st.regs = true := rfl
theorem fPresGe2 : regFilePreserved [.x5, .x6, .x7, .x22, .x24] fSymGe2.res.st.regs = true := rfl
theorem fPresL1 : regFilePreserved [.x5, .x6, .x22, .x24] fSymL1.res.st.regs = true := rfl
theorem fPresTop : regFilePreserved [.x22, .x24] fSymTop.res.st.regs = true := rfl
theorem fPresLf : regFilePreserved [.x3, .x7, .x23] fSymLf.res.st.regs = true := rfl
theorem fPresTau : regFilePreserved [.x9, .x19] fSymTau.res.st.regs = true := rfl
theorem fPresMv : regFilePreserved [.x19] fSymMv.res.st.regs = true := rfl
theorem fPresPost : regFilePreserved [.x3, .x5] fSymPost.res.st.regs = true := rfl
theorem fPresSwap : regFilePreserved [.x5, .x18] fSymSwap.res.st.regs = true := rfl
theorem fPresNxt : regFilePreserved [.x21] fSymNxt.res.st.regs = true := rfl
theorem fPresCur : regFilePreserved [.x21] fSymCur.res.st.regs = true := rfl
theorem fPresNext : regFilePreserved [.x8, .x20] fSymNext.res.st.regs = true := rfl

theorem fMemNilAddr : fSymAddr.res.st.mem = [] := rfl
theorem fMemNilBr : fSymBr.res.st.mem = [] := rfl
theorem fMemNilChk1 : fSymChk1.res.st.mem = [] := rfl
theorem fMemNilGe2 : fSymGe2.res.st.mem = [] := rfl
theorem fMemNilL1 : fSymL1.res.st.mem = [] := rfl
theorem fMemNilTop : fSymTop.res.st.mem = [] := rfl
theorem fMemNilLf : fSymLf.res.st.mem = [] := rfl
theorem fMemNilTau : fSymTau.res.st.mem = [] := rfl
theorem fMemNilMv : fSymMv.res.st.mem = [] := rfl
theorem fMemNilSwap : fSymSwap.res.st.mem = [] := rfl
theorem fMemNilNxt : fSymNxt.res.st.mem = [] := rfl
theorem fMemNilCur : fSymCur.res.st.mem = [] := rfl
theorem fMemNilNext : fSymNext.res.st.mem = [] := rfl

theorem codeAt_fAddr : CodeAt signImage 0x1204#64 (sb 129 4) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fLhu : CodeAt signImage 0x1214#64 (sb 133 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fUnr : CodeAt signImage 0x1218#64 (sb 134 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fBr : CodeAt signImage 0x121c#64 (sb 135 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fChk1 : CodeAt signImage 0x1220#64 (sb 136 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fGe2 : CodeAt signImage 0x1228#64 (sb 138 12) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fL1 : CodeAt signImage 0x1258#64 (sb 150 7) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fTop : CodeAt signImage 0x1274#64 (sb 157 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fLf : CodeAt signImage 0x127c#64 (sb 159 6) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fTau : CodeAt signImage 0x1294#64 (sb 165 4) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fMv : CodeAt signImage 0x12a4#64 (sb 169 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fOwn : CodeAt signImage 0x12a8#64 (sb 170 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fPost : CodeAt signImage 0x12ac#64 (sb 171 7) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fSwap : CodeAt signImage 0x12c8#64 (sb 178 3) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fNxt : CodeAt signImage 0x12d4#64 (sb 181 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fCur : CodeAt signImage 0x12dc#64 (sb 183 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fNext : CodeAt signImage 0x12e0#64 (sb 184 3) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-! ### 2. Helpers -/

theorem bgsWord1_eq_or (pos owner : Nat) (hpos : pos < 2 ^ 37) (hown : owner < 128) :
    (BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 owner <<< (48 : Nat))) =
      BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  unfold bgsWord1
  rw [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 40), Nat.mod_eq_of_lt (by omega : owner < 2 ^ 16)]
  simp

theorem ptr_toNat (ptr : Word) (h : ptr = ADDR_RCUR ∨ ptr = ADDR_RNEXT) :
    ptr.toNat = 0x7000 ∨ ptr.toNat = 0x6000 := by
  rcases h with rfl | rfl
  · left; rfl
  · right; rfl

theorem ptr_off_toNat {ptr : Word} (h : ptr = ADDR_RCUR ∨ ptr = ADDR_RNEXT) {off : Nat} (hoff : off ≤ 4096) :
    (ptr + BitVec.ofNat 64 off).toNat = ptr.toNat + off := by
  rcases ptr_toNat ptr h with h1 | h1 <;>
    (rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega)

def tauClob : List Reg := .x1 :: .x3 :: .x5 :: .x9 :: .x19 :: bgsBuildOwnerClob

def tauMem (layer : Nat) (wptr : Word) : List (Nat × Nat) :=
  (wptr.toNat, wptr.toNat + 4096) :: (ownerNarr layer ++ bgsBuildOwnerMem SEL_BASE)

def OWN_STEPS : Nat := bgsBuildOwnerMaxSteps + 13
def OWN_CYCLES : Nat := bgsBuildOwnerMaxCycles + 13

theorem rootArray_cons {s : MachineState} {ptr : Word} {roots : List (BitVec 256)} {a : BitVec 256}
    (h : RootArrayAt s ptr roots.reverse)
    (hnew : s.getMem (ptr + BitVec.ofNat 64 (32 * roots.length)) = nodeLo0 (merkleNodeOf a) ∧
      s.getMem (ptr + BitVec.ofNat 64 (32 * roots.length + 8)) = nodeLo1 (merkleNodeOf a) ∧
      s.getMem (ptr + BitVec.ofNat 64 (32 * roots.length + 16)) = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf a))) :
    RootArrayAt s ptr (a :: roots).reverse := by
  intro i hi
  simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_cons,
    List.length_nil] at hi
  by_cases hlt : i < roots.length
  · have h1 := h i (by simpa using hlt)
    rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hlt),
      ← List.getD_eq_getElem?_getD]
    exact h1
  · have hi' : i = roots.length := by omega
    subst hi'
    rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simpa using hnew


/-! ### 3. The owner loop `sign_bgs_tau` -/

theorem tau_loop (skSeed : BitVec 128) (pos layer openOwner targetLeaf nOwners : Nat) (cw : BgsDigits)
    (rNext : Option (List (BitVec 256))) (rNextPtr wptr : Word)
    (hpos : pos < 2 ^ 37) (hl : layer < 9) (hn : nOwners ≤ 128) (hopen : openOwner < nOwners)
    (htl : targetLeaf < 32) (hcw : ∀ j : Fin 6, (cw j).val ≤ bgsCap j.val)
    (hw : wptr = ADDR_RCUR ∨ wptr = ADDR_RNEXT)
    (hrn0 : rNext = none → rNextPtr = 0#64)
    (hrn1 : ∀ rs, rNext = some rs → rs.length = 128 ∧ (rNextPtr = ADDR_RNEXT ∨ rNextPtr = ADDR_RCUR) ∧
      rNextPtr ≠ wptr) :
    ∀ (rem : Nat) (roots : List (BitVec 256)) (saved : List Node) (s : MachineState),
      1 ≤ rem → roots.length + rem = nOwners →
      (if openOwner < roots.length then
        saved.length = 6 ∧ ∀ j, j < 6 → NarrAt s (ownerSlot layer j) (saved.getD j 0) else saved = []) →
      s.pc = 0x1294#64 →
      s.getReg .x2 = SEL_BASE →
      s.getReg .x3 = BitVec.ofNat 64 roots.length →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x18 = rNextPtr →
      s.getReg .x20 = BitVec.ofNat 64 (BgsOwnerEdge.narrEdge layer 0) →
      s.getReg .x21 = wptr →
      s.getReg .x22 = BitVec.ofNat 64 openOwner →
      s.getReg .x23 = BitVec.ofNat 64 targetLeaf →
      s.getReg .x24 = BitVec.ofNat 64 nOwners →
      SkSeedAt s skSeed → CCapAt s →
      (∀ j : Fin 6, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) →
      (∀ rs, rNext = some rs → RootArrayAt s rNextPtr rs) →
      RootArrayAt s wptr roots.reverse →
      SimRun signImage s
        (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw nOwners rem roots saved)
        (OWN_STEPS * rem)
        (fun t res c =>
          t.pc = 0x12c8#64 ∧ res.1.length = nOwners ∧ RootArrayAt t wptr res.1 ∧
          res.2.length = 6 ∧ (∀ j, j < 6 → NarrAt t (ownerSlot layer j) (res.2.getD j 0)) ∧
          RegsPreserved tauClob s t ∧ MemEqOutside (tauMem layer wptr) s t ∧
          c.steps ≤ OWN_STEPS * rem ∧ c.cycles ≤ OWN_CYCLES * rem) := by
  have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hwN := ptr_toNat wptr hw
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro roots saved s _ hrem hsaved hpc hsp hgp htp hlay hs2 hs4 hs5 hs6 hs7 hs8 hsk hccap hdig hrNext hdone
    set gp := roots.length with hgp_def
    have howner_eq : nOwners - (rem' + 1) = gp := by omega
    have hgp_lt : gp < nOwners := by omega
    -- 1. `sign_bgs_tau` head (4 steps) + optional `mv s3, s7` + `call bgs_build_owner`
    have hst1 := symRun_reloc fSymTau fIndepTau codeAt_fTau s hpc trivial
    set s1 := fSymTau.res.st.toState s (fSymTau.res.pc.eval s + (0x1294#64 - 0x1000#64))
    have hregs1 : RegsPreserved [.x9, .x19] s s1 := SymState.regsPreserved fPresTau s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil fMemNilTau s _
    have hs1_x9 : s1.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 gp) := by
      simp only [s1, SymState.toState_getReg, fSymTau.res, RegFile.get, E.eval, BinOp.eval, hgp, htp, hsh48]
      exact bgsWord1_eq_or pos gp hpos (by omega)
    have hSetup : ∃ (kPre : Nat) (s2 : MachineState),
        kPre ≤ 6 ∧ Steps signImage s kPre kPre s2 ∧
        s2.pc = AutoLayout.SG_PC_bgs_build_owner ∧
        s2.getReg .x1 = 0x12ac#64 ∧
        s2.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 gp) ∧
        s2.getReg .x19 = (if gp = openOwner then BitVec.ofNat 64 targetLeaf else 0xffffffffffffffff#64) ∧
        RegsPreserved [.x1, .x9, .x19] s s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hmatch : gp = openOwner
      · have hpc1 : s1.pc = 0x12a4#64 := by
          simp only [s1, SymState.toState_pc, fSymTau.res, E.eval, CmpOp.eval, hgp, hs6, hmatch,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          decide
        have hstMv := symRun_reloc fSymMv fIndepMv codeAt_fMv s1 hpc1 trivial
        set s1b := fSymMv.res.st.toState s1 (fSymMv.res.pc.eval s1 + (0x12a4#64 - 0x1000#64))
        have hpc1b : s1b.pc = 0x12a8#64 := by simp only [s1b, SymState.toState_pc, fSymMv.res, E.eval]; decide
        have hregs1b : RegsPreserved [.x19] s1 s1b := SymState.regsPreserved fPresMv s1 _
        have hmem1b : ∀ a, s1b.getMem a = s1.getMem a := SymState.memEq_of_nil fMemNilMv s1 _
        have hstJal : Steps signImage s1b 1 1 ((s1b.setReg .x1 0x12ac#64).setPC AutoLayout.SG_PC_bgs_build_owner) :=
          Steps.of_jal_ra_code codeAt_fOwn 0 _ _ rfl rfl _ _ rfl (by decide) s1b (by rw [hpc1b]; rfl)
        refine ⟨6, _, by omega, Steps.of_eq (hst1.trans (hstMv.trans hstJal)) rfl rfl, rfl,
          by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)], ?_, ?_, ?_, ?_⟩
        · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x9 _ (by decide),
            hregs1b .x9 (by decide), hs1_x9]
        · rw [if_pos hmatch, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x19 _ (by decide)]
          simp only [s1b, SymState.toState_getReg, fSymMv.res, RegFile.get, E.eval, hregs1 .x23 (by decide), hs7]
        · exact (hregs1.trans hregs1b (fun _ h => h) (by decide)).trans
            ((setReg_regsPreserved (clob := [.x1]) (by decide) s1b _).trans (setPC_regsPreserved [] _ _)
              (fun _ h => h) (by simp)) (by decide) (by decide)
        · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1b a, hmem1 a]
      · have hne : BitVec.ofNat 64 gp ≠ BitVec.ofNat 64 openOwner := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hmatch this
        have hpc1 : s1.pc = 0x12a8#64 := by
          simp only [s1, SymState.toState_pc, fSymTau.res, E.eval, CmpOp.eval, hgp, hs6, bne_iff_ne.mpr hne,
            ↓reduceIte]
          decide
        have hstJal : Steps signImage s1 1 1 ((s1.setReg .x1 0x12ac#64).setPC AutoLayout.SG_PC_bgs_build_owner) :=
          Steps.of_jal_ra_code codeAt_fOwn 0 _ _ rfl rfl _ _ rfl (by decide) s1 (by rw [hpc1]; rfl)
        refine ⟨5, _, by omega, Steps.of_eq (hst1.trans hstJal) rfl rfl, rfl,
          by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)], ?_, ?_, ?_, ?_⟩
        · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x9 _ (by decide), hs1_x9]
        · rw [if_neg hmatch, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x19 _ (by decide)]
          simp [s1, fSymTau.res, RegFile.get, E.eval]
        · exact hregs1.trans ((setReg_regsPreserved (clob := [.x1]) (by decide) s1 _).trans
            (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by decide) (by decide)
        · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
    obtain ⟨kPre, s2, hkPre, hstSetup, hpc2, hs2_ra, hs2_x9, hs2_x19, hregs_s_s2, hmem_s_s2⟩ := hSetup
    have hs2_byte : ∀ a, s2.getByte a = s.getByte a := fun a => by
      unfold MachineState.getByte; rw [hmem_s_s2]
    have hs2_sp : s2.getReg .x2 = SEL_BASE := by rw [hregs_s_s2 .x2 (by decide), hsp]
    -- 2. `bgs_build_owner`
    have hBO := BgsOwner.bgsBuildOwner_spec skSeed pos layer gp rNext
      (if gp = openOwner then some targetLeaf else none) (if gp = openOwner then some cw else none)
      rNextPtr s2 hl
      (fun rs hrs => by
        obtain ⟨hlen, hp, _⟩ := hrn1 rs hrs
        refine ⟨hlen, fun i hi => ?_, hp⟩
        have hb := hrNext rs hrs i hi
        rw [hmem_s_s2, hmem_s_s2, hmem_s_s2]; exact hb)
      hrn0
      (fun tl htl' => by
        by_cases hmatch : gp = openOwner
        · rw [if_pos hmatch] at htl'; injection htl' with htleq; subst htleq
          exact ⟨htl, cw, by rw [if_pos hmatch], hcw, fun j => by rw [hs2_byte]; exact hdig j⟩
        · rw [if_neg hmatch] at htl'; cases htl')
      hpc2 (by rw [hs2_sp]; decide) (by rw [hs2_sp]; decide) (by rw [hs2_sp]; decide)
      (by rw [hregs_s_s2 .x8 (by decide), hlay]) hs2_x9
      (by rw [hregs_s_s2 .x18 (by decide), hs2])
      (by by_cases hmatch : gp = openOwner <;> simp [hmatch, hs2_x19])
      (by rw [hregs_s_s2 .x20 (by decide), hs4])
      ⟨(hmem_s_s2 _).trans hsk.1, (hmem_s_s2 _).trans hsk.2⟩
      (fun j hj => by rw [hs2_byte]; exact hccap j hj)
    have hRunBO := SimRun.steps_then hstSetup hBO
    unfold bgsBuildLayerOwnersM
    simp only [howner_eq]
    refine (SimRun.bind hRunBO (m₂ := 7 + OWN_STEPS * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : List (BitVec 256) × List Node) (c : ExecCost) =>
        t.pc = 0x12c8#64 ∧ res.1.length = nOwners ∧ RootArrayAt t wptr res.1 ∧
        res.2.length = 6 ∧ (∀ j, j < 6 → NarrAt t (ownerSlot layer j) (res.2.getD j 0)) ∧
        RegsPreserved tauClob s t ∧ MemEqOutside (tauMem layer wptr) s t ∧
        c.steps ≤ 7 + OWN_STEPS * rem' ∧ c.cycles ≤ 7 + OWN_CYCLES * rem')
      (fun s3 boRes c1 ⟨cBO, ⟨hs3_pc, hs3_14, hs3_15, hs3_16, hregsBO, hmemBO, hsigNone, hsigSome, hcSt, hcCy⟩,
          _, hc1⟩ _ => ?_)).conseq ?_ ?_
    · -- continuation after `bgs_build_owner` returns at word 138
      have hpc3 : s3.pc = 0x12ac#64 := by rw [hs3_pc, hs2_ra]; decide
      have hregs_s_s3 : RegsPreserved (.x1 :: .x9 :: .x19 :: bgsBuildOwnerClob) s s3 :=
        hregs_s_s2.trans hregsBO (by decide) (by decide)
      have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 gp := by rw [hregs_s_s3 .x3 (by decide), hgp]
      have hs3_x21 : s3.getReg .x21 = wptr := by rw [hregs_s_s3 .x21 (by decide), hs5]
      have hs3_x24 : s3.getReg .x24 = BitVec.ofNat 64 nOwners := by rw [hregs_s_s3 .x24 (by decide), hs8]
      rw [hs2_sp] at hmemBO
      -- every address of the two root arrays lies outside the owner frame
      have hout : ∀ (p : Word), (p = ADDR_RCUR ∨ p = ADDR_RNEXT) → ∀ off, off < 4096 →
          ∀ r ∈ ownerNarr layer ++ bgsBuildOwnerMem SEL_BASE,
            (p + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (p + BitVec.ofNat 64 off).toNat := by
        intro p hp off hoff r hr
        rw [ptr_off_toNat hp hoff.le]
        have hpN := ptr_toNat p hp
        simp only [ownerNarr, bgsBuildOwnerMem, bgsBuildOwnerScratchMem, BgsOwnerEdge.narrRange,
          BgsOwnerEdge.narrLeafGuard, BgsOwnerEdge.narrEdge, SEL_BASE_toNat, SEL_LO, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega
      have hA : ∀ off, (wptr + (BitVec.ofNat 64 gp <<< (5 : Nat))) + BitVec.ofNat 64 off =
          wptr + BitVec.ofNat 64 (32 * gp + off) := fun off => by
        rw [bv_ofNat_shl, BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
      have hA0 : wptr + (BitVec.ofNat 64 gp <<< (5 : Nat)) = wptr + BitVec.ofNat 64 (32 * gp) := by
        rw [bv_ofNat_shl]; congr 2; omega
      have hv : ∀ off, off ≤ 16 → off % 8 = 0 →
          accessValid (wptr + BitVec.ofNat 64 (32 * gp + off)) 8 = true := fun off h1 h2 => by
        have := ptr_off_toNat hw (off := 32 * gp + off) (by omega)
        rcases hwN with h | h <;>
          exact accessValid_of_nat _ 8 (by rw [this, h]; unfold MEMORY_BYTES; omega) (by rw [this, h]; omega)
      have hoblPost : fSymPost.res.obligs s3 := by
        simp only [Result.obligs, fSymPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hs3_x21, hs3_x3, hsh5, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
          show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hA, hA0]
        have := hv 0 (by omega) rfl; have := hv 8 (by omega) rfl; have := hv 16 (by omega) rfl
        simp_all
      have hstPost := symRun_reloc fSymPost fIndepPost codeAt_fPost s3 hpc3 hoblPost
      set s4 := fSymPost.res.st.toState s3 (fSymPost.res.pc.eval s3 + (0x12ac#64 - 0x1000#64))
      have hregsPost : RegsPreserved [.x3, .x5] s3 s4 := SymState.regsPreserved fPresPost s3 _
      have hregs_s_s4 : RegsPreserved tauClob s s4 := hregs_s_s3.trans hregsPost (by decide) (by decide)
      have hne : ∀ k₁ o₁ k₂ o₂ : Nat, k₁ < 128 → k₂ < 128 → o₁ < 24 → o₂ < 24 → 32 * k₁ + o₁ ≠ 32 * k₂ + o₂ →
          wptr + BitVec.ofNat 64 (32 * k₁ + o₁) ≠ wptr + BitVec.ofNat 64 (32 * k₂ + o₂) := by
        intro k₁ o₁ k₂ o₂ h1 h2 h3 h4 h5 heq
        have := congrArg BitVec.toNat heq
        rw [ptr_off_toNat hw (by omega), ptr_off_toNat hw (by omega)] at this; omega
      have hmem4 : ∀ a, s4.getMem a =
          if a = wptr + BitVec.ofNat 64 (32 * gp + 16) then s3.getReg .x16
          else if a = wptr + BitVec.ofNat 64 (32 * gp + 8) then s3.getReg .x15
          else if a = wptr + BitVec.ofNat 64 (32 * gp) then s3.getReg .x14 else s3.getMem a := by
        intro a
        simp only [s4, SymState.toState_getMem, fSymPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hs3_x21, hs3_x3, hsh5, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
          show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hA, hA0, BitVec.add_assoc, bv_ofNat_add]
      have hkeep4 : ∀ a, a ≠ wptr + BitVec.ofNat 64 (32 * gp) → a ≠ wptr + BitVec.ofNat 64 (32 * gp + 8) →
          a ≠ wptr + BitVec.ofNat 64 (32 * gp + 16) → s4.getMem a = s3.getMem a := fun a h0 h8 h16 => by
        rw [hmem4, if_neg h16, if_neg h8, if_neg h0]
      have hslot4 : s4.getMem (wptr + BitVec.ofNat 64 (32 * gp)) = nodeLo0 (merkleNodeOf boRes.1) ∧
          s4.getMem (wptr + BitVec.ofNat 64 (32 * gp + 8)) = nodeLo1 (merkleNodeOf boRes.1) ∧
          s4.getMem (wptr + BitVec.ofNat 64 (32 * gp + 16)) = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf boRes.1)) := by
        have n08 := hne gp 0 gp 8 (by omega) (by omega) (by omega) (by omega) (by omega)
        have n016 := hne gp 0 gp 16 (by omega) (by omega) (by omega) (by omega) (by omega)
        have n816 := hne gp 8 gp 16 (by omega) (by omega) (by omega) (by omega) (by omega)
        simp only [Nat.add_zero] at n08 n016
        refine ⟨?_, ?_, ?_⟩
        · rw [hmem4, if_neg n016, if_neg n08, if_pos rfl, hs3_14]
        · rw [hmem4, if_neg n816, if_pos rfl, hs3_15]
        · rw [hmem4, if_pos rfl, hs3_16]
      -- memory facts `s → s4`
      have hm_s_s3 : MemEqOutside (ownerNarr layer ++ bgsBuildOwnerMem SEL_BASE) s s3 :=
        fun a ha => (hmemBO a ha).trans (hmem_s_s2 a)
      have hm_s_s4 : MemEqOutside (tauMem layer wptr) s s4 := by
        intro a ha
        have hw0 := ha (wptr.toNat, wptr.toNat + 4096) (by simp [tauMem])
        have hne' : ∀ off, off < 4096 → a ≠ wptr + BitVec.ofNat 64 off := fun off hoff heq => by
          rw [heq, ptr_off_toNat hw hoff.le] at hw0; omega
        rw [hkeep4 a (hne' _ (by omega)) (hne' _ (by omega)) (hne' _ (by omega)),
          hm_s_s3 a (fun r hr => ha r (by simp only [tauMem, List.mem_cons]; right; exact hr))]
      -- root arrays
      have hdone4 : RootArrayAt s4 wptr (boRes.1 :: roots).reverse := by
        refine rootArray_cons ?_ hslot4
        intro i hi
        simp only [List.length_reverse] at hi
        have hkeep : ∀ off, off < 24 → s4.getMem (wptr + BitVec.ofNat 64 (32 * i + off)) =
            s.getMem (wptr + BitVec.ofNat 64 (32 * i + off)) := fun off hoff => by
          rw [hkeep4 _ (by simpa using hne i off gp 0 (by omega) (by omega) hoff (by omega) (by omega))
            (hne i off gp 8 (by omega) (by omega) hoff (by omega) (by omega))
            (hne i off gp 16 (by omega) (by omega) hoff (by omega) (by omega)),
            hm_s_s3 _ (hout wptr hw _ (by omega))]
        have hd := hdone i (by simpa using hi)
        have h0 := hkeep 0 (by omega)
        simp only [Nat.add_zero] at h0
        exact ⟨h0.trans hd.1, (hkeep 8 (by omega)).trans hd.2.1, (hkeep 16 (by omega)).trans hd.2.2⟩
      have hrNext4 : ∀ rs, rNext = some rs → RootArrayAt s4 rNextPtr rs := by
        intro rs hrs i hi
        obtain ⟨hlen, hp, hpne⟩ := hrn1 rs hrs
        have hp' : rNextPtr = ADDR_RCUR ∨ rNextPtr = ADDR_RNEXT := by rcases hp with h | h <;> simp [h]
        have hkeep : ∀ off, off < 24 → s4.getMem (rNextPtr + BitVec.ofNat 64 (32 * i + off)) =
            s.getMem (rNextPtr + BitVec.ofNat 64 (32 * i + off)) := fun off hoff => by
          apply hm_s_s4; intro r hr
          rw [ptr_off_toNat hp' (by omega)]
          simp only [tauMem, List.mem_cons] at hr
          rcases hr with rfl | hr
          · dsimp only
            have h1 := ptr_toNat rNextPtr hp'
            have h2 := hwN
            have h3 : rNextPtr.toNat ≠ wptr.toNat := fun h => hpne (BitVec.eq_of_toNat_eq h)
            omega
          · have := hout rNextPtr hp' (32 * i + off) (by omega) r hr
            rwa [ptr_off_toNat hp' (by omega)] at this
        have hb := hrNext rs hrs i hi
        have h0 := hkeep 0 (by omega)
        simp only [Nat.add_zero] at h0
        exact ⟨h0.trans hb.1, (hkeep 8 (by omega)).trans hb.2.1, (hkeep 16 (by omega)).trans hb.2.2⟩
      -- the open owner's 6 `NARR` nodes
      have hnarr34 : ∀ j nd, j < 6 → NarrAt s3 (ownerSlot layer j) nd → NarrAt s4 (ownerSlot layer j) nd := by
        intro j nd hj h
        have hslot : ownerSlot layer j < N_NARR := by
          unfold ownerSlot BgsOwnerEdge.narrEdge BgsOwnerEdge.narrLeafGuard N_NARR; split_ifs <;> omega
        have hsl : ownerSlot layer j ≤ 58 := by
          unfold ownerSlot BgsOwnerEdge.narrEdge BgsOwnerEdge.narrLeafGuard; split_ifs <;> omega
        have hk : ∀ k, k ≤ 16 → s4.getMem (narrW (ownerSlot layer j) k) = s3.getMem (narrW (ownerSlot layer j) k) :=
          fun k hk => hkeep4 _ (fun heq => by
            have := congrArg BitVec.toNat heq; rw [narrW_toNat hslot (by omega), ptr_off_toNat hw (by omega)] at this
            rcases hwN with h | h <;> (rw [h] at this; omega))
            (fun heq => by
            have := congrArg BitVec.toNat heq; rw [narrW_toNat hslot (by omega), ptr_off_toNat hw (by omega)] at this
            rcases hwN with h | h <;> (rw [h] at this; omega))
            (fun heq => by
            have := congrArg BitVec.toNat heq; rw [narrW_toNat hslot (by omega), ptr_off_toNat hw (by omega)] at this
            rcases hwN with h | h <;> (rw [h] at this; omega))
        exact ⟨(hk 0 (by omega)).trans h.1, (hk 8 (by omega)).trans h.2.1, (hk 16 (by omega)).trans h.2.2⟩
      set saved' := if gp = openOwner then boRes.2 else saved with hsaved'
      have hsaved4 : if openOwner < gp + 1 then
          saved'.length = 6 ∧ ∀ j, j < 6 → NarrAt s4 (ownerSlot layer j) (saved'.getD j 0) else saved' = [] := by
        by_cases hmatch : gp = openOwner
        · have hlt1 : openOwner < gp + 1 := by omega
          rw [if_pos hlt1]
          obtain ⟨hlen6, hnodes⟩ := hsigSome targetLeaf (by simp [hmatch])
          simp only [saved', if_pos hmatch]
          exact ⟨hlen6, fun j hj => hnarr34 j _ hj (hnodes j hj)⟩
        · have hiff : (openOwner < gp + 1) ↔ (openOwner < gp) := by omega
          simp only [saved', if_neg hmatch]
          by_cases hlt : openOwner < gp
          · rw [if_pos (hiff.mpr hlt)]
            rw [if_pos hlt] at hsaved
            obtain ⟨hlen6, hnodes⟩ := hsaved
            obtain ⟨_, hmN⟩ := hsigNone (by simp [hmatch])
            rw [hs2_sp] at hmN
            refine ⟨hlen6, fun j hj => hnarr34 j _ hj ?_⟩
            have hslot : ownerSlot layer j < N_NARR := by
              unfold ownerSlot BgsOwnerEdge.narrEdge BgsOwnerEdge.narrLeafGuard N_NARR; split_ifs <;> omega
            refine narrAt_keep hslot (fun a ha => (hmN a ha).trans (hmem_s_s2 a)) ?_ (hnodes j hj)
            intro r hr
            simp only [bgsBuildOwnerMem, bgsBuildOwnerScratchMem, SEL_BASE_toNat, SEL_LO, List.mem_cons,
              List.not_mem_nil, or_false] at hr
            unfold ownerSlot BgsOwnerEdge.narrEdge BgsOwnerEdge.narrLeafGuard
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> split_ifs <;> omega
          · rw [if_neg (fun h => hlt (hiff.mp h))]
            rwa [if_neg hlt] at hsaved
      have hslt : BitVec.slt (BitVec.ofNat 64 gp + 1#64) (BitVec.ofNat 64 nOwners) = decide (gp + 1 < nOwners) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
        exact bv_ofNat_slt (by omega) (by omega)
      cases rem' with
      | zero =>
        have hge : ¬ (gp + 1 < nOwners) := by omega
        have hpc4 : s4.pc = 0x12c8#64 := by
          simp only [s4, SymState.toState_pc, fSymPost.res, E.eval, CmpOp.eval, BinOp.eval, hs3_x3, hs3_x24, hslt,
            hge, decide_false, Bool.false_eq_true, ↓reduceIte]
          decide
        have hopen_lt : openOwner < gp + 1 := by omega
        rw [if_pos hopen_lt] at hsaved4
        unfold bgsBuildLayerOwnersM
        refine (SimRun.of_steps_val ((boRes.1 :: roots).reverse, saved') hstPost).conseq (by simp [fSymPost.res]) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨hpc4, by simp; omega, hdone4, hsaved4.1, hsaved4.2, hregs_s_s4, hm_s_s4, ?_, ?_⟩ <;>
          simp [fSymPost.res]
      | succ rem'' =>
        have hlt : gp + 1 < nOwners := by omega
        have hpc4 : s4.pc = 0x1294#64 := by
          simp only [s4, SymState.toState_pc, fSymPost.res, E.eval, CmpOp.eval, BinOp.eval, hs3_x3, hs3_x24, hslt,
            hlt, decide_true, ↓reduceIte]
          decide
        have hlow : ∀ a : Word, a.toNat < 0x1000 ∨ (0x1300 ≤ a.toNat ∧ a.toNat < 0x1400) →
            s4.getMem a = s.getMem a := fun a ha => hm_s_s4 a (fun r hr => by
          simp only [tauMem, ownerNarr, bgsBuildOwnerMem, bgsBuildOwnerScratchMem, BgsOwnerEdge.narrRange,
            BgsOwnerEdge.narrLeafGuard, BgsOwnerEdge.narrEdge, SEL_BASE_toNat, SEL_LO, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hwN with h | h <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only) <;> omega)
        have hbyte : ∀ a : Word, 0x1300 ≤ a.toNat → a.toNat < 0x1400 → s4.getByte a = s.getByte a := by
          intro a h1 h2; apply getByte_of_getMem; apply hlow; right
          rw [alignToDword_toNat]; omega
        have hrec := ih (boRes.1 :: roots) saved' s4 (by omega) (by simp; omega) (by simpa using hsaved4) hpc4
          (by rw [hregs_s_s4 .x2 (by decide), hsp])
          (by simp only [s4, SymState.toState_getReg, fSymPost.res, RegFile.get, E.eval, BinOp.eval, hs3_x3,
                List.length_cons, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; rfl)
          (by rw [hregs_s_s4 .x4 (by decide), htp])
          (by rw [hregs_s_s4 .x8 (by decide), hlay])
          (by rw [hregs_s_s4 .x18 (by decide), hs2])
          (by rw [hregs_s_s4 .x20 (by decide), hs4])
          (by rw [hregs_s_s4 .x21 (by decide), hs5])
          (by rw [hregs_s_s4 .x22 (by decide), hs6])
          (by rw [hregs_s_s4 .x23 (by decide), hs7])
          (by rw [hregs_s_s4 .x24 (by decide), hs8])
          ⟨(hlow _ (by left; decide)).trans hsk.1, (hlow _ (by left; decide)).trans hsk.2⟩
          (fun j hj => by
            rw [hbyte _ (by simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              (by simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
            exact hccap j hj)
          (fun j => by
            have := j.isLt
            rw [hbyte _ (by simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              (by simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
            exact hdig j)
          hrNext4 hdone4
        refine (SimRun.steps_then hstPost hrec).conseq (by simp only [show fSymPost.res.steps = 7 from rfl]; omega) ?_
        rintro t res c ⟨c', ⟨htpc, ht1, ht2, ht3, ht4, hregs', hm', hst', hcy'⟩, _, rfl⟩ _
        refine ⟨htpc, ht1, ht2, ht3, ht4,
          hregs_s_s4.trans hregs' (fun _ h => h) (fun _ h => h), fun a ha => (hm' a ha).trans (hm_s_s4 a ha), ?_, ?_⟩ <;>
          simp [ExecCost.add, fSymPost.res] <;> unfold OWN_STEPS OWN_CYCLES at * <;> omega
    · unfold OWN_STEPS; rw [Nat.mul_succ]; omega
    · rintro t res cost ⟨s3, boRes, c1, c2, ⟨cBO, ⟨_, _, _, _, _, _, _, _, hstBO, hcyBO⟩, _, rfl⟩, _,
        ⟨htpc, ht1, ht2, ht3, ht4, hregs, hm, hst2, hcy2⟩, _, rfl⟩ _
      refine ⟨htpc, ht1, ht2, ht3, ht4, hregs, hm, ?_, ?_⟩ <;>
        simp only [ExecCost.add] <;> unfold OWN_STEPS OWN_CYCLES at * <;> rw [Nat.mul_succ] <;> omega


/-! ### 4. Layer-loop helpers (`9L5`: `s = 8 .. 0`) -/

/-- Root array written by layer `s` (`s = 8` writes `RCUR`, then alternating). -/
def wPtr (s : Nat) : Word := if s % 2 = 0 then ADDR_RCUR else ADDR_RNEXT

/-- `R_next` pointer of layer `s` (`0` on the bottom layer `8`). -/
def rPtr (s : Nat) : Word := if s = 8 then 0#64 else wPtr (s + 1)

theorem wPtr_cases (s : Nat) : wPtr s = ADDR_RCUR ∨ wPtr s = ADDR_RNEXT := by
  unfold wPtr; split_ifs <;> simp

theorem wPtr_succ_ne (s : Nat) : wPtr (s + 1) ≠ wPtr s := by
  unfold wPtr; split_ifs <;> first | omega | decide

theorem gd_fields {ans : BitVec 256} {gd : GoodDigest} {carry : Nat} (hdec : decodeHMsgCarry ans = some (gd, carry)) :
    gd.uIdx = extractUIdx ans ∧ gd.leaves = extractLeaf ans ∧
      gd.ranks = extractRank ans := by
  unfold decodeHMsgCarry at hdec; dsimp only at hdec; split_ifs at hdec
  rcases Prod.mk.inj (Option.some.inj hdec) with ⟨h, _⟩; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem leaf_field (ans : BitVec 256) (j : Nat) (hj : j < 9) :
    (hMsgW1 ans >>> (4 + 5 * j)) &&& 31#64 = BitVec.ofNat 64 (extractLeaf ans ⟨j, hj⟩).val := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (31#64 : Word).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  unfold hMsgW1 extractLeaf
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] <;> omega

theorem uidx_field (ans : BitVec 256) :
    hMsgW1 ans &&& 15#64 = BitVec.ofNat 64 (extractUIdx ans).val := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  unfold hMsgW1 extractUIdx
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
  omega

theorem openOwnerNat_ge2 (gd : GoodDigest) {r : Nat} (h2 : 2 ≤ r) (hr : r < 9) :
    openOwnerNat gd r =
      (gd.leaves ⟨r - 1, by unfold BGS_R; omega⟩).val +
        32 * ((gd.leaves ⟨r - 2, by unfold BGS_R; omega⟩).val % 4) := by
  have hB : BGS_R = 9 := rfl
  rcases (show r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [openOwnerNat, hB, Nat.reduceSub, show ∀ a b, a < b → True from fun _ _ _ => trivial]
     split_ifs <;> try omega)

theorem narrOfBgs_ownerSlot (s j : Nat) (hs : s < 9) (hj : j < 6) :
    BgsTree.narrOfBgs (6 * (8 - s) + j) = ownerSlot s j := by
  unfold BgsTree.narrOfBgs ownerSlot BgsTree.narrEdge BgsTree.narrLeafGuard BgsOwnerEdge.narrEdge
    BgsOwnerEdge.narrLeafGuard
  have h1 : 6 * (8 - s) + j < 54 := by omega
  have h2 : (6 * (8 - s) + j) % 6 = j := by omega
  have h3 : (6 * (8 - s) + j) / 6 = 8 - s := by omega
  rw [if_pos h1, h2, h3, show 8 - (8 - s) = s by omega]

theorem ownerSlot_lt (s j : Nat) (hs : s < 9) (hj : j < 6) : ownerSlot s j < N_NARR := by
  unfold ownerSlot BgsOwnerEdge.narrEdge BgsOwnerEdge.narrLeafGuard N_NARR; split_ifs <;> omega

/-- A `NARR` slot of a different layer is outside `ownerNarr s`. -/
theorem ownerSlot_disj (s s' j : Nat) (hs : s < 9) (hs' : s' < 9) (hj : j < 6) (hne : s' ≠ s) :
    ∀ r ∈ ownerNarr s, r.2 ≤ 0x3000 + 32 * ownerSlot s' j ∨ 0x3000 + 32 * ownerSlot s' j + 24 ≤ r.1 := by
  intro r hr
  simp only [ownerNarr, BgsOwnerEdge.narrRange, BgsOwnerEdge.narrLeafGuard, BgsOwnerEdge.narrEdge,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  unfold ownerSlot BgsOwnerEdge.narrEdge BgsOwnerEdge.narrLeafGuard
  rcases hr with rfl | rfl <;> (dsimp only) <;> split_ifs <;> omega


/-! ### 5. Layer prefix (`sign_bgs_layer` → `sign_bgs_tau`): rank, unrank, butterfly open owner, target leaf -/

def prefClob : List Reg :=
  [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x22, .x23, .x24, .x28, .x29, .x30, .x31]

/-- The open owner of BGS layer `r` (as in `Scheme.bgsSignLayersM`). -/
def openOf (gd : GoodDigest) (r : Nat) : Nat := openOwnerNat gd r

/-- The target leaf of BGS layer `r`. -/
def targetOf (gd : GoodDigest) (r : Nat) : Nat :=
  if hsLt : r < BGS_R then (gd.leaves ⟨r, hsLt⟩).val else 0

theorem layer_prefix (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hdec : decodeHMsgCarry ans = some (gd, carry)) (r : Nat) (hr : r < 9)
    (s : MachineState) (hpc : s.pc = 0x1204#64) (hdp : BgsDpTableAt s) (hranks : RanksAt s ans)
    (hlay : s.getReg .x8 = BitVec.ofNat 64 r) (hs27 : s.getReg .x27 = hMsgW1 ans) :
    ∃ k c t, k ≤ 680 ∧ c ≤ 680 ∧ Steps signImage s k c t ∧ t.pc = 0x1294#64 ∧
      t.getReg .x3 = BitVec.ofNat 64 0 ∧
      t.getReg .x22 = BitVec.ofNat 64 (openOf gd r) ∧
      t.getReg .x23 = BitVec.ofNat 64 (targetOf gd r) ∧
      t.getReg .x24 = BitVec.ofNat 64 (bgsLayerOwners r) ∧
      (∀ j : Fin 6, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (layerCw gd r j).val) ∧
      RegsPreserved prefClob s t ∧ MemEqOutside [(0x1300, 0x1308)] s t := by
  obtain ⟨hgu, hgl, hgr⟩ := gd_fields hdec
  have hrR : r < BGS_R := hr
  -- 1. `RANKS + 2 r` (4 steps)
  have hst1 := symRun_reloc fSymAddr fIndepAddr codeAt_fAddr s hpc trivial
  set s1 := fSymAddr.res.st.toState s (fSymAddr.res.pc.eval s + (0x1204#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1214#64 := by simp only [s1, SymState.toState_pc, fSymAddr.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved fPresAddr s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil fMemNilAddr s _
  have hrk : (ADDR_RANKS + BitVec.ofNat 64 (2 * r)).toNat = 0x1330 + 2 * r := by
    simp only [ADDR_RANKS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs1_x5 : s1.getReg .x5 = ADDR_RANKS + BitVec.ofNat 64 (2 * r) := by
    apply BitVec.eq_of_toNat_eq
    rw [hrk]
    simp only [s1, SymState.toState_getReg, fSymAddr.res, RegFile.get, E.eval, BinOp.eval, hlay,
      show (1#64 : Word).toNat % 64 = 1 from rfl,
      BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
    omega
  -- 2. `lhu a0, 0(t0)`
  have hf2 : fetch signImage s1 = some (.base (.LHU .x10 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_fLhu 0 _ rfl s1 (by rw [hpc1]; decide)]; rfl
  have hv2 : accessValid (s1.getReg .x5 + signExtend12 0#12) 2 = true := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hs1_x5]
    exact accessValid_of_nat _ 2 (by rw [hrk]; unfold MEMORY_BYTES; omega) (by rw [hrk]; omega)
  have hst2 := Steps.of_lhu hf2 hv2
  set s2 := (s1.setReg .x10 ((s1.getHalfword (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s1.pc + 4#64)
  set rank : Fin BGS_N := d180SelFin (gd.ranks ⟨r, hrR⟩)
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 rank.val := by
    simp only [s2, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend16_toNat, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hs1_x5]
    have h := hranks ⟨r, hrR⟩
    unfold MachineState.getHalfword at h ⊢
    rw [hmem1] at *
    rw [h, bv_ofNat_toNat_of_lt (by have := rank.isLt; unfold BGS_N at this; omega)]
    simp [rank, hgr]
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem1 a
  have hpc2 : s2.pc = 0x1218#64 := by show s1.pc + 4#64 = _; rw [hpc1]; decide
  -- 3. `call bgs_unrank`
  have hst3 : Steps signImage s2 1 1 ((s2.setReg .x1 0x121c#64).setPC AutoLayout.SG_PC_bgs_unrank) :=
    Steps.of_jal_ra_code codeAt_fUnr 0 _ _ rfl rfl _ _ rfl (by decide) s2 (by rw [hpc2]; rfl)
  set s3 := (s2.setReg .x1 0x121c#64).setPC AutoLayout.SG_PC_bgs_unrank
  have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
    simp only [s3, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem2 a
  have hdp3 : BgsDpTableAt s3 := by
    intro mm hm rem hrem
    exact (congrArg BitVec.toNat (getHalfword_of_getMem (hmem3 _))).trans (hdp mm hm rem hrem)
  obtain ⟨k4, c4, s4, hk4, hc4, hst4, hpc4, hdig4, hregs4, hmem4⟩ :=
    bgsUnrank_spec codeAt_bgsUnrank_sign rank s3 rfl
      (by simp only [s3, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), hs2_x10]) hdp3
  have hpc4' : s4.pc = 0x121c#64 := by
    rw [hpc4]; simp only [s3, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hreg4 : ∀ rg, rg ∉ prefClob → s4.getReg rg = s.getReg rg := fun rg hrg => by
    have hsubU : ∀ x ∈ bgsUnrankClob, x ∈ prefClob := by decide
    rw [hregs4 rg (fun h => hrg (hsubU _ h))]
    simp only [s3, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 rg _ (fun h => hrg (by subst h; decide))]
    simp only [s2, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x10 rg _ (fun h => hrg (by subst h; decide)),
      hregs1 rg (fun h => hrg (by simp at h; rcases h with rfl | rfl <;> decide))]
  have hs4_x8 : s4.getReg .x8 = BitVec.ofNat 64 r := (hreg4 .x8 (by decide)).trans hlay
  have hs4_x27 : s4.getReg .x27 = hMsgW1 ans := (hreg4 .x27 (by decide)).trans hs27
  have hm04 : MemEqOutside [(0x1300, 0x1308)] s s4 := fun a ha =>
    (hmem4 a (fun r' hr' => by simp [bgsUnrankMem] at hr'; subst hr'; exact ha _ (by simp))).trans (hmem3 a)
  -- 4. `beqz s0, bo_top`
  have hst5 := symRun_reloc fSymBr fIndepBr codeAt_fBr s4 hpc4' trivial
  set s5 := fSymBr.res.st.toState s4 (fSymBr.res.pc.eval s4 + (0x121c#64 - 0x1000#64))
  have hregs5 : RegsPreserved [] s4 s5 := SymState.regsPreserved fPresBr s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil fMemNilBr s4 _
  have hs5_x8 : s5.getReg .x8 = BitVec.ofNat 64 r := (hregs5 .x8 (by simp)).trans hs4_x8
  have hs5_x27 : s5.getReg .x27 = hMsgW1 ans := (hregs5 .x27 (by simp)).trans hs4_x27
  -- 5. butterfly open owner (`r = 0`, `r = 1`, or `r ≥ 2`) → `0x127c#64`
  have hOpen : ∃ (k6 c6 : Nat) (s6 : MachineState), k6 ≤ 14 ∧ c6 ≤ 14 ∧ Steps signImage s5 k6 c6 s6 ∧
      s6.pc = 0x127c#64 ∧ s6.getReg .x22 = BitVec.ofNat 64 (openOf gd r) ∧
      s6.getReg .x24 = BitVec.ofNat 64 (bgsLayerOwners r) ∧
      RegsPreserved [.x5, .x6, .x7, .x22, .x24] s5 s6 ∧ (∀ a, s6.getMem a = s5.getMem a) := by
    by_cases hr0 : r = 0
    · subst hr0
      have hpc5 : s5.pc = 0x1274#64 := by
        simp only [s5, SymState.toState_pc, fSymBr.res, E.eval, CmpOp.eval, hs4_x8]; decide
      have hst6 := symRun_reloc fSymTop fIndepTop codeAt_fTop s5 hpc5 trivial
      refine ⟨2, 2, _, by omega, by omega, hst6, ?_, ?_, ?_,
        (SymState.regsPreserved fPresTop s5 _).mono (by decide), SymState.memEq_of_nil fMemNilTop s5 _⟩
      · simp only [SymState.toState_pc, fSymTop.res, E.eval]; decide
      · simp only [SymState.toState_getReg, fSymTop.res, RegFile.get, E.eval, BinOp.eval, hs5_x27,
          uidx_field, openOf, openOwnerNat, hgu]
      · simp [fSymTop.res, RegFile.get, E.eval, bgsLayerOwners, BGS_O]
    · have hne0 : BitVec.ofNat 64 r ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hr0 this
      have hne0' : (BitVec.ofNat 64 r == 0#64) = false := by simp [hne0]
      have hpc5 : s5.pc = 0x1220#64 := by
        simp only [s5, SymState.toState_pc, fSymBr.res, E.eval, CmpOp.eval, hs4_x8, hne0',
          Bool.false_eq_true, ↓reduceIte]; decide
      have hst5b := symRun_reloc fSymChk1 fIndepChk1 codeAt_fChk1 s5 hpc5 trivial
      set s5b := fSymChk1.res.st.toState s5 (fSymChk1.res.pc.eval s5 + (0x1220#64 - 0x1000#64))
      have hregs5b : RegsPreserved [.x5] s5 s5b := SymState.regsPreserved fPresChk1 s5 _
      have hmem5b : ∀ a, s5b.getMem a = s5.getMem a := SymState.memEq_of_nil fMemNilChk1 s5 _
      have hs5b_x8 : s5b.getReg .x8 = BitVec.ofNat 64 r := (hregs5b .x8 (by decide)).trans hs5_x8
      have hs5b_x27 : s5b.getReg .x27 = hMsgW1 ans := (hregs5b .x27 (by decide)).trans hs5_x27
      by_cases hr1 : r = 1
      · subst hr1
        have hpc5b : s5b.pc = 0x1258#64 := by
          simp only [s5b, SymState.toState_pc, fSymChk1.res, E.eval, CmpOp.eval, hs5_x8]; decide
        have hst6 := symRun_reloc fSymL1 fIndepL1 codeAt_fL1 s5b hpc5b trivial
        have hcomb1 :
            (((hMsgW1 ans >>> (4 : Nat)) &&& 31#64) ||| ((hMsgW1 ans &&& 3#64) <<< (5 : Nat))) =
              BitVec.ofNat 64 (openOf gd 1) := by
          have hl0 := leaf_field ans 0 (by omega)
          have hhi3 : hMsgW1 ans &&& 3#64 = BitVec.ofNat 64 (gd.uIdx.val % 4) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, show (3#64 : Word).toNat = 2 ^ 2 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, hgu]
            unfold hMsgW1 extractUIdx
            simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one,
              Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 4)]
            have hA := ans.isLt
            generalize ans.toNat = A at *
            omega
          simp only [Nat.reduceMul, Nat.add_zero] at hl0
          rw [hl0, hhi3, bv_or_shift_eq_add (by have := (extractLeaf ans ⟨0, by decide⟩).isLt; unfold BGS_T at this; omega)
            (by decide) (by omega), openOf]
          have hoop : openOwnerNat gd 1 = (gd.leaves ⟨0, by decide⟩).val + 32 * (gd.uIdx.val % 4) := by
            simp [openOwnerNat, BGS_R]
          rw [hoop, hgl]
          apply congrArg (BitVec.ofNat 64)
          simp only [Nat.reducePow]; omega
        refine ⟨9, 9, _, by omega, by omega, Steps.of_eq (hst5b.trans hst6) rfl rfl, ?_, ?_, ?_,
          hregs5b.trans (SymState.regsPreserved fPresL1 s5b _) (by decide) (by decide),
          fun a => (SymState.memEq_of_nil fMemNilL1 s5b _ a).trans (hmem5b a)⟩
        · simp only [SymState.toState_pc, fSymL1.res, E.eval]; decide
        · simp only [SymState.toState_getReg, fSymL1.res, RegFile.get, E.eval, BinOp.eval, hs5b_x27,
            show (4#64 : Word).toNat % 64 = 4 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl, hcomb1]
        · simp [fSymL1.res, RegFile.get, E.eval, bgsLayerOwners, BGS_O_MID]
      · have hr2 : 2 ≤ r := by omega
        have hne1 : BitVec.ofNat 64 r ≠ 1#64 := by
          intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hr1 this
        have hpc5b : s5b.pc = 0x1228#64 := by
          simp only [s5b, SymState.toState_pc, fSymChk1.res, E.eval, CmpOp.eval, hs5_x8, hne1,
            beq_iff_eq, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
        have hst6 := symRun_reloc fSymGe2 fIndepGe2 codeAt_fGe2 s5b hpc5b trivial
        have hm5 : (BitVec.ofNat 64 r <<< (2 : Nat)) + BitVec.ofNat 64 r = BitVec.ofNat 64 (5 * r) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
            bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          omega
        have hshA : ((BitVec.ofNat 64 (5 * r) + 0xffffffffffffffff#64).toNat % 64) = 4 + 5 * (r - 1) := by
          rw [BgsOwnerBase.bv_ofNat_sub1_small (by omega) (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
        have hshB : ((BitVec.ofNat 64 (5 * r) + 0xfffffffffffffffa#64).toNat % 64) = 4 + 5 * (r - 2) := by
          have e6 : (0xfffffffffffffffa#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 6) := rfl
          rw [e6, bv_ofNat_add_neg_nat (by omega) (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
        have hcomb2 :
            (((hMsgW1 ans >>> (4 + 5 * (r - 1))) &&& 31#64) |||
              (((hMsgW1 ans >>> (4 + 5 * (r - 2))) &&& 3#64) <<< (5 : Nat))) =
              BitVec.ofNat 64 (openOf gd r) := by
          have hl1 := leaf_field ans (r - 1) (by omega)
          have hl2 := leaf_field ans (r - 2) (by omega)
          have hr2_lt : r - 2 < BGS_R := by unfold BGS_R; omega
          have hhi3 : ((hMsgW1 ans >>> (4 + 5 * (r - 2))) &&& 3#64) =
              BitVec.ofNat 64 ((gd.leaves ⟨r - 2, hr2_lt⟩).val % 4) := by
            rw [show (3#64 : Word) = 31#64 &&& 3#64 from rfl, ← BitVec.and_assoc, hl2]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, show (3#64 : Word).toNat = 2 ^ 2 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod,
              bv_ofNat_toNat_of_lt (by have := (extractLeaf ans ⟨r - 2, by omega⟩).isLt; unfold BGS_T at this; omega),
              BitVec.toNat_ofNat, hgl,
              Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
          rw [hl1, hhi3, bv_or_shift_eq_add
            (by have := (extractLeaf ans ⟨r - 1, by omega⟩).isLt; unfold BGS_T at this; omega)
            (by decide) (by omega), openOf, openOwnerNat_ge2 gd hr2 hr, hgl]
          apply congrArg (BitVec.ofNat 64)
          simp only [Nat.reducePow]; omega
        refine ⟨14, 14, _, by omega, by omega, Steps.of_eq (hst5b.trans hst6) rfl rfl, ?_, ?_, ?_,
          hregs5b.trans (SymState.regsPreserved fPresGe2 s5b _) (by decide) (by decide),
          fun a => (SymState.memEq_of_nil fMemNilGe2 s5b _ a).trans (hmem5b a)⟩
        · simp only [SymState.toState_pc, fSymGe2.res, E.eval]; decide
        · simp only [SymState.toState_getReg, fSymGe2.res, RegFile.get, E.eval, BinOp.eval, hs5b_x27, hs5b_x8,
            show (2#64 : Word).toNat % 64 = 2 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl, hm5, hshA, hshB]
          exact hcomb2
        · simp [fSymGe2.res, RegFile.get, E.eval, bgsLayerOwners, BGS_O_MID, hr0]
  obtain ⟨k6, c6, s6, hk6, hc6, hst6, hpc6, hs6_x22, hs6_x24, hregs6, hmem6⟩ := hOpen
  have hs6_x8 : s6.getReg .x8 = BitVec.ofNat 64 r := (hregs6 .x8 (by decide)).trans hs5_x8
  have hs6_x27 : s6.getReg .x27 = hMsgW1 ans := (hregs6 .x27 (by decide)).trans hs5_x27
  -- 6. target leaf, `gp = 0` (`bo_leaf`)
  have hst7 := symRun_reloc fSymLf fIndepLf codeAt_fLf s6 hpc6 trivial
  set s7 := fSymLf.res.st.toState s6 (fSymLf.res.pc.eval s6 + (0x127c#64 - 0x1000#64))
  have hregs7 : RegsPreserved [.x3, .x7, .x23] s6 s7 := SymState.regsPreserved fPresLf s6 _
  have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil fMemNilLf s6 _
  have hm5_7 : (BitVec.ofNat 64 r <<< (2 : Nat)) + BitVec.ofNat 64 r = BitVec.ofNat 64 (5 * r) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hsh7 : (BitVec.ofNat 64 (5 * r) + 4#64).toNat % 64 = 4 + 5 * r := by
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hm07 : MemEqOutside [(0x1300, 0x1308)] s s7 := fun a ha => by
    rw [hmem7, hmem6, hmem5]; exact hm04 a ha
  refine ⟨4 + 1 + 1 + k4 + 1 + k6 + 6, 4 + 1 + 1 + c4 + 1 + c6 + 6, s7, by omega, by omega,
    Steps.of_eq (hst1.trans (hst2.trans (hst3.trans (hst4.trans (hst5.trans (hst6.trans hst7))))))
      (by simp [fSymAddr.res, fSymBr.res, fSymLf.res]; omega) (by simp [fSymAddr.res, fSymBr.res, fSymLf.res]; omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm07⟩
  · simp only [s7, SymState.toState_pc, fSymLf.res, E.eval]; decide
  · simp [s7, fSymLf.res, RegFile.get, E.eval]
  · rw [hregs7 .x22 (by decide), hs6_x22]
  · simp only [s7, SymState.toState_getReg, fSymLf.res, RegFile.get, E.eval, BinOp.eval, hs6_x27, hs6_x8,
      show (2#64 : Word).toNat % 64 = 2 from rfl, hm5_7, hsh7]
    rw [leaf_field ans r hr]
    simp only [targetOf, dif_pos hrR, hgl]
  · rw [hregs7 .x24 (by decide), hs6_x24]
  · intro j
    have hcw : layerCw gd r = bgsUnrank rank := by simp only [layerCw, dif_pos hrR, d180Unrank, rank]
    rw [hcw, ← hdig4 j]
    exact congrArg BitVec.toNat (getByte_of_getMem (by rw [hmem7, hmem6, hmem5]))
  · intro rg hrg
    rw [hregs7 rg (fun h => hrg (by simp at h; rcases h with rfl | rfl | rfl <;> decide)),
      hregs6 rg (fun h => hrg (by simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)),
      hregs5 rg (by simp), hreg4 rg hrg]


/-! ### 6. One layer and the layer loop -/

def layerClob : List Reg :=
  [.x1, .x3, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
   .x22, .x23, .x24, .x28, .x29, .x30, .x31]

def layerMem : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1308), (0x1600, 0x1700), (0x6000, 0x8000), (0x2a00, 0x2a10),
   (0x3000, 0x3120), (0x31c0, 0x3760), (SEL_LO - 128, SEL_LO)]

def LAYER_STEPS : Nat := 690 + OWN_STEPS * 128
def LAYER_CYCLES : Nat := 690 + OWN_CYCLES * 128

theorem tauMem_sub (layer : Nat) (hl : layer < 9) (wptr : Word) (hw : wptr = ADDR_RCUR ∨ wptr = ADDR_RNEXT) :
    ∀ x ∈ tauMem layer wptr ++ [(0x1300, 0x1308)], ∃ y ∈ layerMem, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  intro x hx
  have hwN := ptr_toNat wptr hw
  simp only [tauMem, ownerNarr, bgsBuildOwnerMem, bgsBuildOwnerScratchMem, BgsOwnerEdge.narrRange, SEL_LO,
    BgsOwnerEdge.narrLeafGuard, BgsOwnerEdge.narrEdge, SEL_BASE_toNat, List.cons_append, List.nil_append,
    List.append_assoc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  simp only [layerMem, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, SEL_LO]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega

theorem wPtr_even {r : Nat} (h : r % 2 = 0) : wPtr r = ADDR_RCUR := by unfold wPtr; rw [if_pos h]
theorem wPtr_odd {r : Nat} (h : r % 2 = 1) : wPtr r = ADDR_RNEXT := by unfold wPtr; rw [if_neg (by omega)]

theorem layer_ge (r : Nat) (hr : r < 9) :
    (!BitVec.slt (BitVec.ofNat 64 r + 0xffffffffffffffff#64) 0#64) = decide (1 ≤ r) := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem layer_body (skSeed : BitVec 128) (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hdec : decodeHMsgCarry ans = some (gd, carry))
    (r : Nat) (rNext : Option (List (BitVec 256))) (s : MachineState)
    (hr : r < 9) (hrn : r = 8 ↔ rNext = none)
    (hpc : s.pc = 0x1204#64) (hsp : s.getReg .x2 = SEL_BASE) (hsk : SkSeedAt s skSeed) (hccap : CCapTableAt s)
    (hdp : BgsDpTableAt s) (hranks : RanksAt s ans)
    (htp : s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat) (hlay : s.getReg .x8 = BitVec.ofNat 64 r)
    (hs2 : s.getReg .x18 = rPtr r) (hs4 : s.getReg .x20 = BitVec.ofNat 64 (14 + 5 * r))
    (hs5 : s.getReg .x21 = wPtr r) (hs27 : s.getReg .x27 = hMsgW1 ans)
    (hrNext : ∀ rs, rNext = some rs → rs.length = 128 ∧ RootArrayAt s (rPtr r) rs) :
    SimRun signImage s
      (bgsBuildLayerOwnersM skSeed gd.pos.toNat r rNext (openOf gd r) (targetOf gd r) (layerCw gd r)
        (bgsLayerOwners r) (bgsLayerOwners r) [] [])
      LAYER_STEPS
      (fun t res c =>
        (if r = 0 then t.pc = 0x12ec#64 else t.pc = 0x1204#64) ∧
        res.1.length = bgsLayerOwners r ∧ RootArrayAt t (wPtr r) res.1 ∧
        res.2.length = 6 ∧ (∀ j, j < 6 → NarrAt t (ownerSlot r j) (res.2.getD j 0)) ∧
        t.getReg .x18 = wPtr r ∧ t.getReg .x22 = BitVec.ofNat 64 (openOf gd r) ∧
        (1 ≤ r → t.getReg .x8 = BitVec.ofNat 64 (r - 1) ∧ t.getReg .x20 = BitVec.ofNat 64 (14 + 5 * (r - 1)) ∧
          t.getReg .x21 = wPtr (r - 1)) ∧
        RegsPreserved layerClob s t ∧ MemEqOutside (tauMem r (wPtr r) ++ [(0x1300, 0x1308)]) s t ∧
        c.steps ≤ LAYER_STEPS ∧ c.cycles ≤ LAYER_CYCLES) := by
  obtain ⟨hgu, hgl, hgr⟩ := gd_fields hdec
  obtain ⟨kp, cp, s7, hkp, hcp, hstP, hpc7, hx3, hx22, hx23, hx24, hdig7, hregs7, hmem7⟩ :=
    layer_prefix ans gd carry hdec r hr s hpc hdp hranks hlay hs27
  have hwc := wPtr_cases r
  have hrR : r < BGS_R := hr
  have hn128 : bgsLayerOwners r ≤ 128 := by unfold bgsLayerOwners BGS_O BGS_O_MID; split_ifs <;> omega
  have hn1 : 1 ≤ bgsLayerOwners r := by unfold bgsLayerOwners BGS_O BGS_O_MID; split_ifs <;> omega
  have hopen : openOf gd r < bgsLayerOwners r := by
    unfold openOf bgsLayerOwners
    by_cases h0 : r = 0
    · rw [if_pos h0]; subst h0; exact gd.uIdx.isLt
    · rw [if_neg h0]; unfold BGS_O_MID; exact openOwnerNat_lt gd r
  have htl : targetOf gd r < 32 := by unfold targetOf; rw [dif_pos hrR]; exact (gd.leaves _).isLt
  have hcw : ∀ j : Fin 6, (layerCw gd r j).val ≤ bgsCap j.val := fun j => by
    unfold layerCw; rw [dif_pos hrR]; exact d180Unrank_cap _ j
  have hrn0 : rNext = none → rPtr r = 0#64 := fun h => by
    have := hrn.mpr h; unfold rPtr; rw [if_pos this]
  have hrn1 : ∀ rs, rNext = some rs → rs.length = 128 ∧ (rPtr r = ADDR_RNEXT ∨ rPtr r = ADDR_RCUR) ∧
      rPtr r ≠ wPtr r := by
    intro rs hrs
    have h8 : r ≠ 8 := fun h => by rw [hrn.mp h] at hrs; cases hrs
    refine ⟨(hrNext rs hrs).1, ?_, ?_⟩
    · unfold rPtr; rw [if_neg h8]; rcases wPtr_cases (r + 1) with h | h <;> simp [h]
    · unfold rPtr; rw [if_neg h8]; exact wPtr_succ_ne r
  have hrg7 : ∀ rg, rg ∉ prefClob → s7.getReg rg = s.getReg rg := fun rg h => hregs7 rg h
  have hlow7 : ∀ a : Word, (a.toNat < 0x1300 ∨ 0x1308 ≤ a.toNat) → s7.getMem a = s.getMem a := fun a ha =>
    hmem7 a (fun r' hr' => by simp at hr'; subst hr'; simpa using ha)
  have hTau := tau_loop skSeed gd.pos.toNat r (openOf gd r) (targetOf gd r) (bgsLayerOwners r) (layerCw gd r)
    rNext (rPtr r) (wPtr r) gd.pos.isLt hr hn128 hopen htl hcw hwc hrn0 hrn1 (bgsLayerOwners r) [] [] s7 hn1
    (by simp) (by simp) hpc7 ((hrg7 .x2 (by decide)).trans hsp) hx3 ((hrg7 .x4 (by decide)).trans htp)
    ((hrg7 .x8 (by decide)).trans hlay) ((hrg7 .x18 (by decide)).trans hs2)
    (by rw [hrg7 .x20 (by decide), hs4]; unfold BgsOwnerEdge.narrEdge; rfl)
    ((hrg7 .x21 (by decide)).trans hs5) hx22 hx23 hx24
    ⟨(hlow7 _ (by left; decide)).trans hsk.1, (hlow7 _ (by left; decide)).trans hsk.2⟩
    (fun j hj => by
      rw [← hccap j hj]; apply getByte_of_getMem; apply hlow7; right
      rw [alignToDword_toNat]
      have : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
        simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; omega)
    hdig7
    (fun rs hrs i hi => by
      obtain ⟨hlen, hp, _⟩ := hrn1 rs hrs
      have hp' : rPtr r = ADDR_RCUR ∨ rPtr r = ADDR_RNEXT := by rcases hp with h | h <;> simp [h]
      have hb := (hrNext rs hrs).2 i hi
      have hk : ∀ off, off < 24 → s7.getMem (rPtr r + BitVec.ofNat 64 (32 * i + off)) =
          s.getMem (rPtr r + BitVec.ofNat 64 (32 * i + off)) := fun off hoff => by
        apply hlow7; right; rw [ptr_off_toNat hp' (by omega)]; rcases ptr_toNat _ hp' with h | h <;> omega
      have h0 := hk 0 (by omega); simp only [Nat.add_zero] at h0
      exact ⟨h0.trans hb.1, (hk 8 (by omega)).trans hb.2.1, (hk 16 (by omega)).trans hb.2.2⟩)
    (fun i hi => by simp at hi)
  have hRun := SimRun.steps_then hstP hTau
  have hmulS : OWN_STEPS * bgsLayerOwners r ≤ OWN_STEPS * 128 := Nat.mul_le_mul_left _ hn128
  have hmulC : OWN_CYCLES * bgsLayerOwners r ≤ OWN_CYCLES * 128 := Nat.mul_le_mul_left _ hn128
  refine (SimRun.then_steps_var (M := 9) hRun ?_).conseq (by unfold LAYER_STEPS; omega) (fun _ _ _ h _ => h)
  · rintro t res c ⟨c', ⟨htpc, hr1, hr2, hr3, hr4, hregsT, hmemT, hcs, hcc⟩, _, rfl⟩ _
    have hrt : ∀ rg, rg ∉ tauClob → rg ∉ prefClob → t.getReg rg = s.getReg rg := fun rg h1 h2 =>
      (hregsT rg h1).trans (hrg7 rg h2)
    have ht21 : t.getReg .x21 = wPtr r := (hrt .x21 (by decide) (by decide)).trans hs5
    -- swap the root arrays
    have hstS := symRun_reloc fSymSwap fIndepSwap codeAt_fSwap t htpc trivial
    set t1 := fSymSwap.res.st.toState t (fSymSwap.res.pc.eval t + (0x12c8#64 - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x18] t t1 := SymState.regsPreserved fPresSwap t _
    have hmem1 : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil fMemNilSwap t _
    have ht1_18 : t1.getReg .x18 = wPtr r := by simp [t1, fSymSwap.res, RegFile.get, E.eval, ht21]
    have ht1_5 : t1.getReg .x5 = 24576#64 := by simp [t1, fSymSwap.res, RegFile.get, E.eval]
    have hSw : ∃ (k2 : Nat) (t2 : MachineState), k2 ≤ 2 ∧ Steps signImage t1 k2 k2 t2 ∧ t2.pc = 0x12e0#64 ∧
        t2.getReg .x21 = (if r % 2 = 0 then ADDR_RNEXT else ADDR_RCUR) ∧
        RegsPreserved [.x21] t1 t2 ∧ (∀ a, t2.getMem a = t1.getMem a) := by
      by_cases hev : r % 2 = 0
      · have hw0 : wPtr r = ADDR_RCUR := wPtr_even hev
        have hpc1 : t1.pc = 0x12d4#64 := by
          simp only [t1, SymState.toState_pc, fSymSwap.res, E.eval, CmpOp.eval, ht21, hw0]; decide
        have hst := symRun_reloc fSymNxt fIndepNxt codeAt_fNxt t1 hpc1 trivial
        refine ⟨2, _, by omega, hst, ?_, ?_, SymState.regsPreserved fPresNxt t1 _, SymState.memEq_of_nil fMemNilNxt t1 _⟩
        · simp only [SymState.toState_pc, fSymNxt.res, E.eval]; decide
        · rw [if_pos hev]; simp [fSymNxt.res, RegFile.get, E.eval, ht1_5]; rfl
      · have hw1 : wPtr r = ADDR_RNEXT := wPtr_odd (by omega)
        have hpc1 : t1.pc = 0x12dc#64 := by
          simp only [t1, SymState.toState_pc, fSymSwap.res, E.eval, CmpOp.eval, ht21, hw1]; decide
        have hst := symRun_reloc fSymCur fIndepCur codeAt_fCur t1 hpc1 trivial
        refine ⟨1, _, by omega, hst, ?_, ?_, SymState.regsPreserved fPresCur t1 _, SymState.memEq_of_nil fMemNilCur t1 _⟩
        · simp only [SymState.toState_pc, fSymCur.res, E.eval]; decide
        · rw [if_neg hev]; simp [fSymCur.res, RegFile.get, E.eval]; rfl
    obtain ⟨k2, t2, hk2, hst2, hpc2, ht2_21, hregs2, hmem2⟩ := hSw
    -- `s4 -= 5; s0 -= 1; bge s0, zero, sign_bgs_layer`
    have hstN := symRun_reloc fSymNext fIndepNext codeAt_fNext t2 hpc2 trivial
    set t3 := fSymNext.res.st.toState t2 (fSymNext.res.pc.eval t2 + (0x12e0#64 - 0x1000#64))
    have hregs3 : RegsPreserved [.x8, .x20] t2 t3 := SymState.regsPreserved fPresNext t2 _
    have hmem3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil fMemNilNext t2 _
    have ht2_8 : t2.getReg .x8 = BitVec.ofNat 64 r := by
      rw [hregs2 .x8 (by decide), hregs1 .x8 (by decide), hrt .x8 (by decide) (by decide), hlay]
    have ht2_20 : t2.getReg .x20 = BitVec.ofNat 64 (14 + 5 * r) := by
      rw [hregs2 .x20 (by decide), hregs1 .x20 (by decide), hrt .x20 (by decide) (by decide), hs4]
    have hmem_t3 : ∀ a, t3.getMem a = t.getMem a := fun a => by rw [hmem3, hmem2, hmem1]
    refine ⟨3 + k2 + 3, 3 + k2 + 3, t3, by omega,
      Steps.of_eq (hstS.trans (hst2.trans hstN)) (by simp [fSymSwap.res, fSymNext.res]; omega)
        (by simp [fSymSwap.res, fSymNext.res]; omega), ?_⟩
    refine ⟨?_, hr1, ?_, hr3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hge := layer_ge r hr
      by_cases h0 : r = 0
      · rw [if_pos h0]; subst h0
        simp only [t3, SymState.toState_pc, fSymNext.res, E.eval, CmpOp.eval, BinOp.eval, ht2_8]; decide
      · rw [if_neg h0]
        simp only [t3, SymState.toState_pc, fSymNext.res, E.eval, CmpOp.eval, BinOp.eval, ht2_8, hge,
          show 1 ≤ r by omega, decide_true, ↓reduceIte]
        decide
    · intro i hi
      have hb := hr2 i hi
      exact ⟨(hmem_t3 _).trans hb.1, (hmem_t3 _).trans hb.2.1, (hmem_t3 _).trans hb.2.2⟩
    · intro j hj
      have hb := hr4 j hj
      exact ⟨(hmem_t3 _).trans hb.1, (hmem_t3 _).trans hb.2.1, (hmem_t3 _).trans hb.2.2⟩
    · rw [hregs3 .x18 (by decide), hregs2 .x18 (by decide), ht1_18]
    · rw [hregs3 .x22 (by decide), hregs2 .x22 (by decide), hregs1 .x22 (by decide), hregsT .x22 (by decide), hx22]
    · intro h1
      refine ⟨?_, ?_, ?_⟩
      · have e : t3.getReg .x8 = BitVec.ofNat 64 r + 0xffffffffffffffff#64 := by
          simp only [t3, SymState.toState_getReg, fSymNext.res, RegFile.get, E.eval, BinOp.eval, ht2_8]
        rw [e, BgsOwnerBase.bv_ofNat_sub1_small h1 (by omega)]
      · have e : t3.getReg .x20 = BitVec.ofNat 64 (14 + 5 * r) + 0xfffffffffffffffb#64 := by
          simp only [t3, SymState.toState_getReg, fSymNext.res, RegFile.get, E.eval, BinOp.eval, ht2_20]
        have e5 : (0xfffffffffffffffb#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 5) := rfl
        rw [e, e5, bv_ofNat_add_neg_nat (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      · rw [hregs3 .x21 (by decide), ht2_21]
        by_cases hev : r % 2 = 0
        · rw [if_pos hev, wPtr_odd (by omega)]
        · rw [if_neg hev, wPtr_even (by omega)]
    · intro rg hrg
      have h1 : rg ∉ [Reg.x8, .x20] := fun h => hrg (by simp at h; rcases h with rfl | rfl <;> decide)
      have h2 : rg ∉ [Reg.x21] := fun h => hrg (by simp at h; subst h; decide)
      have h3 : rg ∉ [Reg.x5, .x18] := fun h => hrg (by simp at h; rcases h with rfl | rfl <;> decide)
      have hsubT : ∀ x ∈ tauClob, x ∈ layerClob := by decide
      have hsubP : ∀ x ∈ prefClob, x ∈ layerClob := by decide
      rw [hregs3 rg h1, hregs2 rg h2, hregs1 rg h3, hrt rg (fun h => hrg (hsubT _ h)) (fun h => hrg (hsubP _ h))]
    · intro a ha
      rw [hmem_t3, hmemT a (fun r' hr' => ha r' (by simp only [List.mem_append]; left; exact hr')),
        hmem7 a (fun r' hr' => ha r' (by simp at hr'; subst hr'; simp))]
    · simp only [ExecCost.add]; unfold LAYER_STEPS; omega
    · simp only [ExecCost.add]; unfold LAYER_CYCLES; omega


/-! ### 7. The layer loop `sign_bgs_layer` (layers `r .. 0`) -/

/-- A `NARR` slot of a layer other than `r` survives one layer's frame. -/
theorem narr_keep_layer {s t : MachineState} {r s' j : Nat} {nd : Node} (hr : r < 9) (hs' : s' < 9) (hj : j < 6)
    (hne : s' ≠ r) (hm : MemEqOutside (tauMem r (wPtr r) ++ [(0x1300, 0x1308)]) s t)
    (h : NarrAt s (ownerSlot s' j) nd) : NarrAt t (ownerSlot s' j) nd := by
  refine narrAt_keep (ownerSlot_lt s' j hs' hj) hm ?_ h
  intro x hx
  have hwN := ptr_toNat (wPtr r) (wPtr_cases r)
  simp only [tauMem, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | hx | hx) | rfl
  · dsimp only; unfold ownerSlot BgsOwnerEdge.narrEdge BgsOwnerEdge.narrLeafGuard; split_ifs <;> omega
  · exact ownerSlot_disj r s' j hr hs' hj hne x hx
  · simp only [bgsBuildOwnerMem, bgsBuildOwnerScratchMem, SEL_BASE_toNat, SEL_LO, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    unfold ownerSlot BgsOwnerEdge.narrEdge BgsOwnerEdge.narrLeafGuard
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> split_ifs <;> omega
  · dsimp only; unfold ownerSlot BgsOwnerEdge.narrEdge BgsOwnerEdge.narrLeafGuard; split_ifs <;> omega

/-- Low memory (inputs, tables, `RANKS`) survives one layer's frame. -/
theorem low_keep_layer {s t : MachineState} {r : Nat} (hr : r < 9)
    (hm : MemEqOutside (tauMem r (wPtr r) ++ [(0x1300, 0x1308)]) s t) :
    ∀ a : Word, (a.toNat < 0x1000 ∨ (0x1308 ≤ a.toNat ∧ a.toNat < 0x1600)) → t.getMem a = s.getMem a := by
  intro a ha
  apply hm; intro x hx
  have hwN := ptr_toNat (wPtr r) (wPtr_cases r)
  simp only [tauMem, ownerNarr, bgsBuildOwnerMem, bgsBuildOwnerScratchMem, BgsOwnerEdge.narrRange,
    BgsOwnerEdge.narrLeafGuard, BgsOwnerEdge.narrEdge, SEL_BASE_toNat, SEL_LO, List.cons_append,
    List.nil_append, List.append_assoc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega

theorem tables_keep_layer {s t : MachineState} {r : Nat} {ans : BitVec 256} {skSeed : BitVec 128} (hr : r < 9)
    (hm : MemEqOutside (tauMem r (wPtr r) ++ [(0x1300, 0x1308)]) s t)
    (hsk : SkSeedAt s skSeed) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s) (hranks : RanksAt s ans) :
    SkSeedAt t skSeed ∧ CCapTableAt t ∧ BgsDpTableAt t ∧ RanksAt t ans := by
  have low := low_keep_layer hr hm
  refine ⟨⟨(low _ (by left; decide)).trans hsk.1, (low _ (by left; decide)).trans hsk.2⟩, ?_, ?_, ?_⟩
  · intro j hj; rw [← hccap j hj]; apply getByte_of_getMem; apply low; right
    have : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
      simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [alignToDword_toNat, this]; omega
  · intro m hm7 rem hrem
    have hE : BGS_E = 14 := rfl
    have ha : (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)).toNat = 0x1400 + (64 * m + 2 * rem) := by
      simp only [ADDR_DP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact (congrArg BitVec.toNat (getHalfword_of_getMem (low _ (by right; rw [alignToDword_toNat, ha]; omega)))).trans
      (hdp m hm7 rem hrem)
  · intro idx
    have hidx := idx.isLt; unfold BGS_R at hidx
    have ha : (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)).toNat = 0x1330 + 2 * idx.val := by
      simp only [ADDR_RANKS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact (congrArg BitVec.toNat (getHalfword_of_getMem (low _ (by right; rw [alignToDword_toNat, ha]; omega)))).trans
      (hranks idx)

/-- `NARR` signature nodes after one more layer: the old ones are kept, the new layer's 6 are appended. -/
theorem sig_append_layer {t : MachineState} {r : Nat} (hr : r < 9) {sigNodes ls : List Node}
    (hlen : sigNodes.length = 6 * (8 - r)) (hls : ls.length = 6)
    (hold : ∀ k, k < sigNodes.length → NarrAt t (BgsTree.narrOfBgs k) (sigNodes.getD k 0))
    (hnew : ∀ j, j < 6 → NarrAt t (ownerSlot r j) (ls.getD j 0)) :
    ∀ k, k < (sigNodes ++ ls).length → NarrAt t (BgsTree.narrOfBgs k) ((sigNodes ++ ls).getD k 0) := by
  intro k hk
  rw [List.length_append] at hk
  by_cases hkl : k < sigNodes.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hkl, ← List.getD_eq_getElem?_getD]
    exact hold k hkl
  · have hj : k - sigNodes.length < 6 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD,
      show k = 6 * (8 - r) + (k - sigNodes.length) by omega, narrOfBgs_ownerSlot r _ hr hj]
    rw [show 6 * (8 - r) + (k - sigNodes.length) - sigNodes.length = k - sigNodes.length by omega]
    exact hnew _ hj

theorem layer_loop (skSeed : BitVec 128) (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hdec : decodeHMsgCarry ans = some (gd, carry)) :
    ∀ (r : Nat) (rNext : Option (List (BitVec 256))) (sigNodes : List Node) (s : MachineState),
      r < 9 → (r = 8 ↔ rNext = none) → sigNodes.length = 6 * (8 - r) →
      s.pc = 0x1204#64 → s.getReg .x2 = SEL_BASE →
      SkSeedAt s skSeed → CCapTableAt s → BgsDpTableAt s → RanksAt s ans →
      s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat → s.getReg .x8 = BitVec.ofNat 64 r →
      s.getReg .x18 = rPtr r → s.getReg .x20 = BitVec.ofNat 64 (14 + 5 * r) → s.getReg .x21 = wPtr r →
      s.getReg .x27 = hMsgW1 ans →
      (∀ rs, rNext = some rs → rs.length = 128 ∧ RootArrayAt s (rPtr r) rs) →
      (∀ k, k < sigNodes.length → NarrAt s (BgsTree.narrOfBgs k) (sigNodes.getD k 0)) →
      SimRun signImage s (bgsSignLayersM skSeed gd (r + 1) rNext sigNodes) (LAYER_STEPS * (r + 1))
        (fun t res c =>
          t.pc = 0x12ec#64 ∧ res.1.length = 16 ∧ t.getReg .x18 = ADDR_RCUR ∧ RootArrayAt t ADDR_RCUR res.1 ∧
          t.getReg .x22 = BitVec.ofNat 64 gd.uIdx.val ∧ res.2.length = 54 ∧
          (∀ k, k < 54 → NarrAt t (BgsTree.narrOfBgs k) (res.2.getD k 0)) ∧
          RegsPreserved layerClob s t ∧ MemEqOutside layerMem s t ∧
          c.steps ≤ LAYER_STEPS * (r + 1) ∧ c.cycles ≤ LAYER_CYCLES * (r + 1)) := by
  intro r
  induction r with
  | zero =>
    intro rNext sigNodes s hr hrn hlen hpc hsp hsk hccap hdp hranks htp hlay hs2 hs4 hs5 hs27 hrNext hsig
    have hbody := layer_body skSeed ans gd carry hdec 0 rNext s hr hrn hpc hsp hsk hccap hdp hranks htp hlay hs2 hs4 hs5
      hs27 hrNext
    rw [bgsSignLayersM]
    refine (SimRun.bind hbody (m₂ := 0)
      (P₂ := fun t₀ res _ (t : MachineState) (a : List (BitVec 256) × List Node) (c : ExecCost) =>
        t = t₀ ∧ a = (res.1, sigNodes ++ res.2) ∧ c = ⟨0, 0, 0, 0⟩)
      (fun t₀ res c₁ _ _ => by
        obtain ⟨roots, ls⟩ := res
        exact SimRun.of_steps_val (roots, sigNodes ++ ls) (Steps.refl t₀))).conseq (by omega) ?_
    rintro t res c ⟨t₀, a, c₁, c₂, ⟨hpc0, hl1, hra, hl2, hnew, hx18, hx22, _, hregs, hmem, hcs, hcc⟩, _,
      ⟨ht, hres, hc2⟩, _, rfl⟩ _
    rw [ht, hres, hc2]
    simp only [if_pos rfl] at hpc0
    have hsig' : ∀ k, k < sigNodes.length → NarrAt t₀ (BgsTree.narrOfBgs k) (sigNodes.getD k 0) := by
      intro k hk
      have hk48 : k < 48 := by omega
      have hb := hsig k hk
      rw [show k = 6 * (8 - (8 - k / 6)) + k % 6 by omega,
        narrOfBgs_ownerSlot (8 - k / 6) (k % 6) (by omega) (by omega)] at hb ⊢
      exact narr_keep_layer (r := 0) (by omega) (by omega) (by omega) (by omega) hmem hb
    obtain ⟨hgu, _, _⟩ := gd_fields hdec
    refine ⟨hpc0, by simpa [bgsLayerOwners, BGS_O] using hl1, by rw [hx18]; rfl,
      by rw [show ADDR_RCUR = wPtr 0 from rfl]; exact hra, by rw [hx22]; simp [openOf, openOwnerNat], ?_,
      fun k hk => sig_append_layer (r := 0) (by omega) hlen hl2 hsig' hnew k (by simp [hlen, hl2]; omega),
      hregs, BgsOwnerBase.memEq_sub hmem (tauMem_sub 0 (by omega) _ (wPtr_cases 0)), ?_, ?_⟩
    · simp [hlen, hl2]
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega
  | succ r ih =>
    intro rNext sigNodes s hr hrn hlen hpc hsp hsk hccap hdp hranks htp hlay hs2 hs4 hs5 hs27 hrNext hsig
    have hbody := layer_body skSeed ans gd carry hdec (r + 1) rNext s hr hrn hpc hsp hsk hccap hdp hranks htp hlay hs2 hs4
      hs5 hs27 hrNext
    rw [bgsSignLayersM]
    refine (SimRun.bind hbody (m₂ := LAYER_STEPS * (r + 1))
      (P₂ := fun t₀ res _ (t : MachineState) (a : List (BitVec 256) × List Node) (c : ExecCost) =>
        t.pc = 0x12ec#64 ∧ a.1.length = 16 ∧ t.getReg .x18 = ADDR_RCUR ∧ RootArrayAt t ADDR_RCUR a.1 ∧
        t.getReg .x22 = BitVec.ofNat 64 gd.uIdx.val ∧ a.2.length = 54 ∧
        (∀ k, k < 54 → NarrAt t (BgsTree.narrOfBgs k) (a.2.getD k 0)) ∧
        RegsPreserved layerClob t₀ t ∧ MemEqOutside layerMem t₀ t ∧
        c.steps ≤ LAYER_STEPS * (r + 1) ∧ c.cycles ≤ LAYER_CYCLES * (r + 1))
      (fun t₀ res c₁ hP _ => ?_)).conseq (by have := Nat.mul_add_one LAYER_STEPS (r + 1); omega) ?_
    · obtain ⟨roots, ls⟩ := res
      obtain ⟨hpc0, hl1, hra, hl2, hnew, hx18, hx22, hdec1, hregs, hmem, _, _⟩ := hP
      obtain ⟨hx8', hx20', hx21'⟩ := hdec1 (by omega)
      simp only [show r + 1 ≠ 0 by omega, if_false] at hpc0
      have h8 : r ≠ 8 := by omega
      obtain ⟨hsk', hccap', hdp', hranks'⟩ := tables_keep_layer (r := r + 1) hr hmem hsk hccap hdp hranks
      have hsig' : ∀ k, k < sigNodes.length → NarrAt t₀ (BgsTree.narrOfBgs k) (sigNodes.getD k 0) := by
        intro k hk
        have hb := hsig k hk
        rw [show k = 6 * (8 - (8 - k / 6)) + k % 6 by omega,
          narrOfBgs_ownerSlot (8 - k / 6) (k % 6) (by omega) (by omega)] at hb ⊢
        exact narr_keep_layer (r := r + 1) hr (by omega) (by omega) (by omega) hmem hb
      exact ih (some roots) (sigNodes ++ ls) t₀ (by omega) (by simp; omega) (by simp [hlen, hl2]; omega) hpc0
        ((hregs .x2 (by decide)).trans hsp) hsk' hccap' hdp' hranks' ((hregs .x4 (by decide)).trans htp)
        (by simpa using hx8') (by rw [hx18]; unfold rPtr; rw [if_neg h8])
        (by rw [hx20']; congr 2) (by simpa using hx21') ((hregs .x27 (by decide)).trans hs27)
        (fun rs hrs => by
          injection hrs with hrs; subst hrs
          refine ⟨by rw [hl1]; simp [bgsLayerOwners, BGS_O_MID], ?_⟩
          unfold rPtr; rw [if_neg h8]; exact hra)
        (sig_append_layer hr hlen hl2 hsig' hnew)
    · rintro t res c ⟨t₀, a, c₁, c₂, ⟨_, _, _, _, _, _, _, _, hregs₁, hmem₁, hcs₁, hcc₁⟩, _,
        ⟨hpc, hl1, hx18, hra, hx22, hl2, hnarr, hregs₂, hmem₂, hcs₂, hcc₂⟩, _, rfl⟩ _
      refine ⟨hpc, hl1, hx18, hra, hx22, hl2, hnarr, hregs₁.trans hregs₂ (fun _ h => h) (fun _ h => h),
        fun x hx => (hmem₂ x hx).trans (BgsOwnerBase.memEq_sub hmem₁ (tauMem_sub (r + 1) hr _ (wPtr_cases _)) x hx), ?_, ?_⟩ <;>
        simp only [ExecCost.add] <;>
        (have := Nat.mul_add_one LAYER_STEPS (r + 1); have := Nat.mul_add_one LAYER_CYCLES (r + 1); omega)


theorem getD_app_left {α : Type} (l l' : List α) (d : α) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_app_right {α : Type} (l l' : List α) (d : α) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

/-! ### 8. The whole forest: `bgsSignFtsM` (layers + merged forest Merkle tree) -/

def ftsMem : List (Nat × Nat) :=
  layerMem ++ [(0x3000 + 32 * 139, 0x3000 + 32 * 142 + 24), (0x2a40, 0x2a78)]

def FTS_STEPS : Nat := LAYER_STEPS * 9 + 884
def FTS_CYCLES : Nat := LAYER_CYCLES * 9 + 2732

theorem fts_spec (skSeed : BitVec 128) (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hdec : decodeHMsgCarry ans = some (gd, carry))
    (s : MachineState) (hpc : s.pc = 0x1204#64) (hsp : s.getReg .x2 = SEL_BASE)
    (hsk : SkSeedAt s skSeed) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s) (hranks : RanksAt s ans)
    (htp : s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat) (hlay : s.getReg .x8 = 8#64)
    (hs2 : s.getReg .x18 = 0#64) (hs4 : s.getReg .x20 = 54#64) (hs5 : s.getReg .x21 = 0x7000#64)
    (hs27 : s.getReg .x27 = hMsgW1 ans) :
    SimRun signImage s (bgsSignFtsM skSeed gd) FTS_STEPS
      (fun t res c =>
        t.pc = 0x1410#64 ∧ BgsMerkleReduce.ChildAt t res.1.1 res.1.2 ∧ res.2.length = 58 ∧
        (∀ k, k < 58 → NarrAt t (BgsTree.narrOfBgs k) (res.2.getD k 0)) ∧
        t.getReg .x2 = SEL_BASE ∧ t.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat ∧
        RegsPreserved (layerClob ++ BgsMerkleReduce.uLvlClob) s t ∧ MemEqOutside ftsMem s t ∧
        c.steps ≤ FTS_STEPS ∧ c.cycles ≤ FTS_CYCLES) := by
  have hL := layer_loop skSeed ans gd carry hdec 8 none [] s (by omega) (by simp) rfl hpc hsp hsk hccap hdp hranks htp
    hlay (by rw [hs2]; rfl) hs4 (by rw [hs5]; rfl) hs27 (fun _ h => by cases h) (fun k hk => by simp at hk)
  unfold bgsSignFtsM
  refine (SimRun.bind hL (m₂ := 884)
    (P₂ := fun t₀ a _ (t : MachineState) (res : (Node × Node) × List Node) (c : ExecCost) =>
      t.pc = 0x1410#64 ∧ BgsMerkleReduce.ChildAt t res.1.1 res.1.2 ∧ res.2.length = 58 ∧
      (∀ k, k < 58 → NarrAt t (BgsTree.narrOfBgs k) (res.2.getD k 0)) ∧
      RegsPreserved BgsMerkleReduce.uLvlClob t₀ t ∧
      MemEqOutside (BgsMerkleReduce.uLvlMem ADDR_RCUR) t₀ t ∧ c.steps ≤ 884 ∧ c.cycles ≤ 2732)
    (fun t₀ a c₁ hP _ => ?_)).conseq (by unfold FTS_STEPS; omega) ?_
  · obtain ⟨roots, sig⟩ := a
    obtain ⟨hpc0, hl1, hx18, hra, hx22, hl2, hnarr, hregs, hmem, _, _⟩ := hP
    dsimp only at hl1 hl2 hnarr hra
    have hR := BgsMerkleReduce.bgsMerkleReduce_spec gd.pos.toNat gd.uIdx.val roots ADDR_RCUR t₀ gd.uIdx.isLt hl1
      (Or.inr rfl) hpc0
      (by rw [hregs .x4 (by decide), htp]; unfold bgsWord1; have := gd.pos.isLt; congr 1; simp; omega)
      hx18 hx22 hra
    dsimp only
    refine (SimRun.bind hR (m₂ := 0)
      (P₂ := fun t₁ b _ (t : MachineState) (res : (Node × Node) × List Node) (c : ExecCost) =>
        t = t₁ ∧ c = ⟨0, 0, 0, 0⟩ ∧
        res = ((merkleNodeOf (b.1.getD 0 0), merkleNodeOf (b.1.getD 1 0)),
          sig ++ b.2 ++ [merkleNodeOf (b.1.getD (gd.uIdx.val / 2 ^ (BGS_U - 1) ^^^ 1) 0)]))
      (fun t₁ b c₂ _ _ => by
        obtain ⟨top2, uAuth⟩ := b
        exact (SimRun.of_steps_val _ (Steps.refl t₁)).conseq le_rfl
          (fun _ _ _ ⟨h1, h2, h3⟩ _ => ⟨h1, h3, h2⟩))).conseq (by have := BgsMerkleReduce.uLvlSteps_three; omega) ?_
    rintro t res c ⟨t₁, b, c₂, c₃, ⟨hpc1, hb1, hb2, hauth, hlast, hchild, hregs1, hmem1, hcs, hcc, _, _⟩, _,
      ⟨ht, hc3, hres⟩, _, rfl⟩ _
    subst ht; subst hc3; subst hres
    have hU : BgsMerkleReduce.uLvlMem ADDR_RCUR = [(0x1000, 0x1040), (0x1200, 0x1220), (0x7000, 0x8000),
        (0x3000 + 32 * 139, 0x3000 + 32 * 142 + 24), (0x2a40, 0x2a78)] := rfl
    have hkeep : ∀ k, k < 54 → NarrAt t (BgsTree.narrOfBgs k) (sig.getD k 0) := by
      intro k hk
      have hj : BgsTree.narrOfBgs k ≤ 58 := by
        unfold BgsTree.narrOfBgs BgsTree.narrEdge BgsTree.narrLeafGuard; split_ifs <;> omega
      refine narrAt_keep (by unfold N_NARR; omega) hmem1 ?_ (hnarr k hk)
      intro x hx
      rw [hU] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega
    refine ⟨hpc1, hchild, by simp [hl2, hb2], ?_, hregs1, hmem1, ?_, ?_⟩
    rotate_left
    · simp only [ExecCost.add]; have := BgsMerkleReduce.uLvlSteps_three; omega
    · simp only [ExecCost.add]; have := BgsMerkleReduce.uLvlCycles_three; omega
    intro k hk
    by_cases h54 : k < 54
    · rw [List.append_assoc, getD_app_left sig _ 0 k (by omega)]
      exact hkeep k h54
    · have hk' : k - 54 < 4 := by omega
      rw [List.append_assoc, getD_app_right sig _ 0 k (by omega), hl2]
      have hn : BgsTree.narrOfBgs k = BgsOwnerEdge.narrForestAuth (k - 54) := by
        unfold BgsTree.narrOfBgs BgsTree.narrForestAuth BgsOwnerEdge.narrForestAuth; rw [if_neg h54]
      rw [hn]
      by_cases h3 : k - 54 < 3
      · rw [getD_app_left b.2 _ 0 (k - 54) (by omega)]; exact hauth _ h3
      · rw [getD_app_right b.2 _ 0 (k - 54) (by omega), hb2, show k - 54 = 3 by omega]
        simpa [BGS_U] using hlast
  · rintro t res c ⟨t₀, a, c₁, c₂, ⟨_, _, _, _, _, _, _, hregs₀, hmem₀, hcs₀, hcc₀⟩, _,
      ⟨hpc, hch, hl, hn, hregs₁, hmem₁, hcs₁, hcc₁⟩, _, rfl⟩ _
    refine ⟨hpc, hch, hl, hn, ?_, ?_, hregs₀.trans hregs₁ (by intro r hr; simp [hr]) (by intro r hr; simp [hr]),
      ?_, ?_, ?_⟩
    · rw [hregs₁ .x2 (by decide), hregs₀ .x2 (by decide), hsp]
    · rw [hregs₁ .x4 (by decide), hregs₀ .x4 (by decide), htp]
    · intro x hx
      have h1 : ∀ r ∈ layerMem, x.toNat < r.1 ∨ r.2 ≤ x.toNat := fun r hr => hx r (by simp [ftsMem, hr])
      refine (hmem₁ x ?_).trans (hmem₀ x h1)
      intro r hr
      rw [show BgsMerkleReduce.uLvlMem ADDR_RCUR = [(0x1000, 0x1040), (0x1200, 0x1220), (0x7000, 0x8000),
        (0x3000 + 32 * 139, 0x3000 + 32 * 142 + 24), (0x2a40, 0x2a78)] from rfl] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h1 _ (by simp [layerMem])
      · exact h1 _ (by simp [layerMem])
      · have := h1 (0x6000, 0x8000) (by simp [layerMem]); simp only at this ⊢; omega
      · exact hx _ (by simp [ftsMem])
      · exact hx _ (by simp [ftsMem])
    · simp only [ExecCost.add]; unfold FTS_STEPS; omega
    · simp only [ExecCost.add]; unfold FTS_CYCLES; omega

end ShrincsGolfCandidate.Bgs4.Machine.SignBgs
