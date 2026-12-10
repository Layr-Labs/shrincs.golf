import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers

/-!
# `M167_2832` HT Merkle Climb Loop Proof (`VfHtVerifyClimbLoop.lean`)

Proves lockstep `SimRun` refinement for `[182..227]` (`hv_mk_loop`) of `CODE_ht_verify`:
climbing `htClimbN ly` levels of the HT Merkle tree (`wireH`), matching
`Scheme.htVerifyClimbM` and preserving `lastRaw` in `ADDR_HOUT[0..31]` on each step.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimbLoop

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

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks for `[182..227]` -/

private def hvSibChk0 : List (BitVec 32) := sliceCode CODE_ht_verify 168 1
shrincs_block hvSymSibChk0 := symRun {} hvSibChk0 0x1000#64 4
private theorem hvIndepSibChk0 : allPcIndep hvSibChk0 = true := rfl
private theorem hvMemSibChk0   : hvSymSibChk0.res.st.mem = [] := rfl
private theorem hvPresSibChk0  : regFilePreserved [] hvSymSibChk0.res.st.regs = true := rfl

private def hvSibChkLy : List (BitVec 32) := sliceCode CODE_ht_verify 169 2
shrincs_block hvSymSibChkLy := symRun {} hvSibChkLy 0x1000#64 6
private theorem hvIndepSibChkLy : allPcIndep hvSibChkLy = true := rfl
private theorem hvMemSibChkLy   : hvSymSibChkLy.res.st.mem = [] := rfl
private theorem hvPresSibChkLy  : regFilePreserved [.x5] hvSymSibChkLy.res.st.regs = true := rfl

private def hvSibChk8 : List (BitVec 32) := sliceCode CODE_ht_verify 171 2
shrincs_block hvSymSibChk8 := symRun {} hvSibChk8 0x1000#64 6
private theorem hvIndepSibChk8 : allPcIndep hvSibChk8 = true := rfl
private theorem hvMemSibChk8   : hvSymSibChk8.res.st.mem = [] := rfl
private theorem hvPresSibChk8  : regFilePreserved [.x5] hvSymSibChk8.res.st.regs = true := rfl

private def hvSibTop : List (BitVec 32) := sliceCode CODE_ht_verify 173 3
shrincs_block hvSymSibTop := symRun {} hvSibTop 0x1000#64 6
private theorem hvIndepSibTop : allPcIndep hvSibTop = true := rfl
private theorem hvMemSibTop   : hvSymSibTop.res.st.mem = [] := rfl
private theorem hvPresSibTop  : regFilePreserved [.x5] hvSymSibTop.res.st.regs = true := rfl

private def hvSibAuth0 : List (BitVec 32) := sliceCode CODE_ht_verify 176 3
shrincs_block hvSymSibAuth0 := symRun {} hvSibAuth0 0x1000#64 6
private theorem hvIndepSibAuth0 : allPcIndep hvSibAuth0 = true := rfl
private theorem hvMemSibAuth0   : hvSymSibAuth0.res.st.mem = [] := rfl
private theorem hvPresSibAuth0  : regFilePreserved [.x5] hvSymSibAuth0.res.st.regs = true := rfl

private def hvSibNarr : List (BitVec 32) := sliceCode CODE_ht_verify 179 4
shrincs_block hvSymSibNarr := symRun {} hvSibNarr 0x1000#64 8
private theorem hvIndepSibNarr : allPcIndep hvSibNarr = true := rfl
private theorem hvMemSibNarr   : hvSymSibNarr.res.st.mem = [] := rfl
private theorem hvPresSibNarr  : regFilePreserved [.x5, .x6, .x24] hvSymSibNarr.res.st.regs = true := rfl

private def hvMkOrdChk : List (BitVec 32) := sliceCode CODE_ht_verify 183 2
shrincs_block hvSymMkOrdChk := symRun {} hvMkOrdChk 0x1000#64 6
private theorem hvIndepMkOrdChk : allPcIndep hvMkOrdChk = true := rfl
private theorem hvMemMkOrdChk   : hvSymMkOrdChk.res.st.mem = [] := rfl
private theorem hvPresMkOrdChk  : regFilePreserved [.x6] hvSymMkOrdChk.res.st.regs = true := rfl

private def hvMkOrdEven : List (BitVec 32) := sliceCode CODE_ht_verify 185 7
shrincs_block hvSymMkOrdEven := symRun {} hvMkOrdEven 0x1000#64 12
private theorem hvIndepMkOrdEven : allPcIndep hvMkOrdEven = true := rfl
private theorem hvMemMkOrdEven   : hvSymMkOrdEven.res.st.mem = [] := rfl
private theorem hvPresMkOrdEven  :
    regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] hvSymMkOrdEven.res.st.regs = true := rfl

private def hvMkOrdOdd : List (BitVec 32) := sliceCode CODE_ht_verify 192 6
shrincs_block hvSymMkOrdOdd := symRun {} hvMkOrdOdd 0x1000#64 10
private theorem hvIndepMkOrdOdd : allPcIndep hvMkOrdOdd = true := rfl
private theorem hvMemMkOrdOdd   : hvSymMkOrdOdd.res.st.mem = [] := rfl
private theorem hvPresMkOrdOdd  :
    regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] hvSymMkOrdOdd.res.st.regs = true := rfl

private def hvMkHash : List (BitVec 32) := sliceCode CODE_ht_verify 198 9
shrincs_block hvSymMkHash := symRun {} hvMkHash 0x1000#64 14
private theorem hvIndepMkHash : allPcIndep hvMkHash = true := rfl
private theorem hvMemMkHash   : hvSymMkHash.res.st.mem = [] := rfl
private theorem hvPresMkHash  : regFilePreserved [.x5, .x10, .x11, .x25] hvSymMkHash.res.st.regs = true := rfl

private def hvMkEnd : List (BitVec 32) := sliceCode CODE_ht_verify 209 5
shrincs_block hvSymMkEnd := symRun {} hvMkEnd 0x1000#64 10
private theorem hvIndepMkEnd : allPcIndep hvMkEnd = true := rfl
private theorem hvMemMkEnd   : hvSymMkEnd.res.st.mem = [] := rfl
private theorem hvPresMkEnd  : regFilePreserved [.x20, .x21, .x22, .x26] hvSymMkEnd.res.st.regs = true := rfl

def hvMkIterClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x20, .x21, .x22, .x24, .x25, .x26]

/-! ### Single Iteration of `hv_mk_loop` (`[182..227]`) -/

private theorem hv_mk_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hhmm : CodeAt image (base - 0x115c#64) CODE_hash_merge_m)
    (hhnm : HvRepCode image base)
    (ly tree k idx : Nat) (p : ParsedSig) (auth0 authTop cur : Node)
    (hly : ly < 4) (hk : k < htClimbN ly) (hidx : idx < 1024)
    (s : MachineState) (hsig : SigInMem s p)
    (ha0 : NodeAt s ADDR_AUTH0 auth0) (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 168))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx20 : s.getReg .x20 = nodeLo0 cur)
    (hx21 : s.getReg .x21 = nodeLo1 cur)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (nodeHiBit cur))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (htClimbN ly))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (htMerkleNarrOff ly + (if k = 0 then 0 else k - 1)))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 k) :
    let sib := (htAuthList p auth0 authTop ly).getD k 0
    let left := if idx % 2 = 0 then cur else sib
    let right := if idx % 2 = 0 then sib else cur
    let s8' := htMerkleNarrOff ly + (if k = 0 ∨ (ly = 3 ∧ k = 8) then (if k = 0 then 0 else k - 1) else k)
    SimRun image s
      (do let hv ← htNodeHashM ly tree (idx / 2) k left right
          pure (merkleNodeOf (htNodeExtra ly k) hv, hv)) (73 + 21 * htNodeExtra ly k)
      (fun t res c =>
        t.pc = (if k + 1 < htClimbN ly then base + BitVec.ofNat 64 (4 * 168) else base + BitVec.ofNat 64 (4 * 214)) ∧
        t.getReg .x20 = nodeLo0 res.1 ∧ t.getReg .x21 = nodeLo1 res.1 ∧
        t.getReg .x22 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x24 = BitVec.ofNat 64 s8' ∧
        t.getReg .x25 = BitVec.ofNat 64 (idx / 2) ∧
        t.getReg .x26 = BitVec.ofNat 64 (k + 1) ∧
        (ly = 3 ∧ k = 8 →
          t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = res.2.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = res.2.extractLsb' 192 64) ∧
        RegsPreserved hvMkIterClob s t ∧
        MemEqOutside [(0x1000, 0x1060)] s t ∧
        c.steps ≤ 73 + 21 * htNodeExtra ly k ∧ c.cycles ≤ 205 + 150 * htNodeExtra ly k ∧
        c.blocks = 1 + htNodeExtra ly k ∧ c.calls = 1 + htNodeExtra ly k) := by
  intro sib left right s8'
  have hcl9 : htClimbN ly ≤ 9 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hsubC0 : CodeAt image (base + BitVec.ofNat 64 (4 * 168)) hvSibChk0 := by
    simpa [hvSibChk0, sliceCode] using CodeAt.sub hcode 168 1 (by decide)
  have hsubCL : CodeAt image (base + BitVec.ofNat 64 (4 * 169)) hvSibChkLy := by
    simpa [hvSibChkLy, sliceCode] using CodeAt.sub hcode 169 2 (by decide)
  have hsubC8 : CodeAt image (base + BitVec.ofNat 64 (4 * 171)) hvSibChk8 := by
    simpa [hvSibChk8, sliceCode] using CodeAt.sub hcode 171 2 (by decide)
  have hsubST : CodeAt image (base + BitVec.ofNat 64 (4 * 173)) hvSibTop := by
    simpa [hvSibTop, sliceCode] using CodeAt.sub hcode 173 3 (by decide)
  have hsubSA : CodeAt image (base + BitVec.ofNat 64 (4 * 176)) hvSibAuth0 := by
    simpa [hvSibAuth0, sliceCode] using CodeAt.sub hcode 176 3 (by decide)
  have hsubSN : CodeAt image (base + BitVec.ofNat 64 (4 * 179)) hvSibNarr := by
    simpa [hvSibNarr, sliceCode] using CodeAt.sub hcode 179 4 (by decide)
  have hsubOC : CodeAt image (base + BitVec.ofNat 64 (4 * 183)) hvMkOrdChk := by
    simpa [hvMkOrdChk, sliceCode] using CodeAt.sub hcode 183 2 (by decide)
  have hsubOE : CodeAt image (base + BitVec.ofNat 64 (4 * 185)) hvMkOrdEven := by
    simpa [hvMkOrdEven, sliceCode] using CodeAt.sub hcode 185 7 (by decide)
  have hsubOO : CodeAt image (base + BitVec.ofNat 64 (4 * 192)) hvMkOrdOdd := by
    simpa [hvMkOrdOdd, sliceCode] using CodeAt.sub hcode 192 6 (by decide)
  have hsubMH : CodeAt image (base + BitVec.ofNat 64 (4 * 198)) hvMkHash := by
    simpa [hvMkHash, sliceCode] using CodeAt.sub hcode 198 9 (by decide)
  have hsubME : CodeAt image (base + BitVec.ofNat 64 (4 * 209)) hvMkEnd := by
    simpa [hvMkEnd, sliceCode] using CodeAt.sub hcode 209 5 (by decide)
  -- Step 1: `[182..196]` resolve sibling pointer `sibAddr` in `x5` and update `x24`
  have hsibSel : ∃ u1 : MachineState, ∃ stS : Nat, ∃ sibAddr : Word,
      stS ≤ 9 ∧ Steps image s stS stS u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 183) ∧
      u1.getReg .x5 = sibAddr ∧
      u1.getReg .x24 = BitVec.ofNat 64 s8' ∧
      NodeAt s sibAddr sib ∧
      accessValid sibAddr 8 = true ∧ accessValid (sibAddr + 8#64) 8 = true ∧ accessValid (sibAddr + 16#64) 8 = true ∧
      RegsPreserved [.x5, .x6, .x24] s u1 ∧ (∀ a, u1.getMem a = s.getMem a) := by
    have hstC0 := symRun_reloc hvSymSibChk0 hvIndepSibChk0 hsubC0 s hpc
      (by simp [Result.obligs, hvSymSibChk0.res, Oblig.all])
    set u0 := hvSymSibChk0.res.st.toState s _ with hu0
    have hregC0 : ∀ r, u0.getReg r = s.getReg r := fun r => SymState.regsPreserved hvPresSibChk0 s _ r (by simp)
    have hmemC0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil hvMemSibChk0 s _
    by_cases hk0 : k = 0
    · subst hk0
      have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 176) := by
        simp only [hu0, SymState.toState_pc, hvSymSibChk0.res, E.eval, CmpOp.eval, hx26,
          show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstSA := symRun_reloc hvSymSibAuth0 hvIndepSibAuth0 hsubSA u0 hu0pc
        (by simp [Result.obligs, hvSymSibAuth0.res, Oblig.all])
      set u1 := hvSymSibAuth0.res.st.toState u0 _ with hu1
      have hregSA : RegsPreserved [.x5] u0 u1 := SymState.regsPreserved hvPresSibAuth0 u0 _
      refine ⟨u1, 4, ADDR_AUTH0, by decide, Steps.of_eq (hstC0.trans hstSA)
          (by simp [hvSymSibChk0.res, hvSymSibAuth0.res]) (by simp [hvSymSibChk0.res, hvSymSibAuth0.res]),
        by simp only [hu1, SymState.toState_pc, hvSymSibAuth0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu1, hvSymSibAuth0.res, RegFile.get, E.eval, ADDR_AUTH0],
        by rw [hregSA .x24 (by decide), hregC0, hx24]; simp [s8'],
        by simpa only [sib, htAuthList_getD_0] using ha0,
        by decide, by decide, by decide,
        fun r hr => by rw [hregSA r (by intro h; apply hr; simp at h ⊢; subst h; simp), hregC0],
        fun a => by rw [SymState.memEq_of_nil hvMemSibAuth0, hmemC0]⟩
    · have hk_ne0 : (BitVec.ofNat 64 k == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hk0 this
      have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 169) := by
        simp only [hu0, SymState.toState_pc, hvSymSibChk0.res, E.eval, CmpOp.eval, hx26,
          hk_ne0, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstCL := symRun_reloc hvSymSibChkLy hvIndepSibChkLy hsubCL u0 hu0pc
        (by simp [Result.obligs, hvSymSibChkLy.res, Oblig.all])
      set u0a := hvSymSibChkLy.res.st.toState u0 _ with hu0a
      have hregCL : RegsPreserved [.x5] u0 u0a := SymState.regsPreserved hvPresSibChkLy u0 _
      have hmemCL : ∀ a, u0a.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil hvMemSibChkLy, hmemC0]
      have hnarrCase : ∀ (uN : MachineState) (stPre : Nat), stPre ≤ 5 →
          Steps image s stPre stPre uN → uN.pc = base + BitVec.ofNat 64 (4 * 179) →
          ¬(ly = 3 ∧ k = 8) → RegsPreserved [.x5] s uN → (∀ a, uN.getMem a = s.getMem a) →
          ∃ u1 : MachineState, ∃ stS : Nat, ∃ sibAddr : Word,
            stS ≤ 9 ∧ Steps image s stS stS u1 ∧ u1.pc = base + BitVec.ofNat 64 (4 * 183) ∧
            u1.getReg .x5 = sibAddr ∧ u1.getReg .x24 = BitVec.ofNat 64 s8' ∧ NodeAt s sibAddr sib ∧
            accessValid sibAddr 8 = true ∧ accessValid (sibAddr + 8#64) 8 = true ∧ accessValid (sibAddr + 16#64) 8 = true ∧
            RegsPreserved [.x5, .x6, .x24] s u1 ∧ (∀ a, u1.getMem a = s.getMem a) := by
        intro uN stPre hstPre hstN huNpc hnotTop hregN hmemN
        have hstSN := symRun_reloc hvSymSibNarr hvIndepSibNarr hsubSN uN huNpc
          (by simp [Result.obligs, hvSymSibNarr.res, Oblig.all])
        set u1 := hvSymSibNarr.res.st.toState uN _ with hu1
        have hregSN : RegsPreserved [.x5, .x6, .x24] uN u1 := SymState.regsPreserved hvPresSibNarr uN _
        set slot := htMerkleNarrOff ly + (k - 1)
        have hslot_eq : slot = 133 + (htMerkleOff ly + (k - 1)) := by
          dsimp only [slot]; rw [htMerkleNarrOff_eq ly hly]; omega
        have hidx_lt : htMerkleOff ly + (k - 1) < N_MERKLE_UNCARRY := by
          rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
            (simp [htClimbN, htHeight, htMerkleOff, N_MERKLE_UNCARRY] at hk hnotTop ⊢; omega)
        have hslot_lt : slot < 171 := by unfold N_MERKLE_UNCARRY at hidx_lt; omega
        have haddr : (8192#64 : Word) + (BitVec.ofNat 64 slot <<< 5) = ADDR_NARR + BitVec.ofNat 64 (32 * slot) := by
          rw [bv_shl_ofNat_eq slot 5 (by decide) (by omega)]; exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega)
        have htoNat : (ADDR_NARR + BitVec.ofNat 64 (32 * slot)).toNat = 0x2000 + 32 * slot := by
          rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have hnode : NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * slot)) sib := by
          dsimp only [sib]; rw [htAuthList_getD_mid p auth0 authTop hly (by omega) hk hnotTop, hslot_eq]
          exact hsig.merkle ⟨htMerkleOff ly + (k - 1), hidx_lt⟩
        refine ⟨u1, stPre + 4, ADDR_NARR + BitVec.ofNat 64 (32 * slot), by omega,
          Steps.of_eq (hstN.trans hstSN) (by simp [hvSymSibNarr.res]) (by simp [hvSymSibNarr.res]),
          by simp only [hu1, SymState.toState_pc, hvSymSibNarr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hu1, SymState.toState_getReg, hvSymSibNarr.res, RegFile.get, E.eval, BinOp.eval,
               hregN .x24 (by decide), hx24, hk0, ↓reduceIte, show (5#64 : Word).toNat % 64 = 5 from rfl]
             rw [BitVec.add_comm]; exact haddr,
          by simp only [hu1, SymState.toState_getReg, hvSymSibNarr.res, RegFile.get, E.eval, BinOp.eval,
               hregN .x24 (by decide), hx24, hk0, hnotTop, s8', ↓reduceIte, or_self,
               show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
             exact congrArg (BitVec.ofNat 64) (by omega),
          hnode,
          accessValid_of_nat _ 8 (by rw [htoNat]; unfold MEMORY_BYTES; omega) (by rw [htoNat]; omega),
          accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, htoNat, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES; omega)
            (by rw [BitVec.toNat_add, htoNat, show (8#64 : Word).toNat = 8 from rfl]; omega),
          accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, htoNat, show (16#64 : Word).toNat = 16 from rfl]; unfold MEMORY_BYTES; omega)
            (by rw [BitVec.toNat_add, htoNat, show (16#64 : Word).toNat = 16 from rfl]; omega),
          (hregN.mono (by decide)).trans hregSN (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil hvMemSibNarr, hmemN]⟩
      by_cases hly3 : ly = 3
      · subst hly3
        have hu0apc : u0a.pc = base + BitVec.ofNat 64 (4 * 171) := by
          simp only [hu0a, SymState.toState_pc, hvSymSibChkLy.res, E.eval, CmpOp.eval, bne,
            hregC0, hx8, show BitVec.ofNat 64 3 = 3#64 from rfl, beq_self_eq_true, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hstC8 := symRun_reloc hvSymSibChk8 hvIndepSibChk8 hsubC8 u0a hu0apc
          (by simp [Result.obligs, hvSymSibChk8.res, Oblig.all])
        set u0b := hvSymSibChk8.res.st.toState u0a _ with hu0b
        have hregC8 : RegsPreserved [.x5] u0a u0b := SymState.regsPreserved hvPresSibChk8 u0a _
        have hmemC8 : ∀ a, u0b.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil hvMemSibChk8, hmemCL]
        by_cases hk8 : k = 8
        · subst hk8
          have hu0bpc : u0b.pc = base + BitVec.ofNat 64 (4 * 173) := by
            simp only [hu0b, SymState.toState_pc, hvSymSibChk8.res, E.eval, CmpOp.eval, bne,
              hregCL .x26 (by decide), hregC0, hx26, show BitVec.ofNat 64 8 = 8#64 from rfl,
              beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hstST := symRun_reloc hvSymSibTop hvIndepSibTop hsubST u0b hu0bpc
            (by simp [Result.obligs, hvSymSibTop.res, Oblig.all])
          set u1 := hvSymSibTop.res.st.toState u0b _ with hu1
          have hregST : RegsPreserved [.x5] u0b u1 := SymState.regsPreserved hvPresSibTop u0b _
          refine ⟨u1, 8, ADDR_AUTH_TOP, by decide,
            Steps.of_eq (hstC0.trans (hstCL.trans (hstC8.trans hstST)))
              (by simp [hvSymSibChk0.res, hvSymSibChkLy.res, hvSymSibChk8.res, hvSymSibTop.res])
              (by simp [hvSymSibChk0.res, hvSymSibChkLy.res, hvSymSibChk8.res, hvSymSibTop.res]),
            by simp only [hu1, SymState.toState_pc, hvSymSibTop.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            by simp [hu1, hvSymSibTop.res, RegFile.get, E.eval, ADDR_AUTH_TOP],
            by rw [hregST .x24 (by decide), hregC8 .x24 (by decide), hregCL .x24 (by decide), hregC0, hx24]
               simp [s8'],
            by simpa only [sib, htAuthList_getD_top3] using haT,
            by decide, by decide, by decide,
            fun r hr => by
              rw [hregST r (by intro h; apply hr; simp at h ⊢; subst h; simp),
                  hregC8 r (by intro h; apply hr; simp at h ⊢; subst h; simp),
                  hregCL r (by intro h; apply hr; simp at h ⊢; subst h; simp), hregC0],
            fun a => by rw [SymState.memEq_of_nil hvMemSibTop, hmemC8]⟩
        · have hk_ne8 : (BitVec.ofNat 64 k == 8#64) = false := by
            rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hk8 this
          have hu0bpc : u0b.pc = base + BitVec.ofNat 64 (4 * 179) := by
            simp only [hu0b, SymState.toState_pc, hvSymSibChk8.res, E.eval, CmpOp.eval, bne,
              hregCL .x26 (by decide), hregC0, hx26, hk_ne8, Bool.not_false, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          exact hnarrCase u0b 5 le_rfl
            (Steps.of_eq (hstC0.trans (hstCL.trans hstC8))
              (by simp [hvSymSibChk0.res, hvSymSibChkLy.res, hvSymSibChk8.res])
              (by simp [hvSymSibChk0.res, hvSymSibChkLy.res, hvSymSibChk8.res]))
            hu0bpc (by omega)
            (fun r hr => by rw [hregC8 r hr, hregCL r hr, hregC0]) hmemC8
      · have hly_ne3 : (BitVec.ofNat 64 ly == 3#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hly3 this
        have hu0apc : u0a.pc = base + BitVec.ofNat 64 (4 * 179) := by
          simp only [hu0a, SymState.toState_pc, hvSymSibChkLy.res, E.eval, CmpOp.eval, bne,
            hregC0, hx8, hly_ne3, Bool.not_false, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        exact hnarrCase u0a 3 (by decide)
          (Steps.of_eq (hstC0.trans hstCL)
            (by simp [hvSymSibChk0.res, hvSymSibChkLy.res])
            (by simp [hvSymSibChk0.res, hvSymSibChkLy.res]))
          hu0apc (by omega)
          (fun r hr => by rw [hregCL r hr, hregC0]) hmemCL
  obtain ⟨u1, stS, sibAddr, hstS_le, hstS, hu1pc, hu1_5, hu1_24, hsibNode, hv0, hv8, hv16, hreg1, hmem1⟩ := hsibSel
  -- Step 2: `[197..211]` order `(left, right)` into `a2..a7`
  have hstOC := symRun_reloc hvSymMkOrdChk hvIndepMkOrdChk hsubOC u1 hu1pc
    (by simp [Result.obligs, hvSymMkOrdChk.res, Oblig.all])
  set u1c := hvSymMkOrdChk.res.st.toState u1 _ with hu1c
  have hregOC : RegsPreserved [.x6] u1 u1c := SymState.regsPreserved hvPresMkOrdChk u1 _
  have hmemOC : ∀ a, u1c.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil hvMemMkOrdChk, hmem1]
  have hord : ∃ u2 : MachineState, ∃ stO : Nat, stO ≤ 9 ∧
      Steps image u1 stO stO u2 ∧ u2.pc = base + BitVec.ofNat 64 (4 * 198) ∧
      u2.getReg .x12 = nodeLo0 left ∧ u2.getReg .x13 = nodeLo1 left ∧ u2.getReg .x14 = BitVec.ofNat 64 (nodeHiBit left) ∧
      u2.getReg .x15 = nodeLo0 right ∧ u2.getReg .x16 = nodeLo1 right ∧ u2.getReg .x17 = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x6, .x12, .x13, .x14, .x15, .x16, .x17] u1 u2 ∧ (∀ a, u2.getMem a = s.getMem a) := by
    by_cases hev : idx % 2 = 0
    · have hu1cpc : u1c.pc = base + BitVec.ofNat 64 (4 * 185) := by
        simp only [hu1c, SymState.toState_pc, hvSymMkOrdChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
          hreg1 .x25 (by decide), hx25, bv_ofNat_and1_eq0 idx (by omega), hev, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstEv := symRun_reloc hvSymMkOrdEven hvIndepMkOrdEven hsubOE u1c hu1cpc
        (by simp only [Result.obligs, hvSymMkOrdEven.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hregOC .x5 (by decide), hu1_5, BitVec.add_zero, hv0, hv8, hv16, and_self])
      set u2 := hvSymMkOrdEven.res.st.toState u1c _ with hu2
      refine ⟨u2, 9, le_rfl, Steps.of_eq (hstOC.trans hstEv)
          (by simp [hvSymMkOrdChk.res, hvSymMkOrdEven.res]) (by simp [hvSymMkOrdChk.res, hvSymMkOrdEven.res]),
        by simp only [hu2, SymState.toState_pc, hvSymMkOrdEven.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu2, hvSymMkOrdEven.res, RegFile.get, E.eval, hregOC .x20 (by decide), hreg1 .x20 (by decide), hx20, left, hev],
        by simp [hu2, hvSymMkOrdEven.res, RegFile.get, E.eval, hregOC .x21 (by decide), hreg1 .x21 (by decide), hx21, left, hev],
        by simp [hu2, hvSymMkOrdEven.res, RegFile.get, E.eval, hregOC .x22 (by decide), hreg1 .x22 (by decide), hx22, left, hev],
        by simp [hu2, hvSymMkOrdEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x5 (by decide), hu1_5, hsibNode.1, right, hev],
        by simp [hu2, hvSymMkOrdEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x5 (by decide), hu1_5, hsibNode.2.1, right, hev],
        by simp [hu2, hvSymMkOrdEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x5 (by decide), hu1_5, hsibNode.2.2, right, hev],
        (hregOC.mono (by decide)).trans ((SymState.regsPreserved hvPresMkOrdEven u1c _).mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil hvMemMkOrdEven, hmemOC]⟩
    · have hu1cpc : u1c.pc = base + BitVec.ofNat 64 (4 * 192) := by
        simp only [hu1c, SymState.toState_pc, hvSymMkOrdChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
          hreg1 .x25 (by decide), hx25, bv_ofNat_and1_eq0 idx (by omega), hev, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstOd := symRun_reloc hvSymMkOrdOdd hvIndepMkOrdOdd hsubOO u1c hu1cpc
        (by simp only [Result.obligs, hvSymMkOrdOdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hregOC .x5 (by decide), hu1_5, BitVec.add_zero, hv0, hv8, hv16, and_self])
      set u2 := hvSymMkOrdOdd.res.st.toState u1c _ with hu2
      refine ⟨u2, 8, by decide, Steps.of_eq (hstOC.trans hstOd)
          (by simp [hvSymMkOrdChk.res, hvSymMkOrdOdd.res]) (by simp [hvSymMkOrdChk.res, hvSymMkOrdOdd.res]),
        by simp only [hu2, SymState.toState_pc, hvSymMkOrdOdd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu2, hvSymMkOrdOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x5 (by decide), hu1_5, hsibNode.1, left, hev],
        by simp [hu2, hvSymMkOrdOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x5 (by decide), hu1_5, hsibNode.2.1, left, hev],
        by simp [hu2, hvSymMkOrdOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x5 (by decide), hu1_5, hsibNode.2.2, left, hev],
        by simp [hu2, hvSymMkOrdOdd.res, RegFile.get, E.eval, hregOC .x20 (by decide), hreg1 .x20 (by decide), hx20, right, hev],
        by simp [hu2, hvSymMkOrdOdd.res, RegFile.get, E.eval, hregOC .x21 (by decide), hreg1 .x21 (by decide), hx21, right, hev],
        by simp [hu2, hvSymMkOrdOdd.res, RegFile.get, E.eval, hregOC .x22 (by decide), hreg1 .x22 (by decide), hx22, right, hev],
        (hregOC.mono (by decide)).trans ((SymState.regsPreserved hvPresMkOrdOdd u1c _).mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil hvMemMkOrdOdd, hmemOC]⟩
  obtain ⟨u2, stO, hstO_le, hstO, hu2pc, hu2_12, hu2_13, hu2_14, hu2_15, hu2_16, hu2_17, hregO, hmemO⟩ := hord
  -- Step 3: `[212..220]` build `wireH` header + `[221]` jal hash_merge_m
  have hstMH := symRun_reloc hvSymMkHash hvIndepMkHash hsubMH u2 hu2pc
    (by simp [Result.obligs, hvSymMkHash.res, Oblig.all])
  set u3 := hvSymMkHash.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 207) := by
    simp only [hu3, SymState.toState_pc, hvSymMkHash.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregMH : RegsPreserved [.x5, .x10, .x11, .x25] u2 u3 := SymState.regsPreserved hvPresMkHash u2 _
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil hvMemMkHash, hmemO]
  have hu3_25 : u3.getReg .x25 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu3, SymState.toState_getReg, hvSymMkHash.res, RegFile.get, E.eval, BinOp.eval,
      hregO .x25 (by decide), hreg1 .x25 (by decide), hx25, show (1#64 : Word).toNat % 64 = 1 from rfl]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  have hf221 : fetch image u3 = some (.base (.JAL .x1 (-5272#21))) := by
    rw [CodeAt.fetch_at hcode 207 0xb69fe0ef#32 hv_insn_221 u3 hu3pc]; rfl
  have hj221 := Steps.of_jal_ra hf221
  set u3j := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 (-5272#21)) with hu3j
  have hu3jpc : u3j.pc = base - 0x115c#64 := by
    rw [hu3j]; change u3.pc + signExtend21 (-5272#21) = _
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 207) + signExtend21 (-5272#21) = -0x115c#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu3j_ra : u3j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 208) := by
    rw [hu3j, jal_getReg_x1, hu3pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 207) + 4#64 = BitVec.ofNat 64 (4 * 208) from rfl]
    exact bv_ret_align hcode 208
  have hhmm_sim := hashMergeM_spec_buf hhmm u3j hu3jpc KIND_H_HT ly tree (idx / 2) k left right
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu3, SymState.toState_getReg, hvSymMkHash.res, RegFile.get, E.eval, BinOp.eval,
          hregO .x8 (by decide), hregO .x25 (by decide), hregO .x26 (by decide),
          hreg1 .x8 (by decide), hreg1 .x25 (by decide), hreg1 .x26 (by decide),
          hx8, hx25, hx26, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
          show (28#64 : Word).toNat % 64 = 28 from rfl, bv_shr_ofNat_eq idx 1 (by omega)]
        exact packHdr0_hHt_rv64 ly (idx / 2) k (by omega) (by omega) (by omega))
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]
        simp [hu3, hvSymMkHash.res, RegFile.get, E.eval, hregO .x18 (by decide), hreg1 .x18 (by decide), hx18])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x12 (by decide), hu2_12])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x13 (by decide), hu2_13])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x14 (by decide), hu2_14])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x15 (by decide), hu2_15])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x16 (by decide), hu2_16])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMH .x17 (by decide), hu2_17])
  have hstPre : Steps image s (stS + stO + 10) (stS + stO + 10) u3j :=
    Steps.of_eq (hstS.trans (hstO.trans (hstMH.trans hj221)))
      (by simp [hvSymMkHash.res]; omega) (by simp [hvSymMkHash.res]; omega)
  have hregJ3 : RegsPreserved [.x1] u3 u3j := fun r hr => by rw [hu3j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  -- Step 4: `[222]` jal rep_sel, the second call (or not), `[223..227]`
  have hsplitM : (do
        let hv ← htNodeHashM ly tree (idx / 2) k left right
        pure (merkleNodeOf (htNodeExtra ly k) hv, hv) : OracleComp HashSpec (Node × BitVec 256)) =
      hQuery (wireH ly tree (idx / 2) k left right) >>= fun x =>
        (fun hv => (merkleNodeOf (htNodeExtra ly k) hv, hv)) <$>
          RepSpecs.secondM (htNodeExtra ly k) (wireHRep ly tree (idx / 2) k 0) x := by
    simp only [RepSpecs.htNodeHashM_second, bind_assoc, map_eq_bind_pure_comp, Function.comp_def]
  rw [hsplitM]
  refine SimRun.bind_to (SimRun.steps_then hstPre hhmm_sim) (k2 := 25 + 21 * htNodeExtra ly k) (fun u4 x c1 hP1 _ => by
    obtain ⟨c1', ⟨hu4pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, hu4_10, hu4_12, hb0, hb8, hc1'_eq⟩, _, hc1_eq⟩ := hP1
    rw [hu3j_ra] at hu4pc
    have hreg_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25] s u4 :=
      ((((hreg1.mono (by decide)).trans (hregO.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregMH.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregJ3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregHM.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hf222 : fetch image u4 = some (.base (.JAL .x1 0x9c#21)) := by
      rw [CodeAt.fetch_at hcode 208 0x09c000ef#32 hv_insn_222 u4 hu4pc]; rfl
    have hj222 := Steps.of_jal_ra hf222
    set u4j := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x9c#21) with hu4j
    have hu4jpc : u4j.pc = base + 0x3dc#64 := by
      rw [hu4j]; change u4.pc + signExtend21 0x9c#21 = _
      rw [hu4pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 208) + signExtend21 0x9c#21 = 0x3dc#64 by decide]
    have hu4j_ra : u4j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 209) := by
      rw [hu4j, jal_getReg_x1, hu4pc, BitVec.add_assoc,
        show BitVec.ofNat 64 (4 * 208) + 4#64 = BitVec.ofNat 64 (4 * 209) from rfl]
      exact bv_ret_align hcode 209
    obtain ⟨u4c, n, hn, hstB, hu4cpc, hregC, hmemC⟩ := repSel_spec hhnm ly (htNodeExtra ly k) hly u4j
      (by rw [hu4j, jal_getReg_ne _ _ _ (by decide), hreg_s4 .x8 (by decide), hx8])
      (Or.inr ⟨k, hk, hu4jpc, by rw [hu4j, jal_getReg_ne _ _ _ (by decide), hreg_s4 .x26 (by decide), hx26], rfl⟩)
    have hred := (RepSpecs.bufTail_spec hhnm.rep hhnm.red (htNodeExtra ly k) (RepSpecs.htNodeExtra_cases ly k) u4 u4c
      (1 + n) (hj222.trans hstB) hu4cpc ADDR_HBUF (Or.inl rfl)
      (fun r hr => by
        rw [hregC r (fun h => hr (by simp at h; subst h; decide)), hu4j,
          jal_getReg_ne _ _ _ (fun h => hr (by rw [h]; exact List.mem_cons_self))])
      (fun a => by rw [hmemC, hu4j, jal_getMem]) KIND_H_HT ly tree (idx / 2) k _ (by decide) x
      hu4_10 hu4_12 hb0 hb8 hm0 hm8 hm16 hm24).map (fun hv => (merkleNodeOf (htNodeExtra ly k) hv, hv))
    rw [hregC .x1 (by decide), hu4j_ra] at hred
    refine (hred.then_steps_var (M := 5) (Q := fun t res c =>
        t.pc = (if k + 1 < htClimbN ly then base + BitVec.ofNat 64 (4 * 168) else base + BitVec.ofNat 64 (4 * 214)) ∧
        t.getReg .x20 = nodeLo0 res.1 ∧ t.getReg .x21 = nodeLo1 res.1 ∧
        t.getReg .x22 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x24 = BitVec.ofNat 64 s8' ∧
        t.getReg .x25 = BitVec.ofNat 64 (idx / 2) ∧
        t.getReg .x26 = BitVec.ofNat 64 (k + 1) ∧
        (ly = 3 ∧ k = 8 →
          t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = res.2.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = res.2.extractLsb' 192 64) ∧
        RegsPreserved hvMkIterClob s t ∧
        MemEqOutside [(0x1000, 0x1060)] s t ∧
        (c1.add c).steps ≤ 73 + 21 * htNodeExtra ly k ∧ (c1.add c).cycles ≤ 205 + 150 * htNodeExtra ly k ∧
        (c1.add c).blocks = 1 + htNodeExtra ly k ∧ (c1.add c).calls = 1 + htNodeExtra ly k) ?_).conseq
        (by omega) (fun _ _ _ h _ => h)
    rintro u5 _ c2 ⟨hv, ⟨hu5pc, hu5_10, hu5_11, hu5_12, hout0, hregR0, hmemR, hc2⟩, rfl⟩ _
    have hregR : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13] u4 u5 := hregR0.mono (by decide)
    have hout : ly = 3 ∧ k = 8 → _ := fun h => hout0 (by rw [h.1, h.2]; rfl)
    have hstR : c2.steps ≤ 20 + 21 * htNodeExtra ly k := by rw [hc2]; dsimp only; omega
    have hcycR : c2.cycles ≤ 23 + 150 * htNodeExtra ly k := by
      rw [hc2]; dsimp only [ORACLE_QUERY_RISCV_CYCLES]; omega
    have hblkR : c2.blocks = htNodeExtra ly k := by rw [hc2]
    have hcalR : c2.calls = htNodeExtra ly k := by rw [hc2]
    have hstME := symRun_reloc hvSymMkEnd hvIndepMkEnd hsubME u5 hu5pc
      (by simp [Result.obligs, hvSymMkEnd.res, Oblig.all])
    set t := hvSymMkEnd.res.st.toState u5 _ with ht
    have hregME : RegsPreserved [.x20, .x21, .x22, .x26] u5 t := SymState.regsPreserved hvPresMkEnd u5 _
    have hmemT5 : ∀ a, t.getMem a = u5.getMem a := SymState.memEq_of_nil hvMemMkEnd u5 _
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
    have hult : (BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 (htClimbN ly)) = decide (k + 1 < htClimbN ly) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hregAll : RegsPreserved hvMkIterClob s t :=
      ((hreg_s4.mono (by decide)).trans (hregR.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregME.mono (by decide)) (fun _ h => h) (fun _ h => h)
    refine ⟨5, 5, t, le_rfl, Steps.of_eq hstME rfl rfl, ?_,
      by simp [ht, hvSymMkEnd.res, RegFile.get, E.eval, hu5_10],
      by simp [ht, hvSymMkEnd.res, RegFile.get, E.eval, hu5_11],
      by simp [ht, hvSymMkEnd.res, RegFile.get, E.eval, hu5_12],
      by rw [hregME .x24 (by decide), hregR .x24 (by decide),
             hregHM .x24 (by decide), hu3j, jal_getReg_ne _ _ _ (by decide),
             hregMH .x24 (by decide), hregO .x24 (by decide), hu1_24],
      by rw [hregME .x25 (by decide), hregR .x25 (by decide),
             hregHM .x25 (by decide), hu3j, jal_getReg_ne _ _ _ (by decide), hu3_25],
      by simp only [ht, SymState.toState_getReg, hvSymMkEnd.res, RegFile.get, E.eval, BinOp.eval,
           hregR .x26 (by decide), hreg_s4 .x26 (by decide), hx26, hadd1],
      fun h => by obtain ⟨h1, h2, h3, h4⟩ := hout h; exact ⟨by rw [hmemT5, h1], by rw [hmemT5, h2], by rw [hmemT5, h3], by rw [hmemT5, h4]⟩,
      hregAll,
      fun a ha => by rw [hmemT5, hmemR a (RepSpecs.repRange_hbuf (by simpa [hashBufRange] using ha)), hmemHM a (by simpa [hashBufRange] using ha), hu3j, jal_getMem, hmem3],
      by simp only [hc1_eq, hc1'_eq, ExecCost.add]; omega,
      by simp only [hc1_eq, hc1'_eq, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; omega,
      by simp only [hc1_eq, hc1'_eq, ExecCost.add]; omega,
      by simp only [hc1_eq, hc1'_eq, ExecCost.add]; omega⟩
    · simp only [ht, SymState.toState_pc, hvSymMkEnd.res, E.eval, BinOp.eval, CmpOp.eval,
        hregR .x26 (by decide), hregR .x23 (by decide),
        hreg_s4 .x26 (by decide), hreg_s4 .x23 (by decide), hx26, hx23, hadd1, hult]
      by_cases hn : k + 1 < htClimbN ly
      · simp only [hn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
    (by omega)

/-! ### Full `hv_mk_loop` (`[182..227]`) by Induction on `rem` -/

theorem hv_mk_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hhmm : CodeAt image (base - 0x115c#64) CODE_hash_merge_m)
    (hhnm : HvRepCode image base)
    (ly tree : Nat) (p : ParsedSig) (auth0 authTop : Node) (hly : ly < 4) :
    ∀ rem k idx (cur : Node) (lastRaw : BitVec 256),
      k + (rem + 1) = htClimbN ly → idx < 1024 →
      ∀ s : MachineState, SigInMem s p → NodeAt s ADDR_AUTH0 auth0 → NodeAt s ADDR_AUTH_TOP authTop →
        s.pc = base + BitVec.ofNat 64 (4 * 168) →
        s.getReg .x8 = BitVec.ofNat 64 ly →
        s.getReg .x18 = BitVec.ofNat 64 tree →
        s.getReg .x20 = nodeLo0 cur →
        s.getReg .x21 = nodeLo1 cur →
        s.getReg .x22 = BitVec.ofNat 64 (nodeHiBit cur) →
        s.getReg .x23 = BitVec.ofNat 64 (htClimbN ly) →
        s.getReg .x24 = BitVec.ofNat 64 (htMerkleNarrOff ly + (if k = 0 then 0 else k - 1)) →
        s.getReg .x25 = BitVec.ofNat 64 idx →
        s.getReg .x26 = BitVec.ofNat 64 k →
        SimRun image s (htVerifyClimbM ly tree (htAuthList p auth0 authTop ly) (rem + 1) k idx cur lastRaw)
          (73 * (rem + 1) + 21 * htClimbEx ly (rem + 1))
          (fun t res c =>
            t.pc = base + BitVec.ofNat 64 (4 * 214) ∧
            t.getReg .x20 = nodeLo0 res.1 ∧ t.getReg .x21 = nodeLo1 res.1 ∧
            t.getReg .x22 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            t.getReg .x24 = BitVec.ofNat 64 (htMerkleNarrOff ly + (if ly = 3 then 7 else htHeight ly - 2)) ∧
            t.getReg .x25 = BitVec.ofNat 64 (idx / 2 ^ (rem + 1)) ∧
            (ly = 3 →
              t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
              t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64 ∧
              t.getMem (ADDR_HOUT + 16#64) = res.2.extractLsb' 128 64 ∧
              t.getMem (ADDR_HOUT + 24#64) = res.2.extractLsb' 192 64) ∧
            RegsPreserved hvMkIterClob s t ∧
            MemEqOutside [(0x1000, 0x1060)] s t ∧
            c.steps ≤ 73 * (rem + 1) + 21 * htClimbEx ly (rem + 1) ∧
            c.cycles ≤ 205 * (rem + 1) + 150 * htClimbEx ly (rem + 1) ∧
            c.blocks = rem + 1 + htClimbEx ly (rem + 1) ∧ c.calls = rem + 1 + htClimbEx ly (rem + 1)) := by
  intro rem; induction rem with
  | zero =>
    intro k idx cur lastRaw hk hidx s hsig ha0 haT hpc hx8 hx18 hx20 hx21 hx22 hx23 hx24 hx25 hx26
    have hstep := hv_mk_iter_spec hcode hhmm hhnm ly tree k idx p auth0 authTop cur hly (by omega) hidx
      s hsig ha0 haT hpc hx8 hx18 hx20 hx21 hx22 hx23 hx24 hx25 hx26
    have hcomp : htVerifyClimbM ly tree (htAuthList p auth0 authTop ly) 1 k idx cur lastRaw =
        (do let hv ← htNodeHashM ly tree (idx / 2) k
              (if idx % 2 = 0 then cur else (htAuthList p auth0 authTop ly).getD k 0)
              (if idx % 2 = 0 then (htAuthList p auth0 authTop ly).getD k 0 else cur)
            pure (merkleNodeOf (htNodeExtra ly k) hv, hv)) := by
      simp [htVerifyClimbM]
    rw [hcomp]
    have hex : htNodeExtra ly k = htClimbEx ly (0 + 1) := by
      change _ = htNodeExtra ly (htClimbN ly - (0 + 1)) + 0
      rw [show htClimbN ly - (0 + 1) = k by omega, Nat.add_zero]
    rw [← hex]
    refine hstep.conseq (by omega) ?_
    rintro t res c ⟨htpc, h20, h21, h22, h24, h25, _, hout, hreg, hmem, hst, hcyc, hblk, hcal⟩ _
    rw [if_neg (by omega : ¬(k + 1 < htClimbN ly))] at htpc
    have hs8_fin : (if k = 0 ∨ ly = 3 ∧ k = 8 then if k = 0 then 0 else k - 1 else k) =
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
    rw [hs8_fin] at h24
    refine ⟨htpc, h20, h21, h22, h24, by simpa using h25, fun h => hout ⟨h, ?_⟩, hreg, hmem,
      by omega, by omega, by omega, by omega⟩
    subst h; change k + 1 = 9 at hk; omega
  | succ rem ih =>
    intro k idx cur lastRaw hk hidx s hsig ha0 haT hpc hx8 hx18 hx20 hx21 hx22 hx23 hx24 hx25 hx26
    have hstep := hv_mk_iter_spec hcode hhmm hhnm ly tree k idx p auth0 authTop cur hly (by omega) hidx
      s hsig ha0 haT hpc hx8 hx18 hx20 hx21 hx22 hx23 hx24 hx25 hx26
    have hcomp : htVerifyClimbM ly tree (htAuthList p auth0 authTop ly) (rem + 2) k idx cur lastRaw =
        (do let hv ← htNodeHashM ly tree (idx / 2) k
              (if idx % 2 = 0 then cur else (htAuthList p auth0 authTop ly).getD k 0)
              (if idx % 2 = 0 then (htAuthList p auth0 authTop ly).getD k 0 else cur)
            pure (merkleNodeOf (htNodeExtra ly k) hv, hv)) >>= fun r =>
          htVerifyClimbM ly tree (htAuthList p auth0 authTop ly) (rem + 1) (k + 1) (idx / 2) r.1 r.2 := by
      simp [htVerifyClimbM, bind_assoc]
    rw [hcomp]
    have hex : htClimbEx ly (rem + 1 + 1) = htNodeExtra ly k + htClimbEx ly (rem + 1) := by
      change htNodeExtra ly (htClimbN ly - (rem + 1 + 1)) + htClimbEx ly (rem + 1) = _
      rw [show htClimbN ly - (rem + 1 + 1) = k by omega]
    refine SimRun.bind_to hstep (k2 := 73 * (rem + 1) + 21 * htClimbEx ly (rem + 1)) (fun u r c1 hP1 _ => by
      obtain ⟨hupc, hu20, hu21, hu22, hu24, hu25, hu26, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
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
      have hs8_nxt : (if k = 0 ∨ ly = 3 ∧ k = 8 then if k = 0 then 0 else k - 1 else k) =
          (if k + 1 = 0 then 0 else k + 1 - 1) := by
        have hnot8 : ¬(ly = 3 ∧ k = 8) := by
          rintro ⟨rfl, rfl⟩; simp [htClimbN] at hk; omega
        simp [hnot8]; split_ifs <;> omega
      rw [hs8_nxt] at hu24
      have htail := ih (k + 1) (idx / 2) r.1 r.2 (by omega) (by omega) u hsigU ha0U haTU hupc
        (by rw [hreg1 .x8 (by decide), hx8]) (by rw [hreg1 .x18 (by decide), hx18])
        hu20 hu21 hu22 (by rw [hreg1 .x23 (by decide), hx23]) hu24 hu25 hu26
      refine htail.conseq le_rfl ?_
      rintro t res c2 ⟨htpc, h20, h21, h22, h24, h25, hout, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
      have hdiv : (idx / 2) / 2 ^ (rem + 1) = idx / 2 ^ (rem + 2) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hdiv] at h25
      refine ⟨htpc, h20, h21, h22, h24, h25, hout,
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2,
        by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add, hblk1, hblk2]; omega, by simp only [ExecCost.add, hcal1, hcal2]; omega⟩)
      (by omega)

end ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimbLoop
