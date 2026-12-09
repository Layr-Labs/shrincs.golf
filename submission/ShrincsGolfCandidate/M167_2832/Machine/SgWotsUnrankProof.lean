import ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankR
import ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
import ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof

/-!
# `M167_2832` Full `unrank_wots_mitm` Specification (`SgWotsUnrankProof.lean`)

Composes prologue (`0..13`), `uwm_split_spec` (`14..123` + `CODE_SG_uwm_shape_a_c2`),
`divmod128_64_spec` (`124`), `uwm_L_loop` (`132` + `CODE_SG_uwm_L_c2`),
`uwm_R_loop` (`170..171` + `CODE_SG_uwm_R_c2`), digit-21 pad (`213..215`),
dual step-1 index scan (`216` + `CODE_SG_uwm_s1i_c2`), and epilogue (`227..241`)
into `unrankWotsMitM_spec`, matching `WotsCode.unrankWots`, `WotsCode.step1Idx`,
and `WotsCode.step1Idx2` bit-for-bit.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsSplitBsearch
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankSplit
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankL
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankR

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Code Bundle for S=2802 `unrank_wots_mitm` -/

/-- Code slices for S=2802 `unrank_wots_mitm` and its four `c2` extension blocks. -/
structure SgUnrankWotsCode (image : Image) : Prop where
  uwm    : CodeAt image SG_PC_unrank_wots_mitm CODE_SG_unrank_wots_mitm
  shapeA : CodeAt image SG_PC_uwm_shape_a_c2 CODE_SG_uwm_shape_a_c2
  loopL  : CodeAt image SG_PC_uwm_L_c2 CODE_SG_uwm_L_c2
  loopR  : CodeAt image SG_PC_uwm_R_c2 CODE_SG_uwm_R_c2
  s1i    : CodeAt image SG_PC_uwm_s1i_c2 CODE_SG_uwm_s1i_c2

theorem sgUnrankWotsCode_SG : SgUnrankWotsCode signImage :=
  ⟨codeAt_SG_unrank_wots_mitm, codeAt_SG_uwm_shape_a_c2,
   codeAt_SG_uwm_L_c2, codeAt_SG_uwm_R_c2, codeAt_SG_uwm_s1i_c2⟩

/-! ### Section 1: Glue Blocks (`CODE_SG_unrank_wots_mitm` & `CODE_SG_uwm_s1i_c2`) -/

private def uwmPro       : List (BitVec 32) := CODE_SG_unrank_wots_mitm.take 14
private def uwmPostDm    : List (BitVec 32) := (CODE_SG_unrank_wots_mitm.drop 125).take 7
private def uwmRInit     : List (BitVec 32) := (CODE_SG_unrank_wots_mitm.drop 170).take 1
private def uwmPadChk    : List (BitVec 32) := (CODE_SG_unrank_wots_mitm.drop 213).take 2
private def uwmPadWr     : List (BitVec 32) := (CODE_SG_unrank_wots_mitm.drop 215).take 1
private def uwmEp        : List (BitVec 32) := (CODE_SG_unrank_wots_mitm.drop 227).take 14

-- `CODE_SG_uwm_s1i_c2` (`0..28`, 29 words at `0x3b70`)
private def uwmS1Init    : List (BitVec 32) := CODE_SG_uwm_s1i_c2.take 4
private def uwmS1Body    : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 4).take 4
private def uwmS1F0      : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 8).take 1
private def uwmS1Set0    : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 9).take 3
private def uwmS1F1      : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 12).take 2
private def uwmS1Set1    : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 14).take 2
private def uwmS1Next    : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 16).take 2
private def uwmS1Post0   : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 18).take 2
private def uwmS1Post20  : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 20).take 2
private def uwmS1Post1a  : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 22).take 2
private def uwmS1Post1b  : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 24).take 1
private def uwmS1Post1c  : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 25).take 1
private def uwmS1Store   : List (BitVec 32) := (CODE_SG_uwm_s1i_c2.drop 26).take 3

shrincs_block uwmProSym      := symRun {} uwmPro      0x1000#64 20
shrincs_block uwmPostDmSym   := symRun {} uwmPostDm   0x1000#64 12
shrincs_block uwmRInitSym    := symRun {} uwmRInit    0x1000#64 4
shrincs_block uwmPadChkSym   := symRun {} uwmPadChk   0x1000#64 5
shrincs_block uwmPadWrSym    := symRun {} uwmPadWr    0x1000#64 4
shrincs_block uwmEpSym       := symRun {} uwmEp       0x1000#64 20
shrincs_block uwmS1InitSym   := symRun {} uwmS1Init   0x1000#64 8
shrincs_block uwmS1BodySym   := symRun {} uwmS1Body   0x1000#64 8
shrincs_block uwmS1F0Sym     := symRun {} uwmS1F0     0x1000#64 4
shrincs_block uwmS1Set0Sym   := symRun {} uwmS1Set0   0x1000#64 6
shrincs_block uwmS1F1Sym     := symRun {} uwmS1F1     0x1000#64 5
shrincs_block uwmS1Set1Sym   := symRun {} uwmS1Set1   0x1000#64 5
shrincs_block uwmS1NextSym   := symRun {} uwmS1Next   0x1000#64 5
shrincs_block uwmS1Post0Sym  := symRun {} uwmS1Post0  0x1000#64 5
shrincs_block uwmS1Post20Sym := symRun {} uwmS1Post20 0x1000#64 5
shrincs_block uwmS1Post1aSym := symRun {} uwmS1Post1a 0x1000#64 5
shrincs_block uwmS1Post1bSym := symRun {} uwmS1Post1b 0x1000#64 4
shrincs_block uwmS1Post1cSym := symRun {} uwmS1Post1c 0x1000#64 4
shrincs_block uwmS1StoreSym  := symRun {} uwmS1Store  0x1000#64 6

private theorem uwmIndepPro      : allPcIndep uwmPro      = true := rfl
private theorem uwmIndepPostDm   : allPcIndep uwmPostDm   = true := rfl
private theorem uwmIndepRInit    : allPcIndep uwmRInit    = true := rfl
private theorem uwmIndepPadChk   : allPcIndep uwmPadChk   = true := rfl
private theorem uwmIndepPadWr    : allPcIndep uwmPadWr    = true := rfl
private theorem uwmIndepEp       : allPcIndep uwmEp       = true := rfl
private theorem uwmIndepS1Init   : allPcIndep uwmS1Init   = true := rfl
private theorem uwmIndepS1Body   : allPcIndep uwmS1Body   = true := rfl
private theorem uwmIndepS1F0     : allPcIndep uwmS1F0     = true := rfl
private theorem uwmIndepS1Set0   : allPcIndep uwmS1Set0   = true := rfl
private theorem uwmIndepS1F1     : allPcIndep uwmS1F1     = true := rfl
private theorem uwmIndepS1Set1   : allPcIndep uwmS1Set1   = true := rfl
private theorem uwmIndepS1Next   : allPcIndep uwmS1Next   = true := rfl
private theorem uwmIndepS1Post0  : allPcIndep uwmS1Post0  = true := rfl
private theorem uwmIndepS1Post20 : allPcIndep uwmS1Post20 = true := rfl
private theorem uwmIndepS1Post1a : allPcIndep uwmS1Post1a = true := rfl
private theorem uwmIndepS1Post1b : allPcIndep uwmS1Post1b = true := rfl
private theorem uwmIndepS1Post1c : allPcIndep uwmS1Post1c = true := rfl
private theorem uwmIndepS1Store  : allPcIndep uwmS1Store  = true := rfl

private def uwmPostDmClob : List Reg := [.x10, .x11, .x12, .x25, .x26, .x27]
private def uwmRInitClob  : List Reg := [.x10]
private def uwmS1Clob     : List Reg := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]
private def uwmEpRegs     : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

private theorem uwmPresPro      : regFilePreserved [.x2]               uwmProSym.res.st.regs      = true := rfl
private theorem uwmPresPostDm   : regFilePreserved uwmPostDmClob       uwmPostDmSym.res.st.regs   = true := rfl
private theorem uwmPresRInit    : regFilePreserved uwmRInitClob        uwmRInitSym.res.st.regs    = true := rfl
private theorem uwmPresPadChk   : regFilePreserved [.x5]               uwmPadChkSym.res.st.regs   = true := rfl
private theorem uwmPresPadWr    : regFilePreserved []                  uwmPadWrSym.res.st.regs    = true := rfl
private theorem uwmPresEp       : regFilePreserved uwmEpRegs           uwmEpSym.res.st.regs       = true := rfl
private theorem uwmPresS1Init   : regFilePreserved [.x5, .x6, .x29, .x30] uwmS1InitSym.res.st.regs = true := rfl
private theorem uwmPresS1Body   : regFilePreserved [.x7, .x28]         uwmS1BodySym.res.st.regs   = true := rfl
private theorem uwmPresS1F0     : regFilePreserved []                  uwmS1F0Sym.res.st.regs     = true := rfl
private theorem uwmPresS1Set0   : regFilePreserved [.x6, .x29]         uwmS1Set0Sym.res.st.regs   = true := rfl
private theorem uwmPresS1F1     : regFilePreserved [.x31]              uwmS1F1Sym.res.st.regs     = true := rfl
private theorem uwmPresS1Set1   : regFilePreserved [.x29, .x30]        uwmS1Set1Sym.res.st.regs   = true := rfl
private theorem uwmPresS1Next   : regFilePreserved [.x5]               uwmS1NextSym.res.st.regs   = true := rfl
private theorem uwmPresS1Post0  : regFilePreserved [.x31]              uwmS1Post0Sym.res.st.regs  = true := rfl
private theorem uwmPresS1Post20 : regFilePreserved [.x30]              uwmS1Post20Sym.res.st.regs = true := rfl
private theorem uwmPresS1Post1a : regFilePreserved [.x31]              uwmS1Post1aSym.res.st.regs = true := rfl
private theorem uwmPresS1Post1b : regFilePreserved []                  uwmS1Post1bSym.res.st.regs = true := rfl
private theorem uwmPresS1Post1c : regFilePreserved [.x30]              uwmS1Post1cSym.res.st.regs = true := rfl
private theorem uwmPresS1Store  : regFilePreserved []                  uwmS1StoreSym.res.st.regs  = true := rfl

private theorem uwmMemPostDm   : uwmPostDmSym.res.st.mem   = [] := rfl
private theorem uwmMemRInit    : uwmRInitSym.res.st.mem    = [] := rfl
private theorem uwmMemPadChk   : uwmPadChkSym.res.st.mem   = [] := rfl
private theorem uwmMemEp       : uwmEpSym.res.st.mem       = [] := rfl
private theorem uwmMemS1Init   : uwmS1InitSym.res.st.mem   = [] := rfl
private theorem uwmMemS1Body   : uwmS1BodySym.res.st.mem   = [] := rfl
private theorem uwmMemS1F0     : uwmS1F0Sym.res.st.mem     = [] := rfl
private theorem uwmMemS1Set0   : uwmS1Set0Sym.res.st.mem   = [] := rfl
private theorem uwmMemS1F1     : uwmS1F1Sym.res.st.mem     = [] := rfl
private theorem uwmMemS1Set1   : uwmS1Set1Sym.res.st.mem   = [] := rfl
private theorem uwmMemS1Next   : uwmS1NextSym.res.st.mem   = [] := rfl
private theorem uwmMemS1Post0  : uwmS1Post0Sym.res.st.mem  = [] := rfl
private theorem uwmMemS1Post20 : uwmS1Post20Sym.res.st.mem = [] := rfl
private theorem uwmMemS1Post1a : uwmS1Post1aSym.res.st.mem = [] := rfl
private theorem uwmMemS1Post1b : uwmS1Post1bSym.res.st.mem = [] := rfl
private theorem uwmMemS1Post1c : uwmS1Post1cSym.res.st.mem = [] := rfl

/-! ### Section 2: Dual `step1Idx` / `step1Idx2` Scan (`216` → `CODE_SG_uwm_s1i_c2` → `227`) -/

private def s1aVal (hs : List Nat) : Nat := hs.head?.getD 0
private def s1fVal (hs : List Nat) : Nat := min hs.length 2
private def s1bVal (hs : List Nat) : Nat :=
  match hs with
  | _ :: b :: _ => b
  | _ => 1
private def s1Hits (ly : Nat) (digs : WotsDigits) (i : Nat) : List Nat :=
  (List.range i).filter (fun c => wotsNat digs c == htW ly - 2)

private theorem find?_eq_filter_head?' {α : Type*} (p : α → Bool) (xs : List α) :
    xs.find? p = (xs.filter p).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons, List.filter_cons]
    cases p x
    · simpa only [cond_false, Bool.false_eq_true, ↓reduceIte] using ih
    · simp only [↓reduceIte, List.head?_cons]

private def uwmBodyKeep : List Reg := [.x2, .x3, .x4, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

private theorem uwmKeep_not_dm : ∀ r ∈ uwmBodyKeep, r ∉ divmod128Clob := by decide
private theorem uwmKeep_ne_x1  : ∀ r ∈ uwmBodyKeep, r ≠ .x1 := by decide
private theorem uwmKeep_not_pd : ∀ r ∈ uwmBodyKeep, r ∉ uwmPostDmClob := by decide
private theorem uwmKeep_not_ri : ∀ r ∈ uwmBodyKeep, r ∉ uwmRInitClob := by decide
private theorem uwmKeep_not_L  : ∀ r ∈ uwmBodyKeep, r ∉ uwmLClob := by decide

private theorem not_mem_callerClob_cases (r : Reg) (hr : r ∉ callerClob) :
    r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x8 ∨ r = .x9 ∨
    r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨
    r = .x25 ∨ r = .x26 ∨ r = .x27 := by
  cases r <;> simp only [callerClob, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, or_self] at hr <;>
    first | exact absurd (by decide) hr | decide

private theorem uwm_s1i_loop {image : Image}
    (hcodeS : CodeAt image SG_PC_uwm_s1i_c2 CODE_SG_uwm_s1i_c2)
    (ly : Nat) (_hly : ly < 4) (digs : WotsDigits) :
    ∀ (rem i : Nat), i + rem = htL ly → 0 < rem →
    ∀ (s : MachineState),
      s.pc = SG_PC_uwm_s1i_c2 + 0x10#64 →
      WotsDigsInMem s digs (htL ly) →
      s.getReg .x8  = BitVec.ofNat 64 (htL ly) →
      s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      s.getReg .x5  = BitVec.ofNat 64 i →
      s.getReg .x6  = BitVec.ofNat 64 (s1aVal (s1Hits ly digs i)) →
      s.getReg .x29 = BitVec.ofNat 64 (s1fVal (s1Hits ly digs i)) →
      s.getReg .x30 = BitVec.ofNat 64 (s1bVal (s1Hits ly digs i)) →
      ∃ st cyc t,
        Steps image s st cyc t ∧
        cyc ≤ 11 * rem ∧
        t.pc = SG_PC_uwm_s1i_c2 + 0x48#64 ∧
        RegsPreserved uwmS1Clob s t ∧
        MemEqOutside [] s t ∧
        t.getReg .x6  = BitVec.ofNat 64 (s1aVal (s1Hits ly digs (htL ly))) ∧
        t.getReg .x29 = BitVec.ofNat 64 (s1fVal (s1Hits ly digs (htL ly))) ∧
        t.getReg .x30 = BitVec.ofNat 64 (s1bVal (s1Hits ly digs (htL ly))) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hW64 : htW ly ≤ 128 := htW_le_128 ly
  set base := SG_PC_uwm_s1i_c2
  set hits := s1Hits ly digs
  intro rem; induction rem with
  | zero => intro _ _ h; omega
  | succ rem' ih =>
    intro i hir _ s hpc hdigs h8 h22 h27 h5 h6 h29 h30
    have hi_lt : i < htL ly := by omega
    have hi_sh3 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have haddr_nat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega
    have hblkB := symRun_reloc uwmS1BodySym uwmIndepS1Body (CodeAt.sub hcodeS 4 4 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, uwmS1BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_3, h5, h27, hi_sh3, BitVec.add_zero]
          exact accessValid_of_align8 (by rw [haddr_nat]; omega) (by rw [haddr_nat]; omega))
    set s1 := uwmS1BodySym.res.st.toState s (uwmS1BodySym.res.pc.eval s + ((base + 0x10#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemS1Body s _
    have hs1pr : RegsPreserved [.x7, .x28] s s1 := regsPreserved_of_sym uwmPresS1Body s _
    have hdig_lt : wotsNat digs i < 128 := by
      unfold wotsNat; rw [dif_pos (by omega)]; exact (digs ⟨i, by omega⟩).isLt
    have hld : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (wotsNat digs i) :=
      hdigs i hi_lt
    have hhits_succ : hits (i + 1) = hits i ++ if wotsNat digs i = htW ly - 2 then [i] else [] := by
      simp only [hits, s1Hits, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      by_cases h : wotsNat digs i = htW ly - 2
      · simp [h]
      · simp [h]
    -- Reach +0x40 with updated (t1, t4, t5) matching hits (i + 1)
    have hstep_to_next : ∃ stM cycM sM, Steps image s stM cycM sM ∧ cycM ≤ 9 ∧ sM.pc = base + 0x40#64 ∧
        RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s sM ∧ MemEqOutside [] s sM ∧
        sM.getReg .x6  = BitVec.ofNat 64 (s1aVal (hits (i + 1))) ∧
        sM.getReg .x29 = BitVec.ofNat 64 (s1fVal (hits (i + 1))) ∧
        sM.getReg .x30 = BitVec.ofNat 64 (s1bVal (hits (i + 1))) := by
      by_cases hhit : wotsNat digs i = htW ly - 2
      · have hs1pc : s1.pc = base + 0x20#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmS1BodySym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                   rw [sh_3, h5, h27, h22, hi_sh3, hld, hhit]; simp)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x10#64 0x1010#64 0x20#64 (by decide)
        have hblkF0 := symRun_reloc uwmS1F0Sym uwmIndepS1F0 (CodeAt.sub hcodeS 8 1 (by decide)) s1 hs1pc (by trivial)
        set s2 := uwmS1F0Sym.res.st.toState s1 (uwmS1F0Sym.res.pc.eval s1 + ((base + 0x20#64) - 0x1000#64))
        have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemS1F0 s1 _)
        have hs2pr : RegsPreserved [.x7, .x28] s s2 := hs1pr.sgComp ((regsPreserved_of_sym uwmPresS1F0 s1 _).sgWeaken (by simp))
        cases hcur : hits i with
        | nil =>
          have hnext_eq : hits (i + 1) = [i] := by rw [hhits_succ, if_pos hhit, hcur]; rfl
          have hs2pc : s2.pc = base + 0x24#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmS1F0Sym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x29 (by simp), h29, hcur]; decide)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x20#64 0x1004#64 0x24#64 (by decide)
          have hblkS0 := symRun_reloc uwmS1Set0Sym uwmIndepS1Set0 (CodeAt.sub hcodeS 9 3 (by decide)) s2 hs2pc (by trivial)
          set s3 := uwmS1Set0Sym.res.st.toState s2 (uwmS1Set0Sym.res.pc.eval s2 + ((base + 0x24#64) - 0x1000#64))
          have hs3pc : s3.pc = base + 0x40#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmS1Set0Sym.res, E.eval]
            exact bv_reloc_off base 0x24#64 0x101c#64 0x40#64 (by decide)
          have hs3pr2 : RegsPreserved [.x6, .x29] s2 s3 := regsPreserved_of_sym uwmPresS1Set0 s2 _
          refine ⟨_, _, s3, (hblkB.trans hblkF0).trans hblkS0,
            by dsimp only [uwmS1BodySym.res, uwmS1F0Sym.res, uwmS1Set0Sym.res]; decide, hs3pc,
            (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide)),
            hs2m.trans (memEqOutside_of_sym_empty uwmMemS1Set0 s2 _), ?_, ?_, ?_⟩
          · rw [hnext_eq, SymState.toState_getReg]; dsimp only [uwmS1Set0Sym.res, RegFile.get, E.eval, BinOp.eval, s1aVal]
            rw [hs2pr .x5 (by simp), h5]; simp
          · rw [hnext_eq, SymState.toState_getReg]; rfl
          · rw [hnext_eq]; exact (hs3pr2 .x30 (by simp)).trans ((hs2pr .x30 (by simp)).trans (by rw [h30, hcur]; rfl))
        | cons a tl =>
          have hs2pc : s2.pc = base + 0x30#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmS1F0Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x29 (by simp), h29, hcur]
                                    cases tl with
                                    | nil => simp [s1fVal]
                                    | cons b rest => simp [s1fVal, Nat.min_eq_right (by omega : 2 ≤ rest.length + 1 + 1)])]
            dsimp only [E.eval]; exact bv_reloc_off base 0x20#64 0x1010#64 0x30#64 (by decide)
          have hblkF1 := symRun_reloc uwmS1F1Sym uwmIndepS1F1 (CodeAt.sub hcodeS 12 2 (by decide)) s2 hs2pc (by trivial)
          set s3 := uwmS1F1Sym.res.st.toState s2 (uwmS1F1Sym.res.pc.eval s2 + ((base + 0x30#64) - 0x1000#64))
          have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemS1F1 s2 _)
          have hs3pr : RegsPreserved [.x7, .x28, .x31] s s3 :=
            (hs2pr.sgWeaken (by decide)).sgComp ((regsPreserved_of_sym uwmPresS1F1 s2 _).sgWeaken (by decide))
          cases tl with
          | nil =>
            have hnext_eq : hits (i + 1) = [a, i] := by rw [hhits_succ, if_pos hhit, hcur]; rfl
            have hs3pc : s3.pc = base + 0x38#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmS1F1Sym.res]
              rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2pr .x29 (by simp), h29, hcur]; simp [s1fVal])]
              dsimp only [E.eval]; exact bv_reloc_off base 0x30#64 0x1008#64 0x38#64 (by decide)
            have hblkS1 := symRun_reloc uwmS1Set1Sym uwmIndepS1Set1 (CodeAt.sub hcodeS 14 2 (by decide)) s3 hs3pc (by trivial)
            set s4 := uwmS1Set1Sym.res.st.toState s3 (uwmS1Set1Sym.res.pc.eval s3 + ((base + 0x38#64) - 0x1000#64))
            have hs4pc : s4.pc = base + 0x40#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmS1Set1Sym.res, E.eval]
              exact bv_reloc_off base 0x38#64 0x1008#64 0x40#64 (by decide)
            have hs4pr3 : RegsPreserved [.x29, .x30] s3 s4 := regsPreserved_of_sym uwmPresS1Set1 s3 _
            refine ⟨_, _, s4, ((hblkB.trans hblkF0).trans hblkF1).trans hblkS1,
              by dsimp only [uwmS1BodySym.res, uwmS1F0Sym.res, uwmS1F1Sym.res, uwmS1Set1Sym.res]; decide, hs4pc,
              (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide)),
              hs3m.trans (memEqOutside_of_sym_empty uwmMemS1Set1 s3 _), ?_, ?_, ?_⟩
            · rw [hnext_eq]; exact (hs4pr3 .x6 (by simp)).trans ((hs3pr .x6 (by simp)).trans (by rw [h6, hcur]; rfl))
            · rw [hnext_eq, SymState.toState_getReg]; rfl
            · rw [hnext_eq, SymState.toState_getReg]; dsimp only [uwmS1Set1Sym.res, RegFile.get, E.eval, BinOp.eval, s1bVal]
              rw [hs3pr .x5 (by simp), h5]
          | cons b rest =>
            have hnext_eq : hits (i + 1) = a :: b :: (rest ++ [i]) := by rw [hhits_succ, if_pos hhit, hcur]; rfl
            have hs3pc : s3.pc = base + 0x40#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmS1F1Sym.res]
              rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2pr .x29 (by simp), h29, hcur]
                                      simp [s1fVal, Nat.min_eq_right (by omega : 2 ≤ rest.length + 1 + 1)])]
              dsimp only [E.eval]; exact bv_reloc_off base 0x30#64 0x1010#64 0x40#64 (by decide)
            refine ⟨_, _, s3, (hblkB.trans hblkF0).trans hblkF1,
              by dsimp only [uwmS1BodySym.res, uwmS1F0Sym.res, uwmS1F1Sym.res]; decide, hs3pc,
              hs3pr.sgWeaken (by decide), hs3m, ?_, ?_, ?_⟩
            · rw [hnext_eq]; exact (hs3pr .x6 (by simp)).trans (by rw [h6, hcur]; rfl)
            · rw [hnext_eq]; exact (hs3pr .x29 (by simp)).trans (by
                rw [h29, hcur]; simp only [s1fVal, List.length_cons, List.length_append, List.length_singleton]
                congr 1; omega)
            · rw [hnext_eq]; exact (hs3pr .x30 (by simp)).trans (by rw [h30, hcur]; rfl)
      · have hnext_eq : hits (i + 1) = hits i := by rw [hhits_succ, if_neg hhit, List.append_nil]
        have hs1pc : s1.pc = base + 0x40#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmS1BodySym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                  rw [sh_3, h5, h27, h22, hi_sh3, hld, bne_iff_ne, ne_eq]
                                  exact sg_bv_ofNat_ne (by omega) (by omega) hhit)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x10#64 0x1030#64 0x40#64 (by decide)
        refine ⟨_, _, s1, hblkB, by dsimp only [uwmS1BodySym.res]; decide, hs1pc,
          hs1pr.sgWeaken (by decide), hs1m,
          by rw [hnext_eq]; exact (hs1pr .x6 (by simp)).trans h6,
          by rw [hnext_eq]; exact (hs1pr .x29 (by simp)).trans h29,
          by rw [hnext_eq]; exact (hs1pr .x30 (by simp)).trans h30⟩
    obtain ⟨stM, cycM, sM, hstM, hcycM, hsMpc, hsMpr, hsMm, hsM_6, hsM_29, hsM_30⟩ := hstep_to_next
    -- Next (`16..17`): t0 += 1; bltu t0, s0, +0x10
    have hblkNx := symRun_reloc uwmS1NextSym uwmIndepS1Next (CodeAt.sub hcodeS 16 2 (by decide)) sM hsMpc (by trivial)
    set sN := uwmS1NextSym.res.st.toState sM (uwmS1NextSym.res.pc.eval sM + ((base + 0x40#64) - 0x1000#64))
    have hsNm : MemEqOutside [] s sN := hsMm.trans (memEqOutside_of_sym_empty uwmMemS1Next sM _)
    have hsNprM : RegsPreserved [.x5] sM sN := regsPreserved_of_sym uwmPresS1Next sM _
    have hsNpr : RegsPreserved uwmS1Clob s sN := (hsMpr.sgWeaken (by decide)).sgComp (hsNprM.sgWeaken (by decide))
    have h5_next : sM.getReg .x5 + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [hsMpr .x5 (by simp), h5, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hult : BitVec.ult (sM.getReg .x5 + 1#64) (sM.getReg .x8) = true ↔ i + 1 < htL ly := by
      rw [bv_ult_iff, h5_next, hsMpr .x8 (by simp), h8, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases rem' with
    | zero =>
      have hi1_eq : i + 1 = htL ly := by omega
      have hsNpc : sN.pc = base + 0x48#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmS1NextSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp (by omega)))]
        dsimp only [E.eval]; exact bv_reloc_off base 0x40#64 0x1008#64 0x48#64 (by decide)
      refine ⟨_, _, sN, hstM.trans hblkNx, by dsimp only [uwmS1NextSym.res]; omega, hsNpc, hsNpr, hsNm,
        by rw [← hi1_eq]; exact (hsNprM .x6 (by simp)).trans hsM_6,
        by rw [← hi1_eq]; exact (hsNprM .x29 (by simp)).trans hsM_29,
        by rw [← hi1_eq]; exact (hsNprM .x30 (by simp)).trans hsM_30⟩
    | succ rem'' =>
      have hsNpc : sN.pc = base + 0x10#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmS1NextSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult.mpr (by omega))]
        dsimp only [E.eval]; exact bv_reloc_off base 0x40#64 0xfd0#64 0x10#64 (by decide)
      have hsN_5 : sN.getReg .x5 = BitVec.ofNat 64 (i + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmS1NextSym.res, RegFile.get, E.eval, BinOp.eval]; exact h5_next
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, ht6, ht29, ht30⟩ :=
        ih (i + 1) (by omega) (by omega) sN hsNpc (hdigs.of_memEqOutside hsNm (by simp))
          ((hsNpr .x8 (by simp [uwmS1Clob])).trans h8)
          ((hsNpr .x22 (by simp [uwmS1Clob])).trans h22)
          ((hsNpr .x27 (by simp [uwmS1Clob])).trans h27)
          hsN_5 ((hsNprM .x6 (by simp)).trans hsM_6)
          ((hsNprM .x29 (by simp)).trans hsM_29) ((hsNprM .x30 (by simp)).trans hsM_30)
      exact ⟨_, _, t, (hstM.trans hblkNx).trans hstR, by dsimp only [uwmS1NextSym.res]; omega,
        htpc, hsNpr.sgComp htpr, hsNm.trans htm, ht6, ht29, ht30⟩

/-- Full dual step-1 index scan from `SG_PC_unrank_wots_mitm + 0x360` (idx 216 `jal zero, 0x3b70`)
    through `CODE_SG_uwm_s1i_c2` (`0..28`) to `SG_PC_unrank_wots_mitm + 0x38c`. -/
private theorem uwm_s1i_phase {image : Image}
    (hcode : CodeAt image SG_PC_unrank_wots_mitm CODE_SG_unrank_wots_mitm)
    (hcodeS : CodeAt image SG_PC_uwm_s1i_c2 CODE_SG_uwm_s1i_c2)
    (ly : Nat) (hly : ly < 4) (digs : WotsDigits)
    (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots_mitm + 0x360#64)
    (hdigs : WotsDigsInMem s digs (htL ly))
    (h8  : s.getReg .x8  = BitVec.ofNat 64 (htL ly))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2))
    (h27 : s.getReg .x27 = ADDR_WOTS_DIGS) :
    ∃ st cyc t,
      Steps image s st cyc t ∧
      cyc ≤ 300 ∧
      t.pc = SG_PC_unrank_wots_mitm + 0x38c#64 ∧
      RegsPreserved uwmS1Clob s t ∧
      MemEqOutside [(0x1310, 0x1320)] s t ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly digs) := by
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hLpos : 0 < htL ly := by have := htL_ge_2 ly; omega
  set baseS := SG_PC_uwm_s1i_c2
  -- 0. Jump at SG_PC_unrank_wots_mitm + 0x360 (idx 216) -> SG_PC_uwm_s1i_c2
  have hfJ : fetch image s = some (.base (.JAL .x0 0x001968#21)) := by
    rw [CodeAt.fetch_at hcode 216 0x1690106f#32 rfl s hpc]; rfl
  have hsJ0 : ordinaryStep s (.base (.JAL .x0 0x001968#21)) = some (s.setPC (s.pc + signExtend21 0x001968#21)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  have hstJ : Steps image s 1 1 (s.setPC (s.pc + signExtend21 0x001968#21)) :=
    Steps.step hfJ hsJ0 (Steps.refl _)
  set s0 := s.setPC (s.pc + signExtend21 0x001968#21)
  have hs0pc : s0.pc = baseS + 0#64 := by
    change s.pc + signExtend21 0x001968#21 = baseS + 0#64; rw [hpc]; decide
  -- 1. Init (`0..3`)
  have hblkIn := symRun_reloc uwmS1InitSym uwmIndepS1Init (CodeAt.sub hcodeS 0 4 (by decide)) s0 hs0pc (by trivial)
  set s1 := uwmS1InitSym.res.st.toState s0 (uwmS1InitSym.res.pc.eval s0 + ((baseS + 0#64) - 0x1000#64))
  have hs1pc : s1.pc = baseS + 0x10#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmS1InitSym.res, E.eval]; rw [BitVec.add_zero]; exact bv_reloc_pc0 baseS 0x10#64
  have hs1m : MemEqOutside [] s s1 := fun a _ => (memEqOutside_of_sym_empty uwmMemS1Init s0 _ a (by simp)).trans MachineState.getMem_setPC
  have hs1pr : RegsPreserved [.x5, .x6, .x29, .x30] s s1 := fun r hr => (regsPreserved_of_sym uwmPresS1Init s0 _ r hr).trans MachineState.getReg_setPC
  -- 2. Scan loop (`4..17`)
  obtain ⟨stL, cycL, s2, hstL, hcycL, hs2pc, hs2pr1, hs2m1, hs2_6, hs2_29, hs2_30⟩ :=
    uwm_s1i_loop hcodeS ly hly digs (htL ly) 0 (Nat.zero_add _) hLpos s1 hs1pc
      (hdigs.of_memEqOutside hs1m (by simp))
      ((hs1pr .x8 (by simp)).trans h8) ((hs1pr .x22 (by simp)).trans h22) ((hs1pr .x27 (by simp)).trans h27)
      (by rw [SymState.toState_getReg]; rfl) (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; rfl) (by rw [SymState.toState_getReg]; rfl)
  set hits := s1Hits ly digs (htL ly)
  have hs2pr : RegsPreserved uwmS1Clob s s2 := (hs1pr.sgWeaken (by decide)).sgComp hs2pr1
  have hs2m : MemEqOutside [] s s2 := hs1m.trans hs2m1
  -- 3. Post-loop fixup (`18..25`) -> +0x68 with t1 = step1Idx, t5 = step1Idx2
  have hs1a_eq : s1aVal hits = step1Idx ly digs := by
    simp only [s1aVal, step1Idx, hits, s1Hits, find?_eq_filter_head?']
  have hblkP0 := symRun_reloc uwmS1Post0Sym uwmIndepS1Post0 (CodeAt.sub hcodeS 18 2 (by decide)) s2 hs2pc (by trivial)
  set s3 := uwmS1Post0Sym.res.st.toState s2 (uwmS1Post0Sym.res.pc.eval s2 + ((baseS + 0x48#64) - 0x1000#64))
  have hs3m : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty uwmMemS1Post0 s2 _
  have hs3pr : RegsPreserved [.x31] s2 s3 := regsPreserved_of_sym uwmPresS1Post0 s2 _
  have hto_store : ∃ stP cycP sP, Steps image s2 stP cycP sP ∧ cycP ≤ 6 ∧ sP.pc = baseS + 0x68#64 ∧
      RegsPreserved [.x30, .x31] s2 sP ∧ MemEqOutside [] s2 sP ∧
      sP.getReg .x6  = BitVec.ofNat 64 (step1Idx ly digs) ∧
      sP.getReg .x30 = BitVec.ofNat 64 (step1Idx2 ly digs) := by
    by_cases hly2 : ly = 2
    · have hL20 : htL ly = 20 := by rw [hly2]; rfl
      have hC1 : htC ly = 1 := by rw [hly2]; rfl
      have hs3pc : s3.pc = baseS + 0x50#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmS1Post0Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2pr .x8 (by simp [uwmS1Clob]), h8, hL20]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off baseS 0x48#64 0x1008#64 0x50#64 (by decide)
      have hblkP20 := symRun_reloc uwmS1Post20Sym uwmIndepS1Post20 (CodeAt.sub hcodeS 20 2 (by decide)) s3 hs3pc (by trivial)
      set s4 := uwmS1Post20Sym.res.st.toState s3 (uwmS1Post20Sym.res.pc.eval s3 + ((baseS + 0x50#64) - 0x1000#64))
      have hs4pc : s4.pc = baseS + 0x68#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmS1Post20Sym.res, E.eval]
        exact bv_reloc_off baseS 0x50#64 0x1018#64 0x68#64 (by decide)
      have hs4pr3 : RegsPreserved [.x30] s3 s4 := regsPreserved_of_sym uwmPresS1Post20 s3 _
      refine ⟨_, _, s4, hblkP0.trans hblkP20, by dsimp only [uwmS1Post0Sym.res, uwmS1Post20Sym.res]; decide, hs4pc,
        (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide)),
        hs3m.trans (memEqOutside_of_sym_empty uwmMemS1Post20 s3 _), ?_, ?_⟩
      · rw [← hs1a_eq]; exact (hs4pr3 .x6 (by simp)).trans ((hs3pr .x6 (by simp)).trans hs2_6)
      · rw [step1Idx2, if_neg (by omega), hL20, SymState.toState_getReg]; rfl
    · have hL22eq : htL ly = 22 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htL]
      have hC2 : htC ly = 2 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htC]
      have hs3pc : s3.pc = baseS + 0x58#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmS1Post0Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2pr .x8 (by simp [uwmS1Clob]), h8, hL22eq]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off baseS 0x48#64 0x1010#64 0x58#64 (by decide)
      have hblk1a := symRun_reloc uwmS1Post1aSym uwmIndepS1Post1a (CodeAt.sub hcodeS 22 2 (by decide)) s3 hs3pc (by trivial)
      set s4 := uwmS1Post1aSym.res.st.toState s3 (uwmS1Post1aSym.res.pc.eval s3 + ((baseS + 0x58#64) - 0x1000#64))
      have hs4m : MemEqOutside [] s2 s4 := hs3m.trans (memEqOutside_of_sym_empty uwmMemS1Post1a s3 _)
      have hs4pr : RegsPreserved [.x31] s2 s4 := hs3pr.sgComp (regsPreserved_of_sym uwmPresS1Post1a s3 _)
      cases hhs : hits with
      | nil =>
        have hs4pc : s4.pc = baseS + 0x68#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmS1Post1aSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs3pr .x29 (by simp), hs2_29, hhs]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off baseS 0x58#64 0x1010#64 0x68#64 (by decide)
        refine ⟨_, _, s4, hblkP0.trans hblk1a, by dsimp only [uwmS1Post0Sym.res, uwmS1Post1aSym.res]; decide, hs4pc,
          hs4pr.sgWeaken (by decide), hs4m,
          by rw [← hs1a_eq]; exact (hs4pr .x6 (by simp)).trans hs2_6,
          by rw [step1Idx2, if_pos hC2]; dsimp only; rw [show (List.range (htL ly)).filter _ = hits from rfl, hhs]
             exact (hs4pr .x30 (by simp)).trans (by rw [hs2_30, hhs]; rfl)⟩
      | cons a tl =>
        cases tl with
        | nil =>
          have ha_lt : a < htL ly := by
            have hmem : a ∈ hits := by rw [hhs]; exact List.mem_cons_self ..
            exact List.mem_range.mp (List.mem_filter.mp (show a ∈ (List.range (htL ly)).filter _ from hmem)).1
          have hs4pc : s4.pc = baseS + 0x60#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmS1Post1aSym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs3pr .x29 (by simp), hs2_29, hhs]; simp [s1fVal])]
            dsimp only [E.eval]; exact bv_reloc_off baseS 0x58#64 0x1008#64 0x60#64 (by decide)
          have hblk1b := symRun_reloc uwmS1Post1bSym uwmIndepS1Post1b (CodeAt.sub hcodeS 24 1 (by decide)) s4 hs4pc (by trivial)
          set s5 := uwmS1Post1bSym.res.st.toState s4 (uwmS1Post1bSym.res.pc.eval s4 + ((baseS + 0x60#64) - 0x1000#64))
          have hs5m : MemEqOutside [] s2 s5 := hs4m.trans (memEqOutside_of_sym_empty uwmMemS1Post1b s4 _)
          have hs5pr : RegsPreserved [.x31] s2 s5 := hs4pr.sgComp ((regsPreserved_of_sym uwmPresS1Post1b s4 _).sgWeaken (by simp))
          have hs4_31 : s4.getReg .x31 = 1#64 := by rw [SymState.toState_getReg]; rfl
          by_cases ha1 : a = 1
          · have hs5pc : s5.pc = baseS + 0x64#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmS1Post1bSym.res]
              rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs4pr .x6 (by simp), hs2_6, hs4_31, hhs, ha1]; decide)]
              dsimp only [E.eval]; exact bv_reloc_off baseS 0x60#64 0x1004#64 0x64#64 (by decide)
            have hblk1c := symRun_reloc uwmS1Post1cSym uwmIndepS1Post1c (CodeAt.sub hcodeS 25 1 (by decide)) s5 hs5pc (by trivial)
            set s6 := uwmS1Post1cSym.res.st.toState s5 (uwmS1Post1cSym.res.pc.eval s5 + ((baseS + 0x64#64) - 0x1000#64))
            have hs6pc : s6.pc = baseS + 0x68#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmS1Post1cSym.res, E.eval]
              exact bv_reloc_off baseS 0x64#64 0x1004#64 0x68#64 (by decide)
            have hs6pr5 : RegsPreserved [.x30] s5 s6 := regsPreserved_of_sym uwmPresS1Post1c s5 _
            refine ⟨_, _, s6, ((hblkP0.trans hblk1a).trans hblk1b).trans hblk1c,
              by dsimp only [uwmS1Post0Sym.res, uwmS1Post1aSym.res, uwmS1Post1bSym.res, uwmS1Post1cSym.res]; decide, hs6pc,
              (hs5pr.sgWeaken (by decide)).sgComp (hs6pr5.sgWeaken (by decide)),
              hs5m.trans (memEqOutside_of_sym_empty uwmMemS1Post1c s5 _),
              by rw [← hs1a_eq]; exact (hs6pr5 .x6 (by simp)).trans ((hs5pr .x6 (by simp)).trans hs2_6),
              by rw [step1Idx2, if_pos hC2]; dsimp only; rw [show (List.range (htL ly)).filter _ = hits from rfl, hhs]
                 dsimp only; rw [if_pos ha1, SymState.toState_getReg]; rfl⟩
          · have hs5pc : s5.pc = baseS + 0x68#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmS1Post1bSym.res]
              rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs4pr .x6 (by simp), hs2_6, hs4_31, hhs]
                                      dsimp only [s1aVal, List.head?, Option.getD_some]
                                      rw [bne_iff_ne, ne_eq]; exact sg_bv_ofNat_ne (by omega) (by decide) ha1)]
              dsimp only [E.eval]; exact bv_reloc_off baseS 0x60#64 0x1008#64 0x68#64 (by decide)
            refine ⟨_, _, s5, (hblkP0.trans hblk1a).trans hblk1b,
              by dsimp only [uwmS1Post0Sym.res, uwmS1Post1aSym.res, uwmS1Post1bSym.res]; decide, hs5pc,
              hs5pr.sgWeaken (by decide), hs5m,
              by rw [← hs1a_eq]; exact (hs5pr .x6 (by simp)).trans hs2_6,
              by rw [step1Idx2, if_pos hC2]; dsimp only; rw [show (List.range (htL ly)).filter _ = hits from rfl, hhs]
                 dsimp only; rw [if_neg ha1]
                 exact (hs5pr .x30 (by simp)).trans (by rw [hs2_30, hhs]; rfl)⟩
        | cons b rest =>
          have hs4pc : s4.pc = baseS + 0x68#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmS1Post1aSym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs3pr .x29 (by simp), hs2_29, hhs]
                                    simp [s1fVal, Nat.min_eq_right (by omega : 2 ≤ rest.length + 1 + 1)])]
            dsimp only [E.eval]; exact bv_reloc_off baseS 0x58#64 0x1010#64 0x68#64 (by decide)
          refine ⟨_, _, s4, hblkP0.trans hblk1a, by dsimp only [uwmS1Post0Sym.res, uwmS1Post1aSym.res]; decide, hs4pc,
            hs4pr.sgWeaken (by decide), hs4m,
            by rw [← hs1a_eq]; exact (hs4pr .x6 (by simp)).trans hs2_6,
            by rw [step1Idx2, if_pos hC2]; dsimp only; rw [show (List.range (htL ly)).filter _ = hits from rfl, hhs]
               exact (hs4pr .x30 (by simp)).trans (by rw [hs2_30, hhs]; rfl)⟩
  obtain ⟨stP, cycP, sP, hstP, hcycP, hsPpc, hsPpr2, hsPm2, hsP_6, hsP_30⟩ := hto_store
  have hsP_27 : sP.getReg .x27 = ADDR_WOTS_DIGS :=
    (hsPpr2 .x27 (by simp)).trans ((hs2pr .x27 (by simp [uwmS1Clob])).trans h27)
  -- 4. Store `176(s11)` & `184(s11)` + jump to `SG_PC_unrank_wots_mitm + 0x38c` (`26..28`)
  have hblkSt := symRun_reloc uwmS1StoreSym uwmIndepS1Store (CodeAt.sub hcodeS 26 3 (by decide)) sP hsPpc
    (by dsimp only [Result.obligs, Oblig.all, uwmS1StoreSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsP_27]; decide)
  set t := uwmS1StoreSym.res.st.toState sP (uwmS1StoreSym.res.pc.eval sP + ((baseS + 0x68#64) - 0x1000#64))
  have htpc : t.pc = SG_PC_unrank_wots_mitm + 0x38c#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmS1StoreSym.res, E.eval, baseS]; decide
  have htmP : MemEqOutside [(0x1310, 0x1320)] sP t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [uwmS1StoreSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hsP_27]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_WOTS_DIGS] at h)
  have ht_176 : t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) := by
    rw [SymState.toState_getMem]; dsimp only [uwmS1StoreSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsP_27]; decide)]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsP_27])]
    dsimp only [E.eval]; exact hsP_6
  have ht_184 : t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly digs) := by
    rw [SymState.toState_getMem]; dsimp only [uwmS1StoreSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsP_27])]
    dsimp only [E.eval]; exact hsP_30
  refine ⟨_, _, t, (((hstJ.trans hblkIn).trans hstL).trans hstP).trans hblkSt,
    by dsimp only [uwmS1InitSym.res, uwmS1StoreSym.res]; omega, htpc,
    (hs2pr.sgComp (hsPpr2.sgWeaken (by decide))).sgComp ((regsPreserved_of_sym uwmPresS1Store sP _).sgWeaken (by simp)),
    (sgMemEq_nil_weaken (hs2m.trans hsPm2)).trans htmP, ht_176, ht_184⟩

/-! ### Section 3: Body (`base + 0x38` → `base + 0x38c`) & Full `unrankWotsMitM_spec` -/

private theorem uwm_body_spec {image : Image}
    (hcode : SgUnrankWotsCode image)
    (hdm : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64)
    (ly rank : Nat) (hly : ly < 4) (hrk : rank < N_HTX ly)
    (s1 : MachineState) (hs1pc : s1.pc = SG_PC_unrank_wots_mitm + 0x38#64)
    (hro : RodataAt s1)
    (hdpA : Dp0TableAt s1 ADDR_DP0_A 11 43 398)
    (hdpB : Dp0TableAt s1 ADDR_DP0_B 11 66 516)
    (hcum : CumATableAt s1)
    (ha0 : s1.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s1.getReg .x11 = BitVec.ofNat 64 rank)
    (ha2 : s1.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    let digs := unrankWots ly rank
    ∃ st cyc t,
      Steps image s1 st cyc t ∧
      cyc ≤ 57000 ∧
      t.pc = SG_PC_unrank_wots_mitm + 0x38c#64 ∧
      t.getReg .x2 = s1.getReg .x2 ∧
      t.getReg .x3 = s1.getReg .x3 ∧
      t.getReg .x4 = s1.getReg .x4 ∧
      MemEqOutside [(0x1260, 0x1320)] s1 t ∧
      WotsDigsInMem t digs (htL ly) ∧
      t.getMem (ADDR_WOTS_DIGS + 168#64) = BitVec.ofNat 64 (wotsNat digs 21) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly digs) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_unrank_wots_mitm
  have hW2 : 2 ≤ htW ly := htW_ge_2 ly
  have hW66 : htW ly ≤ 66 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htW]
  have hV560 : htV ly ≤ 560 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htV]
  have hLcases : htL ly = 20 ∨ htL ly = 22 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htL]
  have hW22 : htL ly = 22 → htW ly ≤ 43 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htL, htW]
  have hCeq : (if htL ly = 22 then 2 else 1) = htC ly := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htL, htC]
  have hl0_pos : 0 < htHalfL0 ly := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL0]
  have hl0_11 : htHalfL0 ly ≤ 11 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL0]
  have hl1_pos : 0 < htHalfL1 ly := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL1]
  have hl1_11 : htHalfL1 ly ≤ 11 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL1]
  have hL_eq : htHalfL0 ly + htHalfL1 ly = htL ly := (htL_eq_half_add ly).symm
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hC2 : htC ly ≤ 2 := htC_le_two ly
  have hdp_cur : Dp0TableAt s1 (htDp0Base ly) 11 (htW ly) (htV ly) := by
    rcases ly with _ | _ | _ | _ | k
    · exact hdpA
    · exact hdpA
    · exact hdpB
    · exact hdpA
    · omega
  have hdpLo : 0x10000 ≤ (htDp0Base ly).toNat := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htDp0Base, ADDR_DP0_A, ADDR_DP0_B]
  have hdpHi : (htDp0Base ly).toNat ≤ 0x30000 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htDp0Base, ADDR_DP0_A, ADDR_DP0_B]
  have hdp8 : (htDp0Base ly).toNat % 8 = 0 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htDp0Base, ADDR_DP0_A, ADDR_DP0_B]
  -- 1. Split (`14..123` + `CODE_SG_uwm_shape_a_c2`)
  obtain ⟨stSp, cycSp, s2, hstSp, hcycSp, hs2pc, hs2pr, hs2m, hs2_8, hs2_9, hs2_18, hs2_19, hs2_20, hs2_21, hs2_22,
    hs2_23, hs2_24, hs2_10, hs2_11, hs2_12⟩ :=
    uwm_split_spec hcode.uwm hcode.shapeA ly rank hly hrk s1 hs1pc hro hdpA hdpB hcum ha0 ha1 ha2
  set spM := mitmSplit ly rank
  set s0 := spM.1; set c0 := spM.2.1; set rem := spM.2.2.1; set rCnt := spM.2.2.2
  have hprops : s0 ≤ htV ly ∧ c0 ≤ htC ly ∧ rem < 2 ^ 128 ∧ 0 < rCnt ∧ rCnt < 2 ^ 63 ∧
      rem / rCnt < dpCnt (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 ∧
      rem % rCnt < dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - c0) (htV ly - s0) ∧
      unrankMitm (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) rank =
        unrankExact (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem / rCnt) ++
        unrankAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - c0) (htV ly - s0) (rem % rCnt) :=
    mitmSplit_props ly rank hly hrk
  obtain ⟨hs0V, hc0C, hrem128, hrPos, hr63, hrkL_lt, hrkR_lt, hunrank_eq⟩ := hprops
  -- 2. Call `divmod_128_64` (`124`)
  have hf_call : fetch image s2 = some (.base (.JAL .x1 0x1ff960#21)) := by
    rw [CodeAt.fetch_at hcode.uwm 124 0x961ff0ef#32 rfl s2 hs2pc]; rfl
  have hstCall := Steps.of_jal_ra hf_call
  set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x1ff960#21)
  have hs3pc : s3.pc = SG_PC_divmod_128_64 := by
    change s2.pc + signExtend21 0x1ff960#21 = SG_PC_divmod_128_64
    rw [hs2pc]; decide
  have hs3_x1 : s3.getReg .x1 = base + 0x1f4#64 := by
    change s2.pc + 4#64 = base + 0x1f4#64; rw [hs2pc]; decide
  have hV_eq : (BitVec.ofNat 64 rem).toNat + (BitVec.ofNat 64 (rem / 2 ^ 64)).toNat * 2 ^ 64 = rem := by
    have hhi : rem / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hrem128)
    rw [BitVec.toNat_ofNat, bv_ofNat_toNat_of_lt hhi, Nat.mul_comm]; exact Nat.mod_add_div rem (2 ^ 64)
  obtain ⟨s4, stDm, cycDm, _, hcycDm, hstDm, hs4pc', hs4_10, hs4_11, hs4_12, hs4pr3, hs4m3⟩ :=
    divmod128_64_spec hdm s3 hs3pc (BitVec.ofNat 64 rem) (BitVec.ofNat 64 (rem / 2 ^ 64)) rCnt hrPos hr63
      hs2_10 hs2_11 hs2_12
  have hs4pc : s4.pc = base + 0x1f4#64 := by rw [hs4pc', hs3_x1]; decide
  have hs4m2 : MemEqOutside [] s2 s4 := fun a _ => hs4m3 a
  have hq64 : rem / rCnt < 2 ^ 64 := by
    have hc02 : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 := by omega
    rcases hc02 with h0 | h1 | h2
    · rw [h0] at hrkL_lt; exact lt_trans hrkL_lt (lt_trans (dpCnt_zero_lt_pow63 hW2 hW66 hl0_11) (by decide))
    · rw [h1] at hrkL_lt; exact lt_trans hrkL_lt (lt_trans (dpCnt_one_lt_pow63 hW2 hW66 hl0_11) (by decide))
    · rw [h2] at hrkL_lt; exact lt_trans hrkL_lt (lt_trans (dpCnt_two_lt_pow63 hW2 hW66 hl0_11) (by decide))
  have hs4_10' : s4.getReg .x10 = BitVec.ofNat 64 (rem / rCnt) := by
    rw [hs4_10, hV_eq, Nat.mod_eq_of_lt hq64]
  have hs4_12' : s4.getReg .x12 = BitVec.ofNat 64 (rem % rCnt) := by rw [hs4_12, hV_eq]
  have hs4_keep : ∀ r, r ∈ uwmBodyKeep →
      s4.getReg r = s2.getReg r := fun r hr =>
    (hs4pr3 r (uwmKeep_not_dm r hr)).trans (by
      change ((s2.setReg .x1 (s2.pc + 4#64)).setPC _).getReg r = s2.getReg r
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (uwmKeep_ne_x1 r hr).symm])
  -- 3. Post-divmod setup (`125..131`)
  have hblkPD := symRun_reloc uwmPostDmSym uwmIndepPostDm (CodeAt.sub hcode.uwm 125 7 (by decide)) s4 hs4pc (by trivial)
  set s5 := uwmPostDmSym.res.st.toState s4 (uwmPostDmSym.res.pc.eval s4 + ((base + 0x1f4#64) - 0x1000#64))
  have hs5pc : s5.pc = base + 0x210#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmPostDmSym.res, E.eval]
    exact bv_reloc_off base 0x1f4#64 0x101c#64 0x210#64 (by decide)
  have hs5m4 : MemEqOutside [] s4 s5 := memEqOutside_of_sym_empty uwmMemPostDm s4 _
  have hs5pr4 : RegsPreserved uwmPostDmClob s4 s5 := regsPreserved_of_sym uwmPresPostDm s4 _
  have hs5_keep : ∀ r, r ∈ uwmBodyKeep →
      s5.getReg r = s2.getReg r := fun r hr =>
    (hs5pr4 r (uwmKeep_not_pd r hr)).trans (hs4_keep r hr)
  have hs5_25 : s5.getReg .x25 = BitVec.ofNat 64 (rem / rCnt) := by
    rw [SymState.toState_getReg]; dsimp only [uwmPostDmSym.res, RegFile.get, E.eval]; exact hs4_10'
  have hs5_26 : s5.getReg .x26 = BitVec.ofNat 64 (rem % rCnt) := by
    rw [SymState.toState_getReg]; dsimp only [uwmPostDmSym.res, RegFile.get, E.eval]; exact hs4_12'
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 s0 := by
    rw [SymState.toState_getReg]; dsimp only [uwmPostDmSym.res, RegFile.get, E.eval]
    exact (hs4_keep .x23 (by decide)).trans hs2_23
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 c0 := by
    rw [SymState.toState_getReg]; dsimp only [uwmPostDmSym.res, RegFile.get, E.eval]
    exact (hs4_keep .x24 (by decide)).trans hs2_24
  have hs5_12 : s5.getReg .x12 = BitVec.ofNat 64 0 := by rw [SymState.toState_getReg]; rfl
  have hs5_27 : s5.getReg .x27 = ADDR_WOTS_DIGS := by
    rw [SymState.toState_getReg]; rfl
  have hm_1_5 : MemEqOutside [] s1 s5 := (hs2m.trans hs4m2).trans hs5m4
  -- 4. Left-half loop (`132` → `CODE_SG_uwm_L_c2` → `+0x2a8`)
  obtain ⟨stL, cycL, s6, hstL, hcycL, hs6pc, hs6pr5, hs6m5, hs6get⟩ :=
    uwm_L_loop hcode.uwm hcode.loopL (htW ly) (htV ly) (htHalfL0 ly) s0 c0 (rem / rCnt)
      hW2 hW66 hV560 hl0_pos hl0_11 hs0V (by omega) hrkL_lt hdpLo hdpHi hdp8
      s5 hs5pc (hdp_cur.of_memEqOutside hm_1_5 le_rfl (by omega) (by omega) (by simp))
      ((hs5_keep .x19 (by decide)).trans hs2_19) ((hs5_keep .x20 (by decide)).trans hs2_20)
      ((hs5_keep .x22 (by decide)).trans hs2_22) hs5_27 hs5_10 hs5_11 hs5_12 hs5_25
  -- 5. Setup `a0 = V - s0` (`170`)
  have hblkRI := symRun_reloc uwmRInitSym uwmIndepRInit (CodeAt.sub hcode.uwm 170 1 (by decide)) s6 hs6pc (by trivial)
  set s7 := uwmRInitSym.res.st.toState s6 (uwmRInitSym.res.pc.eval s6 + ((base + 0x2a8#64) - 0x1000#64))
  have hs7pc : s7.pc = base + 0x2ac#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmRInitSym.res, E.eval]
    exact bv_reloc_off base 0x2a8#64 0x1004#64 0x2ac#64 (by decide)
  have hs7m6 : MemEqOutside [] s6 s7 := memEqOutside_of_sym_empty uwmMemRInit s6 _
  have hs7pr6 : RegsPreserved uwmRInitClob s6 s7 := regsPreserved_of_sym uwmPresRInit s6 _
  have hs7_keep : ∀ r, r ∈ uwmBodyKeep →
      s7.getReg r = s2.getReg r := fun r hr =>
    (hs7pr6 r (uwmKeep_not_ri r hr)).trans ((hs6pr5 r (uwmKeep_not_L r hr)).trans (hs5_keep r hr))
  have hs7_10 : s7.getReg .x10 = BitVec.ofNat 64 (htV ly - s0) := by
    rw [SymState.toState_getReg]; dsimp only [uwmRInitSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [(hs6pr5 .x18 (by simp [uwmLClob])).trans ((hs5_keep .x18 (by decide)).trans hs2_18),
        (hs6pr5 .x23 (by simp [uwmLClob])).trans ((hs5_keep .x23 (by decide)).trans hs2_23),
        bv_ofNat_sub hs0V (by omega)]
  have hs7_26 : s7.getReg .x26 = BitVec.ofNat 64 (rem % rCnt) :=
    (hs7pr6 .x26 (by simp [uwmRInitClob])).trans ((hs6pr5 .x26 (by simp [uwmLClob])).trans hs5_26)
  have hs7_27 : s7.getReg .x27 = ADDR_WOTS_DIGS :=
    (hs7pr6 .x27 (by simp [uwmRInitClob])).trans ((hs6pr5 .x27 (by simp [uwmLClob])).trans hs5_27)
  have hs7_dp : Dp0TableAt s7 (htDp0Base ly) 11 (htW ly) (htV ly) :=
    ((hdp_cur.of_memEqOutside hm_1_5 le_rfl (by omega) (by omega) (by simp)).of_memEqOutside hs6m5 le_rfl (by omega) (by omega)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; omega)).of_memEqOutside hs7m6 le_rfl (by omega) (by omega) (by simp)
  -- 6. Right-half loop (`171` → `CODE_SG_uwm_R_c2` → `+0x354`)
  obtain ⟨stR, cycR, s8, hstR, hcycR, hs8pc, hs8pr7, hs8m7, hs8get⟩ :=
    uwm_R_loop hcode.uwm hcode.loopR (htL ly) (htW ly) (htV ly) (htHalfL0 ly) (htHalfL1 ly) (htV ly - s0) c0 (rem % rCnt)
      hLcases hW2 hW66 hW22 hV560 hl0_11 hl1_pos hl1_11 (by omega) (by rw [hCeq]; exact hc0C)
      (by rw [hCeq]; exact hrkR_lt) hdpLo hdpHi hdp8
      s7 hs7pc hs7_dp
      ((hs7_keep .x8  (by decide)).trans hs2_8)  ((hs7_keep .x19 (by decide)).trans hs2_19)
      ((hs7_keep .x20 (by decide)).trans hs2_20) ((hs7_keep .x21 (by decide)).trans hs2_21)
      ((hs7_keep .x22 (by decide)).trans hs2_22) ((hs7_keep .x24 (by decide)).trans hs2_24)
      hs7_27 hs7_10 hs7_26
  -- Combine left & right digits in s8
  set uL := unrankExact (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem / rCnt)
  set uR := unrankAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - c0) (htV ly - s0) (rem % rCnt)
  have huL_spec := unrankExact_spec (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem / rCnt) hrkL_lt
  have huR_spec := unrankAtMost_spec (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - c0) (htV ly - s0) (rem % rCnt) (by omega) hrkR_lt
  have hs8_digs : WotsDigsInMem s8 (unrankWots ly rank) (htL ly) := by
    intro c hc
    have hget_dig : wotsNat (unrankWots ly rank) c = (uL ++ uR).getD c 0 := by
      unfold wotsNat unrankWots listToWotsDigits
      rw [dif_pos (by omega), hunrank_eq]; dsimp only
      have hmem_lt : (uL ++ uR).getD c 0 < 128 := by
        have hc_len : c < (uL ++ uR).length := by rw [List.length_append, huL_spec.1, huR_spec.1]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_len, Option.getD_some]
        have hmem := List.getElem_mem hc_len
        rcases List.mem_append.mp hmem with hmL | hmR
        · exact lt_of_lt_of_le (huL_spec.2.2.1 _ hmL) (htW_le_128 ly)
        · exact lt_of_lt_of_le (huR_spec.2.2.1 _ hmR) (htW_le_128 ly)
      rw [dif_pos hmem_lt]
    rw [hget_dig]
    by_cases hcl : c < htHalfL0 ly
    · have hnat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega
      have hpres := (hs8m7 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat]; omega)).trans (hs7m6 _ (by simp))
      rw [hpres, hs6get c hcl]
      congr 1; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [huL_spec.1]; exact hcl)]
    · have hcr : c - htHalfL0 ly < htHalfL1 ly := by omega
      have hidx : htHalfL0 ly + (c - htHalfL0 ly) = c := by omega
      have hgetR := hs8get (c - htHalfL0 ly) hcr
      rw [hidx, hCeq] at hgetR; rw [hgetR]; congr 1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [huL_spec.1]; omega), huL_spec.1]
  have hs8_8  : s8.getReg .x8  = BitVec.ofNat 64 (htL ly)     := (hs8pr7 .x8  (by simp [uwmRClob])).trans ((hs7_keep .x8  (by decide)).trans hs2_8)
  have hs8_22 : s8.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) := (hs8pr7 .x22 (by simp [uwmRClob])).trans ((hs7_keep .x22 (by decide)).trans hs2_22)
  have hs8_27 : s8.getReg .x27 = ADDR_WOTS_DIGS               := (hs8pr7 .x27 (by simp [uwmRClob])).trans hs7_27
  have hs8_x2 : s8.getReg .x2  = s1.getReg .x2                := (hs8pr7 .x2  (by simp [uwmRClob])).trans ((hs7_keep .x2  (by decide)).trans (hs2pr .x2 (by decide)))
  have hs8_x3 : s8.getReg .x3  = s1.getReg .x3                := (hs8pr7 .x3  (by simp [uwmRClob])).trans ((hs7_keep .x3  (by decide)).trans (hs2pr .x3 (by decide)))
  have hs8_x4 : s8.getReg .x4  = s1.getReg .x4                := (hs8pr7 .x4  (by simp [uwmRClob])).trans ((hs7_keep .x4  (by decide)).trans (hs2pr .x4 (by decide)))
  have hm_5_8 : MemEqOutside [(0x1260, 0x1320)] s5 s8 := by
    have h6 : MemEqOutside [(0x1260, 0x1320)] s5 s6 := hs6m5.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)
    have h8 : MemEqOutside [(0x1260, 0x1320)] s7 s8 := hs8m7.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)
    exact (h6.trans (sgMemEq_nil_weaken hs7m6)).trans h8
  -- 7. Pad digit 21 if htL ly = 20 (`213..215`)
  have hblkPC := symRun_reloc uwmPadChkSym uwmIndepPadChk (CodeAt.sub hcode.uwm 213 2 (by decide)) s8 hs8pc (by trivial)
  set s9a := uwmPadChkSym.res.st.toState s8 (uwmPadChkSym.res.pc.eval s8 + ((base + 0x354#64) - 0x1000#64))
  have hs9am : MemEqOutside [] s8 s9a := memEqOutside_of_sym_empty uwmMemPadChk s8 _
  have hs9apr : RegsPreserved [.x5] s8 s9a := regsPreserved_of_sym uwmPresPadChk s8 _
  have hpad : ∃ stP cycP s9, Steps image s8 stP cycP s9 ∧ cycP ≤ 3 ∧ s9.pc = base + 0x360#64 ∧
      RegsPreserved [.x5] s8 s9 ∧ MemEqOutside [(0x1308, 0x1310)] s8 s9 ∧
      WotsDigsInMem s9 (unrankWots ly rank) (htL ly) ∧
      s9.getMem (ADDR_WOTS_DIGS + 168#64) = BitVec.ofNat 64 (wotsNat (unrankWots ly rank) 21) := by
    by_cases hL22eq : htL ly = 22
    · have hs9apc : s9a.pc = base + 0x360#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmPadChkSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs8_8, hL22eq]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x354#64 0x100c#64 0x360#64 (by decide)
      refine ⟨_, _, s9a, hblkPC, by dsimp only [uwmPadChkSym.res]; decide, hs9apc, hs9apr,
        sgMemEq_nil_weaken hs9am, hs8_digs.of_memEqOutside hs9am (by simp), ?_⟩
      rw [hs9am _ (by simp)]
      have h21 := hs8_digs 21 (by omega)
      simpa [show BitVec.ofNat 64 (8 * 21) = (168#64 : Word) from rfl] using h21
    · have hL20eq : htL ly = 20 := by
        rcases hLcases with h | h
        · exact h
        · exact absurd h hL22eq
      have hs9apc : s9a.pc = base + 0x35c#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmPadChkSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs8_8, hL20eq]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x354#64 0x1008#64 0x35c#64 (by decide)
      have hs9a_27 : s9a.getReg .x27 = ADDR_WOTS_DIGS := (hs9apr .x27 (by simp)).trans hs8_27
      have hblkPW := symRun_reloc uwmPadWrSym uwmIndepPadWr (CodeAt.sub hcode.uwm 215 1 (by decide)) s9a hs9apc
        (by dsimp only [Result.obligs, Oblig.all, uwmPadWrSym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs9a_27]; decide)
      set s9 := uwmPadWrSym.res.st.toState s9a (uwmPadWrSym.res.pc.eval s9a + ((base + 0x35c#64) - 0x1000#64))
      have hs9pc : s9.pc = base + 0x360#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmPadWrSym.res, E.eval]
        exact bv_reloc_off base 0x35c#64 0x1004#64 0x360#64 (by decide)
      have hs9m_a : MemEqOutside [(0x1308, 0x1310)] s9a s9 := by
        apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [uwmPadWrSym.res] at hkv
        simp only [List.mem_singleton] at hkv; subst hkv
        dsimp only [Addr.eval, E.eval]; rw [hs9a_27]; intro heq; subst heq
        rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_WOTS_DIGS] at h
      have hs9m : MemEqOutside [(0x1308, 0x1310)] s8 s9 := (sgMemEq_nil_weaken hs9am).trans hs9m_a
      have hw21 : wotsNat (unrankWots ly rank) 21 = 0 := by
        unfold wotsNat unrankWots listToWotsDigits; rw [dif_pos (by decide), hunrank_eq]; dsimp only
        have hlen21 : (uL ++ uR).length = 20 := by rw [List.length_append, huL_spec.1, huR_spec.1]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; rfl
      refine ⟨_, _, s9, hblkPC.trans hblkPW, by dsimp only [uwmPadChkSym.res, uwmPadWrSym.res]; decide,
        hs9pc, hs9apr.sgComp ((regsPreserved_of_sym uwmPresPadWr s9a _).sgWeaken (by simp)), hs9m,
        hs8_digs.of_memEqOutside hs9m (fun c hc r hr => by
          simp only [List.mem_singleton] at hr; subst hr; left
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega), ?_⟩
      rw [hw21, SymState.toState_getMem]; dsimp only [uwmPadWrSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs9a_27])]; rfl
  obtain ⟨stP, cycP, s9, hstP, hcycP, hs9pc, hs9pr8, hs9m8, hs9_digs, hs9_21⟩ := hpad
  -- 8. Dual `step1Idx` / `step1Idx2` scan (`216` → `CODE_SG_uwm_s1i_c2` → `+0x38c`)
  obtain ⟨stS1, cycS1, t, hstS1, hcycS1, htpc, htpr9, htm9, ht_176, ht_184⟩ :=
    uwm_s1i_phase hcode.uwm hcode.s1i ly hly (unrankWots ly rank) s9 hs9pc hs9_digs
      ((hs9pr8 .x8 (by simp)).trans hs8_8) ((hs9pr8 .x22 (by simp)).trans hs8_22)
      ((hs9pr8 .x27 (by simp)).trans hs8_27)
  have ht_x2 : t.getReg .x2 = s1.getReg .x2 :=
    (htpr9 .x2 (by simp [uwmS1Clob])).trans ((hs9pr8 .x2 (by simp)).trans hs8_x2)
  have ht_x3 : t.getReg .x3 = s1.getReg .x3 :=
    (htpr9 .x3 (by simp [uwmS1Clob])).trans ((hs9pr8 .x3 (by simp)).trans hs8_x3)
  have ht_x4 : t.getReg .x4 = s1.getReg .x4 :=
    (htpr9 .x4 (by simp [uwmS1Clob])).trans ((hs9pr8 .x4 (by simp)).trans hs8_x4)
  have hm_8_t : MemEqOutside [(0x1260, 0x1320)] s8 t := by
    have h9 : MemEqOutside [(0x1260, 0x1320)] s8 s9 := hs9m8.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., by decide, by decide⟩)
    have ht : MemEqOutside [(0x1260, 0x1320)] s9 t := htm9.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., by decide, by decide⟩)
    exact h9.trans ht
  refine ⟨_, _, t, (((((((hstSp.trans hstCall).trans hstDm).trans hblkPD).trans hstL).trans hblkRI).trans hstR).trans hstP).trans hstS1,
    by dsimp only [uwmPostDmSym.res, uwmRInitSym.res]; omega,
    htpc, ht_x2, ht_x3, ht_x4, ((sgMemEq_nil_weaken hm_1_5).trans hm_5_8).trans hm_8_t,
    hs9_digs.of_memEqOutside htm9 (fun c hc r hr => by
      simp only [List.mem_singleton] at hr; subst hr; left
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega),
    (htm9 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide)).trans hs9_21,
    ht_176, ht_184⟩

/-- Full specification of S=2802 `unrank_wots_mitm` in `signImage`:
    writes `WotsDigsInMem t digs (htL ly)`, digit-21 pad `0` (for `ly = 2`),
    `step1Idx ly digs` at `ADDR_WOTS_DIGS + 22*8` (`0x1310`), and
    `step1Idx2 ly digs` at `ADDR_WOTS_DIGS + 23*8` (`0x1318`) for `digs = unrankWots ly rank`. -/
theorem unrankWotsMitM_spec {image : Image}
    (hcode : SgUnrankWotsCode image)
    (hdm : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64)
    (ly rank : Nat) (hly : ly < 4) (hrk : rank < N_HTX ly)
    (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots_mitm)
    (hro : RodataAt s)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 398)
    (hdpB : Dp0TableAt s ADDR_DP0_B 11 66 516)
    (hcum : CumATableAt s)
    (hspLo : 0x100000 ≤ (s.getReg .x2).toNat) (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rank)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    let digs := unrankWots ly rank
    ∃ st cyc t,
      Steps image s st cyc t ∧
      cyc ≤ 57500 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 112, (s.getReg .x2).toNat), (0x1260, 0x1320)] s t ∧
      WotsDigsInMem t digs (htL ly) ∧
      t.getMem (ADDR_WOTS_DIGS + 168#64) = BitVec.ofNat 64 (wotsNat digs 21) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly digs) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hro_lo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_unrank_wots_mitm
  set sp := s.getReg .x2
  have hsp16M : sp.toNat ≤ 0x1000000 := by omega
  have hsp_sub_eq : ∀ (c : Word) (off : Nat), 0 < off → off ≤ 112 → c = BitVec.ofNat 64 (2 ^ 64 - off) →
      sp + c = BitVec.ofNat 64 (sp.toNat - off) := by
    intro c off hpos hoff hc; subst hc
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have : sp.toNat + (2 ^ 64 - off) = 2 ^ 64 + (sp.toNat - off) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsp_valid : ∀ (c : Word) (off : Nat), 8 ≤ off → off ≤ 112 → off % 8 = 0 →
      c = BitVec.ofNat 64 (2 ^ 64 - off) → accessValid (sp + c) 8 = true := by
    intro c off h8lo hoff h8 hc
    rw [hsp_sub_eq c off (by omega) hoff hc]
    exact accessValid_of_align8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hsp16  : sp + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (sp.toNat - 16)  := hsp_sub_eq _ 16  (by decide) (by decide) rfl
  have hsp24  : sp + 0xffffffffffffffe8#64 = BitVec.ofNat 64 (sp.toNat - 24)  := hsp_sub_eq _ 24  (by decide) (by decide) rfl
  have hsp32  : sp + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (sp.toNat - 32)  := hsp_sub_eq _ 32  (by decide) (by decide) rfl
  have hsp40  : sp + 0xffffffffffffffd8#64 = BitVec.ofNat 64 (sp.toNat - 40)  := hsp_sub_eq _ 40  (by decide) (by decide) rfl
  have hsp48  : sp + 0xffffffffffffffd0#64 = BitVec.ofNat 64 (sp.toNat - 48)  := hsp_sub_eq _ 48  (by decide) (by decide) rfl
  have hsp56  : sp + 0xffffffffffffffc8#64 = BitVec.ofNat 64 (sp.toNat - 56)  := hsp_sub_eq _ 56  (by decide) (by decide) rfl
  have hsp64  : sp + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (sp.toNat - 64)  := hsp_sub_eq _ 64  (by decide) (by decide) rfl
  have hsp72  : sp + 0xffffffffffffffb8#64 = BitVec.ofNat 64 (sp.toNat - 72)  := hsp_sub_eq _ 72  (by decide) (by decide) rfl
  have hsp80  : sp + 0xffffffffffffffb0#64 = BitVec.ofNat 64 (sp.toNat - 80)  := hsp_sub_eq _ 80  (by decide) (by decide) rfl
  have hsp88  : sp + 0xffffffffffffffa8#64 = BitVec.ofNat 64 (sp.toNat - 88)  := hsp_sub_eq _ 88  (by decide) (by decide) rfl
  have hsp96  : sp + 0xffffffffffffffa0#64 = BitVec.ofNat 64 (sp.toNat - 96)  := hsp_sub_eq _ 96  (by decide) (by decide) rfl
  have hsp104 : sp + 0xffffffffffffff98#64 = BitVec.ofNat 64 (sp.toNat - 104) := hsp_sub_eq _ 104 (by decide) (by decide) rfl
  have hsp112 : sp + 0xffffffffffffff90#64 = BitVec.ofNat 64 (sp.toNat - 112) := hsp_sub_eq _ 112 (by decide) (by decide) rfl
  have hsp_eq : s.getReg .x2 = sp := rfl
  -- 1. Prologue (`0..13`)
  have hblkPro := symRun_reloc uwmProSym uwmIndepPro (CodeAt.sub hcode.uwm 0 14 (by decide)) s (by rw [hpc, BitVec.add_zero])
    (by dsimp only [Result.obligs, Oblig.all, uwmProSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hsp_eq]
        refine ⟨hsp_valid _ 16 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 24 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 32 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 40 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 48 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 56 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 64 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 72 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 80 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 88 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 96 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 104 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 112 (by decide) (by decide) (by decide) rfl⟩)
  set s1 := uwmProSym.res.st.toState s (uwmProSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x38#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmProSym.res, E.eval]
    rw [BitVec.add_zero]; exact bv_reloc_pc0 base 0x38#64
  have hs1pr : RegsPreserved [.x2] s s1 := regsPreserved_of_sym uwmPresPro s _
  have hs1_sp : s1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := by
    rw [SymState.toState_getReg]; dsimp only [uwmProSym.res, RegFile.get, E.eval, BinOp.eval]
    exact hsp112
  have hs1m : MemEqOutside [(sp.toNat - 112, sp.toNat)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [uwmProSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        rw [hsp_eq] at h
        first | rw [hsp16] at h | rw [hsp24] at h | rw [hsp32] at h | rw [hsp40] at h
              | rw [hsp48] at h | rw [hsp56] at h | rw [hsp64] at h | rw [hsp72] at h
              | rw [hsp80] at h | rw [hsp88] at h | rw [hsp96] at h | rw [hsp104] at h
              | rw [hsp112] at h
        rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega))
  set slots : List (Nat × Word) :=
    [(16, s.getReg .x27), (24, s.getReg .x26), (32, s.getReg .x25), (40, s.getReg .x24),
     (48, s.getReg .x23), (56, s.getReg .x22), (64, s.getReg .x21), (72, s.getReg .x20),
     (80, s.getReg .x19), (88, s.getReg .x18), (96, s.getReg .x9), (104, s.getReg .x8),
     (112, s.getReg .x1)]
  have hs1_slots_eq : uwmProSym.res.st.mem.map (fun p => (p.1.eval s, p.2.eval s)) =
      slots.map (fun q => (BitVec.ofNat 64 (sp.toNat - q.1), q.2)) := by
    dsimp only [uwmProSym.res, slots, List.map, Addr.eval, E.eval, BinOp.eval]
    rw [hsp_eq, hsp16, hsp24, hsp32, hsp40, hsp48, hsp56, hsp64, hsp72, hsp80, hsp88, hsp96, hsp104, hsp112]
  have hs1_slot : ∀ k v, (k, v) ∈ slots → s1.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hm => by
    rw [SymState.toState_getMem]
    exact memEval_sp_slot hspLo hsp16M hs1_slots_eq (by dsimp only [slots, List.map]; decide)
      (by intro q hq; dsimp only [slots] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)) hm
  -- 2. Body (`14..226`)
  have hs1_ro : RodataAt s1 := hro.of_memEqOutside hs1m
    (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact hspHi)
  have hs1_dpA : Dp0TableAt s1 ADDR_DP0_A 11 43 398 :=
    hdpA.of_memEqOutside hs1m le_rfl (by decide) (by decide)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DP0_A]; omega)
  have hs1_dpB : Dp0TableAt s1 ADDR_DP0_B 11 66 516 :=
    hdpB.of_memEqOutside hs1m le_rfl (by decide) (by decide)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DP0_B]; omega)
  have hs1_cum : CumATableAt s1 :=
    hcum.of_memEqOutside hs1m (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; omega)
  obtain ⟨stB, cycB, sB, hstB, hcycB, hsBpc, hsB_sp, hsB_x3, hsB_x4, hsBm1, hsB_digs, hsB_21, hsB_s1i, hsB_s1i2⟩ :=
    uwm_body_spec hcode hdm ly rank hly hrk s1 hs1pc hs1_ro hs1_dpA hs1_dpB hs1_cum
      ((hs1pr .x10 (by simp)).trans ha0) ((hs1pr .x11 (by simp)).trans ha1) ((hs1pr .x12 (by simp)).trans ha2)
  -- 3. Epilogue (`227..240`) + ret (`241`)
  have hsp_ep_eq : ∀ (off : Nat), off ≤ 96 →
      BitVec.ofNat 64 (sp.toNat - 112) + BitVec.ofNat 64 off = BitVec.ofNat 64 (sp.toNat - (112 - off)) := by
    intro off hoff; rw [bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
  have hsp_ep_valid : ∀ (off : Nat), off ≤ 96 → off % 8 = 0 →
      accessValid (BitVec.ofNat 64 (sp.toNat - 112) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff h8; rw [hsp_ep_eq off hoff]
    exact accessValid_of_align8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hsB_sp' : sB.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := hsB_sp.trans hs1_sp
  have hblkEp := symRun_reloc uwmEpSym uwmIndepEp (CodeAt.sub hcode.uwm 227 14 (by decide)) sB hsBpc
    (by dsimp only [Result.obligs, Oblig.all, uwmEpSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsB_sp']
        refine ⟨hsp_ep_valid 96 (by decide) (by decide), hsp_ep_valid 88 (by decide) (by decide),
                hsp_ep_valid 80 (by decide) (by decide), hsp_ep_valid 72 (by decide) (by decide),
                hsp_ep_valid 64 (by decide) (by decide), hsp_ep_valid 56 (by decide) (by decide),
                hsp_ep_valid 48 (by decide) (by decide), hsp_ep_valid 40 (by decide) (by decide),
                hsp_ep_valid 32 (by decide) (by decide), hsp_ep_valid 24 (by decide) (by decide),
                hsp_ep_valid 16 (by decide) (by decide), hsp_ep_valid 8  (by decide) (by decide),
                by rw [BitVec.add_zero]; exact accessValid_of_align8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
                     (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩)
  set sE := uwmEpSym.res.st.toState sB (uwmEpSym.res.pc.eval sB + ((base + 0x38c#64) - 0x1000#64))
  have hsEpc : sE.pc = base + 0x3c4#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmEpSym.res, E.eval]
    exact bv_reloc_off base 0x38c#64 0x1038#64 0x3c4#64 (by decide)
  have hsEmB : MemEqOutside [] sB sE := memEqOutside_of_sym_empty uwmMemEp sB _
  have hret := Steps.of_ret hcode.uwm 241 rfl sE hsEpc
  set t := sE.setPC (sE.getReg .x1 &&& ~~~1#64)
  have hsB_slot : ∀ k v, (k, v) ∈ slots → sB.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hm => by
    have hk112 : k ≤ 112 := by
      dsimp only [slots] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h <;> (have := (Prod.mk.inj h).1; omega)
    exact (hsBm1 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                       right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs1_slot k v hm)
  have hsE_ra : sE.getReg .x1 = s.getReg .x1 := by
    rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]
    rw [hsB_sp']; exact hsB_slot 112 _ (by simp [slots])
  have hsE_sp : sE.getReg .x2 = sp := by
    rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hsB_sp', show (112#64 : Word) = BitVec.ofNat 64 112 from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hrest : ∀ (r : Reg) (off : Nat), off ≤ 96 → (112 - off, s.getReg r) ∈ slots →
      sB.getMem (sB.getReg .x2 + BitVec.ofNat 64 off) = s.getReg r := fun r off hoff hm => by
    rw [hsB_sp', hsp_ep_eq off hoff]; exact hsB_slot (112 - off) _ hm
  have hpres_all : RegsPreserved callerClob s t := by
    intro r hr
    have hnot := not_mem_callerClob_cases r hr
    change sE.getReg r = s.getReg r
    rcases hnot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [MachineState.getReg]
    · exact hsE_ra
    · exact hsE_sp
    · exact ((regsPreserved_of_sym uwmPresEp sB _) .x3 (by decide)).trans (hsB_x3.trans (hs1pr .x3 (by simp)))
    · exact ((regsPreserved_of_sym uwmPresEp sB _) .x4 (by decide)).trans (hsB_x4.trans (hs1pr .x4 (by simp)))
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x8 8 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x9 16 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x18 24 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x19 32 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x20 40 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x21 48 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x22 56 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x23 64 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x24 72 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x25 80 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x26 88 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x27 96 (by decide) (by simp [slots])
  have hm_all : MemEqOutside [(sp.toNat - 112, sp.toNat), (0x1260, 0x1320)] s t := by
    have h1 : MemEqOutside [(sp.toNat - 112, sp.toNat), (0x1260, 0x1320)] s s1 := hs1m.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)
    have h2 : MemEqOutside [(sp.toNat - 112, sp.toNat), (0x1260, 0x1320)] s1 sB := hsBm1.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
    exact ((h1.trans h2).trans (sgMemEq_nil_weaken hsEmB)).trans (fun _ _ => rfl)
  refine ⟨_, _, t, ((hblkPro.trans hstB).trans hblkEp).trans hret,
    by dsimp only [uwmProSym.res, uwmEpSym.res]; omega,
    by change sE.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64; rw [hsE_ra],
    hpres_all, hm_all,
    hsB_digs.of_memEqOutside hsEmB (by simp),
    (hsEmB _ (by simp)).trans hsB_21,
    (hsEmB _ (by simp)).trans hsB_s1i,
    (hsEmB _ (by simp)).trans hsB_s1i2⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
