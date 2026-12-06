import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-!
# F5_2871 `unpack_sig` counter-field decoder `vstub` (`UnpackSigStub.lean`)

`VF_CODE_vstub` (92 words appended to the verify image at `VF_PC_vstub = 0x24f8`) is called by `unpack_sig` word 51
(`jal ra, vstub`) once the 177 base-35 digits are peeled off the tail, so `ADDR_TAIL` holds the top field `top`
(`TailLimbsHold`). It
1. peels the four counter remainders and the simplex rank with five `divmod_u32` calls (divisors `step 0 .. step 3`,
   `simplexCard`), leaving `topUp top` (the `salt ++ remMid` part) in `ADDR_TAIL`;
2. unranks the rank in the combinatorial number system: three upward scans for the largest `S` with `C(S, k) ≤ r`
   (`k = 4, 3, 2`, binomials by the closed form `n (n - 1) .. / k!`), then `S0 = r - C(S3, 4) - C(S2, 3) - C(S1, 2)`;
3. stores `ctr_l = b_l * step l + rem_l` (`b = (S0, S1 - S0 - 1, S2 - S1 - 1, S3 - S2 - 1)`) at `ADDR_CTRS`;
4. sets `t0 = 0x2000` (the word it replaces) and returns.

`vstub_spec`: the stored counters are `Wire.topCtr top l` (the decoded counters of `decodeSig`), the tail holds
`Wire.topUp top`; the unranked point is identified through `Simplex.eq_unrank_of_rank` (its rank is the peeled digit).
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Simplex
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Binomials: closed forms and the machine's values -/

theorem choose_four_eq (n : Nat) : n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  congr 1
  simp only [Nat.descFactorial, Nat.sub_zero]; ring

theorem choose_three_eq (n : Nat) : n.choose 3 = n * (n - 1) * (n - 2) / 6 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  congr 1
  simp only [Nat.descFactorial, Nat.sub_zero]; ring

private theorem c4_tab : ∀ S : Fin 76, 3 ≤ S.val →
    rv64_divu (BitVec.ofNat 64 S.val * (BitVec.ofNat 64 S.val + 1#64) *
      (BitVec.ofNat 64 S.val + 18446744073709551615#64) * (BitVec.ofNat 64 S.val + 18446744073709551614#64)) 24#64 =
      BitVec.ofNat 64 ((S.val + 1) * (S.val + 1 - 1) * (S.val + 1 - 2) * (S.val + 1 - 3) / 24) := by
  decide

private theorem c3_tab : ∀ S : Fin 76, 2 ≤ S.val →
    rv64_divu (BitVec.ofNat 64 S.val * (BitVec.ofNat 64 S.val + 1#64) *
      (BitVec.ofNat 64 S.val + 18446744073709551615#64)) 6#64 =
      BitVec.ofNat 64 ((S.val + 1) * (S.val + 1 - 1) * (S.val + 1 - 2) / 6) := by
  decide

private theorem c2_tab : ∀ S : Fin 76,
    (BitVec.ofNat 64 S.val * (BitVec.ofNat 64 S.val + 1#64)) >>> 1 =
      BitVec.ofNat 64 ((S.val + 1) * (S.val + 1 - 1) / 2) := by
  decide

theorem c4_mach (S : Nat) (h3 : 3 ≤ S) (h75 : S ≤ 75) :
    rv64_divu (BitVec.ofNat 64 S * (BitVec.ofNat 64 S + 1#64) *
      (BitVec.ofNat 64 S + 18446744073709551615#64) * (BitVec.ofNat 64 S + 18446744073709551614#64)) 24#64 =
      BitVec.ofNat 64 ((S + 1).choose 4) := by
  rw [choose_four_eq]; exact c4_tab ⟨S, by omega⟩ h3

theorem c3_mach (S : Nat) (h2 : 2 ≤ S) (h75 : S ≤ 75) :
    rv64_divu (BitVec.ofNat 64 S * (BitVec.ofNat 64 S + 1#64) *
      (BitVec.ofNat 64 S + 18446744073709551615#64)) 6#64 = BitVec.ofNat 64 ((S + 1).choose 3) := by
  rw [choose_three_eq]; exact c3_tab ⟨S, by omega⟩ h2

theorem c2_mach (S : Nat) (h75 : S ≤ 75) :
    (BitVec.ofNat 64 S * (BitVec.ofNat 64 S + 1#64)) >>> 1 = BitVec.ofNat 64 ((S + 1).choose 2) := by
  rw [Nat.choose_two_right]; exact c2_tab ⟨S, by omega⟩

private theorem c4_lt {n : Nat} (hn : n ≤ 76) : n.choose 4 < 2 ^ 64 := by
  have h := choose_le 4 hn
  rw [choose_four_eq 76] at h
  have : 76 * (76 - 1) * (76 - 2) * (76 - 3) / 24 = 1282975 := by decide
  omega

private theorem c3_lt {n : Nat} (hn : n ≤ 76) : n.choose 3 < 2 ^ 64 := by
  have h := choose_le 3 hn
  rw [choose_three_eq 76] at h
  have : 76 * (76 - 1) * (76 - 2) / 6 = 70300 := by decide
  omega

private theorem c2_lt {n : Nat} (hn : n ≤ 76) : n.choose 2 < 2 ^ 64 := by
  have h := choose_le 2 hn
  rw [Nat.choose_two_right 76] at h
  have : 76 * (76 - 1) / 2 = 2850 := by decide
  omega

theorem bv_ofNat_mul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

/-! ### Code slices of `vstub` -/

theorem vsSub (idx len : Nat) (blk : List (BitVec 32))
    (h : blk = (VF_CODE_vstub.drop idx).take len) (hle : idx + len ≤ 92) :
    CodeAt verifyImage (VF_PC_vstub + BitVec.ofNat 64 (4 * idx)) blk := by
  rw [h]; exact CodeAt.sub codeAt_VF_vstub idx len hle

private def vsBlkB0 : List (BitVec 32) := VF_CODE_vstub.take 3
private def vsBlkB1 : List (BitVec 32) := (VF_CODE_vstub.drop 4).take 3
private def vsBlkB2 : List (BitVec 32) := (VF_CODE_vstub.drop 8).take 3
private def vsBlkB3 : List (BitVec 32) := (VF_CODE_vstub.drop 12).take 3
private def vsBlkB4 : List (BitVec 32) := (VF_CODE_vstub.drop 16).take 3
private def vsBlkI4 : List (BitVec 32) := (VF_CODE_vstub.drop 20).take 2
private def vsBlkL4 : List (BitVec 32) := (VF_CODE_vstub.drop 22).take 10
private def vsBlkN4 : List (BitVec 32) := (VF_CODE_vstub.drop 32).take 3
private def vsBlkD4 : List (BitVec 32) := (VF_CODE_vstub.drop 35).take 3
private def vsBlkL3 : List (BitVec 32) := (VF_CODE_vstub.drop 38).take 8
private def vsBlkN3 : List (BitVec 32) := (VF_CODE_vstub.drop 46).take 3
private def vsBlkD3 : List (BitVec 32) := (VF_CODE_vstub.drop 49).take 3
private def vsBlkL2 : List (BitVec 32) := (VF_CODE_vstub.drop 52).take 5
private def vsBlkN2 : List (BitVec 32) := (VF_CODE_vstub.drop 57).take 3
private def vsBlkFin : List (BitVec 32) := (VF_CODE_vstub.drop 60).take 31

shrincs_block vsSymB0 := symRun {} vsBlkB0 0x1000#64 6
shrincs_block vsSymB1 := symRun {} vsBlkB1 0x1000#64 6
shrincs_block vsSymB2 := symRun {} vsBlkB2 0x1000#64 6
shrincs_block vsSymB3 := symRun {} vsBlkB3 0x1000#64 6
shrincs_block vsSymB4 := symRun {} vsBlkB4 0x1000#64 6
shrincs_block vsSymI4 := symRun {} vsBlkI4 0x1000#64 4
shrincs_block vsSymL4 := symRun {} vsBlkL4 0x1000#64 14
shrincs_block vsSymN4 := symRun {} vsBlkN4 0x1000#64 6
shrincs_block vsSymD4 := symRun {} vsBlkD4 0x1000#64 6
shrincs_block vsSymL3 := symRun {} vsBlkL3 0x1000#64 12
shrincs_block vsSymN3 := symRun {} vsBlkN3 0x1000#64 6
shrincs_block vsSymD3 := symRun {} vsBlkD3 0x1000#64 6
shrincs_block vsSymL2 := symRun {} vsBlkL2 0x1000#64 8
shrincs_block vsSymN2 := symRun {} vsBlkN2 0x1000#64 6
shrincs_block vsSymFin := symRun {} vsBlkFin 0x1000#64 36

private theorem vsIndepB0 : allPcIndep vsBlkB0 = true := by decide
private theorem vsIndepB1 : allPcIndep vsBlkB1 = true := by decide
private theorem vsIndepB2 : allPcIndep vsBlkB2 = true := by decide
private theorem vsIndepB3 : allPcIndep vsBlkB3 = true := by decide
private theorem vsIndepB4 : allPcIndep vsBlkB4 = true := by decide
private theorem vsIndepI4 : allPcIndep vsBlkI4 = true := by decide
private theorem vsIndepL4 : allPcIndep vsBlkL4 = true := by decide
private theorem vsIndepN4 : allPcIndep vsBlkN4 = true := by decide
private theorem vsIndepD4 : allPcIndep vsBlkD4 = true := by decide
private theorem vsIndepL3 : allPcIndep vsBlkL3 = true := by decide
private theorem vsIndepN3 : allPcIndep vsBlkN3 = true := by decide
private theorem vsIndepD3 : allPcIndep vsBlkD3 = true := by decide
private theorem vsIndepL2 : allPcIndep vsBlkL2 = true := by decide
private theorem vsIndepN2 : allPcIndep vsBlkN2 = true := by decide
private theorem vsIndepFin : allPcIndep vsBlkFin = true := by decide

private theorem vsMemNilB0 : vsSymB0.res.st.mem = [] := rfl
private theorem vsMemNilB1 : vsSymB1.res.st.mem = [] := rfl
private theorem vsMemNilB2 : vsSymB2.res.st.mem = [] := rfl
private theorem vsMemNilB3 : vsSymB3.res.st.mem = [] := rfl
private theorem vsMemNilB4 : vsSymB4.res.st.mem = [] := rfl
private theorem vsMemNilI4 : vsSymI4.res.st.mem = [] := rfl
private theorem vsMemNilL4 : vsSymL4.res.st.mem = [] := rfl
private theorem vsMemNilN4 : vsSymN4.res.st.mem = [] := rfl
private theorem vsMemNilD4 : vsSymD4.res.st.mem = [] := rfl
private theorem vsMemNilL3 : vsSymL3.res.st.mem = [] := rfl
private theorem vsMemNilN3 : vsSymN3.res.st.mem = [] := rfl
private theorem vsMemNilD3 : vsSymD3.res.st.mem = [] := rfl
private theorem vsMemNilL2 : vsSymL2.res.st.mem = [] := rfl
private theorem vsMemNilN2 : vsSymN2.res.st.mem = [] := rfl

private abbrev VB : Word := VF_PC_vstub

/-- `jalr zero, 0(s4)`: return through `x20`. -/
theorem Steps.of_jr20 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x000a0067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x20 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x20 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc]; rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x20 0#12)) =
      some (s.setPC (s.getReg .x20 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-! ### The three binomial scans -/

/-- Scan for `k = 4` (`[22..34]`, exit to `[35]`): from `S` (`x11`) with `C(S, 4) ≤ r` (`x31 = C(S, 4)`) to the
largest `S3` with `C(S3, 4) ≤ r`. -/
private theorem vs_loop4 (r : Nat) (hr : r < (76 : Nat).choose 4) :
    ∀ (n S : Nat), S + n = 76 → 3 ≤ S → S.choose 4 ≤ r → ∀ (s : MachineState),
      s.pc = VB + BitVec.ofNat 64 (4 * 22) →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x11 = BitVec.ofNat 64 S →
      s.getReg .x31 = BitVec.ofNat 64 (S.choose 4) →
      ∃ st cyc t S3,
        st ≤ 13 * n ∧ cyc ≤ 25 * n ∧
        Steps verifyImage s st cyc t ∧
        t.pc = VB + BitVec.ofNat 64 (4 * 35) ∧
        S ≤ S3 ∧ S3 ≤ 75 ∧ S3.choose 4 ≤ r ∧ r < (S3 + 1).choose 4 ∧
        t.getReg .x10 = BitVec.ofNat 64 r ∧
        t.getReg .x11 = BitVec.ofNat 64 S3 ∧
        t.getReg .x31 = BitVec.ofNat 64 (S3.choose 4) ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro S hS _ hle
    have : (76 : Nat).choose 4 ≤ S.choose 4 := choose_le 4 (by omega)
    omega
  | succ m ih =>
    intro S hS h3 hle s hpc h10 h11 h31
    have hS75 : S ≤ 75 := by omega
    have hst := symRun_reloc vsSymL4 vsIndepL4 (vsSub 22 10 vsBlkL4 rfl (by decide)) s hpc
      (by simp [Result.obligs, vsSymL4.res, Oblig.all])
    set s1 := vsSymL4.res.st.toState s (vsSymL4.res.pc.eval s + ((VB + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vsMemNilL4 s _
    have hC : rv64_divu (BitVec.ofNat 64 S * (BitVec.ofNat 64 S + 1#64) *
        (BitVec.ofNat 64 S + 18446744073709551615#64) * (BitVec.ofNat 64 S + 18446744073709551614#64)) 24#64 =
        BitVec.ofNat 64 ((S + 1).choose 4) := c4_mach S h3 hS75
    have hCl : (S + 1).choose 4 < 2 ^ 64 := c4_lt (by omega)
    have hrl : r < 2 ^ 64 := lt_trans hr (c4_lt le_rfl)
    have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 ((S + 1).choose 4) := by
      rw [hs1, SymState.toState_getReg]
      simp only [vsSymL4.res, RegFile.get, E.eval, BinOp.eval, h11]
      exact hC
    have hcmp : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 ((S + 1).choose 4)) =
        decide (r < (S + 1).choose 4) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrl, bv_ofNat_toNat_of_lt hCl]
    have hs1_pc : s1.pc = if r < (S + 1).choose 4 then VB + BitVec.ofNat 64 (4 * 35)
        else VB + BitVec.ofNat 64 (4 * 32) := by
      rw [hs1, SymState.toState_pc]
      simp only [vsSymL4.res, E.eval, BinOp.eval, CmpOp.eval, h10, h11, hC, hcmp]
      by_cases hlt : r < (S + 1).choose 4
      · simp only [hlt, decide_true, ↓reduceIte]; decide
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
    by_cases hlt : r < (S + 1).choose 4
    · rw [if_pos hlt] at hs1_pc
      refine ⟨_, _, s1, S, by simp [vsSymL4.res]; omega, by simp [vsSymL4.res]; omega, hst, hs1_pc,
        le_rfl, hS75, hle, hlt, ?_, ?_, ?_, ?_, hmem1⟩
      · rw [hreg1 .x10 (by decide), h10]
      · rw [hreg1 .x11 (by decide), h11]
      · rw [hreg1 .x31 (by decide), h31]
      · exact hreg1.mono (by decide)
    · rw [if_neg hlt] at hs1_pc
      have hle' : (S + 1).choose 4 ≤ r := by omega
      have hstN := symRun_reloc vsSymN4 vsIndepN4 (vsSub 32 3 vsBlkN4 rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, vsSymN4.res, Oblig.all])
      set s2 := vsSymN4.res.st.toState s1 (vsSymN4.res.pc.eval s1 + ((VB + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hs2
      have hreg2 : RegsPreserved [.x11, .x31] s1 s2 := SymState.regsPreserved (by decide) s1 _
      have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vsMemNilN4 s1 _
      have hs2_pc : s2.pc = VB + BitVec.ofNat 64 (4 * 22) := by
        rw [hs2, SymState.toState_pc]; simp only [vsSymN4.res, E.eval]; decide
      have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (S + 1) := by
        rw [hs2, SymState.toState_getReg]
        simp only [vsSymN4.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x11 (by decide), h11]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 ((S + 1).choose 4) := by
        rw [hs2, SymState.toState_getReg]
        simp only [vsSymN4.res, RegFile.get, E.eval]; exact hs1_6
      have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 r := by
        rw [hreg2 .x10 (by decide), hreg1 .x10 (by decide), h10]
      have hm : m ≠ 0 := by
        intro hm0
        have hS1 : S + 1 = 76 := by omega
        rw [hS1] at hle'; omega
      obtain ⟨st, cyc, t, S3, hst_le, hcyc_le, hstT, htpc, hS3a, hS3b, hS3c, hS3d, ht10, ht11, ht31, hregT, hmemT⟩ :=
        ih (S + 1) (by omega) (by omega) hle' s2 hs2_pc hs2_10 hs2_11 hs2_31
      refine ⟨_, _, t, S3, ?_, ?_, (hst.trans hstN).trans hstT, htpc, by omega, hS3b, hS3c, hS3d, ht10, ht11, ht31,
        (hreg1.trans hreg2 (by decide) (by decide)).trans hregT (fun _ h => h) (fun _ h => h),
        fun a => (hmemT a).trans ((hmem2 a).trans (hmem1 a))⟩
      · simp only [vsSymL4.res, vsSymN4.res]; omega
      · simp only [vsSymL4.res, vsSymN4.res]; omega

/-- Scan for `k = 3` (`[38..48]`, exit to `[49]`; `S` in `x29`). -/
private theorem vs_loop3 (r : Nat) (hr : r < (76 : Nat).choose 3) :
    ∀ (n S : Nat), S + n = 76 → 2 ≤ S → S.choose 3 ≤ r → ∀ (s : MachineState),
      s.pc = VB + BitVec.ofNat 64 (4 * 38) →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x29 = BitVec.ofNat 64 S →
      s.getReg .x31 = BitVec.ofNat 64 (S.choose 3) →
      ∃ st cyc t S2,
        st ≤ 11 * n ∧ cyc ≤ 20 * n ∧
        Steps verifyImage s st cyc t ∧
        t.pc = VB + BitVec.ofNat 64 (4 * 49) ∧
        S ≤ S2 ∧ S2 ≤ 75 ∧ S2.choose 3 ≤ r ∧ r < (S2 + 1).choose 3 ∧
        t.getReg .x10 = BitVec.ofNat 64 r ∧
        t.getReg .x29 = BitVec.ofNat 64 S2 ∧
        t.getReg .x31 = BitVec.ofNat 64 (S2.choose 3) ∧
        RegsPreserved [.x5, .x6, .x7, .x29, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro S hS _ hle
    have : (76 : Nat).choose 3 ≤ S.choose 3 := choose_le 3 (by omega)
    omega
  | succ m ih =>
    intro S hS h2 hle s hpc h10 h29 h31
    have hS75 : S ≤ 75 := by omega
    have hst := symRun_reloc vsSymL3 vsIndepL3 (vsSub 38 8 vsBlkL3 rfl (by decide)) s hpc
      (by simp [Result.obligs, vsSymL3.res, Oblig.all])
    set s1 := vsSymL3.res.st.toState s (vsSymL3.res.pc.eval s + ((VB + BitVec.ofNat 64 (4 * 38)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vsMemNilL3 s _
    have hC : rv64_divu (BitVec.ofNat 64 S * (BitVec.ofNat 64 S + 1#64) *
        (BitVec.ofNat 64 S + 18446744073709551615#64)) 6#64 = BitVec.ofNat 64 ((S + 1).choose 3) :=
      c3_mach S h2 hS75
    have hCl : (S + 1).choose 3 < 2 ^ 64 := c3_lt (by omega)
    have hrl : r < 2 ^ 64 := lt_trans hr (c3_lt le_rfl)
    have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 ((S + 1).choose 3) := by
      rw [hs1, SymState.toState_getReg]
      simp only [vsSymL3.res, RegFile.get, E.eval, BinOp.eval, h29]
      exact hC
    have hcmp : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 ((S + 1).choose 3)) =
        decide (r < (S + 1).choose 3) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrl, bv_ofNat_toNat_of_lt hCl]
    have hs1_pc : s1.pc = if r < (S + 1).choose 3 then VB + BitVec.ofNat 64 (4 * 49)
        else VB + BitVec.ofNat 64 (4 * 46) := by
      rw [hs1, SymState.toState_pc]
      simp only [vsSymL3.res, E.eval, BinOp.eval, CmpOp.eval, h10, h29, hC, hcmp]
      by_cases hlt : r < (S + 1).choose 3
      · simp only [hlt, decide_true, ↓reduceIte]; decide
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
    by_cases hlt : r < (S + 1).choose 3
    · rw [if_pos hlt] at hs1_pc
      refine ⟨_, _, s1, S, by simp [vsSymL3.res]; omega, by simp [vsSymL3.res]; omega, hst, hs1_pc,
        le_rfl, hS75, hle, hlt, ?_, ?_, ?_, ?_, hmem1⟩
      · rw [hreg1 .x10 (by decide), h10]
      · rw [hreg1 .x29 (by decide), h29]
      · rw [hreg1 .x31 (by decide), h31]
      · exact hreg1.mono (by decide)
    · rw [if_neg hlt] at hs1_pc
      have hle' : (S + 1).choose 3 ≤ r := by omega
      have hstN := symRun_reloc vsSymN3 vsIndepN3 (vsSub 46 3 vsBlkN3 rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, vsSymN3.res, Oblig.all])
      set s2 := vsSymN3.res.st.toState s1 (vsSymN3.res.pc.eval s1 + ((VB + BitVec.ofNat 64 (4 * 46)) - 0x1000#64)) with hs2
      have hreg2 : RegsPreserved [.x29, .x31] s1 s2 := SymState.regsPreserved (by decide) s1 _
      have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vsMemNilN3 s1 _
      have hs2_pc : s2.pc = VB + BitVec.ofNat 64 (4 * 38) := by
        rw [hs2, SymState.toState_pc]; simp only [vsSymN3.res, E.eval]; decide
      have hs2_29 : s2.getReg .x29 = BitVec.ofNat 64 (S + 1) := by
        rw [hs2, SymState.toState_getReg]
        simp only [vsSymN3.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x29 (by decide), h29]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 ((S + 1).choose 3) := by
        rw [hs2, SymState.toState_getReg]
        simp only [vsSymN3.res, RegFile.get, E.eval]; exact hs1_6
      have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 r := by
        rw [hreg2 .x10 (by decide), hreg1 .x10 (by decide), h10]
      have hm : m ≠ 0 := by
        intro hm0
        have hS1 : S + 1 = 76 := by omega
        rw [hS1] at hle'; omega
      obtain ⟨st, cyc, t, S2, hst_le, hcyc_le, hstT, htpc, hS2a, hS2b, hS2c, hS2d, ht10, ht29, ht31, hregT, hmemT⟩ :=
        ih (S + 1) (by omega) (by omega) hle' s2 hs2_pc hs2_10 hs2_29 hs2_31
      refine ⟨_, _, t, S2, ?_, ?_, (hst.trans hstN).trans hstT, htpc, by omega, hS2b, hS2c, hS2d, ht10, ht29, ht31,
        (hreg1.trans hreg2 (by decide) (by decide)).trans hregT (fun _ h => h) (fun _ h => h),
        fun a => (hmemT a).trans ((hmem2 a).trans (hmem1 a))⟩
      · simp only [vsSymL3.res, vsSymN3.res]; omega
      · simp only [vsSymL3.res, vsSymN3.res]; omega

/-- Scan for `k = 2` (`[52..59]`, exit to `[60]`; `S` in `x30`). -/
private theorem vs_loop2 (r : Nat) (hr : r < (76 : Nat).choose 2) :
    ∀ (n S : Nat), S + n = 76 → 1 ≤ S → S.choose 2 ≤ r → ∀ (s : MachineState),
      s.pc = VB + BitVec.ofNat 64 (4 * 52) →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x30 = BitVec.ofNat 64 S →
      s.getReg .x31 = BitVec.ofNat 64 (S.choose 2) →
      ∃ st cyc t S1,
        st ≤ 8 * n ∧ cyc ≤ 11 * n ∧
        Steps verifyImage s st cyc t ∧
        t.pc = VB + BitVec.ofNat 64 (4 * 60) ∧
        S ≤ S1 ∧ S1 ≤ 75 ∧ S1.choose 2 ≤ r ∧ r < (S1 + 1).choose 2 ∧
        t.getReg .x10 = BitVec.ofNat 64 r ∧
        t.getReg .x30 = BitVec.ofNat 64 S1 ∧
        t.getReg .x31 = BitVec.ofNat 64 (S1.choose 2) ∧
        RegsPreserved [.x5, .x6, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro S hS _ hle
    have : (76 : Nat).choose 2 ≤ S.choose 2 := choose_le 2 (by omega)
    omega
  | succ m ih =>
    intro S hS h1 hle s hpc h10 h30 h31
    have hS75 : S ≤ 75 := by omega
    have hst := symRun_reloc vsSymL2 vsIndepL2 (vsSub 52 5 vsBlkL2 rfl (by decide)) s hpc
      (by simp [Result.obligs, vsSymL2.res, Oblig.all])
    set s1 := vsSymL2.res.st.toState s (vsSymL2.res.pc.eval s + ((VB + BitVec.ofNat 64 (4 * 52)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vsMemNilL2 s _
    have hC : (BitVec.ofNat 64 S * (BitVec.ofNat 64 S + 1#64)) >>> 1 = BitVec.ofNat 64 ((S + 1).choose 2) :=
      c2_mach S hS75
    have hCl : (S + 1).choose 2 < 2 ^ 64 := c2_lt (by omega)
    have hrl : r < 2 ^ 64 := lt_trans hr (c2_lt le_rfl)
    have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 ((S + 1).choose 2) := by
      rw [hs1, SymState.toState_getReg]
      simp only [vsSymL2.res, RegFile.get, E.eval, BinOp.eval, h30, show (1#64 : Word).toNat % 64 = 1 from rfl]
      exact hC
    have hcmp : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 ((S + 1).choose 2)) =
        decide (r < (S + 1).choose 2) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrl, bv_ofNat_toNat_of_lt hCl]
    have hs1_pc : s1.pc = if r < (S + 1).choose 2 then VB + BitVec.ofNat 64 (4 * 60)
        else VB + BitVec.ofNat 64 (4 * 57) := by
      rw [hs1, SymState.toState_pc]
      simp only [vsSymL2.res, E.eval, BinOp.eval, CmpOp.eval, h10, h30,
        show (1#64 : Word).toNat % 64 = 1 from rfl, hC, hcmp]
      by_cases hlt : r < (S + 1).choose 2
      · simp only [hlt, decide_true, ↓reduceIte]; decide
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
    by_cases hlt : r < (S + 1).choose 2
    · rw [if_pos hlt] at hs1_pc
      refine ⟨_, _, s1, S, by simp [vsSymL2.res]; omega, by simp [vsSymL2.res]; omega, hst, hs1_pc,
        le_rfl, hS75, hle, hlt, ?_, ?_, ?_, ?_, hmem1⟩
      · rw [hreg1 .x10 (by decide), h10]
      · rw [hreg1 .x30 (by decide), h30]
      · rw [hreg1 .x31 (by decide), h31]
      · exact hreg1.mono (by decide)
    · rw [if_neg hlt] at hs1_pc
      have hle' : (S + 1).choose 2 ≤ r := by omega
      have hstN := symRun_reloc vsSymN2 vsIndepN2 (vsSub 57 3 vsBlkN2 rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, vsSymN2.res, Oblig.all])
      set s2 := vsSymN2.res.st.toState s1 (vsSymN2.res.pc.eval s1 + ((VB + BitVec.ofNat 64 (4 * 57)) - 0x1000#64)) with hs2
      have hreg2 : RegsPreserved [.x30, .x31] s1 s2 := SymState.regsPreserved (by decide) s1 _
      have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vsMemNilN2 s1 _
      have hs2_pc : s2.pc = VB + BitVec.ofNat 64 (4 * 52) := by
        rw [hs2, SymState.toState_pc]; simp only [vsSymN2.res, E.eval]; decide
      have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (S + 1) := by
        rw [hs2, SymState.toState_getReg]
        simp only [vsSymN2.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x30 (by decide), h30]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 ((S + 1).choose 2) := by
        rw [hs2, SymState.toState_getReg]
        simp only [vsSymN2.res, RegFile.get, E.eval]; exact hs1_6
      have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 r := by
        rw [hreg2 .x10 (by decide), hreg1 .x10 (by decide), h10]
      have hm : m ≠ 0 := by
        intro hm0
        have hS1 : S + 1 = 76 := by omega
        rw [hS1] at hle'; omega
      obtain ⟨st, cyc, t, S1, hst_le, hcyc_le, hstT, htpc, hS1a, hS1b, hS1c, hS1d, ht10, ht30, ht31, hregT, hmemT⟩ :=
        ih (S + 1) (by omega) (by omega) hle' s2 hs2_pc hs2_10 hs2_30 hs2_31
      refine ⟨_, _, t, S1, ?_, ?_, (hst.trans hstN).trans hstT, htpc, by omega, hS1b, hS1c, hS1d, ht10, ht30, ht31,
        (hreg1.trans hreg2 (by decide) (by decide)).trans hregT (fun _ h => h) (fun _ h => h),
        fun a => (hmemT a).trans ((hmem2 a).trans (hmem1 a))⟩
      · simp only [vsSymL2.res, vsSymN2.res]; omega
      · simp only [vsSymL2.res, vsSymN2.res]; omega

/-! ### Unranking from the three scans -/

private theorem unrank_of_scan (r S3 S2 S1 : Nat) (hr : r < simplexCard)
    (h4a : S3.choose 4 ≤ r) (h4b : r < (S3 + 1).choose 4)
    (h3a : S2.choose 3 ≤ r - S3.choose 4) (h3b : r - S3.choose 4 < (S2 + 1).choose 3)
    (h2a : S1.choose 2 ≤ r - S3.choose 4 - S2.choose 3)
    (h2b : r - S3.choose 4 - S2.choose 3 < (S1 + 1).choose 2) :
    r - S3.choose 4 - S2.choose 3 - S1.choose 2 < S1 ∧ S1 < S2 ∧ S2 < S3 ∧ S3 < 76 ∧
    ∃ h : (r - S3.choose 4 - S2.choose 3 - S1.choose 2) +
        (S1 - (r - S3.choose 4 - S2.choose 3 - S1.choose 2) - 1) + (S2 - S1 - 1) + (S3 - S2 - 1) ≤ Kq,
      unrankSimplex4 ⟨r, hr⟩ = ⟨r - S3.choose 4 - S2.choose 3 - S1.choose 2,
        S1 - (r - S3.choose 4 - S2.choose 3 - S1.choose 2) - 1, S2 - S1 - 1, S3 - S2 - 1, h⟩ := by
  have hS3 : S3 < 76 := by
    by_contra hc
    have := choose_le 4 (show 76 ≤ S3 by omega)
    rw [← simplexCard_eq] at this; omega
  have hp4 : (S3 + 1).choose 4 = S3.choose 3 + S3.choose 4 := Nat.choose_succ_succ S3 3
  have hp3 : (S2 + 1).choose 3 = S2.choose 2 + S2.choose 3 := Nat.choose_succ_succ S2 2
  have hp2 : (S1 + 1).choose 2 = S1 + S1.choose 2 := choose_two_succ S1
  have h23 : S2 < S3 := by
    by_contra hc
    have := choose_le 3 (show S3 ≤ S2 by omega)
    omega
  have h12 : S1 < S2 := by
    by_contra hc
    have := choose_le 2 (show S2 ≤ S1 by omega)
    omega
  set S0 := r - S3.choose 4 - S2.choose 3 - S1.choose 2 with hS0
  have h01 : S0 < S1 := by omega
  have hb : S0 + (S1 - S0 - 1) + (S2 - S1 - 1) + (S3 - S2 - 1) ≤ Kq := by
    show _ ≤ 72; omega
  refine ⟨h01, h12, h23, hS3, hb, ?_⟩
  symm
  apply eq_unrank_of_rank
  apply Fin.ext
  show S0 + (S0 + (S1 - S0 - 1) + 1).choose 2 + (S0 + (S1 - S0 - 1) + 1 + (S2 - S1 - 1) + 1).choose 3 +
    (S0 + (S1 - S0 - 1) + 1 + (S2 - S1 - 1) + 1 + (S3 - S2 - 1) + 1).choose 4 = r
  rw [show S0 + (S1 - S0 - 1) + 1 = S1 by omega, show S1 + (S2 - S1 - 1) + 1 = S2 by omega,
    show S2 + (S3 - S2 - 1) + 1 = S3 by omega]
  omega

private theorem bv_sub_dec (a b : Nat) (hab : b < a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b + 18446744073709551615#64 = BitVec.ofNat 64 (a - b - 1) := by
  rw [bv_ofNat_sub (Nat.le_of_lt hab) ha]
  have h := bv_add_neg_one (n := a - b - 1) (by omega)
  rw [show a - b - 1 + 1 = a - b by omega] at h
  exact h

private theorem bv_mul_add (x m y : Nat) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 m + BitVec.ofNat 64 y = BitVec.ofNat 64 (x * m + y) := by
  rw [bv_ofNat_mul, bv_ofNat_add]

/-! ### `jal ra, divmod_u32` from `vstub` -/

private theorem vs_jal_divmod (s : MachineState) (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : VF_CODE_vstub[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (hpc : s.pc = VB + BitVec.ofNat 64 (4 * idx))
    (hdest : s.pc + signExtend21 off = 0x1600#64)
    (hret : (s.pc + 4#64) &&& ~~~1#64 = VB + BitVec.ofNat 64 (4 * (idx + 1)))
    (N D : Nat) (hN : N < 2 ^ 1152) (hD0 : 0 < D) (hD : D < 2 ^ 32)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 D) (htl : TailLimbsHold s N) :
    ∃ t, Steps verifyImage s 296 512 t ∧ t.pc = VB + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x10 = BitVec.ofNat 64 (N % D) ∧ TailLimbsHold t (N / D) ∧
      RegsPreserved (.x1 :: divmodClob) s t ∧ MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] s t := by
  have hf : fetch verifyImage s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at codeAt_VF_vstub idx w hw s hpc, hdec]
  have hj := Steps.of_jal_ra hf
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hs1
  have hs1_pc : s1.pc = 0x1600#64 := hdest
  obtain ⟨t, hstD, htpc, ht10, httl, hregD, hmemD⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s1 hs1_pc N D hN hD0 hD
      (by rw [hs1, jal_getReg_ne _ _ _ (by decide), h10])
      (fun k => by rw [hs1, jal_getMem]; exact htl k)
  refine ⟨t, Steps.of_eq (hj.trans hstD) rfl rfl, ?_, ht10, httl, ?_, ?_⟩
  · rw [htpc, hs1, jal_getReg_x1]; exact hret
  · intro r hr
    rw [hregD r (fun hm => hr (List.mem_cons_of_mem _ hm)), hs1,
      jal_getReg_ne _ _ _ (fun h => hr (h ▸ List.mem_cons_self))]
  · intro a ha; rw [hmemD a ha, hs1, jal_getMem]

/-! ### `vstub_spec` -/

def vstubClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29, .x30, .x31]

/-- Full RV64IM refinement of `vstub` (`VF_CODE_vstub` at `VF_PC_vstub`): from `ADDR_TAIL` holding the top field
`top`, it leaves `topUp top` there, stores the decoded counters `Wire.topCtr top l` at `ADDR_CTRS`, sets
`t0 = 0x2000`, and returns through the caller's `ra`. -/
theorem vstub_spec (s : MachineState) (hpc : s.pc = VF_PC_vstub) (top : Nat) (htop : top < 2 ^ 1152)
    (htl : TailLimbsHold s top) :
    ∃ st cyc t,
      st ≤ 4000 ∧ cyc ≤ 7000 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x5 = 0x2000#64 ∧
      TailLimbsHold t (topUp top) ∧
      (∀ l : Fin 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (topCtr top l)) ∧
      RegsPreserved vstubClob s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32)] s t := by
  -- the five divisions
  set N1 := top / 65056
  set N2 := N1 / 86838
  set N3 := N2 / 69178
  set N4 := N3 / 65757
  have hN1 : N1 < 2 ^ 1152 := lt_of_le_of_lt (Nat.div_le_self _ _) htop
  have hN2 : N2 < 2 ^ 1152 := lt_of_le_of_lt (Nat.div_le_self _ _) hN1
  have hN3 : N3 < 2 ^ 1152 := lt_of_le_of_lt (Nat.div_le_self _ _) hN2
  have hN4 : N4 < 2 ^ 1152 := lt_of_le_of_lt (Nat.div_le_self _ _) hN3
  -- B0 `[0..2]`: s4 := ra, a0 := U0
  have hst0 := symRun_reloc vsSymB0 vsIndepB0 (vsSub 0 3 vsBlkB0 rfl (by decide)) s (by rw [hpc]; rfl)
    (by simp [Result.obligs, vsSymB0.res, Oblig.all])
  set s0 := vsSymB0.res.st.toState s (vsSymB0.res.pc.eval s + ((VB + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs0
  have hs0_pc : s0.pc = VB + BitVec.ofNat 64 (4 * 3) := by
    rw [hs0, SymState.toState_pc]; simp only [vsSymB0.res, E.eval]; decide
  have hreg0 : RegsPreserved [.x10, .x20] s s0 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil vsMemNilB0 s _
  have hs0_10 : s0.getReg .x10 = BitVec.ofNat 64 65056 := by
    rw [hs0, SymState.toState_getReg]; simp [vsSymB0.res, RegFile.get, E.eval]
  have hs0_20 : s0.getReg .x20 = s.getReg .x1 := by
    rw [hs0, SymState.toState_getReg]; simp [vsSymB0.res, RegFile.get, E.eval]
  obtain ⟨d1, hstD1, hd1_pc, hd1_10, hd1_tl, hregD1, hmemD1⟩ :=
    vs_jal_divmod s0 3 0x8fcff0ef#32 _ rfl rfl hs0_pc (by rw [hs0_pc]; decide) (by rw [hs0_pc]; decide)
      top 65056 htop (by decide) (by decide) hs0_10 (fun k => by rw [hmem0]; exact htl k)
  -- B1 `[4..6]`: s0 := rem0, a0 := U1
  have hst1 := symRun_reloc vsSymB1 vsIndepB1 (vsSub 4 3 vsBlkB1 rfl (by decide)) d1 hd1_pc
    (by simp [Result.obligs, vsSymB1.res, Oblig.all])
  set s1 := vsSymB1.res.st.toState d1 (vsSymB1.res.pc.eval d1 + ((VB + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VB + BitVec.ofNat 64 (4 * 7) := by
    rw [hs1, SymState.toState_pc]; simp only [vsSymB1.res, E.eval]; decide
  have hreg1 : RegsPreserved [.x8, .x10] d1 s1 := SymState.regsPreserved (by decide) d1 _
  have hmem1 : ∀ a, s1.getMem a = d1.getMem a := SymState.memEq_of_nil vsMemNilB1 d1 _
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 86838 := by
    rw [hs1, SymState.toState_getReg]; simp [vsSymB1.res, RegFile.get, E.eval]
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (top % 65056) := by
    rw [hs1, SymState.toState_getReg]; simp only [vsSymB1.res, RegFile.get, E.eval]; exact hd1_10
  obtain ⟨d2, hstD2, hd2_pc, hd2_10, hd2_tl, hregD2, hmemD2⟩ :=
    vs_jal_divmod s1 7 0x8ecff0ef#32 _ rfl rfl hs1_pc (by rw [hs1_pc]; decide) (by rw [hs1_pc]; decide)
      N1 86838 hN1 (by decide) (by decide) hs1_10 (fun k => by rw [hmem1]; exact hd1_tl k)
  -- B2 `[8..10]`: s1 := rem1, a0 := U2
  have hst2 := symRun_reloc vsSymB2 vsIndepB2 (vsSub 8 3 vsBlkB2 rfl (by decide)) d2 hd2_pc
    (by simp [Result.obligs, vsSymB2.res, Oblig.all])
  set s2 := vsSymB2.res.st.toState d2 (vsSymB2.res.pc.eval d2 + ((VB + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = VB + BitVec.ofNat 64 (4 * 11) := by
    rw [hs2, SymState.toState_pc]; simp only [vsSymB2.res, E.eval]; decide
  have hreg2 : RegsPreserved [.x9, .x10] d2 s2 := SymState.regsPreserved (by decide) d2 _
  have hmem2 : ∀ a, s2.getMem a = d2.getMem a := SymState.memEq_of_nil vsMemNilB2 d2 _
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 69178 := by
    rw [hs2, SymState.toState_getReg]; simp [vsSymB2.res, RegFile.get, E.eval]
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (N1 % 86838) := by
    rw [hs2, SymState.toState_getReg]; simp only [vsSymB2.res, RegFile.get, E.eval]; exact hd2_10
  obtain ⟨d3, hstD3, hd3_pc, hd3_10, hd3_tl, hregD3, hmemD3⟩ :=
    vs_jal_divmod s2 11 0x8dcff0ef#32 _ rfl rfl hs2_pc (by rw [hs2_pc]; decide) (by rw [hs2_pc]; decide)
      N2 69178 hN2 (by decide) (by decide) hs2_10 (fun k => by rw [hmem2]; exact hd2_tl k)
  -- B3 `[12..14]`: s2 := rem2, a0 := U3
  have hst3 := symRun_reloc vsSymB3 vsIndepB3 (vsSub 12 3 vsBlkB3 rfl (by decide)) d3 hd3_pc
    (by simp [Result.obligs, vsSymB3.res, Oblig.all])
  set s3 := vsSymB3.res.st.toState d3 (vsSymB3.res.pc.eval d3 + ((VB + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VB + BitVec.ofNat 64 (4 * 15) := by
    rw [hs3, SymState.toState_pc]; simp only [vsSymB3.res, E.eval]; decide
  have hreg3 : RegsPreserved [.x10, .x18] d3 s3 := SymState.regsPreserved (by decide) d3 _
  have hmem3 : ∀ a, s3.getMem a = d3.getMem a := SymState.memEq_of_nil vsMemNilB3 d3 _
  have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 65757 := by
    rw [hs3, SymState.toState_getReg]; simp [vsSymB3.res, RegFile.get, E.eval]
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 (N2 % 69178) := by
    rw [hs3, SymState.toState_getReg]; simp only [vsSymB3.res, RegFile.get, E.eval]; exact hd3_10
  obtain ⟨d4, hstD4, hd4_pc, hd4_10, hd4_tl, hregD4, hmemD4⟩ :=
    vs_jal_divmod s3 15 0x8ccff0ef#32 _ rfl rfl hs3_pc (by rw [hs3_pc]; decide) (by rw [hs3_pc]; decide)
      N3 65757 hN3 (by decide) (by decide) hs3_10 (fun k => by rw [hmem3]; exact hd3_tl k)
  -- B4 `[16..18]`: s3 := rem3, a0 := simplexCard
  have hst4 := symRun_reloc vsSymB4 vsIndepB4 (vsSub 16 3 vsBlkB4 rfl (by decide)) d4 hd4_pc
    (by simp [Result.obligs, vsSymB4.res, Oblig.all])
  set s4 := vsSymB4.res.st.toState d4 (vsSymB4.res.pc.eval d4 + ((VB + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = VB + BitVec.ofNat 64 (4 * 19) := by
    rw [hs4, SymState.toState_pc]; simp only [vsSymB4.res, E.eval]; decide
  have hreg4 : RegsPreserved [.x10, .x19] d4 s4 := SymState.regsPreserved (by decide) d4 _
  have hmem4 : ∀ a, s4.getMem a = d4.getMem a := SymState.memEq_of_nil vsMemNilB4 d4 _
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 1282975 := by
    rw [hs4, SymState.toState_getReg]; simp [vsSymB4.res, RegFile.get, E.eval]
  have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 (N3 % 65757) := by
    rw [hs4, SymState.toState_getReg]; simp only [vsSymB4.res, RegFile.get, E.eval]; exact hd4_10
  obtain ⟨d5, hstD5, hd5_pc, hd5_10, hd5_tl, hregD5, hmemD5⟩ :=
    vs_jal_divmod s4 19 0x8bcff0ef#32 _ rfl rfl hs4_pc (by rw [hs4_pc]; decide) (by rw [hs4_pc]; decide)
      N4 1282975 hN4 (by decide) (by decide) hs4_10 (fun k => by rw [hmem4]; exact hd4_tl k)
  -- I4 `[20..21]`: a1 := 3, t6 := 0
  have hstI := symRun_reloc vsSymI4 vsIndepI4 (vsSub 20 2 vsBlkI4 rfl (by decide)) d5 hd5_pc
    (by simp [Result.obligs, vsSymI4.res, Oblig.all])
  set s5 := vsSymI4.res.st.toState d5 (vsSymI4.res.pc.eval d5 + ((VB + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hs5
  have hs5_pc : s5.pc = VB + BitVec.ofNat 64 (4 * 22) := by
    rw [hs5, SymState.toState_pc]; simp only [vsSymI4.res, E.eval]; decide
  have hreg5 : RegsPreserved [.x11, .x31] d5 s5 := SymState.regsPreserved (by decide) d5 _
  have hmem5 : ∀ a, s5.getMem a = d5.getMem a := SymState.memEq_of_nil vsMemNilI4 d5 _
  set r := N4 % 1282975 with hr_def
  have hr : r < (76 : Nat).choose 4 := by rw [← simplexCard_eq]; exact Nat.mod_lt _ (by decide)
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 r := by rw [hreg5 .x10 (by decide), hd5_10]
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 3 := by
    rw [hs5, SymState.toState_getReg]; simp [vsSymI4.res, RegFile.get, E.eval]
  have hs5_31 : s5.getReg .x31 = BitVec.ofNat 64 ((3 : Nat).choose 4) := by
    rw [hs5, SymState.toState_getReg]; simp [vsSymI4.res, RegFile.get, E.eval]
  -- scan k = 4
  obtain ⟨stA, cycA, sA, S3, hstA_le, hcycA_le, hstA, hsA_pc, -, hS3b, hS3c, hS3d, hsA_10, hsA_11, hsA_31, hregA, hmemA⟩ :=
    vs_loop4 r hr 73 3 (by decide) le_rfl (by simp) s5 hs5_pc hs5_10 hs5_11 hs5_31
  -- D4 `[35..37]`: a0 := r - C(S3,4), t4 := 2, t6 := 0
  have hstB := symRun_reloc vsSymD4 vsIndepD4 (vsSub 35 3 vsBlkD4 rfl (by decide)) sA hsA_pc
    (by simp [Result.obligs, vsSymD4.res, Oblig.all])
  set s6 := vsSymD4.res.st.toState sA (vsSymD4.res.pc.eval sA + ((VB + BitVec.ofNat 64 (4 * 35)) - 0x1000#64)) with hs6
  have hs6_pc : s6.pc = VB + BitVec.ofNat 64 (4 * 38) := by
    rw [hs6, SymState.toState_pc]; simp only [vsSymD4.res, E.eval]; decide
  have hreg6 : RegsPreserved [.x10, .x29, .x31] sA s6 := SymState.regsPreserved (by decide) sA _
  have hmem6 : ∀ a, s6.getMem a = sA.getMem a := SymState.memEq_of_nil vsMemNilD4 sA _
  have hrl : r < 2 ^ 64 := lt_trans hr (c4_lt le_rfl)
  have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 (r - S3.choose 4) := by
    rw [hs6, SymState.toState_getReg]; simp only [vsSymD4.res, RegFile.get, E.eval, BinOp.eval, hsA_10, hsA_31]
    exact bv_ofNat_sub hS3c hrl
  have hs6_29 : s6.getReg .x29 = BitVec.ofNat 64 2 := by
    rw [hs6, SymState.toState_getReg]; simp [vsSymD4.res, RegFile.get, E.eval]
  have hs6_31 : s6.getReg .x31 = BitVec.ofNat 64 ((2 : Nat).choose 3) := by
    rw [hs6, SymState.toState_getReg]; simp [vsSymD4.res, RegFile.get, E.eval]
  have hp4 : (S3 + 1).choose 4 = S3.choose 3 + S3.choose 4 := Nat.choose_succ_succ S3 3
  have hr1 : r - S3.choose 4 < (76 : Nat).choose 3 := by
    have := choose_le 3 (show S3 ≤ 76 by omega); omega
  -- scan k = 3
  obtain ⟨stB, cycB, sB, S2, hstB_le, hcycB_le, hstBB, hsB_pc, -, hS2b, hS2c, hS2d, hsB_10, hsB_29, hsB_31, hregB, hmemB⟩ :=
    vs_loop3 (r - S3.choose 4) hr1 74 2 (by decide) le_rfl (by simp) s6 hs6_pc hs6_10 hs6_29 hs6_31
  -- D3 `[49..51]`: a0 -= C(S2,3), t5 := 1, t6 := 0
  have hstC := symRun_reloc vsSymD3 vsIndepD3 (vsSub 49 3 vsBlkD3 rfl (by decide)) sB hsB_pc
    (by simp [Result.obligs, vsSymD3.res, Oblig.all])
  set s7 := vsSymD3.res.st.toState sB (vsSymD3.res.pc.eval sB + ((VB + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hs7
  have hs7_pc : s7.pc = VB + BitVec.ofNat 64 (4 * 52) := by
    rw [hs7, SymState.toState_pc]; simp only [vsSymD3.res, E.eval]; decide
  have hreg7 : RegsPreserved [.x10, .x30, .x31] sB s7 := SymState.regsPreserved (by decide) sB _
  have hmem7 : ∀ a, s7.getMem a = sB.getMem a := SymState.memEq_of_nil vsMemNilD3 sB _
  have hs7_10 : s7.getReg .x10 = BitVec.ofNat 64 (r - S3.choose 4 - S2.choose 3) := by
    rw [hs7, SymState.toState_getReg]; simp only [vsSymD3.res, RegFile.get, E.eval, BinOp.eval, hsB_10, hsB_31]
    exact bv_ofNat_sub hS2c (by omega)
  have hs7_30 : s7.getReg .x30 = BitVec.ofNat 64 1 := by
    rw [hs7, SymState.toState_getReg]; simp [vsSymD3.res, RegFile.get, E.eval]
  have hs7_31 : s7.getReg .x31 = BitVec.ofNat 64 ((1 : Nat).choose 2) := by
    rw [hs7, SymState.toState_getReg]; simp [vsSymD3.res, RegFile.get, E.eval]
  have hp3 : (S2 + 1).choose 3 = S2.choose 2 + S2.choose 3 := Nat.choose_succ_succ S2 2
  have hr2 : r - S3.choose 4 - S2.choose 3 < (76 : Nat).choose 2 := by
    have := choose_le 2 (show S2 ≤ 76 by omega); omega
  -- scan k = 2
  obtain ⟨stC, cycC, sC, S1, hstC_le, hcycC_le, hstCC, hsC_pc, -, hS1b, hS1c, hS1d, hsC_10, hsC_30, hsC_31, hregC, hmemC⟩ :=
    vs_loop2 (r - S3.choose 4 - S2.choose 3) hr2 75 1 (by decide) le_rfl (by simp) s7 hs7_pc hs7_10 hs7_30 hs7_31
  -- unranking facts
  have hrc : r < simplexCard := Nat.mod_lt _ (by decide)
  obtain ⟨h01, h12, h23, hS3lt, hbnd, hunr⟩ := unrank_of_scan r S3 S2 S1 hrc hS3c hS3d hS2c hS2d hS1c hS1d
  set S0 := r - S3.choose 4 - S2.choose 3 - S1.choose 2 with hS0
  -- Fin `[60..90]` + `jalr zero, 0(s4)` `[91]`
  have hstF := symRun_reloc vsSymFin vsIndepFin (vsSub 60 31 vsBlkFin rfl (by decide)) sC hsC_pc
    (by simp [Result.obligs, vsSymFin.res, Oblig.all])
  set s8 := vsSymFin.res.st.toState sC (vsSymFin.res.pc.eval sC + ((VB + BitVec.ofNat 64 (4 * 60)) - 0x1000#64)) with hs8
  have hs8_pc : s8.pc = VB + BitVec.ofNat 64 (4 * 91) := by
    rw [hs8, SymState.toState_pc]; simp only [vsSymFin.res, E.eval]; decide
  have hreg8 : RegsPreserved [.x5, .x7, .x10, .x28] sC s8 := SymState.regsPreserved (by decide) sC _
  have hstR := Steps.of_jr20 codeAt_VF_vstub 91 rfl s8 hs8_pc
  set t := s8.setPC (s8.getReg .x20 &&& ~~~1#64) with ht
  -- register chain
  have hregAll : RegsPreserved vstubClob s sC := by
    intro r' hr'
    have hx : ∀ c : List Reg, (∀ x ∈ c, x ∈ vstubClob) → r' ∉ c := fun c hc hm => hr' (hc r' hm)
    rw [hregC r' (hx _ (by decide)), hreg7 r' (hx _ (by decide)), hregB r' (hx _ (by decide)),
      hreg6 r' (hx _ (by decide)), hregA r' (hx _ (by decide)), hreg5 r' (hx _ (by decide)),
      hregD5 r' (hx _ (by decide)), hreg4 r' (hx _ (by decide)), hregD4 r' (hx _ (by decide)),
      hreg3 r' (hx _ (by decide)), hregD3 r' (hx _ (by decide)), hreg2 r' (hx _ (by decide)),
      hregD2 r' (hx _ (by decide)), hreg1 r' (hx _ (by decide)), hregD1 r' (hx _ (by decide)),
      hreg0 r' (hx _ (by decide))]
  have hsC_20 : sC.getReg .x20 = s.getReg .x1 := by
    rw [hregC .x20 (by decide), hreg7 .x20 (by decide), hregB .x20 (by decide),
      hreg6 .x20 (by decide), hregA .x20 (by decide), hreg5 .x20 (by decide),
      hregD5 .x20 (by decide), hreg4 .x20 (by decide), hregD4 .x20 (by decide),
      hreg3 .x20 (by decide), hregD3 .x20 (by decide), hreg2 .x20 (by decide),
      hregD2 .x20 (by decide), hreg1 .x20 (by decide), hregD1 .x20 (by decide), hs0_20]
  have hs8_20 : s8.getReg .x20 = s.getReg .x1 := by rw [hreg8 .x20 (by decide), hsC_20]
  -- memory chain: `sC` agrees with `d5` (no store after the last division), `d5` with `s` outside the tail
  have hmem_C5 : ∀ a, sC.getMem a = d5.getMem a := fun a => by
    rw [hmemC, hmem7, hmemB, hmem6, hmemA, hmem5]
  have hmem_5s : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] s d5 := by
    intro a ha
    rw [hmemD5 a ha, hmem4, hmemD4 a ha, hmem3, hmemD3 a ha, hmem2, hmemD2 a ha, hmem1, hmemD1 a ha, hmem0]
  have hmemF : MemEqOutside [(ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32)] sC s8 := by
    rw [hs8]; apply SymState.memEqOutside sC _
    intro kv hkv a ha
    have h0 := ha (ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32) (by simp)
    simp only [vsSymFin.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval] at heq
       have := congrArg BitVec.toNat heq; simp only [ADDR_CTRS, BitVec.toNat_ofNat] at h0 this; omega)
  -- the counters
  have htr : topRank top = ⟨r, hrc⟩ := rfl
  have hq : unrankSimplex4 (topRank top) = ⟨S0, S1 - S0 - 1, S2 - S1 - 1, S3 - S2 - 1, hbnd⟩ := by
    rw [htr]; exact hunr
  have hS0l : S0 < 2 ^ 64 := by omega
  have hsC_8 : sC.getReg .x8 = BitVec.ofNat 64 (top % 65056) := by
    rw [hregC .x8 (by decide), hreg7 .x8 (by decide), hregB .x8 (by decide), hreg6 .x8 (by decide),
      hregA .x8 (by decide), hreg5 .x8 (by decide), hregD5 .x8 (by decide), hreg4 .x8 (by decide),
      hregD4 .x8 (by decide), hreg3 .x8 (by decide), hregD3 .x8 (by decide), hreg2 .x8 (by decide),
      hregD2 .x8 (by decide), hs1_8]
  have hsC_9 : sC.getReg .x9 = BitVec.ofNat 64 (N1 % 86838) := by
    rw [hregC .x9 (by decide), hreg7 .x9 (by decide), hregB .x9 (by decide), hreg6 .x9 (by decide),
      hregA .x9 (by decide), hreg5 .x9 (by decide), hregD5 .x9 (by decide), hreg4 .x9 (by decide),
      hregD4 .x9 (by decide), hreg3 .x9 (by decide), hregD3 .x9 (by decide), hs2_9]
  have hsC_18 : sC.getReg .x18 = BitVec.ofNat 64 (N2 % 69178) := by
    rw [hregC .x18 (by decide), hreg7 .x18 (by decide), hregB .x18 (by decide), hreg6 .x18 (by decide),
      hregA .x18 (by decide), hreg5 .x18 (by decide), hregD5 .x18 (by decide), hreg4 .x18 (by decide),
      hregD4 .x18 (by decide), hs3_18]
  have hsC_19 : sC.getReg .x19 = BitVec.ofNat 64 (N3 % 65757) := by
    rw [hregC .x19 (by decide), hreg7 .x19 (by decide), hregB .x19 (by decide), hreg6 .x19 (by decide),
      hregA .x19 (by decide), hreg5 .x19 (by decide), hregD5 .x19 (by decide), hs4_19]
  have hsC_11 : sC.getReg .x11 = BitVec.ofNat 64 S3 := by
    rw [hregC .x11 (by decide), hreg7 .x11 (by decide), hregB .x11 (by decide), hreg6 .x11 (by decide), hsA_11]
  have hsC_29 : sC.getReg .x29 = BitVec.ofNat 64 S2 := by
    rw [hregC .x29 (by decide), hreg7 .x29 (by decide), hsB_29]
  have hr2l : r - S3.choose 4 - S2.choose 3 < 2 ^ 64 := by omega
  have hS0v : BitVec.ofNat 64 (r - S3.choose 4 - S2.choose 3) - BitVec.ofNat 64 (S1.choose 2) = BitVec.ofNat 64 S0 :=
    bv_ofNat_sub hS1c hr2l
  have htc0 : topCtr top ⟨0, by decide⟩ = S0 * 65056 + top % 65056 := by unfold topCtr; rw [hq]; rfl
  have htc1 : topCtr top ⟨1, by decide⟩ = (S1 - S0 - 1) * 86838 + N1 % 86838 := by unfold topCtr; rw [hq]; rfl
  have htc2 : topCtr top ⟨2, by decide⟩ = (S2 - S1 - 1) * 69178 + N2 % 69178 := by unfold topCtr; rw [hq]; rfl
  have htc3 : topCtr top ⟨3, by decide⟩ = (S3 - S2 - 1) * 65757 + N3 % 65757 := by unfold topCtr; rw [hq]; rfl
  have hc0 : t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 (topCtr top ⟨0, by decide⟩) := by
    rw [ht, MachineState.getMem_setPC, hs8, SymState.toState_getMem]
    simp only [vsSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CTRS,
      show (0x10c0#64 + BitVec.ofNat 64 (8 * 0) : Word) ≠ 4312#64 by decide,
      show (0x10c0#64 + BitVec.ofNat 64 (8 * 0) : Word) ≠ 4304#64 by decide,
      show (0x10c0#64 + BitVec.ofNat 64 (8 * 0) : Word) ≠ 4296#64 by decide,
      show (0x10c0#64 + BitVec.ofNat 64 (8 * 0) : Word) = 4288#64 by decide, show (4288#64 : Word) ≠ 4312#64 by decide, show (4288#64 : Word) ≠ 4304#64 by decide, show (4288#64 : Word) ≠ 4296#64 by decide, ↓reduceIte]
    rw [hsC_10, hsC_31, hsC_8, hS0v, show (65056#64 : Word) = BitVec.ofNat 64 65056 from rfl, bv_mul_add, htc0]
  have hc1 : t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 1)) = BitVec.ofNat 64 (topCtr top ⟨1, by decide⟩) := by
    rw [ht, MachineState.getMem_setPC, hs8, SymState.toState_getMem]
    simp only [vsSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CTRS,
      show (0x10c0#64 + BitVec.ofNat 64 (8 * 1) : Word) ≠ 4312#64 by decide,
      show (0x10c0#64 + BitVec.ofNat 64 (8 * 1) : Word) ≠ 4304#64 by decide,
      show (0x10c0#64 + BitVec.ofNat 64 (8 * 1) : Word) = 4296#64 by decide, show (4296#64 : Word) ≠ 4312#64 by decide, show (4296#64 : Word) ≠ 4304#64 by decide, ↓reduceIte]
    rw [hsC_10, hsC_31, hsC_30, hsC_9, hS0v, bv_sub_dec S1 S0 h01 (by omega),
      show (86838#64 : Word) = BitVec.ofNat 64 86838 from rfl, bv_mul_add, htc1]
  have hc2 : t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 2)) = BitVec.ofNat 64 (topCtr top ⟨2, by decide⟩) := by
    rw [ht, MachineState.getMem_setPC, hs8, SymState.toState_getMem]
    simp only [vsSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CTRS,
      show (0x10c0#64 + BitVec.ofNat 64 (8 * 2) : Word) ≠ 4312#64 by decide,
      show (0x10c0#64 + BitVec.ofNat 64 (8 * 2) : Word) = 4304#64 by decide, show (4304#64 : Word) ≠ 4312#64 by decide, ↓reduceIte]
    rw [hsC_29, hsC_30, hsC_18, bv_sub_dec S2 S1 h12 (by omega),
      show (69178#64 : Word) = BitVec.ofNat 64 69178 from rfl, bv_mul_add, htc2]
  have hc3 : t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 3)) = BitVec.ofNat 64 (topCtr top ⟨3, by decide⟩) := by
    rw [ht, MachineState.getMem_setPC, hs8, SymState.toState_getMem]
    simp only [vsSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CTRS,
      show (0x10c0#64 + BitVec.ofNat 64 (8 * 3) : Word) = 4312#64 by decide, ↓reduceIte]
    rw [hsC_11, hsC_29, hsC_19, bv_sub_dec S3 S2 h23 (by omega),
      show (65757#64 : Word) = BitVec.ofNat 64 65757 from rfl, bv_mul_add, htc3]
  have hS1 := (hst0.trans hstD1).trans hst1
  have hS2 := ((hS1.trans hstD2).trans hst2).trans hstD3
  have hS3 := ((hS2.trans hst3).trans hstD4).trans hst4
  have hS4 := ((hS3.trans hstD5).trans hstI).trans hstA
  have hS5 := ((hS4.trans hstB).trans hstBB).trans hstC
  have hS6 := ((hS5.trans hstCC).trans hstF).trans hstR
  refine ⟨_, _, t, ?_, ?_, hS6,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [vsSymB0.res, vsSymB1.res, vsSymB2.res, vsSymB3.res, vsSymB4.res, vsSymI4.res, vsSymD4.res,
      vsSymD3.res, vsSymFin.res]; omega
  · simp only [vsSymB0.res, vsSymB1.res, vsSymB2.res, vsSymB3.res, vsSymB4.res, vsSymI4.res, vsSymD4.res,
      vsSymD3.res, vsSymFin.res]; omega
  · show s8.getReg .x20 &&& ~~~1#64 = _
    rw [hs8_20]
  · rw [ht, MachineState.getReg_setPC, hs8, SymState.toState_getReg]; simp [vsSymFin.res, RegFile.get, E.eval]
  · intro k
    rw [ht, MachineState.getMem_setPC, hmemF _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; right
        have := k.isLt; simp only [ADDR_TAIL, ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      hmem_C5]
    exact hd5_tl k
  · intro l; fin_cases l
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  · intro r' hr'
    rw [ht, MachineState.getReg_setPC, hreg8 r' (fun hm => hr' (reg_mem_of_subset rfl hm)), hregAll r' hr']
  · intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
    have h1 := ha (ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32) (by simp)
    rw [ht, MachineState.getMem_setPC, hmemF a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmem_C5, hmem_5s a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0)]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
