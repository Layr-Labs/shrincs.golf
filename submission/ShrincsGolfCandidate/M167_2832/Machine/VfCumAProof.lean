import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

/-!
# `M167_2832` Shape-A Cumulative Split Table Proof (`VfCumAProof.lean`)

Proves `buildCumA_spec` (`CODE_build_cum_a`, 80 insns, `20,272` steps / `31,678` cycles ≤ `32,000`,
writes only `[(0x40000, 0x44d80), (sp - 24, sp)]`): establishes `CumAInMem t` (`C = 2, V = 412`,
`idx ≤ 1239`) from `Dp0InMem s ADDR_DP0_A 11 43 412`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def bcumaInit : List (BitVec 32) := sliceCode CODE_build_cum_a 0  24
private def bcumaA    : List (BitVec 32) := sliceCode CODE_build_cum_a 24 7
private def bcumaR2   : List (BitVec 32) := sliceCode CODE_build_cum_a 31 2
private def bcumaB1   : List (BitVec 32) := sliceCode CODE_build_cum_a 33 10
private def bcumaB2   : List (BitVec 32) := sliceCode CODE_build_cum_a 43 12
private def bcumaL2   : List (BitVec 32) := sliceCode CODE_build_cum_a 55 8
private def bcumaC    : List (BitVec 32) := sliceCode CODE_build_cum_a 63 12
private def bcumaEpi  : List (BitVec 32) := sliceCode CODE_build_cum_a 75 4

shrincs_block bcumaSymInit := symRun {} bcumaInit 0x1000#64 30
shrincs_block bcumaSymA    := symRun {} bcumaA    0x1000#64 12
shrincs_block bcumaSymR2   := symRun {} bcumaR2   0x1000#64 6
shrincs_block bcumaSymB1   := symRun {} bcumaB1   0x1000#64 14
shrincs_block bcumaSymB2   := symRun {} bcumaB2   0x1000#64 16
shrincs_block bcumaSymL2   := symRun {} bcumaL2   0x1000#64 12
shrincs_block bcumaSymC    := symRun {} bcumaC    0x1000#64 16
shrincs_block bcumaSymEpi  := symRun {} bcumaEpi  0x1000#64 8

private theorem bcumaIndepInit : allPcIndep bcumaInit = true := rfl
private theorem bcumaIndepA    : allPcIndep bcumaA    = true := rfl
private theorem bcumaIndepR2   : allPcIndep bcumaR2   = true := rfl
private theorem bcumaIndepB1   : allPcIndep bcumaB1   = true := rfl
private theorem bcumaIndepB2   : allPcIndep bcumaB2   = true := rfl
private theorem bcumaIndepL2   : allPcIndep bcumaL2   = true := rfl
private theorem bcumaIndepC    : allPcIndep bcumaC    = true := rfl
private theorem bcumaIndepEpi  : allPcIndep bcumaEpi  = true := rfl

private theorem bcumaMemA   : bcumaSymA.res.st.mem   = [] := rfl
private theorem bcumaMemR2  : bcumaSymR2.res.st.mem  = [] := rfl
private theorem bcumaMemL2  : bcumaSymL2.res.st.mem  = [] := rfl
private theorem bcumaMemEpi : bcumaSymEpi.res.st.mem = [] := rfl

theorem cumAVal_lt_2p128 (idx : Nat) (hidx : idx ≤ 1239) : cumAVal idx < 2 ^ 128 := by
  have htot : mitmPref 43 41 11 11 412 413 = N_HTX 0 := mitmPref_total 0
  have hmono : ∀ a b, a ≤ b → mitmPref 43 41 11 11 412 a ≤ mitmPref 43 41 11 11 412 b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (by change _ ≤ mitmPref 43 41 11 11 412 _ + _; exact Nat.le_add_right _ _)
  have h128 : N_HTX 0 < 2 ^ 128 := by decide
  have hle : cumAVal idx ≤ mitmPref 43 41 11 11 412 413 := by
    unfold cumAVal
    split_ifs with h0 h1
    · rw [Nat.add_zero]; exact hmono _ _ (by omega)
    · have hstep : mitmPref 43 41 11 11 412 (idx / 3) + mitmCnt0 43 41 11 11 412 (idx / 3) ≤
          mitmPref 43 41 11 11 412 (idx / 3 + 1) := by
        conv_rhs => unfold mitmPref mitmCnt
        omega
      exact le_trans hstep (hmono _ _ (by omega))
    · have hstep : mitmPref 43 41 11 11 412 (idx / 3) +
          (mitmCnt0 43 41 11 11 412 (idx / 3) + mitmCnt1 43 41 11 11 412 (idx / 3)) ≤
          mitmPref 43 41 11 11 412 (idx / 3 + 1) := by
        conv_rhs => unfold mitmPref mitmCnt
        omega
      exact le_trans hstep (hmono _ _ (by omega))
  omega

theorem cumAVal_mul3 (s0 : Nat) : cumAVal (3 * s0) = mitmPref 43 41 11 11 412 s0 := by
  unfold cumAVal; simp [show 3 * s0 / 3 = s0 by omega]

theorem cumAVal_mul3_add1 (s0 : Nat) :
    cumAVal (3 * s0 + 1) = mitmPref 43 41 11 11 412 s0 + mitmCnt0 43 41 11 11 412 s0 := by
  unfold cumAVal; simp [show (3 * s0 + 1) / 3 = s0 by omega, show (3 * s0 + 1) % 3 = 1 by omega]

theorem cumAVal_mul3_add2 (s0 : Nat) :
    cumAVal (3 * s0 + 2) = mitmPref 43 41 11 11 412 s0 +
      (mitmCnt0 43 41 11 11 412 s0 + mitmCnt1 43 41 11 11 412 s0) := by
  unfold cumAVal; simp [show (3 * s0 + 2) / 3 = s0 by omega, show (3 * s0 + 2) % 3 = 2 by omega]

theorem cumAVal_next_mul3 (s0 : Nat) :
    cumAVal (3 * (s0 + 1)) = cumAVal (3 * s0 + 2) + mitmCnt2 43 41 11 11 412 s0 := by
  rw [cumAVal_mul3, cumAVal_mul3_add2, mitmPref, mitmCnt]; omega

private def bcumaLoopClob : List Reg := wotsDpClob ++ [.x8, .x9]

/-- Single iteration of `bcuma_loop` (`[24..74]`). -/
private theorem bcuma_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (s0 rem : Nat) (hs0 : s0 + (rem + 1) = 413)
    (s : MachineState) (hdp : Dp0InMem s ADDR_DP0_A 11 43 412)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 24))
    (hx10 : s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (48 * s0))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (cumAVal (3 * s0) % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (cumAVal (3 * s0) / 2 ^ 64))
    (hx13 : s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0))
    (hx14 : s.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41))
    (hx15 : s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (412 - s0)))
    (hx16 : s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (412 - s0)) - BitVec.ofNat 64 (8 * 41))
    (hx8  : s.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (412 - s0)) - BitVec.ofNat 64 (8 * 82))
    (hx9  : s.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82))
    (hx18 : s.getReg .x18 = 55#64)
    (hx31 : s.getReg .x31 = 11#64)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 s0) :
    let st := 41 + (if s0 < 331 then 2 else 0) + (if 82 ≤ s0 then 8 else 0)
    let cyc := 59 + (if s0 < 331 then 5 else 0) + (if 82 ≤ s0 then 17 else 0)
    ∃ t : MachineState,
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if rem = 0 then 75 else 24)) ∧
      t.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (48 * (s0 + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (cumAVal (3 * (s0 + 1)) % 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (cumAVal (3 * (s0 + 1)) / 2 ^ 64) ∧
      t.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (s0 + 1)) ∧
      t.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 41) ∧
      (0 < rem →
        t.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (412 - (s0 + 1))) ∧
        t.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (412 - (s0 + 1))) - BitVec.ofNat 64 (8 * 41) ∧
        t.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (412 - (s0 + 1))) - BitVec.ofNat 64 (8 * 82)) ∧
      t.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 82) ∧
      t.getReg .x18 = 55#64 ∧
      t.getReg .x31 = 11#64 ∧
      t.getReg .x17 = BitVec.ofNat 64 (s0 + 1) ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 1))) = BitVec.ofNat 64 (cumAVal (3 * s0 + 1) % 2 ^ 64) ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 1) + 8)) = BitVec.ofNat 64 (cumAVal (3 * s0 + 1) / 2 ^ 64) ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 2))) = BitVec.ofNat 64 (cumAVal (3 * s0 + 2) % 2 ^ 64) ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 2) + 8)) = BitVec.ofNat 64 (cumAVal (3 * s0 + 2) / 2 ^ 64) ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 3))) = BitVec.ofNat 64 (cumAVal (3 * s0 + 3) % 2 ^ 64) ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 3) + 8)) = BitVec.ofNat 64 (cumAVal (3 * s0 + 3) / 2 ^ 64) ∧
      RegsPreserved bcumaLoopClob s t ∧
      MemEqOutside [(0x40000 + 48 * s0 + 16, 0x40000 + 48 * s0 + 64)] s t := by
  intro st cyc
  have hcum_toNat : ∀ off < 0x5000, (ADDR_CUM_A + BitVec.ofNat 64 off).toNat = 0x40000 + off := fun off hoff => by
    rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hdp_toNat : ∀ k' sv' d', k' ≤ 11 → sv' ≤ 412 → d' ≤ 82 → 8 * d' ≤ 8192 * k' + 512 + 8 * sv' →
      (ADDR_DP0_A + BitVec.ofNat 64 (8192 * k' + 512 + 8 * sv') - BitVec.ofNat 64 (8 * d')).toNat =
        0x10000 + (8192 * k' + 512 + 8 * sv' - 8 * d') := fun k' sv' d' hk' hsv' hd' hle => by
    rw [add_sub_assoc, bv_ofNat_sub hle (by omega), BitVec.toNat_add,
      show ADDR_DP0_A.toNat = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsub8 : ∀ n, 8 ≤ n → n < 2 ^ 64 →
      BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := fun n h1 h2 => by
    rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt h2]; omega), bv_ofNat_toNat_of_lt h2]
  -- DP0 lookups
  have hl0_val : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0)) =
      BitVec.ofNat 64 (dpCnt 43 41 11 0 s0) := by
    simpa only [show 43 - 2 = 41 from rfl] using (hdp 11 le_rfl).2 s0 (by omega)
  have hr0_val : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (412 - s0))) =
      BitVec.ofNat 64 (dpCnt 43 41 11 0 (412 - s0)) := by
    simpa only [show 43 - 2 = 41 from rfl] using (hdp 11 le_rfl).2 (412 - s0) (by omega)
  have hdp_r1 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (412 - s0)) - BitVec.ofNat 64 (8 * 41)) =
      if 41 ≤ 412 - s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (412 - s0 - 41)) else 0#64 := by
    simpa only [show 43 - 2 = 41 from rfl] using
      Dp0InMem.getMem_sub hdp (k := 10) (sv := 412 - s0) (d := 41) (by decide) (by decide) (by omega)
  have hdp_l1 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41)) =
      if 41 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s0 - 41)) else 0#64 := by
    simpa only [show 43 - 2 = 41 from rfl] using
      Dp0InMem.getMem_sub hdp (k := 10) (sv := s0) (d := 41) (by decide) (by decide) (by omega)
  have hr1_mul : (if 41 ≤ 412 - s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (412 - s0 - 41)) else 0#64) * 11#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 1 (412 - s0)) := by
    rw [dpCnt_one_eq_mul_zero 43 41 (by decide) 11 (412 - s0) (by decide), show (11 - 1 : Nat) = 10 from rfl]
    split_ifs with h
    · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hl1_mul : (if 41 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s0 - 41)) else 0#64) * 11#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 1 s0) := by
    rw [dpCnt_one_eq_mul_zero 43 41 (by decide) 11 s0 (by decide), show (11 - 1 : Nat) = 10 from rfl]
    split_ifs with h
    · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hrAtMost1 : BitVec.ofNat 64 (dpCnt 43 41 11 0 (412 - s0)) + BitVec.ofNat 64 (dpCnt 43 41 11 1 (412 - s0)) =
      BitVec.ofNat 64 (dpAtMost 43 41 11 1 (412 - s0)) := by
    rw [bv_ofNat_add]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
  have hdst10 : ADDR_CUM_A + BitVec.ofNat 64 (48 * s0) + 16#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 1)) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 48 * s0 + 16 = 16 * (3 * s0 + 1) by omega]
  have hdst11 : ADDR_CUM_A + BitVec.ofNat 64 (48 * s0) + 24#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 1) + 8) := by
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 48 * s0 + 24 = 16 * (3 * s0 + 1) + 8 by omega]
  have hdst20 : ADDR_CUM_A + BitVec.ofNat 64 (48 * s0) + 32#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 2)) := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 48 * s0 + 32 = 16 * (3 * s0 + 2) by omega]
  have hdst21 : ADDR_CUM_A + BitVec.ofNat 64 (48 * s0) + 40#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 2) + 8) := by
    rw [show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 48 * s0 + 40 = 16 * (3 * s0 + 2) + 8 by omega]
  have hdst30 : ADDR_CUM_A + BitVec.ofNat 64 (48 * s0) + 48#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 3)) := by
    rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 48 * s0 + 48 = 16 * (3 * s0 + 3) by omega]
  have hdst31 : ADDR_CUM_A + BitVec.ofNat 64 (48 * s0) + 56#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 3) + 8) := by
    rw [show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 48 * s0 + 56 = 16 * (3 * s0 + 3) + 8 by omega]
  -- `[24..30]` bcumaA
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) bcumaA := by
    simpa [bcumaA] using CodeAt.sub hcode 24 7 (by decide)
  have hoblA : bcumaSymA.res.obligs s := by
    simp only [Result.obligs, bcumaSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx15, hx16, BitVec.add_zero, and_true]
    exact ⟨accessValid_of_nat _ 8 (by rw [hdp_toNat 10 (412 - s0) 41 (by decide) (by omega) (by decide) (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hdp_toNat 10 (412 - s0) 41 (by decide) (by omega) (by decide) (by omega)]; omega),
      accessValid_of_nat _ 8 (by have h := hdp_toNat 11 (412 - s0) 0 (by decide) (by omega) (by decide) (by omega)
                                 simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
                                 rw [h]; unfold MEMORY_BYTES; omega)
        (by have h := hdp_toNat 11 (412 - s0) 0 (by decide) (by omega) (by decide) (by omega)
            simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h; rw [h]; omega)⟩
  have hstA := symRun_reloc bcumaSymA bcumaIndepA hsubA s hpc hoblA
  set u1 := bcumaSymA.res.st.toState s _ with hu1
  have hregA : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s u1 := SymState.regsPreserved (by decide) s _
  have hmemA : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil bcumaMemA s _
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (dpCnt 43 41 11 0 (412 - s0)) := by
    simp only [hu1, SymState.toState_getReg, bcumaSymA.res, RegFile.get, E.eval, BinOp.eval, hx15, BitVec.add_zero, hr0_val]
  have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 (412 - s0)) := by
    simp only [hu1, SymState.toState_getReg, bcumaSymA.res, RegFile.get, E.eval, BinOp.eval,
      hx15, hx16, hx31, BitVec.add_zero, hr0_val, hdp_r1, hr1_mul, hrAtMost1]
  have hu1_29 : u1.getReg .x29 = 0#64 := by
    simp only [hu1, SymState.toState_getReg, bcumaSymA.res, RegFile.get, E.eval]
  -- `[31..32]` optional `r2` when `s0 < 331`
  have hr2Step : ∃ u2 : MachineState,
      Steps image u1 (if s0 < 331 then 2 else 0) (if s0 < 331 then 5 else 0) u2 ∧
      u2.pc = base + BitVec.ofNat 64 (4 * 33) ∧
      u2.getReg .x29 = BitVec.ofNat 64 (dpCnt 43 41 11 2 (412 - s0)) ∧
      RegsPreserved [.x29] u1 u2 ∧
      (∀ a, u2.getMem a = s.getMem a) := by
    have hult : (BitVec.ofNat 64 s0).ult 331#64 = decide (s0 < 331) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (331#64 : Word).toNat = 331 from rfl]
    by_cases hlt331 : s0 < 331
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 31) := by
        simp only [hu1, SymState.toState_pc, bcumaSymA.res, E.eval, BinOp.eval, CmpOp.eval,
          hx17, hult, decide_eq_true hlt331, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubR2 : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) bcumaR2 := by
        simpa [bcumaR2] using CodeAt.sub hcode 31 2 (by decide)
      have hoblR2 : bcumaSymR2.res.obligs u1 := by
        simp only [Result.obligs, bcumaSymR2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregA .x8 (by decide), hx8, BitVec.add_zero, and_true]
        exact accessValid_of_nat _ 8
          (by rw [hdp_toNat 9 (412 - s0) 82 (by decide) (by omega) le_rfl (by omega)]; unfold MEMORY_BYTES; omega)
          (by rw [hdp_toNat 9 (412 - s0) 82 (by decide) (by omega) le_rfl (by omega)]; omega)
      have hstR2 := symRun_reloc bcumaSymR2 bcumaIndepR2 hsubR2 u1 hu1pc hoblR2
      set u2 := bcumaSymR2.res.st.toState u1 _ with hu2
      have hdp_r2_addr : ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (412 - s0)) - BitVec.ofNat 64 (8 * 82) =
          ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (412 - s0 - 82)) := by
        rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega),
          show 8192 * 9 + 512 + 8 * (412 - s0) - 8 * 82 = 8192 * 9 + 512 + 8 * (412 - s0 - 82) by omega]
      have hdp_r2 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (412 - s0)) - BitVec.ofNat 64 (8 * 82)) =
          BitVec.ofNat 64 (dpCnt 43 41 9 0 (412 - s0 - 82)) := by
        rw [hdp_r2_addr]
        simpa only [show 43 - 2 = 41 from rfl] using (hdp 9 (by decide)).2 (412 - s0 - 82) (by omega)
      refine ⟨u2, by simp only [hlt331, ↓reduceIte]; exact Steps.of_eq hstR2 (by simp [bcumaSymR2.res]) (by simp [bcumaSymR2.res]),
        by simp only [hu2, SymState.toState_pc, bcumaSymR2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [hu2, SymState.toState_getReg, bcumaSymR2.res, RegFile.get, E.eval, BinOp.eval,
             hregA .x8 (by decide), hregA .x18 (by decide), hx8, hx18, BitVec.add_zero, hmemA, hdp_r2]
           rw [dpCnt_two_eq_mul_zero 43 41 (by decide) 11 (412 - s0), if_pos ⟨by decide, by omega⟩,
             show 11 * (11 - 1) / 2 = 55 from rfl, show 11 - 2 = 9 from rfl, show 2 * 41 = 82 from rfl,
             show (55#64 : Word) = BitVec.ofNat 64 55 from rfl, bv_ofNat_mul, Nat.mul_comm],
        SymState.regsPreserved (by decide) u1 _,
        fun a => by rw [SymState.memEq_of_nil bcumaMemR2, hmemA]⟩
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 33) := by
        simp only [hu1, SymState.toState_pc, bcumaSymA.res, E.eval, BinOp.eval, CmpOp.eval,
          hx17, hult, decide_eq_false hlt331, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hr2_0 : dpCnt 43 41 11 2 (412 - s0) = 0 := by
        rw [dpCnt_two_eq_mul_zero 43 41 (by decide) 11 (412 - s0), if_neg (by omega)]
      refine ⟨u1, by simp only [hlt331, ↓reduceIte]; exact Steps.refl u1,
        hu1pc, by rw [hu1_29, hr2_0], fun _ _ => rfl, hmemA⟩
  obtain ⟨u2, hstR2, hu2pc, hu2_29, hregR2, hmem2⟩ := hr2Step
  have hu2_5  : u2.getReg .x5  = BitVec.ofNat 64 (dpCnt 43 41 11 0 (412 - s0)) := by rw [hregR2 .x5 (by decide), hu1_5]
  have hu2_7  : u2.getReg .x7  = BitVec.ofNat 64 (dpAtMost 43 41 11 1 (412 - s0)) := by rw [hregR2 .x7 (by decide), hu1_7]
  have hu2_10 : u2.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (48 * s0) := by rw [hregR2 .x10 (by decide), hregA .x10 (by decide), hx10]
  have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (cumAVal (3 * s0) % 2 ^ 64) := by rw [hregR2 .x11 (by decide), hregA .x11 (by decide), hx11]
  have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (cumAVal (3 * s0) / 2 ^ 64) := by rw [hregR2 .x12 (by decide), hregA .x12 (by decide), hx12]
  have hu2_13 : u2.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0) := by rw [hregR2 .x13 (by decide), hregA .x13 (by decide), hx13]
  have hu2_14 : u2.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41) := by
    rw [hregR2 .x14 (by decide), hregA .x14 (by decide), hx14]
  have hu2_17 : u2.getReg .x17 = BitVec.ofNat 64 s0 := by rw [hregR2 .x17 (by decide), hregA .x17 (by decide), hx17]
  have hu2_31 : u2.getReg .x31 = 11#64 := by rw [hregR2 .x31 (by decide), hregA .x31 (by decide), hx31]
  -- `[33..54]` bcumaB
  have hrAtMost2 : BitVec.ofNat 64 (dpAtMost 43 41 11 1 (412 - s0)) + BitVec.ofNat 64 (dpCnt 43 41 11 2 (412 - s0)) =
      BitVec.ofNat 64 (dpAtMost 43 41 11 2 (412 - s0)) := by
    rw [bv_ofNat_add]; unfold dpAtMost; simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, Nat.one_ne_zero, ↓reduceIte]
  have hacc1_eq : cumAVal (3 * s0) + dpCnt 43 41 11 0 s0 * dpAtMost 43 41 11 2 (412 - s0) = cumAVal (3 * s0 + 1) := by
    rw [cumAVal_mul3, cumAVal_mul3_add1]; unfold mitmCnt0; rfl
  have hmac1 := u128_mac_eq (acc := cumAVal (3 * s0)) (x := dpCnt 43 41 11 0 s0)
    (y := dpAtMost 43 41 11 2 (412 - s0))
    (lt_trans (dpCnt_zero_lt_2p63 43 11 s0 (by decide) (by decide) le_rfl) (by decide))
    (lt_trans (dpAtMost_lt_2p63 43 11 2 (412 - s0) (by decide) (by decide) le_rfl) (by decide))
    (by rw [hacc1_eq]; exact cumAVal_lt_2p128 (3 * s0 + 1) (by omega))
  rw [hacc1_eq] at hmac1
  have hacc2_eq : cumAVal (3 * s0 + 1) + dpCnt 43 41 11 1 s0 * dpAtMost 43 41 11 1 (412 - s0) = cumAVal (3 * s0 + 2) := by
    rw [cumAVal_mul3_add1, cumAVal_mul3_add2]; unfold mitmCnt1; omega
  have hmac2 := u128_mac_eq (acc := cumAVal (3 * s0 + 1)) (x := dpCnt 43 41 11 1 s0)
    (y := dpAtMost 43 41 11 1 (412 - s0))
    (lt_trans (dpCnt_one_lt_2p63 43 11 s0 (by decide) (by decide) le_rfl) (by decide))
    (lt_trans (dpAtMost_lt_2p63 43 11 1 (412 - s0) (by decide) (by decide) le_rfl) (by decide))
    (by rw [hacc2_eq]; exact cumAVal_lt_2p128 (3 * s0 + 2) (by omega))
  rw [hacc2_eq] at hmac2
  -- `[33..42]` bcumaB1 + `[43..54]` bcumaB2
  have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) bcumaB1 := by
    simpa [bcumaB1] using CodeAt.sub hcode 33 10 (by decide)
  have hoblB1 : bcumaSymB1.res.obligs u2 := by
    simp only [Result.obligs, bcumaSymB1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu2_10, hu2_13, BitVec.add_zero, hdst10, hdst11, and_true]
    refine ⟨accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      accessValid_of_nat _ 8 (by have h := hdp_toNat 11 s0 0 (by decide) (by omega) (by decide) (by omega)
                                 simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
                                 rw [h]; unfold MEMORY_BYTES; omega)
        (by have h := hdp_toNat 11 s0 0 (by decide) (by omega) (by decide) (by omega)
            simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h; rw [h]; omega)⟩
  have hstB1 := symRun_reloc bcumaSymB1 bcumaIndepB1 hsubB1 u2 hu2pc hoblB1
  set u2b := bcumaSymB1.res.st.toState u2 _ with hu2b
  have hu2bpc : u2b.pc = base + BitVec.ofNat 64 (4 * 43) := by
    simp only [hu2b, SymState.toState_pc, bcumaSymB1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregB1 : RegsPreserved [.x11, .x12, .x28, .x29, .x30] u2 u2b := SymState.regsPreserved (by decide) u2 _
  have hmemB1 : MemEqOutside [(0x40000 + 48 * s0 + 16, 0x40000 + 48 * s0 + 32)] u2 u2b := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu2b, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
      intro kv hkv; simp only [bcumaSymB1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu2_10, hdst10, hdst11] at h1
        rw [hcum_toNat _ (by omega)] at h1; omega))]
  have hne_cum : ∀ o1 o2, o1 < 0x5000 → o2 < 0x5000 → o1 ≠ o2 →
      ADDR_CUM_A + BitVec.ofNat 64 o1 ≠ ADDR_CUM_A + BitVec.ofNat 64 o2 := fun o1 o2 h1 h2 hne heq => by
    have h := congrArg BitVec.toNat heq; rw [hcum_toNat _ h1, hcum_toNat _ h2] at h; omega
  have hu2b_11 : u2b.getReg .x11 = BitVec.ofNat 64 (cumAVal (3 * s0 + 1) % 2 ^ 64) := by
    simp only [hu2b, SymState.toState_getReg, bcumaSymB1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hu2_7, hu2_11, hu2_13, hu2_29, BitVec.add_zero, hmem2, hl0_val, hrAtMost2]
    exact hmac1.1
  have hu2b_12 : u2b.getReg .x12 = BitVec.ofNat 64 (cumAVal (3 * s0 + 1) / 2 ^ 64) := by
    simp only [hu2b, SymState.toState_getReg, bcumaSymB1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hu2_7, hu2_11, hu2_12, hu2_13, hu2_29, BitVec.add_zero, hmem2, hl0_val, hrAtMost2]
    exact hmac1.2
  have hu2b_slot10 : u2b.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 1))) =
      BitVec.ofNat 64 (cumAVal (3 * s0 + 1) % 2 ^ 64) := by
    simp only [hu2b, SymState.toState_getMem, bcumaSymB1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu2_7, hu2_10, hu2_11, hu2_13, hu2_29, BitVec.add_zero, hdst10, hdst11,
      hne_cum (16 * (3 * s0 + 1)) (16 * (3 * s0 + 1) + 8) (by omega) (by omega) (by omega), ↓reduceIte, hmem2, hl0_val, hrAtMost2]
    exact hmac1.1
  have hu2b_slot11 : u2b.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 1) + 8)) =
      BitVec.ofNat 64 (cumAVal (3 * s0 + 1) / 2 ^ 64) := by
    simp only [hu2b, SymState.toState_getMem, bcumaSymB1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu2_7, hu2_10, hu2_11, hu2_12, hu2_13, hu2_29, BitVec.add_zero, hdst10, hdst11,
      ↓reduceIte, hmem2, hl0_val, hrAtMost2]
    exact hmac1.2
  have hu2b_7  : u2b.getReg .x7  = BitVec.ofNat 64 (dpAtMost 43 41 11 1 (412 - s0)) := by rw [hregB1 .x7 (by decide), hu2_7]
  have hu2b_10 : u2b.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (48 * s0) := by rw [hregB1 .x10 (by decide), hu2_10]
  have hu2b_14 : u2b.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41) := by
    rw [hregB1 .x14 (by decide), hu2_14]
  have hu2b_17 : u2b.getReg .x17 = BitVec.ofNat 64 s0 := by rw [hregB1 .x17 (by decide), hu2_17]
  have hu2b_31 : u2b.getReg .x31 = 11#64 := by rw [hregB1 .x31 (by decide), hu2_31]
  have hu2b_dp10 : u2b.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41)) =
      if 41 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s0 - 41)) else 0#64 := by
    rw [hmemB1 _ (by intro r hr; simp at hr; subst hr; left
                     rw [hdp_toNat 10 s0 41 (by decide) (by omega) (by decide) (by omega)]; omega),
        hmem2, hdp_l1]
  have hsubB2 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) bcumaB2 := by
    simpa [bcumaB2] using CodeAt.sub hcode 43 12 (by decide)
  have hoblB2 : bcumaSymB2.res.obligs u2b := by
    simp only [Result.obligs, bcumaSymB2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu2b_10, hu2b_14, BitVec.add_zero, hdst20, hdst21, and_true]
    refine ⟨accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [hdp_toNat 10 s0 41 (by decide) (by omega) (by decide) (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hdp_toNat 10 s0 41 (by decide) (by omega) (by decide) (by omega)]; omega)⟩
  have hstB2 := symRun_reloc bcumaSymB2 bcumaIndepB2 hsubB2 u2b hu2bpc hoblB2
  set u3 := bcumaSymB2.res.st.toState u2b _ with hu3
  have hregB2 : RegsPreserved [.x11, .x12, .x28, .x29, .x30] u2b u3 := SymState.regsPreserved (by decide) u2b _
  have hregB : RegsPreserved [.x11, .x12, .x28, .x29, .x30] u2 u3 :=
    hregB1.trans hregB2 (fun _ h => h) (fun _ h => h)
  have hmemB2 : MemEqOutside [(0x40000 + 48 * s0 + 32, 0x40000 + 48 * s0 + 48)] u2b u3 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2b _ a (by
      intro kv hkv; simp only [bcumaSymB2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu2b_10, hdst20, hdst21] at h1
        rw [hcum_toNat _ (by omega)] at h1; omega))]
  have hmemB : MemEqOutside [(0x40000 + 48 * s0 + 16, 0x40000 + 48 * s0 + 48)] u2 u3 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    rw [hmemB2 a (by intro r hr; simp at hr; subst hr; omega),
        hmemB1 a (by intro r hr; simp at hr; subst hr; omega)]
  have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 (cumAVal (3 * s0 + 2) % 2 ^ 64) := by
    simp only [hu3, SymState.toState_getReg, bcumaSymB2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hu2b_7, hu2b_11, hu2b_14, hu2b_31, BitVec.add_zero, hu2b_dp10, hl1_mul]
    exact hmac2.1
  have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 (cumAVal (3 * s0 + 2) / 2 ^ 64) := by
    simp only [hu3, SymState.toState_getReg, bcumaSymB2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hu2b_7, hu2b_11, hu2b_12, hu2b_14, hu2b_31, BitVec.add_zero, hu2b_dp10, hl1_mul]
    exact hmac2.2
  have hu3_slot10 : u3.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 1))) =
      BitVec.ofNat 64 (cumAVal (3 * s0 + 1) % 2 ^ 64) := by
    rw [hmemB2 _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]
    exact hu2b_slot10
  have hu3_slot11 : u3.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 1) + 8)) =
      BitVec.ofNat 64 (cumAVal (3 * s0 + 1) / 2 ^ 64) := by
    rw [hmemB2 _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]
    exact hu2b_slot11
  have hu3_slot20 : u3.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 2))) =
      BitVec.ofNat 64 (cumAVal (3 * s0 + 2) % 2 ^ 64) := by
    simp only [hu3, SymState.toState_getMem, bcumaSymB2.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu2b_7, hu2b_10, hu2b_11, hu2b_14, hu2b_31, BitVec.add_zero, hdst20, hdst21,
      hne_cum (16 * (3 * s0 + 2)) (16 * (3 * s0 + 2) + 8) (by omega) (by omega) (by omega), ↓reduceIte, hu2b_dp10, hl1_mul]
    exact hmac2.1
  have hu3_slot21 : u3.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (3 * s0 + 2) + 8)) =
      BitVec.ofNat 64 (cumAVal (3 * s0 + 2) / 2 ^ 64) := by
    simp only [hu3, SymState.toState_getMem, bcumaSymB2.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu2b_7, hu2b_10, hu2b_11, hu2b_12, hu2b_14, hu2b_31, BitVec.add_zero, hdst20, hdst21,
      ↓reduceIte, hu2b_dp10, hl1_mul]
    exact hmac2.2
  -- `[55..62]` optional `l2` when `82 ≤ s0`
  have hl2Step : ∃ u4 : MachineState,
      Steps image u3 (if 82 ≤ s0 then 8 else 0) (if 82 ≤ s0 then 17 else 0) u4 ∧
      u4.pc = base + BitVec.ofNat 64 (4 * 63) ∧
      u4.getReg .x11 = BitVec.ofNat 64 (cumAVal (3 * (s0 + 1)) % 2 ^ 64) ∧
      u4.getReg .x12 = BitVec.ofNat 64 (cumAVal (3 * (s0 + 1)) / 2 ^ 64) ∧
      RegsPreserved [.x11, .x12, .x28, .x29, .x30] u3 u4 ∧
      (∀ a, u4.getMem a = u3.getMem a) := by
    have hult : (BitVec.ofNat 64 s0).ult 82#64 = decide (s0 < 82) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (82#64 : Word).toNat = 82 from rfl]
    by_cases hge82 : 82 ≤ s0
    · have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 55) := by
        simp only [hu3, SymState.toState_pc, bcumaSymB2.res, E.eval, BinOp.eval, CmpOp.eval,
          hu2b_17, hult, decide_eq_false (by omega : ¬ s0 < 82), Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hu3_9 : u3.getReg .x9 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82) := by
        rw [hregB .x9 (by decide), hregR2 .x9 (by decide), hregA .x9 (by decide), hx9]
      have hu3_18 : u3.getReg .x18 = 55#64 := by
        rw [hregB .x18 (by decide), hregR2 .x18 (by decide), hregA .x18 (by decide), hx18]
      have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 (dpCnt 43 41 11 0 (412 - s0)) := by
        rw [hregB .x5 (by decide), hu2_5]
      have hsubL2 : CodeAt image (base + BitVec.ofNat 64 (4 * 55)) bcumaL2 := by
        simpa [bcumaL2] using CodeAt.sub hcode 55 8 (by decide)
      have hoblL2 : bcumaSymL2.res.obligs u3 := by
        simp only [Result.obligs, bcumaSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu3_9, BitVec.add_zero, and_true]
        exact accessValid_of_nat _ 8
          (by rw [hdp_toNat 9 s0 82 (by decide) (by omega) le_rfl (by omega)]; unfold MEMORY_BYTES; omega)
          (by rw [hdp_toNat 9 s0 82 (by decide) (by omega) le_rfl (by omega)]; omega)
      have hstL2 := symRun_reloc bcumaSymL2 bcumaIndepL2 hsubL2 u3 hu3pc hoblL2
      set u4 := bcumaSymL2.res.st.toState u3 _ with hu4
      have hdp_l2_addr : ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82) =
          ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (s0 - 82)) := by
        rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega),
          show 8192 * 9 + 512 + 8 * s0 - 8 * 82 = 8192 * 9 + 512 + 8 * (s0 - 82) by omega]
      have hdp_l2 : u3.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82)) =
          BitVec.ofNat 64 (dpCnt 43 41 9 0 (s0 - 82)) := by
        rw [hmemB _ (by intro r hr; simp at hr; subst hr; left; rw [hdp_toNat 9 s0 82 (by decide) (by omega) le_rfl (by omega)]; omega),
          hmem2, hdp_l2_addr]
        simpa only [show 43 - 2 = 41 from rfl] using (hdp 9 (by decide)).2 (s0 - 82) (by omega)
      have hl2_mul : BitVec.ofNat 64 (dpCnt 43 41 9 0 (s0 - 82)) * 55#64 = BitVec.ofNat 64 (dpCnt 43 41 11 2 s0) := by
        rw [dpCnt_two_eq_mul_zero 43 41 (by decide) 11 s0, if_pos ⟨by decide, by omega⟩,
          show 11 * (11 - 1) / 2 = 55 from rfl, show 11 - 2 = 9 from rfl, show 2 * 41 = 82 from rfl,
          show (55#64 : Word) = BitVec.ofNat 64 55 from rfl, bv_ofNat_mul, Nat.mul_comm]
      have hacc3_eq : cumAVal (3 * s0 + 2) + dpCnt 43 41 11 2 s0 * dpCnt 43 41 11 0 (412 - s0) = cumAVal (3 * (s0 + 1)) := by
        rw [cumAVal_next_mul3]; unfold mitmCnt2 dpAtMost; rfl
      have hmac3 := u128_mac_eq (acc := cumAVal (3 * s0 + 2)) (x := dpCnt 43 41 11 2 s0)
        (y := dpCnt 43 41 11 0 (412 - s0))
        (lt_trans (dpCnt_two_lt_2p63 43 11 s0 (by decide) (by decide) le_rfl) (by decide))
        (lt_trans (dpCnt_zero_lt_2p63 43 11 (412 - s0) (by decide) (by decide) le_rfl) (by decide))
        (by rw [hacc3_eq]; exact cumAVal_lt_2p128 (3 * (s0 + 1)) (by omega))
      rw [hacc3_eq] at hmac3
      refine ⟨u4, by simp only [hge82, ↓reduceIte]; exact Steps.of_eq hstL2 (by simp [bcumaSymL2.res]) (by simp [bcumaSymL2.res]),
        by simp only [hu4, SymState.toState_pc, bcumaSymL2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [hu4, SymState.toState_getReg, bcumaSymL2.res, RegFile.get, E.eval, BinOp.eval,
             hu3_5, hu3_9, hu3_11, hu3_18, BitVec.add_zero, hdp_l2, hl2_mul]; exact hmac3.1,
        by simp only [hu4, SymState.toState_getReg, bcumaSymL2.res, RegFile.get, E.eval, BinOp.eval,
             hu3_5, hu3_9, hu3_11, hu3_12, hu3_18, BitVec.add_zero, hdp_l2, hl2_mul]; exact hmac3.2,
        SymState.regsPreserved (by decide) u3 _,
        SymState.memEq_of_nil bcumaMemL2 u3 _⟩
    · have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 63) := by
        simp only [hu3, SymState.toState_pc, bcumaSymB2.res, E.eval, BinOp.eval, CmpOp.eval,
          hu2b_17, hult, decide_eq_true (by omega : s0 < 82), ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hcnt2_0 : mitmCnt2 43 41 11 11 412 s0 = 0 := by
        unfold mitmCnt2; rw [dpCnt_two_eq_mul_zero 43 41 (by decide) 11 s0, if_neg (by omega)]; simp
      have hcum3_eq : cumAVal (3 * (s0 + 1)) = cumAVal (3 * s0 + 2) := by
        rw [cumAVal_next_mul3, hcnt2_0, Nat.add_zero]
      refine ⟨u3, by simp only [hge82, ↓reduceIte]; exact Steps.refl u3,
        hu3pc, by rw [hcum3_eq]; exact hu3_11, by rw [hcum3_eq]; exact hu3_12, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨u4, hstL2, hu4pc, hu4_11, hu4_12, hregL2, hmem4⟩ := hl2Step
  have hu4_10 : u4.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (48 * s0) := by rw [hregL2 .x10 (by decide), hregB .x10 (by decide), hu2_10]
  have hu4_13 : u4.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0) := by rw [hregL2 .x13 (by decide), hregB .x13 (by decide), hu2_13]
  have hu4_14 : u4.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41) := by
    rw [hregL2 .x14 (by decide), hregB .x14 (by decide), hu2_14]
  have hu4_15 : u4.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (412 - s0)) := by
    rw [hregL2 .x15 (by decide), hregB .x15 (by decide), hregR2 .x15 (by decide), hregA .x15 (by decide), hx15]
  have hu4_16 : u4.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (412 - s0)) - BitVec.ofNat 64 (8 * 41) := by
    rw [hregL2 .x16 (by decide), hregB .x16 (by decide), hregR2 .x16 (by decide), hregA .x16 (by decide), hx16]
  have hu4_8 : u4.getReg .x8 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (412 - s0)) - BitVec.ofNat 64 (8 * 82) := by
    rw [hregL2 .x8 (by decide), hregB .x8 (by decide), hregR2 .x8 (by decide), hregA .x8 (by decide), hx8]
  have hu4_9 : u4.getReg .x9 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82) := by
    rw [hregL2 .x9 (by decide), hregB .x9 (by decide), hregR2 .x9 (by decide), hregA .x9 (by decide), hx9]
  have hu4_17 : u4.getReg .x17 = BitVec.ofNat 64 s0 := by rw [hregL2 .x17 (by decide), hregB .x17 (by decide), hu2_17]
  -- `[63..74]` bcumaC
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) bcumaC := by
    simpa [bcumaC] using CodeAt.sub hcode 63 12 (by decide)
  have hoblC : bcumaSymC.res.obligs u4 := by
    simp only [Result.obligs, bcumaSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu4_10, hdst30, hdst31, and_true]
    exact ⟨accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega)⟩
  have hstC := symRun_reloc bcumaSymC bcumaIndepC hsubC u4 hu4pc hoblC
  set t := bcumaSymC.res.st.toState u4 _ with ht
  have hregC : RegsPreserved [.x8, .x9, .x10, .x13, .x14, .x15, .x16, .x17, .x28] u4 t :=
    SymState.regsPreserved (by decide) u4 _
  have hmemC : MemEqOutside [(0x40000 + 48 * s0 + 48, 0x40000 + 48 * s0 + 64)] u4 t := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [ht, SymState.toState_getMem, memEval_eq_of_ne u4 _ a (by
      intro kv hkv; simp only [bcumaSymC.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu4_10, hdst30, hdst31] at h1
        rw [hcum_toNat _ (by omega)] at h1; omega))]
  have hult413 : (BitVec.ofNat 64 s0 + 1#64).ult 413#64 = decide (s0 + 1 < 413) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ult_eq,
      bv_ofNat_toNat_of_lt (by omega), show (413#64 : Word).toNat = 413 from rfl]
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * (if rem = 0 then 75 else 24)) := by
    simp only [ht, SymState.toState_pc, bcumaSymC.res, E.eval, BinOp.eval, CmpOp.eval, hu4_17, hult413]
    by_cases hr0 : rem = 0
    · simp only [hr0, show ¬ (s0 + 1 < 413) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · simp only [hr0, show s0 + 1 < 413 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
  have hregAll : RegsPreserved bcumaLoopClob s t :=
    ((((hregA.mono (by decide)).trans (hregR2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregB.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregL2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregC.mono (by decide)) (fun _ h => h) (fun _ h => h)
  refine ⟨t,
    Steps.of_eq (hstA.trans (hstR2.trans (hstB1.trans (hstB2.trans (hstL2.trans hstC)))))
      (by rw [show bcumaSymA.res.steps = 7 from rfl, show bcumaSymB1.res.steps = 10 from rfl,
              show bcumaSymB2.res.steps = 12 from rfl, show bcumaSymC.res.steps = 12 from rfl]; dsimp only [st]; omega)
      (by rw [show bcumaSymA.res.cycles = 10 from rfl, show bcumaSymB1.res.cycles = 16 from rfl,
              show bcumaSymB2.res.cycles = 21 from rfl, show bcumaSymC.res.cycles = 12 from rfl]; dsimp only [cyc]; omega),
    htpc,
    by simp only [ht, SymState.toState_getReg, bcumaSymC.res, RegFile.get, E.eval, BinOp.eval, hu4_10]
       rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, bv_ofNat_add,
         show 48 * s0 + 48 = 48 * (s0 + 1) by omega],
    by rw [hregC .x11 (by decide), hu4_11],
    by rw [hregC .x12 (by decide), hu4_12],
    by simp only [ht, SymState.toState_getReg, bcumaSymC.res, RegFile.get, E.eval, BinOp.eval, hu4_13]
       rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
         show 8192 * 11 + 512 + 8 * s0 + 8 = 8192 * 11 + 512 + 8 * (s0 + 1) by omega],
    by simp only [ht, SymState.toState_getReg, bcumaSymC.res, RegFile.get, E.eval, BinOp.eval, hu4_14]
       rw [BitVec.sub_add_comm, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
         show 8192 * 10 + 512 + 8 * s0 + 8 = 8192 * 10 + 512 + 8 * (s0 + 1) by omega],
    fun hrem => ⟨
      by simp only [ht, SymState.toState_getReg, bcumaSymC.res, RegFile.get, E.eval, BinOp.eval, hu4_15]
         rw [BitVec.add_assoc, hsub8 _ (by omega) (by omega),
           show 8192 * 11 + 512 + 8 * (412 - s0) - 8 = 8192 * 11 + 512 + 8 * (412 - (s0 + 1)) by omega],
      by simp only [ht, SymState.toState_getReg, bcumaSymC.res, RegFile.get, E.eval, BinOp.eval, hu4_16]
         rw [BitVec.sub_add_comm, BitVec.add_assoc, hsub8 _ (by omega) (by omega),
           show 8192 * 10 + 512 + 8 * (412 - s0) - 8 = 8192 * 10 + 512 + 8 * (412 - (s0 + 1)) by omega],
      by simp only [ht, SymState.toState_getReg, bcumaSymC.res, RegFile.get, E.eval, BinOp.eval, hu4_8]
         rw [BitVec.sub_add_comm, BitVec.add_assoc, hsub8 _ (by omega) (by omega),
           show 8192 * 9 + 512 + 8 * (412 - s0) - 8 = 8192 * 9 + 512 + 8 * (412 - (s0 + 1)) by omega]⟩,
    by simp only [ht, SymState.toState_getReg, bcumaSymC.res, RegFile.get, E.eval, BinOp.eval, hu4_9]
       rw [BitVec.sub_add_comm, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
         show 8192 * 9 + 512 + 8 * s0 + 8 = 8192 * 9 + 512 + 8 * (s0 + 1) by omega],
    by rw [hregAll .x18 (by decide), hx18],
    by rw [hregC .x31 (by decide), hregL2 .x31 (by decide), hregB .x31 (by decide), hu2_31],
    by simp only [ht, SymState.toState_getReg, bcumaSymC.res, RegFile.get, E.eval, BinOp.eval, hu4_17,
         show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
    by rw [hmemC _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega), hmem4]; exact hu3_slot10,
    by rw [hmemC _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega), hmem4]; exact hu3_slot11,
    by rw [hmemC _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega), hmem4]; exact hu3_slot20,
    by rw [hmemC _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega), hmem4]; exact hu3_slot21,
    by simp only [ht, SymState.toState_getMem, bcumaSymC.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu4_10, hu4_11, hdst30, hdst31, hne_cum (16 * (3 * s0 + 3)) (16 * (3 * s0 + 3) + 8) (by omega) (by omega) (by omega), ↓reduceIte]
       rw [show 3 * s0 + 3 = 3 * (s0 + 1) by omega],
    by simp only [ht, SymState.toState_getMem, bcumaSymC.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu4_10, hu4_12, hdst31, ↓reduceIte]
       rw [show 3 * s0 + 3 = 3 * (s0 + 1) by omega],
    hregAll,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemC a (by intro r hr; simp at hr; subst hr; omega), hmem4,
        hmemB a (by intro r hr; simp at hr; subst hr; omega), hmem2]⟩

private theorem bcuma_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a) :
    ∀ (rem s0 : Nat) (_hs0 : s0 + (rem + 1) = 413) (s : MachineState),
      Dp0InMem s ADDR_DP0_A 11 43 412 →
      s.pc = base + BitVec.ofNat 64 (4 * 24) →
      s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (48 * s0) →
      s.getReg .x11 = BitVec.ofNat 64 (cumAVal (3 * s0) % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (cumAVal (3 * s0) / 2 ^ 64) →
      s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0) →
      s.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41) →
      s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (412 - s0)) →
      s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (412 - s0)) - BitVec.ofNat 64 (8 * 41) →
      s.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (412 - s0)) - BitVec.ofNat 64 (8 * 82) →
      s.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82) →
      s.getReg .x18 = 55#64 →
      s.getReg .x31 = 11#64 →
      s.getReg .x17 = BitVec.ofNat 64 s0 →
      let stTot := 41 * (rem + 1) + 2 * (331 - s0) + 8 * min (rem + 1) 331
      let cycTot := 59 * (rem + 1) + 5 * (331 - s0) + 17 * min (rem + 1) 331
      ∃ t : MachineState,
        Steps image s stTot cycTot t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 75) ∧
        (∀ idx, 3 * s0 + 1 ≤ idx → idx ≤ 1239 →
          t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)) = BitVec.ofNat 64 (cumAVal idx % 2 ^ 64) ∧
          t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)) = BitVec.ofNat 64 (cumAVal idx / 2 ^ 64)) ∧
        RegsPreserved bcumaLoopClob s t ∧
        MemEqOutside [(0x40000 + 48 * s0 + 16, 0x44d80)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro s0 hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx8 hx9 hx18 hx31 hx17
    obtain ⟨t, hst, htpc, _, _, _, _, _, _, _, _, _, _, h10, h11, h20, h21, h30, h31, hreg, hmem⟩ :=
      bcuma_iter_spec hcode s0 0 hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx8 hx9 hx18 hx31 hx17
    refine ⟨t, Steps.of_eq hst (by split_ifs <;> omega) (by split_ifs <;> omega), by simpa using htpc, ?_, hreg,
      fun a ha => hmem a (by intro r hr; simp at hr; subst hr; have := ha _ List.mem_cons_self; omega)⟩
    intro idx h1 h2
    rcases (show idx = 3 * s0 + 1 ∨ idx = 3 * s0 + 2 ∨ idx = 3 * s0 + 3 by omega) with rfl | rfl | rfl
    · exact ⟨h10, h11⟩
    · exact ⟨h20, h21⟩
    · exact ⟨h30, h31⟩
  | succ rem ih =>
    intro s0 hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx8 hx9 hx18 hx31 hx17
    obtain ⟨u1, hst1, hu1pc, hu1_10, hu1_11, hu1_12, hu1_13, hu1_14, hu1_rev, hu1_9, hu1_18, hu1_31, hu1_17,
            h10, h11, h20, h21, h30, h31, hreg1, hmem1⟩ :=
      bcuma_iter_spec hcode s0 (rem + 1) hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx8 hx9 hx18 hx31 hx17
    rw [if_neg (by omega)] at hu1pc
    obtain ⟨hu1_15, hu1_16, hu1_8⟩ := hu1_rev (by omega)
    have hdp1 : Dp0InMem u1 ADDR_DP0_A 11 43 412 :=
      hdp.of_memEqOutside hmem1 (by decide) (by decide) (by decide)
        (by intro r hr; simp at hr; subst hr; right; change 0x10000 + 12 * 8192 ≤ _; omega)
    obtain ⟨t, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (s0 + 1) (by omega) u1 hdp1 hu1pc hu1_10 hu1_11 hu1_12 hu1_13 hu1_14 hu1_15 hu1_16 hu1_8 hu1_9 hu1_18 hu1_31 hu1_17
    have hcum_toNat : ∀ off < 0x5000, (ADDR_CUM_A + BitVec.ofNat 64 off).toNat = 0x40000 + off := fun off hoff => by
      rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    refine ⟨t,
      Steps.of_eq (hst1.trans hstT) (by split_ifs <;> omega) (by split_ifs <;> omega),
      htpc, ?_,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
          hmem1 a (by intro r hr; simp at hr; subst hr; omega)]⟩
    intro idx h1 h2
    by_cases hlt : idx < 3 * (s0 + 1) + 1
    · rcases (show idx = 3 * s0 + 1 ∨ idx = 3 * s0 + 2 ∨ idx = 3 * s0 + 3 by omega) with rfl | rfl | rfl
      · exact ⟨by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact h10,
               by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact h11⟩
      · exact ⟨by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact h20,
               by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact h21⟩
      · exact ⟨by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact h30,
               by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact h31⟩
    · exact htMem idx (by omega) h2

/-- Complete specification of `CODE_build_cum_a` (`0x16d0`, 80 insns, `20,272` steps / `31,678` cycles ≤ `32,000`). -/
theorem buildCumA_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (s : MachineState) (hpc : s.pc = base)
    (hdp : Dp0InMem s ADDR_DP0_A 11 43 412)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    ∃ t : MachineState,
      Steps image s 20272 31678 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CumAInMem t ∧
      RegsPreserved wotsDpClob s t ∧
      MemEqOutside [(0x40000, 0x44d80), (sp.toNat - 24, sp.toNat)] s t := by
  intro sp
  change sp.toNat % 8 = 0 at hsp8
  change 0x50000 ≤ sp.toNat at hspLo
  change sp.toNat ≤ RODATA_LO at hspHi
  have hsp_eq : s.getReg .x2 = sp := rfl
  have hsp_neg : ∀ k < 3, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - (24 - 8 * k)) =
      BitVec.ofNat 64 (sp.toNat - 24 + 8 * k) := fun k hk => by
    rw [hsp_eq, bv_add_neg_imm (by omega), show sp.toNat - (24 - 8 * k) = sp.toNat - 24 + 8 * k by omega]
  have hsp_toNat : ∀ k < 3, (BitVec.ofNat 64 (sp.toNat - 24 + 8 * k)).toNat = sp.toNat - 24 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp_valid : ∀ k < 3, accessValid (BitVec.ofNat 64 (sp.toNat - 24 + 8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hsp_toNat k hk]; unfold MEMORY_BYTES RODATA_LO at *; omega)
      (by rw [hsp_toNat k hk]; omega)
  have hsp_ne : ∀ j k, j < 3 → k < 3 → j ≠ k →
      BitVec.ofNat 64 (sp.toNat - 24 + 8 * j) ≠ BitVec.ofNat 64 (sp.toNat - 24 + 8 * k) := fun j k hj hk hne heq => by
    have h1 := congrArg BitVec.toNat heq; rw [hsp_toNat j hj, hsp_toNat k hk] at h1; omega
  have hsp_ne_cum : ∀ k < 3, ∀ c : Word, c.toNat < 0x45000 →
      BitVec.ofNat 64 (sp.toNat - 24 + 8 * k) ≠ c := fun k hk c hc heq => by
    have h1 := congrArg BitVec.toNat heq; rw [hsp_toNat k hk] at h1; omega
  have hneg0 : s.getReg .x2 + (18446744073709551592#64 : Word) = BitVec.ofNat 64 (sp.toNat - 24 + 8 * 0) :=
    hsp_neg 0 (by decide)
  have hneg1 : s.getReg .x2 + (18446744073709551600#64 : Word) = BitVec.ofNat 64 (sp.toNat - 24 + 8 * 1) :=
    hsp_neg 1 (by decide)
  have hneg2 : s.getReg .x2 + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (sp.toNat - 24 + 8 * 2) :=
    hsp_neg 2 (by decide)
  have hsubInit : CodeAt image base bcumaInit := by simpa [bcumaInit, sliceCode] using CodeAt.sub hcode 0 24 (by decide)
  have hoblInit : bcumaSymInit.res.obligs s := by
    simp only [Result.obligs, bcumaSymInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hneg0, hneg1, hneg2, and_true]
    exact ⟨hsp_valid 2 (by decide), hsp_valid 1 (by decide), hsp_valid 0 (by decide)⟩
  have hstInit := symRun_reloc bcumaSymInit bcumaIndepInit hsubInit s hpc hoblInit
  set u1 := bcumaSymInit.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 24) := by
    simp only [hu1, SymState.toState_pc, bcumaSymInit.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregInit : RegsPreserved (bcumaLoopClob ++ [.x2, .x18]) s u1 := SymState.regsPreserved (by decide) s _
  have hmemInit : MemEqOutside [(0x40000, 0x40010), (sp.toNat - 24, sp.toNat)] s u1 := by
    intro a ha
    have h0 := ha _ List.mem_cons_self
    have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [bcumaSymInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;> (
        intro heq; have h2 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hneg0, hneg1, hneg2] at h2
        first | (change a.toNat = 0x40000 at h2; omega)
              | (change a.toNat = 0x40008 at h2; omega)
              | (rw [hsp_toNat _ (by decide)] at h2; omega)))]
  have hdp1 : Dp0InMem u1 ADDR_DP0_A 11 43 412 :=
    hdp.of_memEqOutside hmemInit (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> right <;> (change 0x10000 + 12 * 8192 ≤ _; omega))
  have hu1_c00 : u1.getMem ADDR_CUM_A = 0#64 := by
    rw [hu1, SymState.toState_getMem]
    simp only [bcumaSymInit.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, ADDR_CUM_A,
      show (262144#64 : Word) ≠ 262152#64 by decide, ↓reduceIte]
  have hu1_c01 : u1.getMem (ADDR_CUM_A + 8#64) = 0#64 := by
    rw [hu1, SymState.toState_getMem]
    simp only [bcumaSymInit.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, ADDR_CUM_A,
      show (262144#64 + 8#64 : Word) = 262152#64 from rfl, ↓reduceIte]
  have hu1_s0 : u1.getMem (BitVec.ofNat 64 (sp.toNat - 24 + 8 * 0)) = s.getReg .x8 := by
    rw [hu1, SymState.toState_getMem]
    simp only [bcumaSymInit.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero,
      hneg0, hneg1, hneg2,
      hsp_ne_cum 0 (by decide) 262144#64 (by decide), hsp_ne_cum 0 (by decide) 262152#64 (by decide),
      hsp_ne 0 1 (by decide) (by decide) (by decide), hsp_ne 0 2 (by decide) (by decide) (by decide), ↓reduceIte]
  have hu1_s1 : u1.getMem (BitVec.ofNat 64 (sp.toNat - 24 + 8 * 1)) = s.getReg .x9 := by
    rw [hu1, SymState.toState_getMem]
    simp only [bcumaSymInit.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero,
      hneg0, hneg1, hneg2,
      hsp_ne_cum 1 (by decide) 262144#64 (by decide), hsp_ne_cum 1 (by decide) 262152#64 (by decide),
      hsp_ne 1 2 (by decide) (by decide) (by decide), ↓reduceIte]
  have hu1_s2 : u1.getMem (BitVec.ofNat 64 (sp.toNat - 24 + 8 * 2)) = s.getReg .x18 := by
    rw [hu1, SymState.toState_getMem]
    simp only [bcumaSymInit.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero,
      hneg0, hneg1, hneg2,
      hsp_ne_cum 2 (by decide) 262144#64 (by decide), hsp_ne_cum 2 (by decide) 262152#64 (by decide), ↓reduceIte]
  have hu1_sp : u1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 24) := by
    simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval,
      hneg0, Nat.mul_zero, Nat.add_zero]
  obtain ⟨u2, hstL, hu2pc, hu2Mem, hregL, hmemL⟩ :=
    bcuma_loop_spec hcode 412 0 (by decide) u1 hdp1 hu1pc
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval])
  -- Epilogue `[75..78]` + ret `[79]`
  have hu2_sp : u2.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 24) := by rw [hregL .x2 (by decide), hu1_sp]
  have hsp_pos1 : BitVec.ofNat 64 (sp.toNat - 24) + 8#64 = BitVec.ofNat 64 (sp.toNat - 24 + 8 * 1) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, bv_ofNat_add]
  have hsp_pos2 : BitVec.ofNat 64 (sp.toNat - 24) + 16#64 = BitVec.ofNat 64 (sp.toNat - 24 + 8 * 2) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, bv_ofNat_add]
  have hsubEpi : CodeAt image (base + BitVec.ofNat 64 (4 * 75)) bcumaEpi := by
    simpa [bcumaEpi] using CodeAt.sub hcode 75 4 (by decide)
  have hoblEpi : bcumaSymEpi.res.obligs u2 := by
    simp only [Result.obligs, bcumaSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu2_sp, BitVec.add_zero, hsp_pos1, hsp_pos2, and_true]
    exact ⟨hsp_valid 2 (by decide), hsp_valid 1 (by decide),
      by simpa only [Nat.mul_zero, Nat.add_zero] using hsp_valid 0 (by decide)⟩
  have hstEpi := symRun_reloc bcumaSymEpi bcumaIndepEpi hsubEpi u2 hu2pc hoblEpi
  set u3 := bcumaSymEpi.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 79) := by
    simp only [hu3, SymState.toState_pc, bcumaSymEpi.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregEpi : RegsPreserved [.x2, .x8, .x9, .x18] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemEpi : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil bcumaMemEpi u2 _
  have hret := Steps.of_ret hcode 79 rfl u3 hu3pc
  have hu2_s0 : u2.getMem (BitVec.ofNat 64 (sp.toNat - 24 + 8 * 0)) = s.getReg .x8 := by
    rw [hmemL _ (by intro r hr; simp at hr; subst hr; right; rw [hsp_toNat 0 (by decide)]; omega), hu1_s0]
  have hu2_s1 : u2.getMem (BitVec.ofNat 64 (sp.toNat - 24 + 8 * 1)) = s.getReg .x9 := by
    rw [hmemL _ (by intro r hr; simp at hr; subst hr; right; rw [hsp_toNat 1 (by decide)]; omega), hu1_s1]
  have hu2_s2 : u2.getMem (BitVec.ofNat 64 (sp.toNat - 24 + 8 * 2)) = s.getReg .x18 := by
    rw [hmemL _ (by intro r hr; simp at hr; subst hr; right; rw [hsp_toNat 2 (by decide)]; omega), hu1_s2]
  have hsp_back : BitVec.ofNat 64 (sp.toNat - 24) + 24#64 = sp := by
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl]; exact bv_sub_add_cancel_nat (by omega)
  have hregAll : RegsPreserved wotsDpClob s u3 := by
    intro r hr
    by_cases hr2 : r = .x2
    · subst hr2
      simp only [hu3, SymState.toState_getReg, bcumaSymEpi.res, RegFile.get, E.eval, BinOp.eval, hu2_sp, hsp_back, hsp_eq]
    · by_cases hr8 : r = .x8
      · subst hr8
        simp only [hu3, SymState.toState_getReg, bcumaSymEpi.res, RegFile.get, E.eval, BinOp.eval, hu2_sp, BitVec.add_zero]
        simpa only [Nat.mul_zero, Nat.add_zero] using hu2_s0
      · by_cases hr9 : r = .x9
        · subst hr9
          simp only [hu3, SymState.toState_getReg, bcumaSymEpi.res, RegFile.get, E.eval, BinOp.eval, hu2_sp, hsp_pos1, hu2_s1]
        · by_cases hr18 : r = .x18
          · subst hr18
            simp only [hu3, SymState.toState_getReg, bcumaSymEpi.res, RegFile.get, E.eval, BinOp.eval, hu2_sp, hsp_pos2, hu2_s2]
          · rw [hregEpi r (by simp [hr2, hr8, hr9, hr18]),
              hregL r (by intro h; simp only [bcumaLoopClob, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
                          rcases h with h | h | h; exact hr h; exact hr8 h; exact hr9 h),
              hregInit r (by intro h; simp only [bcumaLoopClob, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
                             rcases h with (h | h | h) | h | h; exact hr h; exact hr8 h; exact hr9 h; exact hr2 h; exact hr18 h)]
  have hbcumaInit_st : bcumaSymInit.res.steps = 24 := rfl
  have hbcumaInit_cyc : bcumaSymInit.res.cycles = 24 := rfl
  have hbcumaEpi_st : bcumaSymEpi.res.steps = 4 := rfl
  have hbcumaEpi_cyc : bcumaSymEpi.res.cycles = 4 := rfl
  refine ⟨u3.setPC (u3.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hstInit.trans (hstL.trans (hstEpi.trans hret)))
      (by rw [hbcumaInit_st, hbcumaEpi_st]; decide)
      (by rw [hbcumaInit_cyc, hbcumaEpi_cyc]; decide),
    by change u3.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
    ?_,
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregAll r hr,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [MachineState.getMem_setPC, hmemEpi,
        hmemL a (by intro r hr; simp at hr; subst hr; omega),
        hmemInit a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩
  intro idx hidx
  cases idx with
  | zero =>
    rw [MachineState.getMem_setPC, MachineState.getMem_setPC, hmemEpi, hmemEpi, Nat.mul_zero, Nat.zero_add,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      hmemL _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmemL _ (by intro r hr; simp at hr; subst hr; left; decide),
      hu1_c00, hu1_c01]
    exact ⟨rfl, rfl⟩
  | succ idx' =>
    rw [MachineState.getMem_setPC, MachineState.getMem_setPC, hmemEpi, hmemEpi]
    exact hu2Mem (idx' + 1) (by omega) hidx

end ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
