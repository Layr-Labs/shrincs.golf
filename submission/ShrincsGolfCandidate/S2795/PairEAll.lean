import ShrincsGolfCandidate.S2795.PairEO1
import ShrincsGolfCandidate.S2795.PairEO2
import ShrincsGolfCandidate.S2795.PairEO3
import ShrincsGolfCandidate.S2795.PairET1
import ShrincsGolfCandidate.S2795.PairET3
import ShrincsGolfCandidate.S2795.PairET4
import ShrincsGolfCandidate.S2795.PairEL1
import ShrincsGolfCandidate.S2795.PairEL2
import ShrincsGolfCandidate.S2795.PairEL3
import ShrincsGolfCandidate.S2795.PairEL4
import ShrincsGolfCandidate.S2795.PairES2
import ShrincsGolfCandidate.S2795.PairEJ2
import ShrincsGolfCandidate.S2795.PairEJ5
/-! # Local tables of rounds 0 and 1 (`PairEAll.lean`) -/
/-! # Local tables of rounds 0 and 1 for loads up to 28 -/
namespace P512G
set_option linter.unusedVariables false
set_option maxRecDepth 100000
open P512S
/-- Pick by class. -/
def pk (l : List (ℕ × List (List ℕ))) (e : Lf) : List (List ℕ) := (l.lookup e.val).getD []
def uT : Lf → List (List ℕ) := pk [(4, uT4), (2, uT2), (1, uT1), (12, uT12), (10, uT10), (9, uT9)]
def uS : Lf → List (List ℕ) := pk [(4, uS4), (2, uS2), (1, uS1), (12, uS12), (10, uS10), (9, uS9)]
def uH : Lf → List (List ℕ) := pk [(4, uH4), (2, uH2), (1, uH1), (12, uH12), (10, uH10), (9, uH9)]
def uD : Lf → List (List ℕ) := pk [(4, uD4), (2, uD2), (1, uD1), (12, uD12), (10, uD10), (9, uD9)]
def tFS0 : Lf → List (List ℕ) := pk [(4, tFS0_4), (8, tFS0_8)]
def tFP0 : Lf → List (List ℕ) := pk [(4, tFP0_4), (8, tFP0_8)]
def tFQ0 : Lf → List (List ℕ) := pk [(0, tFQ0_0)]
def tFS1 : Lf → List (List ℕ) := pk [(4, tFS1_4), (8, tFS1_8)]
def tFP1 : Lf → List (List ℕ) := pk [(4, tFP1_4), (8, tFP1_8)]
def tFQ1 : Lf → List (List ℕ) := pk [(0, tFQ1_0)]
def tFS2 : Lf → List (List ℕ) := pk [(4, tFS2_4), (8, tFS2_8)]
def tFP2 : Lf → List (List ℕ) := pk [(4, tFP2_4), (8, tFP2_8)]
def tFQ2 : Lf → List (List ℕ) := pk [(0, tFQ2_0)]
def tFS3 : Lf → List (List ℕ) := pk [(1, tFS3_1), (2, tFS3_2), (5, tFS3_5), (6, tFS3_6), (9, tFS3_9), (10, tFS3_10)]
def tFP3 : Lf → List (List ℕ) := pk [(1, tFP3_1), (2, tFP3_2), (5, tFP3_5), (6, tFP3_6), (9, tFP3_9), (10, tFP3_10)]
def tFQ3 : Lf → List (List ℕ) := pk [(1, tFQ3_1), (2, tFQ3_2), (5, tFQ3_5), (6, tFQ3_6), (9, tFQ3_9), (10, tFQ3_10)]
def tFS4 : Lf → List (List ℕ) := pk [(1, tFS4_1), (2, tFS4_2), (5, tFS4_5), (6, tFS4_6), (9, tFS4_9), (10, tFS4_10)]
def tFP4 : Lf → List (List ℕ) := pk [(1, tFP4_1), (2, tFP4_2), (5, tFP4_5), (6, tFP4_6), (9, tFP4_9), (10, tFP4_10)]
def tFQ4 : Lf → List (List ℕ) := pk [(1, tFQ4_1), (2, tFQ4_2), (5, tFQ4_5), (6, tFQ4_6), (9, tFQ4_9), (10, tFQ4_10)]
def tPSx : Lf → List (List ℕ) := pk [(4, tPS_4), (8, tPS_8), (1, tPS_1), (2, tPS_2), (5, tPS_5), (6, tPS_6), (9, tPS_9), (10, tPS_10)]
def tPPx : Lf → List (List ℕ) := pk [(4, tPP_4), (8, tPP_8), (1, tPP_1), (2, tPP_2), (5, tPP_5), (6, tPP_6), (9, tPP_9), (10, tPP_10)]
def tPQx : Lf → List (List ℕ) := pk [(0, tPQ_0), (1, tPQ_1), (2, tPQ_2), (5, tPQ_5), (6, tPQ_6), (9, tPQ_9), (10, tPQ_10)]
/-! ### Round 1 -/
theorem rA_cs : ∀ e : Lf, e ≠ 0 → e ≠ 8 → rA e = 4 ∨ rA e = 2 ∨ rA e = 1 ∨ rA e = 12 ∨ rA e = 10 ∨ rA e = 9 := by decide +kernel
theorem r1_k2O : K2OK 28 (1536 / 1024) (t3 8 uK2O) := k2_of (by norm_num) (by norm_num) uK2O_ok
theorem r1_k2V : K2OK 28 (1382 / 1024) (t3 8 uK2V) := k2_of (by norm_num) (by norm_num) uK2V_ok
theorem r1_kw0 : KWOK 28 (1292 / 1024) 1 (t3 8 uW0) := kw_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) uW0_ok
theorem r1_be0 : KWOK 28 (2640 / 1024) (1058 / 1024) (t3 8 uB0) := kw_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) uB0_ok
theorem r1_be1 : KWOK 28 (3656 / 1024) 1 (t3 8 uB1) := kw_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) uB1_ok
theorem r1_f0 : KWOK 28 (1409 / 1024) (1058 / 1024) (t3 8 uF0) := kw_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) uF0_ok
theorem r1_f1 : KWOK 28 (1409 / 1024) 1 (t3 8 uF1) := kw_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) uF1_ok
theorem r1_KH : KPOK 28 (1229 / 1024) (3994 / 1024) (fun e => t3 8 (uH (rA e))) := kp_of (B := B560) (Y := 1229) (K := 3994) (TT := uH) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun e h0 h8 => by
    rcases rA_cs e h0 h8 with h | h | h | h | h | h <;> rw [h]
    exacts [uH4_ok, uH2_ok, uH1_ok, uH12_ok, uH10_ok, uH9_ok]
theorem r1_KD : KPOK 28 (1229 / 1024) (1229 / 1024) (fun e => t3 8 (uD (rA e))) := kp_of (B := B560) (Y := 1229) (K := 1229) (TT := uD) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun e h0 h8 => by
    rcases rA_cs e h0 h8 with h | h | h | h | h | h <;> rw [h]
    exacts [uD4_ok, uD2_ok, uD1_ok, uD12_ok, uD10_ok, uD9_ok]
theorem r1_TD : TDOK 28 (1229 / 1024) (fun e => t4 8 (uT (rA e))) := td_of (B := B480) (Y := 1229) (TT := uT) (by norm_num) (by norm_num) fun e h0 h8 => by
    rcases rA_cs e h0 h8 with h | h | h | h | h | h <;> rw [h]
    exacts [⟨1, _, _, by decide, B11_eq, C11_eq, uT4_ok⟩, ⟨2, _, _, by decide, B12_eq, C12_eq, uT2_ok⟩, ⟨3, _, _, by decide, B13_eq, C13_eq, uT1_ok⟩, ⟨0, _, _, by decide, B10_eq, C10_eq, uT12_ok⟩, ⟨0, _, _, by decide, B10_eq, C10_eq, uT10_ok⟩, ⟨0, _, _, by decide, B10_eq, C10_eq, uT9_ok⟩]
theorem r1_T8 {z : ℚ} (z0 : 0 ≤ z) (hz : z ≤ 1058 / 1024) : T8OK 28 z (t4 8 uT8) := t8_of B10_eq C10_eq z0 hz uT8_ok
theorem r1_SD : SDOK 28 (1229 / 1024) (fun e => t4 8 (uS (rA e))) := sd_of (B := B560) (Y := 1229) (TT := uS) DL1_eq (by norm_num) (by norm_num) fun e h0 h8 => by
    rcases rA_cs e h0 h8 with h | h | h | h | h | h <;> rw [h]
    exacts [⟨1, by decide, uS4_ok⟩, ⟨2, by decide, uS2_ok⟩, ⟨3, by decide, uS1_ok⟩, ⟨0, by decide, uS12_ok⟩, ⟨0, by decide, uS10_ok⟩, ⟨0, by decide, uS9_ok⟩]
theorem r1_S8 {z : ℚ} (z0 : 0 ≤ z) (hz : z ≤ 1058 / 1024) : S8OK 28 z (t4 8 uS8) := s8_of DL1_eq z0 hz uS8_ok
theorem r1_J : J1OK 28 (1382 / 1024) (jT 8 29 uJ uJb) := j1_of PI_eq (by norm_num) (by norm_num) (fun a ha => by
  interval_cases a
  iterate 5 exact ⟨_, by decide, uJ_ok0⟩
  iterate 2 exact ⟨_, by decide, uJ_ok1⟩
  exact ⟨_, by decide, uJ_ok2⟩) uJb_ok
/-! ### Round 0 -/
theorem rZ_0 : rZ 0 = 0 := by decide +kernel
theorem rZ_H : ∀ e : Lf, e.val % 4 = 0 → e ≠ 0 → rZ e = 4 ∨ rZ e = 8 := by decide +kernel
theorem rZ_D : ∀ e : Lf, e.val % 4 ≠ 0 → rZ e = 1 ∨ rZ e = 2 ∨ rZ e = 5 ∨ rZ e = 6 ∨ rZ e = 9 ∨ rZ e = 10 := by decide +kernel
/-- Equal weights at 0 and `e`'s class: only the last two bits matter. -/
theorem wt_H {e : Lf} (h : e.val % 4 = 0) (τ ν : ℚ) : P512S.wt e τ τ ν = P512S.wt 0 τ τ ν := funext fun d => by
  unfold P512S.wt
  by_cases h0 : d = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, if_neg h0, h]
    by_cases h1 : d = e
    · rw [if_pos h1, if_pos (Or.inl (by rw [h1]; exact h))]
    · rw [if_neg h1]; rfl
theorem wt_0 (τ ν : ℚ) : P512S.wt 0 1 τ ν = P512S.wt 0 1 τ ν := rfl
/-- Weights of the three forms of relation H and the two of relation D. -/
def ixF (f : Fm0) : ℕ := if f.t = 1233 / 1024 ∧ f.v = 1058 / 1024 then 0 else if f.t = 1256 / 1024 ∧ f.v = 1102 / 1024 then 1 else if f.t = 1353 / 1024 ∧ f.v = 1073 / 1024 then 2 else if f.t = 1179 / 1024 ∧ f.v = 1102 / 1024 then 3 else 4
/-- The numbers that the round 1 tables must have. -/
structure W1 (X : R1T) : Prop where
  kO : X.kO = 1382 / 1024
  kM : X.kM = 1434 / 1024
  kU : X.kU = 1229 / 1024
  kb : X.kb = 4
  kh : X.kh = 1229 / 1024
  fH : ∀ f ∈ X.fH, (f.k, f.t, f.v) = (3431 / 1024, 1233 / 1024, 1058 / 1024) ∨ (f.k, f.t, f.v) = (4, 1256 / 1024, 1102 / 1024) ∨ (f.k, f.t, f.v) = (4, 1353 / 1024, 1073 / 1024)
  fD : ∀ f ∈ X.fD, (f.k, f.t, f.v) = (4, 1179 / 1024, 1102 / 1024) ∨ (f.k, f.t, f.v) = (4, 1213 / 1024, 1073 / 1024)
def pF (l : List (Lf → List (List ℕ))) (f : Fm0) (e : Lf) : List (List ℕ) := l.getD (ixF f) (fun _ => []) e
def L0 : R0T where
  K2 := t3 10 tK2
  J := jT 8 1 tJ0 tJ0b
  KU := t3 10 tKU
  FS f e := fun N x z => t4 10 (pF [tFS0, tFS1, tFS2, tFS3, tFS4] f (rZ e)) N 0 x z
  FP f e := t3 10 (pF [tFP0, tFP1, tFP2, tFP3, tFP4] f (rZ e))
  FQ f e := t3 10 (if e.val % 4 = 0 then pF [tFQ0, tFQ1, tFQ2, tFQ3, tFQ4] f 0 else pF [tFQ0, tFQ1, tFQ2, tFQ3, tFQ4] f (rZ e))
  PS e := fun N x z => t4 10 (tPSx (rZ e)) N 0 x z
  PP e := t3 10 (tPPx (rZ e))
  PQ e := t3 10 (if e.val % 4 = 0 then tPQx 0 else tPQx (rZ e))
theorem ixF_ok (f : Fm0) : (f.t = 1233 / 1024 → f.v = 1058 / 1024 → ixF f = 0) ∧ (f.t = 1256 / 1024 → f.v = 1102 / 1024 → ixF f = 1) ∧ (f.t = 1353 / 1024 → f.v = 1073 / 1024 → ixF f = 2) ∧ (f.t = 1179 / 1024 → f.v = 1102 / 1024 → ixF f = 3) ∧ (f.t = 1213 / 1024 → f.v = 1073 / 1024 → ixF f = 4) := by
  unfold ixF
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;> rw [a, b] <;> norm_num
theorem FS0_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : TLOK 28 e (P512S.wt e 1 (1233 / 1024) (1058 / 1024)) (fun N x z => t4 10 (tFS0 (rZ e)) N 0 x z) := by
  rcases rZ_H e h he with c | c
  · exact tl_of (B := B560) (d := 1) (t := 1233) (v := 1058) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS0_4_ok)
  · exact tl_of (B := B560) (d := 0) (t := 1233) (v := 1058) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS0_8_ok)
theorem FP0_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : T1OK 28 (P512S.wt e (3431 / 1024) (1233 / 1024) (1058 / 1024)) (t3 10 (tFP0 (rZ e))) := by
  refine t1_of (B := B560) (k := 3431) (t := 1233) (v := 1058) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_H e h he with c | c <;> rw [c]
  exacts [tFP0_4_ok, tFP0_8_ok]
theorem FQ0_ok (e : Lf) (h : e.val % 4 = 0) : T1OK 28 (P512S.wt e (1233 / 1024) (1233 / 1024) (1058 / 1024)) (t3 10 (tFQ0 0)) := by
  rw [wt_H h]; exact t1_of (B := B560) (k := 1233) (t := 1233) (v := 1058) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tFQ0_0_ok)
theorem FS1_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : TLOK 28 e (P512S.wt e 1 (1256 / 1024) (1102 / 1024)) (fun N x z => t4 10 (tFS1 (rZ e)) N 0 x z) := by
  rcases rZ_H e h he with c | c
  · exact tl_of (B := B560) (d := 1) (t := 1256) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS1_4_ok)
  · exact tl_of (B := B560) (d := 0) (t := 1256) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS1_8_ok)
theorem FP1_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : T1OK 28 (P512S.wt e 4 (1256 / 1024) (1102 / 1024)) (t3 10 (tFP1 (rZ e))) := by
  refine t1_of (B := B560) (k := 4096) (t := 1256) (v := 1102) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_H e h he with c | c <;> rw [c]
  exacts [tFP1_4_ok, tFP1_8_ok]
theorem FQ1_ok (e : Lf) (h : e.val % 4 = 0) : T1OK 28 (P512S.wt e (1256 / 1024) (1256 / 1024) (1102 / 1024)) (t3 10 (tFQ1 0)) := by
  rw [wt_H h]; exact t1_of (B := B560) (k := 1256) (t := 1256) (v := 1102) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tFQ1_0_ok)
theorem FS2_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : TLOK 28 e (P512S.wt e 1 (1353 / 1024) (1073 / 1024)) (fun N x z => t4 10 (tFS2 (rZ e)) N 0 x z) := by
  rcases rZ_H e h he with c | c
  · exact tl_of (B := B560) (d := 1) (t := 1353) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS2_4_ok)
  · exact tl_of (B := B560) (d := 0) (t := 1353) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS2_8_ok)
theorem FP2_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : T1OK 28 (P512S.wt e 4 (1353 / 1024) (1073 / 1024)) (t3 10 (tFP2 (rZ e))) := by
  refine t1_of (B := B560) (k := 4096) (t := 1353) (v := 1073) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_H e h he with c | c <;> rw [c]
  exacts [tFP2_4_ok, tFP2_8_ok]
theorem FQ2_ok (e : Lf) (h : e.val % 4 = 0) : T1OK 28 (P512S.wt e (1353 / 1024) (1353 / 1024) (1073 / 1024)) (t3 10 (tFQ2 0)) := by
  rw [wt_H h]; exact t1_of (B := B560) (k := 1353) (t := 1353) (v := 1073) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tFQ2_0_ok)
theorem FS3_ok (e : Lf) (h : e.val % 4 ≠ 0) : TLOK 28 e (P512S.wt e 1 (1179 / 1024) (1102 / 1024)) (fun N x z => t4 10 (tFS3 (rZ e)) N 0 x z) := by
  rcases rZ_D e h with c | c | c | c | c | c
  · exact tl_of (B := B560) (d := 3) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B03_eq C03_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_1_ok)
  · exact tl_of (B := B560) (d := 2) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B02_eq C02_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_2_ok)
  · exact tl_of (B := B560) (d := 1) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_5_ok)
  · exact tl_of (B := B560) (d := 1) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_6_ok)
  · exact tl_of (B := B560) (d := 0) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_9_ok)
  · exact tl_of (B := B560) (d := 0) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_10_ok)
theorem FP3_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e 4 (1179 / 1024) (1102 / 1024)) (t3 10 (tFP3 (rZ e))) := by
  refine t1_of (B := B560) (k := 4096) (t := 1179) (v := 1102) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tFP3_1_ok, tFP3_2_ok, tFP3_5_ok, tFP3_6_ok, tFP3_9_ok, tFP3_10_ok]
theorem FQ3_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e (1179 / 1024) (1179 / 1024) (1102 / 1024)) (t3 10 (tFQ3 (rZ e))) := by
  refine t1_of (B := B560) (k := 1179) (t := 1179) (v := 1102) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tFQ3_1_ok, tFQ3_2_ok, tFQ3_5_ok, tFQ3_6_ok, tFQ3_9_ok, tFQ3_10_ok]
theorem FS4_ok (e : Lf) (h : e.val % 4 ≠ 0) : TLOK 28 e (P512S.wt e 1 (1213 / 1024) (1073 / 1024)) (fun N x z => t4 10 (tFS4 (rZ e)) N 0 x z) := by
  rcases rZ_D e h with c | c | c | c | c | c
  · exact tl_of (B := B560) (d := 3) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B03_eq C03_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_1_ok)
  · exact tl_of (B := B560) (d := 2) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B02_eq C02_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_2_ok)
  · exact tl_of (B := B560) (d := 1) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_5_ok)
  · exact tl_of (B := B560) (d := 1) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_6_ok)
  · exact tl_of (B := B560) (d := 0) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_9_ok)
  · exact tl_of (B := B560) (d := 0) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_10_ok)
theorem FP4_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e 4 (1213 / 1024) (1073 / 1024)) (t3 10 (tFP4 (rZ e))) := by
  refine t1_of (B := B560) (k := 4096) (t := 1213) (v := 1073) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tFP4_1_ok, tFP4_2_ok, tFP4_5_ok, tFP4_6_ok, tFP4_9_ok, tFP4_10_ok]
theorem FQ4_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e (1213 / 1024) (1213 / 1024) (1073 / 1024)) (t3 10 (tFQ4 (rZ e))) := by
  refine t1_of (B := B560) (k := 1213) (t := 1213) (v := 1073) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tFQ4_1_ok, tFQ4_2_ok, tFQ4_5_ok, tFQ4_6_ok, tFQ4_9_ok, tFQ4_10_ok]
theorem PSH_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : TLOK 28 e (P512S.wt e 1 ((1229 / 1024) ^ 2) 1) (fun N x z => t4 10 (tPSx (rZ e)) N 0 x z) := by
  rcases rZ_H e h he with c | c
  · rw [c]; exact tl_of (B := B560) (d := 1) (t := 1476) (v := 1024) (T := tPS_4) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_4_ok)
  · rw [c]; exact tl_of (B := B560) (d := 0) (t := 1476) (v := 1024) (T := tPS_8) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_8_ok)
theorem PPH_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : T1OK 28 (P512S.wt e 4 ((1229 / 1024) ^ 2) 1) (t3 10 (tPPx (rZ e))) := by
  refine t1_of (B := B560) (k := 4096) (t := 1476) (v := 1024) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_H e h he with c | c <;> rw [c]
  exacts [tPP_4_ok, tPP_8_ok]
theorem PSD_ok (e : Lf) (h : e.val % 4 ≠ 0) : TLOK 28 e (P512S.wt e 1 (1229 / 1024) 1) (fun N x z => t4 10 (tPSx (rZ e)) N 0 x z) := by
  rcases rZ_D e h with c | c | c | c | c | c
  · rw [c]; exact tl_of (B := B560) (d := 3) (t := 1229) (v := 1024) (T := tPS_1) e (by rw [c]; decide) (by rw [c]; decide) B03_eq C03_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_1_ok)
  · rw [c]; exact tl_of (B := B560) (d := 2) (t := 1229) (v := 1024) (T := tPS_2) e (by rw [c]; decide) (by rw [c]; decide) B02_eq C02_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_2_ok)
  · rw [c]; exact tl_of (B := B560) (d := 1) (t := 1229) (v := 1024) (T := tPS_5) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_5_ok)
  · rw [c]; exact tl_of (B := B560) (d := 1) (t := 1229) (v := 1024) (T := tPS_6) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_6_ok)
  · rw [c]; exact tl_of (B := B560) (d := 0) (t := 1229) (v := 1024) (T := tPS_9) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_9_ok)
  · rw [c]; exact tl_of (B := B560) (d := 0) (t := 1229) (v := 1024) (T := tPS_10) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_10_ok)
theorem PPD_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e 4 (1229 / 1024) 1) (t3 10 (tPPx (rZ e))) := by
  refine t1_of (B := B560) (k := 4096) (t := 1229) (v := 1024) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tPP_1_ok, tPP_2_ok, tPP_5_ok, tPP_6_ok, tPP_9_ok, tPP_10_ok]
theorem PQH_ok (e : Lf) (h : e.val % 4 = 0) : T1OK 28 (P512S.wt e ((1229 / 1024) ^ 2) ((1229 / 1024) ^ 2) 1) (t3 10 (tPQx 0)) := by
  rw [wt_H h]; exact t1_of (B := B560) (k := 1476) (t := 1476) (v := 1024) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tPQ_0_ok)
theorem PQD_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e (1229 / 1024) (1229 / 1024) 1) (t3 10 (tPQx (rZ e))) := by
  refine t1_of (B := B560) (k := 1229) (t := 1229) (v := 1024) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tPQ_1_ok, tPQ_2_ok, tPQ_5_ok, tPQ_6_ok, tPQ_9_ok, tPQ_10_ok]
/-- **The local tables of round 0.** -/
theorem L0_ok {X : R1T} (w : W1 X) : R0T.Ok 28 X L0 where
  k2 := by rw [w.kO]; exact t2_of (B := B560) (k := 1024) (t := 1382) (v := 1024) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tK2_ok)
  j := by
    rw [w.kM]
    exact tg_of (B := B560) (B' := B560) (k := 1024) (t := 1434) (v := 1024) PI_eq 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact XX0_eq) rfl (by rw [rZ_0]; exact tJ0_ok) (by rw [rZ_0]; exact tJ0b_ok)
  ku := by rw [w.kU]; exact t1_of (B := B560) (k := 1024) (t := 1229) (v := 1024) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tKU_ok)
  fs e he f hf := by
    obtain ⟨i0, i1, i2, i3, i4⟩ := ixF_ok f
    unfold R1T.fs at hf
    split_ifs at hf with h
    · rcases w.fH f hf with c | c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c2, c3]; simp only [L0, pF, i0 c2 c3]; exact FS0_ok e h he
      · rw [c2, c3]; simp only [L0, pF, i1 c2 c3]; exact FS1_ok e h he
      · rw [c2, c3]; simp only [L0, pF, i2 c2 c3]; exact FS2_ok e h he
    · rcases w.fD f hf with c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c2, c3]; simp only [L0, pF, i3 c2 c3]; exact FS3_ok e h
      · rw [c2, c3]; simp only [L0, pF, i4 c2 c3]; exact FS4_ok e h
  fp e he f hf := by
    obtain ⟨i0, i1, i2, i3, i4⟩ := ixF_ok f
    unfold R1T.fs at hf
    split_ifs at hf with h
    · rcases w.fH f hf with c | c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c1, c2, c3]; simp only [L0, pF, i0 c2 c3]; exact FP0_ok e h he
      · rw [c1, c2, c3]; simp only [L0, pF, i1 c2 c3]; exact FP1_ok e h he
      · rw [c1, c2, c3]; simp only [L0, pF, i2 c2 c3]; exact FP2_ok e h he
    · rcases w.fD f hf with c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c1, c2, c3]; simp only [L0, pF, i3 c2 c3]; exact FP3_ok e h
      · rw [c1, c2, c3]; simp only [L0, pF, i4 c2 c3]; exact FP4_ok e h
  fq e f hf := by
    obtain ⟨i0, i1, i2, i3, i4⟩ := ixF_ok f
    unfold R1T.fs at hf
    split_ifs at hf with h
    · rcases w.fH f hf with c | c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c2, c3]; simp only [L0, if_pos h, pF, i0 c2 c3]; exact FQ0_ok e h
      · rw [c2, c3]; simp only [L0, if_pos h, pF, i1 c2 c3]; exact FQ1_ok e h
      · rw [c2, c3]; simp only [L0, if_pos h, pF, i2 c2 c3]; exact FQ2_ok e h
    · rcases w.fD f hf with c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c2, c3]; simp only [L0, if_neg h, pF, i3 c2 c3]; exact FQ3_ok e h
      · rw [c2, c3]; simp only [L0, if_neg h, pF, i4 c2 c3]; exact FQ4_ok e h
  ps e he := by
    unfold R1T.kk
    rw [w.kh]
    by_cases h : e.val % 4 = 0
    · simp only [L0, if_pos h]; exact PSH_ok e h he
    · simp only [L0, if_neg h]; exact PSD_ok e h
  pp e he := by
    unfold R1T.kk
    rw [w.kb, w.kh]
    by_cases h : e.val % 4 = 0
    · simp only [L0, if_pos h]; exact PPH_ok e h he
    · simp only [L0, if_neg h]; exact PPD_ok e h
  pq e := by
    unfold R1T.kk
    rw [w.kh]
    by_cases h : e.val % 4 = 0
    · simp only [L0, if_pos h]; exact PQH_ok e h
    · simp only [L0, if_neg h]; exact PQD_ok e h
end P512G
