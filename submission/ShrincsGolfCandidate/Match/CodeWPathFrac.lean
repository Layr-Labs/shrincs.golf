import ShrincsGolfCandidate.Match.CodeWSplitDef
import ShrincsGolfCandidate.Match.CodeWTP
/-!
# Fractional per-score-bin path split (`CodeWPathFrac.lean`)

Extends the single-path certificate engine (`CodeWTP.lean` + `S2795/PathFin.lean`) from a binary
heavy/light threshold `t` to a per-score-bin light weight `wt(H, p) = w(min (scH H p) 50) ∈ [0, 1]`,
without modifying `CodeWBase`, `CodeWTP`, or any of the 93 cached `CodeWP*` files.

* Below `t0`: `wt = 0` (100% heavy, summed by one `fin` call over `[0, t0)`).
* On `s ∈ [t0, 50)`: `wt = b_s / D` (`0 ≤ b_s ≤ D`, one `fin` call per active bin).
* At `s ≥ 50`: `wt = 1` (100% light, summed by one `fin` call over `[50, 51)`).
-/

set_option exponentiation.threshold 100000
set_option maxRecDepth 200000

namespace PWE
open Finset
open P512E (Mo2 fin sumv sumv_eq bN ng16 ng32 c3 dv ls At2w)
open PWS (scQ)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq nth)

/-! ### Kernel evaluator for fractional score-bin weights -/

/-- Light weight numerator at score `s` (out of `D`): `0` below `t0`, `bs.getD (s - t0) D` on `[t0, 50)`, `D` at `50+`. -/
def wVal (D t0 : ℕ) (bs : List ℕ) (s : ℕ) : ℕ :=
  if s < t0 then 0 else if s < 50 then bs.getD (s - t0) D else D

/-- All entries of `bs` are at most `D`. -/
def bsOk (D : ℕ) (bs : List ℕ) : Bool := bs.all (fun x => Nat.ble x D)

theorem nth_eq_getD {α : Type} (d : α) : ∀ (l : List α) (j : ℕ), nth d l j = l.getD j d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => nth_eq_getD d l j

theorem getD_le_of_bsOk {D : ℕ} : ∀ (bs : List ℕ), bsOk D bs = true → ∀ j, bs.getD j D ≤ D
  | [], _, _ => le_rfl
  | a :: l, h, 0 => by
      simp only [bsOk, List.all_cons, Bool.and_eq_true] at h
      exact Nat.le_of_ble_eq_true h.1
  | _ :: l, h, j + 1 => by
      simp only [bsOk, List.all_cons, Bool.and_eq_true] at h
      exact getD_le_of_bsOk l h.2 j

theorem wVal_le {D t0 : ℕ} {bs : List ℕ} (hbs : bsOk D bs = true) (s : ℕ) : wVal D t0 bs s ≤ D := by
  unfold wVal
  split_ifs
  · exact Nat.zero_le _
  · exact getD_le_of_bsOk bs hbs _
  · exact le_rfl

/-- Heavy first-moment weighted sum (scaled by `D`, for `μ.p = 0`, 50 score slots `0..49`). -/
noncomputable def fSumA (W q i n2 n3 D t0 : ℕ) (bs : List ℕ) (R : List (List (List ℕ))) : ℕ :=
  Nat.add
    (cond (Nat.beq t0 0) 0 (Nat.mul D (fin W q i n2 n3 (Nat.sub 50 t0) t0 R)))
    (sumv (Nat.sub 50 t0) fun j =>
      let c := Nat.sub D (nth D bs j)
      cond (Nat.beq c 0) 0 (Nat.mul c (fin W q i n2 n3 (Nat.sub 49 (Nat.add t0 j)) 1 R)))

/-- Light second-moment weighted sum (scaled by `D^2`, for `μ.p = 1`, 51 score slots `0..50`). -/
noncomputable def fSumB (W q i n2 n3 D t0 : ℕ) (bs : List ℕ) (R : List (List (List ℕ))) : ℕ :=
  Nat.add
    (sumv (Nat.sub 50 t0) fun j =>
      let b := nth D bs j
      cond (Nat.beq b 0) 0 (Nat.mul (Nat.mul b b) (fin W q i n2 n3 (Nat.sub 50 (Nat.add t0 j)) 1 R)))
    (Nat.mul (Nat.mul D D) (fin W q i n2 n3 0 1 R))

/-- Kernel comparison of fractional path moments for all three routes (`U = 16, 32, 64`). -/
noncomputable def cmpFrac (μ : Mo2) (q D t0 t0' t0'' : ℕ) (b0 b1 b2 : List ℕ) (h h' h'' : ℕ) (R : List (List (List ℕ))) : ℕ :=
  force (Nat.pow 16 q) fun d => force (Nat.pow 32 q) fun e => cond (Nat.ble μ.p 0)
    (bN (cond (Nat.ble (fSumA μ.W q 0 7 8 D t0 b0 R) (Nat.mul h (Nat.mul D d)))
      (cond (Nat.ble (fSumA μ.W q 0 15 16 D t0' b1 R) (Nat.mul h' (Nat.mul D e)))
        (Nat.ble (fSumA μ.W q 1 15 16 D t0'' b2 R) (Nat.mul h'' (Nat.mul D e))) false) false))
    (bN (cond (Nat.ble (fSumB μ.W q 0 7 8 D t0 b0 R) (Nat.mul h (Nat.mul (Nat.mul D D) d)))
      (cond (Nat.ble (fSumB μ.W q 0 15 16 D t0' b1 R) (Nat.mul h' (Nat.mul (Nat.mul D D) e)))
        (Nat.ble (fSumB μ.W q 1 15 16 D t0'' b2 R) (Nat.mul h'' (Nat.mul (Nat.mul D D) e))) false) false))

/-! ### Fractional model bound -/

/-- Fractional moment bound on the path model: per-bin `MB` certificates whose weighted sum is at most `B`. -/
def MBF (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ)
    (p k ng g D t0 : ℕ) (bs : List ℕ) (B : ℚ) : Prop :=
  ∃ B_lo : ℚ, ∃ B_bin : ℕ → ℚ, ∃ B_hi : ℚ,
    (p = 0 → MB I ls L sc 1 k ng g (fun z => z < t0) B_lo ∧
      (∀ j < 50 - t0, MB I ls L sc 1 k ng g (fun z => z = t0 + j) (B_bin j)) ∧
      B_lo + ∑ j ∈ range (50 - t0), ((D - bs.getD j D : ℕ) : ℚ) / (D : ℚ) * B_bin j ≤ B) ∧
    (p = 1 → (∀ j < 50 - t0, MB I ls L sc 2 k ng g (fun z => z = t0 + j) (B_bin j)) ∧
      MB I ls L sc 2 k ng g (fun z => 50 ≤ z) B_hi ∧
      (∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * B_bin j) + B_hi ≤ B)

/-- **One load, one moment**: fractional bounds for `U = 16, 32, 64`. -/
def LdFrac (μ : Mo2) (q D t0 t0' t0'' : ℕ) (b0 b1 b2 : List ℕ) (h h' h'' : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q →
    MBF I ls μ.L scQ μ.p 12 16 1 D t0 b0 ((h : ℚ) / 2 ^ μ.E) ∧
    MBF I ls μ.L scQ μ.p 12 32 1 D t0' b1 ((h' : ℚ) / 2 ^ μ.E) ∧
    MBF I ls μ.L scQ μ.p 12 32 2 D t0'' b2 ((h'' : ℚ) / 2 ^ μ.E)

private theorem mb_false {I : Type} [Fintype I] [DecidableEq I] {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} {m k ng g : ℕ} :
    MB I ls L sc m k ng g (fun z => z < 0) 0 := by
  intro tw te l0 l π
  simp only [Nat.not_lt_zero, ↓reduceIte, ShrincsGolfCandidate.M167_2832.OccFirewall.umean,
    Finset.sum_const_zero, zero_div, le_rfl]

private theorem cond_beq_zero_mul (c a : ℕ) : cond (Nat.beq c 0) 0 (Nat.mul c a) = c * a := by
  cases c with
  | zero => simp
  | succ n => rfl

private theorem mbf_of_goal0_A {μ : Mo2} {q ng g n2 n3 D t0 h : ℕ} {bs : List ℕ} {R : List (List (List ℕ))}
    (hp0 : μ.p = 0) (hD : 0 < D) (ht : t0 ≤ 50) (hn : P512E.NG ng n2 n3) (hng : 0 < ng) (hg : g = 1 ∨ g = 2)
    (hG : Goal0 μ q R) (hc : fSumA μ.W q (g - 1) n2 n3 D t0 bs R ≤ h * (D * ng ^ q))
    {I : Type} [Fintype I] [DecidableEq I] (hI : Fintype.card I = q) :
    MBF I ls μ.L scQ μ.p 12 ng g D t0 bs ((h : ℚ) / 2 ^ μ.E) := by
  let S : ℚ := (ng : ℚ) ^ q * (2 : ℚ) ^ μ.E
  have hS : 0 < S := by positivity
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  let Blo : ℚ := if t0 = 0 then 0 else (fin μ.W q (g - 1) n2 n3 (50 - t0) t0 R : ℚ) / S
  let Bbin : ℕ → ℚ := fun j => (fin μ.W q (g - 1) n2 n3 (49 - (t0 + j)) 1 R : ℚ) / S
  refine ⟨Blo, Bbin, 0, fun _ => ⟨?_, ?_, ?_⟩, fun h1 => by omega⟩
  · by_cases ht0 : t0 = 0
    · subst ht0; simp only [Blo, if_pos rfl]; exact mb_false
    · simp only [Blo, if_neg ht0]
      have hmb := hG (lo := 50 - t0) (cn := t0) hn hg (by omega) (P := fun z => z < t0) (fun z hz => by omega) hI
      rw [hp0, Nat.zero_add] at hmb
      exact hmb
  · intro j hj
    have hmb := hG (lo := 49 - (t0 + j)) (cn := 1) hn hg (by omega) (P := fun z => z = t0 + j) (fun z hz => by omega) hI
    rw [hp0, Nat.zero_add] at hmb
    exact hmb
  · have hsum_nat : (if t0 = 0 then 0 else D * fin μ.W q (g - 1) n2 n3 (50 - t0) t0 R) +
        ∑ j ∈ range (50 - t0), (D - bs.getD j D) * fin μ.W q (g - 1) n2 n3 (49 - (t0 + j)) 1 R =
        fSumA μ.W q (g - 1) n2 n3 D t0 bs R := by
      unfold fSumA
      rw [sumv_eq, Nat.add_eq]
      congr 1
      · cases t0 with
        | zero => rfl
        | succ m => rfl
      · refine sum_congr rfl fun j _ => ?_
        rw [nth_eq_getD, cond_beq_zero_mul]; rfl
    have hq_le : ((fSumA μ.W q (g - 1) n2 n3 D t0 bs R : ℕ) : ℚ) ≤ (h : ℚ) * ((D : ℚ) * (ng : ℚ) ^ q) := by
      exact_mod_cast hc
    have hmul : (Blo + ∑ j ∈ range (50 - t0), ((D - bs.getD j D : ℕ) : ℚ) / (D : ℚ) * Bbin j) * ((D : ℚ) * S) =
        ((fSumA μ.W q (g - 1) n2 n3 D t0 bs R : ℕ) : ℚ) := by
      rw [← hsum_nat, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul]
      congr 1
      · by_cases ht0 : t0 = 0
        · simp [Blo, ht0]
        · simp only [Blo, if_neg ht0, Nat.cast_mul]; field_simp [hS.ne']
      · refine sum_congr rfl fun j _ => ?_
        simp only [Bbin, Nat.cast_mul]
        field_simp [hDq.ne', hS.ne']
    have hDS : 0 < (D : ℚ) * S := mul_pos hDq hS
    refine le_of_mul_le_mul_right ?_ hDS
    rw [hmul]
    calc ((fSumA μ.W q (g - 1) n2 n3 D t0 bs R : ℕ) : ℚ)
        ≤ (h : ℚ) * ((D : ℚ) * (ng : ℚ) ^ q) := hq_le
      _ = (h : ℚ) / (2 : ℚ) ^ μ.E * ((D : ℚ) * S) := by simp only [S]; field_simp

private theorem mbf_of_goal0_B {μ : Mo2} {q ng g n2 n3 D t0 h : ℕ} {bs : List ℕ} {R : List (List (List ℕ))}
    (hp1 : μ.p = 1) (hD : 0 < D) (ht : t0 ≤ 50) (hn : P512E.NG ng n2 n3) (hng : 0 < ng) (hg : g = 1 ∨ g = 2)
    (hG : Goal0 μ q R) (hc : fSumB μ.W q (g - 1) n2 n3 D t0 bs R ≤ h * (D * D * ng ^ q))
    {I : Type} [Fintype I] [DecidableEq I] (hI : Fintype.card I = q) :
    MBF I ls μ.L scQ μ.p 12 ng g D t0 bs ((h : ℚ) / 2 ^ μ.E) := by
  let S : ℚ := (ng : ℚ) ^ q * (2 : ℚ) ^ μ.E
  have hS : 0 < S := by positivity
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  let Bbin : ℕ → ℚ := fun j => (fin μ.W q (g - 1) n2 n3 (50 - (t0 + j)) 1 R : ℚ) / S
  let Bhi : ℚ := (fin μ.W q (g - 1) n2 n3 0 1 R : ℚ) / S
  refine ⟨0, Bbin, Bhi, fun h0 => by omega, fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro j hj
    have hmb := hG (lo := 50 - (t0 + j)) (cn := 1) hn hg (by omega) (P := fun z => z = t0 + j) (fun z hz => by omega) hI
    rw [hp1, show (1 : ℕ) + 1 = 2 from rfl] at hmb
    exact hmb
  · have hmb := hG (lo := 0) (cn := 1) hn hg (by omega) (P := fun z => 50 ≤ z) (fun z hz => by omega) hI
    rw [hp1, show (1 : ℕ) + 1 = 2 from rfl] at hmb
    exact hmb
  · have hsum_nat : (∑ j ∈ range (50 - t0), bs.getD j D * bs.getD j D * fin μ.W q (g - 1) n2 n3 (50 - (t0 + j)) 1 R) +
        D * D * fin μ.W q (g - 1) n2 n3 0 1 R = fSumB μ.W q (g - 1) n2 n3 D t0 bs R := by
      unfold fSumB
      rw [sumv_eq, Nat.add_eq]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [nth_eq_getD]
      cases hb : bs.getD j D with
      | zero => simp
      | succ m => rfl
    have hq_le : ((fSumB μ.W q (g - 1) n2 n3 D t0 bs R : ℕ) : ℚ) ≤ (h : ℚ) * ((D : ℚ) * (D : ℚ) * (ng : ℚ) ^ q) := by
      exact_mod_cast hc
    have hmul : ((∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * Bbin j) + Bhi) * ((D : ℚ) ^ 2 * S) =
        ((fSumB μ.W q (g - 1) n2 n3 D t0 bs R : ℕ) : ℚ) := by
      rw [← hsum_nat, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        simp only [Bbin, Nat.cast_mul, sq]
        field_simp [hDq.ne', hS.ne']
      · simp only [Bhi, Nat.cast_mul, sq]
        field_simp [hS.ne']
    have hD2S : 0 < (D : ℚ) ^ 2 * S := mul_pos (sq_pos_of_pos hDq) hS
    refine le_of_mul_le_mul_right ?_ hD2S
    rw [hmul]
    calc ((fSumB μ.W q (g - 1) n2 n3 D t0 bs R : ℕ) : ℚ)
        ≤ (h : ℚ) * ((D : ℚ) * (D : ℚ) * (ng : ℚ) ^ q) := hq_le
      _ = (h : ℚ) / (2 : ℚ) ^ μ.E * ((D : ℚ) ^ 2 * S) := by simp only [S, sq]; field_simp

/-- From the table after round 1 (`NA*` / `NB*` from cached `CodeWP*` files!). -/
theorem ld1Frac {μ : Mo2} (H : MOK μ) {q D t0 t0' t0'' h h' h'' : ℕ} {b0 b1 b2 : List ℕ}
    (hq : q ≤ 28) (hD : 0 < D) (ht : t0 ≤ 50 ∧ t0' ≤ 50 ∧ t0'' ≤ 50)
    {V P N : List (List (List ℕ))} (hV : At1 μ q V)
    (hO : P512E.O0 (μ.p + 1) μ.W 0 = P ∧ P512E.O0 (μ.p + 1) μ.W 1 = N)
    (c : P512E.run0 μ.p μ.W μ.Pw 50 q P N V (cmpFrac μ q D t0 t0' t0'' b0 b1 b2 h h' h'') = 1) :
    LdFrac μ q D t0 t0' t0'' b0 b1 b2 h h' h'' := by
  obtain ⟨R, hG, hR⟩ := r0_ok H hq hV hO
  rw [hR] at c
  unfold cmpFrac at c
  rw [force_eq, force_eq] at c
  intro I _ _ hI
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp H.hp with h0 | h1
  · rw [show Nat.ble μ.p 0 = true by rw [h0]; rfl, cond_true] at c
    obtain ⟨c1, c2, c3⟩ := c3 c
    exact ⟨mbf_of_goal0_A h0 hD ht.1 ng16 (by decide) (Or.inl rfl) hG (Nat.le_of_ble_eq_true c1) hI,
      mbf_of_goal0_A h0 hD ht.2.1 ng32 (by decide) (Or.inl rfl) hG (Nat.le_of_ble_eq_true c2) hI,
      mbf_of_goal0_A h0 hD ht.2.2 ng32 (by decide) (Or.inr rfl) hG (Nat.le_of_ble_eq_true c3) hI⟩
  · rw [show Nat.ble μ.p 0 = false by rw [h1]; rfl, cond_false] at c
    obtain ⟨c1, c2, c3⟩ := c3 c
    exact ⟨mbf_of_goal0_B h1 hD ht.1 ng16 (by decide) (Or.inl rfl) hG (Nat.le_of_ble_eq_true c1) hI,
      mbf_of_goal0_B h1 hD ht.2.1 ng32 (by decide) (Or.inl rfl) hG (Nat.le_of_ble_eq_true c2) hI,
      mbf_of_goal0_B h1 hD ht.2.2 ng32 (by decide) (Or.inr rfl) hG (Nat.le_of_ble_eq_true c3) hI⟩

/-- From the table after the middle rounds (`MA*` / `MB*`). -/
theorem ld2Frac {μ : Mo2} (H : MOK μ) {q D t0 t0' t0'' h h' h'' : ℕ} {b0 b1 b2 : List ℕ}
    (hq : q ≤ 28) (hD : 0 < D) (ht : t0 ≤ 50 ∧ t0' ≤ 50 ∧ t0'' ≤ 50)
    {V P N P' N' : List (List (List ℕ))} (hV : At2w μ q V)
    (hO' : P512E.O1 (μ.p + 1) μ.W 0 = P' ∧ P512E.O1 (μ.p + 1) μ.W 1 = N')
    (hO : P512E.O0 (μ.p + 1) μ.W 0 = P ∧ P512E.O0 (μ.p + 1) μ.W 1 = N)
    (c : P512E.run1 μ.p μ.W μ.Pw 50 q P' N' V (fun V => P512E.run0 μ.p μ.W μ.Pw 50 q P N V (cmpFrac μ q D t0 t0' t0'' b0 b1 b2 h h' h'')) = 1) :
    LdFrac μ q D t0 t0' t0'' b0 b1 b2 h h' h'' := by
  obtain ⟨V', a, b⟩ := r1_ok H hq hV
  rw [hO'.1, hO'.2] at b
  rw [b] at c
  exact ld1Frac H hq hD ht a hO c

/-- In one piece (for small loads `q ≤ 16`). -/
theorem ld0Frac {μ : Mo2} (H : MOK μ) {q D t0 t0' t0'' h h' h'' : ℕ} {b0 b1 b2 : List ℕ}
    (hq : q ≤ 28) (hD : 0 < D) (ht : t0 ≤ 50 ∧ t0' ≤ 50 ∧ t0'' ≤ 50)
    {P N P' N' : List (List (List ℕ))}
    (hO' : P512E.O1 (μ.p + 1) μ.W 0 = P' ∧ P512E.O1 (μ.p + 1) μ.W 1 = N')
    (hO : P512E.O0 (μ.p + 1) μ.W 0 = P ∧ P512E.O0 (μ.p + 1) μ.W 1 = N)
    (c : P512E.midW μ q 12 (P512.init q μ.T) (fun V => P512E.run1 μ.p μ.W μ.Pw 50 q P' N' V fun V => P512E.run0 μ.p μ.W μ.Pw 50 q P N V (cmpFrac μ q D t0 t0' t0'' b0 b1 b2 h h' h'')) = 1) :
    LdFrac μ q D t0 t0' t0'' b0 b1 b2 h h' h'' := by
  obtain ⟨V, a, b⟩ := midW_ok H hq (j := 0) (n := 12) rfl (at2_0 H)
  rw [b] at c
  exact ld2Frac H hq hD ht a hO' hO c

end PWE

/-! ### From fractional model bounds to `PathLeFrac` and `SplitLe` -/

namespace PWF
attribute [local instance 10] Classical.propDecidable
open Finset
open ShrincsGolfCandidate.CodeW (Choice Pth pathCov PairLe SplitLe SplitLe.of_wt_pair)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_add umean_sum umean_mul_left)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open PWE (wVal bsOk wVal_le getD_le_of_bsOk MBF LdFrac mA mB)
open P512E (ls)
open PWS (scQ)

/-- Rational light-weight lookup table `Fin 51 → ℚ` from integer light weights `bs` over denominator `D`. -/
def mkTab (D t0 : ℕ) (bs : List ℕ) (s : Fin 51) : ℚ :=
  (wVal D t0 bs s.val : ℚ) / (D : ℚ)

theorem mkTab_bounds {D t0 : ℕ} {bs : List ℕ} (hD : 0 < D) (hbs : bsOk D bs = true) (s : Fin 51) :
    0 ≤ mkTab D t0 bs s ∧ mkTab D t0 bs s ≤ 1 := by
  unfold mkTab
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  refine ⟨div_nonneg (Nat.cast_nonneg _) hDq.le, (div_le_one hDq).mpr ?_⟩
  exact_mod_cast wVal_le hbs s.val

/-- Clamped path score in `Fin 51` (`min (scH h 12 H p) 50`). -/
noncomputable def scFin {U m ng g q : ℕ} [NeZero U] (h : Cs U m ng g) (H : Fin q → Choice) (p : Pth U) : Fin 51 :=
  ⟨min (scH h 12 H p) 50, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Per-score-bin light weight `wt(H, p) = w(min (scH h 12 H p) 50) ∈ [0, 1]`. -/
noncomputable def wt_of_tab {U m ng g q : ℕ} [NeZero U] (h : Cs U m ng g) (w : Fin 51 → ℚ) (H : Fin q → Choice) (p : Pth U) : ℚ :=
  w (scFin h H p)

theorem wt_bounds {U m ng g q : ℕ} [NeZero U] (h : Cs U m ng g) {w : Fin 51 → ℚ}
    (hw : ∀ s : Fin 51, 0 ≤ w s ∧ w s ≤ 1) (H : Fin q → Choice) (p : Pth U) :
    0 ≤ wt_of_tab h w H p ∧ wt_of_tab h w H p ≤ 1 :=
  hw (scFin h H p)

theorem wt_of_tab_mkTab_zero {U m ng g q : ℕ} [NeZero U] (h : Cs U m ng g) {D t0 : ℕ} {bs : List ℕ}
    {H : Fin q → Choice} {p : Pth U} (hlt : scH h 12 H p < t0) :
    wt_of_tab h (mkTab D t0 bs) H p = 0 := by
  unfold wt_of_tab mkTab scFin wVal
  have : min (scH h 12 H p) 50 < t0 := lt_of_le_of_lt (Nat.min_le_left _ _) hlt
  simp [this]

theorem wt_of_tab_mkTab_one {U m ng g q : ℕ} [NeZero U] (h : Cs U m ng g) {D t0 : ℕ} {bs : List ℕ}
    (hD : 0 < D) (ht : t0 ≤ 50) {H : Fin q → Choice} {p : Pth U} (hge : 50 ≤ scH h 12 H p) :
    wt_of_tab h (mkTab D t0 bs) H p = 1 := by
  unfold wt_of_tab mkTab scFin wVal
  have hm : min (scH h 12 H p) 50 = 50 := Nat.min_eq_right hge
  simp only [hm, show ¬ (50 < t0) by omega, ↓reduceIte, lt_irrefl]
  exact div_self (by exact_mod_cast hD.ne')

/-- Fractional path bound using exact light-weight function `wt_of_tab h w`, matching the first two conjuncts of `SplitLe`. -/
def PathLeFrac {U m ng g : ℕ} [NeZero U] (h : Cs U m ng g) (w : Fin 51 → ℚ) (q : ℕ) (a b : ℚ) : Prop :=
  (∀ s : Fin 51, 0 ≤ w s ∧ w s ≤ 1) ∧
  umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (1 - wt_of_tab h w H p) * pathCov U (Set.range H) p) ≤ a ∧
  umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (wt_of_tab h w H p * pathCov U (Set.range H) p) ^ 2) ≤ b

theorem PathLeFrac.to_split_of_pair {U m ng g q : ℕ} [NeZero U] {h : Cs U m ng g} {w : Fin 51 → ℚ} {a b c : ℚ}
    (hp : PathLeFrac h w q a b) (hpair : PairLe U q c) : SplitLe U q a b c :=
  SplitLe.of_wt_pair (wt_of_tab h w) (wt_bounds h hp.1) hp.2.1 hp.2.2 hpair

theorem PathLeFrac.to_split {U m ng g q : ℕ} [NeZero U] {h : Cs U m ng g} {w : Fin 51 → ℚ} {a b c : ℚ}
    (hp : PathLeFrac h w q a b)
    (hpair : umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p then 0 else (wt_of_tab h w H p * pathCov U (Set.range H) p) * (wt_of_tab h w H p' * pathCov U (Set.range H) p')) ≤ c) :
    SplitLe U q a b c :=
  ⟨wt_of_tab h w, wt_bounds h hp.1, hp.2.1, hp.2.2, hpair⟩

private theorem decomp_H {D t0 : ℕ} {bs : List ℕ} (hD : 0 < D) (ht : t0 ≤ 50) (hbs : bsOk D bs = true) (z : ℕ) (x : ℚ) :
    (1 - (wVal D t0 bs (min z 50) : ℚ) / (D : ℚ)) * x =
      (if z < t0 then x else 0) +
      ∑ j ∈ range (50 - t0), ((D - bs.getD j D : ℕ) : ℚ) / (D : ℚ) * (if z = t0 + j then x else 0) := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  by_cases hlt : z < t0
  · have hm : min z 50 = z := Nat.min_eq_left (by omega)
    have hsum : ∑ j ∈ range (50 - t0), ((D - bs.getD j D : ℕ) : ℚ) / (D : ℚ) * (if z = t0 + j then x else 0) = 0 :=
      sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]
    rw [hm, wVal, if_pos hlt, if_pos hlt, hsum]; simp
  · by_cases h50 : z < 50
    · have hm : min z 50 = z := Nat.min_eq_left (by omega)
      have hmem : z - t0 ∈ range (50 - t0) := mem_range.mpr (by omega)
      have hsum : ∑ j ∈ range (50 - t0), ((D - bs.getD j D : ℕ) : ℚ) / (D : ℚ) * (if z = t0 + j then x else 0) =
          ((D - bs.getD (z - t0) D : ℕ) : ℚ) / (D : ℚ) * x := by
        rw [Finset.sum_eq_single (z - t0)]
        · rw [if_pos (by omega)]
        · intro j _ hne; rw [if_neg (by omega), mul_zero]
        · intro habs; exact absurd hmem habs
      have hle : bs.getD (z - t0) D ≤ D := getD_le_of_bsOk bs hbs (z - t0)
      rw [hm, wVal, if_neg hlt, if_pos h50, if_neg hlt, zero_add, hsum, Nat.cast_sub hle]
      field_simp [hDq.ne']
    · have hm : min z 50 = 50 := Nat.min_eq_right (by omega)
      have hsum : ∑ j ∈ range (50 - t0), ((D - bs.getD j D : ℕ) : ℚ) / (D : ℚ) * (if z = t0 + j then x else 0) = 0 :=
        sum_eq_zero fun j hj => by rw [mem_range] at hj; rw [if_neg (by omega), mul_zero]
      rw [hm, wVal, if_neg (by omega), if_neg (by omega), if_neg hlt, hsum, div_self hDq.ne']; ring

private theorem decomp_L {D t0 : ℕ} {bs : List ℕ} (hD : 0 < D) (ht : t0 ≤ 50) (z : ℕ) (x : ℚ) :
    ((wVal D t0 bs (min z 50) : ℚ) / (D : ℚ) * x) ^ 2 =
      (∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * (if z = t0 + j then x ^ 2 else 0)) +
      (if 50 ≤ z then x ^ 2 else 0) := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  by_cases hlt : z < t0
  · have hm : min z 50 = z := Nat.min_eq_left (by omega)
    have hsum : ∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * (if z = t0 + j then x ^ 2 else 0) = 0 :=
      sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]
    rw [hm, wVal, if_pos hlt, if_neg (by omega), hsum]; simp
  · by_cases h50 : z < 50
    · have hm : min z 50 = z := Nat.min_eq_left (by omega)
      have hmem : z - t0 ∈ range (50 - t0) := mem_range.mpr (by omega)
      have hsum : ∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * (if z = t0 + j then x ^ 2 else 0) =
          ((bs.getD (z - t0) D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * x ^ 2 := by
        rw [Finset.sum_eq_single (z - t0)]
        · rw [if_pos (by omega)]
        · intro j _ hne; rw [if_neg (by omega), mul_zero]
        · intro habs; exact absurd hmem habs
      rw [hm, wVal, if_neg hlt, if_pos h50, if_neg (by omega), add_zero, hsum]
      ring
    · have hm : min z 50 = 50 := Nat.min_eq_right (by omega)
      have hsum : ∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * (if z = t0 + j then x ^ 2 else 0) = 0 :=
        sum_eq_zero fun j hj => by rw [mem_range] at hj; rw [if_neg (by omega), mul_zero]
      rw [hm, wVal, if_neg (by omega), if_neg (by omega), if_pos (by omega), hsum, zero_add, div_self hDq.ne', one_mul]

/-- **One load, one route**: both fractional moments in the form of `PathLeFrac`. -/
theorem pathFrac_of {U m ng g q D t0 : ℕ} [NeZero U] (h : Cs U m ng g) {bs : List ℕ} {a b : ℚ}
    (hD : 0 < D) (ht : t0 ≤ 50) (hbs : bsOk D bs = true)
    (hA : MBF (Fin q) ls PWL.r1 scQ 0 12 ng g D t0 bs a)
    (hB : MBF (Fin q) ls PWL.r2 scQ 1 12 ng g D t0 bs b) :
    PathLeFrac h (mkTab D t0 bs) q a b := by
  have ne : Nonempty (Pth U) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne U)⟩, fun _ => ⟨0, by positivity⟩)⟩
  obtain ⟨Blo, BbinA, _, hA', _⟩ := hA
  obtain ⟨hAlo, hAbin, hAsum⟩ := hA' rfl
  obtain ⟨_, BbinB, Bhi, _, hB'⟩ := hB
  obtain ⟨hBbin, hBhi, hBsum⟩ := hB' rfl
  refine ⟨mkTab_bounds hD hbs, ?_, ?_⟩
  · refine (umean_comm _).le.trans (le_trans (umean_mono (g := fun _ => a) fun p => ?_) (umean_const _ a).le)
    have heq : umean (Fin q → Choice) (fun H => (1 - wt_of_tab h (mkTab D t0 bs) H p) * pathCov U (Set.range H) p) =
        umean (Fin q → Choice) (fun H => if scH h 12 H p < t0 then pathCov U (Set.range H) p ^ 1 else 0) +
        ∑ j ∈ range (50 - t0), ((D - bs.getD j D : ℕ) : ℚ) / (D : ℚ) *
          umean (Fin q → Choice) (fun H => if scH h 12 H p = t0 + j then pathCov U (Set.range H) p ^ 1 else 0) := by
      have hpt : ∀ H : Fin q → Choice,
          (1 - wt_of_tab h (mkTab D t0 bs) H p) * pathCov U (Set.range H) p =
          (if scH h 12 H p < t0 then pathCov U (Set.range H) p ^ 1 else 0) +
          ∑ j ∈ range (50 - t0), ((D - bs.getD j D : ℕ) : ℚ) / (D : ℚ) *
            (if scH h 12 H p = t0 + j then pathCov U (Set.range H) p ^ 1 else 0) := fun H => by
        simp only [pow_one, wt_of_tab, mkTab, scFin]
        exact decomp_H hD ht hbs (scH h 12 H p) (pathCov U (Set.range H) p)
      rw [umean_congr hpt, umean_add, umean_sum]
      congr 1
      refine sum_congr rfl fun j _ => umean_mul_left _ _
    rw [heq]
    refine le_trans (add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)) hAsum
    · refine le_trans (le_of_eq (umean_congr fun H => by by_cases hc : scH h 12 H p < t0 <;> simp [hc]))
        (mom_real h (k := 12) rfl (fun p t => by simp only [pow_one]; exact (PWL.r1_eq p t).symm) hAlo p)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (le_of_eq (umean_congr fun H => by by_cases hc : scH h 12 H p = t0 + j <;> simp [hc]))
        (mom_real h (k := 12) rfl (fun p t => by simp only [pow_one]; exact (PWL.r1_eq p t).symm) (hAbin j (mem_range.mp hj)) p)
  · refine (umean_comm _).le.trans (le_trans (umean_mono (g := fun _ => b) fun p => ?_) (umean_const _ b).le)
    have heq : umean (Fin q → Choice) (fun H => (wt_of_tab h (mkTab D t0 bs) H p * pathCov U (Set.range H) p) ^ 2) =
        (∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) *
          umean (Fin q → Choice) (fun H => if scH h 12 H p = t0 + j then pathCov U (Set.range H) p ^ 2 else 0)) +
        umean (Fin q → Choice) (fun H => if 50 ≤ scH h 12 H p then pathCov U (Set.range H) p ^ 2 else 0) := by
      have hpt : ∀ H : Fin q → Choice,
          (wt_of_tab h (mkTab D t0 bs) H p * pathCov U (Set.range H) p) ^ 2 =
          (∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) *
            (if scH h 12 H p = t0 + j then pathCov U (Set.range H) p ^ 2 else 0)) +
          (if 50 ≤ scH h 12 H p then pathCov U (Set.range H) p ^ 2 else 0) := fun H => by
        simp only [wt_of_tab, mkTab, scFin]
        exact decomp_L hD ht (scH h 12 H p) (pathCov U (Set.range H) p)
      rw [umean_congr hpt, umean_add, umean_sum]
      congr 1
      refine sum_congr rfl fun j _ => umean_mul_left _ _
    rw [heq]
    refine le_trans (add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_) hBsum
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (le_of_eq (umean_congr fun H => by by_cases hc : scH h 12 H p = t0 + j <;> simp [hc]))
        (mom_real h (k := 12) rfl (fun p t => by simp only [sq]; exact PWL.lastP_same p t) (hBbin j (mem_range.mp hj)) p)
    · refine le_trans (le_of_eq (umean_congr fun H => by by_cases hc : 50 ≤ scH h 12 H p <;> simp [hc]))
        (mom_real h (k := 12) rfl (fun p t => by simp only [sq]; exact PWL.lastP_same p t) hBhi p)

/-- **One load, all three routes**: from the fractional kernel certificates `LdFrac mA` and `LdFrac mB`. -/
theorem pathFrac3 {q D t0 t0' t0'' a a' a'' b b' b'' : ℕ} {b0 b1 b2 : List ℕ}
    (hD : 0 < D) (ht : t0 ≤ 50 ∧ t0' ≤ 50 ∧ t0'' ≤ 50)
    (hb : bsOk D b0 = true ∧ bsOk D b1 = true ∧ bsOk D b2 = true)
    (A : LdFrac mA q D t0 t0' t0'' b0 b1 b2 a a' a'')
    (B : LdFrac mB q D t0 t0' t0'' b0 b1 b2 b b' b'') :
    PathLeFrac c16 (mkTab D t0 b0) q ((a : ℚ) / 2 ^ 140) ((b : ℚ) / 2 ^ 165) ∧
    PathLeFrac c32 (mkTab D t0' b1) q ((a' : ℚ) / 2 ^ 140) ((b' : ℚ) / 2 ^ 165) ∧
    PathLeFrac c64 (mkTab D t0'' b2) q ((a'' : ℚ) / 2 ^ 140) ((b'' : ℚ) / 2 ^ 165) := by
  obtain ⟨a1, a2, a3⟩ := A (I := Fin q) (Fintype.card_fin q)
  obtain ⟨b1', b2', b3'⟩ := B (I := Fin q) (Fintype.card_fin q)
  exact ⟨pathFrac_of c16 hD ht.1 hb.1 a1 b1',
    pathFrac_of c32 hD ht.2.1 hb.2.1 a2 b2',
    pathFrac_of c64 hD ht.2.2 hb.2.2 a3 b3'⟩

end PWF
