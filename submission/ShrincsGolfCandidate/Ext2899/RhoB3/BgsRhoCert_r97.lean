import ShrincsGolfCandidate.Ext2899.RhoB3.PmfUb320
import ShrincsGolfCandidate.Fable.T1.RhoPqD180_1
import ShrincsGolfCandidate.Fable.T1.RhoPqD180_2
import ShrincsGolfCandidate.Fable.T1.RhoPqD180_3
import ShrincsGolfCandidate.Fable.T1.RhoPqD180_4
import ShrincsGolfCandidate.Fable.T1.RhoPqD180_5
import ShrincsGolfCandidate.Fable.T1.RhoPqD180_6
import ShrincsGolfCandidate.Fable.T1.RhoPqD180_7
import ShrincsGolfCandidate.Fable.T1.RhoPqD180_8
import ShrincsGolfCandidate.Fable.T1.RhoPqD180_9

/-!
# RHO-B3 · `ρ` certificates for `9L5` Butterfly (`K96_v3443` exact-step, `S = 2,883 B`)
-/

namespace ShrincsGolfCandidate.Ext2899.RhoB3

open ShrincsGolfCandidate.Fable.T1
open ShrincsGolfCandidate.Fable.T1.PairDP
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg avg_mono_fn)

def rhoGridB3 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36, 40, 44, 50, 60, 76, 104]

theorem rhoGridB3_asc : ascB 0 rhoGridB3 = true := by decide
theorem rhoGridB3_end : endOf 0 rhoGridB3 = 104 := by decide
theorem rhoGridB3_le : ∀ g ∈ rhoGridB3, g ≤ 104 := by decide
theorem rhoGridB3_pos : ∀ g ∈ rhoGridB3, 1 ≤ g := by decide

def pnD180Tab : List (Nat × Nat) := [
    (1, 2077582),
    (2, 328675845561524883045070238410465),
    (3, 5554626355649206555084392629931221),
    (4, 48141056997529020030527551841630486),
    (5, 290153579189044931587984518024803631),
    (6, 1376417386325757006635914537215105269),
    (7, 5490909883247593186101906831882448778),
    (8, 19184687987537701092882823648575658663),
    (9, 60320109625976300394074624798115989131),
    (10, 173983247635186066383869083707258716453),
    (11, 466938868613963973324990995349800579341),
    (12, 1178807002767651070796788726834888681890),
    (13, 2823418445902919674891310291268818950132),
    (14, 6460423682640840970663678705272010674335),
    (15, 14202862125097915147935642792000929053397),
    (16, 30137524959813101024127329407136118985775),
    (17, 61855969556273510203492359847686969648915),
    (18, 123015435039365505579262414078932392486501),
    (19, 237638698294623060166476925925112063790313),
    (20, 447282544843639987645275655561939364806584),
    (21, 822559792895267944118866203576312890391659),
    (22, 1481389575472604322304237319186278276825628),
    (23, 2617722309044045032840255407762249896926600),
    (24, 4546448266902410481802300086635048132009320),
    (25, 7773287632063698291602089977182060050148919),
    (26, 13103465187078662496299270373017022001678306),
    (27, 21811096756972083441338036652416520662358531),
    (28, 35904702221277023107661646926221907385537312),
    (30, 94726477502132651292641043861432874043536105),
    (32, 244007070352902302672439006592390469206704496),
    (34, 623404124411867741319214189425617540607159176),
    (36, 1607715356405367443530501216177761264065298207),
    (40, 11979167537249719241225092037567127399065868160),
    (44, 140394344928844608202355633043081403407975187480),
    (50, 43905185267093684302194464267880757659933034059098),
    (60, 1905112201364879847396672169599059689177452394317990843),
    (76, 5627655871723055243968778993963243055890845284453814115155411),
    (104, 8410663011337336379032958852425855613546111131125876269002482482663825)
  ]

def pnD180 (q : Nat) : Nat := (pnD180Tab.find? (fun p => p.1 == q)).map (·.2) |>.getD 0

theorem pnD180_eq (g : Nat) (hg : g ∈ rhoGridB3) : pairNum g = pnD180 g := by
  simp only [rhoGridB3, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [pqD180_1]; decide
  · rw [pqD180_2]; decide
  · rw [pqD180_3]; decide
  · rw [pqD180_4]; decide
  · rw [pqD180_5]; decide
  · rw [pqD180_6]; decide
  · rw [pqD180_7]; decide
  · rw [pqD180_8]; decide
  · rw [pqD180_9]; decide
  · rw [pqD180_10]; decide
  · rw [pqD180_11]; decide
  · rw [pqD180_12]; decide
  · rw [pqD180_13]; decide
  · rw [pqD180_14]; decide
  · rw [pqD180_15]; decide
  · rw [pqD180_16]; decide
  · rw [pqD180_17]; decide
  · rw [pqD180_18]; decide
  · rw [pqD180_19]; decide
  · rw [pqD180_20]; decide
  · rw [pqD180_21]; decide
  · rw [pqD180_22]; decide
  · rw [pqD180_23]; decide
  · rw [pqD180_24]; decide
  · rw [pqD180_25]; decide
  · rw [pqD180_26]; decide
  · rw [pqD180_27]; decide
  · rw [pqD180_28]; decide
  · rw [pqD180_30]; decide
  · rw [pqD180_32]; decide
  · rw [pqD180_34]; decide
  · rw [pqD180_36]; decide
  · rw [pqD180_40]; decide
  · rw [pqD180_44]; decide
  · rw [pqD180_50]; decide
  · rw [pqD180_60]; decide
  · rw [pqD180_76]; decide
  · rw [pqD180_104]; decide

theorem rhoCert_cap_pr :
    (gridSumFlat (pmfCapUb320 110580000000) pnD180 0 rhoGridB3 +
        tailUbN 110580000000 N_CAP 105 * SCALE_DP) * 1000000 ≤
      1259407 * 110580000000 * 235578246655532 ^ 2 * SCALE_DP := by
  decide +kernel

theorem rhoCert_e32_pr :
    (gridSumFlat (pmfConvUb320 110580000000 32) pnD180 0 rhoGridB3 +
        tailUbN 110580000000 N_E32 105 * SCALE_DP) * 1000000 ≤
      1282064 * 110580000000 * 235578246655532 ^ 2 * SCALE_DP := by
  decide +kernel

theorem rhoCert_cap_cov :
    (gridSumFlat (pmfCapUb320 112206020190) pnD180 0 rhoGridB3 +
        tailUbN 112206020190 N_CAP 105 * SCALE_DP) * 1000000 ≤
      1086235 * 112206020190 * 235578246655532 ^ 2 * SCALE_DP := by
  decide +kernel

/-! ### 2. From a certificate to `(1/m) · E_{Bin(n, 1/m)}[P] ≤ ρ μ̂²` -/

theorem rho_of_cert_grid {wt : ℕ → ℕ} {tw inst0 n0 rn rd mu : ℕ} (hinst : 2 ≤ inst0) (hrd : 0 < rd)
    (hwt : ∀ j, pmfR (1 / (inst0 : ℝ)) n0 j ≤ (wt j : ℝ) / S320)
    (htw : avg (1 / (inst0 : ℝ)) n0 (fun q => if 105 ≤ q then (1 : ℝ) else 0) ≤ (tw : ℝ) / S320)
    (hcert : (gridSumFlat wt pnD180 0 rhoGridB3 + tw * SCALE_DP) * rd ≤
      rn * inst0 * mu ^ 2 * SCALE_DP)
    (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ g ∈ rhoGridB3, P g ≤ (pairNum g : ℝ) / pairDen g)
    {m n : ℕ} (hm : inst0 ≤ m) (hn : n ≤ n0) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ ((rn : ℝ) / rd) * ((mu : ℝ) / 2 ^ 160) ^ 2 := by
  have hi0 : (0 : ℝ) < inst0 := by exact_mod_cast (show 0 < inst0 by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmi : (inst0 : ℝ) ≤ m := by exact_mod_cast hm
  have hpm1 : 1 / (m : ℝ) ≤ 1 / (inst0 : ℝ) := one_div_le_one_div_of_le hi0 hmi
  have hpi1 : 1 / (inst0 : ℝ) ≤ 1 := by
    rw [div_le_one hi0]; exact_mod_cast (show 1 ≤ inst0 by omega)
  have hPnn : ∀ q, 0 ≤ P q := fun q => by have := hPm (Nat.zero_le q); rwa [hP0] at this
  have h1 : avg (1 / (m : ℝ)) n P ≤ avg (1 / (inst0 : ℝ)) n P :=
    avg_mono_p (by positivity) hpm1 hpi1 n P hPm
  have h2 : avg (1 / (inst0 : ℝ)) n P ≤ avg (1 / (inst0 : ℝ)) n0 P :=
    avg_mono_n (by positivity) hpi1 hPm hn
  have hPub' : ∀ g ∈ rhoGridB3, P g ≤ (pnD180 g : ℝ) / pairDen g := fun g hg => by
    rw [← pnD180_eq g hg]; exact hPub g hg
  have h3 := avg_le_gridCertFlat hinst wt pnD180 tw rhoGridB3 104 rhoGridB3_asc rhoGridB3_end
    hwt htw P hP0 hP1 hPm hPub'
  have h4 := gridCertFlat_le_rho wt pnD180 tw rhoGridB3 hrd hcert
  have hA : avg (1 / (m : ℝ)) n P ≤ ((rn : ℝ) / rd) * inst0 * ((mu : ℝ) / 2 ^ 160) ^ 2 :=
    h1.trans (h2.trans (h3.trans h4))
  have hA0 : 0 ≤ avg (1 / (m : ℝ)) n P :=
    avg_nonneg' (by positivity) ((hpm1).trans hpi1) n hPnn
  calc (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P
      ≤ (1 / (inst0 : ℝ)) * avg (1 / (m : ℝ)) n P := mul_le_mul_of_nonneg_right hpm1 hA0
    _ ≤ (1 / (inst0 : ℝ)) * (((rn : ℝ) / rd) * inst0 * ((mu : ℝ) / 2 ^ 160) ^ 2) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = ((rn : ℝ) / rd) * ((mu : ℝ) / 2 ^ 160) ^ 2 := by field_simp

theorem rho_of_cert {wt : ℕ → ℕ} {tw inst0 n0 rn rd mu : ℕ} (hinst : 2 ≤ inst0) (hrd : 0 < rd)
    (hwt : ∀ j, pmfR (1 / (inst0 : ℝ)) n0 j ≤ (wt j : ℝ) / S320)
    (htw : avg (1 / (inst0 : ℝ)) n0 (fun q => if 105 ≤ q then (1 : ℝ) else 0) ≤ (tw : ℝ) / S320)
    (hcert : (gridSumFlat wt pnD180 0 rhoGridB3 + tw * SCALE_DP) * rd ≤
      rn * inst0 * mu ^ 2 * SCALE_DP)
    (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ q, 1 ≤ q → q ≤ 104 → P q ≤ (pairNum q : ℝ) / pairDen q)
    {m n : ℕ} (hm : inst0 ≤ m) (hn : n ≤ n0) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ ((rn : ℝ) / rd) * ((mu : ℝ) / 2 ^ 160) ^ 2 :=
  rho_of_cert_grid hinst hrd hwt htw hcert P hP0 hP1 hPm
    (fun g hg => hPub g (rhoGridB3_pos g hg) (rhoGridB3_le g hg)) hm hn

/-- Capped load (`N_CAP = 2^40 + 2^31 + 2^20`), `M_PR = 110580000000`: `ρ = 1259407 / 1000000`. -/
theorem rho_D180_r97_2883_cap_pr (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ q, 1 ≤ q → q ≤ 104 → P q ≤ (pairNum q : ℝ) / pairDen q)
    {m n : ℕ} (hm : M_PR ≤ m) (hn : n ≤ N_CAP) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ (1259407 / 1000000) * ((235578246655532 : ℝ) / 2 ^ 160) ^ 2 := by
  have h := rho_of_cert (wt := pmfCapUb320 110580000000) (inst0 := 110580000000) (n0 := N_CAP)
    (tw := tailUbN 110580000000 N_CAP 105) (rn := 1259407) (rd := 1000000) (mu := 235578246655532)
    (by norm_num) (by norm_num) (fun j => pmfCapUb320_le (by norm_num) j)
    (avg_tail_le_tailUbN (by norm_num) _ 105) rhoCert_cap_pr P hP0 hP1 hPm hPub hm hn
  simpa only [Nat.cast_ofNat] using h

/-- Load `N_E32 = 2^40 + 2^32`, `M_PR = 110580000000`: `ρ = 1282064 / 1000000`. -/
theorem rho_D180_r97_2883_e32_pr (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ q, 1 ≤ q → q ≤ 104 → P q ≤ (pairNum q : ℝ) / pairDen q)
    {m n : ℕ} (hm : M_PR ≤ m) (hn : n ≤ N_E32) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ (1282064 / 1000000) * ((235578246655532 : ℝ) / 2 ^ 160) ^ 2 := by
  have h := rho_of_cert (wt := pmfConvUb320 110580000000 32) (inst0 := 110580000000) (n0 := N_E32)
    (tw := tailUbN 110580000000 N_E32 105) (rn := 1282064) (rd := 1000000) (mu := 235578246655532)
    (by norm_num) (by norm_num) (fun j => pmfE32Ub320_le (by norm_num) j)
    (avg_tail_le_tailUbN (by norm_num) _ 105) rhoCert_e32_pr P hP0 hP1 hPm hPub hm hn
  simpa only [Nat.cast_ofNat] using h

/-- Capped load (`N_CAP = 2^40 + 2^31 + 2^20`), `INST_COV = 112206020190`: `ρ = 1086235 / 1000000`. -/
theorem rho_D180_r97_2883_cap_cov (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ q, 1 ≤ q → q ≤ 104 → P q ≤ (pairNum q : ℝ) / pairDen q)
    {m n : ℕ} (hm : INST_COV ≤ m) (hn : n ≤ N_CAP) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ (1086235 / 1000000) * ((235578246655532 : ℝ) / 2 ^ 160) ^ 2 := by
  have h := rho_of_cert (wt := pmfCapUb320 112206020190) (inst0 := 112206020190) (n0 := N_CAP)
    (tw := tailUbN 112206020190 N_CAP 105) (rn := 1086235) (rd := 1000000) (mu := 235578246655532)
    (by norm_num) (by norm_num) (fun j => pmfCapUb320_le (by norm_num) j)
    (avg_tail_le_tailUbN (by norm_num) _ 105) rhoCert_cap_cov P hP0 hP1 hPm hPub hm hn
  simpa only [Nat.cast_ofNat] using h

end ShrincsGolfCandidate.Ext2899.RhoB3
