import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTXC1_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTXC2_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTXC3_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTFlat2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.OccCap2899

/-!
# EXT-16 · `GTOccCert2899`: first moment of the guard-top excess at EXT-10's capped load (`9L5`, `2,883 B`)

* `XCs` : the literal table `XCv 1..100` (`GTXC*_2899`), nondecreasing, `XCs 100 ≤ 2^160`.
* `fmCertX` : one `decide +kernel` check, at EXT-12's weights (`pmfCapUb320 M_PR`, `N_CAP = 2^40+2^31+2^20`,
  `M_PR = 110580000000`):
  `Σ_{q=1}^{100} pmf(q) XCs(q) + tail(101) 2^160 ≤ μ_X · 2^320`, `μ_X = 16484402343106`.
* **`occExcess_cap_pr`** : `E_{Bin(n, 1/m)}[(exactExcess q).toReal] ≤ μ_X / 2^160` for every `m ≥ M_PR`, `n ≤ N_CAP`
  (through the monotone envelope `PX`; `fm_of_certX` is EXT-12's `fm_of_cert` with the table as a parameter).

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg avg_mono_fn)
open ShrincsGolfCandidate.Bgs4.Ext2899.Ext12 (fmSum fmGrid avg_le_fmCert pmfCapUb320 pmfCapUb320_le N_CAP M_PR)
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (ratToENNReal sampleVec sampleBgsBody)
open scoped ENNReal BigOperators

/-- `XCv q` for `q = 0..100` (`XCv 0 = 0`). -/
def XCsList : List Nat := [0, 75, 33440370, 364154611, 2165605386, 9365163541, 32957897203, 100102078426, 271867752717, 675836281348, 1563119205026, 3404127974722, 7044016976659, 13947677192551, 26576131869227, 48951971949941, 87492020764717, 152211871485824, 258440644579522, 429226853406944, 698669504218474, 1116474660197435, 1754119183423253, 2713103139382375, 4135893749002091, 6220310635064332, 9238278810796856, 13560087383943880, 19685543962119794, 28283713660582200, 40243284686184660, 56736017889724598, 79296224673263805, 109919786602459940, 151186892701007697, 206413439848464540, 279836932757127962, 376843749308162853, 504245823306807392, 670616161055190255, 886694174297115954, 1165873606856143568, 1524787885911432204, 1984010075506050875, 2568887288198268961, 3310532464469987802, 4246999908101993909, 5424674925286944869, 6899912419307313335, 8740964413133242271, 11030242290822494281, 13866966157436859853, 17370261220762725572, 21682769614492517706, 26974855744988693524, 33449494202630901269, 41347941703296117427, 50956308606006790829, 62613161502702142432, 76718306434550221808, 93742922723464810328, 114241240515570225633, 138863981246937739126, 168373809729238280213, 203663079821899709005, 245774193158638580769, 295922932626696139741, 355525179803090826357, 426227478933005282564, 509941969946816336388, 608886280170014462409, 725629039563662112188, 863141768388525319542, 1024857980030611067941, 1214740446350657411307, 1437357689393709134434, 1697970892766550206838, 2002632569693609636291, 2358298484016030068943, 2772954496613592525817, 3255760204407131654050, 3817211453836659617457, 4469324047201208436252, 5225841220282727439147, 6102467755150955076120, 7117133904953484333082, 8290292649932516409509, 9645254178077859557505, 11208561892029400647988, 13010414688490546601770, 15085140740020027227412, 17471728534249616723416, 20214421495049353924806, 23363383126751318733991, 26975440289170413767117, 31114912930847886657743, 35854539383810512480068, 41276507158401846030194, 47473600074712875360796, 54550473531221889705481, 62625070744942866901069]

def XCs (q : Nat) : Nat := XCsList.getD q 0

theorem XCv_eq_XCs (q : Nat) (h1 : 1 ≤ q) (h100 : q ≤ 100) : XCv q = XCs q := by
  interval_cases q
  · rw [XCv_1]; rfl
  · rw [XCv_2]; rfl
  · rw [XCv_3]; rfl
  · rw [XCv_4]; rfl
  · rw [XCv_5]; rfl
  · rw [XCv_6]; rfl
  · rw [XCv_7]; rfl
  · rw [XCv_8]; rfl
  · rw [XCv_9]; rfl
  · rw [XCv_10]; rfl
  · rw [XCv_11]; rfl
  · rw [XCv_12]; rfl
  · rw [XCv_13]; rfl
  · rw [XCv_14]; rfl
  · rw [XCv_15]; rfl
  · rw [XCv_16]; rfl
  · rw [XCv_17]; rfl
  · rw [XCv_18]; rfl
  · rw [XCv_19]; rfl
  · rw [XCv_20]; rfl
  · rw [XCv_21]; rfl
  · rw [XCv_22]; rfl
  · rw [XCv_23]; rfl
  · rw [XCv_24]; rfl
  · rw [XCv_25]; rfl
  · rw [XCv_26]; rfl
  · rw [XCv_27]; rfl
  · rw [XCv_28]; rfl
  · rw [XCv_29]; rfl
  · rw [XCv_30]; rfl
  · rw [XCv_31]; rfl
  · rw [XCv_32]; rfl
  · rw [XCv_33]; rfl
  · rw [XCv_34]; rfl
  · rw [XCv_35]; rfl
  · rw [XCv_36]; rfl
  · rw [XCv_37]; rfl
  · rw [XCv_38]; rfl
  · rw [XCv_39]; rfl
  · rw [XCv_40]; rfl
  · rw [XCv_41]; rfl
  · rw [XCv_42]; rfl
  · rw [XCv_43]; rfl
  · rw [XCv_44]; rfl
  · rw [XCv_45]; rfl
  · rw [XCv_46]; rfl
  · rw [XCv_47]; rfl
  · rw [XCv_48]; rfl
  · rw [XCv_49]; rfl
  · rw [XCv_50]; rfl
  · rw [XCv_51]; rfl
  · rw [XCv_52]; rfl
  · rw [XCv_53]; rfl
  · rw [XCv_54]; rfl
  · rw [XCv_55]; rfl
  · rw [XCv_56]; rfl
  · rw [XCv_57]; rfl
  · rw [XCv_58]; rfl
  · rw [XCv_59]; rfl
  · rw [XCv_60]; rfl
  · rw [XCv_61]; rfl
  · rw [XCv_62]; rfl
  · rw [XCv_63]; rfl
  · rw [XCv_64]; rfl
  · rw [XCv_65]; rfl
  · rw [XCv_66]; rfl
  · rw [XCv_67]; rfl
  · rw [XCv_68]; rfl
  · rw [XCv_69]; rfl
  · rw [XCv_70]; rfl
  · rw [XCv_71]; rfl
  · rw [XCv_72]; rfl
  · rw [XCv_73]; rfl
  · rw [XCv_74]; rfl
  · rw [XCv_75]; rfl
  · rw [XCv_76]; rfl
  · rw [XCv_77]; rfl
  · rw [XCv_78]; rfl
  · rw [XCv_79]; rfl
  · rw [XCv_80]; rfl
  · rw [XCv_81]; rfl
  · rw [XCv_82]; rfl
  · rw [XCv_83]; rfl
  · rw [XCv_84]; rfl
  · rw [XCv_85]; rfl
  · rw [XCv_86]; rfl
  · rw [XCv_87]; rfl
  · rw [XCv_88]; rfl
  · rw [XCv_89]; rfl
  · rw [XCv_90]; rfl
  · rw [XCv_91]; rfl
  · rw [XCv_92]; rfl
  · rw [XCv_93]; rfl
  · rw [XCv_94]; rfl
  · rw [XCv_95]; rfl
  · rw [XCv_96]; rfl
  · rw [XCv_97]; rfl
  · rw [XCv_98]; rfl
  · rw [XCv_99]; rfl
  · rw [XCv_100]; rfl

theorem XCv_zero : XCv 0 = 0 := by decide +kernel

theorem XCs_succ_le : ∀ q < 100, XCs q ≤ XCs (q + 1) := by decide

theorem XCs_100_le : XCs 100 ≤ 2 ^ 160 := by decide

/-- **First-moment certificate for the excess** (capped load, `M_PR` instances). -/
theorem fmCertX :
    fmSum (pmfCapUb320 110580000000) XCs 0 fmGrid + tailUbN 110580000000 N_CAP 101 * 2 ^ 160 ≤
      16484402343106 * S320 := by
  decide +kernel

/-- EXT-12's `fm_of_cert`, with the table as a parameter. -/
theorem fm_of_certX {wt cs : ℕ → ℕ} {tw inst0 n0 mu : ℕ} (hinst : 2 ≤ inst0)
    (hwt : ∀ j, pmfR (1 / (inst0 : ℝ)) n0 j ≤ (wt j : ℝ) / S320)
    (htw : avg (1 / (inst0 : ℝ)) n0 (fun q => if 101 ≤ q then (1 : ℝ) else 0) ≤ (tw : ℝ) / S320)
    (hcert : fmSum wt cs 0 fmGrid + tw * 2 ^ 160 ≤ mu * S320)
    (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ g, 1 ≤ g → g ≤ 100 → P g ≤ (cs g : ℝ) / 2 ^ 160)
    {m n : ℕ} (hm : inst0 ≤ m) (hn : n ≤ n0) :
    avg (1 / (m : ℝ)) n P ≤ (mu : ℝ) / 2 ^ 160 := by
  have hi0 : (0 : ℝ) < inst0 := by exact_mod_cast (show 0 < inst0 by omega)
  have hmi : (inst0 : ℝ) ≤ m := by exact_mod_cast hm
  have hpm1 : 1 / (m : ℝ) ≤ 1 / (inst0 : ℝ) := one_div_le_one_div_of_le hi0 hmi
  have hpi1 : 1 / (inst0 : ℝ) ≤ 1 := by
    rw [div_le_one hi0]; exact_mod_cast (show 1 ≤ inst0 by omega)
  have h1 : avg (1 / (m : ℝ)) n P ≤ avg (1 / (inst0 : ℝ)) n P :=
    avg_mono_p (by positivity) hpm1 hpi1 n P hPm
  have h2 : avg (1 / (inst0 : ℝ)) n P ≤ avg (1 / (inst0 : ℝ)) n0 P :=
    avg_mono_n (by positivity) hpi1 hPm hn
  have h3 := avg_le_fmCert hinst wt cs tw hwt htw P hP0 hP1 hPm hPub
  have hc0 : ((fmSum wt cs 0 fmGrid + tw * 2 ^ 160 : ℕ) : ℝ) ≤ ((mu * S320 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcert
  have hc : ((fmSum wt cs 0 fmGrid : ℕ) : ℝ) + (tw : ℝ) * 2 ^ 160 ≤ (mu : ℝ) * S320 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc0
    exact hc0
  have hS := S320_pos
  have h4 : ((fmSum wt cs 0 fmGrid : ℝ) + (tw : ℝ) * 2 ^ 160) / ((S320 : ℝ) * 2 ^ 160) ≤
      (mu : ℝ) / 2 ^ 160 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((fmSum wt cs 0 fmGrid : ℝ) + (tw : ℝ) * 2 ^ 160) * 2 ^ 160 ≤ ((mu : ℝ) * S320) * 2 ^ 160 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (mu : ℝ) * ((S320 : ℝ) * 2 ^ 160) := by rw [mul_assoc]
  exact h1.trans (h2.trans (h3.trans h4))

/-- The monotone envelope of the excess table. -/
noncomputable def PX (q : ℕ) : ℝ := if q = 0 then 0 else if q ≤ 100 then (XCs q : ℝ) / 2 ^ 160 else 1

theorem PX_zero : PX 0 = 0 := by simp [PX]

theorem PX_nonneg (q : ℕ) : 0 ≤ PX q := by unfold PX; split_ifs <;> positivity

theorem PX_le_one (q : ℕ) : PX q ≤ 1 := by
  unfold PX
  split_ifs with h0 h100
  · norm_num
  · have h1 : (XCs q : ℝ) ≤ XCs 100 := by
      have hm : ∀ k, k ≤ 100 - q → XCs q ≤ XCs (q + k) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih => intro hk; exact (ih (by omega)).trans (XCs_succ_le (q + k) (by omega))
      have := hm (100 - q) le_rfl
      rw [show q + (100 - q) = 100 by omega] at this
      exact_mod_cast this
    have h2 : (XCs 100 : ℝ) ≤ 2 ^ 160 := by exact_mod_cast XCs_100_le
    rw [div_le_one (by positivity)]; linarith
  · rfl

theorem PX_mono : Monotone PX := by
  apply monotone_nat_of_le_succ
  intro q
  by_cases h0 : q = 0
  · subst h0; rw [PX_zero]; exact PX_nonneg 1
  by_cases h100 : q + 1 ≤ 100
  · unfold PX
    rw [if_neg h0, if_pos (by omega), if_neg (by omega), if_pos h100]
    have := XCs_succ_le q (by omega)
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  · have : PX (q + 1) = 1 := by unfold PX; rw [if_neg (by omega), if_neg h100]
    rw [this]; exact PX_le_one q

/-- The excess as a real function of the load. -/
noncomputable def excessR (q : ℕ) : ℝ := (exactExcess q).toReal

theorem exactExcess_le_one (q : ℕ) : exactExcess q ≤ 1 := by
  unfold exactExcess
  calc expectedValue (sampleVec sampleBgsBody q) (fun priors => expectedValue sampleBgsBody (fun tgt => _))
      ≤ expectedValue (sampleVec sampleBgsBody q) (fun _ => expectedValue sampleBgsBody (fun _ => (1 : ℝ≥0∞))) := by
        apply expectedValue_mono; intro _; apply expectedValue_mono; intro _
        split_ifs <;> simp
    _ = 1 := by simp [expectedValue_const]

theorem excessR_le_PX (q : ℕ) : excessR q ≤ PX q := by
  have hne : exactExcess q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (exactExcess_le_one q)
  unfold excessR PX
  split_ifs with h0 h100
  · subst h0
    have h := exactExcess_le 0
    rw [XCv_zero] at h
    simp only [Nat.cast_zero, zero_div, ratToENNReal, Rat.cast_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
    rw [h]; simp
  · have h := exactExcess_le q
    rw [XCv_eq_XCs q (by omega) h100, ratToENNReal] at h
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at h'
    push_cast at h'
    have hS : ((ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.SCALE_160 : ℕ) : ℝ) = 2 ^ 160 := by
      unfold ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.SCALE_160 ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal.SCALE_160
      norm_num
    rw [hS] at h'
    exact h'
  · have h := ENNReal.toReal_mono ENNReal.one_ne_top (exactExcess_le_one q)
    simpa using h

/-- **First moment of the excess at the capped load**: `E_{Bin(n,1/m)}[excess] ≤ μ_X / 2^160`. -/
theorem occExcess_cap_pr {m n : ℕ} (hm : M_PR ≤ m) (hn : n ≤ N_CAP) :
    avg (1 / (m : ℝ)) n excessR ≤ (16484402343106 : ℝ) / 2 ^ 160 := by
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := lt_of_lt_of_le (by unfold M_PR; norm_num) hm
    exact_mod_cast this
  have hp0 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hp1 : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hmpos]; exact_mod_cast (le_trans (by unfold M_PR; norm_num) hm)
  refine (avg_mono_fn hp0 hp1 n _ _ excessR_le_PX).trans ?_
  have h := fm_of_certX (wt := pmfCapUb320 110580000000) (cs := XCs) (tw := tailUbN 110580000000 N_CAP 101)
    (inst0 := 110580000000) (n0 := N_CAP) (mu := 16484402343106) (by norm_num)
    (fun j => pmfCapUb320_le (by norm_num) j) (avg_tail_le_tailUbN (by norm_num) _ 101) fmCertX
    PX PX_zero PX_le_one PX_mono (fun g h1 h100 => by
      unfold PX; rw [if_neg (by omega), if_pos h100]) hm hn
  simpa only [Nat.cast_ofNat] using h

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16
