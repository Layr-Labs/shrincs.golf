import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.Match.CodeWSheet
import ShrincsGolfCandidate.Match.CodeWSheetP
import ShrincsGolfCandidate.Match.CodeWFireTab
import ShrincsGolfCandidate.S2795.FireNum
import ShrincsGolfCandidate.S2795.CrossCount
import ShrincsGolfCandidate.S2795.HalfBound
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Security sum of 2,760 (`Next60Num`): weighted middle code, so the coverage tables are those of `CodeW.Sheet` (`CodeW.tableFacts`) and the firewall
gap is `Gt` (`CodeW.Fire.tabN`, `CodeWFireTab.lean`, branch `match`). With the tables of 2,762 (`S2795.Sheet`, `Fire.gB`) the bill is 1.0247 > `SN`. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option linter.all false
namespace Match2769
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Sheet (slot LD expsum cdv sm s3 fr at2 own fire)

/-! ### Tables of the weighted code (`CodeW.tableFacts`) -/
def Mt : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Mt
def Mf : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Mf
def Hc : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Hc
def Lc : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Lc
def Pu : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Pu
/-- Firewall gap `CodeW.Fire.tabN` (`CodeWFireTab.lean`), over 2^300. -/
def Gt : List (List Nat) := ShrincsGolfCandidate.CodeW.Fire.tabN
def gB (k q : Nat) : ℚ := if q < 104 then (at2 Gt k q : ℚ) / 2^300 else 1

/-! ### Load weights (`CenLoad`) -/
def Y : Nat → Nat | 0 => Z | 1 => Zm | _ => Zw
def ex1 (k y : Nat) : Nat := (ex.getD (3*k+y) (0,0)).1
def ex2 (k y : Nat) : Nat := (ex.getD (3*k+y) (0,0)).2
/-- `Sheet.ex_ok` -/
theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
/-- `Sheet.ends`, `CenLoad.ends'`, `CenLoad.Y_facts`, `CenValue.value_nums`; the peak of the load is outside of the weight range of the strong tier. -/
theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
  (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
/-- **`CenLoad.ends'` is true for all three tiers here** (false for the weak tier in 2,762, so `ends_weak` is kept but not needed). -/
theorem ends_all : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
/-- Replacement: no second integer is inside, and at the first one `peak_slack` loses at most `1/500`. -/
theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
  ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
/-- `p^j e^(-mp)` on `[a, b]` is at most `1 + 1/500` times its value at the left end if the peak `j/m` lies just above `a`. For `CenLoad.peak`. -/
theorem peak_slack {m a b p : ℝ} (j : Nat) (ha : 0 < a) (h1 : a ≤ p) (h2 : p ≤ b) (h : m * a ≤ j) (hs : (b/a - 1) * (j - m*a) ≤ 1/501) :
    p^j * Real.exp (-(m*p)) ≤ 501/500 * (a^j * Real.exp (-(m*a))) := by
  have e1 : (p/a)^j ≤ Real.exp (j * (p/a - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (div_nonneg (ha.le.trans h1) ha.le) (by linarith [Real.add_one_le_exp (p/a - 1)]) _
  have e2 : j * (p/a - 1) - m * (p - a) ≤ 1/501 := by
    have : j * (p/a - 1) - m * (p - a) = (p/a - 1) * (j - m*a) := by field_simp
    rw [this]
    exact (mul_le_mul_of_nonneg_right (by gcongr) (sub_nonneg.mpr h)).trans hs
  have e3 : Real.exp (1/501) ≤ 501/500 := by
    have h3 := Real.add_one_le_exp (-(1/501 : ℝ))
    rw [Real.exp_neg] at h3
    rw [← inv_inv (Real.exp (1/501)), show (501/500 : ℝ) = (500/501)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  have e4 : p^j = a^j * (p/a)^j := by rw [← mul_pow, mul_div_cancel₀ _ ha.ne']
  calc p^j * Real.exp (-(m*p)) ≤ a^j * Real.exp (j * (p/a - 1)) * Real.exp (-(m*p)) := by rw [e4]; gcongr
    _ = Real.exp (j * (p/a - 1) - m * (p - a)) * (a^j * Real.exp (-(m*a))) := by
      rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr e2).trans e3) (by positivity)
def pe (y k j : Nat) : Nat := cdv ((LD*slot k)^j * ex2 k y) (Nat.factorial j * Y y^j * 2^40)
/-- `Sheet.pw`, and for the weak tier `CenSplit.wy` with the factor of `peak_slack`. -/
def wy (y k j : Nat) : Nat := if y = 2 then cdv (501 * max (pe 0 k j) (pe 2 k j)) 500 else max (pe 0 k j) (pe y k j)
def sh (y k : Nat) : ℚ := (npos k * slot k : Nat) / (Y y : ℚ)
def far (p : Nat → Nat → Nat) (g : Nat → Nat) (k : Nat) : Nat := sm 16 (fun i => p k (65+i))*at2 Mf k 0*g 80 + sm 16 (fun i => p k (81+i))*at2 Mf k 1*g 96 + sm 32 (fun i => p k (97+i))*at2 Mf k 2*g 128
def last (y : Nat) : ℚ := (LD*36 : Nat)^129 / ((Nat.factorial 129 * Y y^129 : Nat) : ℚ)

/-! ### Value of a good key -/
def muLo : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => wy 1 k (i+1) * at2 Mt k (i+1) : Nat) / 2^320
def muHi : ℚ := s3 (fun k => sh 1 k * ((sm 36 fun i => wy 1 k (i+29) * at2 Mt k (i+29)) + far (wy 1) (fun _ => 1) k : Nat) / 2^320) + last 1
def off : ℚ := s3 fun k => sh 1 k * (slot k/Zm) * (sm 28 fun i => wy 1 k (i+1) * at2 Pu k (i+1) : Nat) / 2^440 / (own k * 2^44)
def D : ℚ := (DN/100 : ℚ)/2^127
def path : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => wy 1 k (i+1) * (at2 Hc k (i+1) * 2^33 + kap k * at2 Lc k (i+1)) : Nat) / 2^293
def shift : ℚ := acc*muLo - c + D
def Bs : ℚ := c + (acc^2*(off + muLo^2/10^6) + shift^2)/(4*D) + acc*path + acc*muHi
/-- `Sheet.price` -/
theorem price : ∀ k < 3, acc * (slot k/Zm) / (own k * 2^44) ≤ kap k/2^8 * (4*D) := by decide +kernel
/-- `Sheet.security_main`, `CenValue.value_nums` -/
theorem security_main : 0 ≤ shift ∧ 0 < D ∧ acc * muLo < c := by decide +kernel

/-! ### Half-known roots (`HalfBound`) -/
def hb : ℚ := (npos 2 * 128 : Nat) * ((LD*36 : Nat)/(Zm*1024 : ℚ))^8 + 1/2^19
def half : ℚ := c*(hb/2 + 1/2^40)
theorem half_nums : Half.indB (N 0 * (N 1 * (N 2 * N 3))) (npos 2) LD Zm ≤ 1/2^60 ∧ (npos 2 : ℚ) * ((64 : Nat) * Half.pr LD Zm 1024^16) ≤ 1/2^62 := by decide +kernel

/-! ### Firewall (`FireLoad`) and second moment (`CenSecond`, `CrossFact`) -/
def wE (y k j : Nat) : ℚ := (((LD*slot k)^j * ex2 k y : Nat) : ℚ) / ((Nat.factorial j * Y y^j * 2^160 : Nat) : ℚ)
def wF (k j : Nat) : ℚ := 501/500 * max (wE 0 k j) (wE 2 k j)
def fireK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + wF k (i+1) * gB k (i+1)) 0
/-- `FireLoad.fire_num` -/
theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
def xB (k q : Nat) : ℚ := gB k q * (2 * Cross.cT q) + Fire.f4b q * ((q : ℚ)/512)^2
def xK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + wF k (i+1) * xB k (i+1)) 0
def xM : ℚ := XN/2^176
/-- `CrossFact.x_num` -/
theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
def mt (y : Nat) : ℚ := s3 fun k => sh y k * ((((sm 64 fun i => wy y k (i+1) * at2 Mt k (i+1) * 1) + far (wy y) (fun _ => 1) k : Nat) : ℚ)/2^320)
def dg (y : Nat) : ℚ := s3 fun k => sh y k * (slot k/Y y * ((((sm 64 fun i => wy y k (i+1) * at2 Mt k (i+1) * fr (i+1)) + far (wy y) fr k : Nat) : ℚ)/2^365))
def m2X (y : Nat) (x : ℚ) : ℚ := (1 + 1/10^6) * (mt y + fire/acc)^2 + 2*last y + (dg y + x)
def m2C : ℚ := MN/100/2^168
/-- `CrossFact.m2C_nums` -/
theorem m2C_nums : m2X 1 xM ≤ m2C ∧ m2X 2 xM ≤ 5*m2C := by decide +kernel
/-- `CenSecond.second_nums`, last part: value in the weak tier. -/
theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel

/-! ### The closing sum (`Closing`) -/
def Btot : ℚ := Bs + fire + half
/-- Fewest hash calls of keygen (`RedPkKFloor.Q_MIN_KEYGEN = 380688`). -/
def qMin : Nat := 380688
def rateA : ℚ := Btot + 2/2^140 + (2^44*m2C + 1/2^367)/qMin
def rateB : ℚ := Btot + (1 + 2^31)/2^197 + (2^101*m2C + 1/2^367)/2^96
/-- The whole bill per query, in units of 2^-127. -/
def bill (r : ℚ) : ℚ := ((1 + 1/2^80) * ((1 + 5*(1/2^24))*r + 4*(1/2^160)/qMin) + 1/2^145/qMin) * 2^127
/-- `Closing.numbers`. **Security sum.** -/
theorem security : 0 ≤ Bs + fire ∧ 0 ≤ half ∧ 0 ≤ m2C ∧ 0 ≤ hb ∧ 9/2*c ≤ 5*Btot ∧ bill rateA ≤ SN/100000 ∧ bill rateB ≤ SN/100000 ∧ (SN/100000 : ℚ) < 1 := by decide +kernel
end Match2769
