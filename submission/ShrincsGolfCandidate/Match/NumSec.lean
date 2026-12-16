-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWJ9Gap
import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.Match.CodeWSheet
import ShrincsGolfCandidate.Match.CodeWSheetP
import ShrincsGolfCandidate.Match.CodeWSheetSplit
import ShrincsGolfCandidate.S2795.FireNum
import ShrincsGolfCandidate.S2795.CrossCount
import ShrincsGolfCandidate.S2795.HalfBound
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Security sums for the weighted code. The full-cap firewall and cross terms
use the same 91-bit gap table. Their probabilistic bounds are separate. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option linter.all false
namespace Match2769
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Sheet (slot expsum cdv sm s3 fr at2 own)
open ShrincsGolfCandidate.S2769 (SALT_Q TH_A TH_B)

/-! ### Tables of the weighted code (`CodeW.tableFacts`) -/
def Mt : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Mt
def Mf : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Mf
def Hc : List (List Nat) := ShrincsGolfCandidate.CodeW.SheetSplit.Hc
def Lc : List (List Nat) := ShrincsGolfCandidate.CodeW.SheetSplit.Lc
def Pu : List (List Nat) := ShrincsGolfCandidate.CodeW.SheetSplit.Pu
/-- Full-cap firewall gap with denominator 2^300. -/
def Gt := ShrincsGolfCandidate.CodeW.Fire.gapJ9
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
def heavyM : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => wy 1 k (i+1) * at2 Hc k (i+1) : Nat) / 2^260
def shift : ℚ := acc*(muLo - heavyM) - c + D
def Bs : ℚ := c + (acc^2*(off + muLo^2/10^6) + shift^2)/(4*D) + acc*path + acc*muHi
/-- `Sheet.price` -/
theorem price : ∀ k < 3, acc * (slot k/Zm) / (own k * 2^44) ≤ kap k/2^8 * (4*D) := by decide +kernel
/-- `Sheet.security_main`, `CenValue.value_nums` -/
theorem security_main : 0 ≤ shift ∧ 0 < D ∧ acc * muLo < c := by decide +kernel
/-- The heavy mean is charged once (`CodeWCovValue.ev_max_le_joint`): its side conditions. -/
theorem joint_main : heavyM ≤ muLo ∧ 2*shift + acc*heavyM ≤ 4*D := by decide +kernel

/-! ### Half-known roots (`HalfBound`) -/
def hb : ℚ := (npos 2 * 128 : Nat) * ((LD*36 : Nat)/(Zm*1024 : ℚ))^8 + 1/2^19
def half : ℚ := c*(hb/2 + 1/2^40)

/-! ### Firewall (`FireLoad`) and second moment (`CenSecond`, `CrossFact`) -/
def wE (y k j : Nat) : ℚ := (((LD*slot k)^j * ex2 k y : Nat) : ℚ) / ((Nat.factorial j * Y y^j * 2^160 : Nat) : ℚ)
def wF (k j : Nat) : ℚ := 501/500 * max (wE 0 k j) (wE 2 k j)
/-- Firewall allowance of the full salt-92 window. -/
def fire : ℚ := 346 / 10^6 / 2^127
def fireK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + wF k (i+1) * gB k (i+1)) 0
def xB (k q : Nat) : ℚ := gB k q * (2 * Cross.cT q) + Fire.f4b q * ((q : ℚ)/512)^2
def xK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + wF k (i+1) * xB k (i+1)) 0
def xM : ℚ := XN/2^176

/-! Round each of the two load probabilities upward before taking their
maximum. The remaining factors are exact integers with a common denominator,
so the kernel never has to normalize a sum of 128 unrelated fractions. -/
namespace LoadSum

def gapNum (k q : Nat) := if q < 104 then at2 Gt k q else 2^300

def four (q : Nat) := 12 * 635376 * (q.descFactorial 32 * 512^3 +
  32 * 56 * q.descFactorial 33 * 512^2 + 496 * 56^2 * q.descFactorial 34 * 512 +
  4960 * 56^3 * q.descFactorial 35)

def crossNum (k q : Nat) := gapNum k q * (2 * (q * (q + 8 * ((q+24)/7))^4)) +
  four q * q^2 * 2^12

theorem gap_eq (k q : Nat) : gB k q = (gapNum k q : ℚ) / 2^300 := by
  unfold gB gapNum
  split_ifs
  · rfl
  · norm_num

theorem cross_eq (k q : Nat) : xB k q = (crossNum k q : ℚ) / 2^345 := by
  rw [xB, gap_eq, Cross.cT, Fire.f4b, crossNum, four]
  push_cast
  ring

def ceiling (a e y q : Nat) := cdv (a^q * e * 2^128) (q.factorial * y^q)

theorem ceiling_le (a e y q : Nat) (hy : 0 < y) :
    ((a^q * e : Nat) : ℚ) / ((q.factorial * y^q * 2^160 : Nat) : ℚ) ≤
      (ceiling a e y q : ℚ) / 2^288 := by
  have hb : 0 < q.factorial * y^q := Nat.mul_pos q.factorial_pos (pow_pos hy _)
  have he : a^q * e * 2^128 ≤ ceiling a e y q * (q.factorial * y^q) := by
    unfold ceiling cdv
    have := Nat.lt_div_mul_add (a := a^q * e * 2^128 + q.factorial * y^q - 1) hb
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show a^q * e * 2^288 ≤ ceiling a e y q * (q.factorial * y^q * 2^160) by
    rw [← mul_assoc, show (2:Nat)^288 = 2^128 * 2^160 by decide, ← mul_assoc]
    exact Nat.mul_le_mul_right _ he)

def weight (a e f q : Nat) := 501 * max (ceiling a e Z q) (ceiling a f Zw q)

def prob (a e f q : Nat) : ℚ := 501/500 * max
  (((a^q * e : Nat) : ℚ) / ((q.factorial * Z^q * 2^160 : Nat) : ℚ))
  (((a^q * f : Nat) : ℚ) / ((q.factorial * Zw^q * 2^160 : Nat) : ℚ))

theorem prob_le (a e f q : Nat) :
    prob a e f q ≤ (weight a e f q : ℚ) / (500 * 2^288) := by
  unfold prob weight
  conv_rhs => rw [Nat.cast_mul, Nat.cast_max, Nat.cast_ofNat, ← div_mul_div_comm,
    ← max_div_div_right (by positivity)]
  exact mul_le_mul_of_nonneg_left (max_le_max (ceiling_le _ _ _ _ (by decide))
    (ceiling_le _ _ _ _ (by decide))) (by norm_num)

def total (a e f : Nat) (cost : Nat → Nat) :=
  sm 128 fun i => weight a e f (i+1) * cost (i+1)

theorem bound {a e f b d : Nat} {cost : Nat → Nat} {charge : Nat → ℚ}
    (h : ∀ q, charge q = (cost q : ℚ) / d)
    (test : total a e f cost * 2^220 ≤ b * (500 * 2^288 * d)) (hd : 0 < d) :
    (List.range 128).foldl (fun s i => s + prob a e f (i+1) * charge (i+1)) 0 ≤
      (b : ℚ) / 2^220 := by
  let den := 500 * 2^288 * d
  have aux (l : List Nat) (x : ℚ) (z : Nat) (hx : x ≤ (z : ℚ) / den) :
      l.foldl (fun s i => s + prob a e f (i+1) * charge (i+1)) x ≤
        (l.foldl (fun s i => s + weight a e f (i+1) * cost (i+1)) z : Nat) / (den : ℚ) := by
    induction l generalizing x z with
    | nil => exact hx
    | cons i l ih =>
      apply ih
      dsimp only
      rw [Nat.cast_add, add_div, h]
      refine add_le_add hx ((mul_le_mul_of_nonneg_right (prob_le a e f (i+1)) (by positivity)).trans_eq ?_)
      rw [div_mul_div_comm, Nat.cast_mul]
      simp only [den, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine (aux _ 0 0 (by simp)).trans ?_
  change (total a e f cost : ℚ) / den ≤ _
  rw [div_le_div_iff₀ (by unfold den; positivity) (by positivity)]
  exact_mod_cast test

theorem fire_le (k b : Nat)
    (test : total (LD * slot k) (ex2 k 0) (ex2 k 2) (gapNum k) * 2^220 ≤
      b * (500 * 2^288 * 2^300)) :
    fireK k ≤ (b : ℚ) / 2^220 :=
  bound (a := LD * slot k) (e := ex2 k 0) (f := ex2 k 2) (d := 2^300)
    (cost := gapNum k) (charge := gB k) (gap_eq k) test (by decide)

theorem x_le (k b : Nat)
    (test : total (LD * slot k) (ex2 k 0) (ex2 k 2) (crossNum k) * 2^220 ≤
      b * (500 * 2^288 * 2^345)) :
    xK k ≤ (b : ℚ) / 2^220 :=
  bound (a := LD * slot k) (e := ex2 k 0) (f := ex2 k 2) (d := 2^345)
    (cost := crossNum k) (charge := xB k) (cross_eq k) test (by decide)

end LoadSum

theorem fireK0 : fireK 0 ≤ 26495738743584714282832837341 / 2^220 :=
  LoadSum.fire_le 0 26495738743584714282832837341 (by decide +kernel)

theorem fireK1 : fireK 1 ≤ 153340157392506868254740671856 / 2^220 :=
  LoadSum.fire_le 1 153340157392506868254740671856 (by decide +kernel)

theorem fireK2 : fireK 2 ≤ 23101412641113165057540237458745 / 2^220 :=
  LoadSum.fire_le 2 23101412641113165057540237458745 (by decide +kernel)

theorem xK0 : xK 0 ≤ 2361775461047776928288486 / 2^220 :=
  LoadSum.x_le 0 2361775461047776928288486 (by decide +kernel)

theorem xK1 : xK 1 ≤ 26026533115189967536615009 / 2^220 :=
  LoadSum.x_le 1 26026533115189967536615009 (by decide +kernel)

theorem xK2 : xK 2 ≤ 69153672950804998536372974911 / 2^220 :=
  LoadSum.x_le 2 69153672950804998536372974911 (by decide +kernel)


theorem fire_num_O : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ 337 / 10^6 / 2^127 := by
  unfold s3
  have f (i : ℕ) {b : ℚ} (h : fireK i ≤ b) (hh : 0 ≤ sh 2 i) := mul_le_mul_of_nonneg_left h hh
  have t := add_le_add (add_le_add (f 0 fireK0 (by decide +kernel)) (f 1 fireK1 (by decide +kernel))) (f 2 fireK2 (by decide +kernel))
  exact (mul_le_mul_of_nonneg_left (add_le_add t (le_refl (last 2))) (by decide +kernel : 0 ≤ acc)).trans (by decide +kernel)
theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by
  unfold s3
  have f (i : ℕ) {b : ℚ} (h : xK i ≤ b) (hh : 0 ≤ sh 2 i) (hs : 0 ≤ (slot i : ℚ)/Y 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hs) hh
  exact (add_le_add (add_le_add (f 0 xK0 (by decide +kernel) (by decide +kernel))
    (f 1 xK1 (by decide +kernel) (by decide +kernel))) (f 2 xK2 (by decide +kernel) (by decide +kernel))).trans (by decide +kernel)

/-- Compatibility with the larger reference allowance. -/
theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire :=
  fire_num_O.trans (by decide +kernel)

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
def rateA : ℚ := Btot + 1/2^TH_A*(1/2^SALT_Q + 1/2^SALT_Q*(1/2^SALT_Q)*2^96) + (2^TH_A*m2C + 1/2^367)/qMin
def rateB : ℚ := Btot + 1/2^TH_B*(1/2^SALT_Q + 1/2^SALT_Q*(1/2^SALT_Q)*2^127) + (2^TH_B*m2C + 1/2^367)/2^96
/-- The whole bill per query, in units of 2^-127. -/
def bill (r : ℚ) : ℚ := ((1 + 1/2^80) * ((1 + 5*(1/2^24))*r + 4*(1/2^160)/qMin) + 1/2^145/qMin) * 2^127
/-- `Closing.numbers`. **Security sum.** -/
theorem security : 0 ≤ Bs + fire ∧ 0 ≤ half ∧ 0 ≤ m2C ∧ 0 ≤ hb ∧ 9/2*c ≤ 5*Btot := by decide +kernel
end Match2769
