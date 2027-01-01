-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningB1
import Std
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
section
namespace A156.G2.Thinning
theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d:=by
  grind
theorem rat_div_le_of_le_mul {a b c : Rat} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b:=by
  rw [Rat.div_def]
  have hi : 0 ≤ c⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc)
  have h1:=Rat.mul_le_mul_of_nonneg_right h hi
  have h2 : b * c * c⁻¹ = b:=by
    rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt hc),Rat.mul_one]
  rw [h2] at h1
  exact h1
theorem rat_div_le_div_of_cross {a b c d : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d:=by
  apply rat_div_le_of_le_mul hb
  rw [Rat.div_def]
  have hi : 0 ≤ d⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hd)
  have h1:=Rat.mul_le_mul_of_nonneg_right h hi
  have h2 : a * d * d⁻¹ = a:=by
    rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt hd),Rat.mul_one]
  have h3 : c * b * d⁻¹ = c * d⁻¹ * b:=by grind
  rw [h2,h3] at h1
  exact h1
theorem rat_inv_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hne1 : a ≠ 0:=Rat.ne_of_gt ha
  have hne2 : b ≠ 0:=Rat.ne_of_gt hb
  have hne : a * b ≠ 0:=Rat.ne_of_gt (Rat.mul_pos ha hb)
  have hmul : (a * b) * (a⁻¹ * b⁻¹)=1:=by
    calc
      (a * b) * (a⁻¹ * b⁻¹)=(a * a⁻¹) * (b * b⁻¹):=by grind
      _=1 * 1:=by rw [Rat.mul_inv_cancel _ hne1,Rat.mul_inv_cancel _ hne2]
      _=1:=by grind
  have hmul2 : (a * b) * (a * b)⁻¹ = 1:=Rat.mul_inv_cancel _ hne
  have heq : (a * b) * (a * b)⁻¹ = (a * b) * (a⁻¹ * b⁻¹):=by rw [hmul,hmul2]
  have hL:=congrArg (fun x=>(a * b)⁻¹ * x) heq
  have h1 : (a * b)⁻¹ * ((a * b) * (a * b)⁻¹)=(a * b)⁻¹ := by
    calc
      (a * b)⁻¹ * ((a * b) * (a * b)⁻¹)=((a * b) * (a * b)⁻¹) * (a * b)⁻¹ := by grind
      _=1 * (a * b)⁻¹ := by rw [Rat.mul_inv_cancel _ hne]
      _=(a * b)⁻¹ := by grind
  have h2 : (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹))=a⁻¹ * b⁻¹ := by
    calc
      (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹))=((a * b) * (a * b)⁻¹) * (a⁻¹ * b⁻¹):=by grind
      _=1 * (a⁻¹ * b⁻¹):=by rw [Rat.mul_inv_cancel _ hne]
      _=a⁻¹ * b⁻¹ := by grind
  rw [h1,h2] at hL
  exact hL
theorem rat_div_mul_div_pos {x y a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    (x * y) / (a * b)=(x / a) * (y / b):=by
  simp only [Rat.div_def,rat_inv_mul_pos ha hb]
  grind
theorem rat_natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat):=by
  have h2 : ((1 : Nat) : Rat) ≤ (n : Rat):=Rat.natCast_le_natCast.mpr h
  grind
theorem rat_natCast_le {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) :=
  Rat.natCast_le_natCast.mpr h
theorem rat_le_of_mul_le_mul_right {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b:=by
  have h' : c * a ≤ c * b := by grind
  exact Rat.le_of_mul_le_mul_left h' hc
theorem rat_pow_add (x : Rat) (m n : Nat) : x ^ (m + n)=x ^ m * x ^ n:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [← Nat.add_assoc,Rat.pow_succ,Rat.pow_succ,ih]
  grind
def choose : Nat→ Nat→ Nat
 | _,0=>1
 | 0,_ + 1=>0
 | n + 1,k + 1=>choose n k + choose n (k + 1)
theorem choose_zero_right (n : Nat) : choose n 0=1:=by
 cases n <;> rfl
theorem choose_succ_succ (n k : Nat) :
  choose (n + 1) (k + 1)=choose n k + choose n (k + 1):=rfl
theorem choose_eq_zero_of_lt : ∀ {n k : Nat},n < k→ choose n k=0
  | 0,0,h=>by omega
  | 0,_ + 1,_=>rfl
  | n + 1,0,h=>by omega
  | n + 1,k + 1,h=>by
    rw [choose_succ_succ,choose_eq_zero_of_lt (by omega),choose_eq_zero_of_lt (by omega)]
theorem choose_self : ∀ n : Nat,choose n n=1
 | 0=>rfl
 | n + 1=>by
  rw [choose_succ_succ,choose_self n,choose_eq_zero_of_lt (Nat.lt_succ_self n)]
def sumUpTo : Nat→ (Nat→ Rat)→ Rat
 | 0,_=>0
 | n + 1,g=>sumUpTo n g + g n
theorem sumUpTo_add (n : Nat) (f g : Nat→ Rat) :
  sumUpTo n (fun j=>f j + g j)=sumUpTo n f + sumUpTo n g:=by
 induction n with
 | zero=>simp only [sumUpTo]; grind
 | succ n ih =>
  simp only [sumUpTo,ih]
  grind
theorem sumUpTo_smul (n : Nat) (c : Rat) (f : Nat→ Rat) :
  sumUpTo n (fun j=>c * f j)=c * sumUpTo n f:=by
 induction n with
 | zero=>simp only [sumUpTo]; grind
 | succ n ih =>
  simp only [sumUpTo,ih]
  grind
theorem sumUpTo_congr {n : Nat} {f g : Nat→ Rat} (h : ∀ j,j < n→ f j=g j) :
    sumUpTo n f=sumUpTo n g:=by
  induction n with
  | zero=>rfl
  | succ n ih =>
    simp only [sumUpTo]
    rw [ih (fun j hj=>h j (Nat.lt_succ_of_lt hj)),h n (Nat.lt_succ_self n)]
theorem sumUpTo_succ_left (n : Nat) (f : Nat→ Rat) :
  sumUpTo (n + 1) f=f 0 + sumUpTo n (fun j=>f (j + 1)):=by
 induction n with
 | zero=>simp only [sumUpTo]; grind
 | succ n ih =>
  simp only [sumUpTo] at ih ⊢
  rw [ih]
  grind
def binomWeight (b w n j : Nat) : Nat:=choose n j * w ^ j * b ^ (n - j)
def shiftQ (f : Nat→ Rat) (k : Nat) : Rat:=f (k + 1)
def VisitsQ (b w : Nat) : Nat→ (Nat→ Rat)→ Rat
 | 0,f=>f 0
 | n + 1,f=>(b : Rat) * VisitsQ b w n f + (w : Rat) * VisitsQ b w n (shiftQ f)
def NonnegQ (f : Nat→ Rat) : Prop := ∀ j,0 ≤ f j
def RisingQ (f : Nat→ Rat) : Prop := ∀ j,f j ≤ f (j + 1)
def binomExpQ (b w n : Nat) (f : Nat→ Rat) : Rat :=
 VisitsQ b w n f / ((b + w : Nat) : Rat) ^ n
theorem shiftQ_nonneg {f : Nat→ Rat} (h : NonnegQ f) : NonnegQ (shiftQ f) :=
  fun j=>h (j + 1)
theorem shiftQ_rising {f : Nat→ Rat} (h : RisingQ f) : RisingQ (shiftQ f) :=
  fun j=>h (j + 1)
theorem nonnegQ_of_zero_rising {f : Nat→ Rat} (h0 : f 0=0) (hr : RisingQ f) : NonnegQ f:=by
  intro j
  induction j with
  | zero=>rw [h0]; exact Rat.le_refl
  | succ j ih=>exact Rat.le_trans ih (hr j)
theorem visitsQ_nonneg (b w n : Nat) {f : Nat→ Rat} (hf : NonnegQ f) :
    0 ≤ VisitsQ b w n f:=by
  induction n generalizing f with
  | zero=>exact hf 0
  | succ n ih =>
    rw [VisitsQ]
    have h1:=Rat.mul_nonneg (Rat.natCast_nonneg (a:=b)) (ih hf)
    have h2:=Rat.mul_nonneg (Rat.natCast_nonneg (a:=w)) (ih (shiftQ_nonneg hf))
    grind
theorem visitsQ_mono (b w n : Nat) {f g : Nat→ Rat} (h : ∀ j,f j ≤ g j) :
    VisitsQ b w n f ≤ VisitsQ b w n g:=by
  induction n generalizing f g with
  | zero=>exact h 0
  | succ n ih =>
    rw [VisitsQ,VisitsQ]
    exact rat_add_le_add
      (Rat.mul_le_mul_of_nonneg_left (ih h) Rat.natCast_nonneg)
      (Rat.mul_le_mul_of_nonneg_left (ih (fun j=>h (j + 1))) Rat.natCast_nonneg)
theorem visitsQ_const (b w n : Nat) (c : Rat) :
  VisitsQ b w n (fun _=>c)=c * ((b + w : Nat) : Rat) ^ n:=by
 induction n with
 | zero=>simp [VisitsQ]
 | succ n ih =>
  rw [VisitsQ,show shiftQ (fun _=>c)=(fun _=>c) from rfl,ih,Rat.pow_succ,Rat.natCast_add]
  grind
theorem visitsQ_zero_weight (b n : Nat) {f : Nat→ Rat} (h0 : f 0=0) :
    VisitsQ b 0 n f=0:=by
  induction n with
  | zero=>exact h0
  | succ n ih =>
    rw [VisitsQ,ih]
    grind
theorem visitsQ_eq_binomSum (b w n : Nat) (f : Nat→ Rat) :
   VisitsQ b w n f=sumUpTo (n + 1) (fun j=>(binomWeight b w n j : Rat) * f j):=by
 induction n generalizing f with
 | zero =>
   simp only [VisitsQ,sumUpTo,binomWeight,choose,Nat.pow_zero,Nat.sub_self,Nat.mul_one]
   grind
 | succ n ih =>
   rw [VisitsQ,ih f,ih (shiftQ f)]
   have hsplit : sumUpTo (n + 2) (fun j=>(binomWeight b w (n + 1) j : Rat) * f j) =
       (b : Rat) ^ (n + 1) * f 0 +
         sumUpTo (n + 1) (fun j=>(binomWeight b w (n + 1) (j + 1) : Rat) * f (j + 1)):=by
     rw [sumUpTo_succ_left]
     simp [binomWeight,choose_zero_right]
   have hterm : ∀ j,j < n + 1→
       (binomWeight b w (n + 1) (j + 1) : Rat) * f (j + 1) =
         (w : Rat) * ((binomWeight b w n j : Rat) * f (j + 1)) +
         (b : Rat) * ((binomWeight b w n (j + 1) : Rat) * f (j + 1)):=by
     intro j hj
     unfold binomWeight
     rw [choose_succ_succ]
     by_cases hjn : j < n
     · have hexp : n + 1 - (j + 1) = n - j := by omega
       have hexp2 : n - j=(n - (j + 1)) + 1:=by omega
       rw [hexp,Nat.pow_succ w j]
       have hnat : ((choose n j + choose n (j + 1)) * (w ^ j * w) * b ^ (n - j) : Nat) =
           w * (choose n j * w ^ j * b ^ (n - j)) +
           b * (choose n (j + 1) * w ^ (j + 1) * b ^ (n - (j + 1))):=by
         rw [Nat.pow_succ w j,hexp2,Nat.pow_succ b (n - (j + 1))]
         grind only
       have hcast : (((choose n j + choose n (j + 1)) * (w ^ j * w) * b ^ (n - j) : Nat) : Rat) =
           ((w * (choose n j * w ^ j * b ^ (n - j)) +
             b * (choose n (j + 1) * w ^ (j + 1) * b ^ (n - (j + 1))) : Nat) : Rat) :=
         congrArg (fun x : Nat=>(x : Rat)) hnat
       simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow] at hcast ⊢
       rw [hcast]
       grind
     · have hjeq : j = n := by omega
       subst hjeq
       rw [choose_eq_zero_of_lt (Nat.lt_succ_self j),choose_self]
       simp only [Nat.add_zero,Nat.sub_self,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.zero_mul]
       rw [Nat.pow_succ w j]
       simp only [Rat.natCast_mul,Rat.natCast_pow]
       grind
   have hfirst : sumUpTo (n + 1) (fun j=>(binomWeight b w n j : Rat) * f j) =
       (b : Rat) ^ n * f 0 +
         sumUpTo n (fun j=>(binomWeight b w n (j + 1) : Rat) * f (j + 1)):=by
     rw [sumUpTo_succ_left]
     simp [binomWeight,choose_zero_right]
   have htail : sumUpTo (n + 1) (fun j=>(binomWeight b w n (j + 1) : Rat) * f (j + 1)) =
       sumUpTo n (fun j=>(binomWeight b w n (j + 1) : Rat) * f (j + 1)):=by
     rw [sumUpTo]
     have hz : binomWeight b w n (n + 1)=0:=by
       unfold binomWeight
       rw [choose_eq_zero_of_lt (Nat.lt_succ_self n)]
       simp
     rw [hz]
     grind
   rw [hsplit,sumUpTo_congr hterm,sumUpTo_add,sumUpTo_smul,sumUpTo_smul,htail,hfirst]
   simp only [shiftQ,Rat.pow_succ]
   grind
theorem binomExpQ_nonneg (b w n : Nat) {f : Nat→ Rat} (hf : NonnegQ f) :
    0 ≤ binomExpQ b w n f:=by
  unfold binomExpQ
  by_cases hS : b + w=0
  · have hb : b = 0 := by omega
    have hw : w=0:=by omega
    subst hb; subst hw
    cases n with
    | zero =>
      have hdiv1 : VisitsQ 0 0 0 f / ((0 + 0 : Nat) : Rat) ^ 0=f 0:=by
        unfold VisitsQ
        grind
      rw [hdiv1]
      exact hf 0
    | succ n =>
      have hz : ((0 + 0 : Nat) : Rat) ^ (n + 1)=0:=by simp [Rat.pow_succ]
      rw [hz,Rat.div_def]
      grind
  · rw [Rat.div_def]
    have h1:=visitsQ_nonneg b w n hf
    have hpos : (0 : Rat) < ((b + w : Nat) : Rat) ^ n :=
      Rat.pow_pos (rat_natCast_pos (Nat.pos_of_ne_zero hS))
    exact Rat.mul_nonneg h1 (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
def positive (b w : Nat) : Nat→ Nat
 | 0=>0
 | n + 1=>b * positive b w n + w * (b + w) ^ n
theorem positive_partition (b w n : Nat) : positive b w n + b ^ n=(b + w) ^ n:=by
 induction n with
 | zero=>simp [positive]
 | succ n ih =>
  rw [positive,Nat.pow_add_one,Nat.pow_add_one]
  calc
   b * positive b w n + w * (b + w) ^ n + b ^ n * b
     = b * (positive b w n + b ^ n) + w * (b + w) ^ n:=by grind only
   _=b * (b + w) ^ n + w * (b + w) ^ n:=by rw [ih]
   _=(b + w) ^ n * (b + w):=by grind only
theorem positive_le_linear (b w n : Nat) :
  (b + w) * positive b w n ≤ n * w * (b + w) ^ n:=by
 induction n with
 | zero=>simp [positive]
 | succ n ih =>
  rw [positive,Nat.mul_add]
  calc
   (b + w) * (b * positive b w n) + (b + w) * (w * (b + w) ^ n)
     = b * ((b + w) * positive b w n) + w * ((b + w) ^ n * (b + w)):=by grind only
   _ ≤ b * (n * w * (b + w) ^ n) + w * ((b + w) ^ n * (b + w)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
   _ ≤ (b + w) * (n * w * (b + w) ^ n) + w * ((b + w) ^ n * (b + w)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right b w)) _
   _=(n + 1) * w * (b + w) ^ (n + 1):=by
      rw [Nat.pow_add_one]
      grind only
theorem visitsQ_one_more (b w n : Nat) {f : Nat→ Rat} (hr : RisingQ f) :
    ((b + w : Nat) : Rat) * VisitsQ b w n f ≤ VisitsQ b w (n + 1) f:=by
  rw [VisitsQ,Rat.natCast_add]
  have h1 : (b : Rat) * VisitsQ b w n f + (w : Rat) * VisitsQ b w n f ≤
      (b : Rat) * VisitsQ b w n f + (w : Rat) * VisitsQ b w n (shiftQ f) :=
    rat_add_le_add Rat.le_refl
      (Rat.mul_le_mul_of_nonneg_left (visitsQ_mono b w n hr) Rat.natCast_nonneg)
  grind
theorem visitsQ_prefix_mul (b w m d : Nat) {f : Nat→ Rat} (hr : RisingQ f) :
    ((b + w : Nat) : Rat) ^ d * VisitsQ b w m f ≤ VisitsQ b w (m + d) f:=by
  induction d with
  | zero=>simp
  | succ d ih =>
    rw [← Nat.add_assoc,Rat.pow_succ]
    have h1:=Rat.mul_le_mul_of_nonneg_left ih (Rat.natCast_nonneg (a:=b + w))
    have h2:=visitsQ_one_more b w (m + d) hr
    have heq : ((b + w : Nat) : Rat) ^ d * ((b + w : Nat) : Rat) * VisitsQ b w m f =
        ((b + w : Nat) : Rat) * (((b + w : Nat) : Rat) ^ d * VisitsQ b w m f):=by grind
    rw [heq]
    exact Rat.le_trans h1 h2
theorem visitsQ_prefix_growth (b w : Nat) {m N : Nat} (hm : m ≤ N) {f : Nat→ Rat}
    (hr : RisingQ f) :
    ((b + w : Nat) : Rat) ^ N * VisitsQ b w m f ≤
      ((b + w : Nat) : Rat) ^ m * VisitsQ b w N f:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hm
  clear hm
  rw [rat_pow_add]
  have hSm : (0 : Rat) ≤ ((b + w : Nat) : Rat) ^ m :=
    Rat.pow_nonneg (Rat.natCast_nonneg (a:=b + w))
  have h1:=Rat.mul_le_mul_of_nonneg_left (visitsQ_prefix_mul b w m d hr) hSm
  grind
theorem binomExpQ_prefix_growth (b w : Nat) {m N : Nat} (hS : 0 < b + w) (hm : m ≤ N)
    {f : Nat→ Rat} (hr : RisingQ f) :
    binomExpQ b w m f ≤ binomExpQ b w N f:=by
  unfold binomExpQ
  have hSm : (0 : Rat) < ((b + w : Nat) : Rat) ^ m:=Rat.pow_pos (rat_natCast_pos hS)
  have hSN : (0 : Rat) < ((b + w : Nat) : Rat) ^ N:=Rat.pow_pos (rat_natCast_pos hS)
  have hraw:=visitsQ_prefix_growth b w hm hr
  apply rat_div_le_div_of_cross hSm hSN
  grind
theorem visitsQ_force_hit (b w n : Nat) {f : Nat→ Rat} (h0 : f 0=0) (hr : RisingQ f) :
    VisitsQ b w n f * ((b + w : Nat) : Rat) ^ n ≤
      (positive b w n : Rat) * VisitsQ b w n (shiftQ f):=by
  induction n with
  | zero=>unfold VisitsQ positive; rw [h0]; grind
  | succ n ih =>
    have hpos_eq : (positive b w (n + 1) : Rat) =
        (b : Rat) * (positive b w n : Rat) + (w : Rat) * ((b + w : Nat) : Rat) ^ n:=by
      rw [positive,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_pow]
    rw [hpos_eq,Rat.pow_succ]
    change ((b : Rat) * VisitsQ b w n f + (w : Rat) * VisitsQ b w n (shiftQ f)) *
          (((b + w : Nat) : Rat) ^ n * ((b + w : Nat) : Rat)) ≤
        ((b : Rat) * (positive b w n : Rat) + (w : Rat) * ((b + w : Nat) : Rat) ^ n) *
          VisitsQ b w (n + 1) (shiftQ f)
    have hbw : (0 : Rat) ≤ ((b + w : Nat) : Rat):=Rat.natCast_nonneg
    have hstep1 :
        ((b : Rat) * (VisitsQ b w n f * ((b + w : Nat) : Rat) ^ n) +
          (w : Rat) * ((b + w : Nat) : Rat) ^ n * VisitsQ b w n (shiftQ f)) *
            ((b + w : Nat) : Rat) ≤
        ((b : Rat) * ((positive b w n : Rat) * VisitsQ b w n (shiftQ f)) +
          (w : Rat) * ((b + w : Nat) : Rat) ^ n * VisitsQ b w n (shiftQ f)) *
            ((b + w : Nat) : Rat) :=
      Rat.mul_le_mul_of_nonneg_right
        (rat_add_le_add (Rat.mul_le_mul_of_nonneg_left ih Rat.natCast_nonneg) Rat.le_refl) hbw
    have hpos_nn : (0 : Rat) ≤ (b : Rat) * (positive b w n : Rat) +
        (w : Rat) * ((b + w : Nat) : Rat) ^ n:=by
      have ha : (0 : Rat) ≤ (b : Rat) * (positive b w n : Rat) :=
        Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
      have hb : (0 : Rat) ≤ (w : Rat) * ((b + w : Nat) : Rat) ^ n :=
        Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg hbw)
      grind
    have hstep2:=Rat.mul_le_mul_of_nonneg_left
      (visitsQ_one_more b w n (shiftQ_rising hr)) hpos_nn
    have hlhs : ((b : Rat) * VisitsQ b w n f + (w : Rat) * VisitsQ b w n (shiftQ f)) *
          (((b + w : Nat) : Rat) ^ n * ((b + w : Nat) : Rat)) =
        ((b : Rat) * (VisitsQ b w n f * ((b + w : Nat) : Rat) ^ n) +
          (w : Rat) * ((b + w : Nat) : Rat) ^ n * VisitsQ b w n (shiftQ f)) *
            ((b + w : Nat) : Rat):=by grind
    have hmid : ((b : Rat) * ((positive b w n : Rat) * VisitsQ b w n (shiftQ f)) +
          (w : Rat) * ((b + w : Nat) : Rat) ^ n * VisitsQ b w n (shiftQ f)) *
            ((b + w : Nat) : Rat) =
        ((b : Rat) * (positive b w n : Rat) + (w : Rat) * ((b + w : Nat) : Rat) ^ n) *
          (((b + w : Nat) : Rat) * VisitsQ b w n (shiftQ f)):=by grind
    rw [hlhs]
    exact Rat.le_trans hstep1 (by rw [hmid]; exact hstep2)
theorem visitsQ_conditional_growth (b w : Nat) {m N : Nat} (hm : m ≤ N)
    {f : Nat→ Rat} (h0 : f 0=0) (hr : RisingQ f) :
    VisitsQ b w m f * (positive b w N : Rat) ≤
      (positive b w m : Rat) * VisitsQ b w N f:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero=>simp only [Nat.add_zero]; grind
  | succ d ih =>
    have hforced : VisitsQ b w m f * ((b + w : Nat) : Rat) ^ (m + d) ≤
        (positive b w m : Rat) * VisitsQ b w (m + d) (shiftQ f):=by
      rw [rat_pow_add]
      have hSd : (0 : Rat) ≤ ((b + w : Nat) : Rat) ^ d :=
        Rat.pow_nonneg (Rat.natCast_nonneg (a:=b + w))
      have h1:=Rat.mul_le_mul_of_nonneg_right (visitsQ_force_hit b w m h0 hr) hSd
      have h2:=Rat.mul_le_mul_of_nonneg_left (visitsQ_prefix_mul b w m d (shiftQ_rising hr))
        (Rat.natCast_nonneg (a:=positive b w m))
      have heq1 : VisitsQ b w m f * (((b + w : Nat) : Rat) ^ m * ((b + w : Nat) : Rat) ^ d) =
          VisitsQ b w m f * ((b + w : Nat) : Rat) ^ m * ((b + w : Nat) : Rat) ^ d:=by grind
      have heq2 : (positive b w m : Rat) * VisitsQ b w m (shiftQ f) * ((b + w : Nat) : Rat) ^ d =
          (positive b w m : Rat) * (((b + w : Nat) : Rat) ^ d * VisitsQ b w m (shiftQ f)):=by
        grind
      rw [heq1]
      exact Rat.le_trans h1 (by rw [heq2]; exact h2)
    rw [← Nat.add_assoc]
    have hpos_eq : (positive b w (m + d + 1) : Rat) =
        (b : Rat) * (positive b w (m + d) : Rat) + (w : Rat) * ((b + w : Nat) : Rat) ^ (m + d):=by
      rw [positive,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_pow]
    have hvis_eq : VisitsQ b w (m + d + 1) f =
        (b : Rat) * VisitsQ b w (m + d) f + (w : Rat) * VisitsQ b w (m + d) (shiftQ f):=rfl
    rw [hpos_eq,hvis_eq]
    have hsum:=rat_add_le_add
      (Rat.mul_le_mul_of_nonneg_left ih (Rat.natCast_nonneg (a:=b)))
      (Rat.mul_le_mul_of_nonneg_left hforced (Rat.natCast_nonneg (a:=w)))
    grind
theorem bernoulli_quadratic_miss (b w N : Nat) :
  (2 * (b + w) ^ 2 + 2 * N * w * (b + w) + N * (N - 1) * w ^ 2) * b ^ N ≤
   2 * (b + w) ^ (N + 2):=by
 induction N with
 | zero =>
  simp [Nat.pow_succ]
 | succ N ih =>
  let S:=b + w
  have hN1 : (N + 1) * N=N * (N - 1) + 2 * N:=by
   cases N with
   | zero=>simp
   | succ k=>grind only
  have hstep : (2 * S ^ 2 + 2 * (N + 1) * w * S + (N + 1) * N * w ^ 2) * b ≤
    (2 * S ^ 2 + 2 * N * w * S + N * (N - 1) * w ^ 2) * S:=by
   have heq : (2 * S ^ 2 + 2 * N * w * S + N * (N - 1) * w ^ 2) * S =
     (2 * S ^ 2 + 2 * (N + 1) * w * S + (N * (N - 1) + 2 * N) * w ^ 2) * b +
     w ^ 2 * (2 * S + (N * (N - 1) + 2 * N) * w):=by
    simp only [S]
    grind only
   rw [hN1,heq]
   exact Nat.le_add_right _ _
  have hsub : N + 1 - 1=N:=Nat.add_sub_cancel N 1
  rw [hsub]
  change (2 * S ^ 2 + 2 * (N + 1) * w * S + (N + 1) * N * w ^ 2) * b ^ (N + 1) ≤
   2 * S ^ (N + 3)
  calc
   (2 * S ^ 2 + 2 * (N + 1) * w * S + (N + 1) * N * w ^ 2) * b ^ (N + 1)
     = ((2 * S ^ 2 + 2 * (N + 1) * w * S + (N + 1) * N * w ^ 2) * b) * b ^ N:=by
      rw [Nat.pow_add_one]; grind only
   _ ≤ ((2 * S ^ 2 + 2 * N * w * S + N * (N - 1) * w ^ 2) * S) * b ^ N :=
      Nat.mul_le_mul_right _ hstep
   _=S * ((2 * S ^ 2 + 2 * N * w * S + N * (N - 1) * w ^ 2) * b ^ N):=by grind only
   _ ≤ S * (2 * S ^ (N + 2)):=Nat.mul_le_mul_left _ ih
   _=2 * S ^ (N + 3):=by rw [Nat.pow_add_one]; grind only
theorem bernoulli_quadratic_positive (b w N : Nat) :
  (2 * N * w * (b + w) + N * (N - 1) * w ^ 2) * (b + w) ^ N ≤
   (2 * (b + w) ^ 2 + 2 * N * w * (b + w) + N * (N - 1) * w ^ 2) * positive b w N:=by
 have hmiss:=bernoulli_quadratic_miss b w N
 have hpart:=positive_partition b w N
 let P:=2 * (b + w) ^ 2 + 2 * N * w * (b + w) + N * (N - 1) * w ^ 2
 have hsum : P * positive b w N + P * b ^ N =
   (2 * N * w * (b + w) + N * (N - 1) * w ^ 2) * (b + w) ^ N + 2 * (b + w) ^ (N + 2):=by
  calc
   P * positive b w N + P * b ^ N=P * (positive b w N + b ^ N):=by grind only
   _=P * (b + w) ^ N:=by rw [hpart]
   _=(2 * N * w * (b + w) + N * (N - 1) * w ^ 2) * (b + w) ^ N +
      2 * (b + w) ^ (N + 2):=by
      simp only [P,Nat.pow_add_one]
      grind only
 change P * b ^ N ≤ 2 * (b + w) ^ (N + 2) at hmiss
 change (2 * N * w * (b + w) + N * (N - 1) * w ^ 2) * (b + w) ^ N ≤ P * positive b w N
 omega
theorem bernoulli_quadratic_endpoint {N w W Y S C : Nat}
    (hY : 0 < Y) (hC1 : 1 ≤ C) (hw : w ≤ W) (hYS : Y ≤ S)
    (hend : 2 * Y ^ 2 + 2 * N * W * Y + N * (N - 1) * W ^ 2 ≤
      C * (2 * Y ^ 2 + (N - 1) * W * Y)) :
    2 * S ^ 2 + 2 * N * w * S + N * (N - 1) * w ^ 2 ≤
      C * (2 * S ^ 2 + (N - 1) * w * S):=by
  by_cases hW : W=0
  · have hw0 : w = 0 := by omega
    subst hw0
    simp only [Nat.mul_zero,Nat.zero_pow (by decide : 0 < 2),Nat.add_zero]
    have h1 : 1 * (2 * S ^ 2) ≤ C * (2 * S ^ 2):=Nat.mul_le_mul_right (2 * S ^ 2) hC1
    simpa [Nat.one_mul] using h1
  · have hWpos : (0 : Int) < (W : Int) := by omega
    have hSpos : (0 : Int) < (S : Int):=by omega
    have hYpos : (0 : Int) < (Y : Int):=by omega
    let A : Int:=(W : Int) * (S : Int)
    let B : Int:=(w : Int) * (Y : Int)
    let U : Int:=(Y : Int) * (S : Int)
    let k : Int:=((N - 1 : Nat) : Int)
    have hApos : 0 < A:=Int.mul_pos hWpos hSpos
    have hB0 : 0 ≤ B:=Int.mul_nonneg (Int.natCast_nonneg w) (Int.natCast_nonneg Y)
    have hBA : B ≤ A:=by
      have h1 : w * Y ≤ W * S:=Nat.mul_le_mul hw hYS
      simpa [A,B,Int.natCast_mul] using Int.ofNat_le.mpr h1
    have hAB0 : 0 ≤ A - B:=by omega
    have hq0 : (0 : Int) ≤ (C : Int) * (2 * U ^ 2) - 2 * U ^ 2:=by
      have hC' : (0 : Int) ≤ (C : Int) - 1 := by omega
      have hU2 : (0 : Int) ≤ 2 * U ^ 2:=by
        have hU0 : (0 : Int) ≤ U:=Int.mul_nonneg (Int.natCast_nonneg Y) (Int.natCast_nonneg S)
        have hsq : (0 : Int) ≤ U ^ 2:=Int.pow_nonneg hU0
        omega
      have heq : (C : Int) * (2 * U ^ 2) - 2 * U ^ 2=((C : Int) - 1) * (2 * U ^ 2):=by grind
      rw [heq]
      exact Int.mul_nonneg hC' hU2
    have hqA : (0 : Int) ≤
        (C : Int) * (2 * U ^ 2 + k * A * U) -
          (2 * U ^ 2 + 2 * (N : Int) * A * U + (N : Int) * k * A ^ 2):=by
      have hnat : ((2 * Y ^ 2 + 2 * N * W * Y + N * (N - 1) * W ^ 2 : Nat) : Int) ≤
          ((C * (2 * Y ^ 2 + (N - 1) * W * Y) : Nat) : Int):=Int.ofNat_le.mpr hend
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at hnat
      have hS2 : (0 : Int) ≤ (S : Int) ^ 2:=Int.pow_nonneg (Int.natCast_nonneg S)
      have hdiff : (C : Int) * (2 * U ^ 2 + k * A * U) -
            (2 * U ^ 2 + 2 * (N : Int) * A * U + (N : Int) * k * A ^ 2) =
          (S : Int) ^ 2 * ((C : Int) * (2 * (Y : Int) ^ 2 + k * (W : Int) * (Y : Int)) -
            (2 * (Y : Int) ^ 2 + 2 * (N : Int) * (W : Int) * (Y : Int) +
              (N : Int) * k * (W : Int) ^ 2)):=by
        simp only [A,U]
        grind
      rw [hdiff]
      have hsub : (0 : Int) ≤ (C : Int) * (2 * (Y : Int) ^ 2 + k * (W : Int) * (Y : Int)) -
          (2 * (Y : Int) ^ 2 + 2 * (N : Int) * (W : Int) * (Y : Int) +
            (N : Int) * k * (W : Int) ^ 2):=by
        simp only [k]
        grind
      exact Int.mul_nonneg hS2 hsub
    have hconv : A * ((C : Int) * (2 * U ^ 2 + k * B * U) -
          (2 * U ^ 2 + 2 * (N : Int) * B * U + (N : Int) * k * B ^ 2)) =
        (A - B) * ((C : Int) * (2 * U ^ 2) - 2 * U ^ 2) +
        B * ((C : Int) * (2 * U ^ 2 + k * A * U) -
          (2 * U ^ 2 + 2 * (N : Int) * A * U + (N : Int) * k * A ^ 2)) +
        (N : Int) * k * A * B * (A - B):=by
      grind
    have hNk : (0 : Int) ≤ (N : Int) * k :=
      Int.mul_nonneg (Int.natCast_nonneg N) (Int.natCast_nonneg (N - 1))
    have hcurv : (0 : Int) ≤ (N : Int) * k * A * B * (A - B) :=
      Int.mul_nonneg
        (Int.mul_nonneg (Int.mul_nonneg hNk (Int.le_of_lt hApos)) hB0) hAB0
    have hAqB : (0 : Int) ≤ A * ((C : Int) * (2 * U ^ 2 + k * B * U) -
          (2 * U ^ 2 + 2 * (N : Int) * B * U + (N : Int) * k * B ^ 2)):=by
      rw [hconv]
      have h1:=Int.mul_nonneg hAB0 hq0
      have h2:=Int.mul_nonneg hB0 hqA
      omega
    have hqB : (0 : Int) ≤ (C : Int) * (2 * U ^ 2 + k * B * U) -
          (2 * U ^ 2 + 2 * (N : Int) * B * U + (N : Int) * k * B ^ 2):=by
      have h' : A * 0 ≤ A * ((C : Int) * (2 * U ^ 2 + k * B * U) -
          (2 * U ^ 2 + 2 * (N : Int) * B * U + (N : Int) * k * B ^ 2)):=by
        simpa using hAqB
      exact Int.le_of_mul_le_mul_left h' hApos
    have hY2 : (0 : Int) < (Y : Int) ^ 2:=Int.pow_pos hYpos
    have hfac : (C : Int) * (2 * U ^ 2 + k * B * U) -
          (2 * U ^ 2 + 2 * (N : Int) * B * U + (N : Int) * k * B ^ 2) =
        (Y : Int) ^ 2 * ((C : Int) * (2 * (S : Int) ^ 2 + k * (w : Int) * (S : Int)) -
          (2 * (S : Int) ^ 2 + 2 * (N : Int) * (w : Int) * (S : Int) +
            (N : Int) * k * (w : Int) ^ 2)):=by
      simp only [B,U]
      grind
    rw [hfac] at hqB
    have hfinalI : (0 : Int) ≤ (C : Int) * (2 * (S : Int) ^ 2 + k * (w : Int) * (S : Int)) -
        (2 * (S : Int) ^ 2 + 2 * (N : Int) * (w : Int) * (S : Int) +
          (N : Int) * k * (w : Int) ^ 2):=by
      have h' : (Y : Int) ^ 2 * 0 ≤
          (Y : Int) ^ 2 * ((C : Int) * (2 * (S : Int) ^ 2 + k * (w : Int) * (S : Int)) -
            (2 * (S : Int) ^ 2 + 2 * (N : Int) * (w : Int) * (S : Int) +
              (N : Int) * k * (w : Int) ^ 2)):=by
        simpa using hqB
      exact Int.le_of_mul_le_mul_left h' hY2
    have hcast : ((2 * S ^ 2 + 2 * N * w * S + N * (N - 1) * w ^ 2 : Nat) : Int) ≤
        ((C * (2 * S ^ 2 + (N - 1) * w * S) : Nat) : Int):=by
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
      simp only [k] at hfinalI
      grind
    exact Int.ofNat_le.mp hcast
theorem binomExpQ_monotone_quadratic_thin {b w m N W Y C : Nat}
    (hY : 0 < Y) (hN : 0 < N) (hC1 : 1 ≤ C) (hm : m ≤ N) (hw : w ≤ W) (hS : Y ≤ b + w)
    (hend : 2 * Y ^ 2 + 2 * N * W * Y + N * (N - 1) * W ^ 2 ≤
      C * (2 * Y ^ 2 + (N - 1) * W * Y))
    {f : Nat→ Rat} (h0 : f 0=0) (hr : RisingQ f) :
    binomExpQ b w m f ≤ min 1 ((C : Rat) * (m : Rat) / (N : Rat)) * binomExpQ b w N f:=by
  have hSpos : 0 < b + w:=Nat.lt_of_lt_of_le hY hS
  have hpref:=binomExpQ_prefix_growth b w hSpos hm hr
  have hthin : binomExpQ b w m f ≤ ((C : Rat) * (m : Rat) / (N : Rat)) * binomExpQ b w N f:=by
    by_cases hw0 : w=0
    · subst hw0
      unfold binomExpQ
      rw [visitsQ_zero_weight b m h0]
      have hz0 : (0 : Rat) / ((b + 0 : Nat) : Rat) ^ m=0:=by rw [Rat.div_def]; grind
      rw [hz0]
      exact Rat.mul_nonneg
        (by
          rw [Rat.div_def]
          exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
            (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos hN))))
        (binomExpQ_nonneg b 0 N (nonnegQ_of_zero_rising h0 hr))
    · have hwpos : 0 < w:=Nat.pos_of_ne_zero hw0
      have hquadS:=bernoulli_quadratic_endpoint hY hC1 hw hS hend
      have hbp:=bernoulli_quadratic_positive b w N
      let S:=b + w
      let D:=2 * S + (N - 1) * w
      have hDpos : 0 < D:=by
        have : 0 < 2 * S:=by omega
        omega
      have hfactor_lhs : 2 * N * w * S + N * (N - 1) * w ^ 2=N * w * D:=by
        simp only [D]; grind only
      have hfactor_rhs : 2 * S ^ 2 + (N - 1) * w * S=S * D:=by
        simp only [D]; grind only
      have hpos_bound : N * w * S ^ N ≤ C * S * positive b w N:=by
        have h1 : N * w * D * S ^ N ≤ C * (S * D) * positive b w N:=by
          rw [← hfactor_lhs,← hfactor_rhs]
          exact Nat.le_trans hbp (Nat.mul_le_mul_right _ hquadS)
        have h2 : D * (N * w * S ^ N) ≤ D * (C * S * positive b w N):=by grind only
        exact Nat.le_of_mul_le_mul_left h2 hDpos
      have hcond:=visitsQ_conditional_growth b w hm h0 hr
      have hposM:=positive_le_linear b w m
      have hposNq : ((N * w * S ^ N : Nat) : Rat) ≤ ((C * S * positive b w N : Nat) : Rat) :=
        rat_natCast_le hpos_bound
      have hposMq : ((S * positive b w m : Nat) : Rat) ≤ ((m * w * S ^ m : Nat) : Rat) :=
        rat_natCast_le hposM
      simp only [Rat.natCast_mul,Rat.natCast_pow] at hposNq hposMq
      have hvm0 : 0 ≤ VisitsQ b w m f:=visitsQ_nonneg b w m (nonnegQ_of_zero_rising h0 hr)
      have hvN0 : 0 ≤ VisitsQ b w N f:=visitsQ_nonneg b w N (nonnegQ_of_zero_rising h0 hr)
      have hstep1 : (S : Rat) * VisitsQ b w m f * ((N : Rat) * (w : Rat) * (S : Rat) ^ N) ≤
          (S : Rat) * VisitsQ b w m f * ((C : Rat) * (S : Rat) * (positive b w N : Rat)) :=
        Rat.mul_le_mul_of_nonneg_left hposNq
          (Rat.mul_nonneg (Rat.natCast_nonneg (a:=S)) hvm0)
      have hcoeff2 : (0 : Rat) ≤ (C : Rat) * (S : Rat) * (S : Rat) :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=C)) (Rat.natCast_nonneg (a:=S)))
          (Rat.natCast_nonneg (a:=S))
      have hstep2 : (S : Rat) * VisitsQ b w m f *
            ((C : Rat) * (S : Rat) * (positive b w N : Rat)) ≤
          ((C : Rat) * (S : Rat) * (S : Rat)) * ((positive b w m : Rat) * VisitsQ b w N f):=by
        have hc:=Rat.mul_le_mul_of_nonneg_left hcond hcoeff2
        grind
      have hstep3 : ((C : Rat) * (S : Rat) * (S : Rat)) *
            ((positive b w m : Rat) * VisitsQ b w N f) ≤
          ((C : Rat) * (S : Rat)) * ((m : Rat) * (w : Rat) * (S : Rat) ^ m) *
            VisitsQ b w N f:=by
        have hm1:=Rat.mul_le_mul_of_nonneg_left hposMq
          (Rat.mul_nonneg (Rat.natCast_nonneg (a:=C)) (Rat.natCast_nonneg (a:=S)))
        have hm2:=Rat.mul_le_mul_of_nonneg_right hm1 hvN0
        grind
      have hcomb:=Rat.le_trans hstep1 (Rat.le_trans hstep2 hstep3)
      have hSw : (0 : Rat) < (S : Rat) * (w : Rat) :=
        Rat.mul_pos (rat_natCast_pos hSpos) (rat_natCast_pos hwpos)
      have hraw : (N : Rat) * (S : Rat) ^ N * VisitsQ b w m f ≤
          (C : Rat) * (m : Rat) * (S : Rat) ^ m * VisitsQ b w N f:=by
        apply rat_le_of_mul_le_mul_right hSw
        grind
      unfold binomExpQ
      have hSm : (0 : Rat) < (S : Rat) ^ m:=Rat.pow_pos (rat_natCast_pos hSpos)
      have hSN : (0 : Rat) < (S : Rat) ^ N:=Rat.pow_pos (rat_natCast_pos hSpos)
      have hNq : (0 : Rat) < (N : Rat):=rat_natCast_pos hN
      have hcross : VisitsQ b w m f * ((N : Rat) * (S : Rat) ^ N) ≤
          (((C : Rat) * (m : Rat)) * VisitsQ b w N f) * (S : Rat) ^ m:=by grind
      have hdiv:=rat_div_le_div_of_cross hSm (Rat.mul_pos hNq hSN) hcross
      rw [rat_div_mul_div_pos hNq hSN] at hdiv
      exact hdiv
  have hmin : min 1 ((C : Rat) * (m : Rat) / (N : Rat))=1 ∨
      min 1 ((C : Rat) * (m : Rat) / (N : Rat))=(C : Rat) * (m : Rat) / (N : Rat):=by grind
  rcases hmin with heq | heq
  · rw [heq]; grind
  · rw [heq]; exact hthin
end A156.G2.Thinning
end
section
namespace A156.Antichain
def book : List Nat→ Nat→ List (List Nat)
 | [],s=>if s=0 then [[]] else []
 | c :: cs,s=>(List.range (min c s + 1)).flatMap fun j ↦
     (book cs (s-j)).map (j :: ·)
theorem fixed {cs w : List Nat} {s : Nat} (h : w ∈ book cs s) :
    w.length=cs.length∧w.sum=s:=by
  induction cs generalizing w s with
  | nil =>
    by_cases e : s=0 <;> simp [book,e] at h
    subst w
    simp [e]
  | cons c cs ih =>
    rw [book] at h
    obtain ⟨j,hj,m⟩:=List.mem_flatMap.mp h
    obtain ⟨l,hl,rfl⟩:=List.mem_map.mp m
    have jle:=List.mem_range.mp hj
    obtain ⟨a,b⟩:=ih hl
    rw [List.length_cons,List.length_cons,List.sum_cons]
    omega
theorem distinct (cs : List Nat) (s : Nat) : (book cs s).Nodup:=by
 induction cs generalizing s with
 | nil=>by_cases e : s=0 <;> simp [book,e]
 | cons c cs ih =>
   rw [book]
   apply List.pairwise_flatMap.mpr
   constructor
   · intro j _
     apply List.pairwise_map.mpr
     exact List.Pairwise.imp (fun h e ↦ h (List.cons.inj e).2) (ih (s-j))
   · refine List.Pairwise.imp ?_ List.nodup_range
     intro i j ne x hx y hy eq
     obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
     obtain ⟨b,_,rfl⟩:=List.mem_map.mp hy
     exact ne (List.cons.inj eq).1
theorem sum_order {x y : List Nat} (len : x.length=y.length)
    (le : ∀ i < x.length,x.getD i 0 ≤ y.getD i 0) :
    x.sum ≤ y.sum∧(x.sum=y.sum→ x=y):=by
  induction x generalizing y with
  | nil =>
    have : y=[]:=List.eq_nil_of_length_eq_zero len.symm
    subst y
    simp
  | cons a x ih =>
    cases y with
    | nil=>simp at len
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      have h:=le 0 (by simp)
      simp only [List.getD_cons_zero] at h
      have hl (j : Nat) (hj : j < x.length) : x.getD j 0 ≤ y.getD j 0 :=
        le (j+1) (Nat.succ_lt_succ hj)
      obtain ⟨s,e⟩:=ih len hl
      simp only [List.sum_cons]
      refine ⟨by omega,fun k ↦ ?_⟩
      rw [show a=b by omega,e (by omega)]
theorem index {xs : List (List Nat)} {i j n s : Nat} (nd : xs.Nodup)
    (hi : i < xs.length) (hj : j < xs.length)
    (shape : ∀ w ∈ xs,w.length=n∧w.sum=s)
    (le : ∀ k < n,(xs.getD i []).getD k 0 ≤ (xs.getD j []).getD k 0) : i=j:=by
  obtain ⟨li,si⟩:=shape _ (List.getElem_mem hi)
  obtain ⟨lj,sj⟩:=shape _ (List.getElem_mem hj)
  have ei : xs.getD i []=xs[i]:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; rfl
  have ej : xs.getD j []=xs[j]:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]; rfl
  rw [ei,ej] at le
  have eq:=(sum_order (li.trans lj.symm) (fun k hk ↦ le k (by omega))).2 (si.trans sj.symm)
  have pair:=List.pairwise_iff_getElem.mp nd
  by_cases lt : i < j
  · exact False.elim (pair i j hi hj lt eq)
  by_cases gt : j < i
  · exact False.elim (pair j i hj hi gt eq.symm)
  omega
def sample {n : Nat} (m : Nat) (i : Fin n):=i.val * m / n
theorem sample_lt {m n : Nat} (big : n ≤ m) (i : Fin n) : sample m i < m:=by
  have hi:=i.isLt
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr
  rw [Nat.mul_comm m n]
  exact Nat.mul_lt_mul_of_pos_right i.isLt (by omega)
theorem sample_strict {m n : Nat} (big : n ≤ m) {i j : Fin n} (lt : i < j) :
    sample m i < sample m j:=by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr
  rw [Nat.succ_mul]
  have h:=Nat.div_mul_le_self (i.val*m) n
  have p:=Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from lt)
  rw [Nat.succ_mul] at p
  unfold sample
  omega
theorem sample_inj {m n : Nat} (big : n ≤ m) {i j : Fin n} (eq : sample m i=sample m j) :
    i=j:=by
  by_cases lt : i < j
  · have:=sample_strict big lt
    omega
  by_cases gt : j < i
  · have:=sample_strict big gt
    omega
  omega
end A156.Antichain
end
section
namespace A156.Bernstein
abbrev Seq:=Nat→ Rat
def shift (f : Seq) : Seq:=fun i ↦ f (i+1)
def mix (p a b : Rat):=(1-p)*a+p*b
def bin (p : Rat) (f : Seq) : Nat→ Rat
 | 0=>f 0
 | n+1=>mix p (bin p f n) (bin p (shift f) n)
def Window (p : Rat):=0 ≤ p∧p ≤ 1
def Positive (f : Seq) := ∀ j,0 ≤ f j
def Growth (d : Nat) (f : Seq) :=
 ∀ j : Nat,(((j+1 : Nat) : Rat) - (d : Rat)) * f (j+1) ≤ ((j+1 : Nat) : Rat) * f j
theorem affine (p a b : Rat) (f g : Seq) (n : Nat) :
  bin p (fun i ↦ a*f i + b*g i) n=a * bin p f n + b * bin p g n:=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih =>
  rw [bin,bin,bin,ih]
  have e : shift (fun i ↦ a*f i + b*g i)=fun i ↦ a*shift f i + b*shift g i:=rfl
  rw [e,ih]
  unfold mix
  grind
theorem scale (p a : Rat) (f : Seq) (n : Nat) :
  bin p (fun i ↦ a*f i) n=a*bin p f n:=by
 simpa only [Rat.zero_mul,Rat.add_zero] using affine p a 0 f f n
theorem const (p a : Rat) (n : Nat) : bin p (fun _ ↦ a) n=a:=by
 induction n with
 | zero=>rfl
 | succ n ih =>
  rw [bin,show shift (fun _ ↦ a)=(fun _ ↦ a) by rfl,ih]
  unfold mix
  grind
theorem compose (p r : Rat) (f : Seq) (n : Nat) :
  bin p (bin r f) n=bin (p*r) f n:=by
 induction n generalizing f with
 | zero=>rfl
 | succ n ih =>
  have e : shift (bin r f)=fun i ↦ (1-r)*bin r f i + r*bin r (shift f) i:=by
   funext i
   rw [shift,bin]
   rfl
  rw [bin,bin,e,affine,ih,ih]
  unfold mix
  grind
theorem mono {p : Rat} (hp : Window p) (n : Nat) {f g : Seq}
    (h : ∀ j,j ≤ n→ f j ≤ g j) : bin p f n ≤ bin p g n:=by
  induction n generalizing f g with
  | zero=>exact h 0 (Nat.le_refl _)
  | succ n ih =>
    have a:=ih (f:=f) (g:=g) (fun j l ↦ h j (by omega))
    have b:=ih (f:=shift f) (g:=shift g) (fun j l ↦ h (j+1) (by omega))
    have hc : 0 ≤ 1-p:=by have:=hp.2; grind
    have c:=Rat.mul_le_mul_of_nonneg_left a hc
    have d:=Rat.mul_le_mul_of_nonneg_left b hp.1
    rw [bin,bin]
    unfold mix
    grind
theorem nonneg {p : Rat} (hp : Window p) {f : Seq} (hf : Positive f) (n : Nat) :
    0 ≤ bin p f n:=by
  have h:=mono hp n (f:=fun _ ↦ 0) (g:=f) (fun j _ ↦ hf j)
  rwa [const] at h
def count : Nat→ Nat→ Rat
 | 0,_=>1
 | _+1,0=>0
 | d+1,n+1=>count d n + count (d+1) n
theorem count_nonneg (d n : Nat) : 0 ≤ count d n:=by
 induction n generalizing d with
 | zero=>cases d <;> simp [count] <;> decide
 | succ n ih =>
  cases d with
  | zero=>exact show (0 : Rat) ≤ 1 by decide
  | succ d =>
   rw [count]
   have a:=ih d
   have b:=ih (d+1)
   grind
theorem count_pos {d n : Nat} (h : d ≤ n) : 0 < count d n:=by
  induction n generalizing d with
  | zero =>
    rw [show d=0 by omega,count]
    decide
  | succ n ih =>
    cases d with
    | zero=>exact show (0 : Rat) < 1 by decide
    | succ d =>
      rw [count]
      have a:=ih (d:=d) (by omega)
      have b:=count_nonneg (d+1) n
      grind
theorem count_zero {d n : Nat} (h : n < d) : count d n=0:=by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero=>omega
    | succ _=>rfl
  | succ n ih =>
    cases d with
    | zero=>omega
    | succ d =>
      rw [count,ih (show n < d by omega),ih (show n < d+1 by omega),Rat.add_zero]
theorem vertical (d n : Nat) :
  (((n+1 : Nat) : Rat) - (d : Rat)) * count d (n+1) =
   ((n+1 : Nat) : Rat) * count d n:=by
 induction n generalizing d with
 | zero =>
  cases d with
  | zero=>decide +kernel
  | succ d =>
   cases d with
   | zero=>decide +kernel
   | succ d =>
    rw [count_zero (by omega),count_zero (by omega),Rat.mul_zero,Rat.mul_zero]
 | succ n ih =>
  cases d with
  | zero=>simp [count]; grind
  | succ d =>
   have a:=ih d
   have b:=ih (d+1)
   rw [count]
   have e : count (d+1) (n+1)=count d n + count (d+1) n:=by rw [count]
   simp only [Rat.natCast_add,show ((1 : Nat) : Rat)=1 by rfl] at a b ⊢
   grind
theorem moment (p : Rat) (d n : Nat) : bin p (count d) n=count d n * p^d:=by
 induction n generalizing d with
 | zero =>
  cases d with
  | zero=>rw [bin,count,Rat.pow_zero,Rat.mul_one]
  | succ d=>rw [bin,count,Rat.zero_mul]
 | succ n ih =>
  cases d with
  | zero =>
   have eq : count 0=fun _ ↦ 1:=by funext x; rw [count]
   rw [eq,const,Rat.pow_zero,Rat.mul_one]
  | succ d =>
   have eq : shift (count (d+1))=fun i ↦ 1*count d i + 1*count (d+1) i:=by
    funext i
    rw [shift,count,Rat.one_mul,Rat.one_mul]
   rw [bin,eq,affine,ih,ih,count,Rat.pow_succ]
   unfold mix
   grind
theorem next {f : Seq} {d n : Nat}
    (h : (((n+1 : Nat) : Rat) - (d : Rat)) * f (n+1) ≤ ((n+1 : Nat) : Rat) * f n) :
    f (n+1) * count d n ≤ count d (n+1) * f n:=by
  have v:=vertical d n
  have p : (0 : Rat) < (n+1 : Nat):=Rat.natCast_pos.mpr (Nat.succ_pos _)
  apply Rat.le_of_mul_le_mul_left _ p
  have j:=Rat.mul_le_mul_of_nonneg_right h (count_nonneg d (n+1))
  calc
    _=(((n+1 : Nat) : Rat) * count d n) * f (n+1):=by grind
    _=((((n+1 : Nat) : Rat) - (d : Rat)) * f (n+1)) * count d (n+1):=by
      rw [← v]
      grind
    _ ≤ _:=Rat.le_trans j (by grind)
theorem relative {f : Seq} (hf : Positive f) {d n : Nat}
    (h : ∀ i : Nat,i < n→
      (((i+1 : Nat) : Rat) - (d : Rat)) * f (i+1) ≤ ((i+1 : Nat) : Rat) * f i)
    (j : Nat) (hj : j ≤ n) : f n * count d j ≤ count d n * f j:=by
  induction n with
  | zero =>
    rw [show j=0 by omega,Rat.mul_comm]
    exact Rat.le_refl
  | succ n ih =>
    by_cases atEnd : j=n+1
    · rw [atEnd,Rat.mul_comm]
      exact Rat.le_refl
    by_cases lt : j < d
    · rw [count_zero lt,Rat.mul_zero]
      exact Rat.mul_nonneg (count_nonneg _ _) (hf _)
    have a:=ih (fun i e ↦ h i (by omega)) (by omega)
    have b:=next (h n (Nat.lt_succ_self _))
    apply Rat.le_of_mul_le_mul_right _ (count_pos (by omega : d ≤ n))
    calc
      _=(f (n+1) * count d n) * count d j:=by grind
      _ ≤ (count d (n+1) * f n) * count d j :=
        Rat.mul_le_mul_of_nonneg_right b (count_nonneg _ _)
      _=count d (n+1) * (f n * count d j):=by grind
      _ ≤ count d (n+1) * (count d n * f j) :=
        Rat.mul_le_mul_of_nonneg_left a (count_nonneg _ _)
      _=_:=by grind
theorem finite {p : Rat} (hp : Window p) {f : Seq} (hf : Positive f) {n d : Nat}
    (dn : d ≤ n) (h : ∀ i : Nat,i < n→
      (((i+1 : Nat) : Rat) - (d : Rat)) * f (i+1) ≤ ((i+1 : Nat) : Rat) * f i) :
    p^d * f n ≤ bin p f n:=by
  have z:=mono hp n (f:=fun i ↦ f n * count d i) (g:=fun i ↦ count d n * f i)
    (relative hf h)
  rw [scale,scale,moment] at z
  apply Rat.le_of_mul_le_mul_left _ (count_pos dn)
  apply Rat.le_trans _ z
  grind
theorem reduced {f : Seq} (hf : Positive f) {d : Nat} (h : Growth d f) (n : Nat) :
    ∀ i : Nat,i < n→
      (((i+1 : Nat) : Rat) - (min d n : Nat)) * f (i+1) ≤ ((i+1 : Nat) : Rat) * f i:=by
  intro i hi
  by_cases e : d ≤ n
  · rw [Nat.min_eq_left e]
    exact h i
  rw [Nat.min_eq_right (by omega : n ≤ d)]
  have le:=Rat.natCast_le_natCast.mpr (show i+1 ≤ n by omega)
  have a:=Rat.mul_le_mul_of_nonneg_right le (hf (i+1))
  have b:=Rat.mul_nonneg (show (0 : Rat) ≤ (i+1 : Nat) from Rat.natCast_nonneg) (hf i)
  grind
theorem thin {p : Rat} (hp : Window p) {f : Seq} (hf : Positive f)
    {d : Nat} (h : Growth d f) (n : Nat) :
    p^(min d n) * f n ≤ bin p f n :=
  finite hp hf (Nat.min_le_right _ _) (reduced hf h n)
theorem power {p : Rat} (hp : Window p) (n : Nat) : 0 ≤ p^n:=by
  induction n with
  | zero=>rw [Rat.pow_zero]; decide
  | succ n ih=>rw [Rat.pow_succ]; exact Rat.mul_nonneg ih hp.1
theorem less {p : Rat} (hp : Window p) {k d : Nat} (h : k ≤ d) : p^d ≤ p^k:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  induction n with
  | zero=>exact Rat.le_refl
  | succ n ih =>
    rw [Nat.add_succ,Rat.pow_succ]
    have a:=Rat.mul_le_mul_of_nonneg_left hp.2 (power hp (k+n))
    rw [Rat.mul_one] at a
    exact Rat.le_trans a ih
theorem uniform {p : Rat} (hp : Window p) {f : Seq} (hf : Positive f) {d : Nat}
    (h : Growth d f) (n : Nat) : p^d * f n ≤ bin p f n :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (less hp (Nat.min_le_left d n)) (hf n))
    (thin hp hf h n)
theorem varying {p r : Rat} (hp : Window p) (hr : Window r)
    {f : Seq} (hf : Positive f) {d : Nat} (h : Growth d f) (n : Nat) :
    bin p (fun j ↦ r^(min d j) * f j) n ≤ bin (p*r) f n:=by
  rw [← compose]
  exact mono hp n (fun j _ ↦ thin hr hf h j)
theorem transfer {p r : Rat} (hp : Window p) (hr : Window r)
    {f : Seq} (hf : Positive f) {d : Nat} (h : Growth d f) (n : Nat) :
    r^d * bin p f n ≤ bin (p*r) f n:=by
  rw [← compose,← scale]
  exact mono hp n (fun j _ ↦ uniform hr hf h j)
def saving (r : Rat) (d : Nat) (f : Seq) (j : Nat) :=
 (r^(min d j) - r^d) * f j
theorem saving_nonneg {r : Rat} (hr : Window r) {f : Seq} (hf : Positive f) (d : Nat) :
    Positive (saving r d f):=by
  intro j
  have a:=less hr (Nat.min_le_left d j)
  exact Rat.mul_nonneg (by grind) (hf j)
theorem with_saving {p r : Rat} (hp : Window p) (hr : Window r)
    {f : Seq} (hf : Positive f) {d : Nat} (h : Growth d f) (n : Nat) :
    r^d * bin p f n + bin p (saving r d f) n ≤ bin (p*r) f n:=by
  have a:=affine p (r^d) 1 f (saving r d f) n
  rw [Rat.one_mul] at a
  have b : (fun i ↦ r^d * f i + 1*saving r d f i)=fun i ↦ r^(min d i) * f i:=by
    funext i
    rw [saving]
    grind
  rw [← a,b]
  exact varying hp hr hf h n
end A156.Bernstein
end
section
namespace A156.BitSuffix
def taken {d : Nat} (k : Nat) (x : Fin (2^d)):=x.val / 2^k
def Bits {d : Nat} (k : Nat) (x y : Fin (2^d)) : Prop :=
  ∀ i : Fin d,k ≤ i.val→ x.val / 2^i.val % 2=y.val / 2^i.val % 2
theorem empty {d k : Nat} (h : d ≤ k) (x : Fin (2^d)) : taken k x=0 :=
  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))
theorem extend {d k : Nat} {x y : Fin (2^d)} (h : taken k x=taken k y) :
    Bits k x y:=by
  intro i hi
  have e:=congrArg (fun a ↦ a / 2^(i.val-k) % 2) h
  simpa only [taken,Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.add_sub_of_le hi] using e
theorem reconstruct {d : Nat} {x y : Fin (2^d)} (j k : Nat) (t : d ≤ k+j)
    (h : Bits k x y) : taken k x=taken k y:=by
  induction j generalizing k with
  | zero=>rw [empty (by omega : d ≤ k),empty (by omega : d ≤ k)]
  | succ j ih =>
    by_cases a : k < d
    · have b := ih (k+1) (by omega) (fun i hi ↦ h i (by omega))
      have c : x.val / 2^k % 2=y.val / 2^k % 2:=h ⟨k,a⟩ (Nat.le_refl _)
      simp only [taken,Nat.pow_succ,← Nat.div_div_eq_div_mul] at b
      unfold taken
      omega
    · rw [empty (by omega : d ≤ k),empty (by omega : d ≤ k)]
theorem suffix {d : Nat} (k : Nat) (x y : Fin (2^d)) :
    taken k x=taken k y ↔ Bits k x y :=
  ⟨extend,reconstruct d k (by omega)⟩
theorem cut (d k : Nat) (x y : Fin (2^d)) :
   taken (min k d) x=taken (min k d) y ↔ Bits k x y:=by
 by_cases h : k ≤ d
 · rw [Nat.min_eq_left h,suffix]
 · rw [Nat.min_eq_right (by omega : d ≤ k),suffix]
   exact ⟨fun _ i t ↦ by omega,fun _ i t ↦ by omega⟩
end A156.BitSuffix
end
section
namespace Candidate.Scheme.A156.ClipMass
def total (f : Nat→ Rat) : Nat→ Rat
 | 0=>0
 | n + 1=>total f n + f n
def spanSum (f : Nat→ Rat) (a b : Nat):=total (fun k=>f (a+k)) (b-a)
theorem agree {f g : Nat→ Rat} {n : Nat} (h : ∀ q < n,f q=g q) :
    total f n=total g n:=by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [total,total,ih (fun j hj=>h j (by omega)),h n (by omega)]
theorem split {a b : Nat} (h : a ≤ b) (f : Nat→ Rat) :
    total f b=total f a + spanSum f a b:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  unfold spanSum
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero=>rw [Nat.add_zero,total,Rat.add_zero]
  | succ d ih =>
    rw [← Nat.add_assoc,total,total,ih,Rat.add_assoc]
theorem vanishes {f : Nat→ Rat} {a : Nat} (h : ∀ q < a,f q=0) :
    total f a=0:=by
  induction a with
  | zero=>rfl
  | succ a ih =>
    rw [total,ih (fun q hq=>h q (by omega)),h a (by omega),Rat.add_zero]
theorem span_add {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (f : Nat→ Rat) :
    spanSum f a c=spanSum f a b + spanSum f b c:=by
  have h1:=split hab f
  have h2:=split hbc f
  have h3:=split (Nat.le_trans hab hbc) f
  grind
theorem scale (w : Nat→ Rat) (t : Rat) (n : Nat) :
  total (fun q=>w q * t) n=total w n * t:=by
 induction n with
 | zero=>rw [total,total,Rat.zero_mul]
 | succ n ih=>rw [total,total,ih,Rat.add_mul]
theorem span_le {a b : Nat} {f g : Nat→ Rat} (h : ∀ q,a ≤ q→ q < b→ f q ≤ g q) :
    spanSum f a b ≤ spanSum g a b:=by
  unfold spanSum
  suffices aux : ∀ k ≤ b-a,total (fun j=>f (a+j)) k ≤ total (fun j=>g (a+j)) k from
    aux _ (Nat.le_refl _)
  intro k
  induction k with
  | zero=>intro _; exact Rat.le_refl
  | succ k ih =>
    intro hk
    rw [total,total]
    have h₁ := ih (by omega)
    have h₂ := h (a+k) (by omega) (by omega)
    grind
theorem mass_left {n k : Nat} (w : Nat→ Rat) (h : k ≤ n) (unit : total w n=1) :
    spanSum w k n=1 - total w k:=by
  have h1:=split h w
  grind
def capped (w f : Nat→ Rat) (c : Nat) :=
 total (fun q=>w q * f q) c + (1 - total w c) * f c
theorem plateau {n c : Nat} (w f : Nat→ Rat)
    (h : c ≤ n) (unit : total w n=1) (flat : ∀ q,c ≤ q→ f q=f c) :
    total (fun q=>w q * f q) n=capped w f c:=by
  unfold capped
  rw [split h,← mass_left w h unit]
  apply congrArg (_ + ·)
  unfold spanSum
  rw [← scale]
  apply agree
  intro k _
  dsimp only
  rw [flat (c+k) (by omega)]
theorem finite_upper {a k n : Nat} (w f : Nat→ Rat) (t : Rat)
    (hak : a ≤ k) (hkn : k ≤ n) (unit : total w n=1)
    (nn : ∀ q,k ≤ q→ q < n→ 0 ≤ w q) (ub : ∀ q,k ≤ q→ q < n→ f q ≤ t) :
    spanSum (fun q=>w q * f q) a n ≤
      spanSum (fun q=>w q * f q) a k + (1 - total w k) * t:=by
  rw [span_add hak hkn,← mass_left w hkn unit]
  apply Rat.add_le_add_left.mpr
  have bound:=span_le (a:=k) (b:=n) (f:=fun q=>w q * f q) (g:=fun q=>w q * t)
    (fun q hq hqn=>Rat.mul_le_mul_of_nonneg_left (ub q hq hqn) (nn q hq hqn))
  unfold spanSum at *
  rw [scale] at bound
  exact bound
end Candidate.Scheme.A156.ClipMass
end
section
namespace Candidate.Scheme.A156.ClipMean
open Candidate.Scheme.A156.ClipMass
def row (w f : Nat→ Rat) :=
 spanSum (fun q=>w q * f q) 1 28 + (1 - total w 28) * f 28
theorem compress {n : Nat} (w f : Nat→ Rat)
    (h : 28 ≤ n+1) (unit : total w (n+1)=1)
    (start : f 0=0) (stops : ∀ q,28 ≤ q→ f q=f 28) :
    total (fun q=>w q * f q) (n+1)=row w f:=by
  rw [plateau w f h unit stops]
  unfold capped row
  have small : total (fun q=>w q * f q) 1=0:=by
    apply vanishes
    intro q hq
    rw [show q=0 by omega,start,Rat.mul_zero]
  rw [split (a:=1) (by decide : 1 ≤ 28) (fun q=>w q * f q),small,Rat.zero_add]
theorem row_le (w f g : Nat→ Rat) (nn : ∀ q,1 ≤ q→ q < 28→ 0 ≤ w q)
   (residual : total w 28 ≤ 1) (bound : ∀ q,1 ≤ q→ q ≤ 28→ f q ≤ g q) :
   row w f ≤ row w g:=by
 have hlo:=span_le (f:=fun q=>w q * f q) (g:=fun q=>w q * g q)
   (a:=1) (b:=28) (fun q l r =>
      Rat.mul_le_mul_of_nonneg_left (bound q l (Nat.le_of_lt r)) (nn q l r))
 have hhi := Rat.mul_le_mul_of_nonneg_left (bound 28 (by decide) (by decide))
   (show 0 ≤ 1 - total w 28 by grind)
 exact Rat.le_trans (Rat.add_le_add_right.mpr hlo) (Rat.add_le_add_left.mpr hhi)
theorem weighted (w f g : Nat→ Rat) (α : Rat) (hα : 0 ≤ α)
   (unit : total w (1101660160000+1)=1)
   (start : f 0=0) (stops : ∀ q,28 ≤ q→ f q=f 28)
   (nn : ∀ q,1 ≤ q→ q < 28→ 0 ≤ w q) (residual : total w 28 ≤ 1)
   (bound : ∀ q,1 ≤ q→ q ≤ 28→ f q ≤ g q) :
   α * total (fun q=>w q * f q) (1101660160000+1) = α * row w f ∧
   α * row w f ≤ α * row w g :=
 ⟨congrArg (α * ·) (compress w f (by decide) unit start stops),
   Rat.mul_le_mul_of_nonneg_left (row_le w f g nn residual bound) hα⟩
end Candidate.Scheme.A156.ClipMean
end
section
namespace Candidate.Scheme.A156.ClipMargin
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipMean
def small (D α x : Rat):=if α * x ≤ 2 * D then (α * x)^2 / (4 * D) else 0
def large (D α x : Rat):=if α * x ≤ 2 * D then 0 else α * x - D
theorem split_price (D α x : Rat) :
  (if α * x ≤ 2 * D then (α * x)^2 / (4 * D) else α * x - D) =
   small D α x + large D α x:=by
 unfold small large
 split <;> simp only [Rat.add_zero,Rat.zero_add]
theorem split_mean {Ω : Type} (avg : (Ω → Rat)→ Rat)
    (add : ∀ f g,avg (fun x=>f x + g x)=avg f + avg g)
    (D α : Rat) (x : Ω → Rat) :
    avg (fun y=>if α * x y ≤ 2 * D then (α * x y)^2 / (4 * D) else α * x y - D) =
      avg (fun y=>small D α (x y)) + avg (fun y=>large D α (x y)):=by
  rw [← add]
  exact congrArg avg (funext (fun y=>split_price D α (x y)))
theorem compress_mean (w f lo hi : Nat→ Rat)
   (unit : total w (1101660160000+1)=1)
   (start : f 0=0) (stops : ∀ q,28 ≤ q→ f q=f 28)
   (parts : ∀ q,1 ≤ q→ q ≤ 28→ f q=lo q + hi q) :
   total (fun q=>w q * f q) (1101660160000+1)=row w (fun q=>lo q + hi q):=by
 rw [compress w f (by decide) unit start stops]
 unfold row
 rw [parts 28 (by decide) (by decide)]
 apply congrArg (· + _)
 apply agree
 intro k hk
 dsimp only
 rw [parts (1+k) (by omega) (by omega)]
end Candidate.Scheme.A156.ClipMargin
end
section
namespace Candidate.Scheme.A156.ClipTail
open Candidate.Scheme.A156.ClipMass
def tail (w d : Nat→ Rat) (n : Nat) :=
 spanSum (fun q=>w q * (d q - d 28)) 29 (n+1)
def upper (w d : Nat→ Rat) (k : Nat) :=
 spanSum (fun q=>w q * (d q - d 28)) 29 k + (1 - total w k) * (1 - d 28)
theorem reduction {n : Nat} (w d b : Nat→ Rat) (h : 28 ≤ n)
    (low : ∀ q,q ≤ 28→ b q=d q)
    (high : ∀ q,28 ≤ q→ b q=b 28) :
    total (fun q=>w q * (d q - b q)) (n+1)=tail w d n:=by
  rw [split (a:=29) (by omega : 29 ≤ n+1)]
  have hz : total (fun q=>w q * (d q - b q)) 29=0:=by
    apply vanishes
    intro q hq
    rw [low q (by omega),Rat.sub_self,Rat.mul_zero]
  rw [hz,Rat.zero_add]
  unfold tail spanSum
  apply agree
  intro j _
  dsimp only
  rw [high (29+j) (by omega),low 28 (Nat.le_refl _)]
theorem to_finite {n k : Nat} (w d : Nat→ Rat) (hk : 29 ≤ k) (hn : k ≤ n+1)
    (unit : total w (n+1)=1)
    (nn : ∀ q,k ≤ q→ q < n+1→ 0 ≤ w q)
    (bound : ∀ q,k ≤ q→ q < n+1→ d q ≤ 1) :
    tail w d n ≤ upper w d k:=by
  refine finite_upper w (fun q=>d q - d 28) (1 - d 28) hk hn unit nn ?_
  intro q hq hs
  have h:=bound q hq hs
  grind
end Candidate.Scheme.A156.ClipTail
end
section
namespace A156.ClipUnits
def price (D x : Rat):=if x ≤ 2 * D then x^2 / (4 * D) else x - D
def charge (d t : Nat) : Nat :=
 if t ≤ d then t*t else d*d + 2*d*(t-d)
def slope (c D : Rat):=c / (2 * D)
def units (c D : Rat) (b : Nat) :=
 charge (slope c D).den ((slope c D).num.toNat * b)
def scale (c D : Rat):=D / ((slope c D).den * ((slope c D).den : Rat))
theorem cancel {d x y : Rat} (hd : 0 < d) (h : x*d=y*d) : x=y:=by
  apply Rat.le_antisymm
  · exact Rat.le_of_mul_le_mul_right (by rw [h]; exact Rat.le_refl) hd
  · exact Rat.le_of_mul_le_mul_right (by rw [h]; exact Rat.le_refl) hd
theorem low_iff {D x : Rat} (hD : 0 < D) {d t : Nat} (hd : 0 < d)
    (h : x * d=2 * D * t) : x ≤ 2 * D ↔ t ≤ d:=by
  have hp : (0 : Rat) < d:=Rat.natCast_pos.mpr hd
  have hn : (0 : Rat) < 2 * D:=by grind
  rw [← Rat.natCast_le_natCast]
  constructor
  · intro a
    have b:=Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt hp)
    rw [h,Rat.mul_comm (2 * D),Rat.mul_comm (2 * D)] at b
    exact Rat.le_of_mul_le_mul_right b hn
  · intro a
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [h]
    exact Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt hn)
theorem cleared {D x : Rat} (hD : 0 < D) {d t : Nat} (hd : 0 < d)
    (h : x * d=2 * D * t) :
    price D x * ((d : Rat) * d)=D * (charge d t : Rat):=by
  have iff' := low_iff hD hd h
  rw [price,charge]
  by_cases lo : t ≤ d
  · rw [if_pos (iff'.mpr lo),if_pos lo,Rat.natCast_mul]
    have pos : 0 < 4 * D:=by grind
    apply cancel pos
    have div:=Rat.div_mul_cancel (a:=x^2) (Rat.ne_of_gt pos)
    have sq : x^2=x*x:=by rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    calc
      _=x^2 * ((d : Rat) * d):=by rw [← div]; grind
      _=(x * d) * (x * d):=by rw [sq]; grind
      _=_:=by rw [h]; grind
  · rw [if_neg (mt iff'.mp lo),if_neg lo]
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    have e:=congrArg (fun n : Nat ↦ (n : Rat)) (Nat.add_sub_of_le (by omega : d ≤ t))
    simp only [Rat.natCast_add] at e
    rw [← e] at h
    grind
theorem factor {c D : Rat} (hc : 0 ≤ c) (hD : 0 < D) (b : Nat) :
    c * (b : Rat) * (slope c D).den=2 * D * (((slope c D).num.toNat * b : Nat) : Rat):=by
  let r:=slope c D
  have pos : 0 < 2 * D:=by grind
  have nn : 0 ≤ r:=by
    rw [show r=c / (2*D) from rfl,Rat.div_def]
    exact Rat.mul_nonneg hc (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  have e:=Rat.num_divInt_den r
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
  have ne:=Rat.ne_of_gt (Rat.natCast_pos.mpr r.den_pos)
  have cast : (r.num.toNat : Rat)=(r.num : Rat):=by
    rw [← Rat.intCast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr nn)]
  have a : r * r.den=(r.num : Rat):=by
    have z:=Rat.div_mul_cancel (a:=(r.num : Rat)) ne
    rwa [e] at z
  have v : r * (2 * D)=c:=Rat.div_mul_cancel (Rat.ne_of_gt pos)
  change c * (b : Rat) * r.den=2 * D * ((r.num.toNat * b : Nat) : Rat)
  rw [Rat.natCast_mul,cast,← a,← v]
  grind
theorem exact_price {c D : Rat} (hc : 0 ≤ c) (hD : 0 < D) (b : Nat) :
    price D (c * b)=scale c D * (units c D b : Rat):=by
  let d : Rat:=(slope c D).den
  have hp : 0 < d:=Rat.natCast_pos.mpr (slope c D).den_pos
  have h:=cleared hD (slope c D).den_pos (factor hc hD b)
  apply cancel (Rat.mul_pos hp hp)
  have z : scale c D * (d*d)=D:=Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hp hp))
  change price D (c * b) * (d*d)=D * (units c D b : Rat) at h
  rw [h,← z]
  grind
end A156.ClipUnits
end
section
namespace A156.Deletion
theorem contract {x y f d a b c t r : Rat}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f) (hr : 0 ≤ r)
    (ha : 0 < a) (hc : 0 < c)
    (grow : a*d ≤ b*f) (balance : x*t=y*b*c) (gap : (r+1)*t ≤ r*a*c) :
    (r+1)*(y*d) ≤ r*(x*f):=by
  have nn:=Rat.mul_nonneg (show 0 ≤ r+1 by grind) (Rat.mul_nonneg hy (Rat.le_of_lt hc))
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos ha hc)
  calc
    (r+1)*(y*d)*(a*c)=((r+1)*(y*c))*(a*d):=by grind
    _ ≤ ((r+1)*(y*c))*(b*f):=Rat.mul_le_mul_of_nonneg_left grow nn
    _=(r+1)*(y*b*c)*f:=by grind
    _=((r+1)*t)*(x*f):=by rw [← balance]; grind
    _ ≤ r*a*c*(x*f):=Rat.mul_le_mul_of_nonneg_right gap (Rat.mul_nonneg hx hf)
    _=r*(x*f)*(a*c):=by grind
theorem gap_nat {k q r w n s y : Nat} (cut : k ≤ q) (floor : y ≤ s)
    (h : (r+1)*n*w ≤ r*(k+1-46)*(y-w)) :
    (r+1)*((n-q)*w) ≤ r*(q+1-46)*(s-w):=by
  rw [← Nat.mul_assoc]
  refine Nat.le_trans ?_ (Nat.le_trans h ?_)
  · exact Nat.mul_le_mul_right w (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left r (by omega)) (by omega)
theorem gap_rat {k q r w n s y : Nat} (cut : k ≤ q) (floor : y ≤ s)
    (h : (r+1)*n*w ≤ r*(k+1-46)*(y-w)) :
    ((r : Rat)+1) * (((n-q : Nat) : Rat) * (w : Rat)) ≤
      (r : Rat) * ((q+1-46 : Nat) : Rat) * ((s-w : Nat) : Rat):=by
  have b:=Rat.natCast_le_natCast.mpr (gap_nat cut floor h)
  simpa only [Rat.natCast_mul,Rat.natCast_add,show ((1 : Nat) : Rat)=1 by rfl] using b
end A156.Deletion
end
section
namespace A156.CountRatio
def Fits (a b : Rat) (n m : Nat) :=
 (n : Int) * (b / a).den ≤ (b / a).num * (m : Int)
theorem clear (r : Rat) : r * r.den=(r.num : Rat):=by
 have h:=Rat.num_divInt_den r
 rw [Rat.divInt_eq_div,Rat.intCast_natCast] at h
 have pos : (0 : Rat) < r.den:=Rat.natCast_pos.mpr r.den_pos
 have v:=Rat.div_mul_cancel (a:=(r.num : Rat))
  (show (r.den : Rat) ≠ 0 by grind)
 rwa [h] at v
theorem scale {c : Rat} (hc : 0 < c) (a b : Rat) :
    a ≤ b ↔ a*c ≤ b*c :=
  ⟨fun h ↦ Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc),
   fun h ↦ Rat.le_of_mul_le_mul_right h hc⟩
theorem swap (r s t : Rat) : r * s * t=r * t * s:=by grind
theorem count {a : Rat} (ha : 0 < a) (b : Rat) (n m : Nat) :
    a * (n : Rat) ≤ b * (m : Rat) ↔ Fits a b n m:=by
  have div:=Rat.div_mul_cancel (a:=b) (show a ≠ 0 by grind)
  have h : b * (m : Rat)=((b / a) * (m : Rat)) * a:=by
    rw [swap,div]
  rw [Rat.mul_comm a,h,← scale ha]
  have hp : (0 : Rat) < (b / a).den:=Rat.natCast_pos.mpr (b / a).den_pos
  rw [scale hp,swap (b / a),clear,Fits,← Rat.intCast_le_intCast]
  simp only [Rat.intCast_mul,Rat.intCast_natCast]
end A156.CountRatio
end
section
namespace A156.Deletion
open scoped Classical
variable {A : Type} {n k : Nat}
def omitAt (j : Fin (n+1)) (H : Fin (n+1)→ A) (i : Fin n) : A :=
 H ⟨if i.val < j.val then i.val else i.val+1,by split <;> omega⟩
theorem survives (H : Fin (n+1)→ A) (i j : Fin (n+1)) (ne : i ≠ j) :
   ∃ r,omitAt j H r=H i:=by
 by_cases h : i.val < j.val
 · refine ⟨⟨i.val, by omega⟩, ?_⟩
   apply congrArg H
   exact Fin.ext (if_pos h)
 · refine ⟨⟨i.val-1, by omega⟩, ?_⟩
   apply congrArg H
   apply Fin.ext
   change (if i.val-1 < j.val then i.val-1 else i.val-1+1)=i.val
   split <;> omega
theorem omit_first (x : A) (H : Fin n→ A) : omitAt 0 (Fin.cases x H)=H:=by
 funext i
 change Fin.cases x H ⟨if i.val < 0 then i.val else i.val+1,_⟩=H i
 simp only [Nat.not_lt_zero,if_false]
 exact Fin.cases_succ _
theorem omit_later (j : Fin (n+1)) (x : A) (H : Fin (n+1)→ A) :
  omitAt j.succ (Fin.cases x H)=Fin.cases x (omitAt j H):=by
 funext i
 cases i using Fin.cases with
 | zero =>
  simp only [omitAt,Fin.val_zero,Fin.val_succ,Nat.zero_lt_succ,if_true,Fin.cases_zero]
  rfl
 | succ i =>
  rw [Fin.cases_succ]
  have e (a : Fin (n+1)) : Fin.cases x H a.succ=H a:=Fin.cases_succ _
  unfold omitAt
  rw [← e]
  apply congrArg (Fin.cases x H)
  apply Fin.ext
  simp only [Fin.val_succ,Nat.succ_lt_succ_iff]
  split <;> rfl
def Hits (H : Fin n→ A) (P : Fin k→ A→ Prop) := ∀ i,∃ j,P i (H j)
theorem support (H : Fin (n+1)→ A) (P : Fin k→ A→ Prop) (h : Hits H P) :
  ∃ s : List (Fin (n+1)),s.length=k ∧ ∀ j,j ∉ s→ Hits (omitAt j H) P:=by
 let w (i : Fin k):=Classical.choose (h i)
 refine ⟨(List.finRange k).map w,by simp,?_⟩
 intro j hj i
 have ne : w i ≠ j:=fun e ↦ hj (List.mem_map.mpr ⟨i,List.mem_finRange i,e⟩)
 obtain ⟨r,hr⟩:=survives H (w i) j ne
 exact ⟨r,hr.symm ▸ Classical.choose_spec (h i)⟩
noncomputable def count (P : Fin n→ Prop) :=
 ((List.finRange n).filter (fun i ↦ decide (P i))).length
theorem count_lower (P : Fin n→ Prop) (s : List (Fin n)) (h : ∀ j,j ∉ s→ P j) :
   n ≤ s.length + count P:=by
 let ok:=(List.finRange n).filter (fun i ↦ decide (P i))
 have incl : List.finRange n ⊆ s ++ ok:=by
   intro j hj
   apply List.mem_append.mpr
   by_cases ex : j ∈ s
   · exact .inl ex
   · exact .inr (List.mem_filter.mpr ⟨hj,decide_eq_true (h j ex)⟩)
 have d:=(List.nodup_finRange _).length_le_of_subset incl
 rwa [List.length_finRange,List.length_append] at d
end A156.Deletion
end
section
namespace A156.OneVisit
theorem other (x : Nat) (b : Fin 2) :
  (2*x+b.val)%2053 ≠ (2*x+(1-b.val))%2053:=by
 have:=b.isLt
 omega
theorem parent {x y : Nat} {b c : Fin 2} (hx : x < 2053) (hy : y < 2053)
    (path : (2*x+b.val)%2053=(2*y+c.val)%2053)
    (other : (2*x+(1-b.val))%2053=(2*y+(1-c.val))%2053) :
    x=y∧b=c:=by
  have hb:=b.isLt
  have hc:=c.isLt
  omega
end A156.OneVisit
end
section
namespace A156.FiniteSieve
variable {A : Type} {n k : Nat}
def Inside (B : A→ Prop) (H : Fin n→ A) := ∀ i,B (H i)
def Covers (ps : List (A→ Prop)) (H : Fin n→ A) := ∀ p ∈ ps,∃ j,p (H j)
def Event (B : A→ Prop) (ps : List (A→ Prop)) (H : Fin n→ A) :=
 Inside B H∧Covers ps H
def without (B p : A→ Prop) : A→ Prop:=fun x ↦ B x ∧ ¬ p x
theorem inside_step (B : A→ Prop) (x : A) (H : Fin n→ A) :
   Inside B (Fin.cases x H) ↔ B x∧Inside B H:=by
 constructor
 · intro h
   exact ⟨h 0,fun j ↦ h j.succ⟩
 · rintro ⟨h,t⟩ i
   cases i using Fin.cases with
   | zero=>exact h
   | succ j=>exact t j
theorem covers_append (u v : List (A→ Prop)) (H : Fin n→ A) :
  Covers (u ++ v) H ↔ Covers u H∧Covers v H:=by
 simp only [Covers,List.mem_append]
 grind
theorem covers_group (P : Fin k→ A→ Prop) (H : Fin n→ A) :
   Covers ((List.finRange k).map P) H ↔ Deletion.Hits H P:=by
 constructor
 · intro h i
   exact h _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
 · intro h p hp
   obtain ⟨j,_,rfl⟩:=List.mem_map.mp hp
   exact h j
theorem event_cons (B p : A→ Prop) (ps : List (A→ Prop)) (H : Fin n→ A) :
   Event B (p :: ps) H ↔ Event B ps H∧(∃ j,p (H j)):=by
 constructor
 · rintro ⟨h,c⟩
   exact ⟨⟨h,fun q hq ↦ c q (List.mem_cons_of_mem _ hq)⟩,c p List.mem_cons_self⟩
 · rintro ⟨⟨h,c⟩,hit⟩
   refine ⟨h,?_⟩
   intro q hq
   rcases List.mem_cons.mp hq with rfl | m
   · exact hit
   · exact c q m
theorem event_without (B p : A→ Prop) (ps : List (A→ Prop)) (H : Fin n→ A) :
  Event (without B p) ps H ↔ Event B ps H ∧ ¬ (∃ j,p (H j)):=by
 simp only [Event,Inside,without]
 grind
def eval (mass : (A→ Prop)→ Rat) (F : Rat→ Rat) (B : A→ Prop) :
  List (A→ Prop)→ Rat
 | []=>F (mass B)
 | p :: ps=>eval mass F B ps - eval mass F (without B p) ps
variable (mass : (A→ Prop)→ Rat) (B : A→ Prop) (ps : List (A→ Prop))
theorem eval_zero : eval mass (fun _ ↦ 0) B ps=0:=by
 induction ps generalizing B with
 | nil=>rfl
 | cons p ps ih=>rw [eval,ih,ih,Rat.sub_self]
theorem eval_add (F G : Rat→ Rat) :
  eval mass (fun x ↦ F x + G x) B ps=eval mass F B ps + eval mass G B ps:=by
 induction ps generalizing B with
 | nil=>rfl
 | cons p ps ih=>rw [eval,ih,ih,eval,eval]; grind
theorem eval_scale (c : Rat) (F : Rat→ Rat) :
  eval mass (fun x ↦ c * F x) B ps=c * eval mass F B ps:=by
 induction ps generalizing B with
 | nil=>rfl
 | cons p ps ih=>rw [eval,ih,ih,eval]; grind
end A156.FiniteSieve
end
section
namespace A156.Incidence
open scoped Classical
noncomputable section
variable {A B : Type}
def total (L : List A) (f : A→ Nat):=(L.map f).sum
def degree (L : List A) (P : A→ Prop):=total L (fun x ↦ if P x then 1 else 0)
theorem nil (f : A→ Nat) : total [] f=0:=rfl
theorem cons (x : A) (t : List A) (f : A→ Nat) :
  total (x::t) f=f x + total t f:=by simp [total]
theorem witness (L : List A) (P : A→ Prop) (h : ∃ x ∈ L,P x) : 1 ≤ degree L P:=by
 induction L with
 | nil=>simp at h
 | cons a t ih =>
   unfold degree
   rw [cons]
   split
   · omega
   · obtain ⟨x,hx,p⟩:=h
     rcases List.mem_cons.mp hx with rfl | m
     · contradiction
     · have k:=ih ⟨x,m,p⟩
       unfold degree at k
       omega
end
end A156.Incidence
end
section
namespace A156.Fractions
open A156.Incidence
open scoped Classical
noncomputable section
variable {A B C : Type}
def sum : List A→ (A→ Rat)→ Rat
 | [],_=>0
 | a :: t,f=>f a + sum t f
theorem congr (L : List A) {f g : A→ Rat} (h : ∀ a ∈ L,f a=g a) :
    sum L f=sum L g:=by
  induction L with
  | nil=>rfl
  | cons a t ih =>
    rw [sum,sum,h a List.mem_cons_self,ih (fun x m ↦ h x (List.mem_cons_of_mem a m))]
theorem const (L : List A) (r : Rat) : sum L (fun _ ↦ r)=r * (L.length : Rat):=by
 induction L with
 | nil=>simp [sum]
 | cons a t ih =>
  rw [sum,ih,List.length_cons,Rat.natCast_add,show ((1 : Nat) : Rat)=1 from rfl,
   Rat.mul_add,Rat.mul_one,Rat.add_comm]
theorem add_sum (L : List A) (f g : A→ Rat) :
  sum L (fun x ↦ f x + g x)=sum L f + sum L g:=by
 induction L with
 | nil=>simp [sum,Rat.add_zero]
 | cons a t ih =>
  rw [sum,sum,sum,ih]
  grind
theorem transpose_sum (L : List A) (T : List B) (f : A→ B→ Rat) :
  sum L (fun a ↦ sum T (f a))=sum T (fun b ↦ sum L (fun a ↦ f a b)):=by
 induction L with
 | nil=>simp only [sum,const,Rat.zero_mul]
 | cons a t ih =>
  simp only [sum,ih]
  exact (add_sum T (f a) (fun b ↦ sum t (fun u ↦ f u b))).symm
theorem weak (L : List A) {f g : A→ Rat} (h : ∀ a ∈ L,f a ≤ g a) :
    sum L f ≤ sum L g:=by
  induction L with
  | nil=>exact Rat.le_refl
  | cons a t ih =>
    rw [sum,sum]
    have ha:=h a List.mem_cons_self
    have ht:=ih fun x m ↦ h x (List.mem_cons_of_mem a m)
    grind
theorem count (L : List A) (P : A→ Prop) (r : Rat) :
  sum L (fun a ↦ if P a then r else 0)=r * (degree L P : Rat):=by
 induction L with
 | nil=>simp [sum,degree,nil]
 | cons a t ih =>
  unfold degree at *
  rw [sum,ih,cons,Rat.natCast_add,Rat.mul_add]
  split <;> simp
def share (T : List B) (P : B→ Prop) (y : B) : Rat :=
 if P y then 1 / (degree T P : Rat) else 0
theorem one (T : List B) (P : B→ Prop) (h : ∃ y ∈ T,P y) :
  sum T (share T P)=1:=by
 have d : (0 : Rat) < degree T P:=Rat.natCast_pos.mpr (witness T P h)
 unfold share
 rw [count,Rat.div_mul_cancel (by grind : (degree T P : Rat) ≠ 0)]
def bill (L : List A) (T : List B) (R : A→ B→ Prop) (y : B) :=
 sum L (fun x ↦ share T (R x) y)
theorem all (L : List A) (T : List B) (R : A→ B→ Prop)
  (h : ∀ a ∈ L,∃ b ∈ T,R a b) : sum T (bill L T R)=(L.length : Rat):=by
 unfold bill
 rw [← transpose_sum L T (fun a ↦ share T (R a))]
 rw [congr L (g:=fun _ ↦ 1) (fun a m ↦ one T _ (h a m)),const,Rat.one_mul]
def size (L : List A) (tag : A→ C) (z : C):=degree L (fun a ↦ tag a=z)
def rate (L : List A) (T : List B) (f : A→ C) (g : B→ C) (y : B) :=
 (size L f (g y) : Rat) / size T g (g y)
theorem local_rate (L : List A) (T : List B) (f : A→ C) (g : B→ C) (y : B) :
   bill L T (fun a b ↦ g b=f a) y=rate L T f g y:=by
 unfold bill rate
 calc
   _=sum L (fun a ↦ if f a=g y then 1 / (size T g (g y) : Rat) else 0):=by
     apply congr
     intro a _
     by_cases e : f a=g y
     · simp only [share,e,if_true,size]
     · simp only [share,if_neg e,if_neg (Ne.symm e)]
   _=_:=by
     rw [count]
     simp only [size,Rat.div_def,Rat.one_mul,Rat.mul_comm]
theorem split_rate (L : List A) (T : List B) (f : A→ C) (g : B→ C)
  (cover : ∀ a ∈ L,∃ b ∈ T,g b=f a) :
  sum T (rate L T f g)=(L.length : Rat):=by
 rw [← all L T (fun a b ↦ g b=f a) cover]
 exact congr T fun y _ ↦ (local_rate L T f g y).symm
end
end A156.Fractions
end
section
namespace A156.LastBits
abbrev Route:=Fin (2^44)
def top (r : Route) : Fin 4:=⟨r.val/2^42,by have h:=r.isLt; omega⟩
theorem same (r s : Route) :
  top r=top s ↔ r.val/2^42%2=s.val/2^42%2∧r.val/2^43%2=s.val/2^43%2:=by
 have hr:=r.isLt
 have hs:=s.isLt
 rw [Fin.ext_iff]
 change r.val/2^42=s.val/2^42 ↔ _
 omega
theorem suffix (r s : Route) :
   top r=top s ↔ ∀ k : Fin 44,42 ≤ k.val→ r.val/2^k.val%2=s.val/2^k.val%2:=by
 rw [same]
 constructor
 · intro h k hk
   rcases (show k.val=42∨k.val=43 by omega) with e | e <;> rw [e]
   · exact h.1
   · exact h.2
 · intro h
   exact ⟨h 42 (by decide),h 43 (by decide)⟩
def tally {n : Nat} (L : Fin n→ Bool):=((List.finRange n).filter L).length
theorem tally_cons {n : Nat} (L : Fin (n+1)→ Bool) :
    tally L=if L 0 then tally (fun i ↦ L i.succ) + 1 else tally (fun i ↦ L i.succ):=by
  rw [tally,List.finRange_succ,List.filter_cons,List.filter_map]
  split <;> simp only [List.length_cons,List.length_map] <;> rfl
theorem tally_le {n : Nat} (L : Fin n→ Bool) : tally L ≤ n:=by
  simpa only [tally,List.length_finRange] using List.length_filter_le L (List.finRange n)
end A156.LastBits
end
section
namespace A156.Two.Envelope
def gap (j : Nat) : Nat:=min (j % 2053) (2053 - j % 2053)
def loose (k : Nat) : Nat:=if k < 2 then 178 else 52
def merge (k : Nat) : Nat:=if k=0 then 178 else 1
def stay (k : Nat) : Nat:=if k=0 then 178 else if k % 3=2 then 12 else 1
def transfer (k : Nat) (v : Nat→ Nat) (d : Nat) : Nat :=
 if d=0 then 4 * loose k * v 1 + 2 * stay k * v 0
 else if d=1026 then loose k * (3 * v 1 + v 2) + merge k * v 0
 else v (gap (2*d-1)) + 2 * v (gap (2*d)) + v (gap (2*d+1))
def atGap (f : Nat→ Nat) : Nat→ Nat
 | 0=>f 0
 | n+1=>f (n+1)
theorem atGap_eq (f : Nat→ Nat) : atGap f=f:=by
 funext n
 cases n <;> rfl
def cells : Nat→ Nat→ Nat
 | 0=>fun _=>1
 | n+1=>atGap (transfer n (cells n))
theorem cells_step (n : Nat) : cells (n+1)=transfer n (cells n):=by
 rw [cells,atGap_eq]
def amount:=0x7aa30953181a980c1dec6
set_option maxHeartbeats 6100000 in
theorem value : cells 38 1=amount:=by decide +kernel
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
abbrev ThreeOf (A : Type):=A × A × A
abbrev Bits:=ThreeOf (Fin 2)
abbrev State:=Nat × Nat
def Live (s : State) : Prop :=
 s.1 < 2053∧s.2 < 2053∧(s.1=0∨s.2=0)
def dist (s : State):=gap (s.1 + s.2)
def shift (z b x : Nat):=(2*z+x+2053-b) % 2053
def next (s : State) (a : Bits) : State :=
 (shift s.1 a.1.val a.2.1.val,shift s.2 a.1.val a.2.2.val)
def price (k d e : Nat) : Nat :=
 if d=0 then (if e=0 then stay k else loose k)
 else if d=1026 then (if e=0 then merge k else loose k)
 else 1
def weight (k : Nat) (s t : State) : Nat :=
 if t.1=0∨t.2=0 then price k (dist s) (dist t) else 0
def line (k : Nat) (v : Nat→ Nat) (s : State) (a : Bits) :=
 weight k s (next s a) * v (dist (next s a))
def sum8 (f : Bits→ Nat) :=
 f (0,0,0) + f (0,0,1) + f (0,1,0) + f (0,1,1) +
  f (1,0,0) + f (1,0,1) + f (1,1,0) + f (1,1,1)
theorem step_live (s : State) (a : Bits) (h : (next s a).1=0∨(next s a).2=0) :
  Live (next s a) :=
 ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),h⟩
theorem swap (k : Nat) (v : Nat→ Nat) (s : State) :
  sum8 (line k v s.swap)=sum8 (line k v s):=by
 have e (b x y : Fin 2) :
   line k v s.swap (b,x,y)=line k v s (b,y,x):=by
  simp only [line,weight,next,dist,Prod.fst_swap,Prod.snd_swap]
  simp only [Nat.add_comm,or_comm]
  split <;> rename_i hx <;> simp only [hx,if_true,if_false]
 unfold sum8
 simp only [e]
 omega
theorem at_zero (k : Nat) (v : Nat→ Nat) :
  sum8 (line k v (0,0))=transfer k v (dist (0,0)):=by
 change stay k * v 0 + loose k * v 1 + loose k * v 1 + 0 * v 2 +
  0 * v 2 + loose k * v 1 + loose k * v 1 + stay k * v 0=_
 change _=4 * loose k * v 1 + 2 * stay k * v 0
 simp only [Nat.mul_assoc,Nat.zero_mul]
 omega
theorem at_left (k : Nat) (v : Nat→ Nat) :
  sum8 (line k v (0,1026))=transfer k v (dist (0,1026)):=by
 change loose k * v 1 + merge k * v 0 + 0 * v 0 + loose k * v 1 +
  0 * v 3 + 0 * v 2 + loose k * v 2 + loose k * v 1=_
 change _=loose k * (3 * v 1 + v 2) + merge k * v 0
 rw [Nat.mul_add,Nat.mul_left_comm (loose k) 3]
 simp only [Nat.zero_mul]
 omega
theorem at_right (k : Nat) (v : Nat→ Nat) :
  sum8 (line k v (0,1027))=transfer k v (dist (0,1027)):=by
 change loose k * v 1 + loose k * v 2 + 0 * v 2 + 0 * v 3 +
  loose k * v 1 + 0 * v 0 + merge k * v 0 + loose k * v 1=_
 change _=loose k * (3 * v 1 + v 2) + merge k * v 0
 rw [Nat.mul_add,Nat.mul_left_comm (loose k) 3]
 simp only [Nat.zero_mul]
 omega
theorem regular {z b x : Nat} (hz : z < 2053) (h : gap z ≠ 0)
    (h' : gap z ≠ 1026) (hb : b < 2) (hx : x < 2) :
    shift z b x ≠ 0:=by
  unfold gap at h h'
  rw [Nat.mod_eq_of_lt hz] at h h'
  intro e
  obtain ⟨m,hm⟩:=Nat.dvd_of_mod_eq_zero e
  have : m=1∨m=2:=by omega
  rcases this with rfl|rfl <;> omega
theorem normal (k : Nat) (v : Nat→ Nat) {z : Nat} (hz : z < 2053)
    (h : gap z ≠ 0) (h' : gap z ≠ 1026) :
    sum8 (line k v (0,z)) =
      v (gap (2*z)) + v (gap (2*z+1)) + v (gap (2*z-1)) + v (gap (2*z)):=by
  have valid (b x y : Fin 2) : line k v (0,z) (b,x,y) =
      if x=b then v (gap (shift z b.val y.val)) else 0:=by
    have e : shift 0 b.val x.val=0 ↔ x=b:=by unfold shift; omega
    have r := regular hz h h' b.isLt y.isLt
    simp only [line,weight,next,dist,Nat.zero_add,r,or_false,e,price,h,h',if_false]
    split
    · rename_i a
      rw [e.mpr a,Nat.zero_add,Nat.one_mul]
    · rw [Nat.zero_mul]
  have ne : z ≠ 0:=by intro e; subst z; exact h rfl
  have f (b y : Nat) (hb : b < 2) :
      gap (shift z b y)=gap (2*z+y-b):=by
    unfold shift gap
    rw [Nat.mod_mod,show 2*z+y+2053-b=2*z+y-b+2053 by omega,Nat.add_mod_right]
  simp only [sum8,valid,Fin.val_zero,Fin.val_one,if_true,
    show (0 : Fin 2) ≠ 1 by decide,show (1 : Fin 2) ≠ 0 by decide,if_false,
    f 0 _ (by decide),f 1 _ (by decide),Nat.add_zero,Nat.sub_zero,Nat.add_sub_cancel]
theorem reflect (a b : Nat) (h : a+b=4106) : gap a=gap b:=by
 have e : (a%2053+b%2053)%2053=0:=by
  rw [← Nat.add_mod,h]
 have r:=Nat.mod_lt a (by decide : 0 < 2053)
 have s:=Nat.mod_lt b (by decide : 0 < 2053)
 obtain ⟨m,hm⟩:=Nat.dvd_of_mod_eq_zero e
 have : m=0∨m=1:=by omega
 unfold gap
 rcases this with rfl|rfl <;> omega
theorem at_site (k : Nat) (v : Nat→ Nat) (z : Nat) (hz : z < 2053) :
   sum8 (line k v (0,z))=transfer k v (dist (0,z)):=by
 by_cases a : z=0
 · subst z
   exact at_zero _ _
 by_cases b : z=1026
 · subst z
   exact at_left _ _
 by_cases c : z=1027
 · subst z
   exact at_right _ _
 have e : gap z=min z (2053-z):=by unfold gap; rw [Nat.mod_eq_of_lt hz]
 have h : gap z ≠ 0:=by rw [e]; omega
 have g : gap z ≠ 1026:=by rw [e]; omega
 rw [normal k v hz h g,show dist (0,z) = gap z by simp [dist],
   transfer,if_neg h,if_neg g]
 by_cases l : z < 1026
 · rw [show gap z = z by omega]
   omega
 rw [reflect (2*z) (2 * gap z) (by omega),
   reflect (2*z+1) (2 * gap z-1) (by omega),
   reflect (2*z-1) (2 * gap z+1) (by omega)]
 omega
theorem total (k : Nat) (v : Nat→ Nat) (s : State) (h : Live s) :
   sum8 (line k v s)=transfer k v (dist s):=by
 rcases s with ⟨u,z⟩
 rcases h with ⟨hu,hz,a|b⟩
 · change u=0 at a
   subst u
   exact at_site k v z hz
 · change z=0 at b
   subst z
   have e : dist (u,0)=dist (0,u):=by simp [dist]
   rw [e,← swap]
   exact at_site k v u hu
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
variable {A B : Type}
def flag (p : Prop) : Nat:=if p then 1 else 0
theorem flag_and (p q : Prop) : flag (p∧q)=flag p * flag q:=by
 by_cases h : p <;> simp [flag,h]
theorem flag_le (p : Prop) : flag p ≤ 1:=by unfold flag; split <;> decide
theorem flag_mono {p q : Prop} (h : p→ q) : flag p ≤ flag q:=by
  by_cases x : p
  · simp [flag,x,h x]
  · simp [flag,x]
theorem flag_or (p q : Prop) : flag (p∨q) ≤ flag p + flag q:=by
 by_cases x : p <;> by_cases y : q <;> simp [flag,x,y]
def tot (l : List A) (f : A→ Nat) : Nat:=(l.map f).sum
theorem tot_congr (l : List A) {f g : A→ Nat} (h : ∀ a,f a=g a) :
    tot l f=tot l g:=congrArg (tot l) (funext h)
theorem tot_le (l : List A) {f g : A→ Nat} (h : ∀ a,f a ≤ g a) :
    tot l f ≤ tot l g:=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons a l ih =>
    simp only [tot,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (h a) ih
theorem tot_plus (l : List A) (f g : A→ Nat) :
  tot l (fun a=>f a + g a)=tot l f + tot l g:=by
 induction l with
 | nil=>rfl
 | cons a l ih =>
  simp only [tot,List.map_cons,List.sum_cons] at *
  omega
theorem tot_const (l : List A) (n : Nat) : tot l (fun _=>n)=l.length * n:=by
 induction l with
 | nil=>simp [tot]
 | cons a l ih =>
  simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul] at *
  omega
theorem tot_mul (l : List A) (n : Nat) (f : A→ Nat) :
  tot l (fun a=>n * f a)=n * tot l f:=by
 induction l with
 | nil=>simp [tot]
 | cons a l ih =>
  simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at *
  rw [ih]
theorem tot_right (l : List A) (n : Nat) (f : A→ Nat) :
  tot l (fun a=>f a * n)=tot l f * n:=by
 rw [Nat.mul_comm,← tot_mul]
 exact tot_congr l (fun _=>Nat.mul_comm _ _)
theorem flip_sum (l : List A) (m : List B) (f : A→ B→ Nat) :
  tot l (fun a=>tot m (f a))=tot m (fun b=>tot l (fun a=>f a b)):=by
 induction l with
 | nil =>
  change 0=tot m (fun _=>0)
  rw [tot_const,Nat.mul_zero]
 | cons a l ih =>
  have e (g : A→ Nat) : tot (a::l) g=g a + tot l g:=by simp [tot]
  simp only [e,ih,tot_plus]
theorem tot_map (f : A→ B) (l : List A) (g : B→ Nat) :
  tot (l.map f) g=tot l (fun x=>g (f x)):=by simp [tot,Function.comp_def]
theorem tot_flat (f : A→ List B) (l : List A) (g : B→ Nat) :
  tot (l.flatMap f) g=tot l (fun x=>tot (f x) g):=by
 induction l with
 | nil=>rfl
 | cons a l ih =>
  simp only [tot,List.flatMap_cons,List.map_append,List.sum_append,
   List.map_cons,List.sum_cons] at *
  rw [ih]
theorem tot_mem (l : List A) (x : A) (h : x ∈ l) (f : A→ Nat) : f x ≤ tot l f:=by
 induction l with
 | nil=>simp at h
 | cons a l ih =>
   rw [show tot (a::l) f=f a + tot l f by simp [tot]]
   rcases List.mem_cons.mp h with e|e
   · subst a; omega
   · exact Nat.le_trans (ih e) (Nat.le_add_left _ _)
def Simple (l : List A) := ∀ x,tot l (fun y=>flag (y=x)) ≤ 1
theorem tot_miss (l : List A) (x : A) (h : x ∉ l) :
  tot l (fun y=>flag (y=x))=0:=by
 induction l with
 | nil=>rfl
 | cons a l ih =>
  simp only [List.mem_cons,not_or] at h
  rw [show ∀ f,tot (a::l) f=f a + tot l f by intro; simp [tot],ih h.2]
  simp [flag,Ne.symm h.1]
theorem nodup_simple (l : List A) (h : l.Nodup) : Simple l:=by
 induction l with
 | nil=>intro x; exact Nat.zero_le _
 | cons a l ih =>
   obtain ⟨n,nd⟩:=List.nodup_cons.mp h
   intro x
   rw [show ∀ f,tot (a::l) f=f a + tot l f by intro; simp [tot]]
   by_cases e : a=x
   · subst a
     rw [tot_miss _ _ n]
     exact flag_le _
   · simpa only [show flag (a=x)=0 by simp [flag,e],Nat.zero_add] using ih nd x
theorem simple_fin (n : Nat) : Simple (List.finRange n) :=
 nodup_simple _ (List.nodup_finRange n)
theorem one_hit {l : List A} (sl : Simple l) {p : A→ Prop}
    (h : ∀ x y,p x→ p y→ x=y) : tot l (fun x=>flag (p x)) ≤ 1:=by
  by_cases e : ∃ x,p x
  · obtain ⟨x,hx⟩:=e
    exact Nat.le_trans (tot_le l (fun y=>flag_mono (fun hy=>h y x hy hx))) (sl x)
  · have u (x : A) : flag (p x)=0:=if_neg (fun r=>e ⟨x,r⟩)
    simp only [u,tot_const,Nat.mul_zero,Nat.zero_le]
theorem image_le {l : List A} (sl : Simple l) (m : List B) (code : A→ B)
    (p : A→ Prop) (g : B→ Nat)
    (cover : ∀ x,p x→ code x ∈ m)
    (inj : ∀ x y,p x→ p y→ code x=code y→ x=y) :
    tot l (fun x=>flag (p x) * g (code x)) ≤ tot m g:=by
  let f:=fun x y=>flag (p x∧code x=y) * g y
  have key (x) : flag (p x) * g (code x) ≤ tot m (f x):=by
    by_cases a : p x
    · have same : flag (p x) * g (code x) = f x (code x) := by simp [f,flag,a]
      rw [same]
      exact tot_mem m _ (cover x a) _
    · simp [flag,a]
  refine Nat.le_trans (tot_le l key) ?_
  rw [flip_sum]
  refine tot_le m ?_
  intro y
  unfold f
  rw [tot_right]
  exact Nat.le_trans
    (Nat.mul_le_mul_right _ (one_hit sl (fun a b ha hb =>
      inj a b ha.1 hb.1 (ha.2.trans hb.2.symm)))) (Nat.le_of_eq (Nat.one_mul _))
theorem count_le {l : List A} (sl : Simple l) (m : List B) (code : A→ B)
    (p : A→ Prop) (cover : ∀ x,p x→ code x ∈ m)
    (inj : ∀ x y,p x→ p y→ code x=code y→ x=y) :
    tot l (fun x=>flag (p x)) ≤ m.length:=by
  simpa only [Nat.mul_one,tot_const] using image_le sl m code p (fun _=>1) cover inj
theorem lift_le {l : List A} (sl : Simple l) (m : List B) (code : A→ B)
    (cover : ∀ x,code x ∈ m) (inj : ∀ x y,code x=code y→ x=y)
    (f : A→ Nat) (g : B→ Nat) (bound : ∀ x,f x ≤ g (code x)) :
    tot l f ≤ tot m g:=by
  refine Nat.le_trans (tot_le l bound) ?_
  simpa only [show flag True = 1 by simp [flag],Nat.one_mul] using
    image_le sl m code (fun _=>True) g (fun x _=>cover x)
      (fun x y _ _=>inj x y)
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
variable {A B : Type}
def cart (l : List A) (m : List B):=l.flatMap fun x=>m.map (fun y=>(x,y))
def cube (l : List A):=cart l (cart l l)
def box (n : Nat):=cube (List.finRange n)
theorem cart_in {l : List A} {m : List B} {x : A} {y : B} (hx : x ∈ l) (hy : y ∈ m) :
    (x,y) ∈ cart l m:=List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
theorem cube_in {l : List A} (u : ThreeOf A)
    (h : ∀ x,x ∈ l) : u ∈ cube l:=cart_in (h _) (cart_in (h _) (h _))
theorem box_in {n : Nat} (u : ThreeOf (Fin n)) : u ∈ box n :=
  cube_in u List.mem_finRange
theorem tot_cart (l : List A) (m : List B) (f : A × B→ Nat) :
  tot (cart l m) f=tot l (fun x=>tot m (fun y=>f (x,y))):=by
 simp only [cart,tot_flat,tot_map]
theorem tot_cube (l : List A) (f : ThreeOf A→ Nat) :
  tot (cube l) f=tot l (fun x=>tot l (fun y=>tot l (fun z=>f (x,y,z)))):=by
 simp only [cube,tot_cart]
theorem cart_len (l : List A) (m : List B) : (cart l m).length=l.length * m.length:=by
 have e:=tot_cart l m (fun _=>1)
 simpa only [tot_const,Nat.mul_one] using e
theorem box_len (n : Nat) : (box n).length=n * (n * n):=by
 simp only [box,cube,cart_len,List.length_finRange]
theorem cart_simple {l : List A} {m : List B} (sl : Simple l) (sm : Simple m) :
    Simple (cart l m):=by
  rintro ⟨x,y⟩
  simp only [tot_cart,Prod.mk.injEq,flag_and,tot_mul,tot_right]
  exact Nat.le_trans (Nat.mul_le_mul (sl x) (sm y)) (Nat.le_refl _)
theorem box_simple (n : Nat) : Simple (box n) :=
 cart_simple (simple_fin _) (cart_simple (simple_fin _) (simple_fin _))
def arrays (l : List A) : (n : Nat)→ List (Fin n→ A)
 | 0=>[fun i=>i.elim0]
 | n+1=>l.flatMap fun x=>(arrays l n).map (fun v=>Fin.cases x v)
theorem arrays_in {l : List A} (h : ∀ x,x ∈ l) (n : Nat) (v : Fin n→ A) :
    v ∈ arrays l n:=by
  induction n with
  | zero =>
    have e : v=fun i=>i.elim0:=funext (fun i=>i.elim0)
    simp only [arrays,e,List.mem_singleton]
  | succ n ih =>
    rw [arrays]
    refine List.mem_flatMap.mpr ⟨v 0,h _,List.mem_map.mpr ⟨fun i=>v i.succ,ih _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl
theorem tot_succ (l : List A) (n : Nat) (f : (Fin (n+1)→ A)→ Nat) :
  tot (arrays l (n+1)) f =
   tot l (fun x=>tot (arrays l n) (fun v=>f (Fin.cases x v))):=by
 rw [arrays,tot_flat]
 exact tot_congr l fun _=>tot_map _ _ _
theorem bits_sum (f : Bits→ Nat) : tot (box 2) f=sum8 f:=by
 rw [box,tot_cube]
 have e (g : Fin 2→ Nat) : tot (List.finRange 2) g=g 0 + g 1:=by
  change g 0 + (g 1 + 0)=_
  omega
 simp only [e,sum8]
 omega
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
def trail : (n : Nat)→ State→ (Fin n→ Bits)→ Nat
 | 0,_,_=>1
 | n+1,s,b =>
  let t:=next s (b 0)
  weight n s t * trail n t (fun i=>b i.succ)
theorem route_sum (n : Nat) (s : State) (h : Live s) :
   tot (arrays (box 2) n) (trail n s)=cells n (dist s):=by
 induction n generalizing s with
 | zero=>rfl
 | succ n ih =>
   rw [tot_succ,cells_step,← total _ _ s h,← bits_sum]
   apply tot_congr
   intro a
   simp only [trail,Fin.cases_zero,Fin.cases_succ,tot_mul,line]
   by_cases e : (next s a).1=0∨(next s a).2=0
   · rw [ih _ (step_live s a e)]
   · rw [show weight n s (next s a)=0 from if_neg e,Nat.zero_mul,Nat.zero_mul]
def fees : Nat→ (Nat→ State)→ Nat
 | 0,_=>1
 | n+1,v=>weight n (v 0) (v 1) * fees n (fun i=>v (i+1))
theorem trail_eq (n : Nat) (v : Nat→ State) (b : Fin n→ Bits)
  (h : ∀ i : Fin n,v (i.val+1)=next (v i.val) (b i)) :
  trail n (v 0) b=fees n v:=by
 induction n generalizing v with
 | zero=>rfl
 | succ n ih =>
  have h0 : v 1=next (v 0) (b 0):=h 0
  rw [trail,fees]
  simp only [← h0]
  exact congrArg _ (ih (fun i=>v (i+1)) (fun i=>b i.succ) (fun i=>h i.succ))
def prodN : Nat→ (Nat→ Nat)→ Nat
 | 0,_=>1
 | n+1,f=>f 0 * prodN n (fun i=>f (i+1))
def chunk (v : Nat→ State) (i : Nat) :=
 weight 4 (v (3*i)) (v (3*i+1)) *
  (weight 3 (v (3*i+1)) (v (3*i+2)) * weight 2 (v (3*i+2)) (v (3*i+3)))
def endFee (v : Nat→ State) (n : Nat) :=
 weight 1 (v (3*n)) (v (3*n+1)) * weight 0 (v (3*n+1)) (v (3*n+2))
theorem ordinary_price {k j : Nat} (hk : 2 ≤ k) (hj : 2 ≤ j) (e : k % 3=j % 3) :
    price k=price j:=by
  have a : loose k=52:=if_neg (by omega)
  have b : loose j=52:=if_neg (by omega)
  have c : merge k=1:=if_neg (by omega)
  have d : merge j=1:=if_neg (by omega)
  have w : stay k=stay j:=by
    simp only [stay,show k ≠ 0 by omega,show j ≠ 0 by omega,if_false,e]
  funext x y
  simp only [price,a,b,c,d,w]
theorem ordinary_weight {k j : Nat} (hk : 2 ≤ k) (hj : 2 ≤ j) (e : k % 3=j % 3) :
    weight k=weight j:=by
  funext s t
  simp only [weight,ordinary_price hk hj e]
theorem by_chunks (n : Nat) (v : Nat→ State) :
   fees (3*n+2) v=prodN n (chunk v) * endFee v n:=by
 induction n generalizing v with
 | zero=>simp [endFee,fees,prodN]
 | succ n ih =>
   rw [show 3*(n+1)+2=3*n+2+1+1+1 by omega,fees,fees,fees,ih,prodN]
   rw [ordinary_weight (k:=3*n+2+1+1) (j:=4) (by omega) (by decide) (by omega),
     ordinary_weight (k:=3*n+2+1) (j:=3) (by omega) (by decide) (by omega),
     ordinary_weight (k:=3*n+2) (j:=2) (by omega) (by decide) (by omega)]
   have q (i : Nat) : 3*(i+1)=3*i+3:=by omega
   simp only [chunk,endFee,q,Nat.mul_zero,Nat.zero_add,Nat.mul_assoc]
   rfl
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
abbrev Duo:=Nat × Nat
abbrev TrioN:=ThreeOf Nat
abbrev Ticket:=Nat × (Duo × TrioN) × TrioN × TrioN
def parts2 (n : Nat):=(List.range (n+1)).map fun a=>(a,n-a)
def parts3 (n : Nat):=(List.range (n+1)).flatMap fun a =>
 (parts2 (n-a)).map fun p=>(a,p)
def threeCount (n : Nat):=tot (List.range (n+1)) (fun a=>n-a+1)
theorem parts2_len (n : Nat) : (parts2 n).length=n+1:=by
 simp [parts2]
theorem len_flat {A B : Type} (l : List A) (f : A→ List B) :
    (l.flatMap f).length=tot l (fun i=>(f i).length):=by
  simpa only [tot_const,Nat.mul_one] using tot_flat f l (fun _=>1)
theorem parts3_len (n : Nat) : (parts3 n).length=threeCount n:=by
 simp only [parts3,len_flat,List.length_map,parts2_len,threeCount]
theorem parts2_mem (a b n : Nat) (h : a+b=n) : (a,b) ∈ parts2 n:=by
 exact List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),by simp [show n-a=b by omega]⟩
theorem parts3_mem (a b c n : Nat) (h : a+b+c=n) : (a,b,c) ∈ parts3 n:=by
 exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),
   List.mem_map.mpr ⟨(b,c),parts2_mem b c (n-a) (by omega),rfl⟩⟩
def centers (g z : Nat):=(List.range (16-z+1)).flatMap fun b =>
 if (b+z)%2=g then cart (parts2 b) (parts3 (16-z-b)) else []
def moves (z : Nat):=(List.range (z+1)).flatMap fun d =>
 if d%2=0 then cart (parts3 d) (parts3 (z-d)) else []
def tickets (g : Nat) : List Ticket:=(List.range 11).flatMap fun z =>
 (cart (centers g z) (moves z)).map fun pair=>(z,pair)
def centerCount (g z : Nat):=tot (List.range (16-z+1)) fun b =>
 if (b+z)%2=g then (b+1) * threeCount (16-z-b) else 0
def moveCount (z : Nat):=tot (List.range (z+1)) fun d =>
 if d%2=0 then threeCount d * threeCount (z-d) else 0
def ticketCount (g : Nat) :=
 tot (List.range 11) fun z=>centerCount g z * moveCount z
theorem centers_len (g z : Nat) : (centers g z).length=centerCount g z:=by
 rw [centers,len_flat,centerCount]
 apply tot_congr
 intro b
 split <;> simp only [List.length_nil,cart_len,parts2_len,parts3_len]
theorem moves_len (z : Nat) : (moves z).length=moveCount z:=by
 rw [moves,len_flat,moveCount]
 apply tot_congr
 intro d
 split <;> simp only [List.length_nil,cart_len,parts3_len]
theorem tickets_len (g : Nat) : (tickets g).length=ticketCount g:=by
 simp only [tickets,len_flat,List.length_map,cart_len,centers_len,moves_len,ticketCount]
def rootLimit:=957046
theorem sizes : ticketCount 0=rootLimit∧ticketCount 1=944368:=by decide +kernel
theorem tickets_bound (g : Fin 2) : (tickets g.val).length ≤ rootLimit:=by
 rw [tickets_len]
 have a : g.val=0∨g.val=1:=by omega
 rcases a with h|h
 · rw [h,sizes.1]
   exact Nat.le_refl _
 · rw [h,sizes.2]
   decide
end
end A156.Two.Envelope
end
section
namespace A156.Antichain
def alternating : Bool→ List Nat→ Nat
 | _,[]=>0
 | useHead,j :: w=>(if useHead then j else 0) + alternating (!useHead) w
def headCap (n : Nat) := ([10,9,8,8,7,5] : List Nat).getD n 0
def rootSuffix : Nat → List Nat
 | 0 => []
 | n+1 => headCap n :: rootSuffix n
def size : Nat→ Bool→ Nat→ Nat→ Nat
 | 0,_,s,b=>if s=0∧b=0 then 1 else 0
 | n+1,useHead,s,b =>
  ((List.range (min (headCap n) s + 1)).map fun j ↦
   size n (!useHead) (s-j) ((b + if useHead then j else 0) % 2)).sum
def group (n : Nat) (useHead : Bool) (s b : Nat) :=
 (book (rootSuffix n) s).filter (fun w ↦ alternating useHead w % 2 == b)
theorem branch (b t r : Nat) (hb : b < 2) :
   ((t+r)%2 == b)=(r%2 == (b+t)%2):=by
 by_cases e : (t+r)%2=b
 · simp [e,show r%2=(b+t)%2 by omega]
 · rw [beq_false_of_ne e,beq_false_of_ne (show r%2 ≠ (b+t)%2 by omega)]
theorem length_group (n : Nat) (useHead : Bool) (s b : Nat) (hb : b < 2) :
   (group n useHead s b).length=size n useHead s b:=by
 induction n generalizing useHead s b with
 | zero =>
   rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
     by_cases h : s=0 <;> simp [group,size,book,h,alternating,rootSuffix]
 | succ n ih =>
   rw [group,rootSuffix,book,List.filter_flatMap,List.length_flatMap,size]
   apply congrArg List.sum
   apply List.map_congr_left
   intro j _
   rw [List.filter_map,List.length_map,← ih _ _ _ (Nat.mod_lt _ (by decide))]
   unfold group
   apply congrArg List.length
   apply List.filter_congr
   intro w _
   exact branch b _ _ hb
def roots (b : Nat) :=
 (book [5,7,8,8,9,10] 17).filter (fun w ↦
  (w.getD 1 0 + w.getD 3 0 + w.getD 5 0)%2 == b)
theorem six (w : List Nat) (h : w.length=6) :
  alternating false w=w.getD 1 0 + w.getD 3 0 + w.getD 5 0:=by
 cases w with | nil=>simp at h | cons a w =>
 cases w with | nil=>simp at h | cons b w =>
 cases w with | nil=>simp at h | cons c w =>
 cases w with | nil=>simp at h | cons d w =>
 cases w with | nil=>simp at h | cons e w =>
 cases w with | nil=>simp at h | cons f w =>
 cases w with | nil=>simp [alternating,Nat.add_assoc] | cons g w=>simp at h
theorem roots_size (b : Fin 2) : (roots b.val).length=size 6 false 17 b.val:=by
 rw [← length_group _ _ _ _ b.isLt]
 unfold roots group
 apply congrArg List.length
 change _=((book [5,7,8,8,9,10] 17).filter _)
 apply List.filter_congr
 intro w h
 rw [six _ (fixed h).1]
abbrev Table:=List (Nat × Nat)
def lookup (T : Table) (s b : Nat) :=
 let cell:=T.getD s (0,0)
 if b=0 then cell.1 else cell.2
def Link (n : Nat) (useHead : Bool) (X Y : Table) : Prop :=
 ∀ i : Fin 18,∀ p : Fin 2,lookup Y i.val p.val =
  ((List.range (min (headCap n) i.val + 1)).map fun j ↦
   lookup X (i.val-j) ((p.val + if useHead then j else 0)%2)).sum
def Correct (n : Nat) (useHead : Bool) (X : Table) :=
 ∀ s b,s ≤ 17→ b < 2→ size n useHead s b=lookup X s b
theorem start : Correct 0 false [(1,0)]:=by
 intro s b _ _
 cases s <;> simp [size,lookup,List.getD_eq_getElem?_getD]
theorem step {n : Nat} {useHead : Bool} {X Y : Table}
    (prev : Correct n (!useHead) X) (h : Link n useHead X Y) : Correct (n+1) useHead Y:=by
  intro s b hs hb
  rw [size,h ⟨s,by omega⟩ ⟨b,hb⟩]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact prev (s-j) _ (by omega) (Nat.mod_lt _ (by decide))
def t1 : Table:=[(1,0),(0,1),(1,0),(0,1),(1,0),(0,1),(1,0),(0,1),(1,0),(0,1),(1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
def t2 : Table:=[(1,0),(1,1),(2,1),(2,2),(3,2),(3,3),(4,3),(4,4),(5,4),(5,5),(5,5),(5,4),(4,4),(4,3),(3,3),(3,2),(2,2),(2,1)]
def t3 : Table:=[(1,0),(1,2),(4,2),(4,6),(9,6),(9,12),(16,12),(16,20),(25,20),(25,29),(33,29),(33,35),(37,35),(37,37),(37,37),(37,35),(33,35),(33,29)]
def t4 : Table:=[(1,0),(2,2),(6,4),(10,10),(19,16),(28,28),(44,40),(60,60),(85,80),(109,109),(141,136),(170,169),(203,198),(231,229),(259,254),(280,277),(297,292),(305,301)]
def t5 : Table:=[(1,0),(2,3),(9,6),(16,19),(38,32),(60,66),(110,100),(160,170),(254,240),(347,361),(496,479),(639,655),(839,821),(1024,1040),(1255,1238),(1458,1472),(1684,1670),(1866,1876)]
def t6 : Table:=[(1,0),(3,3),(12,9),(28,28),(66,60),(126,126),(235,226),(393,393),(638,627),(969,969),(1427,1416),(2006,2005),(2735,2726),(3599,3596),(4600,4594),(5711,5705),(6899,6896),(8126,8117)]
theorem link1 : Link 0 true [(1,0)] t1:=by unfold Link; decide +kernel
theorem link2 : Link 1 false t1 t2:=by unfold Link; decide +kernel
theorem link3 : Link 2 true t2 t3:=by unfold Link; decide +kernel
theorem link4 : Link 3 false t3 t4:=by unfold Link; decide +kernel
theorem link5 : Link 4 true t4 t5:=by unfold Link; decide +kernel
theorem link6 : Link 5 false t5 t6:=by unfold Link; decide +kernel
theorem complete : Correct 6 false t6:=by
 have a : Correct 1 true t1:=step start link1
 have b : Correct 2 false t2:=step a link2
 have c : Correct 3 true t3:=step b link3
 have d : Correct 4 false t4:=step c link4
 have e : Correct 5 true t5:=step d link5
 exact step e link6
theorem capacities : size 6 false 17 0=8126∧size 6 false 17 1=8117:=by
 rw [complete 17 0 (by decide) (by decide),complete 17 1 (by decide) (by decide)]
 decide +kernel
theorem enough (b : Fin 2) : 8112 ≤ (roots b.val).length:=by
 rw [roots_size]
 have:=capacities
 rcases (show b.val=0∨b.val=1 by omega) with e | e <;> rw [e] <;> omega
end A156.Antichain
end
section
namespace A156.LastBits
def quota (cost rate : Rat):=(cost / rate).floor
theorem exact_quota (cost : Rat) {r : Rat} (hr : 0 < r) (n : Nat) :
    r * (n : Rat) ≤ cost ↔ (n : Int) ≤ quota cost r:=by
  have div : (cost / r) * r=cost:=by
    rw [Rat.div_def,Rat.mul_assoc,Rat.inv_mul_cancel _ (by grind),Rat.mul_one]
  rw [quota,Rat.le_floor_iff,Rat.intCast_natCast,Rat.mul_comm r]
  constructor
  · intro h
    apply Rat.le_of_mul_le_mul_right _ hr
    rw [div]
    exact h
  · intro h
    have b:=Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hr)
    rwa [div] at b
theorem positive_power {r : Rat} (hr : 0 < r) (n : Nat) : 0 < r^n:=by
  induction n with
  | zero=>rw [Rat.pow_zero]; decide
  | succ n ih=>rw [Rat.pow_succ]; exact Rat.mul_pos ih hr
end A156.LastBits
end
section
namespace A156.SheetPopulation
open scoped Classical
noncomputable section
variable {T : Type}
def count (xs : List T) (p : T→ Prop) : Nat:=xs.countP fun x ↦ decide (p x)
def active (has : T→ Prop) (room : T→ Nat) (x : T):=has x∧0 < room x
def bad (has : T→ Prop) (room : T→ Nat) (y : Nat) (x : T):=has x∧room x < y
theorem split (xs : List T) (has : T→ Prop) (room : T→ Nat) (y : Nat) (hy : 0 < y) :
   count xs has ≤ count xs (active has room) + count xs (bad has room y):=by
 unfold count
 induction xs with
 | nil=>simp
 | cons x t ih =>
   simp only [List.countP_cons]
   by_cases h : has x
   · by_cases p : 0 < room x
     · have a : active has room x:=⟨h,p⟩
       simp only [h,a,decide_true,if_true]
       split <;> omega
     · have b : bad has room y x := ⟨h,by omega⟩
       simp only [h,b,decide_true,if_true]
       split <;> omega
   · have a : ¬ active has room x:=fun u ↦ h u.1
     have b : ¬ bad has room y x:=fun u ↦ h u.1
     simpa only [a,b,h,decide_false,Bool.false_eq_true,if_false,Nat.add_zero] using ih
def base : Nat:=2^160
def presentPart : Nat:=2^160 - 2^27
def activePart : Nat:=2^160 - 2^27 - 1
theorem weighted {n p a : Nat} (hp : presentPart * n ≤ base * p)
    (ha : activePart * n ≤ base * a) (b h : Nat) :
    (b * presentPart + h * activePart) * n ≤ base * (b * p + h * a):=by
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc,
    Nat.mul_left_comm base b,Nat.mul_left_comm base h]
  exact Nat.add_le_add (Nat.mul_le_mul_left b hp) (Nat.mul_le_mul_left h ha)
end
end A156.SheetPopulation
end
section
namespace A156.SheetBonus
def positive : Rat:=(SheetPopulation.activePart : Rat) / SheetPopulation.base
def strike : Rat:=128 / 150 + 1 / 2^52
def allocation : Rat:=strike / 2^24
def maskRate : Rat:=strike / 2^26
def reserveRate : Rat:=1 / (8755824 * 2^240)
def remaining : Rat:=positive * allocation - maskRate - reserveRate
theorem exact :
  0 ≤ positive∧0 ≤ allocation∧0 ≤ maskRate∧0 ≤ reserveRate ∧
  strike / 2^25 < remaining∧0 < remaining ∧
  maskRate + reserveRate + remaining=positive * allocation:=by
 decide +kernel
theorem reserve (q : Nat) (h : 8755824 ≤ q) :
  (1 : Rat) / 2^367 ≤ (q : Rat) * (reserveRate / 2^127):=by
 have eq : (1 : Rat) / 2^367=(8755824 : Rat) * (reserveRate / 2^127):=by
  decide +kernel
 rw [eq]
 exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (by decide +kernel)
theorem lower : (1 : Rat) / 2^25 < remaining:=by decide +kernel
theorem small : remaining ≤ positive * allocation:=by decide +kernel
theorem large (q : Nat) (h : 8755824 ≤ q) :
  (q : Rat) * (maskRate / 2^127) + 1 / 2^367 + (q : Rat) * (remaining / 2^127) ≤
   (q : Rat) * (positive * allocation / 2^127):=by
 have eq : positive * allocation / 2^127 =
   maskRate / 2^127 + reserveRate / 2^127 + remaining / 2^127:=by decide +kernel
 rw [eq,Rat.mul_add,Rat.mul_add]
 exact Rat.add_le_add_right.mpr (Rat.add_le_add_left.mpr (reserve q h))
end A156.SheetBonus
end


