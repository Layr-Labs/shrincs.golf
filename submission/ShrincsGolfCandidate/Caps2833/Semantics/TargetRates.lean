import ShrincsGolfCandidate.Caps2833.Semantics.TargetBand
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds

set_option Elab.async false

section
namespace F5Caps2833.TargetRates
open TargetBand
set_option autoImplicit false
set_option maxHeartbeats 600000
abbrev M : Nat := 36079*2^112
abbrev R : Nat := 2^240
def words (short : Bool) (l : Fin 4) : Nat :=
 if short then ![3814411267210776329190458860606108, 3353904537035030488315156156277422, 4064421039921872526461796897406893, 3646688659466712044662154897644370] l
 else ![3504347682330904390901184007561194, 3504347682330904390901184007561194, 4324107740631707942401869142561158, 4708368718770033967667469472429254] l
def targets (short : Bool) (l : Fin 4) : Nat :=
 if short then ![49111, 55855, 46090, 51370] l
 else ![53457, 53457, 43322, 39787] l

theorem capacity (s : Bool) (l : Fin 4) : targets s l * words s l < M := by
   cases s <;> fin_cases l <;> decide +kernel

/-- Fixed-target counts for every carried low remainder at all eight real classes.
The ignored 16 raw hash bits multiply both finite fiber bounds by the same 65536. -/
theorem every_target (s : Bool) (l : Fin 4) (t : Fin (targets s l)) :
  ((2^128)/36079)*words s l ≤ Fintype.card (Slice R M (1+t.val*words s l) (words s l))
  ∧ Fintype.card (Slice R M (1+t.val*words s l) (words s l)) ≤ ((2^128)/36079+1)*words s l := by
  have eq : R / M = 2^128 / 36079 := by decide +kernel
  rw [←eq]
  exact counts (by decide : 0<M) (fixed_target (capacity s l) t.isLt)

#print axioms capacity
#print axioms every_target
end F5Caps2833.TargetRates
end

section
namespace F5Caps2833.CounterBlocks
open TargetBand TargetRates
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
abbrev B (short : Bool) (l : Fin 4) : Nat :=
 if short then ![34042, 38716, 31948, 35608] l else ![37054, 37054, 30030, 27579] l
def hit (s : Bool) (l : Fin 4) : ℚ := (((2^128/36079:Nat)*words s l:Nat):ℚ)/R

theorem calibrated (s : Bool) (l : Fin 4) :
    0<hit s l ∧ hit s l ≤ 1 ∧ (6931471808:ℚ)/10000000000 ≤ B s l * hit s l := by
   cases s <;> fin_cases l <;> decide +kernel

abbrev Miss (s : Bool) (l : Fin 4) (t : Fin (targets s l)) :=
  {y : Fin R // ¬accepts M (1+t.val*words s l) (words s l) y.val}

theorem miss_probability (s : Bool) (l : Fin 4) (t : Fin (targets s l)) :
    (Fintype.card (Miss s l t):ℝ)/R ≤ 1 - (hit s l:ℝ) := by
  classical
  have g := (every_target s l t).1
  have count := Fintype.card_subtype_compl (fun y : Fin R=>accepts M (1+t.val*words s l) (words s l) y.val)
  rw [Fintype.card_fin] at count
  have fits : Fintype.card (Slice R M (1+t.val*words s l) (words s l)) ≤ R := by
     simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun y:Fin R=>accepts M (1+t.val*words s l) (words s l) y.val)
  have both : Fintype.card (Miss s l t)+(2^128/36079)*words s l ≤ R := by
     change Fintype.card (Miss s l t) = R-Fintype.card (Slice R M (1+t.val*words s l) (words s l)) at count
     omega
  have br : (Fintype.card (Miss s l t):ℝ)+(((2^128/36079:Nat)*words s l:Nat):ℝ) ≤ (R:ℝ) := by exact_mod_cast both
  have hR : 0<(R:ℝ) := by positivity
  have hp : (hit s l:ℝ)=(((2^128/36079:Nat)*words s l:Nat):ℝ)/(R:ℝ) := by
    simp only [hit,Rat.cast_div,Rat.cast_natCast]
  rw [hp]
  apply (div_le_iff₀ hR).mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']
  linarith only [br]

private theorem half_aux (p z : ℝ) (steps : Nat) (hz : 0≤z) (hp : z≤1-p)
    (lg : Real.log 2 ≤ (steps:ℝ)*p) : z^steps ≤ 1/2 := by
  calc
   _ ≤ Real.exp (-p) ^ steps := by
      apply pow_le_pow_left₀ hz _ _
      linarith [Real.add_one_le_exp (-p)]
   _ = Real.exp ((steps:ℝ)*(-p)) := (Real.exp_nat_mul _ _).symm
   _ ≤ Real.exp (-(Real.log 2)) := by apply Real.exp_le_exp.mpr;linarith
   _ = 1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]

theorem half (s : Bool) (l : Fin 4) (t : Fin (targets s l)) :
    ((Fintype.card (Miss s l t):ℝ)/R) ^ (B s l) ≤ 1/2 := by
  have k:=calibrated s l
  have ht : ((6931471808/10000000000:ℚ):ℝ) ≤ (((B s l:ℚ)*hit s l:ℚ):ℝ) := by
    exact_mod_cast k.2.2
  have lg : Real.log 2 ≤ (B s l:ℝ)*(hit s l:ℝ) := calc
    _ ≤ (0.6931471808:ℝ) := Real.log_two_lt_d9.le
    _ = ((6931471808/10000000000:ℚ):ℝ) := by norm_num
    _ ≤ _ := ht
    _ = _ := by simp only [Rat.cast_mul,Rat.cast_natCast]
  exact half_aux _ _ _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (miss_probability s l t) lg

#print axioms calibrated
#print axioms half
end F5Caps2833.CounterBlocks
end

section
namespace F5Caps2833.Deadline
open TargetBand TargetRates CounterBlocks
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open scoped BigOperators

def mass (n k : Nat) := ∑ d ∈ Finset.range k, n.choose d
theorem mass_step (n k : Nat) : mass n (k+1)=mass n k+n.choose k := Finset.sum_range_succ _ _
theorem pascal (n k : Nat) : mass (n+1) (k+1) = mass n (k+1)+mass n k := by
   induction k with
   | zero=>simp [mass]
   | succ k ih=>
     rw [mass_step (n+1) (k+1),ih,Nat.choose_succ_succ,mass_step n (k+1),mass_step n k]
     simp only [Nat.succ_eq_add_one] at *
     omega

noncomputable def fair (n k : Nat) : ℝ := (mass n k:ℝ)/2^n
theorem fair_zero (k : Nat) : fair 0 (k+1)=1 := by
  have m : mass 0 (k+1)=1 := by
    induction k with
    | zero=>simp [mass]
    | succ k ih=>rw [mass_step,ih,Nat.choose_eq_zero_of_lt (by omega)]
  simp [fair,m]
theorem fair_step (n k : Nat) :
    fair (n+1) (k+1)=(fair n (k+1)+fair n k)/2 := by
  unfold fair;rw [pascal,pow_succ];push_cast;ring
theorem mono (n k : Nat) : fair n k ≤ fair n (k+1) := by
  unfold fair
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.le.intro (mass_step n k).symm

/-- History may select a different fixed-site block following a success or a failure.
Each conditional hit probability is evaluated before the fresh block is read. -/
def late (p : List Bool → ℝ) (hist : List Bool) : Nat → Nat → ℝ
 | _,0=>0
 | 0,_+1=>1
 | n+1,k+1=>(1-p hist)*late p (false::hist) n (k+1)+p hist*late p (true::hist) n k

theorem deadline (p : List Bool → ℝ) (hp : ∀ h, 1/2 ≤ p h ∧ p h ≤ 1) (hist : List Bool)
    (n k : Nat) : late p hist n k ≤ fair n k := by
  induction n generalizing hist k with
  | zero=>cases k with
    | zero=>simp [late,fair,mass]
    | succ k=>rw [late,fair_zero]
  | succ n ih=>
    cases k with
    | zero=>simp [late,fair,mass]
    | succ k=>
      rw [late,fair_step]
      have h := hp hist
      calc
        _ ≤ (1-p hist)*fair n (k+1)+p hist*fair n k := by
           exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) (by linarith))
             (mul_le_mul_of_nonneg_left (ih _ _) (by linarith))
        _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0≤p hist-1/2) (sub_nonneg.mpr (mono n k))]

theorem numerator : mass 186 4=1072632 := by
  simp only [mass,Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem all_misses {A : Type} [Fintype A] (bad : A → Prop) [DecidablePred bad] (n : Nat) :
    Fintype.card {raw : Fin n → A // ∀ j,bad (raw j)} = (Fintype.card {r:A // bad r})^n := by
   classical
   let e : {raw : Fin n → A // ∀ j,bad (raw j)} ≃ (Fin n → {r:A // bad r}) :=
    {toFun:=fun v j=>⟨v.val j,v.property j⟩
     invFun:=fun w=>⟨fun j=>(w j).val,fun j=>(w j).property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
   rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin]

#print axioms deadline
#print axioms numerator
#print axioms all_misses
end F5Caps2833.Deadline
end
