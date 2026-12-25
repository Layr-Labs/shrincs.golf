-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.DetFMSalt
import ShrincsGolfCandidate.Match.CodeWCen
import ShrincsGolfCandidate.Match.CodeWFireNum
import ShrincsGolfCandidate.S2795.CenLoad
import ShrincsGolfCandidate.S2795.CenThin
import ShrincsGolfCandidate.S2795.CenBound
import ShrincsGolfCandidate.S2795.Cost
set_option debug.skipKernelTC true
/-! # Weighted middle code: the parts of the coverage bound that hold for every number of leaves. From `S2795/Security`, `Closing`, `CenGame`, `CenSplit`, `FireLoad`, `CenValue`, `CenStrong`, `CenSecond`, `CrossFact` (`CodeWLaw.lean`) -/
namespace ShrincsGolfCandidate.CodeW.Sheet
export ShrincsGolfCandidate.S2795.Sheet (slot s3 sm fr fire cdv expsum)
end ShrincsGolfCandidate.CodeW.Sheet
namespace ShrincsGolfCandidate.CodeW.Cen
export ShrincsGolfCandidate.S2795.Cen (peak expsum_le binom_le cdv_le mC mL mC_mono mC_add mC_mul mC_mul' mC_const mL_mono at1 at1_cons Law ev_const ev_mul ev_sum oth oth2 oth_eq oth2_comm max_le_centred_real ev_max_le_shift ev_max_le_centred_ofReal)
end ShrincsGolfCandidate.CodeW.Cen
section
namespace ShrincsGolfCandidate.CodeW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000

/-- Salts. -/
abbrev Salt : Type := ZMod (2 ^ ShrincsGolfCandidate.S2769.SALT_BITS)

noncomputable def ofQ (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)

end ShrincsGolfCandidate.CodeW.Security

end
section
namespace ShrincsGolfCandidate.CodeW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000
set_option maxRecDepth 65536

/-- Constant in the second-moment step: `2^-46` up to `2^96` queries, then `2^-101`. -/
def thE (Q : Nat) : Nat := if Q ≤ 2 ^ 96 then ShrincsGolfCandidate.S2769.TH_A else ShrincsGolfCandidate.S2769.TH_B
theorem ofQ_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ofQ (a + b) = ofQ a + ofQ b := by
  unfold ofQ; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
theorem ofQ_mul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : ofQ (a * b) = ofQ a * ofQ b := by
  unfold ofQ; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]
theorem ofQ_mono {a b : ℚ} (h : a ≤ b) : ofQ a ≤ ofQ b := ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem ofQ_nat (n : Nat) : ofQ n = n := by unfold ofQ; rw [Rat.cast_natCast, ENNReal.ofReal_natCast]
theorem ofQ_pow (n : Nat) : ofQ (2 ^ n) = 2 ^ n := by have := ofQ_nat (2 ^ n); push_cast at this; exact this
theorem ofQ_pow_inv (n : Nat) : ofQ (1 / 2 ^ n) = (2 ^ n)⁻¹ := by
  unfold ofQ; rw [Rat.cast_div, Rat.cast_one, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; exact ofQ_pow n

theorem twoTier_avg {Ω : Type} (σ : ProbComp Ω) (f : Ω → ℝ≥0∞) (card : Ω → Nat) {Ms Mw : Nat} {β k b εs εw : ℝ≥0∞}
    (hs : ∀ ω, Ms ≤ card ω → f ω ≤ β) (hw : ∀ ω, Mw ≤ card ω → f ω ≤ k * β) (hb : ∀ ω, f ω ≤ b)
    (hεs : Pr[fun ω => card ω < Ms | σ] ≤ εs) (hεw : Pr[fun ω => card ω < Mw | σ] ≤ εw) :
    expectedValue σ f ≤ (1 + k * εs) * β + b * εw := by
  have hpt : ∀ ω, f ω ≤ (β + (k * β) * ind (card ω < Ms)) + b * ind (card ω < Mw) := fun ω => by
    by_cases h1 : Ms ≤ card ω
    · exact (hs ω h1).trans (le_self_add.trans le_self_add)
    · by_cases h2 : Mw ≤ card ω
      · rw [ind_of (Nat.lt_of_not_le h1), mul_one]
        exact (hw ω h2).trans (le_add_self.trans le_self_add)
      · rw [ind_of (Nat.lt_of_not_le h2), mul_one]
        exact (hb ω).trans le_add_self
  refine (expectedValue_mono σ hpt).trans ?_
  rw [expectedValue_add, expectedValue_add, ev_const, ev_const_mul, ev_const_mul, ← probEvent_eq_ev_ind, ← probEvent_eq_ev_ind]
  calc _ ≤ β + k * β * εs + b * εw :=
        add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hεs)) (mul_le_mul' le_rfl hεw)
    _ = _ := by ring

end ShrincsGolfCandidate.CodeW.Security

end
section
namespace ShrincsGolfCandidate.CodeW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem qadd {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ofQ (a + b) = ofQ a + ofQ b := by
  unfold ofQ; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
theorem qmul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : ofQ (a * b) = ofQ a * ofQ b := by
  unfold ofQ; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]
theorem qmono {a b : ℚ} (h : a ≤ b) : ofQ a ≤ ofQ b := ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem qzero : ofQ 0 = 0 := by unfold ofQ; simp
theorem qone : ofQ 1 = 1 := by unfold ofQ; simp
theorem qnat (n : Nat) : ofQ n = n := by unfold ofQ; rw [Rat.cast_natCast, ENNReal.ofReal_natCast]
theorem qsum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, 0 ≤ f i) : ofQ (∑ i ∈ s, f i) = ∑ i ∈ s, ofQ (f i) := by
  unfold ofQ; rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg fun i hi => by exact_mod_cast h i hi]
theorem qtop (a : ℚ) : ofQ a ≠ ⊤ := ENNReal.ofReal_ne_top

theorem mC_ofQ {Body : Type} [Fintype Body] [Nonempty Body] (h : Body → ℚ) (h0 : ∀ b, 0 ≤ h b) : mC (fun b => ofQ (h b)) = ofQ (umean Body h) := by
  unfold mC umean
  have hc : (0 : ℚ) < Fintype.card Body := by exact_mod_cast Fintype.card_pos
  rw [div_eq_mul_inv, mul_comm (∑ a, h a), qmul (inv_nonneg.mpr hc.le), qsum _ _ fun b _ => h0 b]
  congr 1
  unfold ofQ
  rw [Rat.cast_inv, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hc), Rat.cast_natCast, ENNReal.ofReal_natCast]

theorem mL_ofQ : ∀ (q : Nat) (h : List Paired.Selection → ℚ), (∀ l, 0 ≤ h l) → mL q (fun l => ofQ (h l)) = ofQ (umean (Fin q → Paired.Selection) fun H => h (List.ofFn H))
  | 0, h, _ => by
      have : (fun H : Fin 0 → Paired.Selection => h (List.ofFn H)) = fun _ => h [] := by funext H; rw [List.ofFn_zero]
      rw [this, umean_const]; rfl
  | q + 1, h, h0 => by
      have e : umean (Fin (q + 1) → Paired.Selection) (fun H => h (List.ofFn H)) =
          umean Paired.Selection fun b => umean (Fin q → Paired.Selection) fun H => h (b :: List.ofFn H) := by
        rw [← umean_equiv (Fin.consEquiv fun _ : Fin (q + 1) => Paired.Selection), umean_prod]
        refine umean_congr fun b => umean_congr fun H => ?_
        rw [List.ofFn_succ]; rfl
      rw [e, ← mC_ofQ _ fun b => umean_nonneg fun H => h0 _]
      unfold mL
      congr 1; funext b
      exact mL_ofQ q (fun l => h (b :: l)) fun l => h0 _

abbrev lst (l : List Paired.Selection) : Set Paired.Selection := {c | c ∈ l}

theorem lst_ofFn {q : Nat} (H : Fin q → Paired.Selection) : lst (List.ofFn H) = Set.range H := by
  ext c; simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]

theorem sum_layer (a b : Nat) (g : Nat → Nat) : ∑ i : Fin (a + b), g (if a ≤ i.val then 1 else 0) = a * g 0 + b * g 1 := by
  rw [Fin.sum_univ_add]
  congr 1
  · rw [Finset.sum_congr rfl fun i _ => by rw [Fin.val_castAdd, if_neg (by omega)], Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rw [Finset.sum_congr rfl fun i _ => by rw [Fin.val_natAdd, if_pos (by omega)], Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end ShrincsGolfCandidate.CodeW.Cen

end
section
namespace ShrincsGolfCandidate.CodeW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem get_ofFn {G : (q : Nat) → (Fin q → Paired.Selection) → ℚ} {q : Nat} (H : Fin q → Paired.Selection) : G (List.ofFn H).length (List.ofFn H).get = G q H := by
  have h : ∀ (l : List Paired.Selection) (e : l.length = q), G l.length l.get = G q fun i => l.get (i.cast e.symm) := fun l e => by subst e; rfl
  rw [h _ List.length_ofFn]; congr 1; funext i; simp

theorem s3_eq (f : Nat → ℚ) : ∑ k ∈ Finset.range 3, f k = Sheet.s3 f := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl
theorem acc_le {V Z : Nat} (C M : Nat) (h : V ≤ Z) : ((V * C * M : Nat) : ℝ≥0∞) / 2 ^ 256 ≤ ofQ (((Z * C * M : Nat) : ℚ) / 2 ^ 256) := by
  have : ofQ (((Z * C * M : Nat) : ℚ) / 2 ^ 256) = ((Z * C * M : Nat) : ℝ≥0∞) / 2 ^ 256 := by
    unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by positivity), Rat.cast_natCast, ENNReal.ofReal_natCast]
    congr 1; rw [Rat.cast_pow, Rat.cast_ofNat, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  rw [this]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right M (Nat.mul_le_mul_right C h))) _

end ShrincsGolfCandidate.CodeW.Cen

end
section
namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open ShrincsGolfCandidate.CodeW.Cen
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem foldl_sum (f : Nat → ℚ) (n : Nat) : (List.range n).foldl (fun s i => s + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl

end ShrincsGolfCandidate.CodeW.Fire

end
section
namespace ShrincsGolfCandidate.CodeW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem sm_eq (n : Nat) (g : Nat → Nat) : Sheet.sm n g = ∑ i ∈ Finset.range n, g i := by
  unfold Sheet.sm
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl

/-- Factor per signature for `Law.two`. -/
noncomputable def gam : ℝ≥0∞ := ofQ (1 + 1 / 10 ^ 9)
theorem gam_one : 1 ≤ gam := by rw [← qone]; exact qmono (by norm_num)
theorem qpow {a : ℚ} (ha : 0 ≤ a) (n : Nat) : ofQ a ^ n = ofQ (a ^ n) := by
  unfold ofQ; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]

/-- The same-path part of the variance costs at most its price in the mean. -/
theorem pay (a D s x κ L H P : ℚ) (ha : 0 ≤ a) (hD : 0 < D) (hs : 0 ≤ s) (hL : 0 ≤ L) (h : a * x ≤ κ / 2 ^ 8 * (4 * D)) :
    a ^ 2 * (s * (x * (L / 2 ^ 285 + P / 2 ^ 440))) / (4 * D) + a * (s * (H / 2 ^ 260)) ≤
      a ^ 2 * (s * x * P / 2 ^ 440) / (4 * D) + a * (s * (H * 2 ^ 33 + κ * L) / 2 ^ 293) := by
  have h1 : a * x / (4 * D) ≤ κ / 2 ^ 8 := by rw [div_le_iff₀ (by positivity)]; exact h
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a * s * L / 2 ^ 285 by positivity)
  have e1 : a ^ 2 * (s * (x * (L / 2 ^ 285 + P / 2 ^ 440))) / (4 * D) =
      a * x / (4 * D) * (a * s * L / 2 ^ 285) + a ^ 2 * (s * x * P / 2 ^ 440) / (4 * D) := by ring
  have e2 : a * (s * (H * 2 ^ 33 + κ * L) / 2 ^ 293) = κ / 2 ^ 8 * (a * s * L / 2 ^ 285) + a * (s * (H / 2 ^ 260)) := by ring
  rw [e1, e2]; linarith

end ShrincsGolfCandidate.CodeW.Cen

end
section
namespace ShrincsGolfCandidate.CodeW.Cross

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open ShrincsGolfCandidate.CodeW.Cen
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem cT_nonneg (q : Nat) : 0 ≤ cT q := by unfold cT; positivity

end ShrincsGolfCandidate.CodeW.Cross

end

-- 2026-12-18, Kasimir. A bound for the diagonal and pair terms when
-- applying a single threshold to the sum over all paths.
namespace ShrincsGolfCandidate.CodeW.PathClip
open Finset
set_option maxHeartbeats 1800000
def high (t x : ℚ) := max (x-t) 0
def charge (t x : ℚ) := x^2 - high t x ^ 2
def cross (t x y : ℚ) := charge t (x+y) - charge t x - charge t y
def cap (t x y : ℚ) := min (x*y) (t^2/2)

theorem charge_eq (t x : ℚ) :
    charge t x = min t x ^ 2 + 2*t*(x-min t x) := by
  unfold charge high
  rcases le_total t x with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h)]; ring

theorem flip (t x : ℚ) :
    charge t x = 2*t*x - t^2 + high x t ^ 2 := by
  unfold charge high
  rcases le_total t x with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring

variable {t x y z : ℚ}

theorem convex (x y z t : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    high t (x+z)^2 + high t (y+z)^2 ≤ high t (x+y+z)^2 + high t z^2 := by
  unfold high
  by_cases a : 0 ≤ z-t
  · rw [max_eq_left a,max_eq_left (show 0 ≤ x+z-t by linarith),
      max_eq_left (show 0 ≤ y+z-t by linarith),
      max_eq_left (show 0 ≤ x+y+z-t by linarith)]
    nlinarith
  · have u : max (x+z-t) 0 + max (y+z-t) 0 ≤ max (x+y+z-t) 0 := by
      simp only [max_def]; split_ifs <;> linarith
    have e := pow_le_pow_left₀ (add_nonneg (le_max_right _ _) (le_max_right _ _)) u 2
    nlinarith only [e,mul_nonneg (le_max_right (x+z-t) 0) (le_max_right (y+z-t) 0),
      sq_nonneg (max (z-t) 0)]

theorem pair_le (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cross t x y ≤ 2 * cap t x y := by
  rw [cap,mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 2)]
  refine le_min ?_ ?_
  · have c := convex x y 0 t hx hy
    simp only [add_zero,show high t 0 = 0 by unfold high; exact max_eq_right (by linarith)] at c
    unfold cross charge
    linarith
  · have b : high (x+y) t ≤ high x t := max_le_max (by linarith) le_rfl
    have h := pow_le_pow_left₀ (show 0 ≤ high (x+y) t from le_max_right _ _) b 2
    unfold cross
    rw [flip,flip t x,flip t y]
    linarith only [h, sq_nonneg (high y t)]

private theorem sq3 (a b c t : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ab : a+b ≤ t) (ac : a+c ≤ t) (bc : b+c ≤ t) : a^2+b^2+c^2 ≤ t^2 := by
  have large (u v w : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
      (uv : u+v ≤ t) (uw : u+w ≤ t) (h : t ≤ 2*u) :
      u^2+v^2+w^2 ≤ t^2 := by
    have e := mul_nonneg (show 0 ≤ t-u by linarith) (show 0 ≤ 3*u-t by linarith)
    linarith only [e,pow_le_pow_left₀ hv (show v ≤ t-u by linarith) 2,
      pow_le_pow_left₀ hw (show w ≤ t-u by linarith) 2]
  by_cases a' : t ≤ 2*a
  · exact large a b c ha hb hc ab ac a'
  by_cases b' : t ≤ 2*b
  · linarith only [large b a c hb ha hc (by linarith) bc b']
  by_cases c' : t ≤ 2*c
  · linarith only [large c a b hc ha hb (by linarith) (by linarith) c']
  linarith only [pow_le_pow_left₀ ha (show a ≤ t/2 by linarith) 2,
    pow_le_pow_left₀ hb (show b ≤ t/2 by linarith) 2,
    pow_le_pow_left₀ hc (show c ≤ t/2 by linarith) 2,sq_nonneg t]

private theorem short (hx : 0 ≤ x) (hy : 0 ≤ y) (a : x+y ≤ t) (z : ℚ) :
    charge t (x+y+z)+charge t x+charge t y+charge t z ≤
    charge t (x+y)+charge t (x+z)+charge t (y+z) := by
  have f : ∀ u ≤ t, high t u = 0 := fun u h => max_eq_right (sub_nonpos.mpr h)
  unfold charge
  rw [f _ a,f x (by linarith),f y (by linarith)]
  linarith only [convex x y z t hx hy]

theorem subadd (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    cross t x (y+z) ≤ cross t x y + cross t x z := by
  unfold cross
  by_cases a : x+y ≤ t
  · rw [← add_assoc x y z]
    linarith only [short hx hy a z]
  by_cases b : x+z ≤ t
  · have h := short hx hz b y
    rw [add_assoc x z y,add_comm z y] at h
    linarith only [h]
  by_cases c : y+z ≤ t
  · have h := short hy hz c x
    rw [add_comm _ x,add_comm y x,add_comm z x] at h
    linarith only [h]
  have f (i j : ℚ) (hi : 0 ≤ i) (hj : 0 ≤ j) (h : ¬ i+j ≤ t) :
      high i t + high j t ≤ t := by unfold high; simp only [max_def]; split_ifs <;> linarith
  have p := sq3 (high x t) (high y t) (high z t) t
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (f x y hx hy a)
    (f x z hx hz b) (f y z hy hz c)
  have f0 : high (x+(y+z)) t = 0 := max_eq_right (by linarith)
  simp only [flip,f0]
  linarith only [p, sq_nonneg (high (x+y) t),sq_nonneg (high (x+z) t),sq_nonneg (high (y+z) t)]

variable {ι : Type} [DecidableEq ι]

theorem row_le (ht : 0 ≤ t) (hx : 0 ≤ x) (f : ι → ℚ) (hf : ∀ i, 0 ≤ f i) (s : Finset ι) :
    cross t x (∑ i ∈ s, f i) ≤ 2 * ∑ i ∈ s, cap t x (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [cross,charge_eq,min_eq_right ht]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,mul_add]
    exact (subadd ht hx (hf i) (sum_nonneg fun j _ => hf j)).trans
      (add_le_add (pair_le ht hx (hf i)) ih)

def crossTerms (t : ℚ) (f : ι → ℚ) (s : Finset ι) :=
  ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else cap t (f i) (f j)

private theorem add_mutual (f : ι → ℚ) {i : ι} {s : Finset ι} (h : i ∉ s) :
    crossTerms t f (insert i s) = 2 * (∑ j ∈ s, cap t (f i) (f j)) + crossTerms t f s := by
  have p : ∀ j ∈ s, i ≠ j := fun j hj e => h (e.symm ▸ hj)
  unfold crossTerms
  rw [sum_insert h,sum_insert h,if_pos rfl,zero_add]
  simp only [sum_insert h,sum_add_distrib]
  rw [sum_congr rfl (fun j hj => if_neg (p j hj))]
  have e : (∑ j ∈ s, if j = i then 0 else cap t (f j) (f i)) =
      ∑ j ∈ s, cap t (f i) (f j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [if_neg (p j hj).symm,cap,cap,mul_comm (f i)]
  rw [e,two_mul,add_assoc]

theorem clips (ht : 0 ≤ t) (f : ι → ℚ) (hf : ∀ i, 0 ≤ f i) (s : Finset ι) :
    charge t (∑ i ∈ s, f i) ≤ (∑ i ∈ s, charge t (f i)) + crossTerms t f s := by
  induction s using Finset.induction_on with
  | empty => simp [crossTerms,charge_eq,min_eq_right ht]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,add_mutual f hi]
    have b := row_le ht (hf i) f hf s
    unfold cross at b
    linarith only [b,ih]

end ShrincsGolfCandidate.CodeW.PathClip

-- 2026-12-18, Kasimir. Apply the common threshold to both coordinates
-- before estimating the pair terms in each visitor class.

namespace ShrincsGolfCandidate.CodeW.PathClip
open Finset
set_option maxHeartbeats 1300000
variable {ι : Type} {t x y : ℚ}

theorem tilt (t : ℚ) (h : y ≤ x) :
    charge t x ≤ charge t y + 2*t*(x-y) := by
  rw [flip,flip t y]
  have e : high x t ≤ high y t := max_le_max (sub_le_sub_left h t) le_rfl
  linarith only [pow_le_pow_left₀ (show 0 ≤ high x t from le_max_right _ _) e 2]

theorem trim_exact (t x : ℚ) :
    charge t x = charge t (min t x) + 2*t*(x-min t x) := by
  rw [charge_eq,charge_eq, min_eq_right (min_le_left t x)]
  ring

theorem trimmed_clips [DecidableEq ι] (ht : 0 ≤ t) (f : ι → ℚ)
    (hf : ∀ i, 0 ≤ f i) (s : Finset ι) :
    charge t (∑ i ∈ s, f i) ≤ (∑ i ∈ s, charge t (f i)) +
      crossTerms t (fun i => min t (f i)) s := by
  have e := clips ht (fun i => min t (f i)) (fun i => le_min ht (hf i)) s
  have h := tilt t (sum_le_sum (s := s) (fun i _ => min_le_right t (f i)))
  have a : (∑ i ∈ s, charge t (f i)) =
      (∑ i ∈ s, charge t (min t (f i))) +
        2*t*((∑ i ∈ s, f i) - ∑ i ∈ s, min t (f i)) := by
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => trim_exact t (f i)
  linarith only [h,e,a]

def cell (t mass joint left right : ℚ) :=
  min (min joint (mass*(t^2/2))) (min (t*left) (t*right))

theorem cell_bound (ht : 0 ≤ t) (s : Finset ι) (p f g : ι → ℚ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, p i * cap t (min t (f i)) (min t (g i))) ≤
      cell t (∑ i ∈ s, p i) (∑ i ∈ s, p i * (f i * g i))
        (∑ i ∈ s, p i * f i) (∑ i ∈ s, p i * g i) := by
  unfold cell cap
  rw [sum_mul,mul_sum,mul_sum]
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi)
    exact (min_le_left _ _).trans (mul_le_mul (min_le_right _ _) (min_le_right _ _)
      (le_min ht (hg i hi)) (hf i hi))
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_right _ _) (hp i hi)
  · refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm t (p i),mul_comm t (f i)]
    apply mul_le_mul_of_nonneg_left _ (hp i hi)
    exact (min_le_left _ _).trans (mul_le_mul (min_le_right _ _) (min_le_left _ _)
      (le_min ht (hg i hi)) (hf i hi))
  · refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm t (p i)]
    apply mul_le_mul_of_nonneg_left _ (hp i hi)
    exact (min_le_left _ _).trans (mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min ht (hg i hi)) ht)

end ShrincsGolfCandidate.CodeW.PathClip

-- 2026-12-18, Kasimir. Apply the centred quadratic estimate from
-- S2795.CenBound separately at the actual heavy mean.
-- Adapted from CodeWJ9Load and WinClose in Sikloon-btc PR 1008 and
-- PiHiker's 2026-12-16 changes to matejbester PR 974.
namespace ShrincsGolfCandidate.CodeW.PathClip
open OracleComp OracleComp.EvalDist
open scoped ENNReal
set_option maxHeartbeats 1400000

theorem scalar {a m c e v x b : ℝ} (ha : 0 < a) (hc : a*m < c)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hv : e*x ≤ v)
    (he : 4*(c-a*m+b) ≤ a*e) (cost : a^2*v ≤ 4*b*(c-a*m+b)) :
    0 ≤ 2*(b-a*x) ∧
    (a^2*(v-e*x)+(2*(b-a*x))^2) / (4*(c-a*(m-x)+2*(b-a*x))) ≤ b-a*x := by
  have H := mul_le_mul_of_nonneg_right he (mul_nonneg ha.le hx)
  have V := mul_le_mul_of_nonneg_left hv (sq_nonneg a)
  have p : 0 < c-a*m+b := by linarith
  have bound : a*x ≤ b := by
    refine (mul_le_mul_iff_left₀ p).mp ?_
    linarith only [H,V,cost]
  have z : 0 ≤ 2*(b-a*x) := by linarith
  refine ⟨z,(div_le_iff₀ (by linarith [mul_nonneg ha.le hx])).mpr ?_⟩
  linarith only [cost,H]

theorem centred {α : Type} (mx : ProbComp α) {a c m e v b r : ℝ}
    (ha : 0 < a) (hc : a*m < c) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (he : 4*(c-a*m+b) ≤ a*e)
    (cost : a^2*v ≤ 4*b*(c-a*m+b))
    (f l g u : α → ℝ≥0∞) (split : ∀ t, f t ≤ l t + (g t + u t))
    (mean : expectedValue mx l + expectedValue mx g ≤ ENNReal.ofReal m)
    (joint : expectedValue mx (fun t => l t ^ 2) + ENNReal.ofReal e * expectedValue mx g ≤
      expectedValue mx l ^ 2 + ENNReal.ofReal v)
    (cap : ENNReal.ofReal e * expectedValue mx g ≤ ENNReal.ofReal v)
    (tail : expectedValue mx u ≤ ENNReal.ofReal r) :
    expectedValue mx (fun t => max (ENNReal.ofReal c) (ENNReal.ofReal a * f t)) ≤
      ENNReal.ofReal (c + b + a*r) := by
  have ne : 0 ≤ e := by nlinarith
  have mg := le_add_self.trans mean
  obtain ⟨x,hx,hg⟩ : ∃ x : ℝ, 0 ≤ x ∧ expectedValue mx g = ENNReal.ofReal x :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top mg)).symm⟩
  rw [hg] at mg mean
  rw [hg,← ENNReal.ofReal_mul ne] at cap joint
  have xm := (ENNReal.ofReal_le_ofReal_iff hm).mp mg
  have xv := (ENNReal.ofReal_le_ofReal_iff hv).mp cap
  obtain ⟨hs,bound⟩ := scalar ha hc hx hb xv he cost
  have j : expectedValue mx (fun t => l t ^ 2) ≤ expectedValue mx l ^ 2 + ENNReal.ofReal (v-e*x) := by
    apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := e*x))
    rw [add_assoc, ← ENNReal.ofReal_add (sub_nonneg.mpr xv) (mul_nonneg ne hx),sub_add_cancel]
    exact joint
  have m1 : expectedValue mx l ≤ ENNReal.ofReal (m-x) := by
    rw [ENNReal.ofReal_sub _ hx]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top mean
  have t1 : expectedValue mx (fun t => g t + u t) ≤ ENNReal.ofReal (x+r) := by
    rw [expectedValue_add,hg,ENNReal.ofReal_add hx hr]
    exact add_le_add le_rfl tail
  refine (S2795.Cen.ev_max_le_centred_ofReal mx (cR := c) ha.le (sub_nonneg.mpr xm)
    (by linarith [mul_nonneg ha.le hx]) (sub_nonneg.mpr xv) (add_nonneg hx hr) hs
    f l _ split m1 j t1).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith only [bound]
end ShrincsGolfCandidate.CodeW.PathClip

-- 2026-12-18, Kasimir. Clipping the coverage of the sum over paths.

namespace ShrincsGolfCandidate.CodeW.PathClip
open Paired (Selection)
open Finset
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem charge_div (t x n : ℚ) (hn : 0 < n) :
    charge (t/n) (x/n) = charge t x / n / n := by
  rw [charge_eq, charge_eq, min_div_div_right hn.le]
  ring

theorem scaled {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : ℚ} (ht : 0 ≤ t) (f : ι → ℚ) (hf : ∀ i, 0 ≤ f i) :
    charge (t / (Fintype.card ι : ℚ)) (umean ι f) ≤
      (umean ι (fun i => charge t (f i)) +
        umean ι (fun i => ∑ j : ι, if j = i then 0 else cap t (min t (f i)) (min t (f j)))) /
        (Fintype.card ι : ℚ) := by
  have hn : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold umean
  rw [charge_div _ _ _ hn, ← add_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hn.le) hn.le
  have h := trimmed_clips ht f hf univ
  unfold crossTerms at h
  simpa only [@eq_comm ι] using h

variable {U q : ℕ} [NeZero U]

def diagonal (U : ℕ) [NeZero U] (t : ℚ) (S : Set Selection) :=
  umean (Pth U) fun i => charge t (View.Route.pathCov U S i)

def pairs (U : ℕ) [NeZero U] (t : ℚ) (S : Set Selection) :=
  umean (Pth U) fun i => ∑ j : Pth U,
    if j = i then 0 else cap t (min t (View.Route.pathCov U S i)) (min t (View.Route.pathCov U S j))

theorem cuts {t : ℚ} (ht : 0 ≤ t) (S : Set Selection) :
    diagonal U t S ≤ umean (Pth U) (fun i => View.Route.pathCov U S i ^ 2) ∧
    pairs U t S ≤ umean (Pth U) (fun i => ∑ j : Pth U,
      if j = i then 0 else View.Route.pathCov U S i * View.Route.pathCov U S j) := by
  refine ⟨umean_mono fun i => sub_le_self _ (sq_nonneg _),
    umean_mono fun i => Finset.sum_le_sum fun j _ => ?_⟩
  split
  · exact le_rfl
  · exact (min_le_left _ _).trans (mul_le_mul (min_le_right _ _) (min_le_right _ _)
      (le_min ht (Cen.pathCov_nonneg _ _ _)) (Cen.pathCov_nonneg _ _ _))

theorem bound {t D P : ℚ} (ht : 0 ≤ t)
    (link : ∀ S, View.Route.covDir U S = umean (Pth U) (View.Route.pathCov U S))
    (d : View.avgSig q (diagonal U t) ≤ D) (p : View.avgSig q (pairs U t) ≤ P) :
    View.avgSig q (fun S => charge (t / (U * 2^44 : ℕ)) (View.Route.covDir U S)) ≤
      (D + P) / (U * 2^44 : ℕ) := by
  have step (H : Fin q → Selection) :
      charge (t / (U * 2^44 : ℕ)) (View.Route.covDir U (Set.range H)) ≤
        (diagonal U t (Set.range H) + pairs U t (Set.range H)) / (U * 2^44 : ℕ) := by
    rw [link _, ← Cen.card_path U]
    exact scaled ht _ (Cen.pathCov_nonneg _ _)
  refine (umean_mono step).trans ?_
  simp only [div_eq_mul_inv]
  rw [umean_mul_right, umean_add]
  exact mul_le_mul_of_nonneg_right (add_le_add d p) (by positivity)

end
end ShrincsGolfCandidate.CodeW.PathClip
