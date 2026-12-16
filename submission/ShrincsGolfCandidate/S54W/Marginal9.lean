-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Scalar7
import ShrincsGolfCandidate.S54W.Link7
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 512
namespace Pair54.Marginal
open Clip Window Loss ShrincsGolfCandidate.CodeW
noncomputable section

variable {ι : Type} [Fintype ι]
def avg (w x : ι → ℚ) : ℚ := ∑ i, w i * x i
def sq (x : ι → ℚ) : ι → ℚ := fun i => x i ^ 2
def hi (t : ℚ) (x : ι → ℚ) : ι → ℚ := fun i => x i - min (x i) t
def lo (t : ℚ) (x : ι → ℚ) : ι → ℚ := fun i => min (x i) t ^ 2

-- Add any missing probability at x = 0. The padded absolute deviation
-- has mean 2 b H - b M + a p. Its centered square is nonnegative.
theorem root_bound {x w : ι → ℚ} {p a b : ℚ} (hw : ∀ i, 0 ≤ w i)
    (hp : (∑ i, w i) ≤ p) (pos : 0 < p) (hb : 0 < b) :
    (2*b*avg w (hi (a/b) x) - b*avg w x + a*p)^2 ≤
      p * (b*b*avg w (sq x) + a*a*p - 2*a*b*avg w x) := by
  let k := 2*b*avg w (hi (a/b) x) - b*avg w x + a*p
  have term (i : ι) :
      0 ≤ p^2*b*b*(w i*x i^2) + (2*p*k*b-2*p^2*a*b)*(w i*x i) -
          4*p*k*b*(w i*hi (a/b) x i) + w i*(p*a-k)^2 := by
    refine le_trans (mul_nonneg (hw i)
      (sq_nonneg (p*(2*b*hi (a/b) x i - b*x i + a)-k))) (le_of_eq ?_)
    unfold hi
    rcases le_total (x i) (a/b) with h|h
    · rw [min_eq_left h]
      ring
    · rw [min_eq_right h]
      field_simp
      ring
  have cen := Finset.sum_nonneg (s := Finset.univ) (fun i _ => term i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at cen
  change 0 ≤ p^2*b*b*avg w (sq x) + (2*p*k*b-2*p^2*a*b)*avg w x -
      4*p*k*b*avg w (hi (a/b) x) + (∑ i, w i)*(p*a-k)^2 at cen
  have pad := mul_le_mul_of_nonneg_right hp (sq_nonneg (p*a-k))
  apply (mul_le_mul_iff_right₀ pos).mp
  unfold k at cen pad
  linarith only [cen,pad]

theorem basic {x w : ι → ℚ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    avg w (hi (a/b) x) ≤ avg w x ∧
    4*a*avg w (hi (a/b) x) ≤ b*avg w (sq x) ∧
    avg w (lo (a/b) x) ≤ avg w (sq x) ∧
    b*b*avg w (lo (a/b) x) ≤ a*a*∑ i, w i ∧
    b*avg w (lo (a/b) x) ≤ a*avg w x := by
  have ht := (div_pos ha hb).le
  have all (i : ι) :
      hi (a/b) x i ≤ x i ∧ 4*a*hi (a/b) x i ≤ b*sq x i ∧
      lo (a/b) x i ≤ sq x i ∧ b*b*lo (a/b) x i ≤ a*a ∧
      b*lo (a/b) x i ≤ a*x i := by
    unfold hi lo sq
    have hu := le_min (hx i) ht
    have hv := min_le_left (x i) (a/b)
    have ht' := (le_div_iff₀ hb).mp (min_le_right (x i) (a/b))
    refine ⟨sub_le_self _ hu, ?_, pow_le_pow_left₀ hu hv 2, ?_, ?_⟩
    · rcases le_total (x i) (a/b) with h|h
      · rw [min_eq_left h, sub_self, mul_zero]; positivity
      · rw [min_eq_right h]
        apply (mul_le_mul_iff_left₀ hb).mp
        field_simp
        nlinarith only [sq_nonneg (b*x i-2*a)]
    · nlinarith only [pow_le_pow_left₀ (mul_nonneg hu hb.le) ht' 2]
    · nlinarith only [mul_le_mul ht' hv hu ha.le]
  unfold avg
  refine ⟨Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (all i).1 (hw i)),
    ?_, Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (all i).2.2.1 (hw i)), ?_, ?_⟩
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_left (all i).2.1 (hw i)]
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_left (all i).2.2.2.1 (hw i)]
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_left (all i).2.2.2.2 (hw i)]

def fits (x w : ι → ℚ) (p m v : Nat) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ (p : ℚ) ∧
  (m : ℚ) ≤ avg w x ∧ avg w x ≤ ↑(m + err) ∧
  (v : ℚ) ≤ avg w (sq x) ∧ avg w (sq x) ≤ ↑(v + err)

theorem ceil_le {n d : Nat} {t : ℚ} (hd : 0 < d) (h : (d : ℚ)*t ≤ n) :
    t ≤ (up n d : ℚ) := by
  refine le_trans ?_ (up_bounds n d hd).1
  apply (le_div_iff₀ (show (0 : ℚ) < d by exact_mod_cast hd)).mpr
  rwa [mul_comm]

theorem one {x w : ι → ℚ} {a b p m v r : Nat} (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, 0 ≤ x i) (h : fits x w p m v) (hp : 0 < p)
    (hr : r*r ≥ p*(b*b*(v+err)+a*a*p-2*a*b*m)) :
    avg w (hi (a/b) x) ≤
      ↑(min (min (up (b*(v+err)) (4*a)) (m+err)) (up (b*(m+err)+r-a*p) (2*b))) ∧
    avg w (lo (a/b) x) ≤
      ↑(min (min (v+err) (up (p*a*a) (b*b))) (up ((m+err)*a) b)) := by
  obtain ⟨hw,hw',hm,hs,_,hu⟩ := h
  have A : (0 : ℚ) < a := by exact_mod_cast ha
  have B : (0 : ℚ) < b := by exact_mod_cast hb
  have P : (0 : ℚ) < p := by exact_mod_cast hp
  obtain ⟨h1,h2,l1,l2,l3⟩ := basic hw hx A B
  have root := root_bound (a := a) (x := x) hw hw' P B
  have hbv := mul_le_mul_of_nonneg_left hu B.le
  have hbs := mul_le_mul_of_nonneg_left hs B.le
  rw [Nat.cast_min, Nat.cast_min, Nat.cast_min, Nat.cast_min]
  refine ⟨le_min (le_min ?_ (h1.trans hs)) ?_, le_min (le_min (l1.trans hu) ?_) ?_⟩
  · apply ceil_le (by positivity)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
    exact h2.trans hbv
  · have rr : (p : ℚ)*(↑(b*b*(v+err)+a*a*p : Nat) - ↑(2*a*b*m : Nat)) ≤ (r : ℚ)*r := by
      have e : (p : ℚ)*↑(b*b*(v+err)+a*a*p-2*a*b*m : Nat) ≤ (r : ℚ)*r := by
        exact_mod_cast hr
      rw [cast_diff] at e
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) P.le).trans e
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at rr
    have hu' := mul_le_mul_of_nonneg_left hbv (mul_pos P B).le
    have hm' := mul_le_mul_of_nonneg_left hm (show (0 : ℚ) ≤ p*a*b by positivity)
    have hs' := mul_le_mul_of_nonneg_left hs B.le
    rw [Nat.cast_add] at hu' hs'
    have g : 2*(b : ℚ)*avg w (hi (a/b) x) - b*avg w x + a*p ≤ r := by
      by_contra! hgt
      have r0 : (0 : ℚ) ≤ r := by positivity
      have severe := mul_self_lt_mul_self r0 hgt
      linarith only [root,rr,hu',hm',severe]
    apply ceil_le (by positivity)
    rw [cast_diff]
    apply le_max_of_le_right
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith only [g,hs']
  · apply ceil_le (by positivity)
    simp only [Nat.cast_mul]
    linarith only [l2,mul_le_mul_of_nonneg_left hw' (show (0 : ℚ) ≤ a*a by positivity)]
  · apply ceil_le hb
    rw [Nat.cast_mul, mul_comm _ (a : ℚ)]
    exact l3.trans (mul_le_mul_of_nonneg_left hs A.le)

-- A retained bin uses one submeasure for all three powers, in units of 2⁻¹⁹⁶.
def Bins (x : ι → ℚ) : List Nat → (ι → ℚ) → Prop
  | [], w => ∀ i, 0 ≤ w i
  | r :: rs, w => ∃ u, fits x u (r % 2^200 + err) ((r >>> 200) % 2^200)
      ((r >>> 400) % 2^200) ∧ Bins x rs (fun i => w i - u i)

def tot (a b : Nat) (rs : List Nat) := rs.foldr (step a b) ⟨true,0,0,0⟩

theorem avg_sub (u w x : ι → ℚ) :
    avg (fun i => w i - u i) x = avg w x - avg u x := by
  simp only [avg, sub_mul, Finset.sum_sub_distrib]

private theorem telescope {a b h l v i j u h₀ l₀ v₀ H L V : ℚ}
    (A : 0 < a) (B : 0 < b) (hi₀ : i ≤ h₀) (lj : j ≤ l₀) (vu : v₀ ≤ u)
    (e : 4*a*(H-i-h) ≤ b*(V-u-v)) (f : L-j-l ≤ V-u-v) :
    4*a*(H-(h₀+h)) ≤ b*(V-(v₀+v)) ∧ L-(l₀+l) ≤ V-(v₀+v) := by
  constructor
  · linarith only [e,mul_le_mul_of_nonneg_left hi₀ A.le,mul_le_mul_of_nonneg_left vu B.le]
  · linarith only [f,lj,vu]

theorem fold {x w : ι → ℚ} {a b : Nat} {rs : List Nat} (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, 0 ≤ x i) (bins : Bins x rs w) (ok : (tot a b rs).ok = true) :
    4*(a : ℚ)*(avg w (hi (a/b) x) - (tot a b rs).h) ≤
      b*(avg w (sq x) - (tot a b rs).v) ∧
    avg w (lo (a/b) x) - (tot a b rs).l ≤ avg w (sq x) - (tot a b rs).v := by
  have A : (0 : ℚ) < a := by exact_mod_cast ha
  have B : (0 : ℚ) < b := by exact_mod_cast hb
  induction rs generalizing w with
  | nil =>
    rw [Bins] at bins
    obtain ⟨_,h,l,_⟩ := basic bins hx A B
    simpa only [tot, List.foldr_nil, Nat.cast_zero, sub_zero] using And.intro h l
  | cons r rs ih =>
    rw [Bins] at bins
    obtain ⟨u,h,rest⟩ := bins
    have hv := h.2.2.2.2.1
    simp only [tot, List.foldr_cons, step, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨_,hr⟩,ok'⟩ := ok
    have hp : 0 < r % 2^200 + err := Nat.add_pos_right _ (by decide)
    obtain ⟨hh,hl⟩ := one ha hb hx h hp hr
    obtain ⟨eh,el⟩ := ih rest ok'
    rw [avg_sub, avg_sub] at eh el
    change 4*(a : ℚ)*(avg w (hi (a/b) x) - (step a b r (tot a b rs)).h) ≤
        b*(avg w (sq x) - (step a b r (tot a b rs)).v) ∧
      avg w (lo (a/b) x) - (step a b r (tot a b rs)).l ≤
        avg w (sq x) - (step a b r (tot a b rs)).v
    simp only [step, Nat.cast_add] at hh hl ⊢
    exact telescope A B hh hl hv eh el

def uniform (α : Type) [Fintype α] (_ : α) : ℚ := 2^196 / (Fintype.card α : ℚ)
theorem uniform_eq (x : ι → ℚ) : avg (uniform ι) x = 2^196 * umean ι x := by
  unfold avg uniform umean
  rw [← Finset.mul_sum]
  ring

def Inputs (x : ι → ℚ) (s : Source) : Prop :=
  umean ι x ≤ units 200 s.mean ∧ umean ι (sq x) ≤ units 232 s.sec ∧
  Bins x s.bins (uniform ι)

theorem marginals {x : ι → ℚ} {s : Source} {a b h l : Nat}
    (hc : clip a b s.sec s.mean h l s.bins = true) (hx : ∀ i, 0 ≤ x i)
    (f : Inputs x s) :
    umean ι (hi (a/b) x) ≤ units 200 s.mean ∧
    umean ι (hi (a/b) x) ≤ units 196 (tot a b s.bins).h +
      units 232 (s.sec - (tot a b s.bins).v * 2^36) * b / (4*a) ∧
    umean ι (lo (a/b) x) ≤ units 196 (tot a b s.bins).l +
      units 232 (s.sec - (tot a b s.bins).v * 2^36) := by
  obtain ⟨hm,hv,bins⟩ := f
  simp only [clip, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hk,ha⟩,hb⟩,hs⟩,_⟩,_⟩ := hc
  obtain ⟨eh,el⟩ := fold ha hb hx bins hk
  rw [uniform_eq, uniform_eq] at eh el
  have A : (0 : ℚ) < a := by exact_mod_cast ha
  have B : (0 : ℚ) < b := by exact_mod_cast hb
  refine ⟨le_trans (umean_mono fun i =>
    sub_le_self _ (le_min (hx i) (div_pos A B).le)) hm, ?_⟩
  unfold units at hv ⊢
  change (tot a b s.bins).v * 2^36 ≤ s.sec at hs
  rw [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [eh, mul_le_mul_of_nonneg_left hv B.le]
  · linarith only [el,hv]
end
end Pair54.Marginal
