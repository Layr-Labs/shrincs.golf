-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.J9Bill
import ShrincsGolfCandidate.Match.CodeWHighBatch
import ShrincsGolfCandidate.Match.CodeWJ9Route
import ShrincsGolfCandidate.Match.CodeWLiveTerms

/-! Signed windows for the 91-bit row. For loads above 52 a geometric
bound replaces the full four-count calculation. We use one shared
potential for rounds 2 through 13, with separate bounds at either end.
The U16 pair loss can be carried from load 25 through load 28.
For H and I a steeper coefficient on the heavy mean makes the
smaller targets in Adjust.Reduced sufficient at the same threshold.
Adjust.EarlyBounds uses the verified forks through 26 and only
needs early merge bounds through 25. Bands.charged checks the suffix
prices for this range. Bands.First checks the initial owner tables
and reduces the remaining counts to shared second-column shapes.
First.tables also supplies the first column in the Terms basis
and uses symmetry to restrict the second column to ordered pairs.
Mask.verified reduces those pairs to packed comparisons and single-owner
prices on the masks that survive the opening tests. -/

/- The counts distinguish owners, other visitors in the group, low matches
   and outsiders. -/
namespace ShrincsGolfCandidate.J9.Geo
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
abbrev Pop := Fin 4 → ℕ
abbrev Z : ℚ := 111/100
abbrev T : ℚ := 811/800

def A (a : ℕ) : ℕ :=
  [133,1000,10600,35400,74500,128000,195000,276000,371000,479000,600000,735000,880000].getD a
    (133 * 2^a)

/-- Scaled expectation after m visitors when we drop the local acceptance
test. Each visitor chooses one out of eight children uniformly. -/
def paths (m : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) A
    (fun _ f a => Nat.add (f (a+1)) (Nat.mul 7 (f a))) m

/-- A common upper bound on the direct mean for each route. -/
def forecast (q : ℕ) : ℚ :=
  (133/121800) * (T^q/87)^12 * ((9+7*2+56*Z+448)/512)^q

def weight (f : ℕ → ℚ) (b e : ℚ) (p : Pop) := f (p 0) * b^(p 1) * e^(p 2)

def scan (n : ℕ) (f : ℕ → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun i v => v && f i) n

theorem scanned {n i : ℕ} {f : ℕ → Bool} (h : scan n f = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (scan n f && f n) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact hb
    · exact ih ha e

private theorem tested : scan 129 (fun a =>
    decide (133 * 2^a ≤ A a) && decide (A a ≤ 133 * 9^a) &&
    decide (a < 13 ∨ 87 * paths a 0 * 800^a ≤ 133 * 2^a * 811^a * 8^a)) = true := by
  decide +kernel

theorem bounds {a : ℕ} (h : a ≤ 128) :
    133 * (2:ℚ)^a ≤ A a ∧ (A a:ℚ) ≤ 133 * 9^a := by
  have e := scanned tested (Nat.lt_succ_of_le h)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  exact_mod_cast e.1

theorem free_bound {a b : ℕ} (lo : 13 ≤ a+b) (hi : a+b ≤ 128) :
    (paths (a+b) 0:ℚ) / 8^(a+b) ≤ A a * 2^b * T^(a+b) / 87 := by
  have e := scanned tested (Nat.lt_succ_of_le hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  have u : 87 * (paths (a+b) 0:ℚ) * 800^(a+b) ≤ 133 * 2^(a+b) * 811^(a+b) * 8^(a+b) := by
    exact_mod_cast e.2.resolve_left (by omega)
  have f := mul_le_mul_of_nonneg_right (bounds (show a ≤ 128 by omega)).1
    (show (0:ℚ) ≤ 2^b * 811^(a+b) * 8^(a+b) by positivity)
  rw [pow_add (2:ℚ)] at u
  unfold T
  rw [div_pow]
  field_simp
  linarith only [f,u]

def inc (p : Pop) (j : Fin 4) : Pop := fun i => (if j = i then 1 else 0) + p i

def draw (w : Pop) (d : ℕ) (f : Pop → ℚ) (p : Pop) :=
  (∑ j, (w j:ℚ) * f (inc p j)) / (d:ℚ)

def W := weight (fun i => (A i:ℚ)) 2 Z

def low : Pop := ![0,1,0,7]
def out : Pop := ![0,0,1,7]
def hit : Pop := ![1,0,0,7]

/-- Each low match multiplies the weight by 9/8. An outsider multiplies
it by T. The inequality 9/8 ≤ T*Z absorbs both factors in contract. -/
private theorem through (f : ℕ → ℚ) (c : ℚ) (h o : ℕ) :
    (draw out 8)^[o] ((draw low 8)^[h] (fun p => c * weight f 2 Z p)) =
    fun p => c * (9/8)^h * T^o * weight f 2 Z p := by
  have one (w : Pop) (r y : ℚ) (e : w = low ∧ r = 9/8 ∨ w = out ∧ r = T) :
      draw w 8 (fun p => y * weight f 2 Z p) = fun p => y*r*weight f 2 Z p := by
    funext p
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp +decide [draw,Fin.sum_univ_four,low,out,weight,inc,pow_add,Z,T] <;> ring
  have many (w : Pop) (r : ℚ) (e : w = low ∧ r = 9/8 ∨ w = out ∧ r = T) (y : ℚ) (n : ℕ) :
      (draw w 8)^[n] (fun p => y * weight f 2 Z p) = fun p => y*r^n*weight f 2 Z p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,one _ _ _ e,pow_succ,← mul_assoc]
  rw [many low (9/8) (.inl ⟨rfl,rfl⟩),many out T (.inr ⟨rfl,rfl⟩)]

theorem through_at (c : ℚ) (h o i j : ℕ) :
    (draw out 8)^[o] ((draw low 8)^[h] (fun p => c * W p)) ![i,0,0,j] =
    c * (9/8)^h * T^o * A i := by
  unfold W
  rw [through]
  simp [weight]

theorem through_free (c : ℚ) (h o m : ℕ) :
    (draw hit 8)^[m] ((draw out 8)^[o] ((draw low 8)^[h] (fun p => c * W p))) 0 =
      c * (9/8)^h * T^o * ((paths m 0:ℚ)/8^m) := by
  unfold W
  rw [through]
  generalize c * (9/8)^h * T^o = y
  suffices ∀ p : Pop, (draw hit 8)^[m] (fun p => y * weight (fun i => (A i:ℚ)) 2 Z p) p =
      y * weight (fun i => (paths m i:ℚ)/8^m) 2 Z p by simpa [weight] using this 0
  induction m with
  | zero => simp [paths]
  | succ m ih =>
    intro p
    rw [Function.iterate_succ_apply',draw,Fin.sum_univ_four]
    have eq (a : ℕ) : paths (m+1) a = paths m (a+1) + 7 * paths m a := rfl
    simp only [ih]
    simp +decide [weight,inc,hit,eq,pow_succ]
    norm_num [pow_succ,Nat.add_comm 1]
    ring

theorem contract {a b h o q : ℕ} (size : a+b+h+o = q) {c : ℚ} (hc : 0 ≤ c) :
    c * (9/8)^h * T^o * (A a * 2^b * T^(a+b) / 87) ≤
      c * (T^q/87) * ((A a:ℚ) * 2^b * Z^h) := by
  rw [← size,pow_add T _ o,pow_add T _ h]
  have z := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 9/8)
    (show (9:ℚ)/8 ≤ T*Z by norm_num [T,Z]) h
  rw [mul_pow] at z
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left z hc) (by unfold T; positivity : 0 ≤ T^o))
    (by unfold T; positivity : 0 ≤ (A a:ℚ) * 2^b * T^(a+b) / 87)).trans_eq (by ring)

def exponential (x : Fin 4 → ℚ) (p : Pop) := ∏ i, x i ^ p i

def factor (w : Pop) (d : ℕ) (x : Fin 4 → ℚ) := (∑ i, (w i:ℚ) * x i) / d

theorem repeated (x : Fin 4 → ℚ) (c : ℚ) (w : Pop) (d n : ℕ) :
    (draw w d)^[n] (fun p => c * exponential x p) =
      fun p => c * factor w d x ^ n * exponential x p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext p
    have e (i) : exponential x (inc p i) = x i * exponential x p := by
      simp only [exponential,inc,pow_add,Finset.prod_mul_distrib]
      simp
    simp only [draw,e,pow_succ]
    have dist (z : ℚ) : (∑ i, (w i:ℚ) * (z * (x i * exponential x p))) / d =
        z * factor w d x * exponential x p := by
      unfold factor
      rw [← mul_div_assoc,div_mul_eq_mul_div,Finset.mul_sum,Finset.sum_mul]
      refine congrArg (· / (d:ℚ)) (Finset.sum_congr rfl fun i _ => by ring)
    rw [dist]
    ring

def initial : Fin 4 → ℚ := ![9,2,Z,1]

theorem initial_bound (p : Pop) (hp : p 0 ≤ 128) :
    W p ≤ 133 * exponential initial p := by
  simp [exponential,Fin.prod_univ_four,initial,W,weight]
  convert mul_le_mul_of_nonneg_right (bounds hp).2
    (by unfold Z; positivity : (0:ℚ) ≤ 2^p 1 * Z^p 2) using 1 <;> first | rfl | ring

def advance (w v u : Pop) (d : ℕ) (x : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![factor w d x,factor w d x,factor v d x,factor u d x]

theorem combine (w v u : Pop) (d : ℕ) (x : Fin 4 → ℚ) (c : ℚ) (p : Pop) :
    (draw w d)^[p 0+p 1] ((draw u d)^[p 3] ((draw v d)^[p 2]
      (fun p => c * exponential x p))) 0 = c * exponential (advance w v u d x) p := by
  rw [repeated,repeated,repeated]
  simp [exponential,Fin.prod_univ_four,advance,pow_add]
  ring

abbrev check (a b : ℕ) (rate : ℕ → ℕ) :=
  87 * (∑ i ∈ Finset.range (a+b+1), rate i * A i) * 800^(a+b) ≤
    A a * 2^b * 811^(a+b) * 2^176

theorem middle_bound {a b : ℕ} (rate : ℕ → ℕ) (e : check a b rate) :
    (∑ i ∈ Finset.range (a+b+1), (rate i:ℚ)/2^176 * A i) ≤
      A a * 2^b * T^(a+b) / 87 := by
  have v : 87 * (∑ i ∈ Finset.range (a+b+1), (rate i:ℚ) * A i) * 800^(a+b) ≤
      A a * 2^b * 811^(a+b) * (2:ℚ)^176 := by
    unfold check at e
    exact_mod_cast e
  simp only [div_mul_eq_mul_div,← Finset.sum_div,T,div_pow]
  field_simp
  linarith only [v]

open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.High
open CodeW Finset Function
set_option maxHeartbeats 850000
set_option maxRecDepth 9000
set_option exponentiation.threshold 2000

noncomputable def coef (a b i : ℕ) := Cache.cell 2 (a+b) (Cache.entry Cache.mid1 (a+b) a) i 0
noncomputable def midTest (a b : ℕ) := decide (a = 0 ∧ b < 8 ∨ check a b (coef a b))

private theorem testedMid : scan 13 (fun a => scan (13-a) (midTest a)) = true := by decide +kernel

private theorem testedEnd :
    scan 129 (fun a => decide (121800 * Local.last 1 a 0 0 ≤ A a * 2^248)) = true := by
  decide +kernel

variable {U q : ℕ} {s : Bool} {r : Fin 15}

private theorem terminal (p : Pop) (e : p 0 ≤ 128) :
    endpoint 1 p ≤ 1/121800 * W p := by
  refine (Local.last_ok (Or.inl rfl : 1 = 1 ∨ 1 = 2) p).trans ?_
  have h : (121800:ℚ) * Local.last 1 (p 0) 0 0 ≤ A (p 0) * (2:ℚ)^248 := by
    exact_mod_cast of_decide_eq_true (scanned testedEnd (Nat.lt_succ_of_le e))
  change (Local.last 1 (p 0) 0 0:ℚ) / 2^248 ≤ _
  have g : (A (p 0):ℚ) ≤ W p := by
    unfold W weight
    refine le_trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (n := p 1) (by norm_num : (1:ℚ) ≤ 2))) ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num [Z] : 1 ≤ Z))
  linarith

private theorem mid {a b : ℕ} (hm : a+b ≤ 12) (live : ¬(a = 0 ∧ b < 8)) :
    (∑ i ∈ range (a+b+1), (coef a b i:ℚ)/2^176 * A i) ≤
      A a * 2^b * T^(a+b) / 87 := by
    have g : scan (13-a) (midTest a) = true := scanned (i := a) testedMid (by omega)
    have e : midTest a b = true := scanned (n := 13-a) (f := midTest a) g (by omega)
    unfold midTest at e
    apply middle_bound
    exact (of_decide_eq_true e).resolve_left live

/-- Small groups use the certified middle rows. At 13 and above we
keep the full child distribution and pay one for local acceptance. -/
private theorem small (lo : 2 ≤ r.val) (hr : r.val < 14) (p : Pop) (c : ℚ) (hc : 0 ≤ c)
    (hm : p 0+p 1 ≤ 12) (live : ¬(p 0 = 0 ∧ p 1 < 8)) :
    step U s 1 r p (fun p => c * W p) ≤
    c * (9/8)^(p 2) * T^(p 3) * (A (p 0) * 2^(p 1) * T^(p 0+p 1) / 87) := by
  let m := p 0+p 1
  have H : Axis.Middle r := ⟨lo,hr⟩
  have cut : Local.cutoff r = 12 := by rw [Local.cutoff,if_neg (by omega)]
  have scale : 0 ≤ c * (9/8)^(p 2) * T^(p 3) := by unfold T; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mid hm live) scale)
  rw [Local.step_sum hr,Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have le : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by unfold m at le; omega))]
  · have u := Local.rate_ok (U := U) (s := s) (j := 0) hr (Or.inl rfl : 1 = 1 ∨ 1 = 2)
      (hm.trans cut.ge) le
    have e : Local.rate U s r (p 0) (p 1) 1 i 0 = coef (p 0) (p 1) i := by
      have l := Cache.rate_eq Cache.mid1_ok hm le (show 0 < 1 by decide)
      rw [← show Local.rate 32 false 2 (p 0) (p 1) 1 i 0 = coef (p 0) (p 1) i from l,
        Local.rate,if_neg (show ¬r.val < 2 by omega)]
      rfl
    rw [e] at u
    have tr (j : Fin 4) : traffic r j = traffic 2 j := by
      simp [traffic,show r.val ≠ 0 by omega,show r.val ≠ 1 by omega]
    have eq (j : Fin 4) : transfer r j = draw (traffic 2 j) 8 := by
      funext f t
      rw [transfer,tr,Axis.width H]
      norm_num [draw]
      rfl
    rw [propagate,eq,eq]
    change Local.prob _ _ _ _ _ _ _ _ *
      (draw out 8)^[p 3] ((draw low 8)^[p 2] (fun p => c * W p)) ![i,0,0,m-i-0] ≤ _
    rw [through_at]
    refine (mul_le_mul_of_nonneg_right u (mul_nonneg scale (Nat.cast_nonneg _))).trans_eq ?_
    ring
  · intro j _ ne
    rw [Local.off H ne,zero_mul]

private theorem middle (lo : 2 ≤ r.val) (hr : r.val < 14) (p : Pop) (e : load p = q)
    (hq : q ≤ 128) (c : ℚ) (hc : 0 ≤ c) :
    step U s 1 r p (fun p => c * W p) ≤ c * (T^q/87) * W p := by
  rw [load,Fin.sum_univ_four] at e
  have H : Axis.Middle r := ⟨lo,hr⟩
  have nn (t : Pop) : 0 ≤ c * W t := by unfold W weight Z; positivity
  by_cases z : p 0 = 0 ∧ p 1 < 8
  · rw [empty hr (by decide) z.1 (by rw [Axis.width H]; exact z.2)]
    unfold T W weight Z
    positivity
  refine le_trans ?_ (contract e hc)
  rcases le_or_gt (p 0+p 1) 12 with h|h
  · exact small lo hr p c hc h z
  refine le_trans (free_step U s 1 hr p nn) ?_
  have eq (j : Fin 4) : transfer r j = draw (traffic 2 j) 8 := by
    funext f t
    rw [transfer,Axis.width H]
    norm_num [draw,traffic,show r.val ≠ 0 by omega,show r.val ≠ 1 by omega]
    rfl
  have freeEq : free r = draw hit 8 := by
    funext f t
    rw [free,Axis.width H]
    norm_num [draw,hits,show r.val ≠ 0 by omega,show r.val ≠ 1 by omega]
    rfl
  rw [propagate,eq,eq,freeEq]
  change (draw hit 8)^[p 0+p 1] ((draw out 8)^[p 3] ((draw low 8)^[p 2]
      (fun p => c * W p))) 0 ≤ _
  rw [through_free]
  exact mul_le_mul_of_nonneg_left (free_bound h (by omega)) (by unfold T; positivity)

noncomputable def front (r : Fin 15) := advance (hits r) (traffic r 2) (traffic r 3) 16
noncomputable def first := front 1 initial
noncomputable def start := front 0 first

/-- The first two rounds need only the child distribution. After
these rounds all three initial owner counts have the same factors. -/
private theorem early (hr : r.val < 2) (p : Pop) (c : ℚ) (hc : 0 ≤ c)
    (x : Fin 4 → ℚ) (hx : ∀ i, 0 ≤ x i) :
    step U s 1 r p (fun p => c * exponential x p) ≤ c * exponential (front r x) p := by
  refine le_trans (free_step U s 1 (by omega) p (fun t =>
    mul_nonneg hc (prod_nonneg fun i _ => pow_nonneg (hx i) _))) ?_
  rw [front,← combine,propagate]
  have z : (2:ℚ)^roundL r.val = ↑(16:ℕ) := by norm_num [roundL,hr]
  have eq (j : Fin 4) : transfer r j = draw (traffic r j) 16 := by
    funext f t
    rw [transfer,z]
    rfl
  have h : free r = draw (hits r) 16 := by
    funext f t
    rw [free,z]
    rfl
  rw [eq,eq,h]

noncomputable def amount (q d : ℕ) : ℚ := 1/121800 * (T^q/87)^d
noncomputable def env (q n : ℕ) (p : Pop) :=
  if n = 0 then amount q 12 * 133 * exponential start p
  else if n = 1 then amount q 12 * 133 * exponential first p
  else amount q (14-n) * W p

private theorem good (hq : q ≤ 128) : Envelope U q 1 s (env q) := by
  have big (p : Pop) (e : load p = q) : p 0 ≤ 128 := by rw [load,Fin.sum_univ_four] at e; omega
  have nn (d) : 0 ≤ amount q d := by unfold amount T; positivity
  have hx (i) : 0 ≤ initial i := by fin_cases i <;> decide +kernel
  have hy (i) : 0 ≤ first i := by fin_cases i <;> decide +kernel
  have hz (i) : 0 ≤ start i := by fin_cases i <;> decide +kernel
  constructor
  · intro p e
    simpa [env,amount] using terminal p (big p e)
  intro r hr p e
  right
  split
  · unfold env
    split_ifs
    · exact mul_nonneg (mul_nonneg (nn _) (by norm_num)) (prod_nonneg fun i _ => pow_nonneg (hz i) _)
    · exact mul_nonneg (mul_nonneg (nn _) (by norm_num)) (prod_nonneg fun i _ => pow_nonneg (hy i) _)
    · unfold W weight Z amount T; positivity
  by_cases z : r.val = 0
  · obtain rfl : r = 0 := Fin.ext z
    exact early (by decide : (0 : Fin 15).val < 2) p _ (mul_nonneg (nn _) (by norm_num)) first hy
  by_cases y : r.val = 1
  · obtain rfl : r = 1 := Fin.ext y
    refine le_trans (mono (by decide : (1 : Fin 15).val < 14) e ?_)
      (early (by decide : (1 : Fin 15).val < 2) p _ (mul_nonneg (nn _) (by norm_num)) initial hx)
    intro t ht
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (initial_bound t (big t ht)) (nn _)
  have f (i) (hi : 2 ≤ i) : env q i = fun p => amount q (14-i) * W p := by
    funext t
    rw [env,if_neg (by omega),if_neg (by omega)]
  rw [f _ (by omega),f _ (by omega),show 14-r.val = 14-(r.val+1)+1 by omega]
  have eq (d) : amount q (d+1) = amount q d * (T^q/87) := by rw [amount,amount,pow_succ,← mul_assoc]
  rw [eq]
  exact middle (by omega) hr p e hq _ (nn _)

private theorem launch (hu : Lane.Route U) (q : ℕ) :
    seed U (env q 0) q 0 = forecast q := by
  have t (f : Pop → ℚ) (n : ℕ) : seed U f n = (draw (weights U) 64)^[n] f := by
    induction n with
    | zero => funext p; rfl
    | succ n ih =>
      funext p
      rw [seed,Function.iterate_succ_apply',draw,← ih]
      norm_num
      rfl
  have e : factor (weights U) 64 start = (9+7*2+56*Z+448)/512 := by
    rcases hu with rfl|rfl|rfl <;> decide +kernel
  have eq : env q 0 = fun p => amount q 12 * 133 * exponential start p := rfl
  rw [t,eq,repeated,e]
  simp only [show exponential start 0 = 1 by simp [exponential],forecast,amount]
  ring

/-- All live routes, including the two U16 books, satisfy the same
bound through load 128. The grid below uses the stronger upperAt. -/
theorem upper (hu : Lane.Route U) (hq : q ≤ 128) :
    marginal U q 1 ≤ forecast q := by
  refine (marginal_le (v := fun _ => env q) hu (.inl rfl) (fun _ => good hq)).trans ?_
  rw [High.mix,launch hu]
  exact le_of_eq (by ring)

/-- We keep different weights on owners and other group members after
the first round. This lets the next round charge the two cases separately. -/
def headInput : Fin 4 → ℚ := ![4,21/10,1711/1600,T]
def tilt (U : ℕ) : ℚ := if U = 16 then 33/20 else 43/20
def price0 (U : ℕ) : ℚ := if U = 16 then 84/1000 else 33/1000
def price1 : ℚ := 17/1000
def beginAt (U : ℕ) : Fin 4 → ℚ :=
  ![tilt U,tilt U,factor (traffic 0 2) 16 headInput,factor (traffic 0 3) 16 headInput]

/-- Scale each child factor once so the inner sums use natural numbers.
The three exponents add to m, giving a common denominator 1600^m. -/
private def scaled (x : Fin 4 → ℚ) (i : Fin 4) := (1600 * x i).num.toNat
private def childWeight (x : Fin 4 → ℚ) (m i j : ℕ) :=
  scaled x 0 ^ i * scaled x 2 ^ j * scaled x 3 ^ (m-i-j)

private theorem childWeight_eq {x : Fin 4 → ℚ}
    (exactScale : ∀ l, (scaled x l : ℚ) = 1600 * x l)
    {m i j : ℕ} (h : i+j ≤ m) :
    (childWeight x m i j : ℚ) = 1600^m * exponential x (Local.child m i j) := by
  simp [childWeight,exactScale,exponential,Fin.prod_univ_four,Local.child,mul_pow]
  rw [show (1600:ℚ)^m = 1600^i * 1600^j * 1600^(m-i-j) by
    rw [← pow_add,← pow_add,show i+j+(m-i-j) = m by omega]]
  ring

/- Both head rounds use the same triangular indices in Cache.cell.
The book supplies the round-specific coefficients. A zero-owner group
below 16 contributes zero by High.empty. -/
open Flow in
private def localCheck (rows : Rows) (x y : Fin 4 → ℚ) (d : ℚ) (m a : ℕ) :=
  decide (a = 0 ∨
    (↑(∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i),
      Cache.cell 0 m (Cache.entry rows m a) i j * childWeight x m i j) : ℚ) ≤
        1600^m * (2^176 * d * y 0 ^ a * y 1 ^ (m-a)))

open Flow in
private def inspect (rows : Rows) (x y : Fin 4 → ℚ) (d : ℚ) (n : ℕ) :=
  scan (n+1) fun m => scan (m+1) (localCheck rows x y d m)

private theorem testRaw : inspect Cache.raw1 initial headInput price1 12 = true := by decide +kernel
private theorem testSyn : inspect Cache.syn1 initial headInput price1 12 = true := by decide +kernel
private theorem testWide : inspect Cache.broad1 initial headInput price1 12 = true := by decide +kernel
private theorem testNarrow : inspect Cache.start1 headInput (beginAt 16) (price0 16) 8 = true := by
  decide +kernel
private theorem testBoth : inspect Cache.start1 headInput (beginAt 64) (price0 64) 8 = true := by
  decide +kernel

open Local in
private theorem sameRate {V : ℕ} {t : Bool} (h : r.val = 0 ∨ (U ≠ 16 ∧ V ≠ 16))
    (a b i j : ℕ) : rate U s r a b 1 i j = rate V t r a b 1 i j := by
  have hc : Head.cap U s r = Head.cap V t r := by
    funext l
    rcases h with e|⟨u,w⟩
    · simp only [Head.cap,CDF.size,e,if_true]
    · simp only [Head.cap,CDF.size,u,w,if_false]
  have hg : CDF.grid U s r = CDF.grid V t r := by
    rcases h with e|⟨u,w⟩
    · simp only [CDF.grid,e,if_true]
    · simp only [CDF.grid,u,w,if_false]
  have he : headNum U s r a b 1 = headNum V t r a b 1 := by
    simp only [headNum,totalSum,faceSum,terms,di,prefixPrice,valueN,fastRead,hc,hg]
  simp only [rate,he]

private theorem rowBound {rows : Flow.Rows} {n a b : ℕ} {x y : Fin 4 → ℚ} {d : ℚ}
    (hr : r.val < 2) (hn : n ≤ Local.cutoff r) (ha : a ≠ 0) (hm : a+b ≤ n)
    (exactScale : ∀ l, (scaled x l : ℚ) = 1600 * x l)
    (hx : ∀ i, 0 ≤ x i) (book : Cache.matchesRow rows U 1 s r = true)
    (test : inspect rows x y d n = true) :
    (∑ i ∈ range (a+b+1), ∑ j ∈ range (a+b+1-i),
      Local.prob U s r a b 1 i j * exponential x (Local.child (a+b) i j)) ≤ d * y 0 ^ a * y 1 ^ b := by
  unfold inspect at test
  have g : scan (a+b+1) (localCheck rows x y d (a+b)) = true :=
    scanned (i := a+b) test (Nat.lt_succ_of_le hm)
  have localTest := scanned (i := a) g (by omega)
  unfold localCheck at localTest
  have z := (of_decide_eq_true localTest).resolve_left ha
  rw [Nat.add_sub_cancel_left, mul_assoc (2^176:ℚ), mul_assoc (2^176:ℚ)] at z
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℚ) < 2^176)).mp
  apply (mul_le_mul_iff_right₀ (show (0:ℚ) < 1600^(a+b) by positivity)).mp
  refine le_trans ?_ z
  push_cast
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine sum_le_sum fun j hj => ?_
  have hi := Nat.le_of_lt_succ (mem_range.mp hi)
  have e := Local.rate_ok (U := U) (s := s) (j := j) (show r.val < 14 by omega)
    (.inl rfl : 1 = 1 ∨ 1 = 2) (hm.trans hn) hi
  rw [Cache.rate_eq book (hm.trans hn) hi (by simp only [if_pos hr]; exact mem_range.mp hj),
    Cache.cell,if_pos hr] at e
  have hj := mem_range.mp hj
  rw [childWeight_eq exactScale (by omega), mul_left_comm _ (1600^(a+b):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_assoc, mul_comm (2^176:ℚ)]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp e)
    (prod_nonneg fun l _ => pow_nonneg (hx l) _)

/-- Beyond the checked rows the unrestricted one-draw factor is smaller
than either incoming weight. Apply the discount once to the whole group. -/
private theorem large {a b n : ℕ} {f d z u v : ℚ}
    (hf : 0 ≤ f) (hz : 0 ≤ z) (hu : z ≤ u) (hv : z ≤ v) (fz : f ≤ z)
    (e : f^(n+1) ≤ d * z^(n+1)) (hd : 0 ≤ d) (h : n < a+b) :
    f^(a+b) ≤ d * u^a * v^b := by
  have h' : ∀ m : ℕ, n < m → f^m ≤ d*z^m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact e
    | succ i _ ih =>
      rw [pow_succ,pow_succ,← mul_assoc]
      exact mul_le_mul ih fz hf (by positivity)
  refine (h' _ h).trans ?_
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ hz hu _) (pow_le_pow_left₀ hz hv _)
      (by positivity) (pow_nonneg (hz.trans hu) _)) hd

private theorem headStep {rows : Flow.Rows} {n : ℕ} {x y : Fin 4 → ℚ} {d z : ℚ}
    (hr : r.val < 2) (hn : n ≤ Local.cutoff r) (limit : n < 16)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hd : 0 ≤ d)
    (exactScale : ∀ l, (scaled x l : ℚ) = 1600 * x l)
    (book : Cache.matchesRow rows U 1 s r = true) (test : inspect rows x y d n = true)
    (bg : y 2 = front r x 2 ∧ y 3 = front r x 3)
    (tail : 0 ≤ front r x 0 ∧ front r x 0 ≤ z ∧ z ≤ y 0 ∧ z ≤ y 1 ∧
      (front r x 0)^(n+1) ≤ d * z^(n+1))
    (p : Pop) (c : ℚ) (hc : 0 ≤ c) :
    step U s 1 r p (fun p => c * exponential x p) ≤ c * d * exponential y p := by
  have h14 : r.val < 14 := by omega
  by_cases hm : p 0+p 1 ≤ n
  · by_cases ha : p 0 = 0
    · rw [empty h14 (by decide) ha (by rw [Head.four hr]; norm_num; omega)]
      exact mul_nonneg (by positivity) (prod_nonneg fun i _ => pow_nonneg (hy i) _)
    have tr (j : Fin 4) : transfer r j = draw (traffic r j) 16 := by
      funext f t
      rw [transfer,Head.four hr]
      norm_num [draw]
      rfl
    have e := rowBound hr hn ha hm exactScale hx book test
    rw [Local.step_sum h14]
    simp only [propagate,tr,repeated,← mul_assoc, mul_comm _ c]
    let g := c * y 2 ^ p 2 * y 3 ^ p 3
    have nn : 0 ≤ g := by unfold g; exact mul_nonneg (mul_nonneg hc
      (pow_nonneg (hy 2) _)) (pow_nonneg (hy 3) _)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left e nn).trans_eq ?_)
    · have h2 : y 2 = factor (traffic r 2) 16 x := bg.1
      have h3 : y 3 = factor (traffic r 3) 16 x := bg.2
      simp only [g,h2,h3,Finset.mul_sum]
      apply le_of_eq
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    · simp only [g,exponential,Fin.prod_univ_four]
      ring
  obtain ⟨hf,hz,hu,hv,he⟩ := tail
  have e := large hf (hf.trans hz) hu hv hz he hd (lt_of_not_ge hm)
  refine (early (U := U) (s := s) hr p c hc x hx).trans ?_
  have one : front r x 1 = front r x 0 := rfl
  simp only [exponential,Fin.prod_univ_four,one,← pow_add,← bg.1,← bg.2]
  have nn := mul_nonneg (pow_nonneg (hy 2) (p 2)) (pow_nonneg (hy 3) (p 3))
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e nn) hc using 1 <;> ring

private theorem commonBook {V : ℕ} {t : Bool} {rows : Flow.Rows}
    (h : r.val = 0 ∨ (U ≠ 16 ∧ V ≠ 16)) (e : Cache.matchesRow rows V 1 t r = true) :
    Cache.matchesRow rows U 1 s r = true := by
  have eq : ∀ a b, Local.rate U s r a b 1 = Local.rate V t r a b 1 :=
    fun a b => funext fun i => funext fun j => sameRate h a b i j
  simpa only [Cache.matchesRow,eq] using e

private theorem nextHead (p : Pop) (c : ℚ) (hc : 0 ≤ c) :
    step U s 1 1 p (fun p => c * exponential initial p) ≤
      c * price1 * exponential headInput p := by
  have b : Cache.matchesRow (Cache.grid U 1 s) U 1 s 1 = true ∧
      inspect (Cache.grid U 1 s) initial headInput price1 12 = true := by
    by_cases h : U = 16
    · subst U
      cases s
      · exact ⟨Cache.raw1_ok,testRaw⟩
      · exact ⟨Cache.syn1_ok,testSyn⟩
    · rw [Cache.grid,if_neg h]
      exact ⟨commonBook (.inr ⟨h,by decide⟩) Cache.broad1_ok,testWide⟩
  exact headStep (z := 21/10) (by decide) (by decide) (by decide)
    (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by norm_num [price1]) (by intro i; fin_cases i <;> decide +kernel)
    b.1 b.2 (by decide +kernel) (by decide +kernel) p c hc

private theorem openHead (hu : Lane.Route U) (p : Pop) (c : ℚ) (hc : 0 ≤ c) :
    step U s 1 0 p (fun p => c * exponential headInput p) ≤
      c * price0 U * exponential (beginAt U) p := by
  have b : Cache.matchesRow Cache.start1 U 1 s 0 = true := commonBook (.inl rfl) Cache.start1_ok
  have test : inspect Cache.start1 headInput (beginAt U) (price0 U) 8 = true := by
    rcases hu with rfl|rfl|rfl
    exacts [testNarrow,testBoth,testBoth]
  refine headStep (z := tilt U) (by decide) (by decide) (by decide)
    (by intro i; fin_cases i <;> decide +kernel) ?_ ?_
    (by intro i; fin_cases i <;> decide +kernel) b test ?_ ?_ p c hc
  · intro i
    rcases hu with rfl|rfl|rfl <;> fin_cases i <;> decide +kernel
  all_goals rcases hu with rfl|rfl|rfl <;> decide +kernel

/-- The expected weight after seeding the two head rounds, followed by
twelve middle contractions and the terminal factor in amount. -/
def forecastAt (U q : ℕ) :=
  amount q 12 * 133 * price1 * price0 U * factor (weights U) 64 (beginAt U) ^ q

private def tilted (U q n : ℕ) (p : Pop) :=
  if n = 0 then amount q 12 * 133 * price1 * price0 U * exponential (beginAt U) p
  else if n = 1 then amount q 12 * 133 * price1 * exponential headInput p
  else env q n p

private theorem tilted_ok (hu : Lane.Route U) (hq : q ≤ 128) :
    Envelope U q 1 s (tilted U q) := by
  have suf := good (U := U) (s := s) hq
  have cost : 0 ≤ amount q 12 := by unfold amount T; positivity
  have pos : 0 ≤ amount q 12 * 133 * price1 := by unfold price1; positivity
  have fixed (i) (hi : 2 ≤ i) : tilted U q i = env q i := by
    funext t
    rw [tilted,if_neg (by omega),if_neg (by omega)]
  have firstEq : tilted U q 1 = fun p => amount q 12 * 133 * price1 * exponential headInput p := rfl
  have zeroEq : tilted U q 0 = fun p =>
      amount q 12 * 133 * price1 * price0 U * exponential (beginAt U) p := rfl
  constructor
  · rw [fixed 14 (by decide)]
    exact suf.last
  intro r hr p e
  by_cases z : r.val = 0
  · obtain rfl : r = 0 := Fin.ext z
    right
    simp only [Fin.val_zero, zero_add,zeroEq,firstEq]
    split
    · have hp : 0 ≤ price0 U := by unfold price0; split <;> norm_num
      have hn (i) : 0 ≤ beginAt U i := by
        rcases hu with rfl|rfl|rfl <;> fin_cases i <;> decide +kernel
      exact mul_nonneg (mul_nonneg pos hp) (prod_nonneg (s := Finset.univ) fun i _ => pow_nonneg (hn i) (p i))
    · exact openHead (s := s) hu p (amount q 12 * 133 * price1) pos
  by_cases y : r.val = 1
  · obtain rfl : r = 1 := Fin.ext y
    right
    simp only [show (1 : Fin 15).val = 1 by rfl,firstEq,fixed (1+1) (by decide)]
    split
    · have hn (i) : 0 ≤ headInput i := by fin_cases i <;> decide +kernel
      exact mul_nonneg pos (prod_nonneg (s := Finset.univ) fun i _ => pow_nonneg (hn i) (p i))

    · refine le_trans (mono (by decide : (1 : Fin 15).val < 14) e ?_)
        (nextHead (U := U) (s := s) p (amount q 12 * 133) (by positivity))
      intro t ht
      rw [mul_assoc]
      have h : t 0 ≤ 128 := by rw [load,Fin.sum_univ_four] at ht; omega
      exact mul_le_mul_of_nonneg_left (initial_bound t h) cost
  simp only [fixed r.val (by omega), fixed (r.val+1) (by omega)]
  exact suf.row r hr p e

/-- Each book pays for the actual local tests through group sizes eight
and twelve in rounds zero and one. The middle rounds share the same W. -/
theorem upperAt (hu : Lane.Route U) (hq : q ≤ 128) :
    marginal U q 1 ≤ forecastAt U q := by
  refine (marginal_le (v := fun _ => tilted U q) hu (.inl rfl) (fun _ => tilted_ok hu hq)).trans ?_
  have t (f : Pop → ℚ) (n : ℕ) : seed U f n = (draw (weights U) 64)^[n] f := by
    induction n with
    | zero => funext p; rfl
    | succ n ih =>
      funext p
      rw [seed,Function.iterate_succ_apply',draw,← ih]
      norm_num
      rfl
  have eq : tilted U q 0 = fun p =>
      amount q 12 * 133 * price1 * price0 U * exponential (beginAt U) p := rfl
  rw [High.mix,t,eq,repeated]
  simp only [show exponential (beginAt U) 0 = 1 by simp [exponential],forecastAt]
  exact le_of_eq (by ring)

end
end ShrincsGolfCandidate.J9.Geo

namespace ShrincsGolfCandidate.J9.Stride91.Price.Grid.Short
open Input KeyW KeyW.Cen Routes.Joint
open Match2769 (Y acc c)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def last (k : ℕ) := if k = 0 then 78 else 94

def loads (k : ℕ) := if k = 0 then [29, 30, 32, 34, 38, 52]
  else if k = 1 then [29, 30, 31, 32, 34, 38, 43, 52] else [29, 30, 31, 32, 34, 38]

def bound := upper
def stop (k : ℕ) := if k = 2 then 38 else 52
def endpoint (k q : ℕ) := ((loads k).find? fun j => q ≤ j).getD (stop k)

def route (k q : ℕ) := if k = 2 ∧ 38 < q then 1 else k
def rate (k q : ℕ) :=
  let i := route k q
  if q ≤ 28 then unit (num k q) else if 52 < q then Geo.forecastAt (Sheet.own k) q
  else if q ≤ 38 then unit (bound k q)
  else unit (bound i (endpoint i q))

/-- Proposed numerators in units of 2⁻²⁰⁰. Each route is checked by
Joint.check, including the transition from load 29 to 28. -/
def totals : List (List ℕ) := [
  [0, 60483155, 1949619302, 36901987192, 532942452613, 6616896920345, 72108787716284, 719504544913824,
    6683635259472457, 31020905560599963, 140821323499061651, 634582990416753070, 2908494182988634677,
    13992258478051387043, 67555314708845188121, 284595318154600036195, 1058681124884852600443,
    3326441533067423204800, 10396906899954380998474, 32331286394727335373468, 100021089268770682021800,
    307698171925344442111946, 940705568334874888433522, 2858277234396373969122088, 8563238639332198535225613,
    23495803820522885595796845, 59961118367021975812800363, 144046431648534664024153174,
    328813347640290616483200569, 1544210361502307799678913047007, 2253972948322131007204262961090,
    3263479901538949393081694735946, 4689294523551892787005804045415, 6690034385813672974110478643621,
    9480743209243356823668211672811, 13352723130881368795052487830171, 18700502103154934970117038464379,
    26053618063823660880547413127819, 57315532557697645842662181258106, 1991559667817249372967967375291661,
    2002418883257605071780832308831648, 2017047376639820551765303855758871,
    2040524186921402652061934369643721, 2092159603048114591000340154358019,
    2257599007048744743451205820522225, 2905192846605428337047515181076212,
    5555060956923255322625957521723060, 16189313172857855653682078374971493,
    57423373253607506333135244603148451, 210918408007135761723784322553856228,
    760127368097245786684880112091871484, 2657398817566736206070715017241029437,
    14396587190827517785464022595232236726, 47689755765982082666222108904378973753,
    120121757078901952730987975850719738409, 330702679765191904738343823539679385865,
    948768161527253012198324799816939183237, 2754605062576424457871203548963443092827,
    7973039532116259279465490316364721059948, 22846130244897996599672316086753857740864,
    64606967093683786586213220960005553447411, 178574011214688237756464846608581005309322,
    482343290697206230404138740725680007993076, 1273594665163770243483375920235938536882855,
    3295761869980088865838512568796860743505149, 8354607463146762876776226379215209390266737,
    20841779502215332028192407850731502064104889, 52340978253213362928134738280556317580187387,
    311351361648326417102157647199375258521990630, 27214753404530532394300743222711439400807518132,
    3253569634017434397962966210567417579597857787062, 328355879837692595377163285178610350101886279291872,
    27518702499302150600965934641821949211641101970017977,
    1894573325155178842262615425395127139063682983086870077,
    106501597241803878917340108889791822085049280401236164462,
    4715356081568624564475937456636559589014138819292259875555,
    147364071074803021702133424430773833964213974465864543186428,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376],
  [0, 19460288, 592151676, 10750650126, 150145921651, 1812364039757, 19276046761046, 188280992631241,
    1716263017728113, 7832521832021164, 35021707383868402, 155676288856902116, 704740644202677385,
    3352521792647508360, 16021626338184141365, 66870180189468366939, 246650836020173653771,
    769008521418526538924, 2386607631177285968175, 7373803355026784751722, 22677507173304346500121,
    69388461281419006116010, 211096132251322686249838, 638535133057751670384307, 1905231360272198787137457,
    5208247702758080522184512, 13246874710141685655644721, 31726977896164533074235035,
    72225172655755084494552303, 339191628524740308004907249803, 493880378796178224135518645714,
    713513048569017195719376440728, 1023251662298841025084830902225, 1457325302994980372613623196102,
    2062133110994430148221495772048, 2900530860800503016256867504146, 4057670653674099245079119608866,
    5647812378783328313393080752995, 8103454951584990141246395422818, 36165178787100392346314611388589,
    36489036157825618013204612575714, 37596421109209381878778273396604, 42989694587618137900471852688050,
    89854240503841936894837294277285, 619686154208552436088589349200084, 1233481741118796966169007216407417,
    3838736186657254894226024073029129, 14413737300830616829591969046173596,
    55569106379738940526854441601326889, 208964613022908398064625401715878156,
    758049804184363129137919268104108589, 2653072894187563341362410279096761744,
    10916532645660380061729797411016196476, 35946197317006295942543377116913447253,
    103143925173581587316487111508915268319, 305850998523145658780627487294892555839,
    911948546389258976059161147022519833072, 2699423430888908322888417136157755424667,
    7889449541491400457291630369155571131939, 22718266510042533123102244382096166943465,
    64409668924319720053564733193005476018372, 178269713050240058689592118625612463014451,
    481874661269827736291209644385389219098778, 1272874581117028371521575728516954300979458,
    3294656246060387808308642241935481173354363, 8352891618349239875944583589216055365269255,
    20833787154532771580162912413163483290456158, 51243342893254569676641458905109115982081481,
    124366781908255559790983455329012967751637804, 298004788059658513659247398414139416715458150,
    705419289440719959364829815439356410730767768, 1650477472505874899269389746682970989164165909,
    3817643043526526839651981637536452695856402996, 8668422394583492968248111897623021005456961003,
    19400882920833143118649661007753991533172395550, 43543803606289039275510819432280384755944699637,
    124520535322103825611145552449852528992982427723, 1325538118968574031823497200272389898209076658625,
    35037943097836363389612233713303906394362868240910, 902101263204574503856058589717706718376254482403821,
    19870574107918862380153198346125932020199198401707247,
    370711707175659547898981855030100410108626320033945776,
    5848906663003990041000328607373963183219353081920451272,
    77912453417181153161694572006977396663663348392769495030,
    873126425797537735445298729230525826087907210706656052827,
    8162128733848162479629847815845604451184785020314092102149,
    63056357940350352796389314499744020242405200766964974242634,
    386687326385393446812575983366780232550390233943345116811034,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376],
  [0, 6732007, 198090133, 3529921516, 6439287910456466, 95580953945672013, 759380938185468094,
    4305264312124409817, 19547460100452835374, 75574126827387640474, 258313505500832975213,
    800316403376698499836, 2287592085366463525194, 6111544872311220294036, 15413272824913037375137,
    36980794874601928379960, 84935479547303725628381, 187667219551600311177150, 400645455871848829763285,
    829421676553225254886758, 1670368240335513794086497, 3281933405542762224156835, 6308818380913556874699508,
    11900244343939976566339269, 22098491046244891895908494, 40433207212095108199510488,
    73001977575510762081256070, 130221723697533162582432240, 229748114158063037833271914,
    112462457559286960935864135234, 164331518506416716310830493121, 238272597341705629238218429964,
    342976195840365448726017976025, 490324684653005859704284403689, 696508828493365150758240109943,
    983576546568114884701350235833, 1381574835465360114095322830979, 1934442442552430883080100041110,
    3258746794502146800432958292612, 36435804213379404661597468937895, 36799498674828843324286703346212,
    37994474727052529988821074115087, 43959337497710862582900472739984, 96864996932481129898128875547048,
    635317552731962099311621135076943, 1287622356090990857445627191911354, 4062963997153106297229940988554962,
    15362659910424857127001189121369565, 59476419166224648315165441148715799,
    224473897145558332503204648775700243, 818191251418615731727546393415545390,
    2918262607330629309461699678713878926, 11858940163231230582379162743674365445,
    38899471818692368708213156145525716833, 112677795724354710569214027863752490276,
    336730904473568928968637011882359683444, 1011086212874464436357056561054772725553,
    3013283266385939381542420329830546172059, 8867329186054447176534071526683995082238,
    25712104002595274481111076881802759207768, 73349575844739095837009955419546658673848,
    204319166569109388791310766102474071882035, 556018666181626907478416292755717454168020,
    1479559212794337648068863785268425860264104, 3859753514557500127645040765946406547841166,
    9884401925498492819533114832979916514826571, 25106257791270880569020664771349079716876616,
    65584590380787386937424346594280660056377599, 204826240839284737170639572731063961791248045,
    1058557640582457788000533190101222032035719724, 9260063087774477465328677653554325738131963545,
    97157836225959586947423815741521738375132164816, 1014813624032025427339388509392321177781754577449,
    10059174427550906111091957338896866004686874110877, 93763834250474192969616249064922771630205052104992,
    820047051677763598943893018057711949901772361987244, 6725265117634466355585000131651126170936244935619786,
    51701241505875109020824629390520888450519419295476580,
    372437402655582353081434688415207837807904416407374840,
    2513719503415850687146619434037523301407598271090874116,
    15898297997551118665699437910263939647177348069121970239,
    94147803450819214171809215005520854243664454552214126480,
    521220619057317754631596173433651504137603068548032460701,
    2689020388374387061613024639786741137768065501435249667922,
    12841166601671967312400047635867839954192272455443938738238,
    55981853037985366452884009982422336134880699984731039964162,
    217243501541994834424324571520438368110741998612241639963723,
    706587524130800560635984112766540562874080262412831764844314,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376,
    1606938044258990275541962092341162602522202993782792835301376]]

def cell (k q : ℕ) := Sheet.at2 totals k q
def bill (k q : ℕ) := if q ≤ last k then cell k q else 2^200

theorem ok0 : Routes.Joint.check 0 (rate 0) (cell 0) (last 0) initial = true := by decide +kernel
theorem ok1 : Routes.Joint.check 1 (rate 1) (cell 1) (last 1) initial = true := by decide +kernel
theorem ok2 : Routes.Joint.check 2 (rate 2) (cell 2) (last 2) initial = true := by decide +kernel

theorem ok {k : ℕ} (hk : k < 3) :
    Routes.Joint.check k (rate k) (cell k) (last k) initial = true := by
  interval_cases k
  exacts [ok0,ok1,ok2]

def top (d : Input) := avg d 1 128 bill (fun _ => 2^200) + d.tail 1

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist S2769
open CodeW.Cen (qadd qmono qone qzero qmul)
open CodeW.Security (ofQ)
open scoped ENNReal

open Pair54 Pair54.Row Pair54.Local11 in
def High : Prop :=
  ∀ k < 3, ∀ q ∈ loads k, marginal (owners k) q 1 ≤ Loss.units 200 (bound k q)

def trivialUpper (_ _ : ℕ) := 2^200
def column := CodeW.meanNum trivialUpper
def lowRate (k q : ℕ) := Pair54.Loss.units 200 (column k q)

open Pair54 Pair54.Row Pair54.Local11 in
theorem trivialMeans : CodeW.HighMeans trivialUpper := by
  classical
  intro k hk q _
  have : NeZero (owners k) := ⟨by unfold owners; positivity⟩
  rw [← mean_eq (PWK.owner_route hk)]
  refine le_trans ?_ (show 1 ≤ Loss.units 200 (trivialUpper k q) by unfold trivialUpper; decide +kernel)
  refine le_trans ?_ (CodeW.umean_const (Fin q → CodeW.Choice) (1 : ℚ)).le
  exact CodeW.umean_mono fun _ => CodeW.umean_le_one_of_ind _

section
open CodeW

private theorem next_owner (t : Choice) (r : ℕ) :
    owner 64 t (r+1) = owner 32 t (r+1) := by
  induction r with
  | zero =>
    simp only [owner,show 0 < 15 by decide, dif_pos, child, show 2 ^ roundL 0 = 16 by rfl]
    omega
  | succ r ih =>
    conv_lhs => rw [owner]
    conv_rhs => rw [owner]
    rw [ih]

private theorem same_owner {t s : Choice} {r : ℕ}
    (h : owner 64 s r = owner 64 t r) : owner 32 s r = owner 32 t r := by
  cases r with
  | zero => simp only [owner] at h ⊢; omega
  | succ => rwa [← next_owner, ← next_owner]

private theorem same_child (t : Choice) (r x : ℕ) :
    child r (owner 64 t r) x = child r (owner 32 t r) x := by
  cases r with
  | zero =>
    simp only [owner, child, show 2 ^ roundL 0 = 16 by rfl]
    omega
  | succ => rw [next_owner]

/-- Both wide routes use the same second book. Folding the initial owner
modulo 32 preserves all later owners and can only add direct coverage. -/
theorem wide {S : Set Choice} {t : Choice} (h : Route.coveredD 64 S t) :
    Route.coveredD 32 S t := by
  have digit (s : Choice) (r d : ℕ) : s.digitAt 64 r d = s.digitAt 32 r d := by
    simp [Choice.digitAt,Choice.digitsAt,CodeW.digitsAt,wordsAt]
  have proj (r : ℕ) : opened 64 S r (owner 64 t r) → opened 32 S r (owner 32 t r) :=
    fun ⟨s,w,e⟩ => ⟨s,w,same_owner e⟩
  refine ⟨fun r hr => ⟨fun d hd => ?_, (h.1 r hr).2.imp (proj r) (proj _)⟩,fun d hd => ?_⟩
  · rcases (h.1 r hr).1 d hd with ⟨s,w,e,m⟩ | b
    · exact .inl ⟨s,w,same_owner e,by simpa only [Route.meets,digit] using m⟩
    refine .inr fun x hx a b' => ?_
    obtain ⟨s,w,e⟩ := b x hx a b'
    exact ⟨s,w,by rwa [next_owner,same_child] at e⟩
  obtain ⟨s,w,e,m⟩ := h.2 d hd
  exact ⟨s,w,same_owner e,m⟩

theorem wide_mean (q : ℕ) : direct 2 q ≤ direct 1 q := by
  change avgSig q (Route.covDir 64) ≤ avgSig q (Route.covDir 32)
  unfold avgSig Route.covDir
  apply umean_mono
  intro f
  apply umean_mono
  intro t
  split_ifs with a b
  · exact le_rfl
  · exact (b (wide a)).elim
  · norm_num
  · exact le_rfl

end

theorem next_le {k q : ℕ} (hk : k < 3) (hq : q ≤ stop k) :
    q ≤ endpoint k q ∧ endpoint k q ∈ loads k := by
  have last_mem : stop k ∈ loads k := by interval_cases k <;> decide
  unfold endpoint
  generalize he : List.find? _ _ = a
  cases a with
  | none => exact ⟨hq,last_mem⟩
  | some j =>
    have e := List.find?_some he
    exact ⟨of_decide_eq_true e,List.mem_of_find?_eq_some he⟩

open Pair54 Pair54.Row Pair54.Local11 in
theorem rate_le (m : MeanGrid lowRate) (h : High) {k : ℕ} (hk : k < 3)
    (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ last k) : direct k q ≤ rate k q := by
  simp only [rate]
  split
  next small =>
    have e : num k q = column k q := by simp [num,column,CodeW.meanNum,small]
    rw [e]
    exact m k hk q lo (by omega)
  next =>
    split
    next far =>
      have : NeZero (owners k) := ⟨by unfold owners; positivity⟩
      have eq : CodeW.Sheet.own k = owners k := by interval_cases k <;> rfl
      unfold direct
      rw [eq]
      exact meanTransport (PWK.owner_route hk)
        (Geo.upperAt (PWK.owner_route hk) (by unfold last at hi; split at hi <;> omega))
    next other =>
      -- Use all ten certified loads directly, including those between
      -- the original endpoints. This leaves the Short.High API intact.
      by_cases mid : q ≤ 38
      · rw [if_pos mid]
        have : NeZero (owners k) := ⟨by unfold owners; positivity⟩
        have eq : CodeW.Sheet.own k = owners k := by interval_cases k <;> rfl
        unfold direct
        rw [eq]
        exact meanTransport (PWK.owner_route hk)
          (Pair54.Row.Live.High.Cache.Slice.grid_ceilings hk (by omega) mid)
      rw [if_neg mid]
      have step : direct k q ≤ direct (route k q) q := by
        unfold route
        split
        · rename_i e
          rw [e.1]
          exact wide_mean q
        · exact le_rfl
      refine step.trans ?_
      have hr : route k q < 3 := by unfold route; split <;> omega
      have hs : q ≤ stop (route k q) := by
        unfold stop route
        unfold last at hi
        split_ifs at * <;> omega
      obtain ⟨a,b⟩ := next_le hr hs
      have eq (i : ℕ) (e : i < 3) : CodeW.Sheet.own i = owners i := by interval_cases i <;> rfl
      unfold direct
      rw [eq _ hr]
      have : NeZero (owners (route k q)) := ⟨by unfold owners; positivity⟩
      exact CodeW.Route.mean_mono a (meanTransport (PWK.owner_route hr) (h _ hr _ b))

def rest (k : ℕ) := remainder (Sheet.own k)

theorem local_rest (m : MeanGrid lowRate) (h : High) :
    Local 128 rest (fun k q => unit (bill k q)) := by
  refine ⟨fun _ _ _ => remainder_nn _ _,fun k _ => ?_,fun k _ l hl => if_neg (by omega),?_⟩
  · simp [rest,remainder,due,(Routes.parts_nil _).2]
  intro k hk i hi
  rw [rest,remainder_mean _ _ (by omega)]
  have l : Routes.Joint.Law k (x0 k) (x2 k) (extra k) (direct k) :=
    ⟨chain.x_one k hk, chain.y_one k hk, Grid.direct_nn k, chain.cover k hk,
      chain.first k hk, chain.later k hk⟩
  exact l.price_le (show last k < 104 by unfold last; split_ifs <;> decide)
    (rate_le m h hk) (ok hk) (by omega)

def base (d : Input) := avg d 1 28 column (fun _ => 2^200)

theorem base_le (d : Input) : d.first 1 28 lowRate ≤ base d := by
  refine first_le d (by decide) ?_
  intro k j _
  unfold lowRate Pair54.Loss.units
  push_cast
  rfl

theorem heavy_le (d : Input) : d.first 1 28 heavyRate ≤ heavy d := by
  refine first_le d (by decide) ?_
  intro k j _
  unfold heavyRate
  push_cast
  rfl

theorem top_le (d : Input) :
    d.first 1 128 (fun k q => unit (bill k q)) + d.tail 1 ≤ top d := by
  refine add_le_add (first_le d (by decide) ?_) le_rfl
  intro k j _
  unfold unit
  push_cast
  rfl

def priced (w : Window) : Window :=
  { w with excess := if w.cap = rowH.cap then signedBand.excess else w.relaxed.excess }

end
end ShrincsGolfCandidate.J9.Stride91.Price.Grid.Short

/-! Charge the diagonal and the heavy mean together. For z = (x-t)₊
and y = min(x,t), we have y² + 2tz = x² - z². On each retained bin,
E[xz] ≥ E[x²] - t E[x]. A lower bound on E[z²] therefore needs
only the two certified moments on that bin. -/
namespace ShrincsGolfCandidate.J9.Adjust
open Pair54 Pair54.Clip Pair54.Marginal Pair54.Window CodeW
noncomputable section
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512
variable {ι : Type} [Fintype ι] {x w : ι → ℚ}

def credit (a b r : ℕ) :=
  let v := (r >>> 400) % 2^200
  let m := (r >>> 200) % 2^200 + err
  (v*b - a*m)^2 / ((v+err)*b*b)

def credits (a b : ℕ) (rows : List ℕ) := (rows.map (credit a b)).sum

private theorem score {a b r : ℕ} (hb : 0 < b) (hx : ∀ i, 0 ≤ x i)
    (h : fits x w (r % 2^200 + err) ((r >>> 200) % 2^200) ((r >>> 400) % 2^200)) :
    (credit a b r : ℚ) ≤ avg w (Marginal.sq (hi (a/b) x)) := by
  let v := (r >>> 400) % 2^200
  let m := (r >>> 200) % 2^200 + err
  let d := v*b - a*m
  let U := (v+err)*b
  have B : (0 : ℚ) < b := by exact_mod_cast hb
  have E : 0 < err := by decide
  have hp : (0 : ℚ) < U := by unfold U; positivity
  have hv : (v : ℚ) ≤ avg w (Marginal.sq x) := h.2.2.2.2.1
  have hm : avg w x ≤ m := h.2.2.2.1
  let z := hi ((a:ℚ)/b) x
  have lower : (d : ℚ) ≤ b * avg w (fun i => x i * z i) := by
    unfold d
    rw [Loss.cast_diff,Nat.cast_mul,Nat.cast_mul]
    refine max_le ?_ ?_ <;> first
      | exact mul_nonneg B.le (Finset.sum_nonneg fun i _ =>
          mul_nonneg (h.1 i) (mul_nonneg (hx i) (sub_nonneg.mpr (min_le_left _ _))))
      | skip
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right hv B.le)
      (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))) ?_
    simp only [avg,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have t := (le_div_iff₀ B).mp (min_le_right (x i) ((a:ℚ)/b))
    unfold Marginal.sq z hi
    linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg (h.1 i) (hx i))]
  have upper : (b:ℚ)*avg w (Marginal.sq x) ≤ U := by
    rw [show (U:ℚ) = b * ((v+err:ℕ):ℚ) by unfold U; rw [Nat.cast_mul,mul_comm]]
    exact mul_le_mul_of_nonneg_left h.2.2.2.2.2 B.le
  have cs : (2:ℚ)*d*U*avg w (fun i => x i*z i) ≤
      d^2 * avg w (Marginal.sq x) + (U:ℚ)^2 * avg w (Marginal.sq z) := by
    simp only [avg,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold Marginal.sq
    linarith only [mul_nonneg (h.1 i) (sq_nonneg ((d:ℚ)*x i-U*z i))]
  have q : (credit a b r:ℚ) * (U*b) ≤ (d:ℚ)^2 := by
    exact_mod_cast Nat.div_mul_le_self (d^2) (U*b)
  refine (mul_le_mul_iff_left₀ (mul_pos hp B)).mp (q.trans ?_)
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [mul_le_mul_of_nonneg_left lower (show (0:ℚ) ≤ 2*d*U by positivity),
    mul_le_mul_of_nonneg_left upper (sq_nonneg (d:ℚ)),mul_le_mul_of_nonneg_left cs B.le]

private theorem accumulated {a b : ℕ} {rs : List ℕ} (hb : 0 < b)
    (hx : ∀ i, 0 ≤ x i) (bins : Bins x rs w) :
    (credits a b rs : ℚ) ≤ avg w (Marginal.sq (hi (a/b) x)) := by
  induction rs generalizing w with
  | nil =>
    rw [Bins] at bins
    exact Finset.sum_nonneg fun i _ => mul_nonneg (bins i) (sq_nonneg _)
  | cons r rs ih =>
    rw [Bins] at bins
    obtain ⟨u,h,f⟩ := bins
    have e := ih f
    rw [avg_sub] at e
    simp only [credits,List.map_cons,List.sum_cons,Nat.cast_add]
    exact (add_le_add (score hb hx h) e).trans_eq (add_sub_cancel _ _)

def jointDiag (a b : ℕ) (s : Source) := s.sec - credits a b s.bins * 2^36

theorem joint_diagonal {a b : ℕ} {s : Source}
    (hb : 0 < b) (hx : ∀ i, 0 ≤ x i) (f : Inputs x s) :
    umean ι (lo (a/b) x) + 2*((a:ℚ)/b)*umean ι (hi (a/b) x) ≤
      Loss.units 232 (jointDiag a b s) := by
  have h := accumulated (a := a) hb hx f.2.2
  rw [uniform_eq] at h
  have e : umean ι (lo (a/b) x) + 2*((a:ℚ)/b)*umean ι (hi (a/b) x) +
      umean ι (Marginal.sq (hi (a/b) x)) = umean ι (Marginal.sq x) := by
    rw [← umean_mul_left,← umean_add,← umean_add]
    apply umean_congr
    intro i
    unfold lo Marginal.sq hi
    rcases le_total (x i) ((a:ℚ)/b) with ht|ht
    · rw [min_eq_left ht]; ring
    · rw [min_eq_right ht]; ring
  have u := f.2.1
  unfold Loss.units at u ⊢
  unfold jointDiag
  rw [Loss.cast_diff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  linarith only [e,h,u]

/- With a larger coefficient on the heavy mean, retain the difference
between 36 times the raw second moment and 35 times the joint charge.
Two squares control it, one centered at a shifted clipping threshold
and the other at the mean of a padded bin. -/
private def margin (t x : ℚ) :=
  36*x^2 - 35*(min x t ^ 2 + 12/5*t*(x - min x t))

private theorem shifted {t x : ℚ} (ht : 0 ≤ t) :
    36*(x - min x (7*t/6))^2 ≤ margin t x := by
  unfold margin
  rcases le_total x t with h|h
  · rw [min_eq_left h,min_eq_left (show x ≤ 7*t/6 by linarith)]
    linarith only [sq_nonneg x]
  rw [min_eq_right h]
  rcases le_total x (7*t/6) with g|g
  · rw [min_eq_left g]
    linarith only [sq_nonneg (6*x - 7*t)]
  rw [min_eq_right g]
  exact le_of_eq (by ring)

/-- The gap g is the distance from the padded mean to the threshold,
scaled by p*b. Above the threshold the difference is a square. -/
private theorem centered {a b p m x : ℚ} (hb : 0 < b) :
    let g := p*a - m*b
    g*(5*g + 2*p*a)*(x^2 - margin (a/b) x) ≤ 7*a^2*(p*x-m)^2 := by
  intro g
  unfold margin
  rcases le_total x (a/b) with h|h
  · rw [min_eq_left h]
    linarith only [sq_nonneg (a*(p*x-m))]
  rw [min_eq_right h]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hb)).mp
  have sq := sq_nonneg (g*a - (5*g+p*a)*(b*x-a))
  dsimp only [g] at *
  field_simp
  linarith only [sq]

private def centeredCredit (a b p m v : ℕ) :=
  let g := p*a - m*b
  let d := g*(5*g + 2*p*a)
  if 0 < d then v - up (7*a^2*p*(p*(v+err)-m^2)) d else 0

private theorem centered_le {a b p m v : ℕ} (hb : 0 < b) (h : fits x w p m v) :
    (centeredCredit a b p m v : ℚ) ≤ avg w (fun i => margin (a/b) (x i)) := by
  have nn : 0 ≤ avg w (fun i => margin (a/b) (x i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.1 i)
      (le_trans (by positivity) (shifted (x := x i) (t := (a:ℚ)/b) (by positivity)))
  simp only [centeredCredit]
  split
  case isFalse => simpa only [Nat.cast_zero] using nn
  rename_i hd
  rw [Loss.cast_diff]
  refine max_le nn (sub_le_comm.mp ?_)
  refine le_trans ?_ (up_bounds _ _ hd).1
  apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
  have hg : m*b ≤ p*a := by
    by_contra! e
    rw [Nat.sub_eq_zero_of_le e.le,zero_mul] at hd
    exact (lt_irrefl _ hd)
  rw [Nat.cast_mul, Nat.cast_sub hg]
  have bound : avg w (fun i => ((p:ℚ)*x i-m)^2) ≤ (p:ℚ)*↑(p*(v+err)-m^2 : ℕ) := by
    rw [Loss.cast_diff]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
    have e : avg w (fun i => ((p:ℚ)*x i-m)^2) =
        (p:ℚ)^2*avg w (Marginal.sq x) - 2*p*m*avg w x + (m:ℚ)^2*(∑ i, w i) := by
      simp only [avg,Marginal.sq,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e,Nat.cast_mul,Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_left h.2.2.2.2.2 (sq_nonneg (p:ℚ)),
      mul_le_mul_of_nonneg_left h.2.2.1 (show (0:ℚ) ≤ 2*p*m by positivity),
      mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg (m:ℚ))]
  have e := mul_le_mul_of_nonneg_left bound (show (0:ℚ) ≤ 7*(a:ℚ)^2 by positivity)
  have f := mul_le_mul_of_nonneg_right h.2.2.2.2.1
    (Nat.cast_nonneg (α := ℚ) ((p*a-m*b)*(5*(p*a-m*b)+2*p*a)))
  rw [Nat.cast_mul,Nat.cast_sub hg] at f
  simp only [Nat.cast_add,Nat.cast_sub hg,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at f ⊢
  rw [mul_assoc (7*(a:ℚ)^2)]
  refine le_trans ?_ e
  rw [sub_mul]
  refine le_trans (sub_le_sub f le_rfl) ?_
  simp only [avg,Marginal.sq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by
    linarith only [mul_le_mul_of_nonneg_left
      (centered (a := a) (p := p) (m := m) (x := x i) (by exact_mod_cast hb : (0:ℚ) < b)) (h.1 i)]

private def rebate (a b r : ℕ) :=
  max (36 * credit (7*a) (6*b) r)
    (centeredCredit a b (r % 2^200 + err) ((r >>> 200) % 2^200) ((r >>> 400) % 2^200))

private theorem rebate_le {a b r : ℕ} (hb : 0 < b) (hx : ∀ i, 0 ≤ x i)
    (h : fits x w (r % 2^200 + err) ((r >>> 200) % 2^200) ((r >>> 400) % 2^200)) :
    (rebate a b r : ℚ) ≤ avg w (fun i => margin (a/b) (x i)) := by
  rw [rebate,Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat]
  refine max_le ?_ (centered_le hb h)
  refine (mul_le_mul_of_nonneg_left (score (a := 7*a) (b := 6*b) (by positivity) hx h)
    (by norm_num : (0:ℚ) ≤ 36)).trans ?_
  rw [show ((7*a:ℕ):ℚ)/(6*b:ℕ) = 7*((a:ℚ)/b)/6 by push_cast; ring]
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (shifted (by positivity)) (h.1 i)

private theorem rebates_le {a b : ℕ} {rs : List ℕ} (hb : 0 < b)
    (hx : ∀ i, 0 ≤ x i) (bins : Bins x rs w) :
    (((rs.map (rebate a b)).sum:ℕ):ℚ) ≤ avg w (fun i => margin (a/b) (x i)) := by
  induction rs generalizing w with
  | nil =>
    rw [Bins] at bins
    simp only [List.map_nil,List.sum_nil,Nat.cast_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (bins i)
      (le_trans (by positivity) (shifted (x := x i) (t := (a:ℚ)/b) (by positivity)))
  | cons r rs ih =>
    rw [Bins] at bins
    obtain ⟨u,h,f⟩ := bins
    have e := ih f
    rw [avg_sub] at e
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    exact (add_le_add (rebate_le hb hx h) e).trans_eq (add_sub_cancel _ _)

def steepDiag (a b : ℕ) (s : Source) :=
  up (36*s.sec - (s.bins.map (rebate a b)).sum * 2^36) 35

theorem steep_diagonal {a b : ℕ} {s : Source}
    (hb : 0 < b) (hx : ∀ i, 0 ≤ x i) (f : Inputs x s) :
    umean ι (lo (a/b) x) + 12/5*((a:ℚ)/b)*umean ι (hi (a/b) x) ≤
      Loss.units 232 (steepDiag a b s) := by
  have h := rebates_le (a := a) hb hx f.2.2
  rw [uniform_eq] at h
  have e : umean ι (fun i => margin (a/b) (x i)) =
      36*umean ι (Marginal.sq x) -
      35*(umean ι (lo (a/b) x) + 12/5*((a:ℚ)/b)*umean ι (hi (a/b) x)) := by
    simp only [umean,margin,lo,hi,Marginal.sq,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  rw [e] at h
  have u := f.2.1
  unfold Loss.units at u ⊢
  unfold steepDiag
  refine le_trans ?_ (div_le_div_of_nonneg_right (up_bounds _ 35 (by decide)).1 (by positivity))
  rw [Loss.cast_diff,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,Nat.cast_ofNat]
  refine le_trans ?_ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)) (by positivity))
  linarith only [h,u]


def coefficient (steep : Bool) : ℚ := if steep then 12/5 else 2
def diagonal (steep : Bool) := if steep then steepDiag else jointDiag

theorem diagonal_le (steep : Bool) {a b : ℕ} {s : Source}
    (hb : 0 < b) (hx : ∀ i, 0 ≤ x i) (f : Inputs x s) :
    umean ι (lo (a/b) x) + coefficient steep*((a:ℚ)/b)*umean ι (hi (a/b) x) ≤
      Loss.units 232 (diagonal steep a b s) := by
  cases steep
  · simp only [diagonal,coefficient,Bool.false_eq_true,if_false]
    exact joint_diagonal (a := a) hb hx f
  · simp only [diagonal,coefficient,if_true]
    exact steep_diagonal (a := a) hb hx f

end
end ShrincsGolfCandidate.J9.Adjust

namespace ShrincsGolfCandidate.J9.Adjust
open Pair54 Pair54.Row Pair54.Window Pair54.Local11
open CodeW (umean umean_prod umean_mono umean_congr Pth)
open Loss (units floor_loss clip_id)
noncomputable section
set_option maxHeartbeats 260000
set_option exponentiation.threshold 512
set_option maxRecDepth 1000

def Moments : Prop :=
  ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
    marginal (owners i) q 1 ≤ units 200 (source7 i q).mean ∧
    marginal (owners i) q 2 ≤ units 232 (source7 i q).sec

def numT := 3110333757880712215973914390876313878528
def denT (i : ℕ) := if i = 0 then 236637227786436943170554815294651165008544921875
  else if i = 1 then 141982336671862165902332889176790699005126953125
  else 85189402003117299541399733506074419403076171875

def chosen (s : Source) := s.fork ++ s.next2 ++ s.next3

def gain (U q : ℕ) (t : ℚ) : Cost U q := fun H z r => Loss.gap t (X H z) (X H r)

/-- For U16 alone we need the combined off-diagonal gap from load 14
through load 28. The other cells pay for the entire raw pair. -/
def Deductions : Prop :=
  ∀ q, 14 ≤ q → q ≤ 28 →
    Loss.total numT (denT 0) (chosen (source7 0 q)) ≤
      off (gain (owners 0) q ((numT:ℚ)/denT 0))

theorem of_pool {U q a b : ℕ} {rows : List ℕ} (hb : 0 < b)
    (w z : Cost U q) (hw : ∀ H p r, 0 ≤ w H p r ∧ w H p r ≤ 1)
    (hz : ∀ H p r, z H p r ≤ w H p r * (X H p * X H r))
    (prod : units 256 (pool a b rows).1 ≤ off z)
    (mass : off w ≤ units 256 (pool a b rows).2) :
    Loss.total a b rows ≤ off (gain U q ((a:ℚ)/b)) := by
  let t := (a:ℚ)/b
  have ht : 0 ≤ t := by unfold t; positivity
  apply pool_le hb prod mass
  rw [sub_le_iff_le_add, ← off_mul, ← off_add]
  refine off_mono fun H p r => (hz H p r).trans ?_
  have h := (Loss.restricted ht (nn H p) (nn H r) (le_refl (X H p * X H r)))
  have g : 0 ≤ gain U q t H p r := (le_max_left _ _).trans h
  have c : min (X H p) t * min (X H r) t ≤ t^2 := by
    rw [pow_two]
    exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (nn H r) ht) ht
  have u := mul_le_of_le_one_left g (hw H p r).2
  have v := mul_le_mul_of_nonneg_left c (hw H p r).1
  change _ ≤ gain U q t H p r + t^2 * w H p r
  unfold gain Loss.gap at u ⊢
  linarith only [u,v]

theorem of_counts
    (c : ∀ q, 14 ≤ q → q ≤ 28 →
      Counts (source7 0 q).fork (forkShare : Cost (owners 0) q) ∧
      Counts (source7 0 q).next2 (earlyShare : Cost (owners 0) q) ∧
      Counts (source7 0 q).next3 (lateShare : Cost (owners 0) q)) : Deductions := by
  intro q lo up
  obtain ⟨f,g,h⟩ := c q lo up
  simp only [chosen,Loss.total,List.map_append,List.sum_append]
  refine (add_le_add (add_le_add (counted f) (counted g)) (counted h)).trans_eq ?_
  rw [← off_add,← off_add]
  apply congrArg off
  funext H z r
  by_cases e : z.2 13 = r.2 13 <;> by_cases k : owner2 z = owner2 r <;>
    simp [gain,spend,forkShare,earlyShare,lateShare,e,k]

/-- Only the last fork and the merge at round two are needed. The
right side permits any certified contribution to the ordered pair gap. -/
def Front : Prop :=
  ∀ q, 14 ≤ q → q ≤ 28 →
    Loss.total numT (denT 0) ((source7 0 q).fork ++ (source7 0 q).next2) ≤
      off (gain (owners 0) q ((numT:ℚ)/denT 0))

theorem Deductions.front (d : Deductions) : Front := by
  intro q lo up
  refine le_trans ?_ (d q lo up)
  simp only [chosen,Loss.total,List.map_append,List.sum_append]
  exact le_add_of_nonneg_right (List.sum_nonneg fun r hr => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    exact le_max_left _ _)

theorem front_of_counts
    (c : ∀ q, 14 ≤ q → q ≤ 28 →
      Counts (source7 0 q).fork (forkShare : Cost (owners 0) q) ∧
      Counts (source7 0 q).next2 (earlyShare : Cost (owners 0) q)) : Front := by
  intro q lo up
  obtain ⟨f,g⟩ := c q lo up
  simp only [Loss.total,List.map_append,List.sum_append]
  refine (add_le_add (counted f) (counted g)).trans ?_
  rw [← off_add]
  refine off_mono fun H z r => ?_
  have h := Loss.restricted (show 0 ≤ (numT:ℚ)/denT 0 by positivity)
    (nn H z) (nn H r) (le_refl (X H z * X H r))
  have pos := (le_max_left _ _).trans h
  by_cases e : z.2 13 = r.2 13 <;> by_cases k : owner2 z = owner2 r <;>
    simp [gain,spend,forkShare,earlyShare,e,k,pos]

/-- Prepending one visitor preserves every witness for direct coverage.
The same new visitor is used on both paths of an ordered pair. -/
private theorem extend_X {U q : ℕ} (H : Draw U q) (G : Draw U (q+1))
    (v : ∀ i, G.1 i.succ = H.1 i) (b : ∀ r i, G.2 r i.succ = H.2 r i)
    (p : Pth U) : X H p ≤ X G p := by
  refine umean_mono fun a => ?_
  have step (r : Fin 15) (h : direct (lane p) H.1 p r (H.2 r) (a r)) :
      direct (lane p) G.1 p r (G.2 r) (a r) := by
    have more {x} : hit H.1 p r.val x → hit G.1 p r.val x := by
      rintro ⟨i,e⟩
      exact ⟨i.succ, by rw [v]; exact e⟩
    constructor
    · intro hr
      rcases h.1 hr with ⟨i,e⟩|u
      · exact .inl ⟨i.succ,by rw [v]; exact e⟩
      · exact .inr (more u)
    · intro d hd
      rcases h.2 d hd with ⟨i,e⟩|⟨hr,f⟩
      · exact .inl ⟨i.succ,by rw [v,b]; exact e⟩
      · exact .inr ⟨hr,fun x hx u w => more (f x hx u w)⟩
  split
  next h => rw [if_pos (fun r => step r (h r))]
  next => split <;> norm_num

private theorem gap_left {t x y z : ℚ} (ht : 0 ≤ t) (hz : 0 ≤ z) (h : x ≤ y) :
    Loss.gap t x z ≤ Loss.gap t y z := by
  have a : min y t - min x t ≤ y - x := by
    rcases le_total x t with u|u
    · rw [min_eq_left u]; exact sub_le_sub (min_le_left _ _) le_rfl
    · rw [min_eq_right u,min_eq_right (u.trans h)]; linarith
  have c := mul_le_mul a (min_le_left z t) (le_min hz ht) (sub_nonneg.mpr h)
  unfold Loss.gap
  linarith only [c]

theorem gain_mono {U : ℕ} (hu : Lane.Route U) {t : ℚ} (ht : 0 ≤ t) :
    Monotone fun q => off (gain U q t) := by
  apply monotone_nat_of_le_succ
  intro q
  unfold off
  rw [← sampler hu, ← sampler hu, ← CodeW.umean_equiv
    (Fin.consEquiv (fun _ : Fin (q+1) => Pth 64 × Tape)), umean_prod]
  conv_lhs => rw [← CodeW.umean_const (Pth 64 × Tape) (umean _ _)]
  refine umean_mono fun a => umean_mono fun w => umean_mono fun p =>
    Finset.sum_le_sum fun z _ => ?_
  let H := (samples hu q w).1
  let G := (samples hu (q+1) (Fin.consEquiv (fun _ => Pth 64 × Tape) (a,w))).1
  have ext := extend_X H G (by intro i; simp [H,G,samples,Fin.consEquiv])
    (by intro r i; simp [H,G,samples,Fin.consEquiv])
  split
  · exact le_rfl
  change Loss.gap t (X H p) (X H z) ≤ Loss.gap t (X G p) (X G z)
  refine (gap_left ht (nn H z) (ext p)).trans ?_
  have e := gap_left ht (nn G p) (ext z)
  simpa only [Loss.gap,mul_comm (X G p),mul_comm (min (X G p) t)] using e

/-- A column of lower bounds in units of 2⁻³²⁰. The loss is only
subtracted for the narrow route in the indicated load range. -/
def Earned (col : ℕ → ℕ) : Prop :=
  ∀ q, 14 ≤ q → q ≤ 28 →
    units 320 (col q) ≤ off (gain (owners 0) q ((numT:ℚ)/denT 0))

def original (q : ℕ) :=
  ([307047835202992485835626752795346180920914202891495401,
    759685643265606662969779245971115062822999395931197616,
    1825914502303553276789076853635712929989699117487948996,
    4182532300653650387354712287286872430910739214694886746,
    9289221817837935421038983397946612798190466905252118857,
    19914948196161491199055056094085939023362950216347020737,
    41519392665450377134055876400782500929764607997984528689,
    84142685136836544807452330681231849804282585162045386841,
    167623415554459813850312394351823826632190277070251436023,
    324522149779149711334699159276947961027395450166144747514,
    615829123770444512436507689731419545124152133660201225740,
    1150351088943566163317812989084832703661394347602335667650,
    2103442418350046524900500420302602338557544892584282177452,
    3779656375328976524975988177259483173473416205041565958096,
    6687399358496186463936912788860519876246170712289708516055] : List ℕ).getD (q-14) 0

set_option maxHeartbeats 800000 in
theorem Front.earned (f : Front) : Earned original := by
  intro q lo up
  refine le_trans ?_ (f q lo up)
  have e : original q = (source7 0 q).f + (source7 0 q).x := by
    interval_cases q <;> decide +kernel
  rw [e]
  have hb : 0 < denT 0 := by decide
  have link : linked numT (denT 0) (Row.records 0) (dataNew.getD 0 []) := link0New
  have h := entry9 link (q-1) (by rw [routes9.2.2.2.1]; omega)
  obtain ⟨s,h,l,p,hs,hv⟩ := h
  have eq : source7 0 q = s := by
    unfold source7
    unfold Row.records at hs
    rw [List.getD_eq_getElem?_getD,hs]; rfl
  rw [eq]
  have ok := (linked_at link hs hv).2
  simp only [Clip.pair,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨_,ef⟩,eg⟩,_⟩,_⟩ := ok
  have x := floor_loss numT (denT 0) s.fork hb
  have y := floor_loss numT (denT 0) s.next2 hb
  rw [ef] at x
  rw [eg] at y
  simp only [Loss.total,List.map_append,List.sum_append]
  refine le_trans (le_of_eq ?_) (add_le_add x y)
  simp only [units,Nat.cast_add,add_div]

/-- Twelve lower bounds at scale 2⁻¹⁷⁶. Loads above 25 reuse the
same bound, without assuming independent visitors on the two paths. -/
def target (q : ℕ) :=
  ([14252529672,
    35517720994,
    84687257153,
    194250563066,
    431103460705,
    926047797806,
    1933358939231,
    3935207016486,
    7808308438168,
    15144240079606,
    28805375182377,
    53708986432919] : List ℕ).getD (q-14) 0

def Through25 : Prop :=
  ∀ q, 14 ≤ q → q ≤ 25 →
    units 176 (target q) ≤ off (gain (owners 0) q ((numT:ℚ)/denT 0))

/-- At a fixed clipping threshold it suffices to check a prefix.
The last lower bound carries over to every remaining load. -/
def carry (n : ℕ) (f : ℕ → ℕ) (q : ℕ) := f (min q n) * 2^144

theorem earned_of_prefix {n : ℕ} {f : ℕ → ℕ} (hn : 14 ≤ n)
    (bounds : ∀ q, 14 ≤ q → q ≤ n →
      units 176 (f q) ≤ off (gain (owners 0) q ((numT:ℚ)/denT 0))) :
    Earned (carry n f) := by
  intro q lo _
  refine le_trans ?_ ((bounds (min q n) (by omega) (min_le_right _ _)).trans
    (gain_mono (PWK.owner_route (by decide : 0 < 3)) (by positivity) (min_le_left _ _)))
  unfold carry units
  push_cast
  exact le_of_eq (by ring)

def carried := carry 25 target

theorem Through25.earned (f : Through25) : Earned carried :=
  earned_of_prefix (by decide : 14 ≤ 25) f

/-- Sums of the rounded fork and early merger targets at 14–25. -/
def target995 (q : ℕ) :=
  ([13754340614, 34379740519, 82184590584, 188929749310, 420127738796, 904027935414, 1890281490887, 3852850854577, 7654222201464, 14861625495654, 28296345269376, 52807869357376] : List ℕ).getD (q-14) 0

def Reduced : Prop :=
  ∀ q, 14 ≤ q → q ≤ 25 →
    units 176 (target995 q) ≤ off (gain (owners 0) q ((numT:ℚ)/denT 0))

def reducedCol := carry 25 target995

theorem Reduced.earned (f : Reduced) : Earned reducedCol :=
  earned_of_prefix (by decide : 14 ≤ 25) f

def debit (col : ℕ → ℕ) (i q : ℕ) :=
  if i = 0 ∧ 14 ≤ q ∧ q ≤ 28 then col q else 0

variable {col : ℕ → ℕ}

theorem clipped_le {i q a b : ℕ} (ded : Earned col)
    (ha : a = numT) (hb : b = denT i)
    (raw : Row.PairLe (owners i) q (units 320 (source7 i q).raw)) :
    off (clipped ((a:ℚ)/b) : Cost (owners i) q) ≤
      units 320 (source7 i q).raw - units 320 (debit col i q) := by
  unfold debit
  split
  next e =>
    obtain ⟨rfl,lo,up⟩ := e
    have h := ded q lo up
    rw [← ha,← hb] at h
    apply le_sub_iff_add_le.mpr
    refine (add_le_add le_rfl h).trans ?_
    rw [← off_add]
    refine le_trans (off_mono fun H z r => ?_) raw
    simp only [clipped,gain,Loss.gap,add_sub_cancel,le_refl]
  next =>
    have ht : 0 ≤ (a:ℚ)/b := by positivity
    rw [show units 320 0 = 0 by simp [units],sub_zero]
    refine le_trans (off_mono fun H z r => ?_) raw
    exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (nn H r) ht) (nn H z)

theorem entry (steep : Bool) {i j a b h l : ℕ} (hi : i < 3) (hj : j < 28)
    (m : Moments) (ded : Earned col) (ha : a = numT) (hb : b = denT i)
    (hc : let s := source7 i (j+1)
          Clip.clip a b s.sec s.mean h l s.bins = true) :
    let s := source7 i (j+1)
    ∃ x y, Row.SplitLe (owners i) (j+1) x y (units 320 s.raw - units 320 (debit col i (j+1))) ∧
      x ≤ units 140 h ∧ y + coefficient steep*((a:ℚ)/b)*x ≤ units 232 (diagonal steep a b s) := by
  let s := source7 i (j+1)
  let U := owners i
  have hu := PWK.owner_route hi
  have mi : Marginal.Inputs (coverage (U := U) (q := j+1)) s := by
    have e := show marginal (owners i) (j+1) 1 ≤ units 200 s.mean ∧
        marginal (owners i) (j+1) 2 ≤ units 232 s.sec from by
      cases j
      · exact Solo.ceilings hi
      · exact m i hi _ (by omega) hj
    rw [← marginal_eq hu, ← marginal_eq hu] at e
    simp only [pow_one] at e
    refine ⟨e.1,e.2,?_⟩
    cases j
    · exact (single17 hi).2.1
    · exact restore17 (Live.Head.Strip.bins hi (by omega) hj)
  have bp : 0 < b := by rw [hb]; unfold denT; split_ifs <;> decide
  have ht : 0 ≤ (a:ℚ)/b := by positivity
  obtain ⟨hm,hh,_⟩ := Marginal.marginals (x := coverage (U := U) (q := j+1)) (a := a) (b := b) (h := h) (l := l) (s := s) hc (fun z => nn z.1 z.2) mi
  have H := (clip_round (a := a) (b := b) (h := h) (l := l) (s := s) hc hm hh (le_refl _)).1
  have L := diagonal_le steep (x := coverage (U := U) (q := j+1)) (a := a) bp (fun z => nn z.1 z.2) mi
  have raw : Row.PairLe U (j+1) (units 320 s.raw) := by
    cases j
    · exact (single17 hi).1
    · exact from_cases (by omega) hj hi (cases_all (by omega) hj hi)
  have bound := clipped_le (a := a) (b := b) ded ha hb raw
  refine ⟨_,_,?_,H,L⟩
  refine ⟨fun D z => Loss.weight ((a:ℚ)/b) (X D z),
    fun D z => (clip_id ht).1,?_,?_,?_⟩
  · conv_rhs => rw [umean_prod]
    simp only [sub_mul,one_mul,(clip_id ht).2]; exact le_rfl
  · conv_rhs => rw [umean_prod]
    simp only [(clip_id ht).2]; exact le_rfl
  · simp only [(clip_id ht).2]; exact bound

def total (steep : Bool) (i q : ℕ) :=
  let s := source7 i q
  diagonal steep numT (denT i) s * 2^88 + s.raw

def slope (steep : Bool) (i : ℕ) := coefficient steep*((numT:ℚ)/denT i)

open CodeW in
theorem row (steep : Bool) {i j : ℕ} (hi : i < 3) (hj : j < 28) (m : Moments) (ded : Earned col) :
    let U := owners i
    ∃ a b c, Row.SplitLe U (j+1) a b c ∧
      a ≤ units 140 (Sheet.at2 SheetSplit.Hc i (j+1)) ∧
      b+c+slope steep i*a ≤ units 320 (total steep i (j+1)) - units 320 (debit col i (j+1)) := by
  have e : linked numT (denT i) (Row.records i) (dataNew.getD i []) ∧
      (dataNew.getD i []).length = 28 := by
    interval_cases i
    · exact ⟨link0New,routes9.2.2.2.1⟩
    · exact ⟨link1New,routes9.2.1.2.1⟩
    · exact ⟨link2New,routes9.1.2.1⟩
  obtain ⟨s,h,l,p,hs,hv⟩ := entry9 e.1 j (by rw [e.2]; exact hj)
  have eq : source7 i (j+1) = s := by
    unfold source7
    simp only [Nat.add_sub_cancel]
    unfold Row.records at hs
    rw [List.getD_eq_getElem?_getD,hs]; rfl
  subst s
  obtain ⟨hc,_⟩ := linked_at e.1 hs hv
  have H : Sheet.at2 SheetSplit.Hc i (j+1) = h := by
    have ve : (dataNew.getD i []).getD j [] = [h,l,p] := by rw [List.getD_eq_getElem?_getD,hv]; rfl
    rw [SheetSplit.Hc,SheetSplit.column_succ,ve]; rfl
  rw [H]
  obtain ⟨x,y,f,hh,hl⟩ := entry steep (a := numT) (b := denT i) (l := l)
    hi hj m ded rfl rfl hc
  refine ⟨x,y,_,f,hh,?_⟩
  unfold units total slope
  unfold units at hl
  push_cast
  linarith only [hl]

end
end ShrincsGolfCandidate.J9.Adjust

namespace ShrincsGolfCandidate.J9.Stride91.Price.Grid.Pooled
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Input S2769 KeyW KeyW.Cen Routes Routes.Joint
open S54 (ReferenceKey)
open CodeW (Choice umean umean_nonneg umean_mono umean_mul_right umean_congr)
open CodeW.Route (covDir)
open CodeW.Security (ofQ)
open Short (base heavy_le lowRate base_le top top_le rest bill priced High local_rest)
open Match2769 (Y acc c)
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000

variable {d : Input} {S : Finset HTPos} {P : J4.Params} {B : Rates}

/-- Each entry combines the joint diagonal and the raw pair
cost at scale 2³²⁰. The 84 checks below use the original source records. -/
def table : List (List Nat) :=
  [[0,
   155670959940136569568564871168,
   7412927444087681593488885026574245969953964987514,
   50739779296564075225614014173788640226891134788481,
   213799727685074147007337218715515741819680713446844,
   881532952542742153942694799497912308182717349442668,
   2638795840588053537994124990060078146558063520092683,
   6808124044056678972969090858002089927712092037950588,
   18374079605226588459661201934621653507946595422568857,
   47182348285267132370063596934529971376374823609898731,
   115517537237500675571623883483593621289658203257329648,
   271620993857376658947587142445332874879669016219768422,
   617196201356412480428811962798829677012114128368756033,
   1360531708236173399031069660181040813351444089830208501,
   2924313385731172200680954600758172108512427444436341681,
   6133262365088237953550221391417112020132270330987144561,
   14798598242013613003462227915788062615936575895953306110,
   27452712275077554185671168662878939024818644239061023799,
   51676114342692762054801653093557915109529216995540023656,
   99458468721904045120195689604341502439295181880979230543,
   189150540341482951301180692564064106130462606991519466074,
   357249448315367977204825263592600033560629653142231212352,
   664735296585273271965886890706941962410110265165254504802,
   1228193255496519666358911413089763856160519714842178074373,
   2260864043896891795722083797541672183625768112004186900919,
   4087817439226807609440245642912833401288332909886684508842,
   7326905022978957568212369527200591714300158254178204429912,
   12982768573332633083673330004460448022913453742351059463566,
   22840784616380215079173747188374786792978206113713835660772],
   [0,
   99963658172294457198104281088,
   2403259326297360893031630677013248376816116737731,
   17249438556635710065911104128848912741718278763569,
   70860133352407894774148416269857860909214525584292,
   262843518385549065932037924017934855317621309129963,
   748102803987717156129528719137356414593116146228789,
   1892035091830237858712739405461466479509718092589226,
   4918706672474645666767977823635276787171351187700107,
   12186819958057958444504982135780930396889164495261759,
   28830514760509118683507658476175023848824691545922736,
   65528570460004756715664735005400088732836280469538697,
   143898981557285290359676512707960311303162648581196916,
   306468795267317318114435734070788369595285942452796821,
   635855250659803042888704841054441196235347942335432844,
   1287007176819974801326001918004572471332566802810701381,
   2859445905975868808279386993320291967022918606862764198,
   5237902271396108714620266259219659887620565401619396417,
   9642623295603727990414180295118076858166289270913439699,
   17947821499300188425194884314239252967514001434109762889,
   32977047291680012473893807360770089828298656541930084593,
   60070464815061555174898981755347877879998608624494072668,
   107880697228151565799176537804743382743113248941189697251,
   192230313318201393097865305090463294799507059322958021956,
   340760762716042191878051019496696531291286917048343529355,
   595084058527705591283540575561095973733513845161627763073,
   1030867586980406303839149138868072050781038431897436390713,
   1767755569275298511733510450020011478167913345105825565166,
   3012689528665353073718262734896941033209859577986608214326],
   [0,
   50136571591057901133414531072,
   630047838193711801864773494452922522554126165965,
   4952061357321068570104583132528551895253656283933,
   23091873766626492792018665630523167652399860936215,
   90029314119656135382065566829212981851378026903832,
   258919918138569114679153172369689870589056940589054,
   667273733453202413858088838631154119396781260792197,
   1773208395253683703666047582845745129104391781806217,
   4505447684859267093929750195658457966032287996876599,
   10941986201873352041971433088699660796328486223920850,
   25531083834393198916228151323773399739781397736202397,
   57515249096712835477266103448747370364957052165388229,
   125542850032406498393360645762880416915641926294676206,
   266617354213799968752136258669012927061291783468460013,
   551752881618744915175549532331269936871324311822222492,
   1219957100136567965009666101381997426211592633043958325,
   2305563612370072474628303058934328923638521925706785495,
   4358263982473997379820856446425397833803443131660765491,
   8264444474967979255984242590891323695689540677060089219,
   15441020927014185950310670694012013834784030343534071529,
   28516297550970546437973999670306641931085713488884238997,
   51864282158410380226975957373464752202287147787977203282,
   93328332740040649624603029301316499743501504562471452391,
   166563715360754667375705344795060354651471529509623340617,
   292711637652133575374836443018316812496600016066589178614,
   509217309830633581366670916752319930024997468271274043603,
   875943344161410949329765077414378988068506104455722163627,
   1494142135147531118366972829140600615103786464215103505344]]

theorem verified {k j : ℕ} (hk : k < 3) (hj : j < 28) :
    Adjust.total false k (j+1) = Sheet.at2 table k (j+1) := by
  interval_cases k <;> interval_cases j <;> decide +kernel

def net (col : ℕ → ℕ) (k q : ℕ) := Sheet.at2 table k q - Adjust.debit col k q

def smallRate (col : ℕ → ℕ) (k q : ℕ) :=
  Pair54.Loss.units 320 (net col k q) / (Sheet.own k * 2^44 : ℕ)

def subtotal (col : ℕ → ℕ) (d : Input) :=
  diagB d 1 28 (net col) (fun k => 2^320 * (Sheet.own k * 2^44))

/-- The two columns need only be compared after summing each window.
A pointwise maximum would lose the savings from the earlier loads. -/
def second (d : Input) := max (subtotal Adjust.original d) (subtotal Adjust.carried d)

variable {col : ℕ → ℕ}

theorem second_le (d : Input) : d.diag 1 28 (smallRate col) ≤ subtotal col d := by
  refine diag_le d (by decide) ?_
  intro k j _
  unfold smallRate Pair54.Loss.units
  push_cast
  rw [div_div]
  norm_num

/-- Additional diagonal cost at slope 12t/5, in units of 2⁻²³². -/
def extra : List (List ℕ) :=
  [[0,
    15,
    894991757940361917534,
    9856702635606568960760,
    50616385400853696097154,
    192390761887877110219655,
    633334405374413417671691,
    1870569270659067909190546,
    5078103501964096714685044,
    12883255638834406748169661,
    30905302462680979973155357,
    70702499159034663731847793,
    155248747959501110792483809,
    328840484130787574153620661,
    674588249823447737320683894,
    1344631399878148795171443694,
    2611308026128777930476484681,
    4952276189170904423006713062,
    9189842016309731134179577341,
    16715717220191679598379992728,
    29848883129145646987891560736,
    52398796531206838427583137199,
    90542684512535332342398470204,
    154179814355413543477976791210,
    259005758597628819980291944558,
    429668150612555897921263389363,
    704540445765179616760840598217,
    1142908562812338861056956377844,
    1835746332615373939659570774467],
    [0,
    10,
    241437615911027391585,
    2401644130986201063582,
    13707264614535833386857,
    51241094129000685289645,
    162844263600916765209433,
    471236927365695402627035,
    1261756177943057014615153,
    3167550917414810689448218,
    7533564263218637171770943,
    17110743014855539783457633,
    37342347135942763678485943,
    78685833864282608580712581,
    160705965905827563391112688,
    319136282386502131352232665,
    617823151624779011446720895,
    1168564277651666703792029155,
    2163510854259570166220791022,
    3927273752769999272423025105,
    6999517012745368309747461310,
    12264136606069447058994508439,
    21148803905094381161639856135,
    35929662611988200568959774715,
    60191629552246166723677849319,
    99516884224855912474714953379,
    162505237751578158271329971313,
    262273575006128905192747111932,
    418642162216673813866603639770],
    [0,
    5,
    57972940178092453638,
    497239606849590241065,
    2975293043837985467115,
    13137645948313625973989,
    42702248539297315145442,
    124401995649670436908228,
    337847501322775664464981,
    863307725337436163936302,
    2090565102658614997840392,
    4831148833322455623278011,
    10717662021123428355138793,
    22936192156692777484907232,
    47537413954295096021386863,
    95732364556672218395945151,
    187831956921944716812947270,
    359882532250673432970656167,
    674652036194205672292280389,
    1239531719108398908669281937,
    2235277393094428971735314977,
    3961520668215233514486683143,
    6907911684652148745920066725,
    11863995781311862420415492589,
    20087008507682105559625393650,
    33555425095859366921374843924,
    55348316903087980878372700446,
    90207701569731224868592564953,
    145364960244481167394768646104]]

def surcharge (k q : ℕ) := Sheet.at2 extra k q * 2^88

def premium (d : Input) :=
  diagB d 1 28 surcharge (fun k => 2^320 * (Sheet.own k * 2^44))

/-- All three sets of targets use the same clipping threshold. Take
the largest total before charging the additional diagonal cost. -/
def reserve (d : Input) := max (second d) (subtotal Adjust.reducedCol d)

/-- Only H and I use the steeper line. Other windows have room at
the original slope, including the endpoint with no heavy contribution. -/
def useSteep (d : Input) := decide (d.w.cap ≤ rowI.cap)
def fullPrice (d : Input) := reserve d + if useSteep d then premium d else 0

def extraRate (k q : ℕ) :=
  Pair54.Loss.units 320 (surcharge k q) / (Sheet.own k * 2^44 : ℕ)

def lineRate (steep : Bool) (col : ℕ → ℕ) (k q : ℕ) :=
  smallRate col k q + if steep then extraRate k q else 0

theorem verifiedSteep {k j : ℕ} (hk : k < 3) (hj : j < 28) :
    Adjust.total true k (j+1) = Sheet.at2 table k (j+1) + surcharge k (j+1) := by
  interval_cases k <;> interval_cases j <;> decide +kernel

private theorem diag_sum (d : Input) (n : ℕ) (f g : Rates) :
    d.diag 1 n (fun k q => f k q + g k q) = d.diag 1 n f + d.diag 1 n g := by
  unfold diag ticket
  rw [← s3_eq,← s3_eq,← s3_eq]
  simp only [mul_add,Finset.sum_add_distrib]

private theorem extra_le (d : Input) : d.diag 1 28 extraRate ≤ premium d := by
  refine diag_le d (by decide) ?_
  intro k j _
  unfold extraRate Pair54.Loss.units
  push_cast
  rw [div_div]
  norm_num

theorem line_le (d : Input) (budget : subtotal col d ≤ reserve d) :
    d.diag 1 28 (lineRate (useSteep d) col) ≤ fullPrice d := by
  have b := (second_le (col := col) d).trans budget
  unfold fullPrice
  cases e : useSteep d
  · have eq : lineRate false col = smallRate col := by
      funext k q
      simp only [lineRate,Bool.false_eq_true,if_false,add_zero]
    rw [eq,if_neg (by decide : false ≠ true),add_zero]
    exact b
  · have eq : lineRate true col = fun k q => smallRate col k q + extraRate k q := by
      funext k q
      simp only [lineRate,if_true]
    rw [eq,if_pos rfl,diag_sum]
    exact add_le_add b (extra_le d)

theorem line_cell (steep : Bool) {k j : ℕ} (hk : k < 3) (hj : j < 28) :
    (Pair54.Loss.units 320 (Adjust.total steep k (j+1)) -
      Pair54.Loss.units 320 (Adjust.debit col k (j+1))) / (Sheet.own k * 2^44 : ℕ) ≤
      lineRate steep col k (j+1) := by
  have b : Pair54.Loss.units 320 (Sheet.at2 table k (j+1)) -
      Pair54.Loss.units 320 (Adjust.debit col k (j+1)) ≤ Pair54.Loss.units 320 (net col k (j+1)) := by
    unfold net Pair54.Loss.units
    rw [← sub_div,Pair54.Loss.cast_diff]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  unfold lineRate smallRate extraRate
  cases steep
  · rw [verified hk hj,if_neg (by decide : false ≠ true),add_zero]
    exact div_le_div_of_nonneg_right b (by positivity)
  · rw [verifiedSteep hk hj,if_pos rfl,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold Pair54.Loss.units at *
    rw [Nat.cast_add,add_div,add_sub_right_comm]
    exact add_le_add b le_rfl

variable {steep : Bool}

open Pair54 Pair54.Row Pair54.Local11 in
theorem mean_grid (mom : Adjust.Moments) : MeanGrid lowRate := by
  intro i hi q lo _
  have eq : Sheet.own i = owners i := by interval_cases i <;> rfl
  rw [eq]
  have : NeZero (owners i) := ⟨by unfold owners; positivity⟩
  apply meanTransport (PWK.owner_route hi)
  unfold lowRate Short.column CodeW.meanNum
  rw [if_neg (show q ≠ 0 by omega)]
  split
  next h =>
    by_cases one : q = 1
    · subst q; exact (Solo.ceilings hi).1
    · exact (mom _ hi _ (by omega) h).1
  next h =>
    classical
    rw [← mean_eq (PWK.owner_route hi)]
    refine le_trans ?_ (show 1 ≤ Loss.units 200 (Short.trivialUpper i (CodeW.nextLoad q)) by unfold Short.trivialUpper; decide +kernel)
    refine le_trans ?_ (CodeW.umean_const (Fin q → CodeW.Choice) (1 : ℚ)).le
    exact CodeW.umean_mono fun _ => CodeW.umean_le_one_of_ind _

/-- Multiplication by the route probability turns all three slopes
into the same exchange rate between heavy mean and light variance. -/
def factor (steep : Bool) (k : ℕ) := Adjust.slope steep k / (Sheet.own k * 2^44 : ℕ)
def exchange (steep : Bool) := Sheet.slot 0 / (Sheet.Y 1 : ℚ) * factor steep 0

theorem factor_nn (steep : Bool) (k : ℕ) : 0 ≤ factor steep k := by
  unfold factor Adjust.slope Adjust.coefficient
  split <;> positivity
theorem exchange_nn (steep : Bool) : 0 ≤ exchange steep := by cases steep <;> decide +kernel
theorem same (steep : Bool) {k : ℕ} (hk : k < 3) : Sheet.slot k / (Sheet.Y 1 : ℚ) * factor steep k = exchange steep := by
  cases steep <;> interval_cases k <;> decide +kernel

theorem single (steep : Bool) {k : Nat} (hk : k < 3) (mom : Adjust.Moments) (ded : Adjust.Earned col) :
    ∃ LT HV : List Choice → ℚ,
    (∀ l, 0 ≤ LT l ∧ 0 ≤ HV l) ∧ (∀ l, l.length ≤ 28 → covDir (Sheet.own k) (lst l) = LT l + HV l) ∧
    (∀ l, 28 < l.length → LT l = 0 ∧ HV l = 0) ∧
    ∀ q ≤ 28, umean (Fin q → Choice) (fun H => HV (List.ofFn H)) ≤ heavyRate k q ∧
      umean (Fin q → Choice) (fun H => LT (List.ofFn H) ^ 2 + factor steep k * HV (List.ofFn H)) ≤ lineRate steep col k q := by
  have key : ∀ q ≤ 28, ∃ lt hv : (Fin q → Choice) → ℚ,
      (∀ H, 0 ≤ lt H ∧ 0 ≤ hv H ∧ covDir (Sheet.own k) (Set.range H) = lt H + hv H) ∧
      umean _ hv ≤ heavyRate k q ∧ umean _ (fun H => lt H ^ 2 + factor steep k * hv H) ≤ lineRate steep col k q := by
    intro q hq
    cases q with
    | zero =>
      refine ⟨fun _ => 0,fun _ => 0,fun H => ⟨le_rfl,le_rfl,?_⟩,?_,?_⟩
      · rw [← lst_ofFn,List.ofFn_zero,(parts_nil _).1,add_zero]
      · rw [CodeW.umean_const]; unfold heavyRate; positivity
      · simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,CodeW.umean_const]
        unfold lineRate smallRate extraRate Pair54.Loss.units
        split <;> positivity
    | succ j =>
      have eq : Sheet.own k = Pair54.Row.owners k := by interval_cases k <;> rfl
      obtain ⟨a,b,c,h,ha,e⟩ := Adjust.row steep hk hq mom ded
      have u := PWK.owner_route hk
      have : NeZero (Pair54.Row.owners k) := ⟨by unfold Pair54.Row.owners; positivity⟩
      obtain ⟨l,g,hg,hh,hl⟩ := CodeW.Route.split_path_light _ _ u (Pair54.Row.splitTransport u h)
      refine ⟨l,g,by rw [eq]; exact hg,hh.trans ha,?_⟩
      rw [CodeW.umean_add,CodeW.umean_mul_left]
      refine (add_le_add hl (mul_le_mul_of_nonneg_left hh (factor_nn steep k))).trans ?_
      unfold factor
      rw [eq,div_mul_eq_mul_div,← add_div]
      have cell := line_cell (col := col) steep hk hq
      rw [eq] at cell
      exact (div_le_div_of_nonneg_right e (by positivity)).trans cell
  choose! lt hv h1 h2 h3 using key
  refine ⟨fun l => if l.length ≤ 28 then lt l.length l.get else 0, fun l => if l.length ≤ 28 then hv l.length l.get else 0, fun l => ?_, fun l hl => ?_,
    fun l hl => ?_, fun q hq => ⟨?_, ?_⟩⟩
  · by_cases h : l.length ≤ 28
    · simp only [if_pos h]; exact ⟨(h1 _ h _).1, (h1 _ h _).2.1⟩
    · simp only [if_neg h]; exact ⟨le_rfl, le_rfl⟩
  · simp only [if_pos hl]
    rw [← (h1 _ hl _).2.2, ← lst_ofFn, List.ofFn_get]
  · exact ⟨if_neg (not_le.mpr hl), if_neg (not_le.mpr hl)⟩
  · refine le_trans (le_of_eq (umean_congr fun H => ?_)) (h2 q hq)
    exact (if_pos (show (List.ofFn H).length ≤ 28 by rw [List.length_ofFn]; exact hq)).trans (get_ofFn (G := hv) H)
  · refine le_trans (le_of_eq (umean_congr fun H => ?_)) (h3 q hq)
    simp only [if_pos (show (List.ofFn H).length ≤ 28 by rw [List.length_ofFn]; exact hq),
      get_ofFn (G := lt),get_ofFn (G := hv)]

structure Slice (steep : Bool) (col : ℕ → ℕ) (B : Rates) (L H : CostFn) : Prop where
  joint : Local 28 (fun k l => L k l + H k l) B
  heavy : Local 28 H heavyRate
  light : Local 28 (fun k l => L k l ^ 2 + factor steep k * H k l) (lineRate steep col)
  nn : ∀ k < 3, ∀ l, 0 ≤ L k l
  eq : ∀ k < 3, ∀ l, l.length ≤ 28 → covDir (Sheet.own k) (lst l) = L k l + H k l
  cut : ∀ k < 3, ∀ l, 28 < l.length → L k l = 0

theorem pieces (steep : Bool) (mom : Adjust.Moments) (ded : Adjust.Earned col) (m : MeanGrid B) :
    ∃ L H, Slice steep col B L H := by
  choose! L H h0 hsp hz hm using fun k (hk : k < 3) => single steep hk mom ded
  have hn : ∀ k < 3, L k [] = 0 ∧ H k [] = 0 := fun k hk => by
    have e := hsp k hk [] (by simp)
    rw [(parts_nil _).1] at e
    have a := h0 k hk []
    constructor <;> linarith [a.1,a.2]
  refine ⟨L,H,⟨?_,?_,?_,fun k hk l => (h0 k hk l).1,hsp,fun k hk l hl => (hz k hk l hl).1⟩⟩
  · refine ⟨fun k hk l => add_nonneg (h0 k hk l).1 (h0 k hk l).2,
      fun k hk => by rw [(hn k hk).1,(hn k hk).2,add_zero],
      fun k hk l hl => by rw [(hz k hk l hl).1,(hz k hk l hl).2,add_zero],fun k hk i hi => ?_⟩
    refine le_trans (le_of_eq (CodeW.umean_congr fun T => ?_)) (m k hk _ (by omega) (by omega))
    rw [← hsp k hk _ (by rw [List.length_ofFn]; omega),lst_ofFn]
  · exact ⟨fun k hk l => (h0 k hk l).2,fun k hk => (hn k hk).2,
      fun k hk l hl => (hz k hk l hl).2,fun k hk i hi => (hm k hk (i+1) hi).1⟩
  · exact ⟨fun k hk l => add_nonneg (sq_nonneg _) (mul_nonneg (factor_nn steep k) (h0 k hk l).2),
      fun k hk => by rw [(hn k hk).1,(hn k hk).2]; norm_num,
      fun k hk l hl => by rw [(hz k hk l hl).1,(hz k hk l hl).2]; norm_num,fun k hk i hi => (hm k hk (i+1) hi).2⟩

variable {L H : CostFn}

theorem Slice.mean (h : Slice steep col B L H) (hc : d.Checked) (hP : ReferenceKey S P) (hS : Sheet.Zm ≤ wgt S) :
    expectedValue (tape P d.w.cap) (sumCost S L) + expectedValue (tape P d.w.cap) (sumCost S H) ≤
      ofQ (d.first 1 28 B) := by
  rw [← expectedValue_add]
  refine le_trans ?_ (h.joint.ev hc hP (by decide : 1 < 3) hS (by decide))
  refine expectedValue_mono _ fun t => ?_
  unfold sumCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [qadd (h.nn _ (sh_lt p) _) (h.heavy.nn _ (sh_lt p) _),mul_add]

theorem Slice.charged (h : Slice steep col B L H) (hc : d.Checked) (hP : ReferenceKey S P)
    (hS : Sheet.Zm ≤ wgt S) :
    (∑ p, rr S p ^ 2 * expectedValue (tape P d.w.cap)
      (fun t => ofQ (L p.sh (chs p t)) ^ 2)) +
      ofQ (exchange steep) * expectedValue (tape P d.w.cap) (sumCost S H) ≤
      ofQ (d.diag 1 28 (lineRate steep col)) := by
  let r (k : ℕ) : ℚ := Sheet.slot k / (Sheet.Y 1 : ℚ)
  have hr (k) : 0 ≤ r k := by unfold r; positivity
  have hy : 1 < 3 := by decide
  let cost : CostFn := fun k l => r k * (L k l ^ 2 + factor steep k * H k l)
  have law : Local 28 cost (fun k q => r k * lineRate steep col k q) := by
    refine ⟨fun k hk l => mul_nonneg (hr k) (h.light.nn k hk l),
      fun k hk => ?_,fun k hk l hl => ?_,fun k hk i hi => ?_⟩
    · unfold cost
      rw [h.light.nil k hk,mul_zero]
    · unfold cost
      rw [h.light.cut k hk l hl,mul_zero]
    · unfold cost
      rw [CodeW.umean_mul_left]
      exact mul_le_mul_of_nonneg_left (h.light.bound k hk i hi) (hr k)
  have eq : d.first 1 28 (fun k q => r k * lineRate steep col k q) = d.diag 1 28 (lineRate steep col) := by
    unfold first diag ticket
    congr 1
    funext k
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ (r k) _
  refine le_trans ?_ ((law.ev hc hP hy hS (by decide)).trans_eq (congrArg ofQ eq))
  unfold sumCost
  rw [ev_sum,Finset.mul_sum,← Finset.sum_add_distrib,ev_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [sq,mul_assoc,ev_mul,mul_left_comm (ofQ (exchange steep)),← mul_add,ev_mul]
  refine mul_le_mul' le_rfl ((add_le_add (mul_le_mul' (rr_le hy hS p) le_rfl) le_rfl).trans ?_)
  rw [← ev_mul,← ev_mul,← expectedValue_add]
  refine expectedValue_mono _ fun t => ?_
  have hk := sh_lt p
  have hf := factor_nn steep p.sh
  have hh := h.heavy.nn p.sh hk (chs p t)
  change ofQ (r p.sh) * _ + _ ≤ ofQ (r p.sh * _)
  rw [qmul (hr _),qadd (sq_nonneg _) (mul_nonneg hf hh),mul_add,
    qpow (h.nn _ hk _) 2,qmul hf,← mul_assoc,← qmul (hr _) (factor steep p.sh)]
  exact le_of_eq (by rw [show r p.sh * factor steep p.sh = exchange steep from same steep hk])

theorem Slice.variance (h : Slice steep col B L H) (hc : d.Checked) (hP : ReferenceKey S P)
    (hS : Sheet.Zm ≤ wgt S) {a v : ℚ} (ha : d.first 1 28 B ≤ a) (hv : d.diag 1 28 (lineRate steep col) ≤ v) :
    expectedValue (tape P d.w.cap) (fun t => sumCost S L t ^ 2) +
      ofQ (exchange steep) * expectedValue (tape P d.w.cap) (sumCost S H) ≤
      expectedValue (tape P d.w.cap) (sumCost S L) ^ 2 + ofQ (v + a ^ 2 / 10 ^ 6) := by
  have hy : 1 < 3 := by decide
  have m1 := le_self_add.trans ((h.mean hc hP hS).trans (qmono ha))
  have m2 := (h.charged hc hP hS).trans (qmono hv)
  have a0 := (h.joint.first_nn _ _).trans ha
  have v0 := (h.light.diag_nn _ _).trans hv
  have l := law hP ((Y_facts 1 hy).1.trans_le hS)
  refine (add_le_add (l.second gam_one (others hc hy hS) d.len 28 (fun p l => ofQ (L p.sh l))
    fun p l hl => by rw [h.cut _ (sh_lt p) l hl,qzero]) le_rfl).trans ?_
  have hk : gam ^ (2 * 28) ≤ 1 + ofQ (1 / 10 ^ 6) := by
    unfold gam
    rw [qpow (by norm_num),← qone,← qadd (by norm_num) (by norm_num)]
    exact qmono (by decide +kernel)
  rw [add_right_comm]
  refine (add_le_add m2 (mul_le_mul' hk le_rfl)).trans ?_
  rw [add_mul,one_mul,qadd v0 (by positivity),add_left_comm]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  rw [show a ^ 2 / 10 ^ 6 = 1 / 10 ^ 6 * a ^ 2 by ring,qmul (by norm_num),← qpow a0]
  exact mul_le_mul' le_rfl (pow_le_pow_left' m1 2)

theorem split (p : Slice steep col lowRate L H) (S : Finset HTPos) (t : List GoodDigest) :
    Routes.direct S t + Routes.indirect S t ≤
      sumCost S L t + (sumCost S H t + (sumCost S rest t + overflow S t)) := by
  unfold Routes.direct Routes.indirect Routes.mass sumCost overflow
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← mul_add,← mul_add,← mul_add,← mul_add,← own_sh]
  exact mul_le_mul' le_rfl (remainder_split _ _ (p.nn _ (sh_lt u) _)
    (p.heavy.nn _ (sh_lt u) _) (p.eq _ (sh_lt u) _))

/-- Keep the denominator fixed as the heavy mean x ranges from zero to h.
After clearing it the price is convex in x, so checking both endpoints suffices. -/
theorem joint_max {α : Type} (mx : ProbComp α) {a c m h v e s r b : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hm : h ≤ m) (hc : a*m < c)
    (he : 0 ≤ e) (hv : e*h ≤ v) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (side : 2*s + 2*a*h ≤ 4*(c-a*(m-h)+s))
    (p0 : a^2*v + (s+a*h)^2 + 4*(c-a*(m-h)+s)*a*r ≤ 4*(c-a*(m-h)+s)*b)
    (p1 : a^2*(v-e*h) + s^2 + 4*(c-a*(m-h)+s)*a*h + 4*(c-a*(m-h)+s)*a*r ≤
      4*(c-a*(m-h)+s)*b)
    (f l g u : α → ℝ≥0∞) (split : ∀ t, f t ≤ l t + (g t + u t))
    (mean : expectedValue mx l + expectedValue mx g ≤ ENNReal.ofReal m)
    (joint : expectedValue mx (fun t => l t ^ 2) + ENNReal.ofReal e * expectedValue mx g ≤
      expectedValue mx l ^ 2 + ENNReal.ofReal v)
    (cap : expectedValue mx g ≤ ENNReal.ofReal h) (tail : expectedValue mx u ≤ ENNReal.ofReal r) :
    expectedValue mx (fun t => max (ENNReal.ofReal c) (ENNReal.ofReal a * f t)) ≤
      ENNReal.ofReal (c + b) := by
  obtain ⟨x,hx,hg⟩ : ∃ x : ℝ, 0 ≤ x ∧ expectedValue mx g = ENNReal.ofReal x :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top cap)).symm⟩
  rw [hg] at cap
  have le := (ENNReal.ofReal_le_ofReal_iff hh).mp cap
  have pos := sub_nonneg.mpr le
  have var := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left le he).trans hv)
  have den : c-a*(m-x)+(s+a*(h-x)) = c-a*(m-h)+s := by ring
  have lower : 0 < 4*(c-a*(m-h)+s) := by linarith only [hc,hs,mul_nonneg ha hh]
  refine (ev_max_le_joint mx ha hx (le.trans hm) hc var hr (add_nonneg hs (mul_nonneg ha pos))
    (by rw [den]; linarith only [side,mul_nonneg ha hx]) f l g u split mean ?_ hg.le tail).trans ?_
  · rw [hg,← ENNReal.ofReal_mul he] at joint
    apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := e*x))
    rw [add_assoc,← ENNReal.ofReal_add var (mul_nonneg he hx),sub_add_cancel]
    exact joint
  apply ENNReal.ofReal_le_ofReal
  rw [den,← le_sub_iff_add_le,← le_sub_iff_add_le,← le_sub_iff_add_le',
    div_le_iff₀ lower]
  have chord := mul_nonneg (sq_nonneg a) (mul_nonneg hx pos)
  by_cases q : 0 ≤ 4*(c-a*(m-h)+s)*a-a^2*e-2*s*a-a^2*h
  · linarith only [p1,chord,mul_nonneg q pos]
  · linarith only [p0,chord,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge q) hx]

def Pays (d : Input) (u : ℕ) :=
  let v := fullPrice d + base d ^ 2 / 10^6
  let s := shift d u
  let h := heavy d
  let D := 4 * (c - acc * (base d - h) + s)
  h ≤ base d ∧ acc * base d < c ∧ 0 ≤ s ∧ exchange (useSteep d)*h ≤ v ∧
  2*s + 2*acc*h ≤ D ∧
  acc^2*v + (s+acc*h)^2 + D*acc*top d ≤ D*(priced d.w).excess ∧
  acc^2*(v-exchange (useSteep d)*h) + s^2 + D*acc*h + D*acc*top d ≤ D*(priced d.w).excess

theorem strong {d : Input} {u : ℕ} (hc : d.Checked) (p : Slice (useSteep d) col lowRate L H)
    (r : Local 128 rest (fun k q => unit (bill k q))) (budget : subtotal col d ≤ reserve d)
    (cost : Pays d u) :
    (priced d.w).Strong := by
  intro S P hP hS
  have hy : 1 < 3 := by decide
  obtain ⟨le,small,shift0,v,side,p0,p1⟩ := cost
  have h0 := (p.heavy.first_nn _ _).trans (heavy_le d)
  have t0 : 0 ≤ d.tail 1 := by unfold tail; positivity
  have b0 := (add_nonneg (r.first_nn _ _) t0).trans (top_le d)
  have hi : expectedValue (Routes.tape P d.w.cap) (fun t => sumCost S rest t + overflow S t) ≤
      ofQ (top d) := by
    refine le_trans ?_ (qmono (top_le d))
    rw [expectedValue_add,qadd (r.first_nn _ _) t0]
    exact add_le_add (r.ev hc hP hy hS le_rfl) (d.ev_overflow hP hy hS)
  have main := joint_max (Routes.tape P d.w.cap)
    (c := (c : ℝ)) (a := (acc : ℝ)) (m := (base d : ℝ)) (h := (heavy d : ℝ))
    (v := ((fullPrice d + base d ^ 2 / 10 ^ 6 : ℚ) : ℝ)) (e := (exchange (useSteep d) : ℝ))
    (r := (top d : ℝ)) (s := (shift d u : ℝ)) (b := ((priced d.w).excess : ℝ))
    (by exact_mod_cast acc_pos.le) (by exact_mod_cast h0) (by exact_mod_cast le)
    (by exact_mod_cast small) (by exact_mod_cast exchange_nn (useSteep d)) (by exact_mod_cast v)
    (by exact_mod_cast shift0) (by exact_mod_cast b0) (by exact_mod_cast side)
    (by exact_mod_cast p0) (by exact_mod_cast p1)
    _ _ _ _ (split p S) ((p.mean hc hP hS).trans (qmono (base_le d)))
    (p.variance hc hP hS (base_le d) (line_le d budget))
    ((p.heavy.ev hc hP hy hS (by decide)).trans (qmono (heavy_le d))) hi
  refine le_trans ?_ (main.trans_eq (by unfold S2795.Security.ofQ; rw [Rat.cast_add]))
  exact expectedValue_mono _ fun t => max_le_max le_rfl
    (Routes.charge_le hP ((by decide : 0 < Match2769.Zm).trans_le hS) t)

/-- Alternative loss estimates only need to pay at these eight inputs.
Window G follows from H by prefix monotonicity. -/
def FitsColumn (col : ℕ → ℕ) : Prop :=
  ∀ d ∈ [inputH,inputI,inputJ,inputK,inputL,inputM,inputN,inputO], subtotal col d ≤ second d

theorem coverage_of_budget (mom : Adjust.Moments) (ded : Adjust.Earned col)
    (high : High) (budget : ∀ d ∈ [inputH,inputI,inputJ,inputK,inputL,inputM,inputN,inputO],
      subtotal col d ≤ reserve d) : SignedCoverage := by
  have m := mean_grid mom
  choose L H p using fun steep => pieces steep mom ded m
  have r := local_rest m high
  refine signed_of_maxima
    (strong (u := 4263617445) checkedH (p _) r (budget _ (by simp)) ?_)
    (strong (u := 4223234401) checkedI (p _) r (budget _ (by simp)) ?_)
    (strong (u := 4131684711) checkedJ (p _) r (budget _ (by simp)) ?_)
    (strong (u := 3942284941) checkedK (p _) r (budget _ (by simp)) ?_)
    (strong (u := 3641327595) checkedL (p _) r (budget _ (by simp)) ?_)
    (strong (u := 3255222873) checkedM (p _) r (budget _ (by simp)) ?_)
    (strong (u := 2974491473) checkedN (p _) r (budget _ (by simp)) ?_)
    (strong (u := 2903251765) checkedO (p _) r (budget _ (by simp)) ?_)
  all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem coverage_of_column (mom : Adjust.Moments) (ded : Adjust.Earned col)
    (high : High) (budget : FitsColumn col) : SignedCoverage :=
  coverage_of_budget mom ded high fun d hd => (budget d hd).trans (le_max_left _ _)

theorem coverage_reduced (mom : Adjust.Moments) (ded : Adjust.Reduced) (high : High) :
    SignedCoverage :=
  coverage_of_budget mom ded.earned high fun _ _ => le_max_right _ _

theorem coverage_of_front (mom : Adjust.Moments) (ded : Adjust.Front) (high : High) : SignedCoverage :=
  coverage_of_column mom ded.earned high (fun _ _ => le_max_left _ _)

theorem coverage_through25 (mom : Adjust.Moments) (ded : Adjust.Through25) (high : High) :
    SignedCoverage :=
  coverage_of_column mom ded.earned high (fun _ _ => le_max_right _ _)

theorem coverage (mom : Adjust.Moments) (ded : Adjust.Deductions) (high : High) : SignedCoverage :=
  coverage_of_front mom ded.front high

end
end ShrincsGolfCandidate.J9.Stride91.Price.Grid.Pooled

namespace ShrincsGolfCandidate.J9
open ShrincsGolf S2769.Red S2795.Transfer Stride91.Price.Grid
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Local11 Pair54.Window

theorem geometric_of_cost
    (cost : ∀ i < 3, ∀ q ∈ Short.loads i,
      High.Cache.Pack.cost (owners i) q 1 ≤ Short.bound i q * 2^48) : Short.High :=
  fun i hi q h => (High.Cache.Pack.high_fit (cost i hi q h)).bound (PWK.owner_route hi) (.inl rfl)

section
variable (loss : Adjust.Deductions) (high : Short.High)
include loss high

theorem ideal_secure_j9_of_geometric :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed (Pooled.coverage High.Cache.Pack.all_moments loss high)

end

/-- The shared middle layers are checked once per load. At 43 and 52
the two wide routes use the U32 book via Short.wide_mean. -/
theorem geometric_high : Short.High := by
  intro i hi q h
  by_cases small : q ≤ 38
  · have lo : 29 ≤ q := by
      interval_cases i <;> simp [Short.loads] at h <;> omega
    exact High.Cache.Slice.grid_ceilings hi lo small
  have cases : (i = 1 ∧ q = 43) ∨ (i < 2 ∧ q = 52) := by
    interval_cases i <;> simp [Short.loads] at h <;> omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨lt,rfl⟩
  · exact High.Cache.Slice.ceiling43
  refine (High.Cache.Pack.high_fit ?_).bound (PWK.owner_route hi) (.inl rfl)
  interval_cases i
  exacts [High.Cache.Slice.narrowCost52,High.Cache.Slice.wideCost52]

theorem ideal_secure_j9_of_column {col : ℕ → ℕ} (loss : Adjust.Earned col)
    (budget : Pooled.FitsColumn col) : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed
    (Pooled.coverage_of_column High.Cache.Pack.all_moments loss geometric_high budget)

theorem signed_reduced (loss : Adjust.Reduced) : Stride91.SignedCoverage :=
  Pooled.coverage_reduced High.Cache.Pack.all_moments loss geometric_high

theorem ideal_secure_j9_of_reduced (loss : Adjust.Reduced) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed (signed_reduced loss)

theorem signed_through25 (loss : Adjust.Through25) : Stride91.SignedCoverage :=
  Pooled.coverage_through25 High.Cache.Pack.all_moments loss geometric_high

theorem ideal_secure_j9_of_through25 (loss : Adjust.Through25) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed (signed_through25 loss)

theorem signed_of_front (loss : Adjust.Front) : Stride91.SignedCoverage :=
  Pooled.coverage_of_front High.Cache.Pack.all_moments loss geometric_high

theorem ideal_secure_j9_of_front (loss : Adjust.Front) : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed (signed_of_front loss)

section
variable (loss : Adjust.Deductions)
include loss

theorem signed_of_losses : Stride91.SignedCoverage :=
  Pooled.coverage High.Cache.Pack.all_moments loss geometric_high

theorem ideal_secure_j9_of_losses : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed (signed_of_losses loss)

end
end ShrincsGolfCandidate.J9

/-! Condition on both sets of leaves before averaging the two heads.
The two paths see the same openings, but use disjoint sets of ranks
in each of the first two rounds. -/
namespace ShrincsGolfCandidate.J9.Adjust.Merge
open CodeW CodeW.Mean Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Pairs Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {q : ℕ} {r : Fin 15}

abbrev Leaves (q : ℕ) (r : Fin 15) := Branch r × (Fin q → Branch r)
abbrev Ranks (q : ℕ) (r : Fin 15) := Fin q → Slot r
abbrev Layout (q : ℕ) := (Fin q → Fin 16) × Leaves q 0 × Leaves q 1

def deal (d : Leaves q r) (u : Ranks q r) : Sample q r := (d.1,d.2,u)

def ownersAt (v : Fin q → Fin 16) (a : Fin 16) := initial (a,v)

def after (v : Fin q → Fin 16) (a : Fin 16) (d : Leaves q 0) :=
  branchStep d.1 (ownersAt v a) d.2

theorem separate (v : Fin q → Fin 16) (d : Leaves q 0) :
    Disjoint (layer (ownersAt v 0) 0) (layer (ownersAt v 2) 0) ∧
    Disjoint (layer (after v 0 d) 0) (layer (after v 2 d) 0) := by
  have bound (i : Fin q) (a : Fin 16) (h : ownersAt v a i ≤ 1) : v i = a := by
    change clsN 0 (v i).val a.val ≤ 1 at h
    unfold clsN at h
    change (if (v i).val = a.val then (0 : Fin 4) else
      if (v i).val % 32 = a.val % 32 then 1 else if (v i).val % 2 = a.val % 2 then 2 else 3) ≤ 1 at h
    apply Fin.ext
    split_ifs at h <;> omega
  have child (i : Fin q) (a : Fin 16) (h : after v a d i = 0) : v i = a := by
    apply bound
    unfold after branchStep nt at h
    split at h
    · generalize ownersAt v a i = k at *
      fin_cases k <;> simp at h ⊢
    · split at h <;> contradiction
  constructor
  · refine disjoint_left.mpr fun i h e => ?_
    have x := bound i 0 (le_trans (mem_filter.mp h).2.le (by decide))
    have y := bound i 2 (le_trans (mem_filter.mp e).2.le (by decide))
    exact (by decide : (0 : Fin 16) ≠ 2) (x.symm.trans y)
  · refine disjoint_left.mpr fun i h e => ?_
    exact (by decide : (0 : Fin 16) ≠ 2)
      ((child i 0 (mem_filter.mp h).2).symm.trans (child i 2 (mem_filter.mp e).2))

def rankValue (f : ℚ → ℚ) (s : Bool) (κ : State q) (d : Leaves q r) (u : Ranks q r) :=
  f (portion 16 s r κ (deal d u))

def meanRank (f : ℚ → ℚ) (s : Bool) (κ : State q) (d : Leaves q r) :=
  umean (Ranks q r) (rankValue f s κ d)

theorem rank_pair (f g : ℚ → ℚ) (s t : Bool) {κ η : State q}
    (dis : Disjoint (layer κ 0) (layer η 0)) (d : Leaves q r) :
    umean (Ranks q r) (fun u => rankValue f s κ d u * rankValue g t η d u) =
      meanRank f s κ d * meanRank g t η d := by
  have dep (h : ℚ → ℚ) (w : Bool) (kappa : State q) :
      P512S.Dep (layer kappa 0) (rankValue h w kappa d) := by
    intro x y he
    exact congrArg h (portion_dep 16 w kappa d.1 (v := d.2) (w := d.2)
      (fun _ _ => rfl) (fun i hi => he i (mem_filter.mpr ⟨mem_univ _,hi⟩)))
  let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
  let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
  exact P512S.indep (dep f s κ) (dep g t η) dis

def two (f : ℚ → ℚ) (s : Bool) (a : Fin 16) (z : Layout q) :=
  meanRank f s (ownersAt z.1 a) z.2.1 * meanRank f s (after z.1 a z.2.1) z.2.2

def joint (f : ℚ → ℚ) (s t : Bool) (z : Layout q) :=
  two f s 0 z * two f t 2 z

def heads (f : ℚ → ℚ) (s t : Bool) (z : Layout q) (u : Ranks q 0) (w : Ranks q 1) :=
  (rankValue f s (ownersAt z.1 0) z.2.1 u * rankValue f s (after z.1 0 z.2.1) z.2.2 w) *
  (rankValue f t (ownersAt z.1 2) z.2.1 u * rankValue f t (after z.1 2 z.2.1) z.2.2 w)

theorem independent (f : ℚ → ℚ) (s t : Bool) (z : Layout q) :
    umean (Ranks q 0 × Ranks q 1) (fun x => heads f s t z x.1 x.2) = joint f s t z := by
  have sep := separate z.1 z.2.1
  unfold heads joint two
  simp_rw [mul_mul_mul_comm (rankValue f s (ownersAt z.1 0) z.2.1 _)]
  rw [umean_prod]
  simp_rw [umean_mul_left]
  rw [umean_mul_right,rank_pair _ _ _ _ sep.1,rank_pair _ _ _ _ sep.2,mul_mul_mul_comm]


/-- The suffix population only uses leaf positions. The same test for
both moments discards exactly the zero products on retained leaves. -/
def position (z : Layout q) :=
  population (branchStep z.2.2.1 (after z.1 0 z.2.1) z.2.2.2)

def layoutOf (x : Early.Draw q) : Layout q :=
  (x.1, (x.2.1.1,x.2.1.2.1), (x.2.2.1,x.2.2.2.1))

def regroup (q : ℕ) : Layout q × (Ranks q 0 × Ranks q 1) ≃ Early.Draw q where
  toFun x := (x.1.1,deal x.1.2.1 x.2.1,deal x.1.2.2 x.2.2)
  invFun x := (layoutOf x,x.2.1.2.2,x.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def active (x : ℚ) : ℚ := if x = 0 then 0 else 1

theorem heads_active (s t : Bool) (z : Layout q) (u : Ranks q 0) (w : Ranks q 1) :
    heads active s t z u w = active (heads id s t z u w) := by
  have prod (x y : ℚ) : active (x*y) = active x * active y := by
    by_cases h : x = 0 <;> simp [active,h]
  simp only [heads,rankValue,id_eq,prod]

def select (keep : Layout q → Bool) (s t : Bool) (x : Early.Draw q) :=
  keep (layoutOf x) && decide (Early.product s t x ≠ 0)

def cell (keep : Layout q → Bool) (s t : Bool) (k a j : ℕ) (z : Layout q) : ℚ :=
  if keep z ∧ position z 0 = a then
    if k = 0 then joint active s t z * (Early.row q 0 j (position z) + (Clip.err:ℚ))
    else joint id s t z * Early.row q 2 j (position z)
  else 0

def estimate (keep : Layout q → Bool) (s t : Bool) (k a j : ℕ) :=
  umean (Layout q) (cell keep s t k a j)

theorem exact_mean (keep : Layout q → Bool) (s t : Bool) (k a j : ℕ) :
    Early.pooled (select keep s t) s t k a j = estimate keep s t k a j := by
  rw [Early.pooled,← umean_equiv (regroup q),umean_prod]
  apply umean_congr
  intro z
  have prod (x : Ranks q 0 × Ranks q 1) :
      Early.product s t (regroup q (z,x)) = heads id s t z x.1 x.2 := rfl
  have pos (x : Ranks q 0 × Ranks q 1) : Early.state (regroup q (z,x)) = position z := rfl
  have leaf (x : Ranks q 0 × Ranks q 1) : layoutOf (regroup q (z,x)) = z := rfl
  simp only [cell, Early.moment,select,prod,pos,leaf,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : keep z ∧ position z 0 = a
  · rw [if_pos h]
    split
    next hk =>
      rw [← independent,← umean_mul_right]
      apply umean_congr
      intro x
      simp only [heads_active,active,h.1,h.2,true_and,and_true]
      split_ifs <;> simp_all
    next hk =>
      rw [← independent,← umean_mul_right]
      apply umean_congr
      intro x
      simp only [h.1,h.2,true_and,and_true]
      split
      · rfl
      next h0 => rw [not_not.mp h0,zero_mul]
  · rw [if_neg h]
    conv_rhs => rw [← umean_const (Ranks q 0 × Ranks q 1) (0:ℚ)]
    apply umean_congr
    intro x
    apply if_neg
    exact fun e => h ⟨e.1.1,e.2⟩


open Classical in
theorem visitor (s : Bool) (hr : r.val < 2) (l x : Branch r) (w : Grid) :
    umean (Slot r) (fun a => if fitsOwner 16 s l w (x,a) then 1 else 0) =
      (ownerWeight 16 s l x w : ℚ) / 512 := by
  simp only [umean,(Poly.sizes hr).1,Nat.cast_ofNat,
    fits_prefix 16 s (show r.val < 14 by omega),
    ownerWeight,ranksBelow,card_filter]
  by_cases h : x.val ∈ forbidden 16 s l w <;> simp [h]

open Classical in
theorem visitors (s : Bool) (hr : r.val < 2) (κ : State q) (d : Leaves q r) (w : Grid) :
    umean (Ranks q r) (fun u =>
      if ∀ i, κ i = 0 → fitsOwner 16 s d.1 w (d.2 i,u i) then 1 else 0) =
      ∏ i ∈ layer κ 0, (ownerWeight 16 s d.1 (d.2 i) w : ℚ) / 512 := by
  let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
  let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
  let g (i : Fin q) (a : Slot r) : ℚ :=
    if κ i = 0 then if fitsOwner 16 s d.1 w (d.2 i,a) then 1 else 0 else 1
  have E (u : Ranks q r) :
      (if ∀ i, κ i = 0 → fitsOwner 16 s d.1 w (d.2 i,u i) then (1:ℚ) else 0) =
        ∏ i, g i (u i) := by
    have e (i : Fin q) : g i (u i) =
        if κ i = 0 → fitsOwner 16 s d.1 w (d.2 i,u i) then 1 else 0 := by
      by_cases h : κ i = 0 <;> simp [g,h]
    simp only [e,prod_ite_zero,prod_const_one,mem_univ,true_implies]
  have p : umean (Ranks q r) (fun u => ∏ i, g i (u i)) = ∏ i, umean (Slot r) (g i) := by
    unfold umean Ranks
    rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_fun, prod_const, card_univ]
    push_cast
    rfl
  simp only [E,p,layer,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : κ i = 0
  · simpa only [g,h,if_true] using visitor s hr d.1 (d.2 i) w
  · simp only [g,h,if_false,umean_const]

/- At fixed leaves, only the owners have a rank test. Full sibling sets
and the child population are read from the same leaves for both moments. -/
open Classical in
def viaCounts (f : ℚ → ℚ) (s : Bool) (κ : State q) (d : Leaves q r) :=
  invert (edge 16 s r) (roundL r.val) fun v w =>
    if ∀ j ∈ restricted (edge 16 s r) w (roundL r.val),
        ¬∀ x ∈ sibling d.1 j, ∃ i, κ i ≤ 1 ∧ (d.2 i).val = x then
      (∏ i ∈ layer κ 0, (ownerWeight 16 s d.1 (d.2 i) w : ℚ) / 512) *
        f (gated 16 s r (population κ 0) v (popAt (group κ) (branchStep d.1 κ d.2)))
    else 0

theorem meanRank_eq (hr : r.val < 2) (f : ℚ → ℚ) (s : Bool) (κ : State q) (d : Leaves q r) :
    meanRank f s κ d = viaCounts f s κ d := by
  classical
  let batch (u : Ranks q r) : Batch r q := fun i => (d.2 i,u i)
  let H := fun (u : Ranks q r) (v w : Grid) =>
    if ∀ j < roundL r.val, threshold 16 s κ d.1 (batch u) j ≤ w j then
      f (gated 16 s r (population κ 0) v (children κ d.1 (batch u))) else 0
  have e (u : Ranks q r) : invert (edge 16 s r) (roundL r.val) (H u) =
      rankValue f s κ d u := by
    unfold H
    rw [invert_at _ _ _ (fun j _ => threshold_le _ _ _ _ _ j)
      (fun v => f (gated 16 s r (population κ 0) v (children κ d.1 (batch u))))]
    change _ = f (portion 16 s r κ (bundle d.1 (batch u)))
    simp only [gated,share_restrict,portion_rank 16 s (show r.val < 14 by omega)]
  refine Eq.trans (umean_congr fun u => (e u).symm) ?_
  rw [invert_mean,viaCounts]
  apply congrArg (invert _ _)
  funext v w
  simp only [H,threshold_cdf,batch,covers,children]
  split
  next h =>
    rw [← visitors s hr κ d w,← umean_mul_right]
    apply umean_congr
    intro u
    rw [ite_and,if_pos h,ite_mul,one_mul,zero_mul]
  next h =>
    let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
    let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
    simp only [h,false_and,if_false,umean_const]


/-- Translate both paths by the same target leaf in each round. -/
def shiftLeaves (hr : r.val < 14) (l : Branch r) (q : ℕ) :
    Equiv.Perm (Fin q → Branch r) :=
  let t (v : Fin q → Branch r) := fun i =>
    (⟨(v i).val ^^^ l.val,by
      simp only [if_pos hr]
      exact Nat.xor_lt_two_pow (branch_lt hr (v i)) (branch_lt hr l)⟩ : Branch r)
  have e : Function.LeftInverse t t := by
    intro v
    funext i
    exact Fin.ext (by simp [t])
  ⟨t,t,e,e⟩

def zeroAt (hr : r.val < 14) (d : Leaves q r) : Leaves q r :=
  (origin r,shiftLeaves hr d.1 q d.2)

theorem shift_state (hr : r.val < 14) (κ : State q) (d : Leaves q r) :
    branchStep (zeroAt hr d).1 κ (zeroAt hr d).2 = branchStep d.1 κ d.2 := by
  funext i
  exact (next_zero r.val (κ i) d.1.val (d.2 i).val).symm

theorem shift_rank (hr : r.val < 14) (f : ℚ → ℚ) (s : Bool) (κ : State q) (d : Leaves q r) :
    meanRank f s κ (zeroAt hr d) = meanRank f s κ d := by
  apply umean_congr
  intro u
  let v : Batch r q := fun i => (d.2 i,u i)
  apply congrArg f
  change portion 16 s r κ (bundle (origin r) (translateBatch hr d.1 q v)) =
    portion 16 s r κ (bundle d.1 v)
  rw [portion_rank 16 s hr,portion_rank 16 s hr,translate_children,translate_threshold]

abbrev Relative (q : ℕ) := (Fin q → Fin 16) × (Fin q → Branch 0) × (Fin q → Branch 1)

def relative (z : Layout q) : Relative q :=
  (z.1,(zeroAt (by decide) z.2.1).2,(zeroAt (by decide) z.2.2).2)

def fixed (x : Relative q) : Layout q := (x.1,(origin 0,x.2.1),(origin 1,x.2.2))

theorem fixed_cell (keep : Relative q → Bool) (s t : Bool) (k a j : ℕ) (z : Layout q) :
    cell (keep ∘ relative) s t k a j z = cell (fun y => keep (y.1,y.2.1.2,y.2.2.2))
      s t k a j (fixed (relative z)) := by
  let d := zeroAt (r := 0) (by decide) z.2.1
  let e := zeroAt (r := 1) (by decide) z.2.2
  have E : fixed (relative z) = (z.1,d,e) := rfl
  rw [E]
  have A (i : Fin 16) : after z.1 i d = after z.1 i z.2.1 :=
    shift_state (by decide) _ _
  have P : position (z.1,d,e) = position z := by
    simp only [position,A]
    exact congrArg population (shift_state (by decide) _ _)
  have M (f : ℚ → ℚ) (b : Bool) (i : Fin 16) :
      two f b i (z.1,d,e) = two f b i z := by
    simp only [two,A]
    exact congrArg₂ (· * ·) (shift_rank (by decide) _ _ _ _) (shift_rank (by decide) _ _ _ _)
  simp only [cell,P,joint,M,Function.comp_apply]
  rfl

def normalized (q : ℕ) : Layout q ≃ (Branch 0 × Branch 1) × Relative q where
  toFun z := ((z.2.1.1,z.2.2.1),relative z)
  invFun x := (x.2.1,(x.1.1,(shiftLeaves (by decide) x.1.1 q).symm x.2.2.1),
    (x.1.2,(shiftLeaves (by decide) x.1.2 q).symm x.2.2.2))
  left_inv z := by simp [relative,zeroAt]
  right_inv x := by simp [relative,zeroAt]

theorem estimate_fixed (keep : Relative q → Bool) (s t : Bool) (k a j : ℕ) :
    estimate (keep ∘ relative) s t k a j =
      umean (Relative q) fun x =>
        cell (fun y => keep (y.1,y.2.1.2,y.2.2.2)) s t k a j (fixed x) := by
  let g (x : Relative q) :=
    cell (fun y => keep (y.1,y.2.1.2,y.2.2.2)) s t k a j (fixed x)
  refine (umean_congr fun z => fixed_cell keep s t k a j z).trans ?_
  change umean (Layout q) (fun z => g ((normalized q z).2)) = umean (Relative q) g
  rw [← umean_equiv (normalized q).symm]
  simp only [Equiv.apply_symm_apply,umean_prod,umean_const]

def contribution (keep : Layout q → Bool) (s t : Bool) (b : ℚ) :=
  ∑ a ∈ range 8, ∑ j ∈ range 79, max 0
    (estimate keep s t 2 a j - b^2 * estimate keep s t 0 a j)

theorem contribution_le (lo : 2 ≤ q) (hi : q ≤ 28) (keep : Layout q → Bool)
    (s t : Bool) (b : ℚ) :
    contribution keep s t b ≤ 2^196 * early q b s t := by
  simpa only [exact_mean,contribution] using Early.collected lo hi (select keep s t) s t b
end
end ShrincsGolfCandidate.J9.Adjust.Merge

namespace ShrincsGolfCandidate.J9.Adjust
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Pairs Pair54.Window Pair54.Local11
open CodeW (umean umean_prod umean_mono Pth)
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

/-- Monotonicity applies to the actual paired excess, so it is safe to
carry the merge and fork bounds from different loads. -/
theorem start_mono (z : Pth 16) (t : ℚ) :
    Monotone fun q => Pairs.start q z (Pairs.excess t) := by
  apply monotone_nat_of_le_succ
  intro q
  rw [Pairs.start_eq (.inl rfl),Pairs.start_eq (.inl rfl)]
  conv_lhs => rw [umean_prod]
  conv_rhs => rw [umean_prod]
  rw [← sampler (.inl rfl), ← sampler (.inl rfl), ← CodeW.umean_equiv
    (Fin.consEquiv (fun _ : Fin (q+1) => Pth 64 × Tape)), umean_prod]
  conv_lhs => rw [← CodeW.umean_const (Pth 64 × Tape) (umean _ _)]
  refine umean_mono fun a => umean_mono fun w => umean_mono fun p => ?_
  let hu : Lane.Route 16 := .inl rfl
  let H := (samples hu q w).1
  let G := (samples hu (q+1) (Fin.consEquiv (fun _ => Pth 64 × Tape) (a,w))).1
  have ext := extend_X H G (by intro i; simp [H,G,samples,Fin.consEquiv])
    (by intro r i; simp [H,G,samples,Fin.consEquiv])
  exact max_le_max le_rfl (sub_le_sub
    (mul_le_mul (ext p) (ext (p+z)) (nn H _) (nn G _)) le_rfl)

theorem front_at {m q : ℕ} (hm : m ≤ q) {t : ℚ} (ht : 0 ≤ t) :
    forks 16 q t + Pairs.front m t ≤ off (gain 16 q t) := by
  refine le_trans ?_ (Pairs.both_le (.inl rfl) q ht)
  exact add_le_add (sum_le_sum fun _ h => launch_le (.inl rfl) q (mem_erase.mp h).1 t)
    (((Pairs.front_le m t).trans (merges_le (.inl rfl) m t)).trans
      (sum_le_sum fun a _ => start_mono (Pairs.merge a) t hm))

def earlyNum (q : ℕ) :=
  ([6455309952, 17142925280, 42993931632, 102797264548,
    236531053362, 523458696635, 1121299212470, 2335084058642,
    4723144384382, 9314529170627, 17993901139210, 34008583903223] : List ℕ).getD (q-14) 0

def EarlyBounds : Prop :=
  ∀ q, 14 ≤ q → q ≤ 25 →
    Loss.units 176 (earlyNum q) ≤ Pairs.front q ((numT:ℚ)/denT 0)

def earlyCol := carry 26 fun q => Fork.Run.verified q + earlyNum (min q 25)

theorem EarlyBounds.earned (loss : EarlyBounds) : Earned earlyCol := by
  apply earned_of_prefix (by decide : 14 ≤ 26)
  intro q lo hi
  refine le_trans ?_ ((add_le_add (Fork.Run.credit26 q lo hi)
    (loss (min q 25) (by omega) (by omega))).trans
      (front_at (min_le_left q 25) (by positivity)))
  simp only [Loss.units,Nat.cast_add,add_div,le_refl]

def Merge.price {q : ℕ} (keep : Layout q → Bool) (b : ℚ) :=
  (∑ v : Bool × Bool, (multiplicity v : ℚ) * contribution keep v.1 v.2 b) / 16

theorem Merge.price_le {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (keep : Layout q → Bool)
    (b : ℚ) : price keep b ≤ 2^196 * Pairs.front q b := by
  unfold price Pairs.front
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum fun v _ => (mul_le_mul_of_nonneg_left
    (contribution_le lo hi keep v.1 v.2 b) (Nat.cast_nonneg (multiplicity v))).trans_eq
      (mul_left_comm _ _ _)

theorem Merge.sufficient (keep : ∀ q, Layout q → Bool)
    (low : ∀ q, 14 ≤ q → q ≤ 25 →
      2^20 * (earlyNum q : ℚ) ≤ price (keep q) ((numT:ℚ)/denT 0)) : EarlyBounds := by
  intro q lo hi
  have h := (low q lo hi).trans (price_le (by omega) (by omega) (keep q) _)
  unfold Loss.units
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

open Stride91.Price Stride91.Price.Grid
theorem early_budget :
    ∀ d ∈ [inputH,inputI,inputJ,inputK,inputL,inputM,inputN,inputO],
      Pooled.subtotal earlyCol d ≤ Pooled.reserve d := by
  intro d hd
  refine le_trans ?_ (le_max_right _ _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end
end ShrincsGolfCandidate.J9.Adjust

namespace ShrincsGolfCandidate.J9
open ShrincsGolf S2769.Red S2795.Transfer Stride91.Price.Grid

theorem signed_of_early (loss : Adjust.EarlyBounds) : Stride91.SignedCoverage :=
  Pooled.coverage_of_budget Pair54.Row.Live.High.Cache.Pack.all_moments loss.earned
    geometric_high Adjust.early_budget

theorem ideal_secure_j9_of_early (loss : Adjust.EarlyBounds) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed (signed_of_early loss)

end ShrincsGolfCandidate.J9

/- For each retained population, sum a prefix of suffix scores in one
operation. Modulo B-1 the packed digits have equal weight. The 197-bit
digit bound prevents wrap even when all 79 positions are retained. -/
namespace ShrincsGolfCandidate.J9.Adjust.Bands
open Pair54 Pair54.Row.Live Pair54.Row.Live.Pairs Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000

open Radix in
def read (n x : ℕ) := x % B^n % (B-1)

open Radix in
theorem read_eq {n x : ℕ} (hn : n ≤ 79) (hx : Small x) :
    read n x = ∑ j ∈ range n, get x j := by
  induction n generalizing x with
  | zero => simp [read,Nat.mod_one]
  | succ n ih =>
    have sm : Small (x/B) := fun j => by rw [get_tail]; exact hx _
    have bound : (∑ j ∈ range (n+1), get x j) < B-1 := by
      refine lt_of_le_of_lt (sum_le_sum (fun j _ => (hx j).le)) ?_
      rw [sum_const,card_range,smul_eq_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by decide)
    have e : x % B^(n+1) = get x 0 + B*(x/B % B^n) := by
      rw [pow_succ',split_num (x % (B * B^n)),Nat.mod_mul_right_div_self]
      simp only [Radix.get,pow_zero,Nat.div_one,Nat.mod_mul_right_mod]
    have one : B % (B-1) = 1 := by decide
    rw [read,e,Nat.add_mod,Nat.mul_mod,one,one_mul,
      show x / B % B^n % (B-1) = _ from ih (by omega) sm]
    rw [Nat.mod_eq_of_lt ((hx 0).trans (by decide : 2^197 < B-1))]
    simp_rw [get_tail]
    rw [Nat.add_mod_mod,add_comm,← sum_range_succ' (Radix.get x),Nat.mod_eq_of_lt bound]

def sumN (n : ℕ) (f : ℕ → ℕ) := ((List.range n).map f).sum

theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ range n, f i := by
  simpa only [sumN,List.toFinset_range] using (List.sum_toFinset f (List.nodup_range (n := n))).symm

def eval (q k : ℕ) (v : Flow.Rows) (ends : ℕ → ℕ) (w : Early.Table) :=
  sumN 8 fun a =>
    let n := min 79 (ends a)
    if n = 0 then 0 else
      sumN (7-a) fun b => sumN (q+1-a-b) fun h =>
        w a b h * (read n (Flow.atH v a b h) + if k = 0 then n * Clip.err else 0)

theorem read_coeff {q k a b h n : ℕ} (hb : b < 7-a) (hn : n ≤ 79) (hk : k = 0 ∨ k = 2) :
    read n (Flow.atH (Radix.mid q k 12) a b h) + (if k = 0 then n * Clip.err else 0) =
    ∑ j ∈ range n, Early.coeff q k a b h j := by
  have sm : Radix.GridOk 79 (Radix.mid q k 12) := Radix.iterate_ok (Radix.checked k).base _
  rw [read_eq hn (sm _ _ _).1]
  have ok : b < 7+1-a := by omega
  rcases hk with rfl|rfl <;>
    simp [Early.coeff,Early.row,Radix.lookup,Radix.state4,ok,sum_add_distrib]

theorem eval_eq {q k : ℕ} (hk : k = 0 ∨ k = 2) (ends : ℕ → ℕ) (w : Early.Table) :
    eval q k (Radix.mid q k 12) ends w =
    ∑ a ∈ range 8, ∑ j ∈ range (min 79 (ends a)), Early.dot q k a j w := by
  simp only [eval,sumN_eq]
  refine sum_congr rfl fun a _ => ?_
  split
  next hz => simp [hz]
  simp only [Early.dot]
  rw [sum_comm (s := range (min 79 (ends a)))]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm (s := range (min 79 (ends a)))]
  refine sum_congr rfl fun h _ => ?_
  rw [read_coeff (mem_range.mp hb) (min_le_left _ _) hk,mul_sum]

/-- The selected prefix is the same for the product and mass.
A zero endpoint requires no estimate for that population. -/
def Fits (q d : ℕ) (ends : ℕ → ℕ) (lo hi : Early.Table) : Prop :=
  ∀ a < 8, 0 < ends a → ∀ b < 7-a, ∀ h < q+1-a-b,
    (lo a b h : ℚ) ≤ d * Early.measure q 2 a b h ∧ d * Early.measure q 0 a b h ≤ hi a b h

variable {q d : ℕ} {ends : ℕ → ℕ} {lo hi : Early.Table}

theorem Fits.of_all (e : Early.Fits q d lo hi) : Fits q d ends lo hi :=
  fun a ha _ => e a ha

def Paid (q d : ℕ) (ends : ℕ → ℕ) (lo hi : Early.Table) (v w : Flow.Rows) :=
  d * denT 0 ^ 2 * (earlyNum q * 2^24) + eval q 0 w ends hi * numT ^ 2 ≤
    eval q 2 v ends lo * denT 0 ^ 2

theorem credit (l : 14 ≤ q) (u : q ≤ 25) (hd : 0 < d) (ok : Fits q d ends lo hi)
    (pay : Paid q d ends lo hi (Radix.mid q 2 12) (Radix.mid q 0 12)) :
    Loss.units 176 (earlyNum q) ≤ front q ((numT:ℚ)/denT 0) := by
  let D := d * (denT 0 : ℚ)^2
  have K : 0 < D := by
    unfold D
    have : 0 < denT 0 := by decide
    positivity
  let f (a j : ℕ) := (Early.dot q 2 a j lo * denT 0^2 - Early.dot q 0 a j hi * numT^2)
  have bound : d * denT 0^2 * (earlyNum q * 2^24) ≤
      ∑ a ∈ range 8, ∑ j ∈ range (min 79 (ends a)), f a j := by
    rw [Paid,eval_eq (by decide : 0 = 0 ∨ 0 = 2),eval_eq (by decide : 2 = 0 ∨ 2 = 2)] at pay
    apply Nat.le_of_add_le_add_right
    refine le_trans pay ?_
    simp only [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun j _ => ?_
    unfold f
    omega
  have er : ((∑ a ∈ range 8, ∑ j ∈ range (min 79 (ends a)), f a j : ℕ) : ℚ) ≤
      D * (16 * (2^196 * front q ((numT:ℚ)/denT 0))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Early.combined (by omega : 2 ≤ q) (by omega) (Early.selected q) _) K.le)
    simp only [Nat.cast_sum,mul_sum]
    refine sum_le_sum fun a ha => ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (range_mono (min_le_left 79 (ends a))) (fun _ _ _ => mul_nonneg K.le (le_max_left _ _)))
    apply sum_le_sum
    intro j hj
    have sel := ok a (mem_range.mp ha) (by have := mem_range.mp hj; omega)
    apply Early.one_credit numT (by decide : 0 < denT 0)
    · simp only [Early.total_eq,Early.dot,Nat.cast_sum,Nat.cast_mul,mul_sum,← mul_assoc]
      exact sum_le_sum fun b hb => sum_le_sum fun h hh =>
        mul_le_mul_of_nonneg_right (sel b (mem_range.mp hb) h (mem_range.mp hh)).1 (Nat.cast_nonneg _)
    · simp only [Early.total_eq,Early.dot,Nat.cast_sum,Nat.cast_mul,mul_sum,← mul_assoc]
      exact sum_le_sum fun b hb => sum_le_sum fun h hh =>
        mul_le_mul_of_nonneg_right (sel b (mem_range.mp hb) h (mem_range.mp hh)).2 (Nat.cast_nonneg _)
  have e := (Nat.cast_le.mpr bound).trans er
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e
  have step := (mul_le_mul_iff_right₀ K).mp e
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℚ) < 16 * 2^196)).mp
  rw [mul_assoc,mul_assoc,Loss.units]
  refine le_trans ?_ step
  exact le_of_eq (by ring)

/- Each row is indexed by the exact owner count a from 1 to 4, then
the group-only count b from 0 to 6-a. Entries within a row use the
low-only count h. Pack the proposed lower and upper weights together
at scale 2^48. The Checks proposition below is the remaining obligation. -/
def endpoints : List (List ℕ) := [
[0, 49, 45, 46, 47],
  [0, 49, 46, 47, 48],
  [0, 50, 46, 47, 48],
  [0, 50, 47, 47, 48],
  [0, 50, 47, 48, 48],
  [0, 51, 47, 48, 49],
  [0, 51, 48, 48, 49],
  [0, 51, 48, 48, 49],
  [0, 51, 48, 49, 49],
  [0, 52, 48, 49, 49],
  [0, 52, 49, 49, 50],
  [0, 52, 49, 49, 50]]

def weights : List (List ℕ) := [
[
  5164499872210610119546221855026884138526753386085493018237610561814726216400149151190032649934822830848278285477900219525,
  1803680740806060501778322475735603996501297341475881407809156154696814598717537094639442516921885251589001272831,
  279968098182593122020665775819408115372940598419395378898836980955382061320776985633165097069291388737,
  470490125897882446656502395142466176141716035530867922040223043934598321592202304841,
  26502706153092642950934073426800551517793129466085363957732701865466855754,
  822752284982147146952337898869101709053308486773110638052573191,
  2582249935804691826503292484339102190849392328833220968795955150874483537789950759775561668146076921785882823842591757375,
  601226919667995606219092351045155603191546752870715798865477991198023732334972973785148671910970974305266187603,
  139984049058703991027274037187244762250269486881541465562922251788761610413189742622711286540408593932,
  235245062933039601246562953485289514056949331912947634894373075218638500161011057165,
  12367929543128689045343845925119959461370144497907760642298060447405572110,
  2239744763786681909269293544333261704147878892656566717516719200173562044841128378728103190885352680541,
  651851518088094130736042660800310988339352255763988785385219744923703764109628530227053598003,
  83474054621858253581256014874209598058722902102534843013953405906537145815562912101,
  5300541238763776203560250773139045587291098917885033233518787124640088078,
  32592575970425095713652350275609155482721625547804128353479495131883029900551313508155589304,
  7588550441531719522216197583761415839058402952334065792471632847866993358556168290,
  8227522817926407909444297051815466775097918435114286368082034694],
[
  67138497601633739157271611524628969396315788256011519968235120219910028312702472303461072167566429576939006660109076493702,
  23447849393345809154369069492073226930251731756404207993981637495028413418381738731668420741729253946617673048062,
  3779569288342063014853272236454304903889593515987264558406613315444955684547601317991200247543007888720,
  358518334968940862787761379682392943724334010099551405286486407460863966783472910628986889291,
  22765651262755511021726245951113856834368380632074050304941514406312417854437065306,
  7404770535817689917627435844815690858647916267567993980673654798,
  33569248797510122132962022916723177099139325790867592863888683044213785413600371517468028744259090356351601828389999105390,
  11423311244957981676598306385502125058895949135744932558338795013751483362415509205606048214895121323878864994168,
  1819792620815012269443211086891211751860882333890873001230648536653891151188534190819172578210947015857,
  162962879654823169569090320861059772518492295027258975973854312203712880170679024405275804559,
  7588550450365954881897843366248784917472896598669235172164700094862493644502859805,
  1202453817498479736518792402937190102023275645919605562437564718708817199848183948509146727414293866338011524561,
  419952143590928601939581699500979821884580593812187966925014667957115893294081758368619367708165085089,
  65185151819433385030665381895658836671878618224071777269382401045267128523306008316219884102,
  44171176815686027229805029617709375608193985601061981646073341332101595162,
  260740606518878499045570339898032972639507913261030701362391786724253421792958889629975315397,
  68296953602747590296303077855013353787991744263361980611262296283492263971891380375,
  7067388295726013821694568753858026440178782510219000207678206416559538186],
[
  33272036812330508886468432897796262742677328687758085510110002044198752054429577375745298423200730878736119349264783184401923012252,
  12911249558778076286733399243621858298586004557127253162673089808270036316839670472667261812433666917677862524052898342190,
  2404907631637342307231646512526060619655414859965719665424649894710053953970403638890484932768403742214025201538,
  139984048993518827620124251233533023594998795324994545709073394015574163315627384828092515178986415787,
  166948108784336267904531412580366188460012766683618326914916946829322006311664419852,
  7067388294080509259871657059517478928024101863193489902822382283964350492,
  11090679014050250348848798358192797493756955532448846379476663689252587360923235965326720079686301456194138416984165596011973334727,
  5164499839744357161454237864469085180395263642931838522157005852809122285720985218411567155207989306207291738655583913234,
  1202453815678687127828218322271880214729923826074676397900185585415497099108179904430527874247048412514732025595,
  1271110456517727677938216791796265681612399389309390428468004525166690582063297040069500536283,
  83474054386867593098961373147329188549346406723285917297267472567879377957492031541,
  10220857391483602060078142082282014499807274969730753746586235518990225716700606765617986043502618940089875443594,
  3219633087609471705362088349570152036933717983877781929844983738555969802244812789609833040728234663270,
  456296061408037371706457350898590997618851577458013517633681870027533323635577543007666570123,
  37942752011538572313255757468747504661639908681049300153786790386102746853279137837,
  139984047657223217825961531191188980017757894603935138516181848129344806316236214120914267444601685264,
  32592575955247994496654815970784325299808056552237141195957029390817095544571603318531162335,
  7588550399127389737164335275151860769575450968188985943371209228261641596289613841],
[
  288357650600386137304112113855129412715747783507294098153178839293102216429775729985251978335031720900195684214237552546245133563843,
  111036745600657186242464875149412825916832685655617457979059820106484830936282942787445692274981802148259065961312416589453,
  19239260973027862825649096156751244451160913792288530508673026389466142280684375343204123055983496619385258462501,
  1959776662475201553301277230939699310597118328462836805807698369167317553293712556948192904026344402170,
  130370303335324753087365501445514337198295743557039743412506302499452138427712787456277415588,
  7588550399127389739221215975251483290064841376086429288817690909172910524856926259,
  144178825284699571025785873194589151895094406975618082119727939322032187541885625103129565873039979884888678339130314737608088837155,
  54227247855874097133895900769038548621871797969059653801213443818751809331575301358175194677482554297606636124216400758450,
  9619630485674027220389307814989878685533994788969080428592331083913297421279088131257053584297360246187034815747,
  979888331156119344278977772706049652082495680951946778708991961028180323219857869204449076782162119835,
  65185151660073826156039868131113404795633365416835204421188042760981925023571569951684886620,
  5164499807879330947070302966182308248843234141686498652611692606453196115310953029018177437007816661235548462222952182981,
  2404907621278522804291931253615041710970056751108218488520899533537217189708058176066646291694136314443654176617,
  279968095151483556793897680415857251397188423160326050221581514861065643096961213781223990410538779984,
  32592575826242637891707592922261028299903062312654306507335004932508012311516689240637571146,
  979888329493897982080749561116055270522085776012520335217425680311977183184942447705478390572149769887,
  293333181851865361727239137156923089915714770678010110056562886213143600374669841143584784701,
  37942751947932077676815578289373787684255387214494733161160534676297831617135509531],
[
  142902309470096397097200068380439343342055683247599927062990173872408123105557247975220905960416495693221347842058758942419085278615453269115,
  66544073252817031888802924806360680598555614277553507026698743828210040474022782629862342611750200220927425878803843414074480880654,
  12911249493845570507313844636005083334260887395634424102334138842892602002370525900987641344307720086463451637058990067419,
  1202453813438942329134887968749105160444827174959923076098708718587825102261767624126491584131039457396742434608,
  782221818312113228312208609306706894119941478683080247966895437165415908197919029294707772729,
  37942751958533160097984599290441720550027182291577642201014462891487985347155198041,
  47634103400693733466409170764622455789062910776102150660816789196138998148179304998138879078194516310531519254333925482928397873730894912757,
  33272036621244016592552736951034479012752558344427773084681779259019662335581072784485045140522336334173533006461903862315216686159,
  5164499807278104043780440963692391436794749074279308081414868941620374682323500510606678215650426550360968657281106259706,
  601226906649479140918091564899718275265098825501783926257453349186152616960948931538530941711214914900842909433,
  391110909125702413940385728940391474688151367400541315885227515633334817803016717251378675866,
  36151498497032640541278015043132413439055800660271190410878424333525245789489141095423773547071027218307700197210823931368,
  12625764990224693243477109006090766038021481853812035437786125851988506019754157864855032862136887550941894943986,
  1959776658890018229109397937977952879526579737083643031656910740109799018593481293429433415658649946033,
  195555454555262656026876580085351391131552230190899178778536792361010738227466565087855837301,
  601226905249638666692524870033506594544025852464112804186197362704423120522448811237112608810961869454186253369,
  139984047559445489504904526709516301690318421961179945941446177799990707221157394073286361813112062390,
  32592575773122785048344146998503811311519435164034988537403072153887081791794690261777514537],
[
  1000316161920947291090000433467769146699949266002964733338178969218846784445658619049440049848057017554780833318929928811156971393468692856089,
  399264438440103978002664758757137090856843645919722773438315078942395132998017495090028549320745476893774368226114642246781825477868,
  74885246898606172843591227255243550706017235488394389643806821632696226517202742216966359004569479449530588897318828201078,
  8417176662996137819569501357382025546323016224436767017224227239916277099758379122827144160120255482107144647945,
  699920235287599116196436438374687917229333884903753782115447588292301261905274832715086037732696461292,
  32592575795888436196254598086847198127322002899880519528658580718657906314640140725848899731,
  476341029581756470254113170684958870814163857769515039502211750572235259051726389349783579326166518797063758109942774219953061007860942462421,
  199632219198102866604691561489234352238912208935874875183514206605917241263524459971740396000826705998553564131623022143159700049262,
  36151498506652270970678455379258587853381164156914862659304895951752381196878053275725883217906834076133349377979289449657,
  4208588331008124768308900723704420173594853120339601735387400238767827304330578589588274868219338926765967480091,
  279968094401854312964853679590453863109153928733053514358616630171485674571805673841813794284327338229,
  22181357702737012485054411309915222380584372540024021616120005539820566096586702546197490832382415413689844016123892113751093491499,
  7746749687168693291091896820807325887160396534873185918294766898878121799189836346865801656781169176460762893431558514290,
  1202453810779245427493570841174873360108341170878013904199152708615059536462222210496940634848203615300621569383,
  139984047200927156455866915231384899291818065250477790518124652195268493921012625969246038746975371443,
  3006134519388975026809783037999844935121717862879905469641248788443544493412797691050378953288622467194827246918,
  979888328646491003328609748007710398991798807889217240112962214132087578465905812621359453690604552780,
  130370303001428535301370779833426868953232743456105413071940308825404222743204258013225222203],
[
  613760743362864077391136725678207099288278143246968906041231368126050073101189240385323765450139664254408449222453461983234573836519716600635974122937,
  238170514973874437361180754753064229290343144560129188352931290697001573870953972559357539132265866446247335735838595112690833907538104905184,
  55453394220691033218229076279501498392997354905813189453685546267150419675169122923667265192666060350915104681051552229569097323950,
  5164499795253565920169789699262107349678167017100124575198466236934804618493042527341742373070881188887304356790197696222,
  601226904269750338730477963540825501908783345636410321606355160097006979414912697080321320554682126024373442002,
  162962878729020018000888611653010199558144158904875532745605160457022619881086340224217579754,
  204586915137043496827339640255239565535220623405225017117255855246907773110513294824841247819439646266536004453669872228027149906685849616110506630850,
  95268206147037413997122268840191007718101132597763089208223149841883329004706727622085633275396825437409488216786960876810392962373165141684,
  22181357718230511824520637203820920714858979197609729075913315441145784351575897332366505553604348935799324853378717054136385615422,
  2582249897326169507810035703611517037600664979288027116526057287399373174078665788786128061168469159095101314965848856385,
  1539824516048718879073077834041762870555538545855724525994331484938535447864806838210113776362524967288,
  99816109517710562175976253724884988400900279775792671952122344380636552656467286110397240387532848058026597761073966027156494040135,
  41315998234568423733162472090693432642522113478310896259839386723336262337589623165177129242609622564790711024620299627547,
  7214722843957833622898257362857900053708177554040657033652445188007465718369662809427449552576999327513787961187,
  699920234798710478552374718464324913594826002012919658262763783754440995465312039724415627432826962184,
  2582249889510219751743345192630071558274090099946192737842920008354874551445310561354626124624838943671709911352571399797,
  601226904829686523851225522964309682150229669337950557902495119970810077685480684899500797129526554958078804739,
  139984046907593974604001555161448311788582361077140542596196349625251911494736844535387428393504931924],
[
  2864216798247621403533080684935594308733279377005703932114221806405020299114727422961356818668209089674388453333109064827424187488406614712961140096601,
  1238486675175766507793098954269255988060649434409383130675131849752125126213818833632417642979579553132177924544782957117086672086834510393063,
  255085613116670661354176074229924106298896877454271393821060266772905556385023610622918069230779818030051793769740231425502304360216,
  30986998683141040604004226467139638680019430890165413734484346211606694628436331877133637849246888765218145666350419164307,
  2404907616379081112105427680716862921618384112841655564871932466218618534201196820468184116970144012312842935335,
  139984047037964277506778936966802513099033338232209080516549418496580311071489247302761006621200613736,
  1227521485963582484178782749041916194552021738225905861637508359800882147846855767464195007051814455730706561001767843436948944937053449860485965963193,
  619243337521339185493197683589301962176927607393098014939475658716905019730438674650637935184994179319867081548893191331331164936734636921873,
  121997467155891327190600360205578724603038927490638037908921039302026043331721742746881716523128611645488105191365845359555301424137,
  15493499340067453025789508387713176012961314318322988618548067305168149485010705702647594005997603224479483258667252194564,
  1202453808119548532403361413074978890819261592089488392040861993420821004859407351907257403692108310180966892079,
  47634103034701330761837502271547271484201667622436381651289649198333940719173864401670080890432274617028234874395665444351441015730349358341,
  22181357705319262253116796758648032498690614018268913378094695099452997657331230927098371351797676043125225242444660198309369883938,
  5164499782627800922805910214564292812423114808148252076222761284174933086151970814413738491754847920851388956435681121518,
  601226903989782242894550315511349358172849399460935328286397696942809310253678482354124926449634201726733844858,
  7746749669131886141581827803263535574331082018464992386976109999545189026699255372742279559145414223304786519941649076164,
  3006134517149230272768281296580631562207903603206511849699292717547410586137807381796700380761410012114450449373,
  419952140787967074500744043394935852297521090777588489797582450050247826485538340634194512092618424435],
[
  1757388212245716354504574208677820400198119644444314748525274114615513247710006792446370857392981481856436636247720654260227256773231978265206773281618867814134,
  818347656880348060469214273866167877483849283712350176460713257365082534143410427792326462347207482352202672068275688205853858082100652896628364439551,
  190536411539908666671863353229797648042327065553857443320423889750601878015401006355939801179553469372453070519533881683421802023186024193114,
  22181357676914513498565724949190694889177936216211693370591646663031773994599520385882179136861055206255327007954121475760415456760,
  10822084259357500202345298323741118748418016537102324541190058915756159581261789039268052898097861048518616554951,
  699920234114266387756932159794748257171748742473350660484768472291547628407321865355799023991629742617,
  878694105815977807118963447010818389296637882407464369500695925717753637863280830429144753186590417731878659349375331575674966801083544325917483894358667977819,
  409173828368722876026366192808135131005105925982023091664750850415084102328729440360629165384879196320433050023063302492959682698639683555155967694043,
  47634103123426761330054061098344367081536190713191013753829623600778705165477502639083693197066475609910480670582045851285562047417723862301,
  11090678835875006865183685098832680051521649280667112267227579654646387407857758516285180337392690476472715933567355433764019183302,
  4809815227998704623127478276537347537610853630686861881906692905347717667063444196620581170745365143049390588712,
  285804617099140101636833548991062146469993809729344589146023774351231665624770473466181601779810614441824426798538611864256154044996125867472,
  110906788252877823357476091899402393822364155785500646036849463606896668966334123569731128488418634568828262510327646077675942456908,
  20657999110069488937373118396548632788095225702622834237554806227659206916630770684038462772826542930342488668252296779376,
  2404907613859368264802811769521077737309547185987880300744825764667857680794568907370501465759094893357966492176,
  28404748755753525826853039998304875781328440272380304400922373308665188842245582484612526492816305862236384517780109857944,
  2582249888307765940964099780520196462745841720808992799499303522959330088816083373935430138907932900810920864088827233500,
  1679808561163721178794432380512845412278626993956751998669961317264356322423862961596309731106801778842],
[
  7029552841822323425995618676273848055266575007857099152471339518552306993786716847496750674054960177345858118187523729803740347993634124288037716998526396759951,
  3477977537466318515030877032550425825948371568608717744881126399215394610422061453822016837142124708586719241843034125758777462924914423911341167703186,
  762145645549647331215284548002464049943816782783129104134785808800165409390435667779323032942411029208030701985206344806333558090635030977857,
  99816109414420566746475417185674843429859762268457309904407976486688807885002195799363782738832980923777471577417157007632152149922,
  7746749670935566851451413813764396538864883145391190742343362228276451638058534613839744138410478820491524109862645342171,
  601226903569830101291768841780332173216853975517357642250999030719325390037674404970624913451516295892624737035,
  3514776420399694417843365547931016806041450652977379583090838220127470358762962938095341247689421213726440048368072412550229414679351958882525055173794900174043,
  1636695312045868420894444061083394887594041289481805096109849297051618983711790066962579287022190530041234195113083285589408750512727998900517671490998,
  333438720089478719327550913315017308164851442801970929082462972046808876357289209240134408288426339229295607723498650705415476010303644843614,
  44362715312513028667569175514292863568298601669276657947535131231021252719609187527667704665540014256445601550716310139587843925114,
  2582249896123715678692880164467562885738600598914492413439588851469287145704707172592390816085521053700854048328204747890,
  204586913993825025946467195114409429020943294196174971403478410960642843840143214494218810661313441305316774911927681658869661857084131962409485745827,
  47634103034701330544928511617020093866868018872375628677101513441042464034348012359017259818770081562645630007167922336286602844622451060634,
  11090678851368506149337036056092153189655118918338981283167757653160870753352167769702672104505734772564261361946339978224162380830,
  8417176642978419070749510464513327254874175809858496901160335819316176615862048886568232692753870186359248454351,
  22181357638180765097593419379806760177269364054874341696655622863849630809232233644476479075617657062572360582214739585887211951452,
  7746749664322070906723904936843183196838754241598729896341683484087238290098820057776667771658017276971070028903829276160,
  1202453807139660201214649506629149145945757734906450679494984629423182035935050274042242518281746587986230902987],
[
  3773962451182364482120941332074462967167813784005168055057503334150573384608986564564484503849031095488549118922625779284464812174234561328945695195958125551885706363920,
  1757388213473237829798117647852783356384266279188889161999094699653769307311417057774208766763480710536996278855099582192826485721966727399148430179909192611115,
  409173828702161594197157474988281189167616395051214900709911968228491493377940914404317445993908921182715557594556306503128355845548900442777869770305,
  47634103001429294091530739073343115746630274113429654395720789782142181568120483682191901698148537385386575991511453792080236110509161006284,
  33569248527559242620066660973946718996951559509540467726162823012459651716468965337830185489726343668322085261887448360250,
  2404907611899591607966125838758438381040999210578140005492036843207747005957377272494491518733543799120016442447,
  12301717462806280100552628924401636823845366346328652023906237142961978664641776497584455065599087293107973099294599766768862221551219348524795921193030489826650,
  878694106429738544718101056404565387445994362216740944215033987836864715703087292004271161144873053476878315073983536427054008679515959311316207065235678516896,
  204586914279629643001244578102463102109463972302531641525447832412952909592108532279103311320251183809386214970654008378940486706038130023154929254348,
  177450861048636623620356811057026069634700980826684675584748776353889789209154841255380005275812719964938144929288937284187911300556,
  15493499323233099686918700763759800186623795044823489541061645382151153595986889371985963005437676141892780022931346228766,
  613760741981475076464157396013967597507719289593196225415949366474668995801931096255096941339712317138271608020335860892289480059724973322822230949757,
  285804617032596028198094528316173208690665496924645044106675961899349304927994394765325452998128077274737310133185091197779005097425237259397,
  66544072888719796427739405426580946094477348528151197487588630448823198657535961591303115321295597901485866132428354010323444833582,
  7746749660714709490484334079046873071950163945059010194552469543675328823548163146060452046209638117250550284322785526718,
  66544072886137546470891772742106190848526726068690318207703486884642859816313616190858781276889756191880945756429671508790774863403,
  28404748738919172527037781365454712466714785411418776706402843344367462450227555833979450655840464153338095167763199362890,
  4809815222259358698449459459023348319927595325606682636205661431204168233416154865531247639177736965785222119685],
[
  15095849783640799373147105354704163746635582009130215003737135272891111754401424082097965224742478757802607490364366159593246243686360680309607048487254826009874383406165,
  8786941044247867896602261437393527895302479632072245485030895208462006532885145713425492212337673938586731590595765015704670722066816885522378982753242955412935,
  2045869138509227179924665860262715270952497454655183070446933957605075644536508224035138614041103123627691519978572370075425381402283510718480580173657,
  285804616977142634155578738639928301285318824298012953500454203638188141351146326646402782054914137884255435696543706112746726991343039956463,
  22181357661421014065909329102749843035869125422055005906211444803893318372761815196015120875331481412730322462139894084006746990292,
  7214722834018966257910955093357124399672970782153110017653206099488149740964452898572320209785917676938282010101,
  7547924890063011480567737348325202429603701667492847515405625824204697952419035350907096893348931873347734732927309346253000540659437939308387452171745809995892395369944,
  4393470521510173192910655436673906883884653482207086715239313806340958892690364558685282465645903832376676684603043802717377726133605787897729486875205862250392,
  1022934569111711277303666402379050838469428481017931364310359259484162892949196433748282599336310219001418639065145981656051607647131785663787804345523,
  142902308471935298857546108915735363571902771860779370343494604876343402305124302241257497304871419034474707022233990453220200147432428611425,
  11090678828128257149757327384333711707646063723743462699540406190808007739991410069928205150896566153946487912724074628626410179614,
  2250456051121663223576494065869163464554894311110096187403940898728737865671939756532661007359978495549692920405626481728958240615855712787956362527789,
  204586913993825025569384113114322277817422898629796969260596122822223577424126842099706351740545712502405880125566190307426144416508432339380813051213,
  47634102835069111788390377114809080235309095019061930682399435290826980883169916899591204564859393975660407941742727785732639103358640201319,
  25822498854218768010152359135490869157517678434509388679695205557958605230633129942840410470057257801005187222859162256612,
  47634102835069111710922880605060743957109929532002737888023131675724346240720632377375178892710072850278570073826394951904850592463549437698,
  22181357630434015413430860733249576097096504133575239266303173210583386283810325651579812713056466327251245308899427889009360243804,
  2582249891313900446914606267306162407497731169315673532205437268824968554115571371470032143457847637639652048066415952201]]

def stop (q a : ℕ) := (endpoints.getD (q-14) []).getD a 0

/- A 32-bit lane contains two 11-bit mantissas and two 5-bit shifts.
Round the product down and the mass up, including the final unit. -/
def entry (q a b h : ℕ) :=
  let i := ([0,0,6,11,15] : List ℕ).getD a 0 + b
  ((weights.getD (q-14) []).getD i 0 >>> (32*h)) % 2^32

def lower (q a b h : ℕ) :=
  let x := entry q a b h % 2^16
  (x % 2048) <<< (x / 2048)

def upper (q a b h : ℕ) :=
  let x := entry q a b h / 2^16
  (x % 2048 + 1) <<< (x / 2048)

def Checks : Prop :=
  ∀ q, 14 ≤ q → q ≤ 25 → ∀ a, 1 ≤ a → a ≤ 4 → ∀ b < 7-a, ∀ h < q+1-a-b,
    (lower q a b h : ℤ) * Early.denominator q ≤ 2^48 * Early.numerator q 2 a b h ∧
    2^48 * Early.numerator q 0 a b h ≤ (upper q a b h : ℤ) * Early.denominator q

theorem fits (c : Checks) (l : 14 ≤ q) (u : q ≤ 25) :
    Fits q (2^48) (stop q) (lower q) (upper q) := by
  intro a ha sel b hb h hh
  have limits : 1 ≤ a ∧ a ≤ 4 := by
    by_contra e
    have r : a = 0 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
    rcases r with rfl|rfl|rfl|rfl <;> interval_cases q <;> revert sel <;> decide +kernel
  have bound := c q l u a limits.1 limits.2 b hb h hh
  have cast : (lower q a b h : ℚ) * Early.denominator q ≤ 2^48 * Early.numerator q 2 a b h ∧
      2^48 * (Early.numerator q 0 a b h : ℚ) ≤ (upper q a b h : ℚ) * Early.denominator q := by
    exact_mod_cast bound
  have pos : 0 < (Early.denominator q : ℚ) := by unfold Early.denominator; positivity
  rw [Early.numerator_eq,Early.numerator_eq,mul_left_comm _ (Early.denominator q : ℚ),
    mul_left_comm _ (Early.denominator q : ℚ)] at cast
  push_cast
  constructor
  · apply (mul_le_mul_iff_right₀ pos).mp
    rw [mul_comm (Early.denominator q : ℚ)]
    exact cast.1
  · apply (mul_le_mul_iff_right₀ pos).mp
    rw [mul_comm (Early.denominator q : ℚ) (upper q a b h : ℚ)]
    exact cast.2

open Lean in
local macro "savedMid " q:num k:num : term => do
  let v := (`Pair54.Stripe) ++ Name.mkSimple s!"Q{q.getNat}" ++ Name.mkSimple s!"Fine{k.getNat}"
  let name := fun i => mkIdent (v ++ Name.mkSimple i)
  let mut h ← `(Radix.first_mid (k := $k) (q := $q) $(name "initOK"))
  for i in [1:13] do
    h ← `(Radix.next_mid $h $(name s!"m{i}"))
  return h

def Charged (q : ℕ) :=
  Paid q (2^48) (stop q) (lower q) (upper q) (Radix.mid q 2 12) (Radix.mid q 0 12)


set_option maxHeartbeats 1500000

private theorem paid14 : Charged 14 := by
  rw [Charged,savedMid 14 2,savedMid 14 0]
  unfold Paid
  decide +kernel

private theorem paid15 : Charged 15 := by
  rw [Charged,savedMid 15 2,savedMid 15 0]
  unfold Paid
  decide +kernel

private theorem paid16 : Charged 16 := by
  rw [Charged,savedMid 16 2,savedMid 16 0]
  unfold Paid
  decide +kernel

private theorem paid17 : Charged 17 := by
  rw [Charged,savedMid 17 2,savedMid 17 0]
  unfold Paid
  decide +kernel

private theorem paid18 : Charged 18 := by
  rw [Charged,savedMid 18 2,savedMid 18 0]
  unfold Paid
  decide +kernel

private theorem paid19 : Charged 19 := by
  rw [Charged,savedMid 19 2,savedMid 19 0]
  unfold Paid
  decide +kernel

private theorem paid20 : Charged 20 := by
  rw [Charged,savedMid 20 2,savedMid 20 0]
  unfold Paid
  decide +kernel

private theorem paid21 : Charged 21 := by
  rw [Charged,savedMid 21 2,savedMid 21 0]
  unfold Paid
  decide +kernel

private theorem paid22 : Charged 22 := by
  rw [Charged,savedMid 22 2,savedMid 22 0]
  unfold Paid
  decide +kernel

private theorem paid23 : Charged 23 := by
  rw [Charged,savedMid 23 2,savedMid 23 0]
  unfold Paid
  decide +kernel

private theorem paid24 : Charged 24 := by
  rw [Charged,savedMid 24 2,savedMid 24 0]
  unfold Paid
  decide +kernel

private theorem paid25 : Charged 25 := by
  rw [Charged,savedMid 25 2,savedMid 25 0]
  unfold Paid
  decide +kernel

theorem charged (l : 14 ≤ q) (u : q ≤ 25) : Charged q := by
  interval_cases q
  exacts [paid14,paid15,paid16,paid17,paid18,paid19,paid20,paid21,paid22,paid23,paid24,paid25]

theorem early (c : Checks) : EarlyBounds :=
  fun _ l u => credit l u (by decide : 0 < 2^48) (fits c l u) (charged l u)

theorem bills (c : ∀ q, 14 ≤ q → q ≤ 25 → Early.Bill q) : EarlyBounds :=
  Early.paid_of_checks c

/- The book weights sum to 112. Use the smaller of the two product
counts and the larger of the two mass counts on each arm separately.
The sibling mask is still computed from one shared opening. -/
open Early

theorem price_nonneg {r : Fin 15} (hr : r.val < 2) (s : Bool) (k : ℕ)
    (κ : State q) (hit : ∃ i, κ i = 0) (z : Leaves q r) :
    0 ≤ priceZ s k r (full κ (origin r) z) (shape κ z) := by
  have hn : 0 ≤ average s k κ (origin r) z := by
    refine CodeW.umean_nonneg fun u => ?_
    unfold atLeaf testAt
    split
    · split <;> norm_num
    exact (portion_bounds _ _ _ _).1
  rw [shape_price s k hr _ hit,priceZ_eq] at hn
  have h := (le_div_iff₀ (by positivity : (0:ℚ) < 512 ^ (1+size (shape κ z)))).mp hn
  rw [zero_mul] at h
  exact_mod_cast h

def extreme (k : ℕ) (m : Finset ℕ) (n : Shape) :=
  if k = 0 then max (priceZ false k 1 m n) (priceZ true k 1 m n)
  else min (priceZ false k 1 m n) (priceZ true k 1 m n)

def pair (k : ℕ) (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :=
  let m := shared v z y
  priceZ false k 0 ∅ (shape (left v) z) * priceZ false k 0 ∅ (shape (right v) z) *
    (extreme k m (shape (child (left v) z) y) * extreme k m (shape (child (right v) z) y))

theorem pair_bounds (v : Start q) (z : Leaves q 0) (y : Leaves q 1)
    (act : Early.active v z) (s t : Bool) (k : ℕ) :
    if k = 0 then headZ s t k v z y ≤ pair k v z y else pair k v z y ≤ headZ s t k v z y := by
  have one (w : Bool) (n : Shape) : priceZ w k 0 ∅ n = priceZ false k 0 ∅ n := by
    cases w <;> rfl
  have first (u : Fin 16) (hit : ∃ i, initial (u,v) i = 0) :
      0 ≤ priceZ false k 0 ∅ (shape (initial (u,v)) z) := by
    have e := price_nonneg (by decide) false k _ hit z
    have eq := (shape_price false k (by decide) _ hit z).symm.trans (first_mask false k v u z hit)
    rw [priceZ_eq,priceZ_eq] at eq
    have h := (div_left_inj' (by positivity : (512:ℚ) ^ (1 + size (shape (initial (u,v)) z)) ≠ 0)).mp eq
    rwa [← Int.cast_inj.mp h]
  have f := mul_nonneg
    (first 0 (act.1.imp fun i e => ((child_hits v z i).1.mp e).1))
    (first 2 (act.2.imp fun i e => ((child_hits v z i).2.1.mp e).1))
  have L (w : Bool) := price_nonneg (by decide) w k _ act.1 y
  have R (w : Bool) := price_nonneg (by decide) w k _ act.2 y
  simp only [shared_eq] at R
  change ∀ w, 0 ≤ priceZ w k 1 (shared v z y) (shape (child (left v) z) y) at L
  have side (n : Shape) (w : Bool) :
      if k = 0 then priceZ w k 1 (shared v z y) n ≤ extreme k (shared v z y) n
      else extreme k (shared v z y) n ≤ priceZ w k 1 (shared v z y) n := by
    unfold extreme
    cases w <;> split <;> simp
  simp only [pair,headZ,one s,one t]
  split
  next hk =>
    have g (n : Shape) (w : Bool) := (if_pos hk ▸ side n w)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (g _ s) (g _ t) (R t) ((L s).trans (g _ s))) f
  next hk =>
    have g (n : Shape) (w : Bool) := (if_neg hk ▸ side n w)
    refine mul_le_mul_of_nonneg_left (mul_le_mul (g _ s) (g _ t) ?_ (L s)) f
    rw [extreme,if_neg hk]
    exact le_min (R false) (R true)

def uniformPair (k : ℕ) (x : Fin q → Visit) :=
  let v := columns q x
  if cut 7 6 v.1 v.2.1 v.2.2 then
    pair k v.1 v.2.1 v.2.2 * 512^(20 - slots v.1 v.2.1)
  else 0

def countPair (q k a b h : ℕ) : ℤ :=
  ∑ x : Fin q → Visit,
    if pop x 0 = a ∧ pop x 1 = b ∧ pop x 2 = h then uniformPair k x else 0

theorem count_bounds (q a b h : ℕ) :
    112 * countPair q 2 a b h ≤ numerator q 2 a b h ∧
    numerator q 0 a b h ≤ 112 * countPair q 0 a b h := by
  classical
  have sm : (112 : ℤ) = ∑ v : Bool × Bool, (multiplicity v : ℤ) := by decide
  have step (x : Fin q → Visit) (v : Bool × Bool) :
      uniformPair 2 x ≤ padded v.1 v.2 2 x ∧ padded v.1 v.2 0 x ≤ uniformPair 0 x := by
    simp only [uniformPair,padded]
    split
    next hc =>
      rw [cut,decide_eq_true_eq] at hc
      have l := pair_bounds _ _ (columns q x).2.2 hc.1 v.1 v.2 2
      have u := pair_bounds _ _ (columns q x).2.2 hc.1 v.1 v.2 0
      rw [if_neg (by decide : (2:ℕ) ≠ 0)] at l
      rw [if_pos rfl] at u
      exact ⟨mul_le_mul_of_nonneg_right l (by positivity),mul_le_mul_of_nonneg_right u (by positivity)⟩
    exact ⟨le_rfl,le_rfl⟩
  rw [sm,sum_mul,sum_mul,numerator,numerator]
  unfold countPair
  constructor
  · refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
    split
    · exact (step x v).1
    exact le_rfl
  · refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
    split
    · exact (step x v).2
    exact le_rfl

def Shared : Prop :=
  ∀ q, 14 ≤ q → q ≤ 25 → ∀ a, 1 ≤ a → a ≤ 4 → ∀ b < 7-a, ∀ h < q+1-a-b,
    (lower q a b h : ℤ) * denominator q ≤ 2^48 * (112 * countPair q 2 a b h) ∧
    2^48 * (112 * countPair q 0 a b h) ≤ (upper q a b h : ℤ) * denominator q

theorem Shared.checks (p : Shared) : Checks := by
  intro q l u a ha ua b hb h hh
  have E := p q l u a ha ua b hb h hh
  have C := count_bounds q a b h
  exact ⟨E.1.trans (mul_le_mul_of_nonneg_left C.1 (by positivity)),
    (mul_le_mul_of_nonneg_left C.2 (by positivity)).trans E.2⟩

end
end ShrincsGolfCandidate.J9.Adjust.Bands

namespace ShrincsGolfCandidate.J9
open ShrincsGolf S2769.Red S2795.Transfer

theorem signed_of_counts (c : Adjust.Bands.Checks) : Stride91.SignedCoverage :=
  signed_of_early (Adjust.Bands.early c)

theorem ideal_secure_j9_of_counts (c : Adjust.Bands.Checks) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed (signed_of_counts c)

theorem ideal_secure_j9_of_shared_counts (c : Adjust.Bands.Shared) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_counts c.checks

end ShrincsGolfCandidate.J9

/- Price the two initial owners independently before expanding the common
   second column. Only the two initial shapes are erased. In particular
   every occupancy in the second column survives this substitution. -/
namespace ShrincsGolfCandidate.J9.Adjust.Bands.First
open Pair54.Row.Live Pair54.Row.Live.Pairs.Early Pair54.Row.Live.Pairs.Early.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

abbrev C := Head.cap 16 false 0
def rates (w : Grid) (d : Fin 5) : ℤ :=
  Head.pay 16 false 0 (restricted C w 4) w d.val

def mon (w : Grid) (x : Shape) := ∏ d, rates w d ^ x d

theorem mon_add (w : Grid) (x y : Shape) : mon w (x+y) = mon w x * mon w y := by
  simp only [mon,Pi.add_apply,pow_add,prod_mul_distrib]

theorem mon_unit (w : Grid) (i : Fin 5) : mon w (unitAt i) = rates w i := by
  simp [mon,unitAt,pow_ite]

def clearFirst (p : Frame) : Frame := (0,p.2)

def action (w v : Grid) : Multiplicative Frame →* Series where
  toFun x := (mon w x.toAdd.1.1 * mon v x.toAdd.1.2) • point (clearFirst x.toAdd)
  map_one' := by
    change (mon w 0 * mon v 0) • point (clearFirst 0) = 1
    rw [show clearFirst 0 = 0 by rfl, blank]
    simp [mon]
  map_mul' x y := by
    have e (p r : Frame) : clearFirst (p+r) = clearFirst p + clearFirst r := by
      simp [clearFirst]
    simp only [show (x*y).toAdd = x.toAdd + y.toAdd by rfl,Prod.fst_add,Prod.snd_add,mon_add,e,point_add,
      smul_mul_assoc,mul_smul_comm,smul_smul]
    ring_nf

def plug (w v : Grid) : Series →ₐ[ℤ] Series :=
  AddMonoidAlgebra.lift ℤ Series Frame (action w v)

theorem plug_point (w v : Grid) (p : Frame) :
    plug w v (point p) = (mon w p.1.1 * mon v p.1.2) • point (clearFirst p) := by
  rw [plug,Collect.point,lift_single,one_smul]
  rfl

def delta (k : ℕ) := Poly.delta C 4 (fun v => mark k (Head.readAt 16 false 0 v))

def integrate (k : ℕ) (f : Grid → ℤ) := Poly.box C 4 fun w => delta k w * f w

theorem integrate_mon (k : ℕ) (x : Shape) :
    integrate k (fun w => mon w x) = priceZ false k 0 ∅ x := by
  simp only [integrate,delta,mon,rates,priceZ,block,disjoint_empty_right,if_true,C]

theorem box_add (n : ℕ) (f g : Grid → ℤ) :
    Poly.box C n (fun w => f w + g w) = Poly.box C n f + Poly.box C n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Poly.box,ih,sum_add_distrib]

theorem int_add (k : ℕ) (f g : Grid → ℤ) :
    integrate k (fun w => f w + g w) = integrate k f + integrate k g := by
  simp only [integrate,mul_add,box_add]

theorem int_mul (k : ℕ) (x : ℤ) (f : Grid → ℤ) :
    integrate k (fun w => x * f w) = x * integrate k f := by
  have e (n : ℕ) (g : Grid → ℤ) :
      Poly.box C n (fun w => x * g w) = x * Poly.box C n g := by
    induction n generalizing g with
    | zero => rfl
    | succ n ih => simp only [Poly.box,ih,mul_sum]
  simp only [integrate,mul_left_comm _ x,e]

theorem both (k : ℕ) (f : Frame → ℤ) (u : Series) :
    applyPrice (fun p => priceZ false k 0 ∅ p.1.1 * priceZ false k 0 ∅ p.1.2 *
      f (clearFirst p)) u =
    integrate k fun w => integrate k fun v => applyPrice f (plug w v u) := by
  induction u using AddMonoidAlgebra.induction_on with
  | of p =>
    change applyPrice _ (point p) = integrate k fun w => integrate k fun v =>
      applyPrice f (plug w v (point p))
    simp only [apply_point,plug_point,map_zsmul]
    simp only [zsmul_eq_mul]
    have e (w v : Grid) : mon w p.1.1 * mon v p.1.2 * f (clearFirst p) =
        f (clearFirst p) * (mon w p.1.1 * mon v p.1.2) := mul_comm _ _
    simp only [Int.cast_id,e,int_mul,integrate_mon]
    rw [show (fun w => mon w p.1.1 * priceZ false k 0 ∅ p.1.2) =
      fun w => priceZ false k 0 ∅ p.1.2 * mon w p.1.1 from funext fun _ => mul_comm _ _,
      int_mul,integrate_mon]
    ring
  | add x y hx hy => simp only [map_add,int_add,hx,hy]
  | smul r x hx =>
    simp only [map_zsmul]
    simp only [zsmul_eq_mul,int_mul,hx]

theorem plug_L (w v : Grid) (i : Fin 5) : plug w v (L i) = (rates w i : Series) := by
  rw [L,start,plug_point]
  simp only [mon_unit,show mon v 0 = 1 by simp [mon],mul_one,
    show clearFirst ((unitAt i,0),0,0,0) = 0 by rfl,blank,zsmul_eq_mul,mul_one]

theorem plug_R (w v : Grid) (i : Fin 5) : plug w v (R i) = (rates v i : Series) := by
  rw [R,start,plug_point]
  simp only [mon_unit,show mon w 0 = 1 by simp [mon],one_mul,
    show clearFirst ((0,unitAt i),0,0,0) = 0 by rfl,blank,zsmul_eq_mul,mul_one]

def hit (w : Grid) := rates w 4
def near (w : Grid) := 2 * rates w 0 + rates w 1
def away (w : Grid) := 6 * rates w 0 + 3 * rates w 1 + 2 * rates w 2 + rates w 3
def mix (w : Grid) (X : Series) :=
  (hit w : Series)*X + (near w : Series)*low + (away w : Series)*far

def term (n a b : ℕ) (w : Grid) : ℤ :=
  (Collect.weight n a b : ℤ) * (hit w ^ a * near w ^ b * away w ^ (n-a-b))

def coeff (k n a b : ℕ) := integrate k (term n a b)

def rest (n a b : ℕ) (X : Series) := X^a * low^b * far^(n-a-b)

theorem powers (w : Grid) (X : Series) (n : ℕ) :
    mix w X ^ n = ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      (term n a b w) • rest n a b X := by
  rw [mix,split_pow]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [term,rest,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_pow]
  ring

theorem int_sum (k n : ℕ) (f : ℕ → Grid → ℤ) :
    integrate k (fun w => ∑ i ∈ range n, f i w) = ∑ i ∈ range n, integrate k (f i) := by
  induction n with
  | zero => simp [integrate,Poly.box_zero]
  | succ n ih => simp only [sum_range_succ,int_add,ih]

/- Evaluate the polynomial in the hit and low counts at B^8 and B.
   Each signed coefficient is bounded before recovering it. The two
   signs in a forward difference cancel before exponentiation. -/

open Pair54.Flow (force)

def diff (k x y z l : ℕ) :=
  Head.dn (C 0) x fun i => Head.dn (C 1) y fun j =>
    Head.dn (C 2) z fun t => Head.dn (C 3) l fun u b =>
      if b then force (Pair54.Row.CDF.read (Pair54.Row.CDF.grid 16 false 0) i j t u) fun m =>
        if k = 0 then (if m = 0 then 0 else 512) else m
      else 0

theorem diff_eq (k : ℕ) (w : Grid) :
    Head.signed (diff k (w 0) (w 1) (w 2) (w 3)) = delta k w := by
  simp only [diff,Head.dn_eq]
  simp only [Head.signed,Radix.force_eq,Bool.false_eq_true,if_false,if_true,
    Nat.cast_zero,sub_zero]
  have E (m : ℕ) : ((if k = 0 then (if m = 0 then 0 else 512) else m : ℕ) : ℤ) = mark k m := by
    unfold mark
    split_ifs <;> rfl
  simp only [E]
  rfl

def factor (w : Grid) (j : ℕ) :=
  if j < 4 ∧ w j < C j then 0 else
    Head.readAt 16 false 0 (fun i => if i < j then w i else C i)

theorem factor_eq (w : Grid) (d : Fin 5) : (factor w d.val : ℤ) = rates w d := by
  simp only [factor,rates,Head.pay,restricted,mem_filter,mem_range,C]

abbrev B : ℤ := 2^144

def linear (w : Grid) :=
  let g := factor w
  Nat.add (Nat.shiftLeft (g 4) 1152)
    (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 2 (g 0)) (g 1)) 144)
      (Nat.add (Nat.add (Nat.add (Nat.mul 6 (g 0)) (Nat.mul 3 (g 1))) (Nat.mul 2 (g 2))) (g 3)))

theorem linear_eq (w : Grid) :
    (linear w : ℤ) = hit w * B^8 + near w * B + away w := by
  simp only [linear,Head.shl,Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_ofNat,hit,near,away,← factor_eq,add_assoc]
  rw [show B^8 = (2:ℤ)^1152 from (pow_mul _ 144 8).symm]
  rfl

def chunk (k n x y z l : ℕ) : ℤ :=
  let f := diff k x y z l
  if Nat.beq (f true) (f false) then 0
  else Head.signed f * ↑(Nat.pow (linear (Head.quad x y z l)) n)

def fast (k n : ℕ) :=
  Head.loop (C 3+1) fun l => Head.loop (C 2+1) fun z =>
    Head.loop (C 1+1) fun y => Head.loop (C 0+1) fun x => chunk k n x y z l

theorem chunk_eq (k n : ℕ) (w : Grid) :
    chunk k n (w 0) (w 1) (w 2) (w 3) = delta k w * (linear w : ℤ)^n := by
  rw [chunk,← diff_eq]
  split
  next h => rw [Nat.beq_eq] at h; rw [Head.signed,h,sub_self,zero_mul]
  · have e : linear (Head.quad (w 0) (w 1) (w 2) (w 3)) = linear w := by
      simp only [linear,factor,Head.readAt]; rfl
    rw [e,Nat.pow_eq,Nat.cast_pow]

theorem fast_eq (k n : ℕ) : fast k n = integrate k (fun w => (linear w : ℤ)^n) := by
  unfold fast integrate
  simp only [← chunk_eq,Head.loop_eq,Poly.box]
  rfl

theorem read_bound (w : Grid) : Head.readAt 16 false 0 w ≤ 512 := by
  let T := Pair54.Row.CDF.grid 16 false 0
  have E : T.all (fun r => r.all (fun s => s.all (fun t => t.all (· ≤ 512)))) = true := by
    unfold T
    decide +kernel
  have get {α : Type} {P : α → Bool} (xs : List α) (h : xs.all P = true) (d : α) (e : P d)
      (i : ℕ) : P (xs.getD i d) := by
    by_cases hi : i < xs.length
    · simpa [List.getD,hi] using List.all_eq_true.mp h (xs.get ⟨i,hi⟩) (List.getElem_mem hi)
    · simp [List.getD,hi,e]
  exact of_decide_eq_true (get _ (get _ (get _ (get _ E [] rfl (w 0)) [] rfl
    (w 1)) [] rfl (w 2)) 0 rfl (w 3))

theorem rate_bound (w : Grid) (d : Fin 5) : 0 ≤ rates w d ∧ rates w d ≤ 512 := by
  rw [← factor_eq]
  unfold factor
  split
  · norm_num
  · exact ⟨by positivity,by exact_mod_cast read_bound _⟩

theorem delta_bound (k : ℕ) (w : Grid) : |delta k w| ≤ 8192 := by
  have E (n : ℕ) (f : Grid → ℤ) (m : ℤ) (h : ∀ u, |f u| ≤ m) :
      |Poly.delta C n f w| ≤ 2^n*m := by
    induction n generalizing f m with
    | zero => simpa [Poly.delta] using h 0
    | succ n ih =>
      rw [Poly.delta,pow_succ,mul_assoc]
      apply ih
      intro u
      split
      · exact (h _).trans (by have := (abs_nonneg _).trans (h u); omega)
      · rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add (h _) (h _))
  apply E 4 _ 512
  intro u
  unfold mark
  split_ifs <;> norm_num
  exact read_bound u

theorem box_bound (n : ℕ) (f : Grid → ℤ) (m : ℤ) (hm : 0 ≤ m) (h : ∀ w, |f w| ≤ m) :
    |Poly.box C n f| ≤ 10^n * m := by
  induction n generalizing f with
  | zero => simpa [Poly.box] using h 0
  | succ n ih =>
    rw [Poly.box,pow_succ',mul_assoc]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e : C n + 1 ≤ 10 := by
      unfold C Head.cap Pair54.Row.CDF.size
      generalize Fin.ofNat 4 n = i
      fin_cases i <;> decide
    refine (sum_le_sum (fun i _ => ih _ (fun u => h _))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by positivity)

/- Row n lists pairs (a,b) in lexicographic order, a+b ≤ n. The
   finite differences certify these integers before either arm uses them. -/
def table (k : ℕ) : List (List ℕ) :=
  if k = 0 then
  [[0],
   [262144, 0, 262144],
   [3087007744, 805306368, 0, 3221225472, 805306368, 134217728],
   [27281632264192, 14224931684352, 1855425871872, 0, 29686813949952, 14843406974976, 1855425871872, 2473901162496, 618475290624, 68719476736],
   [214448747881431040, 167618348631195648, 43698990134329344, 3799912185593856, 0, 243194379878006784, 182395784908505088, 45598946227126272, 3799912185593856, 30399297484750848, 15199648742375424, 1899956092796928, 1688849860263936, 422212465065984, 35184372088832],
   [1581321915560838037504, 1646966383729390387200, 643654458743791288320, 111869414743883120640, 7295831396340203520, 0, 1867732837463092101120, 1867732837463092101120, 700399814048659537920, 116733302341443256320, 7295831396340203520, 311288806243848683520, 233466604682886512640, 58366651170721628160, 4863887597560135680, 25940733853654056960, 12970366926827028480, 1621295865853378560, 1080863910568919040, 270215977642229760, 18014398509481984],
   [11201075139113287401078784, 14573462773808683353636864, 7589221096225030904217600, 1977306497260926837719040, 257747131569906709954560, 13447676429734263128064, 0, 13770420664047885443137536, 17213025830059856803921920, 8606512915029928401960960, 2151628228757482100490240, 268953528594685262561280, 13447676429734263128064, 2868837638343309467320320, 2868837638343309467320320, 1075814114378741050245120, 179302352396456841707520, 11206397024778552606720, 318759737593701051924480, 239069803195275788943360, 59767450798818947235840, 4980620899901578936320, 19922483599606315745280, 9961241799803157872640, 1245155224975394734080, 664082786653543858176, 166020696663385964544, 9223372036854775808],
   [77185365943471069336648548352, 120433959895746066136399085568, 78346935871995481709151780864, 27199768408870510760715878400, 5314999864637371339788779520, 554259431727927389086285824, 24098236162083799525490688, 0, 98706375319895242856409858048, 148059562979842864284614787072, 92537226862401790177884241920, 30845742287467263392628080640, 5783576678900111886117765120, 578357667890011188611776512, 24098236162083799525490688, 24676593829973810714102464512, 30845742287467263392628080640, 15422871143733631696314040320, 3855717785933407924078510080, 481964723241675990509813760, 24098236162083799525490688, 3427304698607473710292008960, 3427304698607473710292008960, 1285239261977802641359503360, 214206543662967106893250560, 13387908978935444180828160, 285608724883956142524334080, 214206543662967106893250560, 53551635915741776723312640, 4462636326311814726942720, 14280436244197807126216704, 7140218122098903563108352, 892527265262362945388544, 396678784561050197950464, 99169696140262549487616, 4722366482869645213696]]
  else
  [[0],
   [45307, 0, 3070],
   [1148987705, 270810346, 0, 432695408, 68421370, 18220568],
   [14749450972033, 7087866401781, 816217189233, 0, 8195601402498, 3252566793132, 272898771261, 768482599866, 167753682087, 19681140112],
   [140870805887946533, 103163160563161748, 24524818792264998, 1869260304652676, 0, 95085742603785088, 60805845661345656, 11999477988663480, 679780252242356, 13633547871107880, 6148924342739664, 659181486658890, 767214325963192, 179970944194124, 14474215952180],
   [1168115519525184094177, 1156093994544673602075, 421640766195109535870, 66683578088227656990, 3811983420414558895, 0, 899369108888065360310, 798686456856141900360, 254490338950740493260, 33536750175821025720, 1442329012249826995, 170544502657014956780, 117828395045215494840, 26317107275779295520, 1873192250922796130, 14802039387864243280, 6979548899933967120, 801741046867781450, 603309360791547010, 145320517225578205, 9156619512102040],
   [8942777434700265892696925, 11180236375860529513645758, 5523571846101635679168135, 1341900811833499945786900, 159168016381672173873735, 7286286969628933882998, 0, 7631173579121600347072464, 8701426444565527175602140, 3857544623081030568471000, 819627774835630288833480, 81237120415446495068460, 2818543856845803190590, 1783885073735628535128300, 1670103293964461643450000, 574589611783130873159520, 85417497231725386084800, 4565545834550123855505, 207589627968339295238840, 148002257343566889799680, 34577059085370946038240, 2632736922191875038940, 13041065298402330866640, 6273472669813240037520, 741982526694417795285, 420945873215290106964, 102669948989949248850, 5379230976501554948],
   [65072140984570812580564051993, 98401363267506772481835250809, 61462402677669572752246539711, 20234956004578540759569142065, 3686638295656258784418595585, 349941132580771962373853367, 13361087863554021735273437, 0, 60559312831087399024449035002, 84441647917687406352636008484, 48104223734714358973332836370, 14216249921862815618312046120, 2267280633142832606970464010, 180175064778451754790684444, 5237913080133152994180809, 16755323882653681499771839662, 19853630269252801263639070380, 9276610856439296204508745680, 2126013033210657462072799920, 237103635935527329872799840, 10155346693164689686400409, 2433702613594428207153550400, 2332129082627229267190564560, 828069786220623160241375880, 128663683030313909035397280, 7340536092667160459411755, 205754055328071469954408030, 148985570905887479981754600, 35552977012216481512002420, 2788262201059041261269995, 10202011247063344700837496, 4960715341813959691636344, 595787175480693807354597, 273949603098606507942254, 67276319392236713122343, 3031529273745532714312]]

def entry (k n a b : ℕ) : ℤ :=
  ((table k).getD n []).getD (a*(2*n+3-a)/2+b) 0

def encoded (k n : ℕ) :=
  Head.loop (n+1) fun a => (B^8)^a *
    Head.loop (n-a+1) fun b => B^b * entry k n a b


theorem coeff_bound {n a b : ℕ} (k : ℕ) (hn : n ≤ 7) (hab : a+b ≤ n) :
    |coeff k n a b| ≤ 2^140 := by
  have E (w : Grid) : |term n a b w| ≤ 2^14 * (8192:ℤ)^7 := by
    have hw : (Collect.weight n a b : ℤ) ≤ 2^14 := by
      have t := Nat.mul_le_mul (Nat.choose_le_two_pow n a) (Nat.choose_le_two_pow (n-a) b)
      rw [← pow_add] at t
      exact_mod_cast t.trans (Nat.pow_le_pow_right (by decide) (by omega : n+(n-a) ≤ 14))
    have combo (r : Fin 5 → ℤ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 512) :
        |r 4| ≤ 8192 ∧ |2*r 0 + r 1| ≤ 8192 ∧ |6*r 0 + 3*r 1 + 2*r 2 + r 3| ≤ 8192 := by
      have h0 := hr 0
      have h1 := hr 1
      have h2 := hr 2
      have h3 := hr 3
      have h4 := hr 4
      simp only [abs_le]
      omega
    obtain ⟨hx,hy,hz⟩ := combo (rates w) (rate_bound w)
    change |hit w| ≤ 8192 at hx
    change |near w| ≤ 8192 at hy
    change |away w| ≤ 8192 at hz
    rw [term,abs_mul,Int.abs_natCast,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
    refine mul_le_mul hw ?_ (mul_nonneg (mul_nonneg
      (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _))
      (pow_nonneg (abs_nonneg _) _)) (by decide)
    have t := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx a)
      (pow_le_pow_left₀ (abs_nonneg _) hy b) (pow_nonneg (abs_nonneg _) _) (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) hz (n-a-b)) (pow_nonneg (abs_nonneg _) _) (by positivity)
    rw [← pow_add,← pow_add] at t
    exact t.trans (pow_le_pow_right₀ (by decide) (by omega))
  unfold coeff integrate
  refine (box_bound 4 (fun w => delta k w * term n a b w) (8192*(2^14*8192^7)) (by norm_num) ?_).trans (by decide)
  intro w
  rw [abs_mul]
  exact mul_le_mul (delta_bound k w) (E w) (abs_nonneg _) (by decide)

theorem fast_sum (k n : ℕ) :
    fast k n = ∑ a ∈ range (n+1), (B^8)^a *
      ∑ b ∈ range (n-a+1), B^b * coeff k n a b := by
  have E (w : Grid) : (linear w : ℤ)^n =
      ∑ a ∈ range (n+1), (B^8)^a * ∑ b ∈ range (n-a+1), B^b * term n a b w := by
    rw [linear_eq,split_pow]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [term,mul_pow]
    ring
  rw [fast_eq]
  simp only [E,int_sum,int_mul,coeff]

theorem unique {D : ℤ} (hD : 0 < D) (n : ℕ) (f : ℕ → ℤ)
    (room : ∀ i < n, |f i| < D) (eq : ∑ i ∈ range n, D^i * f i = 0) :
    ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',pow_zero,one_mul] at eq
    simp only [pow_succ',mul_assoc,← mul_sum] at eq
    have hd : D ∣ f 0 := by
      refine ⟨-(∑ i ∈ range n, D^i*f (i+1)), ?_⟩
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq)
    have h0 : f 0 = 0 := by
      have t := room 0 (by omega)
      rcases le_total 0 (f 0) with p|p
      · exact Int.eq_zero_of_dvd_of_nonneg_of_lt p (by rwa [abs_of_nonneg p] at t) hd
      · exact neg_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (neg_nonneg.mpr p)
          (by rwa [abs_of_nonpos p] at t) (dvd_neg.mpr hd))
    rw [h0,add_zero] at eq
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (fun i => f (i+1)) (fun j hj => room _ (by omega))
        ((mul_eq_zero.mp eq).resolve_left hD.ne') _ (by omega)

theorem row_room (n : ℕ) (f : ℕ → ℤ) (room : ∀ i < n, |f i| < B) :
    |∑ i ∈ range n, B^i * f i| < B^n := by
  have pos : 0 < B := by decide
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_of_pos (pow_pos pos _)]
    have t := ih fun i hi => room i (by omega)
    have e : |f n| ≤ B-1 := by have := room n (by omega); omega
    refine (add_lt_add_of_lt_of_le t (mul_le_mul_of_nonneg_left e (pow_pos pos _).le)).trans_le ?_
    rw [mul_sub,mul_one,add_sub_cancel]

theorem table_small (k n a b : ℕ) : |entry k n a b| ≤ 2^140 := by
  have h : (table k).all (fun r => r.all (· ≤ 2^140)) = true := by
    unfold table
    split <;> decide +kernel
  have get {α : Type} {P : α → Bool} (xs : List α) (h : xs.all P = true) (d : α) (e : P d)
      (i : ℕ) : P (xs.getD i d) := by
    by_cases hi : i < xs.length
    · simpa [List.getD,hi] using List.all_eq_true.mp h (xs.get ⟨i,hi⟩) (List.getElem_mem hi)
    · simp [List.getD,hi,e]
  unfold entry
  rw [Int.abs_natCast]
  exact_mod_cast of_decide_eq_true (get _ (get _ h [] rfl n) 0 rfl (a*(2*n+3-a)/2+b))

theorem recover {k n : ℕ} (hn : n ≤ 7) (e : fast k n = encoded k n) :
    ∀ a ≤ n, ∀ b ≤ n-a, coeff k n a b = entry k n a b := by
  let f (a b : ℕ) := coeff k n a b - entry k n a b
  have h (a : ℕ) (ha : a < n+1) (b : ℕ) (hb : b < n-a+1) : |f a b| < B :=
    (abs_sub _ _).trans_lt ((add_le_add (coeff_bound k hn (by omega : a+b ≤ n))
      (table_small k n a b)).trans_lt (by decide))
  have g : ∑ a ∈ range (n+1), (B^8)^a * (∑ b ∈ range (n-a+1), B^b*f a b) = 0 := by
    simp only [f,mul_sub,sum_sub_distrib]
    simpa only [fast_sum,encoded,Head.loop_eq,sub_eq_zero] using sub_eq_zero.mpr e
  intro a ha b hb
  have t := unique (by decide : 0 < B^8) _ _ (fun x hx =>
    (row_room _ _ (h x hx)).trans_le (pow_le_pow_right₀ (by decide) (by omega))) g a (by omega)
  exact sub_eq_zero.mp (unique (by decide : 0 < B) _ _ (h a (by omega)) t b (by omega))

/- Four owner counts share the same finite differences in each check. -/
private theorem block0_0 :
    fast 0 0 = encoded 0 0 ∧
    fast 0 1 = encoded 0 1 ∧
    fast 0 2 = encoded 0 2 ∧
    fast 0 3 = encoded 0 3 := by decide +kernel

private theorem block0_4 :
    fast 0 4 = encoded 0 4 ∧
    fast 0 5 = encoded 0 5 ∧
    fast 0 6 = encoded 0 6 ∧
    fast 0 7 = encoded 0 7 := by decide +kernel

private theorem block2_0 :
    fast 2 0 = encoded 2 0 ∧
    fast 2 1 = encoded 2 1 ∧
    fast 2 2 = encoded 2 2 ∧
    fast 2 3 = encoded 2 3 := by decide +kernel

private theorem block2_4 :
    fast 2 4 = encoded 2 4 ∧
    fast 2 5 = encoded 2 5 ∧
    fast 2 6 = encoded 2 6 ∧
    fast 2 7 = encoded 2 7 := by decide +kernel

theorem coeff_eq {k n : ℕ} (hk : k = 0 ∨ k = 2) (hn : n ≤ 7) :
    ∀ a ≤ n, ∀ b ≤ n-a, coeff k n a b = entry k n a b := by
  apply recover hn
  rcases hk with rfl|rfl
  · interval_cases n
    exacts [block0_0.1, block0_0.2.1, block0_0.2.2.1, block0_0.2.2.2,
      block0_4.1, block0_4.2.1, block0_4.2.2.1, block0_4.2.2.2]
  · interval_cases n
    exacts [block2_0.1, block2_0.2.1, block2_0.2.2.1, block2_0.2.2.2,
      block2_4.1, block2_4.2.1, block2_4.2.2.1, block2_4.2.2.2]

theorem integrate_power (k n : ℕ) (X : Series) (F : Series →+ ℤ) :
    (integrate k fun w => F (mix w X ^ n)) =
      ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), coeff k n a b * F (rest n a b X) := by
  simp only [powers,map_sum,map_zsmul]
  simp only [int_sum,zsmul_eq_mul,Int.cast_id]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [mul_comm _ (F _),int_mul,coeff]

def armSum (k n : ℕ) (X : Series) :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), coeff k n a b • rest n a b X

theorem armSum_eq (k n : ℕ) (X : Series) (F : Series →+ ℤ) :
    (integrate k fun w => F (mix w X ^ n)) = F (armSum k n X) := by
  rw [integrate_power]
  simp only [armSum,map_sum,map_zsmul]
  simp only [zsmul_eq_mul,Int.cast_id]

theorem keep (w v : Grid) (p : Frame) (h : p.1 = 0) : plug w v (Collect.point p) = Collect.point p := by
  rw [plug_point,show clearFirst p = p by simp [clearFirst,← h]]
  simp [h,mon]

def outside (r s t : ℕ) :=
  6 * smallStep (fun _ => 1) r s t + 50 * low + 168 * far

theorem plug_reduced (w v : Grid) (q i j r s t : ℕ) :
    plug w v (Collect.reduced q i j r s t) =
      mix w (smallStep U r s t)^i * mix v (smallStep V r s t)^j * outside r s t ^ (q-i-j) := by
  have E (d : Fin 4) : plug w v (endAt d) = endAt d := keep _ _ _ rfl
  have H (d : Fin 5) : plug w v (U d) = U d := keep _ _ _ rfl
  have K (d : Fin 5) : plug w v (V d) = V d := keep _ _ _ rfl
  have M (d : Leaf) : plug w v (leaf d) = leaf d := keep _ _ _ rfl
  simp only [Collect.reduced,outside,side,smallStep,low,far,map_pow,map_mul,map_add,map_natCast,
    map_one,map_ofNat,E,H,K,M,plug_L,plug_R,mix,hit,near,away,Int.cast_add,Int.cast_mul,Int.cast_ofNat]

def next (q k i j r s t : ℕ) :=
  armSum k i (smallStep U r s t) * armSum k j (smallStep V r s t) * outside r s t ^ (q-i-j)

theorem reduced_eq (k q i j r s t : ℕ) (f : Frame → ℤ) :
    applyPrice (fun p => priceZ false k 0 ∅ p.1.1 * priceZ false k 0 ∅ p.1.2 *
      f (clearFirst p)) (Collect.reduced q i j r s t) = applyPrice f (next q k i j r s t) := by
  let F := (applyPrice f).comp (AddMonoidHom.mulRight (outside r s t ^(q-i-j)))
  rw [both]
  simp only [plug_reduced]
  have inner (w : Grid) := armSum_eq k j (smallStep V r s t)
    (F.comp (AddMonoidHom.mulLeft (mix w (smallStep U r s t)^i)))
  refine Eq.trans (congrArg (integrate k) (funext inner)) ?_
  exact armSum_eq k i (smallStep U r s t) (F.comp (AddMonoidHom.mulRight (armSum k j (smallStep V r s t))))

open Classical in
def due (i j k a b h : ℕ) (m : Finset ℕ) (p : Frame) : ℤ :=
  if p.2.2.2 0 = a ∧ p.2.2.2 1 = b ∧ p.2.2.2 2 = h then
    if 0 < size p.2.1.1 ∧ 0 < size p.2.1.2 ∧
        ∑ x, p.2.2.1 x ≤ 6 ∧ p.2.2.2 0 + p.2.2.2 1 ≤ 6 then
      extreme k m p.2.1.1 * extreme k m p.2.1.2 *
        512^(20 - (i+j+(size p.2.1.1 + size p.2.1.2)))
    else 0
  else 0

theorem degree_reduced (q i j : ℕ) {r s t : Finset Leaf}
    (hr : r ⊆ one) (hs : s ⊆ two) (ht : t ⊆ four) :
    carries (degree i j) (Collect.reduced q i j r.card s.card t.card) := by
  rw [← projected_allocated _ _ _ hr hs ht]
  intro f hf
  refine degree_allocated q i j (f.comp (Collect.restrictTo (r ∪ s ∪ t)).toAddMonoidHom) ?_
  intro p hp
  change f (Collect.restrictTo _ (Collect.point p)) = 0
  rw [project]
  split
  · exact hf _ hp
  exact map_zero f

theorem priced (q k a b h i j : ℕ) (hi : i ≤ 7) (hj : j ≤ 7) (m : Finset ℕ)
    {r s t : Finset Leaf} (hr : r ⊆ one) (hs : s ⊆ two) (ht : t ⊆ four) :
    applyPrice (Collect.fixed (common k (extreme k)) a b h m) (Collect.reduced q i j r.card s.card t.card) =
      applyPrice (due i j k a b h m) (next q k i j r.card s.card t.card) := by
  rw [← reduced_eq]
  apply sub_eq_zero.mp
  refine degree_reduced q i j hr hs ht (applyPrice (Collect.fixed _ _ _ _ _) - applyPrice _) ?_
  intro p hp
  simp only [AddMonoidHom.sub_apply,apply_point,sub_eq_zero,Collect.fixed,amount,common,
    due,passes,clearFirst,hp.1,hp.2,hi,hj,true_and,mul_assoc]
  split_ifs <;> simp

def arm (k n : ℕ) (X : Series) :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), entry k n a b • rest n a b X

theorem arm_eq {k n : ℕ} (hk : k = 0 ∨ k = 2) (hn : n ≤ 7) (X : Series) :
    armSum k n X = arm k n X := by
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [coeff_eq hk hn a (by simp only [mem_range] at ha; omega) b (by simp only [mem_range] at hb; omega)]

def column (q k i j r s t : ℕ) :=
  arm k i (smallStep U r s t) * arm k j (smallStep V r s t) * outside r s t ^ (q-i-j)

def total (q k a b h : ℕ) : ℤ :=
  ∑ i ∈ range 8, ∑ j ∈ range 8, (Collect.weight q i j : ℤ) *
    ∑ x : Bool, ∑ y : Bool, ∑ z : Bool, contract x y z fun r s t =>
      applyPrice (due i j k a b h (bits x y z)) (column q k i j r s t)

theorem total_eq {q k : ℕ} (hq : 14 ≤ q) (hk : k = 0 ∨ k = 2) (a b h : ℕ) :
    countPair q k a b h = total q k a b h := by
  change totalAt (common k (extreme k)) q a b h = _
  rw [evaluate_eq hq]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => congrArg (_ * ·) ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [← contract_eq,← contract_eq]
  refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
  rw [priced _ _ _ _ _ i j hi' hj' _ (mem_powerset.mp hr) (mem_powerset.mp hs)
    (mem_powerset.mp ht),next,arm_eq hk hi',arm_eq hk hj',column]

/- Expand the three groups against the same excluded sets. After the
   contraction the outside and low-only visitors enter just two powers. -/
def guests (n a b : ℕ) : ℤ :=
  (Collect.weight n a b : ℤ) * (6^a * 50^b * 168^(n-a-b))

def family (n a b : ℕ) (A : Fin 5 → Series) : Family :=
  fun r s t => rest n a b (smallStep A r s t)

def expand (n : ℕ) (m : ℕ → ℕ → ℤ) (A : Fin 5 → Series) : Family :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), m a b • family n a b A

theorem expand_arm (n k : ℕ) (A : Fin 5 → Series) (r s t : ℕ) :
    expand n (entry k n) A r s t = arm k n (smallStep A r s t) := by
  simp only [expand,Finset.sum_apply,Pi.smul_apply,family,arm]

theorem expand_guests (n r s t : ℕ) :
    expand n (guests n) (fun _ => 1) r s t = outside r s t ^ n := by
  simp only [expand,Finset.sum_apply,Pi.smul_apply,family,outside,split_pow]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [guests,rest,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,mul_pow]
  ring

theorem column_eq (q k i j : ℕ) :
    column q k i j = expand i (entry k i) U * expand j (entry k j) V *
      expand (q-i-j) (guests (q-i-j)) (fun _ => 1) := by
  funext r s t
  simp only [Pi.mul_apply,column,expand_arm,expand_guests]

def visitSum (n : ℕ) (m g : ℕ → ℕ → ℤ) :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), m a b * g a b

def shapes (x y z : Bool) (f : Frame → ℤ) (a c e u v : ℕ) :=
  Collect.enumerate a fun p => Collect.enumerate c fun q => Collect.enumerate e fun r =>
    sharedWeight x y z (p+q+r) * applyPrice f
      (low^u * far^v * monomial (basis U) p * monomial (basis V) q *
        monomial (basis (fun _ => 1)) r)

theorem scan_family (x y z : Bool) (f : Frame → ℤ) (i j n a b c d e g : ℕ) :
    scan x y z f (family i a b U * family j c d V * family n e g (fun _ => 1)) =
      shapes x y z f a c e (b+d+g) (i-a-b+(j-c-d)+(n-e-g)) := by
  unfold shapes
  rw [← joint_shapes]
  change _ = scan x y z f (fun r s t =>
    low^(b+d+g) * far^(i-a-b+(j-c-d)+(n-e-g)) *
    smallStep U r s t ^ a * smallStep V r s t ^ c * smallStep (fun _ => 1) r s t ^ e)
  apply congrArg (scan x y z f)
  funext r s t
  simp only [family,rest,Pi.mul_apply,pow_add]
  ring

theorem scan_column (x y z : Bool) (f : Frame → ℤ) (q k i j : ℕ) :
    scan x y z f (column q k i j) =
      visitSum (q-i-j) (guests (q-i-j)) fun e g =>
        visitSum j (entry k j) fun c d => visitSum i (entry k i) fun a b =>
          shapes x y z f a c e (b+d+g) (i-a-b+(j-c-d)+(q-i-j-e-g)) := by
  rw [column_eq]
  simp only [expand,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_zsmul]
  simp only [scan_family,visitSum,zsmul_eq_mul,Int.cast_id,mul_sum]

theorem total_scan (q k a b h : ℕ) :
    total q k a b h = ∑ i ∈ range 8, ∑ j ∈ range 8, (Collect.weight q i j : ℤ) *
      ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        visitSum (q-i-j) (guests (q-i-j)) fun e g =>
          visitSum j (entry k j) fun c d => visitSum i (entry k i) fun u v =>
            shapes x y z (due i j k a b h (bits x y z)) u c e
              (v+d+g) (i-u-v+(j-c-d)+(q-i-j-e-g)) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  exact scan_column x y z (due i j k a b h (bits x y z)) q k i j

def Targets : Prop :=
  ∀ q, 14 ≤ q → q ≤ 25 → ∀ a, 1 ≤ a → a ≤ 4 → ∀ b < 7-a, ∀ h < q+1-a-b,
    (lower q a b h : ℤ) * denominator q ≤ 2^48 * (112 * total q 2 a b h) ∧
    2^48 * (112 * total q 0 a b h) ≤ (upper q a b h : ℤ) * denominator q

theorem shared_iff : Shared ↔ Targets := by
  unfold Shared Targets
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  simp only [total_eq hq (.inl rfl),total_eq hq (.inr rfl)]

end
end ShrincsGolfCandidate.J9.Adjust.Bands.First

namespace ShrincsGolfCandidate.J9
open ShrincsGolf S2769.Red S2795.Transfer

theorem signed_of_first (ok : Adjust.Bands.First.Targets) : Stride91.SignedCoverage :=
  signed_of_counts (Adjust.Bands.First.shared_iff.mpr ok).checks

theorem ideal_secure_j9_of_first (ok : Adjust.Bands.First.Targets) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed (signed_of_first ok)

end ShrincsGolfCandidate.J9

/- Terms uses low + 3 * far as its second variable. Substitute Y - 3
   in the certified first column to change basis without another CDF pass.
   The 512 padding is applied once per owner, before the two arms meet. -/
namespace ShrincsGolfCandidate.J9.Adjust.Bands.First
open Pair54.Row.Live Pair54.Row.Live.Pairs.Early Pair54.Row.Live.Pairs.Early.Collect
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

theorem coefficients {n : ℕ} (f g : ℕ → ℤ)
    (e : ∀ X : ℤ, ∑ i ∈ range n, X^i * f i = ∑ i ∈ range n, X^i * g i)
    (i : ℕ) (hi : i < n) : f i = g i := by
  let a (j : ℕ) := f j - g j
  let D := (∑ j ∈ range n, |a j|) + 1
  have pos : 0 < D := by unfold D; positivity
  apply sub_eq_zero.mp
  apply unique pos n a _ _ i hi
  · intro j hj
    exact lt_of_le_of_lt (single_le_sum (f := fun l => |a l|)
      (fun l _ => abs_nonneg _) (mem_range.mpr hj)) (lt_add_one _)
  · simp only [a,mul_sub,sum_sub_distrib,e D,sub_self]

def evaluateAt (k n : ℕ) (X Y : ℤ) :=
  integrate k (fun w => (hit w * X + near w * (Y-3) + away w)^n)

theorem from_entries {k n : ℕ} (hk : k = 0 ∨ k = 2) (hn : n ≤ 7) (X Y : ℤ) :
    evaluateAt k n X Y = ∑ p ∈ range (n+1), X^p *
      ∑ b ∈ range (n-p+1), (Y-3)^b * entry k n p b := by
  have e (w : Grid) : (hit w * X + near w * (Y-3) + away w)^n =
      ∑ p ∈ range (n+1), X^p * ∑ b ∈ range (n-p+1), (Y-3)^b * term n p b w := by
    rw [split_pow]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [term,mul_pow]
    ring
  simp only [evaluateAt,e,int_sum,int_mul]
  refine sum_congr rfl fun p hp => congrArg (_ * ·) (sum_congr rfl fun b hb => ?_)
  rw [← coeff_eq hk hn p (Nat.le_of_lt_succ (mem_range.mp hp)) b
    (Nat.le_of_lt_succ (mem_range.mp hb))]
  rfl

theorem shape_eval (n : ℕ) (X Y : ℤ) (w : Grid) :
    (hit w * X + near w * (Y-3) + away w)^n =
    Collect.enumerate n fun u =>
      (Terms.factor u : ℤ) * (X ^ u 4 * Y ^ Terms.near u) * mon w u := by
  let r := rates w
  let t : Fin 5 → ℤ := ![r 0 * (2*Y),r 1 * Y,r 2 * 2,r 3,r 4 * X]
  have e : hit w * X + near w * (Y-3) + away w =
      t 4 + t 3 + t 2 + t 1 + t 0 := by
    change r 4 * X + (2*r 0 + r 1) * (Y-3) + (6*r 0+3*r 1+2*r 2+r 3) =
      r 4*X + r 3 + r 2*2 + r 1*Y + r 0*(2*Y)
    ring
  rw [e,five_pow]
  apply congrArg (Collect.enumerate n)
  funext u
  change (r 4*X)^u 4 * r 3^u 3 * (r 2*2)^u 2 * (r 1*Y)^u 1 * (r 0*(2*Y))^u 0 = _
  simp only [Terms.factor,Terms.near,mon,Fin.prod_univ_five,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,pow_add,r]
  ring

theorem from_shapes {n : ℕ} (k : ℕ) (hn : n ≤ 7) (X Y : ℤ) :
    512^(7-n) * evaluateAt k n X Y = ∑ p ∈ range (n+1), X^p *
      ∑ d ∈ range (n-p+1), Y^d * Terms.firstTable k n p d := by
  have E : evaluateAt k n X Y =
      Collect.enumerate n fun u =>
        (Terms.factor u : ℤ) * (X ^ u 4 * Y ^ Terms.near u) * priceZ false k 0 ∅ u := by
    simp only [evaluateAt,shape_eval,Collect.enumerate,int_sum,int_mul,integrate_mon]
  rw [E,Terms.enum_mul]
  refine Eq.trans (b := Collect.enumerate n fun u =>
    Terms.pre k u * (X ^ u 4 * Y ^ Terms.near u)) ?_ ?_
  · refine Terms.enum_congr n fun u hu => ?_
    simp only [Terms.pre,Terms.front,hu,hn,if_true]
    ring
  · rw [Terms.first_grouped k n (fun p d => X^p * Y^d)]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    ring

def shifted (k n p d : ℕ) : ℤ :=
  512^(7-n) * Head.loop (n-p+1) fun b =>
    ((b.choose d : ℤ) * (-3)^(b-d)) * entry k n p b

theorem translate (k n p : ℕ) (Y : ℤ) :
    512^(7-n) * (∑ b ∈ range (n-p+1), (Y-3)^b * entry k n p b) =
    ∑ d ∈ range (n-p+1), Y^d * shifted k n p d := by
  simp only [shifted,Head.loop_eq,mul_sum]
  rw [sum_comm (s := range (n-p+1)) (t := range (n-p+1))]
  refine sum_congr rfl fun b hb => ?_
  rw [sub_eq_add_neg,add_pow,sum_mul,mul_sum]
  refine Eq.trans ?_ (sum_subset (range_mono (mem_range.mp hb)) ?_)
  · refine sum_congr rfl fun d _ => ?_
    ring
  · intro d _ hd
    rw [mem_range] at hd
    simp [Nat.choose_eq_zero_of_lt (by omega : b < d)]

theorem shifted_eq {k n : ℕ} (hk : k = 0 ∨ k = 2) (hn : n ≤ 7)
    (p : ℕ) (hp : p ≤ n) (d : ℕ) (hd : d ≤ n-p) :
    shifted k n p d = Terms.firstTable k n p d := by
  refine coefficients _ _ ?_ d (Nat.lt_succ_of_le hd)
  intro Y
  refine coefficients (n := n+1)
    (fun p => ∑ d ∈ range (n-p+1), Y^d * shifted k n p d)
    (fun p => ∑ d ∈ range (n-p+1), Y^d * Terms.firstTable k n p d) ?_
    p (Nat.lt_succ_of_le hp)
  intro X
  rw [← from_shapes k hn,from_entries hk hn,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← translate,mul_left_comm]

/- Check only the live entries of a consumer's table. -/
def agrees (k : ℕ) (s : Terms.First) : Bool :=
  (List.range 8).all fun n => (List.range (n+1)).all fun p =>
    if 0 < p ∧ p ≤ 5 then (List.range (n-p+1)).all fun d =>
      decide (s n p d = shifted k n p d)
    else true

theorem matched {k : ℕ} (hk : k = 0 ∨ k = 2) {s : Terms.First} (ok : agrees k s = true) :
    ∀ n < 8, ∀ p ≤ n, 0 < p → p ≤ 5 → ∀ d ≤ n-p, s n p d = Terms.firstTable k n p d := by
  intro n hn p hp pos hi d hd
  simp only [agrees,List.all_eq_true,List.mem_range] at ok
  have t := ok n hn p (by omega)
  rw [if_pos ⟨pos,hi⟩] at t
  simp only [List.all_eq_true,List.mem_range] at t
  exact (of_decide_eq_true (t d (by omega))).trans (shifted_eq hk (by omega) p hp d hd)

theorem exchange (i j : ℕ) (f : Shape → Shape → ℤ) :
    (Collect.enumerate i fun u => Collect.enumerate j fun v => f u v) =
    Collect.enumerate j fun v => Collect.enumerate i fun u => f u v := by
  conv => lhs; rw [Collect.enumerate]
  simp only [Terms.enum_mul,Terms.sum_enum]
  rfl

theorem symmetric (r : Terms.Rate) (i j z a d : ℕ) :
    Terms.secondTable r i j z a d = Terms.secondTable r j i z a d := by
  rw [Terms.secondTable,exchange,Terms.secondTable]
  refine Terms.enum_congr j fun y _ => Terms.enum_congr i fun x _ =>
    Terms.enum_congr z fun u _ => ?_
  have eq (m : Finset ℕ) (n : ℕ) :
      Terms.rear r m n x y = Terms.rear r m n y x := by
    unfold Terms.rear
    simp only [mul_comm (r m x),add_comm (size x),and_left_comm]
  simp only [Terms.both,Terms.secondCost,add_comm x y,eq]

def mirror (t : Terms.Second) :=
  (List.range 6).all fun p => (List.range 6).all fun q =>
    if 0 < q ∧ q < p ∧ p+q ≤ 6 then
      (List.range (7-p-q)).all fun z => (List.range 5).all fun a =>
        if 1 ≤ a ∧ a ≤ p+q+z then (List.range (p+q+z-a+1)).all fun d =>
          decide (t p q z a d = t q p z a d)
        else true
    else true

def Triangle (k : ℕ) (t : Terms.Second) : Prop :=
  ∀ p q z, 0 < p → p ≤ q → p+q+z ≤ 6 → ∀ a, 1 ≤ a → a ≤ 4 →
    a ≤ p+q+z → ∀ d ≤ p+q+z-a, t p q z a d = Terms.secondTable (extreme k) p q z a d

theorem tables {k : ℕ} (hk : k = 0 ∨ k = 2) {s : Terms.First} {t : Terms.Second}
    (hs : Terms.PositiveFirst s) (ht : ∀ a, 1 ≤ a → a ≤ 4 → Terms.PositiveSecond t a)
    (left : agrees k s = true) (swap : mirror t = true) (right : Triangle k t) :
    Terms.Tables k (extreme k) s t := by
  refine ⟨matched hk left,?_,hs,ht⟩
  intro p q z hp hq hu a ha ua la d hd
  rcases le_or_gt p q with h|h
  · exact right p q z hp h hu a ha ua la d hd
  simp only [mirror,List.all_eq_true,List.mem_range] at swap
  have w := swap p (by omega) q (by omega)
  rw [if_pos (show 0 < q ∧ q < p ∧ p+q ≤ 6 by omega)] at w
  simp only [List.all_eq_true,List.mem_range] at w
  have v := w z (by omega) a (by omega)
  rw [if_pos ⟨ha,la⟩] at v
  simp only [List.all_eq_true,List.mem_range] at v
  rw [of_decide_eq_true (v d (by omega)),symmetric]
  exact right q p z hq h.le (by omega) a ha ua (by omega) d (by omega)

end
end ShrincsGolfCandidate.J9.Adjust.Bands.First

/- A mask bit matters only at a depth absent from the owner's shape.
   A nonzero opening weight forces that entire sibling group to be
   populated. For absent depths this population comes from outside
   the owner. Reserve one more visit if the exact hit is also absent. -/
namespace ShrincsGolfCandidate.J9.Adjust.Bands.Mask
open Pair54.Row.Live Pair54.Row.Live.Pairs.Early Pair54.Row.Live.Pairs.Early.Collect
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

def trim (x : Shape) (m : Finset ℕ) :=
  m.filter fun j => x (Fin.ofNat 5 j) = 0

theorem price_trim (s : Bool) (k : ℕ) (m : Finset ℕ) (x : Shape) :
    priceZ s k 1 (trim x m) x = priceZ s k 1 m x := by
  unfold priceZ
  dsimp only
  apply congrArg (Poly.box _ _)
  funext w
  congr 1
  let c := Head.cap 16 s 1
  let j := restricted c w 4
  by_cases h : Disjoint j m
  · rw [block,block,if_pos (show Disjoint j (trim x m) from h.mono_right (filter_subset _ _)),if_pos h]
  rw [block,block,if_neg h]
  split
  next sub =>
    obtain ⟨i,hi,hm⟩ := not_disjoint_iff.mp h
    let d := Fin.ofNat 5 i
    have ne : x d ≠ 0 := fun e => disjoint_left.mp sub hi (mem_filter.mpr ⟨hm,e⟩)
    have lt : i < 5 := lt_trans (mem_range.mp (mem_filter.mp hi).1) (by decide : 4 < 5)
    have hd : d.val = i := Nat.mod_eq_of_lt lt
    apply prod_eq_zero (mem_univ d)
    simp only [hd,Head.pay,show i ∈ restricted (Head.cap 16 s 1) w 4 from hi,
      if_true,Nat.cast_zero,zero_pow ne]
  rfl

theorem extreme_trim (k : ℕ) (m : Finset ℕ) (x : Shape) :
    extreme k (trim x m) x = extreme k m x := by simp only [extreme,price_trim]

def keep (b : Bool) (n : ℕ) := b && decide (n = 0)

theorem trim_bits (x : Shape) (i j l : Bool) :
    trim x (bits i j l) = bits (keep i (x 3)) (keep j (x 2)) (keep l (x 1)) := by
  have u (a b : Finset ℕ) : trim x (a ∪ b) = trim x a ∪ trim x b := by
    simp [trim,filter_union]
  have e (b : Bool) (n : ℕ) :
      trim x (if b then {n} else ∅) =
        if keep b (x (Fin.ofNat 5 n)) then {n} else ∅ := by
    cases b <;> simp [trim,keep,filter_singleton]
  rw [bits,bits,u,u,e,e,e]
  rfl

def quota (b : Bool) (n : ℕ) := if b then n else 0

theorem width {n h : ℕ} {b : Bool} (hn : n = 1 ∨ n = 2 ∨ n = 4)
    (e : openings n h b ≠ 0) : quota b n ≤ h := by
  cases b
  · exact Nat.zero_le _
  change n ≤ h
  by_contra! hlt
  apply e
  rcases hn with rfl|rfl|rfl <;> interval_cases h <;> decide

def Needed (i j l : Bool) (x : Shape) : Prop :=
  0 < size x ∧ size x ≤ 5 ∧ x 4 ≤ 4 ∧
  (i = true → x 3 = 0) ∧ (j = true → x 2 = 0) ∧ (l = true → x 1 = 0) ∧
  size x + quota i 1 + quota j 2 + quota l 4 + (if x 4 = 0 then 1 else 0) ≤ 6

theorem needed {x y : Shape} {i j l : Bool} (pos : 0 < size x) (small : size x ≤ 5)
    (bound : size (x+y) ≤ 6) (hit : 1 ≤ (x+y) 4) (cap : (x+y) 4 ≤ 4)
    (nz : sharedWeight i j l (x+y) ≠ 0) :
    Needed (keep i (x 3)) (keep j (x 2)) (keep l (x 1)) x := by
  have need {n : ℕ} {b : Bool} {d : Fin 5} (h : quota b n ≤ (x+y) d) :
      quota (keep b (x d)) n ≤ y d := by
    by_cases zero : x d = 0
    · simpa [keep,zero] using h
    simp [keep,zero,quota]
  obtain ⟨pair,c⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp pair
  have h₃ := need (d := 3) (width (.inl rfl) a)
  have h₂ := need (d := 2) (width (.inr (.inl rfl)) b)
  have h₁ := need (d := 1) (width (.inr (.inr rfl)) c)
  rw [plus_size,Terms.size_eq y] at bound
  simp only [Pi.add_apply] at hit cap
  refine ⟨pos,small,by omega,?_,?_,?_,?_⟩
  · simp [keep]
  · simp [keep]
  · simp [keep]
  split <;> omega

abbrev Price := Bool → Bool → Bool → Shape → ℤ

def Valid (k : ℕ) (f : Price) : Prop :=
  ∀ i j l x, Needed i j l x → f i j l x = extreme k (bits i j l) x

def lookup (f : Price) (i j l : Bool) (x : Shape) :=
  f (keep i (x 3)) (keep j (x 2)) (keep l (x 1)) x

theorem lookup_eq {k : ℕ} {f : Price} (ok : Valid k f) {x y : Shape} {i j l : Bool}
    (pos : 0 < size x) (small : size x ≤ 5)
    (bound : size (x+y) ≤ 6) (hit : 1 ≤ (x+y) 4) (cap : (x+y) 4 ≤ 4)
    (nz : sharedWeight i j l (x+y) ≠ 0) :
    lookup f i j l x = extreme k (bits i j l) x := by
  rw [lookup,ok _ _ _ _ (needed pos small bound hit cap nz),← trim_bits,extreme_trim]

def joint (f : Price) (p q : ℕ) (x y z : Shape) : ℤ :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool,
    sharedWeight i j l (x+y+z) *
      (lookup f i j l x * lookup f i j l y * 512^(6-(p+q)))

theorem joint_eq {k : ℕ} {f : Price} (ok : Valid k f) {x y z : Shape}
    (px : 0 < size x) (py : 0 < size y) (bound : size (x+y+z) ≤ 6)
    (hit : 1 ≤ (x+y+z) 4) (cap : (x+y+z) 4 ≤ 4) :
    joint f (size x) (size y) x y z = Terms.both (extreme k) x y z := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [Terms.secondCost,Terms.rear,if_pos ⟨px,py,bound⟩]
  by_cases nz : sharedWeight i j l (x+y+z) = 0
  · rw [nz,zero_mul,zero_mul]
  have b := bound
  rw [plus_size,plus_size] at b
  rw [add_assoc] at bound hit cap nz
  have e := lookup_eq ok px (by omega) bound hit cap nz
  rw [add_left_comm x y z] at bound hit cap nz
  rw [e,lookup_eq ok py (by omega) bound hit cap nz]

def table (f : Price) (p q r a d : ℕ) :=
  Collect.enumerate p fun x => Collect.enumerate q fun y => Collect.enumerate r fun z =>
    Terms.restrict ((x+y+z) 4) ((x+y+z) 0) a d (joint f p q x y z)

theorem table_eq {k : ℕ} {f : Price} (ok : Valid k f) {p q r a : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hu : p+q+r ≤ 6) (ha : 1 ≤ a) (ua : a ≤ 4) (d : ℕ) :
    table f p q r a d = Terms.secondTable (extreme k) p q r a d := by
  refine Terms.enum_congr p fun x hx => Terms.enum_congr q fun y hy =>
    Terms.enum_congr r fun z hz => ?_
  subst p q r
  unfold Terms.restrict
  split
  next e =>
    exact joint_eq ok hp hq (by rw [plus_size,plus_size]; exact hu)
      (by rw [e.1]; exact ha) (by rw [e.1]; exact ua)
  rfl

def Values (f : Price) (t : Terms.Second) : Prop :=
  ∀ p q z, 0 < p → p ≤ q → p+q+z ≤ 6 → ∀ a, 1 ≤ a → a ≤ 4 →
    a ≤ p+q+z → ∀ d ≤ p+q+z-a, t p q z a d = table f p q z a d

theorem triangle {k : ℕ} {f : Price} {t : Terms.Second}
    (ok : Valid k f) (values : Values f t) : First.Triangle k t := by
  intro p q z hp hpq hu a ha ua la d hd
  rw [values p q z hp hpq hu a ha ua la d hd,table_eq ok hp (hp.trans_le hpq) hu ha ua]

/- Proposed single-owner prices in 56-bit fields. Mask.Valid is a
   separate obligation for these values. The mask index is 4i+2j+l.
   Order shapes by size, then by the successive partial sums of their
   coordinates, with the largest prefix as the most significant key. -/

def prices0 : List ℕ := [
  0,
  36695977855841144695032128408454919687244721042574356575858522818350253115854140524064197241382198355165184,
  1361129467683753872742964361205653962752,
  7067388259113537318333190002971674063309935587502475832486424805170479104,
  36695977855841144185773134324833391052745039826692497979801421430190766017415756929120296849762010984873984,
  0,
  18788340662190665823115844774314699837508249057397665952251609293755489513891342430960062617880587166369710080,
  696898287454081982844397752937294828929024,
  3618502788666131106986593281521497120414687020801277297639606417280817168384,
  18788340662190665823115844774314699837508249057397665952251609293755489513891342430950391211323670132972060672,
  18788340662190665823115844774314699837508249057397665952251609293755489513891342430960062617880587166369710080,
  696898287454081973172991196020261431279616,
  134217728,
  696898287454081973172991196020261431279616,
  696898287454081973172991196020261431279616,
  3618502788666131106986593281521497120414687020801267626233049500247285301248,
  3618502788666131106986593281521497120414687020801267626233049500247285301248,
  3618502788666131106986593281521497120414687020801267626233049500247285301248,
  18788340662190665823115844774314696219005460391266558965658327772257672200916867547709591987078149624255479808,
  18788340662190665823115844774314696219005460391266558965658327772257672200916867547709591987078149624255479808,
  0,
  9619630419041620901435312524449126316804223517387604967552823958402810631112367324646600300197719108081695064064,
  356811923176489970264571492362373852815163392,
  1852673427797059126777135760139006525652319754650249024631321344126678793715712,
  9619630419041620901435312524449126316804223517387604967552823958402810631112367324646600300197719108081695064064,
  9619630419041620901435312524449126316804223517387604967552823958402810631112367324646600300197719108081695064064,
  356811923176489970264571492362373852815163392,
  68719476736,
  356811923176489970264571492362373852815163392,
  356811923176489970264571492362373852815163392,
  1852673427797059126777135760139006525652319754650249024631321344126678793715712,
  1852673427797059126777135760139006525652319754650249024631321344126678793715712,
  1852673427797059126777135760139006525652319754650249024631321344126678793715712,
  9619630419041620901435312524449126316804223517387604967552823958402810631112367324646600300197719108081695064064,
  9619630419041620901435312524449126316804223517387604967552823958402810631112367324646600300197719108081695064064,
  9619630419041620901435312524449126316804223517387604967552823958402810631112367324646600300197719108081695064064,
  356811923176489970264571492362373852815163392,
  68719476736,
  356811923176489970264571492362373852815163392,
  356811923176489970264571492362373852815163392,
  68719476736,
  68719476736,
  68719476736,
  356811923176489970264571492362373852815163392,
  356811923176489970264571492362373852815163392,
  356811923176489970264571492362373852815163392,
  1852673427797059126777135760139006525652319754650249024631321344126610074238976,
  1852673427797059126777135760139006525652319754650249024631321344126610074238976,
  1852673427797059126777135760139006525652319754650249024631321344126610074238976,
  1852673427797059126777135760139006525652319754650249024631321344126610074238976,
  1852673427797059126777135760139006525652319754650249024631321344126610074238976,
  1852673427797059126777135760139006525652319754650249024631321344126610074238976,
  0,
  0,
  0,
  0,
  948568795032094272909893509191171523821692380743792276071840617728236999374012416,
  182687704666362864775460604089535412641363656704,
  948568795032094272909893509191171341133987714380927500611236528192859542382444544,
  948568795032094272909893509191171523821692380743792276071840617728236999374012416,
  948568795032094272909893509191171523821692380743792276071840617728236999374012416,
  182687704666362864775460604089535412641363656704,
  35184372088832,
  182687704666362864775460604089535412641363656704,
  182687704666362864775460604089535412641363656704,
  948568795032094272909893509191171341133987714380927500611236528192859542382444544,
  948568795032094272909893509191171341133987714380927500611236528192859542382444544,
  948568795032094272909893509191171341133987714380927500611236528192859542382444544,
  948568795032094272909893509191171523821692380743792276071840617728236999374012416,
  948568795032094272909893509191171523821692380743792276071840617728236999374012416,
  948568795032094272909893509191171523821692380743792276071840617728236999374012416,
  182687704666362864775460604089535412641363656704,
  35184372088832,
  182687704666362864775460604089535412641363656704,
  182687704666362864775460604089535412641363656704,
  35184372088832,
  35184372088832,
  35184372088832,
  182687704666362864775460604089535412641363656704,
  182687704666362864775460604089535412641363656704,
  182687704666362864775460604089535412641363656704,
  948568795032094272909893509191171341133987714380927500611236528192859542382444544,
  948568795032094272909893509191171341133987714380927500611236528192859542382444544,
  948568795032094272909893509191171341133987714380927500611236528192859542382444544,
  948568795032094272909893509191171341133987714380927500611236528192859542382444544,
  948568795032094272909893509191171341133987714380927500611236528192859542382444544,
  948568795032094272909893509191171341133987714380927500611236528192859542382444544,
  948568795032094272909893509191171523821692380743792276071840617728236999374012416,
  948568795032094272909893509191171523821692380743792276071840617728236999374012416,
  948568795032094272909893509191171523821692380743792276071840617728236999374012416,
  948568795032094272909893509191171523821692380743792276071840617728236999374012416,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  35184372088832,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  0,
  0,
  0,
  0,
  0,
  0,
  18014398509481984,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  485667223056432267729865476705879726660601709763034880312953102434744085699811606528,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  18014398509481984,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0]

def prices2 : List ℕ := [
  0,
  10459048009784801350799818814331264827536248043347072492860156731657496981619852052876527762511180880414274,
  387947652082288186232360112924991180753,
  2014339375182827202898340699241758725411472882674541413498137343380422656,
  21503649285602712112798843495595097986478535816106293018978864109034555518208776476542718508057370443120640,
  0,
  9305316577524118924044319135404063161024734488457089353197191843507878154744928347572322135969841851419701926,
  345153374834460877717877219048044170835867,
  1792138783865665022088750110270383545794297722075585565591068923216462976144,
  13740271677346495816800295313434841775281341982839660400252827266029167679371703357414415146338387730064246427,
  10890534834365355193414507345036004389564017940931222181590792318128555142553618552207018433097680914904867840,
  345153374834460873027906893709128864102299,
  66474122,
  509655002177297945613969712672490196087828,
  403952387919035933775466965619196751202304,
  1792138783865665022088750110270383545794297722075581565058724082346834788352,
  2646280066741744858124459023542242389067806096107437249265473788860671459328,
  2097440714789652335001422306545988034999892016642580474113891111612606054400,
  13740271677346495816800295313434840431234719209911925422412577305899202407693629230754333734665655152424255488,
  18788340662190665823115844774314696219005460391266558965658327772257672200916867547709591987078149624255479808,
  0,
  5981895629075632136773066639647306833845873501105366274770606844077090735362408936115009733570266361308526353242,
  221880840601375365194980812100430145208259593,
  1152071191623588142975688079607515880098995970097949620230680080730455741017710,
  7741133151218526239551297069724273057288332276212151593526711628342791439922970193320059692893141206930810311977,
  7005287687852177314609658012993155475626031200364527635321299888221739136957584903951634316657432612792523386880,
  221880840601375365194980812100430145208259593,
  42732695500,
  287134586977900579996245581678314379963697396,
  259840561791161609560734357745525158808656896,
  1152071191623588142975688079607515880098995970097949620230680080730449322548308,
  1490888013942048407173357685547814835840800318045948572906972762322789727088115,
  1349169332708173188951222625113466519927988848843810821736885771024319220952064,
  7741133151218526239551297069724272827658046981298782845716094057024477575201295666348401086470102740220821170465,
  9619630419041620901435312524449125520196488503146132594308979583447450269786466734496089459004534122242514616320,
  5575953835195061859028227760658434247456777185756785756974485666881820232987452698728674310782153753215879348224,
  221880840601375365194980812100430145208259593,
  42732695500,
  287134586977900579996245581678314379963697396,
  259840561791161609560734357745525158808656896,
  42732695500,
  55300109913,
  50043471872,
  287134586977900579996245581678314371446236730,
  356811923176489970264571492362373823267340288,
  206823622614546398093039086397028736615579648,
  1152071191623588142975688079607515880098995970097949620230680080730426441728000,
  1490888013942048407173357685547814835840800318045948572906972762322758122078208,
  1349169332708173188951222625113466519927988848843810821736885771024291806052352,
  1490888013942048407173357685547814835840800318045948572906972762322758122078208,
  1852673427797059126777135760139006525652319754650249024631321344126610074238976,
  1073889645972301995520728220951545873919944712521001202746312249145654299852800,
  0,
  0,
  0,
  0,
  525960287295097806970837216322984584277681143565078462025832554517463308113990566,
  128390513689703860748048222548465033064985993019,
  666641660896722137075036855656270960830153700939558671202265333484515518276079522,
  619805274789036085017998219582804389249517285423929244601777046269376116556313467,
  580566990033084528127765155235320560845483709069875739530375546788792469042440192,
  128390513689703860748048222548465033064985993019,
  24727113489026,
  154970646544524471803266498112700426271719013800,
  146796618257281266043500979397128798437048293376,
  666641660896722137075036855656270960830153700939558671202265333484513534073694878,
  804653601218245555431456011058466324457396040337205417193672517870047712462637889,
  762211619820817840518770527017928493808013548429895806350549572085931729593562112,
  554540737969335254515422514295914397860907086970432875849934535584030337668414163,
  684225321377311121255977343549581130840558980500514295563530255175224952984961024,
  454625170808659673740211049961739511667054551255956008892969708219203490263597056,
  128390513689703860748048222548465033064985993019,
  24727113489026,
  154970646544524471803266498112700426271719013800,
  146796618257281266043500979397128798437048293376,
  24727113489026,
  29846260868115,
  28272000283648,
  154970646544524471803266498112700423850922799866,
  182687704666362864775460604089535402836319272960,
  133038367637074744095095991165708881310032330752,
  666641660896722137075036855656270960830153700939558671202265333484509830661977940,
  804653601218245555431456011058466324457396040337205417193672517870043304151897199,
  762211619820817840518770527017928493808013548429895806350549572085927409131424768,
  804653601218245555431456011058466324457396040337205417193672517870043304151897199,
  948568795032094272909893509191171341133987714380927500611236528192845082435518464,
  690774698346584672743025984058094858203130290608031140729285514764451441127456768,
  431209412412566346084265583026937440239594154295253977053981368103967180034458281,
  540705634704802639054792660871194379316693519641635214521149707015487338984767488,
  540705634704802639054792660871194379316693519641635214521149707015487338984767488,
  244219990212654520672739153756448938668360257757874608744683937886240910069465088,
  19508951326523,
  24727113489026,
  22989855374760,
  21534426503168,
  24727113489026,
  29846260868115,
  28272000283648,
  20569059160826,
  25379327705088,
  16862984798208,
  24727113489026,
  29846260868115,
  28272000283648,
  29846260868115,
  35184372088832,
  25622257598464,
  15994446047550,
  20055886659584,
  20055886659584,
  9058622898176,
  666641660896722137075036855656270960830153700939558671202265333484496299141103616,
  804653601218245555431456011058466324457396040337205417193672517870026143658147840,
  762211619820817840518770527017928493808013548429895806350549572085911591969619968,
  804653601218245555431456011058466324457396040337205417193672517870026143658147840,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  690774698346584672743025984058094858203130290608031140729285514764437404698804224,
  804653601218245555431456011058466324457396040337205417193672517870026143658147840,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  948568795032094272909893509191171341133987714380927500611236528192824358010355712,
  549831498737818621706612849127191487447011692810752615806111871562575001524633600,
  0,
  0,
  0,
  0,
  0,
  0,
  11441524178087433,
  368313040169177261701627420646587852744033319269296205463800130314599441684240042410,
  351184619022137818504407069984813248539043218932091981571791932374498568378506821873,
  337959115597810943032940106800957149315590291518830979076691900774897424100369053184,
  11441524178087433,
  13661489939738956,
  13026161489037324,
  12535600302562816,
  368313040169177261701627420646587852744033319269296205463800130314598774418872475102,
  425958366316849121357799288555294695483650210533784218756790753668444928320006121351,
  412136215490760779536912007112807717859485392722534304034849545202646033168105389568,
  330311225992916462544202616989760847445669946317097327923043322777110978233724737129,
  387288762446559790762952616226284928762818647455712251628994762335908782262044327936,
  297250298896939278401415759480484067632262535276117695945142716117268919590084149248,
  11441524178087433,
  13661489939738956,
  13026161489037324,
  12535600302562816,
  13661489939738956,
  15799673922792225,
  15286981854193664,
  12251924310940286,
  14365338597588992,
  11025626369622016,
  368313040169177261701627420646587852744033319269296205463800130314597689570516747974,
  425958366316849121357799288555294695483650210533784218756790753668443718041370810789,
  412136215490760779536912007112807717859485392722534304034849545202644837032023498240,
  425958366316849121357799288555294695483650210533784218756790753668443718041370810789,
  485667223056432267729865476705879726660601709763034880312953102434739371357547528192,
  390252349348258734345610509833179388829702936796106652851481380907997045551903801344,
  296128987449530245465625651186685855110977701268800307307055425711488576326132552955,
  350323364545183294083060399897385469932525936670387326139093511655323609331746734080,
  350323364545183294083060399897385469932525936670387326139093511655323609331746734080,
  232768087454033752954988057580410582177391487460120928423401349617421403715323035648,
  11441524178087433,
  13661489939738956,
  13026161489037324,
  12535600302562816,
  13661489939738956,
  15799673922792225,
  15286981854193664,
  12251924310940286,
  14365338597588992,
  11025626369622016,
  13661489939738956,
  15799673922792225,
  15286981854193664,
  15799673922792225,
  18014398509481984,
  14475264145227776,
  10984034616446358,
  12994215785005056,
  12994215785005056,
  8633848216682496,
  368313040169177261701627420646587852744033319269296205463800130314595647463658446268,
  425958366316849121357799288555294695483650210533784218756790753668441384635092154491,
  412136215490760779536912007112807717859485392722534304034849545202642510954564792320,
  425958366316849121357799288555294695483650210533784218756790753668441384635092154491,
  485667223056432267729865476705879726660601709763034880312953102434736682206985453568,
  390252349348258734345610509833179388829702936796106652851481380907994833475289481216,
  425958366316849121357799288555294695483650210533784218756790753668441384635092154491,
  485667223056432267729865476705879726660601709763034880312953102434736682206985453568,
  485667223056432267729865476705879726660601709763034880312953102434736682206985453568,
  353676645553451352444429303837744567400002708791311944053394183559399137857257865216,
  231068168743520119323601079144207470628115993588478952126961482966941820471856669157,
  276841284968858951196053842366051467115174836297877411252609085810155889129320087552,
  276841284968858951196053842366051467115174836297877411252609085810155889129320087552,
  276841284968858951196053842366051467115174836297877411252609085810155889129320087552,
  125040634988879114584442446723301828429326364880854607170417140157794586737487380480,
  11441524178087433,
  13661489939738956,
  13026161489037324,
  12535600302562816,
  13661489939738956,
  15799673922792225,
  15286981854193664,
  12251924310940286,
  14365338597588992,
  11025626369622016,
  13661489939738956,
  15799673922792225,
  15286981854193664,
  15799673922792225,
  18014398509481984,
  14475264145227776,
  10984034616446358,
  12994215785005056,
  12994215785005056,
  8633848216682496,
  13661489939738956,
  15799673922792225,
  15286981854193664,
  15799673922792225,
  18014398509481984,
  14475264145227776,
  15799673922792225,
  18014398509481984,
  18014398509481984,
  13118595890413568,
  8570794727315438,
  10268613969707008,
  10268613969707008,
  10268613969707008,
  4638014923866112,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0]

open Pair54.Flow (force)

def index (x : Shape) :=
  let b := x 0 + x 1
  let c := b + x 2
  let d := c + x 3
  x 0 + (b+1).choose 2 + (c+2).choose 3 + (d+3).choose 4 + (d+x 4+4).choose 5

def rate (k : ℕ) : Price := fun i j l x =>
  let m := (if i then 4 else 0) + (if j then 2 else 0) + (if l then 1 else 0)
  force (index x) fun n =>
  ((((if k = 0 then prices0 else prices2).getD n 0) >>> (56*m)) % 2^56 : ℕ)

def visit (n : ℕ) (g : Shape → ℤ) :=
  Head.loop (n+1) fun a => Head.loop (n-a+1) fun b =>
    Head.loop (n-a-b+1) fun c => Head.loop (n-a-b-c+1) fun d =>
      (ways n a b c d : ℤ) * (force (n-a-b-c-d) fun e => g ![e,d,c,b,a])

def sib (n h : ℕ) (b : Bool) :=
  Head.loop (n+1) fun i => (n.choose i : ℤ) * sign b i * ((n-i : ℕ):ℤ)^h

def twoCases (f : Bool → ℤ) := f true + f false

def combined (f : Price) (p q : ℕ) (x y z : Shape) : ℤ :=
  force (x 3+y 3+z 3) fun u => force (x 2+y 2+z 2) fun v =>
  force (x 1+y 1+z 1) fun w =>
  twoCases fun i => twoCases fun j => twoCases fun l =>
    let w := sib 1 u i * sib 2 v j * sib 4 w l
    if w = 0 then 0 else
      w * (lookup f i j l x * lookup f i j l y * 512^(6-(p+q)))

/- One packed comparison per ordered triple checks every retained
   exact-hit count and outside count. The 256-bit spacing exceeds the
   bound on the absolute difference even for signed coefficients. -/
def pack (f : Price) (p q r : ℕ) :=
  visit p fun x => visit q fun y => visit r fun z =>
    force (x 4+y 4+z 4) fun a =>
    if 1 ≤ a ∧ a ≤ 4 then
      (Nat.shiftLeft 1 (256*(7*a+(x 0+y 0+z 0))) : ℤ) * combined f p q x y z
    else 0

def expect (t : Terms.Second) (p q r : ℕ) :=
  Head.loop 5 fun a =>
    if 1 ≤ a ∧ a ≤ p+q+r then Head.loop (p+q+r-a+1) fun d =>
      (2:ℤ)^(256*(7*a+d)) * t p q r a d
    else 0

def test (t : Terms.Second) (k p q r : ℕ) :=
  decide (pack (rate k) p q r = expect t p q r)


theorem visit_eq (n : ℕ) (g : Shape → ℤ) : visit n g = Collect.enumerate n g := by
  simp only [visit,Head.loop_eq,Radix.force_eq,Collect.enumerate]

theorem two_eq (f : Bool → ℤ) : twoCases f = ∑ b, f b := by
  simp [twoCases]

theorem combined_eq (f : Price) (p q : ℕ) (x y z : Shape) :
    combined f p q x y z = joint f p q x y z := by
  simp only [combined,Radix.force_eq,two_eq,joint,sharedWeight,Pi.add_apply,sib,Head.loop_eq,openings]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  split
  next h => rw [h,zero_mul]
  rfl

theorem enum_if (n : ℕ) (g : Shape → ℤ) (p : Prop) [Decidable p] :
    (if p then Collect.enumerate n g else 0) =
    Collect.enumerate n fun x => if p then g x else 0 := by
  split <;> simp_all [Collect.enumerate]

theorem pack_eq (k p q r : ℕ) :
    pack (rate k) p q r = expect (table (rate k)) p q r := by
  simp only [pack,visit_eq,Radix.force_eq,combined_eq,expect,Head.loop_eq,table,
    Terms.enum_mul,Terms.sum_enum,enum_if]
  refine Terms.enum_congr p fun x hx => Terms.enum_congr q fun y hy =>
    Terms.enum_congr r fun z hz => ?_
  let a := (x+y+z) 4
  let d := (x+y+z) 0
  have ha : a+d ≤ p+q+r := by
    have e : size (x+y+z) = p+q+r := by rw [plus_size,plus_size,hx,hy,hz]
    rw [Terms.size_eq] at e
    unfold a d
    omega
  change (if 1 ≤ a ∧ a ≤ 4 then (Nat.shiftLeft 1 (256*(7*a+d)) : ℤ) *
    joint (rate k) p q x y z else 0) = _
  by_cases hit : 1 ≤ a ∧ a ≤ 4
  · rw [if_pos hit,sum_eq_single_of_mem a (mem_range.mpr (by omega))]
    · rw [if_pos (show 1 ≤ a ∧ a ≤ p+q+r by omega),
        sum_eq_single_of_mem d (mem_range.mpr (by omega))]
      · simp only [Terms.restrict,if_pos (show (x+y+z) 4 = a ∧ (x+y+z) 0 = d from ⟨rfl,rfl⟩),
          Head.shl,one_mul,Nat.cast_pow,Nat.cast_ofNat]
      · intro t _ ht
        simp [Terms.restrict,show x 0+y 0+z 0 ≠ t from Ne.symm ht]
    · intro t _ ht
      simp [Terms.restrict,show x 4+y 4+z 4 ≠ t from Ne.symm ht]
  rw [if_neg hit]
  symm
  refine sum_eq_zero fun t ht => ?_
  rw [mem_range] at ht
  split
  next h =>
    simp [Terms.restrict,show x 4+y 4+z 4 ≠ t from show a ≠ t by omega]
  rfl

theorem enum_bound {n : ℕ} (f : Shape → ℤ) (m : ℤ)
    (h : ∀ x, size x = n → |f x| ≤ m) :
    |Collect.enumerate n f| ≤ 5^n * m := by
  have e : (5:ℤ)^n = Collect.enumerate n (fun _ => 1) := by
    simpa [show Collect.monomial (fun _ => (1:ℤ)) = fun _ => 1 by funext v; simp [Collect.monomial]] using five_pow (fun _ => (1:ℤ)) n
  rw [e,Terms.right_enum]
  unfold Collect.enumerate
  simp only [one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_))))
  rw [abs_mul,Int.abs_natCast]
  apply mul_le_mul_of_nonneg_left (h _ _) (Int.natCast_nonneg _)
  rw [Terms.size_eq]
  change a + b + c + d + (n-a-b-c-d) = n
  simp only [mem_range] at *
  omega

theorem openings_bound {n h : ℕ} (b : Bool) (hn : n = 1 ∨ n = 2 ∨ n = 4) (hh : h ≤ 6) :
    |openings n h b| ≤ 4096 := by
  rcases hn with rfl|rfl|rfl <;> cases b <;> interval_cases h <;> decide

theorem sum_two_bound (f : Bool → ℤ) (m : ℤ) (h : ∀ i, |f i| ≤ m) :
    |∑ i, f i| ≤ 2*m := by
  rw [← two_eq,twoCases,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h _) (h _))

theorem lookup_bound (k : ℕ) (i j l : Bool) (x : Shape) :
    |lookup (rate k) i j l x| ≤ 2^56 := by
  simp only [lookup,rate,Radix.force_eq,Int.abs_natCast]
  exact_mod_cast (Nat.mod_lt _ (by decide : 0 < 2^56)).le

theorem joint_bound (k p q : ℕ) (x y z : Shape) (h : size (x+y+z) ≤ 6) :
    |joint (rate k) p q x y z| ≤ 2^205 := by
  have h' (d : Fin 5) : (x+y+z) d ≤ 6 :=
    (single_le_sum (f := (x+y+z)) (fun _ _ => Nat.zero_le _) (mem_univ d)).trans h
  refine sum_two_bound _ (2^204) fun i => sum_two_bound _ (2^203) fun j =>
    sum_two_bound _ (2^202) fun l => ?_
  simp only [sharedWeight,abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ) < 512)]
  have w := mul_le_mul (mul_le_mul (openings_bound i (.inl rfl) (h' 3))
    (openings_bound j (.inr (.inl rfl)) (h' 2)) (abs_nonneg _) (by decide))
    (openings_bound l (.inr (.inr rfl)) (h' 1)) (abs_nonneg _) (by decide)
  have v := mul_le_mul (mul_le_mul (lookup_bound k i j l x)
    (lookup_bound k i j l y) (abs_nonneg _) (by decide))
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 512) (Nat.sub_le 6 (p+q)))
    (by positivity) (by decide)
  exact (mul_le_mul w v (by positivity) (by decide)).trans (by decide)

theorem table_bound (k p q r a d : ℕ) (hu : p+q+r ≤ 6) :
    |table (rate k) p q r a d| ≤ 2^220 := by
  have h : (5:ℤ)^p * (5^q * (5^r * 2^205)) ≤ 2^220 := by
    rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) hu)
      (by decide : (0:ℤ) ≤ 2^205)).trans (by decide)
  refine le_trans ?_ h
  refine enum_bound _ _ fun x hx => enum_bound _ _ fun y hy => enum_bound _ _ fun z hz => ?_
  unfold Terms.restrict
  split
  · exact joint_bound _ _ _ _ _ _ (by rw [plus_size,plus_size,hx,hy,hz]; exact hu)
  simp

abbrev D : ℤ := 2^256

def row (t : Terms.Second) (p q r a : ℕ) :=
  if 1 ≤ a ∧ a ≤ p+q+r then
    ∑ d ∈ range (p+q+r-a+1), D^d * t p q r a d
  else 0

theorem expect_eq (t : Terms.Second) (p q r : ℕ) :
    expect t p q r = ∑ a ∈ range 5, (D^7)^a * row t p q r a := by
  simp only [expect,Head.loop_eq,row]
  refine sum_congr rfl fun a _ => ?_
  split
  · rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [pow_mul (2:ℤ) 256,pow_add,pow_mul,mul_assoc]
  rw [mul_zero]

theorem row_bound (f : ℕ → ℤ) {n : ℕ} (hn : n ≤ 7)
    (h : ∀ i < n, |f i| ≤ 2^221) :
    |∑ i ∈ range n, D^i * f i| < D^7 := by
  refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum (g := fun _ => D^6 * 2^221)
    fun i hi => ?_).trans_lt ?_)
  · rw [abs_mul,abs_of_pos (pow_pos (by decide : 0 < D) _)]
    rw [mem_range] at hi
    exact mul_le_mul (pow_le_pow_right₀ (by decide) (by omega)) (h _ hi)
      (abs_nonneg _) (by decide)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℤ) ≤ 7)
    (by decide : (0:ℤ) ≤ D^6 * 2^221)).trans_lt (by decide)

def Small (t : Terms.Second) : Prop := ∀ p q r a d, |t p q r a d| ≤ 2^220

theorem recover {t : Terms.Second} (sm : Small t) {k p q r : ℕ}
    (hu : p+q+r ≤ 6) (e : test t k p q r = true)
    {a : ℕ} (ha : 1 ≤ a) (ua : a ≤ 4) (la : a ≤ p+q+r) (d : ℕ) (hd : d ≤ p+q+r-a) :
    t p q r a d = table (rate k) p q r a d := by
  have E := (of_decide_eq_true e).symm
  rw [pack_eq,expect_eq,expect_eq] at E
  let f (i j : ℕ) := t p q r i j - table (rate k) p q r i j
  have bound (i j : ℕ) : |f i j| ≤ 2^221 :=
    (abs_sub _ _).trans ((add_le_add (sm p q r i j) (table_bound k p q r i j hu)).trans (by decide))
  let g (i : ℕ) := row t p q r i - row (table (rate k)) p q r i
  have room (i : ℕ) (_ : i < 5) : |g i| < D^7 := by
    unfold g row
    split
    · simp only [← sum_sub_distrib,← mul_sub]
      exact row_bound (f i) (by omega) (fun j _ => bound i j)
    decide
  have w := First.unique (by decide : 0 < D^7) 5 g room
    (by simp only [g,mul_sub,sum_sub_distrib,sub_eq_zero,E]) a (by omega)
  simp only [g,row,if_pos (And.intro ha la),← sum_sub_distrib,← mul_sub] at w
  exact sub_eq_zero.mp (First.unique (by decide : 0 < D) _ (f a)
    (fun j _ => (bound a j).trans_lt (by decide)) w d (by omega))

def Checks (k : ℕ) (t : Terms.Second) :=
  ∀ p q r, 0 < p → p ≤ q → p+q+r ≤ 6 → test t k p q r = true

theorem verified {t : Terms.Second} {k : ℕ} (sm : Small t) (checks : Checks k t)
    (ok : Valid k (rate k)) : First.Triangle k t := by
  apply triangle ok
  intro p q r hp le hu a ha ua la d hd
  exact recover sm hu (checks p q r hp le hu) ha ua la d hd

end
end ShrincsGolfCandidate.J9.Adjust.Bands.Mask
