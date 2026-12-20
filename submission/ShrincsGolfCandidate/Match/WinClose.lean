-- 2026-12-18, Kasimir. Added paired finite averages for the shared-order middle steps.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.J9Bill
import ShrincsGolfCandidate.Match.CodeWHighBatch
import ShrincsGolfCandidate.Match.CodeWJ9Route

-- 2026-12-18, Kasimir. Paired moments at loads 27 through 27.

namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Load27M
checkPaired cert 27 1
end Load27M

namespace Load27S
checkSplit cert 27
end Load27S

theorem range27 {q : ℕ} (lo : 27 ≤ q) (hi : q ≤ 27) : Within q 1 ∧ Within q 2 := by
  interval_cases q
  · exact ⟨Load27M.cert,Load27S.cert⟩

end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Checked checkpoints for the tightest first moment.
namespace Pair54.Row.Live.High.Cache.Paired.Load28M
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

run_cmd Maker.generate 28 1 6

theorem point0 : sameAt 28 (Pack.layers 28 1 0) v0 = true := by decide +kernel
theorem point1 : sameAt 28 (pairStep 28 1 (saved 28 v0)) v1 = true := by decide +kernel
theorem point2 : sameAt 28 (pairStep 28 1 (saved 28 v1)) v2 = true := by decide +kernel
theorem point3 : sameAt 28 (pairStep 28 1 (saved 28 v2)) v3 = true := by decide +kernel
theorem point4 : sameAt 28 (pairStep 28 1 (saved 28 v3)) v4 = true := by decide +kernel
theorem point5 : sameAt 28 (pairStep 28 1 (saved 28 v4)) v5 = true := by decide +kernel
theorem point6 : sameAt 28 (pairStep 28 1 (saved 28 v5)) v6 = true := by decide +kernel

theorem cached : steps 28 1 6 = saved 28 v6 :=
  next_saved (next_saved (next_saved (next_saved (next_saved (next_saved
    (start_saved point0) point1) point2) point3) point4) point5) point6

theorem raw : finish 32 28 1 (saved 28 v6) ≤ limitFor 1 28 1 := by decide +kernel
theorem check28_1_32 : finish (owners 1) 28 1 (steps 28 1 6) ≤ limitFor 1 28 1 :=
  finish_saved cached raw

end Pair54.Row.Live.High.Cache.Paired.Load28M

-- 2026-12-18, Kasimir. Second moment, all three routes at load 28.
namespace Pair54.Row.Live.High.Cache.Paired.Load28S
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

checkSplit cert 28
theorem check28_2 : Within 28 2 := cert

end Pair54.Row.Live.High.Cache.Paired.Load28S

-- 2026-12-18, Kasimir. Both moments at every positive load through 28.

namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Load28M

theorem raw16 : finish 16 28 1 (saved 28 v6) ≤ limitFor 0 28 1 := by decide +kernel
theorem raw64 : finish 64 28 1 (saved 28 v6) ≤ limitFor 2 28 1 := by decide +kernel
theorem cert : Within 28 1 := of_saved cached raw16 raw raw64
end Load28M

theorem through28 {q : ℕ} (lo : 1 ≤ q) (hi : q ≤ 28) : Within q 1 ∧ Within q 2 := by
  by_cases small : q ≤ 8
  · exact Small.within8 lo small
  by_cases u12 : q ≤ 12
  · exact range9 (by omega) u12
  by_cases u15 : q ≤ 15
  · exact range13 (by omega) u15
  by_cases u18 : q ≤ 18
  · exact range16 (by omega) u18
  by_cases u20 : q ≤ 20
  · exact range19 (by omega) u20
  by_cases u22 : q ≤ 22
  · exact range21 (by omega) u22
  by_cases u24 : q ≤ 24
  · exact range23 (by omega) u24
  by_cases u26 : q ≤ 26
  · exact range25 (by omega) u26
  by_cases u27 : q ≤ 27
  · exact range27 (by omega) u27
  obtain rfl : q = 28 := by omega
  exact ⟨Load28M.cert,Load28S.cert⟩

theorem link7 {i q : ℕ} (hi : i < 3) (lo : 1 ≤ q) (hq : q ≤ 28) :
    estimate (owners i) q 1 ≤ Loss.units 200 (Window.source7 i q).mean ∧
    estimate (owners i) q 2 ≤ Loss.units 232 (Window.source7 i q).sec :=
  estimates hi (through28 lo hq).1 (through28 lo hq).2

end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Three routes, twenty-eight positive loads and
-- two moments for the shared-order middle books.

namespace Pair54.Row.Live.High.Cache.Paired
theorem paired_link7 {i q : ℕ} (hi : i < 3) (lo : 1 ≤ q) (hq : q ≤ 28) :
    pairedMean (owners i) q 1 ≤ Loss.units 200 (Window.source7 i q).mean ∧
    pairedMean (owners i) q 2 ≤ Loss.units 232 (Window.source7 i q).sec :=
  guarantees hi (through28 lo hq).1 (through28 lo hq).2
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Paired first-moment potential for the twelve middle rounds.
-- Head, terminal and background proofs from the WinClose of PR 1008 (Sikloon-btc).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.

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
    decide (a < 13 ∨ 62 * paths a 0 * 800^a ≤ 133 * 2^a * 811^a * 8^a)) = true := by
  decide +kernel

theorem bounds {a : ℕ} (h : a ≤ 128) :
    133 * (2:ℚ)^a ≤ A a ∧ (A a:ℚ) ≤ 133 * 9^a := by
  have e := scanned tested (Nat.lt_succ_of_le h)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  exact_mod_cast e.1

theorem free_bound {a b : ℕ} (lo : 13 ≤ a+b) (hi : a+b ≤ 128) :
    (paths (a+b) 0:ℚ) / 8^(a+b) ≤ A a * 2^b * T^(a+b) / 62 := by
  have e := scanned tested (Nat.lt_succ_of_le hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  have u : 62 * (paths (a+b) 0:ℚ) * 800^(a+b) ≤ 133 * 2^(a+b) * 811^(a+b) * 8^(a+b) := by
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
    c * (9/8)^h * T^o * (A a * 2^b * T^(a+b) / 62) ≤
      c * (T^q/62) * ((A a:ℚ) * 2^b * Z^h) := by
  rw [← size,pow_add T _ o,pow_add T _ h]
  have z := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 9/8)
    (show (9:ℚ)/8 ≤ T*Z by norm_num [T,Z]) h
  rw [mul_pow] at z
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left z hc) (by unfold T; positivity : 0 ≤ T^o))
    (by unfold T; positivity : 0 ≤ (A a:ℚ) * 2^b * T^(a+b) / 62)).trans_eq (by ring)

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
  62 * (∑ i ∈ Finset.range (a+b+1), rate i * A i) * 800^(a+b) ≤
    A a * 2^b * 811^(a+b) * 2^176

theorem middle_bound {a b : ℕ} (rate : ℕ → ℕ) (e : check a b rate) :
    (∑ i ∈ Finset.range (a+b+1), (rate i:ℚ)/2^176 * A i) ≤
      A a * 2^b * T^(a+b) / 62 := by
  have v : 62 * (∑ i ∈ Finset.range (a+b+1), (rate i:ℚ) * A i) * 800^(a+b) ≤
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

noncomputable def front (r : Fin 15) := advance (hits r) (traffic r 2) (traffic r 3) 16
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
noncomputable def amount (q d : ℕ) : ℚ := 1/121800 * (T^q/62)^d

open Pair54.Row.Live.High.Cache.Paired
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

private def backCoef (R : Flow.Rows) (a b x i : ℕ) :=
  Cache.cell 2 (a+b) (Cache.entry R (a+b) (Cache.slot (a+b) x (a-x))) i 0

private def foreCoef (R : Flow.Rows) (a b i j : ℕ) :=
  Cache.cell 0 (a+b) (Cache.entry R (a+b) a) i j

private abbrev check2 (a b : ℕ) (rate : ℕ → ℕ → ℕ) :=
  62 * (∑ i ∈ range (a+b+1), ∑ j ∈ range (a+b+1-i),
    rate i j * A (i+j)) * 800^(a+b) ≤ A a * 2^b * 811^(a+b) * 2^176

private theorem front_bound {a b : ℕ} (rate : ℕ → ℕ → ℕ) (e : check2 a b rate) :
    (∑ i ∈ range (a+b+1), ∑ j ∈ range (a+b+1-i),
      (rate i j:ℚ)/2^176 * A (i+j)) ≤ A a * 2^b * T^(a+b) / 62 := by
  have v : 62 * (∑ i ∈ range (a+b+1), ∑ j ∈ range (a+b+1-i),
      (rate i j:ℚ) * A (i+j)) * 800^(a+b) ≤
      A a * 2^b * 811^(a+b) * (2:ℚ)^176 := by
    unfold check2 at e
    exact_mod_cast e
  simp only [div_mul_eq_mul_div,← Finset.sum_div,T,div_pow]
  field_simp
  linarith only [v]

private def rearTest (R : Flow.Rows) := scan 13 fun a => scan (13-a) fun b =>
  scan (a+1) fun x => decide (a = 0 ∧ b < 8 ∨ check a b (backCoef R a b x))

private def frontTest (R : Flow.Rows) := scan 13 fun a => scan (13-a) fun b =>
  decide (a = 0 ∧ b < 8 ∨ check2 a b (foreCoef R a b))

private theorem rear8 : rearTest rearA = true := by decide +kernel
private theorem rear9 : rearTest rearB = true := by decide +kernel
private theorem fore8 : frontTest frontA = true := by decide +kernel
private theorem fore9 : frontTest frontB = true := by decide +kernel

private theorem draw_le (w : Pop) (n : ℕ) {f g : Pop → ℚ} (h : ∀ p, f p ≤ g p) :
    ∀ p, (draw w 8)^[n] f p ≤ (draw w 8)^[n] g p := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro p
    rw [iterate_succ_apply',iterate_succ_apply',draw,draw]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (ih _) (by positivity)) (by positivity)

private theorem propagated {g : Pop → ℚ} {c : ℚ} (h : ∀ p, g p ≤ c * W p) (p : Pop) (i : ℕ) :
    propagate 2 p g (Local.child (p 0+p 1) i 0) ≤
      c * (9/8)^(p 2) * T^(p 3) * A i := by
  rw [← through_at c (p 2) (p 3) i (p 0+p 1-i-0)]
  exact draw_le out (p 3) (draw_le low (p 2) h) _

private theorem free_le {g : Pop → ℚ} {c : ℚ} (hc : 0 ≤ c) (h : ∀ p, g p ≤ c * W p)
    (p : Pop) (lo : 12 < p 0+p 1) (hi : p 0+p 1 ≤ 128) :
    freeQ g p ≤ c * (9/8)^(p 2) * T^(p 3) * (A (p 0) * 2^(p 1) * T^(p 0+p 1) / 62) := by
  refine le_trans (draw_le hit (p 0 + p 1) (draw_le out (p 3) (draw_le low (p 2) h)) 0) ?_
  rw [through_free]
  exact mul_le_mul_of_nonneg_left (free_bound lo hi) (by unfold T; positivity)

private theorem rear_bound {e : ℕ} {R : Flow.Rows} (ht : rearOK e 0 R = true)
    (test : rearTest R = true) (hq : q ≤ 128) {g : Pop → ℚ} {c : ℚ} (hc : 0 ≤ c)
    (h : ∀ p, g p ≤ c * W p) (x : ℕ) (p : Pop) :
    oddQ q e 0 g x p ≤ c * (T^q/62) * W p := by
  rw [oddQ]
  split
  · unfold W weight T Z; positivity
  next bad =>
    have hp : load p = q := by tauto
    have hx : x ≤ p 0 := by omega
    have hz : ¬(p 0 = 0 ∧ p 1 < 8) := by omega
    rw [load,Fin.sum_univ_four] at hp
    refine le_trans ?_ (contract hp hc)
    by_cases hm : p 0 + p 1 ≤ 12
    · rw [if_pos hm]
      unfold rearTest at test
      have u := Geo.scanned test (show p 0 < 13 by omega)
      have v := Geo.scanned u (show p 1 < 13 - p 0 by omega)
      have w := Geo.scanned v (show x < p 0 + 1 by omega)
      have ok : check (p 0) (p 1) (backCoef R (p 0) (p 1) x) :=
        Or.resolve_left (of_decide_eq_true w) hz
      have scale : 0 ≤ c * (9/8)^(p 2) * T^(p 3) := by unfold T; positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (middle_bound _ ok) scale)
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have rate := rearBoundQ ht hm (Nat.le_of_lt_succ (mem_range.mp hi)) hx
      refine le_trans (mul_le_mul_of_nonneg_left (propagated h p i)
        (by unfold rearProb probability; split <;> positivity)) ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rate (by positivity)) scale
    · rw [if_neg hm]
      exact free_le hc h p (by omega) (by omega)

private theorem bin_le {f : ℕ → ℚ} {z : ℚ} (hf : ∀ x, f x ≤ z) (n x : ℕ) :
    binomial f n x ≤ z := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    change (binomial f n x + binomial f n (x+1))/2 ≤ z
    linarith only [ih x, ih (x+1)]

private theorem fore_bound {e : ℕ} {R : Flow.Rows} (ht : frontOK e 0 R = true)
    (test : frontTest R = true) (hq : q ≤ 128) {w : ℕ → Pop → ℚ} {c : ℚ} (hc : 0 ≤ c)
    (h : ∀ x p, w x p ≤ c * W p) (p : Pop) :
    evenQ q e 0 w p ≤ c * (T^q/62) * W p := by
  rw [evenQ]
  split
  · unfold W weight T Z; positivity
  next bad =>
    have hp : load p = q := by tauto
    have hz : ¬(p 0 = 0 ∧ p 1 < 8) := by omega
    rw [load,Fin.sum_univ_four] at hp
    refine le_trans ?_ (contract hp hc)
    by_cases hm : p 0 + p 1 ≤ 12
    · rw [if_pos hm]
      unfold frontTest at test
      have u := Geo.scanned test (show p 0 < 13 by omega)
      have v := Geo.scanned u (show p 1 < 13 - p 0 by omega)
      have ok : check2 (p 0) (p 1) (foreCoef R (p 0) (p 1)) :=
        Or.resolve_left (of_decide_eq_true v) hz
      have scale : 0 ≤ c * (9/8)^(p 2) * T^(p 3) := by unfold T; positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (front_bound _ ok) scale)
      simp only [mul_sum]
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      rw [mem_range] at hi hj
      have rate := frontBound ht hm (show i+j ≤ p 0+p 1 by omega)
      refine le_trans (mul_le_mul_of_nonneg_left (propagated (h i) p (i+j))
        (by unfold frontProb probability; split <;> positivity)) ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rate (by positivity)) scale
    · rw [if_neg hm]
      exact free_le hc (fun t => bin_le (fun x => h x t) _ _) p (by omega) (by omega)

private theorem tail0 (p : Pop) : endpoint 1 p ≤ 1/121800 * W p := by
  by_cases hp : p 0 ≤ 128
  · exact terminal p hp
  have u : endpoint 1 p ≤ 1 := by
    obtain ⟨κ,e⟩ := realize p (q := load p) rfl
    rw [← e]
    have t := (chain_bounds 16 false 1 (byPop zeroScore) 1 (fun _ => 14)
      (representative (load p) (population κ)) (fun _ => 1) 1 (fun _ => ⟨zero_le_one,le_rfl⟩)).2
    exact (last_exact 16 false κ).1.ge.trans t
  have large : A (p 0) = 133 * 2^(p 0) := by
    unfold A
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp; omega)]
    rfl
  have a : 121800 ≤ A (p 0) := by
    rw [large]
    exact (by decide : 121800 ≤ 133 * 2^10).trans
      (Nat.mul_le_mul_left 133 (Nat.pow_le_pow_right (by decide) (by omega)))
  have g : (A (p 0):ℚ) ≤ W p := by
    unfold W weight
    refine le_trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (n := p 1) (by norm_num : (1:ℚ) ≤ 2))) ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num [Z] : 1 ≤ Z))
  have a' : (121800:ℚ) ≤ A (p 0) := by exact_mod_cast a
  linarith only [a',u,g]

theorem middle_pair (hq : q ≤ 128) (d : ℕ) :
    ∀ p, rational q 1 d p ≤ amount q (2*d) * W p := by
  induction d with
  | zero =>
    intro p
    simpa only [rational,amount,mul_zero,pow_zero,mul_one] using tail0 p
  | succ d ih =>
    intro p
    have hc : 0 ≤ amount q (2*d) := by unfold amount T; positivity
    have hd : 0 ≤ amount q (2*d) * (T^q/62) := by unfold T; positivity
    have a := fore_bound checkedA.first fore8 hq hd
      (rear_bound checkedA.second rear8 hq hc ih) p
    have b := fore_bound checkedB.first fore9 hq hd
      (rear_bound checkedB.second rear9 hq hc ih) p
    rw [rational,pairQ,if_pos rfl]
    refine le_trans (div_le_div_of_nonneg_right (add_le_add a b) (by norm_num : (0:ℚ) ≤ 2)) ?_
    unfold amount
    rw [Nat.mul_succ,pow_add]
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


private theorem opening (hu : Lane.Route U) (hq : q ≤ 128) (p : Pop) (e : load p = q) :
    twoHeads U q 1 s p ≤
    amount q 12 * 133 * price1 * price0 U * exponential (beginAt U) p := by
  have cost : 0 ≤ amount q 12 := by unfold amount T; positivity
  have pos : 0 ≤ amount q 12 * 133 * price1 := by unfold price1; positivity
  refine le_trans ?_ (openHead (s := s) hu p _ pos)
  refine High.mono (by decide : (0:Fin 15).val < 14) e fun t ht => ?_
  refine le_trans ?_ (nextHead (U := U) (s := s) t _ (by positivity))
  refine High.mono (by decide : (1:Fin 15).val < 14) ht fun b hb => ?_
  rw [load,Fin.sum_univ_four] at hb
  refine le_trans (middle_pair hq 6 b) ?_
  rw [mul_assoc (amount q 12) 133]
  exact mul_le_mul_of_nonneg_left (initial_bound b (by omega)) cost

private theorem seed_bound (hu : Lane.Route U) (hq : q ≤ 128) :
    seed U (twoHeads U q 1 s) q 0 ≤ forecastAt U q := by
  have t (f : Pop → ℚ) (n : ℕ) : seed U f n = (draw (weights U) 64)^[n] f := by
    induction n with
    | zero => funext p; rfl
    | succ n ih =>
      funext p
      rw [seed,Function.iterate_succ_apply',draw,← ih]
      norm_num
      rfl
  refine le_trans (seed_le (U := U) (opening hu hq (s := s)) q 0 (by simp [load])) ?_
  rw [t,repeated]
  simp [exponential,forecastAt]

theorem upperAt (hu : Lane.Route U) (hq : q ≤ 128) :
    pairedMean U q 1 ≤ forecastAt U q := by
  refine le_trans (pairedMean_le hu (.inl rfl)) ?_
  rw [estimate]
  linarith only [seed_bound (s := true) hu hq, seed_bound (s := false) hu hq]

end
end ShrincsGolfCandidate.J9.Geo

-- 2026-12-18, Kasimir. Apply the J9Bill.Joint check from PR 1008
-- to both paired concentrations with the original 78,94,94 cutoffs.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54.Row.Live.High.Cache.Paired
open Routes.Joint
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def last (k : ℕ) := if k = 0 then 78 else 94
def ends (k q : ℕ) := if q ≤ 38 then q else if q ≤ 43 then 43 else 52
def base (k q : ℕ) := (limitFor k q 1 + (2^48 - 1)) / 2^48
def highEnds : List (List ℕ) := [[1546577345915456313381221486300, 2274933012707204540703627043851, 3318789934811557083160972963850, 4803811067583481485448447587549, 6901658467348377434006321334683, 9845458017526344021118532103533, 13950035409017722300670327082380, 19638272971914831122046248806876, 27475286566797283412558959118570, 38212554198760144334956129470023, 205785344015094507568808169104245, 2942191245686342755226419804602509], [339711933677583608701880839570, 498473810794692665964272370619, 725607252245489443117438899271, 1048243105267862169411640865765, 1503429662221658105200702448498, 2141470779069226021207502963464, 3030297980261361843278806908401, 4261171071122436317335345818119, 5956078855032777694861525651107, 8277307142277468657961239598257, 44500527763562228304975582157267, 638698227173135551712796107377757], [112285312804771007786237706867, 165270309762260746797012496025, 241329364575907362309989174031, 349736231978489931887354130361, 503204190949477368178199289687, 719062934383137769003298186248, 1020806811064838590203107436432, 1440122415406328794438825351788, 2019532446569617846867201787886, 2815828814762493369795674296047, 15391892899055176439710348309820, 227691006679565948336612560415874]]
def upper (k q : ℕ) :=
  ((highEnds.getD k []).getD (if q ≤ 38 then q-29 else if q ≤ 43 then 10 else 11) 0)

def chargeAt (k q : ℕ) :=
  if q ≤ 28 then unit (base k q)
  else if q ≤ 52 then unit (upper k q)
  else Geo.forecastAt (CodeW.Sheet.own k) q

def totals : List (List ℕ) := [[0, 29848437, 1024329981, 20594999052, 314542635532, 4110416366923, 46913977288398, 488183833730420, 4710626130983050, 22629750607374423, 106010292337924633, 491611442743808398, 2313125424344279421, 11399492987769359691, 56266821679494697154, 241906021039351597306, 916923727562660297756, 2931592964422265633869, 9311470106377312913815, 29392374196525448226844, 92189447260552328778775, 287297827591709420286481, 888966955938427580076687, 2731370505566583005880091, 8269522456437338758873453, 22913117955005848053608940, 59007769544904800742055619, 142980591576144000965608672, 329471278335665126707061417, 1547304543061602575447909989944, 2276525192381306112317046654948, 3322249521365522750864882661359, 4811273937061685323864110342670, 6917618126065673292538460837036, 9879191538649890376017243408393, 14020895298664485079411137151754, 19786241524413360116541108447596, 27774585088608832663223669413134, 40494754684403497157784539382353, 208959990175447730390274413775443, 210214846758220696715097023357655, 212517081974995576174201297764494, 219521477911191729909014848432179, 385305854587009333806579723529732, 3303632588022280599864417906190317, 3972813822879556124520273805008002, 6651185580750992937485492415917376, 17323338989094337056828105610984055, 58607978300970756653585081570938434, 212168257947811978240822390685221748, 761537676075480493726805617388797315, 2848745777360215534242785509933556276, 325676571973806520416641511676147182347, 1098095019183920224264532080816712950939, 1637232494604679001103380475113890652563, 2549269178955454864114284903674809088444, 4232625459271184714750173619027255314205, 7671612160956412454614366626005922044615, 15415015775013042251417170446466857179062, 34221499282783699219408181836586348843933, 82151716757278258214472539972242211792659, 205637967068467496233765747628060575140611, 524082224069001034261363107897418940685515, 1337990092401067356119143721731531083067832, 3395556226383558164245489820800718397404161, 8510542587884522932113599985950266110497537, 21100032741784254583842304943779436069867789, 54504909679535909648113253661399792851053931, 574913962780148566024358694939089263779084353, 59982148450522104249424015556075496257542979427, 6634414412112745492918289641286930128248832045733, 615036026955385523304447256236471741466227350887307, 47306434115428415827012253478657271295029086251634115, 2987982142399821742142700960613381723172112332130382365, 154140123988557539804239252698555000667546127895060488994, 6268739809848355612013586384617366369645483897190827047503, 179374543828523544191024332114583434978635687346916655331895, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376], [0, 9329262, 306023986, 5934358870, 87925451719, 1119316030956, 12485095487179, 127296779119648, 1206189648886737, 5701292641759133, 26318813100915760, 120431177076323854, 559845967902338505, 2728617488402706379, 13334799615101573541, 56806218213564549668, 213525629976517669909, 677496516907109347047, 2136729878012479510357, 6702050265106969651261, 20899592714119235398125, 64781077474786942348810, 199464778879054776440763, 610184347428825473639225, 1839882570184550384965519, 5079085391164539997025702, 13036256682220120648575397, 31492221055678446926457062, 72369689763859334953245086, 339871274072091081439542594690, 498821918721927108930990377710, 726362171117169227323258175895, 1049868786831234905230115779994, 1506901023554937619776188129318, 2148798553128459294934488290351, 3045673692991890408404989154293, 4293255772705938203771806655556, 6021042381851024245226191342046, 8772391403205613360682916706352, 45201775259252258347769382706636, 45574322164955441852742618973638, 46744196436476260452722490958281, 52222186079705259343998665301618, 109352727469264475258992566068036, 846761990488909365665078901896843, 1465245197393913306982793704343008, 4076695496452368409121890765192119, 14659970819992947326842412512700386, 55826571477187746239199962915359325, 209237542011022072932069957771386023, 758374480291045288942376408287499489, 2721760012184521108305865160267123712, 122935230491130448144711536123229047675, 413651488116365982617423235539732878225, 647716614702728621495965494589417306580, 1100831505299735954462810936957044690471, 2086634429806209159586331179457035887775, 4455366227999120807914893015289133554286, 10542908228714064472980552596581138737158, 26768687415679117578144986454224031992280, 70651423654003305232113649230424874105438, 187900080473631292055398523373715097358223, 496763948259913445354517962191453913220094, 1296010949100397469369365159804488891288283, 3331100372306815758877868556707850578390519, 8411737967609849370183511231927108299717542, 20933483902309608196180018273878495801686268, 51425416663361197012401019752280137419137333, 124733215699219493086885555717479986836100414, 298822142211426650128682471145573594848329294, 707409198295079225541918528819213364647004237, 1655624620694801515647099266215804560110597921, 3831459428913675739526296850541715912177249484, 8708280356248668243637735939700432239000028479, 19647098655165377375637035806270255770545080390, 50459165822990161779051733201868606644690190114, 379873581112127995753390307517164183002020162495, 9531953969296616592965219856040011496336797030419, 257066319738665320358718745858300145748174238342087, 5947391910124858248774405588575773614943562305145134, 116319635730561396244827362173666602412684353226361554, 1920718455288356523703000711464334891396165856640413145, 26761359674365048952377792871195815620299077664503038525, 314161105506840953599194495353957010493013309063677988175, 3094772786709298987954978442633944760765757436676259345167, 25293406849067175689078315514116836262390255054421367363541, 167860442507967240724416806930517470050409179511077581561658, 825455506283520907019072776387542233101160235413130135302560, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376], [0, 3139808, 100907114, 1931220067, 3748309772973756, 58772739036945467, 490332438074491879, 2903902436242719618, 13714509973355972426, 54934902052391314860, 193916282193081487231, 618565958966180816859, 1815895926632384040174, 4971759887471666722133, 12822358937357338778748, 31404260032579294213060, 73512121953009648108783, 165279748679259191206011, 358620836033659678918074, 753702836071747713244812, 1539094518992173552797557, 3063723037360445564727587, 5960655035074322336126330, 11370860575737398104436116, 21338668936012063030376604, 39427166149802834592348316, 71842715922389958547177803, 129248504144762901216430769, 230213534423072273995061702, 112690604583321318550819684059, 165980438111954130932106011332, 242571235008890415603383040826, 351910494531626236124559475329, 507025251516405017503233337953, 725814020693197306626611119350, 1032847113227293875591661330354, 1461857594515281448035047900851, 2060005149595852659730056911892, 3092415994671006430712917585602, 15764401290873323774599075375495, 15999214302144392198268951939873, 17030866473568452569163769965821, 22673086285388876968525643102609, 64433985441374597102058119457959, 421365334912855841774301354092719, 1068970998249911355104390624030433, 3838169361099700429466293198088753, 15130106250821156757097113825358262, 59252567317254293585289460613139930, 225325462738801078094521205283048828, 875845937104427919807262264919971888, 5703867131768352275485703028954910337, 133384179831376859847912601639814856982, 431487269230614331428802060431682063439, 680810951156200670151547369550768516618, 1169421698333606187812751878155730877131, 2246766577940535462703268546263486656258, 4868856678667294857317826078845271550949, 11685020503198033903913268057836866708411, 30035445723711081282084577706461913134009, 80045083237531696141058485617697529604476, 214705239660028040124887619064907065555650, 572175864149089337998782433990268187619581, 1504905008387542013218344819968291741084027, 3901057296613790367145365837359946103637307, 9968896132694833212427283392961407709479729, 25515976811420480755296693813620759222653265, 70176066108959257656038948602112783236145095, 265828163818953842591080373433554738917954470, 1843448395051778457646359037652082848259779756, 18760545534603392827224017405479292252578230724, 204907432326208426210279036702093076233516197191, 2159321498859904433779813931733082208434625974874, 21445795366520212759927851974524470522750768325811, 199990267063798644160669198652528711642358636935359, 1749276345339389636380290373219855895989935585545902, 14346302053246348155981888073995574820992283093591767, 110288743725162650168292990553554549357848292445959203, 794456069066488858744382547944445038396071510539909622, 5361410195940717084778756009156105099509477509326681856, 33894478908185066294503055786142262030944957698086621667, 200463817467807608412036177308760635748652579860545020966, 1106029822922699064303929153195676796368254091113674595275, 5659663941477220146548052393109876315234334286178578153654, 26553960608830987138372203612629201171249785567058962266241, 111764361581222205796121456854279163642317059652057641036953, 405377824795337856409984350135894420538430905889575510596586, 1145355704028928020842480905787302563424850263882616783335840, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376, 1606938044258990275541962092341162602522202993782792835301376]]
def cell (k q : ℕ) := (totals.getD k []).getD q 0
def bill (k q : ℕ) := if q ≤ last k then cell k q else 2^200

theorem ok0 : Routes.Joint.check 0 (chargeAt 0) (cell 0) (last 0) initial = true := by decide +kernel
theorem ok1 : Routes.Joint.check 1 (chargeAt 1) (cell 1) (last 1) initial = true := by decide +kernel
theorem ok2 : Routes.Joint.check 2 (chargeAt 2) (cell 2) (last 2) initial = true := by decide +kernel

theorem totals_ok {k : ℕ} (hk : k < 3) :
    Routes.Joint.check k (chargeAt k) (cell k) (last k) initial = true := by
  interval_cases k
  exacts [ok0,ok1,ok2]

theorem priced {k q : ℕ} {x y gap direct : ℕ → ℚ} (h : Law k x y gap direct)
    (hk : k < 3) (hq : 1 ≤ q)
    (hm : ∀ j, 1 ≤ j → j ≤ last k → direct j ≤ chargeAt k j) :
    due q (gap q) (direct q) ≤ unit (bill k q) :=
  h.price_le (show last k < 104 by unfold last; split_ifs <;> decide) hm (totals_ok hk) hq

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch
