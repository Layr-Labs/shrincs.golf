import ShrincsGolfCandidate.Match.PairedGrossRootBudget
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Weight the second moment by each observed branch multiplicity.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 550000
attribute [local instance 10] Classical.propDecidable

namespace Weighted

def fee (i : ℕ) (u : ℚ) := u / (i : ℚ)

theorem fee_nn {u : ℚ} (h : 0 ≤ u) (i : ℕ) : 0 ≤ fee i u :=
  div_nonneg h (by positivity)

theorem bound {u v w : ℚ} {i j : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hi : i = 0 → u = 0) (hj : j = 0 → v = 0) (h : w^2 ≤ u*v) :
    w ≤ (fee i u * j + fee j v * i) / 2 := by
  have E : 0 ≤ (fee i u * j + fee j v * i) / 2 :=
    div_nonneg (add_nonneg (mul_nonneg (fee_nn hu _) (by positivity))
      (mul_nonneg (fee_nn hv _) (by positivity))) (by norm_num)
  apply le_of_sq_le_sq _ E
  by_cases a : i = 0
  · rw [hi a,zero_mul] at h
    exact h.trans (sq_nonneg _)
  by_cases b : j = 0
  · rw [hj b,mul_zero] at h
    exact h.trans (sq_nonneg _)
  have P : (fee i u * j) * (fee j v * i) = u*v := by
    unfold fee
    have hi' : (i : ℚ) ≠ 0 := by exact_mod_cast a
    have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast b
    field_simp
  rw [← P] at h
  exact h.trans (by linarith only [sq_nonneg (fee i u * j - fee j v * i)])

variable {A : Type} [Fintype A]

theorem total {u : A → ℚ} {k : A → ℕ} {w : A → A → ℚ}
    (hu : ∀ i, 0 ≤ u i) (hn : ∀ i, k i = 0 → u i = 0)
    (hw : ∀ i j, w i j ^ 2 ≤ u i * u j) :
    ∑ i, ∑ j, w i j ≤ ∑ i, (∑ j, k j : ℕ) * fee (k i) (u i) := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    bound (hu i) (hu j) (hn i) (hn j) (hw i j)).trans_eq ?_
  simp only [← sum_div,sum_add_distrib]
  conv_lhs => lhs; rhs; rw [sum_comm]
  simp only [← mul_sum, ← sum_mul,Nat.cast_sum]
  ring

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Move an observed opposite branch to its canonical position.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 400000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
variable {q r : ℕ}

def share (p : Factor) : Factor := fun k i j => fee k.size (p k i j)

def tagged (r : ℕ) (rear : Bool) (s : Fin 2) (o : Bits q)
    (p : Factor) (a : Marks q) (x : Fin 8) (v : Pack q) :=
  ask rear s o a x v * ask rear s o a x v *
    cost p rear (obs rear o v) (arrive r a x v)

theorem shift (hr : 2 ≤ r) (rear : Bool) (s : Fin 2) (o : Bits q)
    (p : Factor) (a : Marks q) (x : Fin 8) (v : Pack q) :
    tagged r rear s o p a x (pivotPack x q v) = tagged r rear s o p a 0 v := by
  simp only [tagged,pivot_ask,cost,read_take hr,take_pivot,
    low_hits hr,outer_hits hr,taken_own]

theorem share_eq (hr : 2 ≤ r) (rear : Bool) (s : Fin 2) (o : Bits q)
    (p : Factor) (a : Marks q) (x : Fin 8) (v : Pack q) :
    fee (taken (active a) v x) (tagged r rear s o p a x v) =
      tagged r rear s o (share p) a x v := by
  simp only [tagged,cost,readAt,share,fee,next_hits hr,mul_div_assoc]

theorem left_sum (hr : 2 ≤ r) (rear : Bool) (s : Fin 2) (o : Bits q)
    (p : Factor) (a : Marks q) :
    ∑ y, umean (Pack q) (fun v =>
      tagged r rear s o p a 0 v * (taken (active a) v y : ℚ)) =
      (Gross.total (active a) : ℚ) * twoCost rear s s o a (passive p a) := by
  rw [← umean_sum,← diagonal_eq r rear s o p a 0 hr,diagonalAt,← umean_mul_left]
  refine umean_congr fun v => ?_
  rw [← mul_sum,← Nat.cast_sum,taken_sum,mul_comm]
  rfl

theorem right_sum (hr : 2 ≤ r) (rear : Bool) (s : Fin 2) (o : Bits q)
    (p : Factor) (a : Marks q) :
    ∑ y, umean (Pack q) (fun v =>
      tagged r rear s o p a y v * (taken (active a) v 0 : ℚ)) =
      (Gross.total (active a) : ℚ) * twoCost rear s s o a (passive p a) := by
  rw [← left_sum hr]
  refine sum_congr rfl fun y _ => ?_
  rw [← umean_equiv (pivotPack y q)]
  refine umean_congr fun v => ?_
  rw [shift hr,taken_other]

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A charge using only the two equal-order local laws.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
variable {q r : ℕ} {rear : Bool} {F : Bits q → Charge q} {P Q : Factor}

structure Good (p : Factor) : Prop where
  nn : ∀ k i j, 0 ≤ p k i j
  empty : ∀ k i j, k.size = 0 → p k i j = 0

def Scales (rear : Bool) (F : Bits q → Charge q) (P Q : Factor) :=
  ∀ o a b, F o a b False ^ 2 ≤ cost P rear o a * cost Q rear o b

theorem Good.tag_nn (G : Good P) (r : ℕ) (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v : Pack q) : 0 ≤ tagged r rear s o P a x v :=
  mul_nonneg (mul_self_nonneg _) (G.nn _ _ _)

theorem Good.zero (G : Good P) (hr : 2 ≤ r) (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v : Pack q) (h : taken (active a) v x = 0) :
    tagged r rear s o P a x v = 0 := by
  rw [tagged,cost,G.empty,mul_zero]
  exact (next_hits hr a x v).trans h

theorem coupled_le (A : Good P) (B : Good Q) (h : Scales rear F P Q)
    (hr : 2 ≤ r) (s t : Fin 2) (o : Bits q) (a : Marks q) :
    coupled r rear s t o F a a False ≤
      ((Gross.total (active a) : ℚ) * twoCost rear s s o a (passive (share P) a) +
       (Gross.total (active a) : ℚ) * twoCost rear t t o a (passive (share Q) a)) / 2 := by
  rw [← left_sum hr,← right_sum hr,← sum_add_distrib,Finset.sum_div,coupled]
  refine sum_le_sum fun y _ => ?_
  rw [← umean_add,div_eq_mul_inv,← umean_mul_right]
  refine umean_mono fun v => ?_
  rw [← div_eq_mul_inv,← share_eq hr,← share_eq hr]
  simp only [false_and]
  refine bound (A.tag_nn _ _ _ _ _ _ _) (B.tag_nn _ _ _ _ _ _ _)
    (A.zero hr _ _ _ _ _ _) (B.zero hr _ _ _ _ _ _) ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h _ _ _) (sq_nonneg _)).trans_eq ?_
  unfold tagged
  ring

def pay (rear : Bool) (s : Fin 2) (o : Bits q) (a : Marks q) (p : Factor) :=
  (Gross.total (active a) : ℚ) * tariff rear s s o a (share p)

theorem one_step (A : Good P) (B : Good Q) (h : Scales rear F P Q)
    (hr : 2 ≤ r) (s t : Fin 2) (o : Bits q) (a : Marks q) :
    coupled r rear s t o F a a False ≤ (pay rear s o a P + pay rear t o a Q) / 2 := by
  refine (coupled_le A B h hr s t o a).trans ?_
  have E (w : Fin 2) (p : Factor) (D : Good p) :
      (Gross.total (active a) : ℚ) * twoCost rear w w o a (passive (share p) a)
        ≤ pay rear w o a p := by
    exact mul_le_mul_of_nonneg_left (two_le_cash _ _ _ _ _ _
      (passive_nn (p := share p) (fun k i j => fee_nn (D.nn k i j) _) a)) (by positivity)
  exact div_le_div_of_nonneg_right (add_le_add (E s P A) (E t Q B)) (by norm_num)

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Propagate the conditional upper bound through a full paired block.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 650000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
variable {q n r U : ℕ} {R : Fin n → ℕ} {A B : Factor} {T : Fin 2 → Factor}

def Stands (q U : ℕ) {n : ℕ} (R : Fin n → ℕ) (A : Factor) :=
  ∀ s o (a : Marks q), walk U s s n R a a False ≤ cost A true o a

structure Block (q : ℕ) (A : Factor) (T : Fin 2 → Factor) (B : Factor) : Prop where
  good : Good A
  odd : ∀ i, Good (T i)
  rear : ∀ i o (a : Marks q), pay true i o a A ≤ cost (T i) false o a
  front : ∀ o (a : Marks q), (pay false 0 (fun _ => 0) a (T 0) +
    pay false 1 (fun _ => 0) a (T 1)) / 2 ≤ cost B true o a

theorem Block.odd_le (L : Block q A T B) (H : Stands q U R A) (hr : 2 ≤ r)
    (s : Bool) (i : Fin 2) (o : Bits q) (a : Marks q) :
    rounds r U s s R q i i o a a False ≤ cost (T i) false o a := by
  have K : Scales true (fun _ : Bits q => walk U s s n R) A A :=
    fun z b c => cap_product (walk_cs U s s R b c)
      (walk_nn _ _ _ _ _ _ _) (walk_nn _ _ _ _ _ _ _) (H s z b) (H s z c)
  have E := one_step L.good L.good K (show 2 ≤ r+1 by omega) i i o a
  rw [add_self_div_two] at E
  exact E.trans (L.rear i o a)

theorem Block.scale (L : Block q A T B) (H : Stands q U R A) (hr : 2 ≤ r)
    (s : Bool) (i j : Fin 2) : Scales false (rounds r U s s R q i j) (T i) (T j) := by
  intro o a b
  refine cap_product (rear_cs U s s R (r+1) i j o a b) ?_ ?_
    (L.odd_le H hr s i o a) (L.odd_le H hr s j o b)
  · exact coupled_nn (fun _ x y => walk_nn U s s n R x y) _ _ _ _ _ _ _
  · exact coupled_nn (fun _ x y => walk_nn U s s n R x y) _ _ _ _ _ _ _

theorem average_pair (f : Fin 2 → ℚ) :
    umean (Fin 2 × Fin 2) (fun p => (f p.1 + f p.2) / 2) = (f 0 + f 1) / 2 := by
  rw [umean_prod]
  simp [umean,Fin.sum_univ_two]
  ring

theorem Block.next (L : Block q A T B) (V : Fin (n+1) → ℕ)
    (H : Stands q U (fun i => V i.succ) A) (hr : 2 ≤ V 0) : Stands q U V B := by
  intro s o a
  rw [walk,step_coupled]
  refine le_trans ?_ (L.front o a)
  rw [← average_pair (fun i => pay false i (fun _ => 0) a (T i))]
  exact umean_mono fun p =>
    one_step (L.odd p.1) (L.odd p.2) (L.scale H hr s p.1 p.2) hr _ _ _ _

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Propagate across either 16-leaf opening using observed branches.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
open Pair54.Row.Live (Sample Pop population nextState portion)
variable {q U : ℕ} {r : Fin 15} {s : Bool}

def clean (f : Pop → ℚ) : Prop :=
  (∀ p, 0 ≤ f p) ∧ (∀ p, p 0 = 0 → f p = 0)

def per (f : Pop → ℚ) (p : Pop) := fee (p 0) (f p)

def opening (U : ℕ) (s : Bool) (r : Fin 15) (f : Pop → ℚ) (p : Pop) :=
  ((p 0 + p 1 : ℕ) : ℚ) * Live.High.step U s 2 r p (per f)

def dominates (F : Marks q → Marks q → ℚ) (f : Pop → ℚ) : Prop :=
  ∀ a b, F a b ^ 2 ≤ f (population a) * f (population b)

theorem begin_price (hr : r.val < 14) (d : StartDraw q → Sample q r)
    (hd : ∀ g : Sample q r → ℚ, umean (StartDraw q) (fun u => g (d u)) = umean (Sample q r) g)
    (a : Marks q) (hc : ∀ v, ∑ x, population (nextState r a (d (x,v))) 0 =
      population a 0 + population a 1)
    {F : Marks q → Marks q → ℚ} {f : Pop → ℚ} (C : clean f) (B : dominates F f) :
    avg (fun (v : Fin q → Paired.Start) (x y : Fin 16) =>
      portion U s r a (d (x,v)) ^ 1 * portion U s r a (d (y,v)) ^ 1 *
        F (nextState r a (d (x,v))) (nextState r a (d (y,v)))) ≤
      opening U s r f (population a) := by
  rw [opening, Live.High.step_eq hr,← hd,umean_prod,commute,← umean_mul_left]
  refine umean_mono fun v => ?_
  rw [← umean_mul_left,umean,umean]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let A (x : Fin 16) := population (nextState r a (d (x,v)))
  let Z (x : Fin 16) := portion U s r a (d (x,v))
  let V (x : Fin 16) := Z x ^ 2 * f (A x)
  refine le_trans (total (k := fun x => A x 0) (u := V)
    (fun x => mul_nonneg (sq_nonneg _) (C.1 _)) ?_ ?_) ?_
  · intro x hx
    simp [V,C.2 _ hx]
  · intro x y
    simp only [pow_one,mul_pow]
    refine (mul_le_mul_of_nonneg_left (B _ _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
    unfold V A Z
    ring
  · have H : ∑ x, A x 0 = population a 0 + population a 1 := hc v
    rw [H]
    exact le_of_eq (sum_congr rfl fun x _ => by simp [V,A,Z,per,fee,mul_div_assoc])

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Conservation of direct visits at roots and either 16-leaf opening.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 550000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
open Pair54.Row.Live (population nextState)
variable {q U : ℕ}

theorem first_hit (r : ℕ) (k : Fin 4) (x y : Fin 16) :
    nt r k x.val y.val = 0 ↔ k ≤ 1 ∧ y = x := by
  by_cases h : y = x
  · subst y
    simp only [nt,if_true,and_true]
    exact (by decide : ∀ i : Fin 4, (![0,0,1,2] : Fin 4 → Fin 4) i = 0 ↔ i ≤ 1) k
  have e : y.val ≠ x.val := mt Fin.ext h
  simp only [nt,h,e,if_false,and_false]
  split <;> decide

theorem hits (a : Marks q) (r : ℕ) (v : Fin q → Paired.Start) :
    ∑ x : Fin 16, population (fun i => nt r (a i) x.val (v i).1.val) 0 =
      population a 0 + population a 1 := by
  rw [← active_size]
  simp only [population_of,Gross.total,card_filter,active,first_hit]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : a i ≤ 1 <;> simp [h]

theorem hits0 (a : Marks q) (v : Fin q → Paired.Start) :
    ∑ x, population (nextState 0 a (draw0 (x,v))) 0 =
      population a 0 + population a 1 := hits a 0 v

theorem hits1 (a : Marks q) (v : Fin q → Paired.Start) :
    ∑ x, population (nextState 1 a (draw1 (x,v))) 0 =
      population a 0 + population a 1 := hits a 1 v

theorem roots_hit [NeZero U] (v : Fin q → Fin 64) :
    ∑ x : Fin U, population (beginAt x v) 0 = q := by
  have E (w : Fin 64) (x : Fin U) :
      clsN 0 (w.val % U) x.val = 0 ↔ Fin.ofNat U w.val = x := by
    conv_rhs => rw [← Fin.val_inj]
    change clsN 0 (w.val % U) x.val = 0 ↔ w.val % U = x.val
    unfold clsN
    split_ifs <;> simp_all
  simp only [population_of,Gross.total,card_filter,beginAt,E]
  rw [sum_comm]
  simp

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply the weighted inequality to the two opening steps.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 780000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
open Pair54.Row.Live (population Pop portion)
variable {q U : ℕ}

theorem leaves_sq (U : ℕ) (s t : Bool) (a b : Marks q) :
    leaves U s t a b False ^ 2 ≤
      leaves U s s a a False * leaves U t t b b False := by
  rw [← leaves_eq, ← leaves_eq, ← leaves_eq]
  simp only [ticket,false_and,if_false]
  exact avg_cs _ _

theorem heads_sq (U : ℕ) (s t : Bool) (a b : Marks q) :
    heads U s t a b False ^ 2 ≤
      heads U s s a a False * heads U t t b b False := by
  rw [← heads_eq, ← heads_eq, ← heads_eq]
  simp only [ticket,false_and,if_false]
  exact avg_cs _ _

theorem leaves_nn (U : ℕ) (s t : Bool) (a b : Marks q) :
    0 ≤ leaves U s t a b False := by
  unfold leaves avg
  refine umean_nonneg fun v => umean_nonneg fun x => sum_nonneg fun y _ => ?_
  simp only [false_and,pow_one]
  exact mul_nonneg (mul_nonneg (Live.portion_bounds _ _ _ _).1
    (Live.portion_bounds _ _ _ _).1) (walk_nn _ _ _ _ _ _ _)

theorem heads_nn (U : ℕ) (s t : Bool) (a b : Marks q) :
    0 ≤ heads U s t a b False := by
  unfold heads avg
  refine umean_nonneg fun v => umean_nonneg fun x => sum_nonneg fun y _ => ?_
  simp only [false_and,pow_one]
  exact mul_nonneg (mul_nonneg (Live.portion_bounds _ _ _ _).1
    (Live.portion_bounds _ _ _ _).1) (leaves_nn _ _ _ _ _)

theorem drop (U : ℕ) (v : Fin q → Fin 64) (x y : Fin U) :
    heads U (tag x.val) (tag y.val) (beginAt x v) (beginAt y v) (y = x) ≤
    heads U (tag x.val) (tag y.val) (beginAt x v) (beginAt y v) False := by
  by_cases h : y = x
  · subst y
    rw [← heads_eq,← heads_eq]
    refine umean_mono fun w => umean_mono fun i => sum_le_sum fun j _ => ?_
    have E (f : Faces → ℚ) : ticket (x = x ∧ j = i) (f i) (f j) ≤
        ticket (False ∧ j = i) (f i) (f j) := by
      simp only [ticket,false_and,if_false,true_and]
      by_cases H : j = i
      · rw [if_pos H,H]
        exact mul_self_nonneg _
      rw [if_neg H]
    exact E (facePrice U (tag x.val) (beginAt x v) w)
  rw [show (y = x) = False by simp [h]]

theorem leaves_price {f : Pop → ℚ} (C : clean f)
    (H : ∀ s (a : Marks q), walk U s s 6 start a a False ≤ f (population a))
    (s : Bool) (a : Marks q) :
    leaves U s s a a False ≤ opening U s 1 f (population a) := by
  simp only [leaves,false_and]
  exact begin_price (by decide : (1 : Fin 15).val < 14) draw1 sample1_eq a (hits1 a)
    (F := fun u v => walk U s s 6 start u v False) C
    (fun u v => cap_product (walk_cs _ _ _ _ u v) (walk_nn _ _ _ _ _ _ _)
      (walk_nn _ _ _ _ _ _ _) (H s u) (H s v))

theorem heads_price {f : Bool → Pop → ℚ} (C : ∀ s, clean (f s))
    (H : ∀ s (a : Marks q), leaves U s s a a False ≤ f s (population a))
    (s : Bool) (a : Marks q) :
    heads U s s a a False ≤ opening U s 0 (f s) (population a) := by
  simp only [heads,false_and]
  exact begin_price (by decide : (0 : Fin 15).val < 14) draw0 sample0_eq a (hits0 a)
    (F := fun u v => leaves U s s u v False) (C s)
    (fun u v => cap_product (leaves_sq _ _ _ u v) (leaves_nn _ _ _ _ _)
      (leaves_nn _ _ _ _ _) (H s u) (H s v))

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A weighted root mean for all three owner counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
open Pair54.Row.Live (population Pop seed)
variable {q U : ℕ}

def rootCost (U q : ℕ) (f : Bool → Pop → ℚ) :=
  (q:ℚ) * ((3 * seed U (per (f true)) q 0 + 5 * seed U (per (f false)) q 0) / 8)

theorem one_root [NeZero U] (hu : Pair54.Lane.Route U) (x : Fin U) (g : Pop → ℚ) :
    umean (Fin q → Fin 64) (fun v => g (population (beginAt x v))) = seed U g q 0 := by
  refine (iid (marginal hu x) q (fun a => g (population a))).trans ?_
  simpa only [Live.startMean,zero_add] using Live.seed_eq hu g q 0

theorem root_price [NeZero U] (hu : Pair54.Lane.Route U)
    {f : Bool → Pop → ℚ} (C : ∀ s, clean (f s))
    (H : ∀ s (a : Marks q), heads U s s a a False ≤ f s (population a)) :
    products U q ≤ rootCost U q f := by
  rw [products_eq hu, roots, rootCost,← Live.lane_mean hu,← umean_mul_left]
  refine le_trans (b :=
    umean (Fin q → Fin 64) (fun v => umean (Fin U) fun x =>
      (q:ℚ) * per (f (tag x.val)) (population (beginAt x v)))) ?_ ?_
  · refine umean_mono fun v => ?_
    let u (x : Fin U) := f (tag x.val) (population (beginAt x v))
    let k (x : Fin U) := population (beginAt x v) 0
    rw [umean,umean]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ => drop U v x y).trans ?_
    rw [show (q:ℚ) = ((∑ x, k x : ℕ) : ℚ) from congrArg Nat.cast (roots_hit v).symm]
    exact total (k := k) (u := u) (fun x => (C _).1 _)
      (fun x h => (C _).2 _ h)
      (fun x y => cap_product (heads_sq _ _ _ _ _) (heads_nn _ _ _ _ _) (heads_nn _ _ _ _ _)
        (H _ _) (H _ _))
  · rw [commute]
    refine umean_mono fun x => ?_
    rw [umean_mul_left, one_root hu]
    unfold tag
    by_cases h : x.val / 2 % 8 < 3 <;> simp [h]

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
