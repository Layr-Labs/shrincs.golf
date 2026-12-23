import ShrincsGolfCandidate.Match.PairedGrossBoardPerm
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Draw one leaf per active visitor.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {a b : Marks q} {d : Fin 4}

abbrev Kind := Fin 4 × Fin 4

def colors (a b : Marks q) := gather (active a) (fun i => (a i,b i))

def paint : List Kind → (List Guest → ℚ) → ℚ
  | [],g => g []
  | c::cs,g => umean (Fin 8) fun x => paint cs (fun l => g ((c.1,c.2,x)::l))

theorem paint_eq : ∀ {q : ℕ} (a b : Marks q) (g : List Guest → ℚ),
    umean (Spots q) (fun w => g (board a b w)) = paint (colors a b) g
  | 0,a,b,g => by simp [board,colors,gather,paint,umean_const]
  | q+1,a,b,g => by
    rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (q+1) => Fin 8)), umean_prod]
    by_cases h : active a 0
    · simp only [board,colors,gather_head,if_pos h,paint]
      refine umean_congr fun x => ?_
      exact paint_eq (q := q) (fun i => a i.succ) (fun i => b i.succ) (fun l => g ((a 0,b 0,x)::l))
    simp only [board,colors,gather_head,if_neg h]
    refine Eq.trans ?_ (umean_const (Fin 8) _)
    refine umean_congr fun x => ?_
    exact paint_eq (q := q) (fun i => a i.succ) (fun i => b i.succ) g

def invariant (g : List Guest → ℚ) := ∀ {u v}, u.Perm v → g u = g v

theorem paint_perm {c e : List Kind} (h : c.Perm e) (g : List Guest → ℚ)
    (hg : invariant g) : paint c g = paint e g := by
  induction h generalizing g with
  | nil => rfl
  | cons c _ ih =>
    rw [paint, paint]
    exact umean_congr fun x => ih _ (fun h => hg (h.cons _))
  | swap c d cs =>
    simp only [paint]
    rw [commute]
    refine umean_congr fun u => umean_congr fun v => congrArg (paint cs) ?_
    exact funext fun l => hg (List.Perm.swap _ _ l)
  | trans _ _ h₁ h₂ => exact (h₁ g hg).trans (h₂ g hg)

theorem leaf_paint (h : relation d a b) (hd : d ≤ 1) (rear : Bool)
    (s t : Fin 2) (o : Bits q) (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    mass (orderClass rear a b o) * atLeaf rear s t o a b y g =
      paint (colors a b) (boardPrice rear s t (count8 o a) (count8 o b) y g) := by
  rw [leaf_board h hd,paint_eq]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Canonical multiplicities of the three active classes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {a b : Marks q} {d : Fin 4} {A : Type}

def lineup (d : Fin 4) (x y z : ℕ) : List Kind :=
  List.replicate x (0,d) ++ List.replicate y (1,0) ++ List.replicate z (1,1)

theorem tally_count [DecidableEq A] [BEq A] [LawfulBEq A] (l : List A) (x : A) :
    l.count x = tally (· = x) l := by
  induction l with
  | nil => simp [tally]
  | cons a l ih =>
    by_cases h : a = x <;> simp [List.count_cons,tally,h,ih]

theorem total_if (P : Fin q → Prop) (Q : Prop) :
    total (fun i => P i ∧ Q) = if Q then total P else 0 := by
  by_cases h : Q <;> simp [h,total]

def leftOnly (a : Marks q) (i : Fin q) := a i = 0

def rightOnly (d : Fin 4) (b : Marks q) (i : Fin q) := d = 1 ∧ b i = 0

def neither (a b : Marks q) (i : Fin q) := a i = 1 ∧ b i = 1

theorem color_total (h : relation d a b) (hd : d ≤ 1) (P : Kind → Prop) :
    tally P (colors a b) =
      (if P (0,d) then total (leftOnly a) else 0) +
      (if P (1,0) then total (rightOnly d b) else 0) +
      (if P (1,1) then total (neither a b) else 0) := by
  rw [colors,gather_tally,← total_if,← total_if,← total_if]
  simp only [total, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  specialize h i
  unfold aligned at h
  by_cases E : a i = 0
  · have H : b i = d := by omega
    by_cases D : d = 0
    · simp [leftOnly,rightOnly,neither,active,E,H,D]
    have D' : d = 1 := by omega
    simp [leftOnly,rightOnly,neither,active,E,H,D']
  by_cases B : b i = 0
  · have A : a i = 1 := by omega
    have D : d = 1 := by omega
    simp [leftOnly,rightOnly,neither,active,A,B,D]
  by_cases A : a i = 1
  · have H : b i = 1 := by omega
    simp [leftOnly,rightOnly,neither,active,A,H]
  have V : ¬ a i ≤ 1 := by omega
  simp [leftOnly,rightOnly,neither,active,V,E,A,B]

theorem tally_add (P : A → Prop) (l m : List A) :
    tally P (l ++ m) = tally P l + tally P m := by
  induction l with
  | nil => simp [tally]
  | cons x l ih => simp only [List.cons_append,tally,ih]; omega

theorem tally_rep (P : A → Prop) (x : A) (n : ℕ) :
    tally P (List.replicate n x) = if P x then n else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.replicate_succ,tally,ih]
    split <;> simp

theorem colors_perm (h : relation d a b) (hd : d ≤ 1) :
    (colors a b).Perm (lineup d (total (leftOnly a)) (total (rightOnly d b))
      (total (neither a b))) := by
  refine List.perm_iff_count.mpr fun x => ?_
  rw [tally_count,tally_count,color_total h hd,lineup,tally_add,tally_add,tally_rep,tally_rep,tally_rep]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Normalize each joint price by the incoming order weight.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {a b : Marks q} {d : Fin 4}

def rawCoin (k : Kind) : Coin :=
  ⟨if k.1 = 0 then 1 else 0,if k.2 = 0 then 1 else 0,fun _ => 1⟩

def sameCount (u v : ℕ) : Bonus := fun i j =>
  if u = i ∧ v = j then 1 else 0

def orderWeight (rear : Bool) (cs : List Kind) (i j : ℕ) :=
  if rear then drawCoins (cs.map rawCoin) (sameCount i j) 0 0 else 1

theorem order_weight (h : active a = active b) (rear : Bool) (o : Bits q)
    {cs : List Kind} (hc : (colors a b).Perm cs) :
    mass (orderClass rear a b o) = orderWeight rear cs (count8 o a) (count8 o b) := by
  cases rear
  · simp [mass,orderClass,orderWeight,umean_const]
  let P := fun i => a i = 0
  let Q := fun i => b i = 0
  let W := fun (_ : Fin q) (_ : Fin 2) => (1:ℚ)
  let g := sameCount (count8 o a) (count8 o b)
  have E (z : Bits q) (c : Marks q) :
      zeroBits (fun i => c i = 0) z = count8 z c :=
    (mark_count c (fun _ => 0) 0 z).symm
  have H : mass (orderClass true a b o) = spread P Q W g 0 0 := by
    refine umean_congr fun z => ?_
    simp [orderClass,g,sameCount,W,P,Q,E]
  have G := gather_coins (active a) (fun i => (a i,b i)) rawCoin (coinAt P Q W) g
    (by
      intro i _
      by_cases A : a i = 0 <;> by_cases B : b i = 0 <;>
        simp [coinAt,rawCoin,P,Q,W,A,B]) (by
      intro i ha f
      have hb : ¬active b i := h ▸ ha
      have x : a i ≠ 0 := by unfold active at ha; omega
      have y : b i ≠ 0 := by unfold active at hb; omega
      funext k l
      simp only [Coin.act,coinAt,P,Q,W,x,y,if_false,Nat.add_zero,one_mul]
      ring)
  rw [H,spread_eq,G,orderWeight,if_pos rfl]
  exact congrFun (congrFun (coins_perm (hc.map rawCoin) g) 0) 0

def tableValue (rear : Bool) (s t : Fin 2) (i j : ℕ) (cs : List Kind)
    (y : Fin 8) (g : Prefix → Prefix → ℚ) :=
  paint cs (boardPrice rear s t i j y g) / orderWeight rear cs i j

theorem table_eq (h : relation d a b) (hd : d ≤ 1) (rear : Bool)
    (s t : Fin 2) (o : Bits q) (y : Fin 8) (g : Prefix → Prefix → ℚ)
    {cs : List Kind} (hc : (colors a b).Perm cs) :
    atLeaf rear s t o a b y g =
      tableValue rear s t (count8 o a) (count8 o b) cs y g := by
  rw [tableValue,← order_weight (common_set h hd) rear o hc]
  apply (eq_div_iff (order_pos rear a b o).ne').mpr
  rw [mul_comm,leaf_paint h hd]
  exact paint_perm hc _ fun e => boardPrice_perm e _ _ _ _ _ _ _

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. The price table needs only the current multiplicities.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

open Pair54.Row.Live (population)

variable {q : ℕ} {a b : Marks q} {d : Fin 4}

theorem right_size (d : Fin 4) (b : Marks q) :
    total (rightOnly d b) = if d = 1 then population b 0 else 0 := by
  by_cases e : d = 1
  · rw [if_pos e,population_of]
    exact total_congr fun _ => and_iff_right e
  simp [total,rightOnly,e]

theorem nondirect (h : relation d a b) (hd : d ≤ 1) :
    population a 1 = total (rightOnly d b) + total (neither a b) := by
  have E (i : Fin q) : rightOnly d b i → ¬ neither a b i := by
    unfold rightOnly neither
    omega
  rw [← total_split _ _ E,population_of]
  refine total_congr fun i => ?_
  specialize h i
  unfold aligned at h
  unfold rightOnly neither
  omega

def jointLine (d : Fin 4) (x y z : ℕ) :=
  lineup d x (if d = 1 then y else 0) (z - if d = 1 then y else 0)

theorem line_perm (h : relation d a b) (hd : d ≤ 1) :
    (colors a b).Perm (jointLine d (population a 0) (population b 0) (population a 1)) := by
  rw [jointLine,← right_size, nondirect h hd, Nat.add_sub_cancel_left, population_of]
  exact colors_perm h hd

theorem active_table (h : relation d a b) (hd : d ≤ 1) (rear : Bool)
    (s t : Fin 2) (o : Bits q) (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    atLeaf rear s t o a b y g = tableValue rear s t (count8 o a) (count8 o b)
      (jointLine d (population a 0) (population b 0) (population a 1)) y g :=
  table_eq h hd rear s t o y g (line_perm h hd)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Different target leaves keep the two
-- owners in different low groups. Apply negative dependence to
-- the two monotone background costs under their common draw.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q r : ℕ} {a b : Marks q} {rear : Bool} {F : Bits q → Charge q}

theorem Forecast.far_nn_mean (W : Forecast q rear) (k : Prefix)
    (a b : Marks q) (j : ℕ) (x : Fin 8) :
    0 ≤ umean (Pack q) (background W.far k a b j x) :=
  umean_nonneg fun _ => W.far_nn _ _ _

theorem Forecast.different (W V : Forecast q rear) (ok : Coverage W V F)
    (hr : 2 ≤ r) (o : Bits q) (h : relation 3 a b)
    {y : Fin 8} (hy : y ≠ 0) (v w : Pack q) :
    proceed r rear o F a b y v w ≤
      W.base a (takeAt rear a v 0) * W.slope ^ taken (active b) w y *
        (V.base b (takeAt rear b w 0) * V.slope ^ taken (active a) v y) := by
  let k := takeAt rear a v 0
  let l := takeAt rear b w 0
  let i := taken (active a) v y
  let j := taken (active b) w y
  have D (u : Pick) (hu : u.2.1 = 0) : ¬u.2.1 = y := fun e => hy (e.symm.trans hu)
  have N := negative (fun u : Pick => u.2.1 = 0) (fun u => u.2.1 = y) D q _ _
    (background_grows W.mono k a b j 0) (background_grows V.mono l b a i y)
  refine le_trans (umean_mono ?_) (N.trans ?_)
  · intro z
    have hh := arrive_related hr h 0 y (combined a b y v w z)
    rw [if_neg hy] at hh
    have E := ok.far_bound (obs rear o (combined a b y v w z)) _ _ hh
    rw [projected_left hr rear o W.far h, projected_right hr rear o V.far h] at E
    exact E
  exact mul_le_mul
    (W.far_line h (take_fits rear a v 0) (taken_le _ _ _) 0)
    (V.far_line (flip h) (take_fits rear b w 0) (taken_le _ _ _) y)
    (V.far_nn_mean _ _ _ _ _) (mul_nonneg (W.base_nn _ _) (pow_nonneg W.nonneg _))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Equal target leaves bring two distant
-- owners to the same low group. Their active hit counts at the
-- next level are fixed after drawing the two residual low classes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q r : ℕ} {a b : Marks q} {rear : Bool} {F : Bits q → Charge q}

theorem rest_swap (a b : Marks q) : rest a b = rest b a :=
  funext fun _ => propext and_comm

theorem next_size (hr : 2 ≤ r) (h : relation 3 a b) (v w z : Pack q) (x : Fin 8) :
    total (active (arrive r a x (deal a b v w z))) =
      taken (active a) v x + taken (low a) z x := by
  rw [active_size,next_hits hr,low_hits hr,taken_deal,
    show (fun i => a i = 2) = low a from rfl,low_deal h]

def tandem (p p' : Cross) (k l : Prefix) (i j t : ℕ) :=
  p (l.size+j) k i (l.size+(j+t)) * p' (k.size+i) l j (k.size+(i+t))

theorem Forecast.same_point (W V : Forecast q rear) (ok : Coverage W V F)
    (hr : 2 ≤ r) (o : Bits q) (h : relation 3 a b) (v w z : Pack q) :
    future r rear o F a b 0 (combined a b 0 v w z) ≤
      tandem W.close V.close (takeAt rear a v 0) (takeAt rear b w 0)
        (taken (low a) z 0) (taken (low b) z 0) (taken (rest a b) z 0) := by
  have hx : total (active (arrive r a 0 (combined a b 0 v w z))) =
      taken (active a) v 0 + taken (low a) z 0 :=
    next_size hr h v _ z 0
  have hy : total (active (arrive r b 0 (combined a b 0 v w z))) =
      taken (active b) w 0 + taken (low b) z 0 := by
    rw [combined, swap_deal h (by decide), next_size hr (flip h), taken_own]
  have hh : relation 2 (arrive r a 0 (combined a b 0 v w z))
      (arrive r b 0 (combined a b 0 v w z)) :=
    arrive_related hr h 0 0 _
  have E := ok.near_bound (obs rear o (combined a b 0 v w z)) _ _ hh
  rw [owns, owns, hy, hx, projected_left hr rear o _ h,
    projected_right hr rear o _ h, background, background, rest_swap b a] at E
  exact E

theorem Forecast.same_bin (W V : Forecast q rear) (ok : Coverage W V F)
    (hr : 2 ≤ r) (o : Bits q) (h : relation 3 a b) (v w : Pack q) :
    proceed r rear o F a b 0 v w ≤
      bin (Live.population a 2) fun i => bin (Live.population b 2) fun j =>
        bin (total (rest a b)) (tandem W.close V.close (takeAt rear a v 0) (takeAt rear b w 0) i j) := by
  rw [← residual_three h 0]
  exact umean_mono (W.same_point V ok hr o h v w)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. The diagonal part of the paired middle
-- recurrence is exactly the existing second moment. Only the
-- terms at the first unequal leaf need a new local estimate.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired
  (terminal moments_le moment_step_le pairQ rational)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local instance 10] Classical.propDecidable

variable {q n : ℕ}

def apart (r : ℕ) (f : Charge q) (a : Marks q) :=
  avg fun (v : Fin q → Mid) (x y : Leaves) =>
    if y = x then 0 else
      chance middle r a (x,v) * chance middle r a (y,v) *
      f (seenNext r a (x,v)) (seenNext r a (y,v)) False

theorem same_split (r : ℕ) (f : Charge q) (a : Marks q) (same : Prop) :
    step r f a a same =
      apart r f a + momentStep middle r 2 (fun b => f b b same) a := by
  rw [step, apart, avg, avg, momentStep]
  conv_rhs => rhs; rw [umean_prod, commute]

  rw [← umean_add]
  refine umean_congr fun v => ?_
  rw [← umean_add]
  refine umean_congr fun x => ?_
  let k := seenNext r a (x,v)
  let c := chance middle r a (x,v) ^ 2 * f k k same
  have E : (∑ y : Leaves, if y = x then c else 0) = c := by simp
  change _ = _ + c
  rw [← E, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y = x
  · subst y
    simp only [if_true, and_true, c,k,sq,zero_add]
  simp only [if_false,h,and_false,add_zero]

theorem same_le {r : ℕ} (hr : 2 ≤ r) (f : Charge q) (a : Marks q) (same : Prop)
    (g : Live.Pop → ℚ) (hg : ∀ p, 0 ≤ g p)
    (h : ∀ b, f b b same ≤ g (Live.population b)) :
    step r f a a same ≤ apart r f a + pairQ q 2 g (Live.population a) := by
  rw [same_split]
  exact add_le_add le_rfl (moment_step_le hr (.inr rfl) hg h a)

theorem walk_diagonal (U : ℕ) (s t : Bool) :
    ∀ n (R : Fin n → ℕ) (a : Marks q),
      walk U s t n R a a False =
        walk U s t n R a a True + moments 2 (terminal 2) n (fun _ => middle) R a
  | 0, R, a => by
    have ha : relation 0 a a := fun i => Or.inl ⟨rfl,Fin.zero_le _⟩
    rw [walk, end_eq _ _ _ ha, end_eq _ _ _ ha, moments]
    simp
  | n+1, R, a => by
    rw [walk, same_split, same_split, moments, add_assoc]
    congr 1
    unfold momentStep
    rw [← umean_add]
    refine umean_congr fun z => ?_
    dsimp only
    rw [walk_diagonal U s t n, mul_add]

theorem walk_full_le (U : ℕ) (s t : Bool) (R : Fin n → ℕ)
    (hR : ∀ i, 2 ≤ R i) (a : Marks q) :
    walk U s t n R a a False ≤
      walk U s t n R a a True + rational q 2 n (Live.population a) := by
  rw [walk_diagonal]
  exact add_le_add le_rfl (moments_le (.inr rfl) n R hR a)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Cauchy bounds for suffixes with
-- different prefixes, plus conditional joint digit prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

variable {q n : ℕ} {A B : Type} [Fintype A] [Fintype B]

theorem mean_cs (f g : A → ℚ) :
    (umean A fun v => f v * g v) ^ 2 ≤
      (umean A fun v => f v * f v) * (umean A fun v => g v * g v) := by
  let F v := f v * f v
  let G v := g v * g v
  let H v := f v * g v
  have E (w : A × A) :
      H w.1 * H w.2 + H w.1 * H w.2 ≤ F w.1 * G w.2 + G w.1 * F w.2 := by
    unfold F G H
    nlinarith only [sq_nonneg (f w.1 * g w.2 - g w.1 * f w.2)]
  have K := umean_mono E
  rw [umean_add, umean_add, umean_prod_mul H H, umean_prod_mul F G, umean_prod_mul G F,
    mul_comm (umean A G)] at K
  change umean A H ^ 2 ≤ umean A F * umean A G
  rw [sq]
  linarith only [K]

def lump (f : (Fin q → A) → B → ℚ) (v : Fin q → A) := ∑ x, f v x

theorem avg_product (f g : (Fin q → A) → B → ℚ) :
    avg (fun v x y => f v x * g v y) =
      (umean (Fin q → A) fun v => lump f v * lump g v) / Fintype.card B := by
  unfold avg umean lump
  simp only [← mul_sum, ← sum_mul, ← sum_div]
  rw [div_right_comm]

theorem avg_cs (f g : (Fin q → A) → B → ℚ) :
    avg (fun v x y => f v x * g v y) ^ 2 ≤
      avg (fun v x y => f v x * f v y) * avg (fun v x y => g v x * g v y) := by
  rw [avg_product, avg_product, avg_product, div_pow, div_mul_div_comm,
    ← sq (Fintype.card B : ℚ)]
  exact div_le_div_of_nonneg_right (mean_cs _ _) (sq_nonneg _)

theorem walk_cs (U : ℕ) (s t : Bool) (R : Fin n → ℕ) (a b : Marks q) :
    walk U s t n R a b False ^ 2 ≤
      walk U s s n R a a False * walk U t t n R b b False := by
  rw [← walk_eq, ← walk_eq, ← walk_eq]
  simp only [ticket, false_and, if_false]
  exact avg_cs _ _

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Cauchy only on the remaining outside
-- visitors. Average both low-class counts exactly after transferring
-- each opposite group's known hits into its geometric factor.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q r : ℕ} {a b : Marks q} {rear : Bool} {F : Bits q → Charge q}

theorem bin_cs (n : ℕ) {f g : ℕ → ℚ} {u w : ℚ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hf : bin n (fun i => f i ^ 2) ≤ u^2) (hg : bin n (fun i => g i ^ 2) ≤ w^2) :
    bin n (fun i => f i * g i) ≤ u*w := by
  let P := fun _ : Fin n => True
  have E (t : ℕ → ℚ) : umean (Pack n) (fun v => t (taken P v 0)) = bin n t := by
    rw [taken_bin, show total P = n by simp [total,P]]
  have H := mean_cs (fun v => f (taken P v 0)) (fun v => g (taken P v 0))
  rw [E (fun i => f i * g i), E (fun i => f i * f i), E (fun i => g i * g i)] at H
  simp only [← sq] at H
  have K := H.trans (mul_le_mul hf hg (bin_nn fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at K
  exact le_of_sq_le_sq K (mul_nonneg hu hw)

def Forecast.share (W : Forecast q rear) (a : Marks q) (k : Prefix) (i : ℕ) :=
  W.square k i (Live.population a 3) * W.slope^i * W.slope^k.size

theorem Forecast.share_mean (W : Forecast q rear) (a : Marks q) (k : Prefix) :
    bin (Live.population a 2) (W.share a k) = W.meet a k * W.slope^k.size :=
  bin_scale _ _ _

theorem in_range {k : Prefix} (h : relation 3 a b) (hk : fitting b k)
    {j : ℕ} (hj : j ≤ Live.population b 2) :
    k.size+j+total (rest a b) ≤ Live.population a 3 := by
  rw [outer_size h,low_sizes]
  exact Nat.add_le_add_right (Nat.add_le_add hk.2 hj) _

theorem Forecast.tandem_le (W V : Forecast q rear) (ok : Coverage W V F) (h : relation 3 a b)
    {k l : Prefix} (hk : fitting a k) (hl : fitting b l)
    {i j : ℕ} (hi : i ≤ Live.population a 2) (hj : j ≤ Live.population b 2) :
    bin (total (rest a b)) (tandem W.close V.close k l i j) ≤ W.share a k i * V.share b l j := by
  have E := W.major_sq k i _ (l.size+j) _ hk.1 (fit_size hk hi) (in_range h hl hj)
  have D := V.major_sq l j _ (k.size+i) _ hl.1 (fit_size hl hj) (in_range (flip h) hk hi)
  rw [rest_swap b a] at D
  have P := bin_cs (total (rest a b))
    (mul_nonneg (W.square_nn _ _ _) (pow_nonneg W.nonneg _))
    (mul_nonneg (V.square_nn _ _ _) (pow_nonneg V.nonneg _)) E D
  refine le_trans (le_of_eq ?_) (le_trans P (le_of_eq ?_))
  · refine bin_congr _ fun t _ => ?_
    simp only [tandem, Nat.add_assoc]
  simp only [Forecast.share,pow_add,ok.equal]
  ring

theorem Forecast.same_leaf (W V : Forecast q rear) (ok : Coverage W V F)
    (hr : 2 ≤ r) (o : Bits q) (h : relation 3 a b) (v w : Pack q) :
    proceed r rear o F a b 0 v w ≤
      W.meet a (takeAt rear a v 0) * W.slope ^ taken (active a) v 0 *
        (V.meet b (takeAt rear b w 0) * V.slope ^ taken (active b) w 0) := by
  let k := takeAt rear a v 0
  let l := takeAt rear b w 0
  refine (W.same_bin V ok hr o h v w).trans ?_
  have E : (bin (Live.population a 2) fun i => bin (Live.population b 2)
        (fun j => W.share a k i * V.share b l j)) =
      W.meet a k * W.slope^k.size * (V.meet b l * V.slope^l.size) := by
    simp only [bin_left,bin_scale, W.share_mean, V.share_mean]
  refine le_trans ?_ E.le
  exact bin_mono _ fun i hi => bin_mono _ fun j hj =>
    W.tandem_le V ok h (take_fits rear a v 0) (take_fits rear b w 0) hi hj

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Only one active group occurs in each
-- resulting scalar estimate. The two sides can now use different
-- local rates and different target order bits.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q r : ℕ} {a b : Marks q} {rear : Bool} {F : Bits q → Charge q}

def Forecast.main (W : Forecast q rear) (s : Fin 2) (o : Bits q) (a : Marks q) (v : Pack q) :=
  ask rear s o a 0 v * W.base a (takeAt rear a v 0)

def Forecast.touch (W : Forecast q rear) (s : Fin 2) (o : Bits q) (a : Marks q) (v : Pack q) :=
  ask rear s o a 0 v * W.meet a (takeAt rear a v 0) * W.slope ^ taken (active a) v 0

def Forecast.price (W : Forecast q rear) (s : Fin 2) (o : Bits q) (a : Marks q) :=
  estimate W.slope (W.main s o a) (W.touch s o a) (taken (active a))

theorem Forecast.main_nn (W : Forecast q rear) (s : Fin 2) (o : Bits q)
    (a : Marks q) (v : Pack q) : 0 ≤ W.main s o a v :=
  mul_nonneg (ask_nonneg _ _ _ _ _ _) (W.base_nn _ _)

theorem Forecast.for_leaf (W V : Forecast q rear) (ok : Coverage W V F) (hr : 2 ≤ r)
    (s t : Fin 2) (o : Bits q) (h : relation 3 a b) (y : Fin 8) (v w : Pack q) :
    ask rear s o a 0 v * ask rear t o b 0 w * proceed r rear o F a b y v w ≤
      tilted W.slope (W.main s o a v) (W.touch s o a v) (taken (active a) v) y *
      tilted W.slope (V.main t o b w) (V.touch t o b w) (taken (active b) w) y := by
  have E := mul_nonneg (ask_nonneg rear s o a 0 v) (ask_nonneg rear t o b 0 w)
  by_cases e : y = 0
  · subst y
    refine le_trans (mul_le_mul_of_nonneg_left (W.same_leaf V ok hr o h v w) E) (le_of_eq ?_)
    simp only [tilted,if_true,Forecast.touch]
    ring
  refine le_trans (mul_le_mul_of_nonneg_left (W.different V ok hr o h e v w) E) (le_of_eq ?_)
  simp only [tilted,if_neg e,Forecast.main,ok.equal]
  ring

theorem Forecast.pair (W V : Forecast q rear) (ok : Coverage W V F) (hr : 2 ≤ r)
    (s t : Fin 2) (o : Bits q) (h : relation 3 a b) :
    coupled r rear s t o F a b False ≤ (W.price s o a).inner (V.price t o b) := by
  rw [coupled_deal _ _ _ _ _ _ h (by decide)]
  rw [price,price,← ok.equal]
  refine le_trans ?_ (tilt_mean W.ge (W.main_nn s o a) (V.main_nn t o b)
    (W.touch s o a) (V.touch t o b) (taken (active a)) (taken (active b)))
  exact sum_le_sum fun y _ => umean_mono fun v => umean_mono fun w =>
    W.for_leaf V ok hr s t o h y v w

theorem Forecast.separated (W V : Forecast q rear) (ok : Coverage W V F) (hr : 2 ≤ r)
    (s t : Fin 2) (o : Bits q) (h : relation 3 a b)
    {u w : ℚ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (ha : (W.price s o a).inner (W.price s o a) ≤ u^2)
    (hb : (V.price t o b).inner (V.price t o b) ≤ w^2) :
    coupled r rear s t o F a b False ≤ u*w :=
  (W.pair V ok hr s t o h).trans (inner_le hu hw ha hb)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Bound the three squared scalar rates
-- with the existing ordered front and rear trial tables.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live (Pop population)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q r : ℕ} {a b : Marks q} {rear : Bool} {F : Bits q → Charge q}

def Forecast.plain (W : Forecast q rear) (p : Pop) (k : Prefix) :=
  bin (p 2) fun i => W.line k i (p 3)

def Forecast.shifted (W : Forecast q rear) (p : Pop) (k : Prefix) :=
  W.plain p k * W.slope^(p 0+p 1-k.size)

def Forecast.together (W : Forecast q rear) (p : Pop) (k : Prefix) :=
  (bin (p 2) fun i => W.square k i (p 3) * W.slope^i) * W.slope^k.size

def Forecast.scalar (W : Forecast q rear) (s : Fin 2) (x : ℕ) (p : Pop) : Estimate :=
  let f := cash rear s x (p 0) (p 1)
  ⟨f (W.plain p), f (W.shifted p), f (W.together p)⟩

theorem Forecast.price_eq (W : Forecast q rear) (s : Fin 2) (o : Bits q) (a : Marks q) :
    W.price s o a =
      ⟨oneCost rear s o a (W.plain (population a)),
       oneCost rear s o a (W.shifted (population a)),
       oneCost rear s o a (W.together (population a))⟩ := by
  rw [price,estimate]
  congr 1
  · refine umean_congr fun v => ?_
    simp only [main,shifted,taken_misses,active_size,mul_assoc]
    rfl
  · refine umean_congr fun v => ?_
    rw [touch,mul_assoc]
    rfl

theorem scalar_sq (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (g : Prefix → ℚ) (hg : ∀ i, 0 ≤ g i) :
    oneCost rear s o a g * oneCost rear s o a g ≤
      cash rear s (count8 o a) (population a 0) (population a 1) g *
        cash rear s (count8 o a) (population a 0) (population a 1) g := by
  apply mul_self_le_mul_self _ (one_le_cash rear s o a g hg)
  exact umean_nonneg fun v => mul_nonneg (ask_nonneg _ _ _ _ _ _) (hg _)

theorem Forecast.price_bound (W : Forecast q rear) (s : Fin 2) (o : Bits q)
    (a : Marks q) :
    (W.price s o a).inner (W.price s o a) ≤
      (W.scalar s (count8 o a) (population a)).inner (W.scalar s (count8 o a) (population a)) := by
  rw [price_eq]
  have A (k : Prefix) : 0 ≤ W.plain (population a) k := W.base_nn a k
  have B (k : Prefix) : 0 ≤ W.shifted (population a) k :=
    mul_nonneg (A k) (pow_nonneg W.nonneg _)
  have C (k : Prefix) : 0 ≤ W.together (population a) k :=
    mul_nonneg (W.meet_nn a k) (pow_nonneg W.nonneg _)
  exact add_le_add (add_le_add (scalar_sq rear s o a _ C)
      (mul_le_mul_of_nonneg_left (scalar_sq rear s o a _ A) (by norm_num : (0:ℚ) ≤ 6)))
    (scalar_sq rear s o a _ B)

def Forecast.upper (W : Forecast q rear) (s : Fin 2) (x : ℕ) (p : Pop) (z : ℚ) :=
  0 ≤ z ∧ (W.scalar s x p).inner (W.scalar s x p) ≤ z ^ 2

theorem Forecast.separated_cash (W V : Forecast q rear) (ok : Coverage W V F) (hr : 2 ≤ r)
    (s t : Fin 2) (o : Bits q) (h : relation 3 a b) {u w : ℚ}
    (hu : W.upper s (count8 o a) (population a) u)
    (hw : V.upper t (count8 o b) (population b) w) :
    coupled r rear s t o F a b False ≤ u*w :=
  W.separated V ok hr s t o h hu.1 hw.1 ((W.price_bound s o a).trans hu.2)
    ((V.price_bound t o b).trans hw.2)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. One distant-owner bound for the whole
-- ordered middle block. Each side uses its own target-bit table.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live (Pop population)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 120000

variable {q r : ℕ} {a b : Marks q} {f : Charge q}

def remainder (r : ℕ) (f : Charge q) (s t : Fin 2) (o : Bits q) :=
  coupled (r+1) true s t o (fun _ => f)

theorem rear_far (W : Forecast q true) (hr : 2 ≤ r)
    (ok : Coverage W W (fun _ => f)) (s t : Fin 2) (o : Bits q)
    (h : relation 3 a b) {u v : ℚ}
    (hu : W.upper s (count8 o a) (population a) u)
    (hv : W.upper t (count8 o b) (population b) v) :
    remainder r f s t o a b False ≤ u*v :=
  W.separated_cash W ok (by omega : 2 ≤ r+1) s t o h hu hv

def coverFront (r : ℕ) (f : Charge q) (W : Fin 2 → Forecast q false) :=
  ∀ s t, Coverage (W s) (W t) (remainder r f s t)

theorem step_far (W : Fin 2 → Forecast q false) (hr : 2 ≤ r)
    (ok : coverFront r f W) (h : relation 3 a b) {u v : Fin 2 → ℚ}
    (hu : ∀ s, (W s).upper s (count8 (fun _ => 0) a) (population a) (u s))
    (hv : ∀ t, (W t).upper t (count8 (fun _ => 0) b) (population b) (v t)) :
    step r f a b False ≤ umean (Fin 2) u * umean (Fin 2) v := by
  rw [step_coupled, ← umean_prod_mul]
  change umean (Fin 2 × Fin 2) (fun p => coupled r false p.1 p.2 (fun _ => 0)
    (remainder r f p.1 p.2) a b False) ≤ _
  refine umean_mono fun p => ?_
  exact (W p.1).separated_cash (W p.2) (ok p.1 p.2) hr p.1 p.2 (fun _ => 0)
    h (hu p.1) (hv p.2)

theorem step_limit (W : Fin 2 → Forecast q false) (hr : 2 ≤ r)
    (ok : coverFront r f W) (h : relation 3 a b) {u v : Fin 2 → ℚ} {m n : ℚ}
    (hu : ∀ s, (W s).upper s (count8 (fun _ => 0) a) (population a) (u s))
    (hv : ∀ t, (W t).upper t (count8 (fun _ => 0) b) (population b) (v t))
    (hm : (u 0 + u 1) / 2 ≤ m) (hn : (v 0 + v 1) / 2 ≤ n) :
    step r f a b False ≤ m*n := by
  have E (w : Fin 2 → ℚ) : umean (Fin 2) w = (w 0+w 1)/2 := by
    rw [umean,Fin.sum_univ_two,Fintype.card_fin,Nat.cast_ofNat]
  rw [← E] at hm hn
  have U := umean_nonneg fun s => (hu s).1
  have V := umean_nonneg fun t => (hv t).1
  exact (step_far W hr ok h hu hv).trans (mul_le_mul hm hn V (U.trans hm))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
