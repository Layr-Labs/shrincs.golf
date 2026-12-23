import ShrincsGolfCandidate.Match.PairedGrossPair
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Owners in distinct groups with the same
-- low residue have two shared residual classes. A hit from the
-- opposite active group now contributes to class one.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q r : ℕ} {a b : Marks q}

def common (a b : Marks q) (i : Fin q) := a i = 2 ∧ b i = 2

theorem common_swap (a b : Marks q) : common a b = common b a :=
  funext fun _ => propext and_comm

theorem common_rest (a b : Marks q) : ∀ i, common a b i → ¬rest a b i := by
  intro i
  unfold common rest
  omega

theorem common_residual {i : Fin q} (h : common a b i) : residual a b i := by
  unfold common at h
  unfold residual
  omega

theorem twin_low (h : relation 2 a b) (i : Fin q) :
    a i = 2 ↔ active b i ∨ common a b i := by
  specialize h i
  unfold active common
  unfold aligned at h
  omega

theorem twin_rest (h : relation 2 a b) (i : Fin q) :
    a i = 3 ↔ rest a b i := by
  specialize h i
  unfold rest
  unfold aligned at h
  omega

theorem twin_partition (h : relation 2 a b) :
    Live.population a 2 = total (active b) + total (common a b) ∧
    Live.population a 3 = total (rest a b) := by
  constructor
  · rw [population_of, total_congr (twin_low h)]
    apply total_split
    intro i
    unfold active common
    omega
  · rw [population_of, total_congr (twin_rest h)]

theorem twin_hits (hr : 2 ≤ r) (h : relation 2 a b) (v w z : Pack q) (x : Fin 8) :
    Live.population (arrive r a x (deal a b v w z)) 1 =
      taken (active b) w x + taken (common a b) z x := by
  have E : ∀ i, active b i → ¬common a b i := by
    intro i
    unfold active common
    omega
  have A : taken (active b) (deal a b v w z) x = taken (active b) w x := by
    rw [swap_deal h (by decide),taken_deal]
  have B : taken (common a b) (deal a b v w z) x = taken (common a b) z x :=
    taken_congr (fun _ => Iff.rfl) (fun i hi => deal_residual v w z i (common_residual hi)) x
  rw [low_hits hr,← A,← B,← taken_split _ _ E]
  exact taken_congr (twin_low h) (fun _ _ => rfl) x

theorem twin_back (hr : 2 ≤ r) (h : relation 2 a b) (v w z : Pack q) (x : Fin 8) :
    Live.population (arrive r a x (deal a b v w z)) 2 = taken (rest a b) z x := by
  rw [outer_hits hr]
  exact taken_congr (twin_rest h) (fun i hi =>
    deal_residual v w z i (rest_residual ((twin_rest h i).mp hi))) x

def side (p : Factor) (a b : Marks q) (k : Prefix) (j : ℕ) (x : Fin 8) (v : Pack q) :=
  p k (j + taken (common a b) v x) (taken (rest a b) v x)

theorem side_proj (hr : 2 ≤ r) (rear : Bool) (o : Bits q)
    (p : Factor) (h : relation 2 a b) (v w z : Pack q) (x : Fin 8) :
    cost p rear (obs rear o (deal a b v w z)) (arrive r a x (deal a b v w z)) =
      side p a b (takeAt rear a v x) (taken (active b) w x) x z := by
  rw [cost,read_take hr,take_deal,twin_hits hr h,twin_back hr h]
  rfl

theorem side_grows {p : Factor} (hp : rising p)
    (a b : Marks q) (k : Prefix) (j : ℕ) (x : Fin 8) :
    grows (fun u : Pick => u.2.1 = x) (side p a b k j x) := by
  intro v w h
  exact hp _ _ _ _ _ (Nat.add_le_add_left (taken_grows _ _ h) _) (taken_grows _ _ h)

def sidePrice (p : Factor) (a b : Marks q) (k : Prefix) (j : ℕ) :=
  bin (total (common a b)) fun u => bin (total (rest a b)) (p k (j+u))

theorem side_mean (p : Factor) (a b : Marks q) (k : Prefix) (j : ℕ) (x : Fin 8) :
    umean (Pack q) (side p a b k j x) = sidePrice p a b k j :=
  disjoint_hits _ _ (common_rest a b) x x (fun u v => p k (j+u) v)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Conditional price when the current
-- owner distance is two. Integrate both remaining classes before
-- averaging the two active groups.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q r : ℕ} {a b : Marks q} {rear : Bool} {F : Bits q → Charge q}

abbrev CommonPrice := Prefix → Prefix → ℕ → ℕ → ℚ

def sharedPrice (p : CommonPrice) (rear : Bool) (o : Bits q) (a b : Marks q) :=
  p (readAt rear o a) (readAt rear o b)
    (Live.population a 1 - Live.population b 0) (Live.population a 2)

structure Gap (q : ℕ) (rear : Bool) (F : Bits q → Charge q) where
  left : Factor
  right : Factor
  same : CommonPrice
  left_inc : rising left
  right_inc : rising right
  distant : ∀ o a b, relation 3 a b →
    F o a b False ≤ cost left rear o a * cost right rear o b
  next : ∀ o a b, relation 1 a b →
    F o a b False ≤ sharedPrice same rear o a b

def Gap.commonPrice (G : Gap q rear F) (a b : Marks q) (k l : Prefix) :=
  bin (total (common a b)) fun u => bin (total (rest a b)) (G.same k l u)

theorem Gap.same_leaf (G : Gap q rear F) (hr : 2 ≤ r) (o : Bits q)
    (h : relation 2 a b) (v w : Pack q) :
    proceed r rear o F a b 0 v w ≤
      G.commonPrice a b (takeAt rear a v 0) (takeAt rear b w 0) := by
  rw [proceed,commonPrice,← disjoint_hits _ _ (common_rest a b) 0 0]
  refine umean_mono fun z => ?_
  have E : relation 1 (arrive r a 0 (combined a b 0 v w z))
      (arrive r b 0 (combined a b 0 v w z)) :=
    arrive_related hr h 0 0 _
  have B := G.next (obs rear o (combined a b 0 v w z)) _ _ E
  refine le_trans B (le_of_eq ?_)
  rw [sharedPrice,combined,read_take hr,read_take hr,take_deal,twin_hits hr h,
    twin_back hr h, next_hits hr, swap_deal h (by decide),take_deal,take_pivot,
    taken_deal,Nat.add_sub_cancel_left]

theorem Gap.different (G : Gap q rear F) (hr : 2 ≤ r) (o : Bits q)
    (h : relation 2 a b) {y : Fin 8} (hy : y ≠ 0) (v w : Pack q) :
    proceed r rear o F a b y v w ≤
      sidePrice G.left a b (takeAt rear a v 0) (taken (active b) w y) *
      sidePrice G.right b a (takeAt rear b w 0) (taken (active a) v y) := by
  let k := takeAt rear a v 0
  let l := takeAt rear b w 0
  let i := taken (active a) v y
  let j := taken (active b) w y
  have D (u : Pick) (hu : u.2.1 = 0) : ¬u.2.1 = y := fun e => hy (e.symm.trans hu)
  rw [← side_mean _ _ _ _ _ 0, ← side_mean _ _ _ _ _ y]
  refine le_trans (umean_mono ?_) (negative _ _ D q _ _
    (side_grows G.left_inc a b k j 0) (side_grows G.right_inc b a l i y))
  intro z
  have E := arrive_related hr h 0 y (combined a b y v w z)
  rw [if_neg hy] at E
  refine le_trans (G.distant (obs rear o (combined a b y v w z)) _ _ E) (le_of_eq ?_)
  rw [combined]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [side_proj hr _ _ _ h, taken_other]
  · rw [swap_deal h (by decide), side_proj hr _ _ _ (flip h),take_pivot]

def Gap.project (G : Gap q rear F) (a b : Marks q) (y : Fin 8)
    (k l : Prefix) (i j : ℕ) :=
  if y = 0 then G.commonPrice a b k l else
    sidePrice G.left a b k j * sidePrice G.right b a l i

theorem Gap.project_le (G : Gap q rear F) (hr : 2 ≤ r) (o : Bits q)
    (h : relation 2 a b) (y : Fin 8) (v w : Pack q) :
    proceed r rear o F a b y v w ≤
      G.project a b y (takeAt rear a v 0) (takeAt rear b w 0)
        (taken (active a) v y) (taken (active b) w y) := by
  by_cases e : y = 0
  · subst y
    rw [project,if_pos rfl]
    exact G.same_leaf hr o h v w
  rw [project,if_neg e]
  exact G.different hr o h e v w


def dualCost (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (y : Fin 8) (g : Prefix → ℕ → ℚ) :=
  umean (Pack q) fun v =>
    ask rear s o a 0 v * g (takeAt rear a v 0) (taken (active a) v y)

theorem Gap.charge_le (G : Gap q rear F) (hr : 2 ≤ r) (s t : Fin 2)
    (o : Bits q) (h : relation 2 a b) :
    coupled r rear s t o F a b False ≤
      ∑ y, dualCost rear s o a y fun k i => dualCost rear t o b y fun l j =>
        G.project a b y k l i j := by
  rw [coupled_deal _ _ _ _ _ _ h (by decide)]
  simp only [dualCost]
  refine sum_le_sum fun y _ => umean_mono fun v => ?_
  rw [← umean_mul_left]
  refine umean_mono fun w => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (G.project_le hr o h y v w)
    (mul_nonneg (ask_nonneg _ _ _ _ _ _) (ask_nonneg _ _ _ _ _ _))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Only the number of active misses is
-- needed when each increase has a uniform linear majorant.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

structure Chord where
  start : ℚ
  slope : ℚ
  start_nn : 0 ≤ start
  slope_nn : 0 ≤ slope

def Chord.atCount (C : Chord) (n : ℕ) := C.start + C.slope*n

def Chord.covers (C : Chord) (n : ℕ) (f : ℕ → ℚ) :=
  ∀ j, j ≤ n → 0 ≤ f j ∧ f j ≤ C.atCount j

theorem Chord.at_nn (C : Chord) (n : ℕ) : 0 ≤ C.atCount n :=
  add_nonneg C.start_nn (mul_nonneg C.slope_nn (Nat.cast_nonneg _))

theorem Chord.sum (C D : Chord) (v w : Fin 8 → ℕ) (S : Finset (Fin 8)) :
    (∑ y ∈ S, C.atCount (w y) * D.atCount (v y)) + C.start * D.start ≤
      S.card * (C.start * D.start) +
        C.atCount (∑ y ∈ S, w y) * D.atCount (∑ y ∈ S, v y) := by
  induction S using Finset.induction_on with
  | empty => simp [atCount]
  | @insert y S hy ih =>
    rw [sum_insert hy, sum_insert hy, sum_insert hy, card_insert_of_notMem hy,
      Nat.cast_add, Nat.cast_one, add_assoc]
    refine le_trans (add_le_add le_rfl ih) ?_
    have m := mul_nonneg C.slope_nn D.slope_nn
    have X := mul_nonneg m (mul_nonneg (Nat.cast_nonneg (α := ℚ) (w y))
      (Nat.cast_nonneg (∑ i ∈ S, v i)))
    have Y := mul_nonneg m (mul_nonneg (Nat.cast_nonneg (α := ℚ) (v y))
      (Nat.cast_nonneg (∑ i ∈ S, w i)))
    simp only [atCount,Nat.cast_add]
    linarith only [X,Y]

theorem Chord.bound (C D : Chord) (v w : Fin 8 → ℕ) {f g : ℕ → ℚ}
    (hc : C.covers (misses w) f) (hd : D.covers (misses v) g) :
    (∑ y ∈ univ.erase 0, f (w y) * g (v y)) ≤
      6 * (C.start * D.start) + C.atCount (misses w) * D.atCount (misses v) := by
  let S := (univ : Finset (Fin 8)).erase 0
  have E := C.sum D v w S
  rw [show S.card = 7 by decide, Nat.cast_ofNat] at E
  refine le_trans (b := ∑ y ∈ S, C.atCount (w y) * D.atCount (v y)) ?_ ?_
  · refine sum_le_sum fun y hy => ?_
    have H (z : Fin 8 → ℕ) : z y ≤ misses z :=
      single_le_sum (f := z) (fun _ _ => Nat.zero_le _) hy
    exact mul_le_mul (hc _ (H w)).2 (hd _ (H v)).2 (hd _ (H v)).1 (C.at_nn _)
  · change _ ≤ 6 * (C.start * D.start) +
      C.atCount (∑ y ∈ S, w y) * D.atCount (∑ y ∈ S, v y)
    linarith only [E]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Reduce shared-low transitions to two
-- nested scalar trial laws. Both the common leaf and the sum of
-- different leaves have bounds conditional only on the prefixes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live (Pop population)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000

variable {q r : ℕ} {a b : Marks q} {rear : Bool} {F : Bits q → Charge q}

abbrev Price2 := Prefix → Prefix → ℚ

def Gap.allows (G : Gap q rear F) (a b : Marks q) (P : Price2) :=
  ∀ k l, fitting a k → fitting b l →
    ∃ C D : Chord,
      C.covers (total (active b) - l.size) (sidePrice G.left a b k) ∧
      D.covers (total (active a) - k.size) (sidePrice G.right b a l) ∧
      G.commonPrice a b k l + 6 * (C.start * D.start) +
        C.atCount (total (active b) - l.size) *
          D.atCount (total (active a) - k.size) ≤ P k l

theorem Gap.all_le (G : Gap q rear F) {P : Price2} (ok : G.allows a b P) (v w : Pack q) :
    (∑ y, G.project a b y (takeAt rear a v 0) (takeAt rear b w 0)
      (taken (active a) v y) (taken (active b) w y)) ≤
      P (takeAt rear a v 0) (takeAt rear b w 0) := by
  let k := takeAt rear a v 0
  let l := takeAt rear b w 0
  obtain ⟨C,D,hc,hd,h⟩ := ok k l (take_fits rear a v 0) (take_fits rear b w 0)
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin 8)),project,if_pos rfl]
  rw [add_assoc] at h
  refine le_trans (add_le_add le_rfl ?_) h
  have E : misses (taken (active a) v) = total (active a) - k.size :=
    taken_misses _ _
  have H : misses (taken (active b) w) = total (active b) - l.size :=
    taken_misses _ _
  rw [← E,← H]
  rw [← E] at hd
  rw [← H] at hc
  refine le_trans (le_of_eq ?_) (C.bound D (taken (active a) v) (taken (active b) w) hc hd)
  refine sum_congr rfl fun y hy => ?_
  rw [project,if_neg (mem_erase.mp hy).1]

theorem Gap.one_le (G : Gap q rear F) (hr : 2 ≤ r) (s t : Fin 2)
    (o : Bits q) (h : relation 2 a b) {P : Price2} (ok : G.allows a b P) :
    coupled r rear s t o F a b False ≤
      oneCost rear s o a fun k => oneCost rear t o b (P k) := by
  refine le_trans (G.charge_le hr s t o h) ?_
  simp only [oneCost, dualCost, ← umean_sum, ← mul_sum]
  exact umean_mono fun v => mul_le_mul_of_nonneg_left
    (umean_mono fun w => mul_le_mul_of_nonneg_left (G.all_le ok v w)
      (ask_nonneg _ _ _ _ _ _)) (ask_nonneg _ _ _ _ _ _)

def cash2 (rear : Bool) (s t : Fin 2) (x y : ℕ) (u v : Pop) (P : Price2) :=
  cash rear s x (u 0) (u 1) fun k => cash rear t y (v 0) (v 1) (P k)

theorem Gap.pay (G : Gap q rear F) (hr : 2 ≤ r) (s t : Fin 2)
    (o : Bits q) (h : relation 2 a b) {P : Price2} (ok : G.allows a b P)
    (pos : ∀ k l, 0 ≤ P k l) :
    coupled r rear s t o F a b False ≤
      cash2 rear s t (count8 o a) (count8 o b) (population a) (population b) P := by
  refine le_trans (G.one_le hr s t o h ok) ?_
  unfold cash2
  have B (k : Prefix) := one_le_cash rear t o b (P k) (pos k)
  refine le_trans ?_ (one_le_cash rear s o a _ ?_)
  · exact umean_mono fun v => mul_le_mul_of_nonneg_left (B _) (ask_nonneg _ _ _ _ _ _)
  · intro k
    refine le_trans ?_ (B k)
    exact umean_nonneg fun w => mul_nonneg (ask_nonneg _ _ _ _ _ _) (pos _ _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. The bare distribution of active hits at
-- two distinct leaves retains their order bits in the first round.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ}

theorem pick_two {y : Fin 8} (hy : y ≠ 0) (f g : Fin 2 → ℚ) (z : ℚ) :
    umean Pick (fun u =>
      if u.2.1 = 0 then f u.1 else if u.2.1 = y then g u.1 else z) =
      (6*z + umean (Fin 2) f + umean (Fin 2) g) / 8 := by
  have E (i : Fin 2) (j : Fin 8) :
      (if j = 0 then f i else if j = y then g i else z) =
      z + (if j = 0 then f i - z else 0) + if j = y then g i - z else 0 := by
    by_cases h : j = 0
    · simp [h, Ne.symm hy]
    by_cases e : j = y <;> simp [h,e,hy]
  rw [umean_prod]
  conv_lhs => arg 2; ext i; rw [umean_prod]
  simp only [umean_const]
  simp only [E,umean]
  simp [sum_add_distrib,← sum_div]
  ring

def Prefix.bump (rear : Bool) (i : Fin 2) (k : Prefix) : Prefix :=
  ⟨k.size + 1, k.first + if rear then 0 else if i = 0 then 1 else 0⟩

def shrink (a : Marks (q+1)) : Marks q := fun i => a i.succ

theorem active_head (a : Marks (q+1)) :
    total (active a) = total (active (shrink a)) + if active a 0 then 1 else 0 :=
  total_head _

theorem take_head (rear : Bool) (a : Marks (q+1)) (v : Pack q) (u : Pick) (x : Fin 8) :
    takeAt rear a (push u v) x =
      if active a 0 ∧ u.2.1 = x then
        Prefix.bump rear u.1 (takeAt rear (shrink a) v x)
      else takeAt rear (shrink a) v x := by
  have E : retained (fun i => (push u v i).1) a (push u v) x =
      retained (fun i => (v i).1) (shrink a) v x +
        if (active a 0 ∧ u.2.1 = x) ∧ u.1 = 0 then 1 else 0 := by
    rw [retained,total_head]
    by_cases h : (active a 0 ∧ u.2.1 = x) ∧ u.1 = 0
    · simp only [retained,whereAt,push,Fin.cons_zero,Fin.cons_succ,h,if_true]
      rfl
    · simp only [retained,whereAt,push,Fin.cons_zero,Fin.cons_succ,h,if_false]
      rfl
  simp only [takeAt,taken_head,E]
  by_cases e : active a 0 ∧ u.2.1 = x
  · rw [if_pos e, if_pos e]
    cases rear <;> simp only [Prefix.bump,e,true_and,if_true,Bool.false_eq_true,if_false,Nat.add_zero] <;> rfl
  · simp only [e,false_and,if_false,Nat.add_zero]
    rfl

def bare (rear : Bool) : ℕ → (Prefix → Prefix → ℚ) → ℚ
  | 0,g => g ⟨0,0⟩ ⟨0,0⟩
  | n+1,g => (6 * bare rear n g +
    umean (Fin 2) (fun i => bare rear n (fun k l => g (k.bump rear i) l)) +
    umean (Fin 2) (fun i => bare rear n (fun k l => g k (l.bump rear i)))) / 8

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. A bound for unequal leaves that works for
-- arbitrary active group sizes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {q : ℕ}

theorem bare_eq (rear : Bool) {y : Fin 8} (hy : y ≠ 0) :
    ∀ {q : ℕ} (a : Marks q) (g : Prefix → Prefix → ℚ),
    umean (Pack q) (fun v => g (takeAt rear a v 0) (takeAt rear a v y)) =
      bare rear (total (active a)) g
  | 0,a,g => by
    have H (P : Fin 0 → Prop) : total P = 0 := by simp [total]
    simp only [takeAt,retained,taken,H,ite_self,umean_const,bare]
  | q+1,a,g => by
    rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (q+1) => Pick)), umean_prod, active_head]
    by_cases h : active a 0
    · rw [if_pos h, bare]
      refine Eq.trans ?_ (pick_two hy _ _ _)
      refine umean_congr fun u => ?_
      change umean (Pack q) (fun v => g (takeAt rear a (push u v) 0)
          (takeAt rear a (push u v) y)) = _
      by_cases e : u.2.1 = 0
      · simp only [take_head,h,true_and,e,Ne.symm hy,if_true,if_false]
        exact bare_eq rear hy (shrink a) (fun k l => g (k.bump rear u.1) l)
      by_cases d : u.2.1 = y
      · simp only [take_head,h,true_and,d,hy,if_true,if_false]
        exact bare_eq rear hy (shrink a) (fun k l => g k (l.bump rear u.1))
      simp only [take_head,h,true_and,e,d,if_false]
      exact bare_eq rear hy (shrink a) g
    rw [if_neg h]
    refine Eq.trans ?_ (umean_const Pick _)
    refine umean_congr fun u => ?_
    change umean (Pack q) (fun v => g (takeAt rear a (push u v) 0)
          (takeAt rear a (push u v) y)) = _
    simp only [take_head,h,false_and,if_false]
    exact bare_eq rear hy (shrink a) g

theorem ask_le (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v : Pack q) : ask rear s o a x v ≤ 1 := by
  refine le_trans ?_ (umean_const (Fin 256) 1).le
  unfold ask rate mass
  exact umean_mono fun i => by split <;> simp

theorem leaf_bare (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a : Marks q) {y : Fin 8} (hy : y ≠ 0)
    (g : Prefix → Prefix → ℚ) (pos : ∀ k l, 0 ≤ g k l) :
    atLeaf rear s t o a a y g ≤ bare rear (total (active a)) g := by
  rw [← bare_eq rear hy]
  refine umean_mono fun v => ?_
  exact mul_le_of_le_one_left (pos _ _) (mul_le_one₀ (ask_le _ _ _ _ _ _)
    (ask_nonneg _ _ _ _ _ _) (ask_le _ _ _ _ _ _))

theorem different_bare (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a : Marks q) (g : Prefix → Prefix → ℚ) (pos : ∀ k l, 0 ≤ g k l) :
    differentPay rear s t o a a g ≤ 7 * bare rear (total (active a)) g := by
  unfold differentPay
  linarith only [leaf_bare rear s t o a (y := 1) (by decide) g pos,
    leaf_bare rear s t o a (y := 2) (by decide) g pos,
    leaf_bare rear s t o a (y := 4) (by decide) g pos]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Cauchy fallback on the rear transition,
-- conditional on the retained order bits.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {q n : ℕ}

def rearRun (U : ℕ) (h : Bool) (R : Fin n → ℕ) (r : ℕ)
    (s : Fin 2) (o : Bits q) (a : Marks q) (v : Fin q → Atom × Trail n)
    (x : Fin 8 × (Fin n → Leaves)) :=
  rate true s o a x.1 (fun i => (v i).1) *
    runOne U h (nextAt r a x.1 (fun i => (v i).1)) R (fun i => (v i).2) x.2

theorem rearRun_eq (U : ℕ) (h j : Bool) (R : Fin n → ℕ) (r : ℕ)
    (s t : Fin 2) (o : Bits q) (a b : Marks q) :
    coupled r true s t o (fun _ => walk U h j n R) a b False =
      avg (fun v x y => rearRun U h R r s o a v x * rearRun U j R r t o b v y) := by
  rw [coupled_rear, half,
    split (Equiv.refl (Atom × Trail n)) (Equiv.refl (Fin 8 × (Fin n → Leaves)))]
  refine avg_eq fun v x y => ?_
  rw [← walk_eq,← avg_mul]
  refine avg_eq fun w i k => ?_
  simp only [ticket, false_and, if_false, rearRun, Equiv.refl_apply]
  ring

theorem rear_cs (U : ℕ) (h j : Bool) (R : Fin n → ℕ) (r : ℕ)
    (s t : Fin 2) (o : Bits q) (a b : Marks q) :
    coupled r true s t o (fun _ => walk U h j n R) a b False ^ 2 ≤
      coupled r true s s o (fun _ => walk U h h n R) a a False *
        coupled r true t t o (fun _ => walk U j j n R) b b False := by
  rw [rearRun_eq,rearRun_eq,rearRun_eq]
  exact avg_cs _ _

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Pointwise Cauchy followed by arithmetic
-- averaging controls different leaves by a pair of one-leaf prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {q r : ℕ} {a : Marks q} {rear : Bool}
    {F : Bits q → Charge q} {same : Prop}

theorem point_cs {A B C x y : ℚ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : C ^ 2 ≤ A * B) :
    x * y * C ≤ (x * x * A + y * y * B) / 2 := by
  apply le_of_sq_le_sq _ (div_nonneg
    (add_nonneg (mul_nonneg (mul_self_nonneg _) ha) (mul_nonneg (mul_self_nonneg _) hb))
    (by norm_num))
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _)) ?_
  linarith only [sq_nonneg (x*x*A - y*y*B)]

def diagonalAt (r : ℕ) (rear : Bool) (s : Fin 2) (o : Bits q)
    (p : Factor) (a : Marks q) (x : Fin 8) :=
  umean (Pack q) fun v =>
    ask rear s o a x v * ask rear s o a x v *
      cost p rear (obs rear o v) (arrive r a x v)

theorem diagonal_pivot (r : ℕ) (rear : Bool) (s : Fin 2) (o : Bits q)
    (p : Factor) (a : Marks q) (x : Fin 8) (hr : 2 ≤ r) :
    diagonalAt r rear s o p a x = diagonalAt r rear s o p a 0 := by
  rw [diagonalAt,← umean_equiv (pivotPack x q),diagonalAt]
  refine umean_congr fun v => ?_
  rw [pivot_ask,cost,cost,read_take hr,read_take hr,take_pivot,
    low_hits hr,low_hits hr,outer_hits hr,outer_hits hr,taken_own,taken_own]

theorem diagonal_eq (r : ℕ) (rear : Bool) (s : Fin 2) (o : Bits q)
    (p : Factor) (a : Marks q) (x : Fin 8) (hr : 2 ≤ r) :
    diagonalAt r rear s o p a x = twoCost rear s s o a (passive p a) := by
  rw [diagonal_pivot _ _ _ _ _ _ _ hr, diagonalAt, reunite_mean a, twoCost, atLeaf]
  refine umean_congr fun v => ?_
  simp only [asks_reunite,joined_eq _ hr,umean_mul_left,joined_mean]

def lanePay (r : ℕ) (rear : Bool) (s t : Fin 2) (o : Bits q)
    (F : Bits q → Charge q) (a : Marks q) (same : Prop) (y : Fin 8) :=
  umean (Pack q) fun v =>
    ask rear s o a 0 v * ask rear t o a y v *
      F (obs rear o v) (arrive r a 0 v) (arrive r a y v) (same ∧ y = 0)

structure SquareBound (q : ℕ) (rear : Bool) (F : Bits q → Charge q) where
  left : Factor
  right : Factor
  left_nn : ∀ k i j, 0 ≤ left k i j
  right_nn : ∀ k i j, 0 ≤ right k i j
  bound : ∀ o a b, F o a b False ^ 2 ≤ cost left rear o a * cost right rear o b

theorem SquareBound.lane (B : SquareBound q rear F) (hr : 2 ≤ r)
    (s t : Fin 2) (o : Bits q) (a : Marks q) (same : Prop) {y : Fin 8} (hy : y ≠ 0) :
    lanePay r rear s t o F a same y ≤
      (twoCost rear s s o a (passive B.left a) +
        twoCost rear t t o a (passive B.right a)) / 2 := by
  rw [← diagonal_eq r rear s o _ _ 0 hr,← diagonal_eq r rear t o _ _ y hr]
  rw [diagonalAt,diagonalAt,← umean_add,div_eq_mul_inv,← umean_mul_right]
  refine umean_mono fun v => ?_
  rw [show (same ∧ y = 0) = False by simp [hy], ← div_eq_mul_inv]
  exact point_cs (B.left_nn _ _ _) (B.right_nn _ _ _) (B.bound _ _ _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Bound the total of seven unequal leaves
-- using only one-leaf trial laws.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live (population)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {q r : ℕ} {a : Marks q} {rear : Bool}
    {F : Bits q → Charge q} {same : Prop}

theorem passive_nn {p : Factor} (hp : ∀ k i j, 0 ≤ p k i j) (a : Marks q) (k : Prefix) :
    0 ≤ passive p a k := bin_nn fun i _ => bin_nn fun j _ => hp k i j

theorem Shared.lane_zero (H : Shared q rear F same) (hr : 2 ≤ r)
    (s t : Fin 2) (o : Bits q) (a : Marks q) :
    lanePay r rear s t o F a same 0 ≤ twoCost rear s t o a (passive H.both a) := by
  rw [lanePay, reunite_mean a, twoCost, atLeaf]
  refine umean_mono fun v => ?_
  simp only [asks_reunite,umean_mul_left]
  have E : relation 0 a a := fun i => Or.inl ⟨rfl,Fin.zero_le _⟩
  have A := H.same_leaf hr o E (by decide) v
  simp only [onward] at A
  exact mul_le_mul_of_nonneg_left A
    (mul_nonneg (ask_nonneg _ _ _ _ _ _) (ask_nonneg _ _ _ _ _ _))

def tariff (rear : Bool) (s t : Fin 2) (o : Bits q) (a : Marks q) (p : Factor) :=
  cashBoth rear s t (count8 o a) (population a 0) (population a 1) (passive p a)

theorem SquareBound.pay (B : SquareBound q rear F) (H : Shared q rear F same) (hr : 2 ≤ r)
    (s t : Fin 2) (o : Bits q) (a : Marks q) (hn : ∀ k, 0 ≤ passive H.both a k) :
    coupled r rear s t o F a a same ≤ tariff rear s t o a H.both +
      7 * ((tariff rear s s o a B.left + tariff rear t t o a B.right) / 2) := by
  change (∑ y, lanePay r rear s t o F a same y) ≤ _
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin 8))]
  refine add_le_add ((H.lane_zero hr s t o a).trans (two_le_cash _ _ _ _ _ _ hn)) ?_
  let S := (univ : Finset (Fin 8)).erase 0
  rw [← show (S.card : ℚ) = 7 by norm_cast,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => le_trans (B.lane hr s t o a same (mem_erase.mp hy).1) ?_
  exact div_le_div_of_nonneg_right (add_le_add
    (two_le_cash _ _ _ _ _ _ (passive_nn B.left_nn a))
    (two_le_cash _ _ _ _ _ _ (passive_nn B.right_nn a))) (by norm_num)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Price data and the four fields verified at each layer.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

open Pair54.Row.Live (Pop population)

structure Arm where
  far : Factor
  close : Cross

structure Offer where
  full : Factor
  off : Factor
  group : CommonPrice
  left : Arm
  right : Arm

def Offer.both (T : Offer) (same : Prop) := if same then T.off else T.full

def Positive (f : Factor) := ∀ k i j, 0 ≤ f k i j

structure Proper (T : Offer) : Prop where
  both : ∀ same, Positive (T.both same)
  left : Positive T.left.far
  right : Positive T.right.far
  lm : rising T.left.far
  rm : rising T.right.far

structure Fits {q : ℕ} (T : Offer) (rear : Bool) (F : Bits q → Charge q) : Prop where
  both : ∀ o a same, F o a a same ≤ cost (T.both same) rear o a
  group : ∀ o a b, relation 1 a b → F o a b False ≤ sharedPrice T.group rear o a b
  near : ∀ o a b, relation 2 a b →
    F o a b False ≤ owns T.left.close rear o a b * owns T.right.close rear o b a
  far : ∀ o a b, relation 3 a b →
    F o a b False ≤ cost T.left.far rear o a * cost T.right.far rear o b

structure Lift (q : ℕ) (rear : Bool) (T : Offer) where
  left : Forecast q rear
  right : Forecast q rear
  leq : left.far = T.left.far
  req : right.far = T.right.far
  lnear : left.close = T.left.close
  rnear : right.close = T.right.close
  scale : left.slope = right.slope

variable {q : ℕ} {T : Offer} {rear : Bool} {F : Bits q → Charge q}

def Fits.shared (ok : Fits T rear F) (hp : Proper T) (same : Prop) : Shared q rear F same :=
  ⟨T.both same,T.left.far,T.right.far,hp.lm,hp.rm,
    fun o a => ok.both o a same,ok.far⟩

def Fits.gap (ok : Fits T rear F) (hp : Proper T) : Gap q rear F :=
  ⟨T.left.far,T.right.far,T.group,hp.lm,hp.rm,ok.far,ok.group⟩

theorem Fits.cover (ok : Fits T rear F) (W : Lift q rear T) :
    Coverage W.left W.right F := by
  constructor
  · exact W.scale
  · rw [W.leq,W.req]
    exact ok.far
  · rw [W.lnear,W.rnear]
    exact ok.near

def fullPrice (rear : Bool) (p : Pop) (x : ℕ) (f : Factor) :=
  f ⟨p 0,if rear then 0 else x⟩ (p 1) (p 2)

def valid (q : ℕ) (p : Pop) (x : ℕ) :=
  p 0 + p 1 + p 2 + p 3 = q ∧ x ≤ p 0

theorem valid_here (a : Marks q) (o : Bits q) :
    valid q (population a) (count8 o a) := by
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  have A := Live.High.Cache.Paired.two_cards a o true
  unfold valid count8
  constructor <;> omega

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Population-only charges for a common active group.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

open Pair54.Row.Live (Pop population)

def backgroundFee (f : Factor) (p : Pop) (k : Prefix) :=
  bin (p 2) fun i => bin (p 3) (f k i)

def localBill (rear : Bool) (s t : Fin 2) (x : ℕ) (p : Pop) (f : Factor) :=
  cashBoth rear s t x (p 0) (p 1) (backgroundFee f p)

def Offer.away (T : Offer) (p u : Pop) : Price2 :=
  fun k l => backgroundFee T.left.far p k * backgroundFee T.right.far u l

def exactApart (d : Fin 4) (rear : Bool) (s t : Fin 2) (x y : ℕ)
    (p u : Pop) (g : Price2) :=
  let f := tableValue rear s t x y (jointLine d (p 0) (u 0) (p 1))
  f 1 g + 2 * f 2 g + 4 * f 4 g

def Offer.sameBill (T : Offer) (rear : Bool) (s t : Fin 2) (x : ℕ) (p : Pop)
    (same : Prop) :=
  localBill rear s t x p (T.both same) +
    if p 0 + p 1 ≤ 6 then exactApart 0 rear s t x x p p (T.away p p)
    else 7 * bare rear (p 0 + p 1) (T.away p p)

def Offer.groupBill (T : Offer) (rear : Bool) (s t : Fin 2) (x y : ℕ) (p u : Pop) :=
  tableValue rear s t x y (jointLine 1 (p 0) (u 0) (p 1))
    0 (fun k _ => backgroundFee T.full p k) +
  exactApart 1 rear s t x y p u (T.away p u)

variable {q r : ℕ} {a b : Marks q} {d : Fin 4}
  {T : Offer} {rear : Bool} {F : Bits q → Charge q}

theorem exact_apart (h : relation d a b) (hd : d ≤ 1) (rear : Bool)
    (s t : Fin 2) (o : Bits q) (g : Price2) :
    differentPay rear s t o a b g =
      exactApart d rear s t (count8 o a) (count8 o b) (population a) (population b) g := by
  simp only [differentPay,active_table h hd,exactApart]

theorem Fits.bill_same (ok : Fits T rear F) (hp : Proper T)
    (hr : 2 ≤ r) (s t : Fin 2) (o : Bits q) (a : Marks q) (same : Prop) :
    coupled r rear s t o F a a same ≤
      T.sameBill rear s t (count8 o a) (population a) same := by
  have E := (ok.shared hp same).diagonal hr s t o a (passive_nn (hp.both same) a)
  refine le_trans E ?_
  rw [Offer.sameBill]
  refine add_le_add le_rfl ?_
  split
  · have h : relation 0 a a := fun i => Or.inl ⟨rfl,Fin.zero_le _⟩
    exact (exact_apart h (by decide) rear s t o _).le
  · rw [← active_size]
    exact different_bare rear s t o a (T.away (population a) (population a))
      (fun k l => mul_nonneg (passive_nn hp.left a k) (passive_nn hp.right a l))

theorem Fits.bill_group (ok : Fits T rear F) (hp : Proper T)
    (hr : 2 ≤ r) (s t : Fin 2) (o : Bits q) (h : relation 1 a b) :
    coupled r rear s t o F a b False ≤
      T.groupBill rear s t (count8 o a) (count8 o b) (population a) (population b) := by
  refine le_trans ((ok.shared hp False).parts hr s t o h (by decide)) ?_
  rw [active_table h (by decide),exact_apart h (by decide)]
  have E : (ok.shared hp False).both = T.full := by simp [Fits.shared,Offer.both]
  rw [E]
  exact le_rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Population-only charges for a shared low group.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

open Pair54.Row.Live (Pop population)

def headCount (p : Pop) := p 0+p 1

def lowerCount (p u : Pop) := p 2-headCount u

def afterSide (p u : Pop) (f : Factor) (k : Prefix) (j : ℕ) :=
  bin (lowerCount p u) fun i => bin (p 3) (f k (j+i))

def afterCommon (p u : Pop) (f : CommonPrice) (k l : Prefix) :=
  bin (lowerCount p u) fun i => bin (p 3) (f k l i)

def available (p : Pop) (k : Prefix) := k.first ≤ k.size ∧ k.size ≤ headCount p

structure Permit (T : Offer) (p u : Pop) (P : Price2) : Prop where
  nn : ∀ k l, 0 ≤ P k l
  allows : ∀ k l, available p k → available u l →
    ∃ C D : Chord,
      C.covers (headCount u - l.size) (afterSide p u T.left.far k) ∧
      D.covers (headCount p - k.size) (afterSide u p T.right.far l) ∧
      afterCommon p u T.group k l + 6 * (C.start * D.start) +
        C.atCount (headCount u - l.size) * D.atCount (headCount p - k.size) ≤ P k l

def lowPair (p u : Pop) :=
  headCount u ≤ p 2 ∧ headCount p ≤ u 2 ∧ lowerCount p u = lowerCount u p ∧ p 3 = u 3

def samePair (p u : Pop) :=
  u 0 ≤ p 1 ∧ p 0 ≤ u 1 ∧ p 1 - u 0 = u 1 - p 0 ∧ p 2 = u 2 ∧ p 3 = u 3

variable {q r : ℕ} {a b : Marks q} {T : Offer} {rear : Bool} {F : Bits q → Charge q}

theorem lower_count (h : relation 2 a b) :
    lowerCount (population a) (population b) = total (common a b) := by
  rw [lowerCount,(twin_partition h).1,active_size,headCount,Nat.add_sub_cancel_left]

theorem low_pair (h : relation 2 a b) : lowPair (population a) (population b) := by
  obtain ⟨A,C⟩ := twin_partition h
  obtain ⟨B,D⟩ := twin_partition (flip h)
  have E : rest a b = rest b a := funext fun _ => propext and_comm
  rw [lowPair,lower_count h,lower_count (flip h),common_swap a b,C,D,E]
  unfold headCount
  rw [← active_size,← active_size]
  omega

theorem same_pair (h : relation 1 a b) : samePair (population a) (population b) := by
  have E (c : Fin 4) (hc : 1 < c) : population a c = population b c := by
    rw [population_of,population_of]
    refine total_congr fun i => ?_
    specialize h i
    unfold aligned at h
    omega
  have H := nondirect h (by decide)
  have B := nondirect (flip h) (by decide)
  have D : neither b a = neither a b := funext fun _ => propext and_comm
  rw [right_size, if_pos rfl] at H
  rw [right_size,if_pos rfl,D] at B
  rw [samePair,E 2 (by decide),E 3 (by decide)]
  omega

theorem after_side (h : relation 2 a b) (f : Factor) (k : Prefix) :
    afterSide (population a) (population b) f k = sidePrice f a b k := by
  funext j
  rw [afterSide,lower_count h,(twin_partition h).2,sidePrice]

theorem Fits.bill_near (ok : Fits T rear F) (hp : Proper T)
    (hr : 2 ≤ r) (s t : Fin 2) (o : Bits q) (h : relation 2 a b)
    {P : Price2} (permit : Permit T (population a) (population b) P) :
    coupled r rear s t o F a b False ≤
      cash2 rear s t (count8 o a) (count8 o b) (population a) (population b) P := by
  refine (ok.gap hp).pay hr s t o h ?_ permit.nn
  have E := permit.allows
  simp only [available,after_side h,after_side (flip h),afterCommon,lower_count h,
    (twin_partition h).2,headCount] at E
  simp only [Gap.allows,Gap.commonPrice,Fits.gap,fitting,active_size]
  exact E

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Use either a fixed pair of order bits or their joint average.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

open Pair54.Row.Live (Pop population)

abbrev PairFn (A : Type) := Fin 2 → Fin 2 → A
abbrev Quotes := PairFn Offer

structure Review where
  eval : PairFn ℚ → ℚ
  mono : ∀ {f g}, (∀ s t, f s t ≤ g s t) → eval f ≤ eval g

def item (s t : Fin 2) : Review := ⟨fun f => f s t, fun h => h s t⟩

def average : Review where
  eval f := umean (Fin 2 × Fin 2) (fun p => f p.1 p.2)
  mono h := umean_mono fun p => h p.1 p.2

def Review.pass {q : ℕ} (R : Review) (r : ℕ) (rear : Bool)
    (F : PairFn (Bits q → Charge q)) (o : Bits q) : Charge q :=
  fun a b same => R.eval (fun s t => coupled r rear s t o (F s t) a b same)

def nearPrice (rear : Bool) (O : Offer) (x y : ℕ) (p u : Pop) :=
  fullPrice rear p x (O.left.close (headCount u)) *
    fullPrice rear u y (O.right.close (headCount p))

def farPrice (rear : Bool) (O : Offer) (x y : ℕ) (p u : Pop) :=
  fullPrice rear p x O.left.far * fullPrice rear u y O.right.far

def middlePrice (rear : Bool) (O : Offer) (x y : ℕ) (p u : Pop) :=
  O.group ⟨p 0,if rear then 0 else x⟩ ⟨u 0,if rear then 0 else y⟩ (p 1-u 0) (p 2)

def squared (rear : Bool) (L J : Offer) (x y : ℕ) (p u : Pop) (z : ℚ) :=
  0 ≤ z ∧ fullPrice rear p x L.full * fullPrice rear u y J.full ≤ z ^ 2

def withBits (rear : Bool) (T : Quotes) (s t : Fin 2) (p : Pop) (x : ℕ) (same : Prop) :=
  let Z := T s t
  min (Z.sameBill rear s t x p same)
    (localBill rear s t x p (Z.both same) +
      7 * ((localBill rear s s x p (T s s).full + localBill rear t t x p (T t t).full) / 2))

def fullCheck (q : ℕ) (rear : Bool) (T : Quotes) (M : Review) (O : Offer) :=
  ∀ p x, valid q p x → ∀ same,
    M.eval (fun s t => withBits rear T s t p x same) ≤ fullPrice (!rear) p x (O.both same)

structure ValidQuotes {q : ℕ} (T : Quotes) (rear : Bool) (F : PairFn (Bits q → Charge q)) : Prop where
  fits : ∀ s t, Fits (T s t) rear (F s t)
  good : ∀ s t, Proper (T s t)
  square : ∀ s t o a b, F s t o a b False ^ 2 ≤
    cost (T s s).full rear o a * cost (T t t).full rear o b

variable {q r : ℕ} {T : Quotes} {M : Review} {O : Offer}
    {rear : Bool} {F : PairFn (Bits q → Charge q)}

theorem Proper.full {Z : Offer} (hz : Proper Z) : Positive Z.full := by
  simpa [Offer.both] using hz.both False

theorem ValidQuotes.pass_full (H : ValidQuotes T rear F) (hr : 2 ≤ r)
    (R : fullCheck q rear T M O) (o : Bits q) (a : Marks q) (same : Prop) :
    M.pass r rear F o a a same ≤ cost (O.both same) (!rear) o a := by
  refine le_trans (M.mono ?_) (R _ _ (valid_here a o) same)
  intro s t
  let B : SquareBound q rear (F s t) :=
    ⟨(T s s).full,(T t t).full,(H.good s s).full,(H.good t t).full,H.square s t⟩
  exact le_min ((H.fits s t).bill_same (H.good s t) hr s t o a same)
    (B.pay ((H.fits s t).shared (H.good s t) same) hr s t o a
      (passive_nn ((H.good s t).both same) a))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Assemble the four inequalities for one middle round.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

open Pair54.Row.Live (Pop population)

def branchCheck (rear : Bool) (T : Quotes) (M : Review) (p u : Pop) (x y : ℕ) (z : ℚ) :=
  ∃ P : PairFn Price2, (∀ s t, Permit (T s t) p u (P s t)) ∧
    M.eval (fun s t => cash2 rear s t x y p u (P s t)) ≤ z

def distantCheck (q : ℕ) (rear : Bool) (T : Quotes) (M : Review)
    (p u : Pop) (x y : ℕ) (z : ℚ) :=
  ∃ (W : ∀ s t, Lift q rear (T s t)) (A B : Fin 2 → ℚ),
    (∀ s t, (W s t).left.upper s x p (A s) ∧ (W s t).right.upper t y u (B t)) ∧
    M.eval (fun s t => A s * B t) ≤ z

structure Conditions (q : ℕ) (rear : Bool) (T : Quotes) (M : Review)
    (O L J : Offer) : Prop where
  full : fullCheck q rear T M O
  group : ∀ p u x y, valid q p x → valid q u y → samePair p u →
    let z := middlePrice (!rear) O x y p u
    squared (!rear) L J x y p u z ∨ M.eval (fun s t => (T s t).groupBill rear s t x y p u) ≤ z
  near : ∀ p u x y, valid q p x → valid q u y → lowPair p u →
    let z := nearPrice (!rear) O x y p u
    squared (!rear) L J x y p u z ∨ branchCheck rear T M p u x y z
  far : ∀ p u x y, valid q p x → valid q u y →
    distantCheck q rear T M p u x y (farPrice (!rear) O x y p u)

variable {q r : ℕ} {T : Quotes} {M : Review} {O L J : Offer}
    {rear : Bool} {F : PairFn (Bits q → Charge q)}

def squareCaps (rear : Bool) (L J : Offer) (F : Bits q → Charge q) :=
  ∀ o a b, F o a b False ^ 2 ≤ cost L.full rear o a * cost J.full rear o b

theorem sqApply {G : Bits q → Charge q} (H : squareCaps rear L J G) (o : Bits q)
    (a b : Marks q) {z : ℚ}
    (h : squared rear L J (count8 o a) (count8 o b) (population a) (population b) z) :
    G o a b False ≤ z :=
  le_of_sq_le_sq ((H o a b).trans h.2) h.1

theorem ValidQuotes.pass_ok (H : ValidQuotes T rear F) (hr : 2 ≤ r)
    (C : Conditions q rear T M O L J)
    (S : squareCaps (!rear) L J (M.pass r rear F)) :
    Fits O (!rear) (M.pass r rear F) := by
  constructor
  · exact H.pass_full hr C.full
  · intro o a b h
    rcases C.group _ _ _ _ (valid_here a o) (valid_here b o) (same_pair h) with e|e
    · exact sqApply S o a b e
    exact le_trans (M.mono (fun s t => (H.fits s t).bill_group (H.good s t) hr s t o h)) e
  · intro o a b h
    simp only [owns,active_size]
    rcases C.near _ _ _ _ (valid_here a o) (valid_here b o) (low_pair h) with e|⟨P,hP,hc⟩
    · exact sqApply S o a b e
    exact le_trans (M.mono (fun s t => (H.fits s t).bill_near (H.good s t) hr s t o h (hP s t))) hc
  · intro o a b h
    obtain ⟨W,A,B,w,hc⟩ := C.far _ _ _ _ (valid_here a o) (valid_here b o)
    refine le_trans (M.mono ?_) hc
    intro s t
    exact (W s t).left.separated_cash (W s t).right ((H.fits s t).cover (W s t))
      hr s t o h (w s t).1 (w s t).2

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Nonnegative suffix prices and Cauchy transfer.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {q n r : ℕ}

theorem end_nonneg (U : ℕ) (s t : Bool) (a b : Marks q) :
    0 ≤ endCost U s t a b False := by
  have E (a : Marks q) (s : Bool) (w : Fin q → Stop) :
      0 ≤ finish U s a w := by
    rw [finish,pow_one]
    unfold Live.portion
    exact umean_nonneg fun _ => by split <;> simp
  unfold endCost
  refine umean_nonneg fun w => ?_
  rw [ticket,if_neg (by simp)]
  exact mul_nonneg (E _ _ _) (E _ _ _)

theorem coupled_nn {F : Bits q → Charge q}
    (H : ∀ o a b, 0 ≤ F o a b False) (r : ℕ) (rear : Bool)
    (s t : Fin 2) (o : Bits q) (a b : Marks q) :
    0 ≤ coupled r rear s t o F a b False := by
  unfold coupled
  refine sum_nonneg fun y _ => umean_nonneg fun v => ?_
  rw [show (False ∧ y = 0) = False by simp]
  exact mul_nonneg (mul_nonneg (ask_nonneg _ _ _ _ _ _) (ask_nonneg _ _ _ _ _ _)) (H _ _ _)

theorem walk_nn (U : ℕ) (s t : Bool) :
    ∀ n (R : Fin n → ℕ) (a b : Marks q), 0 ≤ walk U s t n R a b False
  | 0,_,a,b => end_nonneg U s t a b
  | n+1,R,a,b => by
    rw [walk,step_coupled]
    refine umean_nonneg fun p => coupled_nn ?_ _ _ _ _ _ _ _
    exact fun o c e => coupled_nn
      (fun _ x y => walk_nn U s t n (fun i => R i.succ) x y) _ _ _ _ _ _ _

theorem cap_product {x a b u v : ℚ} (h : x^2 ≤ a*b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a ≤ u) (hv : b ≤ v) :
    x^2 ≤ u*v :=
  h.trans (mul_le_mul hu hv hb (ha.trans hu))

theorem Fits.full {T : Offer} {rear : Bool} {F : Bits q → Charge q}
    (ok : Fits T rear F) (o : Bits q) (a : Marks q) :
    F o a a False ≤ cost T.full rear o a := by
  simpa only [Offer.both,if_false] using ok.both o a False

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Certify the rear half with fixed order bits.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {q n r U : ℕ} {R : Fin n → ℕ} {s t : Bool} {A B : Offer} {T : Quotes}

def standing (q U : ℕ) {n : ℕ} (R : Fin n → ℕ) (A : Offer) :=
  ∀ s t : Bool, Fits A true (fun _ : Bits q => walk U s t n R)

def rounds (r : ℕ) (U : ℕ) (s t : Bool) (R : Fin n → ℕ) (q : ℕ) :
    PairFn (Bits q → Charge q) :=
  fun i j o => coupled (r+1) true i j o (fun _ => walk U s t n R)

def base (A : Offer) : Quotes := fun _ _ => A

def stay (U : ℕ) (s t : Bool) (R : Fin n → ℕ) (q : ℕ) : PairFn (Bits q → Charge q) :=
  fun _ _ _ => walk U s t n R

structure Layer (q : ℕ) (A : Offer) (T : Quotes) (B : Offer) : Prop where
  good : Proper A
  odd : ∀ i j, Proper (T i j)
  checked : ∀ i j, Conditions q true (base A) (item i j) (T i j) (T i i) (T j j)
  next : Conditions q false T average B B B

theorem standing.valid (H : standing q U R A) (hp : Proper A) (s t : Bool) :
    ValidQuotes (base A) true (stay U s t R q) where
  fits _ _ := H s t
  good _ _ := hp
  square _ _ o a b :=
    cap_product (walk_cs U s t R a b) (walk_nn _ _ _ _ _ _ _) (walk_nn _ _ _ _ _ _ _)
      ((H s s).full o a) ((H t t).full o b)

theorem Layer.rear_full (L : Layer q A T B) (H : standing q U R A) (hr : 2 ≤ r)
    (s t : Bool) (i j : Fin 2) (o : Bits q) (a : Marks q) :
    rounds r U s t R q i j o a a False ≤ cost (T i j).full false o a := by
  have E := (H.valid L.good s t).pass_full (by omega : 2 ≤ r+1) (L.checked i j).full o a False
  rw [Offer.both,if_false] at E
  exact E

theorem Layer.rear_sq (L : Layer q A T B) (H : standing q U R A) (hr : 2 ≤ r)
    (s t : Bool) (i j : Fin 2) :
    squareCaps false (T i i) (T j j) (rounds r U s t R q i j) := by
  intro o a b
  refine cap_product (rear_cs U s t R (r+1) i j o a b) ?_ ?_
    (L.rear_full H hr s s i i o a) (L.rear_full H hr t t j j o b)
  · exact coupled_nn (fun _ x y => walk_nn U s s n R x y) _ _ _ _ _ _ _
  · exact coupled_nn (fun _ x y => walk_nn U t t n R x y) _ _ _ _ _ _ _

theorem Layer.rear_ok (L : Layer q A T B) (H : standing q U R A) (hr : 2 ≤ r)
    (s t : Bool) :
    ValidQuotes T false (rounds r U s t R q) where
  fits i j := (H.valid L.good s t).pass_ok (by omega : 2 ≤ r+1)
    (L.checked i j) (L.rear_sq H hr s t i j)
  good := L.odd
  square i j := L.rear_sq H hr s t i j

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
