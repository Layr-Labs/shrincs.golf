import ShrincsGolfCandidate.Match.CodeWHighBroad
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Disintegrate a shared visitor draw with
-- two target paths. The second target is summed, the first averaged.
-- Adapted from disintegrate in Visitors12, PiHiker and matejbester (#974).

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {A B C D X Y : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype X] [Fintype Y]

def avg (f : (Fin q → A) → B → B → ℚ) :=
  umean (Fin q → A) fun v => umean B fun x => ∑ y, f v x y

theorem avg_eq {f g : (Fin q → A) → B → B → ℚ}
    (h : ∀ v x y, f v x y = g v x y) : avg f = avg g :=
  congrArg avg (funext fun v => funext fun x => funext fun y => h v x y)

theorem avg_mul (a : ℚ) (f : (Fin q → A) → B → B → ℚ) :
    avg (fun v x y => a * f v x y) = a * avg f := by
  simp only [avg, ← mul_sum, umean_mul_left]

theorem avg_mono {f g : (Fin q → A) → B → B → ℚ}
    (h : ∀ v x y, f v x y ≤ g v x y) : avg f ≤ avg g :=
  umean_mono fun v => umean_mono fun x => sum_le_sum fun y _ => h v x y

theorem split (e : A × C ≃ X) (d : B × D ≃ Y) (f : (Fin q → X) → Y → Y → ℚ) :
    avg f = avg (fun v x y => avg (fun z i j =>
      f (fun a => e (v a,z a)) (d (x,i)) (d (y,j)))) := by
  let E := (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => A) (fun _ => C)).symm.trans
    (Equiv.arrowCongr (Equiv.refl _) e)
  unfold avg
  rw [← umean_equiv E, umean_prod]
  refine umean_congr fun v => ?_
  simp_rw [← umean_equiv d, umean_prod, ← d.sum_comp, Fintype.sum_prod_type]
  rw [ShrincsGolfCandidate.CodeW.Fire.umean_comm]
  refine umean_congr fun x => ?_
  simp_rw [umean_sum]
  rfl

def ticket (same : Prop) (x y : ℚ) := if same then 0 else x*y

theorem peel (same : Prop) (x y r s : ℚ) :
    ticket same (x*r) (y*s) = x*y*ticket same r s := by
  by_cases h : same
  · simp only [ticket, if_pos h, mul_zero]
  · simp only [ticket, if_neg h, mul_mul_mul_comm x r y s]

theorem swap (f : (Fin q → A) → B → B → ℚ) :
    avg (fun v x y => f v y x) = avg f := by
  refine umean_congr fun v => ?_
  unfold umean
  rw [sum_comm]

theorem avg_reindex (e : A ≃ C) (d : B ≃ D) (f : (Fin q → C) → D → D → ℚ) :
    avg (fun v x y => f (fun i => e (v i)) (d x) (d y)) = avg f := by
  unfold avg
  conv_rhs => rw [← umean_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) e)]
  refine umean_congr fun v => ?_
  conv_rhs => rw [← umean_equiv d]
  exact umean_congr fun x => d.sum_comp (f (fun i => e (v i)) (d x))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Backward propagation over paired middle
-- leaves with a common visitor draw and an exact diagonal exclusion.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {q n : ℕ}

abbrev Marks (q : ℕ) := State (Fin q)
abbrev Charge (q : ℕ) := Marks q → Marks q → Prop → ℚ
abbrev Leaves := Fin 8 × Fin 8
abbrev Trail (n : ℕ) := (Fin n → Mid) × Stop

def finish (U : ℕ) (s : Bool) (a : Marks q) (w : Fin q → Stop) :=
  Live.portion U s 14 a (drawLast w) ^ 1

def endCost (U : ℕ) (s t : Bool) : Charge q := fun a b same =>
  umean (Fin q → Stop) fun w => ticket same (finish U s a w) (finish U t b w)

def step (r : ℕ) (f : Charge q) : Charge q := fun a b same =>
  avg fun (v : Fin q → Mid) (x y : Leaves) =>
    chance middle r a (x,v) * chance middle r b (y,v) *
      f (seenNext r a (x,v)) (seenNext r b (y,v)) (same ∧ y = x)

def walk (U : ℕ) (s t : Bool) : (n : ℕ) → (Fin n → ℕ) → Charge q
  | 0, _ => endCost U s t
  | n+1, R => step (R 0) (walk U s t n (fun i => R i.succ))

def runOne (U : ℕ) (s : Bool) (a : Marks q) (R : Fin n → ℕ)
    (v : Fin q → Trail n) (x : Fin n → Leaves) :=
  pathProduct 1 (fun k => finish U s k (fun i => (v i).2))
    n (fun _ => middle) R (fun j => (x j, fun i => (v i).1 j)) a

def emptyTrail : Stop ≃ Trail 0 where
  toFun w := (Fin.elim0,w)
  invFun v := v.2
  left_inv _ := rfl
  right_inv v := Prod.ext (funext fun i => Fin.elim0 i) rfl

def emptyLeaves : Unit ≃ (Fin 0 → Leaves) where
  toFun _ := Fin.elim0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun i => Fin.elim0 i

def extend (n : ℕ) : Mid × Trail n ≃ Trail (n+1) :=
  (Equiv.prodAssoc Mid (Fin n → Mid) Stop).symm.trans
    (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => Mid)) (Equiv.refl Stop))

def addPair (n : ℕ) := Fin.consEquiv (fun _ : Fin (n+1) => Leaves)

theorem run_extend (U : ℕ) (s : Bool) (a : Marks q) (R : Fin (n+1) → ℕ)
    (v : Fin q → Mid) (w : Fin q → Trail n) (x : Leaves) (z : Fin n → Leaves) :
    runOne U s a R (fun i => extend n (v i,w i)) (addPair n (x,z)) =
      chance middle (R 0) a (x,v) *
      runOne U s (seenNext (R 0) a (x,v)) (fun j => R j.succ) w z := by
  have E (i : Fin q) : extend n (v i,w i) = (Fin.cons (v i) (w i).1,(w i).2) := rfl
  simp only [runOne, E, addPair, pathProduct, Fin.consEquiv, Equiv.coe_fn_mk,
    Fin.cons_zero, Fin.cons_succ, pow_one]

theorem walk_eq (U : ℕ) (s t : Bool) :
    ∀ n (R : Fin n → ℕ) (a b : Marks q) (same : Prop),
      avg (fun (v : Fin q → Trail n) (x y : Fin n → Leaves) =>
        ticket (same ∧ y = x) (runOne U s a R v x) (runOne U t b R v y)) =
      walk U s t n R a b same
  | 0, R, a, b, same => by
    refine (avg_reindex emptyTrail emptyLeaves _).symm.trans ?_
    simp only [avg, Fintype.sum_unique, umean_const, emptyTrail, emptyLeaves,
      Equiv.coe_fn_mk, and_true, runOne, pathProduct, walk, endCost]
  | n+1, R, a, b, same => by
    rw [split (extend n) (addPair n), walk, step]
    refine avg_eq fun v x y => ?_
    rw [← walk_eq U s t n, ← avg_mul]
    refine avg_eq fun w i j => ?_
    rw [run_extend, run_extend, peel, Equiv.apply_eq_iff_eq,
      Prod.mk.injEq, ← and_assoc]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Two target owners and one visitor form
-- an ultrametric triangle. This invariant is preserved at every leaf.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {q d : ℕ}

def aligned (d a b : Fin 4) :=
  (a = b ∧ d ≤ a) ∨ (a < d ∧ b = d) ∨ (b < d ∧ a = d)

def relation (d : Fin 4) (a b : Marks q) := ∀ i, aligned d (a i) (b i)

theorem aligned_swap (d a b : Fin 4) (h : aligned d a b) : aligned d b a := by
  rcases h with ⟨rfl,l⟩ | h | h
  · exact Or.inl ⟨rfl,l⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem equal {a b : Marks q} (h : relation 0 a b) : a = b := by
  funext i
  specialize h i
  unfold aligned at h
  omega

theorem separate {d : Fin 4} {a b : Marks q} (h : relation d a b) (hd : d ≠ 0) :
    ∀ i, a i = 0 → b i ≠ 0 := by
  intro i
  specialize h i
  unfold aligned at h
  omega

theorem direct {d : Fin 4} {a b : Marks q} (h : relation d a b) (hd : 1 < d) :
    ∀ i, a i ≤ 1 → 1 < b i := by
  intro i
  specialize h i
  unfold aligned at h
  omega

def closer (d : Fin 4) := (![0,0,1,2] : Fin 4 → Fin 4) d

theorem close_aligned : ∀ d a b, aligned d a b →
    aligned (closer d) (closer a) (closer b) := by
  unfold aligned
  decide +kernel

theorem aligned_step (r : ℕ) {d a b : Fin 4} (h : aligned d a b) (x y z : ℕ) :
    aligned (nt r d x y) (nt r a x z) (nt r b y z) := by
  have ha : closer a ≤ 2 := by fin_cases a <;> decide
  have hb : closer b ≤ 2 := by fin_cases b <;> decide
  have hd : closer d ≤ 2 := by fin_cases d <;> decide
  unfold nt
  by_cases e : y = x
  · subst y
    by_cases t : z = x
    · subst z
      simp only [if_true]
      exact close_aligned d a b h
    · rw [if_pos rfl, if_neg t]
      change aligned (closer d) _ _
      split <;> exact Or.inl ⟨rfl,by omega⟩
  rw [if_neg e]
  generalize ml (r+1) = M
  by_cases t : z = x
  · subst z
    rw [if_pos rfl, if_neg (Ne.symm e)]
    change aligned _ (closer a) _
    split_ifs <;> unfold aligned <;> omega
  rw [if_neg t]
  by_cases u : z = y
  · subst z
    rw [if_pos rfl]
    change aligned _ _ (closer b)
    split <;> unfold aligned <;> omega
  rw [if_neg u]
  split_ifs <;> unfold aligned <;> omega

theorem at_roots (x y z : ℕ) :
    aligned (clsN 0 y x) (clsN 0 z x) (clsN 0 z y) := by
  unfold clsN
  rw [show mg 0 = 32 from rfl, show ml 0 = 2 from rfl]
  split_ifs <;> unfold aligned <;> omega

theorem initial {U : ℕ} (x y : Fin U) (v : Fin q → Fin 64) :
    relation (clsN 0 y.val x.val) (beginAt x v) (beginAt y v) :=
  fun i => at_roots x.val y.val ((v i).val % U)

def moved (r : ℕ) (a : Marks q) (x : ℕ) (v : Fin q → ℕ) :=
  fun i => nt r (a i) x (v i)

theorem later {d : Fin 4} {a b : Marks q} (h : relation d a b)
    (r x y : ℕ) (v : Fin q → ℕ) :
    relation (nt r d x y) (moved r a x v) (moved r b y v) :=
  fun i => aligned_step r (h i) x y (v i)

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. The joint law of two root labels depends
-- only on their distance. In an ultrametric triple each strict
-- improvement on the second side fixes the first side's distance.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {q U : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def Law (f : A → C) (g : B → C) : Prop :=
  ∀ r : C → ℚ, umean A (fun x => r (f x)) = umean B (fun y => r (g y))

theorem cons_map (f : A → C) (a : A) (v : Fin q → A) :
    (fun j => f ((Fin.cons a v : Fin (q+1) → A) j)) =
      (Fin.cons (f a) (fun i => f (v i)) : Fin (q+1) → C) := by
  funext j
  cases j using Fin.cases <;> simp

theorem iid {f : A → C} {g : B → C} (h : Law f g) : ∀ n : ℕ,
    Law (fun v : Fin n → A => fun i => f (v i)) (fun w : Fin n → B => fun i => g (w i))
  | 0 => by
    intro r
    have H (v : Fin 0 → C) : r v = r Fin.elim0 := congrArg r (funext fun i => Fin.elim0 i)
    simp only [H, umean_const]
  | n+1 => by
    intro r
    rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)), umean_prod]
    conv_rhs => rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (n+1) => B)), umean_prod]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, cons_map]
    refine Eq.trans ?_ (h (fun c => umean (Fin n → B) fun w =>
      r (Fin.cons c (fun i => g (w i)))))
    exact umean_congr fun a => iid h n (fun v => r (Fin.cons (f a) v))

def label (x : Fin U) (v : Fin 64) := clsN 0 (v.val % U) x.val

theorem marginal (hu : Pair54.Lane.Route U) (x : Fin U) : Law (label x) Live.startClass
    (B := Fin U) := by
  let _ : NeZero U := ⟨by rcases hu with rfl|rfl|rfl <;> decide⟩
  have h : 64 / U * U = 64 := by rcases hu with rfl|rfl|rfl <;> decide
  let _ : Nonempty (Fin (64 / U)) :=
    ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; omega⟩⟩
  intro f
  rw [← umean_equiv (blocks h), umean_prod]
  refine Eq.trans ?_ (umean_const (Fin (64 / U)) _)
  refine umean_congr fun a => ?_
  rw [← umean_equiv (Equiv.addRight x)]
  refine umean_congr fun b => ?_
  change f (label x (blocks h (a,b+x))) = f (Live.startClass b)
  rw [label, residue h, Live.shift_start hu]

theorem price_aligned (f : Fin 4 → Fin 4 → ℚ) {d a b : Fin 4} (h : aligned d a b) :
    f a b = f a (max a d) + (if b < d then f d b - f d d else 0) := by
  rcases h with ⟨rfl,e⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
  · rw [max_eq_left e, if_neg (not_lt.mpr e),add_zero]
  · rw [max_eq_right e.le, if_neg (lt_irrefl _),add_zero]
  · rw [max_self,if_pos e]
    ring

theorem joint_root (f : Fin 4 → Fin 4 → ℚ) (hu : Pair54.Lane.Route U) (x y : Fin U) :
    umean (Fin 64) (fun v => f (label x v) (label y v)) =
      umean (Fin U) (fun i => f (Live.startClass i) (max (Live.startClass i) (clsN 0 y.val x.val))) +
      umean (Fin U) (fun i =>
        let d := clsN 0 y.val x.val
        if Live.startClass i < d then f d (Live.startClass i) - f d d else 0) := by
  let d := clsN 0 y.val x.val
  let r := fun a => f a (max a d)
  let s := fun b => if b < d then f d b - f d d else 0
  refine Eq.trans ?_ (congrArg₂ (· + ·) (marginal hu x r) (marginal hu y s))
  rw [← umean_add]
  exact umean_congr fun v => price_aligned f (at_roots x.val y.val (v.val % U))

theorem root_eq (hu : Pair54.Lane.Route U) (B : Marks q → Marks q → ℚ)
    (x y z w : Fin U) (h : clsN 0 y.val x.val = clsN 0 w.val z.val) :
    umean (Fin q → Fin 64) (fun v => B (beginAt x v) (beginAt y v)) =
    umean (Fin q → Fin 64) (fun v => B (beginAt z v) (beginAt w v)) := by
  have H : Law (fun v => (label x v,label y v)) (fun v => (label z v,label w v)) := by
    intro f
    refine (joint_root (fun i j => f (i,j)) hu x y).trans ?_
    rw [h]
    exact (joint_root (fun i j => f (i,j)) hu z w).symm
  exact iid H q (fun v => B (fun i => (v i).1) (fun i => (v i).2))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Ordered root counts by owner relation
-- and the two second-round book tags. No symmetry of the prices
-- in the two coordinates is needed.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
variable {U : ℕ}

abbrev RootKey := Fin 4 × Bool × Bool
abbrev Tariff := Fin 4 → Bool → Bool → ℚ

def stamp (x y : Fin U) : RootKey :=
  (clsN 0 y.val x.val,tag x.val,tag y.val)

def count (U : ℕ) (k : RootKey) : ℕ :=
  ∑ x : Fin U, ∑ y : Fin U, if stamp x y = k then 1 else 0

def byRoot (U : ℕ) (f : Tariff) :=
  umean (Fin U) fun x => ∑ y : Fin U, f (clsN 0 y.val x.val) (tag x.val) (tag y.val)

theorem bucket (U : ℕ) (f : Tariff) :
    byRoot U f = (∑ k : RootKey, (count U k : ℚ) * f k.1 k.2.1 k.2.2) / U := by
  unfold byRoot umean count
  rw [Fintype.card_fin]
  congr 1
  simp only [Nat.cast_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (stamp x y)]
  · simp [stamp]
  · intro k _ h
    simp [Ne.symm h]
  · simp

def matrix (ff ft tf tt : ℕ) (i j : Bool) : ℕ :=
  if i then if j then tt else tf else if j then ft else ff

def card16 (k : RootKey) : ℕ :=
  (![ matrix 10 0 0 6,
      matrix 0 0 0 0,
      matrix 40 30 30 12,
      matrix 50 30 30 18 ] :
      Fin 4 → Bool → Bool → ℕ) k.1 k.2.1 k.2.2

theorem sizes16 : ∀ k, count 16 k = card16 k := by decide +kernel

theorem roots16 (f : Tariff) :
    byRoot 16 f =
      (10*f 0 false false +
       6*f 0 true true +
       40*f 2 false false +
       30*f 2 false true +
       30*f 2 true false +
       12*f 2 true true +
       50*f 3 false false +
       30*f 3 false true +
       30*f 3 true false +
       18*f 3 true true) / 16 := by
  rw [bucket]
  simp only [sizes16, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool,
    univ_eq_empty, sum_empty]
  change (((↑(6 : ℕ)*f 0 true true + ↑(0 : ℕ)*f 0 true false) + (↑(0 : ℕ)*f 0 false true + ↑(10 : ℕ)*f 0 false false)) +
          (((↑(0 : ℕ)*f 1 true true + ↑(0 : ℕ)*f 1 true false) + (↑(0 : ℕ)*f 1 false true + ↑(0 : ℕ)*f 1 false false)) +
          (((↑(12 : ℕ)*f 2 true true + ↑(30 : ℕ)*f 2 true false) + (↑(30 : ℕ)*f 2 false true + ↑(40 : ℕ)*f 2 false false)) +
          (((↑(18 : ℕ)*f 3 true true + ↑(30 : ℕ)*f 3 true false) + (↑(30 : ℕ)*f 3 false true + ↑(50 : ℕ)*f 3 false false)) + 0)))) / (16 : ℚ) = _
  norm_num <;> ring

def card32 (k : RootKey) : ℕ :=
  (![ matrix 20 0 0 12,
      matrix 0 0 0 0,
      matrix 180 120 120 60,
      matrix 200 120 120 72 ] :
      Fin 4 → Bool → Bool → ℕ) k.1 k.2.1 k.2.2

theorem sizes32 : ∀ k, count 32 k = card32 k := by decide +kernel

theorem roots32 (f : Tariff) :
    byRoot 32 f =
      (20*f 0 false false +
       12*f 0 true true +
       180*f 2 false false +
       120*f 2 false true +
       120*f 2 true false +
       60*f 2 true true +
       200*f 3 false false +
       120*f 3 false true +
       120*f 3 true false +
       72*f 3 true true) / 32 := by
  rw [bucket]
  simp only [sizes32, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool,
    univ_eq_empty, sum_empty]
  change (((↑(12 : ℕ)*f 0 true true + ↑(0 : ℕ)*f 0 true false) + (↑(0 : ℕ)*f 0 false true + ↑(20 : ℕ)*f 0 false false)) +
          (((↑(0 : ℕ)*f 1 true true + ↑(0 : ℕ)*f 1 true false) + (↑(0 : ℕ)*f 1 false true + ↑(0 : ℕ)*f 1 false false)) +
          (((↑(60 : ℕ)*f 2 true true + ↑(120 : ℕ)*f 2 true false) + (↑(120 : ℕ)*f 2 false true + ↑(180 : ℕ)*f 2 false false)) +
          (((↑(72 : ℕ)*f 3 true true + ↑(120 : ℕ)*f 3 true false) + (↑(120 : ℕ)*f 3 false true + ↑(200 : ℕ)*f 3 false false)) + 0)))) / (32 : ℚ) = _
  norm_num <;> ring

def card64 (k : RootKey) : ℕ :=
  (![ matrix 40 0 0 24,
      matrix 40 0 0 24,
      matrix 720 480 480 240,
      matrix 800 480 480 288 ] :
      Fin 4 → Bool → Bool → ℕ) k.1 k.2.1 k.2.2

theorem sizes64_0 : ∀ i j, count 64 (0,i,j) = card64 (0,i,j) := by decide +kernel

theorem sizes64_1 : ∀ i j, count 64 (1,i,j) = card64 (1,i,j) := by decide +kernel

theorem sizes64_2 : ∀ i j, count 64 (2,i,j) = card64 (2,i,j) := by decide +kernel

theorem sizes64_3 : ∀ i j, count 64 (3,i,j) = card64 (3,i,j) := by decide +kernel

theorem sizes64 : ∀ k, count 64 k = card64 k := by
  rintro ⟨d,i,j⟩
  fin_cases d
  · exact sizes64_0 i j
  · exact sizes64_1 i j
  · exact sizes64_2 i j
  · exact sizes64_3 i j

theorem roots64 (f : Tariff) :
    byRoot 64 f =
      (40*f 0 false false +
       24*f 0 true true +
       40*f 1 false false +
       24*f 1 true true +
       720*f 2 false false +
       480*f 2 false true +
       480*f 2 true false +
       240*f 2 true true +
       800*f 3 false false +
       480*f 3 false true +
       480*f 3 true false +
       288*f 3 true true) / 64 := by
  rw [bucket]
  simp only [sizes64, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool,
    univ_eq_empty, sum_empty]
  change (((↑(24 : ℕ)*f 0 true true + ↑(0 : ℕ)*f 0 true false) + (↑(0 : ℕ)*f 0 false true + ↑(40 : ℕ)*f 0 false false)) +
          (((↑(24 : ℕ)*f 1 true true + ↑(0 : ℕ)*f 1 true false) + (↑(0 : ℕ)*f 1 false true + ↑(40 : ℕ)*f 1 false false)) +
          (((↑(240 : ℕ)*f 2 true true + ↑(480 : ℕ)*f 2 true false) + (↑(480 : ℕ)*f 2 false true + ↑(720 : ℕ)*f 2 false false)) +
          (((↑(288 : ℕ)*f 3 true true + ↑(480 : ℕ)*f 3 true false) + (↑(480 : ℕ)*f 3 false true + ↑(800 : ℕ)*f 3 false false)) + 0)))) / (64 : ℚ) = _
  norm_num <;> ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Exact opening and root contributions.
-- Both targets see the same visitor everywhere in the recurrence.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q m : ℕ}

abbrev LastDraw := Paired.Start × Trail 6
abbrev FaceDraw := Paired.Start × LastDraw
abbrev Side := Fin 16 × (Fin 6 → Leaves)

def leafPrice (U : ℕ) (s : Bool) (a : Marks q) (v : Fin q → LastDraw) (p : Side) :=
  let d := draw1 (p.1,fun i => (v i).1)
  Live.portion U s 1 a d ^ 1 *
    runOne U s (Live.nextState 1 a d) start (fun i => (v i).2) p.2

def facePrice (U : ℕ) (s : Bool) (a : Marks q) (v : Fin q → FaceDraw) (p : Faces) :=
  let d := draw0 (p.1,fun i => (v i).1)
  Live.portion U s 0 a d ^ 1 *
    leafPrice U s (Live.nextState 0 a d) (fun i => (v i).2) p.2

def leaves (U : ℕ) (s t : Bool) : Charge q := fun a b same =>
  avg fun (v : Fin q → Paired.Start) (x y : Fin 16) =>
    Live.portion U s 1 a (draw1 (x,v)) ^ 1 * Live.portion U t 1 b (draw1 (y,v)) ^ 1 *
    walk U s t 6 start (Live.nextState 1 a (draw1 (x,v)))
      (Live.nextState 1 b (draw1 (y,v))) (same ∧ y = x)

def heads (U : ℕ) (s t : Bool) : Charge q := fun a b same =>
  avg fun (v : Fin q → Paired.Start) (x y : Fin 16) =>
    Live.portion U s 0 a (draw0 (x,v)) ^ 1 * Live.portion U t 0 b (draw0 (y,v)) ^ 1 *
    leaves U s t (Live.nextState 0 a (draw0 (x,v)))
      (Live.nextState 0 b (draw0 (y,v))) (same ∧ y = x)

def roots (U q : ℕ) :=
  avg fun (v : Fin q → Fin 64) (x y : Fin U) =>
    heads U (tag x.val) (tag y.val) (beginAt x v) (beginAt y v) (y = x)

theorem leaves_eq (U : ℕ) (s t : Bool) (a b : Marks q) (same : Prop) :
    avg (fun (v : Fin q → LastDraw) (x y : Side) =>
      ticket (same ∧ y = x) (leafPrice U s a v x) (leafPrice U t b v y)) =
    leaves U s t a b same := by
  rw [split (Equiv.refl (Paired.Start × Trail 6)) (Equiv.refl (Fin 16 × (Fin 6 → Leaves))), leaves]
  refine avg_eq fun v x y => ?_
  rw [← walk_eq, ← avg_mul]
  refine avg_eq fun w i j => ?_
  simp only [Equiv.refl_apply, Prod.mk.injEq, ← and_assoc, leafPrice, peel]

theorem heads_eq (U : ℕ) (s t : Bool) (a b : Marks q) (same : Prop) :
    avg (fun (v : Fin q → FaceDraw) (x y : Faces) =>
      ticket (same ∧ y = x) (facePrice U s a v x) (facePrice U t b v y)) =
    heads U s t a b same := by
  rw [split (Equiv.refl (Paired.Start × LastDraw)) (Equiv.refl (Fin 16 × Side)), heads]
  refine avg_eq fun v x y => ?_
  rw [← leaves_eq, ← avg_mul]
  refine avg_eq fun w i j => ?_
  simp only [Equiv.refl_apply, Prod.mk.injEq, ← and_assoc, facePrice, peel]

theorem covered_eq [NeZero U] (h : m * U = 64) (hu : Pair54.Lane.Route U)
    (v : Fin q → Fin 64) (w : Fin q → FaceDraw) (x : Fin U) (l : Faces) :
    View.Route.pathCov U (Set.range fun i => selectionEquiv.symm (v i,w i))
      ((takePath U).symm (x,l)) = facePrice U (tag x.val) (beginAt x v) w l := by
  let H := fun i => selectionEquiv.symm (v i,w i)
  let d := record (make 0 l default) H
  have E (z : View.Ranks) :
      View.Route.coveredD U (Set.range H) (View.ofPath ((takePath U).symm (x,l)) z) ↔
      rankTest U (tag x.val) (beginAt x v) d z := by
    rw [take_make,Equiv.apply_symm_apply]
    exact hand h hu x l H z
  refine (mass_congr E).trans ?_
  exact (pow_one _).symm.trans (charge_eq U (tag x.val) (beginAt x v) d 1)

theorem products_eq [NeZero U] (hu : Pair54.Lane.Route U) (q : ℕ) :
    products U q = roots U q := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  rw [← pair_identity hu]
  change avg (fun (v : Fin q → Selection) (x y : Pth U) =>
    if y = x then 0 else View.Route.pathCov U (Set.range v) x *
      View.Route.pathCov U (Set.range v) y) = _
  rw [split selectionEquiv.symm (takePath U).symm, roots]
  refine avg_eq fun v x y => ?_
  rw [← heads_eq]
  refine avg_eq fun w i j => ?_
  rw [covered_eq h hu, covered_eq h hu, ticket]
  have E : (takePath U).symm (y,j) = (takePath U).symm (x,i) ↔ y = x ∧ j = i := by
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases e : y = x ∧ j = i
  · rw [if_pos e, if_pos (E.mpr e)]
  · rw [if_neg e, if_neg (mt E.mp e)]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Reduce the two ordered root sums to a
-- single representative for each distance, retaining both book tags.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {U q : ℕ}

def rootAt (U : ℕ) [NeZero U] (d : Fin 4) : Fin U :=
  Fin.ofNat U ((![0,32,2,1] : Fin 4 → ℕ) d)

theorem rootAt_dist [NeZero U] (hu : Pair54.Lane.Route U)
    (d : Fin 4) (h : d ≠ 1 ∨ U = 64) :
    clsN 0 (rootAt U d).val 0 = d := by
  change clsN 0 (((![0,32,2,1] : Fin 4 → ℕ) d) % U) 0 = d
  revert d
  rcases hu with rfl|rfl|rfl <;> decide +kernel

theorem class_real (hu : Pair54.Lane.Route U) (x y : Fin U) :
    clsN 0 y.val x.val ≠ 1 ∨ U = 64 := by
  rcases hu with rfl|rfl|rfl
  · left
    unfold clsN
    rw [show mg 0 = 32 from rfl, show ml 0 = 2 from rfl]
    split_ifs <;> omega
  · left
    unfold clsN
    rw [show mg 0 = 32 from rfl, show ml 0 = 2 from rfl]
    split_ifs <;> omega
  · exact Or.inr rfl

theorem class_zero (x y : Fin U) : (clsN 0 y.val x.val = 0) ↔ y = x := by
  unfold clsN
  split_ifs <;> omega

def canonical (U q : ℕ) [NeZero U] : Tariff := fun d s t =>
  umean (Fin q → Fin 64) fun v =>
    heads U s t (beginAt (0 : Fin U) v) (beginAt (rootAt U d) v) (d = 0)

theorem canonical_eq [NeZero U] (hu : Pair54.Lane.Route U) (q : ℕ) :
    products U q = byRoot U (canonical U q) := by
  rw [products_eq hu, roots, avg, byRoot, ShrincsGolfCandidate.CodeW.Fire.umean_comm]
  refine umean_congr fun x => ?_
  rw [umean_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [canonical, class_zero]
  let d := clsN 0 y.val x.val
  exact root_eq hu (fun a b => heads U (tag x.val) (tag y.val) a b (y = x))
    x y 0 (rootAt U d) (rootAt_dist hu d (class_real hu x y)).symm

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Sparse joint weights for each ordered pair of root classes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
attribute [local instance 10] Classical.propDecidable

namespace Root
open Pair54.Row.Live (weights)

abbrev Atom := ℕ × Fin 4 × Fin 4

def pairs (U : ℕ) (d : Fin 4) : List Atom :=
  let a := weights U 0
  let b := weights U 1
  let c := weights U 2
  if d = 0 then [(a,0,0),(b,1,1),(c,2,2),(32,3,3)]
  else if d = 1 then [(a,0,1),(a,1,0),(c,2,2),(32,3,3)]
  else if d = 2 then [(a,0,2),(a,2,0),(b,1,2),(b,2,1),(c-(a+b),2,2),(32,3,3)]
  else [(a,0,3),(a,3,0),(b,1,3),(b,3,1),(c,2,3),(c,3,2)]

def mix (l : List Atom) (f : Fin 4 → Fin 4 → ℚ) :=
  (l.map fun w => (w.1:ℚ) * f w.2.1 w.2.2).sum

variable {U q : ℕ}

theorem mix_eq (hu : Pair54.Lane.Route U) (d : Fin 4) (h : d ≠ 1 ∨ U = 64)
    (f : Fin 4 → Fin 4 → ℚ) :
    (∑ i : Fin 4, (weights U i:ℚ) * f i (max i d)) +
    (∑ i : Fin 4, (weights U i:ℚ) * (if i < d then f d i - f d d else 0)) =
    mix (pairs U d) f := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  rcases hu with rfl|rfl|rfl <;> fin_cases d
  · change (↑(4:ℕ) * f 0 0 + ↑(0:ℕ) * f 1 1 + ↑(28:ℕ) * f 2 2 + ↑(32:ℕ) * f 3 3) +
      (↑(4:ℕ) * 0 + ↑(0:ℕ) * 0 + ↑(28:ℕ) * 0 + ↑(32:ℕ) * 0) =
      (↑(4:ℕ) * f 0 0 + (↑(0:ℕ) * f 1 1 + (↑(28:ℕ) * f 2 2 + (↑(32:ℕ) * f 3 3 + 0))))
    norm_num
    ring
  · exact (h.elim (fun h => h rfl) (by decide : 16 = 64 → False)).elim
  · change (↑(4:ℕ) * f 0 2 + ↑(0:ℕ) * f 1 2 + ↑(28:ℕ) * f 2 2 + ↑(32:ℕ) * f 3 3) +
      (↑(4:ℕ) * (f 2 0 - f 2 2) + ↑(0:ℕ) * (f 2 1 - f 2 2) + ↑(28:ℕ) * 0 + ↑(32:ℕ) * 0) =
      (↑(4:ℕ) * f 0 2 + (↑(4:ℕ) * f 2 0 + (↑(0:ℕ) * f 1 2 + (↑(0:ℕ) * f 2 1 + (↑(24:ℕ) * f 2 2 + (↑(32:ℕ) * f 3 3 + 0))))))
    norm_num
    ring
  · change (↑(4:ℕ) * f 0 3 + ↑(0:ℕ) * f 1 3 + ↑(28:ℕ) * f 2 3 + ↑(32:ℕ) * f 3 3) +
      (↑(4:ℕ) * (f 3 0 - f 3 3) + ↑(0:ℕ) * (f 3 1 - f 3 3) + ↑(28:ℕ) * (f 3 2 - f 3 3) + ↑(32:ℕ) * 0) =
      (↑(4:ℕ) * f 0 3 + (↑(4:ℕ) * f 3 0 + (↑(0:ℕ) * f 1 3 + (↑(0:ℕ) * f 3 1 + (↑(28:ℕ) * f 2 3 + (↑(28:ℕ) * f 3 2 + 0))))))
    norm_num
    ring
  · change (↑(2:ℕ) * f 0 0 + ↑(0:ℕ) * f 1 1 + ↑(30:ℕ) * f 2 2 + ↑(32:ℕ) * f 3 3) +
      (↑(2:ℕ) * 0 + ↑(0:ℕ) * 0 + ↑(30:ℕ) * 0 + ↑(32:ℕ) * 0) =
      (↑(2:ℕ) * f 0 0 + (↑(0:ℕ) * f 1 1 + (↑(30:ℕ) * f 2 2 + (↑(32:ℕ) * f 3 3 + 0))))
    norm_num
    ring
  · exact (h.elim (fun h => h rfl) (by decide : 32 = 64 → False)).elim
  · change (↑(2:ℕ) * f 0 2 + ↑(0:ℕ) * f 1 2 + ↑(30:ℕ) * f 2 2 + ↑(32:ℕ) * f 3 3) +
      (↑(2:ℕ) * (f 2 0 - f 2 2) + ↑(0:ℕ) * (f 2 1 - f 2 2) + ↑(30:ℕ) * 0 + ↑(32:ℕ) * 0) =
      (↑(2:ℕ) * f 0 2 + (↑(2:ℕ) * f 2 0 + (↑(0:ℕ) * f 1 2 + (↑(0:ℕ) * f 2 1 + (↑(28:ℕ) * f 2 2 + (↑(32:ℕ) * f 3 3 + 0))))))
    norm_num
    ring
  · change (↑(2:ℕ) * f 0 3 + ↑(0:ℕ) * f 1 3 + ↑(30:ℕ) * f 2 3 + ↑(32:ℕ) * f 3 3) +
      (↑(2:ℕ) * (f 3 0 - f 3 3) + ↑(0:ℕ) * (f 3 1 - f 3 3) + ↑(30:ℕ) * (f 3 2 - f 3 3) + ↑(32:ℕ) * 0) =
      (↑(2:ℕ) * f 0 3 + (↑(2:ℕ) * f 3 0 + (↑(0:ℕ) * f 1 3 + (↑(0:ℕ) * f 3 1 + (↑(30:ℕ) * f 2 3 + (↑(30:ℕ) * f 3 2 + 0))))))
    norm_num
    ring
  · change (↑(1:ℕ) * f 0 0 + ↑(1:ℕ) * f 1 1 + ↑(30:ℕ) * f 2 2 + ↑(32:ℕ) * f 3 3) +
      (↑(1:ℕ) * 0 + ↑(1:ℕ) * 0 + ↑(30:ℕ) * 0 + ↑(32:ℕ) * 0) =
      (↑(1:ℕ) * f 0 0 + (↑(1:ℕ) * f 1 1 + (↑(30:ℕ) * f 2 2 + (↑(32:ℕ) * f 3 3 + 0))))
    norm_num
    ring
  · change (↑(1:ℕ) * f 0 1 + ↑(1:ℕ) * f 1 1 + ↑(30:ℕ) * f 2 2 + ↑(32:ℕ) * f 3 3) +
      (↑(1:ℕ) * (f 1 0 - f 1 1) + ↑(1:ℕ) * 0 + ↑(30:ℕ) * 0 + ↑(32:ℕ) * 0) =
      (↑(1:ℕ) * f 0 1 + (↑(1:ℕ) * f 1 0 + (↑(30:ℕ) * f 2 2 + (↑(32:ℕ) * f 3 3 + 0))))
    norm_num
    ring
  · change (↑(1:ℕ) * f 0 2 + ↑(1:ℕ) * f 1 2 + ↑(30:ℕ) * f 2 2 + ↑(32:ℕ) * f 3 3) +
      (↑(1:ℕ) * (f 2 0 - f 2 2) + ↑(1:ℕ) * (f 2 1 - f 2 2) + ↑(30:ℕ) * 0 + ↑(32:ℕ) * 0) =
      (↑(1:ℕ) * f 0 2 + (↑(1:ℕ) * f 2 0 + (↑(1:ℕ) * f 1 2 + (↑(1:ℕ) * f 2 1 + (↑(28:ℕ) * f 2 2 + (↑(32:ℕ) * f 3 3 + 0))))))
    norm_num
    ring
  · change (↑(1:ℕ) * f 0 3 + ↑(1:ℕ) * f 1 3 + ↑(30:ℕ) * f 2 3 + ↑(32:ℕ) * f 3 3) +
      (↑(1:ℕ) * (f 3 0 - f 3 3) + ↑(1:ℕ) * (f 3 1 - f 3 3) + ↑(30:ℕ) * (f 3 2 - f 3 3) + ↑(32:ℕ) * 0) =
      (↑(1:ℕ) * f 0 3 + (↑(1:ℕ) * f 3 0 + (↑(1:ℕ) * f 1 3 + (↑(1:ℕ) * f 3 1 + (↑(30:ℕ) * f 2 3 + (↑(30:ℕ) * f 3 2 + 0))))))
    norm_num
    ring

theorem single (hu : Pair54.Lane.Route U) (x y : Fin U) (d : Fin 4)
    (hd : clsN 0 y.val x.val = d) (f : Fin 4 → Fin 4 → ℚ) :
    umean (Fin 64) (fun v => f (label x v) (label y v)) = mix (pairs U d) f / 64 := by
  have H := class_real hu x y
  rw [hd] at H
  rw [joint_root f hu x y,hd,
    Live.start_one hu (fun i => f i (max i d)),
    Live.start_one hu (fun i => if i < d then f d i - f d d else 0),← add_div]
  exact congrArg (· / 64) (mix_eq hu d H f)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Conditional on the order bits, a middle
-- block is exactly two transitions. The visitor bits are reused.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem avg_comm (f : C → (Fin q → A) → B → B → ℚ) :
    avg (fun v x y => umean C fun t => f t v x y) = umean C (fun t => avg (f t)) := by
  symm
  unfold avg
  rw [commute]
  refine umean_congr fun v => ?_
  rw [commute]
  exact umean_congr fun x => umean_sum univ (fun y t => f t v x y)

def unitPair (B : Type) : Unit × B ≃ B where
  toFun x := x.2
  invFun x := ((),x)
  left_inv _ := rfl
  right_inv _ := rfl

theorem avg_first (f : (Fin q → A × C) → B → B → ℚ) :
    avg f = umean (Fin q → A) fun v =>
      avg fun (w : Fin q → C) x y => f (fun i => (v i,w i)) x y := by
  rw [split (Equiv.refl (A × C)) (unitPair B)]
  unfold avg
  simp only [unitPair, Equiv.coe_fn_mk, Equiv.refl_apply, Fintype.sum_unique, umean_const]

abbrev Bits (q : ℕ) := Fin q → Fin 2

def nextAt (r : ℕ) (a : Marks q) (x : Fin 8) (v : Fin q → Atom) :=
  advance r a ((x,0),v)

def rate (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v : Fin q → Atom) :=
  mass fun i : Fin 256 => middle rear (s,o) a ((x,i),v)

def half (r : ℕ) (rear : Bool) (s t : Fin 2) (o : Bits q) (f : Charge q) :
    Charge q := fun a b same =>
  avg fun (v : Fin q → Atom) (x y : Fin 8) =>
    rate rear s o a x v * rate rear t o b y v *
      f (nextAt r a x v) (nextAt r b y v) (same ∧ y = x)

def ordered (r : ℕ) (s : Fin 2) (o : Bits q)
    (a : Marks q) (x : Leaves) (w : Fin q → Atom × Atom) :=
  rate false s o a x.1 (fun i => (w i).1) *
    rate true s o (nextAt r a x.1 (fun i => (w i).1)) x.2 (fun i => (w i).2)

theorem chance_eq (r : ℕ) (o : Bits q) (a : Marks q) (x : Leaves)
    (w : Fin q → Atom × Atom) :
    chance middle r a (x,fun i => (o i,w i)) =
      umean (Fin 2) (fun s => ordered r s o a x w) := by
  unfold chance
  rw [umean_prod]
  refine umean_congr fun s => ?_
  exact mass_and (fun i => middle false (s,o) a ((x.1,i),fun j => (w j).1))
    (fun i => middle true (s,o) (nextAt r a x.1 (fun j => (w j).1))
      ((x.2,i),fun j => (w j).2))

def after (r : ℕ) (a : Marks q) (x : Leaves) (w : Fin q → Atom × Atom) :=
  nextAt (r+1) (nextAt r a x.1 (fun j => (w j).1)) x.2 (fun j => (w j).2)

theorem two_draws (r : ℕ) (a b : Marks q) (same : Prop) (s t : Fin 2) (o : Bits q)
    (f : Charge q) :
    avg (fun (w : Fin q → Atom × Atom) (x y : Leaves) =>
      ordered r s o a x w * ordered r t o b y w *
      f (after r a x w) (after r b y w) (same ∧ y = x)) =
    half r false s t o (half (r+1) true s t o f) a b same := by
  rw [split (Equiv.refl (Atom × Atom)) (Equiv.refl (Fin 8 × Fin 8)), half]
  refine avg_eq fun v x y => ?_
  rw [half, ← avg_mul]
  refine avg_eq fun w i j => ?_
  simp only [Equiv.refl_apply, Prod.mk.injEq, ← and_assoc, ordered, after]
  rw [mul_mul_mul_comm, mul_assoc]

theorem step_eq (r : ℕ) (f : Charge q) (a b : Marks q) (same : Prop) :
    step r f a b same =
      umean (Bits q) fun o => umean (Fin 2 × Fin 2) fun p =>
        half r false p.1 p.2 o (half (r+1) true p.1 p.2 o f) a b same := by
  rw [step, avg_first]
  refine umean_congr fun o => ?_
  simp_rw [← two_draws]
  rw [← avg_comm]
  refine avg_eq fun w x y => ?_
  rw [chance_eq, chance_eq, ← umean_prod_mul, ← umean_mul_right]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. End of the product recurrence. Terminal
-- ranks contribute the original single-owner moments. Distinct owners
-- use disjoint coordinates, so their two first moments multiply.
-- Adapted from the opening independence argument in PathIntegral.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (terminal)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
attribute [local instance 10] Classical.propDecidable

variable {q U : ℕ} {A : Type}

def chooseAt (P : Fin q → Prop) (x y : Fin q → A) := fun i => if P i then x i else y i

theorem choose_twice (P : Fin q → Prop) (x y : Fin q → A) :
    chooseAt P (chooseAt P x y) (chooseAt P y x) = x := by
  funext i
  simp only [chooseAt]
  split <;> rfl

def exchange (P : Fin q → Prop) : Equiv.Perm ((Fin q → A) × (Fin q → A)) where
  toFun p := (chooseAt P p.1 p.2,chooseAt P p.2 p.1)
  invFun p := (chooseAt P p.1 p.2,chooseAt P p.2 p.1)
  left_inv _ := Prod.ext (choose_twice _ _ _) (choose_twice _ _ _)
  right_inv _ := Prod.ext (choose_twice _ _ _) (choose_twice _ _ _)

def uses (P : Fin q → Prop) (f : (Fin q → A) → ℚ) : Prop :=
  ∀ x y, (∀ i, P i → x i = y i) → f x = f y

theorem independent [Fintype A] [Nonempty A] {f g : (Fin q → A) → ℚ}
    {P Q : Fin q → Prop} (d : ∀ i, P i → ¬Q i) (hf : uses P f) (hg : uses Q g) :
    umean (Fin q → A) (fun x => f x * g x) =
      umean (Fin q → A) f * umean (Fin q → A) g := by
  rw [← umean_prod_fst (B := Fin q → A) (fun x => f x * g x),
    ← umean_equiv (exchange P),← umean_prod_mul]
  refine umean_congr fun p => ?_
  change f (chooseAt P p.1 p.2) * g (chooseAt P p.1 p.2) = _
  rw [hf (chooseAt P p.1 p.2) p.1 (fun i hi => by rw [chooseAt,if_pos hi]),
      hg (chooseAt P p.1 p.2) p.2
        (fun i hi => by rw [chooseAt,if_neg (fun e => d i e hi)])]

theorem finish_local (U : ℕ) (s : Bool) (a : Marks q) :
    uses (fun i => a i = 0) (finish U s a) := by
  intro x y he
  rw [finish, finish, pow_one, pow_one]
  refine mass_congr fun t => ?_
  simp only [Live.accepts, Live.tip, drawLast, show (14 : Fin 15).val = 14 from rfl,
    Nat.lt_irrefl, if_false, false_implies, false_and, true_and, or_false]
  refine forall_congr' fun j => forall_congr' fun _ => exists_congr fun i =>
    and_congr_right fun hi => ?_
  rw [he i hi]

theorem finish_first (U : ℕ) (s : Bool) (a : Marks q) :
    umean (Fin q → Stop) (finish U s a) = terminal 1 a :=
  terminal_eq U s a (.inl rfl)

theorem finish_square (U : ℕ) (s t : Bool) (a : Marks q) :
    umean (Fin q → Stop) (fun w => finish U s a w * finish U t a w) = terminal 2 a := by
  refine Eq.trans ?_ (terminal_eq U s a (.inr rfl))
  refine umean_congr fun w => ?_
  rw [finish, finish, pow_one, pow_one, sq]
  rfl

theorem end_eq (U : ℕ) (s t : Bool) {d : Fin 4} {a b : Marks q}
    (h : relation d a b) (same : Prop) :
    endCost U s t a b same =
      if same then 0 else if d = 0 then terminal 2 a else terminal 1 a * terminal 1 b := by
  by_cases e : same
  · simp only [endCost, ticket, if_pos e, umean_const]
  simp only [endCost, ticket, if_neg e]
  by_cases f : d = 0
  · subst d
    rw [if_pos rfl, ← equal h]
    exact finish_square U s t a
  rw [if_neg f, independent (separate h f) (finish_local U s a) (finish_local U t b),
    finish_first, finish_first]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Condition on the visitor leaves. Only
-- the rank variables remain in each joint transition coefficient.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (digitAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

variable {q L : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

abbrev WordFn := ℕ → ℕ
abbrev Branches (L : ℕ) := Fin (2 ^ L)
abbrev Field (q L : ℕ) (B : Type) :=
  Marks q → Branches L → (Fin q → Branches L) → (Fin q → B) → ℚ

def pay (L : ℕ) (target : A → WordFn) (visitors : Fin q → B → WordFn) :
    Field q L B := fun a x w z =>
  mass fun i => localAt L a x.val (fun j => (w j).val) (target i)
    (fun j => visitors j (z j))

def joint (p t : (Fin q → B) → ℚ) := umean (Fin q → B) fun z => p z * t z

def hop (r : ℕ) (a : Marks q) (x : Branches L) (w : Fin q → Branches L) :=
  moved r a x.val fun i => (w i).val

def turn (r : ℕ) (p t : Field q L B) (f : Charge q) : Charge q := fun a b same =>
  avg fun w x y => joint (p a x w) (t b y w) *
    f (hop r a x w) (hop r b y w) (same ∧ y = x)

theorem avg_ranks (f : (Fin q → A × B) → C → C → ℚ) :
    avg f = avg fun (w : Fin q → A) x y =>
      umean (Fin q → B) fun z => f (fun i => (w i,z i)) x y := by
  rw [avg_first]
  refine umean_congr fun w => ?_
  rw [avg, commute]
  exact umean_congr fun x => umean_sum univ (fun y (z : Fin q → B) => f (fun i => (w i,z i)) x y)

def mid (rear : Bool) (s : Fin 2) (o : Bits q) : Field q 3 (Fin 256) :=
  pay 3 (digitAt (energy s rear)) (fun i => digitAt (energy (o i) rear))

theorem rate_eq (rear : Bool) (s : Fin 2) (o : Bits q) (a : Marks q)
    (x : Fin 8) (w : Fin q → Fin 8) (z : Fin q → Fin 256) :
    rate rear s o a x (fun i => (w i,z i)) = mid rear s o a x w z := by
  unfold rate mid pay
  refine mass_congr fun i => ?_
  simp only [localAt, middle, Paired.direct, shownAt, helps, opens, mem_range] <;> rfl

theorem half_eq (r : ℕ) (rear : Bool) (s t : Fin 2) (o : Bits q) (f : Charge q) :
    half r rear s t o f = turn r (mid rear s o) (mid rear t o) f := by
  funext a b same
  rw [half, avg_ranks, turn]
  refine avg_eq fun w x y => ?_
  rw [joint, ← umean_mul_right]
  refine umean_congr fun z => ?_
  rw [rate_eq, rate_eq]
  rfl

def face (U : ℕ) (s : Bool) : Field q 4 (Fin 512) :=
  pay 4 (digit U s 0) (fun _ z => digit U s 0 (0,z))

def leaf (U : ℕ) (s : Bool) : Field q 4 (Fin 512) :=
  pay 4 (digit U s 1) (fun _ z => digit U s 1 (0,z))

theorem face_eq (U : ℕ) (s : Bool) (a : Marks q)
    (x : Fin 16) (w : Fin q → Fin 16) (z : Fin q → Fin 512) :
    Live.portion U s 0 a (draw0 (x,fun i => (w i,z i))) = face U s a x w z :=
  mass_congr fun i => accepts_eq U s 0 (by decide) a (draw0 (x,fun j => (w j,z j))) i

theorem leaf_eq (U : ℕ) (s : Bool) (a : Marks q)
    (x : Fin 16) (w : Fin q → Fin 16) (z : Fin q → Fin 512) :
    Live.portion U s 1 a (draw1 (x,fun i => (w i,z i))) = leaf U s a x w z :=
  mass_congr fun i => accepts_eq U s 1 (by decide) a (draw1 (x,fun j => (w j,z j))) i

theorem leaves_turn (U : ℕ) (s t : Bool) :
    leaves U s t (q := q) = turn 1 (leaf U s) (leaf U t) (walk U s t 6 start) := by
  funext a b same
  rw [leaves, avg_ranks, turn]
  refine avg_eq fun w x y => ?_
  rw [joint, ← umean_mul_right]
  refine umean_congr fun z => ?_
  rw [pow_one, pow_one, leaf_eq, leaf_eq]
  rfl

theorem heads_turn (U : ℕ) (s t : Bool) :
    heads U s t (q := q) = turn 0 (face U s) (face U t) (leaves U s t) := by
  funext a b same
  rw [heads, avg_ranks, turn]
  refine avg_eq fun w x y => ?_
  rw [joint, ← umean_mul_right]
  refine umean_congr fun z => ?_
  rw [pow_one, pow_one, face_eq, face_eq]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Leaf permutations preserving the binary
-- subtree relation and the next low residue preserve all charges.
-- The same permutation acts on both targets and on every visitor.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q L : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

structure Isometry (r : ℕ) (e : Equiv.Perm (Branches L)) : Prop where
  agree : ∀ j ≤ L, ∀ x y, agr L j (e x).val (e y).val ↔ agr L j x.val y.val
  next : ∀ c x y, nt r c (e x).val (e y).val = nt r c x.val y.val

def crowd (e : Equiv.Perm (Branches L)) (w : Fin q → Branches L) := fun i => e (w i)

theorem hop_same {r : ℕ} {e : Equiv.Perm (Branches L)} (h : Isometry r e)
    (a : Marks q) (x : Branches L) (w : Fin q → Branches L) :
    hop r a (e x) (crowd e w) = hop r a x w :=
  funext fun _ => h.next _ _ _

theorem at_leaf (a : Marks q) (w : Fin q → Branches L)
    (e : Equiv.Perm (Branches L)) (x : Branches L) :
    (∃ i, a i ≤ 1 ∧ (crowd e w i).val = (e x).val) ↔
      ∃ i, a i ≤ 1 ∧ (w i).val = x.val := by
  simp only [crowd, Fin.val_inj, Equiv.apply_eq_iff_eq]

theorem full_same {r : ℕ} {e : Equiv.Perm (Branches L)} (h : Isometry r e)
    (a : Marks q) (x : Branches L) (w : Fin q → Branches L) (j : ℕ) (hj : j < L) :
    (∀ y < 2 ^ L, agr L j (e x).val y → ¬agr L (j+1) (e x).val y →
        ∃ i, a i ≤ 1 ∧ (crowd e w i).val = y) ↔
      ∀ y < 2 ^ L, agr L j x.val y → ¬agr L (j+1) x.val y →
        ∃ i, a i ≤ 1 ∧ (w i).val = y := by
  have E (y : Branches L) :
      (agr L j (e x).val (e y).val → ¬agr L (j+1) (e x).val (e y).val →
        ∃ i, a i ≤ 1 ∧ (crowd e w i).val = (e y).val) ↔
      (agr L j x.val y.val → ¬agr L (j+1) x.val y.val →
        ∃ i, a i ≤ 1 ∧ (w i).val = y.val) := by
    rw [at_leaf, h.agree _ hj.le, h.agree _ hj]
  constructor
  · intro H y hy
    exact (E ⟨y,hy⟩).mp (H _ (e ⟨y,hy⟩).isLt)
  · intro H y hy
    obtain ⟨z,hz⟩ := e.surjective (⟨y,hy⟩ : Branches L)
    have V := (E z).mpr (H _ z.isLt)
    rw [hz] at V
    exact V

theorem pay_same {r : ℕ} {e : Equiv.Perm (Branches L)} (h : Isometry r e)
    (a : Marks q) (x : Branches L) (w : Fin q → Branches L) (z : Fin q → B)
    (t : A → WordFn) (v : Fin q → B → WordFn) :
    pay L t v a (e x) (crowd e w) z = pay L t v a x w z := by
  refine mass_congr fun p => ?_
  refine and_congr (or_congr Iff.rfl (at_leaf a w e x)) ?_
  refine forall_congr' fun j => forall_congr' fun hj =>
    or_congr (exists_congr fun i => and_congr Iff.rfl ?_) (full_same h a x w j hj)
  exact and_congr (h.agree j hj.le x (w i))
    (or_congr (not_congr (h.agree (j+1) hj x (w i))) Iff.rfl)

def atTwo (r : ℕ) (p t : Field q L B) (f : Charge q) (a b : Marks q)
    (same : Prop) (x y : Branches L) :=
  umean (Fin q → Branches L) fun w => joint (p a x w) (t b y w) *
    f (hop r a x w) (hop r b y w) (same ∧ y = x)

theorem turn_at (r : ℕ) (p t : Field q L B) (f : Charge q) (a b : Marks q)
    (same : Prop) :
    turn r p t f a b same =
      umean (Branches L) fun x => ∑ y, atTwo r p t f a b same x y := by
  rw [turn,avg,commute]
  refine umean_congr fun x => ?_
  rw [umean_sum]
  rfl

theorem atTwo_eq {r : ℕ} {e : Equiv.Perm (Branches L)} (h : Isometry r e)
    (t : A → WordFn) (s : C → WordFn) (v u : Fin q → B → WordFn)
    (f : Charge q) (a b : Marks q) (same : Prop) (x y : Branches L) :
    atTwo r (pay L t v) (pay L s u) f a b same (e x) (e y) =
      atTwo r (pay L t v) (pay L s u) f a b same x y := by
  rw [atTwo, ← umean_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) e)]
  refine umean_congr fun w => ?_
  have E : Equiv.arrowCongr (Equiv.refl (Fin q)) e w = crowd e w := rfl
  rw [E, hop_same h, hop_same h, Equiv.apply_eq_iff_eq,
    show pay L t v a (e x) (crowd e w) = pay L t v a x w from
      funext (fun z => pay_same h a x w z t v),
    show pay L s u b (e y) (crowd e w) = pay L s u b y w from
      funext (fun z => pay_same h b y w z s u)]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Translate the first leaf to zero before
-- grouping the remaining target leaves. This reuses the class and
-- prefix translation identities of CodeWLiveRank.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {q L : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def slide (x : Branches L) : Equiv.Perm (Branches L) :=
  let e (y : Branches L) : Branches L :=
    ⟨y.val ^^^ x.val, Nat.xor_lt_two_pow y.isLt x.isLt⟩
  have H (y) : e (e y) = y := Fin.ext (by simp [e,Nat.xor_assoc])
  ⟨e,e,H,H⟩

theorem slide_origin (x : Branches L) : slide x 0 = x :=
  Fin.ext (Nat.zero_xor _)

theorem delta (x y z : ℕ) : (y ^^^ x) ^^^ (z ^^^ x) = y ^^^ z := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc x, Nat.xor_comm x z, Nat.xor_assoc z,
    Nat.xor_self,Nat.xor_zero]

theorem slide_iso (r : ℕ) (x : Branches L) : Isometry r (slide x) := by
  constructor
  · intro j _ y z
    rw [Live.agree_zero, Live.agree_zero L j y.val]
    change agr L j 0 ((z.val ^^^ x.val) ^^^ (y.val ^^^ x.val)) ↔ _
    rw [delta]
  · intro c y z
    rw [Live.next_zero, Live.next_zero r c y.val]
    change nt r c 0 ((z.val ^^^ x.val) ^^^ (y.val ^^^ x.val)) = _
    rw [delta]

theorem turn_zero (r : ℕ) (t : A → WordFn) (s : C → WordFn)
    (v u : Fin q → B → WordFn) (f : Charge q) (a b : Marks q) (same : Prop) :
    turn r (pay L t v) (pay L s u) f a b same =
      ∑ y, atTwo r (pay L t v) (pay L s u) f a b same 0 y := by
  rw [turn_at]
  refine Eq.trans ?_ (umean_const (Branches L) _)
  refine umean_congr fun x => ?_
  rw [← Equiv.sum_comp (slide x)]
  refine sum_congr rfl fun y _ => ?_
  simpa only [slide_origin] using atTwo_eq (slide_iso r x) t s v u f a b same 0 y

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. One middle-round draw has a leaf, a
-- visitor digit row and a visitor order bit. The first round draws
-- the bit and passes it to the second, where it stays fixed.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q : ℕ}

def lane (r : ℕ) (rear : Bool) (s t : Fin 2) (o : Bits q) (f : Charge q)
    (a b : Marks q) (same : Prop) (y : Fin 8) :=
  umean (Fin q → Atom) fun v =>
    rate rear s o a 0 v * rate rear t o b y v *
      f (nextAt r a 0 v) (nextAt r b y v) (same ∧ y = 0)

def openAtom (q : ℕ) :
    (Fin q → Fin 8) × (Fin q → Fin 256) ≃ (Fin q → Atom) :=
  (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin 8) (fun _ => Fin 256)).symm

theorem half_zero (r : ℕ) (rear : Bool) (s t : Fin 2) (o : Bits q)
    (f : Charge q) (a b : Marks q) (same : Prop) :
    half r rear s t o f a b same = ∑ y, lane r rear s t o f a b same y := by
  rw [half_eq, mid, mid, turn_zero]
  refine sum_congr rfl fun y _ => ?_
  rw [atTwo,lane]
  conv_rhs => rw [← umean_equiv (openAtom q), umean_prod]
  refine umean_congr fun w => ?_
  rw [joint, ← umean_mul_right]
  refine umean_congr fun z => ?_
  rw [show openAtom q (w,z) = fun i => (w i,z i) from rfl, rate_eq, rate_eq]
  rfl

abbrev Pick := Fin 2 × Atom
abbrev Pack (q : ℕ) := Fin q → Pick

def obs (rear : Bool) (o : Bits q) (w : Pack q) : Bits q :=
  if rear then o else fun i => (w i).1

def marked (w : Pack q) := fun i => (w i).2

def ask (rear : Bool) (s : Fin 2) (o : Bits q) (a : Marks q)
    (x : Fin 8) (w : Pack q) := rate rear s (obs rear o w) a x (marked w)

def arrive (r : ℕ) (a : Marks q) (x : Fin 8) (w : Pack q) :=
  nextAt r a x (marked w)

def coupled (r : ℕ) (rear : Bool) (s t : Fin 2) (o : Bits q)
    (F : Bits q → Charge q) (a b : Marks q) (same : Prop) :=
  ∑ y, umean (Pack q) fun w =>
    ask rear s o a 0 w * ask rear t o b y w *
      F (obs rear o w) (arrive r a 0 w) (arrive r b y w) (same ∧ y = 0)

def openPick (q : ℕ) : Bits q × (Fin q → Atom) ≃ Pack q :=
  (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin 2) (fun _ => Atom)).symm

theorem coupled_front (r : ℕ) (s t : Fin 2) (o : Bits q)
    (F : Bits q → Charge q) (a b : Marks q) (same : Prop) :
    coupled r false s t o F a b same =
      umean (Bits q) fun z => half r false s t z (F z) a b same := by
  simp only [coupled,half_zero,umean_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← umean_equiv (openPick q), umean_prod]
  rfl

theorem coupled_rear (r : ℕ) (s t : Fin 2) (o : Bits q)
    (F : Bits q → Charge q) (a b : Marks q) (same : Prop) :
    coupled r true s t o F a b same =
      half r true s t o (F o) a b same := by
  rw [coupled,half_zero]
  refine sum_congr rfl fun y _ => ?_
  rw [← umean_equiv (openPick q), umean_prod]
  exact umean_const (Bits q) (lane r true s t o (F o) a b same y)

theorem coupled_rear_fun (r : ℕ) (s t : Fin 2) (o : Bits q)
    (F : Bits q → Charge q) :
    coupled r true s t o F = half r true s t o (F o) :=
  funext fun a => funext fun b => funext fun same => coupled_rear r s t o F a b same

theorem step_coupled (r : ℕ) (f : Charge q) (a b : Marks q) (same : Prop) :
    step r f a b same =
      umean (Fin 2 × Fin 2) fun p =>
        coupled r false p.1 p.2 (fun _ => 0) (fun z =>
          coupled (r+1) true p.1 p.2 z (fun _ => f)) a b same := by
  rw [step_eq,commute]
  simp only [coupled_front, coupled_rear_fun]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Draw the two active groups and the rest
-- independently once their index sets are fixed. The rest always
-- stays a common draw until the relevant leaves are compared.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {A : Type} [Fintype A] [Nonempty A] {a b : Marks q}

theorem mix (P : Fin q → Prop) (f : (Fin q → A) → ℚ) :
    umean (Fin q → A) f =
      umean (Fin q → A) fun x => umean (Fin q → A) fun y => f (chooseAt P x y) := by
  rw [← umean_prod_fst (B := Fin q → A) f, ← umean_equiv (exchange P), umean_prod]
  rfl

def active (a : Marks q) (i : Fin q) := a i ≤ 1

def deal (a b : Marks q) (v w z : Fin q → A) :=
  chooseAt (active a) v (chooseAt (active b) w z)

theorem deal_mean (a b : Marks q) (f : (Fin q → A) → ℚ) :
    umean (Fin q → A) f =
      umean (Fin q → A) fun v => umean (Fin q → A) fun w =>
        umean (Fin q → A) fun z => f (deal a b v w z) := by
  rw [mix (active a)]
  exact umean_congr fun v => mix (active b) (fun u => f (chooseAt (active a) v u))

omit [Fintype A] [Nonempty A]

theorem left_deal {f : (Fin q → A) → ℚ} (hf : uses (active a) f)
    (b : Marks q) (v w z : Fin q → A) :
    f (deal a b v w z) = f v := by
  refine hf _ _ fun i hi => ?_
  simp only [deal, chooseAt, if_pos hi]

theorem swap_deal {d : Fin 4} (h : relation d a b) (hd : 1 < d)
    (v w z : Fin q → A) :
    deal a b v w z = deal b a w v z := by
  funext i
  simp only [deal,chooseAt]
  by_cases hi : active a i
  · have hb : ¬active b i := (direct h hd i hi).not_ge
    simp only [if_pos hi,if_neg hb]
  simp only [if_neg hi]

theorem right_deal {d : Fin 4} (h : relation d a b) (hd : 1 < d)
    {f : (Fin q → A) → ℚ} (hf : uses (active b) f) (v w z : Fin q → A) :
    f (deal a b v w z) = f w := by
  rw [swap_deal h hd, left_deal hf]

def residual (a b : Marks q) (i : Fin q) := 1 < a i ∧ 1 < b i

theorem deal_residual (v w z : Fin q → A) (i : Fin q) (h : residual a b i) :
    deal a b v w z i = z i := by
  have ha : ¬active a i := h.1.not_ge
  have hb : ¬active b i := h.2.not_ge
  simp only [deal,chooseAt,if_neg ha,if_neg hb]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Only active visitors affect the current
-- rate. Equal next leaves can revive a visitor from distance one.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q : ℕ}

theorem ask_nonneg (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v : Pack q) :
    0 ≤ ask rear s o a x v := by
  unfold ask rate mass
  exact umean_nonneg fun i => by split <;> simp

theorem asks_active (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (x : Fin 8) :
    uses (active a) (ask rear s o a x) := by
  intro v w h
  have E (i : Fin q) (hi : a i ≤ 1) : marked v i = marked w i :=
    congrArg Prod.snd (h i hi)
  have D (i : Fin q) (hi : a i ≤ 1) : obs rear o v i = obs rear o w i := by
    cases rear <;> simp [obs,h i hi]
  have O (y : ℕ) : opens a (marked v) y ↔ opens a (marked w) y := by
    exact exists_congr fun i => and_congr_right fun hi => by rw [E i hi]
  refine mass_congr fun y => ?_
  simp only [middle,Paired.direct,shownAt,O]
  refine and_congr Iff.rfl (forall_congr' fun j =>
    forall_congr' fun _ => or_congr ?_ Iff.rfl)
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have hi' : a i ≤ 1 := by rw [hi]; decide
  rw [E i hi', D i hi']

def whereAt (v : Pack q) (i : Fin q) := (v i).2.1

theorem arrive_active {r : ℕ} (hr : 2 ≤ r) (a : Marks q) (x : Fin 8) (v : Pack q)
    (i : Fin q) :
    arrive r a x v i = 0 ↔ active a i ∧ whereAt v i = x := by
  simpa only [arrive,nextAt,active,whereAt,marked,Fin.val_inj] using
    advance_owner _ hr a ((x,0),marked v) i

theorem arrive_one {r : ℕ} (hr : 2 ≤ r) (a : Marks q) (x : Fin 8) (v : Pack q)
    (i : Fin q) :
    arrive r a x v i = 1 ↔ a i = 2 ∧ whereAt v i = x := by
  rw [arrive,nextAt,advance_middle _ hr]
  change ((if (whereAt v i).val = x.val then closer (a i) else 3) = 1) ↔ _
  simp only [Fin.val_inj]
  split
  next h => rw [and_iff_left h]; generalize a i = c; fin_cases c <;> decide
  next h => simp [h]

theorem arrive_two {r : ℕ} (hr : 2 ≤ r) (a : Marks q) (x : Fin 8) (v : Pack q)
    (i : Fin q) :
    arrive r a x v i = 2 ↔ a i = 3 ∧ whereAt v i = x := by
  rw [arrive,nextAt,advance_middle _ hr]
  change ((if (whereAt v i).val = x.val then closer (a i) else 3) = 2) ↔ _
  simp only [Fin.val_inj]
  split
  next h => rw [and_iff_left h]; generalize a i = c; fin_cases c <;> decide
  next h => simp [h]

theorem arrive_related {r : ℕ} (hr : 2 ≤ r) {d : Fin 4} {a b : Marks q}
    (h : relation d a b) (x y : Fin 8) (v : Pack q) :
    relation (if y = x then closer d else 3) (arrive r a x v) (arrive r b y v) := by
  have E : nt r d x.val y.val = if y = x then closer d else 3 := by
    have H : ml (r+1) = 8 := by
      rw [ml,if_neg (show r+1 ≠ 0 by omega),if_neg (show r+1 ≠ 1 by omega)]
    simp only [nt,H,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt,
      Fin.val_inj,closer]
    split <;> simp_all only
  rw [← E]
  exact later h r x.val y.val (fun i => (whereAt v i).val)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Geometrically weight visitors reaching
-- the other target. The sum over all different leaves is bounded
-- before either active group is averaged.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {A B I : Type} [Fintype A] [Fintype B] {c : ℚ}

theorem tilt_sum [DecidableEq I] (hc : 1 ≤ c) (S : Finset I) (f : I → ℕ) :
    (∑ i ∈ S, c ^ f i) + 1 ≤ S.card + c ^ (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, pow_add]
    have H₁ : 0 ≤ c ^ f i - 1 := sub_nonneg.mpr (one_le_pow₀ hc)
    have H₂ : 0 ≤ c ^ (∑ j ∈ S, f j) - 1 := sub_nonneg.mpr (one_le_pow₀ hc)
    linarith only [ih,mul_nonneg H₁ H₂]

def tilted (c k h : ℚ) (v : Fin 8 → ℕ) (y : Fin 8) := if y = 0 then h else k*c^(v y)

def misses (v : Fin 8 → ℕ) := ∑ y ∈ univ.erase 0, v y

theorem tilt_pair (hc : 1 ≤ c) {k k' : ℚ} (hk : 0 ≤ k) (hk' : 0 ≤ k')
    (h h' : ℚ) (v w : Fin 8 → ℕ) :
    (∑ y, tilted c k h v y * tilted c k' h' w y) ≤
      h*h' + 6*(k*k') + (k*c^(misses v)) * (k'*c^(misses w)) := by
  let S := (univ : Finset (Fin 8)).erase 0
  have E := tilt_sum hc S (fun y => v y + w y)
  rw [sum_add_distrib, pow_add, show S.card = 7 by decide, Nat.cast_ofNat] at E
  have R : ∑ y ∈ S, c ^ (v y + w y) ≤ 6 + c ^ misses v * c ^ misses w := by
    change ∑ y ∈ S, c ^ (v y + w y) ≤ 6 + c ^ (∑ y ∈ S, v y) * c ^ (∑ y ∈ S, w y)
    linarith only [E]
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin 8))]
  rw [show tilted c k h v 0 = h from if_pos rfl,
    show tilted c k' h' w 0 = h' from if_pos rfl]
  rw [add_assoc]
  refine add_le_add le_rfl ?_

  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left R (mul_nonneg hk hk'))
    (le_of_eq (by ring)))
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have hy0 : y ≠ 0 := (mem_erase.mp hy).1
  simp only [tilted,if_neg hy0,pow_add]
  ring

structure Estimate where
  core : ℚ
  far : ℚ
  near : ℚ

def Estimate.inner (a b : Estimate) := a.near*b.near + 6*(a.core*b.core) + a.far*b.far

def estimate (c : ℚ) (k h : A → ℚ) (v : A → Fin 8 → ℕ) : Estimate :=
  ⟨umean A k, umean A (fun x => k x * c ^ misses (v x)), umean A h⟩

theorem tilt_mean (hc : 1 ≤ c) {k : A → ℚ} {k' : B → ℚ}
    (hk : ∀ x, 0 ≤ k x) (hk' : ∀ y, 0 ≤ k' y)
    (h : A → ℚ) (h' : B → ℚ) (v : A → Fin 8 → ℕ) (w : B → Fin 8 → ℕ) :
    (∑ y, umean A fun x => umean B fun z =>
      tilted c (k x) (h x) (v x) y * tilted c (k' z) (h' z) (w z) y)
    ≤ (estimate c k h v).inner (estimate c k' h' w) := by
  simp only [← umean_sum]
  refine le_trans (umean_mono fun x => umean_mono fun z =>
    tilt_pair hc (hk x) (hk' z) (h x) (h' z) (v x) (w z)) ?_
  simp only [umean_add, umean_mul_left, umean_mul_right, Estimate.inner, estimate]
  exact le_rfl

theorem inner_cs (x y : Estimate) :
    (x.inner y) ^ 2 ≤ x.inner x * y.inner y := by
  unfold Estimate.inner
  linarith only [sq_nonneg (x.near * y.far - x.far * y.near),
    sq_nonneg (x.core * y.far - x.far * y.core),
    sq_nonneg (x.core * y.near - x.near * y.core)]

theorem inner_le {x y : Estimate} {u w : ℚ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hx : x.inner x ≤ u^2) (hy : y.inner y ≤ w^2) : x.inner y ≤ u*w := by
  have H := (inner_cs x y).trans
    (mul_le_mul hx hy (by
      unfold Estimate.inner
      nlinarith only [sq_nonneg y.near, sq_nonneg y.core, sq_nonneg y.far]) (sq_nonneg _))
  rw [← mul_pow] at H
  exact le_of_sq_le_sq H (mul_nonneg hu hw)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Population of the children. Distinguish
-- hits in the active set from the two residual visitor classes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (first_count)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ}

def total (P : Fin q → Prop) := (univ.filter P).card

theorem total_congr {P Q : Fin q → Prop} (h : ∀ i, P i ↔ Q i) : total P = total Q :=
  congrArg total (funext fun i => propext (h i))

theorem total_mono {P Q : Fin q → Prop} (h : ∀ i, P i → Q i) : total P ≤ total Q :=
  card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩

theorem total_split (P Q : Fin q → Prop) (h : ∀ i, P i → ¬Q i) :
    total (fun i => P i ∨ Q i) = total P + total Q := by
  simp only [total, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : P i
  · simp [hp,h i hp]
  simp [hp]

def taken (P : Fin q → Prop) (v : Pack q) (y : Fin 8) :=
  total fun i => P i ∧ whereAt v i = y

theorem total_filter (P : Fin q → Prop) [DecidablePred P] :
    total P = (univ.filter P).card := by
  refine congrArg Finset.card ?_
  ext i
  simp

theorem taken_sum (P : Fin q → Prop) (v : Pack q) :
    ∑ y, taken P v y = total P := by
  simp only [taken,total,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : P i <;> simp [hp]

theorem taken_misses (P : Fin q → Prop) (v : Pack q) :
    misses (taken P v) = total P - taken P v 0 := by
  rw [← taken_sum P v, ← add_sum_erase _ _ (mem_univ (0 : Fin 8)), Nat.add_sub_cancel_left]
  rfl

theorem population_of (a : Marks q) (j : Fin 4) :
    Live.population a j = total (fun i => a i = j) :=
  (total_filter _).symm

theorem active_size (a : Marks q) : total (active a) = Live.population a 0 +
    Live.population a 1 := by
  have E : total (active a) = (Live.group a).card := total_filter (fun i => a i ≤ 1)
  exact E.trans (Live.group_size a)

theorem next_hits {r : ℕ} (hr : 2 ≤ r) (a : Marks q) (x : Fin 8) (v : Pack q) :
    Live.population (arrive r a x v) 0 = taken (active a) v x := by
  rw [population_of]
  exact total_congr (arrive_active hr a x v)

theorem low_hits {r : ℕ} (hr : 2 ≤ r) (a : Marks q) (x : Fin 8) (v : Pack q) :
    Live.population (arrive r a x v) 1 = taken (fun i => a i = 2) v x := by
  rw [population_of]
  exact total_congr (arrive_one hr a x v)

theorem outer_hits {r : ℕ} (hr : 2 ≤ r) (a : Marks q) (x : Fin 8) (v : Pack q) :
    Live.population (arrive r a x v) 2 = taken (fun i => a i = 3) v x := by
  rw [population_of]
  exact total_congr (arrive_two hr a x v)

def retained (o : Bits q) (a : Marks q) (v : Pack q) (x : Fin 8) :=
  total fun i => (active a i ∧ whereAt v i = x) ∧ o i = 0

theorem next_order {r : ℕ} (hr : 2 ≤ r) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v : Pack q) :
    count8 o (arrive r a x v) = retained o a v x := by
  rw [count8,first_count,← card_filter,← total_filter]
  exact total_congr fun i => and_congr (arrive_active hr a x v i) Iff.rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Turn the second active group so its
-- own target is zero. Its hits at the first target become hits at y.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q : ℕ}

def pivotPack (y : Fin 8) (q : ℕ) : Equiv.Perm (Pack q) :=
  let f (z : Pack q) := fun i => ((z i).1, move y (z i).2)
  have E (z) : f (f z) = z := funext fun _ => Prod.ext rfl (move_back y _)
  ⟨f,f,E,E⟩

theorem pivot_ask (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (y : Fin 8) (v : Pack q) :
    ask rear s o a y (pivotPack y q v) = ask rear s o a 0 v := by
  refine mass_congr fun z => ?_
  exact (move_direct (obs rear o v) rear a (marked (pivotPack y q v)) y
    (Pair54.Row.Live.High.Cache.Paired.digitAt (energy s rear) z)).trans (by
      have E : rename y (Fin q) (marked (pivotPack y q v)) = marked v :=
        funext fun i => move_back y _
      rw [E]
      rfl)

theorem pivot_own (y : Fin 8) (v : Pack q) (i : Fin q) :
    whereAt (pivotPack y q v) i = y ↔ whereAt v i = 0 := by
  simp only [← Fin.val_inj]
  change (whereAt v i).val ^^^ y.val = y.val ↔ (whereAt v i).val = 0
  exact ⟨fun h => by simpa [Nat.xor_assoc] using congrArg (· ^^^ y.val) h,
    fun h => by rw [h,Nat.zero_xor]⟩

theorem pivot_other (y : Fin 8) (v : Pack q) (i : Fin q) :
    whereAt (pivotPack y q v) i = 0 ↔ whereAt v i = y := by
  simp only [← Fin.val_inj]
  exact Live.xorNull _ _

theorem taken_own (P : Fin q → Prop) (v : Pack q) (y : Fin 8) :
    taken P (pivotPack y q v) y = taken P v 0 :=
  total_congr fun i => and_congr Iff.rfl (pivot_own y v i)

theorem taken_other (P : Fin q → Prop) (v : Pack q) (y : Fin 8) :
    taken P (pivotPack y q v) 0 = taken P v y :=
  total_congr fun i => and_congr Iff.rfl (pivot_other y v i)

def combined (a b : Marks q) (y : Fin 8) (v w z : Pack q) :=
  deal a b v (pivotPack y q w) z

def future (r : ℕ) (rear : Bool) (o : Bits q) (F : Bits q → Charge q)
    (a b : Marks q) (y : Fin 8) (p : Pack q) :=
  F (obs rear o p) (arrive r a 0 p) (arrive r b y p) False

def proceed (r : ℕ) (rear : Bool) (o : Bits q) (F : Bits q → Charge q)
    (a b : Marks q) (y : Fin 8) (v w : Pack q) :=
  umean (Pack q) fun z => future r rear o F a b y (combined a b y v w z)

theorem coupled_deal (r : ℕ) (rear : Bool) (s t : Fin 2) (o : Bits q)
    (F : Bits q → Charge q) {d : Fin 4} {a b : Marks q} (h : relation d a b)
    (hd : 1 < d) :
    coupled r rear s t o F a b False =
      ∑ y, umean (Pack q) fun v => umean (Pack q) fun w =>
        ask rear s o a 0 v * ask rear t o b 0 w * proceed r rear o F a b y v w := by
  rw [coupled]
  refine sum_congr rfl fun y _ => ?_
  rw [deal_mean a b]
  refine umean_congr fun v => ?_
  rw [← umean_equiv (pivotPack y q)]
  refine umean_congr fun w => ?_
  rw [proceed, ← umean_mul_left]

  refine umean_congr fun z => ?_
  simp only [false_and]
  rw [left_deal (asks_active rear s o a 0),
    right_deal h hd (asks_active rear t o b y),pivot_ask]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Negative dependence of disjoint hits.
-- A residual visitor can reach only one of two different leaves.
-- Increasing functions of the two hit sets have nonpositive covariance.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {A : Type} [Fintype A] [Nonempty A] {q : ℕ}

theorem mean_second (f : A → ℚ) :
    umean (A × A) (fun v => f v.2) = umean A f := by
  rw [umean_prod]
  exact umean_const A (umean A f)

theorem opposite_mean (f g : A → ℚ)
    (h : ∀ s t, (f s - f t) * (g s - g t) ≤ 0) :
    umean A (fun v => f v * g v) ≤ umean A f * umean A g := by
  have E (p : A × A) :
      f p.1 * g p.1 + f p.2 * g p.2 ≤ f p.1 * g p.2 + g p.1 * f p.2 := by
    linarith only [h p.1 p.2]
  have H := umean_mono E
  let k := fun z => f z * g z
  rw [umean_add, umean_add, umean_prod_fst k, mean_second k,
    umean_prod_mul f g, umean_prod_mul g f, mul_comm (umean A g)] at H
  change umean A k ≤ umean A f * umean A g
  linarith only [H]

theorem disjoint_mean (P Q : A → Prop) (h : ∀ s, P s → ¬Q s)
    (f g : A → ℚ) (hf : ∀ s t, (P s → P t) → f s ≤ f t)
    (hg : ∀ s t, (Q s → Q t) → g s ≤ g t) :
    umean A (fun v => f v * g v) ≤ umean A f * umean A g := by
  refine opposite_mean f g fun s t => ?_
  by_cases hs : P s
  · have H : g s ≤ g t := hg s t fun qs => (h s hs qs).elim
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hf t s (fun _ => hs))) (sub_nonpos.mpr H)
  by_cases ht : P t
  · have H : g t ≤ g s := hg t s fun qt => (h t ht qt).elim
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hf s t (fun _ => ht))) (sub_nonneg.mpr H)
  have he : f s = f t := le_antisymm (hf s t (fun p => (hs p).elim))
    (hf t s (fun p => (ht p).elim))
  simp [he]

def grows (P : A → Prop) (f : (Fin q → A) → ℚ) :=
  ∀ s t, (∀ i, P (s i) → P (t i)) → f s ≤ f t

abbrev push (x : A) (v : Fin q → A) : Fin (q+1) → A := Fin.cons x v

omit [Fintype A] [Nonempty A] in
theorem grows_tail {P : A → Prop} {f : (Fin (q+1) → A) → ℚ} (hf : grows P f) (x : A) :
    grows P (fun z => f (push x z)) := by
  intro s t h
  refine hf _ _ fun i => ?_
  cases i using Fin.cases
  · exact id
  · rename_i i
    simpa only [push,Fin.cons_succ] using h i

omit [Nonempty A] in
theorem grows_head {P : A → Prop} {f : (Fin (q+1) → A) → ℚ} (hf : grows P f)
    (x y : A) (h : P x → P y) :
    umean (Fin q → A) (fun z => f (push x z)) ≤ umean (Fin q → A) (fun z => f (push y z)) := by
  refine umean_mono fun z => hf _ _ fun i => ?_
  cases i using Fin.cases
  · exact h
  · simp [push]

theorem negative (P Q : A → Prop) (h : ∀ s, P s → ¬Q s) :
    ∀ q (f g : (Fin q → A) → ℚ), grows P f → grows Q g →
      umean (Fin q → A) (fun v => f v * g v) ≤
        umean (Fin q → A) f * umean (Fin q → A) g
  | 0, f, g, _, _ => by
    have H (F : (Fin 0 → A) → ℚ) : umean (Fin 0 → A) F = F Fin.elim0 := by
      refine Eq.trans ?_ (umean_const (Fin 0 → A) _)
      exact umean_congr fun v => congrArg F (funext fun i => Fin.elim0 i)
    simp only [H, le_refl]
  | n+1, f, g, hf, hg => by
    let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
    rw [← umean_equiv e, ← umean_equiv e f, ← umean_equiv e g,
      umean_prod, umean_prod, umean_prod]
    refine le_trans (umean_mono fun x => ?_) (disjoint_mean P Q h _ _
      (grows_head hf) (grows_head hg))
    exact negative P Q h n _ _ (grows_tail hf x) (grows_tail hg x)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. For distant owners, one active group,
-- its partner's group, the two low classes and the remaining visitors
-- are disjoint. Only the partner's hits can increase the background.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q : ℕ} {a b : Marks q}

def low (a : Marks q) (i : Fin q) := a i = 2
def rest (a b : Marks q) (i : Fin q) := a i = 3 ∧ b i = 3

theorem flip {d : Fin 4} (h : relation d a b) : relation d b a :=
  fun i => aligned_swap d (a i) (b i) (h i)

theorem low_rest (h : relation 3 a b) {i : Fin q} (hi : low a i) :
    residual a b i := by
  specialize h i
  unfold aligned at h
  unfold residual
  unfold low at hi
  omega

theorem rest_residual {i : Fin q} (hi : rest a b i) : residual a b i := by
  unfold residual
  unfold rest at hi
  omega

theorem all_outer (h : relation 3 a b) (i : Fin q) :
    a i = 3 ↔ active b i ∨ low b i ∨ rest a b i := by
  specialize h i
  unfold active low rest
  unfold aligned at h
  omega

theorem outer_size (h : relation 3 a b) :
    Live.population a 3 = total (active b) + total (low b) + total (rest a b) := by
  have E : ∀ i, active b i → ¬(low b i ∨ rest a b i) := by
    intro i
    unfold active low rest
    omega
  have H : ∀ i, low b i → ¬rest a b i := by
    intro i
    unfold low rest
    omega
  rw [population_of,total_congr (all_outer h), total_split _ _ E, total_split _ _ H,add_assoc]

theorem taken_congr {P Q : Fin q → Prop} (e : ∀ i, P i ↔ Q i)
    {v w : Pack q} (h : ∀ i, P i → v i = w i) (x : Fin 8) :
    taken P v x = taken Q w x := by
  refine total_congr fun i => ?_
  by_cases hp : P i
  · rw [e i]
    unfold whereAt
    rw [h i hp]
  simp [hp, mt (e i).mpr hp]

theorem taken_split (P Q : Fin q → Prop) (h : ∀ i, P i → ¬Q i) (v : Pack q)
    (x : Fin 8) :
    taken (fun i => P i ∨ Q i) v x = taken P v x + taken Q v x := by
  unfold taken
  rw [← total_split (fun i => P i ∧ whereAt v i = x) (fun i => Q i ∧ whereAt v i = x)
    (fun i a b => h i a.1 b.1)]
  exact total_congr fun i => or_and_right

theorem outer_partition (h : relation 3 a b) (v : Pack q) (x : Fin 8) :
    taken (fun i => a i = 3) v x =
      taken (active b) v x + (taken (low b) v x + taken (rest a b) v x) := by
  have E : ∀ i, active b i → ¬(low b i ∨ rest a b i) := by
    intro i
    unfold active low rest
    omega
  have H : ∀ i, low b i → ¬rest a b i := by
    intro i
    unfold low rest
    omega
  rw [← taken_split _ _ H, ← taken_split _ _ E]
  exact taken_congr (all_outer h) (fun _ _ => rfl) x

theorem taken_grows (P : Fin q → Prop) (x : Fin 8) {v w : Pack q}
    (h : ∀ i, whereAt v i = x → whereAt w i = x) :
    taken P v x ≤ taken P w x :=
  total_mono fun i hi => ⟨hi.1,h i hi.2⟩

theorem taken_le (P : Fin q → Prop) (v : Pack q) (x : Fin 8) :
    taken P v x ≤ total P := total_mono fun _ h => h.1

theorem taken_deal (a b : Marks q) (v w z : Pack q) (x : Fin 8) :
    taken (active a) (deal a b v w z) x = taken (active a) v x := by
  refine taken_congr (fun _ => Iff.rfl) ?_ x
  intro i hi
  rw [deal, chooseAt, if_pos hi]

theorem low_deal (h : relation 3 a b) (v w z : Pack q) (x : Fin 8) :
    taken (low a) (deal a b v w z) x = taken (low a) z x :=
  taken_congr (fun _ => Iff.rfl) (fun i hi => deal_residual v w z i (low_rest h hi)) x

theorem outer_deal (h : relation 3 a b) (v w z : Pack q) (x : Fin 8) :
    taken (fun i => a i = 3) (deal a b v w z) x =
      taken (active b) w x + (taken (low b) z x + taken (rest a b) z x) := by
  rw [outer_partition h]
  have E : taken (rest a b) (deal a b v w z) x = taken (rest a b) z x :=
    taken_congr (fun _ => Iff.rfl) (fun i hi => deal_residual v w z i (rest_residual hi)) x
  rw [E, swap_deal h (by decide), taken_deal, low_deal (flip h)]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Exact binomial hit averages for sets of
-- residual middle-round visitors. The two disjoint low classes
-- and the outside class can be integrated separately.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ}

def bin : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | n+1, f => (7 * bin n f + bin n (fun i => f (i+1))) / 8

theorem bin_mono : ∀ (n : ℕ) {f g : ℕ → ℚ}, (∀ j ≤ n, f j ≤ g j) →
    bin n f ≤ bin n g
  | 0, f, g, h => h 0 le_rfl
  | n+1, f, g, h => by
    rw [bin,bin]
    exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (bin_mono n fun i hi => h i (by omega)) (by norm_num))
      (bin_mono n (fun i hi => h (i+1) (by omega)))) (by norm_num)

theorem bin_congr (n : ℕ) {f g : ℕ → ℚ} (h : ∀ j ≤ n, f j = g j) :
    bin n f = bin n g :=
  le_antisymm (bin_mono n fun i hi => (h i hi).le) (bin_mono n fun i hi => (h i hi).ge)

theorem bin_const (n : ℕ) (c : ℚ) : bin n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bin,ih]
    ring

theorem bin_nn {n : ℕ} {f : ℕ → ℚ} (h : ∀ i ≤ n, 0 ≤ f i) : 0 ≤ bin n f :=
  (bin_const n 0).symm.le.trans (bin_mono n h)

theorem bin_scale (n : ℕ) (f : ℕ → ℚ) (c : ℚ) :
    bin n (fun i => f i * c) = bin n f * c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [bin, bin, ih f, ih (fun i => f (i+1))]
    ring

theorem bin_left (n : ℕ) (f : ℕ → ℚ) (c : ℚ) :
    bin n (fun i => c * f i) = c * bin n f := by
  simp only [mul_comm c, bin_scale]

theorem pick_mean (x : Fin 8) (a b : ℚ) :
    umean Pick (fun u => if u.2.1 = x then a else b) = (7*b+a)/8 := by
  rw [umean_prod]
  refine Eq.trans ?_ (umean_const (Fin 2) ((7*b+a)/8))
  refine umean_congr fun _ => ?_
  rw [umean_prod]
  change umean (Fin 8) (fun y => umean (Fin 256) fun _ => if y = x then a else b) = _
  simp_rw [umean_const]
  have E (y : Fin 8) : (if y = x then a else b) = b + if y = x then a-b else 0 := by
    by_cases h : y = x <;> simp [h]
  simp only [umean,E,sum_add_distrib]
  simp
  ring

theorem total_head (P : Fin (q+1) → Prop) :
    total P = total (fun i : Fin q => P i.succ) + if P 0 then 1 else 0 := by
  simp only [total, card_filter, Fin.sum_univ_succ]
  rw [add_comm]

theorem taken_head (P : Fin (q+1) → Prop) (x : Fin 8) (u : Pick) (v : Pack q) :
    taken P (push u v) x = taken (fun i : Fin q => P i.succ) v x +
      if P 0 ∧ u.2.1 = x then 1 else 0 := by
  rw [taken,total_head]
  by_cases h : P 0 ∧ u.2.1 = x <;> simp only [push,whereAt,Fin.cons_zero,Fin.cons_succ,
    taken,h,if_false]

theorem taken_bin : ∀ {q : ℕ} (P : Fin q → Prop) (x : Fin 8) (f : ℕ → ℚ),
    umean (Pack q) (fun v => f (taken P v x)) = bin (total P) f
  | 0, P, x, f => by
    have H (Q : Fin 0 → Prop) : total Q = 0 := by simp [total]
    simp only [taken,H,umean_const,bin]
  | q+1, P, x, f => by
    let Q := fun i : Fin q => P i.succ
    rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (q+1) => Pick)), umean_prod, total_head]
    by_cases h : P 0
    · rw [if_pos h, bin]
      refine Eq.trans ?_ (pick_mean x (bin (total Q) (fun i => f (i+1))) (bin (total Q) f))
      refine umean_congr fun u => ?_
      change umean (Pack q) (fun v => f (taken P (push u v) x)) = _
      by_cases he : u.2.1 = x
      · simp only [taken_head,h,he,and_self,if_true]
        exact taken_bin Q x (fun i => f (i+1))
      simp only [taken_head,he,and_false,if_false,Nat.add_zero]
      exact taken_bin Q x f
    rw [if_neg h]
    refine Eq.trans ?_ (umean_const Pick (bin (total Q) f))
    refine umean_congr fun u => ?_
    change umean (Pack q) (fun v => f (taken P (push u v) x)) = _
    simp only [taken_head,h,false_and,if_false,Nat.add_zero]
    exact taken_bin Q x f

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Iterate the sparse ordered-root law at any load.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Root
open Pair54.Row.Live (population Pop addClass)
variable {U q : ℕ}

def seed (l : List Atom) (f : Pop → Pop → ℚ) : ℕ → Pop → Pop → ℚ
  | 0, p, q => f p q
  | n+1, p, q => mix l (fun i j => seed l f n (addClass p i) (addClass q j)) / 64

theorem extend (p : Pop) (x : Fin U) (v : Fin 64) (w : Fin q → Fin 64) :
    p + population (beginAt x (Fin.cons v w : Fin (q+1) → Fin 64)) =
      addClass p (label x v) + population (beginAt x w) := by
  funext i
  simp only [Pi.add_apply,addClass,population_of,total_head,
    Fin.cons_zero,Fin.cons_succ,beginAt,label]
  omega

theorem seed_eq (hu : Pair54.Lane.Route U) (x y : Fin U) (d : Fin 4)
    (hd : clsN 0 y.val x.val = d) (f : Pop → Pop → ℚ) (n : ℕ) (p u : Pop) :
    umean (Fin n → Fin 64) (fun v =>
      f (p + population (beginAt x v)) (u + population (beginAt y v))) =
      seed (pairs U d) f n p u := by
  induction n generalizing p u with
  | zero =>
    have E (a : Marks 0) : population a = 0 := by ext; simp [population]
    simp only [E,add_zero,umean_const,seed]
  | succ n ih =>
    rw [← umean_equiv (Fin.consEquiv fun _ : Fin (n+1) => Fin 64),umean_prod,seed,
      ← single hu x y d hd (fun i j => seed (pairs U d) f n (addClass p i) (addClass u j))]
    refine umean_congr fun v => ?_
    rw [← ih]
    exact umean_congr fun w => congrArg₂ f (extend p x v w) (extend u y v w)

theorem canon_le [NeZero U] (hu : Pair54.Lane.Route U) (d : Fin 4)
    (hd : d ≠ 1 ∨ U = 64) (s t : Bool) {f : Pop → Pop → ℚ}
    (h : ∀ a b : Marks q, relation d a b → heads U s t a b (d = 0) ≤ f (population a) (population b)) :
    canonical U q d s t ≤ seed (pairs U d) f q 0 0 := by
  have E := rootAt_dist hu d hd
  rw [canonical,← seed_eq hu (0 : Fin U) (rootAt U d) d E]
  refine umean_mono fun v => ?_
  rw [zero_add,zero_add]
  refine h _ _ ?_
  intro i
  have D := at_roots 0 (rootAt U d).val ((v i).val % U)
  rw [E] at D
  exact D

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Joint visitor counts are determined by
-- both marginal histograms and the target relation. Use one
-- common permutation for the two coordinates.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {q : ℕ} {d : Fin 4} {a b c e : Marks q}

theorem marginal_sum (h : Live.population a = Live.population c) (f : Fin 4 → ℚ) :
    ∑ i, f (a i) = ∑ i, f (c i) := by
  obtain ⟨p,hp⟩ := Live.reindex h
  exact Fintype.sum_equiv p _ _ fun i => congrArg f (hp i).symm

theorem joint_sum (h : relation d a b) (f : Fin 4 → Fin 4 → ℚ) :
    ∑ i, f (a i) (b i) = (∑ i, f (a i) (max (a i) d)) +
      ∑ i, (if b i < d then f d (b i) - f d d else 0) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => price_aligned f (h i)

theorem joint_same (hab : relation d a b) (hce : relation d c e)
    (ha : Live.population a = Live.population c)
    (hb : Live.population b = Live.population e) (f : Fin 4 → Fin 4 → ℚ) :
    ∑ i, f (a i) (b i) = ∑ i, f (c i) (e i) := by
  rw [joint_sum hab, joint_sum hce]
  exact congrArg₂ (· + ·) (marginal_sum ha (fun i => f i (max i d)))
    (marginal_sum hb (fun j => if j < d then f d j - f d d else 0))

theorem match_labels (hab : relation d a b) (hce : relation d c e)
    (ha : Live.population a = Live.population c)
    (hb : Live.population b = Live.population e) :
    ∃ p : Equiv.Perm (Fin q), (∀ i, c (p i) = a i) ∧ (∀ i, e (p i) = b i) := by
  let X := fun i => (a i,b i)
  let Y := fun i => (c i,e i)
  have length (z : Fin 4 × Fin 4) :
      Fintype.card {i // X i = z} = Fintype.card {i // Y i = z} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter, card_filter]
    apply Nat.cast_injective (R:=ℚ)
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, X, Y]
    exact joint_same hab hce ha hb (fun x y => if (x,y) = z then 1 else 0)
  let f (z : Fin 4 × Fin 4) := Fintype.equivOfCardEq (length z)
  let p := (Equiv.sigmaFiberEquiv X).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv Y))
  have H (i : Fin q) : Y (p i) = X i := (f (X i) ⟨i,rfl⟩).property
  exact ⟨p,fun i => congrArg Prod.fst (H i),fun i => congrArg Prod.snd (H i)⟩

def Symmetric (f : Charge q) : Prop :=
  ∀ (p : Equiv.Perm (Fin q)) (a b : Marks q) (same : Prop),
    f (fun i => a (p i)) (fun i => b (p i)) same = f a b same

theorem collapse {f : Charge q} (hf : Symmetric f)
    (hab : relation d a b) (hce : relation d c e)
    (ha : Live.population a = Live.population c)
    (hb : Live.population b = Live.population e) (same : Prop) :
    f a b same = f c e same := by
  obtain ⟨p,hp,hq⟩ := match_labels hab hce ha hb
  simpa only [hp,hq] using hf p c e same

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Simultaneous permutations of both targets,
-- all visitor draws and the shared middle order bits.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {A B : Type} [Fintype A] [Fintype B]

def reorder (p : Equiv.Perm (Fin q)) (A : Type) :=
  Equiv.arrowCongr p.symm (Equiv.refl A)

theorem mean_shift (p : Equiv.Perm (Fin q)) (f : (Fin q → A) → ℚ) :
    umean (Fin q → A) f = umean (Fin q → A) (fun v => f (fun i => v (p i))) :=
  (umean_equiv (reorder p A) f).symm

theorem avg_shift (p : Equiv.Perm (Fin q)) (f : (Fin q → A) → B → B → ℚ) :
    avg f = avg (fun v x y => f (fun i => v (p i)) x y) :=
  mean_shift p (fun v => umean B fun x => ∑ y, f v x y)

theorem rate_perm (p : Equiv.Perm (Fin q)) (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v : Fin q → Atom) :
    rate rear s (fun i => o (p i)) (fun i => a (p i)) x (fun i => v (p i)) =
      rate rear s o a x v := by
  refine mass_congr fun t => ?_
  have E (P : Fin q → Prop) : (∃ i, P (p i)) ↔ ∃ i, P i := p.surjective.exists.symm
  have op (l : ℕ) :
      opens (fun i => a (p i)) (fun i => v (p i)) l ↔ opens a v l :=
    E (fun j => a j ≤ 1 ∧ (v j).1.val = l)
  simp only [middle, Paired.direct, shownAt, op]
  refine and_congr (or_congr (E (fun j => a j = 0)) Iff.rfl)
    (forall_congr' fun j => forall_congr' fun _ => or_congr ?_ Iff.rfl)
  unfold helps
  conv_rhs => rw [← E]

def movedBy (p : Equiv.Perm (Fin q)) (f g : Charge q) :=
  ∀ (a b : Marks q) (same : Prop),
    f (fun i => a (p i)) (fun i => b (p i)) same = g a b same

theorem half_perm {p : Equiv.Perm (Fin q)} {f g : Charge q} (h : movedBy p f g)
    (rear : Bool) (r : ℕ) (s t : Fin 2) (o : Bits q) :
    movedBy p (half r rear s t (fun i => o (p i)) f) (half r rear s t o g) := by
  intro a b same
  rw [half, half, avg_shift p]
  refine avg_eq fun v x y => ?_
  rw [rate_perm,rate_perm]
  exact congrArg (_ * ·) (h (nextAt r a x v) (nextAt r b y v) _)

theorem step_perm {f : Charge q} (hf : Symmetric f) (r : ℕ) :
    Symmetric (step r f) := by
  intro p a b same
  rw [step_eq, step_eq, mean_shift p]
  refine umean_congr fun o => umean_congr fun t => ?_
  exact half_perm (half_perm (f:=f) (g:=f) (p:=p) (hf p) true (r+1) t.1 t.2 o)
    false r t.1 t.2 o a b same

theorem finish_perm (U : ℕ) (s : Bool) (p : Equiv.Perm (Fin q)) (a : Marks q)
    (v : Fin q → Stop) :
    finish U s (fun i => a (p i)) (fun i => v (p i)) = finish U s a v := by
  simp only [finish,pow_one]
  exact Live.portion_perm U s 14 (κ:=a) (η:=fun i => a (p i)) p.symm
    (fun i => congrArg a (p.apply_symm_apply i)) (drawLast v)

theorem walk_perm (U : ℕ) (s t : Bool) :
    ∀ n (R : Fin n → ℕ), Symmetric (walk (q:=q) U s t n R)
  | 0, _ => by
    intro p a b same
    rw [walk,endCost,endCost,mean_shift p]
    exact umean_congr fun v => congrArg₂ (ticket same)
      (finish_perm U s p a v) (finish_perm U t p b v)
  | n+1, R => by
    rw [walk]
    exact step_perm (walk_perm U s t n _) _

theorem leaf_perm (U : ℕ) (s t : Bool) : Symmetric (leaves (q:=q) U s t) := by
  intro p a b same
  rw [leaves,leaves,avg_shift p]
  refine avg_eq fun v x y => ?_
  have E (w : Bool) (k : Marks q) (l : Fin 16) :
      Live.portion U w 1 (fun i => k (p i)) (draw1 (l,fun i => v (p i))) =
        Live.portion U w 1 k (draw1 (l,v)) :=
    Live.portion_perm U w 1 (κ:=k) (η:=fun i => k (p i)) p.symm
      (fun i => congrArg k (p.apply_symm_apply i)) (draw1 (l,v))
  rw [E,E]
  exact congrArg (_ * ·) (walk_perm U s t 6 start p
    (Live.nextState 1 a (draw1 (x,v))) (Live.nextState 1 b (draw1 (y,v))) _)

theorem head_perm (U : ℕ) (s t : Bool) : Symmetric (heads (q:=q) U s t) := by
  intro p a b same
  rw [heads,heads,avg_shift p]
  refine avg_eq fun v x y => ?_
  have E (w : Bool) (k : Marks q) (l : Fin 16) :
      Live.portion U w 0 (fun i => k (p i)) (draw0 (l,fun i => v (p i))) =
        Live.portion U w 0 k (draw0 (l,v)) :=
    Live.portion_perm U w 0 (κ:=k) (η:=fun i => k (p i)) p.symm
      (fun i => congrArg k (p.apply_symm_apply i)) (draw0 (l,v))
  rw [E,E]
  exact congrArg (_ * ·) (leaf_perm U s t p
    (Live.nextState 0 a (draw0 (x,v))) (Live.nextState 0 b (draw0 (y,v))) _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Project a drawn row onto the number of
-- direct visitors and retained order bits. The two remaining class
-- counts depend only on random hits among the residual visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q : ℕ} {a b : Marks q}

structure Prefix where
  size : ℕ
  first : ℕ
  deriving DecidableEq

def readAt (rear : Bool) (o : Bits q) (a : Marks q) : Prefix :=
  ⟨Live.population a 0, if rear then 0 else count8 o a⟩

def takeAt (rear : Bool) (a : Marks q) (v : Pack q) (x : Fin 8) : Prefix :=
  ⟨taken (active a) v x, if rear then 0 else retained (fun i => (v i).1) a v x⟩

theorem retained_deal (a b : Marks q) (v w z : Pack q) (x : Fin 8) :
    retained (fun i => (deal a b v w z i).1) a (deal a b v w z) x =
      retained (fun i => (v i).1) a v x := by
  refine total_congr fun i => ?_
  by_cases hi : active a i
  · have E : deal a b v w z i = v i := by rw [deal, chooseAt, if_pos hi]
    simp only [whereAt, E]
  simp [hi]

theorem read_take {r : ℕ} (hr : 2 ≤ r) (rear : Bool) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v : Pack q) :
    readAt rear (obs rear o v) (arrive r a x v) = takeAt rear a v x := by
  rw [readAt, next_hits hr, next_order hr]
  cases rear <;> rfl

theorem take_deal (rear : Bool) (a b : Marks q) (v w z : Pack q) (x : Fin 8) :
    takeAt rear a (deal a b v w z) x = takeAt rear a v x := by
  rw [takeAt, taken_deal, retained_deal]
  rfl

theorem take_pivot (rear : Bool) (a : Marks q) (v : Pack q) (y : Fin 8) :
    takeAt rear a (pivotPack y q v) y = takeAt rear a v 0 := by
  have E :
      retained (fun i => (pivotPack y q v i).1) a (pivotPack y q v) y =
      retained (fun i => (v i).1) a v 0 :=
    total_congr fun i => and_congr (and_congr Iff.rfl (pivot_own y v i)) Iff.rfl
  rw [takeAt, taken_own, E]
  rfl

abbrev Factor := Prefix → ℕ → ℕ → ℚ
def cost (p : Factor) (rear : Bool) (o : Bits q) (a : Marks q) :=
  p (readAt rear o a) (Live.population a 1) (Live.population a 2)

def background (p : Factor) (k : Prefix) (a b : Marks q) (j : ℕ)
    (x : Fin 8) (z : Pack q) :=
  p k (taken (low a) z x) (j + (taken (low b) z x + taken (rest a b) z x))

theorem projected {r : ℕ} (hr : 2 ≤ r) (rear : Bool) (o : Bits q)
    (p : Factor) (h : relation 3 a b) (v w z : Pack q) (x : Fin 8) :
    cost p rear (obs rear o (deal a b v w z)) (arrive r a x (deal a b v w z)) =
      background p (takeAt rear a v x) a b (taken (active b) w x) x z := by
  rw [cost,read_take hr,take_deal,low_hits hr,outer_hits hr,outer_deal h]
  rw [show (fun i => a i = 2) = low a from rfl, low_deal h]
  rfl

theorem projected_left {r : ℕ} (hr : 2 ≤ r) (rear : Bool) (o : Bits q)
    (p : Factor) (h : relation 3 a b) (v w z : Pack q) (y : Fin 8) :
    cost p rear (obs rear o (combined a b y v w z)) (arrive r a 0 (combined a b y v w z)) =
      background p (takeAt rear a v 0) a b (taken (active b) w y) 0 z := by
  rw [combined,projected hr rear o p h,taken_other]

theorem projected_right {r : ℕ} (hr : 2 ≤ r) (rear : Bool) (o : Bits q)
    (p : Factor) (h : relation 3 a b) (v w z : Pack q) (y : Fin 8) :
    cost p rear (obs rear o (combined a b y v w z)) (arrive r b y (combined a b y v w z)) =
      background p (takeAt rear b w 0) b a (taken (active a) v y) y z := by
  rw [combined, swap_deal h (by decide), projected hr rear o p (flip h), take_pivot]

def rising (p : Factor) :=
  ∀ k j l i m, j ≤ i → l ≤ m → p k j l ≤ p k i m

theorem background_grows {p : Factor} (hp : rising p)
    (k : Prefix) (a b : Marks q) (j : ℕ) (x : Fin 8) :
    grows (fun u : Pick => u.2.1 = x) (background p k a b j x) := by
  intro v w h
  exact hp _ _ _ _ _ (taken_grows _ _ h) (Nat.add_le_add_left
    (Nat.add_le_add (taken_grows _ _ h) (taken_grows _ _ h)) _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Average disjoint groups of residual
-- visitors before applying the one-sided prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ}

theorem peel_count (P : Fin q → Prop) (x : Fin 8) (f : ℕ → Pack q → ℚ)
    (hf : ∀ j, uses (fun i => ¬P i) (f j)) :
    umean (Pack q) (fun v => f (taken P v x) v) =
      bin (total P) (fun i => umean (Pack q) (f i)) := by
  rw [mix P, ← taken_bin P x]
  refine umean_congr fun v => umean_congr fun w => ?_
  have E : taken P (chooseAt P v w) x = taken P v x :=
    taken_congr (fun _ => Iff.rfl) (fun i hi => by rw [chooseAt, if_pos hi]) x
  rw [E]
  exact hf _ _ _ (fun i hi => by rw [chooseAt,if_neg hi])

theorem disjoint_hits (P Q : Fin q → Prop) (h : ∀ i, P i → ¬Q i)
    (x y : Fin 8) (f : ℕ → ℕ → ℚ) :
    umean (Pack q) (fun v => f (taken P v x) (taken Q v y)) =
      bin (total P) fun i => bin (total Q) (f i) := by
  rw [peel_count P x (fun i v => f i (taken Q v y))]
  · simp only [taken_bin]
  intro j v w e
  exact congrArg (f j) (taken_congr (fun _ => Iff.rfl)
    (fun i hi => e i fun t => h i t hi) y)

theorem three_hits (P Q R : Fin q → Prop)
    (pq : ∀ i, P i → ¬Q i) (pr : ∀ i, P i → ¬R i) (qr : ∀ i, Q i → ¬R i)
    (x : Fin 8) (f : ℕ → ℕ → ℕ → ℚ) :
    umean (Pack q) (fun v => f (taken P v x) (taken Q v x) (taken R v x)) =
      bin (total P) fun i => bin (total Q) fun j => bin (total R) (f i j) := by
  rw [peel_count P x (fun i v => f i (taken Q v x) (taken R v x))]
  · exact bin_congr _ fun i _ => disjoint_hits Q R qr x x (f i)
  intro j v w e
  exact congrArg₂ (f j)
    (taken_congr (fun _ => Iff.rfl) (fun i hi => e i fun t => pq i t hi) x)
    (taken_congr (fun _ => Iff.rfl) (fun i hi => e i fun t => pr i t hi) x)

theorem low_disjoint {a b : Marks q} (h : relation 3 a b) :
    ∀ i, low a i → ¬low b i := by
  intro i
  specialize h i
  unfold aligned at h
  unfold low
  omega

theorem low_sizes (a : Marks q) : total (low a) = Live.population a 2 :=
  (population_of a 2).symm

theorem residual_three {a b : Marks q} (h : relation 3 a b)
    (x : Fin 8) (f : ℕ → ℕ → ℕ → ℚ) :
    umean (Pack q) (fun v =>
      f (taken (low a) v x) (taken (low b) v x) (taken (rest a b) v x)) =
      bin (Live.population a 2) fun i => bin (Live.population b 2) fun j =>
        bin (total (rest a b)) (f i j) := by
  rw [← low_sizes, ← low_sizes]
  refine three_hits _ _ _ (low_disjoint h) ?_ ?_ x f <;> intro i <;> unfold low rest <;> omega

theorem residual_two {a b : Marks q} (h : relation 3 a b)
    (x : Fin 8) (f : ℕ → ℕ → ℚ) :
    umean (Pack q) (fun v =>
      f (taken (low a) v x) (taken (low b) v x + taken (rest a b) v x)) =
      bin (Live.population a 2) fun i =>
        bin (total (low b) + total (rest a b)) (f i) := by
  have E : ∀ i, low b i → ¬rest a b i := by
    intro i
    unfold low rest
    omega
  rw [← low_sizes, ← total_split _ _ E]
  simp_rw [← taken_split _ _ E]
  refine disjoint_hits _ _ ?_ x x f
  intro i hi
  exact not_or.mpr ⟨low_disjoint h i hi, fun hh => by
    unfold rest at hh
    unfold low at hi
    omega⟩

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. One-sided prices for different low groups.
-- The first residual count is integrated separately. A geometric
-- factor handles each known hit in the opposite active group.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q r : ℕ} {a b : Marks q} {rear : Bool} {F : Bits q → Charge q}

abbrev Cross := ℕ → Factor

def owns (p : Cross) (rear : Bool) (o : Bits q) (a b : Marks q) :=
  cost (p (total (active b))) rear o a

structure Forecast (q : ℕ) (rear : Bool) where
  slope : ℚ
  far : Factor
  close : Cross
  line : Factor
  square : Factor
  ge : 1 ≤ slope
  mono : rising far
  far_nn : ∀ k i j, 0 ≤ far k i j
  line_nn : ∀ k i d, 0 ≤ line k i d
  square_nn : ∀ k i d, 0 ≤ square k i d
  major : ∀ k i d j e, k.first ≤ k.size → k.size+i+d ≤ q → j+e ≤ d →
    bin e (fun t => far k i (j+t)) ≤ line k i d * slope^j
  major_sq : ∀ k i d j e, k.first ≤ k.size → k.size+i+d ≤ q → j+e ≤ d →
    bin e (fun t => close j k i (j+t) ^ 2) ≤ (square k i d * slope^j)^2

structure Coverage (W V : Forecast q rear) (F : Bits q → Charge q) : Prop where
  equal : W.slope = V.slope
  far_bound : ∀ o a b, relation 3 a b →
    F o a b False ≤ cost W.far rear o a * cost V.far rear o b
  near_bound : ∀ o a b, relation 2 a b →
    F o a b False ≤ owns W.close rear o a b * owns V.close rear o b a

def Forecast.base (W : Forecast q rear) (a : Marks q) (k : Prefix) :=
  bin (Live.population a 2) fun i => W.line k i (Live.population a 3)

def Forecast.meet (W : Forecast q rear) (a : Marks q) (k : Prefix) :=
  bin (Live.population a 2) fun i => W.square k i (Live.population a 3) * W.slope^i

def fitting (a : Marks q) (k : Prefix) :=
  k.first ≤ k.size ∧ k.size ≤ total (active a)

theorem take_fits (rear : Bool) (a : Marks q) (v : Pack q) (x : Fin 8) :
    fitting a (takeAt rear a v x) := by
  refine ⟨?_,taken_le _ _ _⟩
  cases rear
  · exact total_mono fun i h => h.1
  · exact Nat.zero_le _

theorem fit_size {k : Prefix} (h : fitting a k) {i : ℕ} (hi : i ≤ Live.population a 2) :
    k.size+i+Live.population a 3 ≤ q := by
  have E := Live.population_load a
  rw [Live.load, Fin.sum_univ_four] at E
  have H := h.2
  rw [active_size] at H
  omega

theorem Forecast.nonneg (W : Forecast q rear) : 0 ≤ W.slope :=
  zero_le_one.trans W.ge

theorem Forecast.base_nn (W : Forecast q rear) (a : Marks q) (k : Prefix) :
    0 ≤ W.base a k :=
  bin_nn fun i _ => W.line_nn _ _ _

theorem Forecast.meet_nn (W : Forecast q rear) (a : Marks q) (k : Prefix) :
    0 ≤ W.meet a k :=
  bin_nn fun i _ => mul_nonneg (W.square_nn _ _ _) (pow_nonneg W.nonneg _)

theorem Forecast.far_line (W : Forecast q rear) (h : relation 3 a b)
    {k : Prefix} (hk : fitting a k) {j : ℕ} (hj : j ≤ total (active b)) (x : Fin 8) :
    umean (Pack q) (background W.far k a b j x) ≤ W.base a k * W.slope ^ j := by
  unfold background
  rw [residual_two h x (fun i z => W.far k i (j+z)), Forecast.base, ← bin_scale]
  refine bin_mono _ fun i hi => W.major k i _ j _ hk.1 (fit_size hk hi) ?_
  rw [outer_size h]
  omega

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Both targets have the same active set at
-- distance zero or one. Conditional on it, each remaining class
-- contributes a binomial number of hits to either target.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
attribute [local instance 10] Classical.propDecidable

variable {q r : ℕ} {a b : Marks q} {d : Fin 4} {rear : Bool}

theorem common_set (h : relation d a b) (hd : d ≤ 1) : active a = active b := by
  funext i
  specialize h i
  unfold aligned at h
  apply propext
  unfold active
  omega

def reunite (a : Marks q) (v z : Pack q) := deal a a v v z

theorem reunite_eq (a : Marks q) (v z : Pack q) :
    reunite a v z = chooseAt (active a) v z := by
  funext i
  by_cases e : active a i <;> simp [reunite,deal,chooseAt,e]

theorem reunite_swap (e : active a = active b) (v z : Pack q) :
    reunite a v z = reunite b v z := by
  rw [reunite_eq,reunite_eq,e]

def joined (p : Factor) (a : Marks q) (k : Prefix) (x : Fin 8) (v : Pack q) :=
  p k (taken (fun i => a i = 2) v x) (taken (fun i => a i = 3) v x)

theorem joined_eq (p : Factor) (hr : 2 ≤ r) (rear : Bool) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v z : Pack q) :
    cost p rear (obs rear o (reunite a v z)) (arrive r a x (reunite a v z)) =
      joined p a (takeAt rear a v x) x z := by
  have E (c : Fin 4) (hc : 1 < c) :
      taken (fun i => a i = c) (reunite a v z) x =
      taken (fun i => a i = c) z x :=
    taken_congr (fun _ => Iff.rfl) (fun i hi =>
      deal_residual v v z i ⟨hi.symm ▸ hc,hi.symm ▸ hc⟩) x
  rw [cost,read_take hr,low_hits hr,outer_hits hr,E 2 (by decide),E 3 (by decide)]
  rw [reunite,take_deal]
  rfl

theorem joined_grows {p : Factor} (hp : rising p)
    (a : Marks q) (k : Prefix) (x : Fin 8) :
    grows (fun u : Pick => u.2.1 = x) (joined p a k x) := by
  intro v w h
  exact hp _ _ _ _ _ (taken_grows _ _ h) (taken_grows _ _ h)

def passive (p : Factor) (a : Marks q) (k : Prefix) :=
  bin (Live.population a 2) fun i => bin (Live.population a 3) (p k i)

theorem joined_mean (p : Factor) (a : Marks q) (k : Prefix) (x : Fin 8) :
    umean (Pack q) (joined p a k x) = passive p a k := by
  rw [passive, population_of, population_of]
  exact disjoint_hits _ _ (fun i e f => absurd (e.symm.trans f) (by decide))
    x x (p k)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Average the common residual draw.
-- The resulting price depends only on active visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000

variable {q r : ℕ} {a b : Marks q} {d : Fin 4} {rear : Bool}
    {F : Bits q → Charge q} {same : Prop}

structure Shared (q : ℕ) (rear : Bool) (F : Bits q → Charge q) (same : Prop) where
  both : Factor
  left : Factor
  right : Factor
  left_inc : rising left
  right_inc : rising right
  together : ∀ o a, F o a a same ≤ cost both rear o a
  distant : ∀ o a b, relation 3 a b →
    F o a b False ≤ cost left rear o a * cost right rear o b

abbrev Fee := Fin 8 → Prefix → Prefix → ℚ

def Shared.fee (H : Shared q rear F same) (a b : Marks q) (y : Fin 8)
    (k l : Prefix) :=
  if y = 0 then passive H.both a k else passive H.left a k * passive H.right b l

def onward (r : ℕ) (rear : Bool) (o : Bits q) (F : Bits q → Charge q)
    (a b : Marks q) (same : Prop) (y : Fin 8) (v : Pack q) :=
  umean (Pack q) fun z =>
    F (obs rear o (reunite a v z)) (arrive r a 0 (reunite a v z))
      (arrive r b y (reunite a v z)) (same ∧ y = 0)

theorem Shared.same_leaf (H : Shared q rear F same) (hr : 2 ≤ r) (o : Bits q)
    (h : relation d a b) (hd : d ≤ 1) (v : Pack q) :
    onward r rear o F a b same 0 v ≤ passive H.both a (takeAt rear a v 0) := by
  rw [← joined_mean _ _ _ 0]
  refine umean_mono fun z => ?_
  have E := arrive_related hr h 0 0 (reunite a v z)
  have D : closer d = 0 := by fin_cases d <;> first | rfl | contradiction
  rw [if_pos rfl,D] at E
  rw [← equal E,show (same ∧ (0 : Fin 8) = 0) = same by simp,← joined_eq _ hr rear o]
  exact H.together _ _

theorem Shared.different (H : Shared q rear F same) (hr : 2 ≤ r) (o : Bits q)
    (h : relation d a b) (hd : d ≤ 1) {y : Fin 8} (hy : y ≠ 0) (v : Pack q) :
    onward r rear o F a b same y v ≤
      passive H.left a (takeAt rear a v 0) * passive H.right b (takeAt rear b v y) := by
  have D (u : Pick) (hu : u.2.1 = 0) : ¬u.2.1 = y := fun e => hy (e.symm.trans hu)
  rw [← joined_mean _ _ _ 0, ← joined_mean _ _ _ y]
  refine le_trans (umean_mono ?_) (negative _ _ D q _ _
    (joined_grows H.left_inc a (takeAt rear a v 0) 0)
    (joined_grows H.right_inc b (takeAt rear b v y) y))
  intro z
  have E := arrive_related hr h 0 y (reunite a v z)
  rw [if_neg hy] at E
  rw [show (same ∧ y = 0) = False by simp [hy]]
  refine le_trans (H.distant (obs rear o (reunite a v z)) _ _ E) (le_of_eq ?_)
  rw [joined_eq _ hr, reunite_swap (common_set h hd) v z, joined_eq _ hr]

theorem Shared.onward_le (H : Shared q rear F same) (hr : 2 ≤ r) (o : Bits q)
    (h : relation d a b) (hd : d ≤ 1) (y : Fin 8) (v : Pack q) :
    onward r rear o F a b same y v ≤
      H.fee a b y (takeAt rear a v 0) (takeAt rear b v y) := by
  by_cases e : y = 0
  · subst y
    rw [fee,if_pos rfl]
    exact H.same_leaf hr o h hd v
  rw [fee,if_neg e]
  exact H.different hr o h hd e v

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Only the active draw occurs in the joint
-- current-group price. This applies with either diagonal convention.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000

variable {q r : ℕ} {a b : Marks q} {d : Fin 4} {rear : Bool}
    {F : Bits q → Charge q} {same : Prop}

def atLeaf (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a b : Marks q) (y : Fin 8) (g : Prefix → Prefix → ℚ) :=
  umean (Pack q) fun v =>
    ask rear s o a 0 v * ask rear t o b y v * g (takeAt rear a v 0) (takeAt rear b v y)

def jointPay (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a b : Marks q) (g : Fee) :=
  ∑ y, atLeaf rear s t o a b y (g y)

theorem reunite_mean (a : Marks q) (f : Pack q → ℚ) :
    umean (Pack q) f = umean (Pack q) fun v =>
      umean (Pack q) fun z => f (reunite a v z) := by
  simp only [reunite_eq]
  exact mix (active a) f

theorem asks_reunite (a : Marks q) (rear : Bool) (s : Fin 2) (o : Bits q)
    (x : Fin 8) (v z : Pack q) :
    ask rear s o a x (reunite a v z) = ask rear s o a x v :=
  left_deal (asks_active _ _ _ _ _) a v v z

theorem Shared.price (H : Shared q rear F same) (hr : 2 ≤ r) (s t : Fin 2) (o : Bits q)
    (h : relation d a b) (hd : d ≤ 1) :
    coupled r rear s t o F a b same ≤ jointPay rear s t o a b (H.fee a b) := by
  refine sum_le_sum fun y _ => ?_
  rw [reunite_mean a, atLeaf]
  refine umean_mono fun v => ?_
  have E (z : Pack q) : ask rear t o b y (reunite a v z) = ask rear t o b y v := by
    rw [reunite_swap (common_set h hd) v z, asks_reunite]
  simp only [asks_reunite,E,umean_mul_left]
  exact mul_le_mul_of_nonneg_left (H.onward_le hr o h hd y v)
    (mul_nonneg (ask_nonneg _ _ _ _ _ _) (ask_nonneg _ _ _ _ _ _))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Reduce sixteen or eight target leaves to
-- orbits fixing the first target. The bits above the low residue
-- form a separate prefix tree from the bits of the residue itself.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

variable {L : ℕ}

def pivot (y : ℕ) := if y < 2 then 1 else if y < 4 then 2 else 4

def orient (y x : ℕ) :=
  if pivot y ≤ y ∧ pivot y ≤ x ∧ x < 2 * pivot y then x ^^^ (y - pivot y) else x

def center (L m : ℕ) (y x : Branches L) : Branches L :=
  Fin.ofNat _ (m * orient (y.val / m) (x.val / m) + orient (y.val % m) (x.val % m))

def checks (L m : ℕ) :=
  ∀ y : Branches L, center L m y 0 = 0 ∧
    (∀ x, center L m y (center L m y x) = x) ∧
    (∀ x z, (center L m y x).val % m = (center L m y z).val % m ↔ x.val % m = z.val % m) ∧
    ∀ x z, ∀ j : Fin (L+1),
      (center L m y x).val / 2 ^ (L-j.val) = (center L m y z).val / 2 ^ (L-j.val) ↔
      x.val / 2 ^ (L-j.val) = z.val / 2 ^ (L-j.val)

theorem checks4 : checks 4 4 := by unfold checks; decide +kernel
theorem checks8 : checks 4 8 := by unfold checks; decide +kernel
theorem checks3 : checks 3 8 := by unfold checks; decide +kernel

def centerE {m : ℕ} (h : checks L m) (y : Branches L) : Equiv.Perm (Branches L) :=
  ⟨center L m y,center L m y,(h y).2.1,(h y).2.1⟩

theorem center_iso {r : ℕ} (h : checks L (ml (r+1))) (y : Branches L) :
    Isometry r (centerE h y) := by
  constructor
  · intro j hj x z
    exact (h y).2.2.2 x z ⟨j,Nat.lt_succ_of_le hj⟩
  · intro c x z
    unfold nt
    have E : (centerE h y z).val % ml (r+1) = (centerE h y x).val % ml (r+1) ↔
        z.val % ml (r+1) = x.val % ml (r+1) := (h y).2.2.1 z x
    simp only [Fin.val_inj, Equiv.apply_eq_iff_eq,E]

noncomputable section
variable {q : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem turn_group {r : ℕ} (h : checks L (ml (r+1))) (t : A → WordFn) (s : C → WordFn)
    (v u : Fin q → B → WordFn) (f : Charge q) (a b : Marks q) (same : Prop) :
    turn r (pay L t v) (pay L s u) f a b same =
      ∑ y, atTwo r (pay L t v) (pay L s u) f a b same 0 (center L (ml (r+1)) y y) := by
  rw [turn_zero]
  refine sum_congr rfl fun y _ => ?_
  have V := atTwo_eq (center_iso h y) t s v u f a b same 0 y
  have E : centerE h y 0 = 0 := (h y).1
  rw [E] at V
  exact V.symm

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Reduce the seven unequal target leaves to
-- three representatives after averaging the residual classes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {q : ℕ} {a b : Marks q}

def relabel (e : Equiv.Perm (Fin 8)) (q : ℕ) : Equiv.Perm (Pack q) :=
  Equiv.arrowCongr (Equiv.refl _) ((Equiv.refl _).prodCongr (e.prodCongr (Equiv.refl _)))

theorem take_relabel (e : Equiv.Perm (Fin 8)) (rear : Bool)
    (a : Marks q) (x : Fin 8) (v : Pack q) :
    takeAt rear a (relabel e q v) (e x) = takeAt rear a v x := by
  have E (i : Fin q) : whereAt (relabel e q v) i = e x ↔ whereAt v i = x :=
    e.apply_eq_iff_eq
  have H : taken (active a) (relabel e q v) (e x) = taken (active a) v x :=
    total_congr fun i => and_congr Iff.rfl (E i)
  have D : retained (fun i => (relabel e q v i).1) a (relabel e q v) (e x) =
      retained (fun i => (v i).1) a v x :=
    total_congr fun i => and_congr (and_congr Iff.rfl (E i)) Iff.rfl
  rw [takeAt, takeAt, H,D]

theorem ask_mid (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v : Pack q) :
    ask rear s o a x v =
      mid rear s (obs rear o v) a x (whereAt v) (fun i => (v i).2.2) :=
  rate_eq _ _ _ a x (whereAt v) (fun i => (v i).2.2)

theorem ask_relabel {e : Equiv.Perm (Branches 3)} (h : Isometry 2 e)
    (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (x : Fin 8) (v : Pack q) :
    ask rear s o a (e x) (relabel e q v) = ask rear s o a x v := by
  rw [ask_mid, ask_mid]
  exact pay_same h a x (whereAt v) (fun i => (v i).2.2)
    (Live.High.Cache.Paired.digitAt (energy s rear))
    (fun i => Live.High.Cache.Paired.digitAt (energy (obs rear o v i) rear))

theorem leaf_center (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a b : Marks q) (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    atLeaf rear s t o a b (center 3 8 y y) g = atLeaf rear s t o a b y g := by
  let e := centerE checks3 y
  have E : e 0 = 0 := (checks3 y).1
  have I : Isometry 2 e := center_iso (r := 2) checks3 y
  rw [atLeaf,atLeaf, ← umean_equiv (relabel e q)]
  refine umean_congr fun v => ?_
  have A := ask_relabel I rear s o a 0 v
  have B := take_relabel e rear a 0 v
  rw [E] at A B
  rw [A,B,show center 3 8 y y = e y from rfl, ask_relabel I, take_relabel]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
