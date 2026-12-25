import ShrincsGolfCandidate.Match.PairedGrossLayer
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Recombine both order bits and iterate the certified layers.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {q n r U : ℕ} {R : Fin n → ℕ} {A B : Offer} {T : Quotes}

theorem averaged (U : ℕ) (s t : Bool) (R : Fin (n+1) → ℕ) :
    average.pass (R 0) false (rounds (R 0) U s t (fun i => R i.succ) q) =
      fun _ => walk U s t (n+1) R := by
  funext o a b same
  rw [walk,step_coupled]
  refine umean_congr (fun p : Fin 2 × Fin 2 => ?_)
  simp only [coupled_front,rounds]

theorem Layer.advance (L : Layer q A T B) (R : Fin (n+1) → ℕ)
    (H : standing q U (fun i : Fin n => R i.succ) A) (hr : 2 ≤ R 0) :
    standing q U R B := by
  have E (s t) := L.rear_ok H hr s t
  have P (s t) (o : Bits q) (a : Marks q) :
      walk U s t (n+1) R a a False ≤ cost B.full true o a := by
    have D := (E s t).pass_full hr L.next.full o a False
    rw [averaged,Offer.both,if_false] at D
    exact D
  intro s t
  rw [← averaged]
  refine (E s t).pass_ok hr L.next ?_
  rw [averaged]
  intro o a b
  exact cap_product (walk_cs U s t R a b) (walk_nn _ _ _ _ _ _ _) (walk_nn _ _ _ _ _ _ _)
    (P s s o a) (P t t o b)

theorem stacked (A : ℕ → Offer) (T : ℕ → Quotes)
    (H : ∀ (R : Fin 0 → ℕ), standing q U R (A 0)) :
    ∀ n (R : Fin n → ℕ), (∀ i, 2 ≤ R i) → (∀ j < n, Layer q (A j) (T j) (A (j+1))) →
      standing q U R (A n)
  | 0,R,_,_ => H R
  | n+1,R,hr,L =>
    (L n (by omega)).advance R
      (stacked A T H n (fun i => R i.succ) (fun i => hr _) (fun j hj => L j (by omega))) (hr _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Terminal prices use only the direct visitor counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High (endpoint)
open Pair54.Row.Live.High.Cache.Paired (terminal endpoint_nn)

def finishRate (k n : ℕ) := endpoint k ![n,0,0,0]

def startOffer (d x : ℕ → ℚ) : Offer :=
  let arm : Arm := ⟨fun k _ _ => x k.size, fun _ k _ _ => x k.size⟩
  ⟨fun k _ _ => d k.size, fun _ _ _ => 0, fun k l _ _ => x k.size * x l.size,arm,arm⟩

structure Begins (q : ℕ) (d x : ℕ → ℚ) : Prop where
  dpos : ∀ i, 0 ≤ d i
  xpos : ∀ i, 0 ≤ x i
  first : ∀ i ≤ q, finishRate 1 i ≤ x i
  second : ∀ i ≤ q, finishRate 2 i ≤ d i

variable {q : ℕ} {d x : ℕ → ℚ}

theorem Begins.proper (H : Begins q d x) : Proper (startOffer d x) := by
  constructor
  · intro same k i j
    rw [Offer.both]
    by_cases h : same
    · rw [if_pos h]
      exact le_rfl
    rw [if_neg h]
    exact H.dpos k.size
  · exact fun k _ _ => H.xpos k.size
  · exact fun k _ _ => H.xpos k.size
  · exact fun _ _ _ _ _ _ _ => le_rfl
  · exact fun _ _ _ _ _ _ _ => le_rfl

theorem Begins.price (H : Begins q d x) (U : ℕ) (R : Fin 0 → ℕ) :
    standing q U R (startOffer d x) := by
  intro s t
  have E (a : Marks q) : population a 0 ≤ q := by
    have := (valid_here a (fun _ => 0)).1
    omega
  have D {m : Fin 4} {a b : Marks q} (h : relation m a b) (hm : m ≠ 0) :
      endCost U s t a b False ≤ x (population a 0) * x (population b 0) := by
    rw [end_eq _ _ _ h,if_false,if_neg hm]
    exact mul_le_mul (H.first _ (E a)) (H.first _ (E b))
      (endpoint_nn (.inl rfl) (population b)) (H.xpos _)
  constructor
  · intro o a same
    have h : relation 0 a a := fun i => Or.inl ⟨rfl,Fin.zero_le _⟩
    rw [walk,end_eq _ _ _ h,Offer.both]
    by_cases e : same
    · rw [if_pos e,if_pos e]
      exact le_rfl
    rw [if_neg e, if_pos rfl, if_neg e]
    exact H.second _ (E a)
  · exact fun _ _ _ h => D h (by decide)
  · exact fun _ _ _ h => D h (by decide)
  · exact fun _ _ _ h => D h (by decide)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Rational prices and outward rounding on a common scale.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

namespace Fixed

def val (d n : ℕ) := (n : ℚ) / d

def crop (d n : ℕ) := Nat.div (Nat.add n (Nat.sub d 1)) d

def one : ℕ := 2^160

def two : ℕ := 2^320

variable {d n i j k : ℕ}

theorem one_pos : 0 < one := by decide
theorem two_pos : 0 < two := by decide
theorem one_sq : one * one = two := by decide

theorem nn (d n : ℕ) : 0 ≤ val d n := by unfold val; positivity

theorem zero (d : ℕ) : val d 0 = 0 := by simp [val]

theorem add (d n m : ℕ) : val d (n+m) = val d n + val d m := by
  simp [val,add_div]

theorem mul (d n r m : ℕ) : val d n * val r m = val (d*r) (n*m) := by
  simp [val,div_mul_div_comm]

theorem double (n m : ℕ) : val one n * val one m = val two (n*m) := by
  rw [mul,one_sq]

theorem scale (d n k : ℕ) : (k : ℚ) * val d n = val d (k*n) := by
  simp [val,mul_div_assoc]

theorem reduce (h : 0 < k) : val (k*d) (k*n) = val d n := by
  have hp : (0 : ℚ) < k := by exact_mod_cast h
  simp only [val,Nat.cast_mul,mul_div_mul_left _ _ hp.ne']

theorem mono (d : ℕ) (h : i ≤ j) : val d i ≤ val d j := by
  unfold val
  gcongr

theorem cover (h : 0 < k) (t : i ≤ k*j) : val (k*d) i ≤ val d j := by
  exact (mono _ t).trans_eq (reduce h)

theorem ceil_mul (h : 0 < k) (i : ℕ) : i ≤ k * crop k i := by
  have t := Nat.mod_add_div (i+(k-1)) k
  have b := Nat.mod_lt (i+(k-1)) h
  change i ≤ k * ((i+(k-1))/k)
  omega

theorem rounded (h : 0 < k) (d i : ℕ) : val (k*d) i ≤ val d (crop k i) :=
  cover h (ceil_mul h _)

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Integer accumulation of sparse paired-root costs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 560000
attribute [local instance 10] Classical.propDecidable

namespace Root
open Pair54.Flow (force)
open Pair54.Row.Live (population Pop addClass)

abbrev Numbers := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def fetch (f : Numbers) (p u : Pop) := f (p 0) (p 1) (p 2) (u 0) (u 1) (u 2)

def fold (l : List Atom) (f : Fin 4 → Fin 4 → ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ n =>
    cond (Nat.beq w.1 0) n (Nat.add (Nat.mul w.1 (f w.2.1 w.2.2)) n)) l

def bump (i j : Fin 4) (m : ℕ) := Nat.add (cond (Nat.beq i.val j.val) 1 0) m

def expand (l : List Atom) (f : Numbers) : Numbers := fun a b c x y z =>
  fold l fun i j =>
    force (bump i 0 a) fun a => force (bump i 1 b) fun b => force (bump i 2 c) fun c =>
    force (bump j 0 x) fun x => force (bump j 1 y) fun y => force (bump j 2 z) (f a b c x y)

def accumulate (l : List Atom) (f : Numbers) :=
  Nat.rec (motive := fun _ => Numbers) f (fun _ g => expand l g)

theorem bump_eq (i j : Fin 4) (p : Pop) : bump i j (p j) = addClass p i j := by
  simp [bump,addClass,cond_eq_ite,Nat.beq_eq,Fin.val_inj]

theorem fold_eq (l : List Atom) (d : ℕ) (f : Fin 4 → Fin 4 → ℕ) :
    mix l (fun i j => Fixed.val d (f i j)) = Fixed.val d (fold l f) := by
  induction l with
  | nil => simp [mix,fold,Fixed.zero]
  | cons w l ih =>
    rw [mix,List.map_cons,List.sum_cons]
    change w.1 * Fixed.val d (f w.2.1 w.2.2) + (mix l fun i j => Fixed.val d (f i j)) =
      Fixed.val d (cond (Nat.beq w.1 0) (fold l f) (w.1*f w.2.1 w.2.2+fold l f))
    rw [ih]
    by_cases h : w.1 = 0
    · simp [h]
    simp [cond_eq_ite,Nat.beq_eq,h,Fixed.add,Fixed.scale]

theorem accumulation (l : List Atom) (f : Numbers) (s n : ℕ) (p u : Pop) :
    seed l (fun a b => Fixed.val s (fetch f a b)) n p u =
      Fixed.val (64^n*s) (fetch (accumulate l f n) p u) := by
  induction n generalizing p u with
  | zero => simp [seed,accumulate]
  | succ n ih =>
    rw [seed]
    simp_rw [ih]
    rw [fold_eq]
    change Fixed.val _ _ / 64 = Fixed.val _ (fetch (expand l (accumulate l f n)) p u)
    simp only [fetch,expand,Live.Radix.force_eq,bump_eq]
    simp only [Fixed.val,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    ring

variable {U q s : ℕ}

theorem bill [NeZero U] (hu : Pair54.Lane.Route U) (d : Fin 4)
    (hd : d ≠ 1 ∨ U = 64) (i j : Bool) (f : Numbers)
    (h : ∀ a b : Marks q, relation d a b → heads U i j a b (d = 0) ≤
      Fixed.val s (fetch f (population a) (population b))) :
    canonical U q d i j ≤ Fixed.val (64^q*s)
      (accumulate (pairs U d) f q 0 0 0 0 0 0) :=
  (canon_le hu d hd i j h).trans_eq (accumulation _ _ _ _ _ _)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Combine all root distances according to the certified order-tag counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 920000
attribute [local instance 10] Classical.propDecidable

namespace Root
open Pair54.Row.Live (population)

abbrev Weights := Fin 4 → Bool → Bool → ℕ
abbrev Model := Fin 4 → Bool → Bool → Numbers

def collect16 (f : Weights) :=
      (10*f 0 false false +
       6*f 0 true true +
       40*f 2 false false +
       30*f 2 false true +
       30*f 2 true false +
       12*f 2 true true +
       50*f 3 false false +
       30*f 3 false true +
       30*f 3 true false +
       18*f 3 true true)

def collect32 (f : Weights) :=
      (20*f 0 false false +
       12*f 0 true true +
       180*f 2 false false +
       120*f 2 false true +
       120*f 2 true false +
       60*f 2 true true +
       200*f 3 false false +
       120*f 3 false true +
       120*f 3 true false +
       72*f 3 true true)

def collect64 (f : Weights) :=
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
       288*f 3 true true)

def collect (U : ℕ) (f : Weights) :=
  if U = 16 then collect16 f else if U = 32 then collect32 f else collect64 f

def run (U q : ℕ) (F : Model) : Weights := fun d i j =>
  accumulate (pairs U d) (F d i j) q 0 0 0 0 0 0

def valid (U : ℕ) (d : Fin 4) (s t : Bool) :=
  (d ≠ 1 ∨ U = 64) ∧ (d ≤ 1 → s = t)

variable {U q s : ℕ}

theorem admissible (hu : Pair54.Lane.Route U) (x y : Fin U) :
    valid U (clsN 0 y.val x.val) (tag x.val) (tag y.val) := by
  refine ⟨class_real hu x y, ?_⟩
  intro h
  unfold tag
  have E : y.val % 32 = x.val % 32 := by
    unfold clsN at h
    rw [show mg 0 = 32 by rfl] at h
    split_ifs at h <;> omega
  rw [show x.val / 2 % 8 = y.val / 2 % 8 by omega]

theorem collected (hu : Pair54.Lane.Route U) (s : ℕ) (f : Weights) :
    byRoot U (fun d i j => Fixed.val s (f d i j)) = Fixed.val (U*s) (collect U f) := by
  rcases hu with rfl|rfl|rfl
  · rw [roots16]
    norm_num [Fixed.val,collect,collect16]
    ring
  · rw [roots32]
    norm_num [Fixed.val,collect,collect32]
    ring
  · rw [roots64]
    norm_num [Fixed.val,collect,collect64]
    ring

theorem reach [NeZero U] (hu : Pair54.Lane.Route U) (F : Model)
    (H : ∀ d i j, valid U d i j → ∀ a b : Marks q, relation d a b →
      heads U i j a b (d = 0) ≤ Fixed.val s (fetch (F d i j) (population a) (population b))) :
    products U q ≤ Fixed.val (U*(64^q*s)) (collect U (run U q F)) := by
  rw [canonical_eq hu, ← collected hu]
  refine umean_mono fun x => sum_le_sum fun y _ => ?_
  have h := admissible hu x y
  exact bill hu _ h.1 _ _ _ (H _ _ _ h)

theorem final [NeZero U] (hu : Pair54.Lane.Route U) (F : Model)
    (H : ∀ d i j, valid U d i j → ∀ a b : Marks q, relation d a b →
      heads U i j a b (d = 0) ≤ Fixed.val s (fetch (F d i j) (population a) (population b)))
    {w : ℕ} (h : collect U (run U q F) * 2^196 ≤ w * (U*(64^q*s))) (hs : 0 < s) :
    products U q ≤ (w : ℚ) / 2^196 := by
  refine (reach hu F H).trans ?_
  have hU := NeZero.pos U
  apply (div_le_div_iff₀ (by positivity : 0 < ((U*(64^q*s) : ℕ) : ℚ))
    (by norm_num : (0:ℚ) < 2^196)).mpr
  exact_mod_cast h

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
