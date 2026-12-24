import ShrincsGolfCandidate.Match.PairedGrossSimplex
import ShrincsGolfCandidate.Match.PairedGrossSix
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Represent an offer by integer prices and bound the two background averages.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

abbrev Rate := Prefix → ℕ → ℕ → ℕ
abbrev PairRate := Prefix → Rate

def price (d : ℕ) (f : Rate) : Factor := fun k i j => Fixed.val d (f k i j)

def sharedCost (g : PairRate) : CommonPrice := fun k => price two (g k)

structure Column where
  far : Rate
  close : ℕ → Rate

structure Menu where
  full : Rate
  off : Rate
  group : PairRate
  left : Column
  right : Column

def Column.arm (C : Column) : Arm :=
  ⟨price one C.far, fun j => price one (C.close j)⟩

def Menu.offer (M : Menu) : Offer :=
  ⟨price two M.full, price two M.off, sharedCost M.group, M.left.arm, M.right.arm⟩

def Menu.choose (M : Menu) (flag : Bool) :=
  cond flag M.off M.full

theorem choose_eq (M : Menu) (flag : Bool) :
    M.offer.both (flag = true) = price two (M.choose flag) := by
  cases flag <;> simp [Offer.both,Menu.offer,Menu.choose]

theorem price_nn (d : ℕ) (f : Rate) : Positive (price d f) :=
  fun _ _ _ => Fixed.nn _ _

theorem Menu.proper (M : Menu)
    (h : rising (price one M.left.far)) (k : rising (price one M.right.far)) :
    Proper M.offer where
  both same := by
    rw [Offer.both]
    split <;> exact price_nn _ _
  left := price_nn _ _
  right := price_nn _ _
  lm := h
  rm := k

def average8 (n : ℕ) (f : ℕ → ℕ) := Fixed.crop (8^n) (Fixed.urn 7 f n 0)

def bg (f : Rate) (c d : ℕ) (k : Prefix) :=
  average8 c fun i => average8 d (f k i)

theorem avg_bound (n d : ℕ) {g : ℕ → ℚ} {u : ℕ → ℕ}
    (h : ∀ i ≤ n, g i ≤ Fixed.val d (u i)) :
    bin n g ≤ Fixed.val d (average8 n u) := Fixed.bin_price n d u h

theorem bg_bound (d : ℕ) (f : Rate) (p : Pop) (k : Prefix) :
    backgroundFee (price d f) p k ≤ Fixed.val d (bg f (p 2) (p 3) k) :=
  avg_bound _ _ fun _ _ => avg_bound _ _ fun _ _ => le_rfl

theorem bg_nn (d : ℕ) (f : Rate) (p : Pop) (k : Prefix) :
    0 ≤ backgroundFee (price d f) p k := bin_nn fun _ _ => bin_nn fun _ _ => Fixed.nn _ _

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Price local second moments and exact small shared-group bills.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

def away (M : Menu) (c d : ℕ) : Ranked.Coins :=
  fun k l => bg M.left.far c d k * bg M.right.far c d l

theorem away_bound (M : Menu) (p u : Pop) (e : p 2 = u 2) (h : p 3 = u 3)
    (k l : Prefix) :
    M.offer.away p u k l ≤ Fixed.val two (away M (p 2) (p 3) k l) := by
  rw [away,← Fixed.double]
  have H := bg_bound one M.right.far u l
  rw [← e,← h] at H
  exact mul_le_mul (bg_bound _ _ _ _) H (bg_nn _ _ _ _) (Fixed.nn _ _)

def direct (r : Bool) (s t : Fin 2) (x a z c d : ℕ) (f : Rate) :=
  Fixed.priced r (energy s false) (energy t false) x a z
    (fun i j => bg f c d ⟨i,j⟩)

theorem direct_bound (r : Bool) (s t : Fin 2) (x : ℕ) (p : Pop) (hx : x ≤ p 0) (f : Rate) :
    localBill r s t x p (price two f) ≤
      Fixed.val two (direct r s t x (p 0) (p 1) (p 2) (p 3) f) :=
  Fixed.two_rate r s t hx (fun _ _ _ _ => bg_bound _ _ _ _)

def joint (r : Bool) (B : Ranked.Library r) (s t : Fin 2)
    (x y a b z c d : ℕ) (M : Menu) :=
  Ranked.billTwo B s t x y a b z (away M c d) (fun k _ => bg M.full c d k)

theorem joint_bound (r : Bool) (B : Ranked.Library r) (s t : Fin 2)
    (x y : ℕ) (p u : Pop) (M : Menu) (h : samePair p u)
    (ha : 0 < p 0) (hb : 0 < u 0) (hn : p 0 + p 1 ≤ 4) :
    M.offer.groupBill r s t x y p u ≤ Fixed.val two
      (joint r B s t x y (p 0) (u 0) (p 1 - u 0) (p 2) (p 3) M) := by
  have E := Nat.add_sub_of_le h.1
  exact Ranked.two_le B _ _ _ _ p u E.symm ha hb hn
    (away_bound _ _ _ h.2.2.2.1 h.2.2.2.2) (fun _ _ => bg_bound _ _ _ _)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Select the second-moment surplus from exact or unconstrained address counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

abbrev Group := PairFn Menu

def toQuotes (G : Group) : Quotes := fun s t => (G s t).offer

def twice (r : Bool) (G : Group) (s t : Fin 2) (x a z c d : ℕ) :=
  let f (i) := direct r i i x a z c d (G i i).full
  Fixed.crop 2 (7 * (f s + f t))

def core (r : Bool) (G : Group) (s t : Fin 2) (x a z c d : ℕ) (f : Bool) :=
  direct r s t x a z c d ((G s t).choose f)

def surplus (r : Bool) (B : Ranked.Library r) (G : Group) (s t : Fin 2)
    (x a z c d : ℕ) :=
  if a+z ≤ 6 then
    if a = 0 then twice r G s t x a z c d
    else Ranked.billSame B s t x a z (away (G s t) c d)
  else
    min (twice r G s t x a z c d)
      (7 * Ranked.unpriced r (a+z) (bg (G s t).left.far c d) (bg (G s t).right.far c d))

def total (r : Bool) (B : Ranked.Library r) (G : Group) (s t : Fin 2)
    (x a z c d : ℕ) (f : Bool) :=
  core r G s t x a z c d f + surplus r B G s t x a z c d

theorem twice_bound (r : Bool) (G : Group) (s t : Fin 2) (x : ℕ)
    (p : Pop) (hx : x ≤ p 0) :
    7 * ((localBill r s s x p ((G s s).offer.full) +
      localBill r t t x p ((G t t).offer.full)) / 2) ≤
      Fixed.val two (twice r G s t x (p 0) (p 1) (p 2) (p 3)) := by
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (direct_bound _ _ _ _ _ hx (G s s).full)
      (direct_bound _ _ _ _ _ hx (G t t).full))
    (by norm_num : (0:ℚ) ≤ 2)) (by norm_num : (0:ℚ) ≤ 7)) ?_
  unfold twice
  refine le_trans ?_ (Fixed.rounded (k := 2) (by decide) _ _)
  simp only [Fixed.val,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem free_bound (r : Bool) (M : Menu) (n : ℕ) (p : Pop) :
    7 * bare r n (M.offer.away p p) ≤
      Fixed.val two (7 * Ranked.unpriced r n
        (bg M.left.far (p 2) (p 3)) (bg M.right.far (p 2) (p 3))) := by
  rw [← Fixed.scale]
  norm_num
  exact Ranked.bare_bound r n (bg_bound one M.left.far p) (bg_bound one M.right.far p)
      (bg_nn one M.right.far p)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Bound the complete two-target opening at equal active labels.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

theorem subtotal (r : Bool) (B : Ranked.Library r) (G : Group) (s t : Fin 2)
    (x : ℕ) (p : Pop) (f : Bool) (hx : x ≤ p 0) :
    withBits r (toQuotes G) s t p x (f = true) ≤
      Fixed.val two (total r B G s t x (p 0) (p 1) (p 2) (p 3) f) := by
  let Z := G s t
  let coreVal := Fixed.val two (core r G s t x (p 0) (p 1) (p 2) (p 3) f)
  have C : localBill r s t x p (Z.offer.both (f = true)) ≤ coreVal := by
    rw [choose_eq]
    exact direct_bound _ _ _ _ _ hx _
  have K : withBits r (toQuotes G) s t p x (f = true) ≤ coreVal +
      Fixed.val two (twice r G s t x (p 0) (p 1) (p 2) (p 3)) := by
    exact (min_le_right _ _).trans (add_le_add C (twice_bound _ _ _ _ _ _ hx))
  rw [total,Fixed.add,surplus]
  by_cases hn : p 0 + p 1 ≤ 6
  · rw [if_pos hn]
    by_cases ha : p 0 = 0
    · rw [if_pos ha]
      exact K
    rw [if_neg ha]
    refine le_trans (min_le_left _ _) ?_
    rw [Offer.sameBill,if_pos hn]
    exact add_le_add C
      (Ranked.same_le B _ _ _ _ (Nat.pos_of_ne_zero ha) hn (away_bound _ _ _ rfl rfl))
  rw [if_neg hn]
  rw [min_def]
  split <;> first | exact K | skip
  all_goals
    refine le_trans (min_le_left _ _) ?_
    rw [Offer.sameBill,if_neg hn]
    exact add_le_add C (free_bound r Z _ _)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use either a fixed pair of order bits or a directed average over the four pairs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 370000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

def inspect (r : Bool) (i j : Fin 2) := if r then item i j else average

def panel (r : Bool) (i j : Fin 2) (u : PairFn ℕ) :=
  if r then u i j else Fixed.crop 4 (u 0 0 + u 0 1 + (u 1 0 + u 1 1))

theorem panel_bound (r : Bool) (i j : Fin 2) {d : ℕ} {u : PairFn ℕ} {g : PairFn ℚ}
    (h : ∀ s t, g s t ≤ Fixed.val d (u s t)) :
    (inspect r i j).eval g ≤ Fixed.val d (panel r i j u) := by
  cases r
  · have H := average.mono h
    refine le_trans H ?_
    rw [panel,if_neg (by decide : ¬ false = true)]
    refine le_trans ?_ (Fixed.rounded (k := 4) (by decide) _ _)
    simp only [average,umean,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.card_prod,
      Fintype.card_fin,Fixed.val,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add]
    exact le_of_eq (by ring)
  exact h _ _

theorem panel_ge (r : Bool) (i j : Fin 2) {d n : ℕ} {u : PairFn ℕ} {g : PairFn ℚ}
    (h : ∀ s t, g s t ≤ Fixed.val d (u s t)) (e : panel r i j u ≤ n) :
    (inspect r i j).eval g ≤ Fixed.val d n :=
  (panel_bound r i j h).trans (Fixed.mono _ e)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Eliminate order-count indices that are averaged in the front half.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 400000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Live (Pop)

def keep (r : Bool) (x : ℕ) := cond r x 0

theorem keep_le (r : Bool) (x : ℕ) : keep r x ≤ x := by
  cases r <;> simp [keep]

theorem keep_flip (r : Bool) (x : ℕ) : (if !r then 0 else x) = keep r x := by
  cases r <;> rfl

theorem table_front (r : Bool) (s t : Fin 2) (x y : ℕ) (cs : List Kind)
    (u : Fin 8) (g : Price2) :
    tableValue r s t x y cs u g = tableValue r s t (keep r x) (keep r y) cs u g := by
  cases r
  · have E (l : List Guest) : boardPrice false s t x y u g l =
        boardPrice false s t 0 0 u g l := by
      rfl
    rw [tableValue,tableValue,funext E]
    rfl
  rfl

theorem apart_front (r : Bool) (s t : Fin 2) (x y : ℕ) (d : Fin 4)
    (p q : Pop) (g : Price2) :
    exactApart d r s t x y p q g = exactApart d r s t (keep r x) (keep r y) p q g := by
  simp only [exactApart,table_front r s t x y]

theorem joint_front (r : Bool) (s t : Fin 2) (x y : ℕ)
    (p q : Pop) (M : Offer) :
    M.groupBill r s t x y p q = M.groupBill r s t (keep r x) (keep r y) p q := by
  rw [Offer.groupBill,table_front,apart_front]
  rfl

theorem local_front (r : Bool) (s t : Fin 2) (x : ℕ) (p : Pop) (f : Factor) :
    localBill r s t x p f = localBill r s t (keep r x) p f := by
  cases r <;> rfl

theorem with_front (r : Bool) (T : Quotes) (s t : Fin 2) (p : Pop) (x : ℕ)
    (same : Prop) :
    withBits r T s t p x same = withBits r T s t p (keep r x) same := by
  simp only [withBits,Offer.sameBill,local_front r _ _ x,apart_front r _ _ x x]

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify every equal active-group row from a directed price comparison.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 390000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

def allowed (q : ℕ) (r : Bool) (k : Prefix) (z c : ℕ) :=
  k.size+z+c ≤ q ∧ k.first ≤ k.size ∧ (r = false → k.first = 0)

def sameRow (q : ℕ) (r : Bool) (B : Ranked.Library r) (G : Group)
    (i j : Fin 2) (f : Bool) : Rate := fun k z c =>
  panel r i j fun s t => total r B G s t k.first k.size z c (q-k.size-z-c) f

def SameRules (q : ℕ) (r : Bool) (B : Ranked.Library r) (G : Group)
    (i j : Fin 2) (O : Menu) :=
  ∀ k z c, allowed q r k z c → ∀ f, sameRow q r B G i j f k z c ≤ O.choose f k z c

theorem SameRules.full {q : ℕ} {r : Bool} {B : Ranked.Library r} {G : Group}
    {i j : Fin 2} {O : Menu} (h : SameRules q r B G i j O) :
    fullCheck q r (toQuotes G) (inspect r i j) O.offer := by
  intro p x hp same
  let k := Prefix.mk (p 0) (keep r x)
  have E : allowed q r k (p 1) (p 2) := by
    refine ⟨?_,(keep_le _ _).trans hp.2,?_⟩
    · change p 0+p 1+p 2 ≤ q
      have := hp.1
      omega
    intro hr
    subst r
    rfl
  let f := decide same
  have H : same = (f = true) := decide_eq_true_eq.symm
  rw [H,choose_eq,fullPrice,keep_flip]
  refine panel_ge _ _ _ (u := fun s t =>
    total r B G s t (keep r x) (p 0) (p 1) (p 2) (p 3) f) ?_ ?_
  · intro s t
    rw [with_front]
    exact subtotal _ _ _ _ _ _ _ _ ((keep_le _ _).trans hp.2)
  have Z := h k (p 1) (p 2) E f
  rw [sameRow,show q-k.size-p 1-p 2 = p 3 by
    change q-p 0-p 1-p 2 = p 3
    have := hp.1
    omega] at Z
  exact Z

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Admit either a small shared table or a product of two diagonal estimates.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

def allowance (L J : Menu) (k l : Prefix) (z c : ℕ) :=
  Fixed.root (L.full k (l.size+z) c * J.full l (k.size+z) c)

def sharedRow (q : ℕ) (r : Bool) (B : Ranked.Library r) (G : Group)
    (i j : Fin 2) (L J : Menu) : PairRate := fun k l z c =>
  let cap := allowance L J k l z c
  if 0 < k.size ∧ 0 < l.size ∧ k.size+l.size+z ≤ 4 then
    min cap (panel r i j fun s t => joint r B s t k.first l.first k.size l.size z c
      (q-k.size-l.size-z-c) (G s t))
  else cap

def GroupRules (q : ℕ) (r : Bool) (B : Ranked.Library r) (G : Group)
    (i j : Fin 2) (O L J : Menu) :=
  ∀ k l z c, allowed q r k (l.size+z) c → allowed q r l (k.size+z) c →
    sharedRow q r B G i j L J k l z c ≤ O.group k l z c

theorem sq_bound {a b k : ℕ} (h : Fixed.root (a*b) ≤ k) :
    Fixed.val two a * Fixed.val two b ≤ Fixed.val two k ^ 2 := by
  rw [sq,Fixed.mul,Fixed.mul]
  exact Fixed.mono _ ((Fixed.root_sq _).trans (Nat.mul_le_mul h h))

def input (r : Bool) (p : Pop) (x : ℕ) : Prefix := ⟨p 0,keep r x⟩

theorem permitted {q x : ℕ} {p : Pop} (r : Bool) (h : valid q p x) :
    allowed q r (input r p x) (p 1) (p 2) := by
  have E := h.1
  refine ⟨?_,(keep_le _ _).trans h.2,?_⟩
  · simp only [input]
    omega
  intro hr
  subst r
  rfl

theorem shared_cap {r : Bool} (L J : Menu) (p u : Pop) (x y v : ℕ)
    (h : samePair p u) (hv : allowance L J (input r p x) (input r u y) (p 1 - u 0) (p 2) ≤ v) :
    squared (!r) L.offer J.offer x y p u (Fixed.val two v) := by
  refine ⟨Fixed.nn _ _,?_⟩
  have A : u 0 + (p 1-u 0) = p 1 := Nat.add_sub_of_le h.1
  have H : p 0 + (p 1-u 0) = u 1 := by rw [h.2.2.1,Nat.add_sub_of_le h.2.1]
  simp only [allowance,input,A,H] at hv
  simp only [fullPrice,keep_flip,Menu.offer,price,← h.2.2.2.1]
  exact sq_bound hv

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify every common-group comparison from its bounded integer entry.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

theorem GroupRules.check {q : ℕ} {r : Bool} {B : Ranked.Library r} {G : Group}
    {i j : Fin 2} {O L J : Menu} (h : GroupRules q r B G i j O L J)
    (p u : Pop) (x y : ℕ) (hp : valid q p x) (hu : valid q u y) (e : samePair p u) :
    let z := middlePrice (!r) O.offer x y p u
    squared (!r) L.offer J.offer x y p u z ∨
      (inspect r i j).eval (fun s t => (toQuotes G s t).groupBill r s t x y p u) ≤ z := by
  let k := input r p x
  let l := input r u y
  let z := p 1 - u 0
  have A : l.size + z = p 1 := Nat.add_sub_of_le e.1
  have H : k.size + z = u 1 := by
    change p 0 + (p 1-u 0) = u 1
    rw [e.2.2.1,Nat.add_sub_of_le e.2.1]
  have F := h k l z (p 2) (by rw [A]; exact permitted r hp)
    (by rw [H,e.2.2.2.1]; exact permitted r hu)
  let v := O.group k l z (p 2)
  have V : middlePrice (!r) O.offer x y p u = Fixed.val two v := by
    rw [middlePrice,keep_flip,keep_flip]
    rfl
  dsimp only
  rw [V]
  by_cases cap : allowance L J k l z (p 2) ≤ v
  · exact Or.inl (shared_cap _ _ _ _ _ _ _ e cap)
  right
  rw [sharedRow] at F
  split_ifs at F with small
  · have N := (min_le_iff.mp F).resolve_left cap
    refine panel_ge _ _ _ ?_ N
    intro s t
    rw [joint_front]
    have w : q-k.size-l.size-z-p 2 = p 3 := by
      have := hp.1
      change q-p 0-l.size-z-p 2 = p 3
      omega
    rw [w]
    have low : p 0+p 1 ≤ 4 := by rw [← A,← add_assoc]; exact small.2.2
    exact joint_bound r B _ _ _ _ _ _ _ e small.1 small.2.1 low
  exact False.elim (cap F)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify the least sampled chord endpoint by directed division.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

def maximum (n : ℕ) (f : ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i r => max (f i) r) n

theorem maximum_ge {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) :
    f i ≤ maximum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    change f i ≤ max (f n) (maximum n f)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact le_max_left _ _
    exact (ih e).trans (le_max_right _ _)

def peak (n : ℕ) (f : ℕ → ℕ) :=
  maximum n fun i => Fixed.crop (i+1) ((f (i+1)-f 0)*n)

def envelope (n : ℕ) (f : ℕ → ℕ) : Chord where
  start := Fixed.val one (f 0)
  slope := Fixed.val one (peak n f) / n
  start_nn := Fixed.nn _ _
  slope_nn := div_nonneg (Fixed.nn _ _) (by positivity)

theorem endpoint (n : ℕ) (f : ℕ → ℕ) :
    (envelope n f).atCount n = Fixed.val one (f 0 + peak n f) := by
  rw [Chord.atCount,envelope,Fixed.add]
  simp only
  cases n with
  | zero =>
    have E : peak 0 f = 0 := rfl
    simp [E,Fixed.zero]
  | succ n => rw [div_mul_cancel₀ _ (by positivity)]

theorem envelope_ok (n : ℕ) (f : ℕ → ℕ) (j : ℕ) (hj : j ≤ n) :
    Fixed.val one (f j) ≤ (envelope n f).atCount j := by
  cases j with
  | zero => simp [Chord.atCount,envelope]
  | succ i =>
    have h : (f (i+1)-f 0)*n ≤ (i+1)*peak n f :=
      (Fixed.ceil_mul (Nat.succ_pos i) _).trans (Nat.mul_le_mul_left _
        (maximum_ge (fun j => Fixed.crop (j+1) ((f (j+1)-f 0)*n)) (show i < n from hj)))
    have hn : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Chord.atCount,envelope]
    refine le_trans (Fixed.mono _ (show f (i+1) ≤ f 0 + (f (i+1)-f 0) by omega)) ?_
    rw [Fixed.add]
    refine add_le_add le_rfl ?_
    simp only
    rw [div_mul_eq_mul_div,le_div_iff₀ hn,mul_comm _ (n:ℚ),mul_comm _ ((i+1:ℕ):ℚ),
      Fixed.scale,Fixed.scale]
    exact Fixed.mono _ (by rw [mul_comm n]; exact h)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Price a common-low pair using two certified occupancy chords.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

def mix (f : Rate) (c d : ℕ) (k : Prefix) (j : ℕ) :=
  average8 c fun i => average8 d (f k (j+i))

def corridor (M : Menu) (a b c d : ℕ) : Ranked.Coins := fun k l =>
  let f := mix M.left.far c d k
  let g := mix M.right.far c d l
  let v := bg (M.group k) c d l
  v + 6*(f 0*g 0) +
    (f 0 + peak (b-l.size) f) * (g 0 + peak (a-k.size) g)

theorem side_le (p u : Pop) (f : Rate) (k : Prefix) (n : ℕ) :
    (envelope n (mix f (lowerCount p u) (p 3) k)).covers n
      (afterSide p u (price one f) k) := by
  intro j hj
  refine ⟨bin_nn fun _ _ => bin_nn fun _ _ => Fixed.nn _ _,?_⟩
  refine le_trans ?_ (envelope_ok _ _ _ hj)
  exact avg_bound _ _ fun _ _ => avg_bound _ _ fun _ _ => le_rfl

theorem common_le (p u : Pop) (f : PairRate) (k l : Prefix) :
    afterCommon p u (sharedCost f) k l ≤
      Fixed.val two (bg (f k) (lowerCount p u) (p 3) l) :=
  avg_bound _ _ fun _ _ => avg_bound _ _ fun _ _ => le_rfl

def bound2 (f : Ranked.Coins) : Price2 := fun k l => Fixed.val two (f k l)

theorem licensed (M : Menu) (p u : Pop) (h : lowPair p u) :
    Permit M.offer p u
      (bound2 (corridor M (headCount p) (headCount u) (lowerCount p u) (p 3))) := by
  constructor
  · exact fun _ _ => Fixed.nn _ _
  intro k l _ _
  have B := side_le u p M.right.far l (headCount p-k.size)
  rw [← h.2.2.1,← h.2.2.2] at B
  refine ⟨_,_,side_le _ _ _ _ _,B,?_⟩
  rw [endpoint,endpoint,bound2,corridor]
  rw [Fixed.add two,Fixed.add two,← Fixed.scale two _ 6,← Fixed.double,← Fixed.double]
  simp only [Nat.cast_ofNat]
  exact add_le_add (add_le_add (common_le _ _ _ _ _) le_rfl) le_rfl

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply the two single-address laws to each certified common-low quote.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 230000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

def quoteOne (r : Bool) (s : Fin 2) (x a z : ℕ) (u : Prefix → ℕ) :=
  Fixed.priced r (energy s false) 0 x a z fun i j => u ⟨i,j⟩

def quoteBoth (r : Bool) (s t : Fin 2) (k l : Prefix) (z w : ℕ)
    (u : Ranked.Coins) :=
  quoteOne r s k.first k.size z fun i => quoteOne r t l.first l.size w (u i)

theorem one_le (r : Bool) (s : Fin 2) {a z x : ℕ} (hx : x ≤ a) {d : ℕ}
    {f : Prefix → ℚ} {u : Prefix → ℕ}
    (h : ∀ k, f k ≤ Fixed.val d (u k)) :
    cash r s x a z f ≤ Fixed.val d (quoteOne r s x a z u) :=
  Fixed.one_rate _ _ hx (fun _ _ _ _ => h _)

theorem keep_cash (r : Bool) (s : Fin 2) (x a z : ℕ) (g : Prefix → ℚ) :
    cash r s x a z g = cash r s (keep r x) a z g := by
  cases r
  · simp only [cash,Bool.false_eq_true,if_false]
  rfl

theorem both_le (r : Bool) (s t : Fin 2) (u : Ranked.Coins)
    (p w : Pop) {x y : ℕ} (hx : x ≤ p 0) (hy : y ≤ w 0) :
    cash2 r s t x y p w (bound2 u) ≤
      Fixed.val two (quoteBoth r s t (input r p x) (input r w y) (p 1) (w 1) u) := by
  have E : cash2 r s t x y p w (bound2 u) =
      cash2 r s t (keep r x) (keep r y) p w (bound2 u) := by
    simp only [cash2,keep_cash r s x,keep_cash r t y]
  rw [E]
  exact one_le _ _ ((keep_le _ _).trans hx) fun k =>
    one_le _ _ ((keep_le _ _).trans hy) fun l => le_rfl

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Express shared-low prices in terms of two local counts and one shared background.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

def nearRow (q : ℕ) (r : Bool) (G : Group) (i j : Fin 2)
    (k l : Prefix) (z w c : ℕ) :=
  let a := k.size+z
  let b := l.size+w
  panel r i j fun s t => quoteBoth r s t k l z w
    (corridor (G s t) a b c (q-a-b-c))

def neighbor (O : Menu) (k l : Prefix) (z w c : ℕ) :=
  let a := k.size+z
  let b := l.size+w
  O.left.close b k z (b+c) * O.right.close a l w (a+c)

def sufficient (L J : Menu) (k l : Prefix) (z w c v : ℕ) :=
  L.full k z (l.size+w+c) * J.full l w (k.size+z+c) ≤ v*v

def NearRules (q : ℕ) (r : Bool) (G : Group) (i j : Fin 2) (O L J : Menu) :=
  ∀ k l z w c, allowed q r k z (l.size+w+c) → allowed q r l w (k.size+z+c) →
    let v := neighbor O k l z w c
    sufficient L J k l z w c v ∨ nearRow q r G i j k l z w c ≤ v

theorem head_eq (p : Pop) : p 0+p 1 = headCount p := rfl

theorem coordinates {p u : Pop} (h : lowPair p u) :
    headCount u + lowerCount p u = p 2 ∧ headCount p + lowerCount p u = u 2 := by
  refine ⟨Nat.add_sub_of_le h.1,?_⟩
  rw [h.2.2.1]
  exact Nat.add_sub_of_le h.2.1

theorem neighbor_eq {p u : Pop} (h : lowPair p u) (O : Menu)
    (r : Bool) (x y : ℕ) :
    nearPrice (!r) O.offer x y p u =
      Fixed.val two (neighbor O (input r p x) (input r u y) (p 1) (u 1) (lowerCount p u)) := by
  have E := coordinates h
  simp only [neighbor,input,head_eq,nearPrice,fullPrice,keep_flip,E.1,E.2]
  exact Fixed.double _ _

theorem sufficient_sq {p u : Pop} (h : lowPair p u) (L J : Menu)
    (r : Bool) (x y v : ℕ)
    (e : sufficient L J (input r p x) (input r u y) (p 1) (u 1) (lowerCount p u) v) :
    squared (!r) L.offer J.offer x y p u (Fixed.val two v) := by
  refine ⟨Fixed.nn _ _,?_⟩
  have E := coordinates h
  simp only [sufficient,input,head_eq,E.1,E.2] at e
  simp only [fullPrice,keep_flip,Menu.offer,price,sq,Fixed.mul]
  exact Fixed.mono _ e

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify each co-residue branch by the chord route or the diagonal product.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

theorem low_route {q x y : ℕ} {p u : Pop} (hp : valid q p x)
    (hu : valid q u y) (e : lowPair p u) (r : Bool)
    (G : Group) (i j : Fin 2) {v : ℕ}
    (h : nearRow q r G i j (input r p x) (input r u y) (p 1) (u 1)
      (lowerCount p u) ≤ v) :
    branchCheck r (toQuotes G) (inspect r i j) p u x y (Fixed.val two v) := by
  let f := fun s t => corridor (G s t) (headCount p) (headCount u) (lowerCount p u) (p 3)
  refine ⟨fun s t => bound2 (f s t),fun s t => licensed (G s t) p u e,?_⟩
  have E : q-headCount p-headCount u-lowerCount p u = p 3 := by
    have H := (coordinates e).1
    have W := hp.1
    unfold headCount at *
    omega
  simp only [nearRow,input,head_eq,E] at h
  exact panel_ge _ _ _ (fun s t => both_le r s t (f s t) p u hp.2 hu.2) h

theorem NearRules.check {q : ℕ} {r : Bool} {G : Group}
    {i j : Fin 2} {O L J : Menu} (h : NearRules q r G i j O L J)
    (p u : Pop) (x y : ℕ) (hp : valid q p x) (hu : valid q u y) (e : lowPair p u) :
    let z := nearPrice (!r) O.offer x y p u
    squared (!r) L.offer J.offer x y p u z ∨
      branchCheck r (toQuotes G) (inspect r i j) p u x y z := by
  have E := coordinates e
  have K := h (input r p x) (input r u y) (p 1) (u 1) (lowerCount p u)
    (by simp only [input,head_eq,E.1]; exact permitted r hp)
    (by simp only [input,head_eq,E.2]; exact permitted r hu)
  dsimp only
  rw [neighbor_eq e]
  exact K.imp (sufficient_sq e _ _ _ _ _ _) (low_route hp hu e r G i j)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify integer scaling in both directions for the two geometric slopes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

structure Gradient where
  p : ℕ
  m : ℕ
  pos : 0 < m
  le : m ≤ p

namespace Gradient

def unit : Gradient := ⟨1,1,by decide,by decide⟩
def main : Gradient := ⟨4,3,by decide,by decide⟩

def ratio (D : Gradient) : ℚ := D.p / (D.m : ℚ)

theorem one_le (D : Gradient) : 1 ≤ D.ratio := by
  rw [ratio,le_div_iff₀ (by exact_mod_cast D.pos : (0:ℚ) < D.m),one_mul]
  exact_mod_cast D.le

theorem positive (D : Gradient) : 0 ≤ D.ratio := le_trans zero_le_one D.one_le

def boost (D : Gradient) (n v : ℕ) := Fixed.crop (D.m^n) (D.p^n*v)
def reduce (D : Gradient) (n v : ℕ) := Fixed.crop (D.p^n) (D.m^n*v)

theorem boost_ok (D : Gradient) (n v d : ℕ) :
    Fixed.val d v * D.ratio^n ≤ Fixed.val d (D.boost n v) := by
  have E := D.pos
  refine le_trans ?_ (Fixed.rounded (k := D.m^n) (by positivity) d _)
  simp only [Fixed.val,ratio,div_pow,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

theorem reduce_ok (D : Gradient) (n v d : ℕ) :
    Fixed.val d v ≤ Fixed.val d (D.reduce n v) * D.ratio^n := by
  have E := D.pos
  have F := D.pos.trans_le D.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Fixed.rounded (k := D.p^n) (by positivity) d (D.m^n*v))
    (pow_nonneg D.positive n))
  simp only [Fixed.val,ratio,div_pow,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by field_simp)

end Gradient
end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Define integer linear and square majorants of the two residual hit laws.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

structure Rates where
  line : Rate
  square : Rate

def quoteLine (D : Gradient) (C : Column) (k : Prefix) (i j e : ℕ) :=
  D.reduce j (average8 e fun t => C.far k i (j+t))

def quoteSquare (D : Gradient) (C : Column) (k : Prefix) (i j e : ℕ) :=
  D.reduce j (Fixed.root (average8 e fun t =>
    let x := C.close j k i (j+t)
    x*x))

structure Majorants (q : ℕ) (D : Gradient) (C : Column) (A : Rates) : Prop where
  far : rising (price one C.far)
  line : ∀ k i d j e, k.first ≤ k.size → k.size+i+d ≤ q → j+e ≤ d →
    quoteLine D C k i j e ≤ A.line k i d
  square : ∀ k i d j e, k.first ≤ k.size → k.size+i+d ≤ q → j+e ≤ d →
    quoteSquare D C k i j e ≤ A.square k i d

theorem quoteLine_ok (D : Gradient) (C : Column) (k : Prefix) (i j e : ℕ) :
    bin e (fun t => price one C.far k i (j+t)) ≤
      Fixed.val one (quoteLine D C k i j e) * D.ratio^j :=
  le_trans (avg_bound e one (u := fun t => C.far k i (j+t)) fun _ _ => le_rfl)
    (D.reduce_ok _ _ _)

theorem quoteSquare_ok (D : Gradient) (C : Column) (k : Prefix) (i j e : ℕ) :
    bin e (fun t => price one (C.close j) k i (j+t)^2) ≤
      (Fixed.val one (quoteSquare D C k i j e) * D.ratio^j)^2 := by
  let f (t : ℕ) := C.close j k i (j+t)
  let z := average8 e (fun t => f t * f t)
  have E : bin e (fun t => price one (C.close j) k i (j+t)^2) ≤ Fixed.val two z := by
    refine avg_bound _ _ (u := fun t => f t * f t) fun t _ => ?_
    rw [sq,← Fixed.double]
    exact le_rfl
  refine E.trans ((Fixed.mono _ (Fixed.root_sq _)).trans ?_)
  rw [← Fixed.double,← sq]
  exact pow_le_pow_left₀ (Fixed.nn _ _) (D.reduce_ok _ _ _) _

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Build valid forecasts from the two integer residual envelopes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

variable {q : ℕ} {D : Gradient} {C : Column} {A : Rates}

def Majorants.outlook (h : Majorants q D C A) (r : Bool) : Forecast q r where
  slope := D.ratio
  far := price one C.far
  close := fun j => price one (C.close j)
  line := price one A.line
  square := price one A.square
  ge := D.one_le
  mono := h.far
  far_nn := price_nn _ _
  line_nn := price_nn _ _
  square_nn := price_nn _ _
  major k i d j e hk hq hd := (quoteLine_ok D C k i j e).trans
    (mul_le_mul_of_nonneg_right (Fixed.mono _ (h.line k i d j e hk hq hd))
      (pow_nonneg D.positive _))
  major_sq k i d j e hk hq hd := (quoteSquare_ok D C k i j e).trans
    (pow_le_pow_left₀ (mul_nonneg (Fixed.nn _ _) (pow_nonneg D.positive _))
      (mul_le_mul_of_nonneg_right (Fixed.mono _ (h.square k i d j e hk hq hd))
        (pow_nonneg D.positive _)) _)

def high (f : ℕ → ℕ → ℕ) (d : ℕ) :=
  maximum (d+1) fun n => maximum (n+1) fun j => f j (n-j)

theorem high_ok (f : ℕ → ℕ → ℕ) (d j e : ℕ) (h : j+e ≤ d) :
    f j e ≤ high f d := by
  refine le_trans ?_ (maximum_ge (fun n => maximum (n+1) fun j => f j (n-j))
    (show j+e < d+1 by omega))
  exact le_trans (le_of_eq (by simp))
    (maximum_ge (fun a => f a (j+e-a)) (show j < j+e+1 by omega))

def prepare (D : Gradient) (C : Column) : Rates :=
  ⟨fun k i => high (quoteLine D C k i),fun k i => high (quoteSquare D C k i)⟩

theorem prepare_ok (q : ℕ) (D : Gradient) (C : Column) (h : rising (price one C.far)) :
    Majorants q D C (prepare D C) :=
  ⟨h,fun _ _ _ _ _ _ _ hd => high_ok _ _ _ _ hd,
    fun _ _ _ _ _ _ _ hd => high_ok _ _ _ _ hd⟩

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Price each of the three scalar terms of the separated-target estimate.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)
open Live.High.Cache.Paired (frontProb rearProb probability)

theorem probability_nn (h den a i j : ℕ) : 0 ≤ probability h den a i j := by
  rw [probability]
  split <;> positivity

theorem cash_nn {g : Prefix → ℚ} (h : ∀ i, 0 ≤ g i) (r : Bool)
    (s : Fin 2) (x a z : ℕ) : 0 ≤ cash r s x a z g := by
  simp only [cash,frontProb,rearProb]
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun _ _ => mul_nonneg (probability_nn _ _ _ _ _) (h _)
  · exact bin_nn fun _ _ => h _
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (probability_nn _ _ _ _ _) (h _)
  exact bin_nn fun i _ => Ranked.coin_nn h false i

def plain (A : Rates) (c d : ℕ) (k : Prefix) :=
  average8 c fun i => A.line k i d

def moved (D : Gradient) (A : Rates) (n c d : ℕ) (k : Prefix) :=
  D.boost (n-k.size) (plain A c d k)

def touched (D : Gradient) (A : Rates) (c d : ℕ) (k : Prefix) :=
  D.boost k.size (average8 c fun i => D.boost i (A.square k i d))

variable {q : ℕ} {D : Gradient} {C : Column} {A : Rates}

theorem Majorants.plain (h : Majorants q D C A) (r : Bool) (p : Pop) (k : Prefix) :
    (h.outlook r).plain p k ≤ Fixed.val one (Invoice.plain A (p 2) (p 3) k) :=
  avg_bound _ _ fun _ _ => le_rfl

theorem Majorants.shift (h : Majorants q D C A) (r : Bool) (p : Pop) (k : Prefix) :
    (h.outlook r).shifted p k ≤ Fixed.val one (moved D A (headCount p) (p 2) (p 3) k) :=
  le_trans (mul_le_mul_of_nonneg_right (h.plain _ _ _) (pow_nonneg D.positive _))
    (D.boost_ok _ _ _)

theorem Majorants.touch (h : Majorants q D C A) (r : Bool) (p : Pop) (k : Prefix) :
    (h.outlook r).together p k ≤ Fixed.val one (touched D A (p 2) (p 3) k) := by
  refine le_trans ?_ (D.boost_ok _ _ _)
  exact mul_le_mul_of_nonneg_right (avg_bound _ _ fun _ _ => D.boost_ok _ _ _)
    (pow_nonneg D.positive _)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify the square root of the grouped scalar charges.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

def norm (a b c : ℕ) := Fixed.root (c*c + 6*(a*a) + b*b)

theorem norm_ok {a b c : ℕ} {u v w : ℚ} (p : 0 ≤ u) (q : 0 ≤ v) (r : 0 ≤ w)
    (hu : u ≤ Fixed.val one a) (hv : v ≤ Fixed.val one b) (hw : w ≤ Fixed.val one c) :
    w*w + 6*(u*u) + v*v ≤ Fixed.val one (norm a b c)^2 := by
  rw [sq,Fixed.double]
  refine le_trans ?_ (Fixed.mono _ (Fixed.root_sq _))
  rw [Fixed.add,Fixed.add,← Fixed.scale two _ 6,← Fixed.double,← Fixed.double,← Fixed.double,
    Nat.cast_ofNat]
  exact add_le_add (add_le_add (mul_self_le_mul_self r hw)
    (mul_le_mul_of_nonneg_left (mul_self_le_mul_self p hu) (by norm_num)))
    (mul_self_le_mul_self q hv)

def scalar (r : Bool) (D : Gradient) (A : Rates) (s : Fin 2)
    (x a z c d : ℕ) :=
  let f := quoteOne r s x a z
  norm (f (plain A c d)) (f (moved D A (a+z) c d)) (f (touched D A c d))

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify one side of the distant-pair Cauchy estimate.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

variable {q : ℕ} {D : Gradient} {C : Column} {A : Rates}

theorem Majorants.margin (h : Majorants q D C A) (r : Bool)
    (s : Fin 2) (x : ℕ) (p : Pop) (hx : x ≤ p 0) :
    (h.outlook r).upper s x p
      (Fixed.val one (scalar r D A s (keep r x) (p 0) (p 1) (p 2) (p 3))) := by
  let W := h.outlook r
  let f := cash r s x (p 0) (p 1)
  have bound (g : Prefix → ℚ) (u : Prefix → ℕ)
      (e : ∀ k, g k ≤ Fixed.val one (u k)) :
      f g ≤ Fixed.val one (quoteOne r s (keep r x) (p 0) (p 1) u) := by
    unfold f
    rw [keep_cash]
    exact one_le _ _ ((keep_le r x).trans hx) e
  have P (k : Prefix) : 0 ≤ W.plain p k :=
    bin_nn fun _ _ => W.line_nn _ _ _
  have K (k : Prefix) : 0 ≤ W.shifted p k :=
    mul_nonneg (P _) (pow_nonneg W.nonneg _)
  have J (k : Prefix) : 0 ≤ W.together p k :=
    mul_nonneg (bin_nn fun _ _ => mul_nonneg (W.square_nn _ _ _) (pow_nonneg W.nonneg _))
      (pow_nonneg W.nonneg _)
  exact ⟨Fixed.nn _ _,norm_ok (cash_nn P r s x _ _) (cash_nn K r s x _ _)
    (cash_nn J r s x _ _) (bound _ _ (h.plain r p)) (bound _ _ (h.shift r p))
      (bound _ _ (h.touch r p))⟩

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Separate the two order-bit averages after bounding each scalar norm.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

structure Sides where
  left : Fin 2 → Rates
  right : Fin 2 → Rates

structure Directions (q : ℕ) (D : Gradient) (G : Group) (U : Sides) : Prop where
  left : ∀ s t, Majorants q D (G s t).left (U.left s)
  right : ∀ s t, Majorants q D (G s t).right (U.right t)

variable {q : ℕ} {D : Gradient} {G : Group} {U : Sides}

def Directions.lift (h : Directions q D G U) (r : Bool)
    (s t : Fin 2) : Lift q r (toQuotes G s t) :=
  ⟨(h.left s t).outlook r,(h.right s t).outlook r,rfl,rfl,rfl,rfl,rfl⟩

def assess (r : Bool) (i : Fin 2) (f : Fin 2 → ℕ) :=
  if r then f i else Fixed.crop 2 (f 0+f 1)

theorem assess_le (f : Fin 2 → ℕ) :
    umean (Fin 2) (fun s => Fixed.val one (f s)) ≤ Fixed.val one (Fixed.crop 2 (f 0+f 1)) := by
  refine le_trans ?_ (Fixed.rounded (k := 2) (by decide) _ _)
  simp only [umean,Fin.sum_univ_two,Fintype.card_fin,Fixed.val,Nat.cast_ofNat,Nat.cast_add,
    Nat.cast_mul]
  exact le_of_eq (by ring)

theorem far_bound (r : Bool) (i j : Fin 2) (f g : Fin 2 → ℕ) :
    (inspect r i j).eval (fun s t => Fixed.val one (f s) * Fixed.val one (g t)) ≤
      Fixed.val one (assess r i f) * Fixed.val one (assess r j g) := by
  cases r
  · change umean (Fin 2 × Fin 2) (fun p =>
      Fixed.val one (f p.1) * Fixed.val one (g p.2)) ≤ _
    rw [umean_prod]
    simp only [umean_mul_left,umean_mul_right]
    exact mul_le_mul (assess_le f) (assess_le g)
      (umean_nonneg fun _ => Fixed.nn _ _) (Fixed.nn _ _)
  exact le_rfl

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify each separated-group row from two individual integer recurrences.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
open Live (Pop)

variable {q : ℕ} {D : Gradient} {G : Group} {U : Sides}

def distantRow (q : ℕ) (r : Bool) (D : Gradient) (A : Fin 2 → Rates)
    (i : Fin 2) : Rate := fun k z c =>
  assess r i fun s => scalar r D (A s) s k.first k.size z c (q-k.size-z-c)

def FarRule (q : ℕ) (r : Bool) (D : Gradient) (A : Fin 2 → Rates)
    (i : Fin 2) (f : Rate) :=
  ∀ k z c, allowed q r k z c → distantRow q r D A i k z c ≤ f k z c

theorem FarRule.bound {r : Bool} {A : Fin 2 → Rates} {i : Fin 2} {f : Rate}
    (h : FarRule q r D A i f) (p : Pop) (x : ℕ) (v : valid q p x) :
    Fixed.val one (assess r i (fun s => scalar r D (A s) s (keep r x) (p 0) (p 1) (p 2) (p 3)))
    ≤ fullPrice (!r) p x (price one f) := by
  have E := h _ _ _ (permitted r v)
  have L := v.1
  simp only [distantRow,input,show q-p 0-p 1-p 2 = p 3 by omega] at E
  rw [fullPrice,keep_flip]
  exact Fixed.mono _ E

theorem Directions.check {r : Bool} {i j : Fin 2} {O : Menu}
    (h : Directions q D G U) (l : FarRule q r D U.left i O.left.far)
    (k : FarRule q r D U.right j O.right.far) (p u : Pop) (x y : ℕ)
    (hp : valid q p x) (hu : valid q u y) :
    distantCheck q r (toQuotes G) (inspect r i j) p u x y
      (farPrice (!r) O.offer x y p u) := by
  let f := fun s => scalar r D (U.left s) s (keep r x) (p 0) (p 1) (p 2) (p 3)
  let g := fun t => scalar r D (U.right t) t (keep r y) (u 0) (u 1) (u 2) (u 3)
  refine ⟨h.lift r,fun s => Fixed.val one (f s),fun t => Fixed.val one (g t),?_,?_⟩
  · exact fun s t => ⟨(h.left s t).margin _ _ _ _ hp.2,(h.right s t).margin _ _ _ _ hu.2⟩
  exact (far_bound _ _ _ f g).trans (mul_le_mul (l.bound _ _ hp) (k.bound _ _ hu)
    (Fixed.nn _ _) (Fixed.nn _ _))

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify a two-half layer using only integer row conditions and monotone forecasts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

structure Rules (q : ℕ) (r : Bool) (B : Ranked.Library r) (G : Group)
    (i j : Fin 2) (O L J : Menu) : Prop where
  same : SameRules q r B G i j O
  group : GroupRules q r B G i j O L J
  near : NearRules q r G i j O L J
  far : ∃ D U, Directions q D G U ∧
    FarRule q r D U.left i O.left.far ∧ FarRule q r D U.right j O.right.far

theorem Rules.checked {q : ℕ} {r : Bool} {B : Ranked.Library r} {G : Group}
    {i j : Fin 2} {O L J : Menu} (h : Rules q r B G i j O L J) :
    Conditions q r (toQuotes G) (inspect r i j) O.offer L.offer J.offer := by
  obtain ⟨_,_,u,l,k⟩ := h.far
  exact ⟨h.same.full,h.group.check,h.near.check,u.check l k⟩

def Smooth (M : Menu) :=
  rising (price one M.left.far) ∧ rising (price one M.right.far)

structure Round (q : ℕ) (B : (r : Bool) → Ranked.Library r)
    (A : Menu) (T : Group) (Z : Menu) : Prop where
  good : Smooth A
  odd : ∀ i j, Smooth (T i j)
  checked : ∀ i j, Rules q true (B true) (fun _ _ => A) i j (T i j) (T i i) (T j j)
  next : Rules q false (B false) T 0 0 Z Z Z

theorem Round.layer {q : ℕ} {B : (r : Bool) → Ranked.Library r}
    {A : Menu} {T : Group} {Z : Menu} (h : Round q B A T Z) :
    Layer q A.offer (toQuotes T) Z.offer where
  good := A.proper h.good.1 h.good.2
  odd i j := (T i j).proper (h.odd i j).1 (h.odd i j).2
  checked i j := (h.checked i j).checked
  next := h.next.checked

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
