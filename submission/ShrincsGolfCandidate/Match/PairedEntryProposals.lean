import ShrincsGolfCandidate.Match.PairedEntryTheory
import ShrincsGolfCandidate.Match.PairedCard
import ShrincsGolfCandidate.Match.PairedGrossInvoice
import ShrincsGolfCandidate.Match.PairedFlight
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Upper envelopes for second-stage disjoint continuations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 720000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Invoice.Fast (Card Sheet)
variable {q U : ℕ} {a b : Marks q}

def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | m+1 => max (peak f m) (f (m+1))

theorem le_peak (f : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : f n ≤ peak f m := by
  induction m with
  | zero => rw [show n=0 by omega,peak]
  | succ m ih =>
    rw [peak]
    by_cases H : n = m+1
    · rw [H]; exact le_max_right _ _
    exact le_max_of_le_left (ih (by omega))

def farPrice (q : ℕ) (Z : Sheet) (x i j : ℕ) :=
  (Card.main q Z).left.far ⟨x,0⟩ i j

def closePrice (q : ℕ) (Z : Sheet) (x i j : ℕ) :=
  peak (fun m => (Card.main q Z).left.close m ⟨x,0⟩ i j) j

def farRate (q : ℕ) (Z : Sheet) : Rate :=
  fun x i j => Fixed.val Fixed.one (farPrice q Z x i j)

def closeRate (q : ℕ) (Z : Sheet) : Rate :=
  fun x i j => Fixed.val Fixed.one (closePrice q Z x i j)

theorem positive_far (q : ℕ) (Z : Sheet) : positive (farRate q Z) :=
  fun _ _ _ => Fixed.nn _ _

theorem positive_close (q : ℕ) (Z : Sheet) : positive (closeRate q Z) :=
  fun _ _ _ => Fixed.nn _ _

theorem mono_far {Z : Sheet} (P : Proper (Card.main q Z).offer) : monotone (farRate q Z) :=
  fun x => P.lm ⟨x,0⟩

theorem far_cover (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (s t : Bool) : separate true U s t q 3 (farRate q Z) (farRate q Z) :=
  fun a b h => (H s t).far (fun _ => 0) a b h

theorem partner_size (h : relation 2 a b) : total (active b) ≤ Live.population a 2 := by
  rw [population_of]
  apply total_mono
  intro i e
  specialize h i
  unfold active at e
  unfold aligned at h
  omega

theorem close_cover (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (s t : Bool) : separate true U s t q 2 (closeRate q Z) (closeRate q Z) := by
  have E {a b : Marks q} (h : relation 2 a b) :
      owns (Card.main q Z).offer.left.close true (fun _ => 0) a b ≤ read (closeRate q Z) a :=
    Fixed.mono _ (le_peak (fun m => (Card.main q Z).left.close m
      ⟨Live.population a 0,0⟩ (Live.population a 1) (Live.population a 2)) (partner_size h))
  intro a b h
  exact ((H s t).near (fun _ => 0) a b h).trans (mul_le_mul (E h) (E (flip h))
    (Fixed.nn _ _) (Fixed.nn _ _))

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Read both conditional moments from the verified rank tables.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Live.High
open Live.High.Local (prob rate cutoff)
variable {x y k i j : ℕ}

def rankDen := 2^176

def rankGrid (U : ℕ) (s r : Bool) (k x b i j : ℕ) :=
  let T := if r then Cache.grid U k s else Cache.chooseRow k Cache.start1 Cache.start2
  Cache.cell (turnNo r) (x+b) (Cache.entry T (x+b) x) i j

set_option maxRecDepth 30000 in
open Live.High.Local in
theorem rate_same {V : ℕ} {u : Fin 15} (h : u.val = 0 ∨ (U ≠ 16 ∧ V ≠ 16)) :
    Local.rate U s u x y k i j = Local.rate V t u x y k i j := by
  have hc : Live.Head.cap U s u = Live.Head.cap V t u := by
    funext j
    rcases h with e|⟨a,b⟩
    · simp only [Live.Head.cap,CDF.size,e,if_true]
    · simp only [Live.Head.cap,CDF.size,a,b,if_false]
  have hg : CDF.grid U s u = CDF.grid V t u := by
    rcases h with e|⟨a,b⟩
    · simp only [CDF.grid,e,if_true]
    · simp only [CDF.grid,a,b,if_false]
  have he : headNum U s u x y k = headNum V t u x y k := by
    simp only [headNum,totalSum,faceSum,terms,di,prefixPrice,valueN,fastRead,hc,hg]
  simp only [Local.rate,he]

theorem rankGrid_eq (U : ℕ) (s r : Bool) (hk : k=1 ∨ k=2)
    (e : x+y ≤ cutoff (turnNo r)) (h : i+j ≤ x+y) :
    Local.rate U s (turnNo r) x y k i j = rankGrid U s r k x y i j := by
  have hi : i ≤ x+y := by omega
  have hj : j < (if (turnNo r).val < 2 then x+y+1-i else 1) := by
    rw [if_pos (by cases r <;> decide)]
    omega
  cases r
  · have H : Cache.matchesRow (Cache.chooseRow k Cache.start1 Cache.start2) 64 k false 0 = true := by
      rcases hk with rfl|rfl
      exacts [Cache.start1_ok,Cache.start2_ok]
    rw [rate_same (V:=64) (t:=false) (Or.inl rfl)]
    exact Cache.rate_eq H e hi hj
  have H : Cache.matchesRow (Cache.grid U k s) (if U = 16 then 16 else 64) k
      (if U = 16 then s else false) 1 = true := by
    by_cases h : U = 16
    · simp only [Cache.grid,h,if_true]
      cases s <;> rcases hk with rfl|rfl
      exacts [Cache.raw1_ok,Cache.raw2_ok,Cache.syn1_ok,Cache.syn2_ok]
    · simp only [Cache.grid,h,if_false]
      rcases hk with rfl|rfl
      exacts [Cache.broad1_ok,Cache.broad2_ok]
  by_cases hu : U = 16
  · subst U
    simp only [if_true] at H
    exact Cache.rate_eq H e hi hj
  simp only [if_neg hu] at H
  rw [rate_same (V:=64) (t:=false) (Or.inr ⟨hu,by decide⟩)]
  exact Cache.rate_eq H e hi hj

theorem rankGrid_ok (U : ℕ) (s r : Bool) (hk : k=1 ∨ k=2)
    (e : x+y ≤ cutoff (turnNo r)) (h : i+j ≤ x+y) :
    prob U s (turnNo r) x y k i j ≤ Fixed.val rankDen (rankGrid U s r k x y i j) := by
  rw [← rankGrid_eq U s r hk e h,Fixed.val,rankDen,Nat.cast_pow,Nat.cast_ofNat]
  exact Local.rate_ok (by cases r <;> decide) hk e (by omega)


end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Compute the owner-free occupancy distribution beyond the cached ranks.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


def pairNum (c d n j : ℕ) :=
  Pair54.Flow.choose n j * c^j * d^(n-j)

def looseNum (c d n i j : ℕ) :=
  Pair54.Flow.choose n i * pairNum c d (n-i) j

theorem pair_succ (c d n j : ℕ) :
    pairNum c d (n+1) j =
      d * pairNum c d n j + c * (if 0 < j then pairNum c d n (j-1) else 0) := by
  simp only [pairNum,Live.Radix.choose_eq]
  cases j with
  | zero => simp [pow_succ,mul_comm]
  | succ j =>
    rw [Nat.choose_succ_succ,if_pos (by omega),Nat.succ_sub_one,
      Nat.add_sub_add_right,pow_succ c]
    by_cases h : j < n
    · rw [show n-j=n-(j+1)+1 by omega,pow_succ d]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < j+1)]
      ring

theorem loose_succ (c d n i j : ℕ) :
    looseNum c d (n+1) i j =
      (if 0 < i then looseNum c d n (i-1) j else 0) +
      c * (if 0 < j then looseNum c d n i (j-1) else 0) + d * looseNum c d n i j := by
  simp only [looseNum,Live.Radix.choose_eq]
  cases i with
  | zero =>
    simp only [Nat.choose_zero_right,Nat.sub_zero,lt_self_iff_false,if_false,one_mul,zero_add]
    rw [pair_succ,add_comm]
  | succ i =>
    rw [Nat.choose_succ_succ,if_pos (by omega),Nat.succ_sub_one,Nat.add_sub_add_right]
    by_cases h : i < n
    · rw [show n-i=n-(i+1)+1 by omega,pair_succ]
      split <;> ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < i+1)]
      split <;> ring


end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Translate the count recurrence to a partially populated row.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


def shiftedNum (c d n i j x y : ℕ) :=
  if x ≤ i ∧ y ≤ j then looseNum c d n (i-x) (j-y) else 0

theorem shift_step (c d n i j x y : ℕ) :
    shiftedNum c d (n+1) i j x y =
      shiftedNum c d n i j (x+1) y + c * shiftedNum c d n i j x (y+1)
        + d * shiftedNum c d n i j x y := by
  by_cases hx : x ≤ i
  · by_cases hy : y ≤ j
    · simp only [shiftedNum,hx,hy,and_true,true_and,if_true,loose_succ,
        Nat.sub_sub,show (0 < i-x) ↔ (x+1 ≤ i) by omega,
        show (0 < j-y) ↔ (y+1 ≤ j) by omega]
    · simp [shiftedNum,hy,show ¬y+1 ≤ j by omega]
  · simp [shiftedNum,hx,show ¬x+1 ≤ i by omega]

theorem shift_zero (c d i j x y : ℕ) :
    shiftedNum c d 0 i j x y = if x = i ∧ y = j then 1 else 0 := by
  unfold shiftedNum
  split
  next h =>
    simp only [looseNum,pairNum,Live.Radix.choose_eq]
    by_cases hx : x = i
    · subst x
      by_cases hy : y = j
      · subst y; simp
      simp [hy,Nat.choose_eq_zero_of_lt (by omega : 0 < j-y)]
    · simp [hx,Nat.choose_eq_zero_of_lt (by omega : 0 < i-x)]
  next h => rw [if_neg (by omega)]


end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Compute the free draw of a cell by its three class multiplicities.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Live.High
open Live (addClass)
def unitCell (i j : ℕ) (p : Pop) : ℚ := if p 0 = i ∧ p 2 = j then 1 else 0

def twos (r : Bool) : ℕ := if r then 1 else 3
def threes (r : Bool) : ℕ := if r then 14 else 12

theorem uniform_draw (r : Bool) (n i j : ℕ) (p : Pop) :
    (Live.High.free (turnNo r))^[n] (unitCell i j) p =
      (shiftedNum (twos r) (threes r) n i j (p 0) (p 2) : ℚ) / 16^n := by
  induction n generalizing p with
  | zero => simp [unitCell,shift_zero]
  | succ n ih =>
    have H : Live.High.hits (turnNo r) = ![1,0,twos r,threes r] := by
      cases r <;> rfl
    have L : (2:ℚ) ^ roundL (turnNo r).val = 16 := by cases r <;> decide
    rw [Function.iterate_succ_apply', Live.High.free, L,Fin.sum_univ_four,H,shift_step]
    simp only [ih,Nat.cast_add,Nat.cast_mul]
    simp [addClass,add_comm 1,pow_succ]
    ring


end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Bound a weighted rank cell by the corresponding free draw.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Live.High
open Live.High.Local (prob rate cutoff)
variable {x y k i j : ℕ}
open Live (propagate)
open Live.High.Local (child)

theorem one_cell (U : ℕ) (s r : Bool) (x y k i j : ℕ) (h : i+j ≤ x+y) :
    Live.High.step U s k (turnNo r) ![x,y,0,0] (unitCell i j) =
      prob U s (turnNo r) x y k i j := by
  rw [Local.step_sum (r:=turnNo r) (by cases r <;> decide)]
  change (∑ a ∈ range (x+y+1), ∑ b ∈ range (x+y+1-a),
    prob U s (turnNo r) x y k a b * unitCell i j (Local.child (x+y) a b)) = _
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp [unitCell,Local.child]
    · intro b _ hb
      simp [unitCell,Local.child,hb]
  intro a _ ha
  exact sum_eq_zero fun b _ => by simp [unitCell,Local.child,ha]

theorem rankFree_ok (U : ℕ) (s r : Bool) (x y k i j : ℕ) (h : i+j ≤ x+y) :
    prob U s (turnNo r) x y k i j ≤
      (looseNum (twos r) (threes r) (x+y) i j : ℚ) / 16^(x+y) := by
  rw [← one_cell _ _ _ _ _ _ _ _ h]
  have F : ∀ p, 0 ≤ unitCell i j p := by intro p; unfold unitCell; split <;> simp
  refine (free_step U s k (r:=turnNo r) (by cases r <;> decide) ![x,y,0,0] F).trans_eq ?_
  change (Live.High.free (turnNo r))^[x+y] (unitCell i j) 0 = _
  simp [uniform_draw,shiftedNum]


end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Combine the rank cache with rounded multinomial bounds on larger populations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Live.High
open Live.High.Local (prob rate cutoff)
variable {x y k i j : ℕ}

def rankCost (U : ℕ) (s r : Bool) (k x b i j : ℕ) :=
  if x+b ≤ cutoff (turnNo r) then rankGrid U s r k x b i j
  else if x+i = 0 then 0
  else Fixed.crop (16^(x+b)) (rankDen * looseNum (twos r) (threes r) (x+b) i j)

theorem rankCost_ok (U : ℕ) (s r : Bool) {k x b i j : ℕ} (hk : k=1 ∨ k=2)
    (h : i+j ≤ x+b) :
    prob U s (turnNo r) x b k i j ≤ Fixed.val rankDen (rankCost U s r k x b i j) := by
  rw [rankCost]
  split
  next e => exact rankGrid_ok U s r hk e h
  split
  next z =>
    rw [show i=0 by omega,show x=0 by omega,Local.dead (by cases r <;> decide) (by omega),Fixed.zero]
  refine (rankFree_ok U s r x b k i j h).trans ?_
  refine le_trans (le_of_eq ?_) (Fixed.rounded (k:=16^(x+b)) (by positivity) rankDen _)
  rw [mul_comm _ rankDen,Fixed.reduce (show 0 < rankDen by decide)]
  simp [Fixed.val]

theorem rankProb_nn (U : ℕ) (s r : Bool) (k x b i j : ℕ) :
    0 ≤ prob U s (turnNo r) x b k i j := by
  obtain ⟨κ,e⟩ := Live.Axis.state_exists x b
  have E := Live.rankLaw_eq U s (r:=turnNo r) (by cases r <;> decide)
    κ (Live.origin (turnNo r)) (Local.mass k i j)
  rw [e] at E
  refine le_trans ?_ E.le
  refine umean_nonneg fun v => ?_
  rw [Local.mass]
  split
  · exact pow_nonneg (Live.portion_bounds U s κ _).1 _
  · exact le_rfl


end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Isolate the common passive visitors when the two active sets are disjoint.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
def shared (a b : Marks q) (i : Fin q) := low a i ∧ low b i

theorem shared_swap (a b : Marks q) : shared a b = shared b a :=
  funext fun _ => propext and_comm

theorem outside_eq (h : relation 2 a b) : outside a = outside b := by
  funext i
  specialize h i
  unfold aligned at h
  apply propext
  unfold outside
  omega

theorem common_out (a b : Marks q) (i) (p : shared a b i) : ¬outside a i :=
  Opening.disjoint a i p.1

theorem active_peer (h : relation 2 a b) (i) : low a i ↔ active b i ∨ shared a b i := by
  specialize h i
  unfold aligned at h
  unfold active shared low
  omega

theorem active_only (a b : Marks q) (i) (e : active b i) : ¬shared a b i := by
  unfold active at e
  unfold shared low
  omega

theorem common_size (h : relation 2 a b) :
    total (shared a b) = population a 2 - population b 0 - population b 1 := by
  have E : population a 2 = total (active b) + total (shared a b) := by
    rw [population_of,← total_split _ _ (active_only a b)]
    exact total_congr (active_peer h)
  rw [E,active_size]
  omega

theorem shared_hit (h : relation 2 a b) (x : Spot) (v w z : Row q) :
    hits (low a) x (deal a b v w z) =
      hits (active b) x w + hits (shared a b) x z := by
  unfold hits
  rw [← total_split _ _ (fun i A B => active_only a b i A.1 B.1)]
  refine total_congr fun i => ?_
  rw [active_peer h i]
  by_cases e : active b i
  · have E : deal a b v w z i = w i := by
      rw [swap_deal h (by decide),deal,chooseAt,if_pos e]
    simp [E,e,active_only a b i e]
  by_cases g : shared a b i
  · have r : residual a b i := by unfold shared low at g; unfold residual; omega
    simp [deal_residual v w z i r,e,g]
  simp [e,g]


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Read the contributions of the other active set at the two lower residues.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
def partner (y : Spot) := slide 8 y

theorem side_as (P : Fin q → Prop) (x : Spot) (v : Row q) :
    Opening.side true P x v = hits P (partner x) v := by
  have E : ∀ x z : Spot, (near true x z ∧ z ≠ x) ↔ z = partner x := by
    unfold near
    decide +kernel
  exact total_congr fun i => and_congr Iff.rfl (E x (v i).1)

theorem shared_side (h : relation 2 a b) (x : Spot) (v w z : Row q) :
    Opening.side true (low a) x (deal a b v w z) =
      Opening.side true (active b) x w + Opening.side true (shared a b) x z := by
  simp only [side_as,shared_hit h]

theorem outside_deal (h : relation 2 a b) (x : Spot) (v w z : Row q) :
    lowHits true (outside a) x (deal a b v w z) = lowHits true (outside a) x z := by
  refine total_congr fun i => and_congr_right fun e => ?_
  have e' := e
  rw [outside_eq h] at e'
  have r : residual a b i := by unfold outside at e e'; unfold residual; omega
  rw [deal_residual v w z i r]

theorem left_counts (h : relation 2 a b) (x : Spot) (v w z : Row q) :
    let m := next true a x (deal a b v w z)
    population m 0 = hits (active a) x v ∧
    population m 1 = hits (active b) x w + hits (shared a b) x z ∧
    population m 2 = Opening.side true (active a) x v +
      (Opening.side true (active b) x w + Opening.side true (shared a b) x z + lowHits true (outside a) x z) := by
  dsimp only
  rw [hit0,hit1,hit2,shared_hit h,shared_side h,outside_deal h]
  simp only [deal,pick_hits _ _ _ _ _ (fun _ => id),pick_side _ _ _ _ _ _ (fun _ => id),
    true_and]

def update (f : Rate) (i j k l : ℕ) : Area := fun x y => f i (k+x) (j+l+y)

theorem value (h : relation 2 a b) (x : Spot) (v w z : Row q) (f : Rate) :
    read f (next true a x (deal a b v w z)) =
      buffer true (shared a b) (outside a) x
        (update f (hits (active a) x v) (Opening.side true (active a) x v)
          (hits (active b) x w) (Opening.side true (active b) x w)) z := by
  obtain ⟨A,B,C⟩ := left_counts h x v w z
  rw [Opening.read,A,B,C]
  simp only [buffer,update,add_assoc]


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Fix the contributing active labels before averaging the passive ones.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
def net (U : ℕ) (s t : Bool) (a b : Marks q) (v w : Row q) (y : Spot) :=
  umean (Row q) fun z =>
    let u := deal a b v (translate y q w) z
    charge true U s t (next true a 0 u) (next true b y u) False

theorem grant_deal (h : relation 2 a b) (s t : Bool) (y : Spot) :
    grant true U s t a b False y =
      umean (Row q) fun v => umean (Row q) fun w =>
        Opening.ticket true U s a 0 v * Opening.ticket true U t b 0 w * net U s t a b v w y := by
  rw [grant_eq,deal_mean a b]
  refine umean_congr fun v => ?_
  conv_lhs => rw [← umean_equiv (translate y q)]
  refine umean_congr fun w => ?_
  rw [net,← umean_mul_left]
  refine umean_congr fun z => ?_
  rw [left_deal (ticket_uses _ _ _ a 0),
    right_deal h (by decide) (ticket_uses _ _ _ b y),ticket_move,
    show (False ∧ y = 0) = False by simp]

theorem whole (h : relation 2 a b) (s t : Bool) :
    leaves U s t a b False =
      umean (Row q) fun v => umean (Row q) fun w =>
        Opening.ticket true U s a 0 v * Opening.ticket true U t b 0 w * ∑ y, net U s t a b v w y := by
  change prior true U s t a b False = _
  rw [prior_eq]
  simp only [grant_deal h,mul_sum,umean_sum]

theorem side_other (y : Spot) (w : Row q) :
    Opening.side true (active b) 0 (translate y q w) = Opening.side true (active b) y w := by
  simpa only [swap_zero] using swap_side true (active b) y y w

def mean_pair (f : Rate) (a b : Marks q) (v w : Row q) (y : Spot) :=
  update f (inner a v) (extra true a v) (hits (active b) y w) (Opening.side true (active b) y w)

theorem exposed (h : relation 2 a b) (v w z : Row q) (y : Spot) (f g : Rate) :
    let u := deal a b v (translate y q w) z
    Opening.read f (next true a 0 u) = buffer true (shared a b) (outside a) 0
      (mean_pair f a b v w y) z ∧
    Opening.read g (next true b y u) = buffer true (shared a b) (outside a) y
      (mean_pair g b a w v y) z := by
  dsimp only
  constructor
  · rw [value h,hits_opposite,side_other]
    rfl
  · rw [swap_deal h (by decide),value (flip h),hits_self,side_self,shared_swap,outside_eq (flip h)]
    rfl


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply the two separate prices to different second leaves.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Invoice.Fast (Card)

theorem spread (h : relation 2 a b) {y : Spot} (p : y ≠ 0)
    {f : Rate} (E : Opening.separate true U s t q (Opening.meets true y) f f)
    (v w : Row q) :
    net U s t a b v w y ≤ umean (Row q) fun z =>
      buffer true (shared a b) (outside a) 0 (mean_pair f a b v w y) z *
      buffer true (shared a b) (outside a) y (mean_pair f b a w v y) z := by
  refine umean_mono fun z => ?_
  obtain ⟨A,B⟩ := exposed h v w z y f f
  rw [← A,← B]
  exact E _ _ (Opening.after h p true _)

theorem update_inc {f : Rate} (g : monotone f) (i j k l : ℕ) :
    increasing (update f i j k l) := by
  intro x y u v hx hy
  exact g i _ _ _ _ (Nat.add_le_add_left hx _) (Nat.add_le_add_left hy _)

def response (f : Rate) (c d x j : ℕ) : Area :=
  fun i k => gathered true c d (update f x j i k)

def opposed (f : Rate) (c d : ℕ) (a b : Marks q) (v w : Row q) (y : Spot) :=
  response f c d (inner a v) (extra true a v)
    (hits (active b) y w) (Opening.side true (active b) y w)

theorem net_far (h : relation 2 a b) {y : Spot} (p : y ∈ zone true false)
    {f : Rate} (E : Opening.separate true U s t q 3 f f) (g : monotone f)
    (v w : Row q) :
    let c := total (shared a b)
    let d := total (outside a)
    net U s t a b v w y ≤ opposed f c d a b v w y * opposed f c d b a w v y := by
  have K : ¬toward true y := (zone_member true false y).mp p
  have Q : y ≠ 0 := by intro e; apply K; rw [e]; rfl
  refine (spread (f:=f) h Q (by rw [Opening.meets,if_neg K]; exact E) v w).trans ?_
  exact Opening.apart ((zone_high true y).mp p) (common_out a b) (common_out a b)
    (update_inc g _ _ _ _) (update_inc g _ _ _ _)

def second (f : Rate) (c d x j y l : ℕ) :=
  gathered true c d (fun i k => update f x j l y i k ^ 2)

theorem eighth (f : Rate) (a b : Marks q) (v w : Row q) :
    mean_pair f a b v w 8 =
      update f (inner a v) (extra true a v) (extra true b w) (inner b w) := by
  simp only [mean_pair,Opening.inner,extra,side_zero,side_eight]

theorem net_eight (h : relation 2 a b) {f : Rate} (E : Opening.separate true U s t q 2 f f)
    (v w : Row q) {u z : ℚ} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (A : second f (total (shared a b)) (total (outside a))
      (inner a v) (extra true a v) (inner b w) (extra true b w) ≤ u^2)
    (B : second f (total (shared a b)) (total (outside a))
      (inner b w) (extra true b w) (inner a v) (extra true a v) ≤ z^2) :
    net U s t a b v w 8 ≤ u*z := by
  refine (spread (f:=f) h (by decide : (8:Spot) ≠ 0)
    (by rw [Opening.meets,if_pos (show toward true 8 from rfl)]; exact E) v w).trans ?_
  simp only [eighth]
  exact Opening.beside (common_out a b) (common_out a b) hu hz A B


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Partition the fourteen remaining leaves into seven two-leaf groups.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
def baseSet : Finset Spot := {1,2,3,4,5,6,7}

theorem partition :
    zone true false = baseSet ∪ baseSet.image partner := by
  ext x
  rw [zone_high]
  revert x
  unfold near
  decide +kernel

theorem disjoint_pair : _root_.Disjoint baseSet (baseSet.image partner) := by
  rw [disjoint_left]
  decide +kernel

theorem partner_partner (y : Spot) : partner (partner y) = y := by
  revert y
  decide +kernel

theorem group_sum {A : Type} [AddCommMonoid A] (f : Spot → A) :
    ∑ y ∈ zone true false, f y = ∑ y ∈ baseSet, (f y + f (partner y)) := by
  rw [partition,sum_union disjoint_pair,sum_add_distrib,sum_image]
  exact (Function.LeftInverse.injective partner_partner).injOn

def pairedHits (P : Fin q → Prop) (v : Row q) (y : Spot) :=
  hits P y v + hits P (partner y) v

theorem paired_total (a : Marks q) (v : Row q) :
    ∑ y ∈ baseSet, pairedHits (active a) v y =
      population a 0 + population a 1 - inner a v - extra true a v := by
  have E := hits_zone true false (active a) v
  rw [group_sum,active_size] at E
  exact E


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Bound the quadratic charge of each two-leaf group at fixed total occupancy.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
abbrev Amount := ℕ → ℕ → ℕ

def best (g : Amount) (n : ℕ) :=
  peak (fun k => g k (n-k)^2 + g (n-k) k ^2) (n/2)

def envelope (g : Amount) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | r+1 => fun n =>
    peak (fun i => best g i + envelope g r (n-i)) n

theorem reach (g : Amount) (i j : ℕ) :
    g i j ^ 2 + g j i ^ 2 ≤ best g (i+j) := by
  unfold best
  by_cases h : i ≤ j
  · have K := le_peak (fun k => g k (i+j-k)^2 + g (i+j-k) k ^2)
      (by omega : i ≤ (i+j)/2)
    rwa [Nat.add_sub_cancel_left] at K
  · have K := le_peak (fun k => g k (i+j-k)^2 + g (i+j-k) k ^2)
      (by omega : j ≤ (i+j)/2)
    rwa [Nat.add_sub_cancel,add_comm (g j i ^ 2)] at K

theorem envelope_ok (g : Amount) (m : Spot → ℕ) (S : Finset Spot) :
    ∑ y ∈ S, best g (m y) ≤ envelope g S.card (∑ y ∈ S, m y) := by
  induction S using Finset.induction_on with
  | empty => simp [envelope]
  | @insert y S hy ih =>
    rw [sum_insert hy,card_insert_of_notMem hy,sum_insert hy,envelope]
    refine le_trans (Nat.add_le_add_left ih _) ?_
    have K := le_peak (fun i => best g i + envelope g S.card (m y+(∑ z ∈ S, m z)-i))
      (show m y ≤ m y+(∑ z ∈ S, m z) by omega)
    rwa [Nat.add_sub_cancel_left] at K


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply a squared bound on each pair of lower residues.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
def remaining (a : Marks q) (v : Row q) :=
  population a 0 + population a 1 - inner a v - extra true a v

theorem charges (a : Marks q) (v : Row q) (g : Amount) :
    ∑ y ∈ zone true false, g (hits (active a) y v) (Opening.side true (active a) y v) ^ 2 ≤
      envelope g 7 (remaining a v) := by
  rw [group_sum,remaining,← paired_total,← show baseSet.card = 7 by decide]
  refine le_trans (sum_le_sum fun y _ => ?_) (envelope_ok g (pairedHits (active a) v) baseSet)
  simp only [side_as,partner_partner,pairedHits]
  exact reach g _ _

theorem hit_room (a : Marks q) (v : Row q) {y : Spot} (p : y ∈ zone true false) :
    hits (active a) y v + Opening.side true (active a) y v ≤ remaining a v := by
  rw [side_as,remaining,← paired_total]
  have E : y ∈ baseSet ∨ partner y ∈ baseSet := by
    rw [partition] at p
    rcases mem_union.mp p with h|h
    · exact .inl h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rw [partner_partner]
    exact .inr hz
  have K : ∀ z ∈ baseSet, pairedHits (active a) v z ≤ ∑ t ∈ baseSet, pairedHits (active a) v t :=
    fun z hz => single_le_sum (f:=pairedHits (active a) v) (fun _ _ => Nat.zero_le _) hz
  rcases E with h|h
  · exact K y h
  · simpa only [pairedHits,partner_partner,add_comm] using K _ h

theorem squared_cost (a : Marks q) (v : Row q) {f : Area} (g : Amount)
    (H : ∀ i j, i+j ≤ remaining a v → 0 ≤ f i j ∧ f i j ≤ Fixed.val Fixed.one (g i j)) :
    ∑ y ∈ zone true false, f (hits (active a) y v) (Opening.side true (active a) y v) ^ 2 ≤
      Fixed.val Fixed.two (envelope g 7 (remaining a v)) := by
  refine le_trans ?_ (Fixed.mono _ (charges a v g))
  have E (S : Finset Spot) (p : Spot → ℕ) :
      Fixed.val Fixed.two (∑ y ∈ S, p y) = ∑ y ∈ S, Fixed.val Fixed.two (p y) := by
    simp only [Fixed.val,Nat.cast_sum,Finset.sum_div]
  rw [E]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨h,l⟩ := H _ _ (hit_room a v hy)
  rw [sq,sq,← Fixed.double]
  exact mul_self_le_mul_self h l


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Combine the seven group prices by Cauchy after the common draws.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
def pays (f : Rate) (c d : ℕ) (g : Amount) (x j n : ℕ) :=
  ∀ i k, i+k ≤ n → 0 ≤ response f c d x j i k ∧
    response f c d x j i k ≤ Fixed.val Fixed.one (g i k)

def farCost (g r : Amount) (n m : ℕ) :=
  Fixed.root (envelope g 7 n * envelope r 7 m)

theorem all_far (h : relation 2 a b)
    {f : Rate} (E : Opening.separate true U s t q 3 f f) (M : monotone f)
    (v w : Row q) {g r : Amount}
    (A : pays f (total (shared a b)) (total (outside a)) g
      (inner a v) (extra true a v) (remaining b w))
    (B : pays f (total (shared a b)) (total (outside a)) r
      (inner b w) (extra true b w) (remaining a v)) :
    ∑ y ∈ zone true false, net U s t a b v w y ≤
      Fixed.val Fixed.two (farCost g r (remaining b w) (remaining a v)) := by
  let L := opposed f (total (shared a b)) (total (outside a)) a b v w
  let R := opposed f (total (shared a b)) (total (outside a)) b a w v
  refine le_trans (show _ ≤ ∑ y ∈ zone true false, L y * R y from
    sum_le_sum fun y p => net_far h p E M v w) (Fixed.root_price _ ?_)
  refine (Opening.sum_squares (zone true false) (fun y => L y ^ 2)
    (fun y => R y ^ 2) (fun y => L y * R y) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (fun _ _ => le_of_eq (mul_pow _ _ _))).trans ?_
  rw [← Fixed.mul]
  exact mul_le_mul (squared_cost b w g A) (squared_cost a v r B)
    (sum_nonneg fun _ _ => sq_nonneg _) (Fixed.nn _ _)


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Lift both passive draws to tables with a common denominator and arbitrary offsets.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Live.High
open Live (addClass average traffic)
open Function

def offset (i j : ℕ) (p : Pop) : Pop := ![p 0,i+p 1,j+p 2,p 3]
theorem offset_add (i j : ℕ) (p : Pop) (k : Fin 4) :
    offset i j (addClass p k) = addClass (offset i j p) k := by
  ext u
  fin_cases u <;> simp [offset,addClass,add_left_comm]

def shifted (d i j : ℕ) (V : Up.Table) (p : Pop) :=
  let u := offset i j p
  Fixed.val d (V (u 0) (u 1) (u 2))

theorem rolling (d i j : ℕ) (w : Pop) {m : ℕ} (hm : 0 < m)
    (V : Up.Table) (n : ℕ) {f : Pop → ℚ} (h : ∀ p, f p ≤ shifted d i j V p) (p : Pop) :
    (Live.average w m)^[n] f p ≤ shifted d i j (Up.draws w m V n) p := by
  induction n generalizing p with
  | zero => exact h _
  | succ n ih =>
    rw [iterate_succ_apply',Live.average,shifted,Up.draws_step]
    refine le_trans ?_ (Fixed.rounded hm _ _)
    refine le_trans (div_le_div_of_nonneg_right
      (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih (addClass p k))
        (Nat.cast_nonneg (w k))) (Nat.cast_nonneg m)) (le_of_eq ?_)
    simp only [shifted,offset_add,Fixed.val,Nat.cast_mul,Nat.cast_sum,← mul_div_assoc,
      ← Finset.sum_div,div_div,mul_comm (d:ℚ)]

def back (g : Amount) (h d i j : ℕ) :=
  Cache.outside 2 16 (Cache.low 1 16 (fun _ x y => g x y) h) d 0 i j

theorem back_ok (den h d i j : ℕ) {f : Area} (g : Amount)
    (H : ∀ x y, f x y ≤ Fixed.val den (g (i+x) (j+y))) :
    gathered true h d f ≤ Fixed.val den (back g h d i j) := by
  let V : Up.Table := fun _ x y => g x y
  have E : back g h d i j = Up.back 1 V h d 0 i j := by
    unfold back Up.back
    rw [← Cache.outside_eq (by decide : (1:Fin 15).val < 14),
        ← Cache.low_eq (by decide : (1:Fin 15).val < 14)]
    rfl
  rw [E,gathered,route,turnNo,cond_true,Up.avg_eq,Up.avg_eq,Up.back]
  have F : ∀ p : Pop, f (p 1) (p 2) ≤ shifted den i j V p := fun p => H _ _
  have K := rolling den i j (traffic 1 3) (by positivity : 0 < 2 ^ roundL 1) _ d
    (rolling den i j (traffic 1 2) (by positivity : 0 < 2 ^ roundL 1) V h F) 0
  simp only [shifted,offset,Pi.zero_apply,add_zero] at K
  exact K


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply the common group price when the second leaves coincide.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Invoice.Fast (Card)
def together (q : ℕ) (Z : Sheet) (x y z c : ℕ) :=
  (Card.main q Z).group ⟨x,0⟩ ⟨y,0⟩ z c

theorem same_group (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (h : relation 2 a b) (s t : Bool) (v w z : Row q) :
    let u := deal a b v w z
    let x := inner a v
    let y := inner b w
    let j := extra true a v
    let l := extra true b w
    charge true U s t (next true a 0 u) (next true b 0 u) False ≤
      buffer true (shared a b) (outside a) 0
        (fun i k => Fixed.val Fixed.two (together q Z x y i (j+l+k))) z := by
  dsimp only
  have E : relation 1 (next true a 0 (deal a b v w z)) (next true b 0 (deal a b v w z)) :=
    later h 1 0 0 (fun i => (deal a b v w z i).1.val)
  refine ((H s t).group (fun _ => 0) _ _ E).trans_eq ?_
  obtain ⟨A,B,C⟩ := left_counts h 0 v w z
  have D := (left_counts (flip h) 0 w v z).1
  rw [swap_deal (flip h) (by decide)] at D
  change Fixed.val Fixed.two (together q Z (population _ 0) (population _ 0)
    (population _ 1 - population _ 0) (population _ 2)) = _
  rw [A,B,C,D,Nat.add_sub_cancel_left]
  simp only [Opening.inner,extra,buffer,add_assoc]

def joined (q : ℕ) (Z : Sheet) (h d x j y l : ℕ) :=
  gathered true h d (fun i k => Fixed.val Fixed.two (together q Z x y i (j+l+k)))

theorem net_zero (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (h : relation 2 a b) (s t : Bool) (v w : Row q) :
    net U s t a b v w 0 ≤
      joined q Z (total (shared a b)) (total (outside a))
        (inner a v) (extra true a v) (inner b w) (extra true b w) := by
  have T : translate 0 q w = w := by
    funext i
    exact Prod.ext (Fin.ext (Nat.xor_zero _)) rfl
  rw [net,joined,← buffer_mean (common_out a b)]
  simp only [T]
  exact umean_mono (same_group Z H h s t v w)


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Supply three integer bounds for the common, adjacent and separated continuations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
def basePrice (q : ℕ) (Z : Sheet) (h d x y j l : ℕ) :=
  back (together q Z x y) h d 0 (j+l)

def nearby (q : ℕ) (Z : Sheet) (h d x j y l : ℕ) :=
  Fixed.root (back (fun i k => closePrice q Z x i k ^ 2) h d l (j+y))

def distant (q : ℕ) (Z : Sheet) (h d x j : ℕ) : Amount :=
  fun i k => back (Opening.farPrice q Z x) h d i (j+k)

theorem base_ok (q : ℕ) (Z : Sheet) (h d x y j l : ℕ) :
    joined q Z h d x j y l ≤ Fixed.val Fixed.two (basePrice q Z h d x y j l) := by
  refine back_ok _ _ _ _ _ _ (fun i k => ?_)
  rw [zero_add]

theorem nearby_ok (q : ℕ) (Z : Sheet) (h d x j y l : ℕ) :
    second (closeRate q Z) h d x j y l ≤
      Fixed.val Fixed.one (nearby q Z h d x j y l) ^ 2 := by
  unfold nearby
  rw [sq,Fixed.double]
  refine le_trans ?_ (Fixed.mono _ (Fixed.root_sq _))
  refine back_ok _ _ _ _ _ _ (fun a b => ?_)
  simp only [update,closeRate,sq,Fixed.double]
  exact le_rfl

theorem gathered_nn (h d : ℕ) {f : Area} (g : ∀ i j, 0 ≤ f i j) :
    0 ≤ gathered true h d f := by
  rw [gathered,route]
  exact Live.High.transfer_nn _ _ _ (Live.High.transfer_nn _ _ _ (fun _ => g _ _)) _

theorem distant_ok (q : ℕ) (Z : Sheet) (h d x j n : ℕ) :
    pays (farRate q Z) h d (distant q Z h d x j) x j n := by
  intro i k _
  refine ⟨gathered_nn _ _ (fun _ _ => Fixed.nn _ _),?_⟩
  exact back_ok _ _ _ _ _ _ fun _ _ => le_rfl


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Price the conditional sum over all sixteen possible second leaves.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Invoice.Fast (Card)

structure Tables where
  same : ℕ → ℕ → ℕ → ℕ
  close : ℕ → ℕ → ℕ → ℕ
  outer : ℕ → ℕ → ℕ → ℕ

def direct (q : ℕ) (Z : Sheet) (h d : ℕ) : Tables :=
  ⟨fun x y k => back (together q Z x y) h d 0 k,
   fun x l k => Fixed.root (back (fun i a => closePrice q Z x i a ^ 2) h d l k),
   fun x j n => envelope (distant q Z h d x j) 7 n⟩

def Tables.cost (T : Tables) (m n x j y l : ℕ) :=
  T.same x y (j+l) + (T.close x l (j+y) * T.close y j (l+x) +
    Fixed.root (T.outer x j (n-y-l) * T.outer y l (m-x-j)))

theorem total_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (h : relation 2 a b) (s t : Bool) (v w : Row q) :
    let T := direct q Z (total (shared a b)) (total (outside a))
    ∑ y, net U s t a b v w y ≤ Fixed.val Fixed.two
      (T.cost (population a 0 + population a 1) (population b 0 + population b 1)
        (inner a v) (extra true a v) (inner b w) (extra true b w)) := by
  dsimp only [Tables.cost]
  rw [zone_split true,only_low,sum_singleton,Fixed.add,Fixed.add,← Fixed.double]
  refine add_le_add ((net_zero Z H h s t v w).trans (base_ok _ _ _ _ _ _ _ _)) (add_le_add ?_ ?_)
  · exact net_eight h (close_cover Z H s t) v w (Fixed.nn _ _) (Fixed.nn _ _)
      (nearby_ok _ _ _ _ _ _ _ _) (nearby_ok _ _ _ _ _ _ _ _)
  · exact all_far h (far_cover Z H s t) (mono_far P) v w
      (distant_ok _ _ _ _ _ _ _) (distant_ok _ _ _ _ _ _ _)


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Round the opening sums only once per active population.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Live.High
def weigh (U : ℕ) (s : Bool) (x b : ℕ) (g : Amount) :=
  Fixed.crop rankDen (Up.plus (x+b+1) fun i => Up.plus (x+b+1-i) fun j =>
    Up.term (rankCost U s true 1 x b i j) (g i j))

theorem plus_value (d n : ℕ) (g : ℕ → ℕ) :
    Fixed.val d (Up.plus n g) = ∑ i ∈ range n, Fixed.val d (g i) := by
  simp only [Fixed.val,Up.plus_eq,Nat.cast_sum,Finset.sum_div]

theorem weigh_ok (U : ℕ) (s : Bool) (a : Marks q) (g : Amount) {F : Row q → ℚ}
    (H : ∀ v, F v ≤ Fixed.val Fixed.two (g (inner a v) (extra true a v))) :
    (umean (Row q) fun v => Opening.ticket true U s a 0 v * F v) ≤
      Fixed.val Fixed.two (weigh U s (population a 0) (population a 1) g) := by
  let f := fun i j => Fixed.val Fixed.two (g i j)
  have E := active_rank (U:=U) (s:=s) (k:=1) true a f
  simp only [pow_one] at E
  refine le_trans (umean_mono fun v => mul_le_mul_of_nonneg_left (H v)
    (Opening.ticket_nn true U s a 0 v)) ?_
  rw [E,weigh]
  refine le_trans ?_ (Fixed.rounded (show 0 < rankDen by decide) _ _)
  rw [sumRank,plus_value]
  refine sum_le_sum fun i hi => ?_
  rw [plus_value]
  refine sum_le_sum fun j hj => ?_
  rw [Up.term_eq,← Fixed.mul]
  exact mul_le_mul_of_nonneg_right (rankCost_ok U s true (Or.inl rfl)
    (by have := mem_range.mp hi; have := mem_range.mp hj; omega)) (Fixed.nn _ _)


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Bound every disjoint opening by a pair of finite rank sums.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Disjoint
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Invoice.Fast (Card)

def fee (T : Tables) (U : ℕ) (s t : Bool) (x y n m : ℕ) :=
  weigh U s x y fun i j => weigh U t n m (T.cost (x+y) (n+m) i j)

def price (U : ℕ) (s t : Bool) (Z : Sheet) (x y n m h d : ℕ) :=
  fee (direct (x+y+n+m+h+d) Z h d) U s t x y n m

theorem fee_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (h : relation 2 a b) (s t : Bool) :
    leaves U s t a b False ≤ Fixed.val Fixed.two
      (fee (direct q Z (total (shared a b)) (total (outside a))) U s t
        (population a 0) (population a 1) (population b 0) (population b 1)) := by
  rw [whole h,fee]
  simp only [mul_assoc,umean_mul_left]
  refine weigh_ok U s a _ fun v => weigh_ok U t b _ fun w => ?_
  exact total_ok Z H P h s t v w

theorem count_eq (h : relation 2 a b) :
    population a 0 + population a 1 + population b 0 + population b 1 +
      (population a 2 - population b 0 - population b 1) + population a 3 = q := by
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  have F := partner_size h
  rw [active_size] at F
  omega

theorem cover (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (h : relation 2 a b) (s t : Bool)
    (_hx : 0 < population a 0) (_hn : 0 < population b 0)
    (_e : population a 0 + population a 1 + population b 0 + population b 1 ≤ 8) :
    leaves U s t a b False ≤ Fixed.val Fixed.two (price U s t Z
      (population a 0) (population a 1) (population b 0) (population b 1)
      (population a 2 - population b 0 - population b 1) (population a 3)) := by
  have E : total (outside a) = population a 3 := (population_of a 3).symm
  rw [price,count_eq h,← common_size h,← E]
  exact fee_ok Z H P h s t


end Disjoint

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Partition passive visitors for owners from different first residues.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
def residualOut (a b : Marks q) (i : Fin q) := outside a i ∧ ¬ active b i

theorem outer_safe (a b : Marks q) : ∀ i, low a i → ¬ residualOut a b i :=
  fun i hi e => Opening.disjoint a i hi e.1

theorem partition (h : relation 3 a b) (i : Fin q) :
    outside a i ↔ active b i ∨ residualOut a b i := by
  specialize h i
  unfold aligned at h
  unfold residualOut outside active
  omega

theorem size (h : relation 3 a b) :
    population a 3 = total (active b) + total (residualOut a b) := by
  rw [population_of]
  exact (total_congr (partition h)).trans
    (total_split _ _ fun _ p e => e.2 p)

theorem outer_hits (h : relation 3 a b) (x : Spot) (v w z : Row q) :
    lowHits true (outside a) x (deal a b v w z) =
      lowHits true (active b) x w + lowHits true (residualOut a b) x z := by
  unfold lowHits
  rw [← total_split _ _ (by intro i hi hu; exact hu.1.2 hi.1)]
  refine total_congr fun i => ?_
  rw [partition h i,or_and_right]
  refine or_congr (and_congr_right fun hi => ?_) (and_congr_right fun hu => ?_)
  · rw [swap_deal h (by decide),deal,chooseAt,if_pos hi]
  have e : residual a b i := by unfold residualOut outside active at hu; unfold residual; omega
  rw [deal_residual v w z i e]

theorem low_hits (h : relation 3 a b) (x : Spot) (v w z : Row q) :
    hits (low a) x (deal a b v w z) = hits (low a) x z := by
  refine total_congr fun i => and_congr_right fun hi => ?_
  rw [deal_residual v w z i (low_rest h hi)]

theorem value (h : relation 3 a b) (x : Spot) (v w z : Row q) (f : Rate) :
    Opening.read f (next true a x (deal a b v w z)) =
      buffer true (low a) (residualOut a b) x
        (Opening.shift f (hits (active a) x v)
          (Opening.side true (active a) x v + lowHits true (active b) x w)) z := by
  rw [Opening.read,hit0,hit1,hit2,low_hits h,Disjoint.side_as (low a),
    low_hits h,← Disjoint.side_as,outer_hits h]
  simp only [deal,pick_hits _ _ _ _ _ (fun _ => id),pick_side _ _ _ _ _ _ (fun _ => id),
    buffer,Opening.shift]
  rw [add_assoc,add_left_comm (Opening.side true (low a) x z)]


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Average only the remaining visitors after exposing both unrelated active sets.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Disjoint (net)
theorem grant_deal (h : relation 3 a b) (s t : Bool) (y : Spot) :
    grant true U s t a b False y =
      umean (Row q) fun v => umean (Row q) fun w =>
        Opening.ticket true U s a 0 v * Opening.ticket true U t b 0 w * net U s t a b v w y := by
  rw [grant_eq,deal_mean a b]
  refine umean_congr fun v => ?_
  conv_lhs => rw [← umean_equiv (translate y q)]
  refine umean_congr fun w => ?_
  rw [net,← umean_mul_left]
  refine umean_congr fun z => ?_
  rw [left_deal (ticket_uses _ _ _ a 0),
    right_deal h (by decide) (ticket_uses _ _ _ b y),ticket_move,
    show (False ∧ y = 0) = False by simp]

theorem whole (h : relation 3 a b) (s t : Bool) :
    leaves U s t a b False =
      umean (Row q) fun v => umean (Row q) fun w =>
        Opening.ticket true U s a 0 v * Opening.ticket true U t b 0 w * ∑ y, net U s t a b v w y := by
  change prior true U s t a b False = _
  rw [prior_eq]
  simp only [grant_deal h,mul_sum,umean_sum]


def visits (a : Marks q) (v : Row q) (y : Spot) := lowHits true (active a) y v

theorem limit (h : relation 3 a b) (w : Row q) (y : Spot) :
    visits b w y + total (residualOut a b) ≤ population a 3 := by
  rw [size h]
  exact Nat.add_le_add_right (total_mono fun _ e => e.1) _

def adjusted (f : Rate) (a b : Marks q) (v w : Row q) (y : Spot) :=
  Opening.shift f (inner a v) (extra true a v + visits b w y)

theorem exposed (h : relation 3 a b) (v w z : Row q) (y : Spot) (f : Rate) :
    let u := deal a b v (translate y q w) z
    Opening.read f (next true a 0 u) = buffer true (low a) (residualOut a b) 0
      (adjusted f a b v w y) z ∧
    Opening.read f (next true b y u) = buffer true (low b) (residualOut b a) y
      (adjusted f b a w v y) z := by
  dsimp only
  constructor
  · rw [value h,← side_plus,hits_opposite,Disjoint.side_other,side_plus]
    rfl
  · rw [swap_deal h (by decide),value (flip h),hits_self,side_self]
    rfl

theorem spread (h : relation 3 a b) {y : Spot} {d : Fin 4}
    {f : Rate} (E : Opening.separate true U s t q d f f)
    (hy : nt 1 3 0 y.val = d) (v w : Row q) :
    net U s t a b v w y ≤ umean (Row q) fun z =>
      buffer true (low a) (residualOut a b) 0 (adjusted f a b v w y) z *
      buffer true (low b) (residualOut b a) y (adjusted f b a w v y) z := by
  refine umean_mono fun z => ?_
  obtain ⟨A,B⟩ := exposed h v w z y f
  rw [← A,← B]
  apply E
  rw [← hy]
  exact later h 1 0 y.val (fun i => (deal a b v (translate y q w) z i).1.val)


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Evaluate the residual factors with a geometric weight on each opposite visit.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Disjoint (net)
def slope : ℚ := 5/4

theorem slope_one : 1 ≤ slope := by unfold slope; norm_num

def localRate (F : Area) (a : Marks q) (v : Row q) := F (inner a v) (extra true a v)

def charged (F : Area) (a : Marks q) (v : Row q) (n : ℕ) :=
  localRate F a v * slope ^ n

def valid (f : Rate) (F : Area) (c d : ℕ) (squared : Bool) :=
  ∀ i j r k, r+k ≤ d → 0 ≤ F i j ∧
    if squared then gathered true c k (fun x y => Opening.shift f i (j+r) x y ^ 2) ≤ (F i j * slope^r)^2
    else gathered true c k (Opening.shift f i (j+r)) ≤ F i j * slope^r

theorem checked (h : relation 3 a b) {f : Rate} {F : Area} {z : Bool}
    (A : valid f F (population a 2) (population a 3) z)
    (v w : Row q) (y : Spot) :
    0 ≤ charged F a v (visits b w y) ∧
    if z then gathered true (total (low a)) (total (residualOut a b))
        (fun i j => adjusted f a b v w y i j ^ 2) ≤ charged F a v (visits b w y) ^ 2
    else gathered true (total (low a)) (total (residualOut a b))
        (adjusted f a b v w y) ≤ charged F a v (visits b w y) := by
  obtain ⟨N,E⟩ := A (inner a v) (extra true a v) _ _ (limit h w y)
  rw [population_of] at E
  exact ⟨mul_nonneg N (pow_nonneg (zero_le_one.trans slope_one) _),E⟩

theorem near_net (h : relation 3 a b)
    {f : Rate} (E : Opening.separate true U s t q 2 f f)
    {F G : Area} (A : valid f F (population a 2) (population a 3) true)
    (B : valid f G (population b 2) (population b 3) true)
    (v w : Row q) (y : Spot) (p : near true 0 y) :
    net U s t a b v w y ≤ charged F a v (visits b w y) * charged G b w (visits a v y) := by
  have K : nt 1 3 0 y.val = 2 := by
    revert p
    have H : ∀ z : Spot, near true 0 z → nt 1 3 0 z.val = 2 := by
      unfold near
      decide +kernel
    exact H y
  obtain ⟨L,V⟩ := checked h A v w y
  obtain ⟨R,W⟩ := checked (flip h) B w v y
  rw [if_pos rfl] at V W
  exact (spread h E K v w).trans (Opening.beside (outer_safe a b) (outer_safe b a) L R V W)


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use negative dependence on different residues and Cauchy on the two matching leaves.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Disjoint (net)
theorem far_net (h : relation 3 a b)
    {f : Rate} (E : Opening.separate true U s t q 3 f f)
    (M : monotone f) (N : positive f)
    {F G : Area} (A : valid f F (population a 2) (population a 3) false)
    (B : valid f G (population b 2) (population b 3) false)
    (v w : Row q) (y : Spot) (p : ¬near true 0 y) :
    net U s t a b v w y ≤ charged F a v (visits b w y) * charged G b w (visits a v y) := by
  have K : nt 1 3 0 y.val = 3 := by
    have H : ∀ z : Spot, ¬near true 0 z → nt 1 3 0 z.val = 3 := by
      unfold near
      decide +kernel
    exact H y p
  obtain ⟨L,V⟩ := checked h A v w y
  obtain ⟨_,W⟩ := checked (flip h) B w v y
  rw [if_neg Bool.false_ne_true] at V W
  exact (spread h E K v w).trans ((Opening.apart p (outer_safe a b) (outer_safe b a)
    (shift_mono M _ _) (shift_mono M _ _)).trans
      (mul_le_mul V W (Disjoint.gathered_nn _ _ (fun _ _ => N _ _ _)) L))

theorem visits_as (a : Marks q) (v : Row q) (y : Spot) :
    visits a v y = Disjoint.pairedHits (active a) v y := by
  rw [visits,← side_plus,Disjoint.side_as]
  rfl

theorem visits_flip (a : Marks q) (v : Row q) (y : Spot) :
    visits a v (Disjoint.partner y) = visits a v y := by
  rw [visits_as,visits_as,Disjoint.pairedHits,Disjoint.pairedHits,Disjoint.partner_partner,add_comm]

theorem visits_zero (a : Marks q) (v : Row q) :
    visits a v 0 = inner a v + extra true a v := (side_plus true (active a) 0 v).symm

theorem folded (x y : ℚ) (m n : ℕ) :
    x * slope^m * (y * slope^n) = x*y*slope^(n+m) := by
  rw [pow_add]
  ring

theorem shifted_swap (F G : Area) (a b : Marks q) (v w : Row q) (y : Spot) :
    charged F a v (visits b w y) * charged G b w (visits a v y) =
      charged F a v (visits a v y) * charged G b w (visits b w y) := by
  unfold charged
  ring


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Fold the seven far pairs into a constant term and one shifted term.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (net baseSet partner remaining)
theorem visits_sum (a : Marks q) (v : Row q) :
    ∑ y ∈ baseSet, visits a v y = remaining a v := by
  simp only [visits_as]
  exact Disjoint.paired_total a v

theorem shift_sum (a b : Marks q) (v w : Row q) :
    ∑ y ∈ baseSet, slope ^ (visits a v y + visits b w y) ≤
      6 + slope ^ (remaining a v + remaining b w) := by
  have E := tilt_sum slope_one baseSet (fun y => visits a v y + visits b w y)
  rw [sum_add_distrib,visits_sum,visits_sum,show baseSet.card = 7 by decide,Nat.cast_ofNat] at E
  linarith only [E]

theorem far_sum (a b : Marks q) (v w : Row q) (F G : Area)
    (L : 0 ≤ localRate F a v) (R : 0 ≤ localRate G b w)
    (H : ∀ y, ¬near true 0 y →
      net U s t a b v w y ≤ charged F a v (visits b w y) * charged G b w (visits a v y)) :
    ∑ y ∈ zone true false, net U s t a b v w y ≤ 2 *
      (6*(localRate F a v * localRate G b w) +
        charged F a v (remaining a v) * charged G b w (remaining b w)) := by
  have E : ∀ y, y ∈ baseSet → ¬near true 0 y ∧ ¬near true 0 (partner y) := by
    unfold near
    decide +kernel
  rw [Disjoint.group_sum]
  let k := localRate F a v * localRate G b w
  refine le_trans (b := ∑ y ∈ baseSet, 2 * k * slope ^ (visits a v y + visits b w y))
    (sum_le_sum fun y p => ?_) ?_
  · obtain ⟨A,B⟩ := E y p
    refine (add_le_add (H y A) (H (partner y) B)).trans_eq ?_
    rw [visits_flip,visits_flip,← two_mul,charged,charged,folded,mul_assoc 2 k]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (shift_sum a b v w)
    (mul_nonneg (by norm_num) (mul_nonneg L R))).trans_eq ?_
  simp only [charged,pow_add]
  ring


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Bound all sixteen leaves by the product of two three-coordinate estimates.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (net remaining)
open Invoice.Fast (Card)

structure Basis where
  ordinary : Area
  linked : Area

structure Correct (q : ℕ) (Z : Sheet) (c d : ℕ) (R : Basis) : Prop where
  far : valid (farRate q Z) R.ordinary c d false
  near : valid (closeRate q Z) R.linked c d true

def point (R : Basis) (a : Marks q) (v : Row q) : Estimate :=
  ⟨localRate R.ordinary a v, charged R.ordinary a v (remaining a v),
    charged R.linked a v (visits a v 0)⟩

theorem all_leaves (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (h : relation 3 a b) (s t : Bool)
    {R S : Basis} (A : Correct q Z (population a 2) (population a 3) R)
    (B : Correct q Z (population b 2) (population b 3) S) (v w : Row q) :
    ∑ y, net U s t a b v w y ≤ 2 * (point R a v).inner (point S b w) := by
  have K (y : Spot) (p : near true 0 y) :
      net U s t a b v w y ≤ charged R.linked a v (visits a v y) *
        charged S.linked b w (visits b w y) :=
    (near_net h (close_cover Z H s t) A.near B.near v w y p).trans_eq (shifted_swap _ _ _ _ _ _ _)
  have V (a : Marks q) (v : Row q) : visits a v 8 = visits a v 0 := visits_flip a v 0
  have L := K 8 (by rfl)
  rw [V,V] at L
  have F := far_sum a b v w R.ordinary S.ordinary
    (A.far _ _ 0 0 (Nat.zero_le _)).1 (B.far _ _ 0 0 (Nat.zero_le _)).1
    (far_net h (far_cover Z H s t) (mono_far P) (positive_far q Z) A.far B.far v w)
  rw [zone_split true,only_low,sum_singleton]
  refine (add_le_add (K 0 (by rfl)) (add_le_add L F)).trans_eq ?_
  simp only [point,Estimate.inner]
  ring


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Separate the three rank sums before applying Cauchy.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Invoice.Fast (Card)
def average (U : ℕ) (s : Bool) (R : Basis) (a : Marks q) : Estimate :=
  ⟨umean (Row q) fun v => Opening.ticket true U s a 0 v * (point R a v).core,
   umean (Row q) fun v => Opening.ticket true U s a 0 v * (point R a v).far,
   umean (Row q) fun v => Opening.ticket true U s a 0 v * (point R a v).near⟩

theorem distribute (x y : ℚ) (u v : Estimate) :
    x*y*(2*u.inner v) =
      2 * (x*u.near*(y*v.near) + 6*(x*u.core*(y*v.core)) + x*u.far*(y*v.far)) := by
  unfold Estimate.inner
  ring

theorem joint (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (h : relation 3 a b) (s t : Bool)
    {R S : Basis} (A : Correct q Z (population a 2) (population a 3) R)
    (B : Correct q Z (population b 2) (population b 3) S) :
    leaves U s t a b False ≤ 2 * (average U s R a).inner (average U t S b) := by
  rw [whole h]
  refine le_trans (umean_mono fun v => umean_mono fun w =>
    mul_le_mul_of_nonneg_left (all_leaves Z H P h s t A B v w)
      (mul_nonneg (Opening.ticket_nn true U s a 0 v) (Opening.ticket_nn true U t b 0 w))) ?_
  simp only [distribute,umean_add,umean_mul_left,umean_mul_right]
  change (_ : ℚ) ≤ _
  exact le_rfl

theorem product (x y : Estimate) {u v : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 2*x.inner x ≤ u^2) (hy : 2*y.inner y ≤ v^2) : 2*x.inner y ≤ u*v := by
  apply le_of_sq_le_sq _ (mul_nonneg hu hv)
  rw [mul_pow,mul_pow]
  have N : 0 ≤ 2*y.inner y := by
    unfold Estimate.inner
    nlinarith only [sq_nonneg y.near,sq_nonneg y.far,sq_nonneg y.core]
  refine le_trans ?_ (mul_le_mul hx hy N (sq_nonneg _))
  linarith only [inner_cs x y]


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Round the geometric weights outward on the fixed-point scale.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
def scale (a b k n : ℕ) := Fixed.crop (b^k) (a^k * n)

theorem scale_ok (a b k n : ℕ) (hb : 0 < b) :
    Fixed.val Fixed.one n * ((a : ℚ)/b)^k ≤ Fixed.val Fixed.one (scale a b k n) := by
  refine le_trans (le_of_eq ?_) (Fixed.rounded (pow_pos hb k) Fixed.one (a^k*n))
  simp only [Fixed.val,Nat.cast_mul,Nat.cast_pow,div_pow,div_mul_div_comm]
  rw [mul_comm (n : ℚ),mul_comm (Fixed.one : ℚ)]

theorem increase (k n : ℕ) :
    Fixed.val Fixed.one n * slope^k ≤ Fixed.val Fixed.one (scale 5 4 k n) := by
  simpa only [slope,Nat.cast_ofNat] using scale_ok 5 4 k n (by decide)

theorem decrease (k n : ℕ) :
    Fixed.val Fixed.one n ≤ Fixed.val Fixed.one (scale 4 5 k n) * slope^k := by
  have E := scale_ok 4 5 k n (by decide)
  have I : ((4:ℕ) : ℚ) / (5:ℕ) = slope⁻¹ := by unfold slope; norm_num
  rw [I,inv_pow,← div_eq_mul_inv] at E
  exact (div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one slope_one) _)).mp E

def high (g : ℕ → ℕ → ℕ) (d : ℕ) :=
  peak (fun r => scale 4 5 r (peak (g r) (d-r))) d

theorem high_ok (g : ℕ → ℕ → ℕ) {d r k : ℕ} (p : r+k ≤ d) :
    Fixed.val Fixed.one (g r k) ≤ Fixed.val Fixed.one (high g d) * slope^r := by
  refine (Fixed.mono _ (le_peak (g r) (show k ≤ d-r by omega))).trans ((decrease r _).trans ?_)
  exact mul_le_mul_of_nonneg_right (Fixed.mono _ (le_peak (fun x => scale 4 5 x (peak (g x) (d-x))) (show r ≤ d by omega)))
    (pow_nonneg (zero_le_one.trans slope_one) _)


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Lift both tariffs to the start of the second opening.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount back back_ok)
def ordinary (q : ℕ) (Z : Sheet) (c d : ℕ) : Amount :=
  fun i j => high (fun r k => back (Opening.farPrice q Z i) c k 0 (j+r)) d

def linked (q : ℕ) (Z : Sheet) (c d : ℕ) : Amount :=
  fun i j => high (fun r k => Fixed.root (back (fun b u => closePrice q Z i b u ^ 2)
    c k 0 (j+r))) d

def toRate (g : Amount) : Area := fun x y => Fixed.val Fixed.one (g x y)

def basis (q : ℕ) (Z : Sheet) (c d : ℕ) : Basis :=
  ⟨toRate (ordinary q Z c d),toRate (linked q Z c d)⟩

theorem lift_far (q : ℕ) (Z : Sheet) (c d : ℕ) :
    valid (farRate q Z) (toRate (ordinary q Z c d)) c d false := by
  intro i j r k p
  refine ⟨Fixed.nn _ _,?_⟩
  rw [if_neg Bool.false_ne_true]
  refine le_trans ?_ (high_ok (fun r k => back (Opening.farPrice q Z i) c k 0 (j+r)) p)
  refine back_ok _ _ _ _ _ _ (fun x y => ?_)
  rw [zero_add]
  exact le_rfl

theorem lift_close (q : ℕ) (Z : Sheet) (c d : ℕ) :
    valid (closeRate q Z) (toRate (linked q Z c d)) c d true := by
  intro i j r k p
  refine ⟨Fixed.nn _ _,?_⟩
  rw [if_pos rfl]
  refine le_trans ?_ (pow_le_pow_left₀ (Fixed.nn _ _)
    (high_ok (fun r k => Fixed.root (back (fun b u => closePrice q Z i b u ^ 2)
      c k 0 (j+r))) p) 2)
  rw [sq,Fixed.double]
  refine le_trans ?_ (Fixed.mono _ (Fixed.root_sq _))
  refine back_ok _ _ _ _ _ _ (fun x y => ?_)
  simp only [Opening.shift,closeRate,zero_add,sq,Fixed.double]
  exact le_rfl

theorem correct (q : ℕ) (Z : Sheet) (c d : ℕ) : Correct q Z c d (basis q Z c d) :=
  ⟨lift_far q Z c d,lift_close q Z c d⟩


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Bound the averaged coordinates by three integer sums over active ranks.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (weigh Amount plus_value)
open Live.High
theorem weigh_ok (U : ℕ) (s : Bool) (a : Marks q) (g : Amount) {F : Row q → ℚ}
    (H : ∀ v, F v ≤ Fixed.val Fixed.one (g (inner a v) (extra true a v))) :
    (umean (Row q) fun v => Opening.ticket true U s a 0 v * F v) ≤
      Fixed.val Fixed.one (weigh U s (population a 0) (population a 1) g) := by
  let f := fun i j => Fixed.val Fixed.one (g i j)
  have E := active_rank (U:=U) (s:=s) (k:=1) true a f
  simp only [pow_one] at E
  refine le_trans (umean_mono fun v => mul_le_mul_of_nonneg_left (H v)
    (Opening.ticket_nn true U s a 0 v)) ?_
  rw [E,weigh]
  refine le_trans ?_ (Fixed.rounded (show 0 < rankDen by decide) _ _)
  rw [sumRank,plus_value]
  refine sum_le_sum fun i hi => ?_
  rw [plus_value]
  refine sum_le_sum fun j hj => ?_
  rw [Up.term_eq,← Fixed.mul]
  exact mul_le_mul_of_nonneg_right (rankCost_ok U s true (Or.inl rfl)
    (by have := mem_range.mp hi; have := mem_range.mp hj; omega)) (Fixed.nn _ _)



structure Costs where
  core : ℕ
  far : ℕ
  near : ℕ

def costs (U : ℕ) (s : Bool) (x b : ℕ) (L M : Amount) : Costs :=
  ⟨weigh U s x b L,
   weigh U s x b (fun i j => scale 5 4 (x+b-i-j) (L i j)),
   weigh U s x b (fun i j => scale 5 4 (i+j) (M i j))⟩

def Bounds (e : Estimate) (k : Costs) :=
  e.core ≤ Fixed.val Fixed.one k.core ∧ e.far ≤ Fixed.val Fixed.one k.far ∧
    e.near ≤ Fixed.val Fixed.one k.near

theorem costs_ok (U : ℕ) (s : Bool) (a : Marks q) (L M : Amount) :
    Bounds (average U s ⟨toRate L,toRate M⟩ a)
      (costs U s (population a 0) (population a 1) L M) := by
  dsimp only [Bounds,costs,average]
  refine ⟨weigh_ok U s a L (fun _ => le_rfl),weigh_ok U s a _ (fun v => ?_),
    weigh_ok U s a _ (fun v => ?_)⟩
  · exact increase _ _
  · dsimp only [point]
    rw [visits_zero]
    exact increase _ _


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Charge the length of the averaged coefficient vector on the original scale.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
def Costs.norm (k : Costs) :=
  Fixed.root (2 * (k.near*k.near + 6*(k.core*k.core) + k.far*k.far))

def PositiveEstimate (e : Estimate) := 0 ≤ e.core ∧ 0 ≤ e.far ∧ 0 ≤ e.near

theorem norm_ok {e : Estimate} {k : Costs} (p : PositiveEstimate e) (h : Bounds e k) :
    2 * e.inner e ≤ Fixed.val Fixed.one k.norm ^ 2 := by
  rw [sq,Fixed.double,Costs.norm]
  refine le_trans ?_ (Fixed.mono _ (Fixed.root_sq _))
  have A (a b : ℕ) : Fixed.val Fixed.two (a*b) = (a:ℚ) * Fixed.val Fixed.two b :=
    (Fixed.scale _ _ _).symm
  rw [A,Fixed.add,Fixed.add,A 6,← Fixed.double,← Fixed.double,← Fixed.double,
    Nat.cast_ofNat,Nat.cast_ofNat,Estimate.inner]
  obtain ⟨C,F,N⟩ := h
  obtain ⟨x,y,z⟩ := p
  gcongr <;> exact Fixed.nn _ _

theorem charged_nn (F : Amount) (a : Marks q) (v : Row q) (n : ℕ) :
    0 ≤ charged (toRate F) a v n :=
  mul_nonneg (Fixed.nn _ _) (pow_nonneg (zero_le_one.trans slope_one) _)

theorem avg_nn (U : ℕ) (s : Bool) (a : Marks q) (L M : Amount) :
    PositiveEstimate (average U s ⟨toRate L,toRate M⟩ a) := by
  refine ⟨umean_nonneg fun v => mul_nonneg (Opening.ticket_nn true U s a 0 v) (Fixed.nn _ _),
    umean_nonneg fun v => mul_nonneg (Opening.ticket_nn true U s a 0 v) (charged_nn L a v _),
    umean_nonneg fun v => mul_nonneg (Opening.ticket_nn true U s a 0 v) (charged_nn M a v _)⟩

def exactCost (q U : ℕ) (s : Bool) (Z : Sheet) (x b c d : ℕ) :=
  (costs U s x b (ordinary q Z c d) (linked q Z c d)).norm

theorem averaged (U : ℕ) (s : Bool) (Z : Sheet) (a : Marks q) :
    let T := average U s (basis q Z (population a 2) (population a 3)) a
    2 * T.inner T ≤ Fixed.val Fixed.one
      (exactCost q U s Z (population a 0) (population a 1) (population a 2) (population a 3)) ^ 2 :=
  norm_ok (avg_nn U s a _ _) (costs_ok U s a _ _)


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Take the monotone upper envelope over feasible passive counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)

theorem peak_le {f : ℕ → ℕ} {m M : ℕ} (H : ∀ i, i ≤ m → f i ≤ M) :
    peak f m ≤ M := by
  induction m with
  | zero => exact H _ le_rfl
  | succ m ih =>
    rw [peak]
    exact max_le (ih fun i h => H i (Nat.le_succ_of_le h)) (H _ le_rfl)

def hull (f : Amount) (n b c : ℕ) :=
  peak (fun i => peak (f i) (min c (n-i))) (min b n)

theorem hull_bound (f : Amount) {n b c i j : ℕ} (h : i+j ≤ n) (p : i ≤ b) (e : j ≤ c) :
    f i j ≤ hull f n b c :=
  (le_peak (f i) (le_min e (show j ≤ n-i by omega))).trans
    (le_peak (fun i => peak (f i) (min c (n-i))) (le_min p (by omega : i ≤ n)))

theorem hull_mono (f : Amount) (n : ℕ) {b c u v : ℕ} (p : b ≤ u) (e : c ≤ v) :
    hull f n b c ≤ hull f n u v := by
  refine peak_le fun i hi => peak_le fun j hj => ?_
  exact hull_bound f (by omega) (by omega) (by omega)

def bill (q U : ℕ) (s : Bool) (Z : Sheet) (x b c : ℕ) :=
  hull (fun i j => exactCost q U s Z x i j (q-x-i-j)) (q-x) b c

def price (U : ℕ) (s : Bool) (Z : Sheet) (x b c d : ℕ) := bill (x+b+c+d) U s Z x b c

def rate (U : ℕ) (s : Bool) (q : ℕ) (Z : Sheet) : Rate :=
  fun x b c => Fixed.val Fixed.one (bill q U s Z x b c)

theorem positive_rate (U : ℕ) (s : Bool) (q : ℕ) (Z : Sheet) :
    positive (rate U s q Z) := fun _ _ _ => Fixed.nn _ _

theorem mono (U : ℕ) (s : Bool) (q : ℕ) (Z : Sheet) :
    monotone (rate U s q Z) := by
  intro x b c i j h e
  exact Fixed.mono _ (hull_mono _ _ h e)

theorem rate_eq (U : ℕ) (s : Bool) (q : ℕ) (Z : Sheet) (x b c : ℕ) (h : x+b+c ≤ q) :
    rate U s q Z x b c = Fixed.val Fixed.one (price U s Z x b c (q-x-b-c)) := by
  rw [price,show x+b+c+(q-x-b-c)=q by omega]
  rfl


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify the second opening for two targets with different first residues.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Separate
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Invoice.Fast (Card)
theorem rate_bound (U : ℕ) (s : Bool) (Z : Sheet) (a : Marks q) :
    Fixed.val Fixed.one (exactCost q U s Z
        (population a 0) (population a 1) (population a 2) (population a 3)) ≤
      Opening.read (rate U s q Z) a := by
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  have K : population a 3 = q - population a 0 - population a 1 - population a 2 := by omega
  rw [K]
  exact Fixed.mono _ (hull_bound
    (fun i j => exactCost q U s Z (population a 0) i j (q-population a 0-i-j))
    (show population a 1 + population a 2 ≤ q-population a 0 by omega) le_rfl le_rfl)

theorem cover (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (s t : Bool) :
    Opening.separate false U s t q 3 (rate U s q Z) (rate U t q Z) := by
  intro a b h
  refine (joint Z H P h s t (correct q Z _ _) (correct q Z _ _)).trans ?_
  refine (product _ _ (Fixed.nn _ _) (Fixed.nn _ _) (averaged U s Z a) (averaged U t Z b)).trans ?_
  exact mul_le_mul (rate_bound U s Z a) (rate_bound U t Z b) (Fixed.nn _ _) (Fixed.nn _ _)


end Separate

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Evaluate and share the positive integer arguments of finite maxima.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
def larger (x y : ℕ) := cond (Nat.ble x y) y x

def maxTo (f : ℕ → ℕ) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun i z =>
    force z fun x => force (force (Nat.add i 1) f) (larger x)) n

theorem larger_eq (x y : ℕ) : larger x y = max x y := by
  simp only [larger,Bool.cond_eq_ite,Nat.ble_eq]
  split
  next h => exact (max_eq_right h).symm
  next h => exact (max_eq_left (le_of_not_ge h)).symm

theorem maxTo_eq (f : ℕ → ℕ) (n : ℕ) : maxTo f n = peak f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change force (maxTo f n) (fun x => force (force (Nat.add n 1) f) (larger x)) = _
    rw [force_eq,force_eq,force_eq,ih,larger_eq,peak]

def square (x : ℕ) := force x fun n => Nat.mul n n

theorem square_eq (x : ℕ) : square x = x^2 := by rw [sq]; rfl

def nearby (q : ℕ) (Z : Sheet) (x i j : ℕ) :=
  maxTo (fun m => (Invoice.Fast.Card.main q Z).left.close m ⟨x,0⟩ i j) j

theorem nearby_eq (q : ℕ) (Z : Sheet) (x : ℕ) :
    nearby q Z x = closePrice q Z x := by
  funext i j
  rw [nearby,maxTo_eq]
  rfl


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Share the passive draws across competing occupancies and tariffs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
def pass (g : Amount) (h d i j : ℕ) :=
  force h fun c => force d fun n => force i fun b => force j fun y =>
    Cache.outside 2 16 (Cache.low 1 16 (fun _ x t => g x t) c) n 0 b y

def closeSquared (q : ℕ) (Z : Sheet) (x i j : ℕ) :=
  square (nearby q Z x i j)

def innerClose (q : ℕ) (Z : Sheet) (c d x i j : ℕ) :=
  force x fun a => force (pass (closeSquared q Z a) c d i j) Fixed.root

def innerFar (q : ℕ) (Z : Sheet) (c d x i j : ℕ) :=
  force x fun a => pass (Opening.farPrice q Z a) c d i j

def raised (f : ℕ → ℕ → ℕ) (d : ℕ) :=
  maxTo (fun r => Separate.scale 4 5 r
    (force (Nat.sub d r) (maxTo (f r)))) d

def front (q : ℕ) (Z : Sheet) (c d x j : ℕ) :=
  raised (fun r k => innerFar q Z c k x 0 (Nat.add j r)) d

def near (q : ℕ) (Z : Sheet) (c d x j : ℕ) :=
  raised (fun r k => innerClose q Z c k x 0 (Nat.add j r)) d

theorem pass_eq (g : Amount) (h d i j : ℕ) : pass g h d i j = Disjoint.back g h d i j := rfl

theorem raised_eq (f : Amount) (d : ℕ) : raised f d = Separate.high f d := by
  simp only [raised,force_eq,maxTo_eq,Separate.high,Nat.sub_eq]

theorem front_eq (q : ℕ) (Z : Sheet) (c d : ℕ) :
    front q Z c d = Separate.ordinary q Z c d := by
  funext x j
  rw [front,raised_eq]
  rfl

theorem close_eq (q : ℕ) (Z : Sheet) (c d x i j : ℕ) :
    innerClose q Z c d x i j =
      Fixed.root (Disjoint.back (fun b u => closePrice q Z x b u ^ 2) c d i j) := by
  have E : closeSquared q Z x = fun b u => closePrice q Z x b u ^ 2 := by
    funext b u
    rw [closeSquared,square_eq,nearby_eq]
  simp only [innerClose,force_eq,pass_eq,E]

theorem near_eq (q : ℕ) (Z : Sheet) (c d : ℕ) :
    near q Z c d = Separate.linked q Z c d := by
  funext x j
  simp only [near,raised_eq,close_eq,Separate.linked,Nat.add_eq]


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Normalize the rank arguments before invoking a passive tariff.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
def one (q U : ℕ) (s : Bool) (Z : Sheet) (x b c d : ℕ) :=
  force c fun h => force d fun n =>
    (Separate.costs U s x b (front q Z h n) (near q Z h n)).norm

theorem one_eq (q U : ℕ) (s : Bool) (Z : Sheet) (x b c d : ℕ) :
    one q U s Z x b c d = Separate.exactCost q U s Z x b c d := by
  rw [one,force_eq,force_eq,front_eq,near_eq]
  rfl

def independent (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c _d : ℕ) :=
  maxTo (fun i => maxTo (fun j => one q U s Z x i j (q-x-i-j)) c) b

theorem independent_eq (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ)
    (h : x+b+c+d=q) :
    independent q Z U s x b c d = Separate.price U s Z x b c d := by
  rw [Separate.price,h,Separate.bill,Separate.hull,independent,min_eq_left (show b ≤ q-x by omega)]
  simp only [maxTo_eq,one_eq]
  have A (f g : ℕ → ℕ) (m : ℕ) (hp : ∀ i, i ≤ m → f i = g i) : peak f m = peak g m :=
    le_antisymm (Separate.peak_le fun i hi => (hp i hi).le.trans (le_peak g hi))
      (Separate.peak_le fun i hi => (hp i hi).ge.trans (le_peak f hi))
  refine A _ _ _ (fun i hi => ?_)
  rw [min_eq_left (by omega : c ≤ q-x-i)]


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Reuse the seven-pair envelope at every smaller occupancy.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
def couple (g : Amount) (n k : ℕ) :=
  force (Nat.sub n k) fun j => Nat.add (square (g k j)) (square (g j k))

def single (g : Amount) (n : ℕ) :=
  maxTo (couple g n) (Nat.div n 2)

def envelope (g : Amount) (m : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f n => maxTo (fun i => Nat.add (single g i) (force (Nat.sub n i) f)) n) m

theorem single_eq (g : Amount) (n : ℕ) : single g n = Disjoint.best g n := by
  simp only [single,maxTo_eq,Disjoint.best]
  congr 1
  funext k
  simp only [couple,force_eq,square_eq,Nat.add_eq,Nat.sub_eq]

theorem envelope_eq (g : Amount) (m : ℕ) : envelope g m = Disjoint.envelope g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext n
    change maxTo (fun i => Nat.add (single g i) (force (Nat.sub n i) (envelope g m))) n = _
    simp only [maxTo_eq,single_eq,ih,force_eq,Nat.add_eq,Nat.sub_eq,Disjoint.envelope]

def outsideCost (q : ℕ) (Z : Sheet) (h d x j n : ℕ) :=
  force n fun m => envelope (fun i k => innerFar q Z h d x i (Nat.add j k)) 7 m

theorem outside_eq (q : ℕ) (Z : Sheet) (h d x j n : ℕ) :
    outsideCost q Z h d x j n = Disjoint.envelope (Disjoint.distant q Z h d x j) 7 n := by
  rw [outsideCost,force_eq,envelope_eq]
  rfl


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Evaluate the disjoint charge with normalized table indices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
def shared (q : ℕ) (Z : Sheet) (h d : ℕ) : Disjoint.Tables :=
  ⟨fun x y k => pass (Disjoint.together q Z x y) h d 0 k,
   innerClose q Z h d, outsideCost q Z h d⟩

theorem shared_eq (q : ℕ) (Z : Sheet) (h d : ℕ) :
    shared q Z h d = Disjoint.direct q Z h d := by
  have E : innerClose q Z h d = (Disjoint.direct q Z h d).close := by
    funext x i j
    exact close_eq _ _ _ _ _ _ _
  have K : outsideCost q Z h d = (Disjoint.direct q Z h d).outer := by
    funext x j n
    exact outside_eq _ _ _ _ _ _ _
  rw [shared,E,K]
  rfl

def paired (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y n m h d : ℕ) :=
  force h fun c => force d fun z => Disjoint.fee (shared q Z c z) U s t x y n m

theorem paired_eq (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y n m h d : ℕ)
    (e : x+y+n+m+h+d=q) :
    paired q Z U s t x y n m h d = Disjoint.price U s t Z x y n m h d := by
  rw [paired,force_eq,force_eq,shared_eq,Disjoint.price,e]


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use the certified logarithm when evaluating roots of fixed-point prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
def root (n : ℕ) := force n Invoice.Fast.root

theorem root_eq (n : ℕ) : root n = Fixed.root n := Invoice.Fast.root_eq n

def close (q : ℕ) (Z : Sheet) (h d x i j : ℕ) :=
  force x fun a => root (pass (closeSquared q Z a) h d i j)

theorem close_exact (q : ℕ) (Z : Sheet) (h d x i j : ℕ) :
    close q Z h d x i j = innerClose q Z h d x i j := by
  rw [close,force_eq,root_eq]
  rfl

def cross (q : ℕ) (Z : Sheet) (h d m n x j y l : ℕ) :=
  Nat.add (pass (Disjoint.together q Z x y) h d 0 (Nat.add j l))
    (Nat.add (Nat.mul (close q Z h d x l (Nat.add j y)) (close q Z h d y j (Nat.add l x)))
      (root (Nat.mul (outsideCost q Z h d x j (Nat.sub (Nat.sub n y) l))
        (outsideCost q Z h d y l (Nat.sub (Nat.sub m x) j)))))

theorem cross_eq (q : ℕ) (Z : Sheet) (h d m n : ℕ) :
    cross q Z h d m n = (shared q Z h d).cost m n := by
  funext x j y l
  simp only [cross,root_eq,close_exact,shared,Disjoint.Tables.cost,
    Nat.add_eq,Nat.mul_eq,Nat.sub_eq]

def joint (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y n m h d : ℕ) :=
  force h fun c => force d fun z => force (Nat.add x y) fun a => force (Nat.add n m) fun b =>
    Disjoint.weigh U s x y fun i j => Disjoint.weigh U t n m (cross q Z c z a b i j)

theorem joint_eq (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y n m h d : ℕ)
    (e : x+y+n+m+h+d=q) :
    joint q Z U s t x y n m h d = Disjoint.price U s t Z x y n m h d := by
  rw [joint,force_eq,force_eq,force_eq,force_eq,cross_eq,shared_eq,Disjoint.price,e]
  rfl

def distance (q : ℕ) (Z : Sheet) (h d x j : ℕ) :=
  raised (fun r k => close q Z h k x 0 (Nat.add j r)) d

theorem distance_eq (q : ℕ) (Z : Sheet) (h d : ℕ) :
    distance q Z h d = Separate.linked q Z h d := by
  funext x j
  rw [← near_eq]
  simp only [distance,near,close_exact]


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Expose both normalized tariffs to the opening proof.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
def length (k : Separate.Costs) :=
  root (Nat.mul 2 (Nat.add (Nat.add (square k.near) (Nat.mul 6 (square k.core))) (square k.far)))

theorem length_eq (k : Separate.Costs) : length k = k.norm := by
  simp only [length,root_eq,square_eq,sq,Nat.add_eq,Nat.mul_eq,Separate.Costs.norm]

def score (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ) :=
  force c fun h => force d fun n => length
    (Separate.costs U s x b (front q Z h n) (distance q Z h n))

theorem score_eq (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ) :
    score q Z U s x b c d = one q U s Z x b c d := by
  rw [score,force_eq,force_eq,length_eq,distance_eq,one,force_eq,force_eq,near_eq]

def singleCost (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c _d : ℕ) :=
  maxTo (fun i => maxTo (fun j => score q Z U s x i j (q-x-i-j)) c) b

theorem singleCost_eq (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ)
    (h : x+b+c+d=q) :
    singleCost q Z U s x b c d = Separate.price U s Z x b c d := by
  rw [← independent_eq _ _ _ _ _ _ _ _ h]
  simp only [singleCost,independent,score_eq]


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Store opening charges by active population and passive height.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
open Live.High.Up (fetch)

def limit (q : ℕ) := if q ≤ 19 then 8 else if q ≤ 23 then 9 else 10

def depth (_q : ℕ) := 10

structure Book where
  singles : Sheet
  joints : Sheet

def bit (s : Bool) : ℕ := cond s 1 0

def tag (U : ℕ) (s : Bool) := cond (Nat.beq U 16) (bit s) 2

def pairTag (U : ℕ) (s t : Bool) :=
  cond (Nat.beq U 16) (Nat.add (Nat.mul 2 (bit s)) (bit t)) 4

def singleSlot (x b : ℕ) := Nat.add (Nat.mul 10 (Nat.sub x 1)) b

def slot (a b x y : ℕ) :=
  let v := Nat.add (Nat.mul 5 (Nat.sub a 1)) (Nat.sub b 1)
  Nat.add (Nat.mul 9 v) (Nat.add (Nat.mul 3 (Nat.sub x 1)) (Nat.sub y 1))

def get (T : Sheet) (axis k h : ℕ) :=
  force axis fun i => force k fun j =>
  Nat.land (Nat.shiftRight (fetch (fetch T i []) j 0) (Nat.mul 512 h)) (2^512-1)

def readOne (T : Book) (U : ℕ) (s : Bool) (x b c : ℕ) :=
  get T.singles (tag U s) (singleSlot x b) c

def sheetSingle (T : Book) (U : ℕ) (s : Bool) (x b c _d : ℕ) :=
  maxTo (fun i => maxTo (readOne T U s x i) c) b

def sheetJoint (T : Book) (U : ℕ) (s t : Bool) (x y n m h _d : ℕ) :=
  get T.joints (pairTag U s t) (slot (Nat.add x y) (Nat.add n m) x n) h

def trials (f : ℕ → Bool → Bool → Bool) :=
  f 16 false false && f 16 false true && f 16 true false && f 16 true true &&
    f 32 false false

def singleTrials (f : ℕ → Bool → Bool) :=
  f 16 false && f 16 true && f 32 false

theorem single_ok {f : ℕ → Bool → Bool} (h : singleTrials f = true)
    (s : Bool) : f 16 s = true ∧ f 32 false = true := by
  simp only [singleTrials,Bool.and_eq_true] at h
  exact ⟨by cases s; exact h.1.1; exact h.1.2,h.2⟩

theorem trials_ok {f : ℕ → Bool → Bool → Bool} (h : trials f = true)
    (s t : Bool) : f 16 s t = true ∧ f 32 false false = true := by
  simp only [trials,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨A,B⟩,C⟩,D⟩,E⟩ := h
  exact ⟨by cases s <;> cases t <;> assumption,E⟩


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Normalize the common rank law for every broad owner count.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
theorem price_wide (h : U ≠ 16) (s : Bool) (x b i j : ℕ) :
    rankCost U s true 1 x b i j = rankCost 32 false true 1 x b i j := by
  simp only [rankCost,rankGrid,Cache.grid,h,if_false,if_neg (by decide : (32:ℕ) ≠ 16)]

theorem weigh_wide (h : U ≠ 16) (s : Bool) (x b : ℕ) :
    Disjoint.weigh U s x b = Disjoint.weigh 32 false x b := by
  funext g
  simp only [Disjoint.weigh,price_wide h]

theorem score_wide (h : U ≠ 16) (q : ℕ) (Z : Sheet) (s : Bool) (x b c d : ℕ) :
    score q Z U s x b c d = score q Z 32 false x b c d := by
  simp only [score,Separate.costs,weigh_wide h]

theorem joint_wide (h : U ≠ 16) (q : ℕ) (Z : Sheet) (s t : Bool) (x y n m c d : ℕ) :
    joint q Z U s t x y n m c d = joint q Z 32 false false x y n m c d := by
  simp only [joint,weigh_wide h]

theorem tag_wide (h : U ≠ 16) (s : Bool) :
    tag U s = tag 32 false := by
  rw [tag,show Nat.beq U 16 = false from Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h)]
  rfl

theorem pair_wide (h : U ≠ 16) (s t : Bool) :
    pairTag U s t = pairTag 32 false false := by
  rw [pairTag,show Nat.beq U 16 = false from Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h)]
  rfl


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check each relevant tag and occupancy directly against the two verified expressions.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
open Fixed (all all_true)

def rowOne (q : ℕ) (Z : Sheet) (T : Book) (x b c d : ℕ) :=
  singleTrials fun U s => Nat.beq (readOne T U s x b c) (score q Z U s x b c d)

def checkSingle (q : ℕ) (Z : Sheet) (T : Book) (c : ℕ) :=
  all (min (limit q) (Nat.sub q c)) fun i => force (Nat.add i 1) fun a =>
    force (Nat.sub (Nat.sub q c) a) fun d =>
    all a fun j => force (Nat.add j 1) fun x =>
    force (Nat.sub a x) fun b => rowOne q Z T x b c d

def rowJoint (q : ℕ) (Z : Sheet) (T : Book) (x y n m h d : ℕ) :=
  trials fun U s t => Nat.beq (sheetJoint T U s t x y n m h d) (joint q Z U s t x y n m h d)

def checkCounts (q : ℕ) (Z : Sheet) (T : Book) (a b h d : ℕ) :=
  all (min a 3) fun i => force (Nat.add i 1) fun x =>
    all (min b (min 3 (Nat.sub 5 x))) fun j => force (Nat.add j 1) fun n =>
    force (Nat.sub a x) fun y => force (Nat.sub b n) fun m => rowJoint q Z T x y n m h d

def checkJoint (q : ℕ) (Z : Sheet) (T : Book) (h a : ℕ) :=
  all (min 5 (min (Nat.sub 8 a) (Nat.sub (Nat.sub q h) a))) fun j =>
    force (Nat.add j 1) fun b =>
    force (Nat.sub (Nat.sub (Nat.sub q h) a) b) fun d => checkCounts q Z T a b h d

structure Valid (q : ℕ) (Z : Sheet) (T : Book) : Prop where
  singles : ∀ c < q, checkSingle q Z T c = true
  joints : ∀ h ≤ depth q, ∀ a, 1 ≤ a → a ≤ 5 → checkJoint q Z T h a = true

variable {Z : Sheet} {T : Book}

theorem individual {x b c d : ℕ} (H : rowOne q Z T x b c d = true)
    (U : ℕ) (s : Bool) : readOne T U s x b c = score q Z U s x b c d := by
  obtain ⟨A,B⟩ := single_ok H s
  by_cases e : U = 16
  · subst U; exact Nat.beq_eq.mp A
  rw [readOne,tag_wide e,score_wide e]
  exact Nat.beq_eq.mp B

theorem together {x y n m h d : ℕ} (H : rowJoint q Z T x y n m h d = true)
    (U : ℕ) (s t : Bool) : sheetJoint T U s t x y n m h d = joint q Z U s t x y n m h d := by
  obtain ⟨A,B⟩ := trials_ok H s t
  by_cases e : U = 16
  · subst U; exact Nat.beq_eq.mp A
  rw [sheetJoint,pair_wide e,joint_wide e]
  exact Nat.beq_eq.mp B


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Lookup the monotone upper envelope on its exact feasible domain.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
open Fixed (all_true)
variable {Z : Sheet} {T : Book}

theorem Valid.single (V : Valid q Z T) (U : ℕ) (s : Bool) (x b c d : ℕ)
    (e : x+b+c+d=q) (hx : 0 < x) (hn : x+b ≤ limit q) :
    readOne T U s x b c = score q Z U s x b c d := by
  have E := V.singles c (by omega)
  rw [checkSingle] at E
  have K := all_true E (show x+b-1 < min (limit q) (Nat.sub q c) by simp only [Nat.sub_eq]; omega)
  simp only [force_eq,Nat.add_eq,Nat.sub_eq,show x+b-1+1=x+b by omega] at K
  have H := all_true K (show x-1 < x+b by omega)
  simp only [force_eq,Nat.add_eq,Nat.sub_eq,show x-1+1=x by omega,
    show x+b-x=b by omega,show q-c-(x+b)=d by omega] at H
  exact individual H U s

theorem maxTo_congr {f g : ℕ → ℕ} (m : ℕ) (H : ∀ i, i ≤ m → f i = g i) :
    maxTo f m = maxTo g m := by
  rw [maxTo_eq,maxTo_eq]
  exact le_antisymm (Separate.peak_le fun i hi => (H i hi).le.trans (le_peak g hi))
    (Separate.peak_le fun i hi => (H i hi).ge.trans (le_peak f hi))

theorem Valid.eqSingle (V : Valid q Z T) (U : ℕ) (s : Bool) (x b c d : ℕ)
    (e : x+b+c+d=q) (hx : 0 < x) (hn : x+b ≤ limit q) :
    sheetSingle T U s x b c d = Separate.price U s Z x b c d := by
  rw [← singleCost_eq q Z _ _ _ _ _ _ e,sheetSingle,singleCost]
  refine maxTo_congr b fun i hi => maxTo_congr c fun j hj => ?_
  exact V.single U s x i j _ (by omega) hx (by omega)


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Lookup every disjoint pair in the selected finite region.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Computed
variable {q U : ℕ} {a b : Marks q} {s t : Bool}


open Opening
open Pair54.Flow (force)
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)
open Live.High
open Live.Radix (force_eq)
open Fixed (all_true)
variable {Z : Sheet} {T : Book}

theorem Valid.eqJoint (V : Valid q Z T) (U : ℕ) (s t : Bool) (x y n m h d : ℕ)
    (e : x+y+n+m+h+d=q) (hx : 0 < x) (hn : 0 < n) (ha : x+y ≤ 5)
    (hb : n+m ≤ 5) (hk : x+y+n+m ≤ 8) (hp : x ≤ 3) (hr : n ≤ 3)
    (hv : x+n ≤ 5) (hh : h ≤ depth q) :
    sheetJoint T U s t x y n m h d = Disjoint.price U s t Z x y n m h d := by
  have E := V.joints h hh (x+y) (by omega) ha
  simp only [checkJoint,Nat.sub_eq] at E
  have A := all_true E (show n+m-1 < min 5 (min (8-(x+y)) (q-h-(x+y))) by omega)
  simp only [force_eq,Nat.add_eq,Nat.sub_eq,show n+m-1+1=n+m by omega,
    show q-h-(x+y)-(n+m)=d by omega,checkCounts] at A
  have B := all_true A (show x-1 < min (x+y) 3 by omega)
  simp only [force_eq,Nat.add_eq,Nat.sub_eq,show x-1+1=x by omega] at B
  have C := all_true B (show n-1 < min (n+m) (min 3 (5-x)) by omega)
  simp only [force_eq,Nat.add_eq,Nat.sub_eq,show n-1+1=n by omega,
    show x+y-x=y by omega,show n+m-n=m by omega] at C
  exact (together C U s t).trans (joint_eq q Z U s t x y n m h d e)


end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Prepare passive draws with directed rounding after each visitor.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed.Draft
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot)
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

abbrev Flights := Array (Array Mat)

def triangular (n : ℕ) (g : ℕ → ℕ → ℕ) : Mat :=
  (Array.range (n+1)).map fun i => (Array.range (n+1-i)).map fun j => g i j

def cell (v : Mat) (i j : ℕ) := (v[i]!)[j]!

def advance (c : Bool) (n : ℕ) (v : Mat) : Mat :=
  triangular n fun i j =>
    let a := cell v i j
    let b := cell v i (j+1)
    if c then lower (14*a+b+cell v (i+1) j) 16 else lower (7*a+b) 8

def draws (q : ℕ) (g : ℕ → ℕ → ℕ) : Flights := Id.run do
  let mut out := #[]
  let mut L := triangular q g
  for c in [:q+1] do
    let mut row := #[L]
    let mut k := L
    for d in [:q-c] do
      k := advance false (q-c-d-1) k
      row := row.push k
    out := out.push row
    if c < q then L := advance true (q-c-1) L
  return out

structure Costs where
  line : Array Flights
  square : Array Flights
  coefficients : Array Mat

def costs (M : Grid) : Elab.Command.CommandElabM Costs := do
  let coeff ← #[`Pair54.Row.Live.High.Cache.raw1,`Pair54.Row.Live.High.Cache.syn1,
    `Pair54.Row.Live.High.Cache.broad1].mapM loadGrid
  let xs := Array.range (min (limit M.q) M.q + 1)
  let a := xs.map fun x => draws (M.q-x) (M.far 0 x 0)
  let b := xs.map fun x => draws (M.q-x) fun i j => Id.run do
    let mut v := 0
    for k in [1:j+1] do v := max v (M.close 0 k x 0 i j)
    return v*v
  return ⟨a,b,coeff⟩

def row (v : Array Flights) (x h d : ℕ) := ((v[x]!)[h]!)[d]!

def inject (v : Mat) (u k i x : ℕ) : Mat :=
  v.modify u fun line => line.modify k fun z => z + (x <<< (512*i))

def mean (L : Costs) (u n x : ℕ) (g : ℕ → ℕ → ℕ) : ℕ := Id.run do
  let v := cell (L.coefficients[u]!) n x
  let mut z := 0
  for i in [:n+1] do
    for j in [:n+1-i] do
      let p := term v (Invoice.Fast.Draft.slot n i j)
      if p > 0 then z := z + p*g i j
  return lower z (2^176)

theorem data_range : singleSlot 10 0 = 90 ∧ Computed.slot 5 5 3 3 = 224 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed.Draft

-- 2026-12-19, Kasimir. Share the seven successive maxima over all admissible occupancies.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed.Draft
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot)
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def choices (m : ℕ) (g : ℕ → ℕ → ℕ) : Array ℕ := Id.run do
  let states := Array.range (m+1)
  let pairs := states.map fun n => Id.run do
    let mut z := 0
    for k in [:n/2+1] do
      let a := g k (n-k)
      let b := g (n-k) k
      z := max z (a*a+b*b)
    return z
  let mut v := Array.replicate (m+1) 0
  for _ in [:7] do
    v := states.map fun n => Id.run do
      let mut z := 0
      for k in [:n+1] do z := max z (pairs[k]!+v[n-k]!)
      return z
  return v

def distances (L : Costs) (h d count : ℕ) : Array Mat :=
  (Array.range (min 5 count+1)).map fun i =>
    (Array.range (min 5 count+1-i)).map fun j =>
      choices (min 5 (count-i-j)) fun k t => cell (row L.line i h d) k (j+t)

def nearby (L : Costs) (h d count : ℕ) : Array Mat :=
  (Array.range (min 5 count+1)).map fun i =>
    triangular (count-i) fun k t => up (cell (row L.square i h d) k t)

theorem charges_at_zero : choices 0 (fun _ _ => 1) = #[14] := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed.Draft

-- 2026-12-19, Kasimir. Propose all joint charges after integrating the shared and separate cases.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed.Draft
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot)
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

abbrev SharedRows := Array (Array (Array Mat))

def togetherRows (M : Grid) : SharedRows :=
  (Array.range (min 5 M.q+1)).map fun i =>
    (Array.range (min 5 (min 8 M.q-i)+1)).map fun k =>
      (draws (M.q-i-k) (M.together 0 0 i 0 k 0)).map fun layer => layer.map fun p => p[0]!

def table (P : SharedRows) (near away : Array Mat) (h d a b : ℕ) : Array (Array Mat) :=
  (Array.range (a+1)).map fun i =>
    (Array.range (a-i+1)).map fun j =>
      triangular b fun k l =>
        let same := cell (((P[i]!)[k]!)[h]!) d (j+l)
        let close := cell (near[i]!) l (j+k) * cell (near[k]!) j (l+i)
        let out := cell (away[i]!) j (b-k-l) * cell (away[k]!) l (a-i-j)
        same + close + up out

def both (M : Grid) (L : Costs) : Mat := Id.run do
  let mut out := Invoice.Fast.Draft.matrix 5 225
  let common := togetherRows M
  for h in [:min (depth M.q) (M.q-2)+1] do
    for cnt in [2:min 8 (M.q-h)+1] do
      let d := M.q-h-cnt
      let near := nearby L h d cnt
      let away := distances L h d cnt
      for a in [max 1 (cnt-5):min 5 (cnt-1)+1] do
        let b := cnt-a
        let v := table common near away h d a b
        for n in [1:min 3 b+1] do
          for u in [:5] do
            let left := u / 2
            let right := if u == 4 then 2 else u % 2
            let inner := triangular a fun i j => mean L right b n (cell ((v[i]!)[j]!))
            for x in [1:min a (min 3 (5-n))+1] do
              let z := mean L left a x (cell inner)
              out := inject out u (Computed.slot a b x n) h z
  return out

theorem pair_limits : pairTag 16 true true = 3 ∧ pairTag 32 false false = 4 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed.Draft

-- 2026-12-19, Kasimir. Tabulate the three separate charges with the same passive distribution.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed.Draft
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot)
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def tariff (v : Array Flights) (c d i j : ℕ) (linked : Bool) : ℕ := Id.run do
  let mut out := 0
  for r in [:d+1] do
    let mut z := 0
    for k in [:d-r+1] do
      z := max z (cell (row v i c k) 0 (j+r))
    out := max out (lower (4^r * (if linked then up z else z)) (5^r))
  return out

def separate (q : ℕ) (L : Costs) : Mat := Id.run do
  let mut out := Invoice.Fast.Draft.matrix 3 100
  for c in [:q] do
    for n in [1:min (limit q) (q-c) + 1] do
      let d := q-c-n
      let core := triangular n fun i j => tariff L.line c d i j false
      let far := triangular n fun i j =>
        lower (5^(n-i-j) * cell core i j) (4^(n-i-j))
      let linked := triangular n fun i j =>
        lower (5^(i+j) * tariff L.square c d i j true) (4^(i+j))
      for x in [1:n+1] do
        for u in [:3] do
          let a := mean L u n x (cell core)
          let b := mean L u n x (cell far)
          let e := mean L u n x (cell linked)
          let v := up (2 * (e*e + 6*a*a + b*b))
          out := inject out u (singleSlot x (n-x)) c v
  return out

theorem separate_range : limit 19 = 8 ∧ limit 23 = 9 ∧ limit 28 = 10 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed.Draft

-- 2026-12-19, Kasimir. Produce the two tables and certify their entries by groups of five.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed.Draft
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot)
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

elab "openingBook " src:ident singles:ident joints:ident q:num : command => do
  let name := `ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast ++ src.getId
  let M : Grid := ⟨q.getNat,false,false,false,← loadGrid name⟩
  let L ← costs M
  Pair54.Split.proofTable singles.getId ((separate M.q L).toList.map Array.toList)
  Pair54.Split.proofTable joints.getId ((both M L).toList.map Array.toList)

open Invoice.Fast (Sheet)
open Pair54.Flow (force)
open Pair54.Row.Live.Radix (force_eq)

noncomputable def checkBlock (q : ℕ) (Z : Sheet) (T : Book) (h : ℕ) :=
  Fixed.all 5 fun i => force (Nat.add i 1) (checkJoint q Z T h)

theorem validBy {q : ℕ} {Z : Sheet} {T : Book}
    (H : ∀ c < q, checkSingle q Z T c = true)
    (J : ∀ h ≤ depth q, checkBlock q Z T h = true) : Valid q Z T := by
  refine ⟨H,fun h hh a hs ha => ?_⟩
  have E := J h hh
  unfold checkBlock at E
  have A := Fixed.all_true E (show a-1 < 5 by omega)
  simpa only [force_eq,Nat.add_eq,show a-1+1 = a by omega] using A

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed.Draft

-- Opening checks in a faster form, proved equal to the forms above.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Pair54.Row
open Invoice.Fast (Card Sheet)
noncomputable section

namespace Computed
open Opening
open Pair54.Flow (force)
open Live.Radix (force_eq)
open Fixed (all)

def nearbyF (q : ℕ) (Z : Sheet) (x i j : ℕ) :=
  cond (Nat.ble (Nat.add (Nat.add x i) j) 8) (nearby q Z x i j)
    (cond (Nat.beq j 0) 0 (Invoice.Fast.root ((Card.front q Z).quoted 0 0 false ⟨x,0⟩ i j)))

theorem peak_flat {f : ℕ → ℕ} {C : ℕ} (h0 : f 0 = 0) (h : ∀ m, f (m+1) = C) :
    ∀ n, peak f n = cond (Nat.beq n 0) 0 C
  | 0 => by rw [peak,h0]; rfl
  | n+1 => by
    rw [peak,peak_flat h0 h n,h]
    cases n
    · exact Nat.zero_max C
    · exact max_self C

theorem nearbyF_eq (q : ℕ) (Z : Sheet) (x i j : ℕ) : nearbyF q Z x i j = nearby q Z x i j := by
  rw [nearbyF]
  cases e : Nat.ble (Nat.add (Nat.add x i) j) 8
  · rw [nearby,maxTo_eq,peak_flat (C := Invoice.Fast.root
      ((Card.front q Z).quoted 0 0 false ⟨x,0⟩ i j)) rfl]
    · rfl
    intro m
    have : ¬ x+i+j ≤ 8 := fun h => by
      rw [show Nat.add (Nat.add x i) j = x+i+j from rfl,Nat.ble_eq_true_of_le h] at e; cases e
    simp only [Card.main,Card.menu,Card.arm,Card.close,Card.front,this,if_false,
      Nat.add_one_ne_zero,Bool.false_eq_true]
  · rfl

def raisedF (g : ℕ → ℕ → ℕ) (j d : ℕ) :=
  maxTo (fun r => force (Nat.add j r) fun y => Separate.scale 4 5 r
    (force (Nat.sub d r) (maxTo fun k => g k y))) d

theorem raisedF_eq (g : ℕ → ℕ → ℕ) (j d : ℕ) :
    raisedF g j d = raised (fun r k => g k (Nat.add j r)) d := by
  simp only [raisedF,raised,force_eq]

def frontF (q : ℕ) (Z : Sheet) (c d x j : ℕ) := raisedF (fun k y => innerFar q Z c k x 0 y) j d

def closeF (q : ℕ) (Z : Sheet) (h d x i j : ℕ) :=
  force x fun a => root (pass (fun b u => square (nearbyF q Z a b u)) h d i j)

def distanceF (q : ℕ) (Z : Sheet) (h d x j : ℕ) := raisedF (fun k y => closeF q Z h k x 0 y) j d

def scoreF (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ) :=
  force c fun h => force d fun n => length
    (Separate.costs U s x b (frontF q Z h n) (distanceF q Z h n))

theorem frontF_eq : frontF = front := by
  funext q Z c d x j
  simp only [frontF,front,raisedF_eq]

theorem distanceF_eq : distanceF = distance := by
  have C : closeF = close := by
    funext q Z h d x i j
    simp only [closeF,close,nearbyF_eq]
    rfl
  funext q Z h d x j
  simp only [distanceF,distance,raisedF_eq,C]

theorem scoreF_eq : scoreF = score := by
  funext q Z U s x b c d
  simp only [scoreF,score,frontF_eq,distanceF_eq]

-- The single-row check with `force`, `cond`, `ite` and instance arithmetic written
-- out in its inner loops (`Nat.rec`, `Bool.rec`, `Nat.*`): fewer kernel unfoldings per step. Each
-- written form is proved equal to the old one by `rw` / `simp only` with lemmas that are not `rfl`
-- lemmas between whole bodies. `checkSingleF` below uses `scoreS`.
section
open Live.High
open _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint (Amount)

theorem fwS (x : ℕ) (g : ℕ → ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i _ => g i) (Nat.add x 1) = g x := rfl

theorem brwS {α : Type} (c : Bool) (a b : α) :
    Bool.rec (motive := fun _ => α) b a c = cond c a b := by cases c <;> rfl

def maxToS (f : ℕ → ℕ) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun i z =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun x _ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y _ => Bool.rec (motive := fun _ => ℕ) x y (Nat.ble x y))
        (Nat.add (Nat.rec (motive := fun _ => ℕ) 0 (fun j _ => f j) (Nat.add (Nat.add i 1) 1)) 1))
      (Nat.add z 1)) n

theorem maxToS_eq (f : ℕ → ℕ) (n : ℕ) : maxToS f n = maxTo f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Bool.rec (motive := fun _ => ℕ) (maxToS f n) (f (Nat.add n 1))
        (Nat.ble (maxToS f n) (f (Nat.add n 1))) =
      force (maxTo f n) fun x => force (force (Nat.add n 1) f) (larger x)
    rw [ih, force_eq, force_eq, force_eq, brwS, larger]

theorem maxToS_fun : maxToS = maxTo := by
  funext f n; exact maxToS_eq f n

def lowS (v : Up.Table) (n : ℕ) : Up.Table :=
  Nat.rec (motive := fun _ => Up.Table) v (fun _ f a b e =>
    Nat.div (Nat.add (Nat.add (Nat.add
      (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => f a u e) (Nat.add (Nat.add b 1) 1))
      (Nat.mul 1 (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => f a b u) (Nat.add (Nat.add e 1) 1))))
      (Nat.mul 14 (f a b e))) 15) 16) n

theorem lowS_eq (v : Up.Table) (n : ℕ) : lowS v n = Cache.low 1 16 v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a b e
    change Nat.div (Nat.add (Nat.add (Nat.add
      (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => lowS v n a u e) (Nat.add (Nat.add b 1) 1))
      (Nat.mul 1 (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => lowS v n a b u) (Nat.add (Nat.add e 1) 1))))
      (Nat.mul 14 (lowS v n a b e))) 15) 16 =
      Nat.div (Nat.add (Nat.add (Nat.add
      (force (Nat.add b 1) (fun u => Cache.low 1 16 v n a u e))
      (Cache.times 1 (force (Nat.add e 1) (Cache.low 1 16 v n a b))))
      (Nat.mul (Nat.sub 16 (Nat.add 1 1)) (Cache.low 1 16 v n a b e)))
      (Nat.sub 16 1)) 16
    rw [fwS, fwS, ih, force_eq, force_eq, Cache.times_eq]
    rfl

def outsideS (v : Up.Table) (n : ℕ) : Up.Table :=
  Nat.rec (motive := fun _ => Up.Table) v (fun _ f a b e =>
    Nat.div (Nat.add (Nat.add
      (Nat.mul 2 (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => f a b u) (Nat.add (Nat.add e 1) 1)))
      (Nat.mul 14 (f a b e))) 15) 16) n

theorem outsideS_eq (v : Up.Table) (n : ℕ) : outsideS v n = Cache.outside 2 16 v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a b e
    change Nat.div (Nat.add (Nat.add
      (Nat.mul 2 (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => outsideS v n a b u) (Nat.add (Nat.add e 1) 1)))
      (Nat.mul 14 (outsideS v n a b e))) 15) 16 =
      Nat.div (Nat.add (Nat.add
      (Nat.mul 2 (force (Nat.add e 1) (Cache.outside 2 16 v n a b)))
      (Nat.mul (Nat.sub 16 2) (Cache.outside 2 16 v n a b e)))
      (Nat.sub 16 1)) 16
    rw [fwS, ih, force_eq]

def passS (g : Amount) (h d i j : ℕ) :=
  force h fun c => force d fun n => force i fun b => force j fun y =>
    outsideS (lowS (fun _ x t => g x t) c) n 0 b y

theorem passS_eq : passS = pass := by
  funext g h d i j
  simp only [passS, pass, lowS_eq, outsideS_eq]

def termS (w x : ℕ) := Bool.rec (motive := fun _ => ℕ) (Nat.mul w x) 0 (Nat.beq w 0)

theorem termS_eq (w x : ℕ) : termS w x = Up.term w x := by
  cases w <;> rfl

def weighS (U : ℕ) (s : Bool) (x b : ℕ) (g : Amount) :=
  Fixed.crop rankDen (Up.plus (x+b+1) fun i => Up.plus (x+b+1-i) fun j =>
    termS (rankCost U s true 1 x b i j) (g i j))

theorem weighS_eq : weighS = _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint.weigh := by
  funext U s x b g
  simp only [weighS, _root_.ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Disjoint.weigh, termS_eq]

def scaleS (a b k n : ℕ) := Nat.div (Nat.add (Nat.mul (Nat.pow a k) n) (Nat.sub (Nat.pow b k) 1)) (Nat.pow b k)

theorem scaleS_eq : scaleS = Separate.scale := by
  funext a b k n
  simp only [scaleS, Separate.scale, Fixed.crop, Nat.pow_eq, Nat.mul_eq]

def costsS (U : ℕ) (s : Bool) (x b : ℕ) (L M : Amount) : Separate.Costs :=
  ⟨weighS U s x b L,
   weighS U s x b (fun i j => scaleS 5 4 (x+b-i-j) (L i j)),
   weighS U s x b (fun i j => scaleS 5 4 (i+j) (M i j))⟩

theorem costsS_eq : costsS = Separate.costs := by
  funext U s x b L M
  simp only [costsS, Separate.costs, weighS_eq, scaleS_eq]

def squareS (x : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun n _ => Nat.mul n n) (Nat.add x 1)

theorem squareS_eq : squareS = square := by
  funext x
  rw [squareS, square, fwS, force_eq]

def lengthS (k : Separate.Costs) :=
  root (Nat.mul 2 (Nat.add (Nat.add (squareS k.near) (Nat.mul 6 (squareS k.core))) (squareS k.far)))

theorem lengthS_eq : lengthS = length := by
  funext k
  simp only [lengthS, length, squareS_eq]

def raisedS (g : ℕ → ℕ → ℕ) (j d : ℕ) :=
  maxToS (fun r => force (Nat.add j r) fun y => scaleS 4 5 r
    (force (Nat.sub d r) (maxToS fun k => g k y))) d

theorem raisedS_eq : raisedS = raisedF := by
  funext g j d
  simp only [raisedS, raisedF, maxToS_fun, scaleS_eq]

def frontS (q : ℕ) (Z : Sheet) (c d x j : ℕ) :=
  raisedS (fun k y => force x fun a => passS (Opening.farPrice q Z a) c k 0 y) j d

theorem frontS_eq : frontS = frontF := by
  funext q Z c d x j
  simp only [frontS, frontF, innerFar, raisedS_eq, passS_eq]

def nearbyS (q : ℕ) (Z : Sheet) (x i j : ℕ) :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ)
      (Invoice.Fast.root ((Card.front q Z).quoted 0 0 false ⟨x,0⟩ i j)) 0 (Nat.beq j 0))
    (maxToS (fun m => (Invoice.Fast.Card.main q Z).left.close m ⟨x,0⟩ i j) j)
    (Nat.ble (Nat.add (Nat.add x i) j) 8)

theorem nearbyS_eq : nearbyS = nearbyF := by
  funext q Z x i j
  rw [nearbyS, nearbyF, brwS, brwS, nearby, maxToS_eq]

def closeS (q : ℕ) (Z : Sheet) (h d x i j : ℕ) :=
  force x fun a => root (passS (fun b u => squareS (nearbyS q Z a b u)) h d i j)

def distanceS (q : ℕ) (Z : Sheet) (h d x j : ℕ) := raisedS (fun k y => closeS q Z h k x 0 y) j d

theorem distanceS_eq : distanceS = distanceF := by
  funext q Z h d x j
  simp only [distanceS, distanceF, closeS, closeF, raisedS_eq, passS_eq, squareS_eq, nearbyS_eq]

def scoreS (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ) :=
  force c fun h => force d fun n => lengthS
    (costsS U s x b (frontS q Z h n) (distanceS q Z h n))

theorem scoreS_eq : scoreS = scoreF := by
  funext q Z U s x b c d
  simp only [scoreS, scoreF, lengthS_eq, costsS_eq, frontS_eq, distanceS_eq]

end

def checkSingleF (q : ℕ) (Z : Sheet) (T : Book) (c : ℕ) :=
  all (min (limit q) (Nat.sub q c)) fun i => force (Nat.add i 1) fun a =>
    force (Nat.sub (Nat.sub q c) a) fun d =>
    all a fun j => force (Nat.add j 1) fun x =>
    force (Nat.sub a x) fun b => singleTrials fun U s =>
      Nat.beq (readOne T U s x b c) (scoreS q Z U s x b c d)

theorem checkSingleF_eq : checkSingleF = checkSingle := by
  funext q Z T c
  simp only [checkSingleF,checkSingle,rowOne,scoreS_eq,scoreF_eq]

end Computed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
