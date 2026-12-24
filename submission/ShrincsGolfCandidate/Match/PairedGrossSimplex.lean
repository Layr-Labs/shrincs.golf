import ShrincsGolfCandidate.Match.PairedGrossDraft
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Package one fully checked front or rear band of active tables.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

abbrev BatchLine := Fin 2 → Fin 2 → Bool → Batch

def channel (a b c d e f g h : Batch) : BatchLine := fun s t z =>
  cond (Nat.beq s.val 0)
    (cond (Nat.beq t.val 0) (cond z b a) (cond z d c))
    (cond (Nat.beq t.val 0) (cond z f e) (cond z h g))

theorem channel_ok (P : Fin 2 → Fin 2 → Bool → Batch → Prop)
    {a b c d e f g h : Batch} (A : P 0 0 false a) (B : P 0 0 true b)
    (C : P 0 1 false c) (D : P 0 1 true d)
    (E : P 1 0 false e) (F : P 1 0 true f)
    (G : P 1 1 false g) (H : P 1 1 true h) :
    ∀ s t z, P s t z (channel a b c d e f g h s t z) := by
  intro s t z
  have two (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  rcases two s with rfl|rfl <;> rcases two t with rfl|rfl <;> cases z
  exacts [A,B,C,D,E,F,G,H]

structure SameBand (rear : Bool) (y : Fin 8) where
  rows : BatchLine
  ok : ∀ s t b, checkSame rear s t y b (rows s t b) = true

structure TwoBand (rear : Bool) (y : Fin 8) where
  rows : BatchLine
  ok : ∀ s t b, checkTwo rear s t y b (rows s t b) = true

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify sparse unsigned arrays by adding back the negative part.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 400000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

abbrev Sparse := List (List ℕ)

def decode (l : List ℕ) : Poly :=
  l.map fun x => ((x%4096,0),x/4096)

def packList (l : List ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ n =>
    Nat.add n (Nat.shiftLeft (Nat.shiftRight x 12) (Nat.mul 96 (Nat.land x 4095)))) l

def massList (l : List ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ n =>
    Nat.add n (Nat.shiftRight x 12)) l

theorem packList_eq (l : List ℕ) : packList l = packed base (decode l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change packList l + (x >>> 12 <<< (96*(x &&& (2^12-1)))) = _
    rw [ih,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
      pow_mul,add_comm]
    simp [packed,decode,coeff,index,base]

theorem massList_eq (l : List ℕ) : massList l = total (decode l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change massList l + (x >>> 12) = _
    rw [ih,Nat.shiftRight_eq_div_pow,add_comm]
    rfl

def checkSparse (p n : Batch) (v : Sparse) :=
  allBelow 64 fun i =>
    let l := v.getD i []
    Nat.ble (massList l) (2^94) &&
      Nat.beq (p.getD i 0) (Nat.add (n.getD i 0) (packList l))

theorem checkSparse_get {p n : Batch} {v : Sparse} (h : checkSparse p n v = true)
    {i : ℕ} (hi : i < 64) :
    total (decode (v.getD i [])) ≤ 2^94 ∧
      p.getD i 0 = n.getD i 0 + packed base (decode (v.getD i [])) := by
  have E := allBelow_get h hi
  rw [← massList_eq,← packList_eq]
  exact ⟨Nat.ble_eq.mp (Bool.and_eq_true_iff.mp E).1,
    Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp E).2⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Package one sparse array with both checked signed parts for every target order.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 360000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

abbrev Net := Fin 2 → Fin 2 → Sparse

def quartet (a c e g : Sparse) : Net := fun s t =>
  cond (Nat.beq s.val 0) (cond (Nat.beq t.val 0) a c) (cond (Nat.beq t.val 0) e g)

theorem quartet_ok {a b c d e f g h : Batch} {p q r u : Sparse}
    (A : checkSparse a b p = true) (B : checkSparse c d q = true)
    (C : checkSparse e f r = true) (D : checkSparse g h u = true) :
    ∀ s t, checkSparse (channel a b c d e f g h s t false)
      (channel a b c d e f g h s t true) (quartet p q r u s t) = true := by
  intro s t
  have two (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  rcases two s with rfl|rfl <;> rcases two t with rfl|rfl
  exacts [A,B,C,D]

structure SameBook (rear : Bool) (y : Fin 8) where
  band : SameBand rear y
  net : Net
  ok : ∀ s t, checkSparse (band.rows s t false) (band.rows s t true) (net s t) = true

structure TwoBook (rear : Bool) (y : Fin 8) where
  band : TwoBand rear y
  net : Net
  ok : ∀ s t, checkSparse (band.rows s t false) (band.rows s t true) (net s t) = true

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Recover a rational price from checked packed array equality.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def bounded (P : Poly) := ∀ p ∈ P, index p.1 < 4096

theorem bounded_decode (l : List ℕ) : bounded (decode l) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  simpa [index] using Nat.mod_lt i (by decide : 0 < 4096)

theorem restore_pay {P : Poly} (h : bounded P) (g : ℕ → ℚ) :
    ∑ i ∈ range 4096, (atPower P i : ℚ) * g i = pay P (fun p => g (index p)) := by
  induction P with
  | nil => simp [atPower,coeff,pay]
  | cons a P ih =>
    have H := h a (by simp)
    specialize ih fun x hx => h _ (List.mem_cons_of_mem _ hx)
    simp only [atPower,coeff,pay,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at ih ⊢
    rw [sum_add_distrib,ih]
    rw [sum_eq_single_of_mem (index a.1) (mem_range.mpr H)]
    · simp
    intro i _ ne
    simp [ne]

theorem bounded_sum {P Q : Poly} (hp : bounded P) (hq : bounded Q) :
    bounded (P++Q) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hp a) (hq a)

theorem recover_pay {P Q : Poly} (hp : bounded P) (hq : bounded Q)
    (u : total P < base) (v : total Q < base)
    (e : packed base P = packed base Q) (g : ℕ → ℚ) :
    pay P (fun p => g (index p)) = pay Q (fun p => g (index p)) := by
  rw [← restore_pay hp,← restore_pay hq]
  refine sum_congr rfl fun i _ => ?_
  rw [← unpack u,← unpack v,e]

theorem mass_limit (rear : Bool) (s t : Fin 2) (y : Fin 8) (cs : List Kind)
    (b : Bool) (h : cs.length ≤ 6) : total (combinedGrid rear s t y cs b) ≤ 2^94 := by
  refine le_trans (roll_total _ _ (m := 64*meter cs.length)
    (fun l hl => by rw [← hl]; exact located_total _ _ _ _ _ _)) ?_
  calc
    _ ≤ 8^6 * (64 * meter 6) := by unfold meter; gcongr <;> norm_num
    _ ≤ _ := by decide

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Replace both signed packed arrays by the checked sparse unsigned array.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def agrees (rear : Bool) (s t : Fin 2) (y : Fin 8) (cs : List Kind)
    (l : List ℕ) :=
  total (decode l) ≤ 2^94 ∧
  grid rear s t y false cs = grid rear s t y true cs + packed base (decode l)

theorem agrees.value_eq {rear : Bool} {s t : Fin 2} {y : Fin 8} {cs : List Kind}
    {l : List ℕ} (h : agrees rear s t y cs l) (hc : cs.length ≤ 6) (g : ℕ → ℚ) :
    value (combinedGrid rear s t y cs) (fun p => g (index p)) =
      pay (decode l) (fun p => g (index p)) := by
  let A := combinedGrid rear s t y cs
  have B (b) : bounded (A b) := fun p hp =>
    (combinedGrid_grid _ _ _ _ _ b hc p hp).trans (by decide)
  have V : total (A true ++ decode l) < base := by
    rw [total_append]
    exact lt_of_le_of_lt (Nat.add_le_add (mass_limit _ _ _ _ _ true hc) h.1) (by decide)
  have E : packed base (A false) = packed base (A true ++ decode l) := by
    rw [packed_append,grid_eq,grid_eq]
    exact h.2
  have R := recover_pay (B false) (bounded_sum (B true) (bounded_decode l))
    (combinedGrid_total _ _ _ _ _ false hc) V E g
  rw [pay_append] at R
  change pay (A false) _ - pay (A true) _ = _
  rw [R,add_sub_cancel_left]

theorem agrees.price {rear : Bool} {s t : Fin 2} {y : Fin 8} {cs : List Kind}
    {l : List ℕ} (h : agrees rear s t y cs l) (hc : cs.length ≤ 6)
    (i j : ℕ) (g : Price2) :
    tableValue rear s t i j cs y g =
      pay (decode l) (fun p => schedule rear i j g (index p)) /
      (8^cs.length * meter cs.length * orderWeight rear cs i j) := by
  rw [table_quote _ _ _ _ _ _ _ _ hc,h.value_eq hc]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify every positive-direct entry in the shared sparse tables.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def SameBook.pick {rear : Bool} {y : Fin 8} (B : SameBook rear y)
    (s t : Fin 2) (a z : ℕ) := (B.net s t).getD (slot false a a z) []

def TwoBook.pick {rear : Bool} {y : Fin 8} (B : TwoBook rear y)
    (s t : Fin 2) (a c z : ℕ) := (B.net s t).getD (slot true a c z) []

theorem SameBook.valid {rear : Bool} {y : Fin 8} (B : SameBook rear y)
    (s t : Fin 2) (hy : y ≠ 0) {a z : ℕ} (ha : 0 < a) (n : a+z ≤ 6) :
    agrees rear s t y (jointLine 0 a a z) (B.pick s t a z) := by
  have H : slot false a a z < 64 := by simp [slot]; omega
  rw [agrees,checkSame_eq (B.band.ok s t false) hy ha n,
    checkSame_eq (B.band.ok s t true) hy ha n]
  exact checkSparse_get (B.ok s t) H

theorem TwoBook.valid {rear : Bool} {y : Fin 8} (B : TwoBook rear y)
    (s t : Fin 2) {a c z : ℕ} (ha : 0 < a) (hc : 0 < c) (n : a+c+z ≤ 4) :
    agrees rear s t y (jointLine 1 a c (c+z)) (B.pick s t a c z) := by
  have H : slot true a c z < 64 := by simp [slot]; omega
  rw [agrees,checkTwo_eq (B.band.ok s t false) ha hc n,
    checkTwo_eq (B.band.ok s t true) ha hc n]
  exact checkSparse_get (B.ok s t) H

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Count retained orders and combine the three common denominators.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def selectors (i j : ℕ) (cs : List Kind) :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun x y => cond (Nat.beq i x && Nat.beq j y) 1 0)
    (fun c _ r x y =>
      Nat.add (r (x+if c.1 = 0 then 1 else 0) (y+if c.2 = 0 then 1 else 0)) (r x y)) cs

def samples (rear : Bool) (cs : List Kind) (i j : ℕ) :=
  cond rear (selectors i j cs 0 0) (2^cs.length)

theorem selectors_eq (i j : ℕ) (cs : List Kind) (x y : ℕ) :
    drawCoins (cs.map rawCoin) (sameCount i j) x y =
      Fixed.val (2^cs.length) (selectors i j cs x y) := by
  induction cs generalizing x y with
  | nil =>
    simp [drawCoins,sameCount,Fixed.val,selectors,cond_eq_ite,Nat.beq_eq]
  | cons c cs ih =>
    let a := x+if c.1 = 0 then 1 else 0
    let b := y+if c.2 = 0 then 1 else 0
    let u := drawCoins (cs.map rawCoin) (sameCount i j)
    change ((1:ℚ)*u a b + 1*u x y)/2 =
      Fixed.val (2^(cs.length+1)) (selectors i j cs a b + selectors i j cs x y)
    unfold u
    rw [ih,ih]
    simp only [one_mul,Fixed.val,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ,
      ← add_div,← div_mul_eq_div_div]

theorem samples_eq (rear : Bool) (cs : List Kind) (i j : ℕ) :
    orderWeight rear cs i j = Fixed.val (2^cs.length) (samples rear cs i j) := by
  cases rear
  · simp [orderWeight,samples,Fixed.val]
  exact selectors_eq _ _ _ _ _

def divisor (rear : Bool) (cs : List Kind) (i j : ℕ) :=
  4^cs.length * meter cs.length * samples rear cs i j

theorem divisor_eq (rear : Bool) (cs : List Kind) (i j : ℕ) :
    8^cs.length * (meter cs.length : ℚ) * orderWeight rear cs i j =
      (divisor rear cs i j : ℚ) := by
  rw [samples_eq,divisor,Fixed.val]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have E : (8:ℚ)^cs.length = 4^cs.length * 2^cs.length := by
    rw [← mul_pow]; norm_num
  rw [E]
  field_simp

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Price a sparse paired board with a single directed integer division.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 220000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

abbrev Coins := Prefix → Prefix → ℕ

def unit (rear : Bool) (i j : ℕ) (u : Coins) (z : ℕ) :=
  let k := z / 49 % 7
  let l := z / 343
  let a := z % 7
  let c := z / 7 % 7
  cond rear (cond (Nat.beq i a && Nat.beq j c) (u ⟨k,0⟩ ⟨l,0⟩) 0)
    (u ⟨k,a⟩ ⟨l,c⟩)

def dot (rear : Bool) (i j : ℕ) (u : Coins) (w : List ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ n =>
    Nat.add n (Nat.mul (Nat.shiftRight x 12)
      (unit rear i j u (Nat.land x 4095)))) w

def quote (rear : Bool) (i j : ℕ) (cs : List Kind) (u : Coins) (w : List ℕ) :=
  Fixed.crop (divisor rear cs i j) (dot rear i j u w)

variable {u : Coins} {g : Price2} {d : ℕ}

theorem unit_le (h : ∀ a c, g a c ≤ Fixed.val d (u a c))
    (rear : Bool) (i j z : ℕ) :
    schedule rear i j g z ≤ Fixed.val d (unit rear i j u z) := by
  cases rear
  · exact h _ _
  simp only [schedule,orderFee,unit,if_true,cond_eq_ite,Bool.and_eq_true,Nat.beq_eq]
  split
  · exact h _ _
  rw [Fixed.zero]

theorem dot_cons (rear : Bool) (i j : ℕ) (u : Coins) (x : ℕ) (w : List ℕ) :
    dot rear i j u (x::w) =
      dot rear i j u w + (x/4096)*unit rear i j u (x%4096) := by
  have E : Nat.land x 4095 = x%4096 :=
    Nat.and_two_pow_sub_one_eq_mod x 12
  have H : Nat.shiftRight x 12 = x/4096 := Nat.shiftRight_eq_div_pow x 12
  simp only [dot,E,H]
  rfl

theorem pay_cons (f : ℕ → ℚ) (x : ℕ) (w : List ℕ) :
    pay (decode (x::w)) (fun p => f (index p)) =
    ((x/4096 : ℕ):ℚ) * f (x%4096) + pay (decode w) (fun p => f (index p)) := by
  simp only [pay,decode,List.map_cons,List.sum_cons,index,Nat.mul_zero,Nat.add_zero]

theorem dot_le (h : ∀ a c, g a c ≤ Fixed.val d (u a c))
    (rear : Bool) (i j : ℕ) (w : List ℕ) :
    pay (decode w) (fun p => schedule rear i j g (index p)) ≤
      Fixed.val d (dot rear i j u w) := by
  induction w with
  | nil => exact (Fixed.zero _).symm.le
  | cons x w ih =>
    rw [pay_cons,dot_cons,Fixed.add,add_comm (Fixed.val _ (dot _ _ _ _ _)),← Fixed.scale]
    exact add_le_add (mul_le_mul_of_nonneg_left (unit_le h _ _ _ _) (by positivity)) ih

theorem agrees.quote_le {rear : Bool} {s t : Fin 2} {y : Fin 8} {cs : List Kind}
    {l : List ℕ} (H : agrees rear s t y cs l) (hc : cs.length ≤ 6)
    (h : ∀ a c, g a c ≤ Fixed.val d (u a c)) (i j : ℕ) :
    tableValue rear s t i j cs y g ≤ Fixed.val d (quote rear i j cs u l) := by
  rw [H.price hc,divisor_eq]
  by_cases e : divisor rear cs i j = 0
  · rw [e,Nat.cast_zero,div_zero]
    exact Fixed.nn _ _
  refine (div_le_div_of_nonneg_right (dot_le h _ _ _ _) (by positivity)).trans ?_
  have A := Fixed.rounded (Nat.pos_of_ne_zero e) d (dot rear i j u l)
  simpa only [quote,Fixed.val,Nat.cast_mul,mul_comm (divisor rear cs i j : ℚ),
    ← div_mul_eq_div_div] using A

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Turn the shared active histogram library into the three unequal-leaf charges.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 390000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

structure Library (rear : Bool) where
  same1 : SameBook rear 1
  same2 : SameBook rear 2
  same4 : SameBook rear 4
  two0 : TwoBook rear 0
  two1 : TwoBook rear 1
  two2 : TwoBook rear 2
  two4 : TwoBook rear 4

def billSame {r : Bool} (B : Library r) (s t : Fin 2) (x a z : ℕ) (u : Coins) :=
  let f := quote r x x (jointLine 0 a a z) u
  f (B.same1.pick s t a z) + 2*f (B.same2.pick s t a z) + 4*f (B.same4.pick s t a z)

def billTwo {r : Bool} (B : Library r) (s t : Fin 2) (x y a c z : ℕ) (u v : Coins) :=
  let cs := jointLine 1 a c (c+z)
  let f := quote r x y cs u
  quote r x y cs v (B.two0.pick s t a c z) +
    (f (B.two1.pick s t a c z) + 2*f (B.two2.pick s t a c z) + 4*f (B.two4.pick s t a c z))

theorem blend {d a b c : ℕ} {u v w : ℚ}
    (h : u ≤ Fixed.val d a) (j : v ≤ Fixed.val d b) (k : w ≤ Fixed.val d c) :
    u+2*v+4*w ≤ Fixed.val d (a+2*b+4*c) := by
  rw [Fixed.add,Fixed.add,← Fixed.scale,← Fixed.scale]
  norm_num
  gcongr

theorem same_le {r : Bool} (B : Library r) (s t : Fin 2) (x : ℕ)
    (p : Live.Pop) (ha : 0 < p 0) (hn : p 0+p 1 ≤ 6)
    {d : ℕ} {g : Price2} {u : Coins} (h : ∀ a c, g a c ≤ Fixed.val d (u a c)) :
    exactApart 0 r s t x x p p g ≤ Fixed.val d (billSame B s t x (p 0) (p 1) u) := by
  have E : (jointLine 0 (p 0) (p 0) (p 1)).length ≤ 6 := by
    simpa [jointLine,lineup] using hn
  exact blend ((B.same1.valid s t (by decide) ha hn).quote_le E h _ _)
    ((B.same2.valid s t (by decide) ha hn).quote_le E h _ _)
    ((B.same4.valid s t (by decide) ha hn).quote_le E h _ _)

theorem two_le {r : Bool} (B : Library r) (s t : Fin 2) (x y : ℕ)
    (p q : Live.Pop) {z : ℕ} (hz : p 1 = q 0 + z)
    (ha : 0 < p 0) (hc : 0 < q 0) (hn : p 0+p 1 ≤ 4)
    {d : ℕ} {g f : Price2} {u v : Coins}
    (h : ∀ a c, g a c ≤ Fixed.val d (u a c))
    (k : ∀ a c, f a c ≤ Fixed.val d (v a c)) :
    tableValue r s t x y (jointLine 1 (p 0) (q 0) (p 1)) 0 f +
    exactApart 1 r s t x y p q g ≤ Fixed.val d (billTwo B s t x y (p 0) (q 0) z u v) := by
  have H : p 0+q 0+z ≤ 4 := by omega
  have E : (jointLine 1 (p 0) (q 0) (q 0+z)).length ≤ 6 := by
    simp [jointLine,lineup]
    omega
  rw [exactApart,hz,billTwo]
  rw [Fixed.add]
  exact add_le_add ((B.two0.valid s t ha hc H).quote_le E k _ _)
    (blend ((B.two1.valid s t ha hc H).quote_le E h _ _)
      ((B.two2.valid s t ha hc H).quote_le E h _ _)
      ((B.two4.valid s t ha hc H).quote_le E h _ _))

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Average retained order marks before the unconstrained two-address count.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Row.Live.High.Cache.Paired (binomial)

def coinMean (rear : Bool) (g : Prefix → ℚ) (n : ℕ) :=
  if rear then g ⟨n,0⟩ else binomial (fun j => g ⟨n,j⟩) n 0

theorem bin_move (f : ℕ → ℚ) (n i : ℕ) :
    binomial (fun j => f (j+1)) n i = binomial f n (i+1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [binomial] at *
    rw [ih,ih]

theorem coin_bump (r : Bool) (g : Prefix → ℚ) (n : ℕ) :
    umean (Fin 2) (fun d => coinMean r (fun k => g (k.bump r d)) n) =
      coinMean r g (n+1) := by
  cases r
  · simp only [umean,Fin.sum_univ_two,Fintype.card_fin,Nat.cast_ofNat,coinMean,
      Prefix.bump,Bool.false_eq_true,if_false,if_true,show (1:Fin 2) ≠ 0 by decide,Nat.add_zero]
    rw [bin_move (fun j => g ⟨n+1,j⟩),add_comm]
    rfl
  exact umean_const (Fin 2) (g ⟨n+1,0⟩)

def triple : ℕ → (ℕ → ℕ → ℚ) → ℚ
  | 0,f => f 0 0
  | n+1,f => (6 * triple n f + triple n (fun i j => f (i+1) j) +
      triple n (fun i j => f i (j+1))) / 8

theorem triple_mean (n : ℕ) (f : Fin 2 → ℕ → ℕ → ℚ) :
    umean (Fin 2) (fun z => triple n (f z)) =
      triple n (fun i j => umean (Fin 2) (fun z => f z i j)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [triple,div_eq_mul_inv,umean_mul_right,umean_add,umean_mul_left,ih]

theorem bare_triple (r : Bool) (n : ℕ) (f g : Prefix → ℚ) :
    bare r n (fun k l => f k * g l) =
      triple n (fun i j => coinMean r f i * coinMean r g j) := by
  induction n generalizing f g with
  | zero => cases r <;> rfl
  | succ n ih =>
    simp only [bare,ih,triple_mean,umean_mul_left,umean_mul_right,coin_bump,triple]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Convolve the two distinct hit counts by the binomial recursion.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Fixed (roll urn)
open Pair54.Flow (force)

def tri (f g : ℕ → ℕ) (n i j : ℕ) :=
  roll (n+1) fun k => force (n-k) fun m =>
    Pair54.Flow.choose n k * f (i+k) * urn 6 g m j

theorem bin_step (n : ℕ) (F : ℕ → ℕ) :
    ∑ k ∈ range (n+1+1), (n+1).choose k * F k =
      ∑ k ∈ range (n+1), n.choose k * (F k + F (k+1)) := by
  have E := sum_range_succ' (fun k => n.choose k * F k) (n+1)
  rw [sum_range_succ _ (n+1),Nat.choose_eq_zero_of_lt (by omega : n < n+1),
    zero_mul,add_zero,Nat.choose_zero_right] at E
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.choose_succ_succ,add_mul,mul_add,sum_add_distrib]
  rw [E]
  simp only [Nat.succ_eq_add_one]
  omega

theorem tri_eq (f g : ℕ → ℕ) (n i j : ℕ) :
    tri f g n i j =
      ∑ k ∈ range (n+1), n.choose k * (f (i+k) * urn 6 g (n-k) j) := by
  simp only [tri,Fixed.roll_eq,Live.Radix.force_eq,Live.Radix.choose_eq,mul_assoc]

theorem tri_step (f g : ℕ → ℕ) (n i j : ℕ) :
    tri f g (n+1) i j =
      6 * tri f g n i j + tri f g n (i+1) j + tri f g n i (j+1) := by
  rw [tri_eq,bin_step,tri_eq,tri_eq,tri_eq,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  rw [show i+(k+1) = i+1+k by omega,show n+1-k = n-k+1 by omega,
    show n+1-(k+1) = n-k by omega]
  have E : urn 6 g (n-k+1) j = 6*urn 6 g (n-k) j + urn 6 g (n-k) (j+1) := rfl
  rw [E]
  ring

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply the integer two-address recurrence to nonnegative prefix prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Fixed (val crop one two urn)

theorem triple_bound {f g : ℕ → ℕ} (n i j d : ℕ) {u : ℕ → ℕ → ℚ}
    (h : ∀ a b, u a b ≤ val d (f a * g b)) :
    triple n (fun a b => u (i+a) (j+b)) ≤ val (8^n*d) (tri f g n i j) := by
  induction n generalizing i j with
  | zero =>
    rw [triple,tri_eq]
    simpa [urn] using h i j
  | succ n ih =>
    rw [triple,tri_step]
    have L : (fun a b => u (i+(a+1)) (j+b)) = fun a b => u (i+1+a) (j+b) :=
      funext fun _ => funext fun _ => by congr 1; omega
    have R : (fun a b => u (i+a) (j+(b+1))) = fun a b => u (i+a) (j+1+b) :=
      funext fun _ => funext fun _ => by congr 1; omega
    rw [L,R]
    refine le_trans (div_le_div_of_nonneg_right
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih i j) (by norm_num))
        (ih (i+1) j)) (ih i (j+1))) (by norm_num : (0:ℚ) ≤ 8)) ?_
    simp only [Fixed.val,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,pow_succ]
    exact le_of_eq (by ring)

def coinPrice (r : Bool) (f : Prefix → ℕ) (n : ℕ) :=
  if r then f ⟨n,0⟩ else crop (2^n) (urn 1 (fun i => f ⟨n,i⟩) n 0)

def unpriced (r : Bool) (n : ℕ) (f g : Prefix → ℕ) :=
  crop (8^n) (tri (coinPrice r f) (coinPrice r g) n 0 0)

theorem coin_bound {f : Prefix → ℕ} {u : Prefix → ℚ} (h : ∀ k, u k ≤ val one (f k))
    (r : Bool) (n : ℕ) : coinMean r u n ≤ val one (coinPrice r f n) := by
  cases r
  · have H := Fixed.bound_fair n one 0 (fun j => u ⟨n,j⟩) (fun j => f ⟨n,j⟩)
      (fun j _ => h _)
    exact H.trans (Fixed.rounded (k := 2^n) (by positivity) _ _)
  exact h _

theorem coin_nn {u : Prefix → ℚ} (h : ∀ k, 0 ≤ u k) (r : Bool)
    (n : ℕ) : 0 ≤ coinMean r u n := by
  cases r
  · have H (m i : ℕ) : 0 ≤ Live.High.Cache.Paired.binomial (fun j => u ⟨n,j⟩) m i := by
      induction m generalizing i with
      | zero => exact h _
      | succ m ih => exact div_nonneg (add_nonneg (ih i) (ih (i+1))) (by norm_num)
    exact H _ _
  exact h _

theorem bare_bound {f g : Prefix → ℕ} {u v : Prefix → ℚ} (r : Bool) (n : ℕ)
    (a : ∀ k, u k ≤ val one (f k)) (b : ∀ k, v k ≤ val one (g k))
    (h : ∀ k, 0 ≤ v k) :
    bare r n (fun x y => u x * v y) ≤ val two (unpriced r n f g) := by
  rw [bare_triple]
  have E := triple_bound (f := coinPrice r f) (g := coinPrice r g)
    n 0 0 two (u := fun i j => coinMean r u i * coinMean r v j) (fun i j => by
      rw [← Fixed.double]
      exact mul_le_mul (coin_bound a _ _) (coin_bound b _ _) (coin_nn h _ _) (Fixed.nn _ _))
  simp only [zero_add] at E
  exact E.trans (Fixed.rounded (k := 8^n) (by positivity) _ _)

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
