import ShrincsGolfCandidate.Match.PairedGrossWeightedFinish
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Encode required rank comparisons by the three threshold bits.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Row.Live.High.Cache.Paired (digitAt cap3 digit_bound)

def spin (a b c : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)

def bit (m j : ℕ) := Nat.beq (Nat.land (Nat.shiftRight m j) 1) 1

def mask (p : ℕ → Prop) [DecidablePred p] :=
  spin (decide (p 0)) (decide (p 1)) (decide (p 2))

theorem bit_mask (p : ℕ → Prop) [DecidablePred p] (j : ℕ) (hj : j < 3) :
    bit (mask p) j = true ↔ p j := by
  have E : ∀ a b c, bit (spin a b c) 0 = a ∧ bit (spin a b c) 1 = b ∧
      bit (spin a b c) 2 = c := by decide
  unfold mask
  interval_cases j
  · rw [(E _ _ _).1,decide_eq_true_eq]
  · rw [(E _ _ _).2.1,decide_eq_true_eq]
  · rw [(E _ _ _).2.2,decide_eq_true_eq]

def observes (s : Bool) (x : Fin 8) (X : Finset ℕ) (h : Guest) (j : ℕ) :=
  j ∈ X ∧ seat s h = 0 ∧ agr 3 j x.val (address h).val

def gate (m : ℕ) (u : WordFn) (j : ℕ) :=
  cond (bit m j) (min (cap3 j) (u j)) (cap3 j)

def threshold (m n : ℕ) (u v : WordFn) (j : ℕ) := min (gate m u j) (gate n v j)

variable {e : ℕ} {X Y : Finset ℕ}

theorem gate_cap (m : ℕ) (u : WordFn) (j : ℕ) : gate m u j ≤ cap3 j := by
  unfold gate
  cases bit m j
  · exact le_rfl
  · exact min_le_left _ _

theorem limit (m n : ℕ) (u v : WordFn) (j : ℕ) : threshold m n u v j ≤ cap3 j :=
  (min_le_left _ _).trans (gate_cap _ _ _)

theorem under_gate (s : Bool) (x : Fin 8) (h : Guest) (u : WordFn)
    (hx : X ⊆ range 3) (he : e = 8 ∨ e = 9) (z : Fin 256) :
    guestUnder s x u X h (digitAt e z) ↔
      ∀ j < 3, digitAt e z j < gate (mask (observes s x X h)) u j := by
  constructor
  · intro H j hj
    unfold gate
    rw [cond_eq_ite]
    split
    next ht =>
      have t := (bit_mask _ _ hj).mp ht
      exact lt_min (digit_bound he z j hj) (H j t.1 t.2.1 t.2.2)
    exact digit_bound he z j hj
  · intro H j hj h₁ h₂
    have H' := H j (mem_range.mp (hx hj))
    rw [gate,cond_eq_ite,if_pos ((bit_mask _ _ (mem_range.mp (hx hj))).mpr ⟨hj,h₁,h₂⟩)] at H'
    exact lt_of_lt_of_le H' (min_le_right _ _)

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Read a shared visitor comparison from the existing 8 and 9 prefix tables.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 550000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Row.Live.High.Cache.Paired (digitAt cap3 prefixCount readAt flag)

noncomputable def count (e m n : ℕ) (u v : WordFn) :=
  let t := threshold m n u v
  Live.High.Cache.Paired.readAt e (t 0) (t 1) (t 2)

variable {e : ℕ} {X Y : Finset ℕ}

theorem count_eq (he : e = 8 ∨ e = 9) (m n : ℕ) (u v : WordFn) :
    count e m n u v = ∑ z : Fin 256, flag (digitAt e z 0 < threshold m n u v 0 ∧
      digitAt e z 1 < threshold m n u v 1 ∧ digitAt e z 2 < threshold m n u v 2) := by
  apply prefixCount he
  · exact Nat.lt_succ_of_le (limit _ _ _ _ 0)
  · exact Nat.lt_succ_of_le (limit _ _ _ _ 1)
  · exact Nat.lt_succ_of_le (limit _ _ _ _ 2)

theorem count_le (he : e = 8 ∨ e = 9) (m n : ℕ) (u v : WordFn) :
    count e m n u v ≤ 256 := by
  rw [count_eq he]
  calc
    _ ≤ ∑ _ : Fin 256, (1:ℕ) := sum_le_sum fun z _ => by unfold flag; split <;> decide
    _ = _ := by simp

theorem digits (u v : WordFn) (m n : ℕ) (w : WordFn) :
    ((∀ j < 3, w j < gate m u j) ∧ (∀ j < 3, w j < gate n v j)) ↔
      (w 0 < threshold m n u v 0 ∧ w 1 < threshold m n u v 1 ∧
        w 2 < threshold m n u v 2) := by
  constructor
  · rintro ⟨A,B⟩
    have H (j) (h : j < 3) := lt_min (A j h) (B j h)
    exact ⟨H 0 (by decide),H 1 (by decide),H 2 (by decide)⟩
  · rintro ⟨A,B,C⟩
    have H (j) (h : j < 3) : w j < threshold m n u v j := by
      interval_cases j
      exacts [A,B,C]
    exact ⟨fun j h => lt_of_lt_of_le (H j h) (min_le_left _ _),
      fun j h => lt_of_lt_of_le (H j h) (min_le_right _ _)⟩

theorem guest_count (he : e = 8 ∨ e = 9) (y : Fin 8) (u v : WordFn)
    (h : Guest) (hx : X ⊆ range 3) (hy : Y ⊆ range 3) :
    mass (fun z : Fin 256 => guestUnder false 0 u X h (digitAt e z) ∧
      guestUnder true y v Y h (digitAt e z)) =
    Fixed.val 256 (count e (mask (observes false 0 X h)) (mask (observes true y Y h)) u v) := by
  rw [mass,umean,Fixed.val,count_eq he,Fintype.card_fin,Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have E := (and_congr (under_gate false 0 h u hx he z) (under_gate true y h v hy he z)).trans
    (digits u v _ _ _)
  unfold flag
  by_cases H : guestUnder false 0 u X h (digitAt e z) ∧ guestUnder true y v Y h (digitAt e z)
  · rw [if_pos H,if_pos (E.mp H),Nat.cast_one]
  rw [if_neg H,if_neg (mt E.mpr H),Nat.cast_zero]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Nonnegative integer coefficients for a pair of marked counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

abbrev Point := ℕ × ℕ
abbrev Poly := List (Point × ℕ)

def total (P : Poly) := (P.map Prod.snd).sum

def coeff (P : Poly) (f : Point → ℕ) :=
  (P.map fun a => a.2 * f a.1).sum

def pay (P : Poly) (f : Point → ℚ) :=
  (P.map fun a => (a.2:ℚ) * f a.1).sum

def offset (p q : Point) : Point := (p.1 + q.1,p.2 + q.2)

def translated (w : ℕ) (p : Point) (P : Poly) :=
  P.map fun a => (offset p a.1,w * a.2)

variable {P Q : Poly}

theorem total_append (P Q : Poly) : total (P ++ Q) = total P + total Q := by
  simp [total]

theorem coeff_append (P Q : Poly) (g : Point → ℕ) :
    coeff (P ++ Q) g = coeff P g + coeff Q g := by simp [coeff]

theorem pay_append (P Q : Poly) (g : Point → ℚ) :
    pay (P ++ Q) g = pay P g + pay Q g := by simp [pay]

theorem total_shift (w : ℕ) (p : Point) (P : Poly) :
    total (translated w p P) = w * total P := by
  induction P with
  | nil => simp [total,translated]
  | cons a P ih =>
    simp [total,translated] at ih ⊢
    rw [ih,mul_add]

theorem coeff_shift (w : ℕ) (p : Point) (P : Poly) (g : Point → ℕ) :
    coeff (translated w p P) g = w * coeff P (fun q => g (offset p q)) := by
  induction P with
  | nil => simp [coeff,translated]
  | cons a P ih =>
    simp [coeff,translated] at ih ⊢
    rw [ih,mul_add,mul_assoc]

theorem pay_shift (w : ℕ) (p : Point) (P : Poly) (g : Point → ℚ) :
    pay (translated w p P) g = (w:ℚ) * pay P (fun q => g (offset p q)) := by
  induction P with
  | nil => simp [pay,translated]
  | cons a P ih =>
    simp [pay,translated] at ih ⊢
    rw [ih,mul_add,mul_assoc]

def index (p : Point) := p.1 + 7*p.2

def packed (b : ℕ) (P : Poly) := coeff P fun p => b^index p

theorem packed_append (b : ℕ) (P Q : Poly) :
    packed b (P ++ Q) = packed b P + packed b Q := coeff_append _ _ _

theorem packed_shift (b w : ℕ) (p : Point) (P : Poly) :
    packed b (translated w p P) = w * b^index p * packed b P := by
  induction P with
  | nil => simp [packed,coeff,translated]
  | cons a P ih =>
    have E : index (offset p a.1) = index p + index a.1 := by unfold index offset; dsimp; omega
    simp [packed,coeff,translated] at ih ⊢
    rw [ih,E,pow_add]
    ring

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Unique extraction of every marked-pair coefficient without carries.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 680000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def high (b : ℕ) (P : Poly) (k : ℕ) :=
  coeff P fun p => if k ≤ index p then b^(index p-k) else 0

def atPower (P : Poly) (k : ℕ) :=
  coeff P fun p => if k = index p then 1 else 0

def digit (b x k : ℕ) := x / b^k % b

variable {b n : ℕ} {P : Poly}

theorem split_high (b : ℕ) (P : Poly) (k : ℕ) :
    high b P k = atPower P k + b * high b P (k+1) := by
  induction P with
  | nil => simp [high,atPower,coeff]
  | cons a P ih =>
    simp only [high,atPower,coeff,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    rcases lt_trichotomy k (index a.1) with h|h|h
    · simp only [if_pos h.le, if_pos (show k+1 ≤ index a.1 from h),if_neg h.ne]
      rw [show index a.1-k = index a.1-(k+1)+1 by omega,pow_succ]
      ring
    · rw [if_pos h.le, if_pos h, if_neg (show ¬k+1 ≤ index a.1 by omega),
        show index a.1-k = 0 by omega,pow_zero]
      ring
    · rw [if_neg h.not_ge,if_neg h.ne',if_neg (show ¬k+1 ≤ index a.1 by omega)]
      ring

theorem at_le (P : Poly) (k : ℕ) : atPower P k ≤ total P := by
  induction P with
  | nil => simp [atPower,coeff,total]
  | cons a P ih =>
    simp only [atPower,coeff,total,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (by split <;> simp) ih

theorem packed_high (h : total P < b) (k : ℕ) :
    packed b P / b^k = high b P k := by
  induction k with
  | zero => simp [high,packed]
  | succ k ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,ih,split_high,
      Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt ((at_le _ _).trans_lt h)]
    simp

theorem unpack (h : total P < b) (k : ℕ) :
    digit b (packed b P) k = atPower P k := by
  rw [digit,packed_high h,split_high,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((at_le _ _).trans_lt h)]

def Fits (n : ℕ) (P : Poly) := ∀ a ∈ P, a.1.1 ≤ n ∧ a.1.2 ≤ n

def bonus (g : Point → ℚ) (k : ℕ) := g (k%7,k/7)

theorem restore (h : Fits 6 P) (g : Point → ℚ) :
    ∑ i ∈ range 49, (atPower P i : ℚ) * bonus g i = pay P g := by
  induction P with
  | nil => simp [atPower,coeff,pay]
  | cons a P ih =>
    have H := h a (by simp)
    specialize ih fun x hx => h _ (List.mem_cons_of_mem _ hx)
    simp only [atPower,coeff,pay,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at ih ⊢
    rw [sum_add_distrib,ih]
    have K : index a.1 < 49 := by unfold index; omega
    have D : bonus g (index a.1) = g a.1 := by
      unfold bonus index
      congr 1
      ext <;> dsimp <;> omega
    rw [sum_eq_single_of_mem (index a.1) (mem_range.mpr K)]
    · simp [D]
    intro i _ ne
    simp [ne]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A weighted two-index polynomial for the two retained order counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 620000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

structure Letter where
  a : ℕ
  b : ℕ
  pos : Point

def Letter.nice (c : Letter) := c.pos.1 ≤ 1 ∧ c.pos.2 ≤ 1

def letter (rear : Bool) (y : Fin 8) (X Y : Finset ℕ) (h : Guest) : Letter :=
  ⟨mask (observes false 0 X h),mask (observes true y Y h),
    if guestMark rear false 0 h then 1 else 0,if guestMark rear true y h then 1 else 0⟩

theorem nice (rear : Bool) (y : Fin 8) (X Y : Finset ℕ) (h : Guest) :
    (letter rear y X Y h).nice := by
  simp only [Letter.nice,letter]
  split_ifs <;> decide

def Letter.cnt (c : Letter) (rear : Bool) (u v : WordFn) (z : Fin 2) :=
  count (energy z rear) c.a c.b u v

def Letter.coin (rear : Bool) (u v : WordFn) (c : Letter) : Coin :=
  ⟨c.pos.1,c.pos.2,fun z => Fixed.val 256 (c.cnt rear u v z)⟩

theorem letter_eq (rear : Bool) (y : Fin 8) (u v : WordFn)
    {X Y : Finset ℕ} (h : Guest) (hx : X ⊆ range 3) (hy : Y ⊆ range 3) :
    guestCoin rear y u v X Y h = Letter.coin rear u v (letter rear y X Y h) := by
  unfold guestCoin Letter.coin
  congr 1
  funext z
  exact guest_count (order_range z rear) _ _ _ _ hx hy

def poly (rear : Bool) (u v : WordFn) : List Letter → Poly
  | [] => [((0,0),1)]
  | c::l =>
    translated (c.cnt rear u v 0) c.pos (poly rear u v l) ++
    translated (c.cnt rear u v 1) (0,0) (poly rear u v l)

theorem volume (rear : Bool) (u v : WordFn) (l : List Letter) :
    total (poly rear u v l) ≤ 512^l.length := by
  induction l with
  | nil => simp [poly,total]
  | cons c l ih =>
    rw [poly,total_append,total_shift,total_shift,← add_mul,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.add_le_add (count_le (order_range 0 rear) _ _ _ _)
      (count_le (order_range 1 rear) _ _ _ _)) ih

theorem translated_ok {P : Poly} {p : Point} {n : ℕ} (w : ℕ) (h : Fits n P)
    (hp : p.1 ≤ 1 ∧ p.2 ≤ 1) : Fits (n+1) (translated w p P) := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  have E := h z hz
  simp only [offset]
  omega

theorem support (rear : Bool) (u v : WordFn) (l : List Letter) (h : ∀ c ∈ l, c.nice) :
    Fits l.length (poly rear u v l) := by
  induction l with
  | nil => simp [Fits,poly]
  | cons c l ih =>
    specialize ih fun x hx => h _ (List.mem_cons_of_mem _ hx)
    intro a ha
    rw [poly,List.mem_append] at ha
    rw [List.length_cons]
    rcases ha with hl|hr
    · exact translated_ok _ ih (h c (by simp)) _ hl
    exact translated_ok _ ih (p := (0,0)) (by decide) _ hr

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Evaluate the polynomial by shift and multiplication of natural numbers.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def base : ℕ := 2^96

def pack (rear : Bool) (u v : WordFn) (l : List Letter) :=
  List.rec (motive := fun _ => ℕ) 1 (fun c _ z =>
    Nat.mul z (Nat.add (Nat.shiftLeft (c.cnt rear u v 0) (96 * index c.pos))
      (c.cnt rear u v 1))) l

theorem pack_eq (rear : Bool) (u v : WordFn) (l : List Letter) :
    pack rear u v l = packed base (poly rear u v l) := by
  induction l with
  | nil => simp [pack,poly,packed,coeff,index]
  | cons c l ih =>
    change pack rear u v l * ((c.cnt rear u v 0 <<< (96 * index c.pos)) + c.cnt rear u v 1) = _
    rw [ih,poly,packed_append,packed_shift,packed_shift,
      show index (0,0) = 0 by rfl,Nat.shiftLeft_eq,pow_mul]
    unfold base
    ring

theorem coins_pay (rear : Bool) (u v : WordFn) (l : List Letter)
    (g : Bonus) (i j : ℕ) :
    drawCoins (l.map (Letter.coin rear u v)) g i j =
      pay (poly rear u v l) (fun p => g (i+p.1) (j+p.2)) / 512^l.length := by
  induction l generalizing i j with
  | nil => simp [drawCoins,poly,pay]
  | cons c l ih =>
    let F := drawCoins (l.map (Letter.coin rear u v)) g
    change (Fixed.val 256 (c.cnt rear u v 0) * F (i+c.pos.1) (j+c.pos.2) +
      Fixed.val 256 (c.cnt rear u v 1) * F i j) / 2 = _
    unfold F
    rw [ih,ih,poly,pay_append,pay_shift,pay_shift,List.length_cons,pow_succ]
    simp only [offset,zero_add,Fixed.val,Nat.cast_ofNat,Nat.add_assoc]
    ring

theorem board_pay (rear : Bool) (y : Fin 8) (u v : WordFn)
    {X Y : Finset ℕ} (l : List Guest) (g : Bonus) (hx : X ⊆ range 3) (hy : Y ⊆ range 3) :
    drawCoins (l.map (guestCoin rear y u v X Y)) g 0 0 =
      pay (poly rear u v (l.map (letter rear y X Y))) (fun p => g p.1 p.2) / 512^l.length := by
  have E := coins_pay rear u v (l.map (letter rear y X Y)) g 0 0
  rw [show guestCoin rear y u v X Y =
      Letter.coin rear u v ∘ letter rear y X Y from funext fun h => letter_eq _ _ _ _ _ hx hy]
  simpa only [zero_add,List.map_map,List.length_map] using E

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Adding coefficient vectors over finite index sets.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
variable {A : Type}

def gather (s : Finset A) (f : A → Poly) : Poly :=
  s.toList.flatMap f

theorem gather_law {M : Type} [AddCommMonoid M] (h : Poly → M) (z : h [] = 0)
    (a : ∀ P Q, h (P ++ Q) = h P + h Q) (s : Finset A) (f : A → Poly) :
    h (gather s f) = ∑ u ∈ s, h (f u) := by
  have E (l : List A) : h (l.flatMap f) = (l.map fun u => h (f u)).sum := by
    induction l with
    | nil => exact z
    | cons u l ih => simp only [List.flatMap_cons,a,ih,List.map_cons,List.sum_cons]
  rw [gather,E,Finset.sum_map_toList]

theorem gather_pay (s : Finset A) (f : A → Poly) (g : Point → ℚ) :
    pay (gather s f) g = ∑ u ∈ s, pay (f u) g :=
  gather_law (fun P => pay P g) rfl (fun P Q => pay_append P Q g) _ _

theorem gather_pack (b : ℕ) (s : Finset A) (f : A → Poly) :
    packed b (gather s f) = ∑ u ∈ s, packed b (f u) :=
  gather_law (packed b) rfl (packed_append b) _ _

theorem gather_total (s : Finset A) (f : A → Poly) :
    total (gather s f) = ∑ u ∈ s, total (f u) :=
  gather_law total rfl total_append _ _

theorem gather_fits (n : ℕ) (s : Finset A) (f : A → Poly)
    (h : ∀ x ∈ s, Fits n (f x)) : Fits n (gather s f) := by
  intro p hp
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
  exact h x (Finset.mem_toList.mp hx) p hp

theorem Fits.mono {m n : ℕ} {P : Poly} (h : Fits m P) (le : m ≤ n) : Fits n P :=
  fun p hp => ⟨(h p hp).1.trans le,(h p hp).2.trans le⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Pair the two target ranks and bound the aggregated coefficients.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Row.Live.High.Cache.Paired (digitAt)

def typeAt (rear : Bool) (s : Fin 2) (z : Fin 256) := digitAt (energy s rear) z

def combined (rear : Bool) (s t : Fin 2) (l : List Letter) : Poly :=
  gather (univ : Finset (Fin 256 × Fin 256)) fun z =>
    poly rear (typeAt rear s z.1) (typeAt rear t z.2) l

theorem combined_total (rear : Bool) (s t : Fin 2) (l : List Letter) :
    total (combined rear s t l) ≤ 256^2 * 512^l.length := by
  rw [combined,gather_total]
  refine (sum_le_sum (fun z _ => volume rear (typeAt rear s z.1) (typeAt rear t z.2) l)).trans_eq ?_
  simp [sq]

theorem combined_fits (rear : Bool) (s t : Fin 2) (l : List Letter)
    (h : ∀ c ∈ l, c.nice) : Fits l.length (combined rear s t l) :=
  gather_fits _ _ _ (fun _ _ => support _ _ _ _ h)

def meter (n : ℕ) := 256^2 * 512^n

theorem meter_pos (n : ℕ) : 0 < meter n := by unfold meter; positivity

theorem combined_eq (rear : Bool) (s t : Fin 2) (y : Fin 8) (l : List Guest)
    {X Y : Finset ℕ} (g : Bonus) (hx : X ⊆ range 3) (hy : Y ⊆ range 3) :
    umean (Fin 256 × Fin 256) (fun z =>
      drawCoins (l.map (guestCoin rear y (typeAt rear s z.1) (typeAt rear t z.2) X Y)) g 0 0) =
      pay (combined rear s t (l.map (letter rear y X Y))) (fun p => g p.1 p.2) /
      (meter l.length : ℚ) := by
  simp only [umean,board_pay _ _ _ _ _ _ hx hy,combined,gather_pay,
    ← sum_div,Fintype.card_prod,Fintype.card_fin,meter,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,typeAt]
  ring

theorem meter_limit {n : ℕ} (hn : n ≤ 6) : 64 * 8^n * meter n < base := by
  calc
    _ ≤ 64 * 8^6 * meter 6 := by unfold meter; gcongr <;> norm_num
    _ < _ := by decide

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Replace each finite rank average by the corresponding run lengths.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Row.Live.High.Cache.Paired (digitAt runs runs_spec)
open ShrincsGolfCandidate.S2769.PairedVerify (books)

def asWord (v : List ℕ) : WordFn := fun i => v.getD i 0

-- `Bool.rec` in place of `cond`: one kernel unfolding per test instead of four. The lemma is not a
-- `rfl` lemma, so `simp` rewrites with it by an explicit congruence proof.
theorem brecR {α : Type} (c : Bool) (x y : α) : Bool.rec (motive := fun _ => α) y x c = cond c x y := by
  cases c <;> rfl

def fromRuns (l : List (List ℕ × ℕ)) (f : WordFn → ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ a =>
    Bool.rec (motive := fun _ => ℕ) (Nat.add (Nat.mul p.2 (f (asWord p.1))) a) a (Nat.beq p.2 0)) l

def fromBook (e : ℕ) (f : WordFn → ℕ) := fromRuns (runs e) f

theorem fromRuns_eq (l : List (List ℕ × ℕ)) (f : WordFn → ℕ) :
    fromRuns l f = (l.map fun p => p.2 * f (asWord p.1)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    change Bool.rec (motive := fun _ => ℕ) (p.2 * f (asWord p.1) + fromRuns l f) (fromRuns l f)
      (Nat.beq p.2 0) = _
    rw [brecR]
    by_cases h : p.2 = 0 <;> simp [h,cond_eq_ite,Nat.beq_eq]

theorem fromBook_eq {e : ℕ} (he : e = 8 ∨ e = 9) (f : WordFn → ℕ) :
    (∑ z : Fin 256, f (digitAt e z)) = fromBook e f := by
  have E : (books.table e).length = 256 := by
    rcases he with rfl|rfl
    · exact books.eight.1
    exact books.nine.1
  have H : books.table e = Solo.unpack (runs e) := by
    rcases he with rfl|rfl
    · exact runs_spec.1.symm
    exact runs_spec.2.symm
  let g := fun w => f (asWord w)
  change (∑ z : Fin 256, g ((books.table e).getD z.val [])) = _
  rw [Solo.sum_book E g,H,Solo.unpack_sum,fromBook,fromRuns_eq]

def sumPack (rear : Bool) (s t : Fin 2) (l : List Letter) :=
  fromBook (energy s rear) fun u => fromBook (energy t rear) fun v => pack rear u v l

theorem sumPack_eq (rear : Bool) (s t : Fin 2) (l : List Letter) :
    packed base (combined rear s t l) = sumPack rear s t l := by
  rw [combined,gather_pack,Fintype.sum_prod_type,sumPack,← fromBook_eq (order_range _ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [← fromBook_eq (order_range _ _)]
  exact sum_congr rfl fun w _ => (pack_eq rear _ _ l).symm

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Force each three-coordinate threshold before the shared table lookup.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Flow (force)

def upper (m j c x : ℕ) :=
  Bool.rec (motive := fun _ => ℕ) c (Bool.rec (motive := fun _ => ℕ) c x (Nat.ble x c)) (bit m j)

def clamp (m n j c x y : ℕ) :=
  let a := upper m j c x
  let b := upper n j c y
  Bool.rec (motive := fun _ => ℕ) b a (Nat.ble a b)

def face (e f h x y z : ℕ) :=
  Nat.add (Nat.shiftLeft (Live.High.Cache.Paired.readAt e x y z) h)
    (Live.High.Cache.Paired.readAt f x y z)

def factor (e f : ℕ) (u v : WordFn) (c : Letter) :=
  force (clamp c.a c.b 0 9 (u 0) (v 0)) fun x =>
  force (clamp c.a c.b 1 9 (u 1) (v 1)) fun y =>
  force (clamp c.a c.b 2 7 (u 2) (v 2)) (face e f (96*index c.pos) x y)

def direct (e f : ℕ) (u v : WordFn) (l : List Letter) :=
  List.rec (motive := fun _ => ℕ) 1 (fun c _ z => Nat.mul z (factor e f u v c)) l

theorem upper_eq (m j c x : ℕ) :
    upper m j c x = cond (bit m j) (min c x) c := by
  by_cases h : x ≤ c
  · simp [upper,brecR,cond_eq_ite,Nat.ble_eq,h]
  simp [upper,brecR,cond_eq_ite,Nat.ble_eq,h,min_eq_left (le_of_not_ge h)]

theorem clamp_eq (m n j : ℕ) (u v : WordFn) :
    clamp m n j (Live.High.Cache.Paired.cap3 j) (u j) (v j) = threshold m n u v j := by
  simp only [clamp,brecR,upper_eq,threshold,gate,cond_eq_ite,Nat.ble_eq,min_def]

theorem direct_eq (rear : Bool) (u v : WordFn) (l : List Letter) :
    direct (energy 0 rear) (energy 1 rear) u v l = pack rear u v l := by
  have E (c : Letter) : factor (energy 0 rear) (energy 1 rear) u v c =
      Nat.add (Nat.shiftLeft (c.cnt rear u v 0) (96 * index c.pos)) (c.cnt rear u v 1) := by
    let x := clamp_eq c.a c.b 0 u v
    let y := clamp_eq c.a c.b 1 u v
    let z := clamp_eq c.a c.b 2 u v
    simp only [factor,Live.Radix.force_eq,face,Letter.cnt,count,← x,← y,← z]
    rfl
  simp only [direct,pack,E]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Classify each digit as unused, separate, or a common threshold.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

inductive Mode where
  | none
  | left
  | right
  | both
  | shared
  deriving DecidableEq

namespace Mode

def allowed (m : Mode) (a b : Bool) :=
  match m with
  | .none => a = false ∧ b = false
  | .left => b = false
  | .right => a = false
  | .both => True
  | .shared => a = b

def decideAt (l : List Letter) (j : ℕ) :=
  let x := l.any fun c => bit c.a j
  let y := l.any fun c => bit c.b j
  let z := l.all fun c => bit c.a j == bit c.b j
  cond x (cond y (cond z shared both) left) (cond y right none)

theorem legal (l : List Letter) (j : ℕ) {c : Letter} (hc : c ∈ l) :
    (decideAt l j).allowed (bit c.a j) (bit c.b j) := by
  let x := fun v : Letter => bit v.a j
  let y := fun v : Letter => bit v.b j
  let z := fun v : Letter => x v == y v
  have E (f : Letter → Bool) (h : l.any f = false) : f c = false :=
    Bool.eq_false_iff.mpr (fun t => by
      have A : l.any f = true := List.any_eq_true.mpr ⟨c,hc,t⟩
      simp [h] at A)
  have Z (h : l.all z = true) : x c = y c :=
    beq_iff_eq.mp (List.all_eq_true.mp h c hc)
  change (cond (l.any x) (cond (l.any y) (cond (l.all z) shared both) left)
    (cond (l.any y) right none)).allowed (x c) (y c)
  cases a : l.any x <;> cases b : l.any y <;> cases d : l.all z <;>
    simp [allowed] <;> first | exact E _ a | exact E _ b | exact Z d | exact ⟨E _ a,E _ b⟩

def width (m : Mode) (a : ℕ) :=
  match m with
  | .none => 1
  | .both => Nat.mul a a
  | _ => a

def record (m : Mode) (a u v : ℕ) :=
  match m with
  | .none => 0
  | .left => u
  | .right => v
  | .both => Nat.add u (Nat.mul a v)
  | .shared => min u v

def lo (m : Mode) (a x : ℕ) :=
  match m with
  | .none | .right => 0
  | .both => Nat.mod x a
  | _ => x

def hi (m : Mode) (a x : ℕ) :=
  match m with
  | .none | .left => 0
  | .both => Nat.div x a
  | _ => x

theorem positive (m : Mode) {a : ℕ} (h : 0 < a) : 0 < width m a := by
  cases m <;> simp only [width,Nat.mul_eq] <;> positivity

theorem lt (m : Mode) {a u v : ℕ} (h : u < a) (k : v < a) :
    record m a u v < width m a := by
  cases m <;> simp only [record,width,Nat.mul_eq,Nat.add_eq]
  · decide
  · exact h
  · exact k
  · exact (Nat.add_lt_add_right h _).trans_le (by
      rw [add_comm,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ k)
  exact lt_of_le_of_lt (min_le_left _ _) h

end Mode
end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A mixed-radix encoding of the target digits used by a letter list.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

theorem Mode.matching {m : Mode} {x y : Bool} {a u v : ℕ}
    (h : u < a) (k : v < a) (ok : m.allowed x y) :
    min (cond x (min a (m.lo a (m.record a u v))) a)
      (cond y (min a (m.hi a (m.record a u v))) a) =
      min (cond x (min a u) a) (cond y (min a v) a) := by
  have P : 0 < a := by omega
  have R : (u+a*v) % a = u := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have Q : (u+a*v) / a = v := by
    rw [Nat.add_mul_div_left _ _ P,Nat.div_eq_of_lt h,zero_add]
  cases m with
  | both =>
    have M : Mode.both.lo a (Mode.both.record a u v) = u := R
    have D : Mode.both.hi a (Mode.both.record a u v) = v := Q
    rw [M,D]
  | _ =>
    cases x <;> cases y <;>
      simp [Mode.allowed,Mode.lo,Mode.hi,Mode.record] at ok ⊢ <;> omega

structure Plan where
  x : Mode
  y : Mode
  z : Mode

def choose (l : List Letter) : Plan :=
  ⟨Mode.decideAt l 0,Mode.decideAt l 1,Mode.decideAt l 2⟩

namespace Plan

def size (p : Plan) := Nat.mul (p.x.width 9) (Nat.mul (p.y.width 9) (p.z.width 7))

def code (p : Plan) (u v : WordFn) :=
  Nat.add (p.x.record 9 (u 0) (v 0)) (Nat.mul (p.x.width 9)
    (Nat.add (p.y.record 9 (u 1) (v 1)) (Nat.mul (p.y.width 9) (p.z.record 7 (u 2) (v 2)))))

def x0 (p : Plan) (i : ℕ) := Nat.mod i (p.x.width 9)
def y0 (p : Plan) (i : ℕ) := Nat.mod (Nat.div i (p.x.width 9)) (p.y.width 9)
def z0 (p : Plan) (i : ℕ) := Nat.div (Nat.div i (p.x.width 9)) (p.y.width 9)

def left (p : Plan) (i : ℕ) : WordFn
  | 0 => p.x.lo 9 (p.x0 i)
  | 1 => p.y.lo 9 (p.y0 i)
  | _ => p.z.lo 7 (p.z0 i)

def right (p : Plan) (i : ℕ) : WordFn
  | 0 => p.x.hi 9 (p.x0 i)
  | 1 => p.y.hi 9 (p.y0 i)
  | _ => p.z.hi 7 (p.z0 i)

def within (u : WordFn) :=
  ∀ j < 3, u j < Live.High.Cache.Paired.cap3 j

variable {u v : WordFn}

theorem radix {a b i j : ℕ} (hi : i < a) (hj : j < b) : i + a*j < a*b := by
  exact (Nat.add_lt_add_right hi _).trans_le (by
    rw [add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hj)

theorem code_lt (p : Plan) (hu : within u) (hv : within v) :
    p.code u v < p.size :=
  radix (p.x.lt (hu 0 (by decide)) (hv 0 (by decide)))
    (radix (p.y.lt (hu 1 (by decide)) (hv 1 (by decide)))
      (p.z.lt (hu 2 (by decide)) (hv 2 (by decide))))

end Plan
end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Recover all three comparison thresholds from each encoded pair.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Plan
variable {u v : WordFn} {p : Plan}

theorem radix_back {a b i : ℕ} (h : i < a) :
    (i + a*b) % a = i ∧ (i+a*b) / a = b := by
  refine ⟨by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h],?_⟩
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < a),Nat.div_eq_of_lt h,zero_add]

theorem back (p : Plan) (hu : within u) (hv : within v) :
    p.x0 (p.code u v) = p.x.record 9 (u 0) (v 0) ∧
    p.y0 (p.code u v) = p.y.record 9 (u 1) (v 1) ∧
    p.z0 (p.code u v) = p.z.record 7 (u 2) (v 2) := by
  have H := radix_back (b := p.y.record 9 (u 1) (v 1) +
    p.y.width 9 * p.z.record 7 (u 2) (v 2)) (p.x.lt (a := 9) (hu 0 (by decide)) (hv 0 (by decide)))
  have K := radix_back (b := p.z.record 7 (u 2) (v 2))
    (p.y.lt (a := 9) (hu 1 (by decide)) (hv 1 (by decide)))
  refine ⟨H.1,?_⟩
  have E : Nat.div (p.code u v) (p.x.width 9) =
      p.y.record 9 (u 1) (v 1) + p.y.width 9 * p.z.record 7 (u 2) (v 2) := H.2
  rw [y0,z0,E]
  exact K

def same {u v : WordFn} (p : Plan) (c : Letter) :=
  ∀ j < 3, threshold c.a c.b (p.left (p.code u v)) (p.right (p.code u v)) j =
    threshold c.a c.b u v j

theorem recover (l : List Letter) (c : Letter) (hc : c ∈ l) (hu : within u) (hv : within v) :
    (choose l).same (u := u) (v := v) c := by
  obtain ⟨X,Y,Z⟩ := back (choose l) hu hv
  intro j hj
  have H := Mode.matching (hu j hj) (hv j hj) (Mode.legal l j hc)
  unfold threshold gate
  interval_cases j
  · rw [left,right,X]; exact H
  · rw [left,right,Y]; exact H
  · rw [left,right,Z] <;> first | exact H | decide

end Ranked.Plan

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Group equal projections of target ranks in carry-free 17-bit counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 620000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

variable {A : Type} [Fintype A]

def points (f : A → ℕ) := gather univ fun z => [((f z,0),1)]

theorem points_total (f : A → ℕ) : total (points f) = Fintype.card A := by
  rw [points,gather_total]
  simp [total]

theorem points_at (f : A → ℕ) (k : ℕ) :
    atPower (points f) k = ∑ z : A, if k = f z then 1 else 0 := by
  have E := gather_law (fun P => atPower P k) rfl
    (fun P Q => coeff_append P Q _) (univ : Finset A) (fun z => [((f z,0),1)])
  rw [points,E]
  simp [atPower,coeff,index]

theorem points_pack (b : ℕ) (f : A → ℕ) :
    packed b (points f) = ∑ z : A, b ^ (f z) := by
  rw [points,gather_pack]
  simp [packed,coeff,index]

theorem histogram {b m : ℕ} (h : Fintype.card A < b) (f : A → ℕ) (g : ℕ → ℕ)
    (hf : ∀ z, f z < m) :
    ∑ i ∈ range m, digit b (∑ z : A, b ^ (f z)) i * g i = ∑ z : A, g (f z) := by
  have H : total (points f) < b := (points_total f).trans_lt h
  simp only [← points_pack b f,unpack H,points_at,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single_of_mem (f z) (mem_range.mpr (hf z))]
  · simp
  intro i _ ne
  simp [ne]

def rankBase : ℕ := 2^17

def record (e f : ℕ) (p : Plan) :=
  fromBook e fun u => fromBook f fun v =>
    Nat.shiftLeft 1 (Nat.mul 17 (p.code u v))

theorem record_eq {e f : ℕ} (he : e = 8 ∨ e = 9) (hf : f = 8 ∨ f = 9) (p : Plan) :
    record e f p = ∑ z : Fin 256 × Fin 256,
      rankBase ^ p.code (Live.High.Cache.Paired.digitAt e z.1)
        (Live.High.Cache.Paired.digitAt f z.2) := by
  rw [record,← fromBook_eq he,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← fromBook_eq hf]
  refine sum_congr rfl fun y _ => ?_
  unfold rankBase
  rw [Live.High.Cache.Pack.shl,← pow_mul,Nat.mul_eq]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Run one polynomial evaluation per distinct projection.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 540000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Row.Live.High.Cache.Paired (digitAt digit_bound)
open Pair54.Flow (force)

def field (b i : ℕ) := Nat.land (Nat.shiftRight b (Nat.mul 17 i)) 131071

def sweep (rear : Bool) (p : Plan) (l : List Letter) (b : ℕ) :=
  Fixed.roll p.size fun i =>
    force (field b i) fun x => cond (Nat.beq x 0) 0
      (Nat.mul x (direct (energy 0 rear) (energy 1 rear) (p.left i) (p.right i) l))

def projected (rear : Bool) (s t : Fin 2) (l : List Letter) :=
  let p := choose l
  sweep rear p l (record (energy s rear) (energy t rear) p)

theorem field_eq (b i : ℕ) : field b i = digit rankBase b i := by
  change (b >>> (17*i) &&& 2^17-1) = _
  rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,digit,rankBase,pow_mul]

theorem sweep_eq (rear : Bool) (p : Plan) (l : List Letter) (b : ℕ) :
    sweep rear p l b =
      ∑ i ∈ range p.size, digit rankBase b i * pack rear (p.left i) (p.right i) l := by
  rw [sweep, Fixed.roll_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [Live.Radix.force_eq,field_eq,direct_eq]
  by_cases h : digit rankBase b i = 0 <;> simp [h,cond_eq_ite,Nat.beq_eq]

theorem pack_congr (rear : Bool) (l : List Letter) (u v u' v' : WordFn)
    (h : ∀ c ∈ l, ∀ j < 3, threshold c.a c.b u v j = threshold c.a c.b u' v' j) :
    pack rear u v l = pack rear u' v' l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    specialize ih fun x hx => h _ (List.mem_cons_of_mem _ hx)
    have E (z) : c.cnt rear u v z = c.cnt rear u' v' z := by
      simp only [Letter.cnt,count,h c (by simp) 0 (by decide),h c (by simp) 1 (by decide),
        h c (by simp) 2 (by decide)]
    change Nat.mul (pack rear u v l) (Nat.add (Nat.shiftLeft (c.cnt rear u v 0)
      (96*index c.pos)) (c.cnt rear u v 1)) = _
    rw [ih,E,E]
    rfl

theorem projected_eq (rear : Bool) (s t : Fin 2) (l : List Letter) :
    projected rear s t l = sumPack rear s t l := by
  let f (z : Fin 256 × Fin 256) := (choose l).code (typeAt rear s z.1) (typeAt rear t z.2)
  let g (i : ℕ) := pack rear ((choose l).left i) ((choose l).right i) l
  have K : Fintype.card (Fin 256 × Fin 256) < rankBase := by
    simp [Fintype.card_prod,rankBase]
  have H (s : Fin 2) (z : Fin 256) : Plan.within (typeAt rear s z) :=
    fun j hj => digit_bound (order_range _ _) z j hj
  have B (z) : f z < (choose l).size :=
    Plan.code_lt _ (H _ _) (H _ _)
  rw [projected,sweep_eq,record_eq (order_range _ _) (order_range _ _),← sumPack_eq,
    combined,gather_pack]
  refine (histogram K f g B).trans ?_
  refine sum_congr rfl fun z _ => ?_
  rw [← pack_eq]
  exact pack_congr _ _ _ _ _ _ (fun c hc => Plan.recover _ c hc (H s z.1) (H t z.2))

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Factor two target sums when their rank constraints use disjoint visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 570000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

theorem pack_append (rear : Bool) (u v : WordFn) (l k : List Letter) :
    pack rear u v (l ++ k) = pack rear u v l * pack rear u v k := by
  induction l with
  | nil => simp [pack]
  | cons c l ih =>
    rw [List.cons_append]
    change pack rear u v (l++k) * _ = (pack rear u v l * _) * pack rear u v k
    rw [ih]
    ring

theorem pack_perm (rear : Bool) (u v : WordFn) {l k : List Letter} (h : l.Perm k) :
    pack rear u v l = pack rear u v k := by
  induction h with
  | nil => rfl
  | cons c _ ih =>
    simp only [pack] at *
    rw [ih]
  | swap c d l =>
    simp only [pack]
    exact Nat.mul_right_comm _ _ _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem gate_zero (u v : WordFn) (j : ℕ) : gate 0 u j = gate 0 v j := by
  have E : bit 0 j = false := by simp [bit,Nat.shiftRight_eq_div_pow]; rfl
  simp [gate,E]

theorem pack_left (rear : Bool) (u v : WordFn) (l : List Letter)
    (h : ∀ c ∈ l, c.b = 0) : pack rear u v l = pack rear u (fun _ => 0) l := by
  refine pack_congr rear l _ _ _ _ fun c hc j _ => ?_
  rw [threshold,threshold,h c hc,gate_zero v (fun _ => 0)]

theorem pack_right (rear : Bool) (u v : WordFn) (l : List Letter)
    (h : ∀ c ∈ l, c.a = 0) : pack rear u v l = pack rear (fun _ => 0) v l := by
  refine pack_congr rear l _ _ _ _ fun c hc j _ => ?_
  rw [threshold,threshold,h c hc,gate_zero u (fun _ => 0)]

def separated (l : List Letter) :=
  l.all fun c => Nat.beq c.a 0 || Nat.beq c.b 0

def left (l : List Letter) := l.filter fun c => Nat.beq c.b 0
def right (l : List Letter) := l.filter fun c => !(Nat.beq c.b 0)

theorem split (rear : Bool) (u v : WordFn) {l : List Letter}
    (h : separated l = true) :
    pack rear u v l =
      pack rear u (fun _ => 0) (left l) * pack rear (fun _ => 0) v (right l) := by
  have P : (left l ++ right l).Perm l :=
    List.filter_append_perm (fun c : Letter => Nat.beq c.b 0) l
  rw [← pack_perm rear u v P,pack_append,pack_left _ _ _ (left l),pack_right _ _ _ (right l)]
  · intro c hc
    obtain ⟨hl,he⟩ := List.mem_filter.mp hc
    have H := List.all_eq_true.mp h c hl
    simp only [Bool.or_eq_true,Nat.beq_eq] at H
    exact H.resolve_right (by intro h'; rw [h'] at he; contradiction)
  · exact fun _ hc => Nat.eq_of_beq_eq_true (List.mem_filter.mp hc).2

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
