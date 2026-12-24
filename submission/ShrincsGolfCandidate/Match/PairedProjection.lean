import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedOffset
import ShrincsGolfCandidate.Match.PairedEntryProofs
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Separate the joint amount into two profiles and a bounded correction.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Tape
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open Invoice.Fast (Sheet)

def profile (q U : ℕ) (M : Sheet) (s : Bool) (x y i l : ℕ) : ℕ :=
  Rated.near (Rated.store q U [] M) s x l (Nat.add y (Nat.sub i l))

def outer (q U : ℕ) (M : Sheet) (s t : Bool) (x y i l r : ℕ) : ℕ :=
  Nat.mul (profile q U M s x y i l) (profile q U M t y x i r)

def cut (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y i l r : ℕ) : ℕ :=
  if 0 < x ∧ 0 < y ∧ x+l ≤ 5 ∧ y+r ≤ 5 ∧ x+l+y+r ≤ 8 ∧
      x ≤ 3 ∧ y ≤ 3 ∧ x+y ≤ 5 ∧ i-l-r ≤ Computed.depth q ∧ l+r ≤ i then
    Nat.sub (outer q U M s t x y i l r) (Computed.sheetJoint T U s t x l y r (i-l-r) (q-x-y-i))
  else 0

def raw (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y i l r : ℕ) : ℕ :=
  outer q U M s t x y i l r - cut q U M T s t x y i l r

theorem raw_cut (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y i l r : ℕ) :
    raw q U M T s t x y i l r + cut q U M T s t x y i l r =
      outer q U M s t x y i l r := by
  apply Nat.sub_add_cancel
  unfold cut
  split
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem raw_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool)
    (x y i l r : ℕ) (h : l+r ≤ i) (_e : i < q+1-x-y) :
    raw q U M T s t x y i l r = First.Parts.box q U M T s t x l y r (i-l-r) := by
  simp only [First.Parts.box,Rated.listed,Rated.chargeBook,First.pairs_eq,Rounded.detour,
    raw,cut,outer,profile,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,h,and_true,
    show y+r+(i-l-r) = y+(i-l) by omega,show x+l+(i-l-r) = x+(i-r) by omega,
    show q-x-l-y-r-(i-l-r) = q-x-y-i by omega]
  split <;> omega

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Tape

-- 2026-12-19, Kasimir. Evaluate equally spaced coefficients in descending order.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Tape
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open Invoice.Fast (Sheet)

def base (z : Bool) : ℕ := cond z (2^896) 1

def slide (z : Bool) (k v : ℕ) : ℕ :=
  cond z (Nat.shiftLeft v (Nat.mul 896 k)) v

theorem slide_eq (z : Bool) (k v : ℕ) : slide z k v = v * base z ^ k := by
  cases z
  · simp [slide,base]
  · change v <<< (896*k) = v * (2^896)^k
    rw [Nat.shiftLeft_eq,pow_mul]

def scan (z : Bool) (k n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i a => Nat.add (slide z k a) (f i)) n

theorem scan_eq (z : Bool) (k n : ℕ) (f : ℕ → ℕ) :
    scan z k n f = ∑ i ∈ range n, f i * base z ^ (k*(n-1-i)) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    change slide z k (scan z k n f) + f n = _
    rw [slide_eq,ih,sum_mul,sum_range_succ]
    simp only [Nat.succ_sub_one,Nat.sub_self,mul_zero,pow_zero,mul_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [mul_assoc,← pow_add,show k*(n-1-i)+k = k*(n-i) by
      conv => rhs; rw [show n-i = n-1-i+1 by omega,Nat.mul_add,Nat.mul_one]]

def stretch (z : Bool) (k W n : ℕ) (f : ℕ → ℕ) : ℕ :=
  slide z (Nat.mul k (Nat.sub W n)) (scan z k n f)

theorem stretch_eq (z : Bool) (k W n : ℕ) (f : ℕ → ℕ) (e : n ≤ W) :
    stretch z k W n f = ∑ i ∈ range n, f i * base z ^ (k*(W-1-i)) := by
  rw [stretch,slide_eq,scan_eq,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [mul_assoc,← pow_add,Nat.mul_eq,Nat.sub_eq,← Nat.mul_add,
    show n-1-i+(W-n) = W-1-i by omega]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Tape

-- 2026-12-19, Kasimir. Evaluate only the bounded support of the joint correction.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Tape
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open Invoice.Fast (Sheet)

theorem capped (z : Bool) (k W n : ℕ) (f : ℕ → ℕ) (e : n ≤ W)
    (h : ∀ i, 5 ≤ i → f i = 0) :
    stretch z k W (min 5 n) f = ∑ i ∈ range n, f i * base z ^ (k*(W-1-i)) := by
  rw [stretch_eq _ _ _ _ _ ((min_le_right _ _).trans e)]
  refine sum_subset (range_mono (min_le_right _ _)) fun i hi e' => ?_
  simp only [mem_range] at hi e'
  rw [h i (by omega),zero_mul]

def grid (z : Bool) (W n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  stretch z W W (min 5 n) fun r => stretch z 1 W (min 5 n) fun l => f l r

theorem grid_eq (z : Bool) (W n : ℕ) (f : ℕ → ℕ → ℕ) (e : n ≤ W)
    (h : ∀ l r, 5 ≤ l ∨ 5 ≤ r → f l r = 0) :
    grid z W n f = ∑ l ∈ range n, ∑ r ∈ range n,
      f l r * base z ^ (W-1-l + W*(W-1-r)) := by
  have empty (r : ℕ) (hr : 5 ≤ r) :
      stretch z 1 W (min 5 n) (fun l => f l r) = 0 := by
    rw [stretch_eq _ _ _ _ _ ((min_le_right _ _).trans e)]
    exact sum_eq_zero fun l _ => by rw [h l r (Or.inr hr),zero_mul]
  rw [grid,capped _ _ _ _ _ e empty,sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [capped _ _ _ _ _ e (fun l hl => h l r (Or.inl hl)),sum_mul]
  simp only [one_mul,mul_assoc,pow_add]

def correction (z : Bool) (W q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool)
    (x y i : ℕ) : ℕ :=
  if 0 < x ∧ 0 < y ∧ x ≤ 3 ∧ y ≤ 3 ∧ x+y ≤ 5 ∧ x+y+i ≤ 18 then
    grid z W (i+1) (cut q U M T s t x y i)
  else 0

theorem correction_eq (z : Bool) (W q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool)
    (x y i : ℕ) (e : i < W) :
    correction z W q U M T s t x y i = ∑ l ∈ range (i+1), ∑ r ∈ range (i+1),
      cut q U M T s t x y i l r * base z ^ (W-1-l + W*(W-1-r)) := by
  unfold correction
  split
  · apply grid_eq _ _ _ _ e
    intro l r h
    unfold cut
    split <;> omega
  · symm
    refine sum_eq_zero fun l _ => sum_eq_zero fun r _ => ?_
    have hc : cut q U M T s t x y i l r = 0 := by
      unfold cut Computed.depth
      split <;> omega
    rw [hc,zero_mul]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Tape

-- 2026-12-19, Kasimir. Recover a slice of the joint table from one product and a sparse correction.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Tape
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open Invoice.Fast (Sheet)

def tensor (z : Bool) (W q U : ℕ) (M : Sheet) (s t : Bool) (x y i : ℕ) : ℕ :=
  Nat.mul (stretch z 1 W (Nat.add i 1) (profile q U M s x y i))
    (stretch z W W (Nat.add i 1) (profile q U M t y x i))

def slab (z : Bool) (W q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y i : ℕ) : ℕ :=
  Nat.sub (tensor z W q U M s t x y i) (correction z W q U M T s t x y i)

theorem tensor_eq (z : Bool) (W q U : ℕ) (M : Sheet) (s t : Bool) (x y i : ℕ) (e : i < W) :
    tensor z W q U M s t x y i = ∑ l ∈ range (i+1), ∑ r ∈ range (i+1),
      outer q U M s t x y i l r * base z ^ (W-1-l + W*(W-1-r)) := by
  simp only [tensor,Nat.mul_eq,Nat.add_eq,stretch_eq _ _ _ _ _ e,sum_mul,mul_sum,one_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun r _ => ?_
  rw [outer,Nat.mul_eq,pow_add]
  ac_rfl

theorem slab_eq (z : Bool) (W q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool)
    (x y i : ℕ) (e : i < W) :
    slab z W q U M T s t x y i = ∑ l ∈ range (i+1), ∑ r ∈ range (i+1),
      raw q U M T s t x y i l r * base z ^ (W-1-l + W*(W-1-r)) := by
  rw [slab,Nat.sub_eq,tensor_eq _ _ _ _ _ _ _ _ _ _ e,correction_eq _ _ _ _ _ _ _ _ _ _ _ e]
  simp only [← raw_cut q U M T s t x y i,add_mul,sum_add_distrib,Nat.add_sub_cancel]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Tape

-- 2026-12-19, Kasimir. Pack all terminal amounts into one integer or sum their unshifted masses.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Tape
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open Invoice.Fast (Sheet)

theorem places (W i l r : ℕ) (e : i < W) (a : l ≤ i) (b : r ≤ i) :
    (W-1-l + W*(W-1-r)) + W^2*(W-1-i) = W^3-1-(l+W*r+W^2*i) := by
  have E : (W-1-l + W*(W-1-r)) + W^2*(W-1-i) + (l+W*r+W^2*i) + 1 = W^3 := by
    calc
      _ = (W-1-l+l+1) + W*(W-1-r+r) + W^2*(W-1-i+i) := by ring
      _ = W^3 := by
        rw [show W-1-l+l = W-1 by omega,show W-1-r+r = W-1 by omega,
            show W-1-i+i = W-1 by omega]
        generalize h : W-1 = n
        rw [show W = n+1 by omega]
        ring
  omega

def tape (z : Bool) (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y : ℕ) : ℕ :=
  force (q+1-x-y) fun W => scan z (Nat.mul W W) W (slab z W q U M T s t x y)

theorem tape_eq (z : Bool) (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y : ℕ) :
    tape z q U M T s t x y =
      let W := q+1-x-y
      ∑ i ∈ range W, ∑ l ∈ range (i+1), ∑ r ∈ range (i+1),
        raw q U M T s t x y i l r * (if z then (2^896)^((W^3-1)-(l+W*r+W^2*i)) else 1) := by
  simp only [tape,Live.Radix.force_eq,Nat.mul_eq,← sq,scan_eq]
  refine sum_congr rfl fun i hi => ?_
  have e := mem_range.mp hi
  rw [slab_eq _ _ _ _ _ _ _ _ _ _ _ e,sum_mul]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_assoc,← pow_add,places _ _ _ _ e (Nat.le_of_lt_succ (mem_range.mp hl))
    (Nat.le_of_lt_succ (mem_range.mp hr))]
  cases z <;> simp [base]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Tape

-- 2026-12-19, Kasimir. Bound a selected radix coefficient by a nonnegative remainder with a known mass.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection

def radix : ℕ := 2^896

def word (j : ℕ) := 1 <<< (896*j)

theorem word_eq (j : ℕ) : word j = radix^j := by
  simp only [word,radix,Nat.shiftLeft_eq,one_mul,pow_mul]

theorem word_pos (j : ℕ) : 0 < word j := by
  rw [word_eq,radix]
  positivity

theorem word_add (j k : ℕ) : word (j+k) = word j * word k := by
  simp only [word_eq,pow_add]

theorem word_succ (j : ℕ) : word (j+1) = radix * word j := by
  simp only [word_eq,pow_succ']

def Paid (j M V z : ℕ) : Prop :=
  ∃ k : ℕ, k*word (j+1) + z*word j ≤ V ∧ V ≤ k*word (j+1) + M*word j

variable {j M V z : ℕ}

theorem weaken (A : Paid j M V z) {w : ℕ} (e : w≤z) : Paid j M V w := by
  obtain ⟨k,h,p⟩ := A
  exact ⟨k,(Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _).trans h,p⟩

theorem zero (j : ℕ) : Paid j 0 0 0 := by
  exact ⟨0,by simp,by simp⟩

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Preserve the selected coefficient and mass under positive linear combinations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection
variable {j M V z N W y : ℕ}

theorem plus (A : Paid j M V z) (B : Paid j N W y) :
    Paid j (M+N) (V+W) (z+y) := by
  obtain ⟨k,h,p⟩ := A
  obtain ⟨l,e,d⟩ := B
  refine ⟨k+l,?_,?_⟩
  · simp only [add_mul]
    omega
  simp only [add_mul]
  omega

theorem times (u : ℕ) (A : Paid j M V z) :
    Paid j (u*M) (u*V) (u*z) := by
  obtain ⟨k,h,p⟩ := A
  refine ⟨u*k,?_,?_⟩
  · simpa only [mul_add,mul_assoc] using Nat.mul_le_mul_left u h
  simpa only [mul_add,mul_assoc] using Nat.mul_le_mul_left u p

theorem total {ι : Type} [DecidableEq ι] (s : Finset ι) {m v f : ι → ℕ}
    (H : ∀ a ∈ s, Paid j (m a) (v a) (f a)) :
    Paid j (∑ a ∈ s, m a) (∑ a ∈ s, v a) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero j
  | @insert a s h ih =>
    rw [sum_insert h,sum_insert h,sum_insert h]
    exact plus (H _ (mem_insert_self _ _)) (ih fun b hb => H _ (mem_insert_of_mem hb))

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Handle isolated coefficients and all unselected positions.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection
variable {j M V z : ℕ}

theorem roll (n : ℕ) {m v f : ℕ → ℕ}
    (H : ∀ a<n, Paid j (m a) (v a) (f a)) :
    Paid j (Fixed.roll n m) (Fixed.roll n v) (Fixed.roll n f) := by
  simp only [Fixed.roll_eq]
  exact total _ fun a ha => H _ (mem_range.mp ha)

theorem direct (j z : ℕ) : Paid j z (z*word j) z :=
  ⟨0,by simp,by simp⟩

theorem skip (j i z : ℕ) : Paid j z (z*word i) 0 := by
  by_cases e : j < i
  · have H : z*word i = z*word (i-(j+1))*word (j+1) := by
      rw [mul_assoc,←word_add,show i-(j+1)+(j+1)=i by omega]
    exact ⟨z*word (i-(j+1)),by rw [H,zero_mul,add_zero],by rw [H]; omega⟩
  have K : word i ≤ word j := by
    rw [word_eq,word_eq]
    exact pow_le_pow_right₀ (show 1≤radix by decide) (by omega)
  exact ⟨0,by simp,by simpa only [zero_mul,zero_add] using Nat.mul_le_mul_left z K⟩

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Shift an encoded entry and select one contributor inside a finite sum.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection
variable {j M V z : ℕ}

theorem shift (i : ℕ) (A : Paid j M V z) : Paid (j+i) M (word i*V) z := by
  obtain ⟨k,h,p⟩ := A
  refine ⟨k,?_,?_⟩
  · rw [show j+i+1=j+1+i by omega,word_add (j+1),word_add j i,mul_comm (word i)]
    rw [←mul_assoc k,←mul_assoc z,←add_mul]
    exact Nat.mul_le_mul_right _ h
  rw [show j+i+1=j+1+i by omega,word_add (j+1),word_add j i,mul_comm (word i)]
  rw [←mul_assoc k,←mul_assoc M,←add_mul]
  exact Nat.mul_le_mul_right _ p

theorem shiftBy {j i t : ℕ} (e : j+i=t) (A : Paid j M V z) :
    Paid t M (word i * V) z := by
  subst t
  exact shift _ A

theorem select {ι : Type} [DecidableEq ι] (s : Finset ι) (m v : ι → ℕ) {a : ι} (ha : a ∈ s)
    (H : Paid j (m a) (v a) z) (J : ∀ b ∈ s, Paid j (m b) (v b) 0) :
    Paid j (∑ i ∈ s, m i) (∑ i ∈ s, v i) z := by
  classical
  have E : z = ∑ i ∈ s, if i=a then z else 0 := by simp [ha]
  rw [E]
  refine total _ fun i hi => ?_
  split
  next e => subst i; exact H
  exact J _ hi

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Extract the certified coefficient when its total mass fits one digit.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection
variable {j M V z : ℕ}

def read (j V : ℕ) := (V % word (j+1)) / word j

theorem read_le (H : Paid j M V z) (h : M < radix) : z ≤ read j V := by
  obtain ⟨k,p,b⟩ := H
  have E : k*word (j+1) ≤ V := (Nat.le_add_right _ _).trans p
  let r := V-k*word (j+1)
  have f : V = r + k*word (j+1) := (Nat.sub_add_cancel E).symm
  have e : r < word (j+1) := by
    have D := Nat.mul_lt_mul_of_pos_right h (word_pos j)
    rw [←word_succ] at D
    unfold r
    omega
  unfold read
  rw [f,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt e]
  exact (Nat.le_div_iff_mul_le (word_pos j)).mpr (by omega)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Address the total number of low labels and the two hidden exact counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection

def mark (z : Bool) (j : ℕ) := cond z (word j) 1

def address (W i l r : ℕ) := l+W*r+W^2*i

def target (W : ℕ) := W^3-1

def offset (W i l r : ℕ) := target W - address W i l r

theorem address_le {W i l r : ℕ} (a : i < W) (b : l ≤ i) (c : r ≤ i) :
    address W i l r ≤ target W := by
  have E := Nat.mul_le_mul_left W (show r+1≤W by omega)
  have D := Nat.mul_le_mul_left (W^2) (show i+1≤W by omega)
  rw [mul_add,mul_one,←sq] at E
  rw [mul_add,mul_one,←pow_succ,show (2:ℕ)+1=3 by decide] at D
  unfold address target
  omega

theorem offset_eq {W i l r : ℕ} (a : i < W) (b : l ≤ i) (c : r ≤ i) :
    offset W i l r + address W i l r = target W :=
  Nat.sub_add_cancel (address_le a b c)

abbrev Signal := ℕ → ℕ → ℕ → ℕ

def packed (z : Bool) (W : ℕ) (g : Signal) :=
  ∑ i ∈ range W, ∑ l ∈ range (i+1), ∑ r ∈ range (i+1), g i l r * mark z (offset W i l r)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound each legal terminal coefficient by a single packed evaluator.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection

theorem packed_at {W i l r : ℕ} (a : i < W) (b : l ≤ i) (c : r ≤ i) (g : Signal) :
    Paid (offset W i l r) (packed false W g) (packed true W g) (g i l r) := by
  let f := fun u v w : ℕ => if u=i then if v=l then if w=r then g u v w else 0 else 0 else 0
  have E : (∑ u ∈ range W, ∑ v ∈ range (u+1), ∑ w ∈ range (u+1), f u v w) = g i l r := by
    simp only [f,←ite_sum_zero,sum_ite_eq']
    simp [a,b,c]
  rw [←E]
  simp only [packed,mark,cond_true,cond_false,mul_one]
  refine total _ fun u _ => total _ fun v _ => total _ fun w _ => ?_
  unfold f
  split_ifs with h e d
  · subst u v w
    exact direct _ _
  all_goals exact skip _ _ _

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use packed terminal evaluations for arbitrary nonnegative blends of owner labels.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection

abbrev Curve := Bool → ℕ

def Covers (W : ℕ) (g : Signal) (G : Curve) :=
  ∀ i l r, l+r ≤ i → i < W → Paid (offset W i l r) (G false) (G true) (g i l r)

theorem covered {G : Curve} {W : ℕ} {u g : Signal}
    (E : ∀ z, G z = packed z W u) (S : ∀ i l r, l+r ≤ i → i < W → u i l r = g i l r) :
    Covers W g G := by
  intro i l r h e
  rw [E,E,←S i l r h e]
  exact packed_at e (by omega) (by omega) _

theorem sum_covers {W : ℕ} {f g : Signal} {F G : Curve}
    (A : Covers W f F) (B : Covers W g G) :
    Covers W (fun i l r => f i l r + g i l r) (fun z => F z + G z) :=
  fun i l r h e => plus (A i l r h e) (B i l r h e)

theorem mul_covers {W : ℕ} (a : ℕ) {f : Signal} {F : Curve} (A : Covers W f F) :
    Covers W (fun i l r => a * f i l r) (fun z => a * F z) :=
  fun i l r h e => times a (A i l r h e)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Mix the two residual draws before iterating them.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Mix
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open First.Parts (split_step split_sum)

def step (l : Bool) (C D : ℕ) (g : Residue.Slots) : Residue.Slots := fun i j h =>
  C * Residue.move true l g i j h + D * Residue.move false (!l) g i j h

def draws (l : Bool) (C D : ℕ) (g : Residue.Slots) (f : ℕ) := (step l C D)^[f] g

theorem step_eq (l : Bool) (C D : ℕ) (g : Residue.Slots) (i j h : ℕ) :
    step l C D g i j h =
      12*(C+D) * g i j h +
      C * g (i+1) j (h+1) +
      (if l then C else D) * g i (j+1) (h+1) +
      (if l then 2*C+4*D else 3*(C+D)) * g i j (h+1) := by
  cases l <;> simp [step,Residue.move,Live.Radix.force_eq] <;> ring

theorem swap (l : Bool) (g : Residue.Slots) :
    Residue.move true l (Residue.move false (!l) g) = Residue.move false (!l) (Residue.move true l g) := by
  funext i j h
  cases l <;> simp [Residue.move,Live.Radix.force_eq] <;> ring

def pair (l : Bool) (g : Residue.Slots) (c e : ℕ) := Residue.chain true l (Residue.chain false (!l) g e) c

theorem first (l : Bool) (g : Residue.Slots) (c e : ℕ) :
    pair l g (c+1) e = Residue.move true l (pair l g c e) := rfl

theorem second (l : Bool) (g : Residue.Slots) (c e : ℕ) :
    pair l g c (e+1) = Residue.move false (!l) (pair l g c e) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [first,first,ih,swap]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Mix

-- 2026-12-19, Kasimir. Apply binomial mixing to a table of unrounded counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Mix
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open First.Parts (split_step split_sum)

def average (C D f : ℕ) (g : ℕ → ℕ → Residue.Slots) : Residue.Slots :=
  fun i j h => First.Parts.split C D f fun c e => g c e i j h

theorem distribute (s t : Bool) (C D f : ℕ) (g : ℕ → ℕ → Residue.Slots) :
    average C D f (fun c e => Residue.move s t (g c e)) =
      Residue.move s t (average C D f g) := by
  funext i j h
  cases s <;> cases t <;>
    simp only [average,split_sum,Residue.move,Live.Radix.force_eq,Nat.add_eq,Nat.mul_eq,
      cond_true,cond_false,Nat.mul_add,sum_add_distrib,mul_sum,zero_mul,mul_zero,
      sum_const_zero,Nat.add_zero,zero_add,Nat.mul_left_comm]

theorem total (l : Bool) (C D f : ℕ) (g : Residue.Slots) :
    average C D f (pair l g) = draws l C D g f := by
  induction f with
  | zero =>
    funext i j h
    rw [average,First.Parts.split_zero]
    rfl
  | succ f ih =>
    rw [draws,Function.iterate_succ_apply',← draws,← ih]
    funext i j h
    rw [average,split_step,step,← distribute,← distribute]
    simp only [average,first,second]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Mix

-- 2026-12-19, Kasimir. Allow one rounding unit for each residual population.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Mix
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open First.Parts (split_step split_sum)

theorem constant (C D f : ℕ) :
    First.Parts.split C D f (fun _ _ => 1) = (C+D)^f := by
  induction f with
  | zero => rw [First.Parts.split_zero,pow_zero]
  | succ f ih => rw [split_step,ih,pow_succ',Nat.add_mul]

theorem allowance (C D f k : ℕ) (g v : Amount)
    (e : ∀ c d, c+d=f → k*v c d ≤ g c d + k) :
    k * First.Parts.split C D f v ≤
      First.Parts.split C D f g + k*(C+D)^f := by
  rw [← constant,split_sum,split_sum,split_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  have h := mem_range.mp hc
  have K := Nat.mul_le_mul_left ((Nat.choose f c) * (C^c * D^(f-c))) (e c (f-c) (by omega))
  simpa only [Nat.mul_add,Nat.add_mul,Nat.mul_one,mul_assoc,mul_left_comm,mul_comm] using K

theorem ceiling (l : Bool) (C D f : ℕ) (g : Residue.Slots) :
    16^f * First.Parts.split C D f (fun c e => Residue.invoice l c e g) ≤
      draws l C D g f 0 0 0 + (16*(C+D))^f := by
  rw [← total,average,mul_pow]
  apply allowance
  intro c d h
  subst f
  change 16^(c+d) * Fixed.crop (16^(c+d)) (Residue.weighted l c d g) ≤
    Residue.weighted l c d g + 16^(c+d)
  rw [Fixed.crop,Nat.mul_comm]
  exact (Nat.div_mul_le_self _ _).trans (Nat.add_le_add_left (Nat.sub_le _ _) _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Mix

-- 2026-12-19, Kasimir. Encode the passive transfer in the same three coordinates as the terminal costs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection

def stride (z : Bool) (W : ℕ) (l : Bool) (C D : ℕ) :=
  12*(C+D) + C * mark z (W^2+1) +
    (if l then C else D) * mark z (W^2+W) +
    (if l then 2*C+4*D else 3*(C+D)) * mark z (W^2)

theorem mass (W : ℕ) (l : Bool) (C D : ℕ) : stride false W l C D = 16*(C+D) := by
  cases l <;> simp only [stride,mark,cond_false,Bool.false_eq_true,if_false,if_true,eq_self] <;> ring

theorem shiftL {W i a b : ℕ} (h : a+b ≤ i) (e : i+1 < W) :
    offset W (i+1) (a+1) b + (W^2+1) = offset W i a b := by
  have E := address_le e (show a+1 ≤ i+1 by omega) (by omega : b ≤ i+1)
  unfold offset
  unfold address at E ⊢
  simp only [mul_add,mul_one] at E ⊢
  omega

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Move an encoded query through each passive transition.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection

theorem shiftR {W i a b : ℕ} (h : a+b ≤ i) (e : i+1 < W) :
    offset W (i+1) a (b+1) + (W^2+W) = offset W i a b := by
  have E := address_le e (show a ≤ i+1 by omega) (by omega : b+1 ≤ i+1)
  unfold offset
  unfold address at E ⊢
  simp only [mul_add,mul_one] at E ⊢
  omega

theorem shiftT {W i a b : ℕ} (h : a+b ≤ i) (e : i+1 < W) :
    offset W (i+1) a b + W^2 = offset W i a b := by
  have E := address_le e (show a ≤ i+1 by omega) (by omega : b ≤ i+1)
  unfold offset
  unfold address at E ⊢
  simp only [mul_add,mul_one] at E ⊢
  omega

theorem shifted {j u v M V z : ℕ} (E : j+u=v) (A : Paid j M V z) (m : ℕ) :
    Paid v ((m*mark false u)*M) ((m*mark true u)*V) (m*z) := by
  rw [mul_assoc,mul_assoc]
  simp only [mark,cond_false,cond_true,one_mul]
  exact times _ (shiftBy E A)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine all four passive moves in one exact radix multiplication.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection

theorem node {W i a b M V j k u : ℕ} (h : a+b ≤ i) (e : i+1 < W)
    (l : Bool) (C D : ℕ) (g : Residue.Slots)
    (A : Paid (offset W i a b) M V (g j k u))
    (B : Paid (offset W (i+1) (a+1) b) M V (g (j+1) k (u+1)))
    (E : Paid (offset W (i+1) a (b+1)) M V (g j (k+1) (u+1)))
    (F : Paid (offset W (i+1) a b) M V (g j k (u+1))) :
    Paid (offset W i a b) (stride false W l C D * M) (stride true W l C D * V)
      (Mix.step l C D g j k u) := by
  rw [Mix.step_eq]
  simp only [stride,add_mul]
  have H := plus (plus (plus (times (12*(C+D)) A)
    (shifted (shiftL h e) B C)) (shifted (shiftR h e) E (if l then C else D)))
    (shifted (shiftT h e) F (if l then 2*C+4*D else 3*(C+D)))
  simpa only [add_mul] using H

def pull (g : Signal) (i a b : ℕ) : Residue.Slots :=
  fun j k u => g (i+u) (a+j) (b+k)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Apply the packed transition proof to all remaining passive visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection
variable {W : ℕ} {g : Signal} {G : Curve}

theorem paid_draws (H : Covers W g G) (l : Bool) (C D : ℕ) {i a b : ℕ}
    (h : a+b ≤ i) (f j k u : ℕ) (e : j+k≤u) (p : i+u+f < W) :
    Paid (offset W (i+u) (a+j) (b+k))
      (stride false W l C D ^ f * G false) (stride true W l C D ^ f * G true)
      (Mix.draws l C D (pull g i a b) f j k u) := by
  induction f generalizing j k u with
  | zero =>
    simp only [pow_zero,one_mul,Mix.draws,Function.iterate_zero_apply,pull]
    exact H _ _ _ (by omega) (by omega)
  | succ f ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    have K : Mix.draws l C D (pull g i a b) (f+1) =
        Mix.step l C D (Mix.draws l C D (pull g i a b) f) := by
      rw [Mix.draws,Mix.draws,Function.iterate_succ_apply']
    rw [K]
    apply node (by omega) (by omega)
    · exact ih _ _ _ e (by omega)
    · simpa only [←Nat.add_assoc] using ih (j+1) k (u+1) (by omega) (by omega)
    · simpa only [←Nat.add_assoc] using ih j (k+1) (u+1) (by omega) (by omega)
    · simpa only [←Nat.add_assoc] using ih j k (u+1) (by omega) (by omega)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Shift the passive result by the active low-residue offsets.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection
variable {W : ℕ} {g : Signal} {G : Curve}

def fee (l : Bool) (C D f : ℕ) (g : Signal) (i a b : ℕ) :=
  Mix.draws l C D (pull g i a b) f 0 0 0

def kernel (z : Bool) (W : ℕ) (l : Bool) (C D f i a b : ℕ) :=
  mark z (address W i a b) * stride z W l C D ^ f

theorem fee_paid (H : Covers W g G) (l : Bool) (C D f i a b : ℕ) (h : a+b ≤ i) (p : i+f < W) :
    Paid (target W) (kernel false W l C D f i a b * G false)
      (kernel true W l C D f i a b * G true) (fee l C D f g i a b) := by
  have E := paid_draws H l C D h f 0 0 0 le_rfl (by omega)
  simp only [add_zero] at E
  have S := offset_eq (by omega : i < W) (by omega : a ≤ i) (by omega : b ≤ i)
  simpa only [kernel,mark,cond_true,cond_false,one_mul,mul_assoc,fee] using shiftBy S E

theorem kernel_mass (W : ℕ) (l : Bool) (C D f i a b : ℕ) :
    kernel false W l C D f i a b = (16*(C+D))^f := by
  rw [kernel,mark,cond_false,one_mul,mass]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Account for the invoice ceiling through the same scaling mass.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection

def cost (l : Bool) (C D f : ℕ) (g : Signal) (i a b : ℕ) :=
  First.Parts.split C D f fun c e => Residue.invoice l c e (pull g i a b)

theorem cost_le (W : ℕ) (l : Bool) (C D f : ℕ) (g : Signal) (i a b : ℕ) :
    16^f * cost l C D f g i a b ≤
      fee l C D f g i a b + kernel false W l C D f i a b := by
  rw [kernel_mass]
  exact Mix.ceiling _ _ _ _ _

theorem rounded {W : ℕ} {g : Signal} {G : Curve} (H : Covers W g G) (l : Bool)
    (C D f i a b : ℕ) (h : a+b ≤ i) (p : i+f < W) :
    Paid (target W) (kernel false W l C D f i a b * G false)
      (kernel true W l C D f i a b * G true)
      (16^f * cost l C D f g i a b - kernel false W l C D f i a b) := by
  refine weaken (fee_paid H l C D f i a b h p) ?_
  have E := cost_le W l C D f g i a b
  omega

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
