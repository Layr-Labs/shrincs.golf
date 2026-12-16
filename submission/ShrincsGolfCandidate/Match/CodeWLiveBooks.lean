-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveHead

/-! Certify all four head distributions for powers 0, 1 and 2.
Pack adjacent differences along the fourth coordinate in base 2^4096.
Accumulate the two signs separately over each face, then subtract
before multiplying by the visitor count. -/
namespace Pair54.Row.Live.Head.Strip
open ShrincsGolfCandidate.CodeW Finset Function Flow Poly
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
set_option maxRecDepth 8000

def stack : ℕ → (ℕ → ℕ) → ℕ
 | 0, _ => 0
 | n+1, f => Nat.add (stack n f) (Nat.shiftLeft (f n) (Nat.mul 4096 n))

def vector (U : ℕ) (s : Bool) (r : Fin 15) (k x y z : ℕ) (b : Bool) :=
  let c := cap U s r
  let v := stack (c 3 + 1) (valueN U s r k x y z)
  if b then v else Nat.shiftRight v 4096

def strips (U : ℕ) (s : Bool) (r : Fin 15) (k x y z : ℕ) :=
  let c := cap U s r
  dn (c 0) x fun i => dn (c 1) y fun j =>
    dn (c 2) z (vector U s r k i j)

def tally : ℕ → (ℕ → ℕ) → ℕ
 | 0, _ => 0
 | n+1, f => Nat.add (tally n f) (f n)

def slice (J : Finset ℕ) (c : Grid) (i : ℕ) (f : ℕ → ℕ) :=
  force (c i) fun n => if i ∈ J then tally n f else f n

def faceN (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  let c := cap U s r
  slice J c 0 fun x => slice J c 1 fun y =>
    slice J c 2 fun z => slice J c 3 fun l => f x y z l

/- Expand the five prefix lengths explicitly so the shorter lookups
are shared across the remaining coordinates. -/
def prefixPrice (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (x y z l : ℕ) :=
  let c := cap U s r
  let f := CDF.read (CDF.grid U s r)
  let d := if r.val = 0 then 2 else 1
  let p := if 0 ∈ J then 0 else f (c 0) (c 1) (c 2) (c 3)
  let q := if 1 ∈ J then 0 else f x (c 1) (c 2) (c 3)
  let t := if 2 ∈ J then 0 else f x y (c 2) (c 3)
  let u := if 3 ∈ J then 0 else f x y z (c 3)
  let w := if 4 ∈ J then 0 else f x y z l
  w * base^24 + (d*p + (d-1)*q) * base^288 + ((8-d)*p + (5-d)*q + 2*t + u)

theorem prefixPrice_eq (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (x y z l : ℕ) :
    prefixPrice U s r J x y z l = line U s r J x y z l := by rfl

def contribution (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) (b : Bool) (x y z l : ℕ) :=
  let f := fun b => End.field 4096 (strips U s r k x y z b) l
  let v := if b then Nat.sub (f true) (f false) else Nat.sub (f false) (f true)
  if Nat.beq v 0 then 0 else Nat.mul v (Nat.pow (prefixPrice U s r J x y z l) a)

def faceSum (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) :=
  signed fun b => faceN U s r J (contribution U s r a k J b)

def totalSum (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :=
  subs (fun J => faceSum U s r a k J * visitor r b J) (List.range 4) ∅

def checkRow (U : ℕ) (s : Bool) (r : Fin 15) (k : ℕ) (law : Rows) (a b : ℕ) :=
  force (Nat.mul (totalSum U s r a b k).toNat (Nat.pow 512 b)) fun v =>
  force (den (a+b) k) fun t =>
  (List.range (min 7 (a+b))).all fun i =>
    (List.range (a+b-i)).all fun j =>
    force (Radix.pick (i+1,j) (law.getD (12*a+b) [])) fun x =>
    (List.range 24).all fun d =>
      Nat.beq (Nat.div (Nat.shiftLeft (End.field 164 v (index (i+1) j d)) 176) t) (End.field 384 x d)

def checkRows (U : ℕ) (s : Bool) (r : Fin 15) (k l : ℕ) (law : Rows) (a : ℕ) :=
  (List.range (l+1-a)).all (checkRow U s r k law a)

/- A strip holds one digit per last coordinate. Shifting removes the
first digit and supplies zero beyond the cap. The three remaining
differences add at most eight terms per digit of each sign. -/
variable {U k x y z l n m : ℕ} {s : Bool} {r : Fin 15}

theorem stack_cons (n : ℕ) (f : ℕ → ℕ) :
    stack (n+1) f = f 0 + 2^4096 * stack n (fun j => f (j+1)) := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    rw [stack,ih,stack.eq_2 _ n,shl,shl]
    simp only [Nat.mul_eq,Nat.add_eq,mul_add,mul_one,pow_add]
    ring

theorem stack_add (n : ℕ) (f g : ℕ → ℕ) :
    stack n f + stack n g = stack n (fun i => f i + g i) := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    rw [stack,stack.eq_2 g n,stack.eq_2 _ n,shl,shl,shl]
    simp only [Nat.add_eq,add_mul]
    omega

theorem stack_ext (f g : ℕ → ℕ) (e : ∀ i < n, f i = g i) :
    stack n f = stack n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stack,stack.eq_2 g n,e n (by omega),ih (fun i hi => e i (by omega))]

theorem stack_field {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^4096) (hl : l < n) :
    End.field 4096 (stack n f) l = f l := by
  induction n generalizing f l with
  | zero => omega
  | succ n ih =>
    rw [stack_cons]
    have t := End.field_add (h 0 (by omega)) (stack n (fun j => f (j+1)))
    cases l with
    | zero => exact t.1
    | succ l => exact (t.2 l).trans (ih (fun i hi => h _ (by omega)) (by omega))

def Exact (n m : ℕ) (v : Bool → ℕ) (f : ℕ → Bool → ℕ) :=
  ∀ b, v b = stack (n+1) (fun l => f l b) ∧ ∀ l ≤ n, f l b ≤ m

theorem next_exact {i c : ℕ} (hi : i ≤ c) (v : ℕ → Bool → ℕ) (f : ℕ → ℕ → Bool → ℕ)
    (h : ∀ j ≤ c, Exact n m (v j) (fun l => f l j)) :
    Exact n (m+m) (dn c i v) (fun l => dn c i (f l)) := by
  intro b
  simp only [dn,Nat.beq_eq,Radix.force_eq,Nat.add_eq]
  by_cases e : i = c
  · simp only [if_pos e]
    exact ⟨(h i hi b).1,fun l hl => ((h i hi b).2 l hl).trans (Nat.le_add_right _ _)⟩
  · simp only [if_neg e]
    have a := h i hi b
    have d := h (i+1) (by omega) (!b)
    rw [a.1,d.1,stack_add]
    exact ⟨rfl,fun l hl => Nat.add_le_add (a.2 _ hl) (d.2 _ hl)⟩

theorem vector_exact (f : ℕ → ℕ) (hm : m < 2^4096) (h : ∀ l ≤ n, f l ≤ m) :
    Exact n m (fun b => if b then stack (n+1) f else Nat.shiftRight (stack (n+1) f) 4096)
      (fun l => dn n l (fun u b => if b then f u else 0)) := by
  intro b
  cases b
  · simp only [dn,Bool.false_eq_true,if_false,Bool.not_false,if_true,Nat.beq_eq,
      Radix.force_eq,Nat.add_eq,zero_add]
    constructor
    · change (stack (n+1) f >>> 4096) = _
      rw [Nat.shiftRight_eq_div_pow,stack_cons,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ((h 0 (by omega)).trans_lt hm),
        zero_add,stack.eq_2 _ n,if_pos rfl,shl,zero_mul,Nat.add_eq,Nat.add_zero]
      exact stack_ext _ _ fun i hi => (if_neg hi.ne).symm
    · intro l hl
      split
      · exact Nat.zero_le _
      · exact h _ (by omega)
  · simp only [dn,if_true,Bool.not_true,Bool.false_eq_true,if_false,Radix.force_eq,Nat.add_eq,add_zero,ite_self]
    exact ⟨trivial,h⟩

def weightLimit := 2^3800

theorem value_bound (hr : r.val < 2) (hk : k ≤ 2)
    (hx : x ≤ cap U s r 0) (hy : y ≤ cap U s r 1) (hz : z ≤ cap U s r 2)
    (hl : l ≤ cap U s r 3) : valueN U s r k x y z l ≤ weightLimit := by
  have hc : ∀ i : Fin 4, quad x y z l i.val < CDF.size U s r i := by
    intro i
    refine lt_of_le_of_lt ?_ (cap_size U s r i)
    fin_cases i
    exacts [hx,hy,hz,hl]
  let a := CDF.read (CDF.grid U s r) x y z l
  have ha : a ≤ 512 := by
    change CDF.read _ (quad x y z l 0) (quad x y z l 1) (quad x y z l 2) (quad x y z l 3) ≤ _
    rw [← read_rank U s hr _ hc]
    exact (card_le_univ _).trans (sizes hr).1.le
  unfold valueN weightN
  rw [Radix.force_eq]
  split
  · exact Nat.zero_le _
  rw [shl,Nat.pow_eq]
  refine le_trans (Nat.mul_le_mul ((Nat.pow_le_pow_left ha k).trans
    (Nat.pow_le_pow_right (by decide) hk))
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 164
      (show score a ≤ 23 from min_le_left _ _)))) ?_
  decide +kernel

theorem field_eq (hr : r.val < 2) (hk : k ≤ 2)
    (hx : x ≤ cap U s r 0) (hy : y ≤ cap U s r 1) (hz : z ≤ cap U s r 2)
    (hl : l ≤ cap U s r 3) (b : Bool) :
    End.field 4096 (strips U s r k x y z b) l = di U s r k x y z l b := by
  let c := cap U s r
  let u := weightLimit + weightLimit
  let w := u + u
  have h : Exact (c 3) (w+w) (strips U s r k x y z) (di U s r k x y z) := by
    unfold strips di
    refine next_exact hx _ _ ?_
    intro i hi
    refine next_exact hy _ _ ?_
    intro j hj
    refine next_exact hz _ _ ?_
    intro t ht
    exact vector_exact _ (by decide +kernel : weightLimit < 2^4096)
      (fun l hl => value_bound hr hk hi hj ht hl)
  rw [(h b).1]
  exact stack_field (fun i hi => ((h b).2 _ (by omega)).trans_lt
    (by unfold w u; decide +kernel)) (Nat.lt_succ_of_le hl)

theorem parts (p n t : ℕ) :
    let part := fun v : ℕ => if Nat.beq v 0 then 0 else Nat.mul v t
    (part (Nat.sub p n) : ℤ) - ↑(part (Nat.sub n p)) = ((p : ℤ) - ↑n) * ↑t := by
  have aux (v : ℕ) : (if Nat.beq v 0 then 0 else Nat.mul v t) = v * t := by
    simp only [Nat.beq_eq,Nat.mul_eq]
    split <;> simp_all
  simp only [aux,Nat.sub_eq,Nat.cast_mul,← sub_mul]
  congr 1
  omega

theorem contribution_eq (hr : r.val < 2) (hk : k ≤ 2) (a : ℕ) (J : Finset ℕ)
    (hx : x ≤ cap U s r 0) (hy : y ≤ cap U s r 1) (hz : z ≤ cap U s r 2)
    (hl : l ≤ cap U s r 3) :
    signed (fun b => contribution U s r a k J b x y z l) = piece U s r a k J x y z l := by
  rw [piece_eq,← diffN_eq]
  simp only [signed,contribution,if_true,Bool.false_eq_true,if_false,prefixPrice_eq,field_eq hr hk hx hy hz hl]
  rw [parts,Nat.pow_eq,Nat.cast_pow]

def spanAt (J : Finset ℕ) (c : Grid) (i : ℕ) :=
  if i ∈ J then range (c i) else {c i}

theorem mem_le {J : Finset ℕ} {c : Grid} {i j : ℕ} (h : j ∈ spanAt J c i) : j ≤ c i := by
  unfold spanAt at h
  split at h
  · exact (mem_range.mp h).le
  · exact (mem_singleton.mp h).le

theorem tally_eq (f : ℕ → ℕ) (n : ℕ) : tally n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]; rfl

theorem slice_eq (J : Finset ℕ) (c : Grid) (i : ℕ) (f : ℕ → ℕ) :
    slice J c i f = ∑ j ∈ spanAt J c i, f j := by
  rw [slice,Radix.force_eq,tally_eq,spanAt]
  split <;> simp

theorem over_axis (J : Finset ℕ) (c : Grid) (i : ℕ) (f : ℕ → ℤ) :
    axis J c i f = ∑ j ∈ spanAt J c i, f j := by
  rw [axis_eq,spanAt]
  split <;> simp

theorem reverse_sum (X Y Z L : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ l ∈ L, f x y z l) =
      ∑ l ∈ L, ∑ z ∈ Z, ∑ y ∈ Y, ∑ x ∈ X, f x y z l := by
  simp_rw [sum_comm (s := Z) (t := L),sum_comm (s := Y) (t := L),sum_comm (s := X) (t := L),
    sum_comm (s := Y) (t := Z),sum_comm (s := X) (t := Z),sum_comm (s := X) (t := Y)]

theorem faceSum_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (hk : k ≤ 2) (a : ℕ) (J : Finset ℕ) :
    faceSum U s r a k J = owner U s r a k J := by
  simp only [faceSum,signed,faceN,slice_eq,Nat.cast_sum,← sum_sub_distrib,owner,over_axis]
  rw [← reverse_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
    sum_congr rfl fun z hz => sum_congr rfl fun l hl => ?_
  exact contribution_eq hr hk a J (mem_le hl) (mem_le hz) (mem_le hy) (mem_le hx)

theorem totalSum_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (hk : k ≤ 2) (a b : ℕ) :
    totalSum U s r a b k = result U s r a b k := by
  simp only [totalSum,result,faceSum_eq U s hr hk]

theorem checkRows_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (hk : k ≤ 2)
    (l : ℕ) (law : Rows) (a : ℕ) :
    checkRows U s r k l law a = slab U s r k l law a := by
  have eq : checkRow U s r k law a = row U s r k law a := by
    funext b
    rw [checkRow,row,totalSum_eq U s hr hk]
  rw [checkRows,slab,eq]

/-- Keep the largest grid separate for each owner count. The other
three grids reuse the differences across small groups of counts. -/

def Verified (U : ℕ) (s : Bool) (r : Fin 15) (k l : ℕ) (law : Rows) :=
  ∀ a, 0 < a → a < 8 → checkRows U s r k l law a = true

theorem join_first {f : ℕ → Bool}
    (h1 : f 1 = true) (h2 : f 2 = true) (h3 : f 3 = true) (h4 : f 4 = true)
    (h5 : f 5 = true) (h6 : f 6 = true) (h7 : f 7 = true) :
    ∀ a, 0 < a → a < 8 → f a = true := by
  intro a ha hb
  interval_cases a
  exacts [h1,h2,h3,h4,h5,h6,h7]

theorem join_small {f : ℕ → Bool} (h1 : [1,2,3].all f = true)
    (h2 : [4,5].all f = true) (h3 : [6,7].all f = true) :
    ∀ a, 0 < a → a < 8 → f a = true := by
  simp only [List.all_cons,Bool.and_eq_true,List.all_nil,and_true] at h1 h2 h3
  exact join_first h1.1 h1.2.1 h1.2.2 h2.1 h2.2 h3.1 h3.2

theorem complete (hk : k ≤ 2)
    (a : Verified 16 false 0 k 11 (Radix.book k).first)
    (b : Verified 16 false 1 k 7 (Radix.book k).raw)
    (c : Verified 16 true 1 k 7 (Radix.book k).synth)
    (d : Verified 32 false 1 k 7 (Radix.book k).wide) :
    Radix.FourBooks k := by
  apply four_books hk
  intro i hi hu
  unfold Checks
  rw [← checkRows_eq _ _ (by decide) hk,← checkRows_eq _ _ (by decide) hk,
    ← checkRows_eq _ _ (by decide) hk,← checkRows_eq _ _ (by decide) hk]
  exact ⟨a i hi hu,b i hi hu,c i hi hu,d i hi hu⟩

theorem first0_1 : checkRows 16 false 0 0 11 (Radix.book 0).first 1 = true := by decide +kernel
theorem first0_2 : checkRows 16 false 0 0 11 (Radix.book 0).first 2 = true := by decide +kernel
theorem first0_3 : checkRows 16 false 0 0 11 (Radix.book 0).first 3 = true := by decide +kernel
theorem first0_4 : checkRows 16 false 0 0 11 (Radix.book 0).first 4 = true := by decide +kernel
theorem first0_5 : checkRows 16 false 0 0 11 (Radix.book 0).first 5 = true := by decide +kernel
theorem first0_6 : checkRows 16 false 0 0 11 (Radix.book 0).first 6 = true := by decide +kernel
theorem first0_7 : checkRows 16 false 0 0 11 (Radix.book 0).first 7 = true := by decide +kernel

theorem first0 : Verified 16 false 0 0 11 (Radix.book 0).first :=
  join_first (f := checkRows 16 false 0 0 11 (Radix.book 0).first)
    first0_1 first0_2 first0_3 first0_4 first0_5 first0_6 first0_7

theorem raw0_123 : [1,2,3].all (checkRows 16 false 1 0 7 (Radix.book 0).raw) = true := by decide +kernel
theorem raw0_45 : [4,5].all (checkRows 16 false 1 0 7 (Radix.book 0).raw) = true := by decide +kernel
theorem raw0_67 : [6,7].all (checkRows 16 false 1 0 7 (Radix.book 0).raw) = true := by decide +kernel

theorem raw0 : Verified 16 false 1 0 7 (Radix.book 0).raw :=
  join_small (f := checkRows 16 false 1 0 7 (Radix.book 0).raw)
    raw0_123 raw0_45 raw0_67

theorem synth0_123 : [1,2,3].all (checkRows 16 true 1 0 7 (Radix.book 0).synth) = true := by decide +kernel
theorem synth0_45 : [4,5].all (checkRows 16 true 1 0 7 (Radix.book 0).synth) = true := by decide +kernel
theorem synth0_67 : [6,7].all (checkRows 16 true 1 0 7 (Radix.book 0).synth) = true := by decide +kernel

theorem synth0 : Verified 16 true 1 0 7 (Radix.book 0).synth :=
  join_small (f := checkRows 16 true 1 0 7 (Radix.book 0).synth)
    synth0_123 synth0_45 synth0_67

theorem wide0_123 : [1,2,3].all (checkRows 32 false 1 0 7 (Radix.book 0).wide) = true := by decide +kernel
theorem wide0_45 : [4,5].all (checkRows 32 false 1 0 7 (Radix.book 0).wide) = true := by decide +kernel
theorem wide0_67 : [6,7].all (checkRows 32 false 1 0 7 (Radix.book 0).wide) = true := by decide +kernel

theorem wide0 : Verified 32 false 1 0 7 (Radix.book 0).wide :=
  join_small (f := checkRows 32 false 1 0 7 (Radix.book 0).wide)
    wide0_123 wide0_45 wide0_67

theorem power0 : Radix.FourBooks 0 :=
  complete (by decide) first0 raw0 synth0 wide0

theorem first1_1 : checkRows 16 false 0 1 11 (Radix.book 1).first 1 = true := by decide +kernel
theorem first1_2 : checkRows 16 false 0 1 11 (Radix.book 1).first 2 = true := by decide +kernel
theorem first1_3 : checkRows 16 false 0 1 11 (Radix.book 1).first 3 = true := by decide +kernel
theorem first1_4 : checkRows 16 false 0 1 11 (Radix.book 1).first 4 = true := by decide +kernel
theorem first1_5 : checkRows 16 false 0 1 11 (Radix.book 1).first 5 = true := by decide +kernel
theorem first1_6 : checkRows 16 false 0 1 11 (Radix.book 1).first 6 = true := by decide +kernel
theorem first1_7 : checkRows 16 false 0 1 11 (Radix.book 1).first 7 = true := by decide +kernel

theorem first1 : Verified 16 false 0 1 11 (Radix.book 1).first :=
  join_first (f := checkRows 16 false 0 1 11 (Radix.book 1).first)
    first1_1 first1_2 first1_3 first1_4 first1_5 first1_6 first1_7

theorem raw1_123 : [1,2,3].all (checkRows 16 false 1 1 7 (Radix.book 1).raw) = true := by decide +kernel
theorem raw1_45 : [4,5].all (checkRows 16 false 1 1 7 (Radix.book 1).raw) = true := by decide +kernel
theorem raw1_67 : [6,7].all (checkRows 16 false 1 1 7 (Radix.book 1).raw) = true := by decide +kernel

theorem raw1 : Verified 16 false 1 1 7 (Radix.book 1).raw :=
  join_small (f := checkRows 16 false 1 1 7 (Radix.book 1).raw)
    raw1_123 raw1_45 raw1_67

theorem synth1_123 : [1,2,3].all (checkRows 16 true 1 1 7 (Radix.book 1).synth) = true := by decide +kernel
theorem synth1_45 : [4,5].all (checkRows 16 true 1 1 7 (Radix.book 1).synth) = true := by decide +kernel
theorem synth1_67 : [6,7].all (checkRows 16 true 1 1 7 (Radix.book 1).synth) = true := by decide +kernel

theorem synth1 : Verified 16 true 1 1 7 (Radix.book 1).synth :=
  join_small (f := checkRows 16 true 1 1 7 (Radix.book 1).synth)
    synth1_123 synth1_45 synth1_67

theorem wide1_123 : [1,2,3].all (checkRows 32 false 1 1 7 (Radix.book 1).wide) = true := by decide +kernel
theorem wide1_45 : [4,5].all (checkRows 32 false 1 1 7 (Radix.book 1).wide) = true := by decide +kernel
theorem wide1_67 : [6,7].all (checkRows 32 false 1 1 7 (Radix.book 1).wide) = true := by decide +kernel

theorem wide1 : Verified 32 false 1 1 7 (Radix.book 1).wide :=
  join_small (f := checkRows 32 false 1 1 7 (Radix.book 1).wide)
    wide1_123 wide1_45 wide1_67

theorem power1 : Radix.FourBooks 1 :=
  complete (by decide) first1 raw1 synth1 wide1

theorem first2_1 : checkRows 16 false 0 2 11 (Radix.book 2).first 1 = true := by decide +kernel
theorem first2_2 : checkRows 16 false 0 2 11 (Radix.book 2).first 2 = true := by decide +kernel
theorem first2_3 : checkRows 16 false 0 2 11 (Radix.book 2).first 3 = true := by decide +kernel
theorem first2_4 : checkRows 16 false 0 2 11 (Radix.book 2).first 4 = true := by decide +kernel
theorem first2_5 : checkRows 16 false 0 2 11 (Radix.book 2).first 5 = true := by decide +kernel
theorem first2_6 : checkRows 16 false 0 2 11 (Radix.book 2).first 6 = true := by decide +kernel
theorem first2_7 : checkRows 16 false 0 2 11 (Radix.book 2).first 7 = true := by decide +kernel

theorem first2 : Verified 16 false 0 2 11 (Radix.book 2).first :=
  join_first (f := checkRows 16 false 0 2 11 (Radix.book 2).first)
    first2_1 first2_2 first2_3 first2_4 first2_5 first2_6 first2_7

theorem raw2_123 : [1,2,3].all (checkRows 16 false 1 2 7 (Radix.book 2).raw) = true := by decide +kernel
theorem raw2_45 : [4,5].all (checkRows 16 false 1 2 7 (Radix.book 2).raw) = true := by decide +kernel
theorem raw2_67 : [6,7].all (checkRows 16 false 1 2 7 (Radix.book 2).raw) = true := by decide +kernel

theorem raw2 : Verified 16 false 1 2 7 (Radix.book 2).raw :=
  join_small (f := checkRows 16 false 1 2 7 (Radix.book 2).raw)
    raw2_123 raw2_45 raw2_67

theorem synth2_123 : [1,2,3].all (checkRows 16 true 1 2 7 (Radix.book 2).synth) = true := by decide +kernel
theorem synth2_45 : [4,5].all (checkRows 16 true 1 2 7 (Radix.book 2).synth) = true := by decide +kernel
theorem synth2_67 : [6,7].all (checkRows 16 true 1 2 7 (Radix.book 2).synth) = true := by decide +kernel

theorem synth2 : Verified 16 true 1 2 7 (Radix.book 2).synth :=
  join_small (f := checkRows 16 true 1 2 7 (Radix.book 2).synth)
    synth2_123 synth2_45 synth2_67

theorem wide2_123 : [1,2,3].all (checkRows 32 false 1 2 7 (Radix.book 2).wide) = true := by decide +kernel
theorem wide2_45 : [4,5].all (checkRows 32 false 1 2 7 (Radix.book 2).wide) = true := by decide +kernel
theorem wide2_67 : [6,7].all (checkRows 32 false 1 2 7 (Radix.book 2).wide) = true := by decide +kernel

theorem wide2 : Verified 32 false 1 2 7 (Radix.book 2).wide :=
  join_small (f := checkRows 32 false 1 2 7 (Radix.book 2).wide)
    wide2_123 wide2_45 wide2_67

theorem power2 : Radix.FourBooks 2 :=
  complete (by decide) first2 raw2 synth2 wide2

theorem verified : ∀ k ≤ 2, Radix.FourBooks k := by
  intro k hk
  interval_cases k
  exacts [power0,power1,power2]

open Local11 Window

theorem fits {i q : ℕ} (hi : i < 3) (lo : 2 ≤ q) (up : q ≤ 28) : Radix.Fits q i :=
  Radix.all_fits verified hi lo up

theorem bins {i q : ℕ} (hi : i < 3) (lo : 2 ≤ q) (up : q ≤ 28) :
    Marginal.Bins (coverage (U := owners i) (q := q)) ((source7 i q).bins.filter active17)
      (Marginal.uniform _) :=
  Radix.all_bins verified hi lo up

theorem live_of_moments_counts
    (mom : ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
      marginal (owners i) q 1 ≤ Loss.units 200 (source7 i q).mean ∧
      marginal (owners i) q 2 ≤ Loss.units 232 (source7 i q).sec)
    (loss : ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
      Counts (source7 i q).fork (forkShare : Cost (owners i) q) ∧
      Counts (source7 i q).next2 (earlyShare : Cost (owners i) q) ∧
      Counts (source7 i q).next3 (lateShare : Cost (owners i) q)) : LiveMarginals :=
  Radix.live_of_bounds mom (fun _ hi _ lo up => fits hi lo up) loss

end
end Pair54.Row.Live.Head.Strip
