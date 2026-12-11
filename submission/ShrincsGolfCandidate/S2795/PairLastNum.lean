import ShrincsGolfCandidate.S2795.PairLastMom
import ShrincsGolfCandidate.S2795.PairD0Sound
/-!
# Kernel program for the moments of the last round (`LNum.lean`)

`NP` packs the word counts `tN a b c` in bytes (checked by `npC`). `numC` forms the signed coefficients once and then sums powers for each load.
-/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option linter.unusedSectionVars false
namespace P512L
open P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitFast (nth forceL forceL_eq)
open ShrincsGolfCandidate.S2795 (digitsOf words words_length)
open Finset

/-! ### Word counts -/
theorem sum_getD {α : Type} (F : α → ℕ) (d : α) : ∀ L : List α, ∑ i ∈ range L.length, F (L.getD i d) = (L.map F).sum
  | [] => by simp
  | a :: L => by rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD F d L]; simp [add_comm]
theorem sum_lr (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, sum_range_succ, List.map_append, List.sum_append, ih]; simp
theorem sum_fl {α : Type} (q : α → Bool) (g : α → ℕ) (l : List α) : ((l.filter q).map g).sum = (l.map fun y => if q y then g y else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : q a <;> simp [h, ih]
theorem sum_fm {α β : Type} (f : α → List β) (g : β → ℕ) (l : List α) : ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem w14 : words 14 = (List.range 10).flatMap fun x => ((List.range 15).filter fun y => Nat.ble 1 (x + y) && Nat.ble (x + y) 20).map fun y => [x, y, 20 - x - y] := by decide +kernel

theorem nQ_sum (a b c : ℕ) : nQ a b c = ∑ x ∈ range 10, ∑ y ∈ range 15, if (1 ≤ x + y ∧ x + y ≤ 20) ∧ x < a ∧ y < b ∧ 20 - x - y < c then 1 else 0 := by
  have L := words_length 14 (by decide)
  have e := sum_getD (fun w : List ℕ => if w.getD 0 0 < a ∧ w.getD 1 0 < b ∧ w.getD 2 0 < c then 1 else 0) [] (words 14)
  rw [L, w14, sum_fm, sum_lr, ← w14] at e
  unfold nQ dg digitsOf
  rw [← Finset.sum_range fun k => if ((words 14).getD k []).getD 0 0 < a ∧ ((words 14).getD k []).getD 1 0 < b ∧ ((words 14).getD k []).getD 2 0 < c then 1 else 0]
  refine e.trans (sum_congr rfl fun x _ => ?_)
  rw [List.map_map, sum_fl, sum_lr]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : 1 ≤ x + y ∧ x + y ≤ 20 <;> simp [h]

/-- One value of the first digit: an interval of second digits. -/
def nRow (b c x : ℕ) : ℕ := Nat.sub (Nat.min b (Nat.sub 21 x)) (Nat.max (Nat.sub (Nat.sub 21 x) c) (Nat.sub 1 x))
noncomputable def sumG {α : Type} (g : α → ℕ) (l : List α) : ℕ := List.rec 0 (fun a _ ih => Nat.add (g a) ih) l
theorem sumG_eq {α : Type} (g : α → ℕ) (l : List α) : sumG g l = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
theorem sumG_r {α : Type} (g : α → ℕ) (f : ℕ → α) (n : ℕ) : sumG g ((List.range n).map f) = ∑ i ∈ range n, g (f i) := by rw [sumG_eq, List.map_map, sum_lr]; rfl
theorem nQ_row {a b c : ℕ} (ha : a ≤ 10) (hb : b ≤ 15) : nQ a b c = sumG (nRow b c) (List.range a) := by
  rw [nQ_sum, sumG_eq, sum_lr]
  have : range a = (range 10).filter fun x => x < a := by ext x; simp; omega
  rw [this, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have hx := mem_range.mp hx
  by_cases h : x < a
  · rw [if_pos h, ← card_filter]
    have e : ((range 15).filter fun y => (1 ≤ x + y ∧ x + y ≤ 20) ∧ x < a ∧ y < b ∧ 20 - x - y < c) = Ico (max (21 - x - c) (1 - x)) (min b (21 - x)) := by
      ext y; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [e, Nat.card_Ico]; rfl
  · rw [if_neg h]; exact sum_eq_zero fun y _ => if_neg fun c => h c.2.1

def NP : ℕ := 0x8f8d8a86817b746c63594f453b31271e160f090400008886837f7a746d655c52483e342a2119120c07030000807e7b77726c655d544a40362c231b140e09050200007775726e69635c544b41372d241c150f0a06030100006d6b68645f59524a41372d241c150f0a06030100000063615e5a554f4840372d241c150f0a06030100000000595754504b453e362d241c150f0a06030100000000004f4d4a46413b342c241c150f0a0603010000000000004543403c37312a231c150f0a060301000000000000003b3936322d27211b150f0a0603010000000000000000312f2c28231e19140f0a0603010000000000000000002725221e1a16120e0a060301000000000000000000001d1b1815120f0c09060301000000000000000000000013110f0d0b090705030100000000000000000000000009080706050403020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083817e7a756f6860574e453c332a2119120c070300007c7a77736e68615950473e352c231b140e090502000074726f6b66605951483f362d241c150f0a06030100006b6966625d5750483f362d241c150f0a06030100000062605d59544e473f362d241c150f0a06030100000000595754504b453e362d241c150f0a0603010000000000504e4b47423c352d241c150f0a0603010000000000004745423e39332c241c150f0a060301000000000000003e3c3935302a231c150f0a06030100000000000000003533302c27211b150f0a0603010000000000000000002c2a27231e19140f0a0603010000000000000000000023211e1a16120e0a06030100000000000000000000001a1815120f0c09060301000000000000000000000000110f0d0b0907050301000000000000000000000000000807060504030201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007674716d68625b534b433b332b231b140e09050200006f6d6a66615b544c443c342c241c150f0a06030100006765625e59534c443c342c241c150f0a0603010000005f5d5a56514b443c342c241c150f0a060301000000005755524e49433c342c241c150f0a06030100000000004f4d4a46413b342c241c150f0a0603010000000000004745423e39332c241c150f0a060301000000000000003f3d3a36312b241c150f0a06030100000000000000003735322e29231c150f0a0603010000000000000000002f2d2a26211b150f0a060301000000000000000000002725221e19140f0a06030100000000000000000000001f1d1a16120e0a0603010000000000000000000000001715120f0c09060301000000000000000000000000000f0d0b090705030100000000000000000000000000000706050403020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006866635f5a544d463f38312a231c150f0a0603010000615f5c58534d463f38312a231c150f0a0603010000005a5855514c463f38312a231c150f0a0603010000000053514e4a453f38312a231c150f0a06030100000000004c4a47433e38312a231c150f0a0603010000000000004543403c37312a231c150f0a060301000000000000003e3c3935302a231c150f0a06030100000000000000003735322e29231c150f0a060301000000000000000000302e2b27221c150f0a06030100000000000000000000292724201b150f0a060301000000000000000000000022201d19140f0a0603010000000000000000000000001b1916120e0a0603010000000000000000000000000014120f0c0906030100000000000000000000000000000d0b0907050301000000000000000000000000000000060504030201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000595754504b453f39332d27211b150f0a06030100000053514e4a453f39332d27211b150f0a060301000000004d4b48443f39332d27211b150f0a06030100000000004745423e39332d27211b150f0a060301000000000000413f3c38332d27211b150f0a060301000000000000003b3936322d27211b150f0a06030100000000000000003533302c27211b150f0a0603010000000000000000002f2d2a26211b150f0a06030100000000000000000000292724201b150f0a060301000000000000000000000023211e1a150f0a0603010000000000000000000000001d1b18140f0a060301000000000000000000000000001715120e0a0603010000000000000000000000000000110f0c090603010000000000000000000000000000000b0907050301000000000000000000000000000000000504030201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a4845413c37322d28231e19140f0a060301000000004543403c37322d28231e19140f0a0603010000000000403e3b37322d28231e19140f0a0603010000000000003b3936322d28231e19140f0a060301000000000000003634312d28231e19140f0a0603010000000000000000312f2c28231e19140f0a0603010000000000000000002c2a27231e19140f0a060301000000000000000000002725221e19140f0a060301000000000000000000000022201d19140f0a0603010000000000000000000000001d1b18140f0a060301000000000000000000000000001816130f0a060301000000000000000000000000000013110e0a0603010000000000000000000000000000000e0c0906030100000000000000000000000000000000090705030100000000000000000000000000000000000403020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b3936322e2a26221e1a16120e0a06030100000000003735322e2a26221e1a16120e0a06030100000000000033312e2a26221e1a16120e0a060301000000000000002f2d2a26221e1a16120e0a06030100000000000000002b2926221e1a16120e0a0603010000000000000000002725221e1a16120e0a0603010000000000000000000023211e1a16120e0a06030100000000000000000000001f1d1a16120e0a0603010000000000000000000000001b1916120e0a060301000000000000000000000000001715120e0a060301000000000000000000000000000013110e0a0603010000000000000000000000000000000f0d0a060301000000000000000000000000000000000b090603010000000000000000000000000000000000070503010000000000000000000000000000000000000302010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c2a2724211e1b1815120f0c09060301000000000000292724211e1b1815120f0c09060301000000000000002624211e1b1815120f0c09060301000000000000000023211e1b1815120f0c09060301000000000000000000201e1b1815120f0c09060301000000000000000000001d1b1815120f0c0906030100000000000000000000001a1815120f0c090603010000000000000000000000001715120f0c090603010000000000000000000000000014120f0c090603010000000000000000000000000000110f0c090603010000000000000000000000000000000e0c09060301000000000000000000000000000000000b09060301000000000000000000000000000000000008060301000000000000000000000000000000000000050301000000000000000000000000000000000000000201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d1b19171513110f0d0b0907050301000000000000001b19171513110f0d0b0907050301000000000000000019171513110f0d0b0907050301000000000000000000171513110f0d0b0907050301000000000000000000001513110f0d0b0907050301000000000000000000000013110f0d0b0907050301000000000000000000000000110f0d0b0907050301000000000000000000000000000f0d0b090705030100000000000000000000000000000d0b09070503010000000000000000000000000000000b090705030100000000000000000000000000000000090705030100000000000000000000000000000000000705030100000000000000000000000000000000000005030100000000000000000000000000000000000000030100000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0d0c0b0a09080706050403020100000000000000000d0c0b0a0908070605040302010000000000000000000c0b0a090807060504030201000000000000000000000b0a09080706050403020100000000000000000000000a090807060504030201000000000000000000000000090807060504030201000000000000000000000000000807060504030201000000000000000000000000000007060504030201000000000000000000000000000000060504030201000000000000000000000000000000000504030201000000000000000000000000000000000004030201000000000000000000000000000000000000030201000000000000000000000000000000000000000201000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- Byte `(a, b, c)` of `N`. -/
def nt (N a b c : ℕ) : ℕ := Nat.mod (Nat.div N (Nat.pow 2 (Nat.mul 8 (Nat.add (Nat.mul (Nat.add (Nat.mul a 17) b) 22) c)))) 256
noncomputable def npC (N : ℕ) : Bool := allL (fun a => allL (fun b => allL (fun c =>
  Nat.beq (nt N a b c) (cond (Nat.ble a 10) (cond (Nat.ble b 15) (cond (Nat.ble c 20) (sumG (nRow b c) (List.range a)) 0) 0) 0)) (List.range 22)) (List.range 17)) (List.range 12)
def TbOk (N : ℕ) : Prop := ∀ a < 12, ∀ b < 17, ∀ c < 22, nt N a b c = tN a b c
theorem np_ok {N : ℕ} (h : npC N = true) : TbOk N := fun a ha b hb c hc => by
  have := Nat.eq_of_beq_eq_true (allL_ok (allL_ok (allL_ok h a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc))
  rw [this]
  have t : ∀ {m n : ℕ}, m ≤ n → Nat.ble m n = true := fun h => Nat.ble_eq_true_of_le h
  have f : ∀ {m n : ℕ}, ¬ m ≤ n → Nat.ble m n = false := fun h => Bool.eq_false_iff.mpr fun e => h (Nat.le_of_ble_eq_true e)
  unfold tN
  by_cases h1 : a ≤ 10
  · by_cases h2 : b ≤ 15
    · by_cases h3 : c ≤ 20
      · rw [if_pos ⟨h1, h2, h3⟩, t h1, t h2, t h3, nQ_row h1 h2]; rfl
      · rw [if_neg (by omega), t h1, t h2, f h3]; rfl
    · rw [if_neg (by omega), t h1, f h2]; rfl
  · rw [if_neg (by omega), f h1, cond_false]
theorem np : TbOk NP := np_ok (by decide +kernel)

/-! ### Signed sums over ℕ -/
def ps3 (f : ℕ → ℕ → ℕ → ℕ) (i j k : ℕ) : ℕ := f i j k + f i (j + 1) (k + 1) + f (i + 1) j (k + 1) + f (i + 1) (j + 1) k
def ng3 (f : ℕ → ℕ → ℕ → ℕ) (i j k : ℕ) : ℕ := f i j (k + 1) + f i (j + 1) k + f (i + 1) j k + f (i + 1) (j + 1) (k + 1)
def bN (g c : ℕ → ℕ → ℕ → ℕ) (n1 n2 n3 a : ℕ) : ℕ := ∑ i ∈ range (n1 + 1), ∑ j ∈ range (n2 + 1), ∑ k ∈ range (n3 + 1), g i j k * c i j k ^ a
theorem bx_nat (f : ℕ → ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℕ → ℕ) (n1 n2 n3 a : ℕ) : bx n1 n2 n3 (fun i j k => (f i j k : ℚ)) c a = (bN (ps3 f) c n1 n2 n3 a : ℚ) - bN (ng3 f) c n1 n2 n3 a := by
  unfold bx bN
  push_cast
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  unfold D3 D2 ps3 ng3
  push_cast; ring

/-! ### Program -/
noncomputable def fn4 {β : Type} : List (List (List (List ℕ))) → (List (List (List (List ℕ))) → β) → β := forceL fn3
theorem fn4_eq {β : Type} (l : List (List (List (List ℕ)))) (k : List (List (List (List ℕ))) → β) : fn4 l k = k l := forceL_eq fn3_eq l k
/-- Coefficients of the mean (plus, minus), of the second moment at one leaf, and the number of signatures. -/
noncomputable def eA (N i j k : ℕ) : List ℕ :=
  fn (Nat.succ i) fun i' => fn (Nat.succ j) fun j' => fn (Nat.succ k) fun k' =>
  fn (nt N i j k) fun a => fn (nt N i j' k') fun b => fn (nt N i' j k') fun c => fn (nt N i' j' k) fun d =>
  fn (nt N i j k') fun e => fn (nt N i j' k) fun f => fn (nt N i' j k) fun g => fn (nt N i' j' k') fun h =>
  [a + b + c + d, e + f + g + h, a * a + b * b + c * c + d * d, e * e + f * f + g * g + h * h,
    Nat.add (Nat.add a (cond (Nat.ble 15 j) (nt N i (cond (Nat.beq k 0) 14 15) 20) 0)) (cond (Nat.ble 10 i) 286 0)]
/-- Two sibling leaves. -/
noncomputable def eS (N i j k : ℕ) : List ℕ :=
  fn (Nat.succ i) fun i' => fn (Nat.succ j) fun j' => fn (Nat.succ k) fun k' =>
  fn (nt N i 15 j) fun a => fn (nt N i 15 j') fun b => fn (nt N i 15 k) fun c => fn (nt N i 15 k') fun d =>
  fn (nt N i' 15 j) fun e => fn (nt N i' 15 j') fun f => fn (nt N i' 15 k) fun g => fn (nt N i' 15 k') fun h =>
  [a * c + b * d + e * h + f * g, a * d + b * c + e * g + f * h,
    Nat.add (Nat.add (nt N i (cond (Nat.beq k 0) 14 15) j) (nt N i (cond (Nat.beq j 0) 14 15) k)) (cond (Nat.ble 10 i) 286 0)]
/-- One half. -/
noncomputable def eH (N j k : ℕ) : List ℕ :=
  [nt N 10 j k + nt N 10 (Nat.succ j) (Nat.succ k), nt N 10 j (Nat.succ k) + nt N 10 (Nat.succ j) k,
    Nat.add (nt N 10 j k) (cond (Nat.ble 15 j) (nt N 10 (cond (Nat.beq k 0) 14 15) 20) 0)]
/-- Sum of entry `x` times the power `a` of entry `y`. -/
noncomputable def sw2 (x y a : ℕ) (L : List (List (List ℕ))) : ℕ := sumG (sumG fun e => Nat.mul (nth 0 e x) (Nat.pow (nth 0 e y) a)) L
noncomputable def sw3 (x y a : ℕ) (L : List (List (List (List ℕ)))) : ℕ := sumG (sw2 x y a) L
noncomputable def tb2 (f : ℕ → ℕ → List ℕ) (n m : ℕ) : List (List (List ℕ)) := (List.range n).map fun j => (List.range m).map fun k => f j k
noncomputable def tb3 (f : ℕ → ℕ → ℕ → List ℕ) (l n m : ℕ) : List (List (List (List ℕ))) := (List.range l).map fun i => tb2 (f i) n m
/-- Half sums for all loads. -/
noncomputable def halfs (H : List (List (List ℕ))) : List ℕ := (List.range 29).map fun a => Nat.sub (sw2 0 2 a H) (sw2 1 2 a H)
noncomputable def facs : List ℕ := (List.range 29).map Nat.factorial
noncomputable def conv (P F : List ℕ) (a : ℕ) : ℕ := sumG (fun m => Nat.mul (Nat.mul (nth 0 P m) (nth 0 P (Nat.sub a m)))
  (Nat.div (nth 0 F a) (Nat.mul (nth 0 F m) (nth 0 F (Nat.sub a m))))) (List.range (Nat.succ a))
/-- **The check**: `u a / 2 ^ 96` bounds the mean, `v a / 2 ^ 96` the second moment, for all `a ≤ 28`. -/
noncomputable def numC (N : ℕ) (u v : List ℕ) : Bool :=
  fn4 (tb3 (eA N) 11 16 21) fun A => fn4 (tb3 (eS N) 11 21 21) fun S => fn3 (tb2 (eH N) 16 21) fun H => fn1 (halfs H) fun P => fn1 facs fun F =>
  allL (fun a => fn (Nat.pow 2 96) fun s => fn (Nat.pow 572 a) fun d =>
    cond (Nat.ble (sw2 1 2 a H) (sw2 0 2 a H)) (cond (Nat.ble (Nat.mul s (sw3 0 4 a A)) (Nat.add (Nat.mul s (sw3 1 4 a A)) (Nat.mul (nth 0 u a) (Nat.mul 143 d))))
      (Nat.ble (Nat.mul s (Nat.add (Nat.add (sw3 2 4 a A) (sw3 0 2 a S)) (Nat.mul 2 (conv P F a))))
        (Nat.add (Nat.mul s (Nat.add (sw3 3 4 a A) (sw3 1 2 a S))) (Nat.mul (nth 0 v a) (Nat.mul (Nat.mul 143 572) d)))) false) false) (List.range 29)

def lu : List ℕ := [0,139479380434912032537903185,6953506356230165085991069972,16658892064718176530233700251,25133773766912660085140059649,32170748976347957640283000943,37954862989522774491407143478,42706373653688958125492685755,46624877979496947469202290067,49877902406421901275478287130,52600813016900043743865562206,54900681656606388632432701690,56861264015448963014095463791,58547804680830136240332251578,60011162014456466558624770490,61291138319822294576779976612,62419076430506600122882839624,63419844784298564868208018788,64313339512637399430176091223,65115616544806182823535676880,65839745123297931287441046825,66496453389321512050526236799,67094619276089218907137969677,67641646247241214237191503801,68143753032523545470366051727,68606198805108174927198105825,69033459591103791341619120132,69429367577784699474476907250,69797221983295974330833780654]
def lv : List ℕ := [0,247231807783327952002403,986118116261673110252834331,4535796263724582038520914355,9498243850359473084982839346,14860842727332807357583065014,20063123989442841300513573274,24854903889573366068617532986,29156487521916149199139660069,32971788777225973720393709960,36340786384124030817583014141,39315323872057850406368472646,41947651174304329432880482661,44285572011542196922596612539,46370855072541471170599119074,48239158815308715841228720821,49920584976657614948293833083,51440431665295270057731988189,52819950557504468697399221008,54077028937942704392579755689,55226772833192109927571105728,56281992304716550908381197023,57253599719891673646869975333,58150934481379913412696215877,58982027252816307332367084555,59753815106607619377572199038,60472317133601958323802883106,61142778276778743967893362494,61769787618084355042753235019]
theorem num_ck : numC NP lu lv = true := by decide +kernel

/-! ### Soundness -/
theorem sw2_tb (f : ℕ → ℕ → List ℕ) (n m x y a : ℕ) : sw2 x y a (tb2 f n m) = ∑ j ∈ range n, ∑ k ∈ range m, nth 0 (f j k) x * nth 0 (f j k) y ^ a := by
  unfold sw2 tb2
  rw [sumG_r]
  exact sum_congr rfl fun j _ => sumG_r _ _ _
theorem sw3_tb (f : ℕ → ℕ → ℕ → List ℕ) (l n m x y a : ℕ) : sw3 x y a (tb3 f l n m) = ∑ i ∈ range l, ∑ j ∈ range n, ∑ k ∈ range m, nth 0 (f i j k) x * nth 0 (f i j k) y ^ a := by
  unfold sw3 tb3
  rw [sumG_r]
  exact sum_congr rfl fun j _ => sw2_tb _ _ _ _ _ _
theorem c0 (j : ℕ) : cond (Nat.beq j 0) 14 15 = if j = 0 then 14 else 15 := by cases j <;> rfl
theorem cble (m n x : ℕ) : cond (Nat.ble m n) x 0 = if m ≤ n then x else 0 := by
  by_cases h : m ≤ n
  · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
  · rw [if_neg h, Bool.eq_false_iff.mpr fun e => h (Nat.le_of_ble_eq_true e)]; rfl
theorem tNQ {a b c : ℕ} (ha : a ≤ 10) (hb : b ≤ 15) (hc : c ≤ 20) : tN a b c = nQ a b c := if_pos ⟨ha, hb, hc⟩

variable {N : ℕ}
theorem eA_eq (T : TbOk N) {i j k : ℕ} (hi : i < 11) (hj : j < 16) (hk : k < 21) :
    eA N i j k = [ps3 tN i j k, ng3 tN i j k, ps3 (fun a b c => tN a b c ^ 2) i j k, ng3 (fun a b c => tN a b c ^ 2) i j k, cA i j k] := by
  have q : (if k = 0 then 14 else 15) ≤ 15 := by split_ifs <;> omega
  unfold eA
  simp only [fn_eq, c0, cble]
  rw [T i (by omega) j (by omega) k (by omega), T i (by omega) j.succ (by omega) k.succ (by omega), T i.succ (by omega) j (by omega) k.succ (by omega),
    T i.succ (by omega) j.succ (by omega) k (by omega), T i (by omega) j (by omega) k.succ (by omega), T i (by omega) j.succ (by omega) k (by omega),
    T i.succ (by omega) j (by omega) k (by omega), T i.succ (by omega) j.succ (by omega) k.succ (by omega), T i (by omega) _ (by omega) 20 (by omega)]
  unfold ps3 ng3 cA
  rw [← tNQ (by omega) (by omega) (by omega), ← tNQ (a := i) (b := if k = 0 then 14 else 15) (c := 20) (by omega) q (by omega)]
  simp only [sq]; rfl
theorem eS_eq (T : TbOk N) {i j k : ℕ} (hi : i < 11) (hj : j < 21) (hk : k < 21) :
    eS N i j k = [ps3 (fun a c d => tN a 15 c * tN a 15 d) i j k, ng3 (fun a c d => tN a 15 c * tN a 15 d) i j k, cS i j k] := by
  have q : ∀ k, (if k = 0 then 14 else 15) ≤ 15 := fun k => by split_ifs <;> omega
  have q1 := q j
  have q2 := q k
  unfold eS
  simp only [fn_eq, c0, cble]
  rw [T i (by omega) 15 (by omega) j (by omega), T i (by omega) 15 (by omega) j.succ (by omega), T i (by omega) 15 (by omega) k (by omega), T i (by omega) 15 (by omega) k.succ (by omega),
    T i.succ (by omega) 15 (by omega) j (by omega), T i.succ (by omega) 15 (by omega) j.succ (by omega), T i.succ (by omega) 15 (by omega) k (by omega),
    T i.succ (by omega) 15 (by omega) k.succ (by omega), T i (by omega) (if k = 0 then 14 else 15) (by omega) j (by omega), T i (by omega) (if j = 0 then 14 else 15) (by omega) k (by omega)]
  unfold ps3 ng3 cS
  rw [← tNQ (a := i) (b := if k = 0 then 14 else 15) (c := j) (by omega) q2 (by omega), ← tNQ (a := i) (b := if j = 0 then 14 else 15) (c := k) (by omega) q1 (by omega)]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, rfl⟩ <;> simp only
theorem eH_eq (T : TbOk N) {j k : ℕ} (hj : j < 16) (hk : k < 21) :
    eH N j k = [tN 10 j k + tN 10 (j + 1) (k + 1), tN 10 j (k + 1) + tN 10 (j + 1) k, cH j k] := by
  have q : (if k = 0 then 14 else 15) ≤ 15 := by split_ifs <;> omega
  unfold eH
  simp only [c0, cble]
  rw [T 10 (by omega) j (by omega) k (by omega), T 10 (by omega) j.succ (by omega) k.succ (by omega), T 10 (by omega) j (by omega) k.succ (by omega),
    T 10 (by omega) j.succ (by omega) k (by omega), T 10 (by omega) _ (by omega) 20 (by omega)]
  unfold cH
  rw [← tNQ (by omega) (by omega) (by omega), ← tNQ (a := 10) (b := if k = 0 then 14 else 15) (c := 20) (by omega) q (by omega)]
  rfl

theorem sA_ok (T : TbOk N) {x : ℕ} {g : ℕ → ℕ → ℕ → ℕ} (hg : ∀ i j k, i < 11 → j < 16 → k < 21 → nth 0 (eA N i j k) x = g i j k) (a : ℕ) : sw3 x 4 a (tb3 (eA N) 11 16 21) = bN g cA 10 15 20 a := by
  rw [sw3_tb]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hi := mem_range.mp hi; have hj := mem_range.mp hj; have hk := mem_range.mp hk
  rw [hg i j k hi hj hk, eA_eq T hi hj hk]; rfl
theorem sS_ok (T : TbOk N) {x : ℕ} {g : ℕ → ℕ → ℕ → ℕ} (hg : ∀ i j k, i < 11 → j < 21 → k < 21 → nth 0 (eS N i j k) x = g i j k) (a : ℕ) : sw3 x 2 a (tb3 (eS N) 11 21 21) = bN g cS 10 20 20 a := by
  rw [sw3_tb]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hi := mem_range.mp hi; have hj := mem_range.mp hj; have hk := mem_range.mp hk
  rw [hg i j k hi hj hk, eS_eq T hi hj hk]; rfl
theorem sH_ok (T : TbOk N) (a : ℕ) : SH a = (sw2 0 2 a (tb2 (eH N) 16 21) : ℚ) - sw2 1 2 a (tb2 (eH N) 16 21) := by
  rw [sw2_tb, sw2_tb]
  unfold SH
  push_cast
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [eH_eq T (mem_range.mp hj) (mem_range.mp hk)]
  change _ = ((tN 10 j k + tN 10 (j + 1) (k + 1) : ℕ) : ℚ) * (cH j k : ℚ) ^ a - ((tN 10 j (k + 1) + tN 10 (j + 1) k : ℕ) : ℚ) * (cH j k : ℚ) ^ a
  unfold D2; push_cast; ring

theorem nth_mr {f : ℕ → ℕ} {n i : ℕ} (h : i < n) : nth 0 ((List.range n).map f) i = f i := by
  rw [ShrincsGolfCandidate.M167_2832.SplitFast.nth_eq]; simp [h]

/-- **Moments of the last round** for all owner loads up to 28. -/
theorem num_ok (T : TbOk N) {u v : List ℕ} (h : numC N u v = true) {a : ℕ} (ha : a ≤ 28) : r1 a ≤ ((nth 0 u a : ℕ) : ℚ) / 2 ^ 96 ∧ r2 a ≤ ((nth 0 v a : ℕ) : ℚ) / 2 ^ 96 := by
  unfold numC at h
  simp only [fn_eq, fn1_eq, fn3_eq, fn4_eq] at h
  have hh : ∀ m ≤ 28, SH m = ((nth 0 (halfs (tb2 (eH N) 16 21)) m : ℕ) : ℚ) := fun m hm => by
    have le := Nat.le_of_ble_eq_true (cond_tt (allL_ok h m (List.mem_range.mpr (by omega)))).1
    unfold halfs
    rw [nth_mr (by omega), sH_ok T]
    exact (Nat.cast_sub le).symm
  obtain ⟨-, h⟩ := cond_tt (allL_ok h a (List.mem_range.mpr (by omega)))
  obtain ⟨h1, h2⟩ := cond_tt h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have cv : HH a = (conv (halfs (tb2 (eH N) 16 21)) facs a : ℚ) := by
    unfold conv HH
    rw [sumG_eq, sum_lr]
    push_cast
    refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.mp hm
    rw [hh m (by omega), hh (a - m) (by omega), Nat.choose_eq_factorial_div_factorial (by omega)]
    unfold facs
    rw [nth_mr (i := a) (by omega), nth_mr (i := m) (by omega), nth_mr (i := a.sub m) (by simp only [Nat.sub_eq]; omega)]
    rw [← Nat.cast_mul, ← Nat.cast_mul]; rfl
  rw [sA_ok T (g := ps3 tN) (fun i j k a b c => by rw [eA_eq T a b c]; rfl), sA_ok T (g := ng3 tN) (fun i j k a b c => by rw [eA_eq T a b c]; rfl)] at h1
  rw [sA_ok T (g := ps3 fun a b c => tN a b c ^ 2) (fun i j k a b c => by rw [eA_eq T a b c]; rfl), sA_ok T (g := ng3 fun a b c => tN a b c ^ 2) (fun i j k a b c => by rw [eA_eq T a b c]; rfl),
    sS_ok T (g := ps3 fun a c d => tN a 15 c * tN a 15 d) (fun i j k a b c => by rw [eS_eq T a b c]; rfl),
    sS_ok T (g := ng3 fun a c d => tN a 15 c * tN a 15 d) (fun i j k a b c => by rw [eS_eq T a b c]; rfl)] at h2
  have e1 : S1 a = _ := bx_nat tN cA 10 15 20 a
  have e2 : S2 a = _ := (by unfold S2; push_cast; rfl : S2 a = bx 10 15 20 (fun i j k => ((tN i j k ^ 2 : ℕ) : ℚ)) cA a).trans (bx_nat (fun a b c => tN a b c ^ 2) cA 10 15 20 a)
  have e3 : SS a = _ := (by unfold SS; push_cast; rfl : SS a = bx 10 20 20 (fun i j k => ((tN i 15 j * tN i 15 k : ℕ) : ℚ)) cS a).trans (bx_nat (fun a c d => tN a 15 c * tN a 15 d) cS 10 20 20 a)
  unfold r1 r2
  rw [cv, e1, e2, e3]
  generalize bN (ps3 tN) cA 10 15 20 a = x1 at *
  generalize bN (ng3 tN) cA 10 15 20 a = x2 at *
  generalize bN (ps3 fun a b c => tN a b c ^ 2) cA 10 15 20 a = x3 at *
  generalize bN (ng3 fun a b c => tN a b c ^ 2) cA 10 15 20 a = x4 at *
  generalize bN (ps3 fun a c d => tN a 15 c * tN a 15 d) cS 10 20 20 a = x5 at *
  generalize bN (ng3 fun a c d => tN a 15 c * tN a 15 d) cS 10 20 20 a = x6 at *
  generalize conv (halfs (tb2 (eH N) 16 21)) facs a = y at *
  generalize nth 0 u a = p at *
  generalize nth 0 v a = q at *
  have h1 : 2 ^ 96 * x1 ≤ 2 ^ 96 * x2 + p * (143 * 572 ^ a) := h1
  have h2 : 2 ^ 96 * (x3 + x5 + 2 * y) ≤ 2 ^ 96 * (x4 + x6) + q * (143 * 572 * 572 ^ a) := h2
  have h1 : (2 : ℚ) ^ 96 * x1 ≤ 2 ^ 96 * x2 + p * (143 * 572 ^ a) := by exact_mod_cast h1
  have h2 : (2 : ℚ) ^ 96 * (x3 + x5 + 2 * y) ≤ 2 ^ 96 * (x4 + x6) + q * (143 * 572 * 572 ^ a) := by exact_mod_cast h2
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
theorem num28 {a : ℕ} (ha : a ≤ 28) : r1 a ≤ ((nth 0 lu a : ℕ) : ℚ) / 2 ^ 96 ∧ r2 a ≤ ((nth 0 lv a : ℕ) : ℚ) / 2 ^ 96 := num_ok np num_ck ha
end P512L
