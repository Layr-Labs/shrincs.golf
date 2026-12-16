-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWJ9Bands

/-! Second-column prices at each active shape and normalized shared mask. -/
namespace ShrincsGolfCandidate.J9.Adjust.Bands.Mask
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Pairs.Early
open Pair54.Row.Live.Pairs.Early.Collect Finset Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

abbrev ceiling (s : Bool) := Head.cap 16 s 1

def slope (s : Bool) (k a b c d : ℕ) :=
  let t := ceiling s
  Head.D (t 0) a fun u => Head.D (t 1) b fun v =>
    Head.D (t 2) c fun w => Head.D (t 3) d fun z =>
      mark k (CDF.read (CDF.grid 16 s 1) u v w z)

def factorAt (a n : ℕ) := if n = 0 then 1 else Nat.pow a n

def productAt (s : Bool) (x : Shape) (a b c d : ℕ) :=
  let t := ceiling s
  let f := CDF.read (CDF.grid 16 s 1)
  factorAt (f (t 0) (t 1) (t 2) (t 3)) (x 0) *
    factorAt (f a (t 1) (t 2) (t 3)) (x 1) *
    factorAt (f a b (t 2) (t 3)) (x 2) *
    factorAt (f a b c (t 3)) (x 3) *
    factorAt (f a b c d) (x 4)

def termAt (s : Bool) (k : ℕ) (x : Shape) (a b c d : ℕ) : ℤ :=
  let h := slope s k a b c d
  if h = 0 then 0 else h * (productAt s x a b c d : ℤ)

def along (n : ℕ) (bit : Bool) (v : ℕ) (f : ℕ → ℤ) :=
  force n fun m => if bit || !(Nat.beq v 0) then f m else Head.loop (m+1) f

def priceAt (s : Bool) (k : ℕ) (i j l : Bool) (x : Shape) :=
  let t := ceiling s
  along (t 3) i (x 3) fun d => along (t 2) j (x 2) fun c =>
    along (t 1) l (x 1) fun b => along (t 0) false (x 0) fun a =>
      termAt s k x a b c d

def acceptAt (k : ℕ) (i j l : Bool) (x : Shape) :=
  let p := priceAt false k i j l x
  let q := priceAt true k i j l x
  decide (rate k i j l x = if k = 0 then max p q else min p q)

def selectAt (n k : ℕ) (i j l : Bool) (x : Shape) :=
  if x 4 ≤ 4 ∧ (i = true → x 3 = 0) ∧ (j = true → x 2 = 0) ∧
    (l = true → x 1 = 0) ∧ n + quota i 1 + quota j 2 + quota l 4 +
      (if x 4 = 0 then 1 else 0) ≤ 6 then acceptAt k i j l x else true

def sliceAt (k n : ℕ) (a : ℕ) :=
  (List.range (n-a+1)).all fun b =>
    (List.range (n-a-b+1)).all fun c =>
      (List.range (n-a-b-c+1)).all fun d =>
        force (n-a-b-c-d) fun e =>
          [false,true].all fun i => [false,true].all fun j => [false,true].all fun l =>
            selectAt n k i j l ![e,d,c,b,a]

def stageAt (k n : ℕ) := (List.range (n+1)).all (sliceAt k n)

/- An opening or a positive exponent forces the coordinate to its cap.
   In either case all earlier contributions vanish. -/
def cut (C : Grid) (B : ℕ → Bool) (X : ℕ → ℕ) : ℕ → (Grid → ℤ) → ℤ
  | 0, f => f 0
  | n+1, f => along (C n) (B n) (X n) fun a =>
      cut C B X n fun w => f (Function.update w n a)

def survives (C : Grid) (B : ℕ → Bool) (X : ℕ → ℕ) (n : ℕ) (w : Grid) : Prop :=
  ∀ j < n, w j < C j → B j = false ∧ X j = 0

theorem cut_eq (C : Grid) (B : ℕ → Bool) (X : ℕ → ℕ) (n : ℕ)
    (f g : Grid → ℤ)
    (live : ∀ w, survives C B X n w → f w = g w)
    (dead : ∀ w, ¬ survives C B X n w → f w = 0) :
    Poly.box C n f = cut C B X n g := by
  induction n generalizing f g with
  | zero => exact live _ (by simp [survives])
  | succ n ih =>
    have step (a : ℕ) (ok : a < C n → B n = false ∧ X n = 0) :
        Poly.box C n (fun w => f (Function.update w n a)) =
          cut C B X n (fun w => g (Function.update w n a)) := by
      apply ih
      · intro w hw
        apply live
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
        · rw [Function.update_of_ne lt.ne]
          exact hw j lt
        · simpa using ok
      · intro w hw
        apply dead
        exact fun h => hw fun j hj lt =>
          h j (by omega) (by rwa [Function.update_of_ne hj.ne])
    rw [Poly.box,cut,along,Radix.force_eq]
    split
    next h =>
      rw [sum_range_succ,sum_eq_zero,zero_add]
      · exact step _ (by simp)
      intro a ha
      have z (w : Grid) : f (Function.update w n a) = 0 := by
        apply dead
        intro hw
        obtain ⟨hb,hx⟩ := hw n (by omega) (by simpa using mem_range.mp ha)
        simp [hb,hx] at h
      simp only [z,Poly.box_zero]
    next h =>
      rw [Head.loop_eq]
      refine sum_congr rfl fun a _ => step a fun _ => ?_
      simpa [Nat.beq_eq] using h

def switches (i j l : Bool) (d : ℕ) :=
  if d = 0 then false else if d = 1 then l else if d = 2 then j else i

def expAt (x : Shape) (d : ℕ) := x (Fin.ofNat 5 d)

theorem switch_eq (i j l : Bool) {d : ℕ} (hd : d < 4) :
    switches i j l d = true ↔ d ∈ bits i j l := by
  interval_cases d <;> cases i <;> cases j <;> cases l <;> decide

theorem vanishes (s i j l : Bool) (x : Shape) (w : Grid)
    (h : ¬ survives (ceiling s) (switches i j l) (expAt x) 4 w) :
    block (ceiling s) (bits i j l) x
      (fun u d => Head.pay 16 s 1 (restricted (ceiling s) u 4) u d.val) w = 0 := by
  unfold survives at h
  push Not at h
  obtain ⟨d,hd,lt,ne⟩ := h
  have mem : d ∈ restricted (ceiling s) w 4 := mem_filter.mpr ⟨mem_range.mpr hd,lt⟩
  rw [block]
  split
  next ok =>
    have no : switches i j l d = false := Bool.eq_false_iff.mpr fun e =>
      disjoint_left.mp ok mem ((switch_eq _ _ _ hd).mp e)
    have le : (Fin.ofNat 5 d).val = d := Nat.mod_eq_of_lt (by omega)
    apply prod_eq_zero (mem_univ (Fin.ofNat 5 d))
    simp only [Head.pay,le,mem,if_true,Nat.cast_zero]
    exact zero_pow (ne no)
  rfl

theorem factorAt_eq (a n : ℕ) : factorAt a n = a^n := by
  by_cases h : n = 0 <;> simp [factorAt,h,Nat.pow_eq]

theorem survives_eq (s i j l : Bool) (x : Shape) (w : Grid)
    (h : survives (ceiling s) (switches i j l) (expAt x) 4 w) :
    block (ceiling s) (bits i j l) x
      (fun u d => Head.pay 16 s 1 (restricted (ceiling s) u 4) u d.val) w =
      (productAt s x (w 0) (w 1) (w 2) (w 3) : ℤ) := by
  have dis : Disjoint (restricted (ceiling s) w 4) (bits i j l) := by
    refine disjoint_left.mpr fun d hd hm => ?_
    obtain ⟨hn,lt⟩ := mem_filter.mp hd
    exact Bool.eq_false_iff.mp (h d (mem_range.mp hn) lt).1 ((switch_eq _ _ _ (mem_range.mp hn)).mpr hm)
  rw [block,if_pos dis]
  let read (d : Fin 5) := Head.readAt 16 s 1 fun a => if a < d.val then w a else ceiling s a
  refine Eq.trans (b := ∏ d, (read d : ℤ) ^ x d) (prod_congr rfl fun d _ => ?_) ?_
  · rw [Head.pay]
    split
    next hd =>
      obtain ⟨hn,lt⟩ := mem_filter.mp hd
      have e := (h d.val (mem_range.mp hn) lt).2
      have a : Fin.ofNat 5 d.val = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
      rw [expAt,a] at e
      simp [e]
    rfl
  · simp only [Fin.prod_univ_five,productAt,factorAt_eq,Nat.cast_mul,Nat.cast_pow]
    rfl

theorem priceAt_eq (s : Bool) (k : ℕ) (i j l : Bool) (x : Shape) :
    priceAt s k i j l x = priceZ s k 1 (bits i j l) x := by
  unfold priceZ
  dsimp only
  symm
  refine (cut_eq (ceiling s) (switches i j l) (expAt x) 4 _
    (fun w => termAt s k x (w 0) (w 1) (w 2) (w 3)) ?_ ?_).trans ?_
  · intro w hw
    rw [survives_eq s i j l x w hw,termAt]
    change slope s k (w 0) (w 1) (w 2) (w 3) * _ = _
    split
    next e => rw [e,zero_mul]
    rfl
  · intro w hw
    rw [vanishes s i j l x w hw,mul_zero]
  · rfl

theorem valid_of_stages {k : ℕ} (ok : ∀ n, 0 < n → n ≤ 5 → stageAt k n = true) :
    Valid k (rate k) := by
  intro i j l x hx
  obtain ⟨pos,up,rest⟩ := hx
  have s := ok (size x) pos up
  have e := Terms.size_eq x
  simp only [stageAt,sliceAt,List.all_eq_true,List.mem_range,Radix.force_eq] at s
  have m (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have test := s (x 4) (by omega) (x 3) (by omega) (x 2) (by omega) (x 1) (by omega)
    i (m i) j (m j) l (m l)
  have ex : ![size x - x 4 - x 3 - x 2 - x 1,x 1,x 2,x 3,x 4] = x := by
    rw [show size x - x 4 - x 3 - x 2 - x 1 = x 0 by omega]
    funext a
    fin_cases a <;> rfl
  rw [ex,selectAt,if_pos rest,acceptAt] at test
  simpa only [priceAt_eq,extreme] using of_decide_eq_true test

theorem valid2 : Valid 2 (rate 2) := by
  apply valid_of_stages
  intro n hn hu
  interval_cases n <;> decide +kernel

theorem valid0 : Valid 0 (rate 0) := by
  apply valid_of_stages
  intro n hn hu
  interval_cases n <;> decide +kernel

end
end ShrincsGolfCandidate.J9.Adjust.Bands.Mask
