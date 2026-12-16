-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWHighRows

/-! Packed upward rounding for unscored moments. One field per low
count, with the remaining visitors outside. Gather the background
draws along h + o = q - m before mixing each local law. -/
namespace Pair54.Row.Live.High.Cache.Pack
open Flow Finset ShrincsGolfCandidate.CodeW
open Up (Table plus ceilQ)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def B : ℕ := 2^448
def get (x j : ℕ) := x / B^j % B
abbrev V := ℕ → ℕ → ℕ
def M := 2^256-1
def rep (n : ℕ) := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 448 (Nat.add n 1))) 1) (2^448-1)
def cap (n : ℕ) := Nat.mul M (rep n)
def rd (s n x : ℕ) :=
  Nat.land (Nat.shiftRight (Nat.add x (Nat.mul (Nat.sub (Nat.shiftLeft 1 s) 1) (rep n))) s) (cap n)
def mix (s t n x y z : ℕ) :=
  rd s n (Nat.add (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft 1 s) t) x) (times (Nat.sub t 1) y)) z)
def expandAt (q s t : ℕ) (v : V) (i h : ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (v i)
    (fun p f b => mix s t (Nat.sub q (Nat.add (Nat.add i b) (Nat.add p 1))) (f b) (Nat.shiftRight (f b) 448) (force (Nat.add b 1) f)) h
def send (q s t : ℕ) (v : V) (i h o : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (expandAt q s t v i h 0)
    (fun p x => rd s (Nat.sub q (Nat.add (Nat.add i h) (Nat.add p 1))) (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft 1 s) t) x)
      (Nat.mul t (Nat.shiftRight x 448)))) o
def back (q s t : ℕ) (v : V) (n i j : ℕ) :=
  plus (Nat.add n 1) fun h => force (Nat.sub n h) fun o =>
    Nat.shiftLeft (Nat.land M (Nat.shiftRight (send q s t v i h o) (Nat.mul 448 j))) (Nat.mul 448 h)
def width (s m i : ℕ) := cond (Nat.beq s 3) 1 (Nat.sub (Nat.add m 1) i)
def bundle (s n m : ℕ) (v : V) (i : ℕ) :=
  plus (width s m i) fun j => Nat.shiftLeft (v i j) (Nat.mul 448 (Nat.mul (Nat.add n 1) j))
def freeAt (s t n m : ℕ) (v : V) (d : ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (bundle s n m v) (fun p f i =>
    mix s t (Nat.sub (Nat.mul (Nat.add n 1) (width s m (Nat.add i (Nat.add p 1)))) 1)
      (f i) (Nat.shiftRight (f i) (Nat.mul 448 (Nat.add n 1))) (force (Nat.add i 1) f)) d
def dot (r : Fin 15) (n m x : ℕ) (v : V) :=
  rd 176 n (plus (Nat.add m 1) fun i =>
    plus (if r.val < 2 then Nat.sub (Nat.add m 1) i else 1) fun j =>
      Nat.mul (cell r m x i j) (v i j))
def step (q : ℕ) (r : Fin 15) (T : Rows) (v : V) : V :=
  force (roundL r.val) fun s =>
  force (traffic r 3 2) fun t a b =>
  cond (Nat.beq a 0 && Nat.ble (Nat.add b 1) (Nat.shiftLeft 1 s)) 0 <|
    force (Nat.add a b) fun m => force (Nat.sub q m) fun n =>
      cond (Nat.ble m (Local.cutoff r))
        (dot r n m (entry T m a) (back q s t v n))
        (freeAt s t n m (back q s t v n) m 0)
def layers (q k d : ℕ) :=
  Nat.rec (motive := fun _ => V)
    (fun a b => Nat.mul (Local.last k a 0 0) (rep (q-(a+b))))
    (fun _ v => step q 2 (chooseRow k mid1 mid2) v) d
def startAt (q : ℕ) (w : Pop) (v : V) (d : ℕ) :=
  Nat.rec (motive := fun _ => V) v (fun p f i j =>
    rd 6 (Nat.sub q (Nat.add (Nat.add i j) (Nat.add p 1))) (Nat.add (Nat.add
      (Nat.mul (w 0) (force (Nat.add i 1) fun l => f l j))
      (times (w 1) (force (Nat.add j 1) (f i))))
      (Nat.add (Nat.mul (w 2) (Nat.shiftRight (f i j) 448)) (Nat.mul (w 3) (f i j))))) d
def launch (q : ℕ) (w : Pop) (v : V) := get (startAt q w v q 0 0) 0
def full (U q k : ℕ) (z : Bool) :=
  step q 0 (chooseRow k start1 start2) (step q 1 (grid U k z) (layers q k 12))
def cost (U q k : ℕ) :=
  if U = 16 then
    ceilQ (3*launch q (weights 16) (full 16 q k true) +
      5*launch q (weights 16) (full 16 q k false)) 8
  else launch q (weights U) (full 64 q k false)
open Local11 Window
abbrev Test (q k : ℕ) :=
  (cost 16 q k ≤ (if k = 1 then (source7 0 q).mean * 2^48 else (source7 0 q).sec * 2^16)) ∧
  (cost 32 q k ≤ (if k = 1 then (source7 1 q).mean * 2^48 else (source7 1 q).sec * 2^16)) ∧
  (cost 64 q k ≤ (if k = 1 then (source7 2 q).mean * 2^48 else (source7 2 q).sec * 2^16))

/- One check per load and power. The three routes share the middle
layers. The wide routes also share both heads. -/
theorem check28_1 : Test 28 1 := by decide +kernel
theorem check28_2 : Test 28 2 := by decide +kernel
theorem check27_1 : Test 27 1 := by decide +kernel
theorem check27_2 : Test 27 2 := by decide +kernel
theorem check26_1 : Test 26 1 := by decide +kernel
theorem check26_2 : Test 26 2 := by decide +kernel
theorem check25_1 : Test 25 1 := by decide +kernel
theorem check25_2 : Test 25 2 := by decide +kernel
theorem check24_1 : Test 24 1 := by decide +kernel
theorem check24_2 : Test 24 2 := by decide +kernel
theorem check23_1 : Test 23 1 := by decide +kernel
theorem check23_2 : Test 23 2 := by decide +kernel
theorem check22_1 : Test 22 1 := by decide +kernel
theorem check22_2 : Test 22 2 := by decide +kernel
theorem check21_1 : Test 21 1 := by decide +kernel
theorem check21_2 : Test 21 2 := by decide +kernel
theorem check20_1 : Test 20 1 := by decide +kernel
theorem check20_2 : Test 20 2 := by decide +kernel
theorem check19_1 : Test 19 1 := by decide +kernel
theorem check19_2 : Test 19 2 := by decide +kernel

@[simp] theorem get_zero (i : ℕ) : get 0 i = 0 := by simp [get]

theorem get_tail (x i : ℕ) : get (x/B) i = get x (i+1) := by
  rw [get,get,Nat.div_div_eq_div_mul,pow_succ']

theorem get_cons {x : ℕ} (h : x < B) (y : ℕ) :
    get (x+B*y) 0 = x ∧ (∀ i, get (x+B*y) (i+1) = get y i) := by
  refine ⟨by simp [get,Nat.mod_eq_of_lt h], fun i => ?_⟩
  rw [← get_tail,Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt h,zero_add]

theorem get_sum {α : Type*} (S : Finset α) (a x : α → ℕ)
    (h : ∀ i, ∑ t ∈ S, a t * get (x t) i < B) (j : ℕ) :
    get (∑ t ∈ S, a t * x t) j = ∑ t ∈ S, a t * get (x t) j := by
  have decomp (z : α → ℕ) (t) :
      a t * z t = a t * get (z t) 0 + B * (a t * (z t/B)) := by
    simp only [get,pow_zero,Nat.div_one,mul_left_comm B (a t),← mul_add,Nat.mod_add_div]
  induction j generalizing x with
  | zero =>
    simp_rw [decomp x,sum_add_distrib,← mul_sum]
    exact (get_cons (h 0) _).1
  | succ j ih =>
    conv_lhs => simp only [decomp x,sum_add_distrib,← mul_sum]
    rw [(get_cons (h 0) _).2]
    simp_rw [← get_tail]
    exact ih _ fun i => by simp only [get_tail]; exact h _

theorem get_pair (c x d y : ℕ)
    (h : ∀ i, c * get x i + d * get y i < B) (j : ℕ) :
    get (c*x+d*y) j = c*get x j+d*get y j := by
  have e := get_sum (univ : Finset (Fin 2)) ![c,d] ![x,y]
    (by simpa [Fin.sum_univ_two] using h) j
  simpa [Fin.sum_univ_two] using e

theorem get_bitand (x y i : ℕ) : get (x &&& y) i = get x i &&& get y i := by
  simp only [get,B,← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib,← Nat.and_two_pow_sub_one_eq_mod]
  ac_rfl

theorem get_series {f : ℕ → ℕ} (h : ∀ i, f i < B) (n i : ℕ) :
    get (∑ j ∈ range n, f j * B^j) i = if i < n then f i else 0 := by
  induction n generalizing f i with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',add_comm,pow_zero,mul_one]
    simp_rw [pow_succ' B,← mul_assoc,mul_comm _ B,mul_assoc B,← mul_sum]
    have e := get_cons (h 0) (∑ j ∈ range n, f (j+1) * B^j)
    cases i with
    | zero => rw [e.1,if_pos (Nat.zero_lt_succ _)]
    | succ i =>
      rw [e.2,ih (f := fun j => f (j+1)) (fun j => h _)]
      simp only [Nat.succ_lt_succ_iff]

theorem shl (s : ℕ) : Nat.shiftLeft 1 s = 2^s := by change 1 <<< s = _; rw [Nat.shiftLeft_eq,one_mul]

theorem get_rep {x : ℕ} (h : x < B) (n i : ℕ) :
    get (x * rep n) i = if i ≤ n then x else 0 := by
  have eq : rep n = ∑ j ∈ range (n+1), B^j := by
    rw [Nat.geomSum_eq (by decide : 2 ≤ B),rep,B,← pow_mul,shl]
    rfl
  rw [eq,mul_sum,get_series (f := fun _ => x) (fun _ => h)]
  simp only [Nat.lt_succ_iff]

theorem down (n x s i : ℕ) (hs : s ≤ 192) :
    get ((x >>> s) &&& cap n) i = if i ≤ n then get x i / 2^s % 2^256 else 0 := by
  change get ((x >>> s) &&& (M * rep n)) i = _
  rw [get_bitand,get_rep (by decide : M < B)]
  split
  · rw [M,Nat.and_two_pow_sub_one_eq_mod]
    simp only [get,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
    rw [mul_comm (2^s),Nat.mod_mod_of_dvd _ (show 2^256 ∣ B from pow_dvd_pow _ (by decide : 256 ≤ 448)),
      ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x / B^i % B)]
    rw [Nat.mod_mod_of_dvd _ (show 2^s * 2^256 ∣ B by
      rw [← pow_add]; exact pow_dvd_pow 2 (by omega : s+256 ≤ 448))]
  · rw [Nat.and_zero]

/-- The selected field reads y. All fields, including unused ones,
stay below a common limit through sums, ceilings and shifts. -/
structure Enc (L x j y : ℕ) : Prop where
  read : get x j = y
  bound : ∀ i, get x i ≤ L

variable {L K x y z u v w i j n m h o q a b k s t e d l U : ℕ}
theorem Enc.zero : Enc L 0 j 0 := ⟨get_zero _,fun i => by simp⟩
theorem Enc.up (hx : Enc L x j y) (le : L ≤ K) : Enc K x j y :=
  ⟨hx.read,fun i => (hx.bound i).trans le⟩

theorem Enc.add (hx : Enc L x j y) (hu : Enc K u j v) (lt : L+K < B) :
    Enc (L+K) (x+u) j (y+v) := by
  have eq (i) : get (x+u) i = get x i + get u i := by
    simpa only [one_mul] using get_pair 1 x 1 u (by
      simp only [one_mul]
      exact fun r => (Nat.add_le_add (hx.bound r) (hu.bound r)).trans_lt lt) i
  exact ⟨by rw [eq,hx.read,hu.read],fun i => by rw [eq]; exact Nat.add_le_add (hx.bound i) (hu.bound i)⟩

theorem Enc.mul (hx : Enc L x j y) (c : ℕ) (lt : c*L < B) :
    Enc (c*L) (c*x) j (c*y) := by
  have eq (i) : get (c*x) i = c*get x i := by
    simpa only [zero_mul,add_zero] using get_pair c x 0 0 (by
      simp only [zero_mul,add_zero]
      exact fun r => (Nat.mul_le_mul_left c (hx.bound r)).trans_lt lt) i
  exact ⟨by rw [eq,hx.read],fun i => by rw [eq]; exact Nat.mul_le_mul_left c (hx.bound i)⟩

theorem Enc.sum {f g c : ℕ → ℕ} (H : ∀ i < n, Enc (c i) (f i) j (g i))
    (lt : plus n c < B) : Enc (plus n c) (plus n f) j (plus n g) := by
  induction n with
  | zero => exact Enc.zero
  | succ n ih =>
    change plus n c + c n < B at lt
    exact (ih (fun i hi => H i (by omega)) (by omega)).add (H _ (by omega)) lt

theorem Enc.shift (hx : Enc L x (n+j) y) : Enc L (x >>> (448*n)) j y := by
  have eq (i) : get (x >>> (448*n)) i = get x (n+i) := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul,get,get,Nat.div_div_eq_div_mul,pow_add]
    rfl
  exact ⟨by rw [eq]; exact hx.read,fun i => by rw [eq]; exact hx.bound _⟩

theorem Enc.round (hx : Enc L x j y) (hj : j ≤ n) (hs : s ≤ 192)
    (lt : L+(2^s-1) < B) (ok : ceilQ L (2^s) ≤ K) (fit : K < 2^256) :
    Enc K (rd s n x) j (ceilQ y (2^s)) := by
  have small : 2^s-1 < B := by omega
  have r : Enc (2^s-1) ((2^s-1)*rep n) j (2^s-1) := by
    refine ⟨by rw [get_rep small,if_pos hj],fun i => ?_⟩
    rw [get_rep small]; split <;> omega
  have g := hx.add r lt
  have cut (i) : get (rd s n x) i =
      if i ≤ n then get (x+(2^s-1)*rep n) i / 2^s else 0 := by
    have H := (Nat.div_le_div_right (c := 2^s) (g.bound i)).trans ok
    unfold rd
    rw [shl]
    exact (down n _ s i hs).trans (by simp only [Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.mod_eq_of_lt (H.trans_lt fit)])
  refine ⟨by rw [cut,if_pos hj,g.read]; rfl,fun i => ?_⟩
  rw [cut]
  split
  · exact (Nat.div_le_div_right (g.bound i)).trans ok
  · exact Nat.zero_le _

theorem Enc.single (hx : Enc L x (j+1) y) : Enc L (Nat.shiftRight x 448) j y := by
  rw [add_comm j 1] at hx
  exact hx.shift

theorem Enc.avg (hx : Enc (2^s*L) x j y) (hj : j ≤ n) (hs : s ≤ 6)
    (fit : L < 2^256) : Enc L (rd s n x) j (ceilQ y (2^s)) := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hl := Nat.mul_le_mul_right L hp
  refine hx.round hj (by omega) (by unfold B; omega) ?_ fit
  unfold ceilQ
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (Nat.sub_lt (by positivity) (by decide)),zero_add]

def Draw (s t : ℕ) := s ≤ 4 ∧ 1 ≤ t ∧ t ≤ 2^s
theorem Draw.limit (H : Draw s t) (fit : L < 2^256) : 2^s*L < B := by
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) H.1) fit.le).trans_lt (by decide)

theorem mix_ok (H : Draw s t) (fit : L < 2^256) (hj : j ≤ n)
    (hx : Enc L x j u) (hy : t ≠ 1 → Enc L y j v) (hz : Enc L z j w) :
    Enc L (mix s t n x y z) j (ceilQ ((2^s-t)*u+(t-1)*v+w) (2^s)) := by
  have eq : (2^s-t)*L+(t-1)*L+L = 2^s*L := by
    rw [← add_mul,← Nat.succ_mul,show (2^s-t+(t-1)).succ = 2^s by unfold Draw at H; omega]
  have lt := H.limit fit
  rw [← eq] at lt
  have p : Enc ((t-1)*L) ((t-1)*y) j ((t-1)*v) := by
    by_cases h : t = 1
    · simp only [h,Nat.sub_self,zero_mul]; exact Enc.zero
    · exact (hy h).mul _ (by omega)
  have g := ((hx.mul (2^s-t) (by omega)).add p (by omega)).add hz lt
  rw [eq] at g
  simp only [mix,times_eq,shl]
  exact g.avg hj (by unfold Draw at H; omega) fit

def FitsAt (q L : ℕ) (X : V) (f : Up.Table) :=
  ∀ i b j, i+b+j ≤ q → Enc L (X i b) j (f i b j)

variable {X : V} {f : Up.Table}

theorem expand_ok (H : Draw s t) (fit : L < 2^256) (base : FitsAt q L X f)
    (hj : i+b+j+h ≤ q) :
    Enc L (expandAt q s t X i h b) j (low (t-1) (2^s) f h i b j) := by
  induction h generalizing b j with
  | zero => exact base _ _ _ (by omega)
  | succ h ih =>
    have g := mix_ok H fit (show j ≤ q-(i+b+(h+1)) by omega)
      (ih (b := b) (j := j) (by omega)) (fun _ => (ih (b := b) (j := j+1) (by omega)).single)
      (ih (b := b+1) (j := j) (by omega))
    have ht : t-1+1 = t := by unfold Draw at H; omega
    simp only [expandAt,low,Radix.force_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,times_eq,ht,ceilQ] at g ⊢
    convert g using 1
    congr 2
    ac_rfl

theorem send_ok (H : Draw s t) (fit : L < 2^256) (base : FitsAt q L X f)
    (hj : i+j+h+o ≤ q) :
    Enc L (send q s t X i h o) j (outside t (2^s) (low (t-1) (2^s) f h) o i 0 j) := by
  induction o generalizing j with
  | zero => exact expand_ok H fit base (by omega)
  | succ o ih =>
    have eq : (2^s-t)*L+t*L = 2^s*L := by
      rw [← add_mul,Nat.sub_add_cancel H.2.2]
    have lt := H.limit fit
    rw [← eq] at lt
    have g := ((ih (j := j) (by omega)).mul (2^s-t) (by omega)).add
      ((ih (j := j+1) (by omega)).single.mul t (by omega)) lt
    rw [eq] at g
    have z := g.avg (show j ≤ q-(i+h+(o+1)) by omega) (by unfold Draw at H; omega) fit
    simp only [send,outside,Radix.force_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,shl,ceilQ] at z ⊢
    rw [add_comm (t * _)]
    exact z

def pick (x j : ℕ) := get x j % 2^256
theorem pick_le (x j : ℕ) : pick x j < 2^256 := Nat.mod_lt _ (by decide)

theorem back_eq (q s t : ℕ) (X : V) (n i j : ℕ) :
    back q s t X n i j =
      ∑ h ∈ range (n+1), pick (send q s t X i h (n-h)) j * B^h := by
  rw [back,Up.plus_eq]
  refine sum_congr rfl fun h _ => ?_
  simp only [Radix.force_eq,Nat.sub_eq,Nat.mul_eq]
  generalize send q s t X i h (n-h) = x
  change (M &&& (x >>> (448*j))) <<< (448*h) = _
  rw [Nat.shiftLeft_eq,pow_mul,Nat.and_comm,M,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,pow_mul,pick,get,Nat.mod_mod_of_dvd _ (show 2^256 ∣ B from
      pow_dvd_pow _ (by decide : 256 ≤ 448))]
  rfl

theorem back_ok (H : Draw s t) (fit : L < 2^256) (base : FitsAt q L X f)
    (hj : i+j+n ≤ q) (he : e ≤ n) :
    Enc L (back q s t X n i j) e (outside t (2^s) (low (t-1) (2^s) f e) (n-e) i 0 j) := by
  have eq (h : ℕ) (hh : h ≤ n) :
      get (back q s t X n i j) h =
        outside t (2^s) (low (t-1) (2^s) f h) (n-h) i 0 j ∧
      get (back q s t X n i j) h ≤ L := by
    have g := send_ok H fit base (show i+j+h+(n-h) ≤ q by omega)
    rw [back_eq,get_series (fun u => (pick_le _ _).trans (by decide : 2^256 < B)),
      if_pos (by omega),pick,Nat.mod_eq_of_lt ((g.bound j).trans_lt fit)]
    exact ⟨g.read,g.bound j⟩
  refine ⟨(eq e he).1,fun h => ?_⟩
  by_cases hh : h ≤ n
  · exact (eq h hh).2
  rw [back_eq,get_series (fun u => (pick_le _ _).trans (by decide : 2^256 < B)),if_neg (by omega)]
  exact Nat.zero_le _
theorem get_cat {n x : ℕ} (h : x < B^n) (y i : ℕ) :
    get (x + (y <<< (448*n))) i = if i < n then get x i else get y (i-n) := by
  rw [Nat.shiftLeft_eq,pow_mul,mul_comm y]
  change get (x+B^n*y) i = _
  split
  next hi =>
    rw [get,get,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
      ← pow_succ,Nat.add_mod,Nat.mod_eq_zero_of_dvd (show B^(i+1) ∣ B^n*y from ?_),add_zero,Nat.mod_mod]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  next hi =>
    have e : B^i = B^n * B^(i-n) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [get,get,e,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _
      (pow_pos (by decide : 0 < B) _),Nat.div_eq_of_lt h,zero_add]

theorem series_lt {f : ℕ → ℕ} (h : ∀ i, f i < B) (n : ℕ) :
    ∑ j ∈ range n, f j * B^j < B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    refine lt_of_lt_of_le (Nat.add_lt_add_right ih _) ?_
    rw [add_comm,← Nat.succ_mul,mul_comm (B^n)]
    exact Nat.mul_le_mul_right _ (h n)

theorem cat_read {f : ℕ → ℕ} (hn : ∀ i < m, f i < B^n) (j : ℕ) (he : e < n) :
    get (∑ i ∈ range m, f i * B^(n*i)) (n*j+e) =
      if j < m then get (f j) e else 0 := by
  induction m generalizing j f with
  | zero => simp
  | succ m ih =>
    let g := fun i => f (i+1)
    have eq : (∑ i ∈ range (m+1), f i * B^(n*i)) =
        f 0 + ((∑ i ∈ range m, g i * B^(n*i)) <<< (448*n)) := by
      rw [sum_range_succ',add_comm,mul_zero,pow_zero,mul_one,Nat.shiftLeft_eq,pow_mul,sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.mul_succ,pow_add,← mul_assoc]
      rfl
    rw [eq,get_cat (hn 0 (by omega))]
    cases j with
    | zero => simp [he]
    | succ j =>
      rw [Nat.mul_succ,if_neg (by omega),show n*j+n+e-n = n*j+e by omega,
        ih (f := g) (fun i hi => hn _ (by omega))]
      simp only [g,Nat.succ_lt_succ_iff]

theorem bundle_ok (H : Draw s t) (fit : L < 2^256) (base : FitsAt q L X f)
    (hm : m+n ≤ q) (hi : i ≤ m) (hj : j < width s m i) (he : e ≤ n) :
    Enc L (bundle s n m (back q s t X n) i) ((n+1)*j+e)
      (outside t (2^s) (low (t-1) (2^s) f e) (n-e) i 0 j) := by
  have height (l) (hl : l < width s m i) : i+l+n ≤ q := by
    simp only [width,Bool.cond_eq_ite,Nat.add_eq,Nat.sub_eq] at hl
    split at hl <;> omega
  have small (l : ℕ) (_ : l < width s m i) : back q s t X n i l < B^(n+1) := by
    rw [back_eq]
    exact series_lt (fun u => (pick_le _ _).trans (by decide : 2^256 < B)) _
  have eq (l h : ℕ) (hh : h ≤ n) :
      get (bundle s n m (back q s t X n) i) ((n+1)*l+h) =
        if l < width s m i then get (back q s t X n i l) h else 0 := by
    rw [bundle,Up.plus_eq]
    have sh (a b : ℕ) : Nat.shiftLeft a (448*b) = a * B^b := by
      change a <<< (448*b) = _
      rw [Nat.shiftLeft_eq,pow_mul]; rfl
    simp only [Nat.mul_eq,Nat.add_eq,sh]
    exact cat_read small l (by omega)
  refine ⟨by rw [eq _ _ he,if_pos hj]; exact (back_ok H fit base (height _ hj) he).read,fun u => ?_⟩
  rw [← Nat.div_add_mod u (n+1),eq _ _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))]
  split
  next hl => exact (back_ok H fit base (height _ hl) he).bound _
  next => exact Nat.zero_le _

variable {r : Fin 15} {T : Rows}
theorem traffic_ok (hr : r.val ≤ 2) :
    Draw (roundL r.val) (traffic r 3 2) ∧ traffic r 2 2 = traffic r 3 2-1 ∧
    (roundL r.val = 3 → traffic r 3 2 = 1) ∧
    hits r 0 = 1 ∧ hits r 1 = 0 ∧ hits r 2 = traffic r 3 2-1 ∧ hits r 3 = 2^roundL r.val-traffic r 3 2 := by
  obtain h|h|h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  all_goals subst r; unfold Draw; decide

theorem free_ok (hr : r.val ≤ 2) (hs : s = roundL r.val) (ht : t = traffic r 3 2)
    (fit : L < 2^256) (base : FitsAt q L X f) (hm : m+n ≤ q)
    (hi : i+d ≤ m) (hj : j < width s m (i+d)) (he : e ≤ n) :
    Enc L (freeAt s t n m (back q s t X n) d i) ((n+1)*j+e)
      (roll (hits r) (2^s) (outside t (2^s) (low (t-1) (2^s) f e) (n-e)) d i 0 j) := by
  obtain ⟨H,_,mid,A,C,D,F⟩ := traffic_ok hr
  rw [← hs,← ht] at H mid F
  rw [← ht] at D
  induction d generalizing i j with
  | zero => exact bundle_ok H fit base hm hi hj he
  | succ d ih =>
    have below : (n+1)*j+e ≤ (n+1)*width s m (i+(d+1))-1 := by
      have hh := Nat.mul_le_mul_left (n+1) hj
      rw [Nat.mul_succ] at hh
      omega
    have old : j < width s m (i+d) := by
      simp only [width,Bool.cond_eq_ite,Nat.add_eq,Nat.sub_eq] at hj ⊢
      split_ifs at * <;> omega
    have more (h : t ≠ 1) : j+1 < width s m (i+d) := by
      have h' : s ≠ 3 := fun e => h (mid e)
      simp only [width,Bool.cond_eq_ite,Nat.beq_eq,h',if_false,Nat.add_eq,Nat.sub_eq] at hj ⊢
      omega
    have inc : j < width s m (i+1+d) := by rw [show i+1+d=i+(d+1) by omega]; exact hj
    have nxt (h : t ≠ 1) := ih (i := i) (by omega) (more h)
    simp only [show (n+1)*(j+1)+e = n+1+((n+1)*j+e) by ring] at nxt
    have z := mix_ok H fit below (ih (by omega) old) (fun h => (nxt h).shift) (ih (by omega) inc)
    simp only [freeAt,roll,Radix.force_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,times_eq,A,C,D,F,zero_mul,
      one_mul,add_zero,ceilQ] at z ⊢
    convert z using 1
    congr 2
    ac_rfl

/-- The extra 190 units cover the separate upward roundings in each triangular row. -/
def total (r : Fin 15) (m x : ℕ) :=
  Up.plus (m+1) fun i => Up.plus (if r.val < 2 then m+1-i else 1) fun j => cell r m x i j
def bounded (r : Fin 15) (T : Rows) :=
  scan (Local.cutoff r+1) fun m => scan (m+1) fun a =>
    Nat.ble (total r m (entry T m a)) (2^176 + 190)
theorem bound_start1 : bounded 0 start1 = true := by decide +kernel
theorem bound_start2 : bounded 0 start2 = true := by decide +kernel
theorem bound_raw1 : bounded 1 raw1 = true := by decide +kernel
theorem bound_raw2 : bounded 1 raw2 = true := by decide +kernel
theorem bound_syn1 : bounded 1 syn1 = true := by decide +kernel
theorem bound_syn2 : bounded 1 syn2 = true := by decide +kernel
theorem bound_broad1 : bounded 1 broad1 = true := by decide +kernel
theorem bound_broad2 : bounded 1 broad2 = true := by decide +kernel
theorem bound_mid1 : bounded 2 mid1 = true := by decide +kernel
theorem bound_mid2 : bounded 2 mid2 = true := by decide +kernel

def lim (l : ℕ) := 2^248 + l * 2^90
theorem last_1 : scan 29 (fun i => Nat.ble (Local.last 1 i 0 0) (lim 0)) = true := by decide +kernel
theorem last_2 : scan 29 (fun i => Nat.ble (Local.last 2 i 0 0) (lim 0)) = true := by decide +kernel
theorem enough (l : ℕ) (hl : l < 14) :
    (2^176+190)*lim l+(2^176-1) < 2^448 ∧
    ((2^176+190)*lim l+(2^176-1))/2^176 ≤ lim (l+1) ∧
    lim (l+1) < 2^256 := by
  unfold lim
  omega

theorem plus_le {c : ℕ → ℕ} (hi : i < n) : c i ≤ plus n c := by
  rw [Up.plus_eq]
  exact single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

theorem Enc.weighted {f g c : ℕ → ℕ} (lt : plus n c * L < B)
    (H : ∀ i < n, Enc (c i * L) (f i) j (g i)) :
    Enc (plus n c * L) (plus n f) j (plus n g) := by
  have eq : plus n c * L = plus n (fun i => c i * L) := by rw [Up.plus_eq,sum_mul,Up.plus_eq]
  rw [eq] at lt ⊢
  exact Enc.sum H lt

theorem mix_eq (r : Fin 15) (m x : ℕ) (g : Up.Table) :
    mixRow r m x g = ceilQ (plus (m+1) fun i =>
      plus (if r.val < 2 then m+1-i else 1) fun j => cell r m x i j * g i 0 j) (2^176) := by
  have sh (a : ℕ) : Nat.shiftRight a 176 = a / 2^176 := Nat.shiftRight_eq_div_pow a _
  rw [mixRow,sh,ceilQ,Nat.add_eq,add_comm (2^176-1)]
  congr 2
  rw [Up.plus_eq,Up.plus_eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [Bool.cond_eq_ite,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
  by_cases hr : r.val < 2
  · rw [if_pos hr,if_pos (show r.val ≤ 1 by omega)]
  · rw [if_neg hr,if_neg (show ¬r.val ≤ 1 by omega),Up.plus_eq,sum_range_one]

theorem dot_ok (H : Draw s t) (fit : lim l < 2^256) (base : FitsAt q (lim l) X f)
    (hm : m+n ≤ q) (he : e ≤ n) (hl : l < 14) (hx : total r m x ≤ 2^176+190) :
    Enc (lim (l+1)) (dot r n m x (back q s t X n)) e
      (mixRow r m x (outside t (2^s) (low (t-1) (2^s) f e) (n-e))) := by
  obtain ⟨lt,ok,small⟩ := enough l hl
  have bound : total r m x * lim l < B :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) (by unfold B; omega)
  rw [mix_eq,dot]
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq]
  refine Enc.round (L := (2^176+190)*lim l) ?_ he (by decide) lt ok small
  refine Enc.up ?_ (Nat.mul_le_mul_right (lim l) hx)
  unfold total at bound ⊢
  refine Enc.weighted bound fun i hi => ?_
  have one := lt_of_le_of_lt (Nat.mul_le_mul_right _ (plus_le hi)) bound
  refine Enc.weighted one fun j hj => ?_
  have h : i+j+n ≤ q := by split at hj <;> omega
  exact (back_ok H fit base h he).mul _ (lt_of_le_of_lt (Nat.mul_le_mul_right _ (plus_le hj)) one)

theorem small_lim (hl : l ≤ 14) : lim l < 2^256 := by unfold lim; omega

theorem step_ok (hr : r.val ≤ 2) (bd : bounded r T = true) (hl : l < 14)
    (base : FitsAt q (lim l) X f) :
    FitsAt q (lim (l+1)) (step q r T X) (advance q r T f) := by
  intro a b e he
  obtain ⟨H,eq,_⟩ := traffic_ok hr
  have fit := small_lim (show l ≤ 14 by omega)
  have rem : q-(a+b+e) = q-(a+b)-e := by omega
  simp only [step,advance,Radix.force_eq,Nat.add_eq,Nat.sub_eq,shl,eq,rem]
  cases h : (Nat.beq a 0 && Nat.ble (b+1) (2^roundL r.val)) <;> simp only [cond_true,cond_false]
  · cases h' : Nat.ble (a+b) (Local.cutoff r) <;> simp only [cond_true,cond_false]
    · have g := free_ok (d := a+b) (i := 0) (j := 0) (n := q-(a+b)) (m := a+b)
        hr rfl rfl fit base (by omega) (by omega)
        (by simp only [width,Bool.cond_eq_ite,Nat.add_eq,Nat.sub_eq]; split <;> omega) (by omega : e ≤ _)
      simp only [zero_add,mul_zero] at g
      exact g.up (by unfold lim; omega)
    · rw [Nat.ble_eq] at h'
      unfold bounded at bd
      have rows := scanned bd (Nat.lt_succ_of_le h')
      have z := scanned rows (show a < a+b+1 by omega)
      rw [Nat.ble_eq] at z
      exact dot_ok H fit base (by omega) (by omega) hl z
  · exact Enc.zero

theorem layers_ok (hk : k = 1 ∨ k = 2) (hd : d ≤ 12) :
    FitsAt q (lim d) (layers q k d) (suffixTable q k d) := by
  induction d with
  | zero =>
    intro i b j hi
    have hl : Local.last k i 0 0 ≤ lim 0 := by
      by_cases h : i ≤ 28
      · have checked : scan 29 (fun a => Nat.ble (Local.last k a 0 0) (lim 0)) = true := by
          rcases hk with rfl|rfl
          exacts [last_1,last_2]
        have g := scanned checked (show i < 29 by omega)
        rw [Nat.ble_eq] at g
        exact g
      · simp only [Local.last,if_neg h,if_neg (show ¬ i ≤ 7 by omega),lim,zero_mul,add_zero,le_refl]
    have lt := hl.trans_lt (by decide : lim 0 < B)
    change Enc (lim 0) (Local.last k i 0 0 * rep (q-(i+b))) j (Local.last k i 0 0)
    refine ⟨by rw [get_rep lt,if_pos (by omega)],fun e => ?_⟩
    rw [get_rep lt]; split <;> omega
  | succ d ih =>
    have bd : bounded 2 (chooseRow k mid1 mid2) = true := by
      rcases hk with rfl|rfl
      exacts [bound_mid1,bound_mid2]
    exact step_ok (by decide : (2 : Fin 15).val ≤ 2) bd (by omega : d < 14) (ih (by omega))

theorem full_ok (hk : k = 1 ∨ k = 2) (U q : ℕ) (z : Bool) :
    FitsAt q (lim 14) (full U q k z) (top U q k z) := by
  have one : bounded 1 (grid U k z) = true := by
    unfold grid
    split
    · cases z <;> rcases hk with rfl|rfl
      exacts [bound_raw1,bound_raw2,bound_syn1,bound_syn2]
    · rcases hk with rfl|rfl
      exacts [bound_broad1,bound_broad2]
  have zero : bounded 0 (chooseRow k start1 start2) = true := by
    rcases hk with rfl|rfl
    exacts [bound_start1,bound_start2]
  exact step_ok (by decide : (0 : Fin 15).val ≤ 2) zero (by decide : 13 < 14)
    (step_ok (by decide : (1 : Fin 15).val ≤ 2) one (by decide : 12 < 14) (layers_ok hk le_rfl))

theorem start_ok (base : FitsAt q (lim 14) X f) (w : Pop)
    (hw : w 0+w 1+w 2+w 3 = 64) (hj : i+b+j+d ≤ q) :
    Enc (lim 14) (startAt q w X d i b) j (roll w 64 f d i b j) := by
  induction d generalizing i b j with
  | zero => exact base _ _ _ (by omega)
  | succ d ih =>
    have eq : w 0*lim 14+w 1*lim 14+(w 2*lim 14+w 3*lim 14) = 2^6*lim 14 := by
      rw [← add_assoc,← add_mul,← add_mul,← add_mul,hw]; rfl
    have lt : w 0*lim 14+w 1*lim 14+(w 2*lim 14+w 3*lim 14) < B := by rw [eq]; decide
    have p := ((ih (i := i+1) (b := b) (j := j) (by omega)).mul (w 0) (by omega)).add
      ((ih (i := i) (b := b+1) (j := j) (by omega)).mul (w 1) (by omega)) (by omega)
    have r := ((ih (i := i) (b := b) (j := j+1) (by omega)).single.mul (w 2) (by omega)).add
      ((ih (i := i) (b := b) (j := j) (by omega)).mul (w 3) (by omega)) (by omega)
    have g := p.add r lt
    rw [eq] at g
    have z := g.avg (show j ≤ q-(i+b+(d+1)) by omega) le_rfl (small_lim le_rfl)
    simp only [startAt,roll,Radix.force_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,times_eq,ceilQ,add_assoc] at z ⊢
    exact z

theorem launch_eq (hk : k = 1 ∨ k = 2) (U q : ℕ) (z : Bool) :
    launch q (weights U) (full U q k z) = price U q k z := by
  have hw : weights U 0+weights U 1+weights U 2+weights U 3 = 64 := by
    unfold weights; split_ifs <;> decide
  exact (start_ok (full_ok hk U q z) _ hw (show 0+0+0+q ≤ q by omega)).read

theorem cost_eq (hk : k = 1 ∨ k = 2) (U q : ℕ) :
    cost U q k = Local.amount U q k := by
  rw [← fee_eq hk,cost,fee]
  split
  · rw [launch_eq hk,launch_eq hk]
  next h =>
    have same : full 64 q k false = full U q k false := by
      simp only [full,grid,if_neg h,if_neg (show (64:ℕ) ≠ 16 by decide)]
    rw [same,launch_eq hk]

theorem checked (lo : 19 ≤ q) (hi : q ≤ 28) (hk : k = 1 ∨ k = 2) : Test q k := by
  rcases hk with rfl|rfl <;> interval_cases q
  exacts [check19_1,check20_1,check21_1,check22_1,check23_1,check24_1,check25_1,check26_1,check27_1,check28_1,
    check19_2,check20_2,check21_2,check22_2,check23_2,check24_2,check25_2,check26_2,check27_2,check28_2]

theorem ceilings (hi : i < 3) (lo : 19 ≤ q) (hq : q ≤ 28) :
    marginal (owners i) q 1 ≤ Loss.units 200 (source7 i q).mean ∧
    marginal (owners i) q 2 ≤ Loss.units 232 (source7 i q).sec := by
  apply Local.ceilings_of hi
  · rw [← cost_eq (.inl rfl)]
    have h := checked lo hq (.inl rfl)
    interval_cases i
    exacts [h.1,h.2.1,h.2.2]
  · rw [← cost_eq (.inr rfl)]
    have h := checked lo hq (.inr rfl)
    interval_cases i
    exacts [h.1,h.2.1,h.2.2]

theorem moments : ∀ i < 3, ∀ q, 8 ≤ q → q ≤ 28 →
    marginal (owners i) q 1 ≤ Loss.units 200 (source7 i q).mean ∧
    marginal (owners i) q 2 ≤ Loss.units 232 (source7 i q).sec := by
  intro i hi q lo up
  by_cases h : q = 8
  · subst q; exact Local.eight hi
  by_cases g : q ≤ 18
  · exact Cache.ceilings hi (by omega) g
  · exact ceilings hi (by omega) up

theorem all_moments : ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
    marginal (owners i) q 1 ≤ Loss.units 200 (source7 i q).mean ∧
    marginal (owners i) q 2 ≤ Loss.units 232 (source7 i q).sec := by
  intro i hi q lo up
  by_cases small : q ≤ 7
  · exact Up.ceilings hi lo small
  · exact moments i hi q (by omega) up

theorem live_of_counts
    (loss : ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
      Counts (source7 i q).fork (forkShare : Cost (owners i) q) ∧
      Counts (source7 i q).next2 (earlyShare : Cost (owners i) q) ∧
      Counts (source7 i q).next3 (lateShare : Cost (owners i) q)) : LiveMarginals :=
  Head.Strip.live_of_moments_counts all_moments loss

theorem high_fit (h : cost U q 1 ≤ n * 2^48) : Fits U q 1 (Loss.units 200 n) :=
  Local.fits (d := 48) rfl (.inl rfl) (by rw [← cost_eq (.inl rfl)]; exact h)

end
end Pair54.Row.Live.High.Cache.Pack
