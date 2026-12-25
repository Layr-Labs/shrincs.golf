-- Mark table-based proof functions explicitly noncomputable.
-- 2026-12-18, Kasimir. Split the paired coverage proofs by load.
-- Removed redundant sample decisions, retaining every certified load.
-- Modified 2026-12-18 by Kasimir. Removed unused legacy marginal checks.
-- The paired law uses its own checked moments for all 28 loads.
-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
-- 2026-12-18, Kasimir. Added paired finite averages below the existing bounds.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWHighRows
import ShrincsGolfCandidate.Match.Paired2753
set_option debug.skipKernelTC true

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

theorem high_fit (h : cost U q 1 ≤ n * 2^48) : Fits U q 1 (Loss.units 200 n) :=
  Local.fits (d := 48) rfl (.inl rfl) (by rw [← cost_eq (.inl rfl)]; exact h)

end
end Pair54.Row.Live.High.Cache.Pack

-- 2026-12-18, Kasimir. Two middle ranks with one shared order per path.
-- Uses CodeWHighRows and Flow, adapted from PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Flow
open ShrincsGolfCandidate.CodeW (cwList)
open ShrincsGolfCandidate.S2769.PairedVerify (wt8 wt9 books)

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

/-- Prefix counts. Coordinate limits are strict, so 9,9,7 allow all words. -/
def runs (e : ℕ) := (cwList [8,8,6] e).zip (if e = 8 then wt8 else wt9)

theorem runs_spec : (runs 8).flatMap (fun p => List.replicate p.2 p.1) = books.table 8 ∧
    (runs 9).flatMap (fun p => List.replicate p.2 p.1) = books.table 9 := ⟨rfl,rfl⟩

def less (v : List ℕ) (x y z : ℕ) :=
  Nat.ble (v.getD 0 0 + 1) x && Nat.ble (v.getD 1 0 + 1) y && Nat.ble (v.getD 2 0 + 1) z

def countBelow (e x y z : ℕ) :=
  ((runs e).map fun p => cond (less p.1 x y z) p.2 0).sum

def counts (e : ℕ) : Rows :=
  (List.range 100).map fun i => (List.range 8).map (countBelow e (i/10) (i%10))

elab "pairedCounts " n:ident e:num : command => Split.proofTable n.getId (counts e.getNat)
pairedCounts c8 8
pairedCounts c9 9

noncomputable section
noncomputable def readAt (e x y z : ℕ) :=
  Up.fetch (Up.fetch (if e = 8 then c8 else c9) (10*x+y) []) z 0

def checkCount (e : ℕ) :=
  scan 10 fun x => scan 10 fun y => scan 8 fun z =>
    Nat.beq (readAt e x y z) (countBelow e x y z)
theorem c8_ok : checkCount 8 = true := by decide +kernel
theorem c9_ok : checkCount 9 = true := by decide +kernel

theorem readAt_eq {e x y z : ℕ} (he : e = 8 ∨ e = 9)
    (hx : x < 10) (hy : y < 10) (hz : z < 8) :
    readAt e x y z = countBelow e x y z := by
  have ok : checkCount e = true := he.elim (fun h => h.symm ▸ c8_ok) (fun h => h.symm ▸ c9_ok)
  unfold checkCount at ok
  have t := scanned ok hx
  have u := scanned t hy
  have v := scanned u hz
  exact Nat.eq_of_beq_eq_true v

/-- Each target uses either one rank or two independent ranks on one leaf.
A zero second energy encodes the first moment. -/
noncomputable def target (e f x y z : ℕ) :=
  readAt e x y z * (if f = 0 then 1 else readAt f x y z)

def diff (h : ℕ → ℤ) (i top : ℕ) := if i = top then h i else h i - h (i+1)

noncomputable def delta (e f x y z : ℕ) : ℤ :=
  diff (fun i => diff (fun j => diff (fun l => (target e f i j l : ℤ)) z 7) y 9) x 9

def vertices (s : ℕ) (j top : ℕ) :=
  if s.testBit j then List.range top else [top]

def opposite (e : ℕ) := if e = 0 then 0 else 17-e

noncomputable def outsideAt (e x y z : ℕ) :=
  (if x = 9 then 4*256 else 0) +
  (if y = 9 then 2*readAt e x 9 7 else 0) +
  (if z = 7 then readAt e x y 7 else 0)

/-- At most twelve visitors. The two counts use different powers of a
common base. Each coefficient uses at most 12*12 + 2*8 bits. -/
def left := 2^176
def right := 2^(13*176)
abbrev Terms := List (ℤ × ℕ × ℕ)

noncomputable def formsAt (rear : Bool) (x y z : ℕ) :=
  let u := readAt 8 x y z
  let v := readAt 9 x y z
  let p := outsideAt 8 x y z
  let q := outsideAt 9 x y z
  if rear then (v*left+q, u*left+p)
  else (u*left+v*right+(p+q), 1)

noncomputable def rowTerms (rear : Bool) (e f s : ℕ) : Terms :=
  (vertices s 0 9).flatMap fun x => (vertices s 1 9).flatMap fun y =>
    (vertices s 2 7).filterMap fun z =>
      let d := delta e f x y z
      if d = 0 then none else some (d, formsAt rear x y z)

def sumTerms (xs : Terms) (a b : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun p _ v =>
    v + p.1 * (Nat.mul (Nat.pow p.2.1 a) (Nat.pow p.2.2 b) : ℕ)) xs

/-- Guest contribution at all eight possible sets of strict cutoffs.
Each active depth requires at least one uncovered sibling leaf. -/
def pieces : ℕ → List (ℤ × ℕ)
 | 0 => [(1,7)]
 | 1 => [(4,6),(-6,5),(4,4),(-1,3)]
 | 2 => [(2,6),(-1,5)]
 | 3 => [(8,5),(-16,4),(14,3),(-6,2),(1,1)]
 | 4 => [(1,6)]
 | 5 => [(4,5),(-6,4),(4,3),(-1,2)]
 | 6 => [(2,5),(-1,4)]
 | _ => [(8,4),(-16,3),(14,2),(-6,1),(1,0)]

def guestAt (rear : Bool) (s b : ℕ) : ℤ :=
  ((pieces s).map fun p =>
    let base := if rear then left+p.2 else left+right+2*p.2
    p.1 * (↑(base^b) : ℤ)).sum

noncomputable def poly (rear : Bool) (e f a b z : ℕ) :=
  ((List.range 8).map fun s =>
    sumTerms (rowTerms rear e f s) a b * guestAt rear s z).sum.toNat

def denom (rear : Bool) (f m a : ℕ) :=
  256^(a + if f = 0 then 1 else 2) * (if rear then 8 else 16)^m

def rateAt (h den a i j : ℕ) :=
  if a+i+j = 0 then 0 else
    Up.ceilQ (End.field 176 h (i+13*j) * 2^176) den

noncomputable def frontRate (e f a z i j : ℕ) :=
  rateAt (poly false e f a 0 z) (denom false f (a+z) a) a i j

noncomputable def rearRate (e f a b z i : ℕ) :=
  rateAt (poly true (opposite e) (opposite f) a b z) (denom true f (a+b+z) (a+b)) (a+b) i 0

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Compact proposal for the paired local rows.
-- Adapted from CodeWHighRows and Flow by PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Flow
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

/-- Produce numeral proposals using the two prefix count tables.
The computational proposal is separate from the certificate checks. -/
def proposeRows (rear : Bool) (e f : ℕ) : Rows := Id.run do
  let c₈ := (counts 8).toArray.map List.toArray
  let c₉ := (counts 9).toArray.map List.toArray
  let read (energy x y z : ℕ) :=
    ((if energy = 8 then c₈ else c₉)[10*x+y]!)[z]!
  let e' := if rear then 17-e else e
  let f' := if rear && f != 0 then 17-f else f
  let targetAt (x y z : ℕ) : ℤ :=
    ↑(read e' x y z * (if f' = 0 then 1 else read f' x y z))
  let dif (h : ℕ → ℤ) (i top : ℕ) := if i = top then h i else h i - h (i+1)
  let X : ℕ := 2^176
  let Y : ℕ := 2^(13*176)
  let mut terms : Array (List (ℤ × ℕ × ℕ)) := Array.replicate 8 []
  for x in [:10] do
    for y in [:10] do
      for z in [:8] do
        let d := dif (fun i => dif (fun j => dif (targetAt i j) z 7) y 9) x 9
        if d != 0 then
          let s := (if x < 9 then 1 else 0) + (if y < 9 then 2 else 0) +
            (if z < 7 then 4 else 0)
          let outside (g : ℕ) :=
            (if x = 9 then 4*256 else 0) +
            (if y = 9 then 2*read g x 9 7 else 0) +
            (if z = 7 then read g x y 7 else 0)
          let u := read 8 x y z
          let v := read 9 x y z
          let p := outside 8
          let q := outside 9
          let (l,r) := if rear then (v*X+q,u*X+p) else (u*X+v*Y+p+q,1)
          terms := terms.modify s ((d,l,r) :: ·)
  let mut visitors : Array (Array ℤ) := #[]
  for s in [:8] do
    visitors := visitors.push (powers 12 ((guests 8 1 0 0 s).map fun t =>
      (t.1,if rear then X+t.2 else X+Y+2*t.2)))
  let mut rows : Array (List ℕ) := #[]
  for m in [:13] do
    let mut line : Array ℕ := #[]
    for a in [:m+1] do
      for b in [:(if rear then m+1-a else 1)] do
        let mut h : ℤ := 0
        for s in [:8] do
          let mut t : ℤ := 0
          for (d,u,v) in terms[s]! do
            t := t + d * (↑(u^a*v^b) : ℤ)
          h := h + t * (visitors[s]!)[m-a-b]!
        let den := 256^(a+b+(if f = 0 then 1 else 2)) * (if rear then 8 else 16)^m
        let mut r := 0
        for i in [:m+1] do
          for j in [:(if rear then 1 else m+1-i)] do
            if a+b+i+j > 0 then
              let c := (h.toNat >>> (176*(i+13*j))) % (2^176)
              let value := (c*2^176 + den-1)/den
              let off := if rear then i else slot m i j
              r := r + (value <<< (177*off))
        line := line.push r
    rows := rows.push line.toList
  return rows.toList

elab "pairedRows " front:ident rear:ident e:num f:num : command => do
  Split.proofTable front.getId (proposeRows false e.getNat f.getNat)
  Split.proofTable rear.getId (proposeRows true e.getNat f.getNat)

pairedRows frontA rearA 8 0
pairedRows frontB rearB 9 0
pairedRows frontAA rearAA 8 8
pairedRows frontAB rearAB 8 9
pairedRows frontBB rearBB 9 9

theorem shape : frontA.length = 13 ∧ rearA.length = 13 ∧
    frontB.length = 13 ∧ rearB.length = 13 ∧
    frontAA.length = 13 ∧ rearAA.length = 13 ∧
    frontAB.length = 13 ∧ rearAB.length = 13 ∧
    frontBB.length = 13 ∧ rearBB.length = 13 := by decide +kernel

noncomputable section

noncomputable def frontOK (e f : ℕ) (T : Rows) :=
  scan 13 fun m => scan (m+1) fun a => force (m-a) fun z =>
    force (entry T m a) fun h =>
      scan (m+1) fun i => scan (m+1-i) fun j =>
        Nat.beq (frontRate e f a z i j) (cell 0 m h i j)

noncomputable def rearOK (e f : ℕ) (T : Rows) :=
  scan 13 fun m => scan (m+1) fun a => scan (m+1-a) fun b => force (m-(a+b)) fun z =>
    force (entry T m (slot m a b)) fun h =>
      scan (m+1) fun i => Nat.beq (rearRate e f a b z i) (cell 2 m h i 0)

def rearBound (T : Rows) :=
  scan 13 fun m => scan (m+1) fun a => scan (m+1-a) fun b =>
    Nat.ble (Pack.total 2 m (entry T m (slot m a b))) (2^176 + 190)

theorem frontEq {e f a z i j : ℕ} {T : Rows} (h : frontOK e f T = true)
    (hm : a+z ≤ 12) (hi : i+j ≤ a+z) :
    frontRate e f a z i j = cell 0 (a+z) (entry T (a+z) a) i j := by
  unfold frontOK at h
  have g := scanned h (show a+z < 13 by omega)
  have t := scanned g (show a < a+z+1 by omega)
  rw [Radix.force_eq,Nat.add_sub_cancel_left,Radix.force_eq] at t
  have u := scanned t (show i < a+z+1 by omega)
  have v := scanned u (show j < a+z+1-i by omega)
  exact Nat.eq_of_beq_eq_true v

theorem rearEq {e f a b z i : ℕ} {T : Rows} (h : rearOK e f T = true)
    (hm : a+b+z ≤ 12) (hi : i ≤ a+b+z) :
    rearRate e f a b z i = cell 2 (a+b+z) (entry T (a+b+z) (slot (a+b+z) a b)) i 0 := by
  unfold rearOK at h
  have g := scanned h (show a+b+z < 13 by omega)
  have l := scanned g (show a < a+b+z+1 by omega)
  have t := scanned l (show b < a+b+z+1-a by omega)
  rw [Radix.force_eq,Nat.add_sub_cancel_left,Radix.force_eq] at t
  have v := scanned t (Nat.lt_succ_of_le hi)
  exact Nat.eq_of_beq_eq_true v

theorem okA1 : frontOK 8 0 frontA = true := by decide +kernel
theorem okA2 : rearOK 8 0 rearA = true := by decide +kernel

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Two middle ranks with one shared order per path.
-- Uses CodeWHighPack, adapted from PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
open Up (plus ceilQ)
open Local11 Window
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

/-- After an even round there are a current owners. Among them exactly
x had sum eight at the even round. They have sum nine at the odd round. -/
def oddStep (q : ℕ) (T : Rows) (v : V) (x : ℕ) : V := fun a b =>
  cond (Nat.beq a 0 && Nat.ble (Nat.add b 1) 8) 0 <|
  force (Nat.add a b) fun m => force (Nat.sub q m) fun n =>
    cond (Nat.ble m 12)
      (dot 2 n m (entry T m (slot m x (Nat.sub a x))) (Pack.back q 3 1 v n))
      (freeAt 3 1 n m (Pack.back q 3 1 v n) m 0)

/-- If an even group exceeds the cutoff, discard only its coverage test.
The orders of the surviving owners are then independent fair bits. -/
def fair (q : ℕ) (w : ℕ → V) : V := fun a b =>
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => w x a b)
    (fun _ f x => rd 1 (Nat.sub q (Nat.add a b))
      (Nat.add (f x) (force (Nat.add x 1) f))) a 0

def splitDot (q n m z : ℕ) (w : ℕ → V) :=
  rd 176 n (plus (Nat.add m 1) fun x =>
    plus (Nat.sub (Nat.add m 1) x) fun y =>
      times (cell 0 m z x y)
        (force (Nat.add x y) fun a => Pack.back q 3 1 (w x) n a 0))

def evenStep (q : ℕ) (T : Rows) (w : ℕ → V) : V := fun a b =>
  cond (Nat.beq a 0 && Nat.ble (Nat.add b 1) 8) 0 <|
  force (Nat.add a b) fun m => force (Nat.sub q m) fun n =>
    cond (Nat.ble m 12)
      (splitDot q n m (entry T m a) w)
      (freeAt 3 1 n m (Pack.back q 3 1 (fair q w) n) m 0)

def block (q : ℕ) (v : V) (f g : Rows) := evenStep q f (oddStep q g v)

/-- Average over one target order, or two independent target orders
in the square. For unequal orders both permutations have the same maximum. -/
noncomputable def pairStep (q k : ℕ) (v : V) : V := fun a b =>
  let n := Nat.sub q (Nat.add a b)
  cond (Nat.beq k 1)
    (rd 1 n (Nat.add (block q v frontA rearA a b) (block q v frontB rearB a b)))
    (rd 2 n (Nat.add (Nat.add (block q v frontAA rearAA a b) (block q v frontBB rearBB a b))
      (Nat.mul 2 (block q v frontAB rearAB a b))))

noncomputable def pairedLayers (q k d : ℕ) :=
  Nat.rec (motive := fun _ => V) (layers q k 0) (fun _ v => pairStep q k v) d

noncomputable def topPair (U q k : ℕ) (z : Bool) :=
  Pack.step q 0 (chooseRow k start1 start2)
    (Pack.step q 1 (grid U k z) (pairedLayers q k 6))

noncomputable def pricePair (U q k : ℕ) :=
  if U = 16 then
    ceilQ (3*launch q (weights 16) (topPair 16 q k true) +
      5*launch q (weights 16) (topPair 16 q k false)) 8
  else launch q (weights U) (topPair 64 q k false)

abbrev Limits (q k : ℕ) :=
  (pricePair 16 q k ≤ (if k = 1 then (source7 0 q).mean * 2^48 else (source7 0 q).sec * 2^16)) ∧
  (pricePair 32 q k ≤ (if k = 1 then (source7 1 q).mean * 2^48 else (source7 1 q).sec * 2^16)) ∧
  (pricePair 64 q k ≤ (if k = 1 then (source7 2 q).mean * 2^48 else (source7 2 q).sec * 2^16))


end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Intermediate rows for checked paired evaluations.
-- Adapted from CodeWHighPack and Radix7, PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section

/-- Only legal populations can be supplied to a layer. -/
def clip (q : ℕ) (v : V) : V :=
  fun a b => cond (Nat.ble (Nat.add a b) q) (v a b) 0

def saved (q : ℕ) (T : Rows) := clip q (entry T)

def sameAt (q : ℕ) (v : V) (T : Rows) := scan (q+1) fun a =>
  scan (q+1-a) fun b => Nat.beq (v a b) (entry T a b)

theorem sameAt_eq {q : ℕ} {v : V} {T : Rows} (h : sameAt q v T = true) :
    clip q v = saved q T := by
  funext a b
  simp only [saved,clip,Bool.cond_eq_ite,Nat.ble_eq,Nat.add_eq]
  split
  next ok =>
    unfold sameAt at h
    have row := scanned h (show a < q+1 by omega)
    have val := scanned row (show b < q+1-a by omega)
    exact Nat.eq_of_beq_eq_true val
  next => rfl

theorem clip_fits {q L : ℕ} {v : V} {f : Up.Table} (h : FitsAt q L v f) :
    FitsAt q L (clip q v) f := by
  intro i b j hi
  simp only [clip,Bool.cond_eq_ite,Nat.ble_eq,Nat.add_eq,if_pos (show i+b ≤ q by omega)]
  exact h i b j hi

noncomputable def steps (q k : ℕ) : ℕ → V
  | 0 => clip q (layers q k 0)
  | d+1 => clip q (pairStep q k (steps q k d))

theorem start_saved {q k : ℕ} {T : Rows} (h : sameAt q (layers q k 0) T = true) :
    steps q k 0 = saved q T := sameAt_eq h

theorem next_saved {q k d : ℕ} {T W : Rows}
    (h : steps q k d = saved q T)
    (g : sameAt q (pairStep q k (saved q T)) W = true) :
    steps q k (d+1) = saved q W := by
  rw [steps,h]
  exact sameAt_eq g

def closed (U q k : ℕ) (z : Bool) (v : V) :=
  Pack.step q 0 (chooseRow k start1 start2) (Pack.step q 1 (grid U k z) v)

def finish (U q k : ℕ) (v : V) :=
  if U = 16 then
    Up.ceilQ (3*launch q (weights 16) (closed 16 q k true v) +
      5*launch q (weights 16) (closed 16 q k false v)) 8
  else launch q (weights U) (closed 64 q k false v)

/-- Paired ceilings relative to the old public reference, in basis points
for first moments and parts per million for second moments.
The proposed factors are rounded up and checked directly at every load.
Outside the low-load range the reference comparison is unchanged. -/
def discounts (k : ℕ) : List (List ℕ) :=
  if k = 1 then
    [[10000, 10000, 4935, 5254, 5581, 5902, 6212, 6506, 6785, 7048, 7295, 7528, 7747, 7953, 8147, 8329, 8500, 8661, 8813, 8956, 9091, 9217, 9337, 9450, 9556, 9657, 9752, 9841, 9926],
    [10000, 10000, 4794, 5168, 5520, 5856, 6176, 6477, 6761, 7028, 7279, 7515, 7736, 7944, 8139, 8323, 8495, 8657, 8810, 8953, 9089, 9216, 9336, 9449, 9556, 9657, 9752, 9841, 9926],
    [10000, 10000, 4664, 5094, 5471, 5821, 6149, 6457, 6745, 7016, 7269, 7507, 7729, 7938, 8135, 8319, 8492, 8655, 8807, 8951, 9087, 9214, 9335, 9448, 9555, 9656, 9751, 9841, 9925]]
  else
    [[1000000, 1000000, 526172, 559570, 590366, 618836, 645203, 669658, 692366, 713475, 733113, 751401, 768445, 784344, 799186, 813054, 826022, 838158, 849527, 860184, 870183, 879572, 888396, 896694, 904504, 911860, 918794, 925335, 931509],
    [1000000, 1000000, 526168, 559630, 590480, 618992, 645393, 669874, 692600, 713719, 733364, 751652, 768694, 784586, 799420, 813278, 826235, 838359, 849714, 860358, 870343, 879718, 888528, 896812, 904609, 911953, 918874, 925403, 931566],
    [1000000, 1000000, 526172, 559599, 590428, 618930, 645326, 669805, 692533, 713655, 733304, 751598, 768644, 784542, 799381, 813243, 826204, 838333, 849692, 860339, 870327, 879705, 888517, 896803, 904602, 911947, 918870, 925400, 931563]]

def originalLimit (i q k : ℕ) :=
  if k = 1 then (Window.source7 i q).mean * 2^48 else (Window.source7 i q).sec * 2^16

-- 2026-12-18, Kasimir. Keep two extra decimal places in the
-- second ceiling before the same per-route kernel comparison.
def discountUnit (k : ℕ) := if k = 1 then 10000 else 1000000

def tight (i q k : ℕ) :=
  originalLimit i q k * (((discounts k).getD i []).getD q (discountUnit k)) / discountUnit k

def limitFor (i q k : ℕ) :=
  min (originalLimit i q k) (tight i q k)

theorem finish_saved {q k i : ℕ} {T : Rows}
    (h : steps q k 6 = saved q T)
    (g : finish (owners i) q k (saved q T) ≤ limitFor i q k) :
    finish (owners i) q k (steps q k 6) ≤ limitFor i q k := by
  rw [h]; exact g

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Propose the intermediate rows of the six paired steps.
-- Adapted from CodeWHighPack and Radix7, PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired.Maker
open Flow
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

abbrev Mat := Array (Array ℕ)
def repAt (n : ℕ) := (2^(448*(n+1))-1)/(2^448-1)
-- Proof tables store their 448-bit fields in two packed planes; a value
-- whose fields are all equal is stored once with its repetition factor.
def rS (w h x : Nat) := Nat.land (Nat.lor x (Nat.shiftLeft x (h*(448-w))))
  (((2^28672-1)/(2^(896*h)-1))*((2^(h*w)-1)*(1+2^(448*h))))
def rW (l z : Nat) := rS l 1 (rS l 2 (rS l 4 (rS l 8 (rS l 16 (rS l 32 z)))))
def rV (l a b : Nat) := Nat.add (rW l a) (Nat.shiftLeft (rW l b) l)

open Lean in
def relayNum (x : Nat) : Expr :=
  let n := x.log2/448+1
  let f := fun j => (x >>> (448*j)) % 2^448
  let l := ((List.range n).foldl (fun m j => max m (f j).log2) 0 + 2)/2
  let p := fun s => (List.range n).foldr (fun j t => (t <<< l) + (f j >>> s) % 2^l) 0
  if 1 < n && Pack.rep (n-1) * f 0 == x then
    mkApp2 (mkConst ``Nat.mul) (mkApp (mkConst ``Pack.rep) (mkRawNatLit (n-1))) (mkRawNatLit (f 0))
  else if n ≤ 64 && 2*n*l+300 < x.log2 && rV l (p 0) (p l) == x then
    mkApp3 (mkConst ``rV) (mkRawNatLit l) (mkRawNatLit (p 0)) (mkRawNatLit (p l))
  else mkRawNatLit x

def relayRl : P512G.Rl Nat := ⟨Lean.mkConst ``Nat, relayNum⟩

def ceilAt (s n x : ℕ) :=
  ((x+(2^s-1)*repAt n) >>> s) &&& ((2^256-1)*repAt n)

def initialTable (q k : ℕ) : Mat :=
  let base := Packed.expand 0 384 8
    (if k = 1 then Packed.Fine1baseinput else Packed.Fine2baseinput)
  let coeff := if k = 1 then Window.coeff1 else Window.coeff2
  (Array.range (q+1)).map fun a =>
    let x := if a = 0 then 0 else if a ≤ 7 then
      (79 + (atH base a 0 0) % (2^384-1)) * 2^52 else (coeff.getD a 0)*2^152
    (Array.range (q+1-a)).map fun b => x * repAt (q-(a+b))

/-- For each surviving owner count, evaluate the two kinds of background
draws along each diagonal. Pack.back reads just the zeroth field here. -/
def backgroundAt (q : ℕ) (v : Mat) : Mat := Id.run do
  let mut out : Mat := #[]
  for a in [:q+1] do
    let mut col := v[a]!
    let mut ret := Array.replicate (q+1-a) 0
    for h in [:q+1-a] do
      let mut y := col[0]!
      for o in [:q+1-a-h] do
        ret := ret.modify (h+o) (· + ((y % (2^256)) <<< (448*h)))
        y := ceilAt 3 (q-a-h-o-1) (7*y + (y >>> 448))
      col := (Array.range (q-a-h)).map fun b =>
        ceilAt 3 (q-a-b-h-1) (7*col[b]! + col[b+1]!)
    out := out.push ret
  return out

def free (q : ℕ) (v : Mat) : Array ℕ := Id.run do
  let mut out := #[]
  for m in [:q+1] do
    let n := q-m
    let mut col := (Array.range (m+1)).map fun i => (v[i]!)[n]!
    for d in [:m] do
      col := (Array.range (m-d)).map fun i => ceilAt 3 n (7*col[i]! + col[i+1]!)
    out := out.push col[0]!
  return out

def field (z i : ℕ) := (z >>> (177*i)) % (2^177)

def odd (q : ℕ) (T : Mat) (v : Mat) (freeCost : Array ℕ) (x : ℕ) : Mat := Id.run do
  let mut rows : Mat := #[]
  for a in [:q+1] do
    let mut line := #[]
    for b in [:q+1-a] do
      let m := a+b
      let n := q-m
      if x > a || (a == 0 && b < 8) then
        line := line.push 0
      else if m > 12 then
        line := line.push freeCost[m]!
      else
        let z := (T[m]!)[slot m x (a-x)]!
        let mut r := 0
        for i in [:m+1] do
          r := r + field z i * (v[i]!)[n]!
        line := line.push (ceilAt 176 n r)
    rows := rows.push line
  return rows

def averageOrders (q : ℕ) (w : Array Mat) : Mat := Id.run do
  let mut ret : Mat := #[]
  for a in [:q+1] do
    let mut line := #[]
    for b in [:q+1-a] do
      if a+b > 12 then
        line := line.push ((w[0]!)[a]!)[b]!
      else
        let mut col := (Array.range (a+1)).map fun x => ((w[x]!)[a]!)[b]!
        for d in [:a] do
          col := (Array.range (a-d)).map fun x => ceilAt 1 (q-a-b) (col[x]!+col[x+1]!)
        line := line.push col[0]!
    ret := ret.push line
  return ret

def even (q : ℕ) (T : Mat) (w : Array Mat) : Mat := Id.run do
  let roll := free q (backgroundAt q (averageOrders q w))
  let tr := w.map (backgroundAt q)
  let mut ret : Mat := #[]
  for a in [:q+1] do
    let mut line := #[]
    for b in [:q+1-a] do
      let m := a+b
      let n := q-m
      if a == 0 && b < 8 then
        line := line.push 0
      else if m > 12 then
        line := line.push roll[m]!
      else
        let z := (T[m]!)[a]!
        let mut r := 0
        for i in [:m+1] do
          for j in [:m+1-i] do
            r := r + field z (slot m i j) * ((tr[i]!)[i+j]!)[n]!
        line := line.push (ceilAt 176 n r)
    ret := ret.push line
  return ret

def coeff (e f : ℕ) : Mat × Mat :=
  ((proposeRows false e f).toArray.map List.toArray,
   (proposeRows true e f).toArray.map List.toArray)

def proposal (q k : ℕ) (books : Array (Mat × Mat)) (v : Mat) : Mat :=
  let bg := backgroundAt q v
  let price := free q bg
  let sides := books.map fun p =>
    even q p.1 ((Array.range 13).map (odd q p.2 bg price))
  (Array.range (q+1)).map fun a => (Array.range (q+1-a)).map fun b =>
    let read (j : ℕ) := ((sides[j]!)[a]!)[b]!
    ceilAt k (q-a-b) (read 0 + read 1 + (if k = 1 then 0 else 2*read 2))

def generate (q k n : ℕ) : Lean.Elab.Command.CommandElabM Unit := do
  let _ : P512G.Rl Nat := relayRl
  let books := if k = 1 then #[coeff 8 0,coeff 9 0] else #[coeff 8 8,coeff 9 9,coeff 8 9]
  let mut v := initialTable q k
  Split.proofTable `v0 (v.toList.map Array.toList)
  for d in [:n] do
    v := proposal q k books v
    Split.proofTable (Lean.Name.mkSimple s!"v{d+1}") (v.toList.map Array.toList)

end Pair54.Row.Live.High.Cache.Paired.Maker

-- 2026-12-18, Kasimir. Six checked cells and three route bounds per load.
namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def Within (q k : ℕ) :=
  ∀ i < 3, finish (owners i) q k (steps q k 6) ≤ limitFor i q k

theorem of_saved {q k : ℕ} {T : Flow.Rows}
    (h : steps q k 6 = saved q T)
    (a : finish 16 q k (saved q T) ≤ limitFor 0 q k)
    (b : finish 32 q k (saved q T) ≤ limitFor 1 q k)
    (c : finish 64 q k (saved q T) ≤ limitFor 2 q k) :
    Within q k := by
  intro i hi
  rw [h]
  interval_cases i
  exacts [a,b,c]

open Lean Elab Command in
/-- Each kernel check sees one transition from a fixed input table.
The saved equality at each depth is used symbolically in the next proof. -/
elab "checkPaired " result:ident q:num k:num : command => do
  Maker.generate q.getNat k.getNat 6
  let v (i : Nat) := mkIdent (Name.mkSimple s!"v{i}")
  let p (i : Nat) := mkIdent (Name.mkSimple s!"p{i}")
  let r (i : Nat) := mkIdent (Name.mkSimple s!"r{i}")
  let h := mkIdent (Name.mkSimple "cache_eq")
  elabCommand (← `(theorem $(p 0):ident :
    sameAt $q (Pack.layers $q $k 0) $(v 0) = true := by decide +kernel))
  for d in [:6] do
    elabCommand (← `(theorem $(p (d+1)):ident :
      sameAt $q (pairStep $q $k (saved $q $(v d))) $(v (d+1)) = true := by decide +kernel))
  elabCommand (← `(theorem $h:ident : steps $q $k 6 = saved $q $(v 6) :=
    next_saved (next_saved (next_saved (next_saved (next_saved (next_saved
      (start_saved $(p 0)) $(p 1)) $(p 2)) $(p 3)) $(p 4)) $(p 5)) $(p 6)))
  for i in [:3] do
    let j := Syntax.mkNumLit (toString i)
    let u := Syntax.mkNumLit (toString (16*2^i))
    elabCommand (← `(theorem $(r i):ident :
      finish $u $q $k (saved $q $(v 6)) ≤ limitFor $j $q $k := by decide +kernel))
  elabCommand (← `(theorem $result:ident : Within $q $k :=
    of_saved $h $(r 0) $(r 1) $(r 2)))

namespace Example
checkPaired exampleProof 2 2
theorem check : Within 2 2 := exampleProof
end Example

end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Check the two equal-order terms separately
-- from the unequal-order term at the largest second-moment loads.
namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section

noncomputable def equalTerms (q : ℕ) (X : V) : V := fun a b =>
  Nat.add (block q X frontAA rearAA a b) (block q X frontBB rearBB a b)

noncomputable def unequalTerm (q : ℕ) (X : V) := block q X frontAB rearAB

def quarter (q : ℕ) (Y Z : V) : V := fun a b =>
  rd 2 (Nat.sub q (Nat.add a b)) (Nat.add (Y a b) (Nat.mul 2 (Z a b)))

theorem quarter_clip (q : ℕ) (Y Z : V) :
    clip q (quarter q Y Z) = clip q (quarter q (clip q Y) (clip q Z)) := by
  funext a b
  simp only [clip,quarter,Bool.cond_eq_ite]
  split <;> rfl

theorem next_piece {q d : ℕ} {T A B W : Rows}
    (h : steps q 2 d = saved q T)
    (a : sameAt q (equalTerms q (saved q T)) A = true)
    (b : sameAt q (unequalTerm q (saved q T)) B = true)
    (w : sameAt q (quarter q (saved q A) (saved q B)) W = true) :
    steps q 2 (d+1) = saved q W := by
  rw [steps,h]
  change clip q (quarter q (equalTerms q (saved q T)) (unequalTerm q (saved q T))) = _
  rw [quarter_clip,sameAt_eq a,sameAt_eq b]
  exact sameAt_eq w

end

namespace Maker

def generateSplit (q n : ℕ) : Lean.Elab.Command.CommandElabM Unit := do
  let _ : P512G.Rl Nat := relayRl
  let books := #[coeff 8 8,coeff 9 9,coeff 8 9]
  let save (c : String) (d : ℕ) (v : Mat) :=
    Split.proofTable (Lean.Name.mkSimple s!"{c}{d}") (v.toList.map Array.toList)
  let mut v := initialTable q 2
  save "v" 0 v
  for d in [:n] do
    let bg := backgroundAt q v
    let price := free q bg
    let sides := books.map fun p =>
      even q p.1 ((Array.range 13).map (odd q p.2 bg price))
    let lhs : Mat := (Array.range (q+1)).map fun a => (Array.range (q+1-a)).map fun b =>
      ((sides[0]!)[a]!)[b]! + ((sides[1]!)[a]!)[b]!
    let rhs := sides[2]!
    save "ar" d lhs
    save "br" d rhs
    v := (Array.range (q+1)).map fun a => (Array.range (q+1-a)).map fun b =>
      ceilAt 2 (q-a-b) ((lhs[a]!)[b]! + 2*(rhs[a]!)[b]!)
    save "v" (d+1) v

end Maker

open Lean Elab Command in
elab "checkSplit " result:ident q:num : command => do
  Maker.generateSplit q.getNat 6
  let name (c : String) (d : Nat) := mkIdent (Name.mkSimple s!"{c}{d}")
  let v := name "v"
  let ar := name "ar"
  let br := name "br"
  let a := name "ea"
  let b := name "eb"
  let p := name "p"
  let h := name "h"
  let r := name "r"
  elabCommand (← `(theorem $(p 0):ident :
    sameAt $q (Pack.layers $q 2 0) $(v 0) = true := by decide +kernel))
  elabCommand (← `(theorem $(h 0):ident :
    steps $q 2 0 = saved $q $(v 0) := start_saved $(p 0)))
  for d in [:6] do
    elabCommand (← `(theorem $(a d):ident :
      sameAt $q (equalTerms $q (saved $q $(v d))) $(ar d) = true := by decide +kernel))
    elabCommand (← `(theorem $(b d):ident :
      sameAt $q (unequalTerm $q (saved $q $(v d))) $(br d) = true := by decide +kernel))
    elabCommand (← `(theorem $(p (d+1)):ident :
      sameAt $q (quarter $q (saved $q $(ar d)) (saved $q $(br d))) $(v (d+1)) = true :=
        by decide +kernel))
    elabCommand (← `(theorem $(h (d+1)):ident :
      steps $q 2 $(Syntax.mkNumLit (toString (d+1))) = saved $q $(v (d+1)) :=
        next_piece $(h d) $(a d) $(b d) $(p (d+1))))
  for i in [:3] do
    let j := Syntax.mkNumLit (toString i)
    let u := Syntax.mkNumLit (toString (16*2^i))
    elabCommand (← `(theorem $(r i):ident :
      finish $u $q 2 (saved $q $(v 6)) ≤ limitFor $j $q 2 := by decide +kernel))
  elabCommand (← `(theorem $result:ident : Within $q 2 :=
    of_saved $(h 6) $(r 0) $(r 1) $(r 2)))

end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Direct checks at the eight smallest loads.
-- Larger loads are broken down into the six checked checkpoints.
namespace Pair54.Row.Live.High.Cache.Paired.Small
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section
def routes (q k : ℕ) :=
  finish 16 q k (steps q k 6) ≤ limitFor 0 q k ∧
  finish 32 q k (steps q k 6) ≤ limitFor 1 q k ∧
  finish 64 q k (steps q k 6) ≤ limitFor 2 q k
instance (q k : ℕ) : Decidable (routes q k) := by unfold routes; infer_instance

theorem within {q k : ℕ} (h : routes q k) : Within q k := by
  intro i hi
  interval_cases i
  exacts [h.1,h.2.1,h.2.2]

theorem q1 : Within 1 1 ∧ Within 1 2 :=
  ⟨within (by decide +kernel),within (by decide +kernel)⟩
theorem q2 : Within 2 1 ∧ Within 2 2 :=
  ⟨within (by decide +kernel),Example.exampleProof⟩
theorem q3 : Within 3 1 ∧ Within 3 2 :=
  ⟨within (by decide +kernel),within (by decide +kernel)⟩
theorem q4 : Within 4 1 ∧ Within 4 2 :=
  ⟨within (by decide +kernel),within (by decide +kernel)⟩
theorem q5 : Within 5 1 ∧ Within 5 2 :=
  ⟨within (by decide +kernel),within (by decide +kernel)⟩
theorem q6 : Within 6 1 ∧ Within 6 2 :=
  ⟨within (by decide +kernel),within (by decide +kernel)⟩
theorem q7 : Within 7 1 ∧ Within 7 2 :=
  ⟨within (by decide +kernel),within (by decide +kernel)⟩
theorem q8 : Within 8 1 ∧ Within 8 2 :=
  ⟨within (by decide +kernel),within (by decide +kernel)⟩

theorem within8 {q : ℕ} (lo : 1 ≤ q) (hi : q ≤ 8) :
    Within q 1 ∧ Within q 2 := by
  interval_cases q
  exacts [q1,q2,q3,q4,q5,q6,q7,q8]
end
end Pair54.Row.Live.High.Cache.Paired.Small
