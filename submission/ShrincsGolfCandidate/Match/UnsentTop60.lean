-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.UnsentBounds60
import ShrincsGolfCandidate.Match.UnsentKeyChecks

/-! Child tables of the top search. Both rates use the same tree.
Small joins use the legacy CDF bounds. The 36, 128 and 256 bucket joins
use additional certified columns and a sampled tail. The four final rows
are compared with the faces used in UnsentKeyChecks. -/

namespace ShrincsGolfCandidate.S2769.TopCost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open ShrincsGolfCandidate.S2769.Signer
open Next60.Cost.Fraction

noncomputable section
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {z : ℝ} {zn b C n : ℕ} {l r : Shp} {A B D : List ℕ}

/-- Pass the integer estimate to the actual shape, using its child caps. -/
theorem Table.fromBounds (hl : Table z l A) (hr : Table z r B) (hz : 1 ≤ z)
    (hb : 0 < b) (hd : b ∣ MERKLE_RADIX) (hc : l.cap = C) (hc' : r.cap = C)
    (h : Bounds b C n z A B D) : Table z (.join b n l r) D :=
  hl.join hr hz hb hd (hc.trans hc'.symm) (hc ▸ hl.len) (hc' ▸ hr.len) hc.le
    h.1 h.2.1 fun j hj => h.2.2 j (hj.trans_lt h.2.1)

theorem Table.unit (hl : Table z l A) (hz : 1 ≤ z) (hu : z * S ≤ zn)
    (hc : l.cap = C) (hp : 0 < C) (n : ℕ) :
    Table z (.join 1 n l l) (zeroRow zn C n A A) :=
  hl.fromBounds hl hz (by decide) (one_dvd _) hc hc
    (zeroRow_ok hz hu hl.tab hl.tab hp (hc ▸ hl.len) (hc ▸ hl.len))

def first (zn : ℕ) := zeroRow zn 5 13 t0 t0
def deep (zn : ℕ) := zeroRow zn 13 140 (first zn) (first zn)
def short (zn : ℕ) := zeroRow zn 13 121 (first zn) (first zn)

theorem first_ok (hz : 1 ≤ z) (hu : z * S ≤ zn) : Table z t1 (first zn) :=
  (Table.tip z 5 (by decide)).unit hz hu rfl (by decide) 13

theorem deep_ok (hz : 1 ≤ z) (hu : z * S ≤ zn) : Table z t2 (deep zn) :=
  (first_ok hz hu).unit hz hu rfl (by decide) 140

theorem short_ok (hz : 1 ≤ z) (hu : z * S ≤ zn) : Table z t9 (short zn) :=
  (first_ok hz hu).unit hz hu rfl (by decide) 121

/-- At small demands, store the excess over one with 32 fractional bits.
Only a comparison against the full CDF expression authorizes its use. -/
def early (w i : ℕ) :=
  S + Nat.shiftLeft (Nat.land (Nat.shiftRight w (32*(i-1))) (2^32-1)) 32

def firstPrice (zn i : ℕ) :=
  cdfM 32 (grid Nat.mul zn 140 (deep zn) (deep zn)) i []

theorem firstPrice_ok (hz : 1 ≤ z) (hu : z * S ≤ zn) {w : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ 121 → firstPrice zn i ≤ early w i) :
    Table z t3 (row (early w) 121) := by
  have a := deep_ok hz hu
  have hg := grid_ok Nat.mul (zero_le_one.trans hz) hu (by decide : 0 < 140) a.len a.len
  have hm := cost_mono hz a.tab.1 a.tab.1 a.len a.len
  refine a.fromBounds a hz (by decide : 0 < 32) (by decide) (C:=140) rfl rfl ?_
  refine of_bound a.tab a.tab fun i hi hu' => ?_
  exact (cdfM_ok (b:=32) (by decide) hm hg hi Pair.Column.nil).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (h i hi hu')) S_pos.le)

/-- Pack each ray as a 13-bit cut, a 64-bit excess intercept, a
46-bit slope and a 53-bit charge. Each ray must cover the entire child grid.
RangeCost bounds groups of points together when the strike permits it. -/
def rays (w : ℕ) : ℕ → ℕ → ℕ → Hull
  | 0, i, _ =>
    let r := Nat.shiftRight w (176*i)
    .ray (S + Nat.shiftRight r 13 % 2^64) (Nat.shiftRight r 77 % 2^46)
      (Nat.shiftRight r 123 % 2^53)
  | d+1, i, n =>
    bif Nat.ble n 1 then rays w d i n else
      let k := n/2
      .fork (Nat.shiftRight w (176*(i+k-1)) % 2^13)
        (rays w d i k) (rays w d (i+k) (n-k))

def localCost (b : ℕ) (g : Pl) (i : ℕ) := cdfM (bins b) g i []

/-- Below the extra tables the dense CDF checks need only the legacy
column and the two moment bounds. -/
theorem Table.blend (hl : Table z l A) (hr : Table z r B) (hz : 1 ≤ z)
    (hu : z * S ≤ zn) (hb : 0 < b) (hd : b ∣ MERKLE_RADIX)
    (hc : l.cap = C) (hc' : r.cap = C) (hp : 0 < C) {v : Hull} {w k : ℕ}
    (hv : v.validM b (grid Nat.mul zn C A B) = true)
    (hw : ∀ i, 1 ≤ i → i ≤ k → localCost b (grid Nat.mul zn C A B) i ≤ early w i) :
    Table z (.join b n l r) (row (curveM b k (early w) v) n) :=
  hl.fromBounds hr hz hb hd hc hc'
    (curve_ok (xs := fun _ => []) hz hu hl.tab hr.tab hp (hc ▸ hl.len) (hc' ▸ hr.len)
      hv (fun _ _ _ => Pair.Column.nil) hw)


open ShrincsGolfCandidate.Match.Pair (Column)
set_option maxHeartbeats 4000000

/-- Evaluate every tabulated length. After the last one, keep a geometric
sequence of lengths and charge all remaining mass at the end of the grid.
Each retained point is an upper bound on the same decreasing survival law. -/
def spaced (u : ℕ → ℕ) (gE : ℕ) (xs : List ℕ) : ℕ → Pl → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → Pl → ℕ → ℕ → ℕ)
    (fun t l => run u gE (thin 32 l t t))
    (fun x _ ih t l => Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE .nil)
      (fun p g rest _ q acc => one (mn (u p) x) g q acc (fn (Nat.succ t) fun j => ih j rest)) l) xs

lemma spaced_ok {E b T gE : ℕ} {G : ℕ → ℝ} {u : ℕ → ℕ}
    (hG : ∀ s < E, G s ≤ G (s+1))
    (hu : ∀ s ≤ E, prM b T s ≤ u (Ky Nat.mul s) / W)
    (he : G E * S ≤ gE) :
    ∀ (xs : List ℕ) (l : Pl) (t s q acc : ℕ), Column (bins b) T t xs →
    2 ≤ t → Sq Nat.mul E G t l → s < t → s ≤ E → prM b T s ≤ q / W →
    Inv E G (prM b T) (spaced u gE xs t l q acc) s q acc
  | [], l, t, s, q, acc, _, ht, hl, hst, hs, hq => by
    have hk : Ky Nat.mul s < Ky Nat.mul t := by
      by_cases h : s < 2
      · have : Ky Nat.mul s = 0 := by interval_cases s <;> decide
        rw [this, Ky]
        exact Nat.mul_pos (by omega) (by omega)
      exact (Kmul_lt s (by omega)).trans_le
        (Nat.mul_le_mul (by omega : (s+1+1)/2 ≤ (t+1)/2) (by omega : (s+1)/2 ≤ t/2))
    exact run_ok hG (prM_anti b T) hu he Kmul_le _ _ s q acc
      (thin_ok Kmul_lt 32 t ht hk hl) le_rfl hs hq
  | _::_, .nil, _, s, q, acc, _, _, _, _, hs, hq =>
    run_ok hG (prM_anti b T) hu he Kmul_le .nil _ s q acc trivial le_rfl hs hq
  | x::xs, .cons p g l, t, s, q, acc, hx, ht, ⟨a,d,e,hl⟩, hst, _, hq => by
    have hv : prM b T t ≤ (mn (u p) x : ℝ) / W := by
      apply cell_pick
      · rw [d]; exact hu t a
      · simpa only [W, prM, Nat.cast_ofNat, show (2:ℝ)^32 = 4294967296 by norm_num] using hx.head
    exact one_ok hG (prM_anti b T) hst.le a hq hv e fun s' q' acc' _h hq' =>
      spaced_ok hG hu he xs l (t+1) s' q' acc' hx.tail (by omega) hl (by omega) (by omega) hq'

def upperCost (b K : ℕ) (rs : List ℕ) (l : Pl) (T : ℕ) :=
  (spaced (cheb ((T-1)*bins b) (bins b-1)) (lastG l 0)
    (Pair.Triangle.extra K T rs) 2 l W 0 + W - 1) / W

private lemma round_up (x : ℕ) : x ≤ (x + W - 1) / W * W := by
  have h := Nat.lt_mul_div_succ (x + W - 1) (by decide : 0 < W)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm W] at h
  omega

theorem upperCost_ok {E T K : ℕ} {G : ℕ → ℝ} {l : Pl} {rs : List ℕ}
    (hn : 2 ≤ E) (hm : ∀ s < E, G s ≤ G (s+1))
    (hg : Sq Nat.mul E G 2 l) (ht : 0 < T)
    (hx : Column (bins b) T 2 (Pair.Triangle.extra K T rs)) :
    rhsM E b G T ≤ (upperCost b K rs l T : ℝ) / S := by
  have h := spaced_ok hm (fun s _ => cheb_mod b T s ht)
    (lastG_ok 0 hg (Or.inr hn)) _ l 2 0 W 0 hx
    le_rfl hg (by decide) (Nat.zero_le _) (by rw [div_self W_pos.ne']; exact prM_le _ _ _)
  exact rhsM_of_inv h (round_up _)

/-- The upper joins use a certified CDF prefix and then affine bounds.
Only the prefix uses the sampled tail. Every affine bound sees the full grid. -/
theorem Table.upper (hl : Table z l A) (hr : Table z r B) (hz : 1 ≤ z)
    (hu : z * S ≤ zn) (hb : 0 < b) (hd : b ∣ MERKLE_RADIX)
    (hc : l.cap = C) (hc' : r.cap = C) (hp : 0 < C) {v : Hull} {w k h : ℕ} {rs : List ℕ}
    (cols : Pair.Triangle.Upper32 (bins b) k 0 h rs) (len : rs.length = 2*h)
    (hv : v.validM b (grid Nat.mul zn C A B) = true)
    (hw : ∀ i, 1 ≤ i → i ≤ k → upperCost b k rs (grid Nat.mul zn C A B) i ≤ early w i) :
    Table z (.join b n l r) (row (curveM b k (early w) v) n) := by
  have ha : C < A.length := hc ▸ hl.len
  have hd' : C < B.length := hc' ▸ hr.len
  have hm := cost_mono hz hl.tab.1 hr.tab.1 ha hd'
  have hg := grid_ok Nat.mul (zero_le_one.trans hz) hu hp ha hd'
  refine hl.fromBounds hr hz hb hd hc hc' (of_bound hl.tab hr.tab ?_)
  intro T ht _
  unfold curveM
  cases e : Nat.ble T k
  · exact v.sound (by omega) hm hg ht hv
  · exact (upperCost_ok (by omega) hm hg ht (cols.extra_ok len ht)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hw _ ht (Nat.le_of_ble_eq_true e))) S_pos.le)

def Interval (f g : ℕ → ℕ) (a b : ℕ) := ∀ j, a ≤ j → j < b → f j ≤ g j

theorem Interval.check {f g : ℕ → ℕ} {a b : ℕ}
    (h : segment f g (b-a) a = true) : Interval f g a b :=
  fun i ha hb => segment_ok h i ha (by omega)

theorem Interval.link {f g : ℕ → ℕ} {a b c : ℕ}
    (l : Interval f g a b) (r : Interval f g b c) : Interval f g a c :=
  fun i ha hc => if h : i < b then l i ha h else r i (le_of_not_gt h) hc

theorem major_face {v f : ℕ → ℕ} (h : S ≤ f 1) (mono : Interval f (later f) 1 7260)
    (hv : Interval v f 1 7261) : Major (row v 7260) f := by
  let g := fun j => if j = 0 then S else f j
  intro j hj hu
  have e := fill_le (f := v) (g := g) 7260 0 S le_rfl (by
    rintro (_|i) _ hi
    · exact h
    · exact mono (i+1) (by omega) hi) (by
    intro i hi hu
    simpa only [g, if_neg hi.ne'] using hv i hi (by omega)) j hu
  simpa only [row, g, Nat.zero_add, if_neg (Nat.ne_of_gt hj)] using e

namespace Packed

/-! The CDF and the decrements of the running survival bound depend only
on the products, so they are shared by all grids in a group. Keep 128 bits
per price. Each low field costs at most 2^95 times a mass at most 2^32. -/
def base : ℕ := 2^128
def cap : ℕ := 2^95
def pair (x y : ℕ) := Nat.add (Nat.mul base x) y

def join (l : Pl) : Pl → Pl :=
  Pl.rec (motive := fun _ => Pl → Pl) (fun _ => .nil)
    (fun p g _ ih r => Pl.rec (motive := fun _ => Pl) .nil
      (fun _ a t _ => fn (pair g a) fun w => .cons p w (ih t)) r) l

def aligned (l : Pl) : Pl → Bool :=
  Pl.rec (motive := fun _ => Pl → Bool)
    (Pl.rec (motive := fun _ => Bool) true (fun _ _ _ _ => false))
    (fun p _ _ ih r => Pl.rec (motive := fun _ => Bool) false
      (fun p' a t _ => Nat.beq p p' && Nat.ble a cap && ih t) r) l

variable {l r : Pl} {p g p' g' : ℕ}

theorem cons (h : aligned (.cons p g l) (.cons p' g' r) = true) :
    p = p' ∧ g' ≤ cap ∧ aligned l r = true := by
  change (Nat.beq p p' && Nat.ble g' cap && aligned l r) = true at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1,Nat.le_of_ble_eq_true h.1.2,h.2⟩

theorem last (h : aligned l r = true) (a b : ℕ) (hb : b ≤ cap) :
    lastG (join l r) (pair a b) = pair (lastG l a) (lastG r b) ∧ lastG r b ≤ cap := by
  induction l generalizing r a b with
  | nil => cases r with
    | nil => exact ⟨rfl,hb⟩
    | cons => contradiction
  | cons p g l ih =>
    cases r with
    | nil => contradiction
    | cons p' g' r =>
      obtain ⟨rfl,hg,ht⟩ := cons h
      exact ih ht g g' hg

theorem thin_join (h : aligned l r = true) (s i : ℕ) :
    thin 32 (join l r) s i = join (thin 32 l s i) (thin 32 r s i) ∧
    aligned (thin 32 l s i) (thin 32 r s i) = true := by
  induction l generalizing r s i with
  | nil => cases r with
    | nil => exact ⟨rfl,rfl⟩
    | cons => contradiction
  | cons p g l ih =>
    cases r with
    | nil => contradiction
    | cons p' g' r =>
      obtain ⟨rfl,hg,ht⟩ := cons h
      have th (a b : ℕ) (t : Pl) : thin 32 (.cons a b t) s i =
          cond (Nat.beq s i) (.cons a b (thin 32 t (s+1) (s+1+s/32))) (thin 32 t (s+1) i) := rfl
      change thin 32 (.cons p (pair g g') (join l r)) s i = _ ∧ _
      rw [th,th,th]
      cases Nat.beq s i with
      | false => exact ih ht _ _
      | true =>
        obtain ⟨eq,a⟩ := ih ht (s+1) (s+1+s/32)
        simp only [cond_true,eq]
        refine ⟨rfl,?_⟩
        change (Nat.beq p p && Nat.ble g' cap && aligned (thin 32 l (s+1) (s+1+s/32)) (thin 32 r (s+1) (s+1+s/32))) = true
        rw [Nat.beq_refl,Nat.ble_eq_true_of_le hg, a]
        rfl

def Result (q b x y z : ℕ) : Prop := x = pair y z ∧ z ≤ b + q * cap

lemma linear (a b c d k : ℕ) : pair a b + pair c d * k = pair (a+c*k) (b+d*k) := by
  change base*a+b+(base*c+d)*k = base*(a+c*k)+(b+d*k)
  ring

lemma one_result (v q a b : ℕ) (f f₁ f₂ : ℕ → ℕ → ℕ) (hg : g' ≤ cap)
    (ih : ∀ q a b, Result q b (f q (pair a b)) (f₁ q a) (f₂ q b)) :
    Result q b (one v (pair g g') q (pair a b) f) (one v g q a f₁) (one v g' q b f₂) := by
  simp only [one, fn_eq]
  cases e : Nat.blt v q with
  | false => exact ih q a b
  | true =>
    have hv : v < q := Nat.le_of_ble_eq_true e
    simp only [cond_true]
    rw [show Nat.add (pair a b) (Nat.mul (pair g g') (Nat.sub q v)) =
      pair (a+g*(q-v)) (b+g'*(q-v)) from linear _ _ _ _ _]
    obtain ⟨eq,le⟩ := ih v (a+g*(q-v)) (b+g'*(q-v))
    refine ⟨eq, le.trans ?_⟩
    have hh := Nat.mul_le_mul_right (q-v) hg
    rw [Nat.mul_comm cap, Nat.sub_mul] at hh
    have := Nat.mul_le_mul_right cap hv.le
    omega

lemma run_result (u : ℕ → ℕ) (aE bE : ℕ) (he : bE ≤ cap)
    (h : aligned l r = true) (q a b : ℕ) :
    Result q b (run u (pair aE bE) (join l r) q (pair a b)) (run u aE l q a) (run u bE r q b) := by
  induction l generalizing r q a b with
  | nil => cases r with
    | cons => contradiction
    | nil =>
      change Result q b (pair a b + q * pair aE bE) (a+q*aE) (b+q*bE)
      rw [Nat.mul_comm q, Nat.mul_comm q aE, Nat.mul_comm q bE]
      exact ⟨linear _ _ _ _ _, Nat.add_le_add_left (by rw [Nat.mul_comm bE]; exact Nat.mul_le_mul_left q he) _⟩
  | cons p g l ih =>
    cases r with
    | nil => contradiction
    | cons p' g' r =>
      obtain ⟨rfl,hg,ht⟩ := cons h
      exact one_result (g:=g) (u p) q a b _ _ _ hg (ih ht)

def traverse (sparse : Bool) (u : ℕ → ℕ) (gE : ℕ) (xs : List ℕ) : ℕ → Pl → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → Pl → ℕ → ℕ → ℕ)
    (fun t l => run u gE (cond sparse (thin 32 l t t) l))
    (fun x _ ih t l => Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE .nil)
      (fun p g rest _ q acc => one (mn (u p) x) g q acc (fn (Nat.succ t) fun j => ih j rest)) l) xs

lemma traverse_result (sparse : Bool) (u : ℕ → ℕ) (aE bE : ℕ) (he : bE ≤ cap)
    (h : aligned l r = true) (xs : List ℕ) (t q a b : ℕ) :
    Result q b (traverse sparse u (pair aE bE) xs t (join l r) q (pair a b))
      (traverse sparse u aE xs t l q a) (traverse sparse u bE xs t r q b) := by
  induction xs generalizing l r t q a b with
  | nil =>
    cases sparse with
    | false => exact run_result u aE bE he h q a b
    | true =>
      change Result q b (run u _ (thin 32 (join l r) t t) _ _) _ _
      rw [(thin_join h t t).1]
      exact run_result u aE bE he (thin_join h t t).2 q a b
  | cons x xs ih =>
    cases l with
    | nil => cases r with
      | cons => contradiction
      | nil => exact run_result u aE bE he h q a b
    | cons p g l =>
      cases r with
      | nil => contradiction
      | cons p' g' r =>
        obtain ⟨rfl,hg,ht⟩ := cons h
        exact one_result (g:=g) (mn (u p) x) q a b _ _ _ hg (ih ht (t+1))

def cost (sparse : Bool) (c : ℕ) (col : ℕ → List ℕ) (grid : Pl) (T : ℕ) :=
  traverse sparse (cheb ((T-1)*c) (c-1)) (lastG grid 0) (col T) 2 grid W 0

def high (f : ℕ → ℕ) (i : ℕ) := Nat.div (f i) base
def low (f : ℕ → ℕ) (i : ℕ) := Nat.mod (f i) base
def rounded (f : ℕ → ℕ) (i : ℕ) := (f i + W - 1) / W

theorem split (sparse : Bool) (c : ℕ) (col : ℕ → List ℕ) (h : aligned l r = true) :
    high (cost sparse c col (join l r)) = cost sparse c col l ∧
    low (cost sparse c col (join l r)) = cost sparse c col r := by
  have ha := last h 0 0 (Nat.zero_le _)
  have he (T : ℕ) : cost sparse c col (join l r) T =
      base * cost sparse c col l T + cost sparse c col r T ∧ cost sparse c col r T < base := by
    have e := traverse_result sparse (cheb ((T-1)*c) (c-1)) (lastG l 0) _ ha.2 h (col T) 2 W 0 0
    rw [← ha.1] at e
    exact ⟨e.1,e.2.trans_lt (by decide : 0 + W*cap < base)⟩
  constructor <;> funext T
  · change cost sparse c col (join l r) T / base = _
    rw [(he T).1, Nat.mul_add_div (by decide : 0 < base), Nat.div_eq_of_lt (he T).2, Nat.add_zero]
  · change cost sparse c col (join l r) T % base = _
    rw [(he T).1, Nat.mul_add_mod, Nat.mod_eq_of_lt (he T).2]

theorem dense (u : ℕ → ℕ) (gE : ℕ) (xs : List ℕ) (t : ℕ) (l : Pl) :
    traverse false u gE xs t l = runWide u gE xs l := by
  induction xs generalizing t l with
  | nil => rfl
  | cons x xs ih =>
    cases l with
    | nil => rfl
    | cons p g l =>
      change (fun q acc => one (mn (u p) x) g q acc (traverse false u gE xs (t+1) l)) = _
      rw [ih]
      rfl

theorem dense_eq (c : ℕ) (l : Pl) :
    rounded (cost false c (Pair.legacy c) l) = fun i => cdfM c l i [] := by
  funext i
  unfold rounded cost cdfM
  rw [dense]
  rfl

def columns (T : ℕ) (rows : List ℕ) :=
  List.rec (motive := fun _ => List ℕ) []
    (fun r _ ih => (Nat.land (Nat.shiftRight r (33*(T-1))) (2^33-1)) :: ih) rows

theorem columns_eq (T : ℕ) (rows : List ℕ) :
    columns T rows = rows.map (fun r => Pair.Triangle.entry r (T-1)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change ((r >>> (33*(T-1))) &&& (2^33-1)) :: columns T rs = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul, ih]
    rfl

def column (rs : List ℕ) (T : ℕ) := columns T rs.tail

theorem sparse_eq (c k : ℕ) (rs : List ℕ) (l : Pl) {T : ℕ} (ht : T ≤ k) :
    rounded (cost true (bins c) (column rs) l) T = upperCost c k rs l T := by
  unfold rounded cost column upperCost Pair.Triangle.extra
  rw [Nat.ble_eq_true_of_le ht, cond_true, columns_eq]
  rfl

theorem liftInterval {g : ℕ → ℕ} {a b k c : ℕ} {rs : List ℕ} {l : Pl}
    (h : b ≤ k+1) (checked : Interval (rounded (cost true (bins c) (column rs) l)) g a b) :
    Interval (upperCost c k rs l) g a b := by
  intro i hi hu
  rw [← sparse_eq _ _ _ _ (by omega : i ≤ k)]
  exact checked i hi hu

end Packed

namespace RangeCost
open Mart Finset

/-! A group records the smallest product, largest price, and total loss at
one fixed strike. When the line clears every price in the group by at
least that strike, pay the total once. Otherwise descend to the individual
fractional strikes. A failed comparison costs S, above every budget. -/
structure Group where
  low : ℕ
  high : ℕ
  total : ℕ
  fee : ℕ → ℕ → ℕ → ℕ

def limit (c : ℕ) := Nat.succ (clip c)

def single (c t p g : ℕ) : Group :=
  ⟨p, g, loss c ((t+1)/2) (limit c), fun h m u =>
    fn (Nat.add h (Nat.mul m p)) fun a =>
      cond (Nat.ble g a) (bill c ((t+1)/2) u (Nat.sub a g)) S⟩

def merge (c : ℕ) (l r : Group) : Group :=
  let p := mn l.low r.low
  let g := cond (Nat.ble l.high r.high) r.high l.high
  let w := Nat.add l.total r.total
  ⟨p, g, w, fun h m u =>
    cond (Nat.ble (Nat.add g (Nat.mul u (limit c))) (Nat.add h (Nat.mul m p)))
      (Nat.succ (Nat.div (Nat.mul u w) S)) (Nat.add (l.fee h m u) (r.fee h m u))⟩

def step (c t : ℕ) : Pl → Group × Pl
  | .nil => (single c t 0 0, .nil)
  | .cons p g l => (single c t p g, l)

def build (c d : ℕ) : ℕ → ℕ → Pl → Group × Pl :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Pl → Group × Pl) (fun _ => step c)
    (fun _ recu n t ps => cond (Nat.ble n 1) (step c t ps)
      (fn (Nat.div n 2) fun k =>
        let l := recu k t ps
        let r := fn (Nat.sub n k) fun j => fn (Nat.add t k) fun s => recu j s l.2
        (merge c l.1 r.1, r.2))) d

def test (c : ℕ) (x : Group) : Hull → Bool :=
  Hull.rec (motive := fun _ => Bool)
    (fun h m v => Nat.blt 0 m && Nat.blt v S && Nat.ble (x.fee h m (m*c)) v)
    (fun _ _ _ l r => l && r)

def check (b N : ℕ) (l : Pl) := test (bins b) (build (bins b) 12 N 0 (start l)).1

variable {c t j k N h m u : ℕ} {G : ℕ → ℝ} {x y : Group}

def Valid (c : ℕ) (G : ℕ → ℝ) (t j : ℕ) (x : Group) : Prop :=
  (∀ i ∈ Ico t j, (x.low : ℝ) ≤ prodAt (i+1) ∧ G (i+1) * S ≤ x.high) ∧
  (∑ i ∈ Ico t j, loss c ((i+1)/2) (limit c)) = x.total ∧
  ∀ h m u : ℕ, 0 < u → x.fee h m u < S →
    (u : ℝ) * ∑ i ∈ Ico t j, charge c (strike G h m u) i ≤ x.fee h m u

theorem single_ok (hc : 0 < c) {p g : ℕ} (hp : p = Ky Nat.mul (t+1))
    (hg : G (t+1) * S ≤ g) : Valid c G t (t+1) (single c t p g) := by
  have ep : (p : ℝ) = prodAt (t+1) := by rw [hp, Ky, prodAt]; exact Nat.cast_mul _ _
  simp only [Valid, single, fn_eq, Nat.Ico_succ_singleton, sum_singleton, mem_singleton,
    forall_eq]
  refine ⟨⟨ep.le, hg⟩, trivial, ?_⟩
  intro h m u hu hv
  change (bif Nat.ble g (h+m*p) then bill c ((t+1)/2) u (h+m*p-g) else S) < S at hv
  cases e : Nat.ble g (h+m*p) with
  | false => rw [e] at hv; exact False.elim (lt_irrefl _ hv)
  | true =>
    have hd : (↑(h + m*p - g : ℕ) : ℝ) ≤ u * strike G h m u (t+1) := by
      rw [strike, mul_div_cancel₀ _ (by positivity), Nat.cast_sub (Nat.le_of_ble_eq_true e),
        Nat.cast_add, Nat.cast_mul, ep]
      exact sub_le_sub_left hg _
    exact bill_ge hc hu _ hd

private theorem mean_le (hc : 0 < c) (n : ℕ) (f g : ℕ → ℝ)
    (h : ∀ i, f i ≤ g i) : binMean c n f ≤ binMean c n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [binMean, binMean]
    apply ih
    intro i
    have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
    have a := mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr hc')
    field_simp
    linarith only [a, h (i+1)]

private theorem far (hc : 0 < c) (hu : 0 < u) {p g w : ℕ}
    (points : ∀ i ∈ Ico t j, (p : ℝ) ≤ prodAt (i+1) ∧ G (i+1) * S ≤ g)
    (total : (∑ i ∈ Ico t j, loss c ((i+1)/2) (limit c)) = w)
    (gap : g + u * limit c ≤ h + m * p) :
    (u : ℝ) * ∑ i ∈ Ico t j, charge c (strike G h m u) i ≤ (↑(u*w/S+1 : ℕ) : ℝ) := by
  have sp := S_pos
  have agg : (∑ i ∈ Ico t j, charge c (strike G h m u) i) * S ≤ (w : ℝ) := by
    rw [← total, Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro i hi
    have a := points i hi
    have e : (limit c : ℝ) ≤ strike G h m u (i+1) := by
      rw [strike, le_div_iff₀ (by positivity)]
      have gap' : (g : ℝ) + u * (limit c : ℝ) ≤ h + m * (p : ℝ) := by exact_mod_cast gap
      linarith only [gap', a.2, mul_le_mul_of_nonneg_left a.1 (Nat.cast_nonneg (α:=ℝ) m)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ sp.le) (loss_ge hc _ _)
    exact mean_le hc _ _ _ fun k => max_le_max (sub_le_sub_left e _) le_rfl
  apply le_of_mul_le_mul_right _ sp
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left agg (Nat.cast_nonneg u)).trans ?_
  rw [mul_comm _ (S : ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ (u*w) (by decide : 0 < S)).le

theorem merge_ok (hc : 0 < c) (ht : t ≤ j) (hj : j ≤ k)
    (a : Valid c G t j x) (b : Valid c G j k y) :
    Valid c G t k (merge c x y) := by
  let p := mn x.low y.low
  let g := cond (Nat.ble x.high y.high) y.high x.high
  have hp : p ≤ x.low ∧ p ≤ y.low := by
    unfold p mn
    cases e : Nat.ble x.low y.low with
    | true => exact ⟨le_rfl, Nat.le_of_ble_eq_true e⟩
    | false =>
      have hn : ¬ x.low ≤ y.low := by intro hl; rw [Nat.ble_eq_true_of_le hl] at e; contradiction
      exact ⟨le_of_not_ge hn, le_rfl⟩
  have hg : x.high ≤ g ∧ y.high ≤ g := by
    unfold g
    cases e : Nat.ble x.high y.high with
    | true => exact ⟨Nat.le_of_ble_eq_true e, le_rfl⟩
    | false =>
      have hn : ¬ x.high ≤ y.high := by intro hl; rw [Nat.ble_eq_true_of_le hl] at e; contradiction
      exact ⟨le_rfl, le_of_not_ge hn⟩
  have pts : ∀ i ∈ Ico t k, (p : ℝ) ≤ prodAt (i+1) ∧ G (i+1) * S ≤ g := by
    intro i hi
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    by_cases h : i < j
    · have h' := a.1 i (mem_Ico.mpr ⟨lo,h⟩)
      exact ⟨(Nat.cast_le.mpr hp.1).trans h'.1, h'.2.trans (Nat.cast_le.mpr hg.1)⟩
    · have h' := b.1 i (mem_Ico.mpr ⟨le_of_not_gt h,up⟩)
      exact ⟨(Nat.cast_le.mpr hp.2).trans h'.1, h'.2.trans (Nat.cast_le.mpr hg.2)⟩
  have total : (∑ i ∈ Ico t k, loss c ((i+1)/2) (limit c)) = x.total + y.total := by
    rw [← sum_Ico_consecutive _ ht hj, a.2.1, b.2.1]
  refine ⟨pts,total,?_⟩
  intro h m u hu
  let fee := (bif Nat.ble (g+u*limit c) (h+m*p) then u*(x.total+y.total)/S+1
    else x.fee h m u + y.fee h m u)
  change fee < S → (u : ℝ) * ∑ i ∈ Ico t k, charge c (strike G h m u) i ≤ fee
  unfold fee
  cases e : Nat.ble (g+u*limit c) (h+m*p) with
  | true => exact fun _ => far hc hu pts total (Nat.le_of_ble_eq_true e)
  | false =>
    intro hs
    change x.fee h m u + y.fee h m u < S at hs
    have r := add_le_add (a.2.2 h m u hu (by omega)) (b.2.2 h m u hu (by omega))
    rw [← mul_add, sum_Ico_consecutive _ ht hj, ← Nat.cast_add] at r
    exact r

theorem step_ok (hc : 0 < c) {ps : Pl} (ht : t+1 ≤ N) (hg : Sq Nat.mul N G (t+1) ps) :
    Valid c G t (t+1) (step c t ps).1 ∧ Sq Nat.mul N G (t+1+1) (step c t ps).2 := by
  cases ps with
  | nil => change t+1 = N+1 at hg; omega
  | cons p g ps => exact ⟨single_ok hc hg.2.1 hg.2.2.1, hg.2.2.2⟩

theorem build_ok (hc : 0 < c) {ps : Pl} (d : ℕ) {n : ℕ} (hn : 0 < n)
    (hd : n ≤ 2^d) (ht : t+n ≤ N) (hg : Sq Nat.mul N G (t+1) ps) :
    Valid c G t (t+n) (build c d n t ps).1 ∧
      Sq Nat.mul N G (t+n+1) (build c d n t ps).2 := by
  induction d generalizing t n ps with
  | zero =>
    rw [pow_zero] at hd
    obtain rfl : n = 1 := by omega
    exact step_ok hc ht hg
  | succ d ih =>
    by_cases h : n = 1
    · subst n
      exact step_ok hc ht hg
    rw [pow_succ] at hd
    have e : Nat.ble n 1 = false := by
      cases e : Nat.ble n 1 with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true e; omega
    let l := build c d (n/2) t ps
    let r := build c d (n-n/2) (t+n/2) l.2
    have a := ih (n:=n/2) (by omega) (by omega) (by omega) hg
    have b := ih (n:=n-n/2) (by omega) (by omega) (by omega) a.2
    have z := merge_ok hc (Nat.le_add_right t (n/2))
      (Nat.le_add_right (t+n/2) (n-n/2)) a.1 b.1
    have eq : build c (d+1) n t ps = (merge c l.1 r.1, r.2) := by
      unfold build
      simp only [e, cond_false, fn_eq]
      rfl
    rw [eq]
    have pair : Valid c G t (t+n/2+(n-n/2)) (merge c l.1 r.1) ∧
        Sq Nat.mul N G (t+n/2+(n-n/2)+1) r.2 := ⟨z,b.2⟩
    rwa [show t+n/2+(n-n/2) = t+n by omega] at pair

theorem sound {b T : ℕ} {l : Pl} (v : Hull) (hn : 2 ≤ N) (hd : N ≤ 2^12)
    (hm : ∀ s < N, G s ≤ G (s+1)) (hg : Sq Nat.mul N G 2 l)
    (ht : 0 < T) (ok : check b N l v = true) :
    rhsM N b G T ≤ (v.atM b T : ℝ) / S := by
  induction v with
  | fork i a d ha hd' =>
    obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
    rw [Hull.atM]
    cases Nat.ble T i
    · exact hd' ri
    · exact ha le
  | ray h m v =>
    have hs : Sq Nat.mul N G 1 (start l) := by
      cases l with
      | nil => change 2 = N+1 at hg; omega
      | cons p g l => exact ⟨by omega,rfl,
          (mul_le_mul_of_nonneg_right (hm 1 hn) S_pos.le).trans hg.2.2.1,hg⟩
    let x := (build (bins b) 12 N 0 (start l)).1
    have a : Valid (bins b) G 0 N x := by
      simpa only [zero_add] using
        (build_ok (bins_pos b) (t:=0) 12 (by omega) hd (by omega) hs).1
    let u := m * bins b
    change (Nat.blt 0 m && Nat.blt v S && Nat.ble (x.fee h m u) v) = true at ok
    simp only [Bool.and_eq_true] at ok
    have hp : 0 < m := Nat.le_of_ble_eq_true ok.1.1
    have hu : 0 < u := Nat.mul_pos hp (bins_pos b)
    have eu : (u : ℝ) = (m : ℝ) * bins b := by unfold u; push_cast; rfl
    have hv := Nat.le_of_ble_eq_true ok.2
    have e := (a.2.2 h m u hu (hv.trans_lt (Nat.le_of_ble_eq_true ok.1.2))).trans
      (Nat.cast_le.mpr hv)
    rw [Nat.Ico_zero_eq_range] at e
    have sp := S_pos
    have up : (0 : ℝ) < u := by positivity
    have major : ∀ s, 0 < s → s ≤ N →
        G s - m / (S : ℝ) * prodAt s + m / (S : ℝ) * bins b * strike G h m u s ≤ h / (S : ℝ) := by
      intro s _ _
      rw [strike, div_mul_eq_mul_div, div_mul_eq_mul_div, ← eu]
      field_simp
      linarith
    refine (rhsM_mart (by omega) ht _ _ _ _ (by positivity) major).trans ?_
    rw [Hull.atM, affineM, Nat.cast_add, Nat.cast_mul, Nat.cast_pred ht, Nat.cast_add,
      div_mul_eq_mul_div, ← eu, div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right sp]
    linarith only [e]
end RangeCost

theorem Table.grouped (hl : Table z l A) (hr : Table z r B) (hz : 1 ≤ z)
    (hu : z * S ≤ zn) (hb : 0 < b) (hd : b ∣ MERKLE_RADIX)
    (hc : l.cap = C) (hc' : r.cap = C) (hp : 0 < C) {v : Hull} {w k h : ℕ} {rs : List ℕ}
    (cols : Pair.Triangle.Upper32 (bins b) k 0 h rs) (len : rs.length = 2*h)
    (hdp : 2*C ≤ 2^12)
    (hv : RangeCost.check b (2*C) (grid Nat.mul zn C A B) v = true)
    (hw : ∀ i, 1 ≤ i → i ≤ k → upperCost b k rs (grid Nat.mul zn C A B) i ≤ early w i) :
    Table z (.join b n l r) (row (curveM b k (early w) v) n) := by
  have ha : C < A.length := hc ▸ hl.len
  have hd' : C < B.length := hc' ▸ hr.len
  have hm := cost_mono hz hl.tab.1 hr.tab.1 ha hd'
  have hg := grid_ok Nat.mul (zero_le_one.trans hz) hu hp ha hd'
  refine hl.fromBounds hr hz hb hd hc hc' (of_bound hl.tab hr.tab ?_)
  intro T ht _
  unfold curveM
  cases e : Nat.ble T k
  · exact RangeCost.sound v (by omega) hdp hm hg ht hv
  · exact (upperCost_ok (by omega) hm hg ht (cols.extra_ok len ht)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hw _ ht (Nat.le_of_ble_eq_true e))) S_pos.le)

namespace Packed

/-- Start the CDF scan later when small lengths cannot usefully reduce
the survival bound. The price at the end of the grid is unchanged. -/
def dropGrid (n : ℕ) : Pl → Pl :=
  Nat.rec (motive := fun _ => Pl → Pl) id
    (fun _ f => Pl.rec (motive := fun _ => Pl) .nil (fun _ _ l _ => f l)) n

/-- Within the checked rows the column itself bounds survival. Reserve
the moment calculations for the sampled tail. -/
def scan (u : ℕ → ℕ) (gE t : ℕ) (xs : List ℕ) : Pl → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => Pl → ℕ → ℕ → ℕ)
    (fun l => run u gE (thin 32 l t t))
    (fun x _ ih => Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE .nil)
      (fun _ g rest _ q acc => one x g q acc (ih rest))) xs

/-- Each 9-bit skip count covers twelve consecutive demands. A larger
count can weaken the check, but soundness holds for any choice. At
demand one keep the joint column and moment test from the first row. -/
def price (c : ℕ) (rs : List ℕ) (skip : ℕ → ℕ) (l : Pl) (T : ℕ) :=
  bif Nat.beq T 1 then cost true c (column rs) l T else
    fn (min (skip T) rs.tail.length) fun k =>
      scan (cheb ((T-1)*c) (c-1)) (lastG l 0) (rs.tail.length+2)
        (columns T (rs.tail.drop k)) (dropGrid k l) W 0


variable {l r : Pl}

theorem drop_join (h : aligned l r = true) (k : ℕ) :
    dropGrid k (join l r) = join (dropGrid k l) (dropGrid k r) ∧
    aligned (dropGrid k l) (dropGrid k r) = true := by
  induction k generalizing l r with
  | zero => exact ⟨rfl,h⟩
  | succ k ih =>
    cases l with
    | nil => cases r with
      | nil => exact ⟨rfl,rfl⟩
      | cons => contradiction
    | cons p g l => cases r with
      | nil => contradiction
      | cons p' g' r => exact ih (cons h).2.2

lemma scan_result (u : ℕ → ℕ) (aE bE : ℕ) (he : bE ≤ cap)
    (h : aligned l r = true) (xs : List ℕ) (t q a b : ℕ) :
    Result q b (scan u (pair aE bE) t xs (join l r) q (pair a b))
      (scan u aE t xs l q a) (scan u bE t xs r q b) := by
  induction xs generalizing l r q a b with
  | nil =>
    change Result q b (run u _ (thin 32 (join l r) t t) _ _) _ _
    rw [(thin_join h t t).1]
    exact run_result u aE bE he (thin_join h t t).2 q a b
  | cons x xs ih =>
    cases l with
    | nil => cases r with
      | cons => contradiction
      | nil => exact run_result u aE bE he h q a b
    | cons p g l =>
      cases r with
      | nil => contradiction
      | cons p' g' r =>
        obtain ⟨_,hg,ht⟩ := cons h
        exact one_result (g:=g) x q a b _ _ _ hg (ih ht)

theorem split_price (c : ℕ) (rs : List ℕ) (skip : ℕ → ℕ) (h : aligned l r = true) :
    high (price c rs skip (join l r)) = price c rs skip l ∧
    low (price c rs skip (join l r)) = price c rs skip r := by
  have ha := last h 0 0 (Nat.zero_le _)
  have endEq : lastG (join l r) 0 = pair (lastG l 0) (lastG r 0) := ha.1
  have he (T : ℕ) : price c rs skip (join l r) T =
      base * price c rs skip l T + price c rs skip r T ∧ price c rs skip r T < base := by
    have result : Result W 0 (price c rs skip (join l r) T)
        (price c rs skip l T) (price c rs skip r T) := by
      unfold price
      cases Nat.beq T 1
      · simp only [cond_false,fn_eq,endEq,(drop_join h _).1]
        exact scan_result _ _ _ ha.2 (drop_join h _).2 _ _ W 0 0
      · simp only [cond_true,cost,endEq]
        exact traverse_result true _ _ _ ha.2 h _ 2 W 0 0
    exact ⟨result.1,result.2.trans_lt (by decide : 0 + W*cap < base)⟩
  constructor <;> funext T
  · change price c rs skip (join l r) T / base = _
    rw [(he T).1, Nat.mul_add_div (by decide : 0 < base), Nat.div_eq_of_lt (he T).2, Nat.add_zero]
  · change price c rs skip (join l r) T % base = _
    rw [(he T).1, Nat.mul_add_mod, Nat.mod_eq_of_lt (he T).2]

end Packed

namespace Packed

lemma scan_ok {E b T gE : ℕ} {G : ℕ → ℝ} {u : ℕ → ℕ}
    (hG : ∀ s < E, G s ≤ G (s+1))
    (hu : ∀ s ≤ E, prM b T s ≤ u (Ky Nat.mul s) / W)
    (he : G E * S ≤ gE) :
    ∀ (xs : List ℕ) (l : Pl) (t s q acc : ℕ), Column (bins b) T t xs →
    2 ≤ t → Sq Nat.mul E G t l → s < t → s ≤ E → prM b T s ≤ q / W →
    Inv E G (prM b T) (scan u gE (xs.length+t) xs l q acc) s q acc
  | [], l, t, s, q, acc, hx, ht, hl, hst, hs, hq => by
    rw [List.length_nil,zero_add]
    exact spaced_ok hG hu he [] l t s q acc hx ht hl hst hs hq
  | _::_, .nil, _, s, q, acc, _, _, _, _, hs, hq =>
    run_ok hG (prM_anti b T) hu he Kmul_le .nil _ s q acc trivial le_rfl hs hq
  | x::xs, .cons p g l, t, s, q, acc, hx, ht, ⟨a,_,e,hl⟩, hst, _, hq => by
    have hv : prM b T t ≤ (x : ℝ) / W := by
      simpa only [W, prM, Nat.cast_ofNat, show (2:ℝ)^32 = 4294967296 by norm_num] using hx.head
    rw [List.length_cons,show xs.length+1+t = xs.length+(t+1) by omega]
    exact one_ok hG (prM_anti b T) hst.le a hq hv e fun s' q' acc' _h hq' =>
      scan_ok hG hu he xs l (t+1) s' q' acc' hx.tail (by omega) hl (by omega) (by omega) hq'

lemma drop_ok {E b T gE : ℕ} {G : ℕ → ℝ} {u : ℕ → ℕ}
    (hG : ∀ s < E, G s ≤ G (s+1))
    (hu : ∀ s ≤ E, prM b T s ≤ u (Ky Nat.mul s) / W)
    (he : G E * S ≤ gE) (k : ℕ) (xs : List ℕ) (l : Pl) (t : ℕ)
    (hx : Column (bins b) T t xs) (ht : 2 ≤ t) (hl : Sq Nat.mul E G t l)
    (hk : k ≤ xs.length) :
    Inv E G (prM b T) (scan u gE (xs.length+t) (xs.drop k) (dropGrid k l) W 0) 0 W 0 := by
  have hq : prM b T 0 ≤ (W:ℝ) / W := by rw [div_self W_pos.ne']; exact prM_le _ _ _
  induction k generalizing t xs l with
  | zero => exact scan_ok hG hu he xs l t 0 W 0 hx ht hl (by omega) (Nat.zero_le _) hq
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      cases l with
      | nil =>
        rw [show dropGrid (k+1) .nil = .nil by rfl]
        cases (x::xs).drop (k+1) <;>
          exact run_ok hG (prM_anti b T) hu he Kmul_le .nil _ 0 W 0 trivial le_rfl (Nat.zero_le _) hq
      | cons p g l =>
        rw [List.length_cons,show xs.length+1+t = xs.length+(t+1) by omega]
        exact ih xs l (t+1) hx.tail (by omega) hl.2.2.2 (Nat.le_of_succ_le_succ hk)

theorem price_ok {E T K : ℕ} {G : ℕ → ℝ} {l : Pl} {rs : List ℕ}
    (hn : 2 ≤ E) (hm : ∀ s < E, G s ≤ G (s+1))
    (hg : Sq Nat.mul E G 2 l) (ht : 0 < T) (hk : T ≤ K)
    (hx : Column (bins b) T 2 (Pair.Triangle.extra K T rs)) (skip : ℕ → ℕ) :
    rhsM E b G T ≤ (rounded (price (bins b) rs skip l) T : ℝ) / S := by
  cases e : Nat.beq T 1
  · have eq : columns T rs.tail = Pair.Triangle.extra K T rs := by
      rw [Pair.Triangle.extra, Nat.ble_eq_true_of_le hk, cond_true, columns_eq]
    rw [← eq] at hx
    have h := drop_ok hm (fun s _ => cheb_mod b T s ht)
      (lastG_ok 0 hg (Or.inr hn)) (min (skip T) rs.tail.length) _ l 2 hx le_rfl hg
      (by rw [columns_eq,List.length_map]; exact min_le_right _ _)
    have ed (k : ℕ) : (columns T rs.tail).drop k = columns T (rs.tail.drop k) := by
      rw [columns_eq, columns_eq, List.map_drop]
    rw [ed, show (columns T rs.tail).length = rs.tail.length by rw [columns_eq,List.length_map]] at h
    simp only [rounded, price, e, cond_false, fn_eq]
    exact rhsM_of_inv h (round_up _)
  · have eq : price (bins b) rs skip l T = cost true (bins b) (column rs) l T := by
      simp only [price,e,cond_true]
    rw [rounded,eq,← rounded, sparse_eq _ _ _ _ hk]
    exact upperCost_ok hn hm hg ht hx

end Packed

theorem Table.trimmed (hl : Table z l A) (hr : Table z r B) (hz : 1 ≤ z)
    (hu : z * S ≤ zn) (hb : 0 < b) (hd : b ∣ MERKLE_RADIX)
    (hc : l.cap = C) (hc' : r.cap = C) (hp : 0 < C) {v : Hull} {w k h : ℕ} {rs : List ℕ}
    (cols : Pair.Triangle.Upper32 (bins b) k 0 h rs) (len : rs.length = 2*h)
    (hdp : 2*C ≤ 2^12)
    (hv : RangeCost.check b (2*C) (grid Nat.mul zn C A B) v = true)
    (skip : ℕ → ℕ)
    (hw : ∀ i, 1 ≤ i → i ≤ k → Packed.rounded (Packed.price (bins b) rs skip (grid Nat.mul zn C A B)) i ≤ early w i) :
    Table z (.join b n l r) (row (curveM b k (early w) v) n) := by
  have ha : C < A.length := hc ▸ hl.len
  have hd' : C < B.length := hc' ▸ hr.len
  have hm := cost_mono hz hl.tab.1 hr.tab.1 ha hd'
  have hg := grid_ok Nat.mul (zero_le_one.trans hz) hu hp ha hd'
  refine hl.fromBounds hr hz hb hd hc hc' (of_bound hl.tab hr.tab ?_)
  intro T ht _
  unfold curveM
  cases e : Nat.ble T k
  · exact RangeCost.sound v (by omega) hdp hm hg ht hv
  · exact (Packed.price_ok (by omega) hm hg ht (Nat.le_of_ble_eq_true e) (cols.extra_ok len ht) skip).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hw _ ht (Nat.le_of_ble_eq_true e))) S_pos.le)

def signWord := 0x2330750023137f0022f6960022d9b50022bcd700229ff300228303002265fe002248dc00222b9400220e1e0021f06f0021d2840021b454002195de0021771b0021580b002138b00021190a0020f91d0020d8f20020b88b002097f3002077310020564d0020354c00201435001ff30b001fd1d0001fb085001f8f26001f6db0001f4c1b001f2a5e001f0872001ee64b001ec3e0001ea127001e7e1a001e5ab2001e36ed001e12c8001dee47001dc96d001da43f001d7ec5001d5904001d3303001d0cc4001ce648001cbf8b001c9883001c7124001c495a001c2110001bf82d001bce95001ba431001b78eb001b4cb0001b1f78001af142001ac214001a9200001a611d001a2f860019fd580019caad0019979a001964290019305a0018fc230018c76f0018922500185c2a001825650017edca0017b55600177c190017422f001707bd0016ccf1001691f2001656e300161bd50015e0c70015a5a600156a5200152ea20014f2690014b580001477c80014392a0013f9940013b8f000137726001334110012ef850012a94e00126137001217050011ca7100117b1a001128770010d1d90010767d001015b1000faeed000f41e2000ece5f000e5448000dd395000d4c7f000cbf3a000c2b9f000b900d000ae95f000a2f5f000954e80008317b00067a66
def sign3 := row (early signWord) 121

private def sign3Grid := grid Nat.mul 18446798701602677395 140 (deep 18446798701602677395) (deep 18446798701602677395)
def keyWord := 0x14e2b16014d1770014c0445014af1680149dea80148cbb00147b8490146a41a01458eda0144783101435fcf0142455a014128a401400963013ee781013dc2c4013c9b32013b70d3013a43ad013913ec0137e1d50136ad860135776c01343fbf013306c80131ccc7013091f1012f566c012e1a4b012cdd8c012ba014012a61bc012922400127e15301269e9b012559ba012412520122c80e01217aa2012029dd011ed59b011d7dd6011c229f011ac41a0119627e0117fe0a011696fd01152d8a0113c1d1011253d20110e368010f703d010df9d1010c7f75010b005501097b850107f00c01065cf90104c17b01031cf401016f0500ffb7a300fdf71a00fc2e0100fa5d3800f885c700f6a8bc00f4c71300f2e18b00f0f88a00ef0c1200ed1bbd00eb26cd00e92c4900e72b3100e522a700e3122700e0f9a900ded9b100dcb34a00da87e400d8592100d6288a00d3f75800d1c63000cf950c00cd634000cb2f9200c8f87500c6bc4e00c479a600c22f5700bfdc8100bd807300bb1a7100b8a98500b62c5b00b3a14700b1066800ae59bc00ab991a00a8c1df00a5d07000a2bfbb009f8946009c25d700988ecb0094bf230090b3ee008c6b5f0087e46e00831ed8007e1cae0078dfef00736722006da2e400677555006090a20058782c004dabf3003d67f9
def key3 := row (early keyWord) 121

private def key3Grid := grid Nat.mul 18447261662779191468 140 (deep 18447261662779191468) (deep 18447261662779191468)
private def firstBatchD0 := Packed.cost false 32 (Pair.legacy 32) sign3Grid
private def firstBatchG1 := Packed.join sign3Grid key3Grid
private def firstBatchD1 := Packed.cost false 32 (Pair.legacy 32) firstBatchG1

private theorem firstBatchAt1 :
    Packed.aligned sign3Grid key3Grid = true ∧
    segment (Packed.rounded (Packed.high firstBatchD1)) (early signWord) 65 1 = true ∧
    segment (Packed.rounded (Packed.low firstBatchD1)) (early keyWord) 65 1 = true := by decide +kernel

private theorem firstBatchAt66 :
    segment (Packed.rounded (Packed.high firstBatchD1)) (early signWord) 56 66 = true ∧
    segment (Packed.rounded (Packed.low firstBatchD1)) (early keyWord) 56 66 = true := by decide +kernel
private theorem firstBatchSplit1 :
    Packed.high firstBatchD1 = firstBatchD0 ∧
    Packed.low firstBatchD1 = Packed.cost false 32 (Pair.legacy 32) key3Grid :=
  Packed.split _ _ _ (l:=sign3Grid) (r:=key3Grid) (firstBatchAt1.1)

private theorem sign3Prefix : Interval (firstPrice 18446798701602677395) (early signWord) 1 122 := by
  have h : Interval (Packed.rounded (Packed.high firstBatchD1)) (early signWord) 1 122 :=
    (Interval.link (Interval.check (a:=1) (b:=66) firstBatchAt1.2.1)
      (Interval.check (a:=66) (b:=122) firstBatchAt66.1))
  simp only [firstBatchSplit1.1, firstBatchD0, Packed.dense_eq] at h
  exact h

private theorem key3Prefix : Interval (firstPrice 18447261662779191468) (early keyWord) 1 122 := by
  have h : Interval (Packed.rounded (Packed.low firstBatchD1)) (early keyWord) 1 122 :=
    (Interval.link (Interval.check (a:=1) (b:=66) firstBatchAt1.2.2)
      (Interval.check (a:=66) (b:=122) firstBatchAt66.2))
  simp only [firstBatchSplit1.2, Packed.dense_eq] at h
  exact h

theorem sign3_ok : Table (zR 3744996) t3 sign3 := by
  refine firstPrice_ok (zR_one _) zS_rate.1 ?_
  exact fun i hi hu => sign3Prefix i hi (Nat.lt_succ_of_le hu)

theorem key3_ok : Table (zR 395263) t3 key3 := by
  refine firstPrice_ok (zR_one _) zK_rate.1 ?_
  exact fun i hi hu => key3Prefix i hi (Nat.lt_succ_of_le hu)

/-! Joint prefix checks at modulus 16. -/

def sign4Grid := grid Nat.mul 18446798701602677395 121 sign3 sign3
def sign4Head := early 0x39b8a20039879400395634003924800038f2740038c01100388d4f00385a2c003826a90037f2bf0037be6e003789ad0037547f00371edd0036e8c40036b22f00367b1b0036438500360b660035d2bd0035998200355fb30035254a0034ea420034ae96003472410034353c0033f7830033b90d003379d6003339d50032f9050032b75c003274d4003231620031ecff0031a79f00316139003119c00030d12a0030876700303c6d002ff029002fa28d002f5385002f0302002eb0ea002e5d2b002e07a8002db04a002d56ee002cfb7a002c9dc1002c3da2002bdae7002b7566002b0cda002aa10b002a31a20029be58002946b90028ca6a002848d00027c1770027339000269e820026013400255ad90024a9e30023ed48002322920022485400215a9e00205711001f35b0001df3a2001c7ab6001ac18a0018703e0014f60c
def sign4Word := 0xe341b93d8ff03fd54294680006553ad190d812a0a000dade1d146f88407f7b45f3e0064ec520b6f4ed609f00cfa62eed3820412b79e403c00648683be8090f209c00dd802c54de3041d943290e800641affed153de609a00de6feb286bf84288dbdc26c0063b36777b88aca09700e1a75be7ee60433a48d11c800634bd2122d401409500e1db13b8615043ed8ee89f80062e5cc617f57c409200f1f1e642976044a2b31061400627c36602e68cc09000eade98bfe4f84559ba4337a0062190d3d05020208e01028d289fa1b04612a9894040061aec32d260bfa08b0104d274496c6046cd85f803a00614a60c267cace089010ce0769901e8478a54b29900060e4e417571912087010f69574dc38848491ae9caa00608177cd4355ac085011e732ad10f784909dddc3a200601b33c33817d0083014bb67efd0a7849cca2d6858005fae02fbaef674081013964ac94b7b84a916f336c4005f511023ac1c2007f014c17f6db8ac04b58485bf58005eeb4ffceb2a4c07d01412c452f11b04c2133c7958005e8d9384cfa3a207b013b4b780d8ea04cec36fc548005e2f67c8180a6207901368949af24b84db9578ef58005dd147de485374077012f000f2d40904e889b231d8005d747d876073f80750128ec51c0fa084f5a076b7b4005d1831274d67d00730126cb4659e458502da229ef4005cbb55dd3957440710120a10fc406205103712fb48005c601f637ffb90070011aae7ec1c10051db7a5d892005c05c15aac2f3e06d011c662e3a91e052b5c3a3d80005ba9c577a41c9806c01168202e62e1853925302e26005b5096bf2c2c6a06a011a8412bbb6a854712e8aea2005af5b1901c6e8206801142ca17da74055525c5c5ca005a9dea20f4e200066010e3c258414285635e2a7fda005a47034bd33b6e0640112a355d64938571bc7af1300059ee209174e4e406201138561f2e5f0580411c390a005996da0e5e028e06000ff12796dd09058eec74844e005945e076bf28aa05e0112421df7e05059dbeeb105a0058eb8df459bf8a05d010565878b6dc85acb8e82ddc00589a27f319062205b01153d64621df05bbdad543ac005842886ef93950059011055fce2bb185cb251cd1b60057f0b1ea5e2fc40570118475f50aaf05da982a73e600579c97d91b236a056011656b34d2a885ea346ae51c00574b9ece88cfa00540120f7acde70a05f9fa4c022a0056f842127af4fe0520123e6e4870e98609ea3cccdc0056a7b2db0bfca0051
def sign4Hull : Hull := (.fork 115 (.fork 96 (rays sign4Word 4 0 10) (rays sign4Word 4 10 10)) (.fork 135 (rays sign4Word 4 20 10) (rays sign4Word 4 30 11)))
def sign4 := row (curveM 16 80 sign4Head sign4Hull) 160
private theorem sign4Valid : sign4Hull.validM 16 sign4Grid = true := by decide +kernel

def key4Grid := grid Nat.mul 18447261662779191468 121 key3 key3
def key4Head := early 0x224f0b802231c7902214526021f6abc021d8d09021bac1f0219c7ac0217dfa00215f3f90214048702121141021019d4020e1e54020c1e8c020a1a4f02081184020603f80203f1930201da1e01ffbd8101fd9b7f01fb73fd01f946bc01f7139b01f4da5b01f29ad501f054c401ee080001ebb43c01e9594b01e6f6d901e48cb401e21a7f01df9ffe01dd1ccb01da90a501d7fb1601d55bce01d2b24c01cffe3701cd3ef301ca741c01c79cff01c4b92401c1c7be01bec83e01bbb9b601b89b7601b56c6801b22bbb01aed81901ab708501a7f36401a45f7301a0b2b1019ceb880199076d019504580190defb018c94bb0188214b01838141017eaeec0179a5eb01745e9c016ed3460168f97c0162c9b3015c350c015531b8014da84b01458b48013cb53d01330faa01284eb0011c5740010e569e00fdf3c900e7ec2100c6e1d0
def key4Word := 0x8405f63f254a2644966060e403c18f786169e68a0a0086280f51266fa6aaa29c0c9203bd985c00deb63609e07f654f5d88272711bef8576003b9cc5a3c4941d009c07fcfa2bdc20aa779ee4aeda003b5eaebd8f72c2e0990823bcb70f56327e333710ac603b2077078ae6c1209608cc5148dab5d284d914f8d8e03ae0905dc1c98920940851be51646e528b90ad30c5e03aa59a8ab60afa009209769ea2db6b82925a2efe9d603a648ae86adb35008f08fcd261d60f0a9935ca2699c03a2a38eaaa0983e08d09d0b99fab0f72a023aeec562039eb0da8ca5c63e08b0925b59005cde2a7240e1421c039b238e8c52f19a0880a94c366e3f862ae3718e4578039712bcf56a0da20870a585dcf6de7c2b55d0126b8803937336dd44bd160840b4ac7d2bd9b5abc95f929ca8038f8adefe8633700830c3e6a9ac57412c3e233c23a0038ba867818ce7ee0800bbd265f68ebb2cb41e44c400038825726acbffd007f0c5053d8105a3ad2b53ead0b6038464e5d884be8c07c0be47037d62202da3c77542e40380e6ec50fd512407b0bbb2626a9a922e1d7c33d0ec037d5fa2dab72dc40790b848de029993ae98757f05c40379e379f7f91e540760b608121ddd442f14b6b858800376658cb0489bd40750af61d6e021d1af92434a4418037300ea7a3cef0e0730b1b1b2bba8f0b0111ea85f7a036f7f01c4231d660710ac5ded2711efb0914c4f75ce036c1fa6ff0f1bd606f0a4d223326248b112cfc59f0a0368d342c64fd76606d0a72ddb0fbd503195ac9a58b403656333977623d406b0a22f87ad10c8b219e6669ef6036216bbb44051c60690a2ddafb44c37329f80cd05f4035ebc76e60ef7a406709e9603bb79e133267f79d35a035b7bc0a00fbe300650a017a87105d733aee623183a035829c2bee53a5c06309f1b4807ecc6b438b888cb260354ec21cfb3f08c0610a8af28f7710e34c3fa74e29a03518a0e2762355c06009cbf8b14a9853550afbb6fa2034e8570a2f77ea805e09bd89595a4ad35dedc3ab8cc034b5e2dcfe67a3005c0a22028c9b0d0366e83db556403481f54c1174ea405a09a1682a13830b6ffaa9048f4034523ba0c524e3a0580a2ac174ec029b79254571f0c0341ec5a00b2212005709deed8a203b0b82685380760033ef14149ff15ca0550aa8fce5a76b538bc4145f220033bb994bfb8b2b60530b3f8ba459055b9538c9eaca6033894923cc7796c052
def key4Hull : Hull := (.fork 117 (.fork 97 (rays key4Word 4 0 10) (rays key4Word 4 10 10)) (.fork 136 (rays key4Word 4 20 10) (rays key4Word 4 30 10)))
def key4 := row (curveM 16 80 key4Head key4Hull) 160
private theorem key4Valid : key4Hull.validM 16 key4Grid = true := by decide +kernel

def sign10Grid := grid Nat.mul 18446798701602677395 121 sign3 (short 18446798701602677395)
def sign10Head := early 0x284c1b002824290027fc3e0027d4620027ac94002784d500275d1b0027355d00270d950026e5b20026bda90026956500266cdb002643fb00261ab60025f1000025c6cf00259c1d002570e60025452c002518f00024ec3b0024bf130024918300246391002435440024069c0023d7990023a8320023785d0023480b002317290022e5a40022b3680022806300224c88002217cd0021e2300021abb30021745e00213c36002103440020c98300208eed00205367002016d2001fd8fa001f99a9001f589d001f15a1001ed081001e8926001e3f88001df3c0001da5e5001d5616001d044e001cb074001c5a30001c012b001ba4ea001b452b001ae1b3001a7a9a001a0fd20019a15f00192eae0018b722001839690017b499001726f700168f940015ebab0015397d001473570013964a001290af00115a48000fb947000d55dd
def sign10Word := 0xb784d0cabf5031c5d5c1faa004609ec3b71c4360a000c100df3f6458324a8ffc0000045b57616d07db209f00db081590bc0032d0ac26a0200455d0b7be0a2b809d00d2aeeb43c91033582df1b1e00450d6987c58cbc09b00b9b06181034033e11916e120044c263047b90c409800b13363dcab18346b7159c8e004474bac7dd25b809400aced63e1dce834f73a880dc0044267254eaf64c09200c663522ec1e03584787978a0043d1461a76237808f00e4bd90986b7036132f1012000437b36bf65663408d00e2cfcc46a31036a362383ce00432d1f0a89b20808c00c290ea86de00373515e8d2e0042e87304558f1608700b614490349a037c84e233fc00429fc4faf3775e08400bf2c8b4165f8385d0ef39dc0042529ecd6c168a08100d83ef8698c9038f35c70d22004202531b2faf1007f0103d6a24276a83a24ae03f64004161a2b81874a207e00fe59c14ff3c83abfba7eab8004117c01abe060007d00f5d155f29e303b5c646ffd60040cf25b91096f607b00e5526e27aba83bfab0267d6004088806eddf6f607900d9540b02f2d83c9aa1fc3960040411ec13acff607800cf5aa1f2b9f03d3c3e56da0003ff8feb9c8a08e07700da0c85901d203ddf89a7c1a003fab98a2f5ab1407600ea39c941da083e84886c2bc003f5c838b8d599607500eb673703b9103f2b3f2d4c4003f10f8bc0a9f9607400f009e6dbc0483fd3b2806fc003ec4a47a5e899607300ded173639c484129e16f2ea003e33e37117b51607000e8d5f914537841d7a67301e003de643d241cca606f00e7c32e10de9842873ad98a0003d9b379446a05c06e00f025b50d3df84338a37678e003d4fe22f65421406a01027e8aab2e1843ebe52a5f8003d03468b597d8e0670123304c011ba844a104e2d08003cb304bdf110ea066011b7eb6e722604558079a82c003c6d5134faad8a06500f8f1274515184610f259742003c2e3af841170806400e089f411952846cbca350d6003bedec9220fb9a061010b886817ac384788945045a003b9de0e0d543d605e011195c9936838484755dbc66003b5742ec90ed0005d010c8873f8049049081416108003b148911a303ac05b010bb09c618ee849cad44ba0c003ad11d4717f384059010dc5cf829c984a8f9bd7152003a8cfdb270c9c8058011cec7e9af0184b56702152c003a45ebd30d08000570114790a789bd04c1f56a1aba003a05a27aadec02055010c193fd5b3d04cea54de0580039c6a3544ea52205301172f37215ad84db7706b0040039839cc378e5c8051
def sign10Hull : Hull := (.fork 117 (.fork 97 (rays sign10Word 4 0 10) (rays sign10Word 4 10 11)) (.fork 132 (rays sign10Word 4 21 10) (rays sign10Word 4 31 11)))
def sign10 := row (curveM 16 80 sign10Head sign10Hull) 160
private theorem sign10Valid : sign10Hull.validM 16 sign10Grid = true := by decide +kernel

def key10Grid := grid Nat.mul 18447261662779191468 121 key3 (short 18447261662779191468)
def key10Head := early 0x17ecd90017d511c017bd4f3017a59550178de3b017763b50175e95e01746eef0172f41501717843016ffb03016e7b97016cf996016b74620169eb6c01685e490166cc930165361501639aa50161fa5301605534015eab96015cfdb8015b4bfa0159969a0157ddd8015621bb0154623901529f050150d7c2014f0bd0014d3a92014b633d0149852701479f940145b2170143bc460141be17013fb791013da907013b92ac013974cd01374f47013521d50132eb840130ab1f012e5ebf012c04620129999801271c5f01248acc0121e40f011f27d8011c570a0119728501167b7e011371bb01105446010d1ff40109d16d010664390102d5d600ff241e00fb4ff300f758ce00f33ed100eefc9900ea8c4800e5e15200e0f31500dbb11e00d6128c00cffd1800c9603900c205cd00b9d20200b01d4900a4998b0095223d007e76b3
def key10Word := 0x6c362d39e5ef9dd08ae11e5e02975cc355f18e580a007f903bc157e71e200c5376b00294014952e5bbde09e086041bd5bb061e7061c9aa980290da862af2e84a09c07794d7a8f5a31ec18d7919b6028e0b12b50e1cb809a06d61451c51fc9f13919d0750028b32f606bb614e097066b7e3e8cf079f667076aa10028858aa28d1254e09306e50c4ee472f9fba2c4d3bd6028547c82e994fde09107f24dd377947a00ec76e09cc0282177770161c5a08e08b4f85b3c8cd2064442c8492027ef953f6f2170e08d07cb0bc1c589fa0baa4e250a0027c4f61b415722a08a0728397de690e2111ebef56ce02799f9e83869ec60860659b62fd65e1216a1bb9d50c027705ea627282b20830730d13e82dd6a1c336ae6f4602740c40414a0d3c08009eeb0731013d22d42328ae3e026affd47f86874807e0979e5b9c0634233103867010026852b886dfc22c07c08ce3f7ef42f2238edb8fd6920265b49de3bfc9e407a084b7571a260c23edadd9562402630f884eecdb5c07807e415725ba4fa44d7cfe4460026063652b37b6ec07707ca4971d197824ae4ba0ea6c025da1de04225a720760884c413aae8b25101c6a9788025aa981046ab2ca07509389eafd384fa5d6cf3bd2fe0254e185ff92d5a807409258a0f4f8bf263bb6b9c7dc02521f8188dd8c6607108bb422f9f33ea6a1ab4bb748024f74c456465f2a070093d2b9fc7b8aa770c6e929a80249bba492aefed806f08e9e636c755527d9f3a6421802470c65e3a8010c06c08db3965b4fe9a84438daa81e02445e4b7cec17020680a960d5d2148228af9972448a0241415a97af25720670aab128274b2e291c1860ca98023e8f6b37e3deea06509ea5738f3e7aa989b8a1ccb6023c159c9af4b1ec06408dca97cbb44fa9f87d38d1840239af9e930d695606308cad9da4010caa686931690a0237203b4c22d01205f0a5a959a35172aad97f9f42240234276effabe12e05e0a12ef2f65a4c2b4bc39e402a0231ae825d40d3f205c09f9141cda7492bbf385290d6022f2efdee79fb3a05a09ffb752dc9a52c33e0e8c25a022ca8d01e8bb6120590a2c4e9fa5e00aca9c095d9b6022a1be729c8527a0580a691860ec3822d20da97695002278f3b10a485de0560a3a563eee6c1ad993233a7c0022529c4752a3cee05409928c11a6f6dae12cab986d60222ee79748d7764051
def key10Hull : Hull := (.fork 116 (.fork 95 (rays key10Word 4 0 9) (rays key10Word 4 9 10)) (.fork 134 (rays key10Word 4 19 10) (rays key10Word 4 29 10)))
def key10 := row (curveM 16 80 key10Head key10Hull) 160
private theorem key10Valid : key10Hull.validM 16 key10Grid = true := by decide +kernel

def sign13Grid := grid Nat.mul 18446798701602677395 121 (short 18446798701602677395) (short 18446798701602677395)
def sign13Head := early 0x16cd8a0016ae3200168f210016706f001652260016344f001616e70015f9e60015dd400015c0e20015a4b7001588a100156c8800155051001533df0015171b0014f9ef0014dc4d0014be2c00149f8900148068001460d7001440e5001420a8001400350013dfa10013bef900139e4900137d8e00135cc300133bd600131aaf0012f9300012d73b0012b4b00012917800126d81001248c4001223490011fd210011d6630011af2d0011879100115f9a0011373a00110e520010e4a40010b9df00108da300105f9100102f50000ffcb3000fc7ae000f9073000f5753000f1cbb000ee0fb000ea43d000e6658000e26f4000de58c000da1cf000d5ba4000d137c000cc9f3000c7fcd000c3540000bea21000b9d7b000b4e77000afbec000aa560000a494c0009e698000979ec000900c500086e190007b9800006c2560005652a
def sign13Word := 0x95cf57d84b1823dfa9f438a00267f983c0ecc620a000a0de71358fa0243f53b96ea002641abc270053c09f00a47fb27b06f0249ffc98b280026062dd285ceae09c00ad64d2b2dc802501a73a49c0025ca113d71275a09800a88d434ecd982564564d8fe002591aaf98b0c5e09600893e7a7d0ec025c80c89096002560b9c137bd8a0920091089de094f0262cccaa76e002526aa9c5ee2c208f00a0d5c94a923826929976e820024ead4a8fdfea608d008b7ef14b0a3826f975bad000024b995b77574440880084bcc427bf382761644a17a0024857af873926008500a39d4418c85027ca680032a00244897493ba4980820097f045c6fd50283483c03340024170584cb847a07f00a545f3af1bc8289fba74de80023df65a14cc48a07d009371eaf627c8290c0f10c0e0023b030021ded9407b00b4da15d5c3f82979848e4300023746e688ffb9607900acedef31ace029e81defbe60023431274ceabfe07700a2092295e6d02ac8c8903cc0022dece4eae45a6076009ec224dfaba82b3adffc6820022abe35aa7ea0e07500dc35a5ffabf82d8768a3cc60021936a7cd442b607400e4b8db1888d02ef772910060020ecd402f940fc07300e10847cbcd802ff33d9ac2e00207e1d8c7eab9407200e11ebe8c5a2030731b945fa002045e4826daf6807100e388727d6d4830f44e8896000200d158aec86d207000e737b4160d983176da04ad0001fd3af162ca9e206f00dde326b5308031fac19f644001f9dc0015c699a06e00d7d2426b3df0328008f90d6001f67381161a68606c00d023d14791b83306b3bba5a001f312c1a8eb7ae06b00e39795b4a518338ec59aef6001ef47220a80dbe06a00c9a30373f228341842548ca001ec4090d6cfdd406700e34feca9ed9034a32db018e001e87acc393af4806400dc3d3b6210e8352f8b7f43e001e537724af7df606300bd6b9834999835bd5f9deca001e24ff4523f40e06200d5ac2111ca80364cadf23c8001de9b6c4fa7daa06000e2e3a817faf036dd7a6cc28001db16f6870573605e00e87288c1c688376fc9088f4001d7c0669aa587a05c00cca5839a45503898fcc56f0001d1c2caa106f1e05900ccc92d677cf8392fea12284001ce990f307c02805600c7e9cafcb60039c869d7ae2001cb8ee12e4e0a005400c227febab3283a62804742a001c889f30819ed405300c71dfa01b0983afe319d560001c55f80a712602052
def sign13Hull : Hull := (.fork 114 (.fork 99 (rays sign13Word 4 0 10) (rays sign13Word 4 10 10)) (.fork 130 (rays sign13Word 4 20 10) (rays sign13Word 4 30 10)))
def sign13 := row (curveM 16 80 sign13Head sign13Hull) 160
private theorem sign13Valid : sign13Hull.validM 16 sign13Grid = true := by decide +kernel

def key13Grid := grid Nat.mul 18447261662779191468 121 (short 18447261662779191468) (short 18447261662779191468)
def key13Head := early 0xd85eb000d734d000d60da100d4e9ee00d3ca2600d2aea100d1973200d0839900cf736600ce65dd00cd5a3600cc4f5a00cb446a00ca385300c92a1300c818c700c703a600c5ea2500c4cbe400c3a8d700c2812200c1554000c025ca00bef38c00bdbf4d00bc89d100bb53a300ba1d1e00b8e64000b7aec300b675ff00b53b1a00b3fcf600b2ba7200b1726200b023e500aece4c00ad716a00ac0d7200aaa31300a9332c00a7beca00a646a600a4cb2200a34bc300a1c75300a03b8a009ea577009d0175009b4c01009981e30097a1530095a9f500939d9c00917f4c008f530d008d1bd8008adb3e00888fb2008635f70083c92900814635007eac3e007bff6500794587007685d00073c2550070f974006e2223006b345d0068252e0064f0060061866e005dde080059d717005559de004feaa8004939cc004011dd00332308
def key13Word := 0x5ee1b8f5b173157979d4e784016b81ff2d55c8f20a00609b404a4cc095b2bdc4749a01694af248d4a9ea09d0654bb707005995ec9a692b280167112476caed8c09906b89b8c7a94b1627115a439c0164d1672a911f3809705886569bd02196622433345201630070e9924b6409305c30733ce85d969dd493bcde0160d9e91248396209005b3975b3922c16da241ff182015ec9d0d22832ac08e051c4cfb743ca9717148046b2015ce556eea187c608a04f5aad85d5ab1754a7619cc4015aecf6c6cf7e5408605c66390015331792de754bbc0158bc998e33e50408305bcb83de344097d1bb712f320156ca6bbf87e21e0800660dc61104a11811400fb25c0154af3e2639aebe07e05ab0500a64e198516e0fdc380152efbd6715cfc207b0666bd29f2c14989247355bda0150d753c9f1470c07906809445e1f8798d3cd4894d0014ee84437609d2407806108f6403e361958e77192d4014b31d56aaac89407605edc8f414879199c7f30170801494f2dde42c54407508013c5a390921af92b770c46013ef829c5c92c720740886cc7a87b089bd336408d120138be9d278bde98073085ff80e8523f9c6862952e400134a5284829f1fa072085975bdbac111cb4239c1166013290374eb5eba4071086c3b9c10e159d00aea5b196013075b927fdf9f4070088bffb4750aa1d4e05ccc0c6012e559f0634214406f08b18a4645d289d9c2b318d74012c339688b2775e06e0888be1c7786f9deb20fa1198012a29afede3131806c078cc84cb14a39e3ae95201c8012854000412824406b08384267604df9e8b866adc780126145e3e98f18406a07e36a9be9e0c1edcfa7bf97001241c643616a0340680806d29d3cfdc1f2f47c2996001221312cf716ab6064087cda2dee66a1f827081f5a4011ff3caf3e482b006307588d961eec91fd677035034011e3b50d9cbc3d006207894f71a358ba02b5d9603b6011c312648ac7234061086a0722d446c2081268f93c0011a0222a8db5af005e08c9557dc0162a0d7d44bbd4a0117f7269d3d694a05d083c346508039a12f692c874401163337614b2e4005a07bb8864f6bd22187e79a535801146a92fcb91b0c05907cf9ae30c8b3a1e15203eee201127fe6ae0f50dc05707ffc00c39eeca23baadea40a01109abf935f3b9a054073529f9d5c1ea296f4a64b16010ef3e8a9f7b79e0530748be83279c5a2f331dd5be0010d17f0c8d21544052
def key13Hull : Hull := (.fork 113 (.fork 98 (rays key13Word 4 0 10) (rays key13Word 4 10 10)) (.fork 128 (rays key13Word 4 20 10) (rays key13Word 4 30 10)))
def key13 := row (curveM 16 80 key13Head key13Hull) 160
private theorem key13Valid : key13Hull.validM 16 key13Grid = true := by decide +kernel

private def batch16D0 := Packed.cost false 16 (Pair.legacy 16) sign4Grid
private def batch16G1 := Packed.join sign4Grid key4Grid
private def batch16D1 := Packed.cost false 16 (Pair.legacy 16) batch16G1
private def batch16G2 := Packed.join batch16G1 sign10Grid
private def batch16D2 := Packed.cost false 16 (Pair.legacy 16) batch16G2
private def batch16G3 := Packed.join batch16G2 key10Grid
private def batch16D3 := Packed.cost false 16 (Pair.legacy 16) batch16G3
private def batch16G4 := Packed.join batch16G3 sign13Grid
private def batch16D4 := Packed.cost false 16 (Pair.legacy 16) batch16G4
private def batch16G5 := Packed.join batch16G4 key13Grid
private def batch16D5 := Packed.cost false 16 (Pair.legacy 16) batch16G5

private theorem batch16At1 :
    Packed.aligned sign4Grid key4Grid = true ∧
    Packed.aligned batch16G1 sign10Grid = true ∧
    Packed.aligned batch16G2 key10Grid = true ∧
    Packed.aligned batch16G3 sign13Grid = true ∧
    Packed.aligned batch16G4 key13Grid = true ∧
    segment (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch16D5)))))) sign4Head 80 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch16D5)))))) key4Head 80 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch16D5))))) sign10Head 80 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high batch16D5)))) key10Head 80 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high batch16D5))) sign13Head 80 1 = true ∧
    segment (Packed.rounded (Packed.low batch16D5)) key13Head 80 1 = true := by decide +kernel
private theorem batch16Split1 :
    Packed.high batch16D1 = batch16D0 ∧
    Packed.low batch16D1 = Packed.cost false 16 (Pair.legacy 16) key4Grid :=
  Packed.split _ _ _ (l:=sign4Grid) (r:=key4Grid) (batch16At1.1)
private theorem batch16Split2 :
    Packed.high batch16D2 = batch16D1 ∧
    Packed.low batch16D2 = Packed.cost false 16 (Pair.legacy 16) sign10Grid :=
  Packed.split _ _ _ (l:=batch16G1) (r:=sign10Grid) (batch16At1.2.1)
private theorem batch16Split3 :
    Packed.high batch16D3 = batch16D2 ∧
    Packed.low batch16D3 = Packed.cost false 16 (Pair.legacy 16) key10Grid :=
  Packed.split _ _ _ (l:=batch16G2) (r:=key10Grid) (batch16At1.2.2.1)
private theorem batch16Split4 :
    Packed.high batch16D4 = batch16D3 ∧
    Packed.low batch16D4 = Packed.cost false 16 (Pair.legacy 16) sign13Grid :=
  Packed.split _ _ _ (l:=batch16G3) (r:=sign13Grid) (batch16At1.2.2.2.1)
private theorem batch16Split5 :
    Packed.high batch16D5 = batch16D4 ∧
    Packed.low batch16D5 = Packed.cost false 16 (Pair.legacy 16) key13Grid :=
  Packed.split _ _ _ (l:=batch16G4) (r:=key13Grid) (batch16At1.2.2.2.2.1)

private theorem sign4Prefix : Interval (localCost 16 sign4Grid) sign4Head 1 81 := by
  have h : Interval (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch16D5)))))) sign4Head 1 81 :=
    (Interval.check (a:=1) (b:=81) batch16At1.2.2.2.2.2.1)
  simp only [batch16Split5.1, batch16Split4.1, batch16Split3.1, batch16Split2.1, batch16Split1.1, batch16D0, Packed.dense_eq] at h
  exact h

private theorem key4Prefix : Interval (localCost 16 key4Grid) key4Head 1 81 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch16D5)))))) key4Head 1 81 :=
    (Interval.check (a:=1) (b:=81) batch16At1.2.2.2.2.2.2.1)
  simp only [batch16Split5.1, batch16Split4.1, batch16Split3.1, batch16Split2.1, batch16Split1.2, Packed.dense_eq] at h
  exact h

private theorem sign10Prefix : Interval (localCost 16 sign10Grid) sign10Head 1 81 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch16D5))))) sign10Head 1 81 :=
    (Interval.check (a:=1) (b:=81) batch16At1.2.2.2.2.2.2.2.1)
  simp only [batch16Split5.1, batch16Split4.1, batch16Split3.1, batch16Split2.2, Packed.dense_eq] at h
  exact h

private theorem key10Prefix : Interval (localCost 16 key10Grid) key10Head 1 81 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high batch16D5)))) key10Head 1 81 :=
    (Interval.check (a:=1) (b:=81) batch16At1.2.2.2.2.2.2.2.2.1)
  simp only [batch16Split5.1, batch16Split4.1, batch16Split3.2, Packed.dense_eq] at h
  exact h

private theorem sign13Prefix : Interval (localCost 16 sign13Grid) sign13Head 1 81 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high batch16D5))) sign13Head 1 81 :=
    (Interval.check (a:=1) (b:=81) batch16At1.2.2.2.2.2.2.2.2.2.1)
  simp only [batch16Split5.1, batch16Split4.2, Packed.dense_eq] at h
  exact h

private theorem key13Prefix : Interval (localCost 16 key13Grid) key13Head 1 81 := by
  have h : Interval (Packed.rounded (Packed.low batch16D5)) key13Head 1 81 :=
    (Interval.check (a:=1) (b:=81) batch16At1.2.2.2.2.2.2.2.2.2.2)
  simp only [batch16Split5.2, Packed.dense_eq] at h
  exact h

theorem sign4_ok : Table (zR 3744996) t4 sign4 := by
  refine Table.blend (C:=121) (k:=80) (n:=160) sign3_ok sign3_ok (zR_one _) zS_rate.1
    (by decide : 0 < 16) (by decide) rfl rfl (by decide) sign4Valid ?_
  exact fun i hi hu => sign4Prefix i hi (Nat.lt_succ_of_le hu)

theorem key4_ok : Table (zR 395263) t4 key4 := by
  refine Table.blend (C:=121) (k:=80) (n:=160) key3_ok key3_ok (zR_one _) zK_rate.1
    (by decide : 0 < 16) (by decide) rfl rfl (by decide) key4Valid ?_
  exact fun i hi hu => key4Prefix i hi (Nat.lt_succ_of_le hu)

theorem sign10_ok : Table (zR 3744996) t10 sign10 := by
  refine Table.blend (C:=121) (k:=80) (n:=160) sign3_ok (short_ok (zR_one _) zS_rate.1) (zR_one _) zS_rate.1
    (by decide : 0 < 16) (by decide) rfl rfl (by decide) sign10Valid ?_
  exact fun i hi hu => sign10Prefix i hi (Nat.lt_succ_of_le hu)

theorem key10_ok : Table (zR 395263) t10 key10 := by
  refine Table.blend (C:=121) (k:=80) (n:=160) key3_ok (short_ok (zR_one _) zK_rate.1) (zR_one _) zK_rate.1
    (by decide : 0 < 16) (by decide) rfl rfl (by decide) key10Valid ?_
  exact fun i hi hu => key10Prefix i hi (Nat.lt_succ_of_le hu)

theorem sign13_ok : Table (zR 3744996) t13 sign13 := by
  refine Table.blend (C:=121) (k:=80) (n:=160) (short_ok (zR_one _) zS_rate.1) (short_ok (zR_one _) zS_rate.1) (zR_one _) zS_rate.1
    (by decide : 0 < 16) (by decide) rfl rfl (by decide) sign13Valid ?_
  exact fun i hi hu => sign13Prefix i hi (Nat.lt_succ_of_le hu)

theorem key13_ok : Table (zR 395263) t13 key13 := by
  refine Table.blend (C:=121) (k:=80) (n:=160) (short_ok (zR_one _) zK_rate.1) (short_ok (zR_one _) zK_rate.1) (zR_one _) zK_rate.1
    (by decide : 0 < 16) (by decide) rfl rfl (by decide) key13Valid ?_
  exact fun i hi hu => key13Prefix i hi (Nat.lt_succ_of_le hu)

/-! Joint prefix checks at modulus 32. -/

def sign5Grid := grid Nat.mul 18446798701602677395 160 sign4 sign4
def sign5Head := early 0x8c96c7008c58bc008c1b93008bde95008ba258008b670f008b2c9e008af2e6008ab9d9008a8163008a4975008a12020089daf80089a43b00896d9d00893754008901540088cb7e008895af0088601900882a7a0087f4fc0087bf7a008789fc0087547e00871ef90086e96a0086b3cb00867e19008648420086122f0085dc060085a5c300856f61008538da0085022b0084cb4d0084943d00845cf7008425760083edb70083b5b800837d74008344e900830c130082d2f20082998100825fc0008225a90081eb3e0081b07a0081755e008139e30080fe0b0080c1d60080853e0080484100800ae1007fcd15007f8ee2007f5044007f1137007ed1bb007e91cc007e516a007e1091007dcf3f007d8d73007d4b2a007d0861007cc516007c8146007c3cef007bf80e007bb2a1007b6ca3007b2612007adeec007a972c007a4ed0007a05d30079bc33007971eb007926f90078db5700788f01007841f40077f42b0077a5a000775651007706360076b54b0076638b007610ef0075bd730075690e007513bd0074bd760074663400740dee0073b49e00735a3a0072feba0072a216007244440071e539007184ec007123510070c05c00705c02006ff634006f8ee6006f2609006ebb8c006e4f60006de173006d71b1006d0007006c8c60006c16a4006b9eba006b2489006aa7f2006a28d70069a7170069228e00689b120068107a006782970066f13300665c170065c303006525b1006483d30063dd130063310f00627f580061c771006108cb006042c2005f7497005e9d6d005dbc3d005ccfd2005bd6b5005acf240059b6e900588b4e005748c50055ead100546b2a0052c17b0050e0d1004eb7b9004c22820048eefd00447f22003d4b18
def sign5Word := 0x11db81d13600825ad0c5a50000ee88b4bec6d32a0da010489e5e53a102611847b40e00ede4bb5ec5feb60d900f8c0e0b470382677088734400ed3df5a0e3fc500d6010c8f5723018026dd9b489ce00ec8e72c48f848a0d50150e517fa71502817c8262a200ea7650a94df79c0d401635150f6dc502882b23be5400e9c1b423c16f2e0d30145bd99c2e90028eeb96c85000e9180a18f389b20d2013c4b5b6b05e8295be0b051200e868b31cbe74320d101491e4d0d4d582a399b7a3b800e6fe17b93b5c720d001354a680831902b1bfafbc3e00e59615965b5ac60cf014f53bda613902c7875af5cc00e3603dbd9af3880ce01635adebdf7f82cef0c3e85c00e29d6c060b28780cd017b596a7818982d66df09d7400e1d892c9e714a00cc01999e110f0fd82ddff15c9c400e111ac9fcd51d00cb0172b8252550f02e5a468ae8a00e05dccee28dc3c0c7014deb4e8152482ed5e1f1b0800dfa91028816ad20c50160a341b96b182f52c6f6dfc00deef7d0364ff600ba01475da7f664a82fd0f90972200de44205c5b5c760b50132beaaa75d0830507ba18b600dda10473cc69660a9
def sign5Hull : Hull := (.fork 206 (rays sign5Word 4 0 9) (rays sign5Word 4 9 10))
def sign5 := row (curveM 32 158 sign5Head sign5Hull) 218
private theorem sign5Valid : sign5Hull.validM 32 sign5Grid = true := by decide +kernel

def key5Grid := grid Nat.mul 18447261662779191468 160 key4 key4
def key5Head := early 0x54039a9053de308053b94ee0539487a0537034d0534c75805329393053066be052e4061052c1fc0052a04380527ed640525da7c0523ca820521bbbf051fb02c051da761051ba02d051999400517947c05158f5c05138b8f05118791050f83c5050d7ffe050b7bf4050977880507729405056ce0050365ca05015c8204ff525d04fd474904fb3b0b04f92d6f04f71e5004f50d6f04f2fab704f0e5f704eecf0604ecb5bf04ea9a1704e87bd504e65aee04e4373a04e210b304dfe73704ddbab404db8afa04d9581e04d721e604d4e86704d2ab5704d06ad504ce26d004cbdf1304c9939104c7445b04c4f11604c299fe04c03ed904bddf9704bb7c2204b9146804b6a85504b437d404b1c2d104af493204accae704aa47d404a7bfe204a532f904a2a0fe04a009d9049d6d6e049acb9c0498244f049577630492c4ba04900c34048d4db0048a890b0487be220484ecd0048214ee047f3654047c50d9047964540476709504737571047072b5046d682d046a55aa04673af2046417cb0460ebfc045db746045a79680457321d0453e11f04508622044d20d90449b0f3044636160442afeb043f1e13043b80260437d5bb04341e63043059a8042c870b0428a60a0424b6170420b69c041ca6fd0418868e0414549c04101066040bb92104074dea0402cddb03fe37f203f98b1c03f4c63103efe7f003eaeefa03e5d9da03e0a6ec03db547103d5e07603d048dc03ca8b4203c4a51203be936103b852ed03b1e01203ab36b103a45219039d2cef0395c11a038e07740385f7b9037d881d0374ad14036b5898036179d70356fbbd034bc460033fb1b7033298eb03243e000314514d0302572802eda8ec02d4f1db02b65301028be836024719b3
def key5Word := 0xa126aaae1d2616e95882ba5808e019ac32f0f52c0da09885f09a3f459726716ec1a008d9d3b81ee591a40d70987a0c2e5fd917642d47e8fa08d36790f81127300d60a44e3066ab7897a28dc0a8be08ccc2140a0e1f240d50c33fe4b609f7982143717fd608bf32916fa678780d40ca7bc33d646798a2a070677008b1c9820c4108100d30bc0f3425e71018e4521c3dda08ab500f151a6a140d10c87f3704d8131969c4d471b6089d95ffbd2e943c0d00bc3648b2d5a319f202fac83608900b4251a98f3c0cf0d0d8cd86c0359ac3be7ede44087aabfbad0fbf040ce0e0f913b8c56a9b533b75066e086c166de01f06e60cd0f167f27c81539b9c1968e92a08649b1bd08c474a0cc100772da8098c9be5b9acab98085d3752af4234da0c80ce91c3608f7f9c301e46780e0856d3fa375557460c60e2354a4f4aa51c7b4941dea4084f9b228a4c7b1e0bd0bc0f692c43551cc73cafe3a208497d2121db1f520b60c14a15969caa1d13faa70e020842f57548c79e7e0ad0aa910fdedfa91d6185437628083d495809c0665c0a0
def key5Hull : Hull := (.fork 206 (rays key5Word 4 0 9) (rays key5Word 4 9 9))
def key5 := row (curveM 32 158 key5Head key5Hull) 218
private theorem key5Valid : key5Hull.validM 32 key5Grid = true := by decide +kernel

def sign11Grid := grid Nat.mul 18446798701602677395 160 sign4 sign10
def sign11Head := early 0x7b7968007b3ee8007b0544007acbd8007a9327007a5b5e007a24620079ee160079b86c0079835300794ebc00791a9b0078e6de0078b36e0078801f00784d2200781a6a0077e7da0077b54f007782fa007750a100771e690076ec290076b9f1007687b80076557a007623310075f0dc0075be7300758be7007559240075264c0074f35c0074c04f00748d20007459cb0074264a0073f29b0073beba00738aa10073564f007321c10072ecf20072b7e20072828c00724cf10072170c0071e0dd0071aa5f0071739400713c76007105080070cd430070952a00705cbc007023f3006feacf006fb151006f7772006f3d36006f0298006ec797006e8c32006e5066006e1431006dd792006d9a88006d5d0f006d1f25006ce0ca006ca1f9006c62b1006c22f0006be2b2006ba1f6006b60b7006b1ef4006adca9006a99d4006a5670006a127b0069cdf0006988cd0069430e0068fcae0068b5a900686dfc006825a10067dc95006792d3006748560066fd180066b11600666448006616ab0065c838006578ea006528ba0064d7a20064859c006432a00063dea8006389ad006333a50062dc8a0062845300622af70061d06b006174a60061179e0060b94500605991005ff873005f95dd005f31c0005ecc0b005e64ac005dfb90005d90a1005d23c9005cb4ef005c43f9005bd0ca005b5b43005ae342005a68a40059eb4200596af20058e787005860d10057d69c005748ad0056b6c7005620a6005585fe0054e67c005441c0005397600052e6de00522fb00051712c0050aa93004fdafd004f015b004e1c66004d2a99004c2a0e004b187e0049f2e90048b59600475b460045dd0200442fde0042451f003ffe62003d310e003955e900331e6e
def sign11Word := 0xf9339a5751d0242416537e200cdd4dba9b62d3c0da00f144fe1652702484768f07800cd345da21b3c2c0d800eefcac36106824e5d7cb2fa00cc92a028e6ba9c0d600f3e4e64e473825483cb54d800cbee13735a8a3c0d5014361bf304d5026101c6c8b600ca905bc0d3f6a80d401501b5b484e0826dc2baf98800c93d74cc87721c0d301353c94deaf002743cc2417800c89ab45b90bc2c0d20123a25fae245027ac80ef22800c7f4bc5d5d8e940d101274e8378594028164cf1a0400c748979660a38a0d0011a92cee0b4c028ed364705200c5f15d33e750720cf014c6b65557c682a380c1b2fa00c3d1dc4b8a3e8a0ce015ff9c26ad5f82aa8a190cd800c318e7c281123c0cd01776f0c6cba702b1a633fa5000c25e0602b52b040cc018d124b7aa9502b8d54484ec00c1a3e79339cb900ca0142ce592aebf82c0177d3ba400c102f564ea3d3e0c60133e8d44fabd02c76d11344400c0540bef6556800c30131ef22d2fc882ced6340cd000bfaabd63e3990a0b80155b486a298502d65319ecf400befcaa6ff0df760b101150dafd38e702dde3f7876c00be72b882a1b0ba0a3
def sign11Hull : Hull := (.fork 206 (rays sign11Word 4 0 9) (rays sign11Word 4 9 10))
def sign11 := row (curveM 32 158 sign11Head sign11Hull) 218
private theorem sign11Valid : sign11Hull.validM 32 sign11Grid = true := by decide +kernel

def key11Grid := grid Nat.mul 18447261662779191468 160 key4 key10
def key11Head := early 0x49b46bf0499138a0496e8a10494bfd704929e1c04908515048e73d2048c6924048a649d0488658a04866b57048475a1048283ae04809499047ea6d5047cbc1c047ad40b0478ed7704770713047522c504733e4904715b0f046f7794046d9460046bb1310469cdc50467ea02046605c3046420cd04623a8804605239045e691f045c7f27045a94190458a7c50456ba080454caa80452d98f0450e694044ef18c044cfa5a044b00f10449051e044706d7044505f80443027d0440fc48043ef34a043ce755043ad8810438c6980436b1b10434998704327e3a04305fbd042e3ddf042c18950429eff50427c3a7042593e8042360830421296b041eee8d041cafd9041a6d40041826af0415dc1304138d5604113a6a040ee336040c87a3040a279d0407c30a040559d50402ebe10400790f03fe014d03fb847703f9027203f67b1c03f3ee5603f15bfe03eec3f003ec260a03e9822503e6d81903e427be03e170ed03deb37803dbef3403d923f303d6518203d377b503d0965703cdad3203cabc1203c7c2bf03c4c0fd03c1b69203bea33e03bb86c003b860d403b5313503b1f79603aeb3ac03ab652403a80ba603a4a6d603a13654039db9b8039a309103969a6c0392f6c5038f4516038b84cb0387b5430383d5d3037fe5c0037be4430377d07e0373a98c036f6e6c036b1e0b0366b743036238d5035da1660358ef89035421ac034f3623034a2b1e0344fea8033fae9d033a38b003349a54032ed0b60328d8b60322aecd031c4ef70315b49a030eda6f0307ba4103004cd502f8899502f0666402e7d70c02decd0402d5364a02cafd0002c004a402b4299c02a739e70298f30e0288eced02769b080260dba1024618a20221492f01e5fb7f
def key11Word := 0x98c8e24c5ea915b9912539dc07ab5de233866b180da096f6014cc58815f37ffd9d2207a544ddf89192280d9090e9d256199a962e0952ec1c079f42b453934c180d60947561e3365296692ec11e9207990f677d8ed7ee0d50d720ee7f9aec171e57f95c4807855560f90662b80d40ce3850c979b5175bfe394a94077f23a1df3c70360d30bd7b933f4034979a48df38b2077906500b97d0580d20aee02c03687597d939a18bf40772d8b00869a2d60d10b2b9e339e2ab9818d23b3ac0076c5921be7039720d00a94ab4d8e7c2189a01f7a2f4075f7a07b99123fc0cf0c6d7432b92e31960e0af6440074b0eb38d894d500ce0d25fc69f6f6e19a48db137f607441bd50883726a0cd0e037f8217a0619e8ef2b108c073d166edcc573a40cc0e8cb3360c8e61a2e06fe2e0e073624a746f95ed80ca0cf8acf0dd5661a73d710d3e0072fc934ca3e8f800c70b8554ffd19dd1aba614e5616072966372a42a7260c40bc371c69ee9d1b01a7a726fc0722ebf1e5578aa00b90c8c671340dca1b49ac10e4ba071c75c4b0a326140b30a7e9a2517a419b927086671c071727694e46883a0a4
def key11Hull : Hull := (.fork 206 (rays key11Word 4 0 9) (rays key11Word 4 9 10))
def key11 := row (curveM 32 158 key11Head key11Hull) 218
private theorem key11Valid : key11Hull.validM 32 key11Grid = true := by decide +kernel

def sign14Grid := grid Nat.mul 18446798701602677395 160 sign13 sign13
def sign14Head := early 0x48509500481f1a0047ee010047bdd200478e6800475f32004730a4004702e70046d5e30046a97f00467daf004652640046278f0045fd270045d31d0045a95a00457fba0045566500452d540045046b0044db900044b2e800448a40004461ba00443934004410b80043e8410043bfc90043974c00436ec80043463700431d8c0042f4b40042cbcd0042a2d6004279ca004250a4004227610041fdfc0041d4720041aac1004180e5004156da00412ca1004102340040d7930040acbb004081ac0040566400402ae1003fff21003fd326003fa6eb003f7a74003f4dba003f20c1003ef389003ec60e003e9850003e6a51003e3c0b003e0d83003ddeb7003dafa5003d804d003d50ae003d20c8003cf099003cc021003c8f5f003c5e52003c2cf8003bfb50003bc95a003b9713003b6479003b318b003afe46003acaa9003a96b1003a625b003a2da50039f88b0039c30b00398d22003956cb003920040038e8c80038b114003878e400384033003806fd0037cd3d003792f00037581000371c9a0036e0870036a3d50036667e0036287d0035e9cd0035aa6c00356a520035297d0034e7e70034a58c0034626700341e740033d9ad0033940d00334d8f0033062d0032bddf0032749f00322a650031df26003192da003145730030f6e50030a72000305612003003a7002fafcb002f5a64002f0357002eaa86002e4fd0002df313002d9428002d32e7002ccf27002c68bd002bff7b002b9333002b23b7002ab0d7002a3a630029c029002941f30028bf87002838a30027acfc00271c35002685e10025e97a0025465f00249bcd0023e8e500232c98002265b9002192d60020b245001fc1b9001ebe33001da2bb001c6892001b00ba0019568d001724290013bb1d
def sign14Word := 0xdd852bca0c001eb4cc476f8006ceae8ead757900da00cfe0ae8e47481f06ae682e0006c6463ddec62680d800c7d9d80c53081f596ae3ee8006bdc7818def4200d600dcc38aaa00e01fad0400f90006b4c86b201dce00d501205d38efca5020ad123a016006994d8f32aa6d20d4011382d2010b202104351546c006908edc5c4b7d60d300fd27bbfe2518215c404d7f800687ea6a6c816ca0d20107c24d4a033021b5364e4e40067eb6509e555b00d1010e98642019b0220f1989c9c006757dd58ae4ccc0d000fdcfabdb4c3022c5b199d020066357ac43229600cf0140f61b809d4023dec788ce20064613400015b180ce0119f6d7a8fc80243e6ef23b00063d1fc9f2167180cd012e2d48cf2de8249f156f6ba006333351c17353e0cc01430158d0cc382500bda894c006295fccf51b1b20c801105ee31cc39825636a4d01000620c6668390f240c301275fcef8106025c71e1323c006178b40a7f06960b7010bc9cf0b7430262bdbb8ac20060f7b9c85d7ca40ad
def sign14Hull : Hull := (.fork 207 (rays sign14Word 4 0 8) (rays sign14Word 4 8 9))
def sign14 := row (curveM 32 160 sign14Head sign14Hull) 218
private theorem sign14Valid : sign14Hull.validM 32 sign14Grid = true := by decide +kernel

def key14Grid := grid Nat.mul 18447261662779191468 160 key13 key13
def key14Head := early 0x2b060cb02ae879802acb20302aae53802a91fc702a75c4a02a59f1c02a3e9b702a23b4602a092c8029eefd9029d51de029bb854029a22e4029890ed029701a3029573ac0293e88a02925fe70290d8d1028f5239028dcd97028c48ed028ac587028942300287bf3302863c680284b993028336990281b35802802fa3027eaaf0027d2491027b9da9027a162802788ddf027704a202757a540273eec1027261d70270d373026f4372026db1bb026c1e45026a88e70268f19a026758420265bce002641f5d02627fb00260ddb9025f398e025d9306025bea3d025a3efb025891640256e17202552f0402537a170251c2c5025008cb024e4c65024c8d6d024acbe1024907b8024740ee0245777c0243ab5b0241dc8202400ae6023e3681023c5f45023a85250238a8140236c8040234e4e40232fea202311526022f2864022d383e022b449e02294d6a02275286022553d40223513502214a89021f3fad021d307d021b1cd40219048b0216e77a0214c57a02129e5f021071fd020e402c020c08be0209cb870207885c02053f100202ef770200996501fe3cad01fbd92501f96ea101f6fcf501f483f501f2037701ef7b4c01eceb4301ea532c01e7b2d201e509fc01e2586b01df9dd901dcd9f901da0c7301d734e301d452d801d165d101ce6d3b01cb687201c856b801c5373f01c2091b01becb4901bb7cac01b81c0f01b4a82101b11f7f01ad80a801a9ca1301a5fa1e01a20f22019e07660199e13401959ac801913253018ca5fa0187f3c101831980017e14c60178e2c20173800f016de89b0168176b01620689015baebf015507af014e076b0146a2b5013ecbd701367305012d82680123dd9601195553010da99501004bfc00f0788600db979500bb318f
def key14Word := 0x82bdab13c7a71267136fba9c040a00ef281068040da07b69026934dc1298264e39e40404f7062db0cc7c0d807a900a4e2e4712c9bc09b52a03ffd0d66be897d00d60841b59d5457b12fbd5ff246403fa795dc515d2e80d50ad67b958c44c93954b139a5c03e9ff4df474e13e0d40a2282015572913c983dbcea403e4d0d0e64b39360d3096d31898901013fe47e618cc03df9c4ee78653880d10a1228db02a0f94697792389a03d493eba96925f80d00973b24e7c35394d6e5e17a4c03c9b36accb382b40cf0c52333aec65c157f5b2edbba03b813e623cb24420ce0aaa119cda52215b8aeccae0403b2c4e269d66f5c0cd0b7e65f3e5aa615f29b497a8003acd2594d7b88000cb0c719e48ffd8b162d223ce91e03a6eabe53587b1e0c709d49f01bc3f796684542e0e203a204064bc2ce1c0c10a6d81209834d96a405fb933a039c9cc4ca6654b00b5091a6b6f9c0c596e0660b876e0397fde7d3649d320a8
def key14Hull : Hull := (.fork 207 (rays key14Word 4 0 8) (rays key14Word 4 8 8))
def key14 := row (curveM 32 160 key14Head key14Hull) 218
private theorem key14Valid : key14Hull.validM 32 key14Grid = true := by decide +kernel

private def batch32D0 := Packed.cost false 32 (Pair.legacy 32) sign5Grid
private def batch32G1 := Packed.join sign5Grid key5Grid
private def batch32D1 := Packed.cost false 32 (Pair.legacy 32) batch32G1
private def batch32G2 := Packed.join batch32G1 sign11Grid
private def batch32D2 := Packed.cost false 32 (Pair.legacy 32) batch32G2
private def batch32G3 := Packed.join batch32G2 key11Grid
private def batch32D3 := Packed.cost false 32 (Pair.legacy 32) batch32G3
private def batch32G4 := Packed.join batch32G3 sign14Grid
private def batch32D4 := Packed.cost false 32 (Pair.legacy 32) batch32G4
private def batch32G5 := Packed.join batch32G4 key14Grid
private def batch32D5 := Packed.cost false 32 (Pair.legacy 32) batch32G5

private theorem batch32At1 :
    Packed.aligned sign5Grid key5Grid = true ∧
    Packed.aligned batch32G1 sign11Grid = true ∧
    Packed.aligned batch32G2 key11Grid = true ∧
    Packed.aligned batch32G3 sign14Grid = true ∧
    Packed.aligned batch32G4 key14Grid = true ∧
    segment (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch32D5)))))) sign5Head 80 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch32D5)))))) key5Head 80 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch32D5))))) sign11Head 80 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high batch32D5)))) key11Head 80 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high batch32D5))) sign14Head 80 1 = true ∧
    segment (Packed.rounded (Packed.low batch32D5)) key14Head 80 1 = true := by decide +kernel

private theorem batch32At81 :
    segment (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch32D5)))))) sign5Head 78 81 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch32D5)))))) key5Head 78 81 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch32D5))))) sign11Head 78 81 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high batch32D5)))) key11Head 78 81 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high batch32D5))) sign14Head 80 81 = true ∧
    segment (Packed.rounded (Packed.low batch32D5)) key14Head 80 81 = true := by decide +kernel
private theorem batch32Split1 :
    Packed.high batch32D1 = batch32D0 ∧
    Packed.low batch32D1 = Packed.cost false 32 (Pair.legacy 32) key5Grid :=
  Packed.split _ _ _ (l:=sign5Grid) (r:=key5Grid) (batch32At1.1)
private theorem batch32Split2 :
    Packed.high batch32D2 = batch32D1 ∧
    Packed.low batch32D2 = Packed.cost false 32 (Pair.legacy 32) sign11Grid :=
  Packed.split _ _ _ (l:=batch32G1) (r:=sign11Grid) (batch32At1.2.1)
private theorem batch32Split3 :
    Packed.high batch32D3 = batch32D2 ∧
    Packed.low batch32D3 = Packed.cost false 32 (Pair.legacy 32) key11Grid :=
  Packed.split _ _ _ (l:=batch32G2) (r:=key11Grid) (batch32At1.2.2.1)
private theorem batch32Split4 :
    Packed.high batch32D4 = batch32D3 ∧
    Packed.low batch32D4 = Packed.cost false 32 (Pair.legacy 32) sign14Grid :=
  Packed.split _ _ _ (l:=batch32G3) (r:=sign14Grid) (batch32At1.2.2.2.1)
private theorem batch32Split5 :
    Packed.high batch32D5 = batch32D4 ∧
    Packed.low batch32D5 = Packed.cost false 32 (Pair.legacy 32) key14Grid :=
  Packed.split _ _ _ (l:=batch32G4) (r:=key14Grid) (batch32At1.2.2.2.2.1)

private theorem sign5Prefix : Interval (localCost 32 sign5Grid) sign5Head 1 159 := by
  have h : Interval (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch32D5)))))) sign5Head 1 159 :=
    (Interval.link (Interval.check (a:=1) (b:=81) batch32At1.2.2.2.2.2.1)
      (Interval.check (a:=81) (b:=159) batch32At81.1))
  simp only [batch32Split5.1, batch32Split4.1, batch32Split3.1, batch32Split2.1, batch32Split1.1, batch32D0, Packed.dense_eq] at h
  exact h

private theorem key5Prefix : Interval (localCost 32 key5Grid) key5Head 1 159 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch32D5)))))) key5Head 1 159 :=
    (Interval.link (Interval.check (a:=1) (b:=81) batch32At1.2.2.2.2.2.2.1)
      (Interval.check (a:=81) (b:=159) batch32At81.2.1))
  simp only [batch32Split5.1, batch32Split4.1, batch32Split3.1, batch32Split2.1, batch32Split1.2, Packed.dense_eq] at h
  exact h

private theorem sign11Prefix : Interval (localCost 32 sign11Grid) sign11Head 1 159 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch32D5))))) sign11Head 1 159 :=
    (Interval.link (Interval.check (a:=1) (b:=81) batch32At1.2.2.2.2.2.2.2.1)
      (Interval.check (a:=81) (b:=159) batch32At81.2.2.1))
  simp only [batch32Split5.1, batch32Split4.1, batch32Split3.1, batch32Split2.2, Packed.dense_eq] at h
  exact h

private theorem key11Prefix : Interval (localCost 32 key11Grid) key11Head 1 159 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high batch32D5)))) key11Head 1 159 :=
    (Interval.link (Interval.check (a:=1) (b:=81) batch32At1.2.2.2.2.2.2.2.2.1)
      (Interval.check (a:=81) (b:=159) batch32At81.2.2.2.1))
  simp only [batch32Split5.1, batch32Split4.1, batch32Split3.2, Packed.dense_eq] at h
  exact h

private theorem sign14Prefix : Interval (localCost 32 sign14Grid) sign14Head 1 161 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high batch32D5))) sign14Head 1 161 :=
    (Interval.link (Interval.check (a:=1) (b:=81) batch32At1.2.2.2.2.2.2.2.2.2.1)
      (Interval.check (a:=81) (b:=161) batch32At81.2.2.2.2.1))
  simp only [batch32Split5.1, batch32Split4.2, Packed.dense_eq] at h
  exact h

private theorem key14Prefix : Interval (localCost 32 key14Grid) key14Head 1 161 := by
  have h : Interval (Packed.rounded (Packed.low batch32D5)) key14Head 1 161 :=
    (Interval.link (Interval.check (a:=1) (b:=81) batch32At1.2.2.2.2.2.2.2.2.2.2)
      (Interval.check (a:=81) (b:=161) batch32At81.2.2.2.2.2))
  simp only [batch32Split5.2, Packed.dense_eq] at h
  exact h

theorem sign5_ok : Table (zR 3744996) t5 sign5 := by
  refine Table.blend (C:=160) (k:=158) (n:=218) sign4_ok sign4_ok (zR_one _) zS_rate.1
    (by decide : 0 < 32) (by decide) rfl rfl (by decide) sign5Valid ?_
  exact fun i hi hu => sign5Prefix i hi (Nat.lt_succ_of_le hu)

theorem key5_ok : Table (zR 395263) t5 key5 := by
  refine Table.blend (C:=160) (k:=158) (n:=218) key4_ok key4_ok (zR_one _) zK_rate.1
    (by decide : 0 < 32) (by decide) rfl rfl (by decide) key5Valid ?_
  exact fun i hi hu => key5Prefix i hi (Nat.lt_succ_of_le hu)

theorem sign11_ok : Table (zR 3744996) t11 sign11 := by
  refine Table.blend (C:=160) (k:=158) (n:=218) sign4_ok sign10_ok (zR_one _) zS_rate.1
    (by decide : 0 < 32) (by decide) rfl rfl (by decide) sign11Valid ?_
  exact fun i hi hu => sign11Prefix i hi (Nat.lt_succ_of_le hu)

theorem key11_ok : Table (zR 395263) t11 key11 := by
  refine Table.blend (C:=160) (k:=158) (n:=218) key4_ok key10_ok (zR_one _) zK_rate.1
    (by decide : 0 < 32) (by decide) rfl rfl (by decide) key11Valid ?_
  exact fun i hi hu => key11Prefix i hi (Nat.lt_succ_of_le hu)

theorem sign14_ok : Table (zR 3744996) t14 sign14 := by
  refine Table.blend (C:=160) (k:=160) (n:=218) sign13_ok sign13_ok (zR_one _) zS_rate.1
    (by decide : 0 < 32) (by decide) rfl rfl (by decide) sign14Valid ?_
  exact fun i hi hu => sign14Prefix i hi (Nat.lt_succ_of_le hu)

theorem key14_ok : Table (zR 395263) t14 key14 := by
  refine Table.blend (C:=160) (k:=160) (n:=218) key13_ok key13_ok (zR_one _) zK_rate.1
    (by decide : 0 < 32) (by decide) rfl rfl (by decide) key14Valid ?_
  exact fun i hi hu => key14Prefix i hi (Nat.lt_succ_of_le hu)

/-! Joint prefix checks at modulus 36. -/

def sign6Grid := grid Nat.mul 18446798701602677395 218 sign5 sign5
def sign6Head := early 0x129a74401298080012959a6012932b401290bab0128e48a0128bd520128960301286e9b0128471c01281f840127f7d40127d00c0127a82b012780310127581e01272ff2012707ad0126df4f0126b6d701268e450126659a01263cd4012613f40125eafa0125c1e5012598b501256f6b0125460501251c840124f2e80124c93001249f5d0124756d01244b61012421390123f6f40123cc920123a2140123777801234cbf012321e80122f6f40122cbe10122a0b101227562012249f401221e680121f2bd0121c6f201219b0801216efe012142d50121168b0120ea200120bd95012090e90120641c0120372e01200a1e011fdcec011faf98011f8222011f548a011f26cf011ef8f0011ecaee011e9cc9011e6e7f011e4012011e117f011de2c9011db3ed011d84eb011d55c4011d2678011cf705011cc76b011c97aa011c67c3011c37b4011c077d011bd71e011ba696011b75e6011b450d011b140a011ae2dd011ab186011a8005011a4e59011a1c810119ea7e0119b84f011985f30119536b011920b60118edd30118bac20118878301185415011820770117ecaa0117b8ae011784800117502201171b920116e6d00116b1dc01167cb60116475c011611ce0115dc0c0115a61501156fe901153987011502ef0114cc200114951a01145ddc011426650113eeb50113b6cc01137ea80113464a01130db00112d4da01129bc801126278011228ea0111ef1e0111b51201117ac70111403b0111056e0110ca5e01108f0c011053760110179c010fdb7e010f9f19010f626e010f257b010ee840010eaabc010e6cee010e2ed6010df071010db1c0010d72c2010d3375010cf3d9010cb3ed010c73af010c331f010bf23b010bb103010b6f76010b2d92010aeb56010aa8c2010a65d3010a22890109dee301099adf0109567c010911b90108cc950108870d010841220107fad00107b41801076cf70107256c0106dd750106951101064c3e010602fb0105b94601056f1c0105247d0104d96701048dd7010441cc0103f5440103a83d01035ab401030ca80102be1601026efd01021f5a0101cf2a01017e6c01012d1c0100db39010088bf010035ac00ffe1fd00ff8db000ff38c100fee32e00fe8cf200fe360c00fdde7800fd863300fd2d3800fcd38500fc791600fc1de600fbc1f300fb653700fb07af00faa95600fa4a2900f9ea2100f9893a00f9277000f8c4bd00f8611c00f7fc8700f796f900f7306b00f6c8d700f6603700f5f68400f58bb800f51fca00f4b2b400f4446e00f3d4ee00f3642e00f2f22300f27ec500f20a0a00f193e800f11c5300f0a34100f028a700efac7700ef2ea600eeaf2400ee2de500edaada00ed25f100ec9f1c00ec164800eb8b6200eafe5700ea6f1200e9dd7d00e9498100e8b30300e819eb00e77e1b00e6df7500e63dd800e5992200e4f12d00e445d100e396e300e2e43400e22d9100e172c200e0b38d00dfefaf00df26e200de58d700dd853800dcaba500dbcbb500dae4f300d9f6db00d900da00d8024b00d6fa6f00d5e87100d4cb5a00d3a20b00d26b3700d1255700cfce9900ce64cd00cce54900cb4cc300c9971b00c7bef900c5bd7a00c3891000c114b100be4c5300bb135d00b7310b00b24d2400ab5768009f4b94
def sign6Word := 0xc479da6bb6f017cc37f4fe4021fd025afe92fe222200ce7dc04dfd60180baddf8ba021ea2711c4f592221900daf679c0a090184bcd048a8021d783f6bf9a5e620c00f5fe42b9c8a0188c9727416021c4dca1fdac55a2010101a6b72269b018ce0e0faa2021b2a23c16f6d8e1f600f595f1e23f401910338a7ea021a0f89f697b1f61ec00e935d3990170195309694560218f7f9299136041e200df7c89a74c00199691825e20217e2945d261a161d800d65aeec5e19019dacdb10f20216cf7454baab501cf00d529e26a9a781a1fbfd59200215bcb0e3c0117a1c600d34f07ec89901a6569d520e0214ac4fd9d1ab9e1be00ce8b19078c581aabcd9a04002139ed86ec3e3181b600cb8d7cfeb4101af2ed139ec021292fa0444abec1ae00d29ded9335b01b3aca367dc021186813d8f9c9e1a700d2e38f28ddf01b8366fc64802107d9a2e30dba419f00d7dec7b59c581bccc5645b0020f7548889a7ae419800dafc2de767f81c16e772bc0020e6f2b4aaf7c0619200e52f2769e1a01c61cf31436020d68ec598c515a18b01012dee8d69781cad7eaf1c2020c5fc0b0d6e41e18500ff19c24310681cf9f800ef2020b5f7e5bbfac2017f010254c26253301d473d40f1a020a5f7e2cd1e5181780115a1ac8babf01d95508ef4402095cc02dbbb04c17301288ae0831a201de4341071802085b66b572060e16d01334dcf559c701e33e9f09d602075d72087d5490167012b32c78bbb381e847460746020665859278177a1620122a44b0000401ed5d596cb002056f30e3afd60215c011ace32068e501f280fd05d202047a2820158a0e1560111c631e009981f7b254fde2020386c8eb479358151010cb48b9581181fcf185e088020293c17cfda6e014c0109c0ed8f8d002023eb49ae00201a1a4d5d129541460100547cab31702079a067c7e0200b26b41c1f19414100fe4a66ef136820d03a1387601ffc29d90e8978613c00feb9331c27f82127baae66201fed37f749169e013700f8b886030978218024a037401fde7488143e9e813200f8c9adb8c8c021d97a5737e01fcfabfbae1b0ae12e00f77011bd84982233be4820801fc0fc203a2b076129
def sign6Hull : Hull := (.fork 389 (.fork 337 (rays sign6Word 4 0 9) (rays sign6Word 4 9 9)) (.fork 454 (rays sign6Word 4 18 9) (rays sign6Word 4 27 9)))
def sign6 := row (curveM 36 295 sign6Head sign6Hull) 546
private theorem sign6Valid : RangeCost.check 36 436 sign6Grid sign6Hull = true := by decide +kernel

def key6Grid := grid Nat.mul 18447261662779191468 218 key5 key5
def key6Head := early 0xb3b18560b399aae0b381c270b369cbe0b351c720b339b410b32192b0b30962d0b2f12460b2d8d750b2c07b90b2a810f0b28f9760b2770ed0b25e7730b245d050b22d1a20b2145490b1fb7f80b1e29ad0b1c9a680b1b0a260b1978e50b17e6a40b1653620b14bf1d0b1329d20b1193810b0ffc280b0e63c40b0cca550b0b2fd80b09944b0b07f7ad0b0659fc0b04bb360b031b5a0b017a650affd8550afe35280afc90de0afaeb720af944e50af79d330af5f45a0af44a590af29f2e0af0f2d60aef454f0aed96970aebe6ac0aea358c0ae883350ae6cf9f0ae51acd0ae364be0ae1ad6f0adff4de0ade3b080adc7feb0adac3840ad905d10ad746cf0ad5867b0ad3c4d40ad201d60ad03d7f0ace77cd0accb0bc0acae8490ac91e730ac753360ac586900ac3b87d0ac1e8fc0ac018080abe459f0abc71bf0aba9c630ab8c5890ab6ed2e0ab5134f0ab337e90ab15af80aaf7c790aad9c690aabbac50aa9d7880aa7f2b10aa60c3a0aa424220aa23a630aa04efb0a9e61e60a9c73200a9a82a60a9890730a969c830a94a6d40a92af600a90b6240a8ebb1c0a8cbe430a8abf960a88bf100a86bcac0a84b8670a82b23b0a80aa250a7ea0200a7c94270a7a86350a7876450a7664530a74505a0a723a550a70223e0a6e08100a6bebc70a69cd5c0a67accb0a658a0d0a63651e0a613df70a5f14930a5ce8ec0a5abafb0a588abc0a5658270a5423360a51ebe30a4fb2280a4d75fd0a4b375d0a48f6400a46b29f0a446c730a4223b60a3fd85f0a3d8a680a3b39c80a38e6790a3690710a3437aa0a31dc1a0a2f7dbb0a2d1c820a2ab8680a2851640a25e76d0a237a7a0a210a810a1e97790a1c21590a19a8160a172ba70a14ac010a12291a0a0fa2e70a0d195d0a0a8c720a07fc190a0568480a02d0f30a00360d09fd978a09faf55e09f84f7b09f5a5d609f2f85f09f0470a09ed91c909ead88d09e81b4809e559ea09e2946409dfcaa709dcfca209da2a4609d7538009d4784109d1987609ceb40d09cbcaf309c8dd1709c5ea6309c2f2c509bff62709bcf47509b9ed9909b6e17d09b3d00a09b0b92909ad9cc109aa7abb09a752fd09a4256c09a0f1ee099db868099a78bc099732cf0993e681099093b4098d3a480989da1c0986730e098304fc097f8fc1097c133809788f3a097503a109717043096dd4f5096a318c096685db0962d1b3095f14e3095b4f39095780810953a885094fc70d094bdbdf0947e6be0943e76c093fdda8093bc92f0937a9b909337efd092f48b0092b06810926b81d09225d2e091df559091980400914fd8009106cb1090bcd6709071f300902619608fd941a08f8b63a08f3c76c08eec71d08e9b4b408e48f8f08df570408da0a5e08d4a8de08cf31b908c9a41708c3ff1608be41c208b86b1808b27a0508ac6d6208a643f3089ffc670899955208930d2e088c625508859302087e9d4708777f0f087036150868bfde086119b6085940a5085131650848e85c0840618808379879082e883408252b26081b7b02081170a7080703ee07fc2b7f07f0dc8407e50a6507d8a64507cb9e8b07bdddf707af4ad4079fc526078f2515077d36ca0769b7a607544b1f073c730207216d73070225c006dc76fb06ad0c800669a00c05f518e7
def key6Word := 0x75191bf664628ea0dc353b48147dbfc7fc07f17222207d3300eb946c8ec7de8073e81471f9c2b4716eba22008621527c173f8eef48d1ca7414665ee7efe953c021208e91ba25417b0f171c3ea490145aeba900bd95122060a04ba1697f1d8f3f59df4b9e144f736aebcea7dc1fb09aeda1fdb4130f6802cef46814447547a437afa21f009261df0491268f91182bc6f41439a36052d8170c1e608a8b7a9c50470fba9b16e65c142eec614bc2a6041dc0876b1dcd81bf8fe48cb478c414243bbc02cb10cc1d308471f6052de6900eee2baf5c1419a3a4d8a0cdcc1ca0844b9573a0ca9039c0a6ce86140f16be844769f61c10845cae3dbed010650553360414049f45608a53461b9082537db60ce29090bd61694013fa454574e84f961b108061eef98bfb10bcea0517b013effea983f9b5fc1a90865d9ce8989910e98c75254613e5ac04d8ca59741a2083e000ea0b2c1116a5ebb30013db8d5157e68ed619b08b741f5372c2914437a6278a13d157af2609edae19408c2840998821917242e537f413c74e0dc4a9a7d418d095ab90fa158a91a0c8ecf08a13bd31af8384ec1418609363d509dd2511cfcb04bdb813b35396d22bf4641800a458929ad1a691ff4a77750813a936d287e122c417a0a7066befba00122f48935e42139f61aafbe5d8561740abcab8ea2c6e925fc6aa3c94139591874391534c16e0bf2ee99ada621290c61157e2138b936549996bfe1690bb1276c534ea92c2482186221382012c823c4d3a1630b56d47c2a67c92f44e3734de137883e69397107015d0af0d3aa8611d1326d9b272c2136f17f6b2a5b8901570ab894f96d9861359ebf6f94a1365ae7768b85e321520a78685c2226b138d866c368e135c55a23e08365814c0a3fb01c3d8b913c1aa7d5720135308356eced8c41470a112cd0080ed13f65999500a1349c5aa6ef7632414209ed851e6c031942b9532e8e013408d8ce74368f813d09bc20486ef2514615ec0c5f8133765d053bcd0a413809c90ba3eb9cb1497b7bd72b4132e3be41b8f5f4213309b1bc298e58914cea1a76be6132526881e3f315612e097118cd679f515061e012a5c131c28d07dffa08012a
def key6Hull : Hull := (.fork 390 (.fork 338 (rays key6Word 4 0 9) (rays key6Word 4 9 9)) (.fork 458 (rays key6Word 4 18 9) (rays key6Word 4 27 9)))
def key6 := row (curveM 36 295 key6Head key6Hull) 546
private theorem key6Valid : RangeCost.check 36 436 key6Grid key6Hull = true := by decide +kernel

def sign12Grid := grid Nat.mul 18446798701602677395 218 sign5 sign11
def sign12Head := early 0x1193b4b011915350118ef090118c8c60118a26d01187bfd0118557601182ed8011808230117e1560117ba720117937601176c630117453701171df30116f6970116cf220116a79501167ff00116583101163059011608680115e05e0115b83a01158ffc011567a501153f33011516a80114ee020114c54101149c660114736f01144a5e011421320113f7ea0113ce860113a50701137b6c011351b4011327e00112fdf00112d3e30112a9b801127f710112550d01122a8a0111ffea0111d52d0111aa5001117f560111543d011129050110fdae0110d2380110a6a101107aec01104f1601102320010ff70a010fcad4010f9e7c010f7203010f4569010f18ae010eebd0010ebed1010e91af010e646a010e3702010e0977010ddbc9010dadf7010d8001010d51e7010d23a8010cf545010cc6bc010c980d010c6939010c3a3f010c0b1f010bdbd7010bac69010b7cd4010b4d17010b1d32010aed24010abcee010a8c8f010a5c07010a2b550109fa790109c97201099841010966e50109355d010903a90108d1c901089fbd01086d8301083b1c010808870107d5c30107a2d101076fb001073c60010708df0106d52e0106a14c01066d38010638f30106047b0105cfd101059af3010565e20105309c0104fb210104c57201048f8c010459700104231d0103ec930103b5d001037ed5010347a1010310330102d88b0102a0a8010268890102302e0101f7960101bec1010185ad01014c5b010112c90100d8f701009ee40100648f010029f800ffef1e00ffb3ff00ff789d00ff3cf400ff010600fec4d100fe885300fe4b8d00fe0e7d00fdd12300fd937d00fd558b00fd174c00fcd8bf00fc99e200fc5ab600fc1b3800fbdb6800fb9b4500fb5ace00fb1a0200fad8df00fa976400fa559000fa136300f9d0db00f98df600f94ab400f9071200f8c31100f87eae00f839e800f7f4bd00f7af2d00f7693600f722d600f6dc0c00f694d600f64d3200f6052000f5bc9d00f573a700f52a3d00f4e05d00f4960600f44b3400f3ffe700f3b41c00f367d200f31b0500f2cdb500f27fde00f2317f00f1e29600f1931f00f1431800f0f28000f0a15200f04f8d00effd2f00efaa3300ef569700ef025900eead7500ee57e700ee01ae00edaac400ed532800ecfad400eca1c700ec47fb00ebed6d00eb921900eb35fa00ead90d00ea7b4c00ea1cb400e9bd3f00e95ce800e8fbaa00e8998000e8366400e7d25100e76d4000e7072c00e6a00d00e637dd00e5ce9600e5642f00e4f8a200e48be600e41df300e3aec000e33e4500e2cc7800e2595000e1e4c100e16ec100e0f74500e07e4200e003a900df877000df098600de89df00de086b00dd851900dcffd900dc789800dbef4400db63c700dad60d00da45ff00d9b38500d91e8400d886e100d7ec7e00d74f3c00d6aef800d60b8f00d564d900d4baac00d40cda00d35b3200d2a57f00d1eb8500d12d0600d069bc00cfa15b00ced38e00cdfffa00cd263900cc45d700cb5e5700ca6f2a00c977ae00c8772f00c76cdc00c657c800c536df00c408e100c2cc5500c17f7d00c0203e00beac0c00bd1fc000bb776800b9ade600b7bca800b59a8f00b33b3000b08b7e00ad705f00a9b42900a503ed009e60560092fab0
def sign12Word := 0xbdeecef277b8174dfdca29002004ed11ed66b2a22200c216f6f1c1a0178c231999801ff253aa626bb5621f00dbb49d75c32817caee21dde01fdfaa4bb9ad8d221200e86ae017c958180a609ce2e01fcd6eafcf5be1420600fd9953d7fea8184a7c4930001fbb433883b30681fb00f09308a21330188b42e9f3401fa9d19c5a548561f000e821f453bf6818ccb6470de01f987cf60447bbe1e600e0d4467dd370190ed82d20c01f875056d96e3b61dc00d6f91cf9f9e81951aa6d99201f7656dde8da1861d300d37b3c45af7819952edebd801f656b053b2173e1ca00dbe64c2844c819d9675bba401f5472ce8d7240c1c200d0f1f978f0d81a1e55c4aee01f43e9d9007e1de1ba00d28996c67e701a63fbfebb601f33514d7a053e81b200d216931143d01aaa5bf40d601f22df79fc367a41aa00ce39fd455eb81af17793eda01f129944dfad5081a300cd131cc911381b3950d2cd801f026698969196819b00e4eca5f2ef901b81e9aa55001ef1ea6d226a72619500e76b541202a81bcb441970a01ee1dcd8209e92218e00e5cfe29cc9101c1562245f401ed1f9c7ea1a46218700ef37a99092601c6045d4c0401ec203bc73b4d6618101022991105a701cabf139a2601eb1fda3a8a03c217b010eaa575c60e01cf8666791801ea227dbd403c901750120cca8b25a581d45a778a5c01e92509c436b6de16f0129c5e23558b81d93b68c92401e82b14ce4cb04816a0125ca87b7b6781de295c8b3e01e735ccad5e6132164011de7aeb200f01e32475820801e642fdb46f264e15e0116685e8a9e701e82cd6bb6401e5518278d4d39a1580113c917e105201ed42a3a2ae01e4602d8b4934fe153011027158d6c181f2660001b601e3706da862bbf614e0105f0267b78e81f7971001bc01e283a2a1083f961480103f7d8cf79481fcd5f82c6c01e19615e944f50c14300fdb570c4dc8020222dd6ce401e0aaf688b2780413e00fb50b0b6f6782077de510b201dfc0551408c8ea13900fa82ce367c0820ce734c8e001ded667b6fa11b613400f57c09aa16782125ef2aaf801ddeeca61b982fe12f00f77f9e043710217e545321601dd06c82cbcc27a12a
def sign12Hull : Hull := (.fork 391 (.fork 339 (rays sign12Word 4 0 9) (rays sign12Word 4 9 9)) (.fork 458 (rays sign12Word 4 18 9) (rays sign12Word 4 27 9)))
def sign12 := row (curveM 36 295 sign12Head sign12Hull) 546
private theorem sign12Valid : RangeCost.check 36 436 sign12Grid sign12Hull = true := by decide +kernel

def key12Grid := grid Nat.mul 18447261662779191468 218 key5 key11
def key12Head := early 0xa9994a70a981e7c0a96a7770a952f960a93b6d90a923d3d0a90c2c20a8f47660a8dcb280a8c4e060a8acffe0a8951100a87d13a0a86507a0a84cecf0a834c370a81c8b20a80443d0a7ebed70a7d387f0a7bb1330a7a28f10a789fb80a7715860a758a5a0a73fe320a72710c0a70e2e80a6f53c20a6dc39a0a6c326e0a6aa03c0a690d020a6778bf0a65e3710a644d150a62b5ab0a611d310a5f83a40a5de9030a5c4d4b0a5ab07c0a5912930a57738e0a55d36b0a5432280a528fc30a50ec3b0a4f478d0a4da1b70a4bfab60a4a528a0a48a92f0a46fea00a4552de0a43a5e70a41f7bb0a4048560a3e97b60a3ce5d80a3b32ba0a397e5a0a37c8b50a3611c90a3459930a32a0110a30e5400a2f291e0a2d6ba70a2bacda0a29ecb40a282b320a2668510a24a40f0a22de690a21175c0a1f4ee50a1d85020a1bb9af0a19ece90a181eae0a164efa0a147dcb0a12ab1d0a10d6ed0a0f01380a0d29fb0a0b51320a0976da0a079af00a05bd710a03de580a01fda30a001b4d09fe375409fc51b309fa6a6709f8816c09f696be09f4aa5a09f2bc3b09f0cc5e09eedabe09ece75809eaf22709e8fb2709e7025409e507a909e30b2209e10cbb09df0c6f09dd0a3909db061509d8fffe09d6f7ef09d4ede409d2e1d709d0d3c309cec3a409ccb17309ca9d2c09c886c909c66e4609c4539b09c236c509c017bc09bdf67c09bbd2fd09b9ad3b09b7853009b55ad409b32e2109b0ff1209aecda009ac99c309aa637609a82ab109a5ef6e09a3b1a409a1714e099f2e63099ce8dc099aa0b2099855dc099608540993b80f09916508098f0f34098cb68c098a5b060987fc9b09859b40098336ed0980cf99097e6539097bf7c5097987310977137409749c8409722256096fa4df096d2415096a9feb0968185709658d4d0962fec109606ca6095dd6f1095b3d940958a0830955ffaf09535b0d0950b28d094e0622094b55bc0948a14e0945e8c809432c1a09406b34093da607093adc8109380e9109353c260932652d092f8996092ca94b0929c43c0926da520923eb7b0920f7a1091dfeaf091b008e0917fd290914f4690911e634090ed274090bb90e090899e9090574eb090249f708ff18f308fbe1c008f8a44108f5605808f215e408eec4c608eb6cdb08e80e0108e4a81308e13aee08ddc66a08da4a6108d6c6a908d33b1908cfa78508cc0bc008c8679a08c4bae508c1056d08bd46ff08b97f6508b5ae6708b1d3ca08adef5408aa00c408a607db08a20453089df5e60899dc4c0895b73708918657088d49580888ffe40884a99f0880462b087bd5220877561c0872c8ad086e2c60086980bc0864c544085ff970085b1cb408562e7c08512e2b084c1b1b0846f49e0841b9fa083c6a6a0837051e0831893a082bf5d0082649e608208470081aa44f0814a852080e8f2f080857850801ffd907fb869207f4e9f607ee282507e73f1907e02c9d07d8ee4a07d1817f07c9e35a07c210af07ba05ff07b1bf6b07a938a407a06cdc079756b0078df00b0784320d077a14dd076f8f7b07649781075920d5074d1d3507407bc307332826072509c70716020f0705eaee06f492e706e1ba7106cd096806b607cd069bfda0067de51f0659b81d062c566b05ec211b057e0e04
def key12Word := 0x745fe606a9698e72d53dbf2a133d008964352fe822207d65b1a2686e0e995ccbb9281331892e06aa2154218085cd14c4e9838ec04b18831613263ba21d7e026420b08f2a5f3a7a808ee7a13619ca131b0be4e2fffe101ff098200af36fa60f0f603954ba130ffb463f3bbddc1f5093c32371163e0f378939ed9c130540199c7290081ea08ddc5b9d5fee8f601d52881612faa776c0d922541e00875f1a1069200f891da0b98212f02bf14ac06bd81d608744480677628fb28b4510c812e5af654ef63e401cd080f3f2c0ec3e0fdc67631e4c12db62e29a7fdeb41c5080a3c779310e1006b3217bf412d1151c8fa6937a1bc07e163b414f2710316fa9d54012c6e4e7b74293ea1b407b2acd92e8ba105c9e28ef7a12bccaeafc431c5e1ac07d17438855b990883fceb1fa12b2b1931acd98a81a5081dafd7dfb5010b455ce2e8012a89e268dd95d7419d086e4ffa36ca810e0e15da9a8129e9b587f70a88619608ace2c5a548a110de3b6a36e1294ae7e0fa4f39018f08d539199ed41113b5e15dfce128ad749392a5d4e189090b53c32d639116951bb6f7a12810bd7e57ec75218209b2f20b9c50f9197bfeab8a41277324dfd82d54a17c09d372eb16d6291c6a9ea7fe6126d892f3e88f67a1760b8602a3e2efb11f61104f13c1263895142c79cf41700b22a1f6dfadb9225f687a916125a1b29e246c44416b0b5e69d6e955f12565bc3bd84125092f640a8bb421650b1d0555bf4c39287420dc77e124739371f43adec15f0ae4a3822b67e12b8aabdec3e123deb54d5a50a801590a9fbc77459e012ea972fe6b41234ae15486c4e481540a811796f9513931d08c3111c122b751b53b002d614e0a2d5cf4030d2135000da6ea0122256a7578fa6721490a1b7c0fc804e138380dcb51e1219354a0eaedf1c14409c232340721a13b78a3457021210346a827f808213f09d3bb1622be393ec1e4f8d40120725d09cfd6fa413909c5fabc7531594213ea0616411fe2a261712df48135094fd9ff09f549456ec9cb7be11f5571194f4ee1c130099e61436da39948d29be59a811ec5edeb3a5f7d012b
def key12Hull : Hull := (.fork 386 (.fork 334 (rays key12Word 4 0 8) (rays key12Word 4 8 9)) (.fork 453 (rays key12Word 4 17 9) (rays key12Word 4 26 9)))
def key12 := row (curveM 36 295 key12Head key12Hull) 546
private theorem key12Valid : RangeCost.check 36 436 key12Grid key12Hull = true := by decide +kernel

def sign15Grid := grid Nat.mul 18446798701602677395 218 sign14 sign14
def sign15Head := early 0xa5dc6000a5bafc00a5998600a577fd00a5566100a534b200a512f000a4f11b00a4cf3300a4ad3800a48b2900a4690600a446d000a4248600a4022800a3dfb600a3bd3000a39a9600a377e700a3552400a3324d00a30f6000a2ec5f00a2c94900a2a61e00a282dd00a25f8700a23c1c00a2189b00a1f50400a1d15800a1ad9500a189bd00a165ce00a141c900a11dad00a0f97b00a0d53100a0b0d100a08c5a00a067cb00a0432500a01e68009ff993009fd4a5009fafa0009f8a83009f654e009f4000009f1a99009ef51a009ecf81009ea9d0009e8405009e5e20009e3822009e120a009debd8009dc58c009d9f26009d78a5009d5209009d2b53009d0481009cdd95009cb68c009c8f68009c6829009c40cd009c1955009bf1c0009bca0f009ba240009b7a55009b524c009b2a26009b01e2009ad980009ab0ff009a8860009a5fa3009a36c6009a0dca0099e4af0099bb74009992190099689e00993f02009915460098eb680098c16a0098974900986d07009842a30098181c0097ed730097c2a6009797b600976ca30097416c009716100096ea900096beea009693200096673000963b1a00960ede0095e27b0095b5f10095894000955c6700952f660095023c0094d4ea0094a76e009479c900944bfa00941e000093efdb0093c18b0093930f0093646600933592009306900092d7600092a80200927876009248bb009218d00091e8b50091b869009187ed0091573e0091265e0090f54b0090c4040090928a009060db00902ef7008ffcdd008fca8d008f9806008f6548008f3251008eff22008ecbb9008e9815008e6437008e301d008dfbc7008dc733008d9262008d5d52008d2802008cf273008cbca2008c868f008c5039008c19a0008be2c2008bab9f008b7435008b3c84008b048b008acc49008a93bc008a5ae4008a21c00089e84e0089ae8e0089747e00893a1e0088ff6c0088c4670088890d00884d5e008811580087d4fb0087984300875b3200871dc40086dff80086a1ce00866344008624570085e5070085a55200856536008524b20084e3c40084a26b008460a400841e6d0083dbc5008398ab0083551b008311140082cc93008287980082421f0081fc270081b5ac00816ead008127270080df180080967d00804d5400800399007fb94b007f6e65007f22e6007ed6c9007e8a0d007e3cad007deea6007d9ff5007d5096007d0086007cafc0007c5e41007c0c04007bb906007b6541007b10b1007abb51007a651c007a0e0e0079b62000795d4d0079038f0078a8e100784d3a0077f096007792ed007734360076d46c007673860076117a0075ae41007549d00074e41f00747d22007414ce0073ab1800733ff30072d353007265280071f566007183fb007110d700709be80070251b006fac5b006f3193006eb4ac006e358c006db417006d3032006ca9bc006c2093006b9493006b0593006a73690069dde5006944d30068a7fc00680721006762000066b84e006609b9006555e500649c6f0063dce5006316c90062498f0061749500609727005fb073005ebf89005dc351005cba84005ba399005a7cba005943a50057f59100568ee400550b0d005363c100519090004f84b9004d2e94004a6be000470ab300427527003b2a7d
def sign15Word := 0xa2c9b19da9a814b3ef9a302011ee051c63b19ea22200a92a16bf0b4014eb24c3cb6011dd791abacc76e21f00c44ac8d430901522ed25d58011ccdd0d267428e21100d1df14137668155b4a48e52011bcac80a0f479020500e0d5f1c3ebe015943db9a7a011aca4b04f3f0a81f900daeeeb12e38015cdc908ec20119d1bc5d9f18261ef00cee2008bde881607edcbaea0118dd8d6af8f9be1e400c4afbfe73fc81642ad9b2320117eb80fd5c779a1da00c1ff75c2fe88167e0a14c0e0116fa00ca291a961d100ba029ff249f816ba04da4da01160bf59bb563cc1c800b8062e74010816f69f91e9201151e840d81bf821bf00b3fcb85fdf101733dbe619001143397bbf4878e1b700b4971fce01e81771bb85d400113497589d72df61af00b909c25f6cc817b040248e401126027bc36dea01a700b84b7ac3846017ef6b7a452011179e6405a05bc1a000b9dc29a14540182f3f438b4011094c282aba54419800c246d61dec80186fbd4194c010faf7e7aa2e78a19100bff9a19584a018b0e73a43c010ece77f873829c18a00d0c700a50fe018f2bef8348010dea16b9c174b618400df27d15b50501935464aca8010d07c33b9d30f217d00dd27ddb4a95019787f063ca010c2adeb193b3b817700f7da3fa84da019bc6b03a2a010b4820aae4719a17100f3994f9ef5c81a010c2101c010a6e6812a9392a16b010c274dcbec501a46644159e01098ea85f12209616601057c8fd36e601a8c754cb2e0108b8121d27b1d216000ff263584d3d01ad341302a20107e2c8c390a85415a00f7771469b0e81b1ac9de00001070f38b7a06c4215400f025920b4c581b63114da5601063ce9d0c00f2814e00e9b1d8f173801bac197bc9e01056bc5f8ab0e5e14900e734e641d6c01bf5e46a69601049af0368ab67414300de3926e471201c407420da80103cd0a464ec53813e00dcc8d23269f81c8bcaabdce0102fe8f72c13c7813900e0bb1d25f1001cd7ea1da7401023001336711f213400d4f8252904181d24d48df660101669bd8c2065012f00d79726491e181d728c1a1ba01009ae54f7437d812a
def sign15Hull : Hull := (.fork 388 (.fork 334 (rays sign15Word 4 0 8) (rays sign15Word 4 8 9)) (.fork 456 (rays sign15Word 4 17 9) (rays sign15Word 4 26 9)))
def sign15 := row (curveM 36 295 sign15Head sign15Hull) 546
private theorem sign15Valid : RangeCost.check 36 436 sign15Grid sign15Hull = true := by decide +kernel

def key15Grid := grid Nat.mul 18447261662779191468 218 key14 key14
def key15Head := early 0x63472db06332fa60631ebbf0630a724062f61d5062e1bd0062cd515062b8da2062a45760628fc910627b2f10626689606251d7d0623d1a606228510062137ba061fe9a3061e9ac9061d4b2c061bfaca061aa9a2061957b3061804fc0616b17c06155d310614081a0612b23706115b8506100405060eabb3060d5290060bf899060a9dce0609422d0607e5b60606886606052a3c0603cb3706026b5506010a9605ffa8f805fe467905fce31805fb7ed305fa19aa05f8b39a05f74ca205f5e4c105f47bf505f3123c05f1a79505f03bff05eecf7705ed61f905ebf38605ea841e05e913be05e7a26605e6301305e4bcc305e3487505e1d32705e05cd605dee58205dd6d2805dbf3c605da795a05d8fde305d7815e05d603ca05d4852405d3056b05d1849c05d002b605ce7fb605ccfb9a05cb766005c9f00505c8688905c6dfe705c5561f05c3cb2d05c23f1005c0b1c505bf234905bd939b05bc02b705ba709c05b8dd4605b748b305b5b2e005b41bcc05b2837205b0e9d105af4ee505adb2ac05ac152205aa764605a8d61405a7348805a591a105a3ed5a05a247b105a0a0a3059ef82c059d4e49059ba2f70599f632059847f6059698410594e70f0593345c05918025058fca65058e1319058c5a3e058a9fce0588e3c705872624058566e00583a5f90581e36905801f2d057e5940057c919c057ac83f0578fd23057730430575619b057391260571bedf056feac0056e14c5056c3ce9056a6326056887760566a9d50564ca3c0562e8a50561050c055f1f6a055d37b9055b4df3055962120557740f055583e30553918905519cf9054fa62c054dad1c054bb1c20549b4150547b4100545b1a90543acd90541a59a053f9be1053d8fa8053b80e705396f9305375ba60535451505332bd805310fe7052ef136052ccfbe052aab730528844d05265a4005242d420521fd4a051fca4b051d943b051b5b0f05191ebb0516df3205149c6a0512565605100ce8050dc015050b6fce05091c070506c4b2050469c005020b2404ffa8ce04fd42ae04fad8b704f86ad804f5f90004f3831f04f1092404ee8afd04ec089904e981e504e6f6cf04e4674204e1d32c04df3a7804dc9d1104d9fae104d753d304d4a7d004d1f6c104cf408d04cc851d04c9c45604c6fe1f04c4325e04c160f504be89ca04bbacbd04b8c9b204b5e08904b2f12104affb5904acff0f04a9fc1f04a6f26304a3e1b604a0c9f1049daae9049a847404975667049420920490e2c7048d9cd2048a4e820486f79f048397f104802f3e047cbd48047941cf0475bc9004722d43046e93a1046aef5a0467401e04638597045fbf6b045bed3b04580ea30454233904502a8d044c242804480f8e0443ec38043fb999043b771b0437241d0432bff4042e49e90429c13a0425251304207496041baed10416d2c10411df4f040cd34d0407ad7604026c6a03fd0eab03f7929a03f1f67303ec384b03e6560703e04d5b03da1bbf03d3be6d03cd325403c6740f03bf7fd703b8517b03b0e44503a932ec03a137740398eb140390460103873f45037dcc6a0373e13203696efb035e643f0352ab66034629d00338bd1f032a39b0031a636d0308e9d402f5530702def68d02c48d7a02a43b9d02786aff0232c8b1
def key15Word := 0x644db297b1958c95f1a90b220ab30d58987a6d6e22206c9c64c2e56b8cb78182cdec0aa8f58240c8ba1e21d072a5cc8c40c10cd96adc2abc0a9f0f1ce99dc2f620f0787e4139917c8cfbaea3cb2e0a954a9938d8cbf2203088b52badd5c38d1e4dcad54c0a8b77fd234155941f8083de5ea9a66b0d414944f2300a8214c6050374b61ed07b539063064b0d64a20854b60a78dcc4fd5c19301e207890ef7694108d88590dc0440a6fa71c05de307e1d8073a4e7b92f2e8dac6f508f9c0a6690c2c68a280a1cf0701c957592610dd0e5cebbc60a5d8ab2740c2bfc1c606dc736a4e08b8df5bd88e3120a54945eede8ed601bd06e6832c593eb0e1af782501c0a4ba5f9c95715401b506f3957be10cd0e4094c100f20a42c98e77e4c1d81ad06c9d1c4fc67b0e66964dae4a0a3a0d1de5aa99741a506d64d08d3ac20e8cfd33d2c60a3153fe545eb04819d073825adbfd850eb3ca81b24e0a28958a29432416196075449c1d294f8edaff4861800a1ff9240d09d6ea18f07ab1a26562cd0f029c9bcd300a175c0b99305b22188080438ade459d0f2aa392c1fe0a0ecd80bc606900182084271a8988e58f531546f4040a0653283dd87f4c17b092b67a25f5578f7bf2d5069009fdbbe11907a1a6175092b8a727dc540fa53d5c93f809f56b565aea432e16f09ce68ec636b00fcef600358409ecfe9b9badd3321690a324bb6e2a0d0ff91de58b6a09e4adf342acd17c16309d7b049c9a359023b63544de09dc9a1c63979d7815e0983ca9fc5193904ec01b284209d4926bd7b097761580947e2a7c5194107a3cc61b5a09cc928675cbaf241520904623c08cf890a62d682ba409c4a1ea4c0a5cf814c08c5aa13450f910d2933696c409bcbd30dcc851fc147088d7365f71a810ff6f69d30209b4e40b0a009e96141089867cfcfacd912cc33d97e009ad072afd431fd013c0832aa898aea0115a8ff0e6cc09a552f3961de06413708380764fe3b39188d6c613e0099d9058e6956e4213207fb2626ba48a91b79902cec00995eb4ed914aa6c12c0818d39b3ebcc91e6d7f02b92098e3b4764d2981c128
def key15Hull : Hull := (.fork 386 (.fork 332 (rays key15Word 4 0 8) (rays key15Word 4 8 9)) (.fork 454 (rays key15Word 4 17 9) (rays key15Word 4 26 9)))
def key15 := row (curveM 36 295 key15Head key15Hull) 546
private theorem key15Valid : RangeCost.check 36 436 key15Grid key15Hull = true := by decide +kernel

private def skip36 (T : ℕ) := Nat.land (Nat.shiftRight 0xae54a95409c4ba491a88419f8f07236198be582892480361607c2000 (9*((T-1)/12))) 511
private def batch36D0 := Packed.price 36 Pair.gf36 skip36 sign6Grid
private def batch36G1 := Packed.join sign6Grid key6Grid
private def batch36D1 := Packed.price 36 Pair.gf36 skip36 batch36G1
private def batch36G2 := Packed.join batch36G1 sign12Grid
private def batch36D2 := Packed.price 36 Pair.gf36 skip36 batch36G2
private def batch36G3 := Packed.join batch36G2 key12Grid
private def batch36D3 := Packed.price 36 Pair.gf36 skip36 batch36G3
private def batch36G4 := Packed.join batch36G3 sign15Grid
private def batch36D4 := Packed.price 36 Pair.gf36 skip36 batch36G4
private def batch36G5 := Packed.join batch36G4 key15Grid
private def batch36D5 := Packed.price 36 Pair.gf36 skip36 batch36G5

private theorem batch36At1 :
    Packed.aligned sign6Grid key6Grid = true ∧
    Packed.aligned batch36G1 sign12Grid = true ∧
    Packed.aligned batch36G2 key12Grid = true ∧
    Packed.aligned batch36G3 sign15Grid = true ∧
    Packed.aligned batch36G4 key15Grid = true ∧
    segment (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch36D5)))))) sign6Head 148 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch36D5)))))) key6Head 148 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch36D5))))) sign12Head 148 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high batch36D5)))) key12Head 148 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high batch36D5))) sign15Head 148 1 = true ∧
    segment (Packed.rounded (Packed.low batch36D5)) key15Head 148 1 = true := by decide +kernel

private theorem batch36At149 :
    segment (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch36D5)))))) sign6Head 147 149 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch36D5)))))) key6Head 147 149 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch36D5))))) sign12Head 147 149 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high batch36D5)))) key12Head 147 149 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high batch36D5))) sign15Head 147 149 = true ∧
    segment (Packed.rounded (Packed.low batch36D5)) key15Head 147 149 = true := by decide +kernel
private theorem batch36Split1 :
    Packed.high batch36D1 = batch36D0 ∧
    Packed.low batch36D1 = Packed.price 36 Pair.gf36 skip36 key6Grid :=
  Packed.split_price _ _ _ (l:=sign6Grid) (r:=key6Grid) (batch36At1.1)
private theorem batch36Split2 :
    Packed.high batch36D2 = batch36D1 ∧
    Packed.low batch36D2 = Packed.price 36 Pair.gf36 skip36 sign12Grid :=
  Packed.split_price _ _ _ (l:=batch36G1) (r:=sign12Grid) (batch36At1.2.1)
private theorem batch36Split3 :
    Packed.high batch36D3 = batch36D2 ∧
    Packed.low batch36D3 = Packed.price 36 Pair.gf36 skip36 key12Grid :=
  Packed.split_price _ _ _ (l:=batch36G2) (r:=key12Grid) (batch36At1.2.2.1)
private theorem batch36Split4 :
    Packed.high batch36D4 = batch36D3 ∧
    Packed.low batch36D4 = Packed.price 36 Pair.gf36 skip36 sign15Grid :=
  Packed.split_price _ _ _ (l:=batch36G3) (r:=sign15Grid) (batch36At1.2.2.2.1)
private theorem batch36Split5 :
    Packed.high batch36D5 = batch36D4 ∧
    Packed.low batch36D5 = Packed.price 36 Pair.gf36 skip36 key15Grid :=
  Packed.split_price _ _ _ (l:=batch36G4) (r:=key15Grid) (batch36At1.2.2.2.2.1)

private theorem sign6Prefix : Interval (Packed.rounded (Packed.price 36 Pair.gf36 skip36 sign6Grid)) sign6Head 1 296 := by
  have h : Interval (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch36D5)))))) sign6Head 1 296 :=
    (Interval.link (Interval.check (a:=1) (b:=149) batch36At1.2.2.2.2.2.1)
      (Interval.check (a:=149) (b:=296) batch36At149.1))
  simp only [batch36Split5.1, batch36Split4.1, batch36Split3.1, batch36Split2.1, batch36Split1.1, batch36D0] at h
  exact h

private theorem key6Prefix : Interval (Packed.rounded (Packed.price 36 Pair.gf36 skip36 key6Grid)) key6Head 1 296 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch36D5)))))) key6Head 1 296 :=
    (Interval.link (Interval.check (a:=1) (b:=149) batch36At1.2.2.2.2.2.2.1)
      (Interval.check (a:=149) (b:=296) batch36At149.2.1))
  simp only [batch36Split5.1, batch36Split4.1, batch36Split3.1, batch36Split2.1, batch36Split1.2] at h
  exact h

private theorem sign12Prefix : Interval (Packed.rounded (Packed.price 36 Pair.gf36 skip36 sign12Grid)) sign12Head 1 296 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch36D5))))) sign12Head 1 296 :=
    (Interval.link (Interval.check (a:=1) (b:=149) batch36At1.2.2.2.2.2.2.2.1)
      (Interval.check (a:=149) (b:=296) batch36At149.2.2.1))
  simp only [batch36Split5.1, batch36Split4.1, batch36Split3.1, batch36Split2.2] at h
  exact h

private theorem key12Prefix : Interval (Packed.rounded (Packed.price 36 Pair.gf36 skip36 key12Grid)) key12Head 1 296 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high batch36D5)))) key12Head 1 296 :=
    (Interval.link (Interval.check (a:=1) (b:=149) batch36At1.2.2.2.2.2.2.2.2.1)
      (Interval.check (a:=149) (b:=296) batch36At149.2.2.2.1))
  simp only [batch36Split5.1, batch36Split4.1, batch36Split3.2] at h
  exact h

private theorem sign15Prefix : Interval (Packed.rounded (Packed.price 36 Pair.gf36 skip36 sign15Grid)) sign15Head 1 296 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high batch36D5))) sign15Head 1 296 :=
    (Interval.link (Interval.check (a:=1) (b:=149) batch36At1.2.2.2.2.2.2.2.2.2.1)
      (Interval.check (a:=149) (b:=296) batch36At149.2.2.2.2.1))
  simp only [batch36Split5.1, batch36Split4.2] at h
  exact h

private theorem key15Prefix : Interval (Packed.rounded (Packed.price 36 Pair.gf36 skip36 key15Grid)) key15Head 1 296 := by
  have h : Interval (Packed.rounded (Packed.low batch36D5)) key15Head 1 296 :=
    (Interval.link (Interval.check (a:=1) (b:=149) batch36At1.2.2.2.2.2.2.2.2.2.2)
      (Interval.check (a:=149) (b:=296) batch36At149.2.2.2.2.2))
  simp only [batch36Split5.2] at h
  exact h

theorem sign6_ok : Table (zR 3744996) t6 sign6 := by
  refine Table.trimmed (C:=218) (k:=295) (n:=546) sign5_ok sign5_ok (zR_one _) zS_rate.1
    (by decide : 0 < 36) (by decide) rfl rfl (by decide) Pair.gf36_ok Pair.gf36_len (by decide) sign6Valid skip36 ?_
  exact fun i hi hu => sign6Prefix i hi (Nat.lt_succ_of_le hu)

theorem key6_ok : Table (zR 395263) t6 key6 := by
  refine Table.trimmed (C:=218) (k:=295) (n:=546) key5_ok key5_ok (zR_one _) zK_rate.1
    (by decide : 0 < 36) (by decide) rfl rfl (by decide) Pair.gf36_ok Pair.gf36_len (by decide) key6Valid skip36 ?_
  exact fun i hi hu => key6Prefix i hi (Nat.lt_succ_of_le hu)

theorem sign12_ok : Table (zR 3744996) t12 sign12 := by
  refine Table.trimmed (C:=218) (k:=295) (n:=546) sign5_ok sign11_ok (zR_one _) zS_rate.1
    (by decide : 0 < 36) (by decide) rfl rfl (by decide) Pair.gf36_ok Pair.gf36_len (by decide) sign12Valid skip36 ?_
  exact fun i hi hu => sign12Prefix i hi (Nat.lt_succ_of_le hu)

theorem key12_ok : Table (zR 395263) t12 key12 := by
  refine Table.trimmed (C:=218) (k:=295) (n:=546) key5_ok key11_ok (zR_one _) zK_rate.1
    (by decide : 0 < 36) (by decide) rfl rfl (by decide) Pair.gf36_ok Pair.gf36_len (by decide) key12Valid skip36 ?_
  exact fun i hi hu => key12Prefix i hi (Nat.lt_succ_of_le hu)

theorem sign15_ok : Table (zR 3744996) t15 sign15 := by
  refine Table.trimmed (C:=218) (k:=295) (n:=546) sign14_ok sign14_ok (zR_one _) zS_rate.1
    (by decide : 0 < 36) (by decide) rfl rfl (by decide) Pair.gf36_ok Pair.gf36_len (by decide) sign15Valid skip36 ?_
  exact fun i hi hu => sign15Prefix i hi (Nat.lt_succ_of_le hu)

theorem key15_ok : Table (zR 395263) t15 key15 := by
  refine Table.trimmed (C:=218) (k:=295) (n:=546) key14_ok key14_ok (zR_one _) zK_rate.1
    (by decide : 0 < 36) (by decide) rfl rfl (by decide) Pair.gf36_ok Pair.gf36_len (by decide) key15Valid skip36 ?_
  exact fun i hi hu => key15Prefix i hi (Nat.lt_succ_of_le hu)

/-! Joint prefix checks at modulus 128. -/

def sign7Grid := grid Nat.mul 18446798701602677395 546 sign6 sign6
def sign7Head := early 0x27c7d29027c3905027bf4b7027bb041027b6ba0027b26d7027ae1e3027a9cc5027a577c027a12090279cc6b027986a2027940ad0278fa8c0278b43f02786dc6027827200277e04d0277994d0277522002770ac50276c33b02767b840276339d0275eb880275a34302755acf0275122b0274c957027480520274371c0273edb50273a41d02735a52027310560272c62602727bc40272312f0271e66602719b6a02715039027104d30270b93802706d650270215d026fd51f026f88ab026f3c01026eef1f026ea206026e54b5026e072b026db969026d6b6d026d1d38026ccec8026c801e026c3139026be218026b92bb026b4322026af34c026aa339026a52e7026a02580269b1890269607c02690f2e0268bda102686bd3026819c30267c772026774de026722070266ceee02667b90026627ee0265d40602657fd902652b660264d6ad026481ab02642c620263d6d1026380f602632ad10262d46202627da8026226a20261cf3c0261778702611f880260c73e02606ea8026015c5025fbc93025f6312025f0941025eaf1d025e54a8025df9de025d9ec1025d434e025ce784025c8b64025c2eeb025bd21a025b74ef025b1769025ab988025a5b4a0259fcaf02599db602593e5d0258dea502587e8b02581e0f0257bd3002575bed0256fa4502569836025635c10255d2e302556f9c02550bea0254a7cd025443430253de4b025378e40253130d0252acc4025246080251ded90251773402510f180250a68402503d77024fd3f0024f69ec024eff6b024e946a024e28e9024dbce6024d505f024ce353024c75c0024c07a5024b9900024b29cf024aba10024a49c30249d8e4024967720248f56b024882cd02480f9702479bc6024727580246b24c02463c9e0245c64e02454f580244d7ba02445f720243e67f02436cdc0242f288024277810241fbc302417f4c0241021a0240842902400577023f8601023f05c4023e84bc023e02e7023d8042023cfcc9023c7879023bf34d023b6d44023ae658023a5e880239d5cf02394c290238c191023836050237a97e02371bfb02368d740235fde702356d4e0234dba5023448e60233b50d02332013023289f40231f2ab02315a300230c07e0230258f022f895d022eebe2022e4d15022dacf1022d0b6d022c6884022bc42c022b1e5e022a77120229ce3e022923db022877df0227ca4002271af5022669f30225b730022502a102244c39022393ee0222d9b302221d7a02215f3702209edb021fdc58021f179e021e509d021d8746021cbb85021bed4a021b1c80021a4914021972ee021899f20217be150216df3f0215fd530215183802142fcf021343fa0212549a0211618b02106aab020f6fd4020e70dc020d6d9a020c65e0020b597d020a483d020931e8020816430206f50e0205ce050204a0dc02036d44020232e50200f16301ffa85601fe574e01fcfdd301fb9b5d01fa2f5a01f8b92601f7380e01f5ab4a01f411f801f26b1f01f0b5a201eef04101ed198e01eb2fe301e9315a01e71bbd01e4ec7201e2a06001e033d301dda24701dae62b01d7f87f01d4d04c01d161d201cd9d2b01c96c1601c4ade701bf2fcb01b89aa201b04a2a01a4a5fc019023bc
def sign7Word := 0xb06b1d9e83c005dbebf653c053e49666fcd53e65dd00bed25793ab1805eb8bc0e4a053b6eed0ffa55fc5d100cc56a7167eb005fb553591c0538997eab80dc485b800da0dd8fadc10060b48c37600535c8a329ddd40a5a000d39fb51209f8061b66dad4a05330198a756ee8658700cdad0e7d7158062bafed1c405303f276f2a041e57000c66301c1eb18063c246cea0052d81f068f2577a55800bf0293fca358064cc4ce0c8052ac94a43a421b854100bba2028c1188065d91858760528146eca3d3abc52a00b493a2ef93b8066e8b09962052564f21f0a696451400b081610d5948067fb1d1afc0522b95633a13a524fe00ae296b2140880691065689a052011b3179e12164e900a92860bafb7006a289121b2051d6f243c5dc6224d400a9d6e2af1fc006b43a7fa0c051acf85a1777b3a4bf00aa14d21e893006c61b1b9fe05183439c32baf504ab00a7c792a7686006d82b63e9a05159de6bb7b0d7849700abcef8b2a7e806ea6bd79ec051309fa0c6baa3648400b0e505d1523806fcdcf733205107a098290d8ba47000b034e1c7cca8070f7f44710050def7b571072f045e00b963788d6010072253427ce050b66851c1a627244c00bd273fdd05b007355975d8e0508e2db60df072c43a00c0d55754363007489264688050662fef7e79f1a42800c9b0bbc23698075bfe957460503e5c4ddfd742c41700d30843bf04e8076f9e91ada05016c1b1f16526440600ddddc999c928078372e332204fef5e20cc5a98a3f500e52cb87a9c7007977c1590004fc8435c97027963e500f4a09d9b35e007abbab5c9804fa142e409451483d50108bb0dd9827807c02f5259004f7a6aa30ec63a63c50106664bca4d6007d4da7b34a04f5425d82ff84fc3b500ff9dded9e67807e9bcc1d2a04f2e2fda9701ac83a600f6e05020b38807fed6b92ce04f087ee539e6ffa39600ef9f3e3f62c8081428f5c5604ee303719f97ad638700ea2b59d842c00829b40daa204ebdbd21409f63837800e3171cb4bfd0083f789879404e98b7e9ea1388636a00df006e58bc000855772f65404e73e103f6fdd7835c00d86a268268d8086bb06d39004e4f4d9a0113d3e34e00d61444185be8088224ee5c604e2ae2df0f91c6634000d04cb41a0bc00898d550d8204e06be29719800033200d1549aae7be808afc2345a804de2b634abe078832500cd062ca35e9008c6ec3a3b804dbefa5c849bcb631800ca0b33a80c1008de540581804d9b702da36b1d630b00ca8e0f4306a808f5fa3ae5a04d780ce401e75b02fe00d1b6665d1b48090ddf80d8204d54c221180b12a2f200cdf5be86b4100926047f85204d31d02681bd27a2e700d5bbe9e85288093e69e0d9404d0ed3fa58d89962dc00d80bd6bb10b80957105086404cec0585df93a2a2d3012d83eeba7468096ff87c07c04cc7e08a552ec682cc0130ab2412b5a809892312a7e04ca4c33acbbd4f02ca00fe4c7dbe017809a290c584604c828de399932d02c100f66d96862e2009bc424793204c5f9b8509f46b42bb0113dd09c31d4809d6384da7604c3bd7f5e00e7d22b9011d8901a548d009f0738e76804c1818b2ea4c31e2b7014a5d09ab8e980a0af4c29d204bf379d986d33b62b6012f33a3e08e400a25bca4a4204bcfac507caa7ae2b5013a87a71aff200a40cbf105e04bab027955701e62b30127e961d8b8b00a5c236633604b8681f9eea36da2b10123e65ff1b8700a77c3c499404b6177e6cc40d142b0013f5b749cd0480a93adcea5a04b3ba96916441fe2ae011ae9b261dfe00aafe248ccc04b16d2b08c483ea2a8011a48c61216f80acc61f98f004af22f125f7e42e293010e1d504623580ae92da97de04acfde98f5cf99a2660154222716d8d00b06462341e04aadd3015adfe502440135bf07d838280b23ac33a0004a8e648af501e8e22c012b9ebc9374680b4160a97f204a6f2181dc28c8221e0125b4d9e62b480b5f6455ede04a5007c13b3921a215011e623da2e8880b7db80c28604a312226d62d28820c01189d1538d5680b9c5ca19e404a126348c8090ec2040113c8317452880bbb52edf80049f3cca64bb3a0e1fc010c5da24100d00bda9bcb1d4049d56c5c47a34361f4010d87698797080bfa38153b0049b714c30fbecb61ec0107140b8339280c1a28aac900499906ad3065aca1e401069a882796e80c3a6e6c9080497b0af777bd9f41dc01060e645045d80c5b0a3db220495d39b733e9bfc1d501011827daa1800c7bfd03ac00493fa3f53ac343e1cd01043127f4c1a00c9d47a660804922176e6e302921c60106af07710dd00cbeeb101c404904b628a170a181bf0106f2434986800ce0e82d9ca048e7865deb7a07c1b801053b836dd1f00d033fee166048ca866286497aa1b1010804e6b7afe80d25f3433c0048ad9c9bd9f97021aa010d43502f56180d49032144c04890d046aa821d21a40113fc3c7db3700d6c707ef2e048742507cd7546219d0119b7c12e93180d903c559ac04857a44ea0ba8d619701209092c2f1200db467a129c0483b453e85eb85e1910126254ed62b880dd8f3602ce0481f10eacd10ac618a012cbe4aa5e8500dfde093d8204802fe0b75d299a1840131c49cbf87600e2330400d2047e7167ab25488817e01377ea92882b80e48e36b62a047cb50a38fcc022178013b7aad2c75800e6efb1f2bc047afb606c64e77817301625be40396180e9578677ee04793b31a71c65b616d0166ffa10e43900ebc5c533da047785c139827aa416701695eb1a2e6280ee3a7f41ba0475d314a5143acc162017465db6254a00f0b5c5ea6a04742064e163c93815d0196682d4530f80f337aaa4dc04726a0491dcafa215701a406131ec8580f5c03f16940470badfd291e58c15201c04abc5b23480f84f951426046f0a181e0cd47c14d01dfe3c8e3e2880fae5bea1b2046d5a87c152c6d614801df3bb9534d780fd82cdf362046bb50b9c14cb0014301d3c924995e2810026d56dec046a1474c1d0447413e01ca41d9f8c0b0102d1e7a712046875987e88b50a13901c05ff66c4b10105841766260466d907f3832d8613401b6875e3a08781083d77a48c04653ea629fc063013001af1e899805a010afe1b8e440463a5d104156a7612b01a629e3808c5810dc616826c04620f884d0e0fe4126
def sign7Hull : Hull := (.fork 694 (.fork 426 (.fork 349 (rays sign7Word 4 0 12) (rays sign7Word 4 12 13)) (.fork 524 (rays sign7Word 4 25 13) (rays sign7Word 4 38 13))) (.fork 981 (.fork 792 (rays sign7Word 4 51 13) (rays sign7Word 4 64 13)) (.fork 1215 (rays sign7Word 4 77 13) (rays sign7Word 4 90 13))))
def sign7 := row (curveM 128 290 sign7Head sign7Hull) 1501
private theorem sign7Valid : RangeCost.check 128 1092 sign7Grid sign7Hull = true := by decide +kernel

def key7Grid := grid Nat.mul 18447261662779191468 546 key6 key6
def key7Head := early 0x188ce334188a267b188768231884a82a1881e68d187f2349187c5e5c187997c31876cf7d18740585187139da186e6c78186b9d5d1868cc871865f9f21863259b18604f81185d779f185a9df41857c27c1854e53318520619184f2528184c425f18495db91846773518438ecf1840a483183db84f183aca2f1837da1f1834e81e1831f426182efe36182c064918290c5d1826106d1823127718201276181d1067181a0c46181706101813fdc11810f33b180de695180ad7d11807c6ea1804b3da18019e9d17fe872e17fb6d8817f851a717f5338717f2132317eef07717ebcb7c17e8a43117e57a8f17e24e9317df203717dbef7817d8bc5017d586bb17d24eb417cf143717cbd73e17c897c617c555c817c2113f17beca2717bb807b17b8343517b4e55017b193c617ae3f9317aae8b017a78f1917a432c717a0d3b4179d71dc179a0d381796a5c217933b74178fce48178c5e361788eb3a1785754d1781fc68177e8084177b00cf17777df61773f83517706f81176ce3cc1769550a1765c32e17622e2f175e9602175afa9b17575bf21753b9fc175014b1174c6c051748bff21745106d17415d6f173da6ee1739ece017362f3e17326dff172ea918172ae081172714301723441d171f703d171b98871717bcf21713dd72170ff9fe170c128c1708271217043784170043d716fc4c0216f84ff816f44fae16f04b1916ec422d16e834de16e4232016e00ce616dbf22416d7d2cd16d3aed516cf862d16cb58c816c7269916c2ef9116beb3a216ba72be16b62cd616b1e1db16ad91be16a93c6f16a4e1dd16a081fa169c1cb41697b1fb169341bd168ecbea168a506e1685cf3916814836167cbb551678288016738fa5166ef0af166a4b8a1665a0201660ee5c165c3629165777701652b21b164de6111649133b16443980163f58c9163a70fb163581fc16308bb1162b8e00162688cc16217bf9161c676916174aff1612269d160cfa211607c56d1602886015fd42d615f7f4a515f29db515ed3de115e7d50415e262f715dce79215d762ac15d1d41c15cc3bb615c6994f15c0ecba15bb35c815b5744915afa80e15a9d0e315a3ee94159e00ec159807b4159202b4158bf1b11585d46f157faab015797433157330b8156cdff9156681b01560159415599b5b155312b6154c7b561545d4e6153f1f111538597e153183d0152a9da61523a69e151c9e5115158454150e58371507198714ffc7cd14f8628a14f0e93d14e95b5e14e1b86114d9ffb114d230b514ca4acd14c24d5114ba379114b208d714a9c06014a15d641498def5149043ec14878bf1147eb6011475c110146cac06146375bf145a1d081450a0a01446ff33143d37591433479514292e52141ee9e31414787d1409d83813ff070a13f402c613e8c91413dd577313d1ab2e13c5c15f13b996e013ad284b13a071f013936fcb13861d7d1378763d136a74cc135c1366134d4bac133e168e132e6c35131e43dc130d93ad12fc509112ea6df812d7dd8912c48ed212b06ecc129b674f12855e4c126e34c71255c5b2123be3e41220579f1202daed11e3143411c08dec119aa94f117088051140e3e31109c1ae10c7bc7510746f340ffff7f00f334c62
def key7Word := 0x74a55daa593a03d9ebaa6a6e33c98d5b261c07a65dd079e3e0a8d67e03e430c9863633aba3d115d0557c5d008127f34a1dd883ee914b9f9c338de7c72e9a386a5b608f000e4a401783f90d79be9c337046d4461d306859d08d1f920c150c0403a59dadee3353191c7e06527458408729fd09c036040e5a01fd14333632191573c2bc56b081d2650b833d84192af2026233197e01966a09e855307d0ba406cdae842418b9dd1432fcfcc471ba34b653b078dc7b426d3b842f23a6776232e0acef5a10af985240766e9331c680043a4c0588a232c489a00d0d9ddc50d074d2cd57efc184459225976432a8954ed9361a0c4f7071f207e749d10450f655fba4328cd7e2a318147a4e106fa1fd3d7b85045c78e6e0ee32714982cdde0ea44cc06f431cae26d684681a29489c3255e3a43de3ad724b706d71a4cb62e00473da6f0c0a323ab403d8ab91544a20716d18e6413c847fba0aded6321f9b09947f114e48e071f27a3a3a10048bb950512a3204bf910fcb0d4847a06fbc8c6534258497d893d20431ea1b6ed19aa234467076a30053a8d304a4182ab18a31cf8098301a78ec4540790bc1d7e6b104b0786b236431b523caec65fa3444207bc9a0dcf06f04bcf9ac4118319af0bce2d6fc1a42f081710c363c0e04c99c460c723180ddf10fc91af041d08463d3385ca684d6609171ea3166ff53867f62c240c08c58fe7a2ef384e346e84b1a314d374a98eef8743fb091e44485ca7404f04fa561383133a1ec258d11083ea09a6c920180eb04fd7b246f92311a29c882b5ed243d90a4a4a9db515e850ac9c226123100d3768a1283fc3c90aedc03f59c6c85183bdc2bce30e7a553dd0503c03b90a8f396ed6b378525d1d1219a30cee0fc5b52229c3a90a3c82fd0bc4085338c00a4a030b644230f1c0aa439a09dec83728a9b85416acb5102309dd3d8c6846dd438a099651255f77d054f6e92c4863085873eb7350bd437b094ed33fbdff1055d97b9a13e306d63ff788dd2f636c09103deff8389056be6a3904230556637e377ca5a35d08fa33c1b975d057a5bb5446e303d86e20286df6634f08a915cce054a0588f7547d263025dd5e336643fc341088f0fbfc91378597b9e80920300e4d6c686816de333089aa929c3e4485a6a3d7c93a2ff6daf35f4305e2325087e546db6c2f85b5b58cb3542fdf97f658b98324318083ea11443c6b85c4ef70d5342fc8842ea9da03c830b0839d194db71005d451ef576e2fb185925470ff3a2fe0856663b2007385e3dd7480582f9aa224e0b2513e2f108511547d145a85f3926db7042f83e594019452442e608f9ef14c028c8603714986422f6d15604be8eac62db08d6704b90a3b86137a779faa2f5688f001565d682d20cc1434b6c5350623ae68deaa2f3eeb06d684289a2cc0bfd56b93664a86340d8f4ba82f285304d2e79e582c90a0e104a984d60644985e1f1e2f1214fe5401ed5a2c00a6696abc906b86554f49c4c82efb3271e4777ef02bb0b3afe93a7b12866632c7ded62ee40860a138899c2b80c617a0b9535b8677434f492a2ecc9853a61b57a22b70d8ad6d290292068881581c982eb4f06db9dcbbae2b60c260e8b338100699ed5bb23a2e9dbc681607b88c2b50cb498436a90d86ab87d4a6c02e85de1fea21d1702b30be29b695e8da06bd513eddd22e6e259b9ba078202b10c07389675b2106cf4a1785782e55fd518f595fc02b00d56f74f95d6b06e172dd19882e3d65170e73c0302ad0c4cb884fe7d906f3cc0f67222e257de1f0011fa02a30b20c833d55fa8706562f90362e0e689abedb52d22860b8d93e6023d0871911c00f0c2df851cfe6d3177c2590d3a0e2687d36872bff44b9e02de2d75e4d10aa0023a0c6177f808235073f1f42c67c2dce915e2b0b47a62250c00b30bed61c87527240cde42dba67a6ea93ec102190bcf4dd6570318765f8c6d00a2da65552824fd7fc2100b88781d0233f0779b35e378c2d9267550b3ce2be2080b48e120af1b4878da291dd762d7e95c6b41ba8881ff0b30d634b907687a1c6ee0d1a2d6ad82c7a0bf08c1f70aebbe762c7f907b6210087e82d574366dbb716b61ef0ae7bd6ce3aaf07cab15889542d43bbe408e28c3e1e70aa6d8bc20b6e87df7886cac42d306061252b5ada1df0a776a52a187c07f4771d878c2d1d1d9e391d41381d70a677cf4841960809adb080f62d09ef23e37c58e61d00a9781d70fb49081f1cd5024e2cf6ccb0e7de702a1c80a395534393e80834c521e5002ce3ea01808da03c1c10a5ec06cb614a084aa72f94b82cd101fcae9452d01ba0a8aa9e688bf28860c398139a2cbe3364ac8bf11e1b30a72d03b5c0d988771af6fe7a2cab9166e6cce0681ac0aae49227ca91088dade991222c98f4ff3679852a1a50a9985abaaa0c08a47d0eaaa62c86873fb574086e19f0ad5247cdac8588bb8906d1c42c741f740bb1137c1980b63c804b499788d2d274394a2c61bcd49483ec681920b883d1bbd5d188ea59fac48e2c4f8e6f210abd5018b0bb9b739ced93090220400bf02c3d760f73a8692a1850bfa03f64bbd6091a25eb61662c2b731d2ba3523617f0c4a882ff819f89326ba5d5162c1985086cdb441e1790cac15b13fe89094af21a39fa2c07ab2c3e82b6a41730df24fdbef04b8963b9f52a962bf5b005be27eeae16d0e311f05f3868097cc3e50db42be40e6c8902c8121680e5a4548ef43a8996109a1b2e2bd28a0348c290181620ef44f1bcdc6509afa0c660cc2bc100a62364c6fe15d10352da619be309c9751dc7242baf63f9ac5a00ae15710a472ea1206309e38e56168e2b9e128607cd922415211a74f8ef40ec89fded26fc202b8cb275561268dc14d12c7da9c8604e8a18924a0ec22b7b609504d2c7201481363b6b2e4a9a8a337e7ad4402b6a45bdbc6e7d2a14312eab53ed51d88a4eb276c6762b5987378277319613e12819c19dda408a6a2efd58882b48dc8cc87e40401391214cac0008390a85f4cffc202b384aabafd04ca613411c1ffd6d1d098aa204b226c22b27c9cbb323ed7c12f114fe09e0f0928abe5f69572a2b176815bf72b58612a10f4af8c625178adb05bd1abe2b0717b7a8e29d0e126
def key7Hull : Hull := (.fork 694 (.fork 428 (.fork 349 (rays key7Word 4 0 12) (rays key7Word 4 12 13)) (.fork 520 (rays key7Word 4 25 12) (rays key7Word 4 37 13))) (.fork 969 (.fork 779 (rays key7Word 4 50 12) (rays key7Word 4 62 13)) (.fork 1207 (rays key7Word 4 75 13) (rays key7Word 4 88 13))))
def key7 := row (curveM 128 290 key7Head key7Hull) 1501
private theorem key7Valid : RangeCost.check 128 1092 key7Grid key7Hull = true := by decide +kernel

def sign16Grid := grid Nat.mul 18446798701602677395 546 sign12 sign15
def sign16Head := early 0x1ea7b3101ea3a4001e9f92a01e9b7ed01e9768901e934ff01e8f34d01e8b17401e86f7401e82d4c01e7eafb01e7a88301e765e201e7231801e6e02501e69d0901e659c301e6165301e5d2ba01e58ef601e54b0701e506ee01e4c2a901e47e3901e4399d01e3f4d501e3afe101e36ac001e3257301e2dff801e29a5001e2547a01e20e7601e1c84301e181e201e13b5201e0f49201e0ada301e0668401e01f3501dfd7b501df900301df482101df000b01deb7c201de6f4801de269c01ddddbd01dd94ab01dd4b6501dd01eb01dcb83d01dc6e5a01dc244201dbd9f401db8f7001db44b501daf9c401daae9b01da633b01da17a201d9cbd101d97fc701d9338401d8e70701d89a4f01d84d5d01d8002f01d7b2c601d7652101d7173f01d6c92001d67ac401d62c2901d5dd5001d58e3801d53ee101d4ef4901d49f7101d44f5801d3fefd01d3ae6001d35d8001d30c5d01d2baf601d2694a01d2175a01d1c52401d172a701d11fd101d0ccb101d0794d01d025a301cfd1b401cf7d7c01cf28fc01ced43301ce7f1f01ce29bf01cdd41301cd7e1901cd27d101ccd13a01cc7a5401cc231c01cbcb9301cb73b801cb1b8901cac30701ca6a3001ca110301c9b78001c95da501c9037201c8a8e601c84e0101c7f2c001c7972401c73b2b01c6ded401c6821f01c6250b01c5c79601c569bf01c50b8601c4acea01c44de801c3ee8201c38eb401c32e7e01c2cde001c26cd701c20b6301c1a98301c1473501c0e47801c0814a01c01dac01bfb99a01bf551401bef01901be8aa801be24be01bdbe5a01bd577b01bcf02001bc884701bc1fee01bbb71401bb4db701bae3d601ba796f01ba0e8001b9a30801b9370501b8ca7501b85d5601b7efa601b7816301b7128d01b6a31f01b6331901b5c27901b5513c01b4df5f01b46ce201b3f9c101b385fb01b3118c01b29c7401b226ae01b1b03801b1391101b0c13401b048a101afcf5301af554801aeda7c01ae5eee01ade29a01ad657c01ace79101ac68d701abe94a01ab68e601aae7a901aa658d01a9e29001a95eae01a8d9e201a8542901a7cd7e01a745dd01a6bd4101a633a701a5a90901a51d6201a490ae01a402e701a3740801a2e40c01a252ed01a1c0a601a12d2f01a0988401a0029e019f6b75019ed305019e3944019d9e2d019d01b8019c63dc019bc492019b23d2019a81930199ddcb019938720198917e0197e8e601973e9e0196929b0195e4d40195353b019483c50193d06501931b0e019263b20191aa420190eeb0019030ec018f70e5018eae8b018de9ca018d228f018c58bd018b8c4e018abd2a0189eb3a0189166501883e8f0187639f018685770185a3f80184bf040183d6770182ea2e0181fa03018105cc01800d5e017f108b017e0f21017d08eb017bfdaf017aed310179d72f0178bb6001779977017671220175420401740bba0172cdd8017187e701703964016ee1bf016d8057016c147a016a9d6301691a31016789ea0165eb7201643d8201627ea70160ad31015ec72b015cca46015ab3c30158805b01562c0e0153b1ed01510bc6014e31a9014b192f0147b44c0143ef59013fad8e013ac2430134e148012d7bfb012333fb01116b44
def sign16Word := 0xb32288a604a005b6db27f560414968bf17bf60a5dd00b55bd1d9a7a805c6181b0aa0411d65ac378cc3a5c600c817fe1468f805d57db0a82040f16bb54b604125ad00cd21eb810bc805e50c552a0040c5f3b1e92de0a59500c6bf43813e0805f4c4760d20409af618ae0ef6857c00c2b97486bba80604a681f2a040703b67ec3a81856400bd23ab4823680614b2e8a2804045d1dff55aa7454c00ba874134c5200624ea1b0ee0401ba6dcc73243453500b3b0dd4595f806354c8b57203ff1d651041370851f00afb3a380d6080645daaccac03fc84377b1e075250800aadd01d126d8065694f3ece03f9efb9865693aa4f200a6b4f279316806677bd677603f75f7f9e31b7c44dd00a4ae4aa0e4e006788fcb5e003f4d31828796ad44c800a4dc167a7bd00689d14ad1c03f24a73b2b465c84b300a704bd4e2c70069b40ce44003efc594b871dfaa49f00a52cf8a4052806acded06a203ed45eac2efcd5a48b00a5e8ce33013806beabcd40a03eac9c447678be647800af8d6fe12bc006d0a8420ec03e84f6acfc257b246500af215362125006e2d4ad69a03e5dba0c9a6195e45200b30fb474805006f5318f38203e36ab7bad6eb7644000bd2d0dff4a880707bf68b6203e0fc2ff6e825ae42e00bf74ce327aa8071a7ebc78203de936502cbca6441c00bc113c03e668072d700e6ec03dc2ff90878098640b00d43298475960074093e3eaa03d9c945c2dee12e3fa00cfda6c5fb3580753eac39fc03d76d91679d83263e900e9668f51b9a007677535a9803d50dfe3b52562c3d900f5df8fedf710077b33c38e003d2b56af78b0f6a3c900fb24a0837b38078f26f842403d062416327bc7e3b900f26aef2479e007a34f602da03ce166b81d921ee3a900ec33746459b007b7ad892e203cbcdc89f78604e39900e9879c2d12d007cc42029c003c987fb8a4c0b6438a00e47eb937ed1807e10d5d4dc03c74675d3d33d5437b00dff0e2a374c807f6102b9c003c508794380b44c36c00db83f0aa5320080b4b0165c03c2ce33a9794e6835e00d7935091c4b00820be7414403c097667e2451f835000d01420c4a19808366b1a9f403be6511a1583ee434100cf39b4fdd430084c518d91003bc34a76d2ad3bc33400cb35d7820fd0086272670aa03ba088b3ee2dfa632600c6e67c2f85f80878ce42c8203b7e0039a757a0c31900c84f540cd990088f65be25003b5b9826891842a30c00c4d92de4a14008a6397820203b3978bca153c782ff00c625c9a87bc008bd4a1160803b177a96e7c53d02f300c67daeb16e3808d4982c39a03af5ad369b7ecd82e700c9c6c3ad885808ec246cafa03ad3f841954f4722dc00d29bdf40b5480903ef787c203ab246d0776cae22d301187d35870ad8091bf9f712e03a8f95d99a8beb22cc011c4448b0d5d809344491a5c03a6db2347fa45342ca00f2d89d520728094ccff32a403a4c90c0c3fc5442c100e66d08ac838809659cc85d603a2ae978639aa2e2bb010034b10eace0097eabbfc9203a086e5f35124b82b90114bb0418ffb80997fd89c8a039e5c215180f7122b701482b3536d75009b192d88d8039c248ec97f5ef82b6012ad3d0ae859809cb6c602460399fc70200216ac2b50125ae2257233009e58ad67a20397ca25cc2f1a782b3011398bd367ba809ffeef360c039596b1533983ee2b10123f2ba1be2280a1a997094803935633e9a248842af0146ef63f852980a358b09c0c03910e53cfca50e02ac0128eb2c3416800a50c47c858038edac0203d276c2a00101621711e2c80a6c46887c4038cbfa6978e2ae827f013313240a64480a8811ef3da038aaca48ef660302560134d0cb6dddd80aa427746660388b9a3fabff58223901305cafcc09600ac087dd9ce0386d3f8f98e1a982250124399b05b1900add33f296a0384f51b631a71b021a011e219eb0e0900afa2c7d1da038317f3bb3940e221101172c2d5db7e80b17724916003813de58a4f0b92209011489d93f6b800b35062483a037f65929912c1b8200010e163dd80ba00b52e8df8fc037d90f93c238ede1f801081435856b200b711b4c8ea037bbf0be3fb3cc01f00100ceea7feff80b8f9e400580379f030fe0f31bc1e801051df190c7e00bae7290b040378212deec010121e000fec47a6cb5e80bcd99178780376577b727c3c1e1d801013e649ecc880bed12afc6403748e425aadec161d100f9d9d088c5080c0ce036f060372ca229be694941c900f969434c29b80c2d028cd84037106e82c80ed321c200f9cb9106f7f80c4d7a93a54036f461b1d1375201bb00fce73e9316c80c6e492fd9c036d8724003eaf041b400f7a0202668700c8f6f48596036bccd822524f061ad00f98da14ebbd00cb0edc66fc036a13459b41f6fa1a600feb8789a89c80cd2c595d6403685b552d15516219f00f5dd34213df00cf4f7a4bb40366a97add0c1750199010e6ea56683b80d1784e3c7e0364f190d3b69200192010ea2bf07ea400d3a6e462760363424964fd012e18c011b6a3886cf280d5db4c18d2036192256455f27c186012f8c410619600d81594e3c0035fe2a11e583bac17f012c922f3768200da55ce70cc035e3b1e49fdf540179013f0fd3bb9ce00dc9c089750035c90a41e011e861730139f55e5c83700dee85358e4035aee4bb36230a416e0158ba7737ec800e13abee1d20359453a26c9f9ea168016318219188600e3935b89820357a394cd9d6406162016e622b493c200e5f239d2f2035603c12e8180a015d0184cc05fee7300e8576a6d2603546369af6619e815701993a7dda11d00eac2fe33a00352c5af08e3dc2c15201a229f0b1ef480ed35062ed603512ce05f7c9d2e14d01c57da31f1e280efad9394aa034f8f8a320129ea14801c0f3c0ee0f880f22cb7c8e2034dfe66875f804814301b5f63be36c680f4b2845da6034c70df7b18580a13e01adf8af40a1400f73f0b13f6034ae511c95438e213901a9cc8b9fb2c80f9d25ddc2c03495a6ff7a872e2134019da2397171900fc6c8ed6780347d3fe7882b41612f019abb44345d180ff0db0536003464d7de7e24fca12a0196b972a07cf0101b5d4d4400344c959870184b6125
def sign16Hull : Hull := (.fork 694 (.fork 429 (.fork 349 (rays sign16Word 4 0 12) (rays sign16Word 4 12 13)) (.fork 521 (rays sign16Word 4 25 12) (rays sign16Word 4 37 13))) (.fork 969 (.fork 780 (rays sign16Word 4 50 12) (rays sign16Word 4 62 13)) (.fork 1203 (rays sign16Word 4 75 13) (rays sign16Word 4 88 13))))
def sign16 := row (curveM 128 290 sign16Head sign16Hull) 1501
private theorem sign16Valid : RangeCost.check 128 1092 sign16Grid sign16Hull = true := by decide +kernel

def key16Grid := grid Nat.mul 18447261662779191468 546 key12 key15
def key16Head := early 0x12bd5d2a12bacdc412b83ce312b5aa8412b316a412b0814212adea5b12ab51ed12a8b7f612a61c7312a37f6112a0e0bf129e4089129b9ebe1298fb5a1296565c1293afc012910785128e5da6128bb223128904f8128656221283a59f1280f36b127e3f85127b89ea1278d2951276198612735eb81270a229126de3d5126b23ba126861d512659e231262d8a01260114a125d481d125a7d171257b0341254e170125210c9124f3e3b124c69c2124993431246bad41243e07612410425123e25dc123b45961238634f12357f04123298af122fb04d122cc5da1229d9521226eab01223f9f112210710121e1209121b1ad91218217b121525ea12122823120f2821120c25e01209215c12061a90120311781200060f11fcf85111f9e83911f6d5c111f3c0e611f0a9a311ed8ff211ea73cf11e7553411e4341d11e1108411ddea6411dac1b911d7967b11d468a611d1383511ce052011cacf6311c796f911c45bda11c11e0111bddca811ba987111b7519811b4080f11b0bbcb11ad6cc111aa1ae611a6c62f11a36e9411a0140a119cb689119956071195f27d11928be1118f222b118bb554118845531184d22111815bb5117de207117a650f1176e4c41173611f116fda16116c4fa21168c1ba1165305511619b6a115e02f0115a66df1156c72c115323ce114f7cbc114bd1ec11482354114470ea1140baa3113d0076113942571135803c1131ba19112defe5112a219211264f1611227866111e9d74111abe351116da9c1112f29e110f062b110b153911071fb91103259e10ff26da10fb236010f71b1f10f30e0b10eefc1510eae52c10e6c94210e2a84710de822b10da56dd10d6264c10d1f06910cdb52010c9746110c52e1910c0e23610bc90a510b8395210b3dc2a10af791910ab100a10a6a0e810a22b9e109db01610992e391094a5f110901726108b81c01086e5a6108242c0107d98f41078e8271074303f106f7120106aaaae1065dccc1061075c105c2a401057455010525877104d6395104866881043612d103e535f10393cfc10341ddc102ef5da1029c4cf10248a91101f46f91019f9da1014a309100f42591009d79b100462a00ffee3370ff9592c0ff3c44c0fee24610fe879340fe2c28a0fdd002a0fd731d70fd157510fcb70570fc57ca70fbf7bfb0fb96e0b0fb3528e0fad29360fa6f1b40fa0abb60f9a56e50f93f2eb0f8d7f6a0f86fc040f8068570f79c3fa0f730e850f6c47870f656e8d0f5e831f0f5784bf0f5072eb0f494d1a0f4212bf0f3ac3450f335e0f0f2be27c0f244fe20f1ca58d0f14e2ac0f0d06330f050fdd0efcfec70ef4d2020eec88950ee421810edb9bb60ed2f6190eca2f7e0ec146a90eb83a490eaf08fc0ea5b1470e9c31980e9288410e88b3790e7eb1550e747fc80e6a1ca10e5f857f0e54b7d90e49b0ec0e3e6dbf0e32eb180e2725740e1b19010e0ec18f0e021a8b0df51eea0de7c91c0dda12f80dcbf5a60dbd69800dae65f20d9ee1520d8ed0a90d7e27780d6cd76a0d5acfe90d47fda80d3449f20d1f99c70d09ccdf0cf2bbe50cda36490cbfff1d0ca3c85e0c852bc70c639f4b0c3e61d60c1458ba0be3cda40ba9d5090b60f84c0afbceee0a4d3184
def key16Word := 0x69f1cd9b726c83a9327b72ae27f68849853ec9945dd07400c80eb79183b2f5acbbe027d9ef410840850e5d40808e4f83d88983bcd2e6888027bd81e9b24ecf085ba0857d3e2988e783c6ca6e449827a166c4f71a7ae65a0083b95fe7395203d0dc8a155027859993a4ae2ab858707e2d1ca0e04103db0980dae0276a11955989f92a56e07c6ec9417b3f03e5519a327e274ead31a0dbfb06556079c5e4f50b4103efb51e785a273380d7e2e9dbf653e076fa302fa02303fa3456c99c2718868fb93aa5025260728e0f8e1db40404cf8d066226fdc6716150e5f850f06f2b686bea5f840f870bd3ca26e332660182896e4f906d368f90afda841a5b1e9e0026c8cae0f5c24fe24e206b7bd80b478b84254c119a5026ae91c4bbb3ae824cd06cd2397ad54104305a31c94226947c554e65ed704b8069c610f5e99c043b85ccf8b2267aa7755d2b180e4a306b08a34bf4960446cf31c5f42660ef09e98c75c848e06d812e3ceda4845236afa00426475f353223a25e47a06e6c7d8c87da845dbc96c9b0262e0255f066f9da46706e139fa77e67846961385bca2614d654fe582b9a4540731f55786ecf047524e6476a25fbc10627a3a2da44107440d6c2fb33848107f3582a25e2e6228abe9e9642e07a62331d4a49048d0ab3366c25ca2037d310ea6441c0796f63df569684992d7a69a825b1a21184d88ba040a0826101866bb484a5709e5ac2259923fa3f1156ce3f9089bdef29cecf84b1d47556602580d5aa568c4cf03e80920ffd57507604be59568f482568abcc45218d143d709ba5ccc284b084caff9a20c82550a43409cb71143c70a1f86e36317104d7c79911202538d1b2aee1f88a3b709b38d8ea563904e4b1ad53fa25215c6a53cdbfac3a70982a52c9455f84f1be31ccda250a0146a0ea1864397093a8a07f724184feed8251a824f2d4d5e8322e38387093079fdcb6c9850c3ffbad2e24dbc11e8567cf76378090b0535981e60519b5fba1a824c4dc0fa79179a636908d097e8ff0a305274fe0eb5824ae23b06f0977da35a0885ba745641685350e0b4322249796ab83b6157234b086cb7fc8d62e8542f0db612c248124a5f34d1bd433d0836837a66be18550f8b2ff86246adfaf8a204b7632f08174d8b54ecf855f25f4dcdc2454bb3b759643c632107ec6fd7a338b856d7904bf2a243ebfdc506efdde31407d3707742796857bf247767e2428e4c354b1428e30707d1e9c0c0e0b058a9222dfba241326c6c87d2bf42fa07f7de6d055d3859958fde76423fd806fbc1fb7c22ed07dc1984b39d985a847408c7823e80791ca3872de2e2080063cfdc8ab05b75d53e34423d291be883bfa3e2d809041e570412505c69ba2184e23bcf1989b761d242ce0c943cc43fa2405d60296733a23a68b23bc2f21102cc0a8c6519b192b85e5929d59c42391817a7c2c1a782c5097650bf3abbd85f54c2452b4237c3f071a499dfc2be0a08d33d3182706052f9a08e62366765f23537c902ba0a47b4b56f50806153d6e4e542350996d6c47279a2b80bcdd22261956862576121f26233a3a2bba2e8aa62b70c7f3ad6b9d7e8635d9f7a4d02323dbdb6b4085782b60b605ed3a26b1864669923934230dc6cd6cec581a2b40b43946a981370657255669ce22f7468837aad6582b20b4a4a8e884e886680db9faea22e08eb571242fac2b00bfd65debfd8f86792333eade22c9870f27187bb22ad0b18172f45c69068a663c755222b2ec436cdf54b82a60a4c4298477e6069bd74d168c229cea6084420c6e28c0a9a51c6c122e86ad76e08eca2287ebd9eb206b102600c767dad8e5f386bf4572e59e227376bc3d38746023f0be116abb878e06d143816d58226034a03553c1242290bc7a5ed1a88706e3718ac67c224d13fb7799608e21c0b7936440f1f606f5d00ee338223a24a6472242162120b3b11529c19007085f8f0aec222750e47850cc0620a0b031f3cfc6ad071b208dddb4221499eaa3ed83862010ac159f012984872e138f5804220202f5c28e28ac1f90a8238dcc98df07413918d64621ef88d6a739e6281f00a46d21c10bfb875491b1188221dd2b317ff9d9021e80a6bcae9d30c607681de0461a21cad28c572fae581e00a208b49672c0077bde2ff18021b8b226b2bb52401d80a3641cf011a8878fd32b1c0421a6963ceaf40fd61d10a0c650d2218007a3fd5e39a62194a5ecb45be6f21c909e1d8095694887b85d5734ec2182d1f6eacbb19c1c209b2db094308a07ccf3a572d021711ae1735888561ba09d1209405bcc87e1c0d9d6ae215f6c1590bee5161b309e13bf009ee587f6c586c640214ddb52ce8516341ac0a36e9ad94f2a080c02402da8213c5440ad6a5f161a50a89a336d8be38821779b8378212ae73a1f879dec19e0a1f82c2a12748837262fccd82119c4dfb1d9e0c41980acaa853c6bef884d0e95a1a6210876a447c6efa81910ac85ccc0a5e20863316730ac20f76cab4a44b1d818b0ae6a28ddffcf88798f4043da20e675183d9eb0d61840b337269b847e089028be449020d589f6896171a617e0b68e28eace0d08a6fe803ff220c4be64941f0d461780bbc33fc1872e08be1126eb4820b4027dcdca7ff41720d3c92ba08d4408d56154a86820a314684af9ebba16c0c818545a788288ecefad8a2a2092cc2546a305721660dbf3035914248904bcd758f020821d5cb0412c621610e8dddcc9618c891cc97997342071a2417ffea2a415b0ea6970ccedde0935163d861e20616a0f4fc2a8401560fd5161917e9f094da3ce2a302051037110db98f015011ae89d4eb87a896672d84ff62040886f572db17414b10be14575c41e097f840a90cc2030d5ca8cd6121814611a3b5fd01e520998d81557a42020c290a6462e2c1411136f8c7fbd9d09b26faae5e420111cc3110442f413c10dd761bbafe309cc4b7f584a200189ffe12b25ac13710951fc8ba71689e66c48abe21ff208c728d614bc132106690fa7829b0a00d2bec3021fe29a838a048d4212d104e00f6a216c8a1b7f9b6a601fd33c298703aa7a128103f0eb1d9a648a36739a5e281fc3f3030e61975a123
def key16Hull : Hull := (.fork 695 (.fork 428 (.fork 347 (rays key16Word 4 0 12) (rays key16Word 4 12 13)) (.fork 522 (rays key16Word 4 25 12) (rays key16Word 4 37 13))) (.fork 983 (.fork 788 (rays key16Word 4 50 12) (rays key16Word 4 62 13)) (.fork 1208 (rays key16Word 4 75 12) (rays key16Word 4 87 13))))
def key16 := row (curveM 128 290 key16Head key16Hull) 1501
private theorem key16Valid : RangeCost.check 128 1092 key16Grid key16Hull = true := by decide +kernel

def sign17Grid := grid Nat.mul 18446798701602677395 546 sign15 sign15
def sign17Head := early 0x17900990178c22001788384017844c3017805dd0177c6d3017787a401774850017708d60176c9370176897301764988017609770175c93f017588e10175485c017507b00174c6dc017485e1017444be017403720173c1fe0173806201733e9c0172fcae0172ba9501727853017235e80171f3510171b09001716da501712a8e0170e74c0170a3de0170604401701c7e016fd88b016f946b016f501f016f0ba4016ec6fc016e8226016e3d21016df7ec016db287016d6cf3016d2730016ce13e016c9b1b016c54c8016c0e43016bc78e016b80a6016b398d016af241016aaac2016a6310016a1b2a0169d31101698ac3016942400168f9870168b09a0168677601681e1c0167d48a01678ac2016740c20166f68a0166ac1a016661700166168d0165cb7001658019016534870164e8ba01649cb10164506c016403ea0163b72b01636a2e01631cf30162cf7a016281c1016233c80161e58f016197150161485a0160f95c0160aa0a01605a7201600a9b015fba83015f6a28015f198b015ec8a9015e7782015e2615015dd461015d8266015d3022015cdd94015c8abc015c3799015be42b015b9070015b3c67015ae811015a936c015a3e770159e9320159939c01593db30158e778015890ea01583a070157e2cf01578b410157335d0156db200156828b0156299c0155d052015576ae01551cac0154c24e0154679101540c750153b0f90153551b0152f8db01529c3701523f2f0151e1c1015183ec015125af0150c70a015067fa0150087e014fa896014f483f014ee77a014e8643014e249b014dc280014d5ff0014cfcea014c996d014c3576014bd106014b6c19014b06af014aa0c7014a3a5d0149d37101496c020149040c01489b900148328a0147c8f901475edc0146f430014688f301461d240145b0c0014543c60144d633014468050143f939014389cf014319c30142a912014237bc0141c5bc014153120140dfb901406baf013ff6f3013f8180013f0b54013e946b013e1cc4013da45b013d2b2d013cb137013c3676013bbae6013b3e83013ac14a013a43380139c448013944760138c3c00138421f0137bf9201373c120136b79b0136322a0135abb90135244301349bc301341235013387920132fbd501326ef90131e0f8013151cb0130c16d01302fd6012f9d01012f08e6012e737e012ddcc2012d44aa012cab2e012c1046012b73e9012ad60e012a36ad012995bb0128f33001284eff0127a92001270185012658250125acf30124ffe1012450e401239fec0122ecec012237d5012180960120c72001200b5e011f4d38011e8ca8011dc999011d03f4011c3ba2011b708c011aa2990119d1af0118fdb10118268301174c0601166e1901158c980114a7600113be470112d1250111dfcc0110ea0b010fefb0010ef081010dec44010ce2b7010bd395010abe910109a35901088193010758de010628cc0104f0e90103b0b201026795010114f300ffb81800fe503b00fcdc7900fb5bd100f9cd1f00f82f1200f6802600f4be9600f2e84d00f0fad300eef33300eccdd100ea863b00e816dc00e5788c00e2a1ec00df865500dc141900d8315a00d3b60e00ce5e2100c7aac800be676200ae9900
def sign17Word := 0xad63df12630805960a75ac0032e04839ba248c45dd00b715dd696e9005a4efe6e5e032b532e9ac57b4c5c400ca7e382d5d7005b3fd114da0328a4223d6b2b605ab00cf9e039ce48005c3325ed120325fd4a652cc31a59200c6f4cff1e10005d2903a78c03235ea712dba75857a00c07064cb904805e217106a20320c436e7acedd056100b88ab4820e2805f1c74deb4031e2eecd2dff20054900b2b132af27380601a16165c031b9dac013b714053200ae0103bbe1580611a5ba698031910dcca6dc6ea51b00a9bd32e4e5c00621d4c9b000316885c0ea6fea450500a8a6588361d006322f011f4031403a5e8bb798e4ef00a374866b47480642b4d3cd003118451ed908e4a4d900a2d33aa650f8065366b601e030f083de38c38be4c4009e6d6f897f900664451d3ca030c916c463ee5184af00a161a590d45006755080356030a1cf4d505074049b009feed12b53e806868956e0a0307addc44964f0e48700a53045fd6ee80697f01a73003054125b1fde33247400a8fc0d96c89006a985456440302d8eee98998a046000aaf02c51c08806bb495372c030075283c717fbc44e00ab86b4603e4806cd3cc1a6a02fe15b92d87898643b00b18d9037104006df600e55c02fbb8d03140cc6642900bd7c0d3ceee006f1b3b926c02f95e522675479c41700c61aa80417800704384314802f7086dc57d855c40600d38bb83e27280716ee2e72202f4b52178ab85da3f500ddfb154a83480729d5feee002f26648439ec43e3e400e9440688b428073cf03995e02f01aead9c4799a3d400f5c972508fe007503d64da202edd2ea0a827dbc3c400f93fabb428780763be0891c02eb90c6ecf87bdc3b400f28ed5bac008077772adfe002e95503406f3f0a3a400e8ebb3920e38078b5bdfce002e71dce459d055839400e36e66dab738079f7a2a22e02e4e9506b24d38e38500dd2ec8a714e807b3ce1a93402e2b8ce5deb00ac37500d55e8e80234807c858402f802e08c566288475636700d2ff9e25958007dd192b85602de623e68dd8f7c35800cb3ba068b2e807f2116ea4202dc3d1beeedf00c34900c92974ebee580807419d20a02da1a2a41b45a5433b00c5cf4da9cf58081caa4c19002d7fb1a850fe52032d00c61f3f4293c808324c1239602d5de9bc048828632000c2b969b8924808482787bf602d3c69920a1087a31200c4f9de0ac208085e3d467ec02d1b08cb8b0df4e30500c3593db5409808748de9e5802cf9ed3f8eb984e2f900c66d7f383100088b1a0f00002cd8ef4db9168902ed00c8cd83018e8808a1e2547d602cb81f3400761fc2e100cab5507d2b0008b8e75ab4202c976cf5798d9302d700e6a29a2d68c808d029c3a6202c7664fa6b98e6c2ce01381742d230e808e7aa3305402c544d47f113fc42cc00fa506c76983008ff694e38002c346725d42ecfa2c500e7c3687e04a0091767bc5e002c13dc5eb64a01c2bd00ebba19491230092fa62654602bf2c9bad22dad02ba0104422c0fc8d809482536baa02bd12392d445d142b801312d533460180960e599f7402baee1c2b4a6c4e2b70129492e5bcc900979e7fe3c802b8d2421d16e4d22b601207326cf9da009932d138d402b6b2d17821b5ac2b3011d564e2a21e009acb58bc1802b48d82f6176f0a2b2010e02e4564f4009c6821a8ba02b26703a143833a2b00124876ba22a0809e093757d202b0346f9abc4da02ac0120fb6fc1a79009faea540be02ae0c32ddcd4af82a000f251e5817c680a15876f96c02ac018e43f4df1a283011e6f51e0acf80a306b836b002a9fdfecf91545e2590134ebe65aa6480a4b974cc9802a8137369a63d9823c01222a772774f80a670b8aeba02a63f57e58d0244228011a89ca124bb00a82c8ff08c02a46dad4b3b502821c01142c3bc936180a9ed06c5ba02a29eff8b3fab2c213010d2afbcbcea00abb229827402a0d365a12f585020a01082160fe0c900ad7c049bd0029f0a286f876e8e20101034a89906ba80af4aa4a81c029d43b64609afa01f90100331a112ea00b11e165f32029b7fa597545e061f100f958a615a3e80b2f6669adc0299bf4d622bd4fc1e800f5670a975f700b4d3a25724029800fce2ecaee41e000f444a94b83b00b6b5d6b2b8029644b405f144c81d900f07ff7dc29980b89d10ef4002948bcc4c6484b81d100f133663256c80ba895e71c00292d47262f409281c900f0cb2a702c600bc7accc2f002912007155dc8841c200ef054a3644680be71698fa4028f6e965600fe341ba00f3adce3dbda00c06d42a924028dbe282472af121b300f17135f90a780c26e660592028c120a1f75dc081ac00f03e81657dc00c474e1c04c028a6834748129621a500f6965823a9f80c680c41a4e0288bf08923f54ec19e00fd5535f470000c8921b7a960287183d8cb409e21980104054f8ec3c80caa8f66e88028573fbbc6c9c1c191010d5899d15b400ccc563aa5a0283d1810c9ab2ec18b011636f67d27d00cee77209760282318fa5a85af6184011c2b3f197db80d10f308ee6028094bd4be6ba1817e0121217945d4580d33cae65ba027efa8ec8262180178012750476cb9580d56ffae174027d6267a49715b41720135d89d560be00d7a9257e78027bca78b85f835216c013bffd99092f80d9e83de274027a36e99473d092166014ccfbd00c1200dc2d53dcd00278a2fca261e5881610165c64cb69a880de7877671e02770f3bda19bf6a15b0171837265c7a00e0c9b8a588027580f40e332a9e15601769026f52ec80e32127e7420273f68942b5c49015001a3ed3fd004000e57ed5a70202726429d81dc40214b01a5f4375093e80e7e2d28b6c0270deb706859c0c14601bc50ef9bf3380ea4d2f678c026f56475e9e34f014101b16569a0d5f00ecbdfd3b4c026dd8625c236f3413c01a7d517e0c1000ef354d33ec026c5c6a38eae396137019ec695f044b00f1b330ac78026ae2a0eea0c5cc132019495c5428ba00f437b92e4402696b64fcb5b7b212d018c2b1bbbec900f6c2f8716c0267f5f1fb2aa4a21280182fb5dba38c80f955005d46026682e942b854f2123
def sign17Hull : Hull := (.fork 695 (.fork 428 (.fork 347 (rays sign17Word 4 0 12) (rays sign17Word 4 12 13)) (.fork 522 (rays sign17Word 4 25 12) (rays sign17Word 4 37 13))) (.fork 980 (.fork 786 (rays sign17Word 4 50 12) (rays sign17Word 4 62 13)) (.fork 1199 (rays sign17Word 4 75 12) (rays sign17Word 4 87 13))))
def sign17 := row (curveM 128 290 sign17Head sign17Hull) 1501
private theorem sign17Valid : RangeCost.check 128 1092 sign17Grid sign17Hull = true := by decide +kernel

def key17Grid := grid Nat.mul 18447261662779191468 546 key15 key15
def key17Head := early 0xe4c574b0e49e9eb0e477b2a0e450b060e42997c0e40268b0e3db2300e3b3c6a0e38c5360e364c920e33d27b0e3156f00e2ed9ed0e2c5b720e29db7b0e275a060e24d7120e22529a0e1fcc9d0e1d451a0e1abc0b0e1831710e15a5480e13178d0e10883e0e0df7590e0b64da0e08d0c00e063b070e03a3ac0e010aad0dfe70080dfbd3b80df935bd0df696120df3f4b50df151a40deeacda0dec06550de95e120de6b40f0de408470de15ab80ddeab480ddbfa0a0dd947020dd6922a0dd3db7e0dd122fa0dce689b0dcbac5c0dc8ee3a0dc62e300dc36c3b0dc0a8580dbde2810dbb1ab50db850ee0db585290db2b7620dafe7970dad15c10daa41de0da76bea0da493e10da1b9be0d9edd7e0d9bff1d0d991e960d963be50d9357050d906ff40d8d86ab0d8a9b270d87ad620d84bd5a0d81cb080d7ed6680d7bdf750d78e62b0d75ea850d72ec7d0d6fec0e0d6ce9350d69e3e90d66dc280d63d1eb0d60c52d0d5db5e80d5aa3600d578e300d5476900d515c740d4e3fd20d4b209f0d47fed00d44da5d0d41b33d0d3e89660d3b5cd00d382d730d34fb470d31c6440d2e8e630d2b539c0d2815e70d24d53e0d2191990d1e4af10d1b013d0d17b4760d1464950d1111920d0dbb650d0a62050d07056d0d03a5910d00426c0cfcdbf40cf972200cf604e80cf294440cef20290ceba8900ce82d6e0ce4aebb0ce12c6c0cdda6780cda1cd60cd68f7a0cd2fe5b0ccf696e0ccbd0a80cc834000cc493690cc0eed90cbd46440cb9999f0cb5e8dd0cb233f30cae7ad50caabd760ca6fbc90ca335c10c9f6b520c9b9c6d0c97c9060c93f10e0c9014780c8c33340c884d340c8462690c8072c30c7c7e340c7884aa0c7486150c7082660c6c798a0c686b710c6458090c603f400c5c21030c57fd400c53d3e30c4fa4d90c4b700d0c47356c0c42f4df0c3eae520c3a61ae0c360ede0c31b5ca0c2d565a0c28f0770c2484080c2010f40c1b97200c1716730c128ed20c0e00200c096a380c04cd080c0028730bfb7c590bf6c89b0bf20d170bed49ad0be87e390be3aa990bdeceaa0bd9ea450bd4fd460bd007850bcb08da0bc6011c0bc0f0210bbbd5bd0bb6b1c30bb184060bac4c550ba70a7f0ba1be520b9c679a0b9706210b9199b00b8c220d0b869efd0b8110430b7b75a00b75ced40b701b990b6a5bac0b648ec20b5eb4920b58ccce0b52d7250b4cd3450b46c0d60b409f800b3a6ee50b342ea40b2dde590b277d9b0b210bfc0b1a890c0b13f4550b0d4d5a0b06939b0affc6920af8e5b20af1f0680aeae61b0ae3c6280adc8fd20ad542230acddce50ac65f480abec8750ab7178e0aaf4ba90aa763d40a9f5f0e0a973c4c0a8efa6e0a8698490a7e149c0a756e150a6ca3490a63b2b80a5a9ac70a5159be0a47edc90a3e54ed0a348d0d0a2a93e20a2066f50a16039d0a0b66f80a008de209f574f309ea186f09de743e09d283e309c6426809b9aa4f09acb57f099f5d28099199a60983625e0974ad8e0965701709559d350945262a0933f9c7092203d8090f2c5908fb568f08e65f7d08d01bee08b855ac089ec751088315e90864c6b908432e43081d51bf07f1ad2b07bdacf9077c85a707228d760689519c
def key17Word := 0x6aa4351e2c12038a551ace0a1edc37c78a85dec65dd072856070bda00393c5fdc0301ec0d55e3bf157da5c70791e35fb3661839d500dba321ea5ac0cd559da765ad081f8cf44b03403a6f38ddece1e8aab8b962c68f459307efa78f9c45b03b0b0c203cc1e700dfbc9b3abf457a07b46ad558e0d03ba87eeb3d81e55a5fcf685b61e561075bc4a8fb27083c4795930641e3b7a129dcf0ab454907204f88d467103ce854773901e21776c9bd2c0c853106e8c2229638303d8ac00321a1e07a759ec88538651906b2b88449ca003e2edcadd4c1dee063d2ff0f28a50206a22c6f14faf83ed4aefa4f01dd48d893b7c66d04ec067dd2dd90c1a83f7c3b779541dbb48efbcc472644d60688fc7e790ca8402586c0d441da22765352ecd2a4c0064424240f7d3840d0957d8141d89488ab98ba5184ab067d1f8d562540417d6c617aa1d7076ffce577154496064b76d5284148422c102d2941d57ee8e5efa66a2482066bf95b453f3042dc85ada1c1d3f7c54135c5ae246e068880f3a45ca8438ed1bcc621d273843e07582ae45a06bee8c6636e484442f9416841d0f17fbe1014a7444706fb4557eaa54844f9012f6c21cf720f6c5ad7f4e434072898c428f0a845b0ee87eaa1cdf57a1fe808348422078fc74bca8f08466ac6595521cc7a8c95d57c88c4100814642165c35047268dbf98c1cb01bb2b8f40ea63fe085115a3e2751047e449e44261c98c848d02e92fa3ed08a8a842aa72d848a3fffea321c819632e507a6b23dc0919ca8d979b984965b553f4e1c6a84ec9b6ec6723cb099e8b99e2d6384a296f377f81c5395dc520adcca3bb09c106848206e04aef330abe41c3ce661eaa9a23e3ab096fe2ff3d97f04bb7063d85a1c267ca4b9319c2e39b0919e1943d83e04c80ee4e29c1c103c76fbb4751238b08d281fb1a69e84d4cf0c9a4e1bfa20f1e368069e37b0893bc4b9740204e1b134bbea1be42b29d6453d7c36c085fc988fa9e384eeb5b7f3361bce59b16a323f5035d08309ea79386184fbdcf1ddc01bb8ae37e34bfdf234e07fb72eb7fbc10509273f0d661ba32a7f0923165233f07d01a31b40fa051694fd0ae01b8dca5840d3c30833107ba8bafcf0e28524268a58541b788a9af48390b232307b5700d0459a8531dc4673ec1b636b9b5e7d82d0315079b2c4618abd853fb691da781b4e76f8ea6de9fa3080766160235989054db5ce0a141b39ac0386a68a3e2fb079f4930d0e6d855bda5d84da1b24e6d603e5ad9e2ee07a40d1c27033056a24a3d3921b104bb35c0117002e307bff457584ca8578950588721afbbe663ef2f81a2d808e7732ea9ec805872be841de1ae6fd920a5d0cd42cf0c8f5e89bcae08595e9b2ad3a1ad17c67a41831cc2cc0a08d38e0033e05a4cecc89b41abd7abcdf7027042c609401ab07ac3605b3db9eab241aa9106892d42cd22be0958cec98401205c31092fcee1a9453e29b2b071e2ba0a3a4767f14dc05d26e1484e61a7f3ccc2d9cea842b80bea478e640ae85e1f48f664a1a69c424f4a117682b70b9f8c4f7a74005f1a470e4b21a54988df03156c22b60b500fa4426ce86017e2767141a3f481844371f8c2b40b2f2827b3781061182227ad21a29bf52679dffd62b20a955460ac6018621b0d2d6c61a142a8e857ca0b62b00b5015e35803a06320aaa5e5a19fe2877df0669502ac0b9e3ad0bf4bd0642901c24ac19e870035c727b6229f0914e78bd6a2b8653419c6fba19d43ab7a6cf52162800af0367fab53386641fa0bb9019c01ba19be9ad122550c066ff46c8de86752a9fbd8619aced9746f442f02390b5c592d67a15868663116780199aa437fc5d8d382250b043743cbd038697c96eeb40198879c77c458ad821a0accb4117704a86a95e32bdb4197668c7ef59593a2100a96be836ce0a06bb21d89a5a196475b47fc84ee82070a5482ad8ba3186cd14dd86a21952a3db56b9c5ce1ff0a1a19b9246ed86df37bfd5601940eda67e00538e1f60a04415fc6f5906f18aff2a44192f4bb186ba62981ee09dbc22a6579507040f1c7d60191dcb90b211eb481e609b2f2d5253a98716c49a1eb0190c683f3d12394c1dd09c616e1e90d38729abfbb9ae18fb1289942103b81d5097fe9fce77cb073cc5c658f418e9ef1deccb48dc1ce0987daf3c43fc0750128069e218d8d46cbf1639201c6096452711b0ea876392b1c05218c7e00dac0e9f801bf094390245ca16077746e39a5418b706de4dd332f01b70968e274ba6cd878b2fa0a3f018a636f736dd45d81b009840d652308f879f4d74fafc18958468c7f5aa8c1a909ee8a211f8bf87b3a0ee32f01884d8ff4c6b9a801a209cf529ff68ea87c82a9b58ce187469dd2aefc2ae19b09c78ef28eaca07dceb0cf71218640efe4015c42a1940a21c4369f84d87f1e2d519a61853b57e6cf919f618e0a73a3f21cdaa8807128751ec1843775fbf36b79e1870a907810ccf81081c7ab8bac818335fc73d21343a1810b29044ad983188321bfffcbc18234217475bf1e817a0b88e76d6e5b60847f6f5520a18134b08c86803581740bda0d5535936085e0c328ae618036fd57f49f47816e0c33498abd2b188745c5311ae17f3aa7e9543088a1680cbc054257427088ae7f3ef3417e3f0ff61057a5e1630d1fdd00310ce08a1afb3cf0817d4580ae460b54815d0dd93ba7e494308b8b43303dc17c4c0b232fc8c441570eb423ba0d0e108cff6138be817b53740d9ce863c1520ef03220f5eec88e775f9155e17a5ec0ac16006ac14c10c67f91eeac788ff348902ee17965019a4aec43614710e44bd8384cd0917326a704c178737ce28a1b4701421114eff86119d092f704636ce177830b7b178d7c413d10b05031f90fa8947eec6f20c1769674301d0643213810459d8fd0afd0960ae990492175ab6b2d6e208ca1330fe805c0488650979b06a9ca0174c1a256e3f129612e0f851ad1eab868992f4ebb8ee173d9605feb7b2201290f430fd28297a89ac7cce2d86172f20ad997b5fb2124
def key17Hull : Hull := (.fork 695 (.fork 425 (.fork 349 (rays key17Word 4 0 12) (rays key17Word 4 12 12)) (.fork 519 (rays key17Word 4 24 12) (rays key17Word 4 36 13))) (.fork 971 (.fork 789 (rays key17Word 4 49 12) (rays key17Word 4 61 12)) (.fork 1195 (rays key17Word 4 73 12) (rays key17Word 4 85 13))))
def key17 := row (curveM 128 290 key17Head key17Hull) 1501
private theorem key17Valid : RangeCost.check 128 1092 key17Grid key17Hull = true := by decide +kernel

private def skip128 (T : ℕ) := Nat.land (Nat.shiftRight 0x14ea34f66b2c9146621067e3c9d0d96730970ab4ea2cf669280e03a00 (9*((T-1)/12))) 511
private def batch128D0 := Packed.price 128 Pair.gf128 skip128 sign7Grid
private def batch128G1 := Packed.join sign7Grid key7Grid
private def batch128D1 := Packed.price 128 Pair.gf128 skip128 batch128G1
private def batch128G2 := Packed.join batch128G1 sign16Grid
private def batch128D2 := Packed.price 128 Pair.gf128 skip128 batch128G2
private def batch128G3 := Packed.join batch128G2 key16Grid
private def batch128D3 := Packed.price 128 Pair.gf128 skip128 batch128G3
private def batch128G4 := Packed.join batch128G3 sign17Grid
private def batch128D4 := Packed.price 128 Pair.gf128 skip128 batch128G4
private def batch128G5 := Packed.join batch128G4 key17Grid
private def batch128D5 := Packed.price 128 Pair.gf128 skip128 batch128G5

private theorem batch128At1 :
    Packed.aligned sign7Grid key7Grid = true ∧
    Packed.aligned batch128G1 sign16Grid = true ∧
    Packed.aligned batch128G2 key16Grid = true ∧
    Packed.aligned batch128G3 sign17Grid = true ∧
    Packed.aligned batch128G4 key17Grid = true ∧
    segment (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch128D5)))))) sign7Head 145 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch128D5)))))) key7Head 145 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch128D5))))) sign16Head 145 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high batch128D5)))) key16Head 145 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high batch128D5))) sign17Head 145 1 = true ∧
    segment (Packed.rounded (Packed.low batch128D5)) key17Head 145 1 = true := by decide +kernel

private theorem batch128At146 :
    segment (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch128D5)))))) sign7Head 145 146 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch128D5)))))) key7Head 145 146 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch128D5))))) sign16Head 145 146 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high batch128D5)))) key16Head 145 146 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high batch128D5))) sign17Head 145 146 = true ∧
    segment (Packed.rounded (Packed.low batch128D5)) key17Head 145 146 = true := by decide +kernel
private theorem batch128Split1 :
    Packed.high batch128D1 = batch128D0 ∧
    Packed.low batch128D1 = Packed.price 128 Pair.gf128 skip128 key7Grid :=
  Packed.split_price _ _ _ (l:=sign7Grid) (r:=key7Grid) (batch128At1.1)
private theorem batch128Split2 :
    Packed.high batch128D2 = batch128D1 ∧
    Packed.low batch128D2 = Packed.price 128 Pair.gf128 skip128 sign16Grid :=
  Packed.split_price _ _ _ (l:=batch128G1) (r:=sign16Grid) (batch128At1.2.1)
private theorem batch128Split3 :
    Packed.high batch128D3 = batch128D2 ∧
    Packed.low batch128D3 = Packed.price 128 Pair.gf128 skip128 key16Grid :=
  Packed.split_price _ _ _ (l:=batch128G2) (r:=key16Grid) (batch128At1.2.2.1)
private theorem batch128Split4 :
    Packed.high batch128D4 = batch128D3 ∧
    Packed.low batch128D4 = Packed.price 128 Pair.gf128 skip128 sign17Grid :=
  Packed.split_price _ _ _ (l:=batch128G3) (r:=sign17Grid) (batch128At1.2.2.2.1)
private theorem batch128Split5 :
    Packed.high batch128D5 = batch128D4 ∧
    Packed.low batch128D5 = Packed.price 128 Pair.gf128 skip128 key17Grid :=
  Packed.split_price _ _ _ (l:=batch128G4) (r:=key17Grid) (batch128At1.2.2.2.2.1)

private theorem sign7Prefix : Interval (Packed.rounded (Packed.price 128 Pair.gf128 skip128 sign7Grid)) sign7Head 1 291 := by
  have h : Interval (Packed.rounded (Packed.high (Packed.high (Packed.high (Packed.high (Packed.high batch128D5)))))) sign7Head 1 291 :=
    (Interval.link (Interval.check (a:=1) (b:=146) batch128At1.2.2.2.2.2.1)
      (Interval.check (a:=146) (b:=291) batch128At146.1))
  simp only [batch128Split5.1, batch128Split4.1, batch128Split3.1, batch128Split2.1, batch128Split1.1, batch128D0] at h
  exact h

private theorem key7Prefix : Interval (Packed.rounded (Packed.price 128 Pair.gf128 skip128 key7Grid)) key7Head 1 291 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high (Packed.high batch128D5)))))) key7Head 1 291 :=
    (Interval.link (Interval.check (a:=1) (b:=146) batch128At1.2.2.2.2.2.2.1)
      (Interval.check (a:=146) (b:=291) batch128At146.2.1))
  simp only [batch128Split5.1, batch128Split4.1, batch128Split3.1, batch128Split2.1, batch128Split1.2] at h
  exact h

private theorem sign16Prefix : Interval (Packed.rounded (Packed.price 128 Pair.gf128 skip128 sign16Grid)) sign16Head 1 291 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high (Packed.high batch128D5))))) sign16Head 1 291 :=
    (Interval.link (Interval.check (a:=1) (b:=146) batch128At1.2.2.2.2.2.2.2.1)
      (Interval.check (a:=146) (b:=291) batch128At146.2.2.1))
  simp only [batch128Split5.1, batch128Split4.1, batch128Split3.1, batch128Split2.2] at h
  exact h

private theorem key16Prefix : Interval (Packed.rounded (Packed.price 128 Pair.gf128 skip128 key16Grid)) key16Head 1 291 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high batch128D5)))) key16Head 1 291 :=
    (Interval.link (Interval.check (a:=1) (b:=146) batch128At1.2.2.2.2.2.2.2.2.1)
      (Interval.check (a:=146) (b:=291) batch128At146.2.2.2.1))
  simp only [batch128Split5.1, batch128Split4.1, batch128Split3.2] at h
  exact h

private theorem sign17Prefix : Interval (Packed.rounded (Packed.price 128 Pair.gf128 skip128 sign17Grid)) sign17Head 1 291 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high batch128D5))) sign17Head 1 291 :=
    (Interval.link (Interval.check (a:=1) (b:=146) batch128At1.2.2.2.2.2.2.2.2.2.1)
      (Interval.check (a:=146) (b:=291) batch128At146.2.2.2.2.1))
  simp only [batch128Split5.1, batch128Split4.2] at h
  exact h

private theorem key17Prefix : Interval (Packed.rounded (Packed.price 128 Pair.gf128 skip128 key17Grid)) key17Head 1 291 := by
  have h : Interval (Packed.rounded (Packed.low batch128D5)) key17Head 1 291 :=
    (Interval.link (Interval.check (a:=1) (b:=146) batch128At1.2.2.2.2.2.2.2.2.2.2)
      (Interval.check (a:=146) (b:=291) batch128At146.2.2.2.2.2))
  simp only [batch128Split5.2] at h
  exact h

theorem sign7_ok : Table (zR 3744996) t7 sign7 := by
  refine Table.trimmed (C:=546) (k:=290) (n:=1501) sign6_ok sign6_ok (zR_one _) zS_rate.1
    (by decide : 0 < 128) (by decide) rfl rfl (by decide) Pair.gf128_ok Pair.gf128_len (by decide) sign7Valid skip128 ?_
  exact fun i hi hu => sign7Prefix i hi (Nat.lt_succ_of_le hu)

theorem key7_ok : Table (zR 395263) t7 key7 := by
  refine Table.trimmed (C:=546) (k:=290) (n:=1501) key6_ok key6_ok (zR_one _) zK_rate.1
    (by decide : 0 < 128) (by decide) rfl rfl (by decide) Pair.gf128_ok Pair.gf128_len (by decide) key7Valid skip128 ?_
  exact fun i hi hu => key7Prefix i hi (Nat.lt_succ_of_le hu)

theorem sign16_ok : Table (zR 3744996) t16 sign16 := by
  refine Table.trimmed (C:=546) (k:=290) (n:=1501) sign12_ok sign15_ok (zR_one _) zS_rate.1
    (by decide : 0 < 128) (by decide) rfl rfl (by decide) Pair.gf128_ok Pair.gf128_len (by decide) sign16Valid skip128 ?_
  exact fun i hi hu => sign16Prefix i hi (Nat.lt_succ_of_le hu)

theorem key16_ok : Table (zR 395263) t16 key16 := by
  refine Table.trimmed (C:=546) (k:=290) (n:=1501) key12_ok key15_ok (zR_one _) zK_rate.1
    (by decide : 0 < 128) (by decide) rfl rfl (by decide) Pair.gf128_ok Pair.gf128_len (by decide) key16Valid skip128 ?_
  exact fun i hi hu => key16Prefix i hi (Nat.lt_succ_of_le hu)

theorem sign17_ok : Table (zR 3744996) t17 sign17 := by
  refine Table.trimmed (C:=546) (k:=290) (n:=1501) sign15_ok sign15_ok (zR_one _) zS_rate.1
    (by decide : 0 < 128) (by decide) rfl rfl (by decide) Pair.gf128_ok Pair.gf128_len (by decide) sign17Valid skip128 ?_
  exact fun i hi hu => sign17Prefix i hi (Nat.lt_succ_of_le hu)

theorem key17_ok : Table (zR 395263) t17 key17 := by
  refine Table.trimmed (C:=546) (k:=290) (n:=1501) key15_ok key15_ok (zR_one _) zK_rate.1
    (by decide : 0 < 128) (by decide) rfl rfl (by decide) Pair.gf128_ok Pair.gf128_len (by decide) key17Valid skip128 ?_
  exact fun i hi hu => key17Prefix i hi (Nat.lt_succ_of_le hu)

/-! Joint prefix checks at modulus 256. -/

def sign8Grid := grid Nat.mul 18446798701602677395 1501 sign7 sign7
def sign8Head := early 0x523066905225f9a0521b82d0521101d05206765051fbe03051f13f1051e692c051dbdb0051d117a051c6487051bb6d4051b085d051a59210519a91c0518f84b051846ad0517943e0516e0fc05162ce4051577f50514c22a05140b83051353fc05129b920511e2440511280d05106cec050fb0de050ef3df050e35ed050d7705050cb724050bf646050b3468050a71870509ada00508e8b0050822b205075ba3050693800505ca450504ffee05043476050367cd050299f60501caf90500facf0500297304ff56e104fe831304fdae0404fcd7af04fc000f04fb271f04fa4cd904f9713904f8943804f7b5d204f6d60104f5f4bf04f5120604f42dd104f3481804f260d704f1780604f08d9e04efa19a04eeb3f104edc49d04ecd39704ebe0d704eaec5404e9f60804e8fdea04e803f104e7081504e60a4d04e50a8f04e408d304e3050e04e1ff3604e0f74204dfed2504dee0d604ddd24904dcc17104dbae4404da98b504d980b604d8663a04d7493304d6299304d5074c04d3e24e04d2ba8804d18feb04d0626604cf31e704cdfe5b04ccc7b004cb8dd104ca50aa04c9102604c7cc2e04c684ab04c5398504c3eaa304c297eb04c1414104bfe68804be87a204bd247104bbbcd304ba50a604b8dfc604b76a0e04b5ef5504b46f7304b2ea3a04b15f7d04afcf0c04ae38b304ac9c3c04aaf96d04a9500a04a79fd304a5e88404a429d304a2637504a09516049ebe5f049cdef4049af66f0499046704970866049501f20492f0840490d38c048eaa6d048c747f048a31080487df3e04857e4704830d3004808aef047df65e047b4e3a047891170475bd610472d152046fcaec046ca7e8046965ad0466014204627742045ec3a8045ae1be0456cbed04527b7d044de8440449082d0443ce8e043e2b31043808cb04314a9a0429c853042146df04176a1c040b957903fc9ddc03e7b1b703c2ce64
def sign8Word := 0x7071ac3df6d801cca0b35140d92eae62e161e87c5c00acd0e20245c00336f57b6560c08c635b40fd09f78900b44f7058bd10033f880a03e0c02f57218397d14adf00b9fe52add92803483174c940bfd2e25e8bf6970ab100c4a5bd669cc00350f1f8ab60bf76f0e2aca445aa8400c8e952d757700359c9d34280bf1ba6cc7e20012a5800dcb54d0e5fe00362b942cb40bec0b0a7f8a9b3ea2d00e6d1eaef9690036bc0862820be666ea44624378a0200f22d3f9288700374dfdce340be0cb2fa77538749d800e232b48daab0037e17873060bdb3f73a3c85c189af00e0d8b88741b0038767c5ee40bd5b8921a95206c98600d550a622af500390d0daa8c0bd03d921b7e61dc95d00d0968b6f9c48039a53079aa0bcac8f9418c503e93700cb1faf06521003a3ee8faf00bc55ddf17fe4b4c90f00c4ac03c2fb2803ada3b68380bbffacfe16283288ea00c29d8cb891c003b772c06a40bba9fbe3ea262ce8c400bc2a0418763803c15bf26b60bb54d64cea174c08a100bec3f725883003cb5f924740bb0014dfddf238487c00b8e2e85ba48803d57de67800baabecdc8f2ad2285a00b7a8aae2aa3803dfb7363400ba5829f5d8b9e2e83800bb9fd80f11d803ea0bc96f40ba04bc1937ce7d281800c11cfe2b6af003f47be8ddc0b9b1a8ccb946d8e7fa00c448e32b4c8803ff07ddf580b95ee4287339a587de00c8dc71f863700409aff2f020b90c5e3ac6030da7c300ced6deaac85004147472cd60b8ba06d013279d07aa00ed3ba4c55550041f55a954e0b8676ddd99a44e879201079f636c4c58042a53e31880b814df84cd074d277f01131160c7c2a804356f6d7620b7c2771f3e5e11676d011048534888d80440a8969a20b7702e212506a8075c01123a68570a50044bffad8120b71db43ee24954274b01241d23861f3004577501fa80b6cae36106f0b8e73a010f1d71a21e88046308e4aa80b678ab10d783aea72700f982202074d0046ebba70c60b6268cd87d824d271200f201fc32e7e0047a8d9b74a0b5d47a84d6898a46fa00f1d4b21877f004867f151340b582c1eb698f4ce6dd01054b216bcec004929067f620b5314748ea725566c0010ffcd9782558049ec1e90b60b4e0918b3f47eb66a0012069e62b5aa004ab13ee2380b49071254e8ed3468101255411d534b004b786cdf3e0b4412f7fcc7bee06620137fa6dc081e804c41ae01920b3f2750bf77c080642012fe3ff63767004d0d07d1980b3a4ea651b39fcc622011db90db4dcb004dda7fe6720b3584956cad02a4603010771497a9fe804eaa1be62e0b30c74b20df73725e400ffb13c5d5d1804f7be185ea0b2c10f95b0eb34a5c800ffc57443cae00504fd689fa0b27626b810d1cb05ad00fcc4fa013b800512600c6160b22bf88dd48ce0059100f693c2071980051fe661d7c0b1e285e4f83f42a57500edfb6014dd40052d90c83200b199ce497d4b84055a00e686497c94d8053b5f9f9d40b151c1945f9b59053f00e7b791eb6bf8054953494700b10a25a62c09f3e52600e1b7b173036805576c275fc0b0c3370030ee92650f00e0ec7f1f08b00565aa9d1e20b07cd3358be853c4f600e153d2baf30805740f0ec120b0370a8df825d6c4de00ed489fb74b98058299e19340aff1a12597331f64c700ea51951b600805914b7bece0afacf985c9a747a4b200f501f3473e0805a024453760af689a25ac2a09449d01013c5a6bd87805af24a5f000af24ac28a0b5f82489010b165b5409c005be4d07aaa0aee138f1c0ff286475011cc99e1cab1005cd9dd51480ae9e0eca311942e4630123ab59ae116005dd1779f780ae5b70ef995b83c4510137bd227b87c805ecba633cc0ae19025797f862043f0144f2ce9860f005fc86fef020add7097f16db01042e0160d657fd6fe8060c7dbc42c0ad9533bbeeb222a41d016d72e097a370061c9f0b8e20ad53f4d674f891a40d0185be0169e3d8062ceb5e57a0ad12df2b737b7e03fd0185ac1cf98e50063d63275340acd286020c573b03ed01749d48b6cd60064e06da66e0ac92cb79970ce4c3dd016fdc698c21f0065ed6ecad60ac533aa4c1f1e6c3cd0162eb62b438f0066fd3d479e0ac1426962b319f23be015cdcbb5894980680fe095b40abd54e326b260a83af0153aa2e5c3b70069256041ee0ab96ded02f22f023a0014cd9c3fe579006a3dc3ed4a0ab58ba9fb572dba391014596485d437006b59134d1a0ab1af37b8a19fa4383013de2d6e1ec2006c77562b3e0aadd81491ef32123750137f50bb4ad1006d9894665c0aaa0615ebed828c3670131cf86f4f21006ebcd5f2180aa6395426281ea8359012fef58406b1806fe422d74a0aa270ea6637b60034c0129aec00023b80710e8334340a9eaec93488246033f012473443cf2280723bff3cc00a9af1983a2516cc33201219bd11616880736c9f3ab80a9739054dbfe2983250124c8ff130d38074a06b8e000a9383f9aa01cd7e318011cb0c2e86d38075d76cacd20a8fd6ef6a188fe430c012189bc7f17e007711ab23f60a8c2b8c67b6f4183000123aef9b716280784f2f97020a8885f2fb2b67f42f40121affa5372580799002c0960a84e63658ff04742e801243a3aca1ae007ad42d72980a814a541f699b062dd012956d8931e1007c1bb896760a7db29b548ce2942d1012abd463e178007d66ad2d5e0a7a2099aaae31242c60131451d72b7b807eb51450820a769225c8cfab1e2bb0132afd72a81d808006f7315a0a7309941a7e5f342b0013aabbc5e8cc00815c5f19de0a6f842e2e710ff42a60146bc03651ae0082b5556cce0a6c0242394f825e29b014c835aeffc5008411e3a5f20a688698c66c52c029101553e605d402008572135a580a650eadef026120287016140cfe44fc0086d5ee38a00a619a6e5886143027d016ac7162ae2300883d7e09380a5e2b4d27572b64273017f165dd85858089a8ccaea60a5abdcdc381d66e26a018c7efa58713008b17e425ce0a5756773e670bcc2600199706487896808c8ace86340a53f37848a3fba225701b5f93cdf9da808e019602460a5090e43bb7606c24e01c9eae049e41808f7c44e7a20a4d34a780d8326424501dfb0b92668d8090fae59f620a49dc157d78da8a23d01f66e0c4d5a800927d82ae620a46876d717cbad6234020d76144d1c700940426b58a0a4336b79464790422b02306858f942480958edc721a0a3fe7144edb5ce222302242233b6cb880971daebdf60a3ca74b50a123bc21b02175fbdf38c18098b0a88ff20a396bedd6495ce4213020c5a2fc474b009a47d4fc1e0a363451ff7496f020a01ffffd20feaa009be33f34140a33013955f6da8c20301f6b0d33d528809d82f2874a0a2fd18702ad1e821fb01ebb37a83bfb009f26fa635e0a2ca6559d8207081f301e3beb47382a00a0cf6254680a297e7df46e67da1eb01d791214bee880a27c36054a0a265bbd4037122a1e401cec661cb9a100a42d8140040a233c281ba83f161dc01ca3d55c88e580a5e34fee060a201f70e1b0602e1d501c2ba708524a80a79dae18820a1d077649ec9fdc1ce01b823bbbdb3d00a95ca7e8c40a19f41ade87db101c701b43897a1e4700ab2049a8880a16e3032fe2befc1c001ac36812113980ace89fc24a0a13d6c03c61c6921b901a7b9426eae580aeb5b6c1a60a10cd7453c327fc1b301a14da5eeb1780b0879b53ac0a0dc868e2cebf701ac019bff21c6b6800b25e5a47360a0ac6e2dacfb2e21a6019b12e84b0a200b43a008d4a0a07c80028adf4e819f019514a63e00200b61a9b396e0a04ce1a21ff47f41990193ec98a4c5d80b8003782080a01d6bbcde990f01930193a433a5a7600b9eae2c0ba09fee2ce0377558618d0191fc2cfb77780bbdaaa72bc09fbf2f7c882424418701933ef4866b180bdcf9c394409f905fae04cc078181018a8200a406d80bfc9c5d9de09f61f16a9f3455217b0186b644713fb80c1c9353ece09f33a4ed454878c176018ab327e7e8c00c3cdf8777609f056aefe29e29c1700195f5501790600c7e7b35d4e09ea95ac07bd0aa0167018e2f7cb050800c9fcc7e64809e7bb5a0833b9c016202a77b31be7fa80d289365ce609dbe67ec3946df215b0228de5f0cad580d6f1eb4e9209d62dc6ad4494b81540235a7408637600ddbb74134e09cd461c6028422a150025947f1a74c100e4bbda6a4c09c427250ea10b2614d023d309a028f280e71dcf5b6809c127256c1145ac14702a30c12c735c80e9861ed9b209be091f00e1a38814301f98fe642a2800ebf4d9d6a209bb45b2d1a5f6341360200b2afbd0f980ee6a1170e009b8792dcd6e2a4e12502289769a1ef480f0e5d6f4b809b5b65a0d6d92ea11b026fbffc9456280f3683bdc9a09b2fa96e5bd619e112029ca2548598080f5f151d19209b04e282ee4b3e210b02c994b9d8a9100f8812aabc209ada7a55aac17fa10602e0b5de10a1f80fb17d872e209ab0a66f2cb4460102030e243cd015180fdb56d5ec009a86ab4701350200fe032b6614348f3810059fbd7be09a5d1f093aa54880fb037418b4b20a88105b850089409a0a4fdac435ac80f403861f2bf7dfa8108723b88ac099e1731291fabc60f003776f8ef43bb810b336c276e099b9492d6a9c3860ec035bcab5da1638110cbea8098099697b85d7d211c0e6034f9bc5277138113a35f9c9a09941d5bbdc0a57c0e2033fba0d1d6ca811682689b920991a6b6688b68080df0334dbd02eee501196919b288098f31cde12678440db0328b440dbb17011c57874c66098cbffbd4f16f060d80319ea570df5b811f4dc60a88098a51c3c11e5b200d503106e988253501224beac5500987e4ff8072b3460d202f9d38f1fbdc0128603aa8d6098314ceb9ea518a0cc02e674a434326012e95221c38097e4ed696a96c1a0c602dcb24b4959e8131bc0521da097bf00d0715b2ba0c302d45fd5367918134eb4fda360979939b5da3a0620c002ca7d1e76ba901382318af2809773a37f893a3dc0bd02b8059e6baf4013eac7f81ba09728f209632ae6a0b802b215d207f5c8141fe4b806a09703cbe129dde9e0b502ad7bf5a754b8148bc8978c0096b9e028a3816be0b0
def sign8Hull : Hull := (.fork 756 (.fork 397 (.fork 254 (.fork 213 (rays sign8Word 4 0 10) (rays sign8Word 4 10 10)) (.fork 333 (rays sign8Word 4 20 10) (rays sign8Word 4 30 11))) (.fork 547 (.fork 462 (rays sign8Word 4 41 10) (rays sign8Word 4 51 11)) (.fork 637 (rays sign8Word 4 62 10) (rays sign8Word 4 72 11)))) (.fork 1508 (.fork 1037 (.fork 885 (rays sign8Word 4 83 10) (rays sign8Word 4 93 10)) (.fork 1223 (rays sign8Word 4 103 10) (rays sign8Word 4 113 11))) (.fork 2042 (.fork 1810 (rays sign8Word 4 124 10) (rays sign8Word 4 134 11)) (.fork 2397 (rays sign8Word 4 145 10) (rays sign8Word 4 155 11)))))
def sign8 := row (curveM 256 173 sign8Head sign8Hull) 7260
private theorem sign8Valid : RangeCost.check 256 3002 sign8Grid sign8Hull = true := by decide +kernel

def key8Grid := grid Nat.mul 18447261662779191468 1501 key7 key7
def key8Head := early 0x3505c51e34fe76e734f721ee34efc5fd34e862e434e0f87334d9868034d20ce034ca8b6c34c3020034bb707634b3d6b034ac348834a489e4349cd6a434951aaa348d55db3485881a347db14c3475d156346de81c3465f583345df96d3455f3bf344de45c3445cb26343da80034357acb342d436a342501bb341cb59f34145ef5340bfd9c3403917033fb1a4f33f2981633ea0a9f33e171c533d8cd6233d01d4f33c7616333be997733b5c56133ace4f533a3f767339afcec3391f5d23388e1dc337fc0d23376927b336d569e33640d06335ab57933514fbf3347dba1333e58e63334c754332b26af332176be3317b741330de7fb330408ac32fa191232f018ea32e607f132dbe5df32d1b26c32c76d4e32bd163932b2acde32a830ee329da2163293000032884a58327d80c13272a2e13267b059325ca8c732518bc7324658f2323b0fdd322fb01b3224393b3218aac7320d04493201454431f56d3931e97ba331dd6ffa31d149b031c5083431b8aaf031ac3148319f9a9a3192e6413186138f317921d1316c104e315ede4531518aed3144157931367d103128c0d1311adfd5310cd92930feabd030f056c530e1d8f330d3313f30c45e7e30b55f7830a632e83096d77930874bc830778e5f30679db73057783630471c2d303687d73025b9583014aebb300365ef2ff1dcc72fe010f82fce00142fbba7872fa9049a2f9614682f82d3df2f6f3fbc2f5b54802f470e712f3269a72f1d61e22f07f2942ef216dc2edbc9782ec504be2eadc2932e95fc582e7daade2e64c6572e4b463e2e3121432e164d2f2dfabec62dde69a02dc13fff2da332972d8430572d6426122d42fe2f2d20a02b2cfcefe32cd7cd4f2cb113b82c8897ca2c5e26ab2c31840a2c02677f2bd079032b9b4bfa2b62580d2b24eea72ae22ac92a98d7332a4742f829eaf38729800c8729000017285e4d06277cd7da25f11599
def key8Word := 0x57470e551ad78165936d980e8f2569797424f6bbc5c07d7e5ddbbad58264e81680687db0e262807145b17d607e0868bb8ee0026b4a8167147d6b55d96c91ac10aea0838a948569ec0271bdf2c0287d2633b29de34d82aba08cba5e91d04d82784297f22a7ce185053e1dc712a8a091b67ed56cdd027ed89edcb07c9d61e5d0e2ff72a5b09f43fd81b6b482858035d9a87c599b3d21b6ae30a2d0a47a17981865028c398bbe987c166f48e33afa04a000b52918ccf897829304cfddea7bd38dcb0e4082fa9d40abbbc8fe9b098299e232083a7b918f8ee74305949a80a9ac66856cc282a0d1e28da67b4fe9fad1d1e5b297e0a038c761edf402a7d4123f207b0edf91d288799a95309c4ab3a1d24a02aee8f26fca7ace2fee02f0d93e92a0973ec405ca2602b610b4f64a7a8dffff0ddc51e4901093219ad7518982bd4b8c2e327a4e3ad71ee2e5808da090bf08ab336402c499aaf9587a0ee3e9a54d6c288b208de05bc274a882cbfb44c14879cffbb35f7a20f088d08937bc5f4e5502d3708d78a2799185ec622531fa868089179aac3eb282daf9b99c90795364e4fb8a5ae884408612bde30b6182e296fe36327915aee5cb29962c822089f7717c1c2402ea4890dc1878d83040e0de2ba88010918d5c37314882f20ea7b3ba789ae7ca99cdee847e30916fe99803cd82f9e97972f0785df652b069d4f47c709184fd1816328301d93d6178782136b8764917707ac0a995af92a3578309de2b5a7c77e4386f9940f0627940c322e0fc77938311f87bce1877a7390fd5eadedc77f0ce84d466199d831a2867c2ea776a67116925852e76d0cc025581e27903226e28d79e772dbf2d6a5f5e4c75b0cf0e285a8df7032ac9f9448876f0f1500d9984be74a0cf8edac8ee6603333c13dd4076b425dcad8953d07370bfb1693cf823033bc4b4123a7677a0db3a67244e7240b8e15d5c22c383446415f26c763b10b4b74ee20a70e0b0808cfdc379834d1a762cf475fec7c2000cc0c06f40ad65c6aaeb198355e81212c275c2d6cc4a301c1a6d50b1d0a0a66804035ecd27984a75874abec48c6dbc6b40c2f0cf45e1f60367c9f55736754c17d16142521c6930d8278be4f97d8370deba902075115dab6011fb246730e7e83273ceae837a0bb72c4c74d746e12a8ef2d86520e91692bf17f28383512bbf6e749df95f202bb6ea6320e0cfbfe33c55038caf59896e746563ae89aaf8846120d6764531cdf5839626827832742d748286ead8625f10cafef81bcc6d839fb6e9297473f6283fae5a1f265d10bd1383378e6403a960d0ec8e73bf7d475bf915765b20b47fe6f3832f83b3247dc45c73894c4d703546305940b2ae36bc542203bd02346914735378885043567257a0b0bd3f18cb9883c6fa3a4a2e731e2bf11a05626655e0ae068c9b69a103d10cd5904a72e96bcbce1642a25420a953047210f903db3a4d1f2272b53defd3bb695c5260a831d234929d03e582e8977672818739c5592fd250c0a5dfb2cdddf183efe6f0590a724e483291c033d44f30a67a2f5aa84883fa66ad84a4721b6f59770e16d44db0aa68f874de0104050269fe0671e905ec19d1622c4c30aef135c3577c040fba706e0271b70809a355b6804ac0b15fd5fdc074841a8f0c447e71857afb7addeb144960bae37f08592f84258089ba8a71542f2284382a6a4810c227b5ab558f84308f35d47c71234597aef5195446e0caddf7d1aeba843bbb5e640870f2aa80fa56f8de45a0d974f3d2b2fe044705520a6a70c248326043b3f64480e1676643ff3e04526d603a8670924cb1cf637dc44360ed8ce8cb3ed9045df3d93b2470628ca864d64eba4240fa3a6e0ff2f40469990e291870331361150cb0ce41310c5ed1fbbe2a04755d50f9867003cd2350c78a08402115596e0299c2048140f47c206fd4f2f095b940463f11174141ca1cca048d444c5d6c6fa67cba075763ec3e110ffd095d0ef2049967ad29106f7874d2a9adf1e03d110732442fbeee84a5ab6c4c2a6f4abcae88becae23c1100be501875ea84b20fe017a06f1d4292ddb7b2503b10fa574e6d1bef04be955fc28a6ef010e540d1e1323a10f3f24599ed8c84cb3c436c926ec32529e3a73ef23920ede90d6f254984d804e420606e967eea2c7e31ee3830e7190dffa06704e4ef9bd60c6e6a213906d10e7e3750e4fb9fb76bea84f1fcc5759e6e3df5c9514a8b8c3660e1336bd45ef184ff2cbcd9846e1214f160947f8e3580da7338189bc8050c7fded11e6de6839636cbb65834a0d885e4af40a08519f689234c6dbb2216cd3724a233d0d2efe0d690a10527911a91006d90115f5ea22b7432f0d5007cc1523105354ff2d7da6d6523827f0a5a023220d27003a1080485433372b4c66d3a89a1500f30203150cec9975c6a9785513bfbe6aa6d10345253466fd23080d0c496c1c514055f69f131126ce6088d559b18cc2fc0d11e8f1b71f9056dbdb65eec6cbc221c38539fbe2f00cf892f4af5e0057c37b045406c928253c7ea5bdc2e30cfd9327f19cb858ad844c5fa6c69188e7f20cf562d80d5c47643f9e305999fdad2b66c3fd5c07c428dfc2cc0d4612adca8a685a88eda6f946c16ed57be0a3dde2c10dc04eaea0f4605b7a5acb6146bee1bec42f9ea202b50e034ecf8524205c6e4bbd7fa6bc594efab899ff02aa0e331849bbb6485d64c73223a6b9d4c018a155ea829f0e729f5fb10e005e5dd3effec6b753aabb5faf5702950e981bf1360c285f5978cfd426b4d6866e9db6e8a28a0fd5edfbdaec206057bcbca926b25896e6457cb782800fdce776f7eef06158a6b3f5a6afe306253eef80c276108d508338a2f8625c3dc5d5a6ad6e433b5fcf23426c1108ee92fd0160636289153aa6aafdd2627a28c2a26212109c327073a8646b8fd81e06a88e815a6f5892a25912bc67215166e065775957b3c6a62414d493db29824f1309f3912303186685ecf09da6a3be603c046e35e2461492acf9354c88679752131f66a15706f0f2a335e23d15704adfd61dd868ab904352669ef5a14296cd46a234167c73e2d99e5069c2af195b469c969c9267a6b7222b17df74cabcd5506adcb6419ee69a3976ec6b3ed2622318e02976b10f686bf9ad7cf8a697e0ea389d4670a21a181ed8983773f06d199ca0f0a69592c2afce5321221217ba110bcefe706e3c8b97f34693465a27b98d0e820a171663f5b807306f628261888690fe4b7bd9a5aa620116ac3df3482b00708b89128ca68eb87193d1f20be1f91635bc322278a071b7a7d568e68c761f67d34ac5c1f115b3ade269afe072e6e6ea4cc68a37019cddd91f81ea153cbe5f900b2074194ea7684687fb007e72627ae1e214d4a0827ea0a0754ee77926c685c1bf1702cbe3a1da148521ec2c8b587687b9e269e6838b4a97d51afb81d31411a898e0918877c3ce7cc5c68158617093dd3d41cc13b8d7a80a450079032df8bd467f281ea244ca2361c4136303acd1da387a45e11dff467cfacba821335b21bd1332af58792fb87b8bf0cba4a67acfd90e325ed161b712bda7dccfe6107cd565f86e6678a8fbc71396a961b012df2ccac3be187e2249b304e6768293ebdcbd2b41a9127443132144307f72a52237a6746166f9bc801241a212189fd729bdf080c681853da67242b86ba40d2dc19c1214ef72d0afc8821de833f6667025b18f6904f6819611cb8e0e5054d08378e29f2ba66e0c749c7cc775418f121c842b1dd8c884d77a50d4266bf3cb0581443c418911b27087cffee08639b8ec566669e0be65303bfe618311e9dad3c3ff40879fa82ecca667ce01af4983ee017d11d63385421f40890951ef498665bf11a43e86b5c17711a997a72393c08a76c01f1d0663b2f32fcb6381e1721219e9b38015c88be7fcca1ac661a6b896964a49c16c1204d7948aee288d5d1216e0665f9dde323747cac16811de5f9d8e26e88ed60a471d865d96e284fd599541631f01b00b98112894e198cfb9265533b528f74961215b18eb2b5148ed2897ffc40a12e651281290bde1040154190fa626646fe89ccc781269864adccc8874750581501a796379356b68a1bff87a5cc644699ea809e10c014d194dd238b4b198a36f4dbba326424a1fb7256e20a1471df0b19e003610a5232135978640158523ff30b18143167489b19a8950a6db7ee37bc63e21ee0fdab76b4136168ad4533d6d78a89872e085263c29860d07145d01241887be281e9ab8aa5a096831463a3666b532774dc1191b3264c74bacb0ac204ed69c86384b6586e90432c1101d0b790adff4e8adeb4fa8d8e63669d6dfd8f2cb610a1ea8b4b15bf948afbb187d45e6348d8049e98254210521217a39251600b18fb613e96632b086c21cf550a101224270ad693928b369354ec94630db463f9e3da2a0fd24112e5e9a1018b547a33246262f056d2b08994140f925ed62c42c1be8b72b0ce576e62d317b6e044e1de0f627b2094c3c3268b9137fb285862b5fe718c8a34b80f227dba2f8d919f0bb0109070c462996db6207f3db20ee272d1da90f0b60bcf3b674748627d36e36a3502dc0eb268fe15c8aaf78beeb95b055c62611f75652e23c20e725e7c52cc1c638c0e8b494d6c62452df6daab7c360e42551b04f1447e0c2eb21210e662295b68a2aa0ee00e0249e086e85dbd0c4f2e97966a620db3555ec1f0ae0dd241ac4d2efd310c7001be7ffc61f221b615316c520da2390c0b0980510c912c6dd15261d6b454520dddfc0d6231f0ee653ffe8cb2af8ef62c61bb632a49f182e80d32269b46c4d71b0cd48c0dc8be61a044c9d644e8580d021e61417eec250cf6c2d8982c61853bb99b9918820cd217e71203135c8d1954e02f18616a4d45a3c056e40ca20f1542bdd3568d3c4317da42614f898d7be7f4cc0c720ae2246879b28d5f8e756f346134d3d3eb0c72780c420441196e5df80d8337f15308611a490bc6245c0c0c11fdca453258da8da74086813c60ffde476541b6460be1f26b4a5fb9ed0dcba932929660e5a715267958580bb1f1886713996c0df072f5c41e60cb659ab90837f40b81e91efdffee028e159ed2fe2a60b1626d5ca3bc500b51e6aa3299a3f10e3b2dcfdb7c60976710f7d18bde0b31de7802c891b68e6120f4b070607da1bd2e099d0a0b0
def key8Hull : Hull := (.fork 705 (.fork 364 (.fork 235 (.fork 202 (rays key8Word 4 0 10) (rays key8Word 4 10 10)) (.fork 281 (rays key8Word 4 20 10) (rays key8Word 4 30 11))) (.fork 505 (.fork 425 (rays key8Word 4 41 10) (rays key8Word 4 51 11)) (.fork 591 (rays key8Word 4 62 10) (rays key8Word 4 72 11)))) (.fork 1458 (.fork 993 (.fork 829 (rays key8Word 4 83 10) (rays key8Word 4 93 11)) (.fork 1174 (rays key8Word 4 104 10) (rays key8Word 4 114 11))) (.fork 2019 (.fork 1780 (rays key8Word 4 125 10) (rays key8Word 4 135 11)) (.fork 2387 (rays key8Word 4 146 10) (rays key8Word 4 156 11)))))
def key8 := row (curveM 256 173 key8Head key8Hull) 7260
private theorem key8Valid : RangeCost.check 256 3002 key8Grid key8Hull = true := by decide +kernel

def sign18Grid := grid Nat.mul 18446798701602677395 1501 sign16 sign17
def sign18Head := early 0x38d0afb038c6c58038bcd21038b2d53038a8ce90389ebdf03894a310388a7dc038804dd038761310386bcd3038617c2038571fb0384cb7b0384244003837c470382d38d03822a1103817fd00380d4c8038028f6037f7c58037eceeb037e20ae037d719e037cc1b8037c10f9037b5f60037aacea0379f9930379455a0378903b0377da340377234103766b600375b28e0374f8c703743e080373824f0372c598037207df037149210370895a036fc888036f0698036e438f036d7f74036cba41036bf3f2036b2c81036a63eb03699a2b0368cf3b03680317036735ba03666720036597440364c6200363f3af03631fed03624ad40361745f03609c88035fc349035ee89d035e0c7e035d2ee5035c4fcd035b6f2e035a8d030359a9450358c3ec0357dcf10356f44e035609fa03551dee035430210353408c03524f2603515be6035066c3034f6fb5034e76b0034d7bad034c7ea0034b7f7f034a7e3f03497ad60348753703476d5703466329034556a0034447b10343364c0342226403410bea033ff2d0033ed705033db87a033c971d033b72dd033a4ba80339216a0337f4110336c38803358fba0334589003331df30331dfcb03309e00032f5877032e0f14032cc1bc032b704f032a1aae0328c0b90327624e0325ff470324977e03232acd0321b90803204203031ec58f031d437b031bbb93031a2d9f031899640316fea503155d200313b48d031204a303104d12030e8d84030cc5a0030af50203091b43030737f203054a95030352a903014fa002ff40e002fd25c202fafd8f02f8c78002f682ba02f42e4d02f1c92f02ef523a02ecc82802ea298b02e774cb02e4a81902e1c16b02debe6a02db9c6902d8585c02d4eea702d15b1202cd989a02c9a13e02c56db202c0f4f702bc2bc802b703b702b169e002ab44c902a470d7029cb9f30293cf2a02892769027bbe04026921f40248c08c
def sign18Word := 0x6c5c99547c2801c3583baf80a48024eb2495873c5c00a08bcb95a5f8031e0f8444008cc01335649be2b7a800a9988454e4e803265fada4c08c64c9c8d51a312aff00aea60f433848032ec6021e808c0a271a2d4f892ad000b4f4c1f60dc0033742bccee08bb011f6a711544aa200c3c7a37033b0033fd61971208b566ec4e3fa028a7500c81da1d2b600034880545fc08afd8528d97514aa4800d6b1964f6228035141aa96208aa50258fe4473ea1d00e9536ab45748035a1a59b2608a4cfcd84076c689f200e7b9c1ae117803630a9ff70089f5d5906b6a2269c800de04b2726890036c12bc4c40899f5e8c880adc499e00d7cc6f304da8037532ee428089496697665e6b297500cf36137e6868037e6b76134088f40656324551e94d00c934ff2c39d80387bc94a380889f256e8aa231692600c1b50332b6200391268b8540884ad5bf443dd4c8ff00bc51a8793f28039aa99cf96087f70403606c1ae8d900badd5c40732003a4460bf16087a3a8f60bb89ce8b400b8967d953c7003adfc1c11408750d308f48224c88f00b58912566e2003b7cc11b18086fe7f1bff99aae86c00b3418958f06003c1b631e0c086aca2a0ff7fd9a84900b5627f914a6803cbbac265e0865b25a8efd50d682800b5ed60eade2003d5da09c1a0860a15d3a62562a80800bd62a87a437803e0144f310085b93e5b97d12c87eb00c3497ede87b003ea69daaee08568b2ea77779647cf00c0adff3ca1c803f4daf4f62085188670631a8ca7b500d0eaa97b69f003ff67e7836084c83db1d9e039479c00ee957230a720040a10fc97808477cb9d2ff2096787010fe29c6603d00414d67f3920842741a85aa7d2e774010e6af364c578041fb8bb372083d733bad06325276201134df6b08708042ab7fd2a608386fbf7387336a7500119016ebb8aa00435d49278408336b7b3f2a326e73d0100e4f7e6af9004410ec9544082e6f0154afa2f872a00f8f80b7fef40044c66f0c28082970536be195a071400ee48446ed2300457dd5899e082476962bca3c2c6fb00ea4c5ded804804637251864081f828d4de3581c6df00efcbe4105790046f262d0a6081a9593b6deda766c000fe5c71dfa790047af93d8280815b0c6632e1b8c6a0011a0565802c080486ebd626a0810d36301cc09d8680012953659131900492fe4b0c6080c036b88e1cd9266101221e06ce5e28049f30f129e080743c9c2deeb80642012321fa08064004ab841e57c08028cb6451d1c32624011d67ce2a132804b7f82953607fde22bf7e9efd2606011345297031b004c48d69c1a07f94422e6b190165e80106b97c3b9f4804d1443831007f4b268487730845c900f618cc335d2804de1cee1c407f02d06404bf1025ac00ef749826c57804eb17e5eca07ebafec99f413b659000e9458f03551804f8357afc807e73bf2947c169e57600e60000a708680505760999e07e2d0ef7815bdde55c00e6d5970d27300512d9ef08e07de6f33b3db73a854100db23e8fd71300520618986607da1adf28f495a652700df826f9ce110052e0d384a807d5cc7f4a77629650e00dc3a75241850053bdd5b8b607d188cf020a6d144f600dce0e75edce80549d2547f807cd4cb344c32fdc4df00e18625609be00557ec8560e07c918bd8c600ef04c800ea91bf95aa2005662c516f407c4ebf181107c064b200ebd05ec49c200574921cf3207c0c8ed68d7a98a49d00f2e323173b0805831e4d40607bcab8e467718fc48900fa9a8c0aa0300591d148b9207b894e14527291a47601164a2e53d67005a0ab76d0807b47fac3dc99510463011a8242101a2805afad400d607b07685169841d4451012915d0ef71c805bed70e0da07ac70b65f3f073443f013a2ad696847005ce294b88807a870445825655842e015202220fb2b005dda46452007a473c73480fc5e41d01582915db43c005ed48c55da07a081714bb7545440c017bc610de3b0005fd16dcc16079c8d55799b278a3fc0173fc2cbc2398060d0f19b8c0798a99e15115db23ec016e4379c66098061d31eca820794cb3142927bf43dc0160bf2838db08062d7fc71f40790f47367e4c6623cc015d8fa0474f38063df91bdd0078d20bff5f9961e3bc014f9b686e4778064e9e5ed2007895581f268c95a3ad014aba8bfca3d0065f700524407858d65f06cd77e39e0143af68c0c68006706e853200781cb9d28f9250a38f013b0c464e15c006819a56954077e0f7a81c204e038101358e56d003f00692f3f226e077a5844c6c725ae372012e16a020937806a47bd20200776a6bf8b8cd26c365012a0e6a3b944006b632718760772f9ea546e3a0835701222ed7b0c41806c8184d60e076f5338ae855ab2349012225d5150ab006da2de384a076baff208cab13233c011b2f17cffb2806ec73b338c0768139ce34d58d032f011d7a3a6fcb2006feea3d16c07647a149a684e443220118fea99c1380071192030f00760e78306119332315011a81d51cf7e807246b886c8075d586c8953268030901130ba84a74e807377751d860759d0bde23c7e882fc01128395b9d5a0074ab5e55d607564c2e76e858762f10117b867699af8075e27ca6bc0752cb4c3b7b62002e5011a971a2af2180771cd89dce074f4fd706507c1c2d9011aed8c4fc6980785a7adf74074bd9eadcea37942ce0121abca8217c00799b6c271e07486739117067502c201296659bddd4807adfb547880744f909e42aab982b7012f274758e08007c275f2af2074190285ce7f3e22ac012d756ed1fae807d7272d366073e2dbfac8cb3622a201341bed3640a807ec0f95af0073acdfbf65bfa48297013fca4e24819808012fbf3e407377185ffcadb5828d01495a0a1f4e880816883e91a07341a2397511326283014f21aea744c8082c19a9e340730c83ed7d188bc279015f32181e9be00841e498fda072d78337ed3d63826f0181374b6972280857e9a5406072a282521c2a932265017bbcf2244948086e2969a3c0726e6484bde935e25c018c7bbda60ee00884a482bd80723a334850d2aee25301a86d461d22c0089b5b8ec4e0720619d292516c824901b859fcbc5aa008b24f2d970071d27380811b68224001d82998f1a6b008c98000bb40719ed09bf4cac6423801e0e3a638b83008e0eeab67e0716bcc67a6c6a5a22f020bcd7c40183008f89bd2866071387fa7edb896022702134b9e9fdb080910881cb7e07106027abeebd6021e020bbb31cc58e00928b43259e070d403faaeddeb421601fc85ae06f490094120bd8ae070a26ace625aa6c20d01f715012a35b80959ce6a2f007070ea377ddfbd420501ebddff6ffce80972bde5f4e0703fc77c48b17001fd01e33955476b20098befe05a20700ed97195d932a1f501d770aef8f2c809a5650ab0806fde3df3bacec761ee01ce204dff15a009bf1e1822606fadd673d9ccd861e601c735adc5024809d91bbdb8206f7da8c41462b6c1de01babaf733e64009f35eb25cc06f4dd01654a82721d701b7fad831f0f80a0de7aee3206f1e1258e9dc62c1d001a856cd3d42180a28b76e0ae06eeec594a2a58801c901a74c738008100a43ceac85c06ebf7dbea8d14ec1c2019f7211ac20f80a5f2e28fc806e908ff42b9124a1bb0196d293e7e9600a7ad6a414806e61e248a83420c1b40194aaea1de2300a96c8e074c06e3358c6efaba261ad018e753db497600ab305a2cb606e051aa8369de901a7018c5c607985700acf8db1d2e06dd70a9bdc403f61a00188411627b3000aec61d657c06da93cd428a065a19a0188df0a6886a80b0982db3e006d7b9a4929620fc19401831bec2908a80b26f18d86c06d4e4a5a1e7407c18d0183968dc012800b44aebc55806d211f008a35f30187017c141aebf0480b62bb38f6806cf44b6f6a2bddc181017f397c0447c80b8117d6e3c06cc788ec98ce60617b017cce138daee80b9fc56bcb806c9b127ffbbd81e176017e937658aca80bbec4cf95a06c6ebcde34d9ec017001830f4bffcc600bfdbc6eb5c06c1680566e736c2167017898811de0300c1db66532606beac30e2c21ffe1620281ed9f25d5400ca0fbe13ba06b3533bf961b5e415b0207e3f04a76f00ce4b04408806add67b2ec72b4c154021cfea44157300d70618e1bc06a2669e12e7d60c14f022994af7839e00db86dd2006069c934d4a916be214b025115c15230780ddd044c3080699a58dfd193a44146021ca8a3965c300e01fc57a660696d3c579f8eec014001ec04c42372f80e2756f890206942238ac7a556012f01ed01592550400e4d1535d1c06917e55bc9eb9d21210217f2aacf99880e7338190c0068edf00f30fea481170259c7a41e34100e99c0aea44068c46be28e0a69a10f028a7b7c5a63c80ec0b005cb60689b9715ac3722410a02b1ec0670afb80ee807308580687337b904983b210502d5a228aa45a80f0fc743b1a0684b1eb341f50fa1010304dae26af3900f37f15710e0682306f904b951e0fd0324d91e7101700f6086854e8067fb59af50bb9f40f90336dffed700a80f8987ec076067d410c2e8841c60f50365f2fde51cc00fb2f6abd22067ac7df1efaa6220f2034ab1bbe36b20100720c807c0675fca373758cec0eb0331b6b92f3fc0105d0e1b54a06713cb060a1551e0e40326a77fc17cb01088b0eb9da066ee0d0aa304f920e0030ff7c9cc0ad810e154d8fea066a31d45d4cfc220da0303905fb388c8110e5865ec00667deedc5bf02620d602f84caf8877c0113bd3fc51406658e9e582adedc0d302eac17dd30b101169c8dc478066341b20c5efb520d002da32024c4ab011c7238a010065eadab95fd9fa20ca02c0dc92b7f9c8122672b3332065a2702ab2402920c402b81fed97a8f01287c0d30220655a72c241ecbb40be02a57f862f077812b92ad534e06536ece3e87b2c80bb029b965340fb0012eb189cc2e06513707834745600b8029a4ed10c6650135084fd27e064ccacce5d1b0360b3028213c94ce6a81384065fcb0064a9e8096f299260b0
def sign18Hull : Hull := (.fork 764 (.fork 404 (.fork 261 (.fork 214 (rays sign18Word 4 0 10) (rays sign18Word 4 10 10)) (.fork 340 (rays sign18Word 4 20 10) (rays sign18Word 4 30 10))) (.fork 551 (.fork 471 (rays sign18Word 4 40 10) (rays sign18Word 4 50 10)) (.fork 643 (rays sign18Word 4 60 10) (rays sign18Word 4 70 11)))) (.fork 1542 (.fork 1053 (.fork 897 (rays sign18Word 4 81 10) (rays sign18Word 4 91 10)) (.fork 1247 (rays sign18Word 4 101 10) (rays sign18Word 4 111 11))) (.fork 2056 (.fork 1834 (rays sign18Word 4 122 10) (rays sign18Word 4 132 10)) (.fork 2421 (rays sign18Word 4 142 10) (rays sign18Word 4 152 11)))))
def sign18 := row (curveM 256 173 sign18Head sign18Hull) 7260
private theorem sign18Valid : RangeCost.check 256 3002 sign18Grid sign18Hull = true := by decide +kernel

def key18Grid := grid Nat.mul 18447261662779191468 1501 key16 key17
def key18Head := early 0x23b1291b23aa8ffe23a3f0e4239d4b9e2396a000238fede22389351a23827585237baf002374e168236e0c9d2367308423604cfc235961ed23526f3c234b74cc23447286233d685123365616232f3bbb232819292320ee472319bafc23127f2f230b3ac62303eda822fc97bb22f538e522edd10922e6600c22dee5d322d7623f22cfd53322c83e9222c09e3b22b8f41122b13ff222a981be22a1b9532299e68e2292094e228a216d22822ec7227a313722722802226a135c2261f38d2259c85e2251919e22494f1c224100a42238a60722303f132227cb98221f4b632216be43220e240522057c7521fcc75f21f4048d21eb33c921e254da21d9678621d06b9421c760c821be46e221b51da421abe4cd21a29c1a21994347218fda0d21866024217cd5422173391b21698b5f215fcbbf2155f9e8214c158421421e3b213813b3212df58e2123c36e21197cee210f21aa2104b13820fa2b2b20ef8f1520e4dc8120da12f920cf31ff20c4391520b927b920adfd6220a2b98320975b8b208be2e220804eed20749f092068d28e205ce8ce2050e1142044baa3203874b9202c0e8a201f87422012de07200611f31ff922171fec0d7a1fded3181fd171e31fc3e8bf1fb636831fa859fa1f9a51de1f8c1cdd1f7db9901f6f26811f6062271f516ae51f423f051f32dcbd1f23422a1f136d4d1f035c0b1ef30c281ee27b481ed1a6e81ec08c601eaf28db1e9d79531e8b7a8c1e7929271e6681741e537f831e401f1b1e2c5bb21e1830631e0397e51dee8c841dd9080b1dc303be1dac78461d955d9b1d7daaf11d65569c1d4c55ef1d329d191d181ef41cfcccd61ce0964d1cc368cf1ca52f5c1c85d1d81c6534da1c4339021c1fb94c1bfa8a531bd378ab1baa46ad1b7ea97d1b5044dd1b1ea52f1ae936a21aaf37a81a6fa3691a290d8819d9614e197d6379190f9c9b1885aa6917c6b16e167bad98
def key18Word := 0x4fff689874d4014e678ea952690778c13123e8f1c5c0726feffba8bf023747c1c3b2592e97c5bc5308b17de07558812e0f6a023d30811dbc58ee27a036db8ed8aec077ef69f6f37702432902760c58ae332ccfc49f46abb0829de2749b118249316fd1f2586e96912cdf9ac8a8b088f64591675f824f49f3a6ce582f823486cb27b6a5b092b655b6d7ca025572b8db3657f0d5c2d69ac246a2d099fe5bacf43f025babeac82a57b2a6efce6f678a9ff0a8ea20ba32100261f5b53a405774cbe64015ad7a9d30a02843aa9d9b8268504472dc5737c2cc73fef5dc9a709c7c64b6f79d026ebbc5296456fb16e0703e01e497c0944d6b53e48c827538648c7e56bef1b23235fde09510912d5580fd65027bc650434a568324ad696bf83a92808cb57ecb67eb828265b66eaa5647d13e594ed6b48fe087b700359610828916c5aa7c560ce6848c065ae48d708620ca21417b028fd9ad0eee55d25ffe0e2f09f28af0803c436942238296ae9c31c255984d0d1d18bf6a88907f24cfd3824b029d95c3279e555e914d6a59a3c886307e52d7765c3882a48f52855e552531e8befa4bac84007d938e2d233582ab9b7b616e54ec2bd2337de01e81d082072c7fd99502b2ba6f551e54b35f937060a0cc7fd0846d67c0a0cb02b9ec607e02547adc662c83fb047df084845b4d5e8c82c131817f54544296b465b7a3e67c308e151f16a19302c88a058354540a5ad6a25d06c27a809a8c67a9abc102cff6203cb453d22fbcd4d1cc327900aff6c053bea202d77605e8025399e43ca437c12c77b0c09ca051ad2b82df09eb4d185361a75e5d2f0ede7680c1773b3e9ba902e6b205c0925329a30374b98be07560c0e2b3a4c7bd02ee6e8b254052f1a164bcc145ac7430b4ca1eaad08482f63fb1eda452b9d289c317f2d072f0a513e2ab834082fe25b11d7452822759d25baf1c7190a08de9b1a9ac830620c04b18524a818fe50769ba7000a368e7fe16e1830e3117a1365213174cab3ee57c6e30a4e7c5987895031656efe03a51dc256af02ebe826c20ac72b4e41e23831e92825fe651a598917d69e2f26a10bf61e024255c0326e40910e6516f610006dc37a86800c9bcdda1b9d5832f4bbe7e6a5139cd2dcadca1006600d3eb5b9556568337c9ddcfbc5104bd80e6c87d1863f0cf82ad93601a83405ea2c9e650d070bea9ec176061f0c851a686819d83490a49d156509cbafc971577da5ff0be10bf395ef60351cd0feb8650699e6acdfa74a45df0b196b2548207835aa732c0a65037186b64ef38685bf0aadbf9474811836398f09d545004fb44e7908fc65a20a737fcf4eccf836ca288744e4fd35133acf4d2425850a4d6670008580375c439e0304fa21913302b22425690a1eb2590f0bb037efe4525324f7160d709552b3c54d09dd65e911b5c838850eb32ec4f412cdce648c84253209b2606e87ff48391bc6da6204f116bc72a08af3651709a47ba63393e839b410eca864ee2117fb22b3a6e4fe098efdecadfa003a4df119ca44eb3253a36c155ea4e609a610ef838f883ae96b9cb9c4e849d635296984c4cd09fb126198ef283b8684bbb124e566efe46fb1e2a4b60a3c83a2c5fba83c2540c85064e28a5e6232f76c44a00a8a6f7b6667403cc5a41fbc04dfb333538380e1448b0ad97513c88fb83d67b32abb64dce1540e266a9da4760b34b8d38c68803e0b725dd804da144a25e550c124630c3331705e4ad03eb0e6397d04d7497e642955a624500cafdc1af37df03f58134a1664d485428e6873fbc43d0d2a58aa49ad704000fe283164d1c5a9c4fd5a99a42b0dba4d3b54408840abab789ca4cf0a0c6c8de049a41a0f303f2d1e44e041581fec8904cc4f3bb6ed37d3c4080fc8339c1b466842066041aa84c99c20df18aad2a3f8101ca374a7384042b6714259a4c6ee4b8b86127263e70fd99b9a12cc58436857c5b544c44734a93d3ff543d60f5f09d0d48708441c18afc484c1a5561bce8bc7e3c60f1545bdfe85c044d1b8f19944bf06f60eb7c1dba3b60e860d63fd77e045893d8972e4bc6e0308bbc7c8c3a60e2efb0ae540f04642ab82e184b9d85204a0dd8283970debc2ade8529046fe07f6e944b746a2cdc93913e3880d78afdff7863047bb580c2664b4b9b6c35fb84543790d29e664accf70487aa0f6f184b2306f73a1f68c236a0cc4ccd632f1f8493be7f98424afab8248c00c34035c0ccc1d98d9ab0849ff32641da4ad28f8e930c7a1e34e0ca904dc423a804ac4859528a4aaab0b30fa4833c3400c67a6a7e7e1284b8be6f96124a8318b44b47701c3320c4086ae8ee7984c555c0bfa44a5bb983d6e1a1623250bfc507ba5eb404d20ea56c4e4a349ede8d9bb8103180c049cd1a3c1b04dee97725704a0daf22a897cc1830b0c023127e01e184ebe690632a49e6fe57ff5dd1ca2fe0bbe74c79cd0484f9064c8ede49c09b83628f56d02f10bdb4538c77ab8506490805b2499a5a8c3726ba582e50bd17f011aa770513af201b1849745f916e022dea2d90c0db8b01ab41852138f31b62494e8c9d2c565d5a2cd0c4880f209b85052ee6e04e564928f4109d82558c2c20c9d3b201a65c053cb947f9d249038e8950040eee2b60cc9444f40154054ab08b646e48de6b63ff3d97482ab0d19301adc5768558cd0cd82648b977ff7b56b9862a00d13b3ce18f7605670f2fa5124894d098aa8c0bdc2950d7bf549fbe4b857577582420487045238541342228b0e58b96122efe058405ebb9d6484bd2c89578b7b22800e9659f846e928592bb50d91c4827bdbd20b034122760ed3683e295a685a197ef060a4803ddf790f2c67026c10142b38efd4885b09c2ed8c647dff1b79720ba9a2621056e17264d3085bfc87a005e47bc78d740d94b3025811396bbb44e6485cf1d3b45b647990b511983cc6024f11bf0961ba7e385de9ade8e704775e7a9c1a3618424512b063d691dbe85ee41d0dfec4752daa67adef90e23c13df586829d6a85fe12806242472feff84a5a45642331546a7a0efcc1060e0d5c634a470d27549f97a07022a15aed6fec37fd861e32d559aa46eacf280f6687ac222169c3dc70bbf1862e835ce7f046c88488a97b8faa219162151582ed8f863eff65dfb046a6c69f007038a02111594e1fabbadb864fa76444b046853f24ce985e8e2081521188f679e786607bcd50124663e2dea7bc1b0e20014df598c03e9b06717d1773944642ab374e3b1b281f814534f3db13738682abba5cca4621b6fcbd2c3ba21f013f4e0ff3deb30694082ef86e4600e72a4e0037ac1e8136cba6372f4686a592ef75b045e0523a37e163ca1e0131c9c3d15b3406b74c77499645bfde488f8d9dc41d812ad1ac3c8c2206c93543325c459fa1a74117fd8a1d11269a87a35e9106db4dd13ae4457f87c266a11ab41ca1226c41066c8b06ed96a0be2c455f9c7c4c823efa1c211dde1545a2ad870010326ad2453fe039caf4b52e1bb11535381702758712bb08469a452061a1cbbfa3e41b4113313773fe5a072597a5b2024500f54ca77f335e1ad10ed5436dd1448738a68f6bde44e1be7a3096e1001a710b31da114e9d874be84b94fe44c2b173cecf68f81a010caa8ceabe66075f5d61b3e244a3bb4fce420b4a1991041b89f20ca78773065ab86e448519cc7ca580001931027f59db932a8786e3c0ffb04466862120e3cefc18d103804bc9840a079af62057b0444814842462d6f418610509b82a0f1307af3e0603464429caf5b3a03dce1800fdf53995e52507c3bc00bdfa440bcdfb10fd007a17a0ff49797cd27407d870a0bff643edd47154e69ac4175106056a4fdab507ed5c77c1f643cfeb56290a733616f109146bf3c01988028019015243b22b3ba9522d8616a10ae7b2e8ef760817dc1944024394859cd91fe64a165104df687aba31882d710edcb8437718958111f5941601e39f41c655ef886f8ba67c0e431a3078da6d49b615b1768108a6c3d4889cc536b89a42df9d0f2ad38f6215616f049b44e3a988e263bed9404284586416e17e0815117e68121e3e76892a350d99204226c9c7a288adc814d17115bc9544858942a59b12ba4207e29ba1b4feaa1481b5fea38b4434895b5754b04241e7d3891fe0da6214314e0fe90ec01509744ae83cc441cb3bf7fde7f6be138144205de7fb8d098d810552bc41aeb2747624197a12515a40b340d75109a6fa5d60ee41926a46e0970a5811b18a8010f1ae5989c0b7a3af4641765cf0c14682361111a6c68e7f865989dab98d63c6415aff9bfd45d6c610b1ca40d38e651d09f500d1877c413fc70152e3578a1061d26570ad386d0a0f8e290b90412526f2ea29608a1011e88bf074be600a2a624ece5a410a72d054e967c60fd1fdb63eaecc4f8a457dffa08240efe3ec13f0138a0f92217d22abe4d10a60e1fa4a3040d539b651812d120f62364b6f8f20db8a7c8eff904c40baeae713568a6a0f224366260bd0fe0a9885d239ce40a0dabb5cd858f40ee238eed1d4d13c0ab4c7371514408749e18f96f8aa0eb23104684c7dc50ad153f4fd4e406dd133494ce32e0e7228416da2fb948aee2cd4dff240547da91ef4b9540e421fef3bac66ca0b0b52a1c248403b49b844a2e6ba0e0218531157dbae0b28c628c6fa402234d9c855ff1a0dd210584a5138490b46883933b8400941adc6289a460d920746bb6945bf0b6499a476ee3ff073a12d8b121c0d61f73bb345e7f18ba1addc28a83fbf3196f330b92c0d01ece218e604fb0bc0b25673c03fa6ca43b30f12e20cc1e7e1754f48db8be009875a4a3f8e6cdec7b531160c91e188df43c42e0bffb44b6de63f7634a766f429be0c61d7df27eefe340c1fb3818c623f5e2a345d29342e0c31d0638dfd9f500c40080ae5da3f4634d408d320760c01caed5871d4fa0c60b2cb02ea3f2e5636ff8df6f80bd1c95567b9c7fa8c81b4a7caf23f16880c9b89a4160ba1b5b541c8c5d38cc4c15af92e3ee787868167e46e0b51b4301d07d9490ce6ce09411c3ed0123954d45e000b2
def key18Hull : Hull := (.fork 717 (.fork 373 (.fork 246 (.fork 208 (rays key18Word 4 0 10) (rays key18Word 4 10 10)) (.fork 323 (rays key18Word 4 20 10) (rays key18Word 4 30 10))) (.fork 512 (.fork 436 (rays key18Word 4 40 10) (rays key18Word 4 50 10)) (.fork 600 (rays key18Word 4 60 10) (rays key18Word 4 70 11)))) (.fork 1471 (.fork 999 (.fork 846 (rays key18Word 4 81 10) (rays key18Word 4 91 10)) (.fork 1184 (rays key18Word 4 101 10) (rays key18Word 4 111 11))) (.fork 2015 (.fork 1792 (rays key18Word 4 122 10) (rays key18Word 4 132 10)) (.fork 2385 (rays key18Word 4 142 10) (rays key18Word 4 152 11)))))
def key18 := row (curveM 256 173 key18Head key18Hull) 7260
private theorem key18Valid : RangeCost.check 256 3002 key18Grid key18Hull = true := by decide +kernel

private def skip256 (T : ℕ) := Nat.land (Nat.shiftRight 0x566953a954620cf47031d60943b9505800 (9*((T-1)/12))) 511
private def batch256D0 := Packed.price 256 Pair.gf256 skip256 sign8Grid
private def batch256G1 := Packed.join sign8Grid key8Grid
private def batch256D1 := Packed.price 256 Pair.gf256 skip256 batch256G1
private def batch256G2 := Packed.join batch256G1 sign18Grid
private def batch256D2 := Packed.price 256 Pair.gf256 skip256 batch256G2
private def batch256G3 := Packed.join batch256G2 key18Grid
private def batch256D3 := Packed.price 256 Pair.gf256 skip256 batch256G3

private theorem batch256At1 :
    Packed.aligned sign8Grid key8Grid = true ∧
    Packed.aligned batch256G1 sign18Grid = true ∧
    Packed.aligned batch256G2 key18Grid = true ∧
    segment (Packed.rounded (Packed.high (Packed.high (Packed.high batch256D3)))) sign8Head 88 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high batch256D3)))) key8Head 88 1 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high batch256D3))) sign18Head 88 1 = true ∧
    segment (Packed.rounded (Packed.low batch256D3)) key18Head 88 1 = true := by decide +kernel

private theorem batch256At89 :
    segment (Packed.rounded (Packed.high (Packed.high (Packed.high batch256D3)))) sign8Head 85 89 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high (Packed.high batch256D3)))) key8Head 85 89 = true ∧
    segment (Packed.rounded (Packed.low (Packed.high batch256D3))) sign18Head 85 89 = true ∧
    segment (Packed.rounded (Packed.low batch256D3)) key18Head 85 89 = true := by decide +kernel
private theorem batch256Split1 :
    Packed.high batch256D1 = batch256D0 ∧
    Packed.low batch256D1 = Packed.price 256 Pair.gf256 skip256 key8Grid :=
  Packed.split_price _ _ _ (l:=sign8Grid) (r:=key8Grid) (batch256At1.1)
private theorem batch256Split2 :
    Packed.high batch256D2 = batch256D1 ∧
    Packed.low batch256D2 = Packed.price 256 Pair.gf256 skip256 sign18Grid :=
  Packed.split_price _ _ _ (l:=batch256G1) (r:=sign18Grid) (batch256At1.2.1)
private theorem batch256Split3 :
    Packed.high batch256D3 = batch256D2 ∧
    Packed.low batch256D3 = Packed.price 256 Pair.gf256 skip256 key18Grid :=
  Packed.split_price _ _ _ (l:=batch256G2) (r:=key18Grid) (batch256At1.2.2.1)

private theorem sign8Prefix : Interval (Packed.rounded (Packed.price 256 Pair.gf256 skip256 sign8Grid)) sign8Head 1 174 := by
  have h : Interval (Packed.rounded (Packed.high (Packed.high (Packed.high batch256D3)))) sign8Head 1 174 :=
    (Interval.link (Interval.check (a:=1) (b:=89) batch256At1.2.2.2.1)
      (Interval.check (a:=89) (b:=174) batch256At89.1))
  simp only [batch256Split3.1, batch256Split2.1, batch256Split1.1, batch256D0] at h
  exact h

private theorem key8Prefix : Interval (Packed.rounded (Packed.price 256 Pair.gf256 skip256 key8Grid)) key8Head 1 174 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high (Packed.high batch256D3)))) key8Head 1 174 :=
    (Interval.link (Interval.check (a:=1) (b:=89) batch256At1.2.2.2.2.1)
      (Interval.check (a:=89) (b:=174) batch256At89.2.1))
  simp only [batch256Split3.1, batch256Split2.1, batch256Split1.2] at h
  exact h

private theorem sign18Prefix : Interval (Packed.rounded (Packed.price 256 Pair.gf256 skip256 sign18Grid)) sign18Head 1 174 := by
  have h : Interval (Packed.rounded (Packed.low (Packed.high batch256D3))) sign18Head 1 174 :=
    (Interval.link (Interval.check (a:=1) (b:=89) batch256At1.2.2.2.2.2.1)
      (Interval.check (a:=89) (b:=174) batch256At89.2.2.1))
  simp only [batch256Split3.1, batch256Split2.2] at h
  exact h

private theorem key18Prefix : Interval (Packed.rounded (Packed.price 256 Pair.gf256 skip256 key18Grid)) key18Head 1 174 := by
  have h : Interval (Packed.rounded (Packed.low batch256D3)) key18Head 1 174 :=
    (Interval.link (Interval.check (a:=1) (b:=89) batch256At1.2.2.2.2.2.2)
      (Interval.check (a:=89) (b:=174) batch256At89.2.2.2))
  simp only [batch256Split3.2] at h
  exact h

theorem sign8_ok : Table (zR 3744996) t8 sign8 := by
  refine Table.trimmed (C:=1501) (k:=173) (n:=7260) sign7_ok sign7_ok (zR_one _) zS_rate.1
    (by decide : 0 < 256) (by decide) rfl rfl (by decide) Pair.gf256_ok Pair.gf256_len (by decide) sign8Valid skip256 ?_
  exact fun i hi hu => sign8Prefix i hi (Nat.lt_succ_of_le hu)

private theorem signLeftMonoP1 : Interval signLeft (later signLeft) 1 385 := .check (by decide +kernel)
private theorem signLeftMonoP385 : Interval signLeft (later signLeft) 385 769 := .check (by decide +kernel)
private theorem signLeftMonoP769 : Interval signLeft (later signLeft) 769 1153 := .check (by decide +kernel)
private theorem signLeftMonoP1153 : Interval signLeft (later signLeft) 1153 1537 := .check (by decide +kernel)
private theorem signLeftMonoP1537 : Interval signLeft (later signLeft) 1537 1921 := .check (by decide +kernel)
private theorem signLeftMonoP1921 : Interval signLeft (later signLeft) 1921 2305 := .check (by decide +kernel)
private theorem signLeftMonoP2305 : Interval signLeft (later signLeft) 2305 2689 := .check (by decide +kernel)
private theorem signLeftMonoP2689 : Interval signLeft (later signLeft) 2689 3073 := .check (by decide +kernel)
private theorem signLeftMonoP3073 : Interval signLeft (later signLeft) 3073 3457 := .check (by decide +kernel)
private theorem signLeftMonoP3457 : Interval signLeft (later signLeft) 3457 3841 := .check (by decide +kernel)
private theorem signLeftMonoP3841 : Interval signLeft (later signLeft) 3841 4225 := .check (by decide +kernel)
private theorem signLeftMonoP4225 : Interval signLeft (later signLeft) 4225 4609 := .check (by decide +kernel)
private theorem signLeftMonoP4609 : Interval signLeft (later signLeft) 4609 4993 := .check (by decide +kernel)
private theorem signLeftMonoP4993 : Interval signLeft (later signLeft) 4993 5377 := .check (by decide +kernel)
private theorem signLeftMonoP5377 : Interval signLeft (later signLeft) 5377 5761 := .check (by decide +kernel)
private theorem signLeftMonoP5761 : Interval signLeft (later signLeft) 5761 6145 := .check (by decide +kernel)
private theorem signLeftMonoP6145 : Interval signLeft (later signLeft) 6145 6529 := .check (by decide +kernel)
private theorem signLeftMonoP6529 : Interval signLeft (later signLeft) 6529 6913 := .check (by decide +kernel)
private theorem signLeftMonoP6913 : Interval signLeft (later signLeft) 6913 7260 := .check (by decide +kernel)
private theorem signLeftMono : Interval signLeft (later signLeft) 1 7260 :=
  ((((signLeftMonoP1.link signLeftMonoP385).link (signLeftMonoP769.link signLeftMonoP1153)).link ((signLeftMonoP1537.link signLeftMonoP1921).link (signLeftMonoP2305.link (signLeftMonoP2689.link signLeftMonoP3073)))).link (((signLeftMonoP3457.link signLeftMonoP3841).link (signLeftMonoP4225.link (signLeftMonoP4609.link signLeftMonoP4993))).link ((signLeftMonoP5377.link signLeftMonoP5761).link (signLeftMonoP6145.link (signLeftMonoP6529.link signLeftMonoP6913)))))


private theorem sign8FaceP1 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 1 385 := .check (by decide +kernel)
private theorem sign8FaceP385 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 385 769 := .check (by decide +kernel)
private theorem sign8FaceP769 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 769 1153 := .check (by decide +kernel)
private theorem sign8FaceP1153 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 1153 1537 := .check (by decide +kernel)
private theorem sign8FaceP1537 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 1537 1921 := .check (by decide +kernel)
private theorem sign8FaceP1921 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 1921 2305 := .check (by decide +kernel)
private theorem sign8FaceP2305 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 2305 2689 := .check (by decide +kernel)
private theorem sign8FaceP2689 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 2689 3073 := .check (by decide +kernel)
private theorem sign8FaceP3073 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 3073 3457 := .check (by decide +kernel)
private theorem sign8FaceP3457 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 3457 3841 := .check (by decide +kernel)
private theorem sign8FaceP3841 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 3841 4225 := .check (by decide +kernel)
private theorem sign8FaceP4225 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 4225 4609 := .check (by decide +kernel)
private theorem sign8FaceP4609 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 4609 4993 := .check (by decide +kernel)
private theorem sign8FaceP4993 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 4993 5377 := .check (by decide +kernel)
private theorem sign8FaceP5377 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 5377 5761 := .check (by decide +kernel)
private theorem sign8FaceP5761 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 5761 6145 := .check (by decide +kernel)
private theorem sign8FaceP6145 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 6145 6529 := .check (by decide +kernel)
private theorem sign8FaceP6529 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 6529 6913 := .check (by decide +kernel)
private theorem sign8FaceP6913 : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 6913 7261 := .check (by decide +kernel)
private theorem sign8Face : Interval (curveM 256 173 sign8Head sign8Hull) signLeft 1 7261 :=
  ((((sign8FaceP1.link sign8FaceP385).link (sign8FaceP769.link sign8FaceP1153)).link ((sign8FaceP1537.link sign8FaceP1921).link (sign8FaceP2305.link (sign8FaceP2689.link sign8FaceP3073)))).link (((sign8FaceP3457.link sign8FaceP3841).link (sign8FaceP4225.link (sign8FaceP4609.link sign8FaceP4993))).link ((sign8FaceP5377.link sign8FaceP5761).link (sign8FaceP6145.link (sign8FaceP6529.link sign8FaceP6913)))))


theorem signLeft_ok : Half (zR 3744996) t8 signLeft :=
  ⟨sign8, sign8_ok, major_face (by decide +kernel) signLeftMono sign8Face⟩

theorem key8_ok : Table (zR 395263) t8 key8 := by
  refine Table.trimmed (C:=1501) (k:=173) (n:=7260) key7_ok key7_ok (zR_one _) zK_rate.1
    (by decide : 0 < 256) (by decide) rfl rfl (by decide) Pair.gf256_ok Pair.gf256_len (by decide) key8Valid skip256 ?_
  exact fun i hi hu => key8Prefix i hi (Nat.lt_succ_of_le hu)

private theorem keyLeftMonoP1 : Interval keyLeft (later keyLeft) 1 385 := .check (by decide +kernel)
private theorem keyLeftMonoP385 : Interval keyLeft (later keyLeft) 385 769 := .check (by decide +kernel)
private theorem keyLeftMonoP769 : Interval keyLeft (later keyLeft) 769 1153 := .check (by decide +kernel)
private theorem keyLeftMonoP1153 : Interval keyLeft (later keyLeft) 1153 1537 := .check (by decide +kernel)
private theorem keyLeftMonoP1537 : Interval keyLeft (later keyLeft) 1537 1921 := .check (by decide +kernel)
private theorem keyLeftMonoP1921 : Interval keyLeft (later keyLeft) 1921 2305 := .check (by decide +kernel)
private theorem keyLeftMonoP2305 : Interval keyLeft (later keyLeft) 2305 2689 := .check (by decide +kernel)
private theorem keyLeftMonoP2689 : Interval keyLeft (later keyLeft) 2689 3073 := .check (by decide +kernel)
private theorem keyLeftMonoP3073 : Interval keyLeft (later keyLeft) 3073 3457 := .check (by decide +kernel)
private theorem keyLeftMonoP3457 : Interval keyLeft (later keyLeft) 3457 3841 := .check (by decide +kernel)
private theorem keyLeftMonoP3841 : Interval keyLeft (later keyLeft) 3841 4225 := .check (by decide +kernel)
private theorem keyLeftMonoP4225 : Interval keyLeft (later keyLeft) 4225 4609 := .check (by decide +kernel)
private theorem keyLeftMonoP4609 : Interval keyLeft (later keyLeft) 4609 4993 := .check (by decide +kernel)
private theorem keyLeftMonoP4993 : Interval keyLeft (later keyLeft) 4993 5377 := .check (by decide +kernel)
private theorem keyLeftMonoP5377 : Interval keyLeft (later keyLeft) 5377 5761 := .check (by decide +kernel)
private theorem keyLeftMonoP5761 : Interval keyLeft (later keyLeft) 5761 6145 := .check (by decide +kernel)
private theorem keyLeftMonoP6145 : Interval keyLeft (later keyLeft) 6145 6529 := .check (by decide +kernel)
private theorem keyLeftMonoP6529 : Interval keyLeft (later keyLeft) 6529 6913 := .check (by decide +kernel)
private theorem keyLeftMonoP6913 : Interval keyLeft (later keyLeft) 6913 7260 := .check (by decide +kernel)
private theorem keyLeftMono : Interval keyLeft (later keyLeft) 1 7260 :=
  ((((keyLeftMonoP1.link keyLeftMonoP385).link (keyLeftMonoP769.link keyLeftMonoP1153)).link ((keyLeftMonoP1537.link keyLeftMonoP1921).link (keyLeftMonoP2305.link (keyLeftMonoP2689.link keyLeftMonoP3073)))).link (((keyLeftMonoP3457.link keyLeftMonoP3841).link (keyLeftMonoP4225.link (keyLeftMonoP4609.link keyLeftMonoP4993))).link ((keyLeftMonoP5377.link keyLeftMonoP5761).link (keyLeftMonoP6145.link (keyLeftMonoP6529.link keyLeftMonoP6913)))))


private theorem key8FaceP1 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 1 385 := .check (by decide +kernel)
private theorem key8FaceP385 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 385 769 := .check (by decide +kernel)
private theorem key8FaceP769 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 769 1153 := .check (by decide +kernel)
private theorem key8FaceP1153 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 1153 1537 := .check (by decide +kernel)
private theorem key8FaceP1537 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 1537 1921 := .check (by decide +kernel)
private theorem key8FaceP1921 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 1921 2305 := .check (by decide +kernel)
private theorem key8FaceP2305 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 2305 2689 := .check (by decide +kernel)
private theorem key8FaceP2689 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 2689 3073 := .check (by decide +kernel)
private theorem key8FaceP3073 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 3073 3457 := .check (by decide +kernel)
private theorem key8FaceP3457 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 3457 3841 := .check (by decide +kernel)
private theorem key8FaceP3841 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 3841 4225 := .check (by decide +kernel)
private theorem key8FaceP4225 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 4225 4609 := .check (by decide +kernel)
private theorem key8FaceP4609 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 4609 4993 := .check (by decide +kernel)
private theorem key8FaceP4993 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 4993 5377 := .check (by decide +kernel)
private theorem key8FaceP5377 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 5377 5761 := .check (by decide +kernel)
private theorem key8FaceP5761 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 5761 6145 := .check (by decide +kernel)
private theorem key8FaceP6145 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 6145 6529 := .check (by decide +kernel)
private theorem key8FaceP6529 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 6529 6913 := .check (by decide +kernel)
private theorem key8FaceP6913 : Interval (curveM 256 173 key8Head key8Hull) keyLeft 6913 7261 := .check (by decide +kernel)
private theorem key8Face : Interval (curveM 256 173 key8Head key8Hull) keyLeft 1 7261 :=
  ((((key8FaceP1.link key8FaceP385).link (key8FaceP769.link key8FaceP1153)).link ((key8FaceP1537.link key8FaceP1921).link (key8FaceP2305.link (key8FaceP2689.link key8FaceP3073)))).link (((key8FaceP3457.link key8FaceP3841).link (key8FaceP4225.link (key8FaceP4609.link key8FaceP4993))).link ((key8FaceP5377.link key8FaceP5761).link (key8FaceP6145.link (key8FaceP6529.link key8FaceP6913)))))


theorem keyLeft_ok : Half (zR 395263) t8 keyLeft :=
  ⟨key8, key8_ok, major_face (by decide +kernel) keyLeftMono key8Face⟩

theorem sign18_ok : Table (zR 3744996) t18 sign18 := by
  refine Table.trimmed (C:=1501) (k:=173) (n:=7260) sign16_ok sign17_ok (zR_one _) zS_rate.1
    (by decide : 0 < 256) (by decide) rfl rfl (by decide) Pair.gf256_ok Pair.gf256_len (by decide) sign18Valid skip256 ?_
  exact fun i hi hu => sign18Prefix i hi (Nat.lt_succ_of_le hu)

private theorem signRightMonoP1 : Interval signRight (later signRight) 1 385 := .check (by decide +kernel)
private theorem signRightMonoP385 : Interval signRight (later signRight) 385 769 := .check (by decide +kernel)
private theorem signRightMonoP769 : Interval signRight (later signRight) 769 1153 := .check (by decide +kernel)
private theorem signRightMonoP1153 : Interval signRight (later signRight) 1153 1537 := .check (by decide +kernel)
private theorem signRightMonoP1537 : Interval signRight (later signRight) 1537 1921 := .check (by decide +kernel)
private theorem signRightMonoP1921 : Interval signRight (later signRight) 1921 2305 := .check (by decide +kernel)
private theorem signRightMonoP2305 : Interval signRight (later signRight) 2305 2689 := .check (by decide +kernel)
private theorem signRightMonoP2689 : Interval signRight (later signRight) 2689 3073 := .check (by decide +kernel)
private theorem signRightMonoP3073 : Interval signRight (later signRight) 3073 3457 := .check (by decide +kernel)
private theorem signRightMonoP3457 : Interval signRight (later signRight) 3457 3841 := .check (by decide +kernel)
private theorem signRightMonoP3841 : Interval signRight (later signRight) 3841 4225 := .check (by decide +kernel)
private theorem signRightMonoP4225 : Interval signRight (later signRight) 4225 4609 := .check (by decide +kernel)
private theorem signRightMonoP4609 : Interval signRight (later signRight) 4609 4993 := .check (by decide +kernel)
private theorem signRightMonoP4993 : Interval signRight (later signRight) 4993 5377 := .check (by decide +kernel)
private theorem signRightMonoP5377 : Interval signRight (later signRight) 5377 5761 := .check (by decide +kernel)
private theorem signRightMonoP5761 : Interval signRight (later signRight) 5761 6145 := .check (by decide +kernel)
private theorem signRightMonoP6145 : Interval signRight (later signRight) 6145 6529 := .check (by decide +kernel)
private theorem signRightMonoP6529 : Interval signRight (later signRight) 6529 6913 := .check (by decide +kernel)
private theorem signRightMonoP6913 : Interval signRight (later signRight) 6913 7260 := .check (by decide +kernel)
private theorem signRightMono : Interval signRight (later signRight) 1 7260 :=
  ((((signRightMonoP1.link signRightMonoP385).link (signRightMonoP769.link signRightMonoP1153)).link ((signRightMonoP1537.link signRightMonoP1921).link (signRightMonoP2305.link (signRightMonoP2689.link signRightMonoP3073)))).link (((signRightMonoP3457.link signRightMonoP3841).link (signRightMonoP4225.link (signRightMonoP4609.link signRightMonoP4993))).link ((signRightMonoP5377.link signRightMonoP5761).link (signRightMonoP6145.link (signRightMonoP6529.link signRightMonoP6913)))))


private theorem sign18FaceP1 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 1 385 := .check (by decide +kernel)
private theorem sign18FaceP385 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 385 769 := .check (by decide +kernel)
private theorem sign18FaceP769 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 769 1153 := .check (by decide +kernel)
private theorem sign18FaceP1153 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 1153 1537 := .check (by decide +kernel)
private theorem sign18FaceP1537 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 1537 1921 := .check (by decide +kernel)
private theorem sign18FaceP1921 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 1921 2305 := .check (by decide +kernel)
private theorem sign18FaceP2305 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 2305 2689 := .check (by decide +kernel)
private theorem sign18FaceP2689 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 2689 3073 := .check (by decide +kernel)
private theorem sign18FaceP3073 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 3073 3457 := .check (by decide +kernel)
private theorem sign18FaceP3457 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 3457 3841 := .check (by decide +kernel)
private theorem sign18FaceP3841 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 3841 4225 := .check (by decide +kernel)
private theorem sign18FaceP4225 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 4225 4609 := .check (by decide +kernel)
private theorem sign18FaceP4609 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 4609 4993 := .check (by decide +kernel)
private theorem sign18FaceP4993 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 4993 5377 := .check (by decide +kernel)
private theorem sign18FaceP5377 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 5377 5761 := .check (by decide +kernel)
private theorem sign18FaceP5761 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 5761 6145 := .check (by decide +kernel)
private theorem sign18FaceP6145 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 6145 6529 := .check (by decide +kernel)
private theorem sign18FaceP6529 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 6529 6913 := .check (by decide +kernel)
private theorem sign18FaceP6913 : Interval (curveM 256 173 sign18Head sign18Hull) signRight 6913 7261 := .check (by decide +kernel)
private theorem sign18Face : Interval (curveM 256 173 sign18Head sign18Hull) signRight 1 7261 :=
  ((((sign18FaceP1.link sign18FaceP385).link (sign18FaceP769.link sign18FaceP1153)).link ((sign18FaceP1537.link sign18FaceP1921).link (sign18FaceP2305.link (sign18FaceP2689.link sign18FaceP3073)))).link (((sign18FaceP3457.link sign18FaceP3841).link (sign18FaceP4225.link (sign18FaceP4609.link sign18FaceP4993))).link ((sign18FaceP5377.link sign18FaceP5761).link (sign18FaceP6145.link (sign18FaceP6529.link sign18FaceP6913)))))


theorem signRight_ok : Half (zR 3744996) t18 signRight :=
  ⟨sign18, sign18_ok, major_face (by decide +kernel) signRightMono sign18Face⟩

theorem key18_ok : Table (zR 395263) t18 key18 := by
  refine Table.trimmed (C:=1501) (k:=173) (n:=7260) key16_ok key17_ok (zR_one _) zK_rate.1
    (by decide : 0 < 256) (by decide) rfl rfl (by decide) Pair.gf256_ok Pair.gf256_len (by decide) key18Valid skip256 ?_
  exact fun i hi hu => key18Prefix i hi (Nat.lt_succ_of_le hu)

private theorem keyRightMonoP1 : Interval keyRight (later keyRight) 1 385 := .check (by decide +kernel)
private theorem keyRightMonoP385 : Interval keyRight (later keyRight) 385 769 := .check (by decide +kernel)
private theorem keyRightMonoP769 : Interval keyRight (later keyRight) 769 1153 := .check (by decide +kernel)
private theorem keyRightMonoP1153 : Interval keyRight (later keyRight) 1153 1537 := .check (by decide +kernel)
private theorem keyRightMonoP1537 : Interval keyRight (later keyRight) 1537 1921 := .check (by decide +kernel)
private theorem keyRightMonoP1921 : Interval keyRight (later keyRight) 1921 2305 := .check (by decide +kernel)
private theorem keyRightMonoP2305 : Interval keyRight (later keyRight) 2305 2689 := .check (by decide +kernel)
private theorem keyRightMonoP2689 : Interval keyRight (later keyRight) 2689 3073 := .check (by decide +kernel)
private theorem keyRightMonoP3073 : Interval keyRight (later keyRight) 3073 3457 := .check (by decide +kernel)
private theorem keyRightMonoP3457 : Interval keyRight (later keyRight) 3457 3841 := .check (by decide +kernel)
private theorem keyRightMonoP3841 : Interval keyRight (later keyRight) 3841 4225 := .check (by decide +kernel)
private theorem keyRightMonoP4225 : Interval keyRight (later keyRight) 4225 4609 := .check (by decide +kernel)
private theorem keyRightMonoP4609 : Interval keyRight (later keyRight) 4609 4993 := .check (by decide +kernel)
private theorem keyRightMonoP4993 : Interval keyRight (later keyRight) 4993 5377 := .check (by decide +kernel)
private theorem keyRightMonoP5377 : Interval keyRight (later keyRight) 5377 5761 := .check (by decide +kernel)
private theorem keyRightMonoP5761 : Interval keyRight (later keyRight) 5761 6145 := .check (by decide +kernel)
private theorem keyRightMonoP6145 : Interval keyRight (later keyRight) 6145 6529 := .check (by decide +kernel)
private theorem keyRightMonoP6529 : Interval keyRight (later keyRight) 6529 6913 := .check (by decide +kernel)
private theorem keyRightMonoP6913 : Interval keyRight (later keyRight) 6913 7260 := .check (by decide +kernel)
private theorem keyRightMono : Interval keyRight (later keyRight) 1 7260 :=
  ((((keyRightMonoP1.link keyRightMonoP385).link (keyRightMonoP769.link keyRightMonoP1153)).link ((keyRightMonoP1537.link keyRightMonoP1921).link (keyRightMonoP2305.link (keyRightMonoP2689.link keyRightMonoP3073)))).link (((keyRightMonoP3457.link keyRightMonoP3841).link (keyRightMonoP4225.link (keyRightMonoP4609.link keyRightMonoP4993))).link ((keyRightMonoP5377.link keyRightMonoP5761).link (keyRightMonoP6145.link (keyRightMonoP6529.link keyRightMonoP6913)))))


private theorem key18FaceP1 : Interval (curveM 256 173 key18Head key18Hull) keyRight 1 385 := .check (by decide +kernel)
private theorem key18FaceP385 : Interval (curveM 256 173 key18Head key18Hull) keyRight 385 769 := .check (by decide +kernel)
private theorem key18FaceP769 : Interval (curveM 256 173 key18Head key18Hull) keyRight 769 1153 := .check (by decide +kernel)
private theorem key18FaceP1153 : Interval (curveM 256 173 key18Head key18Hull) keyRight 1153 1537 := .check (by decide +kernel)
private theorem key18FaceP1537 : Interval (curveM 256 173 key18Head key18Hull) keyRight 1537 1921 := .check (by decide +kernel)
private theorem key18FaceP1921 : Interval (curveM 256 173 key18Head key18Hull) keyRight 1921 2305 := .check (by decide +kernel)
private theorem key18FaceP2305 : Interval (curveM 256 173 key18Head key18Hull) keyRight 2305 2689 := .check (by decide +kernel)
private theorem key18FaceP2689 : Interval (curveM 256 173 key18Head key18Hull) keyRight 2689 3073 := .check (by decide +kernel)
private theorem key18FaceP3073 : Interval (curveM 256 173 key18Head key18Hull) keyRight 3073 3457 := .check (by decide +kernel)
private theorem key18FaceP3457 : Interval (curveM 256 173 key18Head key18Hull) keyRight 3457 3841 := .check (by decide +kernel)
private theorem key18FaceP3841 : Interval (curveM 256 173 key18Head key18Hull) keyRight 3841 4225 := .check (by decide +kernel)
private theorem key18FaceP4225 : Interval (curveM 256 173 key18Head key18Hull) keyRight 4225 4609 := .check (by decide +kernel)
private theorem key18FaceP4609 : Interval (curveM 256 173 key18Head key18Hull) keyRight 4609 4993 := .check (by decide +kernel)
private theorem key18FaceP4993 : Interval (curveM 256 173 key18Head key18Hull) keyRight 4993 5377 := .check (by decide +kernel)
private theorem key18FaceP5377 : Interval (curveM 256 173 key18Head key18Hull) keyRight 5377 5761 := .check (by decide +kernel)
private theorem key18FaceP5761 : Interval (curveM 256 173 key18Head key18Hull) keyRight 5761 6145 := .check (by decide +kernel)
private theorem key18FaceP6145 : Interval (curveM 256 173 key18Head key18Hull) keyRight 6145 6529 := .check (by decide +kernel)
private theorem key18FaceP6529 : Interval (curveM 256 173 key18Head key18Hull) keyRight 6529 6913 := .check (by decide +kernel)
private theorem key18FaceP6913 : Interval (curveM 256 173 key18Head key18Hull) keyRight 6913 7261 := .check (by decide +kernel)
private theorem key18Face : Interval (curveM 256 173 key18Head key18Hull) keyRight 1 7261 :=
  ((((key18FaceP1.link key18FaceP385).link (key18FaceP769.link key18FaceP1153)).link ((key18FaceP1537.link key18FaceP1921).link (key18FaceP2305.link (key18FaceP2689.link key18FaceP3073)))).link (((key18FaceP3457.link key18FaceP3841).link (key18FaceP4225.link (key18FaceP4609.link key18FaceP4993))).link ((key18FaceP5377.link key18FaceP5761).link (key18FaceP6145.link (key18FaceP6529.link key18FaceP6913)))))


theorem keyRight_ok : Half (zR 395263) t18 keyRight :=
  ⟨key18, key18_ok, major_face (by decide +kernel) keyRightMono key18Face⟩

end
end ShrincsGolfCandidate.S2769.TopCost

namespace Next60.Cost
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.Match (Mo)
open ShrincsGolfCandidate.Match.Cost (S)

theorem top_sign : Mo merkleNodeOf rsd (zR 3744996) (tr 3) 1 ≤
    BiasedJoin.bound * ((rootN 3 : ℝ) / S) :=
  TopCost.top_sign_of_halves TopCost.signLeft_ok TopCost.signRight_ok

theorem top_key : Mo merkleNodeOf rsd (zR 395263) (tr 3) 1 ≤
    BiasedJoin.bound * ((rootN 7 : ℝ) / S) :=
  TopCost.top_key_of_halves TopCost.keyLeft_ok TopCost.keyRight_ok

end Next60.Cost

namespace ShrincsGolfCandidate.S2769.TopCost
open ShrincsGolfCandidate.S2769.Signer BudU60 Bud
open ShrincsGolfCandidate.S2795.Budgets (V)

/-- The top list includes its fallback. The full charge adds all chain
steps, coefficient queries and the three remaining blocks. -/
theorem fixed : Next60.tree 3 = 380688 + 166 ∧ Next60.keygen = 380688 + 166 + 3 :=
  by decide

theorem keyTable {S : SearchFn} (h : Like S) : KeyTable60 S :=
  key_from_price h Next60.Cost.top_key

/-- Applies to the ordinary and indexed searches via their respective Like proofs. -/
theorem keygen {S : SearchFn} (h : Like S) (sk : ShrincsGolf.SecretKey) :
    V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 :=
  V_keygenIdealS60_le (keyTable h) sk

end ShrincsGolfCandidate.S2769.TopCost
