import ShrincsGolfCandidate.Match.UnsentBounds60
import ShrincsGolfCandidate.Match.UnsentKeyChecks
open Lean in
local elab "h6% " s:str : term => do
  let mut x := 0
  for c in s.getString.toUTF8 do
    let v := c.toNat
    let d := if 65 ≤ v && v ≤ 90 then v-65 else if 97 ≤ v && v ≤ 122 then v-71 else if 48 ≤ v && v ≤ 57 then v+4 else if v == 43 then 62 else 63
    x := (x <<< 6) + d
  return mkRawNatLit (x >>> (s.getString.utf8ByteSize*6%8))
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.TopCost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open ShrincsGolfCandidate.S2769.Signer
open Next60.Cost.Fraction
noncomputable section
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {z : ℝ} {zn b C n : ℕ} {l r : Shp} {A B D : List ℕ}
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
def dropGrid (n : ℕ) : Pl → Pl :=
  Nat.rec (motive := fun _ => Pl → Pl) id
    (fun _ f => Pl.rec (motive := fun _ => Pl) .nil (fun _ _ l _ => f l)) n
def scan (u : ℕ → ℕ) (gE t : ℕ) (xs : List ℕ) : Pl → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => Pl → ℕ → ℕ → ℕ)
    (fun l => run u gE (thin 32 l t t))
    (fun x _ ih => Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE .nil)
      (fun _ g rest _ q acc => one x g q acc (ih rest))) xs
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
def signWord := (h6% "IzB1ACMTfwAi9pYAItm1ACK81wAin/MAIoMDACJl/gAiSNwAIiuUACIOHgAh8G8AIdKEACG0VAAhld4AIXcbACFYCwAhOLAAIRkKACD5HQAg2PIAILiLACCX8wAgdzEAIFZNACA1TAAgFDUAH/MLAB/R0AAfsIUAH48mAB9tsAAfTBsAHypeAB8IcgAe5ksAHsPgAB6hJwAefhoAHlqyAB427QAeEsgAHe5HAB3JbQAdpD8AHX7FAB1ZBAAdMwMAHQzEABzmSAAcv4sAHJiDABxxJAAcSVoAHCEQABv4LQAbzpUAG6QxABt46wAbTLAAGx94ABrxQgAawhQAGpIAABphHQAaL4YAGf1YABnKrQAZl5oAGWQpABkwWgAY/CMAGMdvABiSJQAYXCoAGCVlABftygAXtVYAF3wZABdCLwAXB70AFszxABaR8gAWVuMAFhvVABXgxwAVpaYAFWpSABUuogAU8mkAFLWAABR3yAAUOSoAE/mUABO48AATdyYAEzQRABLvhQASqU4AEmE3ABIXBQARynEAEXsaABEodwAQ0dkAEHZ9ABAVsQAPru0AD0HiAA7OXwAOVEgADdOVAA1MfwAMvzoADCufAAuQDQAK6V8ACi9fAAlU6AAIMXsABnpm")
def sign3 := row (early signWord) 121
private def sign3Grid := grid Nat.mul 18446798701602677395 140 (deep 18446798701602677395) (deep 18446798701602677395)
def keyWord := (h6% "AU4rFgFNF3ABTARFAUrxaAFJ3qgBSMuwAUe4SQFGpBoBRY7aAUR4MQFDX88BQkVaAUEopAFACWMBPueBAT3CxAE8mzIBO3DTATpDrQE5E+wBN+HVATathgE1d2wBND+/ATMGyAExzMcBMJHxAS9WbAEuGksBLN2MASugFAEqYbwBKSJAASfhUwEmnpsBJVm6ASQSUgEiyA4BIXqiASAp3QEe1ZsBHX3WARwinwEaxBoBGWJ+ARf+CgEWlv0BFS2KARPB0QESU9IBEONoAQ9wPQEN+dEBDH91AQsAVQEJe4UBB/AMAQZc+QEEwXsBAxz0AQFvBQD/t6MA/fcaAPwuAQD6XTgA+IXHAPaovAD0xxMA8uGLAPD4igDvDBIA7Ru9AOsmzQDpLEkA5ysxAOUipwDjEicA4PmpAN7ZsQDcs0oA2ofkANhZIQDWKIoA0/dYANHGMADPlQwAzWNAAMsvkgDI+HUAxrxOAMR5pgDCL1cAv9yBAL2AcwC7GnEAuKmFALYsWwCzoUcAsQZoAK5ZvACrmRoAqMHfAKXQcACiv7sAn4lGAJwl1wCYjssAlL8jAJCz7gCMa18Ah+RuAIMe2AB+HK4AeN/vAHNnIgBtouQAZ3VVAGCQogBYeCwATavzAD1n+Q")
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
def sign4Grid := grid Nat.mul 18446798701602677395 121 sign3 sign3
def sign4Head := early (h6% "ObiiADmHlAA5VjQAOSSAADjydAA4wBEAOI1PADhaLAA4JqkAN/K/ADe+bgA3ia0AN1R/ADce3QA26MQANrIvADZ7GwA2Q4UANgtmADXSvQA1mYIANV+zADUlSgA06kIANK6WADRyQQA0NTwAM/eDADO5DQAzedYAMznVADL5BQAyt1wAMnTUADIxYgAx7P8AMaefADFhOQAxGcAAMNEqADCHZwAwPG0AL/ApAC+ijQAvU4UALwMCAC6w6gAuXSsALgeoAC2wSgAtVu4ALPt6ACydwQAsPaIAK9rnACt1ZgArDNoAKqELACoxogApvlgAKUa5ACjKagAoSNAAJ8F3ACczkAAmnoIAJgE0ACVa2QAkqeMAI+1IACMikgAiSFQAIVqeACBXEQAfNbAAHfOiABx6tgAawYoAGHA+ABT2DA")
def sign4Word := (h6% "40G5PY/wP9VClGgABlU60ZDYEqCgANreHRRviEB/e0Xz4AZOxSC29O1gnwDPpi7tOCBBK3nkA8AGSGg76AkPIJwA3YAsVN4wQdlDKQ6ABkGv/tFT3mCaAN5v6yhr+EKI29wmwAY7Nnd7iKyglwDhp1vn7mBDOkjRHIAGNL0hItQBQJUA4dsTuGFQQ+2O6J+ABi5cxhf1fECSAPHx5kKXYESisxBhQAYnw2YC5ozAkADq3pi/5PhFWbpDN6AGIZDT0FAgII4BAo0on6GwRhKpiUBABhrsMtJgv6CLAQTSdElsYEbNhfgDoAYUpgwmfKzgiQEM4HaZAehHilSymQAGDk5BdXGRIIcBD2lXTcOISEka6cqgBggXfNQ1WsCFAR5zKtEPeEkJ3dw6IAYBszwzgX0AgwFLtn79CnhJzKLWhYAF+uAvuu9nQIEBOWSslLe4SpFvM2xABfURAjrBwgB/AUwX9tuKwEtYSFv1gAXutP/OsqTAfQFBLEUvEbBMITPHlYAF6Nk4TPo6IHsBO0t4DY6gTOw2/FSABeL2fIGApiB5ATaJSa8kuE25V471gAXdFH3khTdAdwEvAA8tQJBOiJsjHYAF10fYdgc/gHUBKOxRwPoIT1oHa3tABdGDEnTWfQBzASbLRlnkWFAtoinvQAXLtV3TlXRAcQEgoQ/EBiBRA3EvtIAFxgH2N/+5AHABGq5+wcEAUdt6XYkgBcBcFarC8+BtARxmLjqR4FK1w6PYAAW6nFd6QcmAbAEWggLmLhhTklMC4mAFtQlr8sLGoGoBGoQSu7aoVHEuiuogBa9bGQHG6CBoARQsoX2nQFVSXFxcoAWp3qIPTiAAZgEOPCWEFChWNeKn/aAFpHA0vTO24GQBEqNV1kk4VxvHrxMABZ7iCRdOTkBiAROFYfLl8FgEEcOQoAWZbaDl4CjgYAD/Enlt0JBY7sdIROAFlF4Ha/KKoF4BEkId9+BQWdvusQWgBY6430Wb+KBdAQVlh4ttyFrLjoLdwAWJon8xkGIgWwEVPWRiHfBbva1UOsAFhCiG75OVAFkBEFX84rsYXLJRzRtgBX8LHqXi/EBXARhHX1Cq8F2pgqc+YAV5yX2RsjagVgEWVrNNKoheo0auUcAFdLns6Iz6AFQBIPes3nCgX5+kwCKgBW+EISevT+BSASPm5IcOmGCeo8zNwAVqey2wv8oAUQ")
def sign4Hull : Hull := (.fork 115 (.fork 96 (rays sign4Word 4 0 10) (rays sign4Word 4 10 10)) (.fork 135 (rays sign4Word 4 20 10) (rays sign4Word 4 30 11)))
def sign4 := row (curveM 16 80 sign4Head sign4Hull) 160
private theorem sign4Valid : sign4Hull.validM 16 sign4Grid = true := by decide +kernel
def key4Grid := grid Nat.mul 18447261662779191468 121 key3 key3
def key4Head := early (h6% "AiTwuAIjHHkCIUUmAh9qvAIdjQkCG6wfAhnHrAIX36ACFfP5AhQEhwISEUECEBnUAg4eVAIMHowCChpPAggRhAIGA/gCA/GTAgHaHgH/vYEB/Zt/Aftz/QH5RrwB9xObAfTaWwHymtUB8FTEAe4IAAHrtDwB6VlLAeb22QHkjLQB4hp/Ad+f/gHdHMsB2pClAdf7FgHVW84B0rJMAc/+NwHNPvMBynQcAcec/wHEuSQBwce+Ab7IPgG7ubYBuJt2AbVsaAGyK7sBrtgZAatwhQGn82QBpF9zAaCysQGc64gBmQdtAZUEWAGQ3vsBjJS7AYghSwGDgUEBfq7sAXml6wF0XpwBbtNGAWj5fAFiybMBXDUMAVUxuAFNqEsBRYtIATy1PQEzD6oBKE6wARxXQAEOVp4A/fPJAOfsIQDG4dA")
def key4Word := (h6% "CEBfY/JUomRJZgYOQDwY94YWnmigoAhigPUSZvpqqinAySA72YXADetjYJ4H9lT12IJycRvvhXYAO5zFo8SUHQCcB/z6K9wgqnee5K7aADterr2PcsLgmQgjvLcPVjJ+MzcQrGA7IHcHiubBIJYIzFFI2rXShNkU+NjgOuCQXcHJiSCUCFG+UWRuUouQrTDF4Dqlmoq2CvoAkgl2nqLba4KSWi7+nWA6ZIroats1AI8I/NJh1g8KmTXKJpnAOio46qoJg+CNCdC5n6sPcqAjruxWIDnrDajKXGPgiwkltZAFzeKnJA4UIcA5sjjoxS8ZoIgKlMNm4/hirjcY5FeAOXErz1ag2iCHClhdz23nwrVdASa4gDk3M23US9FghAtKx9K9m1q8lfkpyoA4+K3v6GM3AIMMPmqaxXQSw+IzwjoAOLqGeBjOfuCAC70mX2jrsstB5ExAADiCVyasv/0AfwxQU9gQWjrStT6tC2A4Rk5diEvowHwL5HA31iIC2jx3VC5AOA5uxQ/VEkB7C7smJqmpIuHXwz0OwDfV+i2rctxAeQuEjeApmTrph1fwXEA3njeff5HlQHYLYIEh3dRC8UtrhYgAN2ZYywSJvUB1CvYdbgIdGvkkNKRBgDcwDqejzvDgcwsbGyu6jwsBEeqF96A29/AcQjHWYHEKxd7ScR77CRTE91zgNsH6b/DxvWBvCk0iMyYkixEs/FnwoDaNNCxk/XZgbQpy3bD71QMZWsmli0A2VjM5d2I9QGsKIvh60QyLIZ5mae9gNiFru0QFHGBpCi3a+0TDcyn4DNBfQDXrx25g73pAZwnpYDu3nhMyZ/edNaA1t7wKAPvjAGUKAXqHEF1zOu5iMYOgNYKcK+5TpcBjCfG0gH7Ma0OLiIyyYDVOwhz7PwjAYQqK8o93EONMP6dOKaA1GKDidiNVwGAJy/ixSphTVQr7tvogNOhXCi936oBeCb2JWVpK013tw6uMwDS14tz+Z6MAXAoiAoybDQNm6D21VkA0gfVMEXTqQFoJoWgqE4MLb/qpBI9ANFI7oMUk46BYCirBdOwCm3klRXHwwDQexaALIhIAVwne7YogOwuCaFOAdgAz7xQUn/FcoFUKqPzlp2tTi8QUXyIAM7uZS/uLK2BTCz+LpFkFW5U4yerKYDOJSSPMd5bAUg")
def key4Hull : Hull := (.fork 117 (.fork 97 (rays key4Word 4 0 10) (rays key4Word 4 10 10)) (.fork 136 (rays key4Word 4 20 10) (rays key4Word 4 30 10)))
def key4 := row (curveM 16 80 key4Head key4Hull) 160
private theorem key4Valid : key4Hull.validM 16 key4Grid = true := by decide +kernel
def sign10Grid := grid Nat.mul 18446798701602677395 121 sign3 (short 18446798701602677395)
def sign10Head := early (h6% "KEwbACgkKQAn/D4AJ9RiACeslAAnhNUAJ10bACc1XQAnDZUAJuWyACa9qQAmlWUAJmzbACZD+wAmGrYAJfEAACXGzwAlnB0AJXDmACVFLAAlGPAAJOw7ACS/EwAkkYMAJGORACQ1RAAkBpwAI9eZACOoMgAjeF0AI0gLACMXKQAi5aQAIrNoACKAYwAiTIgAIhfNACHiMAAhq7MAIXReACE8NgAhA0QAIMmDACCO7QAgU2cAIBbSAB/Y+gAfmakAH1idAB8VoQAe0IEAHokmAB4/iAAd88AAHaXlAB1WFgAdBE4AHLB0ABxaMAAcASsAG6TqABtFKwAa4bMAGnqaABoP0gAZoV8AGS6uABi3IgAYOWkAF7SZABcm9wAWj5QAFeurABU5fQAUc1cAE5ZKABKQrwARWkgAD7lHAA1V3Q")
def sign10Word := (h6% "t4TQyr9QMcXVwfqgBGCew7ccQ2CgAMEA3z9kWDJKj/wAAARbV2FtB9sgnwDbCBWQvAAy0KwmoCAEVdC3vgorgJ0A0q7rQ8kQM1gt8bHgBFDWmHxYy8CbALmwYYEDQDPhGRbhIARMJjBHuQxAmACxM2Pcqxg0a3FZyOAER0usfdJbgJQArO1j4dzoNPc6iA3ABEJnJU6vZMCSAMZjUi7B4DWEeHl4oAQ9FGGnYjeAjwDkvZCYa3A2Ey8QEgAEN7Nr9lZjQI0A4s/MRqMQNqNiODzgBDLR8KibIICMAMKQ6obeADc1FejS4AQuhzBFWPFghwC2FEkDSaA3yE4jP8AEKfxPrzd14IQAvyyLQWX4OF0O853ABCUp7NbBaKCBANg++GmMkDjzXHDSIAQgJTGy+vEAfwED1qJCdqg6JK4D9kAEFhorgYdKIH4A/lnBT/PIOr+6fquABBF8AavgYAB9APXRVfKeMDtcZG/9YAQM8luRCW9gewDlUm4nq6g7+rAmfWAECIgG7d9vYHkA2VQLAvLYPJqh/DlgBAQR7BOs/2B4AM9aofK58D08PlbaAAP/j+ucigjgdwDaDIWQHSA934mnwaAD+rmKL1qxQHYA6jnJQdoIPoSIbCvAA/XIOLjVmWB1AOtnNwO5ED8rPy1MQAPxD4vAqflgdADwCebbwEg/07KAb8AD7EpHpeiZYHMA3tFzY5xIQSnhby6gA+M+NxF7UWBwAOjV+RRTeEHXpnMB4APeZD0kHMpgbwDnwy4Q3phChzrZigAD2bN5RGoFwG4A8CW1DT34QzijdnjgA9T+IvZUIUBqAQJ+iqsuGEPr5SpfgAPQNGi1l9jgZwEjMEwBG6hEoQTi0IADyzBL3xEOoGYBG3625yJgRVgHmoLAA8bVE0+q2KBlAPjxJ0UVGEYQ8ll0IAPC46+EEXCAZADgifQRlShGy8o1DWADvt7JIg+5oGEBC4hoF6w4R4iUUEWgA7neDg1UPWBeARGVyZNoOEhHVdvGYAO1dC7JDtAAXQEMiHP4BJBJCBQWEIADsUiRGjA6wFsBC7CcYY7oScrUS6DAA60R1HF/OEBZAQ3Fz4KcmEqPm9cVIAOoz9snDJyAWAEc7H6a8BhLVnAhUsADpF69MNCAAFcBFHkKeJvQTB9WoaugA6BaJ6rewCBVAQwZP9Wz0EzqVN4FgAOcajVE6lIgUwEXLzchWthNt3BrAEADmDnMN45cgFE")
def sign10Hull : Hull := (.fork 117 (.fork 97 (rays sign10Word 4 0 10) (rays sign10Word 4 10 11)) (.fork 132 (rays sign10Word 4 21 10) (rays sign10Word 4 31 11)))
def sign10 := row (curveM 16 80 sign10Head sign10Hull) 160
private theorem sign10Valid : sign10Hull.validM 16 sign10Grid = true := by decide +kernel
def key10Grid := grid Nat.mul 18447261662779191468 121 key3 (short 18447261662779191468)
def key10Head := early (h6% "AX7NkAF9URwBe9TzAXpZVQF43jsBd2O1AXXpXgF0bu8BcvQVAXF4QwFv+wMBbnuXAWz5lgFrdGIBaetsAWheSQFmzJMBZTYVAWOapQFh+lMBYFU0AV6rlgFc/bgBW0v6AVmWmgFX3dgBViG7AVRiOQFSnwUBUNfCAU8L0AFNOpIBS2M9AUmFJwFHn5QBRbIXAUO8RgFBvhcBP7eRAT2pBwE7kqwBOXTNATdPRwE1IdUBMuuEATCrHwEuXr8BLARiASmZmAEnHF8BJIrMASHkDwEfJ9gBHFcKARlyhQEWe34BE3G7ARBURgENH/QBCdFtAQZkOQEC1dYA/yQeAPtP8wD3WM4A8z7RAO78mQDqjEgA5eFSAODzFQDbsR4A1hKMAM/9GADJYDkAwgXNALnSAgCwHUkApJmLAJUiPQB+drM")
def key10Word := (h6% "BsNi055e+d0IrhHl4Cl1zDVfGOWAoAf5A7wVfnHiAMU3awApQBSVLlu94J4IYEG9W7Bh5wYcmqmAKQ2oYq8uhKCcB3lNeo9aMewY15GbYCjgsStQ4cuAmgbWFFHFH8nxORnQdQAosy9ga7YU4JcGa34+jPB59mcHaqEAKIWKoo0SVOCTBuUMTuRy+fuixNO9YChUfILplP3gkQfyTdN3lHoA7HbgnMAoIXd3AWHFoI4ItPhbPIzSBkRCyEkgJ++VP28hcOCNB8sLwcWJ+guqTiUKACfE9htBVyKgigcoOX3mkOIRHr71bOAnmfnoOGnsYIYGWbYv1l4SFqG7nVDAJ3BepicoKyCDBzDRPoLdahwzaub0YCdAxAQUoNPAgAnusHMQE9ItQjKK4+Amr/1H+Gh0gH4JeeW5wGNCMxA4ZwEAJoUriG38IsB8CM4/fvQvIjjtuP1pICZbSd47/J5AeghLdXGiYMI+2t2VYkAmMPiE7s21wHgH5BVyW6T6RNfP5EYAJgY2UrN7bsB3B8pJcdGXgkrkug6mwCXaHeBCJacgdgiExBOq6LJRAcapeIAlqpgQRqssoHUJOJ6v04T6XWzzvS/gJU4YX/ktWoB0CSWKD0+L8mO7a5x9wCUh+BiN2MZgcQi7Qi+fM+pqGrS7dIAk90xFZGXyoHAJPSufx7iqdwxukpqAJJu6SSrv7YBvCOnmNsdVUn2fOmQhgCRwxl46gBDAbAjbOWW0/pqEQ42qgeAkReS3zsFwIGgKlg1dIUgiivmXJEigJBQVqXryVyBnCqsSgnSy4pHBhgypgCPo9rN+Pe6gZQnqVzjz56qYm4ocy2AjwVnJr0sewGQI3Kl8u0T6n4fTjRhAI5r56TDWlWBjCMrZ2kAQyqaGkxaQoCNyA7TCLQEgXwpalZo1Fyqtl/n0IkAjQnbv+r4S4F4KEu8vZaTCtLw55AKgIxroJdQNPyBcCfkUHNp0krvzhSkNYCLy797nn7OgWgn/t1LcmlLDPg6MJaAiyo0B6LthIFkKLE6fpeAKypwJXZtgIqG+cpyFJ6BYCmkYYOw4ItINqXaVACJ487EKSF3gVgo6Vj7ubBrZkyM6fAAiUpxHUqPO4FQJkowRpvba4SyrmG1gIi7nl0jXdkBR")
def key10Hull : Hull := (.fork 116 (.fork 95 (rays key10Word 4 0 9) (rays key10Word 4 9 10)) (.fork 134 (rays key10Word 4 19 10) (rays key10Word 4 29 10)))
def key10 := row (curveM 16 80 key10Head key10Hull) 160
private theorem key10Valid : key10Hull.validM 16 key10Grid = true := by decide +kernel
def sign13Grid := grid Nat.mul 18446798701602677395 121 (short 18446798701602677395) (short 18446798701602677395)
def sign13Head := early (h6% "Fs2KABauMgAWjyEAFnBvABZSJgAWNE8AFhbnABX55gAV3UAAFcDiABWktwAViKEAFWyIABVQUQAVM98AFRcbABT57wAU3E0AFL4sABSfiQAUgGgAFGDXABRA5QAUIKgAFAA1ABPfoQATvvkAE55JABN9jgATXMMAEzvWABMarwAS+TAAEtc7ABK0sAASkXgAEm2BABJIxAASI0kAEf0hABHWYwARry0AEYeRABFfmgARNzoAEQ5SABDkpAAQud8AEI2jABBfkQAQL1AAD/yzAA/HrgAPkHMAD1dTAA8cuwAO4PsADqQ9AA5mWAAOJvQADeWMAA2hzwANW6QADRN8AAzJ8wAMf80ADDVAAAvqIQALnXsAC053AAr77AAKpWAACklMAAnmmAAJeewACQDFAAhuGQAHuYAABsJWAAVlKg")
def sign13Word := (h6% "lc9X2EsYI9+p9DigAmf5g8DsxiCgAKDecTWPoCQ/U7luoAJkGrwnAFPAnwCkf7J7BvAkn/yYsoACYGLdKFzq4JwArWTSstyAJQGnOknAAlyhE9cSdaCYAKiNQ07NmCVkVk2P4AJZGq+YsMXglgCJPnp9DsAlyAyJCWACVgucE3vYoJIAkQid4JTwJizMqnbgAlJqqcXuLCCPAKDVyUqSOCaSmXboIAJOrUqP3+pgjQCLfvFLCjgm+XW60AACS5lbd1dEQIgAhLzEJ784J2FkShegAkhXr4c5JgCFAKOdRBjIUCfKaAAyoAJEiXSTukmAggCX8EXG/VAoNIPAM0ACQXBYTLhHoH8ApUXzrxvIKJ+6dN6AAj32WhTMSKB9AJNx6vYnyCkMDxDA4AI7AwAh3tlAewC02hXVw/gpeYSOQwACN0bmiP+5YHkArO3vMazgKegd775gAjQxJ0zqv+B3AKIJIpXm0CrIyJA8wAIt7OTq5FpgdgCewiTfq6grOt/8aCACKr41qn6g4HUA3DWl/6v4LYdoo8xgAhk2p81EK2B0AOS42xiI0C73cpEAYAIOzUAvlA/AcwDhCEfLzYAv8z2awuACB+HYx+q5QHIA4R6+jFogMHMblF+gAgReSCba9oBxAOOIcn1tSDD0ToiWAAIA0ViuyG0gcADnN7QWDZgxdtoErQAB/TrxYsqeIG8A3eMmtTCAMfrBn2RAAfncABXGmaBuANfSQms98DKACPkNYAH2c4EWGmhgbADQI9FHkbgzBrO7paAB8xLBqOt64GsA45eVtKUYM47Fmu9gAe9HIgqA2+BqAMmjA3PyKDQYQlSMoAHsQJDWz91AZwDjT+yp7ZA0oy2wGOAB6HrMOTr0gGQA3D07YhDoNS+Lf0PgAeU3ckr332BjAL1rmDSZmDW9X53soAHiT/RSP0DgYgDVrCERyoA2TK3yPIAB3ptsT6faoGAA4uOoF/rwNt16bMKAAdsW9ocFc2BeAOhyiMHGiDdvyQiPQAHXwGaapYegXADMpYOaRVA4mPzFbwAB0cLKoQbx4FkAzMktZ3z4OS/qEihAAc6ZDzB8AoBWAMfpyvy2ADnIadeuIAHLjuEuTgoAVADCJ/66syg6YoBHQqAByInzCBntQFMAxx36AbCYOv4xnVYAAcVfgKcSYCBS")
def sign13Hull : Hull := (.fork 114 (.fork 99 (rays sign13Word 4 0 10) (rays sign13Word 4 10 10)) (.fork 130 (rays sign13Word 4 20 10) (rays sign13Word 4 30 10)))
def sign13 := row (curveM 16 80 sign13Head sign13Hull) 160
private theorem sign13Valid : sign13Hull.validM 16 sign13Grid = true := by decide +kernel
def key13Grid := grid Nat.mul 18447261662779191468 121 (short 18447261662779191468) (short 18447261662779191468)
def key13Head := early (h6% "2F6wANc00ADWDaEA1OnuANPKJgDSrqEA0ZcyANCDmQDPc2YAzmXdAM1aNgDMT1oAy0RqAMo4UwDJKhMAyBjHAMcDpgDF6iUAxMvkAMOo1wDCgSIAwVVAAMAlygC+84wAvb9NALyJ0QC7U6MAuh0eALjmQAC3rsMAtnX/ALU7GgCz/PYAsrpyALFyYgCwI+UArs5MAK1xagCsDXIAqqMTAKkzLACnvsoApkamAKTLIgCjS8MAocdTAKA7igCepXcAnQF1AJtMAQCZgeMAl6FTAJWp9QCTnZwAkX9MAI9TDQCNG9gAits+AIiPsgCGNfcAg8kpAIFGNQB+rD4Ae/9lAHlFhwB2hdAAc8JVAHD5dABuIiMAazRdAGglLgBk8AYAYYZuAF3eCABZ1xcAVVneAE/qqABJOcwAQBHdADMjCA")
def key13Word := (h6% "Be4bj1sXMVeXnU54QBa4H/LVXI8goAYJtASkzAlbK9xHSaAWlK8kjUqeoJ0GVLtwcAWZXsmmkrKAFnESR2yu2MCZBribjHqUsWJxFaQ5wBZNFnKpEfOAlwWIZWm9AhlmIkMzRSAWMAcOmSS2QJMFwwczzoXZad1JO83gFg2ekSSDliCQBbOXWzkiwW2iQf8YIBXsnQ0igyrAjgUcTPt0PKlxcUgEayAVzlVu6hh8YIoE9arYXVqxdUp2GcxAFa7PbGz35UCGBcZjkAFTMXkt51S7wBWLyZjjPlBAgwW8uD3jRAl9G7cS8yAVbKa7+H4h4IAGYNxhEEoRgRQA+yXAFUrz4mOa6+B+BasFAKZOGYUW4P3DgBUu+9ZxXPwgewZmvSnywUmJJHNVvaAVDXU8nxRwwHkGgJRF4fh5jTzUiU0AFO6EQ3YJ0kB4BhCPZAPjYZWOdxktQBSzHVaqrIlAdgXtyPQUh5GZx/MBcIAUlPLd5CxUQHUIATxaOQkhr5K3cMRgE++CnFySxyB0CIbMeoewib0zZAjRIBOL6dJ4vemAcwhf+A6FI/nGhilS5AATSlKEgp8foHIIWXW9usERy0I5wRZgEykDdOteukBxCGw7nBDhWdAK6lsZYBMHW5J/359AcAiL/7R1CqHU4FzMDGAS5VnwY0IUQG8IsYpGRdKJ2cKzGNdAEsM5aIsndeBuCIi+HHeG+d6yD6EZgBKimv7eMTGAbAeMyEyxSjnjrpUgHIAShUAAQSgkQGsIOEJnYE356LhmrceAEmFF4+mPGEBqB+Nqm+ngwe3Pp7+XABJBxkNhagNAaAgG0p08/cHy9HwplgASITEs9xarYGQIfNot7mah+CcIH1pAEf88rz5IKwBjB1iNlh7skf1ncDUDQBHjtQ2cvD0AYgeJT3GjWLoCtdlgO2ARwxJkiscjQGEIagci1EbCCBJo+TwAEaAiKo21rwBeCMlVfcAWKg19RLvUoBF/cmnT1pSgXQg8NGUIA5oS9pLIdEARYzN2FLLkAFoHu4hk9r0iGH55pTWAEUapL8uRsMBZB8+a4wyLOh4VID7uIBEn/mrg9Q3AVwf/wAw57sojuq3qQKARCav5NfO5oFQHNSn51cHqKW9KZLFgEO8+ip97eeBTB0i+gyecWi8zHdW+ABDRfwyNIVRAUg")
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
def sign5Grid := grid Nat.mul 18446798701602677395 160 sign4 sign4
def sign5Head := early (h6% "jJbHAIxYvACMG5MAi96VAIuiWACLZw8AiyyeAIry5gCKudkAioFjAIpJdQCKEgIAidr4AImkOwCJbZ0AiTdUAIkBVACIy34AiJWvAIhgGQCIKnoAh/T8AIe/egCHifwAh1R+AIce+QCG6WoAhrPLAIZ+GQCGSEIAhhIvAIXcBgCFpcMAhW9hAIU42gCFAisAhMtNAISUPQCEXPcAhCV2AIPttwCDtbgAg310AINE6QCDDBMAgtLyAIKZgQCCX8AAgiWpAIHrPgCBsHoAgXVeAIE54wCA/gsAgMHWAICFPgCASEEAgArhAH/NFQB/juIAf1BEAH8RNwB+0bsAfpHMAH5RagB+EJEAfc8/AH2NcwB9SyoAfQhhAHzFFgB8gUYAfDzvAHv4DgB7sqEAe2yjAHsmEgB63uwAepcsAHpO0AB6BdMAebwzAHlx6wB5JvkAeNtXAHiPAQB4QfQAd/QrAHeloAB3VlEAdwY2AHa1SwB2Y4sAdhDvAHW9cwB1aQ4AdRO9AHS9dgB0ZjQAdA3uAHO0ngBzWjoAcv66AHKiFgByREQAceU5AHGE7ABxI1EAcMBcAHBcAgBv9jQAb47mAG8mCQBuu4wAbk9gAG3hcwBtcbEAbQAHAGyMYABsFqQAa566AGskiQBqp/IAaijXAGmnFwBpIo4AaJsSAGgQegBngpcAZvEzAGZcFwBlwwMAZSWxAGSD0wBj3RMAYzEPAGJ/WABhx3EAYQjLAGBCwgBfdJcAXp1tAF28PQBcz9IAW9a1AFrPJABZtukAWItOAFdIxQBV6tEAVGsqAFLBewBQ4NEATre5AEwiggBI7v0ARH8iAD1LGA")
def sign5Word := (h6% "AR24HRNgCCWtDFpQAA7oi0vsbTKg2gEEieXlOhAmEYR7QOAO3ku17F/rYNkA+MDgtHA4JncIhzRADtPfWg4/xQDWAQyPVyMBgCbdm0ic4A7I5yxI+Eig1QFQ5Rf6cVAoF8gmKiAOp2UKlN95wNQBY1FQ9txQKIKyO+VADpwbQjwW8uDTAUW9mcLpACjuuWyFAA6RgKGPOJsg0gE8S1trBegpW+CwUSAOhosxy+dDINEBSR5NDU1YKjmbejuADm/he5O1xyDQATVKaAgxkCsb+vvD4A5ZYVlltaxgzwFPU72mE5AseHWvXMAONgPb2a84gM4BY1revff4LO8MPoXADinWwGCyh4DNAXtZangYmC1m3wnXQA4diSyecUoAzAGZnhEPD9gt3/FcnEAOERrJ/NUdAMsBcrglJVDwLlpGiuigDgXczuKNw8DHAU3rToFSSC7V4fGwgA36kQKIFq0gxQFgo0G5axgvUsb238AN7vfQNk/2ALoBR12n9mSoL9D5CXIgDeRCBcW1x2C1ATK+qqddCDBQe6GLYA3aEEc8xpZgqQ")
def sign5Hull : Hull := (.fork 206 (rays sign5Word 4 0 9) (rays sign5Word 4 9 10))
def sign5 := row (curveM 32 158 sign5Head sign5Hull) 218
private theorem sign5Valid : sign5Hull.validM 32 sign5Grid = true := by decide +kernel
def key5Grid := grid Nat.mul 18447261662779191468 160 key4 key4
def key5Head := early (h6% "BUA5qQU94wgFO5TuBTlIegU3A00FNMdYBTKTkwUwZr4FLkBhBSwfwAUqBDgFJ+1kBSXafAUjyoIFIbu/BR+wLAUdp2EFG6AtBRmZQAUXlHwFFY9cBROLjwURh5EFD4PFBQ1//gULe/QFCXeIBQdylAUFbOAFA2XKBQFcggT/Ul0E/UdJBPs7CwT5LW8E9x5QBPUNbwTy+rcE8OX3BO7PBgTstb8E6poXBOh71QTmWu4E5Dc6BOIQswTf5zcE3bq0BNuK+gTZWB4E1yHmBNToZwTSq1cE0GrVBM4m0ATL3xMEyZORBMdEWwTE8RYEwpn+BMA+2QS935cEu3wiBLkUaAS2qFUEtDfUBLHC0QSvSTIErMrnBKpH1ASnv+IEpTL5BKKg/gSgCdkEnW1uBJrLnASYJE8ElXdjBJLEugSQDDQEjU2wBIqJCwSHviIEhOzQBIIU7gR/NlQEfFDZBHlkVAR2cJUEc3VxBHBytQRtaC0EalWqBGc68gRkF8sEYOv8BF23RgRaeWgEVzIdBFPhHwRQhiIETSDZBEmw8wRGNhYEQq/rBD8eEwQ7gCYEN9W7BDQeYwQwWagELIcLBCimCgQkthcEILacBBym/QQYho4EFFScBBAQZgQLuSEEB03qBALN2wP+N/ID+YscA/TGMQPv5/AD6u76A+XZ2gPgpuwD21RxA9XgdgPQSNwDyotCA8SlEgO+k2EDuFLtA7HgEgOrNrEDpFIZA50s7wOVwRoDjgd0A4X3uQN9iB0DdK0UA2tYmANhedcDVvu9A0vEYAM/sbcDMpjrAyQ+AAMUUU0DAlcoAu2o7ALU8dsCtlMBAovoNgJHGbM")
def key5Word := (h6% "ChJqquHSYW6ViCulgI4BmsMvD1LA2gmIXwmj9FlyZxbsGgCNnTuB7lkaQNcJh6DC5f2RdkLUfo+gjTZ5D4EScwDWCkTjBmq3iXoo3AqL4IzMIUCg4fJA1Qwz/ktgn3mCFDcX/WCL8ykW+meHgNQMp7wz1kZ5iioHBncAixyYIMQQgQDTC8DzQl5xAY5FIcPdoIq1APFRpqFA0QyH83BNgTGWnE1HG2CJ2V/70ulDwNALw2SLLVoxnyAvrINgiQC0JRqY88DPDQ2M2GwDWaw75+3kQIeqv7rQ+/BAzg4PkTuMVqm1M7dQZuCGwWbeAfBuYM0PFn8nyBU5ucGWjpKghkmxvQjEdKDMEAdy2oCYyb5bmsq5gIXTdSr0I02gyAzpHDYI9/nDAeRngOCFbT+jdVV0YMYOI1Sk9KpRx7SUHepAhPmyKKTHseC9C8D2ksQ1Ucxzyv46IISX0hIdsfUgtgwUoVlpyqHRP6pw4CCEL1dUjHnn4K0KqRD97fqR1hhUN2KAg9SVgJwGZcCg")
def key5Hull : Hull := (.fork 206 (rays key5Word 4 0 9) (rays key5Word 4 9 9))
def key5 := row (curveM 32 158 key5Head key5Hull) 218
private theorem key5Valid : key5Hull.validM 32 key5Grid = true := by decide +kernel
def sign11Grid := grid Nat.mul 18446798701602677395 160 sign4 sign10
def sign11Head := early (h6% "e3loAHs+6AB7BUQAesvYAHqTJwB6W14AeiRiAHnuFgB5uGwAeYNTAHlOvAB5GpsAeObeAHizbgB4gB8AeE0iAHgaagB359oAd7VPAHeC+gB3UKEAdx5pAHbsKQB2ufEAdoe4AHZVegB2IzEAdfDcAHW+cwB1i+cAdVkkAHUmTAB081wAdMBPAHSNIAB0WcsAdCZKAHPymwBzvroAc4qhAHNWTwBzIcEAcuzyAHK34gBygowAckzxAHIXDABx4N0AcapfAHFzlABxPHYAcQUIAHDNQwBwlSoAcFy8AHAj8wBv6s8Ab7FRAG93cgBvPTYAbwKYAG7HlwBujDIAblBmAG4UMQBt15IAbZqIAG1dDwBtHyUAbODKAGyh+QBsYrEAbCLwAGvisgBrofYAa2C3AGse9ABq3KkAapnUAGpWcABqEnsAac3wAGmIzQBpQw4AaPyuAGi1qQBobfwAaCWhAGfclQBnktMAZ0hWAGb9GABmsRYAZmRIAGYWqwBlyDgAZXjqAGUougBk16IAZIWcAGQyoABj3qgAY4mtAGMzpQBi3IoAYoRTAGIq9wBh0GsAYXSmAGEXngBguUUAYFmRAF/4cwBfld0AXzHAAF7MCwBeZKwAXfuQAF2QoQBdI8kAXLTvAFxD+QBb0MoAW1tDAFrjQgBaaKQAWetCAFlq8gBY54cAWGDRAFfWnABXSK0AVrbHAFYgpgBVhf4AVOZ8AFRBwABTl2AAUubeAFIvsABRcSwAUKqTAE/a/QBPAVsAThxmAE0qmQBMKg4ASxh+AEny6QBItZYAR1tGAEXdAgBEL94AQkUfAD/+YgA9MQ4AOVXpADMebg")
def sign11Word := (h6% "+TOaV1HQJCQWU34gDN1Nupti08DaAPFE/hZScCSEdo8HgAzTRdohs8LA2ADu/Kw2EGgk5dfLL6AMySoCjmupwNYA8+TmTkc4JUg8tU2ADL7hNzWoo8DVAUNhvzBNUCYQHGyLYAypBbwNP2qA1AFQG1tITggm3CuvmIAMk9dMyHchwNMBNTyU3q8AJ0PMJBeADImrRbkLwsDSASOiX64kUCesgO8igAx/S8XV2OlA0QEnToN4WUAoFkzxoEAMdIl5Zgo4oNABGpLO4LTAKO02RwUgDF8V0z51ByDPAUxrZVV8aCo4DBsvoAw9HcS4o+igzgFf+cJq1fgqqKGQzYAMMY58KBEjwM0Bd28MbLpwKxpjP6UADCXgYCtSsEDMAY0SS3qpUCuNVEhOwAwaPnkznLkAygFCzlkq6/gsAXfTukAMEC9WTqPT4MYBM+jUT6vQLHbRE0RADAVAvvZVaADDATHvItL8iCztY0DNAAv6q9Y+OZCguAFVtIaimFAtZTGez0AL78qm/w33YLEBFQ2v045wLd4/eHbAC+criCobC6Cj")
def sign11Hull : Hull := (.fork 206 (rays sign11Word 4 0 9) (rays sign11Word 4 9 10))
def sign11 := row (curveM 32 158 sign11Head sign11Hull) 218
private theorem sign11Valid : sign11Hull.validM 32 sign11Grid = true := by decide +kernel
def key11Grid := grid Nat.mul 18447261662779191468 160 key4 key10
def key11Head := early (h6% "BJtGvwSZE4oEluihBJS/1wSSnhwEkIUVBI5z0gSMaSQEimSdBIhligSGa1cEhHWhBIKDrgSAlJkEfqbVBHy8HAR61AsEeO13BHcHEwR1IsUEcz5JBHFbDwRvd5QEbZRgBGuxMQRpzcUEZ+oCBGYFwwRkIM0EYjqIBGBSOQReaR8EXH8nBFqUGQRYp8UEVroIBFTKqARS2Y8EUOaUBE7xjARM+loESwDxBEkFHgRHBtcERQX4BEMCfQRA/EgEPvNKBDznVQQ62IEEOMaYBDaxsQQ0mYcEMn46BDBfvQQuPd8ELBiVBCnv9QQnw6cEJZPoBCNggwQhKWsEHu6NBByv2QQabUAEGCavBBXcEwQTjVYEETpqBA7jNgQMh6MECiedBAfDCgQFWdUEAuvhBAB5DwP+AU0D+4R3A/kCcgP2exwD8+5WA/Fb/gPuw/AD7CYKA+mCJQPm2BkD5Ce+A+Fw7QPes3gD2+80A9kj8wPWUYID03e1A9CWVwPNrTIDyrwSA8fCvwPEwP0DwbaSA76jPgO7hsADuGDUA7UxNQOx95YDrrOsA6tlJAOoC6YDpKbWA6E2VAOdubgDmjCRA5aabAOS9sUDj0UWA4uEywOHtUMDg9XTA3/lwAN75EMDd9B+A3OpjANvbmwDax4LA2a3QwNiONUDXaFmA1jviQNUIawDTzYjA0orHgNE/qgDP66dAzo4sAM0mlQDLtC2AyjYtgMirs0DHE73AxW0mgMO2m8DB7pBAwBM1QL4iZUC8GZkAufXDALezQQC1TZKAsr9AALABKQCtCmcAqc55wKY8w4CiOztAnabCAJg26ECRhiiAiFJLwHl+38")
def key11Word := (h6% "CYyOJMXqkVuZElOdwHq13iM4ZrGA2glvYBTMWIFfN//Z0iB6VE3fiRkigNkJDp0lYZmpYuCVLsHAefQrRTk0wYDWCUdWHjNlKWaS7BHpIHmQ9nfY7X7g1Q1yDuf5rsFx5X+VxIB4VVYPkGYrgNQM44UMl5tRdb/jlKlAd/I6HfPHA2DTC9e5M/QDSXmkjfOLIHeQZQC5fQWA0gruAsA2h1l9k5oYv0B3LYsAhpotYNELK54zniq5gY0js6wAdsWSG+cDlyDQCpSrTY58IYmgH3ovQHX3oHuZEj/AzwxtdDK5LjGWDgr2RAB0sOs42JTVAM4NJfxp9vbhmkjbE39gdEG9UIg3JqDNDgN/ghegYZ6O8rEIwHPRZu3MVzpAzA6MszYMjmGi4G/i4OBzYkp0b5XtgMoM+Kzw3VZhpz1xDT4AcvyTTKPo+ADHC4VU/9Gd0aumFOVhYHKWY3KkKnJgxAvDccae6dGwGnpyb8ByLr8eVXiqALkMjGcTQNyhtJrBDkugccdcSwoyYUCzCn6aJRekGbknCGZxwHFydpTkaIOgpA")
def key11Hull : Hull := (.fork 206 (rays key11Word 4 0 9) (rays key11Word 4 9 10))
def key11 := row (curveM 32 158 key11Head key11Hull) 218
private theorem key11Valid : key11Hull.validM 32 key11Grid = true := by decide +kernel
def sign14Grid := grid Nat.mul 18446798701602677395 160 sign13 sign13
def sign14Head := early (h6% "SFCVAEgfGgBH7gEAR73SAEeOaABHXzIARzCkAEcC5wBG1eMARql/AEZ9rwBGUmQARiePAEX9JwBF0x0ARalaAEV/ugBFVmUARS1UAEUEawBE25AARLLoAESKQABEYboARDk0AEQQuABD6EEAQ7/JAEOXTABDbsgAQ0Y3AEMdjABC9LQAQsvNAEKi1gBCecoAQlCkAEInYQBB/fwAQdRyAEGqwQBBgOUAQVbaAEEsoQBBAjQAQNeTAECsuwBAgawAQFZkAEAq4QA//yEAP9MmAD+m6wA/enQAP026AD8gwQA+84kAPsYOAD6YUAA+alEAPjwLAD4NgwA93rcAPa+lAD2ATQA9UK4APSDIADzwmQA8wCEAPI9fADxeUgA8LPgAO/tQADvJWgA7lxMAO2R5ADsxiwA6/kYAOsqpADqWsQA6YlsAOi2lADn4iwA5wwsAOY0iADlWywA5IAQAOOjIADixFAA4eOQAOEAzADgG/QA3zT0AN5LwADdYEAA3HJoANuCHADaj1QA2Zn4ANih9ADXpzQA1qmwANWpSADUpfQA05+cANKWMADRiZwA0HnQAM9mtADOUDQAzTY8AMwYtADK93wAydJ8AMiplADHfJgAxktoAMUVzADD25QAwpyAAMFYSADADpwAvr8sAL1pkAC8DVwAuqoYALk/QAC3zEwAtlCgALTLnACzPJwAsaL0AK/97ACuTMwArI7cAKrDXACo6YwApwCkAKUHzACi/hwAoOKMAJ6z8ACccNQAmheEAJel6ACVGXwAkm80AI+jlACMsmAAiZbkAIZLWACCyRQAfwbkAHr4zAB2iuwAcaJIAGwC6ABlWjQAXJCkAE7sd")
def sign14Word := (h6% "3YUrygwAHrTMR2+ABs6ujq11eQDaAM/gro5HSB8GrmguAAbGRj3exiaA2ADH2dgMUwgfWWrj7oAGvceBje9CANYA3MOKqgDgH60EAPkABrTIayAdzgDVASBdOO/KUCCtEjoBYAaZTY8yqm0g1AETgtIBCyAhBDUVRsAGkI7cXEt9YNMA/Se7/iUYIVxATX+ABofqamyBbKDSAQfCTUoDMCG1Nk5OQAZ+tlCeVVsA0QEOmGQgGbAiDxmJycAGdX3ViuTMwNAA/c+r20wwIsWxmdAgBmNXrEMilgDPAUD2G4CdQCPex4jOIAZGE0AAFbGAzgEZ9teo/IAkPm7yOwAGPR/J8hZxgM0BLi1Izy3oJJ8Vb2ugBjMzUcFzU+DMAUMBWNDMOCUAvaiUwAYpX8z1GxsgyAEQXuMcw5glY2pNAQAGIMZmg5DyQMMBJ1/O+BBgJcceEyPABheLQKfwaWC3AQvJzwt0MCYr27isIAYPe5yF18pArQ")
def sign14Hull : Hull := (.fork 207 (rays sign14Word 4 0 8) (rays sign14Word 4 8 9))
def sign14 := row (curveM 32 160 sign14Head sign14Hull) 218
private theorem sign14Valid : sign14Hull.validM 32 sign14Grid = true := by decide +kernel
def key14Grid := grid Nat.mul 18447261662779191468 160 key13 key13
def key14Head := early (h6% "ArBgywKuh5gCrLIDAqrlOAKpH8cCp1xKAqWfHAKj6bcCojtGAqCSyAKe79kCnVHeApu4VAKaIuQCmJDtApcBowKVc6wCk+iKApJf5wKQ2NECj1I5Ao3NlwKMSO0CisWHAolCMAKHvzMChjxoAoS5kwKDNpkCgbNYAoAvowJ+qvACfSSRAnudqQJ6FigCeI3fAncEogJ1elQCc+7BAnJh1wJw03MCb0NyAm2xuwJsHkUCaojnAmjxmgJnWEICZbzgAmQfXQJif7ACYN25Al85jgJdkwYCW+o9Alo++wJYkWQCVuFyAlUvBAJTehcCUcLFAlAIywJOTGUCTI1tAkrL4QJJB7gCR0DuAkV3fAJDq1sCQdyCAkAK5gI+NoECPF9FAjqFJQI4qBQCNsgEAjTk5AIy/qICMRUmAi8oZAItOD4CK0SeAilNagInUoYCJVPUAiNRNQIhSokCHz+tAh0wfQIbHNQCGQSLAhbnegIUxXoCEp5fAhBx/QIOQCwCDAi+AgnLhwIHiFwCBT8QAgLvdwIAmWUB/jytAfvZJQH5bqEB9vz1AfSD9QHyA3cB73tMAezrQwHqUywB57LSAeUJ/AHiWGsB353ZAdzZ+QHaDHMB1zTjAdRS2AHRZdEBzm07ActocgHIVrgBxTc/AcIJGwG+y0kBu3ysAbgcDwG0qCEBsR9/Aa2AqAGpyhMBpfoeAaIPIgGeB2YBmeE0AZWayAGRMlMBjKX6AYfzwQGDGYABfhTGAXjiwgFzgA8BbeibAWgXawFiBokBW66/AVUHrwFOB2sBRqK1AT7L1wE2cwUBLYJoASPdlgEZVVMBDamVAQBL/ADweIYA25eVALsxjw")
def key14Word := (h6% "CCvasTx6cSZxNvupwECgDvKBBoBA2ge2kCaTTcEpgmTjnkBAT3Bi2wzHwNgHqQCk4uRxLJvAm1KgP/0NZr6JfQDWCEG1nVRXsS+9X/JGQD+nldxRXS6A1QrWe5WMRMk5VLE5pcA+n/TfR04T4NQKIoIBVXKRPJg9vOpAPk0NDmSzk2DTCW0xiYkBAT/kfmGMwD35xO54ZTiA0QoSKNsCoPlGl3kjiaA9ST66lpJfgNAJc7JOfDU5TW5eF6TAPJs2rMs4K0DPDFIzOuxlwVf1su27oDuBPmI8skQgzgqqEZzaUiFbiuzK4EA7LE4mnWb1wM0LfmXz5aphXym0l6gAOs0llNe4gADLDHGeSP/YsWLSI86R4Dpuq+U1h7HgxwnUnwG8P3lmhFQuDiA6IEBkvCzhwMEKbYEgmDTZakBfuTOgOcnMTKZlSwC1CRprb5wMWW4GYLh24Dl/3n02SdMgqA")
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
def sign6Grid := grid Nat.mul 18446798701602677395 218 sign5 sign5
def sign6Head := early (h6% "ASmnRAEpgIABKVmmASkytAEpC6sBKOSKASi9UgEolgMBKG6bAShHHAEoH4QBJ/fUASfQDAEnqCsBJ4AxASdYHgEnL/IBJwetASbfTwEmttcBJo5FASZlmgEmPNQBJhP0ASXq+gElweUBJZi1ASVvawElRgUBJRyEASTy6AEkyTABJJ9dASR1bQEkS2EBJCE5ASP29AEjzJIBI6IUASN3eAEjTL8BIyHoASL29AEiy+EBIqCxASJ1YgEiSfQBIh5oASHyvQEhxvIBIZsIASFu/gEhQtUBIRaLASDqIAEgvZUBIJDpASBkHAEgNy4BIAoeAR/c7AEfr5gBH4IiAR9UigEfJs8BHvjwAR7K7gEenMkBHm5/AR5AEgEeEX8BHeLJAR2z7QEdhOsBHVXEAR0meAEc9wUBHMdrARyXqgEcZ8MBHDe0ARwHfQEb1x4BG6aWARt15gEbRQ0BGxQKARri3QEasYYBGoAFARpOWQEaHIEBGep+ARm4TwEZhfMBGVNrARkgtgEY7dMBGLrCARiHgwEYVBUBGCB3ARfsqgEXuK4BF4SAARdQIgEXG5IBFubQARax3AEWfLYBFkdcARYRzgEV3AwBFaYVARVv6QEVOYcBFQLvARTMIAEUlRoBFF3cARQmZQET7rUBE7bMARN+qAETRkoBEw2wARLU2gESm8gBEmJ4ARIo6gER7x4BEbUSARF6xwERQDsBEQVuARDKXgEQjwwBEFN2ARAXnAEP234BD58ZAQ9ibgEPJXsBDuhAAQ6qvAEObO4BDi7WAQ3wcQENscABDXLCAQ0zdQEM89kBDLPtAQxzrwEMMx8BC/I7AQuxAwELb3YBCy2SAQrrVgEKqMIBCmXTAQoiiQEJ3uMBCZrfAQlWfAEJEbkBCMyVAQiHDQEIQSIBB/rQAQe0GAEHbPcBByVsAQbddQEGlREBBkw+AQYC+wEFuUYBBW8cAQUkfQEE2WcBBI3XAQRBzAED9UQBA6g9AQNatAEDDKgBAr4WAQJu/QECH1oBAc8qAQF+bAEBLRwBANs5AQCIvwEANawA/+H9AP+NsAD/OMEA/uMuAP6M8gD+NgwA/d54AP2GMwD9LTgA/NOFAPx5FgD8HeYA+8HzAPtlNwD7B68A+qlWAPpKKQD56iEA+Yk6APkncAD4xL0A+GEcAPf8hwD3lvkA9zBrAPbI1wD2YDcA9faEAPWLuAD1H8oA9LK0APREbgDz1O4A82QuAPLyIwDyfsUA8goKAPGT6ADxHFMA8KNBAPAopwDvrHcA7y6mAO6vJADuLeUA7araAO0l8QDsnxwA7BZIAOuLYgDq/lcA6m8SAOndfQDpSYEA6LMDAOgZ6wDnfhsA5t91AOY92ADlmSIA5PEtAORF0QDjluMA4uQ0AOItkQDhcsIA4LONAN/vrwDfJuIA3ljXAN2FOADcq6UA28u1ANrk8wDZ9tsA2QDaANgCSwDW+m8A1ehxANTLWgDTogsA0ms3ANElVwDPzpkAzmTNAMzlSQDLTMMAyZcbAMe++QDFvXoAw4kQAMEUsQC+TFMAuxNdALcxCwCyTSQAq1doAJ9LlA")
def sign6Word := (h6% "xHnaa7bwF8w39P5AIf0CWv6S/iIiAM59wE39YBgLrd+LoCHqJxHE9ZIiGQDa9nnAoJAYS80EioAh14P2v5peYgwA9f5CucigGIyXJ0FgIcTcof2sVaIBAQGmtyJpsBjODg+qICGyojwW9tjh9gD1lfHiP0AZEDOKfqAhoPifaXsfYewA6TXTmQFwGVMJaUVgIY9/kpkTYEHiAN98iadMABmWkYJeICF+KUXSYaFh2ADWWu7F4ZAZ2s2xDyAhbPdFS6q1Ac8A1Sniapp4Gh+/1ZIAIVvLDjwBF6HGANNPB+yJkBpladUg4CFKxP2dGrnhvgDOixkHjFgaq82aBAAhOe2G7D4xgbYAy418/rQQGvLtE57AISkvoERKvsGuANKd7ZM1sBs6yjZ9wCEYaBPY+cnhpwDS448o3fAbg2b8ZIAhB9mi4w26QZ8A197HtZxYG8zFZFsAIPdUiImnrkGYANr8Ledn+BwW53K8ACDm8rSq98BhkgDlLydp4aAcYc8xQ2Ag1o7FmMUVoYsBAS3ujWl4HK1+rxwgIMX8Cw1uQeGFAP8ZwkMQaBz5+ADvICC19+W7+sIBfwECVMJiUzAdRz1A8aAgpffizR5RgXgBFaGsi6vwHZVQjvRAIJXMAtu7BMFzASiK4IMaIB3kNBBxgCCFtmtXIGDhbQEzTc9VnHAeM+nwnWAgddcgh9VJAWcBKzLHi7s4HoR0YHRgIGZYWSeBd6FiASKkSwAAQB7V1ZbLACBW8w46/WAhXAEazjIGjlAfKA/QXSAgR6KCAVig4VYBEcYx4AmYH3slT94gIDhsjrR5NYFRAQy0i5WBGB/PGF4IgCApPBfP2m4BTAEJwO2PjQAgI+tJrgAgGhpNXRKVQUYBAFR8qzFwIHmgZ8fgIAsmtBwfGUFBAP5KZu8TaCDQOhOHYB/8KdkOiXhhPAD+uTMcJ/ghJ7quZiAf7Tf3SRaeATcA+LiGAwl4IYAkoDdAH950iBQ+noEyAPjJrbjIwCHZelc34B/Pq/uuGwrhLgD3cBG9hJgiM75IIIAfwPwgOisHYSk")
def sign6Hull : Hull := (.fork 389 (.fork 337 (rays sign6Word 4 0 9) (rays sign6Word 4 9 9)) (.fork 454 (rays sign6Word 4 18 9) (rays sign6Word 4 27 9)))
def sign6 := row (curveM 36 295 sign6Head sign6Hull) 546
private theorem sign6Valid : RangeCost.check 36 436 sign6Grid sign6Hull = true := by decide +kernel
def key6Grid := grid Nat.mul 18447261662779191468 218 key5 key5
def key6Head := early (h6% "CzsYVgs5mq4LOBwnCzacvgs1HHILM5tBCzIZKwswli0LLxJGCy2NdQssB7kLKoEPCyj5dgsncO0LJedzCyRdBQsi0aILIUVJCx+3+AseKa0LHJpoCxsKJgsZeOULF+akCxZTYgsUvx0LEynSCxGTgQsP/CgLDmPECwzKVQsLL9gLCZRLCwf3rQsGWfwLBLs2CwMbWgsBemUK/9hVCv41KAr8kN4K+utyCvlE5Qr3nTMK9fRaCvRKWQryny4K8PLWCu9FTwrtlpcK6+asCuo1jArogzUK5s+fCuUazQrjZL4K4a1vCt/03greOwgK3H/rCtrDhArZBdEK10bPCtWGewrTxNQK0gHWCtA9fwrOd80KzLC8CsroSQrJHnMKx1M2CsWGkArDuH0Kwej8CsAYCAq+RZ8KvHG/CrqcYwq4xYkKtu0uCrUTTwqzN+kKsVr4Cq98eQqtnGkKq7rFCqnXiAqn8rEKpgw6CqQkIgqiOmMKoE77Cp5h5gqccyAKmoKmCpiQcwqWnIMKlKbUCpKvYAqQtiQKjrscCoy+QwqKv5YKiL8QCoa8rAqEuGcKgrI7CoCqJQp+oCAKfJQnCnqGNQp4dkUKdmRTCnRQWgpyOlUKcCI+Cm4IEApr68cKac1cCmesywplig0KY2UeCmE99wpfFJMKXOjsClq6+wpYirwKVlgnClQjNgpR6+MKT7IoCk11/QpLN10KSPZACkaynwpEbHMKQiO2Cj/YXwo9imgKOznICjjmeQo2kHEKNDeqCjHcGgovfbsKLRyCCiq4aAooUWQKJedtCiN6egohCoEKHpd5ChwhWQoZqBYKFyunChSsAQoSKRoKD6LnCg0ZXQoKjHIKB/wZCgVoSAoC0PMKADYNCf2Xign69V4J+E97CfWl1gny+F8J8EcKCe2RyQnq2I0J6BtICeVZ6gnilGQJ38qnCdz8ognaKkYJ11OACdR4QQnRmHYJzrQNCcvK8wnI3RcJxepjCcLyxQm/9icJvPR1CbntmQm24X0Js9AKCbC5KQmtnMEJqnq7CadS/QmkJWwJoPHuCZ24aAmaeLwJlzLPCZPmgQmQk7QJjTpICYnaHAmGcw4JgwT8CX+PwQl8EzgJeI86CXUDoQlxcEMJbdT1CWoxjAlmhdsJYtGzCV8U4wlbTzkJV4CBCVOohQlPxw0JS9vfCUfmvglD52wJP92oCTvJLwk3qbkJM379CS9IsAkrBoEJJrgdCSJdLgkd9VkJGYBACRT9gAkQbLEJC81nCQcfMAkCYZYI/ZQaCPi2Ogjzx2wI7scdCOm0tAjkj48I31cECNoKXgjUqN4IzzG5CMmkFwjD/xYIvkHCCLhrGAiyegUIrG1iCKZD8wif/GcImZVSCJMNLgiMYlUIhZMCCH6dRwh3fw8IcDYVCGi/3ghhGbYIWUClCFExZQhI6FwIQGGICDeYeQguiDQIJSsmCBt7AggRcKcIBwPuB/wrfwfw3IQH5QplB9imRQfLnosHvd33B69K1AefxSYHjyUVB302ygdpt6YHVEsfBzxzAgchbXMHAiXABtx2+watDIAGaaAMBfUY5w")
def key6Word := (h6% "B1GRv2ZGKOoNw1O0gUfb/H/AfxciIgfTMA65RsjsfegHPoFHH5wrRxbroiAIYhUnwXP47vSNHKdBRmXufv6VPAISCOkbolQXsPFxw+pJAUWuupAL2VEiBgoEuhaX8djz9Z30ueFE9zauvOp9wfsJrtof20Ew9oAs70aBREdUekN6+iHwCSYd8EkSaPkRgrxvQUOaNgUtgXDB5giot6nFBHD7qbFuZcFC7sYUvCpgQdwIdrHc2Bv4/kjLR4xBQkO7wCyxDMHTCEcfYFLeaQDu4rr1wUGaOk2KDNzByghEuVc6DKkDnAps6GFA8WvoRHafYcEIRcrj2+0BBlBVM2BBQEn0VgilNGG5CCU322DOKQkL1haUAT+kVFdOhPlhsQgGHu+Yv7ELzqBRewE+/+qYP5tfwakIZdnOiYmRDpjHUlRhPlrATYyll0GiCD4ADqCywRFqXrswAT241RV+aO1hmwi3QfU3LCkUQ3pieKE9FXryYJ7a4ZQIwoQJmIIZFyQuU39BPHTg3EqafUGNCVq5D6FYqRoMjs8IoTvTGvg4TsFBhgk2PVCd0lEc/LBL24E7NTltIr9GQYAKRYkprRppH/Snd1CBOpNtKH4SLEF6CnBmvvugASL0iTXkITn2Gq++XYVhdAq8q46ixukl/GqjyUE5WRh0ORU0wW4L8u6ZraYhKQxhFX4hOLk2VJmWv+FpC7EnbFNOqSwkghhiITggEsgjxNOhYwtW1HwqZ8kvRONzTeE3iD5pOXEHAV0K8NOqhhHRMm2bJywhNvF/aypbiQFXCriU+W2YYTWev2+UoTZa53aLheMhUgp4aFwiJrE42GbDaOE1xVoj4INlgUwKP7AcPYuRPBqn1XIBNTCDVuztjEFHChEs0AgO0T9lmZUAoTScWqbvdjJBQgnthR5sAxlCuVMujgE0CNjOdDaPgT0JvCBIbvJRRhXsDF+BM3ZdBTvNCkE4CckLo+ucsUl7e9crQTLjvkG49fQhMwmxvCmOWJFM6hp2vmEyUmiB4/MVYS4JcRjNZ59RUGHgEqXBMcKNB9/6CAEq")
def key6Hull : Hull := (.fork 390 (.fork 338 (rays key6Word 4 0 9) (rays key6Word 4 9 9)) (.fork 458 (rays key6Word 4 18 9) (rays key6Word 4 27 9)))
def key6 := row (curveM 36 295 key6Head key6Hull) 546
private theorem key6Valid : RangeCost.check 36 436 key6Grid key6Hull = true := by decide +kernel
def sign12Grid := grid Nat.mul 18446798701602677395 218 sign5 sign11
def sign12Head := early (h6% "ARk7SwEZFTUBGO8JARjIxgEYom0BGHv9ARhVdgEYLtgBGAgjARfhVgEXunIBF5N2ARdsYwEXRTcBFx3zARb2lwEWzyIBFqeVARZ/8AEWWDEBFjBZARYIaAEV4F4BFbg6ARWP/AEVZ6UBFT8zARUWqAEU7gIBFMVBARScZgEUc28BFEpeARQhMgET9+oBE86GAROlBwETe2wBE1G0ARMn4AES/fABEtPjARKpuAESf3EBElUNARIqigER/+oBEdUtARGqUAERf1YBEVQ9AREpBQEQ/a4BENI4ARCmoQEQeuwBEE8WARAjIAEP9woBD8rUAQ+efAEPcgMBD0VpAQ8YrgEO69ABDr7RAQ6RrwEOZGoBDjcCAQ4JdwEN28kBDa33AQ2AAQENUecBDSOoAQz1RQEMxrwBDJgNAQxpOQEMOj8BDAsfAQvb1wELrGkBC3zUAQtNFwELHTIBCu0kAQq87gEKjI8BClwHAQorVQEJ+nkBCclyAQmYQQEJZuUBCTVdAQkDqQEI0ckBCJ+9AQhtgwEIOxwBCAiHAQfVwwEHotEBB2+wAQc8YAEHCN8BBtUuAQahTAEGbTgBBjjzAQYEewEFz9EBBZrzAQVl4gEFMJwBBPshAQTFcgEEj4wBBFlwAQQjHQED7JMBA7XQAQN+1QEDR6EBAxAzAQLYiwECoKgBAmiJAQIwLgEB95YBAb7BAQGFrQEBTFsBARLJAQDY9wEAnuQBAGSPAQAp+AD/7x4A/7P/AP94nQD/PPQA/wEGAP7E0QD+iFMA/kuNAP4OfQD90SMA/ZN9AP1ViwD9F0wA/Ni/APyZ4gD8WrYA/Bs4APvbaAD7m0UA+1rOAPsaAgD62N8A+pdkAPpVkAD6E2MA+dDbAPmN9gD5SrQA+QcSAPjDEQD4fq4A+DnoAPf0vQD3ry0A92k2APci1gD23AwA9pTWAPZNMgD2BSAA9bydAPVzpwD1Kj0A9OBdAPSWBgD0SzQA8//nAPO0HADzZ9IA8xsFAPLNtQDyf94A8jF/APHilgDxkx8A8UMYAPDygADwoVIA8E+NAO/9LwDvqjMA71aXAO8CWQDurXUA7lfnAO4BrgDtqsQA7VMoAOz61ADsoccA7Ef7AOvtbQDrkhkA6zX6AOrZDQDqe0wA6hy0AOm9PwDpXOgA6PuqAOiZgADoNmQA59JRAOdtQADnBywA5qANAOY33QDlzpYA5WQvAOT4ogDki+YA5B3zAOOuwADjPkUA4sx4AOJZUADh5MEA4W7BAOD3RQDgfkIA4AOpAN+HcADfCYYA3onfAN4IawDdhRkA3P/ZANx4mADb70QA22PHANrWDQDaRf8A2bOFANkehADYhuEA1+x+ANdPPADWrvgA1guPANVk2QDUuqwA1AzaANNbMgDSpX8A0euFANEtBgDQabwAz6FbAM7TjgDN//oAzSY5AMxF1wDLXlcAym8qAMl3rgDIdy8Ax2zcAMZXyADFNt8AxAjhAMLMVQDBf30AwCA+AL6sDAC9H8AAu3doALmt5gC3vKgAtZqPALM7MACwi34ArXBfAKm0KQClA+0AnmBWAJL6sA")
def sign12Word := (h6% "ve7O8ne4F039yikAIATtEe1msqIiAMIW9vHBoBeMIxmZgB/yU6pia7ViHwDbtJ11wygXyu4h3eAf36pLua2NIhIA6GrgF8lYGApgnOLgH81ur89b4UIGAP2ZU9f+qBhKfEkwAB+7QziDswaB+wDwkwiiEzAYi0Lp80AfqdGcWlSFYfAA6CH0U79oGMy2Rw3gH5h89gRHu+HmAODURn3TcBkO2C0gwB+HUFbZbjth3ADW+Rz5+egZUaptmSAfdlbd6NoYYdMA03s8Ra94GZUu3r2AH2VrBTshc+HKANvmTChEyBnZZ1u6QB9Ucs6NckDBwgDQ8fl48NgaHlXEruAfQ+nZAH4d4boA0omWxn5wGmP7/rtgHzNRTXoFPoGyANIWkxFD0BqqW/QNYB8i33n8NnpBqgDOOf1FXrga8XeT7aAfEplE361QgaMAzRMcyRE4GzlQ0s2AHwJmmJaRloGbAOTspfLvkBuB6apVAB7x6m0ianJhlQDna1QSAqgby0QZcKAe4dzYIJ6SIY4A5c/inMkQHBViJF9AHtH5x+oaRiGHAO83qZCSYBxgRdTAQB7CA7xztNZhgQECKZEQWnAcq/E5omAesf2jqKA8IXsBDqpXXGDgHPhmZ5GAHqIn29QDyQF1ASDMqLJaWB1Fp3ilwB6SUJxDa23hbwEpxeI1WLgdk7aMkkAegrFM5MsEgWoBJcqHt7Z4HeKVyLPgHnNcytXmEyFkAR3nrrIA8B4yR1gggB5kL9tG8mThXgEWaF6KnnAegs1rtkAeVRgnjU05oVgBE8kX4QUgHtQqOirgHkYC2LSTT+FTARAnFY1sGB8mYAAbYB43BtqGK79hTgEF8CZ7eOgfeXEAG8AeKDoqEIP5YUgBA/fYz3lIH81fgsbAHhlhXpRPUMFDAP21cMTcgCAiLdbOQB4Kr2iLJ4BBPgD7ULC29nggd95RCyAd/AVRQIyOoTkA+oLONnwIIM5zTI4AHe1me2+hG2E0APV8CaoWeCEl7yqvgB3e7KYbmC/hLwD3f54ENxAhflRTIWAd0GyCy8wnoSo")
def sign12Hull : Hull := (.fork 391 (.fork 339 (rays sign12Word 4 0 9) (rays sign12Word 4 9 9)) (.fork 458 (rays sign12Word 4 18 9) (rays sign12Word 4 27 9)))
def sign12 := row (curveM 36 295 sign12Head sign12Hull) 546
private theorem sign12Valid : RangeCost.check 36 436 sign12Grid sign12Hull = true := by decide +kernel
def key12Grid := grid Nat.mul 18447261662779191468 218 key5 key11
def key12Head := early (h6% "CpmUpwqYHnwKlqd3CpUvlgqTttkKkj09CpDCwgqPR2YKjcsoCoxOBgqKz/4KiVEQCofROgqGUHoKhM7PCoNMNwqByLIKgEQ9Cn6+1wp9OH8Ke7EzCnoo8Qp4n7gKdxWGCnWKWgpz/jIKcnEMCnDi6ApvU8IKbcOaCmwybgpqoDwKaQ0CCmd4vwpl43EKZE0VCmK1qwphHTEKX4OkCl3pAwpcTUsKWrB8ClkSkwpXc44KVdNrClQyKApSj8MKUOw7Ck9HjQpNobcKS/q2CkpSigpIqS8KRv6gCkVS3gpDpecKQfe7CkBIVgo+l7YKPOXYCjsyugo5floKN8i1CjYRyQo0WZMKMqARCjDlQAovKR4KLWunCius2gop7LQKKCsyCiZoUQokpA8KIt5pCiEXXAofTuUKHYUCChu5rwoZ7OkKGB6uChZO+goUfcsKEqsdChDW7QoPATgKDSn7CgtRMgoJdtoKB5rwCgW9cQoD3lgKAf2jCgAbTQn+N1QJ/FGzCfpqZwn4gWwJ9pa+CfSqWgnyvDsJ8MxeCe7avgns51gJ6vInCej7JwnnAlQJ5QepCeMLIgnhDLsJ3wxvCd0KOQnbBhUJ2P/+Cdb37wnU7eQJ0uHXCdDTwwnOw6QJzLFzCcqdLAnIhskJxm5GCcRTmwnCNsUJwBe8Cb32fAm70v0Jua07CbeFMAm1WtQJsy4hCbD/EgmuzaAJrJnDCapjdgmoKrEJpe9uCaOxpAmhcU4Jny5jCZzo3AmaoLIJmFXcCZYIVAmTuA8JkWUICY8PNAmMtowJilsGCYf8mwmFm0AJgzbtCYDPmQl+ZTkJe/fFCXmHMQl3E3QJdJyECXIiVglvpN8JbSQVCWqf6wloGFcJZY1NCWL+wQlgbKYJXdbxCVs9lAlYoIMJVf+vCVNbDQlQso0JTgYiCUtVvAlIoU4JRejICUMsGglAazQJPaYHCTrcgQk4DpEJNTwmCTJlLQkviZYJLKlLCSnEPAkm2lIJI+t7CSD3oQkd/q8JGwCOCRf9KQkU9GkJEeY0CQ7SdAkLuQ4JCJnpCQV06wkCSfcI/xjzCPvhwAj4pEEI9WBYCPIV5AjuxMYI62zbCOgOAQjkqBMI4TruCN3GagjaSmEI1sapCNM7GQjPp4UIzAvACMhnmgjEuuUIwQVtCL1G/wi5f2UIta5nCLHTygit71QIqgDECKYH2wiiBFMInfXmCJncTAiVtzcIkYZXCI1JWAiI/+QIhKmfCIBGKwh71SIId1YcCHLIrQhuLGAIaYC8CGTFRAhf+XAIWxy0CFYufAhRLisITBsbCEb0nghBufoIPGpqCDcFHggxiToIK/XQCCZJ5ggghHAIGqRPCBSoUggOjy8ICFeFCAH/2Qf7hpIH9On2B+4oJQfnPxkH4CydB9juSgfRgX8HyeNaB8IQrwe6Bf8Hsb9rB6k4pAegbNwHl1awB43wCweEMg0HehTdB2+Pewdkl4EHWSDVB00dNQdAe8MHMygmByUJxwcWAg8HBeruBvSS5wbhunEGzQloBrYHzQab/aAGfeUfBlm4HQYsVmsF7CEbBX4OBA")
def key12Word := (h6% "B0X+YGqWmOctU9vyoTPQCJZDUv6CIgfWWxomhuDplcy7koEzGJLgaqIVQhgIXNFMTpg47ASxiDFhMmO6IdfgJkILCPKl86eoCO56E2GcoTGwvk4v/+EB/wmCAK82+mDw9gOVS6Ew/7Rj87vdwfUJPDI3EWPg83iTntnBMFQBmccpAIHqCN3FudX+6PYB1SiBYS+qd2wNkiVB4Ah18aEGkgD4kdoLmCEvAr8UrAa9gdYIdESAZ3Yo+yi0UQyBLlr2VO9j5AHNCA8/LA7D4P3GdjHkwS22Limn/etBxQgKPHeTEOEAazIXv0EtEVHI+mk3obwH4WO0FPJxAxb6nVQBLG5Oe3QpPqG0B7Ks2S6LoQXJ4o73oSvMrq/EMcXhrAfRdDiFW5kIg/zrH6ErKxkxrNmKgaUIHa/X37UBC0Vc4ugBKoniaN2V10GdCG5P+jbKgQ4OFdqagSnptYf3Cohhlgis4sWlSKEQ3jtqNuEpSufg+k85AY8I1TkZntQRE7XhXfzhKK10k5Kl1OGJCQtTwy1jkRaVG7b3oSgQvX5X7HUhggmy8gucUPkZe/6rikEncyTf2C1UoXwJ03LrFtYpHGqep/5hJtiS8+iPZ6F2C4YCo+LvsR9hEE8TwSY4lRQsec9BcAsiofbfrbkiX2h6kWElobKeJGxEQWsLXmnW6VXxJWW8O9hBJQkvZAqLtCFlCx0FVb9MOSh0INx34SRzk3H0Ot7BXwrko4IrZ+Eriqvew+Ej3rVNWlCoAVkKn7x3RZ4BLqly/mtBI0rhVIbE5IFUCoEXlvlROTHQjDERwSK3UbU7AC1hTgotXPQDDSE1AA2m6gEiJWp1ePpnIUkKG3wPyAThODgNy1HhIZNUoOrt8cFECcIyNAchoTt4o0VwISEDRqgn+AghPwnTuxYivjk+weT41AEgcl0Jz9b6QTkJxfq8dTFZQhPqBhZBH+KiYXEt9IE1CU/Z/wn1SUVuyct74R9VcRlPTuHBMAmeYUNto5lI0pvlmoEexe3rOl99ASs")
def key12Hull : Hull := (.fork 386 (.fork 334 (rays key12Word 4 0 8) (rays key12Word 4 8 9)) (.fork 453 (rays key12Word 4 17 9) (rays key12Word 4 26 9)))
def key12 := row (curveM 36 295 key12Head key12Hull) 546
private theorem key12Valid : RangeCost.check 36 436 key12Grid key12Hull = true := by decide +kernel
def sign15Grid := grid Nat.mul 18446798701602677395 218 sign14 sign14
def sign15Head := early (h6% "pdxgAKW6/AClmYYApXf9AKVWYQClNLIApRLwAKTxGwCkzzMApK04AKSLKQCkaQYApEbQAKQkhgCkAigAo9+2AKO9MACjmpYAo3fnAKNVJACjMk0Aow9gAKLsXwCiyUkAoqYeAKKC3QCiX4cAojwcAKIYmwCh9QQAodFYAKGtlQChib0AoWXOAKFByQChHa0AoPl7AKDVMQCgsNEAoIxaAKBnywCgQyUAoB5oAJ/5kwCf1KUAn6+gAJ+KgwCfZU4An0AAAJ8amQCe9RoAns+BAJ6p0ACehAUAnl4gAJ44IgCeEgoAnevYAJ3FjACdnyYAnXilAJ1SCQCdK1MAnQSBAJzdlQCctowAnI9oAJxoKQCcQM0AnBlVAJvxwACbyg8Am6JAAJt6VQCbUkwAmyomAJsB4gCa2YAAmrD/AJqIYACaX6MAmjbGAJoNygCZ5K8Ambt0AJmSGQCZaJ4AmT8CAJkVRgCY62gAmMFqAJiXSQCYbQcAmEKjAJgYHACX7XMAl8KmAJeXtgCXbKMAl0FsAJcWEACW6pAAlr7qAJaTIACWZzAAljsaAJYO3gCV4nsAlbXxAJWJQACVXGcAlS9mAJUCPACU1OoAlKduAJR5yQCUS/oAlB4AAJPv2wCTwYsAk5MPAJNkZgCTNZIAkwaQAJLXYACSqAIAknh2AJJIuwCSGNAAkei1AJG4aQCRh+0AkVc+AJEmXgCQ9UsAkMQEAJCSigCQYNsAkC73AI/83QCPyo0Aj5gGAI9lSACPMlEAjv8iAI7LuQCOmBUAjmQ3AI4wHQCN+8cAjcczAI2SYgCNXVIAjSgCAIzycwCMvKIAjIaPAIxQOQCMGaAAi+LCAIurnwCLdDUAizyEAIsEiwCKzEkAipO8AIpa5ACKIcAAiehOAImujgCJdH4AiToeAIj/bACIxGcAiIkNAIhNXgCIEVgAh9T7AIeYQwCHWzIAhx3EAIbf+ACGoc4AhmNEAIYkVwCF5QcAhaVSAIVlNgCFJLIAhOPEAISiawCEYKQAhB5tAIPbxQCDmKsAg1UbAIMRFACCzJMAgoeYAIJCHwCB/CcAgbWsAIFurQCBJycAgN8YAICWfQCATVQAgAOZAH+5SwB/bmUAfyLmAH7WyQB+ig0AfjytAH3upgB9n/UAfVCWAH0AhgB8r8AAfF5BAHwMBAB7uQYAe2VBAHsQsQB6u1EAemUcAHoODgB5tiAAeV1NAHkDjwB4qOEAeE06AHfwlgB3ku0AdzQ2AHbUbAB2c4YAdhF6AHWuQQB1SdAAdOQfAHR9IgB0FM4Ac6sYAHM/8wBy01MAcmUoAHH1ZgBxg/sAcRDXAHCb6ABwJRsAb6xbAG8xkwButKwAbjWMAG20FwBtMDIAbKm8AGwgkwBrlJMAawWTAGpzaQBp3eUAaUTTAGin/ABoByEAZ2IAAGa4TgBmCbkAZVXlAGScbwBj3OUAYxbJAGJJjwBhdJUAYJcnAF+wcwBev4kAXcNRAFy6hABbo5kAWny6AFlDpQBX9ZEAVo7kAFULDQBTY8EAUZCQAE+EuQBNLpQASmvgAEcKswBCdScAOyp9")
def sign15Word := (h6% "osmxnamoFLPvmjAgEe4FHGOxnqIiAKkqFr8LQBTrJMPLYBHdeRq6zHbiHwDESsjUMJAVIu0l1YARzN0NJnQo4hEA0d8UE3ZoFVtKSOUgEbysgKD0eQIFAODV8cPr4BWUPbmnoBGspLBPPwqB+QDa7usS44AVzckI7CARnRvF2fGCYe8AzuIAi96IFgfty66gEY3Y1q+Pm+HkAMSvv+c/yBZCrZsjIBF+uA/Vx3mh2gDB/3XC/ogWfgoUwOARb6AMopGpYdEAugKf8kn4FroE2k2gEWC/WbtWPMHIALgGLnQBCBb2n5HpIBFR6EDYG/ghvwCz/Lhf3xAXM9vmGQARQzl7v0h44bcAtJcfzgHoF3G7hdQAETSXWJ1y32GvALkJwl9syBewQCSOQBEmAnvDbeoBpwC4S3rDhGAX72t6RSARF55kBaBbwaAAudwpoUVAGC8/Q4tAEQlMKCq6VEGYAMJG1h3sgBhvvUGUwBD69+eqLnihkQC/+aGVhKAYsOc6Q8AQ7Od/hzgpwYoA0McApQ/gGPK++DSAEN6ha5wXS2GEAN8n0VtQUBk1RkrKgBDQfDO50w8hfQDdJ920qVAZeH8GPKAQwq3rGTs7gXcA99o/qE2gGbxrA6KgELSCCq5HGaFxAPOZT571yBoBDCEBwBCm5oEqk5KhawEMJ03L7FAaRmRBWeAQmOqF8SIJYWYBBXyP025gGox1TLLgEIuBIdJ7HSFgAP8mNYTT0BrTQTAqIBB+LIw5CoVBWgD3dxRpsOgbGsneAAAQcPOLegbEIVQA8CWSC0xYG2MRTaVgEGPOnQwA8oFOAOmx2PFzgBusGXvJ4BBWvF+KsOXhSQDnNOZB1sAb9eRqaWAQSa8DaKtnQUMA3jkm5HEgHEB0INqAEDzQpGTsU4E+ANzI0jJp+ByLyqvc4BAv6PcsE8eBOQDgux0l8QAc1+odp0AQIwATNnEfITQA1PglKQQYHSTUjfZgEBZpvYwgZQEvANeXJkkeGB1yjBoboBAJrlT3Q32BKg")
def sign15Hull : Hull := (.fork 388 (.fork 334 (rays sign15Word 4 0 8) (rays sign15Word 4 8 9)) (.fork 456 (rays sign15Word 4 17 9) (rays sign15Word 4 26 9)))
def sign15 := row (curveM 36 295 sign15Head sign15Hull) 546
private theorem sign15Valid : RangeCost.check 36 436 sign15Grid sign15Hull = true := by decide +kernel
def key15Grid := grid Nat.mul 18447261662779191468 218 key14 key14
def key15Head := early (h6% "BjRy2wYzL6YGMeu/BjCnJAYvYdUGLhvQBizVFQYrjaIGKkV2Bij8kQYnsvEGJmiWBiUdfQYj0aYGIoUQBiE3ugYf6aMGHprJBh1LLAYb+soGGqmiBhlXswYYBPwGFrF8BhVdMQYUCBoGErI3BhFbhQYQBAUGDquzBg1SkAYL+JkGCp3OBglCLQYH5bYGBohmBgUqPAYDyzcGAmtVBgEKlgX/qPgF/kZ5BfzjGAX7ftMF+hmqBfizmgX3TKIF9eTBBfR79QXzEjwF8aeVBfA7/wXuz3cF7WH5BevzhgXqhB4F6RO+BeeiZgXmMBMF5LzDBeNIdQXh0ycF4FzWBd7lggXdbSgF2/PGBdp5WgXY/eMF14FeBdYDygXUhSQF0wVrBdGEnAXQArYFzn+2Bcz7mgXLdmAFyfAFBchoiQXG3+cFxVYfBcPLLQXCPxAFwLHFBb8jSQW9k5sFvAK3BbpwnAW43UYFt0izBbWy4AW0G8wFsoNyBbDp0QWvTuUFrbKsBawVIgWqdkYFqNYUBac0iAWlkaEFo+1aBaJHsQWgoKMFnvgsBZ1OSQWbovcFmfYyBZhH9gWWmEEFlOcPBZM0XAWRgCUFj8plBY4TGQWMWj4Fip/OBYjjxwWHJiQFhWbgBYOl+QWB42kFgB8tBX5ZQAV8kZwFesg/BXj9IwV3MEMFdWGbBXORJgVxvt8Fb+rABW4UxQVsPOkFamMmBWiHdgVmqdUFZMo8BWLopQVhBQwFXx9qBV03uQVbTfMFWWISBVd0DwVVg+MFU5GJBVGc+QVPpiwFTa0cBUuxwgVJtBUFR7QQBUWxqQVDrNkFQaWaBT+b4QU9j6gFO4DnBTlvkwU3W6YFNUUVBTMr2AUxD+cFLvE2BSzPvgUqq3MFKIRNBSZaQAUkLUIFIf1KBR/KSwUdlDsFG1sPBRkeuwUW3zIFFJxqBRJWVgUQDOgFDcAVBQtvzgUJHAcFBsSyBQRpwAUCCyQE/6jOBP1CrgT62LcE+GrYBPX5AATzgx8E8QkkBO6K/QTsCJkE6YHlBOb2zwTkZ0IE4dMsBN86eATcnREE2frhBNdT0wTUp9AE0fbBBM9AjQTMhR0EycRWBMb+HwTEMl4EwWD1BL6JygS7rL0EuMmyBLXgiQSy8SEEr/tZBKz/DwSp/B8EpvJjBKPhtgSgyfEEnarpBJqEdASXVmcElCCSBJDixwSNnNIEik6CBIb3nwSDl/EEgC8+BHy9SAR5Qc8EdbyQBHItQwRuk6EEau9aBGdAHgRjhZcEX79rBFvtOwRYDqMEVCM5BFAqjQRMJCgESA+OBEPsOAQ/uZkEO3cbBDckHQQyv/QELknpBCnBOgQlJRMEIHSWBBuu0QQW0sEEEd9PBAzTTQQHrXYEAmxqA/0OqwP3kpoD8fZzA+w4SwPmVgcD4E1bA9obvwPTvm0DzTJUA8Z0DwO/f9cDuFF7A7DkRQOpMuwDoTd0A5jrFAOQRgEDhz9FA33MagNz4TIDaW77A15kPwNSq2YDRinQAzi9HwMqObADGmNtAwjp1AL1UwcC3vaNAsSNegKkO50CeGr/AjLIsQ")
def key15Word := (h6% "BkTbKXsZWMlfGpCyIKsw1YmHptbiIgbJxkwuVrjLeBgs3sCqj1gkDIuh4h0HKlzIxAwQzZatwqvAqfDxzpncL2IPB4fkE5kXyM+66jyy4KlUqZONjL8iAwiLUrrdXDjR5NytVMCot3/SNBVZQfgIPeXqmmaw1BSUTyMAqCFMYFA3S2HtB7U5BjBksNZKIIVLYKeNzE/VwZMB4geJDvdpQQjYhZDcBECm+nHAXeMH4dgHOk57kvLo2sb1CPnApmkMLGiigKHPBwHJV1kmEN0OXOu8YKXYqydAwr/Bxgbcc2pOCLjfW9iOMSClSUXu3o7WAb0G5oMsWT6w4a94JQHApLpfnJVxVAG1BvOVe+EM0OQJTBAPIKQsmOd+TB2BrQbJ0cT8Z7DmaWTa5KCjoNHeWqmXQaUG1k0I06wg6M/TPSxgoxU/5UXrBIGdBzglrb/YUOs8qBsk4KKJWKKUMkFhlgdUScHSlPjtr/SGGACh/5JA0J1uoY8HqxomVizQ8CnJvNMAoXXAuZMFsiGICAQ4reRZ0PKqOSwf4KDs2AvGBpABgghCcaiYjlj1MVRvQECgZTKD3Yf0wXsJK2eiX1V4978tUGkAn9u+EZB6GmF1CSuKcn3FQPpT1ck/gJ9WtWWupDLhbwnOaOxjawD872ADWECez+m5ut0zIWkKMku24qDQ/5HeWLagnkrfNCrNF8FjCdewScmjWQI7Y1RN4J3JocY5edeBXgmDyp/FGTkE7AGyhCCdSSa9ewl3YVgJR+KnxRlBB6PMYbWgnMkoZ1y68kFSCQRiPAjPiQpi1oK6QJxKHqTApc+BTAjFqhNFD5ENKTNpbECby9MNzIUfwUcIjXNl9xqBD/b2nTAgm05AsKAJ6WFBCJhnz8+s2RLMM9l+AJrQcq/UMf0BPAgyqomK6gEVqP8ObMCaVS85Yd4GQTcIOAdk/js5GI1sYT4AmdkFjmlW5CEyB/smJrpIqRt5kCzsAJletO2RSqbBLAgY05s+vMkebX8CuSCY47R2TSmBwSg")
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
def sign7Grid := grid Nat.mul 18446798701602677395 546 sign6 sign6
def sign7Head := early (h6% "Anx9KQJ8OQUCe/S3AnuwQQJ7a6ACeybXAnrh4wJ6nMUCeld8AnoSCQJ5zGsCeYaiAnlArQJ4+owCeLQ/AnhtxgJ4JyACd+BNAneZTQJ3UiACdwrFAnbDOwJ2e4QCdjOdAnXriAJ1o0MCdVrPAnUSKwJ0yVcCdIBSAnQ3HAJz7bUCc6QdAnNaUgJzEFYCcsYmAnJ7xAJyMS8CceZmAnGbagJxUDkCcQTTAnC5OAJwbWUCcCFdAm/VHwJviKsCbzwBAm7vHwJuogYCblS1Am4HKwJtuWkCbWttAm0dOAJszsgCbIAeAmwxOQJr4hgCa5K7AmtDIgJq80wCaqM5AmpS5wJqAlgCabGJAmlgfAJpDy4CaL2hAmhr0wJoGcMCZ8dyAmd03gJnIgcCZs7uAmZ7kAJmJ+4CZdQGAmV/2QJlK2YCZNatAmSBqwJkLGICY9bRAmOA9gJjKtECYtRiAmJ9qAJiJqICYc88AmF3hwJhH4gCYMc+AmBuqAJgFcUCX7yTAl9jEgJfCUECXq8dAl5UqAJd+d4CXZ7BAl1DTgJc54QCXItkAlwu6wJb0hoCW3TvAlsXaQJauYgCWltKAln8rwJZnbYCWT5dAljepQJYfosCWB4PAle9MAJXW+0CVvpFAlaYNgJWNcECVdLjAlVvnAJVC+oCVKfNAlRDQwJT3ksCU3jkAlMTDQJSrMQCUkYIAlHe2QJRdzQCUQ8YAlCmhAJQPXcCT9PwAk9p7AJO/2sCTpRqAk4o6QJNvOYCTVBfAkzjUwJMdcACTAelAkuZAAJLKc8CSroQAkpJwwJJ2OQCSWdyAkj1awJIgs0CSA+XAkebxgJHJ1gCRrJMAkY8ngJFxk4CRU9YAkTXugJEX3ICQ+Z/AkNs3AJC8ogCQneBAkH7wwJBf0wCQQIaAkCEKQJABXcCP4YBAj8FxAI+hLwCPgLnAj2AQgI8/MkCPHh5AjvzTQI7bUQCOuZYAjpeiAI51c8COUwpAjjBkQI4NgUCN6l+Ajcb+wI2jXQCNf3nAjVtTgI026UCNEjmAjO1DQIzIBMCMon0AjHyqwIxWjACMMB+AjAljwIviV0CLuviAi5NFQItrPECLQttAixohAIrxCwCKx5eAip3EgIpzj4CKSPbAih33wInykACJxr1AiZp8wIltzACJQKhAiRMOQIjk+4CItmzAiIdegIhXzcCIJ7bAh/cWAIfF54CHlCdAh2HRgIcu4UCG+1KAhscgAIaSRQCGXLuAhiZ8gIXvhUCFt8/AhX9UwIVGDgCFC/PAhND+gISVJoCEWGLAhBqqwIPb9QCDnDcAg1tmgIMZeACC1l9AgpIPQIJMegCCBZDAgb1DgIFzgUCBKDcAgNtRAICMuUCAPFjAf+oVgH+V04B/P3TAfubXQH6L1oB+LkmAfc4DgH1q0oB9BH4AfJrHwHwtaIB7vBBAe0ZjgHrL+MB6TFaAecbvQHk7HIB4qBgAeAz0wHdokcB2uYrAdf4fwHU0EwB0WHSAc2dKwHJbBYBxK3nAb8vywG4mqIBsEoqAaSl/AGQI7w")
def sign7Word := (h6% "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")
def sign7Hull : Hull := (.fork 694 (.fork 426 (.fork 349 (rays sign7Word 4 0 12) (rays sign7Word 4 12 13)) (.fork 524 (rays sign7Word 4 25 13) (rays sign7Word 4 38 13))) (.fork 981 (.fork 792 (rays sign7Word 4 51 13) (rays sign7Word 4 64 13)) (.fork 1215 (rays sign7Word 4 77 13) (rays sign7Word 4 90 13))))
def sign7 := row (curveM 128 290 sign7Head sign7Hull) 1501
private theorem sign7Valid : RangeCost.check 128 1092 sign7Grid sign7Hull = true := by decide +kernel
def key7Grid := grid Nat.mul 18447261662779191468 546 key6 key6
def key7Head := early (h6% "GIzjNBiKJnsYh2gjGISoKhiB5o0YfyNJGHxeXBh5l8MYds99GHQFhRhxOdoYbmx4GGudXRhozIcYZfnyGGMlmxhgT4EYXXefGFqd9BhXwnwYVOUzGFIGGRhPJSgYTEJfGElduRhGdzUYQ47PGECkgxg9uE8YOsovGDfaHxg06B4YMfQmGC7+NhgsBkkYKQxdGCYQbRgjEncYIBJ2GB0QZxgaDEYYFwYQGBP9wRgQ8zsYDeaVGArX0RgHxuoYBLPaGAGenRf+hy4X+22IF/hRpxf1M4cX8hMjF+7wdxfry3wX6KQxF+V6jxfiTpMX3yA3F9vveBfYvFAX1Ya7F9JOtBfPFDcXy9c+F8iXxhfFVcgXwhE/F77KJxe7gHsXuDQ1F7TlUBexk8YXrj+TF6rosBenjxkXpDLHF6DTtBedcdwXmg04F5alwheTO3QXj85IF4xeNheI6zoXhXVNF4H8aBd+gIQXewDPF3d99hdz+DUXcG+BF2zjzBdpVQoXZcMuF2IuLxdelgIXWvqbF1db8hdTufwXUBSxF0xsBRdIv/IXRRBtF0Fdbxc9pu4XOezgFzYvPhcybf8XLqkYFyrggRcnFDAXI0QdFx9wPRcbmIcXF7zyFxPdchcP+f4XDBKMFwgnEhcEN4QXAEPXFvxMAhb4T/gW9E+uFvBLGRbsQi0W6DTeFuQjIBbgDOYW2/IkFtfSzRbTrtUWz4YtFstYyBbHJpkWwu+RFr6zoha6cr4WtizWFrHh2xatkb4WqTxvFqTh3RaggfoWnBy0Fpex+xaTQb0WjsvqFopQbhaFzzkWgUg2Fny7VRZ4KIAWc4+lFm7wrxZqS4oWZaAgFmDuXBZcNikWV3dwFlKyGxZN5hEWSRM7FkQ5gBY/WMkWOnD7FjWB/BYwi7EWK44AFiaIzBYhe/kWHGdpFhdK/xYSJp0WDPohFgfFbRYCiGAV/ULWFff0pRXynbUV7T3hFefVBBXiYvcV3OeSFddirBXR1BwVzDu2FcaZTxXA7LoVuzXIFbV0SRWvqA4VqdDjFaPulBWeAOwVmAe0FZICtBWL8bEVhdRvFX+qsBV5dDMVczC4FWzf+RVmgbAVYBWUFVmbWxVTErYVTHtWFUXU5hU/HxEVOFl+FTGD0BUqnaYVI6aeFRyeURUVhFQVDlg3FQcZhxT/x80U+GKKFPDpPRTpW14U4bhhFNn/sRTSMLUUykrNFMJNURS6N5EUsgjXFKnAYBShXWQUmN71FJBD7BSHi/EUfrYBFHXBEBRsrAYUY3W/FFodCBRQoKAURv8zFD03WRQzR5UUKS5SFB7p4xQUeH0UCdg4E/8HChP0AsYT6MkUE91XcxPRqy4TxcFfE7mW4BOtKEsToHHwE5NvyxOGHX0TeHY9E2p0zBNcE2YTTUusEz4WjhMubDUTHkPcEw2TrRL8UJES6m34EtfdiRLEjtISsG7MEptnTxKFXkwSbjTHElXFshI74+QSIFefEgLa7RHjFDQRwI3sEZqpTxFwiAURQOPjEQnBrhDHvHUQdG80D//38A8zTGI")
def key7Word := (h6% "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")
def key7Hull : Hull := (.fork 694 (.fork 428 (.fork 349 (rays key7Word 4 0 12) (rays key7Word 4 12 13)) (.fork 520 (rays key7Word 4 25 12) (rays key7Word 4 37 13))) (.fork 969 (.fork 779 (rays key7Word 4 50 12) (rays key7Word 4 62 13)) (.fork 1207 (rays key7Word 4 75 13) (rays key7Word 4 88 13))))
def key7 := row (curveM 128 290 key7Head key7Hull) 1501
private theorem key7Valid : RangeCost.check 128 1092 key7Grid key7Hull = true := by decide +kernel
def sign16Grid := grid Nat.mul 18446798701602677395 546 sign12 sign15
def sign16Head := early (h6% "Aep7MQHqOkAB6fkqAem37QHpdokB6TT/AejzTQHosXQB6G90AegtTAHn6vsB56iDAedl4gHnIxgB5uAlAeadCQHmWcMB5hZTAeXSugHljvYB5UsHAeUG7gHkwqkB5H45AeQ5nQHj9NUB46/hAeNqwAHjJXMB4t/4AeKaUAHiVHoB4g52AeHIQwHhgeIB4TtSAeD0kgHgraMB4GaEAeAfNQHf17UB35ADAd9IIQHfAAsB3rfCAd5vSAHeJpwB3d29Ad2UqwHdS2UB3QHrAdy4PQHcbloB3CRCAdvZ9AHbj3AB20S1Adr5xAHarpsB2mM7AdoXogHZy9EB2X/HAdkzhAHY5wcB2JpPAdhNXQHYAC8B17LGAddlIQHXFz8B1skgAdZ6xAHWLCkB1d1QAdWOOAHVPuEB1O9JAdSfcQHUT1gB0/79AdOuYAHTXYAB0wxdAdK69gHSaUoB0hdaAdHFJAHRcqcB0R/RAdDMsQHQeU0B0CWjAc/RtAHPfXwBzyj8Ac7UMwHOfx8Bzim/Ac3UEwHNfhkBzSfRAczROgHMelQBzCMcAcvLkwHLc7gByxuJAcrDBwHKajAByhEDAcm3gAHJXaUByQNyAcio5gHITgEBx/LAAceXJAHHOysBxt7UAcaCHwHGJQsBxceWAcVpvwHFC4YBxKzqAcRN6AHD7oIBw460AcMufgHCzeABwmzXAcILYwHBqYMBwUc1AcDkeAHAgUoBwB2sAb+5mgG/VRQBvvAZAb6KqAG+JL4Bvb5aAb1XewG88CABvIhHAbwf7gG7txQBu023Abrj1gG6eW8Bug6AAbmjCAG5NwUBuMp1AbhdVgG376YBt4FjAbcSjQG2ox8BtjMZAbXCeQG1UTwBtN9fAbRs4gGz+cEBs4X7AbMRjAGynHQBsiauAbGwOAGxOREBsME0AbBIoQGvz1MBr1VIAa7afAGuXu4BreKaAa1lfAGs55EBrGjXAavpSgGraOYBquepAapljQGp4pABqV6uAajZ4gGoVCkBp81+AadF3QGmvUEBpjOnAaWpCQGlHWIBpJCuAaQC5wGjdAgBouQMAaJS7QGhwKYBoS0vAaCYhAGgAp4Bn2t1AZ7TBQGeOUQBnZ4tAZ0BuAGcY9wBm8SSAZsj0gGagZMBmd3LAZk4cgGYkX4Bl+jmAZc+ngGWkpsBleTUAZU1OwGUg8UBk9BlAZMbDgGSY7IBkapCAZDusAGQMOwBj3DlAY6uiwGN6coBjSKPAYxYvQGLjE4Bir0qAYnrOgGJFmUBiD6PAYdjnwGGhXcBhaP4AYS/BAGD1ncBguouAYH6AwGBBcwBgA1eAX8QiwF+DyEBfQjrAXv9rwF67TEBedcvAXi7YAF3mXcBdnEiAXVCBAF0C7oBcs3YAXGH5wFwOWQBbuG/AW2AVwFsFHoBap1jAWkaMQFnieoBZetyAWQ9ggFifqcBYK0xAV7HKwFcykYBWrPDAViAWwFWLA4BU7HtAVELxgFOMakBSxkvAUe0TAFD71kBP62OATrCQwE04UgBLXv7ASMz+wERa0Q")
def sign16Word := (h6% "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")
def sign16Hull : Hull := (.fork 694 (.fork 429 (.fork 349 (rays sign16Word 4 0 12) (rays sign16Word 4 12 13)) (.fork 521 (rays sign16Word 4 25 12) (rays sign16Word 4 37 13))) (.fork 969 (.fork 780 (rays sign16Word 4 50 12) (rays sign16Word 4 62 13)) (.fork 1203 (rays sign16Word 4 75 13) (rays sign16Word 4 88 13))))
def sign16 := row (curveM 128 290 sign16Head sign16Hull) 1501
private theorem sign16Valid : RangeCost.check 128 1092 sign16Grid sign16Hull = true := by decide +kernel
def key16Grid := grid Nat.mul 18447261662779191468 546 key12 key15
def key16Head := early (h6% "Er1dKhK6zcQSuDzjErWqhBKzFqQSsIFCEq3qWxKrUe0SqLf2EqYccxKjf2ESoOC/Ep5AiRKbnr4SmPtaEpZWXBKTr8ASkQeFEo5dphKLsiMSiQT4EoZWIhKDpZ8SgPNrEn4/hRJ7ieoSeNKVEnYZhhJzXrgScKIpEm3j1RJrI7oSaGHVEmWeIxJi2KASYBFKEl1IHRJafRcSV7A0ElThcBJSEMkSTz47EkxpwhJJk0MSRrrUEkPgdhJBBCUSPiXcEjtFlhI4Y08SNX8EEjKYrxIvsE0SLMXaEinZUhIm6rASI/nxEiEHEBIeEgkSGxrZEhghexIVJeoSEigjEg8oIRIMJeASCSFcEgYakBIDEXgSAAYPEfz4URH56DkR9tXBEfPA5hHwqaMR7Y/yEepzzxHnVTQR5DQdEeEQhBHd6mQR2sG5EdeWexHUaKYR0Tg1Ec4FIBHKz2MRx5b5EcRb2hHBHgERvdyoEbqYcRG3UZgRtAgPEbC7yxGtbMERqhrmEabGLxGjbpQRoBQKEZy2iRGZVgcRlfJ9EZKL4RGPIisRi7VUEYhFUxGE0iERgVu1EX3iBxF6ZQ8RduTEEXNhHxFv2hYRbE+iEWjBuhFlMFURYZtqEV4C8BFaZt8RVscsEVMjzhFPfLwRS9HsEUgjVBFEcOoRQLqjET0AdhE5QlcRNYA8ETG6GREt7+URKiGSESZPFhEieGYRHp10ERq+NREW2pwREvKeEQ8GKxELFTkRBx+5EQMlnhD/JtoQ+yNgEPcbHxDzDgsQ7vwVEOrlLBDmyUIQ4qhHEN6CKxDaVt0Q1iZMENHwaRDNtSAQyXRhEMUuGRDA4jYQvJClELg5UhCz3CoQr3kZEKsQChCmoOgQoiueEJ2wFhCZLjkQlKXxEJAXJhCLgcAQhuWmEIJCwBB9mPQQeOgnEHQwPxBvcSAQaqquEGXczBBhB1wQXCpAEFdFUBBSWHcQTWOVEEhmiBBDYS0QPlNfEDk8/BA0HdwQLvXaECnEzxAkipEQH0b5EBn52hAUowkQD0JZEAnXmxAEYqAP/uM3D/lZLA/zxEwP7iRhD+h5NA/iwooP3QAqD9cx1w/RV1EPy3BXD8V8pw+/e/sPuW4LD7NSjg+tKTYPpvG0D6Crtg+aVuUPk/LrD41/ag+G/AQPgGhXD3nD+g9zDoUPbEeHD2VujQ9egx8PV4S/D1By6w9JTRoPQhK/DzrDRQ8zXg8PK+J8DyRP4g8cpY0PFOKsDw0GMw8FD90O/P7HDvTSAg7siJUO5CGBDtubtg7S9hkOyi9+DsFGqQ64OkkOrwj8DqWxRw6cMZgOkohBDoizeQ5+sVUOdH/IDmocoQ5fhX8OVLfZDkmw7A4+bb8OMusYDicldA4bGQEODsGPDgIaiw31HuoN58kcDdoS+A3L9aYNvWmADa5l8g2e4VINjtCpDX4neA1s12oNWs/pDUf9qA00SfINH5nHDQnM3wzyu+UM2jZJDL//HQyjyF4MhSvHDGOfSww+YdYMFFi6C+PNpAup1QkLYPhMCvvO7gpNMYQ")
def key16Word := (h6% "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")
def key16Hull : Hull := (.fork 695 (.fork 428 (.fork 347 (rays key16Word 4 0 12) (rays key16Word 4 12 13)) (.fork 522 (rays key16Word 4 25 12) (rays key16Word 4 37 13))) (.fork 983 (.fork 788 (rays key16Word 4 50 12) (rays key16Word 4 62 13)) (.fork 1208 (rays key16Word 4 75 12) (rays key16Word 4 87 13))))
def key16 := row (curveM 128 290 key16Head key16Hull) 1501
private theorem key16Valid : RangeCost.check 128 1092 key16Grid key16Hull = true := by decide +kernel
def sign17Grid := grid Nat.mul 18446798701602677395 546 sign15 sign15
def sign17Head := early (h6% "AXkAmQF4wiABeIOEAXhEwwF4Bd0Bd8bTAXeHpAF3SFABdwjWAXbJNwF2iXMBdkmIAXYJdwF1yT8BdYjhAXVIXAF1B7ABdMbcAXSF4QF0RL4BdANyAXPB/gFzgGIBcz6cAXL8rgFyupUBcnhTAXI16AFx81EBcbCQAXFtpQFxKo4BcOdMAXCj3gFwYEQBcBx+AW/YiwFvlGsBb1AfAW8LpAFuxvwBboImAW49IQFt9+wBbbKHAW1s8wFtJzABbOE+AWybGwFsVMgBbA5DAWvHjgFrgKYBazmNAWryQQFqqsIBamMQAWobKgFp0xEBaYrDAWlCQAFo+YcBaLCaAWhndgFoHhwBZ9SKAWeKwgFnQMIBZvaKAWasGgFmYXABZhaNAWXLcAFlgBkBZTSHAWTougFknLEBZFBsAWQD6gFjtysBY2ouAWMc8wFiz3oBYoHBAWIzyAFh5Y8BYZcVAWFIWgFg+VwBYKoKAWBacgFgCpsBX7qDAV9qKAFfGYsBXsipAV53ggFeJhUBXdRhAV2CZgFdMCIBXN2UAVyKvAFcN5kBW+QrAVuQcAFbPGcBWugRAVqTbAFaPncBWekyAVmTnAFZPbMBWOd4AViQ6gFYOgcBV+LPAVeLQQFXM10BVtsgAVaCiwFWKZwBVdBSAVV2rgFVHKwBVMJOAVRnkQFUDHUBU7D5AVNVGwFS+NsBUpw3AVI/LwFR4cEBUYPsAVElrwFQxwoBUGf6AVAIfgFPqJYBT0g/AU7negFOhkMBTiSbAU3CgAFNX/ABTPzqAUyZbQFMNXYBS9EGAUtsGQFLBq8BSqDHAUo6XQFJ03EBSWwCAUkEDAFIm5ABSDKKAUfI+QFHXtwBRvQwAUaI8wFGHSQBRbDAAUVDxgFE1jMBRGgFAUP5OQFDic8BQxnDAUKpEgFCN7wBQcW8AUFTEgFA37kBQGuvAT/28wE/gYABPwtUAT6UawE+HMQBPaRbAT0rLQE8sTcBPDZ2ATu65gE7PoMBOsFKATpDOAE5xEgBOUR2ATjDwAE4Qh8BN7+SATc8EgE2t5sBNjIqATWruQE1JEMBNJvDATQSNQEzh5IBMvvVATJu+QEx4PgBMVHLATDBbQEwL9YBL50BAS8I5gEuc34BLdzCAS1EqgEsqy4BLBBGAStz6QEq1g4BKjatASmVuwEo8zABKE7/ASepIAEnAYUBJlglASWs8wEk/+EBJFDkASOf7AEi7OwBIjfVASGAlgEgxyABIAteAR9NOAEejKgBHcmZAR0D9AEcO6IBG3CMARqimQEZ0a8BGP2xARgmgwEXTAYBFm4ZARWMmAEUp2ABE75HARLRJQER38wBEOoLAQ/vsAEO8IEBDexEAQzitwEL05UBCr6RAQmjWQEIgZMBB1jeAQYozAEE8OkBA7CyAQJnlQEBFPMA/7gYAP5QOwD83HkA+1vRAPnNHwD4LxIA9oAmAPS+lgDy6E0A8PrTAO7zMwDszdEA6oY7AOgW3ADleIwA4qHsAN+GVQDcFBkA2DFaANO2DgDOXiEAx6rIAL5nYgCumQA")
def sign17Word := (h6% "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")
def sign17Hull : Hull := (.fork 695 (.fork 428 (.fork 347 (rays sign17Word 4 0 12) (rays sign17Word 4 12 13)) (.fork 522 (rays sign17Word 4 25 12) (rays sign17Word 4 37 13))) (.fork 980 (.fork 786 (rays sign17Word 4 50 12) (rays sign17Word 4 62 13)) (.fork 1199 (rays sign17Word 4 75 12) (rays sign17Word 4 87 13))))
def sign17 := row (curveM 128 290 sign17Head sign17Hull) 1501
private theorem sign17Valid : RangeCost.check 128 1092 sign17Grid sign17Hull = true := by decide +kernel
def key17Grid := grid Nat.mul 18447261662779191468 546 key15 key15
def key17Head := early (h6% "DkxXSw5J6esOR3sqDkULBg5CmXwOQCaLDj2yMA47PGoOOMU2DjZMkg4z0nsOMVbwDi7Z7Q4sW3IOKdt7DidaBg4k1xIOIlKaDh/MnQ4dRRoOGrwLDhgxcQ4VpUgOExeNDhCIPg4N91kOC2TaDgjQwA4GOwcOA6OsDgEKrQ3+cAgN+9O4Dfk1vQ32lhIN8/S1DfFRpA3urNoN7AZVDeleEg3mtA8N5AhHDeFauA3eq0gN2/oKDdlHAg3WkioN09t+DdEi+g3OaJsNy6xcDcjuOg3GLjANw2w7DcCoWA294oENuxq1DbhQ7g21hSkNsrdiDa/nlw2tFcENqkHeDadr6g2kk+ENobm+DZ7dfg2b/x0NmR6WDZY75Q2TVwUNkG/0DY2Gqw2KmycNh61iDYS9Wg2BywgNftZoDXvfdQ145isNdeqFDXLsfQ1v7A4NbOk1DWnj6Q1m3CgNY9HrDWDFLQ1dtegNWqNgDVeOMA1UdpANUVx0DU4/0g1LIJ8NR/7QDUTaXQ1Bsz0NPolmDTtc0A04LXMNNPtHDTHGRA0ujmMNK1OcDSgV5w0k1T4NIZGZDR5K8Q0bAT0NF7R2DRRklQ0REZINDbtlDQpiBQ0HBW0NA6WRDQBCbAz82/QM+XIgDPYE6AzylEQM7yApDOuokAzoLW4M5K67DOEsbAzdpngM2hzWDNaPegzS/lsMz2luDMvQqAzINAAMxJNpDMDu2Qy9RkQMuZmfDLXo3QyyM/MMrnrVDKq9dgym+8kMozXBDJ9rUgybnG0Ml8kGDJPxDgyQFHgMjDM0DIhNNAyEYmkMgHLDDHx+NAx4hKoMdIYVDHCCZgxseYoMaGtxDGRYCQxgP0AMXCEDDFf9QAxT0+MMT6TZDEtwDQxHNWwMQvTfDD6uUgw6Ya4MNg7eDDG1ygwtVloMKPB3DCSECAwgEPQMG5cgDBcWcwwSjtIMDgAgDAlqOAwEzQgMAChzC/t8WQv2yJsL8g0XC+1JrQvofjkL46qZC97OqgvZ6kUL1P1GC9AHhQvLCNoLxgEcC8DwIQu71b0LtrHDC7GEBgusTFULpwp/C6G+UgucZ5oLlwYhC5GZsAuMIg0Lhp79C4EQQwt7daALdc7UC3AbmQtqW6wLZI7CC160kgtYzM4LUtclC0zTRQtGwNYLQJ+ACzpu5Qs0LqQLLd5ZCyd9mwshC/wLGokMCxP0VQsNTVoLBpObCv/Gkgr45bIK8fBoCurmGwrjxigK3I/SCtVCIwrN3OUKxl9ICr7IdQq3F44Kr0upCqdj1AqfXw4KlzxMCo76bgqGmEkKfhScCnVuFQpso0kKY7K4ClqaxwpRWb4KR+3JCj5U7Qo0jQ0KKpPiCiBm9QoWA50KC2b4CgCN4gn1dPMJ6hhvCd50PgnSg+MJxkJoCbmqTwmstX8Jn10oCZGZpgmDYl4JdK2OCWVwFwlVnTUJRSYqCTP5xwkiA9gJDyxZCPtWjwjmX30I0BvuCLhVrAiex1EIgxXpCGTGuQhDLkMIHVG/B/GtKwe9rPkHfIWnByKNdgaJUZw")
def key17Word := (h6% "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")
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
def sign8Grid := grid Nat.mul 18446798701602677395 1501 sign7 sign7
def sign8Head := early (h6% "BSMGaQUiX5oFIbgtBSEQHQUgZ2UFH74DBR8T8QUeaSwFHb2wBR0RegUcZIcFG7bUBRsIXQUaWSEFGakcBRj4SwUYRq0FF5Q+BRbg/AUWLOQFFXf1BRTCKgUUC4MFE1P8BRKbkgUR4kQFESgNBRBs7AUPsN4FDvPfBQ417QUNdwUFDLckBQv2RgULNGgFCnGHBQmtoAUI6LAFCCKyBQdbowUGk4AFBcpFBQT/7gUENHYFA2fNBQKZ9gUByvkFAPrPBQApcwT/VuEE/oMTBP2uBAT8168E/AAPBPsnHwT6TNkE+XE5BPiUOAT3tdIE9tYBBPX0vwT1EgYE9C3RBPNIGATyYNcE8XgGBPCNngTvoZoE7rPxBO3EnQTs05cE6+DXBOrsVATp9ggE6P3qBOgD8QTnCBUE5gpNBOUKjwTkCNME4wUOBOH/NgTg90IE3+0lBN7g1gTd0kkE3MFxBNuuRATamLUE2YC2BNhmOgTXSTME1imTBNUHTATT4k4E0rqIBNGP6wTQYmYEzzHnBM3+WwTMx7AEy43RBMpQqgTJECYEx8wuBMaEqwTFOYUEw+qjBMKX6wTBQUEEv+aIBL6HogS9JHEEu7zTBLpQpgS438YEt2oOBLXvVQS0b3MEsuo6BLFffQSvzwwErjizBKycPASq+W0EqVAKBKef0wSl6IQEpCnTBKJjdQSglRYEnr5fBJze9ASa9m8EmQRnBJcIZgSVAfIEkvCEBJDTjASOqm0EjHR/BIoxCASH3z4EhX5HBIMNMASAiu8EffZeBHtOOgR4kRcEdb1hBHLRUgRvyuwEbKfoBGllrQRmAUIEYndCBF7DqARa4b4EVsvtBFJ7fQRN6EQESQgtBEPOjgQ+KzEEOAjLBDFKmgQpyFMEIUbfBBdqHAQLlXkD/J3cA+extwPCzmQ")
def sign8Word := (h6% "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")
def sign8Hull : Hull := (.fork 756 (.fork 397 (.fork 254 (.fork 213 (rays sign8Word 4 0 10) (rays sign8Word 4 10 10)) (.fork 333 (rays sign8Word 4 20 10) (rays sign8Word 4 30 11))) (.fork 547 (.fork 462 (rays sign8Word 4 41 10) (rays sign8Word 4 51 11)) (.fork 637 (rays sign8Word 4 62 10) (rays sign8Word 4 72 11)))) (.fork 1508 (.fork 1037 (.fork 885 (rays sign8Word 4 83 10) (rays sign8Word 4 93 10)) (.fork 1223 (rays sign8Word 4 103 10) (rays sign8Word 4 113 11))) (.fork 2042 (.fork 1810 (rays sign8Word 4 124 10) (rays sign8Word 4 134 11)) (.fork 2397 (rays sign8Word 4 145 10) (rays sign8Word 4 155 11)))))
def sign8 := row (curveM 256 173 sign8Head sign8Hull) 7260
private theorem sign8Valid : RangeCost.check 256 3002 sign8Grid sign8Hull = true := by decide +kernel
def key8Grid := grid Nat.mul 18447261662779191468 1501 key7 key7
def key8Head := early (h6% "NQXFHjT+duc09yHuNO/F/TToYuQ04PhzNNmGgDTSDOA0yotsNMMCADS7cHY0s9awNKw0iDSkieQ0nNakNJUaqjSNVds0hYgaNH2xTDR10VY0begcNGX1gzRd+W00VfO/NE3kXDRFyyY0PagANDV6yzQtQ2o0JQG7NBy1nzQUXvU0C/2cNAORcDP7Gk8z8pgWM+oKnzPhccUz2M1iM9AdTzPHYWMzvpl3M7XFYTOs5PUzo/dnM5r87DOR9dIziOHcM3/A0jN2knszbVaeM2QNBjNatXkzUU+/M0fboTM+WOYzNMdUMysmrzMhdr4zF7dBMw3n+zMECKwy+hkSMvAY6jLmB/Ey2+XfMtGybDLHbU4yvRY5MrKs3jKoMO4ynaIWMpMAADKISlgyfYDBMnKi4TJnsFkyXKjHMlGLxzJGWPIyOw/dMi+wGzIkOTsyGKrHMg0ESTIBRUQx9W05Mel7ozHdb/ox0UmwMcUINDG4qvAxrDFIMZ+amjGS5kExhhOPMXkh0TFsEE4xXt5FMVGK7TFEFXkxNn0QMSjA0TEa39UxDNkpMP6r0DDwVsUw4djzMNMxPzDEXn4wtV94MKYy6DCW13kwh0vIMHeOXzBnnbcwV3g2MEccLTA2h9cwJblYMBSuuzADZe8v8dzHL+AQ+C/OABQvu6eHL6kEmi+WFGgvgtPfL28/vC9bVIAvRw5xLzJppy8dYeIvB/KULvIW3C7byXguxQS+Lq3Cky6V/FgufareLmTGVy5LRj4uMSFDLhZNLy36vsYt3mmgLcE//y2jMpcthDBXLWQmEi1C/i8tIKArLPzv4yzXzU8ssRO4LIiXyixeJqssMYQKLAJnfyvQeQMrm0v6K2JYDSsk7qcq4irJKpjXMypHQvgp6vOHKYAMhykAABcoXk0GJ3zX2iXxFZk")
def key8Word := (h6% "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")
def key8Hull : Hull := (.fork 705 (.fork 364 (.fork 235 (.fork 202 (rays key8Word 4 0 10) (rays key8Word 4 10 10)) (.fork 281 (rays key8Word 4 20 10) (rays key8Word 4 30 11))) (.fork 505 (.fork 425 (rays key8Word 4 41 10) (rays key8Word 4 51 11)) (.fork 591 (rays key8Word 4 62 10) (rays key8Word 4 72 11)))) (.fork 1458 (.fork 993 (.fork 829 (rays key8Word 4 83 10) (rays key8Word 4 93 11)) (.fork 1174 (rays key8Word 4 104 10) (rays key8Word 4 114 11))) (.fork 2019 (.fork 1780 (rays key8Word 4 125 10) (rays key8Word 4 135 11)) (.fork 2387 (rays key8Word 4 146 10) (rays key8Word 4 156 11)))))
def key8 := row (curveM 256 173 key8Head key8Hull) 7260
private theorem key8Valid : RangeCost.check 256 3002 key8Grid key8Hull = true := by decide +kernel
def sign18Grid := grid Nat.mul 18446798701602677395 1501 sign16 sign17
def sign18Head := early (h6% "A40K+wOMbFgDi80hA4stUwOKjOkDievfA4lKMQOIp9wDiATdA4dhMQOGvNMDhhfCA4Vx+wOEy3sDhCRAA4N8RwOC040DgioRA4F/0AOA1MgDgCj2A398WAN+zusDfiCuA31xngN8wbgDfBD5A3tfYAN6rOoDefmTA3lFWgN4kDsDd9o0A3cjQQN2a2ADdbKOA3T4xwN0PggDc4JPA3LFmANyB98DcUkhA3CJWgNvyIgDbwaYA25DjwNtf3QDbLpBA2vz8gNrLIEDamPrA2maKwNozzsDaAMXA2c1ugNmZyADZZdEA2TGIANj868DYx/tA2JK1ANhdF8DYJyIA1/DSQNe6J0DXgx+A10u5QNcT80DW28uA1qNAwNZqUUDWMPsA1fc8QNW9E4DVgn6A1Ud7gNUMCEDU0CMA1JPJgNRW+YDUGbDA09vtQNOdrADTXutA0x+oANLf38DSn4/A0l61gNIdTcDR21XA0ZjKQNFVqADREexA0M2TANCImQDQQvqAz/y0AM+1wUDPbh6AzyXHQM7ct0DOkuoAzkhagM39BEDNsOIAzWPugM0WJADMx3zAzHfywMwngADL1h3Ay4PFAMswbwDK3BPAyoargMowLkDJ2JOAyX/RwMkl34DIyrNAyG5CAMgQgMDHsWPAx1DewMbu5MDGi2fAxiZZAMW/qUDFV0gAxO0jQMSBKMDEE0SAw6NhAMMxaADCvUCAwkbQwMHN/IDBUqVAwNSqQMBT6AC/0DgAv0lwgL6/Y8C+MeAAvaCugL0Lk0C8ckvAu9SOgLsyCgC6imLAud0ywLkqBkC4cFrAt6+agLbnGkC2FhcAtTupwLRWxICzZiaAsmhPgLFbbICwPT3ArwryAK3A7cCsWngAqtEyQKkcNcCnLnzApPPKgKJJ2kCe74EAmkh9AJIwIw")
def sign18Word := (h6% "bFyZVHwoAcNYO6+ApIAk6ySVhzxcAKCLy5Wl+AMeD4REAIzAEzVkm+K3qACpmIRU5OgDJl+tpMCMZMnI1RoxKv8ArqYPQzhIAy7GAh6AjAonGi1PiSrQALT0wfYNwAM3QrzO4IuwEfanEVRKogDDx6NwM7ADP9YZcSCLVm7E4/oCinUAyB2h0rYAA0iAVF/Aiv2FKNl1FKpIANaxlk9iKANRQaqWIIqlAlj+RHPqHQDpU2q0V0gDWhpZsmCKTPzYQHbGifIA57nBrhF4A2MKn/cAifXVkGtqImnIAN4EsnJokANsErxMQImfXoyICtxJngDXzG8wTagDdTLuQoCJSWaXZl5rKXUAzzYTfmhoA35rdhNAiPQGVjJFUelNAMk0/yw52AOHvJSjgIifJW6KojFpJgDBtQMytiADkSaLhUCIStW/RD3UyP8AvFGoeT8oA5qpnPlgh/cEA2BsGujZALrdXEBzIAOkRgvxYIejqPYLuJzotAC4ln2VPHADrfwcEUCHUNMI9IIkyI8AtYkSVm4gA7fMEbGAhv5/G/+ZquhsALNBiVjwYAPBtjHgwIasoqD/f9moSQC1Yn+RSmgDy7rCZeCGWyWo79UNaCgAte1g6t4gA9XaCcGghgoV06YlYqgIAL1iqHpDeAPgFE8xAIW5PluX0SyH6wDDSX7eh7AD6mnaruCFaLLqd3eWR88AwK3/PKHIA/Ta9PYghRiGcGMajKe1ANDqqXtp8AP/Z+eDYITIPbHZ4DlHnADulXIwpyAEChD8l4CEd8udL/IJZ4cBD+KcZgPQBBTWfzkghCdBqFqn0ud0AQ5q82TFeAQfuLs3IIPXM7rQYyUnYgETTfawhwgEKrf9KmCDhvv3OHM2p1ABGQFuu4qgBDXUknhAgza3s/KjJuc9AQDk9+avkARBDslUQILm8BVK+i+HKgD4+At/70AETGbwwoCClwU2vhlaBxQA7khEbtIwBFfdWJnggkdpYryjwsb7AOpMXe2ASARjclGGQIH4KNTeNYHG3wDvy+QQV5AEbyYtCmCBqVk7be2nZsAA/lxx36eQBHr5PYKAgVsMZjLhuMagARoFZYAsCASG69YmoIENNjAcwJ2GgAEpU2WRMZAEkv5LDGCAwDa4jhzZJmEBIh4Gzl4oBJ8w8SnggHQ8nC3uuAZCASMh+ggGQASrhB5XwIAoy2RR0cMmJAEdZ84qEygEt/gpU2B/3iK/fp79JgYBE0UpcDGwBMSNacGgf5RCLmsZAWXoAQa5fDufSATRRDgxAH9LJoSHcwhFyQD2GMwzXSgE3hzuHEB/AtBkBL8QJawA73SYJsV4BOsX5eygfrr+yZ9BO2WQAOlFjwNVGAT4NXr8gH5zvylHwWnldgDmAACnCGgFBXYJmeB+LQ73gVvd5VwA5tWXDScwBRLZ7wjgfebzOz23OoVBANsj6P1xMAUgYYmGYH2hrfKPSVplJwDfgm+c4RAFLg04SoB9XMf0p3YpZQ4A3Dp1JBhQBTvdW4tgfRiM8CCm0UT2ANzg517c6AVJ0lR/gHzUyzRMMv3E3wDhhiVgm+AFV+yFYOB8kYvYxgDvBMgA6pG/laogBWYsUW9AfE6/GBEHwGSyAOvQXsScIAV0khzzIHwMjtaNepiknQDy4yMXOwgFgx5NQGB7yrjkZ3GPxIkA+pqMCqAwBZHRSLkge4lOFFJykaR2ARZKLlPWcAWgq3bQgHtH+sPcmVEEYwEagkIQGigFr61ADWB7B2hRaYQdRFEBKRXQ73HIBb7XDg2gescLZfPwc0Q/AToq1paEcAXOKUuIgHqHBEWCVlWELgFSAiIPsrAF3aRkUgB6RzxzSA/F5B0BWCkV20PABe1IxV2geggXFLt1RUQMAXvGEN47AAX9FtzBYHnI1VeZsnij/AFz/Cy8I5gGDQ8ZuMB5ipnhURXbI+wBbkN5xmCYBh0x7KggeUyzFCknv0PcAWC/KDjbCAYtf8cfQHkPRzZ+TGYjzAFdj6BHTzgGPfkb3QB40gv/X5lh47wBT5tobkd4Bk6eXtIAeJVYHyaMlaOtAUq6i/yj0AZfcAUkQHhY1l8GzXfjngFDr2jAxoAGcG6FMgB4HLnSj5JQo48BOwxGThXABoGaVpVAd+D3qBwgTgOBATWOVtAD8AaS8/Im4HelhExsclrjcgEuFqAgk3gGpHvSAgB3amv4uM0mw2UBKg5qO5RABrYycYdgdy+epUbjoINXASIu17DEGAbIGE1g4Hb1M4roVasjSQEiJdUVCrAG2i3jhKB2uv8gjKsTIzwBGy8Xz/soBuxzszjAdoE5zjTVjQMvAR16Om/LIAb+6j0WwHZHoUmmhORDIgEY/qmcE4AHEZIDDwB2DngwYRkzIxUBGoHVHPfoByRriGyAddWGyJUyaAMJARMLqEp06Ac3d1HYYHWdC94jx+iC/AESg5W51aAHSrXlXWB1ZMLnboWHYvEBF7hnaZr4B14nymvAdSy0w7e2IALlARqXGiryGAdxzYnc4HT0/XBlB8HC2QEa7YxPxpgHhaet90B0vZ6tzqN5Qs4BIavKghfAB5m2wnHgdIZzkRcGdQLCASlmWb3dSAet+1R4gHRPkJ5CqrmCtwEvJ0dY4IAHwnXyryB0GQKFzn8+IqwBLXVu0froB9cnLTZgc+Lb+sjLNiKiATQb7TZAqAfsD5WvAHOs379lv6SClwE/yk4kgZgIAS+/PkBzdxhf/K21go0BSVoKH06ICBaIPpGgc0GiOXURMmKDAU8hrqdEyAgsGanjQHMMg+19GIvCeQFfMhgem+AIQeSY/aBy14M37T1jgm8BgTdLaXIoCFfppUBgcqKCUhwqkyJlAXu88iRJSAhuKWmjwHJuZIS96TXiXAGMe72mDuAIhKSCvYByOjNIUNKu4lMBqG1GHSLACJtbjsTgcgYZ0pJRbIJJAbhZ/LxaoAiyTy2XAHHSc4CBG2giQAHYKZjxprAIyYAAu0BxntCb9MrGQjgB4OOmOLgwCODuq2fgcWvMZ6bGpaIvAgvNfEAYMAj4m9KGYHE4f6ftuJYCJwITS56f2wgJEIgct+BxBgJ6vuvWAh4CC7sxzFjgCSi0MlngcNQD+q7d60IWAfyFrgb0kAlBIL2K4HCias5iWqbCDQH3FQEqNbgJWc5qLwBwcOo3fd+9QgUB693/b/zoCXK95fTgcD/HfEixcAH9AeM5VUdrIAmL7+BaIHAO2XGV2TKh9QHXcK748sgJpWUKsIBv3j3zus7HYe4BziBN/xWgCb8eGCJgb63Wc9nM2GHmAcc1rcUCSAnZG724IG99qMQUYrbB3gG6uvcz5kAJ816yXMBvTdAWVKgnIdcBt/rYMfD4Cg3nruMgbx4SWOncYsHQAahWzT1CGAoot24K4G7uxZSipYgByQGnTHOACBAKQ86shcBuv32+qNFOwcIBn3IRrCD4Cl8uKPyAbpCP9CuRJKG7AZbSk+fpYAp61qQUgG5h4kioNCDBtAGUquod4jAKlsjgdMBuM1jG76uiYa0BjnU9tJdgCrMFostgbgUaqDad6QGnAYxcYHmFcArPjbHS4G3XCpvcQD9hoAGIQRYnswAK7GHWV8BtqTzUKKBloZoBiN8KaIaoCwmC2z4AbXuaSSliD8GUAYMb7CkIqAsm8Y2GwG1OSloedAfBjQGDlo3AEoALRK68VYBtIR8AijXzAYcBfBQa6/BIC2K7OPaAbPRLb2or3cGBAX85fARHyAuBF9bjwGzHiOyYzmBhewF8zhONrugLn8Vry4BsmxJ/+72B4XYBfpN2WKyoC77Ez5WgbG683jTZ7AFwAYMPS//MYAv9vG61wGwWgFZuc2whZwF4mIEd4DAMHbZlMmBr6sMOLCH/4WICge2fJdVADKD74TugazUzv5YbXkFbAgfj8Ep28AzksEQIgGrdZ7LscrTBVAIc/qRBVzANcGGOG8BqJmnhLn1gwU8CKZSveDngDbht0gBgack01KkWviFLAlEVwVIweA3dBEwwgGmaWN/Rk6RBRgIcqKOWXDAOAfxXpmBpbTxXn47sAUAB7ATEI3L4DidW+JAgaUIjiselVgEvAe0BWSVQQA5NFTXRwGkX5VvJ650hIQIX8qrPmYgOczgZDABo7fAPMP6kgRcCWcekHjQQDpnArqRAaMRr4o4KaaEPAop7fFpjyA7AsAXLYGiblxWsNyJBCgKx7AZwr7gO6AcwhYBocze5BJg7IQUC1aIoqkWoDw/HQ7GgaEses0H1D6EBAwTa4mrzkA838VcQ4GgjBvkEuVHg/QMk2R5xAXAPYIaFToBn+1mvULufQPkDNt/+1wCoD4mH7AdgZ9QQwuiEHGD1A2Xy/eUcwA+y9qvSIGesffHvqmIg8gNKsbvjayAQByDIB8BnX8o3N1jOwOsDMba5Lz/AEF0OG1SgZxPLBgoVUeDkAyanf8F8sBCIsOudoGbuDQqjBPkg4AMP98nMCtgQ4VTY/qBmox1F1M/CINoDA5Bfs4jIEQ5YZewAZn3u3FvwJiDWAvhMr4h3wBE70/xRQGZY6eWCre3A0wLqwX3TCxARacjcR4BmNBsgxe+1INAC2jICTEqwEccjigEAZerauV/Z+iDKAsDckrf5yBImcrMzIGWicCqyQCkgxAK4H+2XqPASh8DTAiBlWnLCQey7QL4CpX+GLwd4Erkq1TTgZTbs4+h7LIC7ApuWU0D7ABLrGJzC4GUTcHg0dFYAuAKaTtEMZlATUIT9J+BkzKzOXRsDYLMCghPJTOaoE4QGX8sAZKnoCW8pkmCw")
def sign18Hull : Hull := (.fork 764 (.fork 404 (.fork 261 (.fork 214 (rays sign18Word 4 0 10) (rays sign18Word 4 10 10)) (.fork 340 (rays sign18Word 4 20 10) (rays sign18Word 4 30 10))) (.fork 551 (.fork 471 (rays sign18Word 4 40 10) (rays sign18Word 4 50 10)) (.fork 643 (rays sign18Word 4 60 10) (rays sign18Word 4 70 11)))) (.fork 1542 (.fork 1053 (.fork 897 (rays sign18Word 4 81 10) (rays sign18Word 4 91 10)) (.fork 1247 (rays sign18Word 4 101 10) (rays sign18Word 4 111 11))) (.fork 2056 (.fork 1834 (rays sign18Word 4 122 10) (rays sign18Word 4 132 10)) (.fork 2421 (rays sign18Word 4 142 10) (rays sign18Word 4 152 11)))))
def sign18 := row (curveM 256 173 sign18Head sign18Hull) 7260
private theorem sign18Valid : RangeCost.check 256 3002 sign18Grid sign18Hull = true := by decide +kernel
def key18Grid := grid Nat.mul 18447261662779191468 1501 key16 key17
def key18Head := early (h6% "I7EpGyOqj/4jo/DkI51LniOWoAAjj+3iI4k1GiOCdYUje68AI3ThaCNuDJ0jZzCEI2BM/CNZYe0jUm88I0t0zCNEcoYjPWhRIzZWFiMvO7sjKBkpIyDuRyMZuvwjEn8vIws6xiMD7agi/Je7IvU45SLt0Qki5mAMIt7l0yLXYj8iz9UzIsg+kiLAnjsiuPQRIrE/8iKpgb4ioblTIpnmjiKSCU4iiiFtIoIuxyJ6MTcicigCImoTXCJh840iWcheIlGRniJJTxwiQQCkIjimByIwPxMiJ8uYIh9LYyIWvkMiDiQFIgV8dSH8x18h9ASNIeszySHiVNoh2WeGIdBrlCHHYMghvkbiIbUdpCGr5M0hopwaIZlDRyGP2g0hhmAkIXzVQiFzORshaYtfIV/LvyFV+eghTBWEIUIeOyE4E7MhLfWOISPDbiEZfO4hDyGqIQSxOCD6Kysg748VIOTcgSDaEvkgzzH/IMQ5FSC5J7kgrf1iIKK5gyCXW4sgi+LiIIBO7SB0nwkgaNKOIFzoziBQ4RQgRLqjIDh0uSAsDoogH4dCIBLeByAGEfMf+SIXH+wNeh/e0xgf0XHjH8Povx+2NoMfqFn6H5pR3h+MHN0ffbmQH28mgR9gYicfUWrlH0I/BR8y3L0fI0IqHxNtTR8DXAse8wwoHuJ7SB7RpugewIxgHq8o2x6deVMei3qMHnkpJx5mgXQeU3+DHkAfGx4sW7IeGDBjHgOX5R3ujIQd2QgLHcMDvh2seEYdlV2bHX2q8R1lVpwdTFXvHTKdGR0YHvQc/MzWHOCWTRzDaM8cpS9cHIXR2BxlNNocQzkCHB+5TBv6ilMb03irG6pGrRt+qX0bUETdGx6lLxrpNqIarzeoGm+jaRopDYgZ2WFOGX1jeRkPnJsYhappF8axbhZ7rZg")
def key18Word := (h6% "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")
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
theorem fixed : Next60.tree 3 = 380688 + 166 ∧ Next60.keygen = 380688 + 166 + 3 :=
  by decide
theorem keyTable {S : SearchFn} (h : Like S) : KeyTable60 S :=
  key_from_price h Next60.Cost.top_key
theorem keygen {S : SearchFn} (h : Like S) (sk : ShrincsGolf.SecretKey) :
    V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 :=
  V_keygenIdealS60_le (keyTable h) sk
end ShrincsGolfCandidate.S2769.TopCost
