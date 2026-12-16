-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.UnsentFraction60
import ShrincsGolfCandidate.Match.Unsent60Cost

/-! Bounds for modular affine envelopes, CDF cells and tilted roots. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost Mart Finset
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.Match (Shp bins)
open ShrincsGolfCandidate.Match.Pair (Column)
noncomputable section
set_option maxRecDepth 100000

/-- Evaluate a root grid directly at selected lengths. This avoids
materializing both halves and all intermediate powers in the kernel. -/
def point (zn : ℕ) (f g : ℕ → ℕ) (s : ℕ) :=
  up (up (pwU zn 15 s) (f ((s+1)/2))) (g (s/2))

def sample (zn E : ℕ) (f g step : ℕ → ℕ) (n : ℕ) : ℕ → Pl :=
  Nat.rec (motive := fun _ => ℕ → Pl) (fun _ => .nil)
    (fun _ ih s => cond (Nat.ble s E)
      (fn (point zn f g s) fun x => .cons s x (fn (s+1+step s) ih)) .nil) n

def rootStep (s : ℕ) := cond (Nat.blt s 600) 11
  (cond (Nat.blt s 8000) (2+s/580) 39)

def sparseTest (zn E : ℕ) (f g step u : ℕ → ℕ) (n price : ℕ) :=
  Nat.ble (run u (point zn f g E) (sample zn E f g step n 2) W 0) (price * W)

def tilt (J : Jn) := uv (bins J.b) J.E0 J.E1

theorem Hull.sound {b N T : ℕ} {l : Pl} {G : ℕ → ℝ} (h : Hull)
    (hn : 2 ≤ N) (hm : ∀ s < N, G s ≤ G (s+1))
    (hg : Sq Nat.mul N G 2 l) (ht : 0 < T) (ok : h.validM b l = true) :
    rhsM N b G T ≤ (h.atM b T : ℝ) / S := by
  induction h with
  | ray a m v => exact lineM_ok hn hm hg ok ht
  | fork i a d ha hd =>
    obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
    rw [Hull.atM]
    cases Nat.ble T i
    · exact hd ri
    · exact ha le

theorem curve_ok {C n zn b k : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length)
    {early : ℕ → ℕ} {h : Hull}
    (ok : h.validM b (grid Nat.mul zn C A B) = true)
    {xs : ℕ → List ℕ}
    (cols : ∀ i, 1 ≤ i → i ≤ k → Column (bins b) i 2 (xs i))
    (init : ∀ i, 1 ≤ i → i ≤ k → cdfM (bins b) (grid Nat.mul zn C A B) i (xs i) ≤ early i) :
    Bounds b C n z A B (row (curveM b k early h) n) := by
  have hm := cost_mono hz a.1 d.1 ha hd
  have hg := grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd
  refine of_bound a d ?_
  intro T ht _
  unfold curveM
  cases e : Nat.ble T k
  · exact h.sound (by omega) hm hg ht ok
  · exact (cdfM_ok (by omega) hm hg ht (cols _ ht (Nat.le_of_ble_eq_true e))).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (init _ ht (Nat.le_of_ble_eq_true e))) S_pos.le)

/-- A monotone majorant of the scalar formula also dominates the
running maximum used by the join. -/
theorem fill_le {f g : ℕ → ℕ} (n i x : ℕ)
    (hx : x ≤ g i) (hm : ∀ j, i ≤ j → j < i+n → g j ≤ g (j+1))
    (hf : ∀ j, i < j → j ≤ i+n → f j ≤ g j) :
    ∀ j ≤ n, (fill f n i x).getD j 0 ≤ g (i+j) := by
  induction n generalizing i x with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hx
  | succ n ih =>
    rintro (_|j) hj
    · exact hx
    · let y := cond (Nat.ble x (f (i+1))) (f (i+1)) x
      have hy : y ≤ g (i+1) := by
        unfold y
        cases Nat.ble x (f (i+1))
        · exact hx.trans (hm i le_rfl (by omega))
        · exact hf (i+1) (by omega) (by omega)
      change (x :: fill f n (i+1) y).getD (j+1) 0 ≤ _
      rw [List.getD_cons_succ, show i+(j+1) = i+1+j by omega]
      exact ih _ _ hy (fun k a b => hm k (by omega) (by omega))
        (fun k a b => hf k (by omega) (by omega)) j (by omega)

def Major (n : ℕ) (A : List ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ n → A.getD i 0 ≤ f i

theorem major_row {n : ℕ} {f : ℕ → ℕ} (h : S ≤ f 1)
    (hm : ∀ j, 1 ≤ j → j < n → f j ≤ f (j+1)) : Major n (row f n) f := by
  let g := fun j => if j = 0 then S else f j
  intro i hi hu
  have e := fill_le (f := f) (g := g) n 0 S le_rfl (by
    rintro (_|j) _ hj
    · exact h
    · exact hm (j+1) (by omega) (by omega)) (by
    intro j hj _
    simp [g,hj.ne']) i hu
  simpa only [row, g, Nat.zero_add, if_neg hi.ne'] using e

theorem point_ok {zn C : ℕ} {z : ℝ} {A B : List ℕ} {f g : ℕ → ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (ha : Major C A f) (hb : Major C B g)
    (hc : 2*C < 2^15) (s : ℕ) (hs : 2 ≤ s) (h : s ≤ 2*C) :
    cost z A B s * S ≤ point zn f g s := by
  have up_mono {a b c d : ℕ} (h1 : a ≤ c) (h2 : b ≤ d) : up a b ≤ up c d :=
    Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul h1 h2))
  refine (cost_ge (z := z) (zero_le_one.trans hz)
    (pwU_ge (zero_le_one.trans hz) hu 15 _ (h.trans_lt hc))).trans ?_
  exact_mod_cast up_mono (up_mono le_rfl (ha _ (by omega) (by omega))) (hb _ (by omega) (by omega))

theorem sample_ok {E zn : ℕ} {f g G} (step : ℕ → ℕ)
    (p : ∀ s, 2 ≤ s → s ≤ E → G s * (S : ℝ) ≤ point zn f g s)
    (n s t : ℕ) (hs : 2 ≤ s) (ht : t < s) :
    Okp Nat.add E G t (sample zn E f g step n s) := by
  induction n generalizing s t with
  | zero => exact True.intro
  | succ n ih =>
    change Okp _ _ _ _ (cond (Nat.ble s E)
      (.cons s (point zn f g s) (sample zn E f g step n (s+1+step s))) .nil)
    cases e : Nat.ble s E
    · exact True.intro
    · have h := Nat.le_of_ble_eq_true e
      exact ⟨⟨s,h,(Kadd s).symm,p s hs h⟩,ht,ih _ _ (by omega) (by omega)⟩

open ShrincsGolfCandidate.Match

theorem sparse_ok {zn C : ℕ} {z : ℝ} {A B : List ℕ} {f g : ℕ → ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (ha : Major C A f) (hb : Major C B g)
    (hc : 2*C < 2^15) (cp : 0 < C)
    (ma : Mon A) (mb : Mon B) (la : C < A.length) (lb : C < B.length)
    {P : ℕ → ℝ} (p1 : P 0 ≤ 1) (anti : ∀ i j, i ≤ j → P j ≤ P i)
    {u : ℕ → ℕ} (pu : ∀ s ≤ 2*C, P s ≤ u s / (W : ℝ))
    {step : ℕ → ℕ} {n price : ℕ}
    (check : sparseTest zn (2*C) f g step u n price = true) :
    cost z A B 0 + ∑ s ∈ Finset.range (2*C), P s *
      (cost z A B (s+1) - cost z A B s) ≤ price / S := by
  have p := point_ok hz hu ha hb hc
  have key := run_ok (key := Nat.add) (cost_mono hz ma mb la lb) anti (u := u)
    (fun s hs => by rw [Kadd]; exact pu s hs) (p _ (by omega) le_rfl)
    (fun s t h => by rw [Kadd,Kadd] at h; exact h.le) _ 0 0 W 0
    (sample_ok step p n 2 0 le_rfl (by decide)) (by rw [Kadd]) (Nat.zero_le _)
    (by rw [div_self W_pos.ne']; exact p1)
  have e := le_trans key (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_ble_eq_true check))
  rw [Nat.cast_zero, zero_add, div_self W_pos.ne', one_mul, Dd, ← Finset.range_eq_Ico, Nat.cast_mul] at e
  rw [le_div_iff₀ S_pos]
  refine le_of_mul_le_mul_left ?_ W_pos
  linarith only [e]

open ShrincsGolfCandidate.S2769.BudU (zr zr_one hit)
open ShrincsGolfCandidate.S2769.Signer (rsd zS_rate)
open ShrincsGolfCandidate.S2769.BiasedJoin (bound factor)
open Match2769 (signRate geom hitRate)
open Match2769.Offers (layer)

def tiltedRate (l : ℕ) : ℝ := 1 - (1 - (hit l : ℝ)) * zr

theorem hit_eq {l : ℕ} (hl : l < 4) : hit l = hitRate l := by
  obtain ⟨e,_,e',_⟩ := Match2769.Offers.parameters _ hl
  unfold hit hitRate
  rw [e,e']

theorem rate_room {l : ℕ} (hl : l < 4) :
    0 ≤ (hit l : ℝ) ∧ (hit l : ℝ) ≤ 1 ∧ 0 < tiltedRate l ∧
    (hit l : ℝ) * zr / tiltedRate l ≤ geom l := by
  obtain ⟨a,b,c,_⟩ := Match2769.geom_ok l hl
  have hx : 0 ≤ (hitRate l : ℝ) := by exact_mod_cast a.le
  have h1 : (hitRate l : ℝ) ≤ 1 := by exact_mod_cast b
  have hy : 0 < 1 - (signRate : ℝ) * (1 - hitRate l) := by exact_mod_cast c
  have hz : zr ≤ (signRate : ℝ) := by
    have hu : zr * S ≤ (18446798701602677395 : ℕ) := zS_rate.1
    norm_num [S] at hu
    norm_num [signRate]
    linarith
  rw [tiltedRate, hit_eq hl]
  have he : 1 - (signRate : ℝ) * (1 - hitRate l) ≤ 1 - (1 - hitRate l : ℝ) * zr := by
    rw [mul_comm _ zr]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr h1)) _
  refine ⟨hx,h1,hy.trans_le he,?_⟩
  unfold geom
  push_cast
  rw [mul_comm _ zr]
  exact div_le_div₀ (mul_nonneg ((zero_le_one.trans zr_one).trans hz) hx)
    (mul_le_mul_of_nonneg_right hz hx) hy he

theorem draws_le (i : ℕ) (hi : i < 7) : draws (tr i) ≤ 2^21 := by
  interval_cases i <;> decide +kernel

/-- All six offer prices use the same geometric tilt and a single residue
comparison, independently of the shape or the guard weights. -/
theorem finishPrice {i b E C : ℕ} {F G : ℕ → ℝ} (hi : i < 7)
    (hf : ∀ T, 0 ≤ F T) (hm : ∀ s < E, G s ≤ G (s+1))
    (h : ∀ T, F T ≤ factor ^ draws (tr i) * rhsM E b G T)
    (price : tilted b E (tiltedRate (layer i)) G ≤ (rootN i : ℝ) / S) :
    geo (hit (layer i)) C (fun T => zr ^ T * F T) ≤ limit i := by
  have hl : layer i < 4 := by unfold layer; split <;> omega
  obtain ⟨hx,hx1,hy,hg⟩ := rate_room hl
  have hd := zero_le_one.trans BiasedJoin.one_le
  have hz := zero_le_one.trans zr_one
  refine (geo_scaled hx hx1 zr_one rfl hy (by positivity) hf hm h).trans ?_
  rw [limit, mul_comm _ ((geom (layer i) : ℝ))]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left price (by positivity))
    (div_nonneg (mul_nonneg hx hz) hy.le)).trans
    (mul_le_mul hg (mul_le_mul_of_nonneg_right (BiasedJoin.factor_le _ (draws_le _ hi))
      (by positivity)) (by positivity) ((div_nonneg (mul_nonneg hx hz) hy.le).trans hg))

theorem ht_paid {l b n : ℕ} (hl : l < 3) {x y : Shp} {A B : List ℕ}
    (eq : tr l = .join b n x y) (hb : 0 < b) (hd : b ∣ MERKLE_RADIX) (hc : x.cap = y.cap)
    (a : Tb A) (d : Tb B) (ha : x.cap < A.length) (hB : x.cap < B.length)
    (bl : HTBound zr x A) (br : HTBound zr y B)
    (price : tilted b (2*x.cap) (tiltedRate (l+1)) (cost zr A B) ≤ (rootN l : ℝ) / S) :
    HTList l := by
  classical
  unfold HTList
  have el : layer l = l+1 := if_pos hl
  rw [← el] at price ⊢
  refine finishPrice (by omega) (fun _ => expect_nonneg fun _ _ => ?_)
    (cost_mono zr_one a.1 d.1 ha hB) ?_ price
  · have := zero_le_one.trans zr_one
    split_ifs <;> positivity
  · rw [eq]
    exact ht_join zr_one a d ha hB hb hd hc bl br

theorem f_paid {s b n : ℕ} (hs : s < 3) {x y : Shp} {A B : List ℕ}
    (eq : tr (4+s) = .join b n x y) (hb : 0 < b) (hd : b ∣ MERKLE_RADIX) (hc : x.cap = y.cap)
    (a : Tb A) (d : Tb B) (ha : x.cap < A.length) (hB : x.cap < B.length)
    (bl : FBound zr x (4+s+2) A) (br : FBound zr y (4+s+2) B)
    (price : tilted b (2*x.cap) (tiltedRate 0) (cost zr A B) ≤ (rootN (4+s) : ℝ) / S) :
    FPrice s := by
  classical
  unfold FPrice
  have el : layer (4+s) = 0 := if_neg (by omega)
  rw [← el] at price ⊢
  refine finishPrice (by omega) (fun _ => expect_nonneg fun _ _ => ?_)
    (cost_mono zr_one a.1 d.1 ha hB) ?_ price
  · have := zero_le_one.trans zr_one
    split_ifs <;> positivity
  · intro T
    rw [eq]
    have h := f_join (n := n) zr_one a d ha hB hb hd hc bl br T
    rwa [show ftsWeight (4+s+2) = 1 by interval_cases s <;> rfl, pow_one] at h

end
end Next60.Cost.Fraction
