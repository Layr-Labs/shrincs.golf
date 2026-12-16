-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.UnsentInteger
import ShrincsGolfCandidate.Match.CostMart
import ShrincsGolfCandidate.Match.UnsentTab2


/-! ### Fractional stopping thresholds
At prefix length s the number of new matches is binomial with s/2 trials.
Compute an upper bound on the mean positive part at an integer strike, in
units of 1/S. Interpolating two adjacent strikes handles a fractional one.
-/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost Mart Finset
open ShrincsGolfCandidate.Match (bins Shp)
noncomputable section

private lemma bin_step (c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    binMean c (n+1) f =
      binMean c n f + (binMean c n (fun i => f (i+1)) - binMean c n f) / c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [binMean, ih]
    rfl

private lemma bin_affine {c : ℝ} (hc : 1 ≤ c) (n : ℕ)
    (u v w : ℝ) (f g h : ℕ → ℝ)
    (le : ∀ i, u * f i ≤ v * g i + w * h i) :
    u * binMean c n f ≤ v * binMean c n g + w * binMean c n h := by
  induction n generalizing f g h with
  | zero => exact le 0
  | succ n ih =>
    rw [binMean, binMean, binMean]
    apply ih
    intro i
    have hc' : 0 < c := by linarith
    have e := mul_le_mul_of_nonneg_left (le i) (sub_nonneg.mpr hc)
    field_simp
    linarith only [e, le (i+1)]

private lemma bin_linear {c : ℝ} (k n : ℕ) :
    binMean c n (fun i => (i : ℝ) + k) = n / c + k := by
  induction n generalizing k with
  | zero => simp [binMean]
  | succ n ih =>
    rw [bin_step, ih]
    have e : (fun i : ℕ => ((i+1 : ℕ) : ℝ) + k) = (fun i : ℕ => (i : ℝ) + (↑(k+1 : ℕ) : ℝ)) := by
      ext; push_cast; ring
    rw [e, ih]
    push_cast
    ring

def call (c : ℝ) (n k : ℕ) : ℝ := binMean c n fun i => max ((i : ℝ) - k) 0

private lemma up_div {x : ℝ} {a c : ℕ} (hc : 0 < c) (ha : x * c ≤ a) :
    x ≤ ((a / c + 1 : ℕ) : ℝ) := by
  have e : (a : ℝ) ≤ c * ((a / c + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ a hc).le
  rw [mul_comm] at e
  exact le_of_mul_le_mul_right (ha.trans e) (by positivity : (0 : ℝ) < c)

theorem loss_ge {c : ℕ} (hc : 0 < c) (n k : ℕ) :
    call c n k * S ≤ loss c n k := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have cp : (0 : ℝ) < c := by positivity
  induction n generalizing k with
  | zero =>
    change max ((↑(0:ℕ) : ℝ) - k) 0 * S ≤ (↑(0:ℕ) : ℝ)
    simp
  | succ n ih =>
    cases k with
    | zero =>
      have e : call c (n+1) 0 = (↑(n+1 : ℕ) : ℝ) / c := by
        simpa [call] using bin_linear 0 (n+1)
      rw [e]
      change _ ≤ (↑((n+1) * S / c + 1 : ℕ) : ℝ)
      apply up_div hc
      push_cast
      field_simp
      exact le_rfl
    | succ k =>
      have e : call c (n+1) (k+1) = call c n (k+1) + (call c n k - call c n (k+1)) / c := by
        unfold call
        rw [bin_step]
        simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
      rw [e]
      change _ ≤ (↑(((c-1) * loss c n (k+1) + loss c n k) / c + 1 : ℕ) : ℝ)
      apply up_div hc
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc, Nat.cast_one]
      have h := add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr hc')) (ih k)
      field_simp
      linarith only [h]

private lemma interpolate {u k r : ℕ} (hr : r ≤ u) {a : ℝ}
    (h : (u : ℝ) * k + r ≤ u * a) (i : ℕ) :
    (u : ℝ) * max ((i : ℝ) - a) 0 ≤
      (↑(u-r : ℕ) : ℝ) * max ((i : ℝ) - k) 0 + r * max ((i : ℝ) - ↑(k+1 : ℕ)) 0 := by
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  refine max_le ?_ (by positivity)
  rw [Nat.cast_sub hr, Nat.cast_add, Nat.cast_one]
  have hr' : (r : ℝ) ≤ u := by exact_mod_cast hr
  have p := mul_le_mul_of_nonneg_left (le_max_left ((i : ℝ) - k) 0) (sub_nonneg.mpr hr')
  have q := mul_le_mul_of_nonneg_left (le_max_left ((i : ℝ) - (k + 1)) 0) (Nat.cast_nonneg (α := ℝ) r)
  linarith only [p,q,h]

theorem bill_ge {c u d : ℕ} (hc : 0 < c) (hu : 0 < u) (n : ℕ) {a : ℝ}
    (hd : (d : ℝ) ≤ u * a) :
    (u : ℝ) * binMean c n (fun i => max ((i : ℝ) - a) 0) ≤ bill c n u d := by
  let k := mn (clip c) (d / u)
  let r := d % u
  have hk : k ≤ d / u := by
    unfold k mn
    cases e : Nat.ble (clip c) (d / u)
    · exact le_rfl
    · exact Nat.le_of_ble_eq_true e
  have hr : r ≤ u := (Nat.mod_lt d hu).le
  have h : (u : ℝ) * k + r ≤ u * a := by
    refine le_trans ?_ hd
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_left u hk) r).trans (Nat.div_add_mod d u).le
  refine (bin_affine (by exact_mod_cast hc : (1:ℝ) ≤ c) n _ _ _ _ _ _
    (interpolate hr h)).trans ?_
  change (↑(u-r : ℕ) : ℝ) * call c n k + r * call c n (k+1) ≤
    (↑(((u-r)*loss c n k + r*loss c n (k+1)) / S + 1 : ℕ) : ℝ)
  apply up_div (by decide : 0 < S)
  rw [add_mul, mul_assoc, mul_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (loss_ge hc _ _) (by positivity))
    (mul_le_mul_of_nonneg_left (loss_ge hc _ _) (by positivity))

/-- The gap to a line at the compensated pair count determines the strike.
This choice lets each slope spend its own overshoot allowance. -/
def strike (G : ℕ → ℝ) (h m u s : ℕ) : ℝ :=
  (h + (m : ℝ) * prodAt s - G s * S) / u

theorem scan_ok {c h m u N : ℕ} (hc : 0 < c) (hu : 0 < u)
    {G : ℕ → ℝ} {l : Pl} {t v : ℕ} (hg : Sq Nat.mul N G (t+1) l)
    (check : scan c h m u l t v = true) :
    (u : ℝ) * ∑ i ∈ Ico t N, charge c (strike G h m u) i ≤ v := by
  induction l generalizing t v with
  | nil =>
    change t+1 = N+1 at hg
    simp [show t = N by omega]
  | cons p g l ih =>
    let x := bill c ((t+1)/2) u (h + m*p - g)
    change (Nat.ble g (h + m*p) &&
      (Nat.ble x v && scan c h m u l (t+1) (v-x))) = true at check
    simp only [Bool.and_eq_true] at check
    have hg' := Nat.le_of_ble_eq_true check.1
    have hx := Nat.le_of_ble_eq_true check.2.1
    have hd : (↑(h + m*p - g : ℕ) : ℝ) ≤ u * strike G h m u (t+1) := by
      have ep : (p : ℝ) = prodAt (t+1) := by rw [hg.2.1, Ky, prodAt]; exact Nat.cast_mul _ _
      rw [strike, mul_div_cancel₀ _ (by positivity), Nat.cast_sub hg', Nat.cast_add, Nat.cast_mul, ep]
      exact sub_le_sub_left hg.2.2.1 _
    have step : (u : ℝ) * charge c (strike G h m u) t ≤ x := bill_ge hc hu _ hd
    rw [sum_eq_sum_Ico_succ_bot hg.1, mul_add]
    refine (add_le_add step (ih hg.2.2.2 check.2.2)).trans ?_
    rw [Nat.cast_sub hx]
    exact le_of_eq (by ring)

private lemma start_ok {N : ℕ} {G : ℕ → ℝ} {l : Pl} (hn : 2 ≤ N)
    (hm : ∀ s < N, G s ≤ G (s+1)) (h : Sq Nat.mul N G 2 l) :
    Sq Nat.mul N G 1 (start l) := by
  cases l with
  | nil => change 2 = N+1 at h; omega
  | cons p g l =>
    exact ⟨by omega,rfl,(mul_le_mul_of_nonneg_right (hm 1 hn) S_pos.le).trans h.2.2.1,h⟩

theorem lineM_ok {N b h m v : ℕ} {G : ℕ → ℝ} {l : Pl}
    (hn : 2 ≤ N) (hm : ∀ s < N, G s ≤ G (s+1))
    (hg : Sq Nat.mul N G 2 l) (check : lineM b h m v l = true)
    {T : ℕ} (ht : 0 < T) :
    rhsM N b G T ≤ (↑(h + v + m * bins b * (T-1) : ℕ) : ℝ) / S := by
  have hp : 0 < m := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp check).1
  let u := m * bins b
  have hu : 0 < u := Nat.mul_pos hp (bins_pos b)
  have eu : (u : ℝ) = (m : ℝ) * bins b := by unfold u; push_cast; rfl
  have e := scan_ok (c := bins b) (h := h) (m := m) (v := v) (bins_pos b) hu
    (start_ok hn hm hg) (Bool.and_eq_true_iff.mp check).2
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
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pred ht, Nat.cast_add, div_mul_eq_mul_div, ← eu]
  rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right sp]
  linarith only [e]

private lemma fill_spec (f : ℕ → ℕ) (n i x : ℕ) :
    (fill f n i x).length = n+1 ∧ (fill f n i x).getD 0 0 = x ∧
    Mon (fill f n i x) ∧ ∀ j, 0 < j → j ≤ n → f (i+j) ≤ (fill f n i x).getD j 0 := by
  induction n generalizing i x with
  | zero =>
    change [x].length = _ ∧ [x].getD 0 0 = x ∧ Mon [x] ∧ _
    refine ⟨rfl,rfl,fun j hj => ?_,fun j h h' => by omega⟩
    simp at hj
  | succ n ih =>
    let y := cond (Nat.ble x (f (i+1))) (f (i+1)) x
    have e : x ≤ y ∧ f (i+1) ≤ y := by
      unfold y
      cases h : Nat.ble x (f (i+1))
      · have : ¬ x ≤ f (i+1) := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; contradiction
        exact ⟨le_rfl, (lt_of_not_ge this).le⟩
      · exact ⟨Nat.le_of_ble_eq_true h,le_rfl⟩
    have eq : fill f (n+1) i x = x :: fill f n (i+1) y := rfl
    obtain ⟨len,head,mono,bound⟩ := ih (i+1) y
    rw [eq]
    refine ⟨by rw [List.length_cons,len], rfl, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => rw [List.getD_cons_zero, List.getD_cons_succ, head]; exact e.1
      | succ j =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        rw [List.length_cons] at hj
        exact mono j (by omega)
    · intro j hj hu
      cases j with
      | zero => omega
      | succ j =>
        rw [List.getD_cons_succ]
        by_cases h : j = 0
        · subst j; rw [head]; exact e.2
        rw [show i+(j+1) = i+1+j by omega]
        exact bound j (by omega) (by omega)

theorem row_ok (f : ℕ → ℕ) (n : ℕ) :
    Tb (row f n) ∧ (row f n).length = n+1 ∧
      ∀ j, 0 < j → j ≤ n → f j ≤ (row f n).getD j 0 := by
  obtain ⟨len,head,mono,bound⟩ := fill_spec f n 0 S
  exact ⟨⟨mono,head⟩,len,fun j hj hu => by simpa [row] using bound j hj hu⟩

def Bounds (b C n : ℕ) (z : ℝ) (A B D : List ℕ) : Prop :=
  Tb D ∧ n < D.length ∧ ∀ j < D.length,
    rhsM (2*C) b (cost z A B) j ≤ (D.getD j 0 : ℝ) / S

theorem of_bound {b C n : ℕ} {z : ℝ} {A B : List ℕ} (a : Tb A) (d : Tb B)
    {f : ℕ → ℕ} (hf : ∀ T, 0 < T → T ≤ n → rhsM (2*C) b (cost z A B) T ≤ (f T : ℝ) / S) :
    Bounds b C n z A B (row f n) := by
  obtain ⟨h,len,dom⟩ := row_ok f n
  refine ⟨h,by omega,fun j hj => ?_⟩
  cases j with
  | zero =>
    have : ∀ t, prM b 0 t = 0 := fun t => by
      simp [prM, ShrincsGolfCandidate.Match.pT, ShrincsGolfCandidate.Match.pr]
    simp only [rhsM, this, zero_mul, sum_const_zero, add_zero]
    rw [cost, show (0+1)/2 = 0 from rfl, a.2, d.2, h.2, div_self S_pos.ne']
    norm_num
  | succ j =>
    exact (hf _ (by omega) (by omega)).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (dom _ (by omega) (by omega))) S_pos.le)


open ShrincsGolfCandidate.Match (pr pT cnt)
open ShrincsGolfCandidate.Match.Pair (Column)

/-- A column starts at two reads. The empty column still uses all available
legacy and analytic bounds. -/
theorem cdf_row {b C n zn : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length)
    {xs : ℕ → List ℕ} (hx : ∀ T, 0 < T → T ≤ n → Column (bins b) T 2 (xs T)) :
    Bounds b C n z A B (row (fun T => cdfM (bins b) (grid Nat.mul zn C A B) T (xs T)) n) :=
  of_bound a d fun T ht hT => cdfM_ok (by omega) (cost_mono hz a.1 d.1 ha hd)
    (grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd) ht (hx T ht hT)

lemma allPairs_ok (T s : ℕ) :
    prM 1 T s ≤ (allPairs T (Ky Nat.mul s) : ℝ) / W := by
  unfold allPairs
  cases h : Nat.ble T (Ky Nat.mul s)
  · rw [cond_false, div_self W_pos.ne']
    exact prM_le _ _ _
  · have hh : ¬ (s+1)/2 * (s/2) < T := not_lt.mpr (Nat.le_of_ble_eq_true h)
    have one : ∀ a b : Fin 1, (a = b) ↔ True := by decide
    simp [prM,bins,pT,pr,cnt,one,hh]

theorem zero_ok {N T : ℕ} {G : ℕ → ℝ} {l : Pl}
    (hn : 2 ≤ N) (hm : ∀ s < N, G s ≤ G (s+1)) (hg : Sq Nat.mul N G 2 l) :
    rhsM N 1 G T ≤ (zeroCost l T : ℝ) / S := by
  have inv := run_ok hm (prM_anti 1 T) (fun s _ => allPairs_ok T s)
    (lastG_ok 0 hg (Or.inr hn)) Kmul_le l 0 0 W 0 (hg.okp Kmul_lt le_rfl (by decide))
    (by decide) (Nat.zero_le _) (by rw [div_self W_pos.ne']; exact prM_le _ _ _)
  apply rhsM_of_inv inv
  unfold zeroCost
  generalize run _ _ _ _ _ = n
  have h := Nat.lt_mul_div_succ (n + W - 1) (by decide : 0 < W)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm W] at h
  omega

theorem zeroRow_ok {C n zn : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length) :
    Bounds 1 C n z A B (zeroRow zn C n A B) :=
  of_bound a d fun _ _ _ => zero_ok (by omega) (cost_mono hz a.1 d.1 ha hd)
    (grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd)

theorem covers_ok {A B : List ℕ} (h : covers A B = true) :
    A.length ≤ B.length ∧ ∀ j < A.length, A.getD j 0 ≤ B.getD j 0 := by
  induction A generalizing B with
  | nil => simp
  | cons a t ih =>
    cases B with
    | nil => contradiction
    | cons b u =>
      change (Nat.ble a b && covers t u) = true at h
      obtain ⟨le,tail⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨len,step⟩ := ih tail
      refine ⟨Nat.succ_le_succ len, ?_⟩
      rintro (_|j) hj
      · exact Nat.le_of_ble_eq_true le
      · rw [List.getD_cons_succ,List.getD_cons_succ]
        exact step j (Nat.lt_of_succ_lt_succ hj)

theorem segment_ok {f g : ℕ → ℕ} {n i : ℕ} (h : segment f g n i = true) :
    ∀ j, i ≤ j → j < i+n → f j ≤ g j := by
  induction n generalizing i with
  | zero => intros; omega
  | succ n ih =>
    change (Nat.ble (f i) (g i) && segment f g n (i+1)) = true at h
    obtain ⟨le,tail⟩ := Bool.and_eq_true_iff.mp h
    intro j hj hi
    rcases eq_or_lt_of_le hj with rfl|hlt
    · exact Nat.le_of_ble_eq_true le
    · exact ih tail j hlt (by omega)

open ShrincsGolfCandidate.Match (pr_disc_of_tail pr_cntS_of_pull disc eqr Mo Mo_tip)
open ShrincsGolfCandidate.Match.Weighted (Bound join_bound tip_bound)
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer (rsd Ans shp)
open ShrincsGolfCandidate.S2769.BiasedJoin (factor residue atom pull)

/-- Count the padded draws, including the unit-modulus joins. -/
def draws : Shp → ℕ
  | .tip _ => 0
  | .join _ _ l r => l.cap + l.cap + (draws l + draws r)

theorem tail_scaled {b : ℕ} (hb : 0 < b) (hd : b ∣ MERKLE_RADIX)
    (n T s : ℕ) (hs : s < n+n) :
    pr (fun h : Fin n ⊕ Fin n → Ans =>
      (disc (eqr (rsd b)) (List.ofFn fun i => merkleNodeOf (h (Sum.inl i)))
        (List.ofFn fun i => merkleNodeOf (h (Sum.inr i))) s).length < T) ≤
      factor ^ (n+n) * prM b T s := by
  have e : bins b = b := by simp [bins, hb.ne']
  have bp := bins_pos b
  have eq : rsd b = residue bp := by
    funext x
    apply Fin.ext
    change x.toNat % b = x.toNat % bins b
    rw [e]
  rw [eq]
  refine pr_disc_of_tail _ _ _ _ _ hs.le _ fun I J h hi hj =>
    pr_cntS_of_pull _ _ _ h hi hj _ fun f hf F hF => ?_
  refine (pull _ (atom bp (by rw [e]; exact hd)) f hf F hF).trans
    (mul_le_mul_of_nonneg_right ?_ (expect_nonneg fun _ _ => hF _))
  apply pow_le_pow_right₀ BiasedJoin.one_le
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

def HTBound (z : ℝ) (s : Shp) (A : List ℕ) :=
  BdMul merkleNodeOf rsd z (factor ^ draws s) s A
def FBound (z : ℝ) (s : Shp) (k : ℕ) (A : List ℕ) :=
  Bound merkleNodeOf rsd ftsWeight z (factor ^ draws s) s k A

theorem ht_tip (z : ℝ) (n : ℕ) (hn : n ≤ 512) : HTBound z (.tip n) t0 := by
  intro j hj
  rw [Mo_tip, draws, pow_zero, t0_get j (le_trans hj hn), div_self S_pos.ne', one_mul]

theorem ht_join {z : ℝ} {b n : ℕ} {l r : Shp} {A B : List ℕ}
    (hz : 1 ≤ z) (a : Tb A) (d : Tb B) (ha : l.cap < A.length) (hd : l.cap < B.length)
    (hb : 0 < b) (hm : b ∣ MERKLE_RADIX) (hc : l.cap = r.cap)
    (bl : HTBound z l A) (br : HTBound z r B) (T : ℕ) :
    Mo merkleNodeOf rsd z (.join b n l r) T ≤
      factor ^ draws (.join b n l r) * rhsM (2*l.cap) b (cost z A B) T := by
  have hp := zero_le_one.trans BiasedJoin.one_le
  rw [draws, pow_add, pow_add factor (draws l)]
  exact join_rhs_scaled hz a.1 d.1 ha hd b n T l r (by positivity) (by positivity)
    (one_le_pow₀ BiasedJoin.one_le) (tail_scaled hb hm _ _) hc le_rfl bl br

theorem Bounds.join {z : ℝ} {b n C : ℕ} {l r : Shp} {A B D : List ℕ}
    (h : Bounds b C n z A B D) (hz : 1 ≤ z) (a : Tb A) (d : Tb B)
    (ha : C < A.length) (hd : C < B.length) (hl : l.cap = C) (hr : r.cap = C)
    (hb : 0 < b) (hm : b ∣ MERKLE_RADIX) (bl : HTBound z l A) (br : HTBound z r B) :
    HTBound z (.join b n l r) D := by
  subst C
  have hp := zero_le_one.trans BiasedJoin.one_le
  intro T ht
  exact (ht_join hz a d ha hd hb hm hr.symm bl br T).trans
    (mul_le_mul_of_nonneg_left (h.2.2 T (lt_of_le_of_lt ht h.2.1)) (by positivity))

theorem f_join {z : ℝ} {b n k : ℕ} {l r : Shp} {A B : List ℕ}
    (hz : 1 ≤ z) (a : Tb A) (d : Tb B) (ha : l.cap < A.length) (hd : l.cap < B.length)
    (hb : 0 < b) (hm : b ∣ MERKLE_RADIX) (hc : l.cap = r.cap)
    (bl : FBound z l k A) (br : FBound z r k B) (T : ℕ) :
    ShrincsGolfCandidate.Match.Weighted.moment merkleNodeOf rsd ftsWeight z (.join b n l r) (k+1) T ≤
      factor ^ draws (.join b n l r) * rhsM (2*l.cap) b (cost (z ^ ftsWeight k) A B) T := by
  have hp := zero_le_one.trans BiasedJoin.one_le
  rw [draws, pow_add, pow_add factor (draws l)]
  exact join_bound _ _ _ hz b n k T l r (by positivity) (by positivity)
    (one_le_pow₀ BiasedJoin.one_le) (tail_scaled hb hm _ _) hc a.1 d.1 ha hd bl br

theorem Bounds.weighted {z : ℝ} {b n C k : ℕ} {l r : Shp} {A B D : List ℕ}
    (h : Bounds b C n (z ^ ftsWeight k) A B D) (hz : 1 ≤ z) (a : Tb A) (d : Tb B)
    (ha : C < A.length) (hd : C < B.length) (hl : l.cap = C) (hr : r.cap = C)
    (hb : 0 < b) (hm : b ∣ MERKLE_RADIX) (bl : FBound z l k A) (br : FBound z r k B) :
    FBound z (.join b n l r) (k+1) D := by
  subst C
  have hp := zero_le_one.trans BiasedJoin.one_le
  intro T ht
  exact (f_join hz a d ha hd hb hm hr.symm bl br T).trans
    (mul_le_mul_of_nonneg_left (h.2.2 T (lt_of_le_of_lt ht h.2.1)) (by positivity))

def double (b n : ℕ) (s : Shp) := Shp.join b n s s

/-- An owner draws eighths, quarters and halves at costs nine, seven and five. -/
def quarterRow (u : ℕ) := zeroRow (pwU rate 4 9) 3 (mQuarterCap u) t0 t0
def halfRow (u : ℕ) := zeroRow (pwU rate 4 7) (mQuarterCap u) (mHalfCap u)
  (quarterRow u) (quarterRow u)
def ownerRow (u : ℕ) := zeroRow (pwU rate 4 5) (mHalfCap u) (mCap 4 (u+2))
  (halfRow u) (halfRow u)

theorem owner_bd {z : ℝ} (hz : 1 ≤ z) (hu : z * S ≤ rate) (u : ℕ) :
    Tb (ownerRow u) ∧ mCap 4 (u+2) < (ownerRow u).length ∧
      FBound z (shp (ownerShape u)) 3 (ownerRow u) := by
  have t : 3 < t0.length := by rw [t0,List.length_replicate]; decide
  have qp : 0 < mQuarterCap u := by unfold mQuarterCap; split <;> decide
  have hp : 0 < mHalfCap u := by unfold mHalfCap; split <;> decide
  have e : FBound z (.tip 3) 0 t0 := by
    unfold FBound
    rw [draws, pow_zero]
    exact tip_bound _ _ _ _ _ _ (by decide)
  have q : Bounds 1 3 (mQuarterCap u) (z ^ ftsWeight 0) t0 t0 (quarterRow u) :=
    zeroRow_ok (one_le_pow₀ hz) (pwU_ge (zero_le_one.trans hz) hu 4 9 (by decide))
      t0_tb t0_tb (by decide) t t
  have quarter : FBound z (double 1 (mQuarterCap u) (.tip 3)) 1 (quarterRow u) :=
    q.weighted hz t0_tb t0_tb t t rfl rfl (by decide) (one_dvd _) e e
  have h : Bounds 1 (mQuarterCap u) (mHalfCap u) (z ^ ftsWeight 1) (quarterRow u) (quarterRow u) (halfRow u) :=
    zeroRow_ok (one_le_pow₀ hz) (pwU_ge (zero_le_one.trans hz) hu 4 7 (by decide))
      q.1 q.1 qp q.2.1 q.2.1
  have half : FBound z (double 1 (mHalfCap u) (double 1 (mQuarterCap u) (.tip 3))) 2 (halfRow u) :=
    h.weighted hz q.1 q.1 q.2.1 q.2.1 rfl rfl (by decide) (one_dvd _) quarter quarter
  have own : Bounds 1 (mHalfCap u) (mCap 4 (u+2)) (z ^ ftsWeight 2)
      (halfRow u) (halfRow u) (ownerRow u) :=
    zeroRow_ok (one_le_pow₀ hz) (pwU_ge (zero_le_one.trans hz) hu 4 5 (by decide))
      h.1 h.1 hp h.2.1 h.2.1
  exact ⟨own.1, own.2.1, own.weighted hz h.1 h.1 h.2.1 h.2.1 rfl rfl (by decide) (one_dvd _) half half⟩

end
end Next60.Cost.Fraction
