import ShrincsGolfCandidate.Match.UnsentHtChecks
import ShrincsGolfCandidate.Match.CostMart
import ShrincsGolfCandidate.Match.Next60Num
import ShrincsGolfCandidate.Match.UnsentTab2

/-! # Integer limits for the stopped list moments
All X costs include the search leaves. HT charges its winning read inside X.
F has a separate block in the outer sheet. No previous row's tables are used.
-/

namespace Next60.Cost
open ShrincsGolfCandidate.Match.Cost (pwL S)
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Scheme

def lay : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
def count (i : Nat) := if i < 3 then X i - 1 else X i
def hc60 (i : Nat) := if i < 3 then mT i + HB i else mF + FB (i-4)

/-- Reserve for the hard cap on short lists and twins, in units of 2⁻⁶⁴. -/
def M : Nat := 2 ^ 33
noncomputable def limit (i : Nat) : Nat :=
  SrN (lay i) * pwL 18446798701602677371 16 (count i) / 10^10 - M
noncomputable def topLimit : Nat := pwL 18446798701602677371 15 (X 3) - 1
noncomputable def keyLimit : Nat := pwL 18447261662779191444 15 XK - 1

theorem pays : ∀ i ∈ [0,1,2,4,5,6], count i < 2 ^ 16 ∧ hc60 i ≤ 2097152 ∧
    (limit i + M) * 10^10 ≤ SrN (lay i) * pwL 18446798701602677371 16 (count i) :=
  by decide +kernel

theorem pays3 : X 3 < 2^15 ∧ XK < 2^15 ∧
    Nat.ble (topLimit + 1) (pwL 18446798701602677371 15 (X 3)) = true ∧
    Nat.ble (keyLimit + 1) (pwL 18447261662779191444 15 XK) = true ∧
    (htShape 3).hard ≤ 395263 ∧ 0 < (htShape 3).hard := by decide +kernel

theorem sq60 : ∀ i < 7, Signer.sqs (tr i) ≤ 2 ^ 40 := by decide +kernel

theorem row60 : (∀ i < 3, count i + 1 = X i ∧ lay i = i+1 ∧ hc60 i = mT i + HB i) ∧
    ∀ s < 3, count (4+s) + 1 = 1 + X (4+s) ∧ lay (4+s) = 0 ∧ hc60 (4+s) = mF + FB s :=
  by decide +kernel

theorem roots : (∀ i < 3, ∃ l r, htShape i = .join 6 (mT i) l r) ∧
    ∀ s < 3, ∃ l r, ftsShape (4+s) = .join 6 mF l r := by
  constructor <;> intro i hi <;> interval_cases i <;> exact ⟨_,_,rfl⟩

open ShrincsGolfCandidate.Match.Cost (Jn Tt)

/-- Round the tilted acceptance probability outwards. The root matches
six bits. The two exponential bounds use the same integer inequalities
as Jn.ok. No per-list values are stored here. -/
noncomputable def params (i : Nat) : Jn :=
  let B := K_HIT_144 * N_SKIP (lay i)
  let lo := S - ((Tt - B) * 18446798701602677395 + Tt - 1) / Tt
  let hi := S - (Tt - B) * 18446798701602677371 / Tt
  let d := 128 * S * S
  let e := S - (64 * S * lo - lo * lo) / (64 * 64 * S)
  let f := S + (S * (d * (hi * hi) + (hi * hi) * (hi * hi)) + d * d - 1) / (d * d)
  let r := limit i * Tt * lo / (B * 18446798701602677395)
  ⟨6, mCap (min i 4) 1, B, lo, hi, e, f, r, limit i⟩

theorem params_ok : ∀ i ∈ [0,1,2,4,5,6],
    (params i).ok 18446798701602677371 18446798701602677395 = true ∧
    S < (params i).R0 := by decide +kernel

end Next60.Cost

/-! ### Fractional stopping thresholds
At prefix length s the number of new matches is binomial with s/2 trials.
Compute an upper bound on the mean positive part at an integer strike, in
units of 1/S. Interpolating two adjacent strikes handles a fractional one.
-/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost Mart Finset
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

theorem line_ok {N b h m v : ℕ} {G : ℕ → ℝ} {l : Pl}
    (hn : 2 ≤ N) (hm : ∀ s < N, G s ≤ G (s+1))
    (hg : Sq Nat.mul N G 2 l) (check : line b h m v l = true)
    {T : ℕ} (ht : 0 < T) :
    rhs N b G T ≤ (↑(h + v + m * 2^b * (T-1) : ℕ) : ℝ) / S := by
  have hp : 0 < m := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp check).1
  let u := m * 2^b
  have hu : 0 < u := by unfold u; positivity
  have eu : (u : ℝ) = (m : ℝ) * 2^b := by unfold u; push_cast; rfl
  have e := scan_ok (c := 2^b) (h := h) (m := m) (v := v) (by positivity) hu
    (start_ok hn hm hg) (Bool.and_eq_true_iff.mp check).2
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.Ico_zero_eq_range] at e
  have sp := S_pos
  have up : (0 : ℝ) < u := by positivity
  have major : ∀ s, 0 < s → s ≤ N →
      G s - m / (S : ℝ) * prodAt s + m / (S : ℝ) * 2^b * strike G h m u s ≤ h / (S : ℝ) := by
    intro s _ _
    rw [strike, div_mul_eq_mul_div, div_mul_eq_mul_div, ← eu]
    field_simp
    linarith
  refine (rhs_mart (by omega) ht _ _ _ _ (by positivity) major).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pred ht, Nat.cast_add, div_mul_eq_mul_div, ← eu]
  rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right sp]
  linarith only [e]

theorem cdf_ok {N b T : ℕ} {G : ℕ → ℝ} {l : Pl}
    (hn : 2 ≤ N) (hm : ∀ s < N, G s ≤ G (s+1))
    (hg : Sq Nat.mul N G 2 l) (ht : 0 < T) :
    rhs N b G T ≤ (cdf b l T : ℝ) / S := by
  let c := 2^b
  let x := (T-1)*c
  let a := match b with | 5 => 5185 | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0
  let cs := dropP (x + (x / 8 + (16*c + a))) (thin 48 l 2 2)
  let p := headP cs
  let g := lastG l 0
  let y := cond (Nat.ble T (ShrincsGolfCandidate.Match.Pair.thresholds c))
    (run0 (cheb x (c-1)) g p (T-1) cs (prow b) l W 0)
    (run1 (cheb x (c-1)) g p cs (dropP x l) W 0)
  have hc : cells c g 200 a (prow b) l [cdf b l T] T 0 l (thin 48 l 2 2) = true := by
    change cond (Nat.ble 0 (cdf b l T))
      (cond (Nat.ble y ((y/W+1)*W)) true false) false = true
    rw [Nat.ble_eq_true_of_le (Nat.zero_le _), Nat.ble_eq_true_of_le
      (show y ≤ (y/W+1)*W by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ y (by decide : 0 < W)).le)]
    rfl
  have e := (cells_ok hm hg (lastG_ok 0 hg (Or.inr hn)) [cdf b l T] T 0 _ _ 1 hc ht ht
    (hg.okp Kmul_lt le_rfl (by decide)) (thin_ok Kmul_lt 48 2 le_rfl (by decide) hg)
    0 (by simp [expd])).1
  rw [show T-1+1+0 = T by omega] at e
  exact e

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
    rhs (2*C) b (cost z A B) j ≤ (D.getD j 0 : ℝ) / S

theorem of_bound {b C n : ℕ} {z : ℝ} {A B : List ℕ} (a : Tb A) (d : Tb B)
    {f : ℕ → ℕ} (hf : ∀ T, 0 < T → T ≤ n → rhs (2*C) b (cost z A B) T ≤ (f T : ℝ) / S) :
    Bounds b C n z A B (row f n) := by
  obtain ⟨h,len,dom⟩ := row_ok f n
  refine ⟨h,by omega,fun j hj => ?_⟩
  cases j with
  | zero =>
    have : ∀ t, pr2 b 0 t = 0 := fun t => by
      simp [pr2, ShrincsGolfCandidate.Match.pT, ShrincsGolfCandidate.Match.pr]
    simp only [rhs, this, zero_mul, sum_const_zero, add_zero]
    rw [cost, show (0+1)/2 = 0 from rfl, a.2, d.2, h.2, div_self S_pos.ne']
    norm_num
  | succ j =>
    exact (hf _ (by omega) (by omega)).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (dom _ (by omega) (by omega))) S_pos.le)

theorem tail_ok {b C n zn : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length) :
    Bounds b C n z A B (tailRow zn b C n A B) :=
  of_bound a d fun _ ht _ => cdf_ok (by omega) (cost_mono hz a.1 d.1 ha hd)
    (grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd) ht

open ShrincsGolfCandidate.Match (pr pT cnt)

lemma allPairs_ok (T s : ℕ) :
    pr2 0 T s ≤ (allPairs T (Ky Nat.mul s) : ℝ) / W := by
  unfold allPairs
  cases h : Nat.ble T (Ky Nat.mul s)
  · rw [cond_false, div_self W_pos.ne']
    exact pr2_le _ _ _
  · have hh : ¬ (s+1)/2 * (s/2) < T := not_lt.mpr (Nat.le_of_ble_eq_true h)
    have one : ∀ a b : Fin 1, (a = b) ↔ True := by decide
    simp [pr2,pT,pr,cnt,one,hh]

theorem zero_ok {N T : ℕ} {G : ℕ → ℝ} {l : Pl}
    (hn : 2 ≤ N) (hm : ∀ s < N, G s ≤ G (s+1)) (hg : Sq Nat.mul N G 2 l) :
    rhs N 0 G T ≤ (zeroCost l T : ℝ) / S := by
  have inv := run_ok hm (pr2_anti 0 T) (fun s _ => allPairs_ok T s)
    (lastG_ok 0 hg (Or.inr hn)) Kmul_le l 0 0 W 0 (hg.okp Kmul_lt le_rfl (by decide))
    (by decide) (Nat.zero_le _) (by rw [div_self W_pos.ne']; exact pr2_le _ _ _)
  apply rhs_of_inv inv
  unfold zeroCost
  generalize run _ _ _ _ _ = n
  have h := Nat.lt_mul_div_succ (n + W - 1) (by decide : 0 < W)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm W] at h
  omega

theorem zeroRow_ok {C n zn : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length) :
    Bounds 0 C n z A B (zeroRow zn C n A B) :=
  of_bound a d fun _ _ _ => zero_ok (by omega) (cost_mono hz a.1 d.1 ha hd)
    (grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd)

private theorem t0long : 8 < t0.length := by rw [t0,List.length_replicate]; decide

set_option maxRecDepth 20000 in
theorem lower0 {z : ℝ} (hz : 1 ≤ z) (hu : z * S ≤ rate) :
    Bounds 0 8 64 z t0 t0 pairs8 ∧
    Bounds 4 64 71 z pairs8 pairs8 first4 ∧
    Bounds 4 71 105 z first4 first4 second4 := by
  have p : Bounds 0 8 64 z t0 t0 pairs8 :=
    zeroRow_ok hz hu t0_tb t0_tb (by decide) t0long t0long
  have f : Bounds 4 64 71 z pairs8 pairs8 first4 :=
    tail_ok hz hu p.1 p.1 (by decide) p.2.1 p.2.1
  refine ⟨p,f,of_bound f.1 f.1 ?_⟩
  have hm := cost_mono hz f.1.1 f.1.1 f.2.1 f.2.1
  have hg : Sq Nat.mul (2*71) (cost z first4 first4) 2 nextGrid :=
    grid_ok Nat.mul (zero_le_one.trans hz) hu (by decide) f.2.1 f.2.1
  obtain ⟨a,b,c,d,e⟩ := testHT
  intro T ht _
  unfold secondFormula
  split_ifs
  · exact cdf_ok (by decide) hm hg ht
  · exact line_ok (by decide) hm hg a ht
  · exact line_ok (by decide) hm hg b ht
  · exact line_ok (by decide) hm hg c ht
  · exact line_ok (by decide) hm hg d ht
  · exact line_ok (by decide) hm hg e ht

open ShrincsGolfCandidate.Match (Shp BalAt)

theorem Bounds.join {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ} {b n C : ℕ}
    {l r : Shp} {A B D : List ℕ}
    (h : Bounds b C n z A B D) (hz : 1 ≤ z) (ha : Tb A) (hb : Tb B)
    (la : C < A.length) (lb : C < B.length) (hl : l.cap = C) (hr : r.cap = C)
    (bal : BalAt π res (.join b n l r))
    (bl : Bd π res z l A) (br : Bd π res z r B) :
    Bd π res z (.join b n l r) D := by
  intro T ht
  exact (join_rhs hz ha.1 hb.1 la lb b n T l r bal.1 (hl.trans hr.symm) hl.le bl br).trans
    (h.2.2 T (lt_of_le_of_lt ht h.2.1))

def htPair := Shp.join 0 64 (.tip 8) (.tip 8)
def htFirst := Shp.join 4 71 htPair htPair
def htSecond := Shp.join 4 105 htFirst htFirst

set_option maxRecDepth 20000 in
theorem lower0_bd {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ rate) (bal : BalAt π res htSecond) :
    Tb second4 ∧ 105 < second4.length ∧ Bd π res z htSecond second4 := by
  obtain ⟨p,f,s⟩ := lower0 hz hu
  have tip : Bd π res z (.tip 8) t0 := by
    intro j hj
    rw [ShrincsGolfCandidate.Match.Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have bp : Bd π res z htPair pairs8 := p.join hz t0_tb t0_tb t0long t0long
    rfl rfl bal.2.1.2.1 tip tip
  have bf : Bd π res z htFirst first4 := f.join hz p.1 p.1 p.2.1 p.2.1 rfl rfl bal.2.1 bp bp
  exact ⟨s.1,s.2.1,s.join hz f.1 f.1 f.2.1 f.2.1 rfl rfl bal bf bf⟩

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

theorem lift_bd {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ} {s : Shp} {A B : List ℕ}
    (h : covers A B = true) (len : s.cap < A.length) (ha : Bd π res z s A) :
    Bd π res z s B := fun i hi =>
  (ha i hi).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((covers_ok h).2 i (lt_of_le_of_lt hi len))) S_pos.le)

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

def htFive := Shp.join 5 147 htSecond htSecond

section
set_option maxRecDepth 100000

theorem first5_bd {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ rate) (bal : BalAt π res htFive) :
    Tb first5 ∧ 147 < first5.length ∧ Bd π res z htFive first5 := by
  obtain ⟨_,len,bd⟩ := lower0_bd hz hu bal.2.1
  have b : Bd π res z htSecond quick4 := lift_bd smooth4_ok len bd
  have a : Tb quick4 := (row_ok _ _).1
  have l := lt_of_lt_of_le len (covers_ok smooth4_ok).1
  have f : Bounds 5 105 147 z quick4 quick4 first5 := by
    refine of_bound a a ?_
    intro T ht hn
    have e : tail5 T ≤ smooth5 T := by
      by_cases h : T < 50
      · exact segment_ok smooth5_lo T ht h
      by_cases h' : T < 99
      · exact segment_ok smooth5_mid T (by omega) h'
      · exact segment_ok smooth5_hi T (by omega) (by omega)
    exact (cdf_ok (by decide : 2 ≤ 2*105) (cost_mono hz a.1 a.1 l l)
      (grid_ok Nat.mul (zero_le_one.trans hz) hu (by decide) l l) ht).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) S_pos.le)
  exact ⟨f.1, f.2.1, f.join hz a a l l rfl rfl bal b b⟩
end

def double (b n : ℕ) (s : Shp) := Shp.join b n s s
def half0 := double 9 8735 (double 8 2222 (double 7 833 (double 5 385 htFive)))

set_option maxHeartbeats 2000000 in
theorem shape0 : tr 0 = .join 6 (mT 0) half0 half0 := by rfl

open ShrincsGolfCandidate.Match.Weighted (Bound join_bound tip_bound)
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

theorem Bounds.weighted {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ} {b n C k : ℕ}
    {l r : Shp} {A B D : List ℕ} {w : ℕ → ℕ}
    (h : Bounds b C n (z ^ w k) A B D) (hz : 1 ≤ z) (ha : Tb A) (hb : Tb B)
    (la : C < A.length) (lb : C < B.length) (hl : l.cap = C) (hr : r.cap = C)
    (bal : BalAt π res (.join b n l r))
    (bl : Bound π res w z l k A) (br : Bound π res w z r k B) :
    Bound π res w z (.join b n l r) (k+1) D := by
  subst C
  intro T ht
  exact (join_bound π res w hz b n k T l r bal.1 hr.symm ha.1 hb.1 la lb bl br).trans
    (h.2.2 T (lt_of_le_of_lt ht h.2.1))

/-- The extra guard calls are charged in the two zero-width joins.
The parent at width eight will pay one block per owner. -/
def halfRow (u : ℕ) := zeroRow (pwU rate 4 7) 5 (mHalfCap u) t0 t0
def ownerRow (u : ℕ) := zeroRow (pwU rate 4 6) (mHalfCap u) (mCap 4 (u+2))
  (halfRow u) (halfRow u)

theorem owner_bd {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ rate) (u : ℕ) (bal : BalAt π res (Signer.shp (ownerShape u))) :
    Tb (ownerRow u) ∧ mCap 4 (u+2) < (ownerRow u).length ∧
      Bound π res ftsWeight z (Signer.shp (ownerShape u)) 2 (ownerRow u) := by
  have t : 5 < t0.length := lt_trans (by decide) t0long
  have pos : 0 < mHalfCap u := by unfold mHalfCap; split <;> decide
  have q := tip_bound π res ftsWeight z 0 5 (by decide)
  have h : Bounds 0 5 (mHalfCap u) (z ^ ftsWeight 0) t0 t0 (halfRow u) :=
    zeroRow_ok (one_le_pow₀ hz) (pwU_ge (zero_le_one.trans hz) hu 4 7 (by decide))
      t0_tb t0_tb (by decide) t t
  have half : Bound π res ftsWeight z (.join 0 (mHalfCap u) (.tip 5) (.tip 5)) 1 (halfRow u) :=
    h.weighted hz t0_tb t0_tb t t rfl rfl bal.2.1 q q
  have own : Bounds 0 (mHalfCap u) (mCap 4 (u+2)) (z ^ ftsWeight 1)
      (halfRow u) (halfRow u) (ownerRow u) :=
    zeroRow_ok (one_le_pow₀ hz) (pwU_ge (zero_le_one.trans hz) hu 4 6 (by decide))
      h.1 h.1 pos h.2.1 h.2.1
  exact ⟨own.1, own.2.1, own.weighted hz h.1 h.1 h.2.1 h.2.1 rfl rfl bal half half⟩

end
end Next60.Cost.Fraction
