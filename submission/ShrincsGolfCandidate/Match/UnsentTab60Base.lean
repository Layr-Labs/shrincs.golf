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

def loss (c n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun i prev k => cond (Nat.beq k 0) (Nat.succ (Nat.div (Nat.mul (Nat.succ i) S) c))
      (fn (Nat.pred k) fun j =>
        Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.pred c) (prev k)) (prev j)) c))) n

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

def clip (c : ℕ) := cond (Nat.ble 128 c) 18 32

/-- The integer part is clipped downwards. This keeps the recursion
small even where the proposed line is far above the grid. -/
def bill (c n u d : ℕ) : ℕ :=
  fn (mn (clip c) (Nat.div d u)) fun k =>
    fn (Nat.mod d u) fun r =>
      Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.sub u r) (loss c n k))
        (Nat.mul r (loss c n (Nat.succ k)))) S)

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

def scan (c h m u : ℕ) (l : Pl) : ℕ → ℕ → Bool :=
  Pl.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun p g _ ih t v => fn (Nat.add h (Nat.mul m p)) fun a =>
      Nat.ble g a && fn (Nat.succ t) fun s =>
        fn (bill c (Nat.div s 2) u (Nat.sub a g)) fun x =>
          Nat.ble x v && fn (Nat.sub v x) (ih s)) l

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

def start : Pl → Pl
  | .nil => .nil
  | .cons p g l => .cons 0 g (.cons p g l)

private lemma start_ok {N : ℕ} {G : ℕ → ℝ} {l : Pl} (hn : 2 ≤ N)
    (hm : ∀ s < N, G s ≤ G (s+1)) (h : Sq Nat.mul N G 2 l) :
    Sq Nat.mul N G 1 (start l) := by
  cases l with
  | nil => change 2 = N+1 at h; omega
  | cons p g l =>
    exact ⟨by omega,rfl,(mul_le_mul_of_nonneg_right (hm 1 hn) S_pos.le).trans h.2.2.1,h⟩

/-- h is the intercept before the charge, m the slope per pair of indices,
and v an upper bound on the total charge in the same fixed-point units. -/
def line (b h m v : ℕ) (l : Pl) : Bool :=
  Nat.blt 0 m && fn (2^b) fun c => fn (m*c) fun u => scan c h m u (start l) 0 v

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

/-- Evaluate one CDF bound with the dense pair rows where they exist. -/
def cdf (b : ℕ) (G : Pl) (T : ℕ) : ℕ :=
  fn (2^b) fun c =>
    fn ((T-1)*c) fun x =>
      fn (lastG G 0) fun g =>
        let l := thin 48 G 2 2
        let a := match b with | 5 => 5185 | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0
        let cs := dropP (x + (x / 8 + (16*c + a))) l
        fn (headP cs) fun p =>
          fn (cond (Nat.ble T (ShrincsGolfCandidate.Match.Pair.thresholds c))
            (run0 (cheb x (c-1)) g p (T-1) cs (prow b) G W 0)
            (run1 (cheb x (c-1)) g p cs (dropP x G) W 0)) fun y =>
              Nat.succ (Nat.div y W)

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

/-- Generate a monotone row as needed by a parent. No values are retained. -/
def fill (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ x => [x])
    (fun _ ih i x => x :: fn (Nat.succ i) fun j =>
      fn (f j) fun y => fn (cond (Nat.ble x y) y x) (ih j)) n

def row (f : ℕ → ℕ) (n : ℕ) := fill f n 0 S

def tailRow (z b C n : ℕ) (A B : List ℕ) :=
  row (cdf b (grid Nat.mul z C A B)) n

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

/-- At width zero every edge matches. Stop at the first product reaching
the demand, or at the last grid point if the list is exhausted. -/
def allPairs (T p : ℕ) := cond (Nat.ble T p) 0 W

def zeroCost (l : Pl) (T : ℕ) :=
  (run (allPairs T) (lastG l 0) l W 0 + W - 1) / W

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

def zeroRow (z C n : ℕ) (A B : List ℕ) :=
  row (zeroCost (grid Nat.mul z C A B)) n

theorem zeroRow_ok {C n zn : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length) :
    Bounds 0 C n z A B (zeroRow zn C n A B) :=
  of_bound a d fun _ _ _ => zero_ok (by omega) (cost_mono hz a.1 d.1 ha hd)
    (grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd)

/-! HT 0 starts with eight nonces, a zero-bit join, then two four-bit
joins. The pair rows cover 80 demands at four bits. Above that boundary
we use the fractional estimate instead. -/

def rate : ℕ := 18446798701602677395
def pairs8 := zeroRow rate 8 64 t0 t0
def first4 := tailRow rate 4 64 71 pairs8 pairs8
def nextGrid := grid Nat.mul rate 71 first4 first4

set_option maxRecDepth 100000 in
theorem testHT :
    line 4 18454936448960885347 2667060663689 30556788150112 nextGrid = true ∧
    line 4 18455052691037962836 2581714722451 29974878096721 nextGrid = true ∧
    line 4 18455172376514019214 2499099851333 28949010239076 nextGrid = true ∧
    line 4 18455293091894988138 2419128656090 29930030294254 nextGrid = true ∧
    line 4 18455415804950101201 2341716539095 31789152355538 nextGrid = true :=
  by decide +kernel

def affine (b h m v T : ℕ) := h + v + m * 2^b * (T-1)

def secondFormula (early : ℕ → ℕ) (T : ℕ) :=
  if T ≤ 80 then early T
  else if T ≤ 85 then affine 4 18454936448960885347 2667060663689 30556788150112 T
  else if T ≤ 90 then affine 4 18455052691037962836 2581714722451 29974878096721 T
  else if T ≤ 96 then affine 4 18455172376514019214 2499099851333 28949010239076 T
  else if T ≤ 101 then affine 4 18455293091894988138 2419128656090 29930030294254 T
  else affine 4 18455415804950101201 2341716539095 31789152355538 T

def second4 := row (secondFormula (cdf 4 nextGrid)) 105

theorem t0long : 8 < t0.length := by rw [t0,List.length_replicate]; decide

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

/-! Compare a cheap formula with an expensive row once. Parent levels
then evaluate only the formula. Neither version stores any samples. -/

def covers (A B : List ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun a _ ih bs => List.rec (motive := fun _ => Bool) false
      (fun b t _ => Nat.ble a b && ih t) bs) A B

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

/-- A rational upper envelope for the 80 CDF demands. Outside that
interval the five proved lines are cheap to evaluate directly. -/
def smooth4 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+4) * (x+8) * (x+16) * (x+32) * (x+64)
  let a := 8814450399267355092156 + x*x*(24616007701024461539936 +
    x*(7947467530059199380045 + x*(4385430572643534389988 +
    x*(563063594483152045603 + x*(43579840359586235938 +
    x*(1269229043288887216 + x*(16176695840230369 + x*17568025814235)))))))
  S + 1525949666720 + (a - x*13801573966401695434320) / d

def quick4 := row (secondFormula smooth4) 105

set_option maxRecDepth 100000 in
theorem smooth4_ok : covers second4 quick4 = true := by decide +kernel


/-- Compare scalar bounds on a short interval. Splitting the interval
keeps the kernel from holding all the pair computations at once. -/
def segment (f g : ℕ → ℕ) (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih i => Nat.ble (f i) (g i) && fn (Nat.succ i) ih) n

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

def smooth5 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 21567195562021023531103594 + x*x*(56857106364501735749211204 +
    x*(5133553885731691891192432 + x*(8358507786540804709316652 +
    x*(680729655852550593667857 + x*(68982367299562256663316 +
    x*(1099435933141945315260 + x*(19248615612258678594 +
    x*(2492085478899365 + x*141048026606252))))))))
  S + 10630523264809 + (a - x*39930890003104761149437465) / d

def tail5 := cdf 5 (grid Nat.mul rate 105 quick4 quick4)
def first5 := row smooth5 147
def htFive := Shp.join 5 147 htSecond htSecond

section
set_option maxRecDepth 100000

theorem smooth5_lo : segment tail5 smooth5 49 1 = true := by decide +kernel
theorem smooth5_mid : segment tail5 smooth5 49 50 = true := by decide +kernel
theorem smooth5_hi : segment tail5 smooth5 49 99 = true := by decide +kernel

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


/-! Each fork selects between two affine bounds. The choice of breakpoint
affects tightness only. Each leaf has to pass the entire prefix scan. -/
inductive Hull where
  | ray (h m v : ℕ)
  | fork (cut : ℕ) (left right : Hull)

def Hull.atD (b T : ℕ) : Hull → ℕ
  | .ray h m v => affine b h m v T
  | .fork cut l r => cond (Nat.ble T cut) (l.atD b T) (r.atD b T)

def Hull.valid (b : ℕ) (g : Pl) : Hull → Bool
  | .ray h m v => line b h m v g
  | .fork _ l r => l.valid b g && r.valid b g

def curve (b k : ℕ) (early : ℕ → ℕ) (h : Hull) (T : ℕ) :=
  cond (Nat.ble T k) (early T) (h.atD b T)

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

def tilt (J : Jn) := uv (2^J.b) J.E0 J.E1

theorem Hull.sound {b N T : ℕ} {l : Pl} {G : ℕ → ℝ} (h : Hull)
    (hn : 2 ≤ N) (hm : ∀ s < N, G s ≤ G (s+1))
    (hg : Sq Nat.mul N G 2 l) (ht : 0 < T) (ok : h.valid b l = true) :
    rhs N b G T ≤ (h.atD b T : ℝ) / S := by
  induction h with
  | ray a m v => exact line_ok hn hm hg ok ht
  | fork i a d ha hd =>
    obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
    rw [Hull.atD]
    cases Nat.ble T i
    · exact hd ri
    · exact ha le

theorem curve_ok {C n zn b k : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length)
    {early : ℕ → ℕ} {h : Hull}
    (ok : h.valid b (grid Nat.mul zn C A B) = true)
    (init : ∀ i, 1 ≤ i → i ≤ k → cdf b (grid Nat.mul zn C A B) i ≤ early i) :
    Bounds b C n z A B (row (curve b k early h) n) := by
  have hm := cost_mono hz a.1 d.1 ha hd
  have hg := grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd
  refine of_bound a d ?_
  intro T ht _
  unfold curve
  cases e : Nat.ble T k
  · exact h.sound (by omega) hm hg ht ok
  · exact (cdf_ok (by omega) hm hg ht).trans (div_le_div_of_nonneg_right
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

theorem sparse_pay {za zn : ℕ} {J : Jn} {A B : List ℕ} {f g : ℕ → ℕ}
    (ok : J.ok za zn = true) {z : ℝ} (hz : 1 ≤ z) (lo : za ≤ z * S) (hu : z * S ≤ zn)
    (ha : Major J.C A f) (hb : Major J.C B g) (hc : 2*J.C < 2^15) (cp : 0 < J.C)
    (ma : Mon A) (mb : Mon B) (la : J.C < A.length) (lb : J.C < B.length)
    {step : ℕ → ℕ} {n : ℕ}
    (check : sparseTest zn (2*J.C) f g step (tilt J) n J.R0 = true) :
    RootPay J z A B := by
  let x := (J.B : ℝ) / Tt
  let y := 1 - (1 - x) * z
  have h : J.Good z x y := J.good ok hz lo hu rfl rfl
  have xp : 0 ≤ x := by unfold x; positivity
  let P := fun s : ℕ => sv (Fin (2 ^ J.b)) y ((s+1)/2) (s/2)
  have anti : ∀ i j, i ≤ j → P j ≤ P i :=
    fun i j h' => sv_anti h.y0.le h.y1 (by omega) (by omega)
  have p1 : P 0 ≤ 1 := le_of_eq (by simp [P,sv,cnt])
  refine ⟨h,⟨la,lb⟩,le_trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg xp (zero_le_one.trans hz)) h.y0.le)) h.mul⟩
  refine sparse_ok hz hu ha hb hc cp ma mb la lb p1 anti ?_ check
  intro s _
  exact uv_ok (by positivity) h.e0 h.e1 ((anti 0 s (Nat.zero_le s)).trans p1)
    (fun hs => (sv_le h.y0.le h.y1 _ _ hs (r := ((2 ^ J.b : ℕ) : ℝ))
      (by rw [Fintype.card_fin])).trans (le_of_eq rfl))


def later (f : ℕ → ℕ) (j : ℕ) := f (j+1)

end
end Next60.Cost.Fraction

/-! ### Sparse top tree
The deep and shallow branches use separate envelopes. Both rates have the
same eighteen distinct internal shapes below the root. The root needs just
one match, so its tail uses ur without the offer tilt. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def shapeTop0 := Shp.tip 5
def shapeTop1 := Shp.join 0 12 shapeTop0 shapeTop0
def shapeTop2 := Shp.join 0 114 shapeTop1 shapeTop1
def shapeTop3 := Shp.join 4 120 shapeTop2 shapeTop2
def shapeTop4 := Shp.join 4 158 shapeTop3 shapeTop3
def shapeTop5 := Shp.join 5 208 shapeTop4 shapeTop4
def shapeTop6 := Shp.join 5 546 shapeTop5 shapeTop5
def shapeTop7 := Shp.join 7 1501 shapeTop6 shapeTop6
def shapeTop8 := Shp.join 8 7260 shapeTop7 shapeTop7
def shapeTop9 := Shp.join 0 120 shapeTop1 shapeTop1
def shapeTop10 := Shp.join 4 158 shapeTop3 shapeTop9
def shapeTop11 := Shp.join 5 208 shapeTop4 shapeTop10
def shapeTop12 := Shp.join 5 546 shapeTop5 shapeTop11
def shapeTop13 := Shp.join 4 158 shapeTop9 shapeTop9
def shapeTop14 := Shp.join 5 208 shapeTop13 shapeTop13
def shapeTop15 := Shp.join 5 546 shapeTop14 shapeTop14
def shapeTop16 := Shp.join 7 1501 shapeTop12 shapeTop15
def shapeTop17 := Shp.join 7 1501 shapeTop15 shapeTop15
def shapeTop18 := Shp.join 8 7260 shapeTop16 shapeTop17

theorem shape3 : tr 3 = .join 19 1 shapeTop8 shapeTop18 := by rfl

def topStep (s : ℕ) := cond (Nat.blt s 2000) 1
  (cond (Nat.blt s 3000) 3 (cond (Nat.blt s 4500) 11 149))

theorem top_join {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ} {zn price : ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn)
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18))
    {A B : List ℕ} (a : Tb A) (d : Tb B) (la : 7260 < A.length) (ld : 7260 < B.length)
    (ba : Bd π res z shapeTop8 A) (bd : Bd π res z shapeTop18 B)
    {f g : ℕ → ℕ} (mf : Major 7260 A f) (mg : Major 7260 B g)
    (ok : sparseTest zn 14520 f g topStep (ur (2^19)) 1441 price = true) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ price / S := by
  refine (join_rhs hz a.1 d.1 la ld 19 1 1 shapeTop8 shapeTop18 bal.1 rfl (by decide) ba bd).trans ?_
  refine sparse_ok hz hu mf mg (by decide) (by decide) a.1 d.1 la ld
    (pr2_le 19 1 0) (pr2_anti 19 1) ?_ ok
  intro s _
  simpa only [Kadd] using ur_ok 19 s


end
end Next60.Cost.Fraction
