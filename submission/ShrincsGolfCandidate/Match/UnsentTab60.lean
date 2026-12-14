import ShrincsGolfCandidate.Match.CostMart
import ShrincsGolfCandidate.Match.Next60Num
import ShrincsGolfCandidate.Match.UnsentTab2
set_option Elab.async false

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

/-! HT 0, upper joins. The five-bit CDF is checked on four short
intervals. At higher widths only the first demand uses the CDF.
The rest use the lines below, checked in small groups. -/
section
set_option maxRecDepth 150000
set_option maxHeartbeats 2000000

def g5H := grid Nat.mul rate 147 first5 first5
def start5H (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 48814290684884851199689024 + x*(0 + x*(140203136949140389682566282 + x*(17494108435483308636209248 + x*(20244787601911654124590117 + x*(1617885476063731567312565 + x*(153039453093473467385534 + x*(2216222200218750631699 + x*(37970682731066308592 + x*(0 + x*(267794929920314))))))))))
  let v := 0 + x*(84252743317568937530727888 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(10315440366401306)))))))))
  S + 29149263996838 + (a - v) / d
def hull5H : Hull :=
  (.fork 212 (.fork 181 (.ray 18495521978645040904 1785734567937 40696262001384)
    (.ray 18496589108076159047 1598747291285 47989993472590))
    (.fork 248 (.ray 18497728473005987623 1431339767558 40073422952184)
    (.fork 316 (.ray 18498923378174584858 1281461767823 33062934157484)
    (.ray 18501375419276608118 1038568614183 30210116733874))))
def out5H := row (curve 5 155 start5H hull5H) 385

theorem hull5H_ok : hull5H.valid 5 g5H = true := by decide +kernel

def g7H := grid Nat.mul rate 385 out5H out5H
def start7H (_ : ℕ) := 18526939422425371291
def hull7Hl : Hull :=
  (.fork 31 (.fork 9 (.fork 4 (.ray 18530048335643508008 16199122583640 639814168464628)
    (.ray 18533457466928222843 8816323747880 688797016770567))
    (.fork 17 (.ray 18538100788204031754 4960148658748 226323663387542)
    (.ray 18541933026122267434 3222181983819 141572999347295)))
    (.fork 83 (.fork 53 (.ray 18546028807654221530 2163797240251 178764965189200)
    (.ray 18550670891841445321 1485560956829 85505549244388))
    (.fork 105 (.ray 18553537943453302697 1203982064045 72354523749063)
    (.ray 18555840967736466203 1031259825904 87767242579366))))
def hull7Hr : Hull :=
  (.fork 315 (.fork 202 (.fork 170 (.ray 18558041872548879196 903074540329 83038883329463)
    (.ray 18560688581389967361 782123598002 65309482665826))
    (.fork 252 (.ray 18563976019848493500 655263617425 47211054573019)
    (.ray 18566991174865966610 561260058772 57696724435940)))
    (.fork 456 (.fork 374 (.ray 18569566639676959933 496962186664 53079734690825)
    (.ray 18572284014314282479 440030269594 35374608422601))
    (.fork 535 (.ray 18575206450849371882 389620464806 35499987322755)
    (.fork 723 (.ray 18577995543284799166 348822649189 36446236140046)
    (.ray 18584952147023001316 273478438318 27513523216273)))))
def hull7H := Hull.fork 135 hull7Hl hull7Hr
def out7H := row (curve 7 1 start7H hull7H) 833

theorem hull7Hl_ok : hull7Hl.valid 7 g7H = true := by decide +kernel
theorem hull7Hr_ok : hull7Hr.valid 7 g7H = true := by decide +kernel
theorem hull7H_ok : hull7H.valid 7 g7H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull7Hl_ok, hull7Hr_ok⟩

def g8H := grid Nat.mul rate 833 out7H out7H
def start8H (_ : ℕ) := 18649895433676114494
def hull8Hll : Hull :=
  (.fork 9 (.fork 4 (.ray 18655477855546429291 15070667086243 829557515422677)
    (.ray 18661727243055711126 7934460253281 1075129738795866))
    (.fork 17 (.ray 18669547249083843014 4563856376298 766456681690304)
    (.fork 30 (.ray 18676890031864930991 2932132776520 301697029509044)
    (.ray 18684236044048732344 1969020012446 176704254692236))))
def hull8Hlr : Hull :=
  (.fork 130 (.fork 84 (.ray 18691835630259808501 1382074522931 204099030031394)
    (.ray 18700001109814551209 1002822149228 139372889618386))
    (.fork 192 (.ray 18709184405581971717 727639679552 97289632409914)
    (.fork 259 (.ray 18717786729278133199 551853325346 91323930779328)
    (.ray 18723404496140418370 467485384727 60072935134603))))
def hull8Hl := Hull.fork 51 hull8Hll hull8Hlr
def hull8Hrl : Hull :=
  (.fork 487 (.fork 395 (.ray 18727911343902655123 413930325873 48692667671302)
    (.ray 18733459821259189463 358491643089 63451040853924))
    (.fork 570 (.ray 18738587344545939980 317422891698 50310362536595)
    (.fork 694 (.ray 18743856561374912273 281058970596 42477731638420)
    (.ray 18748558552325448724 254427514692 39919243185094))))
def hull8Hrr : Hull :=
  (.fork 1368 (.fork 979 (.ray 18755118352044092927 222802251292 47870167163684)
    (.fork 1145 (.ray 18760400111628444636 201690851367 43930964161572)
    (.ray 18767156567578359449 178585176264 30183087642297)))
    (.fork 1630 (.ray 18772419348397109953 163461597730 37387309626109)
    (.fork 2061 (.ray 18778195228912836973 149618767310 28659769656805)
    (.ray 18795828560165657995 116011429722 31813693218267))))
def hull8Hr := Hull.fork 817 hull8Hrl hull8Hrr
def hull8H := Hull.fork 328 hull8Hl hull8Hr
def out8H := row (curve 8 1 start8H hull8H) 2222

theorem hull8Hll_ok : hull8Hll.valid 8 g8H = true := by decide +kernel
theorem hull8Hlr_ok : hull8Hlr.valid 8 g8H = true := by decide +kernel
theorem hull8Hl_ok : hull8Hl.valid 8 g8H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Hll_ok, hull8Hlr_ok⟩
theorem hull8Hrl_ok : hull8Hrl.valid 8 g8H = true := by decide +kernel
theorem hull8Hrr_ok : hull8Hrr.valid 8 g8H = true := by decide +kernel
theorem hull8Hr_ok : hull8Hr.valid 8 g8H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Hrl_ok, hull8Hrr_ok⟩
theorem hull8H_ok : hull8H.valid 8 g8H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Hl_ok, hull8Hr_ok⟩

def g9H := grid Nat.mul rate 2222 out8H out8H
def start9H (_ : ℕ) := 18943255401087026287
def hull9Hllll : Hull :=
  (.ray 18955359494838186750 13054321251151 1247856569670334)
def hull9Hlllr : Hull :=
  (.fork 11 (.ray 18969944137279443789 6431569369078 1503532654727193)
    (.ray 18984661297070056713 3824218193065 1108649831561941))
def hull9Hlll := Hull.fork 5 hull9Hllll hull9Hlllr
def hull9Hllrl : Hull :=
  (.ray 18998259187275352790 2539834699863 400831577073108)
def hull9Hllrr : Hull :=
  (.fork 64 (.ray 19015341455881938329 1561141549734 237506908288744)
    (.ray 19033146855749417178 1014139398196 217493362583649))
def hull9Hllr := Hull.fork 34 hull9Hllrl hull9Hllrr
def hull9Hll := Hull.fork 20 hull9Hlll hull9Hllr
def hull9Hlrll : Hull :=
  (.ray 19047701385889282973 735851384308 210907970128341)
def hull9Hlrlr : Hull :=
  (.fork 240 (.ray 19063009460080884897 545870951989 114234310633586)
    (.ray 19079747771292567254 409443108638 100388425494352))
def hull9Hlrl := Hull.fork 157 hull9Hlrll hull9Hlrlr
def hull9Hlrrl : Hull :=
  (.fork 514 (.ray 19096756412527381950 313981864594 115716983518714)
    (.ray 19116048336907153948 240777312437 88716270466159))
def hull9Hlrrr : Hull :=
  (.fork 962 (.ray 19134651525929465567 190870005526 82200564257167)
    (.ray 19146365728078082064 167144921361 47220366208786))
def hull9Hlrr := Hull.fork 728 hull9Hlrrl hull9Hlrrr
def hull9Hlr := Hull.fork 349 hull9Hlrl hull9Hlrr
def hull9Hl := Hull.fork 103 hull9Hll hull9Hlr
def hull9Hrlll : Hull :=
  (.ray 19155877230508906804 151307274929 58540802260503)
def hull9Hrllr : Hull :=
  (.fork 1586 (.ray 19167644936112536155 133973535140 50153620062790)
    (.ray 19176857235157670548 122627916638 48448454140898))
def hull9Hrll := Hull.fork 1326 hull9Hrlll hull9Hrllr
def hull9Hrlrl : Hull :=
  (.ray 19191505938284112456 107385303555 33297430285681)
def hull9Hrlrr : Hull :=
  (.fork 2581 (.ray 19201950602066329218 98291323273 36834416861941)
    (.ray 19216824962148958126 87031083328 41354045721709))
def hull9Hrlr := Hull.fork 2244 hull9Hrlrl hull9Hrlrr
def hull9Hrl := Hull.fork 1876 hull9Hrll hull9Hrlr
def hull9Hrrll : Hull :=
  (.ray 19226893242769193689 80546825856 27997648140186)
def hull9Hrrlr : Hull :=
  (.fork 4099 (.ray 19242238253963055750 72112631950 29657895317409)
    (.ray 19253509874193874461 66739874831 31494011366019))
def hull9Hrrl := Hull.fork 3554 hull9Hrrll hull9Hrrlr
def hull9Hrrrl : Hull :=
  (.fork 5346 (.ray 19265698585364387692 61767415389 33365907138065)
    (.ray 19280022862013164478 56536609691 26072969035615))
def hull9Hrrrr : Hull :=
  (.fork 7609 (.ray 19291480355599891157 52906314756 23824666886657)
    (.ray 19321043761561521329 45316420048 25625733501200))
def hull9Hrrr := Hull.fork 6164 hull9Hrrrl hull9Hrrrr
def hull9Hrr := Hull.fork 4789 hull9Hrrl hull9Hrrr
def hull9Hr := Hull.fork 3029 hull9Hrl hull9Hrr
def hull9H := Hull.fork 1175 hull9Hl hull9Hr
def out9H := row (curve 9 1 start9H hull9H) 8735

theorem hull9Hllll_ok : hull9Hllll.valid 9 g9H = true := by decide +kernel
theorem hull9Hlllr_ok : hull9Hlllr.valid 9 g9H = true := by decide +kernel
theorem hull9Hlll_ok : hull9Hlll.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hllll_ok, hull9Hlllr_ok⟩
theorem hull9Hllrl_ok : hull9Hllrl.valid 9 g9H = true := by decide +kernel
theorem hull9Hllrr_ok : hull9Hllrr.valid 9 g9H = true := by decide +kernel
theorem hull9Hllr_ok : hull9Hllr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hllrl_ok, hull9Hllrr_ok⟩
theorem hull9Hll_ok : hull9Hll.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hlll_ok, hull9Hllr_ok⟩
theorem hull9Hlrll_ok : hull9Hlrll.valid 9 g9H = true := by decide +kernel
theorem hull9Hlrlr_ok : hull9Hlrlr.valid 9 g9H = true := by decide +kernel
theorem hull9Hlrl_ok : hull9Hlrl.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hlrll_ok, hull9Hlrlr_ok⟩
theorem hull9Hlrrl_ok : hull9Hlrrl.valid 9 g9H = true := by decide +kernel
theorem hull9Hlrrr_ok : hull9Hlrrr.valid 9 g9H = true := by decide +kernel
theorem hull9Hlrr_ok : hull9Hlrr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hlrrl_ok, hull9Hlrrr_ok⟩
theorem hull9Hlr_ok : hull9Hlr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hlrl_ok, hull9Hlrr_ok⟩
theorem hull9Hl_ok : hull9Hl.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hll_ok, hull9Hlr_ok⟩
theorem hull9Hrlll_ok : hull9Hrlll.valid 9 g9H = true := by decide +kernel
theorem hull9Hrllr_ok : hull9Hrllr.valid 9 g9H = true := by decide +kernel
theorem hull9Hrll_ok : hull9Hrll.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrlll_ok, hull9Hrllr_ok⟩
theorem hull9Hrlrl_ok : hull9Hrlrl.valid 9 g9H = true := by decide +kernel
theorem hull9Hrlrr_ok : hull9Hrlrr.valid 9 g9H = true := by decide +kernel
theorem hull9Hrlr_ok : hull9Hrlr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrlrl_ok, hull9Hrlrr_ok⟩
theorem hull9Hrl_ok : hull9Hrl.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrll_ok, hull9Hrlr_ok⟩
theorem hull9Hrrll_ok : hull9Hrrll.valid 9 g9H = true := by decide +kernel
theorem hull9Hrrlr_ok : hull9Hrrlr.valid 9 g9H = true := by decide +kernel
theorem hull9Hrrl_ok : hull9Hrrl.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrrll_ok, hull9Hrrlr_ok⟩
theorem hull9Hrrrl_ok : hull9Hrrrl.valid 9 g9H = true := by decide +kernel
theorem hull9Hrrrr_ok : hull9Hrrrr.valid 9 g9H = true := by decide +kernel
theorem hull9Hrrr_ok : hull9Hrrr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrrrl_ok, hull9Hrrrr_ok⟩
theorem hull9Hrr_ok : hull9Hrr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrrl_ok, hull9Hrrr_ok⟩
theorem hull9Hr_ok : hull9Hr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrl_ok, hull9Hrr_ok⟩
theorem hull9H_ok : hull9H.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hl_ok, hull9Hr_ok⟩

theorem start5Ha : segment (cdf 5 g5H) start5H 40 1 = true := by decide +kernel
theorem start5Hb : segment (cdf 5 g5H) start5H 40 41 = true := by decide +kernel
theorem start5Hc : segment (cdf 5 g5H) start5H 40 81 = true := by decide +kernel
theorem start5Hd : segment (cdf 5 g5H) start5H 35 121 = true := by decide +kernel
theorem start7H_ok : segment (cdf 7 g7H) start7H 1 1 = true := by decide +kernel
theorem start8H_ok : segment (cdf 8 g8H) start8H 1 1 = true := by decide +kernel
theorem start9H_ok : segment (cdf 9 g9H) start9H 1 1 = true := by decide +kernel

def face9 := curve 9 1 start9H hull9H

def later (f : ℕ → ℕ) (j : ℕ) := f (j+1)
theorem mono9a : segment face9 (later face9) 3000 1 = true := by decide +kernel
theorem mono9b : segment face9 (later face9) 3000 3001 = true := by decide +kernel
theorem mono9c : segment face9 (later face9) 2734 6001 = true := by decide +kernel

theorem major9 : Major 8735 out9H face9 := by
  refine major_row (by decide) ?_
  intro j hj hu
  by_cases a : j < 3001
  · exact segment_ok mono9a j hj a
  by_cases b : j < 6001
  · exact segment_ok mono9b j (by omega) b
  · exact segment_ok mono9c j (by omega) hu
theorem rootHT0 : sparseTest rate (2*8735) face9 face9 rootStep
    (tilt (params 0)) 1146 (params 0).R0 = true := by decide +kernel

theorem upper0 {z : ℝ} (hz : 1 ≤ z) (lo : (18446798701602677371 : ℕ) ≤ z * S)
    (hu : z * S ≤ rate) :
    Bounds 5 147 385 z first5 first5 out5H ∧
    Bounds 7 385 833 z out5H out5H out7H ∧
    Bounds 8 833 2222 z out7H out7H out8H ∧
    Bounds 9 2222 8735 z out8H out8H out9H ∧
    RootPay (params 0) z out9H out9H := by
  have t : Tb first5 := (row_ok _ _).1
  have l : 147 < first5.length := by rw [first5, (row_ok _ _).2.1]; decide
  have p : Bounds 5 147 385 z first5 first5 out5H := by
    refine curve_ok hz hu t t (by decide) l l hull5H_ok ?_
    intro i hi he
    by_cases a : i < 41
    · exact segment_ok start5Ha i hi a
    by_cases b : i < 81
    · exact segment_ok start5Hb i (by omega) b
    by_cases c : i < 121
    · exact segment_ok start5Hc i (by omega) c
    · exact segment_ok start5Hd i (by omega) (by omega)
  have q : Bounds 7 385 833 z out5H out5H out7H :=
    curve_ok hz hu p.1 p.1 (by decide) p.2.1 p.2.1 hull7H_ok
      (fun i a b => segment_ok start7H_ok i a (by omega))
  have r : Bounds 8 833 2222 z out7H out7H out8H :=
    curve_ok hz hu q.1 q.1 (by decide) q.2.1 q.2.1 hull8H_ok
      (fun i a b => segment_ok start8H_ok i a (by omega))
  have u : Bounds 9 2222 8735 z out8H out8H out9H :=
    curve_ok hz hu r.1 r.1 (by decide) r.2.1 r.2.1 hull9H_ok
      (fun i a b => segment_ok start9H_ok i a (by omega))
  exact ⟨p,q,r,u,sparse_pay (params_ok 0 (by decide)).1 hz lo hu major9 major9
    (by decide) (by decide) u.1.1 u.1.1 u.2.1 u.2.1 rootHT0⟩
end

/-! HT 2. At width three use the dense pair rows up to 80. The
six-bit join above the five-bit one uses the fractional bound. -/
section
set_option maxRecDepth 150000
set_option maxHeartbeats 2000000

def pairT := zeroRow rate 8 62 t0 t0
def fourT := tailRow rate 4 62 59 pairT pairT

def g3T := grid Nat.mul rate 59 fourT fourT
def start3T (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 12687467464839026290216474 + x*(0 + x*(23533297568426897511594308 + x*(0 + x*(2857579913750540595642056 + x*(173819606010260734841671 + x*(26171707488094675371466 + x*(253317003419950670206 + x*(10842749671023078339 + x*(0 + x*(253628099120657))))))))))
  let v := 0 + x*(24303995945098708405410971 + x*(0 + x*(1101735197909437283357867 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(40053291077902295)))))))))
  S + 5007577581543 + (a - v) / d
def hull3T : Hull :=
  (.ray 18453904507164942414 3633080812591 25563526289397)
def out3T := row (curve 3 80 start3T hull3T) 118

theorem hull3T_ok : hull3T.valid 3 g3T = true := by decide +kernel

def g5T := grid Nat.mul rate 118 out3T out3T
def start5T (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 33938945470204564472377605 + x*(0 + x*(74718154135518143239696840 + x*(0 + x*(8858538779885399320818538 + x*(407202841613643952785662 + x*(67706577353049557678952 + x*(681094159426001319973 + x*(20379041126786248469 + x*(0 + x*(198387518212984))))))))))
  let v := 0 + x*(67904135902038394900427383 + x*(0 + x*(5172331427544872314690308 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(24719929921044295)))))))))
  S + 21012531277869 + (a - v) / d
def hull5T : Hull :=
  (.ray 18465834885522826087 1364565950494 44082729411807)
def out5T := row (curve 5 155 start5T hull5T) 204

theorem hull5T_ok : hull5T.valid 5 g5T = true := by decide +kernel

def g6T := grid Nat.mul rate 204 out5T out5T
def start6T (_ : ℕ) := 18474625241158538477
def hull6Tl : Hull :=
  (.fork 7 (.fork 3 (.ray 18475815700668313792 20447557058143 484476257887882)
    (.ray 18477289638798531831 12293366863933 542818706643784))
    (.fork 14 (.ray 18479969944028549877 6840286573795 159163191919474)
    (.fork 26 (.ray 18482108277633403978 4443545885135 131235102522743)
    (.ray 18484449695494588650 3017170654601 138458100249237))))
def hull6Tr : Hull :=
  (.fork 118 (.fork 75 (.ray 18487146726535789693 2094486173512 67918080322853)
    (.ray 18489865309695243365 1519742308537 83454437938695))
    (.fork 183 (.ray 18492851160840056035 1127378705034 45774515691165)
    (.fork 280 (.ray 18495929474063298592 864531507412 36249286823026)
    (.ray 18498846188128576267 700664906372 31911979080566))))
def hull6T := Hull.fork 45 hull6Tl hull6Tr
def out6T := row (curve 6 1 start6T hull6T) 389

theorem hull6Tl_ok : hull6Tl.valid 6 g6T = true := by decide +kernel
theorem hull6Tr_ok : hull6Tr.valid 6 g6T = true := by decide +kernel
theorem hull6T_ok : hull6T.valid 6 g6T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull6Tl_ok, hull6Tr_ok⟩

def g7T := grid Nat.mul rate 389 out6T out6T
def start7T (_ : ℕ) := 18523382325800208331
def hull7Tl : Hull :=
  (.fork 9 (.fork 4 (.ray 18526207337678774050 16911178514645 727552402145871)
    (.ray 18530069584923818178 9102615608332 661919540272884))
    (.fork 17 (.ray 18534468172602389318 5472624078094 309357927617734)
    (.fork 35 (.ray 18539226300638500913 3290220700160 174465072327442)
    (.ray 18544156339117229627 2185183031561 135906731189740))))
def hull7Tr : Hull :=
  (.fork 257 (.fork 100 (.ray 18548781435310361799 1533801473206 81617862524102)
    (.fork 160 (.ray 18555325261066588769 1018666301890 89982637561683)
    (.ray 18560169241143338722 781165290412 53925868792392)))
    (.fork 398 (.ray 18567780634890732219 548307604419 56050136954303)
    (.fork 601 (.ray 18573291570329264805 439491116513 43973867587757)
    (.ray 18582020456069605852 326024302295 29780649305205))))
def hull7T := Hull.fork 55 hull7Tl hull7Tr
def out7T := row (curve 7 1 start7T hull7T) 844

theorem hull7Tl_ok : hull7Tl.valid 7 g7T = true := by decide +kernel
theorem hull7Tr_ok : hull7Tr.valid 7 g7T = true := by decide +kernel
theorem hull7T_ok : hull7T.valid 7 g7T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull7Tl_ok, hull7Tr_ok⟩

def g8T := grid Nat.mul rate 844 out7T out7T
def start8T (_ : ℕ) := 18644441911299865041
def hull8Tll : Hull :=
  (.fork 5 (.ray 18650548927625120459 15271557706167 977778845053235)
    (.fork 11 (.ray 18659373770172983327 7198320280782 1138781448918991)
    (.ray 18668982738378085866 3961237779709 337693245189860)))
def hull8Tlr : Hull :=
  (.fork 79 (.fork 40 (.ray 18676014214830385894 2719598711370 203678246430437)
    (.ray 18688004425584124901 1530072429994 260478197971027))
    (.fork 121 (.ray 18697529069478851265 1062159193484 149085367259276)
    (.ray 18706755993243934629 762216525474 103904218562918)))
def hull8Tl := Hull.fork 22 hull8Tll hull8Tlr
def hull8Trl : Hull :=
  (.fork 288 (.ray 18717487149860048594 565429201133 89781923358626)
    (.fork 482 (.ray 18729252157178698510 405757897435 57081230922578)
    (.ray 18740032515515905928 318115914731 59974321400803)))
def hull8Trr : Hull :=
  (.fork 1467 (.fork 1051 (.ray 18753256319460837358 241264090350 47137895969808)
    (.ray 18765541006879284271 195533973980 34326776514429))
    (.fork 2159 (.ray 18784424309575627521 145051458486 27919229796347)
    (.ray 18798151058240172663 120187432348 26383006563530)))
def hull8Tr := Hull.fork 674 hull8Trl hull8Trr
def hull8T := Hull.fork 214 hull8Tl hull8Tr
def out8T := row (curve 8 1 start8T hull8T) 2275

theorem hull8Tll_ok : hull8Tll.valid 8 g8T = true := by decide +kernel
theorem hull8Tlr_ok : hull8Tlr.valid 8 g8T = true := by decide +kernel
theorem hull8Tl_ok : hull8Tl.valid 8 g8T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Tll_ok, hull8Tlr_ok⟩
theorem hull8Trl_ok : hull8Trl.valid 8 g8T = true := by decide +kernel
theorem hull8Trr_ok : hull8Trr.valid 8 g8T = true := by decide +kernel
theorem hull8Tr_ok : hull8Tr.valid 8 g8T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Trl_ok, hull8Trr_ok⟩
theorem hull8T_ok : hull8T.valid 8 g8T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Tl_ok, hull8Tr_ok⟩

def g9T := grid Nat.mul rate 2275 out8T out8T
def start9T (_ : ℕ) := 18937959245020685830
def hull9Tlll : Hull :=
  (.fork 3 (.ray 18948645562762256018 17175196436473 1381181408610308)
    (.ray 18960747432165482396 8461831540952 1411011480556829))
def hull9Tllrl : Hull :=
  (.ray 18973635449608779978 5259021106127 1053383183509231)
def hull9Tllrr : Hull :=
  (.fork 26 (.ray 18988309512193241156 3232523896200 539857398563784)
    (.ray 19006128357370485807 1900919565374 231206685559469))
def hull9Tllr := Hull.fork 14 hull9Tllrl hull9Tllrr
def hull9Tll := Hull.fork 8 hull9Tlll hull9Tllr
def hull9Tlrl : Hull :=
  (.fork 84 (.ray 19018104603692829293 1394632897605 301431657797402)
    (.ray 19039726139033973276 886151263250 346754121464662))
def hull9Tlrrl : Hull :=
  (.ray 19056642616959891018 642984223795 168424580378976)
def hull9Tlrrr : Hull :=
  (.fork 309 (.ray 19073682134507596846 461412191319 105625199402257)
    (.ray 19089399550970934093 361749117484 116782595405927))
def hull9Tlrr := Hull.fork 183 hull9Tlrrl hull9Tlrrr
def hull9Tlr := Hull.fork 135 hull9Tlrl hull9Tlrr
def hull9Tl := Hull.fork 47 hull9Tll hull9Tlr
def hull9Trll : Hull :=
  (.fork 715 (.ray 19114324417820355036 256739398751 62447947284199)
    (.ray 19132118734771878028 208076033372 59209014570362))
def hull9Trlrl : Hull :=
  (.ray 19157089191149399606 156072232139 42581882279612)
def hull9Trlrr : Hull :=
  (.fork 2026 (.ray 19176245756527874707 129319077777 55009415016423)
    (.ray 19205228965304188773 101386706160 33426004437321))
def hull9Trlr := Hull.fork 1400 hull9Trlrl hull9Trlrr
def hull9Trl := Hull.fork 938 hull9Trll hull9Trlr
def hull9Trrl : Hull :=
  (.fork 3687 (.ray 19226252404112216038 85886595511 31099110546138)
    (.ray 19251037853659042736 72756158749 31778056129560))
def hull9Trrrl : Hull :=
  (.ray 19282065797207017674 58965678776 22473504512037)
def hull9Trrrr : Hull :=
  (.fork 7909 (.ray 19306213017658354528 51068263785 21421619009075)
    (.ray 19331917517992698396 44720493987 21021051878041))
def hull9Trrr := Hull.fork 5972 hull9Trrrl hull9Trrrr
def hull9Trr := Hull.fork 4394 hull9Trrl hull9Trrr
def hull9Tr := Hull.fork 2649 hull9Trl hull9Trr
def hull9T := Hull.fork 463 hull9Tl hull9Tr
def out9T := row (curve 9 1 start9T hull9T) 9148

theorem hull9Tlll_ok : hull9Tlll.valid 9 g9T = true := by decide +kernel
theorem hull9Tllrl_ok : hull9Tllrl.valid 9 g9T = true := by decide +kernel
theorem hull9Tllrr_ok : hull9Tllrr.valid 9 g9T = true := by decide +kernel
theorem hull9Tllr_ok : hull9Tllr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tllrl_ok, hull9Tllrr_ok⟩
theorem hull9Tll_ok : hull9Tll.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tlll_ok, hull9Tllr_ok⟩
theorem hull9Tlrl_ok : hull9Tlrl.valid 9 g9T = true := by decide +kernel
theorem hull9Tlrrl_ok : hull9Tlrrl.valid 9 g9T = true := by decide +kernel
theorem hull9Tlrrr_ok : hull9Tlrrr.valid 9 g9T = true := by decide +kernel
theorem hull9Tlrr_ok : hull9Tlrr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tlrrl_ok, hull9Tlrrr_ok⟩
theorem hull9Tlr_ok : hull9Tlr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tlrl_ok, hull9Tlrr_ok⟩
theorem hull9Tl_ok : hull9Tl.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tll_ok, hull9Tlr_ok⟩
theorem hull9Trll_ok : hull9Trll.valid 9 g9T = true := by decide +kernel
theorem hull9Trlrl_ok : hull9Trlrl.valid 9 g9T = true := by decide +kernel
theorem hull9Trlrr_ok : hull9Trlrr.valid 9 g9T = true := by decide +kernel
theorem hull9Trlr_ok : hull9Trlr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trlrl_ok, hull9Trlrr_ok⟩
theorem hull9Trl_ok : hull9Trl.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trll_ok, hull9Trlr_ok⟩
theorem hull9Trrl_ok : hull9Trrl.valid 9 g9T = true := by decide +kernel
theorem hull9Trrrl_ok : hull9Trrrl.valid 9 g9T = true := by decide +kernel
theorem hull9Trrrr_ok : hull9Trrrr.valid 9 g9T = true := by decide +kernel
theorem hull9Trrr_ok : hull9Trrr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trrrl_ok, hull9Trrrr_ok⟩
theorem hull9Trr_ok : hull9Trr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trrl_ok, hull9Trrr_ok⟩
theorem hull9Tr_ok : hull9Tr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trl_ok, hull9Trr_ok⟩
theorem hull9T_ok : hull9T.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tl_ok, hull9Tr_ok⟩

theorem start3Ta : segment (cdf 3 g3T) start3T 40 1 = true := by decide +kernel
theorem start3Tb : segment (cdf 3 g3T) start3T 40 41 = true := by decide +kernel
theorem start5Ta : segment (cdf 5 g5T) start5T 40 1 = true := by decide +kernel
theorem start5Tb : segment (cdf 5 g5T) start5T 40 41 = true := by decide +kernel
theorem start5Tc : segment (cdf 5 g5T) start5T 40 81 = true := by decide +kernel
theorem start5Td : segment (cdf 5 g5T) start5T 35 121 = true := by decide +kernel
theorem start6T_ok : segment (cdf 6 g6T) start6T 1 1 = true := by decide +kernel
theorem start7T_ok : segment (cdf 7 g7T) start7T 1 1 = true := by decide +kernel
theorem start8T_ok : segment (cdf 8 g8T) start8T 1 1 = true := by decide +kernel
theorem start9T_ok : segment (cdf 9 g9T) start9T 1 1 = true := by decide +kernel

def faceT := curve 9 1 start9T hull9T
def stepT (s : ℕ) := 9 + s/200

theorem monoTa : segment faceT (later faceT) 3100 1 = true := by decide +kernel
theorem monoTb : segment faceT (later faceT) 3100 3101 = true := by decide +kernel
theorem monoTc : segment faceT (later faceT) 2947 6201 = true := by decide +kernel

theorem majorT : Major 9148 out9T faceT := by
  refine major_row (by decide) ?_
  intro j hj hu
  by_cases a : j < 3101
  · exact segment_ok monoTa j hj a
  by_cases b : j < 6201
  · exact segment_ok monoTb j (by omega) b
  · exact segment_ok monoTc j (by omega) hu

theorem rootHT2 : sparseTest rate (2*9148) faceT faceT stepT
    (tilt (params 2)) 454 (params 2).R0 = true := by decide +kernel

def half2 := double 9 9148 (double 8 2275 (double 7 844 (double 6 389
  (double 5 204 (double 3 118 (double 4 59 (double 0 62 (.tip 8))))))))

theorem shape2 : tr 2 = .join 6 (mT 2) half2 half2 := by rfl


theorem half2_bd {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (lo : (18446798701602677371 : ℕ) ≤ z * S) (hu : z * S ≤ rate)
    (bal : BalAt π res half2) :
    Tb out9T ∧ Bd π res z half2 out9T ∧ RootPay (params 2) z out9T out9T := by
  have b8 := bal.2.1
  have b7 := b8.2.1
  have b6 := b7.2.1
  have b5 := b6.2.1
  have b3 := b5.2.1
  have b4 := b3.2.1
  have b0 := b4.2.1
  have tip : Bd π res z (.tip 8) t0 := by
    intro j hj
    rw [ShrincsGolfCandidate.Match.Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have len : 8 < t0.length := by rw [t0,List.length_replicate]; decide
  have a : Bounds 0 8 62 z t0 t0 pairT :=
    zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have d : Bounds 4 62 59 z pairT pairT fourT :=
    tail_ok hz hu a.1 a.1 (by decide) a.2.1 a.2.1
  have e : Bounds 3 59 118 z fourT fourT out3T := by
    refine curve_ok hz hu d.1 d.1 (by decide) d.2.1 d.2.1 hull3T_ok ?_
    intro i hi he
    by_cases small : i < 41
    · exact segment_ok start3Ta i hi small
    · exact segment_ok start3Tb i (by omega) (by omega)
  have f : Bounds 5 118 204 z out3T out3T out5T := by
    refine curve_ok hz hu e.1 e.1 (by decide) e.2.1 e.2.1 hull5T_ok ?_
    intro i hi he
    by_cases small : i < 41
    · exact segment_ok start5Ta i hi small
    by_cases med : i < 81
    · exact segment_ok start5Tb i (by omega) med
    by_cases big : i < 121
    · exact segment_ok start5Tc i (by omega) big
    · exact segment_ok start5Td i (by omega) (by omega)
  have p : Bounds 6 204 389 z out5T out5T out6T :=
    curve_ok hz hu f.1 f.1 (by decide) f.2.1 f.2.1 hull6T_ok
      (fun i a b => segment_ok start6T_ok i a (by omega))
  have q : Bounds 7 389 844 z out6T out6T out7T :=
    curve_ok hz hu p.1 p.1 (by decide) p.2.1 p.2.1 hull7T_ok
      (fun i a b => segment_ok start7T_ok i a (by omega))
  have r : Bounds 8 844 2275 z out7T out7T out8T :=
    curve_ok hz hu q.1 q.1 (by decide) q.2.1 q.2.1 hull8T_ok
      (fun i a b => segment_ok start8T_ok i a (by omega))
  have u : Bounds 9 2275 9148 z out8T out8T out9T :=
    curve_ok hz hu r.1 r.1 (by decide) r.2.1 r.2.1 hull9T_ok
      (fun i a b => segment_ok start9T_ok i a (by omega))
  have pa := a.join hz t0_tb t0_tb len len rfl rfl b0 tip tip
  have pd := d.join hz a.1 a.1 a.2.1 a.2.1 rfl rfl b4 pa pa
  have pe := e.join hz d.1 d.1 d.2.1 d.2.1 rfl rfl b3 pd pd
  have pf := f.join hz e.1 e.1 e.2.1 e.2.1 rfl rfl b5 pe pe
  have pp := p.join hz f.1 f.1 f.2.1 f.2.1 rfl rfl b6 pf pf
  have pq := q.join hz p.1 p.1 p.2.1 p.2.1 rfl rfl b7 pp pp
  have pr := r.join hz q.1 q.1 q.2.1 q.2.1 rfl rfl b8 pq pq
  exact ⟨u.1,u.join hz r.1 r.1 r.2.1 r.2.1 rfl rfl bal pr pr,
    sparse_pay (params_ok 2 (by decide)).1 hz lo hu majorT majorT
      (by decide) (by decide) u.1.1 u.1.1 u.2.1 u.2.1 rootHT2⟩
end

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

/-! Top tree at the signing rate. -/

def signTop0 := t0

def signTop1 := zeroRow 18446798701602677395 5 12 signTop0 signTop0

def signTop2 := zeroRow 18446798701602677395 12 114 signTop1 signTop1

def signTop3g := grid Nat.mul 18446798701602677395 114 signTop2 signTop2

def signTop3f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 49081392666625045259525842 + x*(0 + x*(127986611723472991581543226 + x*(0 + x*(21068171263181356138872027 + x*(0 + x*(449702048518359273491105 + x*(0 + x*(1377627412907492755655 + x*(0 + x*(301867728689791594))))))))))
  let v := 0 + x*(124810084001183293298149743 + x*(0 + x*(62757096392598474155086128 + x*(0 + x*(3582734894269646224096935 + x*(0 + x*(31461494456792104206485 + x*(0 + x*(31809869024772491169)))))))))
  S + 418678036396 + (a - v) / d

def signTop3f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 24104526672083427918118550872347 + x*(6346283387997372110201552771867 + x*(374609115378199002185292927123 + x*(91517017891871479954728569101 + x*(0 + x*(515654262941180260506519879 + x*(0 + x*(497248485535781872590391 + x*(0 + x*(51350680081745678622)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(6058680095249875644476660665 + x*(0 + x*(19931538632088304487297491 + x*(0 + x*(6985839061822863771992 + x*(0 + x*(145043938184567111))))))))))
  S + 1672080940428 + (a - v) / d

def signTop3f (x : ℕ) := cond (Nat.ble x 20) (signTop3f0 (x-0)) (signTop3f1 (x-20))

def signTop3hl : Hull :=
  (.fork 85 (.ray 18450757113723059269 2008143182770 26713664822916)
    (.fork 91 (.ray 18450843695288802564 1942600740875 28313431222161)
    (.ray 18450931976964407884 1879197494894 31120189791119)))
theorem signTop3hl_ok : signTop3hl.valid 4 signTop3g = true := by decide +kernel

def signTop3hr : Hull :=
  (.fork 110 (.fork 104 (.ray 18451061027807957807 1797867125166 28063343755539)
    (.ray 18451158361372594165 1739187742841 28088516717787))
    (.fork 115 (.ray 18451287544582961461 1663916898485 30925696422381)
    (.ray 18451645729624217768 1473298816429 22140714648893)))
theorem signTop3hr_ok : signTop3hr.valid 4 signTop3g = true := by decide +kernel

def signTop3h := Hull.fork 97 signTop3hl signTop3hr
theorem signTop3h_ok : signTop3h.valid 4 signTop3g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop3hl_ok, signTop3hr_ok⟩

def signTop3face := curve 4 80 signTop3f signTop3h

def signTop3 := row signTop3face 120
theorem signTop3cdf1 : segment (cdf 4 signTop3g) signTop3f 32 1 = true := by decide +kernel
theorem signTop3cdf33 : segment (cdf 4 signTop3g) signTop3f 32 33 = true := by decide +kernel
theorem signTop3cdf65 : segment (cdf 4 signTop3g) signTop3f 16 65 = true := by decide +kernel

def signTop4g := grid Nat.mul 18446798701602677395 120 signTop3 signTop3

def signTop4f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 73320657976689389910795738 + x*(0 + x*(185711434348559540184326655 + x*(0 + x*(28993961220273223914255095 + x*(0 + x*(594114189687522874719998 + x*(0 + x*(1941071796608142022763 + x*(0 + x*(532090863153814601))))))))))
  let v := 0 + x*(179946354560038612047101646 + x*(0 + x*(80180761338279482789071831 + x*(0 + x*(4381737924507863888360778 + x*(0 + x*(41484909053768385210277 + x*(0 + x*(49167824811102456407)))))))))
  S + 900826503512 + (a - v) / d

def signTop4f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 59019369091540103675325807907025 + x*(14054180201553293149232900458849 + x*(1392972231388404172729908128466 + x*(74626864951449325074891334485 + x*(2546736677709794477860335762 + x*(28930072986536541069285286 + x*(1896026795817907578097070 + x*(0 + x*(879722117119101843951 + x*(0 + x*(32319251809336845))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(42001794281789386634834 + x*(0 + x*(8251810562088384044)))))))))
  S + 36504194917 + (a - v) / d

def signTop4f (x : ℕ) := cond (Nat.ble x 20) (signTop4f0 (x-0)) (signTop4f1 (x-20))

def signTop4hll : Hull :=
  (.fork 84 (.ray 18457045738018292255 2721457236646 36529652747687)
    (.fork 89 (.ray 18457170529553168668 2632633414554 30221178270646)
    (.ray 18457332994327331540 2518694858577 29046136344431)))
theorem signTop4hll_ok : signTop4hll.valid 4 signTop4g = true := by decide +kernel

def signTop4hlr : Hull :=
  (.fork 100 (.ray 18457456757972522021 2436488862095 28931905523300)
    (.fork 105 (.ray 18457581855496075186 2356965932136 29944092633477)
    (.ray 18457710218277401949 2280038497887 30306813692529)))
theorem signTop4hlr_ok : signTop4hlr.valid 4 signTop4g = true := by decide +kernel

def signTop4hl := Hull.fork 95 signTop4hll signTop4hlr
theorem signTop4hl_ok : signTop4hl.valid 4 signTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop4hll_ok, signTop4hlr_ok⟩

def signTop4hrl : Hull :=
  (.fork 117 (.ray 18457839544030103046 2205621846700 32386895554857)
    (.fork 124 (.ray 18457970823905876418 2133634030807 35508460414689)
    (.ray 18458108577168659068 2063995777076 35078594916946)))
theorem signTop4hrl_ok : signTop4hrl.valid 4 signTop4g = true := by decide +kernel

def signTop4hrr : Hull :=
  (.fork 145 (.fork 137 (.ray 18458252554735194216 1996630399722 30896082726934)
    (.ray 18458399445310358050 1931463715851 26482205274645))
    (.fork 153 (.ray 18458546537534997607 1868423963778 24962914426382)
    (.ray 18458695462975798491 1807441724000 25067203392769)))
theorem signTop4hrr_ok : signTop4hrr.valid 4 signTop4g = true := by decide +kernel

def signTop4hr := Hull.fork 130 signTop4hrl signTop4hrr
theorem signTop4hr_ok : signTop4hr.valid 4 signTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop4hrl_ok, signTop4hrr_ok⟩

def signTop4h := Hull.fork 111 signTop4hl signTop4hr
theorem signTop4h_ok : signTop4h.valid 4 signTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop4hl_ok, signTop4hr_ok⟩

def signTop4face := curve 4 80 signTop4f signTop4h

def signTop4 := row signTop4face 158
theorem signTop4cdf1 : segment (cdf 4 signTop4g) signTop4f 32 1 = true := by decide +kernel
theorem signTop4cdf33 : segment (cdf 4 signTop4g) signTop4f 32 33 = true := by decide +kernel
theorem signTop4cdf65 : segment (cdf 4 signTop4g) signTop4f 16 65 = true := by decide +kernel

def signTop5g := grid Nat.mul 18446798701602677395 158 signTop4 signTop4

def signTop5f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 49194352936248118372226651 + x*(0 + x*(145825659874721973079147376 + x*(0 + x*(24671969985227944612566469 + x*(0 + x*(431065811790657872273455 + x*(0 + x*(1225607625231953640040 + x*(0 + x*(327419191834701694))))))))))
  let v := 0 + x*(112524492900739692519062199 + x*(0 + x*(35765686020046697215069988 + x*(0 + x*(2015011104208346744537751 + x*(0 + x*(25058973050823545503815 + x*(0 + x*(30441650448022510830)))))))))
  S + 442383013394 + (a - v) / d

def signTop5f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 142599341443271085258742890868885 + x*(33403974221174514382411507810148 + x*(3250116154595996606980060440874 + x*(170665990361560076829046388572 + x*(5437885019370051289764788981 + x*(99845880486842913137217558 + x*(1395231115757667440003559 + x*(5152471864055316041482 + x*(77735939864231792486 + x*(0 + x*(924774307423629))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(255835183193590907)))))))))
  S + 78063499618 + (a - v) / d

def signTop5f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 201022922750694401169578229461990 + x*(45684881235550034476743718960879 + x*(4298173562042847347814150736937 + x*(216186794014143295715962437404 + x*(6902214649380761750159730413 + x*(93532609534226094976724700 + x*(2722892729090724448086038 + x*(0 + x*(0 + x*(21884210961377818110)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(11468616848076163815205 + x*(416816954545464661983 + x*(0 + x*(213831771512793413))))))))))
  S + 354153719054 + (a - v) / d

def signTop5f (x : ℕ) := cond (Nat.ble x 20) (signTop5f0 (x-0)) (cond (Nat.ble x 120) (signTop5f1 (x-20)) (signTop5f2 (x-120)))

def signTop5h : Hull :=
  (.fork 192 (.fork 175 (.ray 18473549490718639268 1513687480666 36691976956895)
    (.ray 18473732027706636128 1480569512277 38672242260809))
    (.fork 204 (.ray 18473927790448336141 1448176131918 40084171414510)
    (.ray 18474630618724069207 1340279659242 40490788896484)))
theorem signTop5h_ok : signTop5h.valid 5 signTop5g = true := by decide +kernel

def signTop5face := curve 5 160 signTop5f signTop5h

def signTop5 := row signTop5face 208
theorem signTop5cdf1 : segment (cdf 5 signTop5g) signTop5f 32 1 = true := by decide +kernel
theorem signTop5cdf33 : segment (cdf 5 signTop5g) signTop5f 32 33 = true := by decide +kernel
theorem signTop5cdf65 : segment (cdf 5 signTop5g) signTop5f 32 65 = true := by decide +kernel
theorem signTop5cdf97 : segment (cdf 5 signTop5g) signTop5f 32 97 = true := by decide +kernel
theorem signTop5cdf129 : segment (cdf 5 signTop5g) signTop5f 32 129 = true := by decide +kernel

def signTop6g := grid Nat.mul 18446798701602677395 208 signTop5 signTop5

def signTop6f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 85575140915365220931658657 + x*(0 + x*(277733074447930662645113833 + x*(0 + x*(47819699603841063581006985 + x*(0 + x*(775343073568461675768423 + x*(0 + x*(2122629032190191265507 + x*(0 + x*(567372175882472869))))))))))
  let v := 0 + x*(184545147676251765171365064 + x*(0 + x*(44865795211491008949528339 + x*(0 + x*(2849946806372366449242876 + x*(0 + x*(42772889158683157438680 + x*(0 + x*(52700140536425494425)))))))))
  S + 765352108298 + (a - v) / d

def signTop6f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 314738625314832698496824913851033 + x*(72764422869601770955014085611918 + x*(6967332471972146126647110140225 + x*(359959530861682059336086145835 + x*(11158886802714145255286831915 + x*(204639526285103687000077923 + x*(2585654259366142856120293 + x*(12524401718234217055139 + x*(111235206122361929272 + x*(0 + x*(1092419498879595))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(271895728506315054)))))))))
  S + 94444790838 + (a - v) / d

def signTop6f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 394540327106015184690773768425650 + x*(89453153822135293079226784569350 + x*(8378694145925112383547067803832 + x*(422632232147053051232961193081 + x*(12750866936593209603763041760 + x*(237663473701512645262596689 + x*(1540276926915401973381949 + x*(104348064414429642440940 + x*(0 + x*(64619399769480075062)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(3273289377872983087703 + x*(0 + x*(478840236582476965))))))))))
  S + 470805585353 + (a - v) / d

def signTop6f (x : ℕ) := cond (Nat.ble x 20) (signTop6f0 (x-0)) (cond (Nat.ble x 120) (signTop6f1 (x-20)) (signTop6f2 (x-120)))

def signTop6hlll : Hull :=
  (.fork 169 (.ray 18503625226930955407 1849770837411 43808332197417)
    (.fork 180 (.ray 18504056983086331140 1769714033096 43074144054690)
    (.ray 18504493789183154657 1693122031980 45829987790857)))
theorem signTop6hlll_ok : signTop6hlll.valid 5 signTop6g = true := by decide +kernel

def signTop6hllr : Hull :=
  (.fork 201 (.ray 18504826440663618519 1637861354677 48747239561398)
    (.fork 211 (.ray 18505164019223679775 1584404293651 51859034737670)
    (.ray 18505628269026828434 1515832370076 49889766518733)))
theorem signTop6hllr_ok : signTop6hllr.valid 5 signTop6g = true := by decide +kernel

def signTop6hll := Hull.fork 191 signTop6hlll signTop6hllr
theorem signTop6hll_ok : signTop6hll.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hlll_ok, signTop6hllr_ok⟩

def signTop6hlrl : Hull :=
  (.fork 235 (.ray 18505989966317259865 1466358131441 40166130238453)
    (.fork 246 (.ray 18506350333887307184 1418498649383 36498563187865)
    (.ray 18506713986852134999 1372201220941 34565951916376)))
theorem signTop6hlrl_ok : signTop6hlrl.valid 5 signTop6g = true := by decide +kernel

def signTop6hlrr : Hull :=
  (.fork 271 (.ray 18507080670633888054 1327414863294 34876116646857)
    (.fork 284 (.ray 18507454823290576507 1284090257611 33311332123402)
    (.ray 18507831504524587516 1242179694749 35051793369321)))
theorem signTop6hlrr_ok : signTop6hlrr.valid 5 signTop6g = true := by decide +kernel

def signTop6hlr := Hull.fork 258 signTop6hlrl signTop6hlrr
theorem signTop6hlr_ok : signTop6hlr.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hlrl_ok, signTop6hlrr_ok⟩

def signTop6hl := Hull.fork 224 signTop6hll signTop6hlr
theorem signTop6hl_ok : signTop6hl.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hll_ok, signTop6hlr_ok⟩

def signTop6hrll : Hull :=
  (.fork 313 (.ray 18508213763163664586 1201637022711 37205990601384)
    (.fork 329 (.ray 18508601420862490049 1162417595821 40323311148152)
    (.ray 18509000360076794471 1124478225569 38585413093167)))
theorem signTop6hrll_ok : signTop6hrll.valid 5 signTop6g = true := by decide +kernel

def signTop6hrlr : Hull :=
  (.fork 362 (.ray 18509406989672503609 1087777133040 35066513193752)
    (.fork 380 (.ray 18509820015318136059 1052273902918 31233508349697)
    (.ray 18510238158026792605 1017929438972 28881838902015)))
theorem signTop6hrlr_ok : signTop6hrlr.valid 5 signTop6g = true := by decide +kernel

def signTop6hrl := Hull.fork 345 signTop6hrll signTop6hrlr
theorem signTop6hrl_ok : signTop6hrl.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hrll_ok, signTop6hrlr_ok⟩

def signTop6hrrl : Hull :=
  (.fork 420 (.ray 18510662113913913462 984705921008 27855011674474)
    (.fork 443 (.ray 18511091009754356296 952566763221 29729327859029)
    (.ray 18511528333739206917 921476573903 31910545225918)))
theorem signTop6hrrl_ok : signTop6hrrl.valid 5 signTop6g = true := by decide +kernel

def signTop6hrrr : Hull :=
  (.fork 494 (.ray 18511976673766122198 891401116475 32730370020876)
    (.fork 522 (.ray 18512441290181469610 862307271782 26934935709110)
    (.ray 18512913794888447664 834163001622 24200441048673)))
theorem signTop6hrrr_ok : signTop6hrrr.valid 5 signTop6g = true := by decide +kernel

def signTop6hrr := Hull.fork 468 signTop6hrrl signTop6hrrr
theorem signTop6hrr_ok : signTop6hrr.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hrrl_ok, signTop6hrrr_ok⟩

def signTop6hr := Hull.fork 400 signTop6hrl signTop6hrr
theorem signTop6hr_ok : signTop6hr.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hrl_ok, signTop6hrr_ok⟩

def signTop6h := Hull.fork 298 signTop6hl signTop6hr
theorem signTop6h_ok : signTop6h.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hl_ok, signTop6hr_ok⟩

def signTop6face := curve 5 160 signTop6f signTop6h

def signTop6 := row signTop6face 546
theorem signTop6cdf1 : segment (cdf 5 signTop6g) signTop6f 32 1 = true := by decide +kernel
theorem signTop6cdf33 : segment (cdf 5 signTop6g) signTop6f 32 33 = true := by decide +kernel
theorem signTop6cdf65 : segment (cdf 5 signTop6g) signTop6f 32 65 = true := by decide +kernel
theorem signTop6cdf97 : segment (cdf 5 signTop6g) signTop6f 32 97 = true := by decide +kernel
theorem signTop6cdf129 : segment (cdf 5 signTop6g) signTop6f 32 129 = true := by decide +kernel

def signTop7g := grid Nat.mul 18446798701602677395 546 signTop6 signTop6

def signTop7f (_ : ℕ) := 18542381904609080033

def signTop7hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18544426492497993748 22380256095609 655228339064529)
    (.ray 18545950619744063434 15883642049577 648792040579013))
    (.fork 6 (.ray 18548258250246638844 10549038574962 691346577337208)
    (.ray 18550027396981922357 8089540968120 737540213497652)))
theorem signTop7hlll_ok : signTop7hlll.valid 7 signTop7g = true := by decide +kernel

def signTop7hllrl : Hull :=
  (.fork 13 (.ray 18552854593888391141 5869705812039 317644188627514)
    (.ray 18555142329655033639 4501189876203 199655177838908))
theorem signTop7hllrl_ok : signTop7hllrl.valid 7 signTop7g = true := by decide +kernel

def signTop7hllrr : Hull :=
  (.fork 24 (.ray 18557279923144244471 3568202202479 152604881618209)
    (.fork 32 (.ray 18559237690085692277 2924035935752 153086536355915)
    (.ray 18561347349515794754 2396160774641 171267994584372)))
theorem signTop7hllrr_ok : signTop7hllrr.valid 7 signTop7g = true := by decide +kernel

def signTop7hllr := Hull.fork 18 signTop7hllrl signTop7hllrr
theorem signTop7hllr_ok : signTop7hllr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hllrl_ok, signTop7hllrr_ok⟩

def signTop7hll := Hull.fork 9 signTop7hlll signTop7hllr
theorem signTop7hll_ok : signTop7hll.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hlll_ok, signTop7hllr_ok⟩

def signTop7hlrll : Hull :=
  (.fork 54 (.ray 18563496640580544145 1985422373574 202142268011503)
    (.ray 18565782558390211636 1663388050107 114475073385567))
theorem signTop7hlrll_ok : signTop7hlrll.valid 7 signTop7g = true := by decide +kernel

def signTop7hlrlr : Hull :=
  (.fork 85 (.ray 18568008930502470175 1409087463716 81618089252678)
    (.fork 107 (.ray 18570205834540344296 1206940980195 74673740436323)
    (.ray 18572380673758660596 1045292475704 86282356210729)))
theorem signTop7hlrlr_ok : signTop7hlrlr.valid 7 signTop7g = true := by decide +kernel

def signTop7hlrl := Hull.fork 68 signTop7hlrll signTop7hlrlr
theorem signTop7hlrl_ok : signTop7hlrl.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hlrll_ok, signTop7hlrlr_ok⟩

def signTop7hlrrl : Hull :=
  (.fork 161 (.ray 18574415144077214435 925543919098 77632153291863)
    (.ray 18575459878084112507 875746660306 44910437514123))
theorem signTop7hlrrl_ok : signTop7hlrrl.valid 7 signTop7g = true := by decide +kernel

def signTop7hlrrr : Hull :=
  (.fork 196 (.ray 18577174042577895317 801583598902 71644558846355)
    (.fork 217 (.ray 18579870199474172179 694225582137 63553734373875)
    (.ray 18581113645023337263 649648384655 47918736771651)))
theorem signTop7hlrrr_ok : signTop7hlrrr.valid 7 signTop7g = true := by decide +kernel

def signTop7hlrr := Hull.fork 184 signTop7hlrrl signTop7hlrrr
theorem signTop7hlrr_ok : signTop7hlrr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hlrrl_ok, signTop7hlrrr_ok⟩

def signTop7hlr := Hull.fork 134 signTop7hlrl signTop7hlrr
theorem signTop7hlr_ok : signTop7hlr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hlrl_ok, signTop7hlrr_ok⟩

def signTop7hl := Hull.fork 42 signTop7hll signTop7hlr
theorem signTop7hl_ok : signTop7hl.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hll_ok, signTop7hlr_ok⟩

def signTop7hrll : Hull :=
  (.fork 299 (.fork 270 (.ray 18582406873599962399 607933551492 48929447151251)
    (.ray 18583743092798003521 568897286223 53674103610392))
    (.fork 331 (.ray 18585127085200874278 532367594251 58612546169126)
    (.ray 18586571819166745366 498183524991 51161140810211)))
theorem signTop7hrll_ok : signTop7hrll.valid 7 signTop7g = true := by decide +kernel

def signTop7hrlrl : Hull :=
  (.fork 402 (.ray 18588066430955812084 466194462722 40257927632682)
    (.ray 18589604602382111076 436259462969 36198504770442))
theorem signTop7hrlrl_ok : signTop7hrlrl.valid 7 signTop7g = true := by decide +kernel

def signTop7hrlrr : Hull :=
  (.fork 491 (.ray 18591193273603338886 408246631500 35418706889739)
    (.fork 544 (.ray 18592836858654468487 382032543195 37324080156421)
    (.ray 18594251731055464387 361477955749 40314023392838)))
theorem signTop7hrlrr_ok : signTop7hrlrr.valid 7 signTop7g = true := by decide +kernel

def signTop7hrlr := Hull.fork 444 signTop7hrlrl signTop7hrlrr
theorem signTop7hrlr_ok : signTop7hrlr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrlrl_ok, signTop7hrlrr_ok⟩

def signTop7hrl := Hull.fork 365 signTop7hrll signTop7hrlr
theorem signTop7hrl_ok : signTop7hrl.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrll_ok, signTop7hrlr_ok⟩

def signTop7hrrll : Hull :=
  (.fork 656 (.ray 18596014385353528715 338266949653 37956556680398)
    (.ray 18597537578025554025 320067092807 31293898298229))
theorem signTop7hrrll_ok : signTop7hrrll.valid 7 signTop7g = true := by decide +kernel

def signTop7hrrlr : Hull :=
  (.fork 779 (.ray 18599105960190105315 302846447171 27128253078824)
    (.fork 850 (.ray 18600719193386612907 286552328012 28576129851848)
    (.ray 18602383736150601223 271134885208 32550688898961)))
theorem signTop7hrrlr_ok : signTop7hrrlr.valid 7 signTop7g = true := by decide +kernel

def signTop7hrrl := Hull.fork 714 signTop7hrrll signTop7hrrlr
theorem signTop7hrrl_ok : signTop7hrrl.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrrll_ok, signTop7hrrlr_ok⟩

def signTop7hrrrl : Hull :=
  (.fork 1010 (.ray 18604108075777057046 256546950732 32071340072850)
    (.ray 18605893643224269177 242743894351 25780170555168))
theorem signTop7hrrrl_ok : signTop7hrrrl.valid 7 signTop7g = true := by decide +kernel

def signTop7hrrrr : Hull :=
  (.fork 1244 (.ray 18607735218892331863 229683487084 22577165570725)
    (.fork 1433 (.ray 18610805616767205112 210232621522 26278479665923)
    (.ray 18614060036271887361 192428962627 24325753982776)))
theorem signTop7hrrrr_ok : signTop7hrrrr.valid 7 signTop7g = true := by decide +kernel

def signTop7hrrr := Hull.fork 1103 signTop7hrrrl signTop7hrrrr
theorem signTop7hrrr_ok : signTop7hrrr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrrrl_ok, signTop7hrrrr_ok⟩

def signTop7hrr := Hull.fork 927 signTop7hrrl signTop7hrrr
theorem signTop7hrr_ok : signTop7hrr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrrl_ok, signTop7hrrr_ok⟩

def signTop7hr := Hull.fork 593 signTop7hrl signTop7hrr
theorem signTop7hr_ok : signTop7hr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrl_ok, signTop7hrr_ok⟩

def signTop7h := Hull.fork 244 signTop7hl signTop7hr
theorem signTop7h_ok : signTop7h.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hl_ok, signTop7hr_ok⟩

def signTop7face := curve 7 1 signTop7f signTop7h

def signTop7 := row signTop7face 1501
theorem signTop7cdf1 : segment (cdf 7 signTop7g) signTop7f 1 1 = true := by decide +kernel

def signTop8g := grid Nat.mul 18446798701602677395 1501 signTop7 signTop7

def signTop8f (_ : ℕ) := 18682310959336106428

def signTop8hllll : Hull :=
  (.fork 2 (.ray 18686253666860365993 19145942145887 951512957993550)
    (.ray 18688909849705749286 13892141511312 885167102415407))
theorem signTop8hllll_ok : signTop8hllll.valid 8 signTop8g = true := by decide +kernel

def signTop8hlllrl : Hull :=
  (.ray 18693247022266924604 9124903478413 925335874598191)
theorem signTop8hlllrl_ok : signTop8hlllrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hlllrr : Hull :=
  (.fork 11 (.ray 18697951135111202705 6264727623368 1016592390229089)
    (.ray 18703238440186443490 4495633942085 554374480154953))
theorem signTop8hlllrr_ok : signTop8hlllrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hlllr := Hull.fork 7 signTop8hlllrl signTop8hlllrr
theorem signTop8hlllr_ok : signTop8hlllr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlllrl_ok, signTop8hlllrr_ok⟩

def signTop8hlll := Hull.fork 4 signTop8hllll signTop8hlllr
theorem signTop8hlll_ok : signTop8hlll.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hllll_ok, signTop8hlllr_ok⟩

def signTop8hllrl : Hull :=
  (.fork 23 (.ray 18707995213425144817 3372054017231 295216150755888)
    (.ray 18712461654433882724 2614623918323 227175168449666))
theorem signTop8hllrl_ok : signTop8hllrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hllrrl : Hull :=
  (.ray 18716869260557777711 2072675688119 185287821680294)
theorem signTop8hllrrl_ok : signTop8hllrrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hllrrr : Hull :=
  (.fork 64 (.ray 18722121870448406173 1607111689609 244286364934778)
    (.ray 18727300819288958323 1288166177408 232046726884662))
theorem signTop8hllrrr_ok : signTop8hllrrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hllrr := Hull.fork 45 signTop8hllrrl signTop8hllrrr
theorem signTop8hllrr_ok : signTop8hllrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hllrrl_ok, signTop8hllrrr_ok⟩

def signTop8hllr := Hull.fork 32 signTop8hllrl signTop8hllrr
theorem signTop8hllr_ok : signTop8hllr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hllrl_ok, signTop8hllrr_ok⟩

def signTop8hll := Hull.fork 16 signTop8hlll signTop8hllr
theorem signTop8hll_ok : signTop8hll.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlll_ok, signTop8hllr_ok⟩

def signTop8hlrll : Hull :=
  (.fork 115 (.ray 18732215844775434622 1067354902298 131470095672942)
    (.ray 18737607163052626701 884394038160 103898854915978))
theorem signTop8hlrll_ok : signTop8hlrll.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrlrl : Hull :=
  (.ray 18744471967259449341 701080567942 90814710898448)
theorem signTop8hlrlrl_ok : signTop8hlrlrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrlrr : Hull :=
  (.fork 245 (.ray 18749920259855759043 587365718448 114877912724462)
    (.ray 18755922163758840308 492095349641 85923055317287))
theorem signTop8hlrlrr_ok : signTop8hlrlrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrlr := Hull.fork 188 signTop8hlrlrl signTop8hlrlrr
theorem signTop8hlrlr_ok : signTop8hlrlr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlrlrl_ok, signTop8hlrlrr_ok⟩

def signTop8hlrl := Hull.fork 147 signTop8hlrll signTop8hlrlr
theorem signTop8hlrl_ok : signTop8hlrl.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlrll_ok, signTop8hlrlr_ok⟩

def signTop8hlrrl : Hull :=
  (.fork 398 (.ray 18761998983799167059 416863273778 57880233625085)
    (.ray 18768080872201177103 357060424720 60143578593783))
theorem signTop8hlrrl_ok : signTop8hlrrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrrrl : Hull :=
  (.ray 18774646340907389871 305836841287 56685997248208)
theorem signTop8hlrrrl_ok : signTop8hlrrrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrrrr : Hull :=
  (.fork 759 (.ray 18781742973484263235 261961749365 39856463388709)
    (.ray 18786050250820231336 239777382374 39806639627470))
theorem signTop8hlrrrr_ok : signTop8hlrrrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrrr := Hull.fork 631 signTop8hlrrrl signTop8hlrrrr
theorem signTop8hlrrr_ok : signTop8hlrrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlrrrl_ok, signTop8hlrrrr_ok⟩

def signTop8hlrr := Hull.fork 501 signTop8hlrrl signTop8hlrrr
theorem signTop8hlrr_ok : signTop8hlrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlrrl_ok, signTop8hlrrr_ok⟩

def signTop8hlr := Hull.fork 315 signTop8hlrl signTop8hlrr
theorem signTop8hlr_ok : signTop8hlr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlrl_ok, signTop8hlrr_ok⟩

def signTop8hl := Hull.fork 86 signTop8hll signTop8hlr
theorem signTop8hl_ok : signTop8hl.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hll_ok, signTop8hlr_ok⟩

def signTop8hrlll : Hull :=
  (.fork 951 (.ray 18789412254145713175 224380940639 45130653487286)
    (.ray 18793482062780371875 207663421619 45178262468721))
theorem signTop8hrlll_ok : signTop8hrlll.valid 8 signTop8g = true := by decide +kernel

def signTop8hrllrl : Hull :=
  (.ray 18797123085239804414 194329062308 46177528476031)
theorem signTop8hrllrl_ok : signTop8hrllrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hrllrr : Hull :=
  (.fork 1326 (.ray 18800889636489216028 181850920894 31002307771681)
    (.ray 18805487225031582661 168302104224 30488195481863))
theorem signTop8hrllrr_ok : signTop8hrllrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hrllr := Hull.fork 1175 signTop8hrllrl signTop8hrllrr
theorem signTop8hrllr_ok : signTop8hrllr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrllrl_ok, signTop8hrllrr_ok⟩

def signTop8hrll := Hull.fork 1067 signTop8hrlll signTop8hrllr
theorem signTop8hrll_ok : signTop8hrll.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrlll_ok, signTop8hrllr_ok⟩

def signTop8hrlrl : Hull :=
  (.fork 1653 (.ray 18809539169154007324 157495190262 40826175305913)
    (.ray 18814515689431502010 145760999152 27850354905995))
theorem signTop8hrlrl_ok : signTop8hrlrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hrlrrl : Hull :=
  (.ray 18818210062784992855 137918585575 26919948389516)
theorem signTop8hrlrrl_ok : signTop8hrlrrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hrlrrr : Hull :=
  (.fork 2256 (.ray 18822772393889510422 129062639924 26412041557653)
    (.ray 18827556360998641001 120775346952 28280969843047))
theorem signTop8hrlrrr_ok : signTop8hrlrrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hrlrr := Hull.fork 2013 signTop8hrlrrl signTop8hrlrrr
theorem signTop8hrlrr_ok : signTop8hrlrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrlrrl_ok, signTop8hrlrrr_ok⟩

def signTop8hrlr := Hull.fork 1840 signTop8hrlrl signTop8hrlrr
theorem signTop8hrlr_ok : signTop8hrlr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrlrl_ok, signTop8hrlrr_ok⟩

def signTop8hrl := Hull.fork 1469 signTop8hrll signTop8hrlr
theorem signTop8hrl_ok : signTop8hrl.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrll_ok, signTop8hrlr_ok⟩

def signTop8hrrll : Hull :=
  (.fork 2739 (.ray 18831656225444005313 114277242342 25084058510105)
    (.ray 18836801907688483716 106939340469 23827136562801))
theorem signTop8hrrll_ok : signTop8hrrll.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrlrl : Hull :=
  (.ray 18841228243589233788 101185657793 23045719562913)
theorem signTop8hrrlrl_ok : signTop8hrrlrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrlrr : Hull :=
  (.fork 3680 (.ray 18846757008567361949 94688384910 26170960872425)
    (.ray 18851561026233367615 89593843300 20478938040077))
theorem signTop8hrrlrr_ok : signTop8hrrlrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrlr := Hull.fork 3326 signTop8hrrlrl signTop8hrrlrr
theorem signTop8hrrlr_ok : signTop8hrrlr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrlrl_ok, signTop8hrrlrr_ok⟩

def signTop8hrrl := Hull.fork 3005 signTop8hrrll signTop8hrrlr
theorem signTop8hrrl_ok : signTop8hrrl.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrll_ok, signTop8hrrlr_ok⟩

def signTop8hrrrll : Hull :=
  (.ray 18856507026951421896 84773404519 18584834681768)
theorem signTop8hrrrll_ok : signTop8hrrrll.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrrlr : Hull :=
  (.fork 4732 (.ray 18860606357683915690 81104470119 21491719992647)
    (.ray 18865891972095921816 76740787095 21095802632095))
theorem signTop8hrrrlr_ok : signTop8hrrrlr.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrrl := Hull.fork 4368 signTop8hrrrll signTop8hrrrlr
theorem signTop8hrrrl_ok : signTop8hrrrl.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrrll_ok, signTop8hrrrlr_ok⟩

def signTop8hrrrrl : Hull :=
  (.ray 18870261264777942154 73419498830 16886317429144)
theorem signTop8hrrrrl_ok : signTop8hrrrrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrrrr : Hull :=
  (.fork 6681 (.ray 18880624133042495536 66462709152 17093184740649)
    (.ray 18889094433750680217 61510899960 15090660014102))
theorem signTop8hrrrrr_ok : signTop8hrrrrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrrr := Hull.fork 5819 signTop8hrrrrl signTop8hrrrrr
theorem signTop8hrrrr_ok : signTop8hrrrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrrrl_ok, signTop8hrrrrr_ok⟩

def signTop8hrrr := Hull.fork 5134 signTop8hrrrl signTop8hrrrr
theorem signTop8hrrr_ok : signTop8hrrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrrl_ok, signTop8hrrrr_ok⟩

def signTop8hrr := Hull.fork 4007 signTop8hrrl signTop8hrrr
theorem signTop8hrr_ok : signTop8hrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrl_ok, signTop8hrrr_ok⟩

def signTop8hr := Hull.fork 2463 signTop8hrl signTop8hrr
theorem signTop8hr_ok : signTop8hr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrl_ok, signTop8hrr_ok⟩

def signTop8h := Hull.fork 855 signTop8hl signTop8hr
theorem signTop8h_ok : signTop8h.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hl_ok, signTop8hr_ok⟩

def signTop8face := curve 8 1 signTop8f signTop8h

def signTop8 := row signTop8face 7260
theorem signTop8cdf1 : segment (cdf 8 signTop8g) signTop8f 1 1 = true := by decide +kernel
theorem signTop8mono1 : segment signTop8face (later signTop8face) 2500 1 = true := by decide +kernel
theorem signTop8mono2501 : segment signTop8face (later signTop8face) 2500 2501 = true := by decide +kernel
theorem signTop8mono5001 : segment signTop8face (later signTop8face) 2259 5001 = true := by decide +kernel

def signTop9 := zeroRow 18446798701602677395 12 120 signTop1 signTop1

def signTop10g := grid Nat.mul 18446798701602677395 120 signTop3 signTop9

def signTop10f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 57963033719922881095497342 + x*(0 + x*(147835509989478824178650635 + x*(0 + x*(23234550304942813049944557 + x*(0 + x*(467638580717290775957106 + x*(0 + x*(1418792176766696785365 + x*(0 + x*(338978007180303761))))))))))
  let v := 0 + x*(143738036533808478494792145 + x*(0 + x*(66247602842703923073677317 + x*(0 + x*(3587607494496870994957660 + x*(0 + x*(31801187009601497834636 + x*(0 + x*(33764623305554047945)))))))))
  S + 687253354153 + (a - v) / d

def signTop10f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 41663382157230671119005427468794 + x*(10169843647461468499911837566105 + x*(917250242675050067395867538449 + x*(73123578038154664293025697100 + x*(0 + x*(134554274102338495843994655 + x*(0 + x*(12859718182509837166177 + x*(796274636056940075155 + x*(0 + x*(92471606008693148))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(169621466946993224550155626 + x*(0 + x*(1989421274791698471344694 + x*(0 + x*(0 + x*(15623538564124701082)))))))))
  S + 837543247520 + (a - v) / d

def signTop10f (x : ℕ) := cond (Nat.ble x 20) (signTop10f0 (x-0)) (signTop10f1 (x-20))

def signTop10hll : Hull :=
  (.fork 86 (.ray 18453915447912588094 2350053034174 35412575592642)
    (.fork 92 (.ray 18454058874496274106 2248344361898 31211760774538)
    (.ray 18454205166084261352 2151037570714 27355174764579)))
theorem signTop10hll_ok : signTop10hll.valid 4 signTop10g = true := by decide +kernel

def signTop10hlr : Hull :=
  (.fork 106 (.ray 18454345653499641094 2057942150248 34487490972991)
    (.fork 112 (.ray 18454427478178855169 2012916433943 27894413337010)
    (.ray 18454577340942930879 1925798800885 33595927192085)))
theorem signTop10hlr_ok : signTop10hlr.valid 4 signTop10g = true := by decide +kernel

def signTop10hl := Hull.fork 100 signTop10hll signTop10hlr
theorem signTop10hl_ok : signTop10hl.valid 4 signTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop10hll_ok, signTop10hlr_ok⟩

def signTop10hrl : Hull :=
  (.fork 122 (.ray 18454776135986528385 1822184591671 27532246143111)
    (.fork 128 (.ray 18454928571318869687 1743321701019 28372374510551)
    (.ray 18455049539554572019 1686422590301 22541423294610)))
theorem signTop10hrl_ok : signTop10hrl.valid 4 signTop10g = true := by decide +kernel

def signTop10hrr : Hull :=
  (.fork 145 (.ray 18455164301586256639 1631380571593 26354308291148)
    (.fork 154 (.ray 18455289168578112652 1578135032511 23978641433748)
    (.ray 18455412312502167026 1526627338957 27197096945062)))
theorem signTop10hrr_ok : signTop10hrr.valid 4 signTop10g = true := by decide +kernel

def signTop10hr := Hull.fork 135 signTop10hrl signTop10hrr
theorem signTop10hr_ok : signTop10hr.valid 4 signTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop10hrl_ok, signTop10hrr_ok⟩

def signTop10h := Hull.fork 117 signTop10hl signTop10hr
theorem signTop10h_ok : signTop10h.valid 4 signTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop10hl_ok, signTop10hr_ok⟩

def signTop10face := curve 4 80 signTop10f signTop10h

def signTop10 := row signTop10face 158
theorem signTop10cdf1 : segment (cdf 4 signTop10g) signTop10f 32 1 = true := by decide +kernel
theorem signTop10cdf33 : segment (cdf 4 signTop10g) signTop10f 32 33 = true := by decide +kernel
theorem signTop10cdf65 : segment (cdf 4 signTop10g) signTop10f 16 65 = true := by decide +kernel

def signTop11g := grid Nat.mul 18446798701602677395 158 signTop4 signTop10

def signTop11f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 44041704427615459803004462 + x*(0 + x*(128962139077887410986999763 + x*(0 + x*(21712740302081360341298121 + x*(0 + x*(379731840870540597319820 + x*(0 + x*(1069337855923267883241 + x*(0 + x*(283723699241231355))))))))))
  let v := 0 + x*(101225754982353598064588999 + x*(0 + x*(32736838580117986096360524 + x*(0 + x*(1808824567494157828341111 + x*(0 + x*(21947070655746273565355 + x*(0 + x*(26445430769259593365)))))))))
  S + 397319120851 + (a - v) / d

def signTop11f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 124661468331350839680719441621319 + x*(29281462661704270258956044036053 + x*(2857996831230985941016240766988 + x*(150628788561622248890283579668 + x*(4811895219714955147831547491 + x*(88217068047520582475891783 + x*(1276640846163820338594992 + x*(3859254948846791279220 + x*(80051529406531160875 + x*(0 + x*(977367951953733))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(288747532442838674)))))))))
  S + 75040713959 + (a - v) / d

def signTop11f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 179587295081613202711827828752311 + x*(40833966920040258817151466008437 + x*(3844772232535050007388700750240 + x*(193467618843378334779515226292 + x*(6209168612119653934848046859 + x*(81810773969908893614730545 + x*(2594656153091693502215341 + x*(0 + x*(0 + x*(18560566245501888605)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(15549709943838802995304 + x*(263599863981399682600 + x*(0 + x*(187680740348459936))))))))))
  S + 318577034794 + (a - v) / d

def signTop11f (x : ℕ) := cond (Nat.ble x 20) (signTop11f0 (x-0)) (cond (Nat.ble x 120) (signTop11f1 (x-20)) (signTop11f2 (x-120)))

def signTop11h : Hull :=
  (.fork 184 (.ray 18470338219630936386 1448010438889 44217613208928)
    (.fork 200 (.ray 18470525223664969524 1416329418497 40493415737616)
    (.ray 18470914998865842154 1355031659440 42544332601510)))
theorem signTop11h_ok : signTop11h.valid 5 signTop11g = true := by decide +kernel

def signTop11face := curve 5 160 signTop11f signTop11h

def signTop11 := row signTop11face 208
theorem signTop11cdf1 : segment (cdf 5 signTop11g) signTop11f 32 1 = true := by decide +kernel
theorem signTop11cdf33 : segment (cdf 5 signTop11g) signTop11f 32 33 = true := by decide +kernel
theorem signTop11cdf65 : segment (cdf 5 signTop11g) signTop11f 32 65 = true := by decide +kernel
theorem signTop11cdf97 : segment (cdf 5 signTop11g) signTop11f 32 97 = true := by decide +kernel
theorem signTop11cdf129 : segment (cdf 5 signTop11g) signTop11f 32 129 = true := by decide +kernel

def signTop12g := grid Nat.mul 18446798701602677395 208 signTop5 signTop11

def signTop12f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 82208002000463715695398111 + x*(0 + x*(264594506600179369183681740 + x*(0 + x*(45495254564703280013121650 + x*(0 + x*(742367247873702924076297 + x*(0 + x*(2040319042297490934805 + x*(0 + x*(545659458921631757))))))))))
  let v := 0 + x*(178235832107219060726834774 + x*(0 + x*(44629765885452654617610369 + x*(0 + x*(2792760311871608772255961 + x*(0 + x*(41160568161310460405907 + x*(0 + x*(50675901974070443748)))))))))
  S + 736854400262 + (a - v) / d

def signTop12f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 296419487824390286193684555598947 + x*(68590436036957349506418477907450 + x*(6574631757890615112585408184498 + x*(340043675063558761537957959622 + x*(10558548664493882912275845529 + x*(193715488439042824666435397 + x*(2460178792010962952161123 + x*(11797147675434417159717 + x*(107624233854128144370 + x*(0 + x*(1074001372354913))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(269251321067464701)))))))))
  S + 92599816044 + (a - v) / d

def signTop12f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 374451272896261654137113384630951 + x*(84913297022809281831359366313412 + x*(7955312296081059110452970496886 + x*(401441062902979986248535249301 + x*(12111981179331211904267073215 + x*(226584763981121986829314298 + x*(1424155830840033971148508 + x*(101467104091351483162875 + x*(0 + x*(62624888734938615594)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(3179777802646065670658 + x*(0 + x*(463454796395556140))))))))))
  S + 450508002919 + (a - v) / d

def signTop12f (x : ℕ) := cond (Nat.ble x 20) (signTop12f0 (x-0)) (cond (Nat.ble x 120) (signTop12f1 (x-20)) (signTop12f2 (x-120)))

def signTop12hlll : Hull :=
  (.fork 170 (.ray 18500549373220415658 1809062253581 44367859560541)
    (.ray 18500974124881207664 1730767288659 43931965429135))
theorem signTop12hlll_ok : signTop12hlll.valid 5 signTop12g = true := by decide +kernel

def signTop12hllr : Hull :=
  (.fork 193 (.ray 18501404077370289058 1655860875744 47051568835270)
    (.fork 203 (.ray 18501733733836248740 1601816340392 48069023141976)
    (.ray 18502178566643389405 1532490835460 52302811250771)))
theorem signTop12hllr_ok : signTop12hllr.valid 5 signTop12g = true := by decide +kernel

def signTop12hll := Hull.fork 181 signTop12hlll signTop12hllr
theorem signTop12hll_ok : signTop12hll.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hlll_ok, signTop12hllr_ok⟩

def signTop12hlrl : Hull :=
  (.fork 230 (.ray 18502642607197352189 1466165690502 46185563574247)
    (.fork 245 (.ray 18503117926415503448 1402711052011 37040679021580)
    (.ray 18503476432868267434 1356928904398 34029297447291)))
theorem signTop12hlrl_ok : signTop12hlrl.valid 5 signTop12g = true := by decide +kernel

def signTop12hlrr : Hull :=
  (.fork 269 (.ray 18503837962449720059 1312641009673 33271529827876)
    (.fork 283 (.ray 18504202798417126112 1269798597915 34936092072587)
    (.ray 18504576261268071492 1228354490973 33751116073516)))
theorem signTop12hlrr_ok : signTop12hlrr.valid 5 signTop12g = true := by decide +kernel

def signTop12hlr := Hull.fork 256 signTop12hlrl signTop12hlrr
theorem signTop12hlr_ok : signTop12hlr.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hlrl_ok, signTop12hlrr_ok⟩

def signTop12hl := Hull.fork 216 signTop12hll signTop12hlr
theorem signTop12hl_ok : signTop12hl.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hll_ok, signTop12hlr_ok⟩

def signTop12hrll : Hull :=
  (.fork 312 (.ray 18504950893832334088 1188263050511 37551440244120)
    (.fork 328 (.ray 18505334876457109608 1149480127754 38321756505454)
    (.ray 18505724909090962666 1111963014866 39578431061991)))
theorem signTop12hrll_ok : signTop12hrll.valid 5 signTop12g = true := by decide +kernel

def signTop12hrlr : Hull :=
  (.fork 361 (.ray 18506128395146398896 1075670397927 33351668709135)
    (.fork 379 (.ray 18506535148682760138 1040562311433 30029685708234)
    (.ray 18506946547563441130 1006600094286 28718346455738)))
theorem signTop12hrlr_ok : signTop12hrlr.valid 5 signTop12g = true := by decide +kernel

def signTop12hrl := Hull.fork 344 signTop12hrll signTop12hrlr
theorem signTop12hrl_ok : signTop12hrl.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hrll_ok, signTop12hrlr_ok⟩

def signTop12hrrl : Hull :=
  (.fork 420 (.ray 18507364880427557823 973746347224 27611549402358)
    (.fork 442 (.ray 18507789214724747246 941964891633 28407383952960)
    (.ray 18508219556364363664 911220729710 31909585780380)))
theorem signTop12hrrl_ok : signTop12hrrl.valid 5 signTop12g = true := by decide +kernel

def signTop12hrrr : Hull :=
  (.fork 494 (.ray 18508661272810720291 881480005920 33687357206283)
    (.fork 522 (.ray 18509121437615242264 852709969717 26670681168085)
    (.ray 18509587628911654905 824878939478 24602200065433)))
theorem signTop12hrrr_ok : signTop12hrrr.valid 5 signTop12g = true := by decide +kernel

def signTop12hrr := Hull.fork 467 signTop12hrrl signTop12hrrr
theorem signTop12hrr_ok : signTop12hrr.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hrrl_ok, signTop12hrrr_ok⟩

def signTop12hr := Hull.fork 399 signTop12hrl signTop12hrr
theorem signTop12hr_ok : signTop12hr.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hrl_ok, signTop12hrr_ok⟩

def signTop12h := Hull.fork 297 signTop12hl signTop12hr
theorem signTop12h_ok : signTop12h.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hl_ok, signTop12hr_ok⟩

def signTop12face := curve 5 160 signTop12f signTop12h

def signTop12 := row signTop12face 546
theorem signTop12cdf1 : segment (cdf 5 signTop12g) signTop12f 32 1 = true := by decide +kernel
theorem signTop12cdf33 : segment (cdf 5 signTop12g) signTop12f 32 33 = true := by decide +kernel
theorem signTop12cdf65 : segment (cdf 5 signTop12g) signTop12f 32 65 = true := by decide +kernel
theorem signTop12cdf97 : segment (cdf 5 signTop12g) signTop12f 32 97 = true := by decide +kernel
theorem signTop12cdf129 : segment (cdf 5 signTop12g) signTop12f 32 129 = true := by decide +kernel

def signTop13g := grid Nat.mul 18446798701602677395 120 signTop9 signTop9

def signTop13f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 49081392666619203547668533 + x*(0 + x*(127986612985382887609112241 + x*(0 + x*(21068171525244192350679028 + x*(0 + x*(449702050295633444092532 + x*(0 + x*(1377627413183259009586 + x*(0 + x*(301867728689750195))))))))))
  let v := 0 + x*(124810083390815023573417329 + x*(0 + x*(62757095510798314978518883 + x*(0 + x*(3582734860681922444928562 + x*(0 + x*(31461494419761421840441 + x*(0 + x*(31809869024142504072)))))))))
  S + 418678036396 + (a - v) / d

def signTop13f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 24104513774905887561624098946389 + x*(6346314956970480959858109869456 + x*(374590428245817272956200303308 + x*(91522339626053073007163988002 + x*(0 + x*(515725004597569971503120499 + x*(0 + x*(497368173928986714151788 + x*(0 + x*(51373865368867520664)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(6059486337346766752126965173 + x*(0 + x*(19935273378117298931618099 + x*(0 + x*(6988104894868376830943 + x*(0 + x*(145142322836180952))))))))))
  S + 1672182855067 + (a - v) / d

def signTop13f (x : ℕ) := cond (Nat.ble x 20) (signTop13f0 (x-0)) (signTop13f1 (x-20))

def signTop13hll : Hull :=
  (.fork 85 (.ray 18450755947532165514 2009025991925 26726121522647)
    (.fork 91 (.ray 18450842567160432666 1943454736613 28236577948026)
    (.ray 18450930767633341603 1880023617636 31091991876409)))
theorem signTop13hll_ok : signTop13hll.valid 4 signTop13g = true := by decide +kernel

def signTop13hlr : Hull :=
  (.fork 104 (.ray 18451059547597159219 1798657493886 28288006470160)
    (.fork 110 (.ray 18451157354206300354 1739952315245 27784114171784)
    (.ray 18451286227186308176 1664648380723 30933545141885)))
theorem signTop13hlr_ok : signTop13hlr.valid 4 signTop13g = true := by decide +kernel

def signTop13hl := Hull.fork 97 signTop13hll signTop13hlr
theorem signTop13hl_ok : signTop13hl.valid 4 signTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop13hll_ok, signTop13hlr_ok⟩

def signTop13hrl : Hull :=
  (.fork 119 (.ray 18451644535145332306 1473946500167 22129374832216)
    (.fork 126 (.ray 18451767125539669066 1410155113607 20298686714412)
    (.ray 18451857481125798857 1364130004248 21839552335701)))
theorem signTop13hrl_ok : signTop13hrl.valid 4 signTop13g = true := by decide +kernel

def signTop13hrr : Hull :=
  (.fork 145 (.ray 18451953901361335555 1319607077643 20770669514809)
    (.fork 155 (.ray 18452049838332066350 1276537305052 24357374740882)
    (.ray 18452156153427544613 1234873257956 20924012078731)))
theorem signTop13hrr_ok : signTop13hrr.valid 4 signTop13g = true := by decide +kernel

def signTop13hr := Hull.fork 135 signTop13hrl signTop13hrr
theorem signTop13hr_ok : signTop13hr.valid 4 signTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop13hrl_ok, signTop13hrr_ok⟩

def signTop13h := Hull.fork 115 signTop13hl signTop13hr
theorem signTop13h_ok : signTop13h.valid 4 signTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop13hl_ok, signTop13hr_ok⟩

def signTop13face := curve 4 80 signTop13f signTop13h

def signTop13 := row signTop13face 158
theorem signTop13cdf1 : segment (cdf 4 signTop13g) signTop13f 32 1 = true := by decide +kernel
theorem signTop13cdf33 : segment (cdf 4 signTop13g) signTop13f 32 33 = true := by decide +kernel
theorem signTop13cdf65 : segment (cdf 4 signTop13g) signTop13f 16 65 = true := by decide +kernel

def signTop14g := grid Nat.mul 18446798701602677395 158 signTop13 signTop13

def signTop14f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 30322321819489780294498919 + x*(0 + x*(82954797525749738610164946 + x*(0 + x*(13655827252194005463054436 + x*(0 + x*(247657298735374148381504 + x*(0 + x*(676476603753692423082 + x*(0 + x*(170400192521331293))))))))))
  let v := 0 + x*(72238701430397343934733006 + x*(0 + x*(26471619805774973045453598 + x*(0 + x*(1368332430036810556585192 + x*(0 + x*(14309383199429703807524 + x*(0 + x*(16273157631649778102)))))))))
  S + 265614119094 + (a - v) / d

def signTop14f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 70449386577347089036661908865706 + x*(16828446324845782790444135827567 + x*(1672807045814075599985240698377 + x*(90218338747391137972760210021 + x*(2882894606543123043104928885 + x*(55772263025767062011346182 + x*(841409770897821871977695 + x*(1010389125647487063573 + x*(82042385723878713025 + x*(0 + x*(1233598089593802))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(396343668612789518)))))))))
  S + 62925523495 + (a - v) / d

def signTop14f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 114997372530103587590368842822582 + x*(26215831617329866703650905963434 + x*(2479961188345236545547826073908 + x*(124659394257924471274132627041 + x*(4176130793493943856739020710 + x*(42356949626849029146301928 + x*(2343617011622836103955810 + x*(0 + x*(0 + x*(13998574509760936932)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(26682285504695681474366 + x*(10048937768708989358 + x*(0 + x*(155676271525049288))))))))))
  S + 299198366841 + (a - v) / d

def signTop14f (x : ℕ) := cond (Nat.ble x 20) (signTop14f0 (x-0)) (cond (Nat.ble x 120) (signTop14f1 (x-20)) (signTop14f2 (x-120)))

def signTop14h : Hull :=
  (.fork 182 (.ray 18460404520143588615 1309477764301 36150517059047)
    (.fork 203 (.ray 18460568487032951553 1280827700296 36497525400875)
    (.ray 18461017396691115317 1211915024037 33599030247804)))
theorem signTop14h_ok : signTop14h.valid 5 signTop14g = true := by decide +kernel

def signTop14face := curve 5 160 signTop14f signTop14h

def signTop14 := row signTop14face 208
theorem signTop14cdf1 : segment (cdf 5 signTop14g) signTop14f 32 1 = true := by decide +kernel
theorem signTop14cdf33 : segment (cdf 5 signTop14g) signTop14f 32 33 = true := by decide +kernel
theorem signTop14cdf65 : segment (cdf 5 signTop14g) signTop14f 32 65 = true := by decide +kernel
theorem signTop14cdf97 : segment (cdf 5 signTop14g) signTop14f 32 97 = true := by decide +kernel
theorem signTop14cdf129 : segment (cdf 5 signTop14g) signTop14f 32 129 = true := by decide +kernel

def signTop15g := grid Nat.mul 18446798701602677395 208 signTop14 signTop14

def signTop15f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 60654255919715109272563347 + x*(0 + x*(176834101019814791944574231 + x*(0 + x*(29827498616480788866633778 + x*(0 + x*(524356193607340234535153 + x*(0 + x*(1504715694015166725972 + x*(0 + x*(404567846139865034))))))))))
  let v := 0 + x*(139630015869612249675524579 + x*(0 + x*(45609057474094417866350321 + x*(0 + x*(2518455317249192032734378 + x*(0 + x*(30811440115639931636323 + x*(0 + x*(37518964311375726674)))))))))
  S + 552548542910 + (a - v) / d

def signTop15f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 167305193343256690946396535326223 + x*(39174406625755667514089606823530 + x*(3807069359106638978405288646002 + x*(199671639550435741946250373780 + x*(6327710897043391720938232544 + x*(116805589105145515618755940 + x*(1578194614773211174866188 + x*(6656558499164430116544 + x*(82462405316007016163 + x*(0 + x*(948144923033883))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(251743374977118657)))))))))
  S + 80190238713 + (a - v) / d

def signTop15f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 233047548551251230497850049846811 + x*(52956861647214355332960068774897 + x*(4976880989453941767674060286003 + x*(251924911494219109599632637791 + x*(7668923080798908951351643710 + x*(145199539013981276006156817 + x*(669874210793808939980572 + x*(86149041662761636711461 + x*(0 + x*(55774095386260943836)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2841908645953306863561 + x*(0 + x*(413153066261359968))))))))))
  S + 405938103531 + (a - v) / d

def signTop15f (x : ℕ) := cond (Nat.ble x 20) (signTop15f0 (x-0)) (cond (Nat.ble x 120) (signTop15f1 (x-20)) (signTop15f2 (x-120)))

def signTop15hlll : Hull :=
  (.fork 170 (.ray 18478588185686311853 1585900943124 37492439729458)
    (.ray 18478960504423190653 1517264245594 38451350181325))
theorem signTop15hlll_ok : signTop15hlll.valid 5 signTop15g = true := by decide +kernel

def signTop15hllr : Hull :=
  (.fork 196 (.ray 18479339877360940613 1451598096929 41926189245245)
    (.fork 210 (.ray 18479728193107861386 1388773933827 46491499508000)
    (.ray 18480137090771817167 1328668757115 40458523626192)))
theorem signTop15hllr_ok : signTop15hllr.valid 5 signTop15g = true := by decide +kernel

def signTop15hll := Hull.fork 183 signTop15hlll signTop15hllr
theorem signTop15hll_ok : signTop15hll.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hlll_ok, signTop15hllr_ok⟩

def signTop15hlrl : Hull :=
  (.fork 236 (.ray 18480450709217826389 1285303226431 34915722843132)
    (.fork 252 (.ray 18480872600517129863 1229676190474 32286542474195)
    (.ray 18481195889887057958 1189541611947 30208263191020)))
theorem signTop15hlrl_ok : signTop15hlrl.valid 5 signTop15g = true := by decide +kernel

def signTop15hlrr : Hull :=
  (.fork 280 (.ray 18481522504257192659 1150716959078 30948908561361)
    (.fork 295 (.ray 18481856462881413048 1113159478080 30735525832804)
    (.ray 18482194490845006203 1076827810579 33081203369238)))
theorem signTop15hlrr_ok : signTop15hlrr.valid 5 signTop15g = true := by decide +kernel

def signTop15hlr := Hull.fork 266 signTop15hlrl signTop15hlrr
theorem signTop15hlr_ok : signTop15hlr.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hlrl_ok, signTop15hlrr_ok⟩

def signTop15hl := Hull.fork 224 signTop15hll signTop15hlr
theorem signTop15hl_ok : signTop15hl.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hll_ok, signTop15hlr_ok⟩

def signTop15hrll : Hull :=
  (.fork 328 (.ray 18482538509787966795 1041681948067 36354435251722)
    (.ray 18482896137211692380 1007683187849 32921346352253))
theorem signTop15hrll_ok : signTop15hrll.valid 5 signTop15g = true := by decide +kernel

def signTop15hrlr : Hull :=
  (.fork 363 (.ray 18483261052868146542 974794090421 28521230855512)
    (.fork 382 (.ray 18483629969750593539 942978438241 26773600570695)
    (.ray 18484005869652437239 912201195848 25178482860105)))
theorem signTop15hrlr_ok : signTop15hrlr.valid 5 signTop15g = true := by decide +kernel

def signTop15hrl := Hull.fork 345 signTop15hrll signTop15hrlr
theorem signTop15hrl_ok : signTop15hrl.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hrll_ok, signTop15hrlr_ok⟩

def signTop15hrrl : Hull :=
  (.fork 425 (.ray 18484386989194194701 882428471279 26011652670290)
    (.fork 450 (.ray 18484776089677008676 853627478750 27250715147327)
    (.ray 18485172459292425631 825766502548 30508338162146)))
theorem signTop15hrrl_ok : signTop15hrrl.valid 5 signTop15g = true := by decide +kernel

def signTop15hrrr : Hull :=
  (.fork 504 (.ray 18485586047900131563 798814862109 26434593491379)
    (.fork 535 (.ray 18486008421371463666 772742878232 23570372512564)
    (.ray 18486441114255554050 747521840394 22321393546495)))
theorem signTop15hrrr_ok : signTop15hrrr.valid 5 signTop15g = true := by decide +kernel

def signTop15hrr := Hull.fork 477 signTop15hrrl signTop15hrrr
theorem signTop15hrr_ok : signTop15hrr.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hrrl_ok, signTop15hrrr_ok⟩

def signTop15hr := Hull.fork 403 signTop15hrl signTop15hrr
theorem signTop15hr_ok : signTop15hr.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hrl_ok, signTop15hrr_ok⟩

def signTop15h := Hull.fork 311 signTop15hl signTop15hr
theorem signTop15h_ok : signTop15h.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hl_ok, signTop15hr_ok⟩

def signTop15face := curve 5 160 signTop15f signTop15h

def signTop15 := row signTop15face 546
theorem signTop15cdf1 : segment (cdf 5 signTop15g) signTop15f 32 1 = true := by decide +kernel
theorem signTop15cdf33 : segment (cdf 5 signTop15g) signTop15f 32 33 = true := by decide +kernel
theorem signTop15cdf65 : segment (cdf 5 signTop15g) signTop15f 32 65 = true := by decide +kernel
theorem signTop15cdf97 : segment (cdf 5 signTop15g) signTop15f 32 97 = true := by decide +kernel
theorem signTop15cdf129 : segment (cdf 5 signTop15g) signTop15f 32 129 = true := by decide +kernel

def signTop16g := grid Nat.mul 18446798701602677395 546 signTop12 signTop15

def signTop16f (_ : ℕ) := 18516510471374841174

def signTop16hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18518300447454248126 20167291006068 580977075056833)
    (.ray 18519661912924422398 14313063714802 609297171522309))
    (.fork 6 (.ray 18521736766247209510 9611675541962 631909485195707)
    (.ray 18523360048806020123 7370723172207 672478764530675)))
theorem signTop16hlll_ok : signTop16hlll.valid 7 signTop16g = true := by decide +kernel

def signTop16hllrl : Hull :=
  (.fork 13 (.ray 18525954168815777052 5348137405241 291102607667394)
    (.ray 18528092849064862453 4101224612593 160612905476451))
theorem signTop16hllrl_ok : signTop16hllrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hllrr : Hull :=
  (.fork 25 (.ray 18529963136333597093 3287300357563 140602536422608)
    (.fork 33 (.ray 18531998627555693693 2634906561238 144730908584748)
    (.ray 18533874714221033292 2183243501155 167885892052861)))
theorem signTop16hllrr_ok : signTop16hllrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hllr := Hull.fork 18 signTop16hllrl signTop16hllrr
theorem signTop16hllr_ok : signTop16hllr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hllrl_ok, signTop16hllrr_ok⟩

def signTop16hll := Hull.fork 9 signTop16hlll signTop16hllr
theorem signTop16hll_ok : signTop16hll.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hlll_ok, signTop16hllr_ok⟩

def signTop16hlrl : Hull :=
  (.fork 70 (.fork 55 (.ray 18535790802662911656 1829122708917 191242946454689)
    (.ray 18537953813851587866 1532440097729 107715304949497))
    (.fork 89 (.ray 18540080099479019703 1298158977675 69537712074164)
    (.ray 18542175190313720962 1111926199977 71875915750129)))
theorem signTop16hlrl_ok : signTop16hlrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hlrrl : Hull :=
  (.fork 142 (.ray 18544270209492517576 963003253222 88351050401818)
    (.ray 18546286905586723304 852681738181 59967495457176))
theorem signTop16hlrrl_ok : signTop16hlrrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hlrrr : Hull :=
  (.fork 193 (.ray 18547495296354770822 797929848867 72083014594930)
    (.fork 209 (.ray 18550326108277441590 683459514556 62463701912062)
    (.ray 18551700846997032000 632538311526 47309209768272)))
theorem signTop16hlrrr_ok : signTop16hlrrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hlrr := Hull.fork 175 signTop16hlrrl signTop16hlrrr
theorem signTop16hlrr_ok : signTop16hlrr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hlrrl_ok, signTop16hlrrr_ok⟩

def signTop16hlr := Hull.fork 112 signTop16hlrl signTop16hlrr
theorem signTop16hlr_ok : signTop16hlr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hlrl_ok, signTop16hlrr_ok⟩

def signTop16hl := Hull.fork 43 signTop16hll signTop16hlr
theorem signTop16hl_ok : signTop16hl.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hll_ok, signTop16hlr_ok⟩

def signTop16hrll : Hull :=
  (.fork 300 (.fork 266 (.ray 18552930487878310809 591922140136 47245419875893)
    (.ray 18554423333072203306 547820936138 53924292335802))
    (.fork 332 (.ray 18555756404753690748 512644586140 58596176867729)
    (.ray 18557152153712287691 479726958869 49357048827609)))
theorem signTop16hrll_ok : signTop16hrll.valid 7 signTop16g = true := by decide +kernel

def signTop16hrlrl : Hull :=
  (.fork 405 (.ray 18558598347944100535 448923018575 37312700156373)
    (.ray 18560088192250500656 420097042454 33767957388798))
theorem signTop16hrlrl_ok : signTop16hrlrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hrlrr : Hull :=
  (.fork 496 (.ray 18561627669006793917 393122022656 34551247176865)
    (.fork 551 (.ray 18563223627852406609 367879106679 38839262325059)
    (.ray 18564881608535294651 344257073712 45117458083340)))
theorem signTop16hrlrr_ok : signTop16hrlrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hrlr := Hull.fork 448 signTop16hrlrl signTop16hrlrr
theorem signTop16hrlr_ok : signTop16hrlr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrlrl_ok, signTop16hrlrr_ok⟩

def signTop16hrl := Hull.fork 366 signTop16hrll signTop16hrlr
theorem signTop16hrl_ok : signTop16hrl.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrll_ok, signTop16hrlr_ok⟩

def signTop16hrrl : Hull :=
  (.fork 726 (.fork 666 (.ray 18566328781849296588 325734928802 34029351257542)
    (.ray 18567815542257798020 308209335242 29602144898046))
    (.fork 793 (.ray 18569349726863352114 291626675346 27270751387829)
    (.ray 18570934098201634129 275936216230 26829795753693)))
theorem signTop16hrrl_ok : signTop16hrrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hrrrl : Hull :=
  (.fork 946 (.ray 18572567691790217132 261089954603 31025772310538)
    (.ray 18574262707998528274 247042469909 30607745856356))
theorem signTop16hrrrl_ok : signTop16hrrrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hrrrr : Hull :=
  (.fork 1167 (.ray 18576021363265041775 233750785362 23357409285260)
    (.fork 1346 (.ray 18578953741554924266 213955478530 22291465337299)
    (.ray 18582053299870229131 195836547553 25804680952263)))
theorem signTop16hrrrr_ok : signTop16hrrrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hrrr := Hull.fork 1033 signTop16hrrrl signTop16hrrrr
theorem signTop16hrrr_ok : signTop16hrrr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrrrl_ok, signTop16hrrrr_ok⟩

def signTop16hrr := Hull.fork 866 signTop16hrrl signTop16hrrr
theorem signTop16hrr_ok : signTop16hrr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrrl_ok, signTop16hrrr_ok⟩

def signTop16hr := Hull.fork 611 signTop16hrl signTop16hrr
theorem signTop16hr_ok : signTop16hr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrl_ok, signTop16hrr_ok⟩

def signTop16h := Hull.fork 238 signTop16hl signTop16hr
theorem signTop16h_ok : signTop16h.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hl_ok, signTop16hr_ok⟩

def signTop16face := curve 7 1 signTop16f signTop16h

def signTop16 := row signTop16face 1501
theorem signTop16cdf1 : segment (cdf 7 signTop16g) signTop16f 1 1 = true := by decide +kernel

def signTop17g := grid Nat.mul 18446798701602677395 546 signTop15 signTop15

def signTop17f (_ : ℕ) := 18496325665759926879

def signTop17hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18497941604127189948 18401342026943 539662878684898)
    (.ray 18499176870130621373 13204995136207 554128358180682))
    (.fork 6 (.ray 18501083959476070509 8867572401787 593474589668709)
    (.ray 18502593111995245590 6800106921809 637564057162747)))
theorem signTop17hlll_ok : signTop17hlll.valid 7 signTop17g = true := by decide +kernel

def signTop17hllrl : Hull :=
  (.fork 13 (.ray 18504959419506344888 4988981645059 262114969470011)
    (.ray 18506949353259752538 3825805652346 150422393956503))
theorem signTop17hllrl_ok : signTop17hllrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hllrr : Hull :=
  (.fork 25 (.ray 18508613874973491022 3100647849401 135209459596403)
    (.fork 34 (.ray 18510530276086825980 2485296892229 137767783851786)
    (.ray 18512526061773298682 2014224235172 160256624102275)))
theorem signTop17hllrr_ok : signTop17hllrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hllr := Hull.fork 18 signTop17hllrl signTop17hllrr
theorem signTop17hllr_ok : signTop17hllr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hllrl_ok, signTop17hllrr_ok⟩

def signTop17hll := Hull.fork 9 signTop17hlll signTop17hllr
theorem signTop17hll_ok : signTop17hll.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hlll_ok, signTop17hllr_ok⟩

def signTop17hlrl : Hull :=
  (.fork 76 (.fork 59 (.ray 18514515139142543979 1668955566015 154508873996155)
    (.ray 18516727024617392978 1382871198100 82441812584231))
    (.fork 97 (.ray 18518786655599934723 1171456335189 65877084938601)
    (.ray 18520848336766621173 1003400210318 72358564715484)))
theorem signTop17hlrl_ok : signTop17hlrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hlrrl : Hull :=
  (.fork 150 (.ray 18522771270061916621 878677866564 93860646176167)
    (.ray 18523876376939502839 822256729417 56051634318056))
theorem signTop17hlrrl_ok : signTop17hlrrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hlrrr : Hull :=
  (.fork 193 (.ray 18525029510224213190 769458472552 72531979665617)
    (.fork 210 (.ray 18527762450413216392 659072617560 58446235797319)
    (.ray 18529091746714750975 609968362142 46151605065442)))
theorem signTop17hlrrr_ok : signTop17hlrrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hlrr := Hull.fork 174 signTop17hlrrl signTop17hlrrr
theorem signTop17hlrr_ok : signTop17hlrr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hlrrl_ok, signTop17hlrrr_ok⟩

def signTop17hlr := Hull.fork 123 signTop17hlrl signTop17hlrr
theorem signTop17hlr_ok : signTop17hlr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hlrl_ok, signTop17hlrr_ok⟩

def signTop17hl := Hull.fork 45 signTop17hll signTop17hlr
theorem signTop17hl_ok : signTop17hl.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hll_ok, signTop17hlr_ok⟩

def signTop17hrll : Hull :=
  (.fork 303 (.fork 268 (.ray 18530286504020591007 570801438830 45248111987343)
    (.ray 18531736772109999877 528273834286 52680708057841))
    (.fork 335 (.ray 18533032471286631329 494352631091 60417113460824)
    (.ray 18534397819779964962 462609555887 46812076243931)))
theorem signTop17hrll_ok : signTop17hrll.valid 7 signTop17g = true := by decide +kernel

def signTop17hrlrl : Hull :=
  (.fork 411 (.ray 18535809023562656229 432904748026 36542772580096)
    (.ray 18537266921046799332 405107327505 33960507166607))
theorem signTop17hrlrl_ok : signTop17hrlrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hrlrr : Hull :=
  (.fork 506 (.ray 18538777924766569189 379094818308 32973494853487)
    (.fork 562 (.ray 18540345667463128958 354752608781 37527239079838)
    (.ray 18541981845429107312 331973446638 38754638038978)))
theorem signTop17hrlrr_ok : signTop17hrlrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hrlr := Hull.fork 455 signTop17hrlrl signTop17hrlrr
theorem signTop17hrlr_ok : signTop17hrlr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrlrl_ok, signTop17hrlrr_ok⟩

def signTop17hrl := Hull.fork 371 signTop17hrll signTop17hrlr
theorem signTop17hrl_ok : signTop17hrl.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrll_ok, signTop17hrlr_ok⟩

def signTop17hrrl : Hull :=
  (.fork 745 (.fork 681 (.ray 18543404001144880092 314112200626 31492261642615)
    (.ray 18544870719004201647 297211947465 26735529036595))
    (.fork 814 (.ray 18546384995637313630 281220982629 25826391605341)
    (.ray 18547950120643177949 266090383464 27840556578635)))
theorem signTop17hrrl_ok : signTop17hrrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hrrrl : Hull :=
  (.fork 973 (.ray 18549570372256343503 251773859510 29730095886159)
    (.ray 18551251013544048084 238227610888 28489274330715))
theorem signTop17hrrrl_ok : signTop17hrrrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hrrrr : Hull :=
  (.fork 1202 (.ray 18552994226144402950 225410194290 23550115675168)
    (.fork 1390 (.ray 18555908386282600609 206321214751 22541219309453)
    (.ray 18558999065212234082 188848795372 22216379742009)))
theorem signTop17hrrrr_ok : signTop17hrrrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hrrr := Hull.fork 1063 signTop17hrrrl signTop17hrrrr
theorem signTop17hrrr_ok : signTop17hrrr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrrrl_ok, signTop17hrrrr_ok⟩

def signTop17hrr := Hull.fork 889 signTop17hrrl signTop17hrrr
theorem signTop17hrr_ok : signTop17hrr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrrl_ok, signTop17hrrr_ok⟩

def signTop17hr := Hull.fork 624 signTop17hrl signTop17hrr
theorem signTop17hr_ok : signTop17hr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrl_ok, signTop17hrr_ok⟩

def signTop17h := Hull.fork 240 signTop17hl signTop17hr
theorem signTop17h_ok : signTop17h.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hl_ok, signTop17hr_ok⟩

def signTop17face := curve 7 1 signTop17f signTop17h

def signTop17 := row signTop17face 1501
theorem signTop17cdf1 : segment (cdf 7 signTop17g) signTop17f 1 1 = true := by decide +kernel

def signTop18g := grid Nat.mul 18446798701602677395 1501 signTop16 signTop17

def signTop18f (_ : ℕ) := 18604748102564247805

def signTop18hllll : Hull :=
  (.fork 2 (.ray 18608183469886154548 17483008871121 863136731458145)
    (.ray 18610857822884947563 12271495968668 806585856304300))
theorem signTop18hllll_ok : signTop18hllll.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllrl : Hull :=
  (.ray 18614681597538504138 8240698149296 876122735539796)
theorem signTop18hlllrl_ok : signTop18hlllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllrr : Hull :=
  (.fork 11 (.ray 18618838521317710033 5784227123807 937712117748023)
    (.ray 18623745984059207964 4150821767497 510528328824798))
theorem signTop18hlllrr_ok : signTop18hlllrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllr := Hull.fork 7 signTop18hlllrl signTop18hlllrr
theorem signTop18hlllr_ok : signTop18hlllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlllrl_ok, signTop18hlllrr_ok⟩

def signTop18hlll := Hull.fork 4 signTop18hllll signTop18hlllr
theorem signTop18hlll_ok : signTop18hlll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllll_ok, signTop18hlllr_ok⟩

def signTop18hllrl : Hull :=
  (.fork 23 (.ray 18628059257319758606 3148048216281 261312772179782)
    (.ray 18632436307558793081 2414083978768 187398289693417))
theorem signTop18hllrl_ok : signTop18hllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrrl : Hull :=
  (.ray 18637239559868582505 1851242756196 182508492279725)
theorem signTop18hllrrl_ok : signTop18hllrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrrr : Hull :=
  (.fork 68 (.ray 18642159492388824586 1451382182573 204925341304619)
    (.ray 18646902687809018022 1176281665091 213131196219388))
theorem signTop18hllrrr_ok : signTop18hllrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrr := Hull.fork 49 signTop18hllrrl signTop18hllrrr
theorem signTop18hllrr_ok : signTop18hllrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllrrl_ok, signTop18hllrrr_ok⟩

def signTop18hllr := Hull.fork 34 signTop18hllrl signTop18hllrr
theorem signTop18hllr_ok : signTop18hllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllrl_ok, signTop18hllrr_ok⟩

def signTop18hll := Hull.fork 16 signTop18hlll signTop18hllr
theorem signTop18hll_ok : signTop18hll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlll_ok, signTop18hllr_ok⟩

def signTop18hlrll : Hull :=
  (.fork 125 (.ray 18651999559961062973 963927957026 99150378115798)
    (.ray 18657536720806328936 789910387887 99578127881823))
theorem signTop18hlrll_ok : signTop18hlrll.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlrl : Hull :=
  (.ray 18663523419157844232 640187758602 83124000488112)
theorem signTop18hlrlrl_ok : signTop18hlrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlrr : Hull :=
  (.fork 266 (.ray 18668903721267945534 536349686423 115441539037181)
    (.ray 18674873817972747974 449354087548 56880770160144))
theorem signTop18hlrlrr_ok : signTop18hlrlrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlr := Hull.fork 204 signTop18hlrlrl signTop18hlrlrr
theorem signTop18hlrlr_ok : signTop18hlrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrlrl_ok, signTop18hlrlrr_ok⟩

def signTop18hlrl := Hull.fork 156 signTop18hlrll signTop18hlrlr
theorem signTop18hlrl_ok : signTop18hlrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrll_ok, signTop18hlrlr_ok⟩

def signTop18hlrrl : Hull :=
  (.fork 436 (.ray 18680888790304497547 380656342633 55337952381192)
    (.ray 18686959768435549451 326047708978 70070043132462))
theorem signTop18hlrrl_ok : signTop18hlrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrrl : Hull :=
  (.ray 18693563726779456153 279273183247 48714782153467)
theorem signTop18hlrrrl_ok : signTop18hlrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrrr : Hull :=
  (.fork 814 (.ray 18700172039634240392 241869455014 38668365315659)
    (.ray 18703917583262605093 223848952902 45487028653059))
theorem signTop18hlrrrr_ok : signTop18hlrrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrr := Hull.fork 690 signTop18hlrrrl signTop18hlrrrr
theorem signTop18hlrrr_ok : signTop18hlrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrrrl_ok, signTop18hlrrrr_ok⟩

def signTop18hlrr := Hull.fork 550 signTop18hlrrl signTop18hlrrr
theorem signTop18hlrr_ok : signTop18hlrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrrl_ok, signTop18hlrrr_ok⟩

def signTop18hlr := Hull.fork 342 signTop18hlrl signTop18hlrr
theorem signTop18hlr_ok : signTop18hlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrl_ok, signTop18hlrr_ok⟩

def signTop18hl := Hull.fork 92 signTop18hll signTop18hlr
theorem signTop18hl_ok : signTop18hl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hll_ok, signTop18hlr_ok⟩

def signTop18hrlll : Hull :=
  (.fork 1036 (.ray 18707866034620042506 207171069668 44518168920330)
    (.ray 18711968537870419685 191735773391 33470908026460))
theorem signTop18hrlll_ok : signTop18hrlll.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllrl : Hull :=
  (.ray 18716270434076175317 177450485035 33359538236315)
theorem signTop18hrllrl_ok : signTop18hrllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllrr : Hull :=
  (.fork 1471 (.ray 18720088759159368431 166056140721 31705325557106)
    (.ray 18724738249131946148 153684115347 38675335685209))
theorem signTop18hrllrr_ok : signTop18hrllrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllr := Hull.fork 1309 signTop18hrllrl signTop18hrllrr
theorem signTop18hrllr_ok : signTop18hrllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrllrl_ok, signTop18hrllrr_ok⟩

def signTop18hrll := Hull.fork 1177 signTop18hrlll signTop18hrllr
theorem signTop18hrll_ok : signTop18hrll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlll_ok, signTop18hrllr_ok⟩

def signTop18hrlrl : Hull :=
  (.fork 1827 (.ray 18728916474449794586 143815842935 34210519265460)
    (.ray 18733242988000825412 134581226124 25040837693949))
theorem signTop18hrlrl_ok : signTop18hrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrrl : Hull :=
  (.ray 18737757724309163484 125939576999 26295928775883)
theorem signTop18hrlrrl_ok : signTop18hrlrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrrr : Hull :=
  (.fork 2481 (.ray 18741643605608355777 119163620096 30496669939001)
    (.ray 18746505368588436786 111511957060 27514979446986))
theorem signTop18hrlrrr_ok : signTop18hrlrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrr := Hull.fork 2243 signTop18hrlrrl signTop18hrlrrr
theorem signTop18hrlrr_ok : signTop18hrlrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlrrl_ok, signTop18hrlrrr_ok⟩

def signTop18hrlr := Hull.fork 2042 signTop18hrlrl signTop18hrlrr
theorem signTop18hrlr_ok : signTop18hrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlrl_ok, signTop18hrlrr_ok⟩

def signTop18hrl := Hull.fork 1653 signTop18hrll signTop18hrlr
theorem signTop18hrl_ok : signTop18hrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrll_ok, signTop18hrlr_ok⟩

def signTop18hrrll : Hull :=
  (.fork 3017 (.ray 18750713765366583144 105512252811 23375678603262)
    (.ray 18755946155581281843 98737163198 22435382161074))
theorem signTop18hrrll_ok : signTop18hrrll.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlrl : Hull :=
  (.ray 18760493407525387463 93424784210 23641257475663)
theorem signTop18hrrlrl_ok : signTop18hrrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlrr : Hull :=
  (.fork 4011 (.ray 18765188872209226656 88398228408 20256864358015)
    (.ray 18770073410204890193 83642117578 18562318765561))
theorem signTop18hrrlrr_ok : signTop18hrrlrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlr := Hull.fork 3647 signTop18hrrlrl signTop18hrrlrr
theorem signTop18hrrlr_ok : signTop18hrrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrlrl_ok, signTop18hrrlrr_ok⟩

def signTop18hrrl := Hull.fork 3345 signTop18hrrll signTop18hrrlr
theorem signTop18hrrl_ok : signTop18hrrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrll_ok, signTop18hrrlr_ok⟩

def signTop18hrrrl : Hull :=
  (.fork 4787 (.ray 18775110075607949430 79141900907 21464985652816)
    (.ray 18779309276899942717 75716694094 19079600871108))
theorem signTop18hrrrl_ok : signTop18hrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrrl : Hull :=
  (.ray 18784751145557391318 71642890860 17033876556997)
theorem signTop18hrrrrl_ok : signTop18hrrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrrr : Hull :=
  (.fork 6821 (.ray 18793748153110045127 65575775386 20645076599775)
    (.ray 18803450454194211429 60022456742 14920133887886))
theorem signTop18hrrrrr_ok : signTop18hrrrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrr := Hull.fork 5795 signTop18hrrrrl signTop18hrrrrr
theorem signTop18hrrrr_ok : signTop18hrrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrrrl_ok, signTop18hrrrrr_ok⟩

def signTop18hrrr := Hull.fork 5217 signTop18hrrrl signTop18hrrrr
theorem signTop18hrrr_ok : signTop18hrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrrl_ok, signTop18hrrrr_ok⟩

def signTop18hrr := Hull.fork 4375 signTop18hrrl signTop18hrrr
theorem signTop18hrr_ok : signTop18hrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrl_ok, signTop18hrrr_ok⟩

def signTop18hr := Hull.fork 2738 signTop18hrl signTop18hrr
theorem signTop18hr_ok : signTop18hr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrl_ok, signTop18hrr_ok⟩

def signTop18h := Hull.fork 925 signTop18hl signTop18hr
theorem signTop18h_ok : signTop18h.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hl_ok, signTop18hr_ok⟩

def signTop18face := curve 8 1 signTop18f signTop18h

def signTop18 := row signTop18face 7260
theorem signTop18cdf1 : segment (cdf 8 signTop18g) signTop18f 1 1 = true := by decide +kernel
theorem signTop18mono1 : segment signTop18face (later signTop18face) 2500 1 = true := by decide +kernel
theorem signTop18mono2501 : segment signTop18face (later signTop18face) 2500 2501 = true := by decide +kernel
theorem signTop18mono5001 : segment signTop18face (later signTop18face) 2259 5001 = true := by decide +kernel
theorem troot0 : sparseTest 18446798701602677395 14520 signTop8face signTop18face topStep (ur (2^19)) 1441 topLimit = true := by decide +kernel

theorem signTop8_major : Major 7260 signTop8 signTop8face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok signTop8mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok signTop8mono2501 i (by omega) b
  · exact segment_ok signTop8mono5001 i (by omega) he

theorem signTop18_major : Major 7260 signTop18 signTop18face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok signTop18mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok signTop18mono2501 i (by omega) b
  · exact segment_ok signTop18mono5001 i (by omega) he

theorem signTop_bound {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ (18446798701602677395 : ℕ))
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18)) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ topLimit / S := by
  have bal8 := bal.2.1
  have bal18 := bal.2.2
  have bal16 := bal18.2.1
  have bal17 := bal18.2.2
  have bal15 := bal17.2.1
  have bal12 := bal16.2.1
  have bal14 := bal15.2.1
  have bal13 := bal14.2.1
  have bal9 := bal13.2.1
  have bal5 := bal12.2.1
  have bal11 := bal12.2.2
  have bal4 := bal11.2.1
  have bal10 := bal11.2.2
  have bal3 := bal10.2.1
  have bal1 := bal9.2.1
  have bal7 := bal8.2.1
  have bal6 := bal7.2.1
  have bal2 := bal3.2.1

  have len : 5 < t0.length := by rw [t0,List.length_replicate]; decide
  have bd0 : Bd π res z shapeTop0 t0 := by
    intro j hj
    rw [shapeTop0, Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have v1 : Bounds 0 5 12 z signTop0 signTop0 signTop1 := zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have bd1 := v1.join hz t0_tb t0_tb len len rfl rfl bal1 bd0 bd0
  have v2 : Bounds 0 12 114 z signTop1 signTop1 signTop2 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd2 := v2.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal2 bd1 bd1
  have v3 : Bounds 4 114 120 z signTop2 signTop2 signTop3 := by
    refine curve_ok hz hu v2.1 v2.1 (by decide) v2.2.1 v2.2.1 signTop3h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop3cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop3cdf33 i (by omega) h33
    exact segment_ok signTop3cdf65 i (by omega) (by omega)
  have bd3 := v3.join hz v2.1 v2.1 v2.2.1 v2.2.1 rfl rfl bal3 bd2 bd2
  have v4 : Bounds 4 120 158 z signTop3 signTop3 signTop4 := by
    refine curve_ok hz hu v3.1 v3.1 (by decide) v3.2.1 v3.2.1 signTop4h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop4cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop4cdf33 i (by omega) h33
    exact segment_ok signTop4cdf65 i (by omega) (by omega)
  have bd4 := v4.join hz v3.1 v3.1 v3.2.1 v3.2.1 rfl rfl bal4 bd3 bd3
  have v5 : Bounds 5 158 208 z signTop4 signTop4 signTop5 := by
    refine curve_ok hz hu v4.1 v4.1 (by decide) v4.2.1 v4.2.1 signTop5h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop5cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop5cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop5cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop5cdf97 i (by omega) h97
    exact segment_ok signTop5cdf129 i (by omega) (by omega)
  have bd5 := v5.join hz v4.1 v4.1 v4.2.1 v4.2.1 rfl rfl bal5 bd4 bd4
  have v6 : Bounds 5 208 546 z signTop5 signTop5 signTop6 := by
    refine curve_ok hz hu v5.1 v5.1 (by decide) v5.2.1 v5.2.1 signTop6h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop6cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop6cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop6cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop6cdf97 i (by omega) h97
    exact segment_ok signTop6cdf129 i (by omega) (by omega)
  have bd6 := v6.join hz v5.1 v5.1 v5.2.1 v5.2.1 rfl rfl bal6 bd5 bd5
  have v7 : Bounds 7 546 1501 z signTop6 signTop6 signTop7 := by
    refine curve_ok hz hu v6.1 v6.1 (by decide) v6.2.1 v6.2.1 signTop7h_ok ?_
    intro i hi he
    exact segment_ok signTop7cdf1 i (by omega) (by omega)
  have bd7 := v7.join hz v6.1 v6.1 v6.2.1 v6.2.1 rfl rfl bal7 bd6 bd6
  have v8 : Bounds 8 1501 7260 z signTop7 signTop7 signTop8 := by
    refine curve_ok hz hu v7.1 v7.1 (by decide) v7.2.1 v7.2.1 signTop8h_ok ?_
    intro i hi he
    exact segment_ok signTop8cdf1 i (by omega) (by omega)
  have bd8 := v8.join hz v7.1 v7.1 v7.2.1 v7.2.1 rfl rfl bal8 bd7 bd7
  have v9 : Bounds 0 12 120 z signTop1 signTop1 signTop9 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd9 := v9.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal9 bd1 bd1
  have v10 : Bounds 4 120 158 z signTop3 signTop9 signTop10 := by
    refine curve_ok hz hu v3.1 v9.1 (by decide) v3.2.1 v9.2.1 signTop10h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop10cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop10cdf33 i (by omega) h33
    exact segment_ok signTop10cdf65 i (by omega) (by omega)
  have bd10 := v10.join hz v3.1 v9.1 v3.2.1 v9.2.1 rfl rfl bal10 bd3 bd9
  have v11 : Bounds 5 158 208 z signTop4 signTop10 signTop11 := by
    refine curve_ok hz hu v4.1 v10.1 (by decide) v4.2.1 v10.2.1 signTop11h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop11cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop11cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop11cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop11cdf97 i (by omega) h97
    exact segment_ok signTop11cdf129 i (by omega) (by omega)
  have bd11 := v11.join hz v4.1 v10.1 v4.2.1 v10.2.1 rfl rfl bal11 bd4 bd10
  have v12 : Bounds 5 208 546 z signTop5 signTop11 signTop12 := by
    refine curve_ok hz hu v5.1 v11.1 (by decide) v5.2.1 v11.2.1 signTop12h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop12cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop12cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop12cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop12cdf97 i (by omega) h97
    exact segment_ok signTop12cdf129 i (by omega) (by omega)
  have bd12 := v12.join hz v5.1 v11.1 v5.2.1 v11.2.1 rfl rfl bal12 bd5 bd11
  have v13 : Bounds 4 120 158 z signTop9 signTop9 signTop13 := by
    refine curve_ok hz hu v9.1 v9.1 (by decide) v9.2.1 v9.2.1 signTop13h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop13cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop13cdf33 i (by omega) h33
    exact segment_ok signTop13cdf65 i (by omega) (by omega)
  have bd13 := v13.join hz v9.1 v9.1 v9.2.1 v9.2.1 rfl rfl bal13 bd9 bd9
  have v14 : Bounds 5 158 208 z signTop13 signTop13 signTop14 := by
    refine curve_ok hz hu v13.1 v13.1 (by decide) v13.2.1 v13.2.1 signTop14h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop14cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop14cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop14cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop14cdf97 i (by omega) h97
    exact segment_ok signTop14cdf129 i (by omega) (by omega)
  have bd14 := v14.join hz v13.1 v13.1 v13.2.1 v13.2.1 rfl rfl bal14 bd13 bd13
  have v15 : Bounds 5 208 546 z signTop14 signTop14 signTop15 := by
    refine curve_ok hz hu v14.1 v14.1 (by decide) v14.2.1 v14.2.1 signTop15h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop15cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop15cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop15cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop15cdf97 i (by omega) h97
    exact segment_ok signTop15cdf129 i (by omega) (by omega)
  have bd15 := v15.join hz v14.1 v14.1 v14.2.1 v14.2.1 rfl rfl bal15 bd14 bd14
  have v16 : Bounds 7 546 1501 z signTop12 signTop15 signTop16 := by
    refine curve_ok hz hu v12.1 v15.1 (by decide) v12.2.1 v15.2.1 signTop16h_ok ?_
    intro i hi he
    exact segment_ok signTop16cdf1 i (by omega) (by omega)
  have bd16 := v16.join hz v12.1 v15.1 v12.2.1 v15.2.1 rfl rfl bal16 bd12 bd15
  have v17 : Bounds 7 546 1501 z signTop15 signTop15 signTop17 := by
    refine curve_ok hz hu v15.1 v15.1 (by decide) v15.2.1 v15.2.1 signTop17h_ok ?_
    intro i hi he
    exact segment_ok signTop17cdf1 i (by omega) (by omega)
  have bd17 := v17.join hz v15.1 v15.1 v15.2.1 v15.2.1 rfl rfl bal17 bd15 bd15
  have v18 : Bounds 8 1501 7260 z signTop16 signTop17 signTop18 := by
    refine curve_ok hz hu v16.1 v17.1 (by decide) v16.2.1 v17.2.1 signTop18h_ok ?_
    intro i hi he
    exact segment_ok signTop18cdf1 i (by omega) (by omega)
  have bd18 := v18.join hz v16.1 v17.1 v16.2.1 v17.2.1 rfl rfl bal18 bd16 bd17
  exact top_join hz hu bal v8.1 v18.1 v8.2.1 v18.2.1 bd8 bd18
    signTop8_major signTop18_major troot0

/-! Top tree at the key generation rate. -/

def keyTop0 := t0

def keyTop1 := zeroRow 18447261662779191468 5 12 keyTop0 keyTop0

def keyTop2 := zeroRow 18447261662779191468 12 114 keyTop1 keyTop1

def keyTop3g := grid Nat.mul 18447261662779191468 114 keyTop2 keyTop2

def keyTop3f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 465535179170843405351434195 + x*(0 + x*(1213942082230816178379309966 + x*(0 + x*(199829794855081774623779432 + x*(0 + x*(4265481247555125191366173 + x*(0 + x*(13066652840193761702900 + x*(0 + x*(2862824238486902243))))))))))
  let v := 0 + x*(1183831539027192368225124222 + x*(0 + x*(595277137873766979013568878 + x*(0 + x*(33983649933007081799895426 + x*(0 + x*(298415327324926322908610 + x*(0 + x*(301698251366871285804)))))))))
  S + 3969760168547 + (a - v) / d

def keyTop3f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 228586359424994548571272273588338 + x*(60193243699047185434682426031646 + x*(3549983899866714219654771765617 + x*(868839939717040167106241947309 + x*(0 + x*(4898428073412293550651277515 + x*(0 + x*(4724765701287959529332120 + x*(0 + x*(488066238414495492252)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(57565486890753357500695942147 + x*(0 + x*(189369769896080422011967166 + x*(0 + x*(66386695645357550031260 + x*(0 + x*(1378927729476331595))))))))))
  S + 15880712712425 + (a - v) / d

def keyTop3f (x : ℕ) := cond (Nat.ble x 20) (keyTop3f0 (x-0)) (keyTop3f1 (x-20))

def keyTop3hl : Hull :=
  (.fork 91 (.fork 85 (.ray 18484841735032912116 19042784553454 253634511745687)
    (.ray 18485662769168767973 18421259848037 273194135189229))
    (.fork 97 (.ray 18486505725640358743 17820020671679 297712585511306)
    (.ray 18487390600178236862 17238404938570 310310470607448)))
theorem keyTop3hl_ok : keyTop3hl.valid 4 keyTop3g = true := by decide +kernel

def keyTop3hr : Hull :=
  (.fork 114 (.fork 109 (.ray 18488345197448687542 16675772172273 273144408536563)
    (.ray 18489575631152320584 15954056269629 296514968838544))
    (.fork 117 (.ray 18492080790583298436 14602978716740 251701949647476)
    (.ray 18494134215664492030 13514982678577 228356279987014)))
theorem keyTop3hr_ok : keyTop3hr.valid 4 keyTop3g = true := by decide +kernel

def keyTop3h := Hull.fork 102 keyTop3hl keyTop3hr
theorem keyTop3h_ok : keyTop3h.valid 4 keyTop3g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop3hl_ok, keyTop3hr_ok⟩

def keyTop3face := curve 4 80 keyTop3f keyTop3h

def keyTop3 := row keyTop3face 120
theorem keyTop3cdf1 : segment (cdf 4 keyTop3g) keyTop3f 32 1 = true := by decide +kernel
theorem keyTop3cdf33 : segment (cdf 4 keyTop3g) keyTop3f 32 33 = true := by decide +kernel
theorem keyTop3cdf65 : segment (cdf 4 keyTop3g) keyTop3f 16 65 = true := by decide +kernel

def keyTop4g := grid Nat.mul 18447261662779191468 120 keyTop3 keyTop3

def keyTop4f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 696514419155353004157518400 + x*(0 + x*(1764052580358675481432144167 + x*(0 + x*(275407475502512098538975735 + x*(0 + x*(5643943409346704122150854 + x*(0 + x*(18440515064006865397506 + x*(0 + x*(5054960273012939923))))))))))
  let v := 0 + x*(1709470190932620639564652976 + x*(0 + x*(761799891561657819307859350 + x*(0 + x*(41629634672511678883826540 + x*(0 + x*(394108592394267350725091 + x*(0 + x*(467102007491217861015)))))))))
  S + 8558803894757 + (a - v) / d

def keyTop4f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 560416971238971950977210053558922 + x*(133466372679681010427640883853650 + x*(13230339488232396971488863681045 + x*(708907739580364119312116127632 + x*(24202233220932212804736437569 + x*(274471758796048624320376412 + x*(18054335262493386702406268 + x*(0 + x*(8381522852344133143958 + x*(0 + x*(307912189074203513))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(400263883640427522904186 + x*(0 + x*(78617766194640932720)))))))))
  S + 347743595513 + (a - v) / d

def keyTop4f (x : ℕ) := cond (Nat.ble x 20) (keyTop4f0 (x-0)) (keyTop4f1 (x-20))

def keyTop4hll : Hull :=
  (.fork 85 (.ray 18544713840246015709 25847864430872 321055411208714)
    (.fork 91 (.ray 18546249987853809637 24729186709899 297503400961946)
    (.ray 18547398880494742857 23922067328700 309586273059706)))
theorem keyTop4hll_ok : keyTop4hll.valid 4 keyTop4g = true := by decide +kernel

def keyTop4hlr : Hull :=
  (.fork 101 (.ray 18548600022617516445 23141290977022 290637596731269)
    (.fork 106 (.ray 18549811623433747903 22385997862347 285259555121262)
    (.ray 18551029904261068685 21655356254350 298415486412421)))
theorem keyTop4hlr_ok : keyTop4hlr.valid 4 keyTop4g = true := by decide +kernel

def keyTop4hl := Hull.fork 95 keyTop4hll keyTop4hlr
theorem keyTop4hl_ok : keyTop4hl.valid 4 keyTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop4hll_ok, keyTop4hlr_ok⟩

def keyTop4hrl : Hull :=
  (.fork 118 (.ray 18552273187170229646 20948561568998 312801725475351)
    (.fork 125 (.ray 18553529940423504598 20264835482535 341636964098517)
    (.ray 18554841025767290331 19603425074395 345142547157708)))
theorem keyTop4hrl_ok : keyTop4hrl.valid 4 keyTop4g = true := by decide +kernel

def keyTop4hrr : Hull :=
  (.fork 146 (.fork 138 (.ray 18556245251547465715 18963601998083 277815113758470)
    (.ray 18557616473109160685 18344661679118 270958960162022))
    (.fork 155 (.ray 18559047967483251441 17745922539152 233059624549670)
    (.ray 18560475178615613399 17166725245418 234316356636914)))
theorem keyTop4hrr_ok : keyTop4hrr.valid 4 keyTop4g = true := by decide +kernel

def keyTop4hr := Hull.fork 131 keyTop4hrl keyTop4hrr
theorem keyTop4hr_ok : keyTop4hr.valid 4 keyTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop4hrl_ok, keyTop4hrr_ok⟩

def keyTop4h := Hull.fork 112 keyTop4hl keyTop4hr
theorem keyTop4h_ok : keyTop4h.valid 4 keyTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop4hl_ok, keyTop4hr_ok⟩

def keyTop4face := curve 4 80 keyTop4f keyTop4h

def keyTop4 := row keyTop4face 158
theorem keyTop4cdf1 : segment (cdf 4 keyTop4g) keyTop4f 32 1 = true := by decide +kernel
theorem keyTop4cdf33 : segment (cdf 4 keyTop4g) keyTop4f 32 33 = true := by decide +kernel
theorem keyTop4cdf65 : segment (cdf 4 keyTop4g) keyTop4f 16 65 = true := by decide +kernel

def keyTop5g := grid Nat.mul 18447261662779191468 158 keyTop4 keyTop4

def keyTop5f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 469396741891294630445641427 + x*(0 + x*(1390364701044229643086504370 + x*(0 + x*(235201707007053965820956656 + x*(0 + x*(4112108350134550647266469 + x*(0 + x*(11694926864922359673577 + x*(0 + x*(3124279717144648714))))))))))
  let v := 0 + x*(1074100955535125819498008763 + x*(0 + x*(341990268478640820673741164 + x*(0 + x*(19252442733313763759755470 + x*(0 + x*(239124210000561755816451 + x*(0 + x*(290475724860290629155)))))))))
  S + 4221925708820 + (a - v) / d

def keyTop5f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1358244278066748556756121003531119 + x*(318230973771886812745442964573510 + x*(30970687491760067992271496109641 + x*(1626705082320762269296700376055 + x*(51857114280231835376677921425 + x*(952131618589200152506717436 + x*(13330302515975498892929598 + x*(48964950953268283167340 + x*(746273393541572835915 + x*(0 + x*(8907136824437853))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2465761630804594830)))))))))
  S + 750199252956 + (a - v) / d

def keyTop5f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1918844952055043761698482921330449 + x*(436104815408066259319708769044032 + x*(41033884442613688168583903370194 + x*(2063953794621687024036260899482 + x*(65938325107484591697391659266 + x*(891037886472047613489020084 + x*(26125944472155904931560843 + x*(0 + x*(0 + x*(210538110090818540948)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(111530053857592162278166 + x*(4003449550220628452365 + x*(0 + x*(2057786224678866711))))))))))
  S + 3409680411425 + (a - v) / d

def keyTop5f (x : ℕ) := cond (Nat.ble x 20) (keyTop5f0 (x-0)) (cond (Nat.ble x 120) (keyTop5f1 (x-20)) (keyTop5f2 (x-120)))

def keyTop5hl : Hull :=
  (.fork 173 (.ray 18702025297165492067 14593705180362 371776613145297)
    (.ray 18702823694149032296 14433174423378 426775876318963))
theorem keyTop5hl_ok : keyTop5hl.valid 5 keyTop5g = true := by decide +kernel

def keyTop5hr : Hull :=
  (.fork 200 (.ray 18704685720218533765 14117391000169 403915881129292)
    (.fork 207 (.ray 18708571324996591196 13506400067730 420467268683915)
    (.ray 18717033965780837181 12226614914237 430677306987820)))
theorem keyTop5hr_ok : keyTop5hr.valid 5 keyTop5g = true := by decide +kernel

def keyTop5h := Hull.fork 186 keyTop5hl keyTop5hr
theorem keyTop5h_ok : keyTop5h.valid 5 keyTop5g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop5hl_ok, keyTop5hr_ok⟩

def keyTop5face := curve 5 160 keyTop5f keyTop5h

def keyTop5 := row keyTop5face 208
theorem keyTop5cdf1 : segment (cdf 5 keyTop5g) keyTop5f 32 1 = true := by decide +kernel
theorem keyTop5cdf33 : segment (cdf 5 keyTop5g) keyTop5f 32 33 = true := by decide +kernel
theorem keyTop5cdf65 : segment (cdf 5 keyTop5g) keyTop5f 32 65 = true := by decide +kernel
theorem keyTop5cdf97 : segment (cdf 5 keyTop5g) keyTop5f 32 97 = true := by decide +kernel
theorem keyTop5cdf129 : segment (cdf 5 keyTop5g) keyTop5f 32 129 = true := by decide +kernel

def keyTop6g := grid Nat.mul 18447261662779191468 208 keyTop5 keyTop5

def keyTop6f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 825266017958875970053783138 + x*(0 + x*(2671711291044780308457258835 + x*(0 + x*(459808110837299813282830683 + x*(0 + x*(7469198868374782983008446 + x*(0 + x*(20470760100854553628309 + x*(0 + x*(5472068325283644694))))))))))
  let v := 0 + x*(1782636032516062747201755558 + x*(0 + x*(437259746265383729054372088 + x*(0 + x*(27653200699964759276201107 + x*(0 + x*(412661503645989520346915 + x*(0 + x*(508265356681162067610)))))))))
  S + 7383414406581 + (a - v) / d

def keyTop6f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 3017012594561875369383680621653096 + x*(697699501281718693166909606180541 + x*(66829548498421864577078943291002 + x*(3453977857568905635960990788269 + x*(107143152459118538697303441194 + x*(1965166547741826228892621670 + x*(24884559774626612691838307 + x*(119997277439084044680988 + x*(1078779008583312469624 + x*(0 + x*(10673651094340801))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2664718232827507782)))))))))
  S + 921232214342 + (a - v) / d

def keyTop6f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 3793123337615800208025092746446649 + x*(860070290129493882524071985374970 + x*(80568264447197865948197720326406 + x*(4064453943022605508613298827909 + x*(122663166602737328803518732840 + x*(2287640273983683024936703153 + x*(14668012182746621239599877 + x*(1017329028726645631542564 + x*(0 + x*(631354689980441945407)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(31991588713653816786511 + x*(0 + x*(4678264159388086940))))))))))
  S + 4599579102856 + (a - v) / d

def keyTop6f (x : ℕ) := cond (Nat.ble x 20) (keyTop6f0 (x-0)) (cond (Nat.ble x 120) (keyTop6f1 (x-20)) (keyTop6f2 (x-120)))

def keyTop6hlll : Hull :=
  (.fork 169 (.ray 18992908466923659581 18003553575896 432339690699011)
    (.fork 178 (.ray 18996079567594210835 17415947635110 417021675378216)
    (.ray 19000338946139342311 16662197449630 439306806404301)))
theorem keyTop6hlll_ok : keyTop6hlll.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hllr : Hull :=
  (.fork 202 (.ray 19004668655621757268 15941069051607 480105482449990)
    (.fork 212 (.ray 19007973925709477740 15420779163407 514214101477590)
    (.ray 19011384786616904123 14917470668793 492996397922422)))
theorem keyTop6hllr_ok : keyTop6hllr.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hll := Hull.fork 190 keyTop6hlll keyTop6hllr
theorem keyTop6hll_ok : keyTop6hll.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hlll_ok, keyTop6hllr_ok⟩

def keyTop6hlrl : Hull :=
  (.fork 233 (.ray 19014871733615486017 14430589323423 441087905375916)
    (.fork 244 (.ray 19018401103310244506 13959598972560 393253406999279)
    (.ray 19021975821454007673 13503980960666 349861073623858)))
theorem keyTop6hlrl_ok : keyTop6hlrl.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hlrr : Hull :=
  (.fork 268 (.ray 19025582692708573994 13063233560254 327460677039724)
    (.fork 282 (.ray 19029211360630411261 12636871419384 338448014603455)
    (.ray 19032897936234756367 12224425027194 349102800175411)))
theorem keyTop6hlrr_ok : keyTop6hlrr.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hlr := Hull.fork 256 keyTop6hlrl keyTop6hlrr
theorem keyTop6hlr_ok : keyTop6hlr.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hlrl_ok, keyTop6hlrr_ok⟩

def keyTop6hl := Hull.fork 222 keyTop6hll keyTop6hlr
theorem keyTop6hl_ok : keyTop6hl.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hll_ok, keyTop6hlr_ok⟩

def keyTop6hrll : Hull :=
  (.fork 311 (.ray 19036647522055812419 11825440196872 357577503639010)
    (.fork 327 (.ray 19040438379805891427 11439477565505 387526050361963)
    (.ray 19044309016087020318 11066112110255 402791717690930)))
theorem keyTop6hrll_ok : keyTop6hrll.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hrlr : Hull :=
  (.fork 360 (.ray 19048332097021163116 10704932680318 325064491884275)
    (.fork 378 (.ray 19052374404855773904 10355541544165 289352520331750)
    (.ray 19056443828174684987 10017553951562 292433602715834)))
theorem keyTop6hrlr_ok : keyTop6hrlr.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hrl := Hull.fork 343 keyTop6hrll keyTop6hrlr
theorem keyTop6hrl_ok : keyTop6hrl.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hrll_ok, keyTop6hrlr_ok⟩

def keyTop6hrrl : Hull :=
  (.fork 419 (.ray 19060600090216022701 9690597709881 279671011872323)
    (.fork 441 (.ray 19064820392814627119 9374312774238 281448317626658)
    (.ray 19069095321968386013 9068350851015 315588133379670)))
theorem keyTop6hrrl_ok : keyTop6hrrl.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hrrr : Hull :=
  (.fork 493 (.ray 19073494774709132229 8772375014315 322572548357742)
    (.fork 521 (.ray 19078051502844663269 8486059334942 269026786897780)
    (.ray 19082690170633770462 8209088521482 243440986434321)))
theorem keyTop6hrrr_ok : keyTop6hrrr.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hrr := Hull.fork 466 keyTop6hrrl keyTop6hrrr
theorem keyTop6hrr_ok : keyTop6hrr.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hrrl_ok, keyTop6hrrr_ok⟩

def keyTop6hr := Hull.fork 398 keyTop6hrl keyTop6hrr
theorem keyTop6hr_ok : keyTop6hr.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hrl_ok, keyTop6hrr_ok⟩

def keyTop6h := Hull.fork 296 keyTop6hl keyTop6hr
theorem keyTop6h_ok : keyTop6h.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hl_ok, keyTop6hr_ok⟩

def keyTop6face := curve 5 160 keyTop6f keyTop6h

def keyTop6 := row keyTop6face 546
theorem keyTop6cdf1 : segment (cdf 5 keyTop6g) keyTop6f 32 1 = true := by decide +kernel
theorem keyTop6cdf33 : segment (cdf 5 keyTop6g) keyTop6f 32 33 = true := by decide +kernel
theorem keyTop6cdf65 : segment (cdf 5 keyTop6g) keyTop6f 32 65 = true := by decide +kernel
theorem keyTop6cdf97 : segment (cdf 5 keyTop6g) keyTop6f 32 97 = true := by decide +kernel
theorem keyTop6cdf129 : segment (cdf 5 keyTop6g) keyTop6f 32 129 = true := by decide +kernel

def keyTop7g := grid Nat.mul 18447261662779191468 546 keyTop6 keyTop6

def keyTop7f (_ : ℕ) := 19373220656161449464

def keyTop7hlll : Hull :=
  (.fork 3 (.fork 2 (.ray 19393490881028278052 221113704859292 6486157195126239)
    (.ray 19408144044461437022 158673502885850 6425660660300979))
    (.fork 5 (.ray 19420477056935855354 125784327709794 6648954838353878)
    (.ray 19440267510125178042 91268095721528 7134413408246456)))
theorem keyTop7hlll_ok : keyTop7hlll.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hllrl : Hull :=
  (.fork 10 (.ray 19458266559499717190 72350429358986 5808666874269677)
    (.ray 19483284845453174173 54268109706286 2788409077877033))
theorem keyTop7hllrl_ok : keyTop7hllrl.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hllrr : Hull :=
  (.fork 19 (.ray 19504750427092456776 42546428471381 1691331258798559)
    (.fork 25 (.ray 19524223796478330351 34482016058129 1500775755096703)
    (.ray 19542971952456227144 28571274053178 1518490923106669)))
theorem keyTop7hllrr_ok : keyTop7hllrr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hllr := Hull.fork 14 keyTop7hllrl keyTop7hllrr
theorem keyTop7hllr_ok : keyTop7hllr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hllrl_ok, keyTop7hllrr_ok⟩

def keyTop7hll := Hull.fork 7 keyTop7hlll keyTop7hllr
theorem keyTop7hll_ok : keyTop7hll.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hlll_ok, keyTop7hllr_ok⟩

def keyTop7hlrll : Hull :=
  (.fork 42 (.ray 19563084180021629211 23673723127025 1742172899158353)
    (.ray 19582165336002080875 20054458414331 2027158945664817))
theorem keyTop7hlrll_ok : keyTop7hlrll.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hlrlr : Hull :=
  (.fork 66 (.ray 19603667783198254849 16988510853749 1178688057788545)
    (.fork 82 (.ray 19624465019200480772 14551353602854 836004001073763)
    (.ray 19646419118961674087 12463828848694 734095044304524)))
theorem keyTop7hlrlr_ok : keyTop7hlrlr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hlrl := Hull.fork 53 keyTop7hlrll keyTop7hlrlr
theorem keyTop7hlrl_ok : keyTop7hlrl.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hlrll_ok, keyTop7hlrlr_ok⟩

def keyTop7hlrrl : Hull :=
  (.fork 128 (.ray 19668133059742557465 10794518313484 838908064483386)
    (.ray 19688194880631740698 9557899838422 917573064396175))
theorem keyTop7hlrrl_ok : keyTop7hlrrl.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hlrrr : Hull :=
  (.fork 176 (.ray 19698488826493713919 9043653888613 610136791255343)
    (.fork 193 (.ray 19711417529742866863 8462948199105 731098611521404)
    (.ray 19741419276096728735 7248860881803 690712348450496)))
theorem keyTop7hlrrr_ok : keyTop7hlrrr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hlrr := Hull.fork 154 keyTop7hlrrl keyTop7hlrrr
theorem keyTop7hlrr_ok : keyTop7hlrr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hlrrl_ok, keyTop7hlrrr_ok⟩

def keyTop7hlr := Hull.fork 103 keyTop7hlrl keyTop7hlrr
theorem keyTop7hlr_ok : keyTop7hlr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hlrl_ok, keyTop7hlrr_ok⟩

def keyTop7hl := Hull.fork 33 keyTop7hll keyTop7hlr
theorem keyTop7hl_ok : keyTop7hl.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hll_ok, keyTop7hlr_ok⟩

def keyTop7hrlll : Hull :=
  (.fork 237 (.ray 19755964926203418270 6708783951364 518839163114705)
    (.ray 19769002602391891808 6278003532496 494949644317880))
theorem keyTop7hrlll_ok : keyTop7hrlll.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrllr : Hull :=
  (.fork 292 (.ray 19782517873173390026 5874884127997 527705908658489)
    (.fork 324 (.ray 19796459315266136184 5497649585372 623926499774620)
    (.ray 19811096327789885242 5144637801366 546422021241588)))
theorem keyTop7hrllr_ok : keyTop7hrllr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrll := Hull.fork 264 keyTop7hrlll keyTop7hrllr
theorem keyTop7hrll_ok : keyTop7hrll.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrlll_ok, keyTop7hrllr_ok⟩

def keyTop7hrlrl : Hull :=
  (.fork 395 (.ray 19826269757795423730 4814293398705 431260777871367)
    (.ray 19841915257882559379 4505160873066 375433648436267))
theorem keyTop7hrlrl_ok : keyTop7hrlrl.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrlrr : Hull :=
  (.fork 483 (.ray 19858086323959638722 4215878180102 362770558795434)
    (.fork 527 (.ray 19872012997125785069 3989050287400 368192467050380)
    (.ray 19886343675151871379 3774426469557 417843726941163)))
theorem keyTop7hrlrr_ok : keyTop7hrlrr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrlr := Hull.fork 437 keyTop7hrlrl keyTop7hrlrr
theorem keyTop7hrlr_ok : keyTop7hrlr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrlrl_ok, keyTop7hrlrr_ok⟩

def keyTop7hrl := Hull.fork 358 keyTop7hrll keyTop7hrlr
theorem keyTop7hrl_ok : keyTop7hrl.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrll_ok, keyTop7hrlr_ok⟩

def keyTop7hrrll : Hull :=
  (.fork 627 (.ray 19901199632065652110 3571350107842 424739926503493)
    (.ray 19916652960083108615 3379199911737 310748369496800))
theorem keyTop7hrrll_ok : keyTop7hrrll.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrrlr : Hull :=
  (.fork 747 (.ray 19932514513353712860 3197388018164 286836455561567)
    (.fork 817 (.ray 19948900016714237927 3025358192982 281605682122971)
    (.ray 19965830710422452820 2862584129248 303174097034528)))
theorem keyTop7hrrlr_ok : keyTop7hrrlr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrrl := Hull.fork 684 keyTop7hrrll keyTop7hrrlr
theorem keyTop7hrrl_ok : keyTop7hrrl.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrrll_ok, keyTop7hrrlr_ok⟩

def keyTop7hrrrl : Hull :=
  (.fork 975 (.ray 19983334959605445496 2708567837036 344133443566917)
    (.ray 20001532155647814008 2562838119888 304513451186612))
theorem keyTop7hrrrl_ok : keyTop7hrrrl.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrrrr : Hull :=
  (.fork 1202 (.ray 20020378919267793729 2424949133244 249208999341031)
    (.fork 1390 (.ray 20051852806867268351 2219591054681 266079764101841)
    (.ray 20081009267283048177 2054220254608 259613249115678)))
theorem keyTop7hrrrr_ok : keyTop7hrrrr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrrr := Hull.fork 1065 keyTop7hrrrl keyTop7hrrrr
theorem keyTop7hrrr_ok : keyTop7hrrr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrrrl_ok, keyTop7hrrrr_ok⟩

def keyTop7hrr := Hull.fork 892 keyTop7hrrl keyTop7hrrr
theorem keyTop7hrr_ok : keyTop7hrr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrrl_ok, keyTop7hrrr_ok⟩

def keyTop7hr := Hull.fork 576 keyTop7hrl keyTop7hrr
theorem keyTop7hr_ok : keyTop7hr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrl_ok, keyTop7hrr_ok⟩

def keyTop7h := Hull.fork 208 keyTop7hl keyTop7hr
theorem keyTop7h_ok : keyTop7h.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hl_ok, keyTop7hr_ok⟩

def keyTop7face := curve 7 1 keyTop7f keyTop7h

def keyTop7 := row keyTop7face 1501
theorem keyTop7cdf1 : segment (cdf 7 keyTop7g) keyTop7f 1 1 = true := by decide +kernel

def keyTop8g := grid Nat.mul 18447261662779191468 1501 keyTop7 keyTop7

def keyTop8f (_ : ℕ) := 20803840482347257985

def keyTop8hllll : Hull :=
  (.fork 2 (.ray 20844403863772136785 204772434395133 9891840028592987)
    (.ray 20874377705256879921 145330421406165 9302817461076738))
theorem keyTop8hllll_ok : keyTop8hllll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlllrl : Hull :=
  (.ray 20919572110136062542 96520446428090 9934115082486924)
theorem keyTop8hlllrl_ok : keyTop8hlllrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlllrr : Hull :=
  (.fork 11 (.ray 20968538240047378556 67003415997215 10811847847626921)
    (.ray 21022633698670606493 48617139322891 6603281066110135))
theorem keyTop8hlllrr_ok : keyTop8hlllrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlllr := Hull.fork 7 keyTop8hlllrl keyTop8hlllrr
theorem keyTop8hlllr_ok : keyTop8hlllr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlllrl_ok, keyTop8hlllrr_ok⟩

def keyTop8hlll := Hull.fork 4 keyTop8hllll keyTop8hlllr
theorem keyTop8hlll_ok : keyTop8hlll.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllll_ok, keyTop8hlllr_ok⟩

def keyTop8hllrll : Hull :=
  (.ray 21074659172468880762 36466407646173 2765642079696055)
theorem keyTop8hllrll_ok : keyTop8hllrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrlr : Hull :=
  (.fork 32 (.ray 21122390612273774781 28275330454316 2336706018886898)
    (.ray 21167782416790603002 22663841338333 1983966338640583))
theorem keyTop8hllrlr_ok : keyTop8hllrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrl := Hull.fork 23 keyTop8hllrll keyTop8hllrlr
theorem keyTop8hllrl_ok : keyTop8hllrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllrll_ok, keyTop8hllrlr_ok⟩

def keyTop8hllrrl : Hull :=
  (.ray 21216411885793166443 18166001809918 2562590974507684)
theorem keyTop8hllrrl_ok : keyTop8hllrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrrr : Hull :=
  (.fork 80 (.ray 21268488691289892529 14722748503860 2633637096203298)
    (.ray 21320768864950213821 12199045485353 1622774997170564))
theorem keyTop8hllrrr_ok : keyTop8hllrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrr := Hull.fork 60 keyTop8hllrrl keyTop8hllrrr
theorem keyTop8hllrr_ok : keyTop8hllrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllrrl_ok, keyTop8hllrrr_ok⟩

def keyTop8hllr := Hull.fork 43 keyTop8hllrl keyTop8hllrr
theorem keyTop8hllr_ok : keyTop8hllr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllrl_ok, keyTop8hllrr_ok⟩

def keyTop8hll := Hull.fork 16 keyTop8hlll keyTop8hllr
theorem keyTop8hll_ok : keyTop8hll.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlll_ok, keyTop8hllr_ok⟩

def keyTop8hlrll : Hull :=
  (.fork 136 (.ray 21371481205342315233 10334042054469 1197024219963504)
    (.ray 21439734827228304592 8375288287883 982624714637823))
theorem keyTop8hlrll_ok : keyTop8hlrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrlrl : Hull :=
  (.ray 21501370915820545526 6939636491790 1234767026380620)
theorem keyTop8hlrlrl_ok : keyTop8hlrlrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrlrr : Hull :=
  (.fork 280 (.ray 21561293016037288529 5878697266519 1047360909811887)
    (.ray 21621968541318337008 5035344379838 675889915214591))
theorem keyTop8hlrlrr_ok : keyTop8hlrlrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrlr := Hull.fork 220 keyTop8hlrlrl keyTop8hlrlrr
theorem keyTop8hlrlr_ok : keyTop8hlrlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrlrl_ok, keyTop8hlrlrr_ok⟩

def keyTop8hlrl := Hull.fork 169 keyTop8hlrll keyTop8hlrlr
theorem keyTop8hlrl_ok : keyTop8hlrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrll_ok, keyTop8hlrlr_ok⟩

def keyTop8hlrrll : Hull :=
  (.ray 21682391395163417388 4360948612397 574718583996815)
theorem keyTop8hlrrll_ok : keyTop8hlrrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrlr : Hull :=
  (.fork 538 (.ray 21747337200049941559 3776876289955 645250512892498)
    (.ray 21811817852534941954 3307411705329 717348849884326))
theorem keyTop8hlrrlr_ok : keyTop8hlrrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrl := Hull.fork 435 keyTop8hlrrll keyTop8hlrrlr
theorem keyTop8hlrrl_ok : keyTop8hlrrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrrll_ok, keyTop8hlrrlr_ok⟩

def keyTop8hlrrrl : Hull :=
  (.ray 21875440283001827621 2928515093116 453174142637299)
theorem keyTop8hlrrrl_ok : keyTop8hlrrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrrr : Hull :=
  (.fork 859 (.ray 21917875199667764329 2710325853728 483504017232685)
    (.ray 21956122866734600145 2536292032546 469277670524947))
theorem keyTop8hlrrrr_ok : keyTop8hlrrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrr := Hull.fork 761 keyTop8hlrrrl keyTop8hlrrrr
theorem keyTop8hlrrr_ok : keyTop8hlrrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrrrl_ok, keyTop8hlrrrr_ok⟩

def keyTop8hlrr := Hull.fork 654 keyTop8hlrrl keyTop8hlrrr
theorem keyTop8hlrr_ok : keyTop8hlrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrrl_ok, keyTop8hlrrr_ok⟩

def keyTop8hlr := Hull.fork 350 keyTop8hlrl keyTop8hlrr
theorem keyTop8hlr_ok : keyTop8hlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrl_ok, keyTop8hlrr_ok⟩

def keyTop8hl := Hull.fork 106 keyTop8hll keyTop8hlr
theorem keyTop8hl_ok : keyTop8hl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hll_ok, keyTop8hlr_ok⟩

def keyTop8hrlll : Hull :=
  (.fork 1059 (.ray 21995620487379864920 2373433166904 501165056042708)
    (.ray 22036959292851638125 2221031697248 446801389878398))
theorem keyTop8hrlll_ok : keyTop8hrlll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrllrl : Hull :=
  (.ray 22072690105091831698 2101533002554 353844246399960)
theorem keyTop8hrllrl_ok : keyTop8hrllrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrllrr : Hull :=
  (.fork 1425 (.ray 22117056933890899928 1966590623478 371487258764387)
    (.ray 22155680124777259079 1860781682167 347094740311986))
theorem keyTop8hrllrr_ok : keyTop8hrllrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrllr := Hull.fork 1285 keyTop8hrllrl keyTop8hrllrr
theorem keyTop8hrllr_ok : keyTop8hrllr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrllrl_ok, keyTop8hrllrr_ok⟩

def keyTop8hrll := Hull.fork 1165 keyTop8hrlll keyTop8hrllr
theorem keyTop8hrll_ok : keyTop8hrll.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlll_ok, keyTop8hrllr_ok⟩

def keyTop8hrlrll : Hull :=
  (.ray 22203495821336416894 1741298282750 377330819011112)
theorem keyTop8hrlrll_ok : keyTop8hrlrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrlr : Hull :=
  (.fork 1892 (.ray 22245299179359456782 1647610798632 369206232532497)
    (.ray 22288288305291948108 1558964004422 295471541754867))
theorem keyTop8hrlrlr_ok : keyTop8hrlrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrl := Hull.fork 1743 keyTop8hrlrll keyTop8hrlrlr
theorem keyTop8hrlrl_ok : keyTop8hrlrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlrll_ok, keyTop8hrlrlr_ok⟩

def keyTop8hrlrrl : Hull :=
  (.ray 22333285256483112947 1475086694686 309611884132203)
theorem keyTop8hrlrrl_ok : keyTop8hrlrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrrr : Hull :=
  (.fork 2525 (.ray 22379493305918621963 1395722255721 377429569012424)
    (.ray 22428104672667614331 1320627880472 306591662147621))
theorem keyTop8hrlrrr_ok : keyTop8hrlrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrr := Hull.fork 2278 keyTop8hrlrrl keyTop8hrlrrr
theorem keyTop8hrlrr_ok : keyTop8hrlrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlrrl_ok, keyTop8hrlrrr_ok⟩

def keyTop8hrlr := Hull.fork 2097 keyTop8hrlrl keyTop8hrlrr
theorem keyTop8hrlr_ok : keyTop8hrlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlrl_ok, keyTop8hrlrr_ok⟩

def keyTop8hrl := Hull.fork 1565 keyTop8hrll keyTop8hrlr
theorem keyTop8hrl_ok : keyTop8hrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrll_ok, keyTop8hrlr_ok⟩

def keyTop8hrrll : Hull :=
  (.fork 2996 (.ray 22467951340130921147 1263472017884 250774482770816)
    (.ray 22520055199100668220 1195493133519 275627441680473))
theorem keyTop8hrrll_ok : keyTop8hrrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrlrl : Hull :=
  (.ray 22562727132289929255 1143753016357 318179666388854)
theorem keyTop8hrrlrl_ok : keyTop8hrrlrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrlrr : Hull :=
  (.fork 3804 (.ray 22607464169344594308 1094252175732 272312801502641)
    (.ray 22664843937390561765 1035377866631 222557641270688))
theorem keyTop8hrrlrr_ok : keyTop8hrrlrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrlr := Hull.fork 3527 keyTop8hrrlrl keyTop8hrrlrr
theorem keyTop8hrrlr_ok : keyTop8hrrlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrlrl_ok, keyTop8hrrlrr_ok⟩

def keyTop8hrrl := Hull.fork 3225 keyTop8hrrll keyTop8hrrlr
theorem keyTop8hrrl_ok : keyTop8hrrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrll_ok, keyTop8hrrlr_ok⟩

def keyTop8hrrrll : Hull :=
  (.ray 22712960270242397399 990567427638 222262714709739)
theorem keyTop8hrrrll_ok : keyTop8hrrrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrlr : Hull :=
  (.fork 4885 (.ray 22762175993871415661 947696353496 279787983442661)
    (.ray 22813533404869441099 906680709835 212687709832269))
theorem keyTop8hrrrlr_ok : keyTop8hrrrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrl := Hull.fork 4490 keyTop8hrrrll keyTop8hrrrlr
theorem keyTop8hrrrl_ok : keyTop8hrrrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrrll_ok, keyTop8hrrrlr_ok⟩

def keyTop8hrrrrl : Hull :=
  (.ray 22867418448203591741 867440194904 252093431693588)
theorem keyTop8hrrrrl_ok : keyTop8hrrrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrrr : Hull :=
  (.fork 6762 (.ray 22963854233525838604 802811497314 236426890911501)
    (.ray 23053135759780175505 751261846052 186883384162159))
theorem keyTop8hrrrrr_ok : keyTop8hrrrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrr := Hull.fork 5828 keyTop8hrrrrl keyTop8hrrrrr
theorem keyTop8hrrrr_ok : keyTop8hrrrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrrrl_ok, keyTop8hrrrrr_ok⟩

def keyTop8hrrr := Hull.fork 5368 keyTop8hrrrl keyTop8hrrrr
theorem keyTop8hrrr_ok : keyTop8hrrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrrl_ok, keyTop8hrrrr_ok⟩

def keyTop8hrr := Hull.fork 4195 keyTop8hrrl keyTop8hrrr
theorem keyTop8hrr_ok : keyTop8hrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrl_ok, keyTop8hrrr_ok⟩

def keyTop8hr := Hull.fork 2720 keyTop8hrl keyTop8hrr
theorem keyTop8hr_ok : keyTop8hr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrl_ok, keyTop8hrr_ok⟩

def keyTop8h := Hull.fork 949 keyTop8hl keyTop8hr
theorem keyTop8h_ok : keyTop8h.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hl_ok, keyTop8hr_ok⟩

def keyTop8face := curve 8 1 keyTop8f keyTop8h

def keyTop8 := row keyTop8face 7260
theorem keyTop8cdf1 : segment (cdf 8 keyTop8g) keyTop8f 1 1 = true := by decide +kernel
theorem keyTop8mono1 : segment keyTop8face (later keyTop8face) 2500 1 = true := by decide +kernel
theorem keyTop8mono2501 : segment keyTop8face (later keyTop8face) 2500 2501 = true := by decide +kernel
theorem keyTop8mono5001 : segment keyTop8face (later keyTop8face) 2259 5001 = true := by decide +kernel

def keyTop9 := zeroRow 18447261662779191468 12 120 keyTop1 keyTop1

def keyTop10g := grid Nat.mul 18447261662779191468 120 keyTop3 keyTop9

def keyTop10f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 550175633953121424320960137 + x*(0 + x*(1403169319544841465223975350 + x*(0 + x*(220524899506635963170815747 + x*(0 + x*(4438594215494540331989961 + x*(0 + x*(13465695595735240003973 + x*(0 + x*(3216690949229620506))))))))))
  let v := 0 + x*(1364363374807747996884435924 + x*(0 + x*(628863376298055575745596469 + x*(0 + x*(34054356906727037002247636 + x*(0 + x*(301834938884007117846583 + x*(0 + x*(320434599471686702989)))))))))
  S + 6523420087075 + (a - v) / d

def keyTop10f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 395358562665640483496657264101906 + x*(96518023200306850959196167053558 + x*(8704120572106781608926481102255 + x*(694542253975962631249054771076 + x*(0 + x*(1280191963211747987503421293 + x*(0 + x*(123705151502997136158406 + x*(7549756329786182132029 + x*(0 + x*(878793946391432069))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(1653236953003194899137052911 + x*(0 + x*(18975464648917667705493565 + x*(0 + x*(0 + x*(148391329451654856703)))))))))
  S + 7966900725591 + (a - v) / d

def keyTop10f (x : ℕ) := cond (Nat.ble x 20) (keyTop10f0 (x-0)) (keyTop10f1 (x-20))

def keyTop10hll : Hull :=
  (.fork 86 (.ray 18514891803877006161 22301776539492 320314667085730)
    (.fork 91 (.ray 18515924421300687233 21573883774909 280192249299821)
    (.ray 18517273614514791743 20640180984939 280703904709855)))
theorem keyTop10hll_ok : keyTop10hll.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hlr : Hull :=
  (.fork 102 (.ray 18518305656073466242 19966519926053 297647527310314)
    (.fork 111 (.ray 18519379222661900795 19314846039788 282915242263173)
    (.ray 18520868762688716700 18478912842811 270862072467779)))
theorem keyTop10hlr_ok : keyTop10hlr.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hl := Hull.fork 98 keyTop10hll keyTop10hlr
theorem keyTop10hl_ok : keyTop10hl.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hll_ok, keyTop10hlr_ok⟩

def keyTop10hrl : Hull :=
  (.fork 121 (.ray 18522724752442582767 17484687516439 252781434251081)
    (.fork 127 (.ray 18524188026678135867 16727962316369 248276660097829)
    (.ray 18525687689318420554 16003987660334 214146888374784)))
theorem keyTop10hrl_ok : keyTop10hrl.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hrr : Hull :=
  (.fork 143 (.ray 18526404093931359306 15653836414313 248795694081140)
    (.fork 152 (.ray 18527611708539772667 15142921320003 202856421822246)
    (.ray 18528738941233755233 14648681641654 273355228098046)))
theorem keyTop10hrr_ok : keyTop10hrr.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hr := Hull.fork 136 keyTop10hrl keyTop10hrr
theorem keyTop10hr_ok : keyTop10hr.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hrl_ok, keyTop10hrr_ok⟩

def keyTop10h := Hull.fork 116 keyTop10hl keyTop10hr
theorem keyTop10h_ok : keyTop10h.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hl_ok, keyTop10hr_ok⟩

def keyTop10face := curve 4 80 keyTop10f keyTop10h

def keyTop10 := row keyTop10face 158
theorem keyTop10cdf1 : segment (cdf 4 keyTop10g) keyTop10f 32 1 = true := by decide +kernel
theorem keyTop10cdf33 : segment (cdf 4 keyTop10g) keyTop10f 32 33 = true := by decide +kernel
theorem keyTop10cdf65 : segment (cdf 4 keyTop10g) keyTop10f 16 65 = true := by decide +kernel

def keyTop11g := grid Nat.mul 18447261662779191468 158 keyTop4 keyTop10

def keyTop11f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 419789423103128826468642524 + x*(0 + x*(1228451888376827438951964208 + x*(0 + x*(206804578446376952126313986 + x*(0 + x*(3618705849946708567503267 + x*(0 + x*(10192479982601032041249 + x*(0 + x*(2704286329822029311))))))))))
  let v := 0 + x*(965151628307436139467264187 + x*(0 + x*(312556840314850378415217589 + x*(0 + x*(17259009967398506030242374 + x*(0 + x*(209193467136020208585624 + x*(0 + x*(252061037871963680291)))))))))
  S + 3787883963821 + (a - v) / d

def keyTop11f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1186600046795532024725263712067296 + x*(278768271039500157318181554463792 + x*(27215307932880365237828227593749 + x*(1434702437372360973968061561678 + x*(45853603990951739256638607108 + x*(840576829665231099091943350 + x*(12187995875827300222219132 + x*(36589606476221666367422 + x*(767548829614279762972 + x*(0 + x*(9395255719538176))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2776493780933062080)))))))))
  S + 720049858117 + (a - v) / d

def keyTop11f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1712874347335781708274408976263791 + x*(389488324184185939058020081120469 + x*(36676001671029209682806957556065 + x*(1845559995059114472751660199710 + x*(59271397034930619935022527251 + x*(778359570696268536228846460 + x*(24893859648539676686437385 + x*(0 + x*(0 + x*(177941381084950800940)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(151423194680517308247530 + x*(2500392835665467311753 + x*(0 + x*(1801380325404059927))))))))))
  S + 3062083067758 + (a - v) / d

def keyTop11f (x : ℕ) := cond (Nat.ble x 20) (keyTop11f0 (x-0)) (cond (Nat.ble x 120) (keyTop11f1 (x-20)) (keyTop11f2 (x-120)))

def keyTop11h : Hull :=
  (.fork 182 (.ray 18671246455734752410 13946971063626 407922549391061)
    (.fork 200 (.ray 18673020482376831122 13641825283725 381271301322974)
    (.ray 18676748644679830549 13051416507049 415364989796961)))
theorem keyTop11h_ok : keyTop11h.valid 5 keyTop11g = true := by decide +kernel

def keyTop11face := curve 5 160 keyTop11f keyTop11h

def keyTop11 := row keyTop11face 208
theorem keyTop11cdf1 : segment (cdf 5 keyTop11g) keyTop11f 32 1 = true := by decide +kernel
theorem keyTop11cdf33 : segment (cdf 5 keyTop11g) keyTop11f 32 33 = true := by decide +kernel
theorem keyTop11cdf65 : segment (cdf 5 keyTop11g) keyTop11f 32 65 = true := by decide +kernel
theorem keyTop11cdf97 : segment (cdf 5 keyTop11g) keyTop11f 32 97 = true := by decide +kernel
theorem keyTop11cdf129 : segment (cdf 5 keyTop11g) keyTop11f 32 129 = true := by decide +kernel

def keyTop12g := grid Nat.mul 18447261662779191468 208 keyTop5 keyTop11

def keyTop12f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 791860787658688574623440716 + x*(0 + x*(2542867479586988153943797814 + x*(0 + x*(437051489076844453605393853 + x*(0 + x*(7143890189075337855345451 + x*(0 + x*(19653927647159687895537 + x*(0 + x*(5256467189342947510))))))))))
  let v := 0 + x*(1719379164676636998659555034 + x*(0 + x*(433884674886522263730406681 + x*(0 + x*(27047873755430312610272543 + x*(0 + x*(396622384214823134465563 + x*(0 + x*(488167478347595505618)))))))))
  S + 7100040666499 + (a - v) / d

def keyTop12f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 2839483380251184241486097116070636 + x*(657226901621757897821751464184031 + x*(63019094183172763784163186076876 + x*(3260581219988820358986184505471 + x*(101306207269874064418719829761 + x*(1858910174077673261280906245 + x*(23658771319987313917433636 + x*(112947832126164696466563 + x*(1042665408700351665852 + x*(0 + x*(10477771470351933))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2633970493253338943)))))))))
  S + 901883877952 + (a - v) / d

def keyTop12f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 3597309057411436794970536112036906 + x*(815812299496141095364241993966107 + x*(76439887427814874230222021727988 + x*(3857770595944717004137961128844 + x*(116428081336411016364214343915 + x*(2179393554132435536287726631 + x*(13548959175550063144760171 + x*(987912291679593753456434 + x*(0 + x*(610947857938866612680)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(31030381246728687346442 + x*(0 + x*(4521137534936451568))))))))))
  S + 4394654574477 + (a - v) / d

def keyTop12f (x : ℕ) := cond (Nat.ble x 20) (keyTop12f0 (x-0)) (cond (Nat.ble x 120) (keyTop12f1 (x-20)) (keyTop12f2 (x-120)))

def keyTop12hlll : Hull :=
  (.fork 170 (.ray 18962997480985651996 17587768467729 421800184317828)
    (.fork 179 (.ray 18966108071109636609 17013733058928 412297468514713)
    (.ray 18970292265648261504 16277390442519 439387962274448)))
theorem keyTop12hlll_ok : keyTop12hlll.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hllr : Hull :=
  (.fork 200 (.ray 18973485147853540641 15746123585440 463953682427598)
    (.fork 211 (.ray 18976727111435606746 15232196391892 490844929960408)
    (.ray 18981192033794050856 14572957452030 464429453570289)))
theorem keyTop12hllr_ok : keyTop12hllr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hll := Hull.fork 191 keyTop12hlll keyTop12hllr
theorem keyTop12hll_ok : keyTop12hll.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hlll_ok, keyTop12hllr_ok⟩

def keyTop12hlrl : Hull :=
  (.fork 235 (.ray 18984657247774815603 14097320443062 382293095922988)
    (.fork 246 (.ray 18988112139409450556 13637207432228 357355115762045)
    (.ray 18991620468666592026 13192111742139 330964513950071)))
theorem keyTop12hlrl_ok : keyTop12hlrl.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hlrr : Hull :=
  (.fork 271 (.ray 18995164231521944136 12761543232510 322787880329057)
    (.fork 285 (.ray 18998743162334701910 12345027760417 335654648326123)
    (.ray 19002385295813285239 11942106658168 344298172833101)))
theorem keyTop12hlrr_ok : keyTop12hlrr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hlr := Hull.fork 258 keyTop12hlrl keyTop12hlrr
theorem keyTop12hlr_ok : keyTop12hlr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hlrl_ok, keyTop12hlrr_ok⟩

def keyTop12hl := Hull.fork 224 keyTop12hll keyTop12hlr
theorem keyTop12hl_ok : keyTop12hl.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hll_ok, keyTop12hlr_ok⟩

def keyTop12hrll : Hull :=
  (.fork 315 (.ray 19006077986817594542 11552336228222 365085982125099)
    (.fork 331 (.ray 19009835484493152931 11175287254582 384961554046005)
    (.ray 19013693955044080325 10810544530146 368041514202779)))
theorem keyTop12hrll_ok : keyTop12hrll.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrlr : Hull :=
  (.fork 365 (.ray 19017654879743593827 10457706399481 308311980854675)
    (.fork 383 (.ray 19021637042620498398 10116384316514 290025755727032)
    (.ray 19025671385873341375 9786202416669 287758498038051)))
theorem keyTop12hrlr_ok : keyTop12hrlr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrl := Hull.fork 347 keyTop12hrll keyTop12hrlr
theorem keyTop12hrl_ok : keyTop12hrl.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrll_ok, keyTop12hrlr_ok⟩

def keyTop12hrrl : Hull :=
  (.fork 425 (.ray 19029792407424713851 9466797102960 272397899429429)
    (.fork 448 (.ray 19033964120655482852 9157816645604 287273898715594)
    (.ray 19038207530144870249 8858920794688 320907573347622)))
theorem keyTop12hrrl_ok : keyTop12hrrl.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrrr : Hull :=
  (.fork 501 (.ray 19042610113473065528 8569780405488 293024234822374)
    (.fork 531 (.ray 19047122261772716312 8290077076016 254223246437084)
    (.ray 19051716114293683340 8019502796394 250394772142969)))
theorem keyTop12hrrr_ok : keyTop12hrrr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrr := Hull.fork 474 keyTop12hrrl keyTop12hrrr
theorem keyTop12hrr_ok : keyTop12hrr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrrl_ok, keyTop12hrrr_ok⟩

def keyTop12hr := Hull.fork 403 keyTop12hrl keyTop12hrr
theorem keyTop12hr_ok : keyTop12hr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrl_ok, keyTop12hrr_ok⟩

def keyTop12h := Hull.fork 299 keyTop12hl keyTop12hr
theorem keyTop12h_ok : keyTop12h.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hl_ok, keyTop12hr_ok⟩

def keyTop12face := curve 5 160 keyTop12f keyTop12h

def keyTop12 := row keyTop12face 546
theorem keyTop12cdf1 : segment (cdf 5 keyTop12g) keyTop12f 32 1 = true := by decide +kernel
theorem keyTop12cdf33 : segment (cdf 5 keyTop12g) keyTop12f 32 33 = true := by decide +kernel
theorem keyTop12cdf65 : segment (cdf 5 keyTop12g) keyTop12f 32 65 = true := by decide +kernel
theorem keyTop12cdf97 : segment (cdf 5 keyTop12g) keyTop12f 32 97 = true := by decide +kernel
theorem keyTop12cdf129 : segment (cdf 5 keyTop12g) keyTop12f 32 129 = true := by decide +kernel

def keyTop13g := grid Nat.mul 18447261662779191468 120 keyTop9 keyTop9

def keyTop13f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 465535179170855442675480028 + x*(0 + x*(1213942094279382519610852727 + x*(0 + x*(199829797357219237496773340 + x*(0 + x*(4265481264524765426060023 + x*(0 + x*(13066652842828956302884 + x*(0 + x*(2862824238487043232))))))))))
  let v := 0 + x*(1183831533199735614286571065 + x*(0 + x*(595277129454669904760773402 + x*(0 + x*(33983649612326199536030158 + x*(0 + x*(298415326971418329841306 + x*(0 + x*(301698251360910177932)))))))))
  S + 3969760168547 + (a - v) / d

def keyTop13f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 228586236288030514533490920278448 + x*(60193545107878171122416712530836 + x*(3549805482089751989574991018519 + x*(868890749670062969195099867097 + x*(0 + x*(4899103489079929408825425123 + x*(0 + x*(4725908443457320148832146 + x*(0 + x*(488287603435858737231)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(57573184595062787116508800086 + x*(0 + x*(189405427908807517606138738 + x*(0 + x*(66408329020280440270507 + x*(0 + x*(1379867072063802468))))))))))
  S + 15881685754252 + (a - v) / d

def keyTop13f (x : ℕ) := cond (Nat.ble x 20) (keyTop13f0 (x-0)) (keyTop13f1 (x-20))

def keyTop13hll : Hull :=
  (.fork 85 (.ray 18484832571155234743 19049721629667 253726021732973)
    (.fork 91 (.ray 18485653904384763990 18427970509660 272589595551909)
    (.ray 18486496229167026381 17826512308507 297484558809398)))
theorem keyTop13hll_ok : keyTop13hll.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hlr : Hull :=
  (.fork 102 (.ray 18487378730752072592 17244684699207 312224427978441)
    (.fork 109 (.ray 18488334086539825359 16681846972003 273966452166891)
    (.ray 18489565163967269273 15959868156222 296649261364911)))
theorem keyTop13hlr_ok : keyTop13hlr.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hl := Hull.fork 97 keyTop13hll keyTop13hlr
theorem keyTop13hl_ok : keyTop13hl.valid 4 keyTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop13hll_ok, keyTop13hlr_ok⟩

def keyTop13hrl : Hull :=
  (.fork 117 (.ray 18492070208854190773 14608298420695 252480538955744)
    (.fork 124 (.ray 18494122398829880804 13519906037584 230709717293471)
    (.ray 18495018322768926037 13078638869241 203715498884977)))
theorem keyTop13hrl_ok : keyTop13hrl.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hrr : Hull :=
  (.fork 143 (.ray 18495927908853283674 12651773924797 190169250580710)
    (.fork 153 (.ray 18496847600278130172 12238841139702 208624378401527)
    (.ray 18497816820302525423 11839385791528 210295639015278)))
theorem keyTop13hrr_ok : keyTop13hrr.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hr := Hull.fork 132 keyTop13hrl keyTop13hrr
theorem keyTop13hr_ok : keyTop13hr.valid 4 keyTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop13hrl_ok, keyTop13hrr_ok⟩

def keyTop13h := Hull.fork 114 keyTop13hl keyTop13hr
theorem keyTop13h_ok : keyTop13h.valid 4 keyTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop13hl_ok, keyTop13hr_ok⟩

def keyTop13face := curve 4 80 keyTop13f keyTop13h

def keyTop13 := row keyTop13face 158
theorem keyTop13cdf1 : segment (cdf 4 keyTop13g) keyTop13f 32 1 = true := by decide +kernel
theorem keyTop13cdf33 : segment (cdf 4 keyTop13g) keyTop13f 32 33 = true := by decide +kernel
theorem keyTop13cdf65 : segment (cdf 4 keyTop13g) keyTop13f 16 65 = true := by decide +kernel

def keyTop14g := grid Nat.mul 18447261662779191468 158 keyTop13 keyTop13

def keyTop14f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 288101335210080438252546663 + x*(0 + x*(788004014525350488787460750 + x*(0 + x*(129713022110745088976580398 + x*(0 + x*(2352842386342241844808076 + x*(0 + x*(6426427222866177293731 + x*(0 + x*(1618573252709543348))))))))))
  let v := 0 + x*(686416580962568540120278146 + x*(0 + x*(251625378998234237058034947 + x*(0 + x*(13003681492398375270948290 + x*(0 + x*(135934254866058490393036 + x*(0 + x*(154579598417288778845)))))))))
  S + 2524111399174 + (a - v) / d

def keyTop14f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 669234156881029613108065387568962 + x*(159884611899103923866908185817585 + x*(15896020891223182980109203810082 + x*(857465381521475578225581051356 + x*(27409965193122567261419622161 + x*(530196921640206158868676673 + x*(8014192591992480612513456 + x*(9422672785115553966216 + x*(783880648540451956147 + x*(0 + x*(11796830436360231))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(3790446548123155848)))))))))
  S + 601193238377 + (a - v) / d

def keyTop14f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1094208656351966313043701958333934 + x*(249456611945548995750088057052554 + x*(23599998275268962617160623816880 + x*(1186264802584755110521371874901 + x*(39770524945934169732523580141 + x*(401296073625240753454991489 + x*(22418857503682037684841142 + x*(0 + x*(0 + x*(133458106438120090527)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(256887640222408606026494 + x*(62939086292478887141 + x*(0 + x*(1486608292765733809))))))))))
  S + 2861688474166 + (a - v) / d

def keyTop14f (x : ℕ) := cond (Nat.ble x 20) (keyTop14f0 (x-0)) (cond (Nat.ble x 120) (keyTop14f1 (x-20)) (keyTop14f2 (x-120)))

def keyTop14h : Hull :=
  (.fork 175 (.ray 18576255671346192608 12575234639585 314520406987074)
    (.fork 200 (.ray 18577760679713953378 12300101080905 340784208127479)
    (.ray 18580277876032820278 11898646310493 372404112829141)))
theorem keyTop14h_ok : keyTop14h.valid 5 keyTop14g = true := by decide +kernel

def keyTop14face := curve 5 160 keyTop14f keyTop14h

def keyTop14 := row keyTop14face 208
theorem keyTop14cdf1 : segment (cdf 5 keyTop14g) keyTop14f 32 1 = true := by decide +kernel
theorem keyTop14cdf33 : segment (cdf 5 keyTop14g) keyTop14f 32 33 = true := by decide +kernel
theorem keyTop14cdf65 : segment (cdf 5 keyTop14g) keyTop14f 32 65 = true := by decide +kernel
theorem keyTop14cdf97 : segment (cdf 5 keyTop14g) keyTop14f 32 97 = true := by decide +kernel
theorem keyTop14cdf129 : segment (cdf 5 keyTop14g) keyTop14f 32 129 = true := by decide +kernel

def keyTop15g := grid Nat.mul 18447261662779191468 208 keyTop14 keyTop14

def keyTop15f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 579366439094594044310716083 + x*(0 + x*(1687709395448286966941579995 + x*(0 + x*(284632563470974888286612024 + x*(0 + x*(5007429851913557952501449 + x*(0 + x*(14374082761286389515352 + x*(0 + x*(3864762641175615534))))))))))
  let v := 0 + x*(1334301647980197929860288391 + x*(0 + x*(436623204667314335474443906 + x*(0 + x*(24090118530271991052926801 + x*(0 + x*(294338204085145446835973 + x*(0 + x*(358406042490953505820)))))))))
  S + 5279300327658 + (a - v) / d

def keyTop15f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1595023926867968905041029908880810 + x*(373557527591432077704674869630043 + x*(36313508257927883629220097902062 + x*(1905117981502895820113359747159 + x*(60406197223123174550522163682 + x*(1115137433409386921674801323 + x*(15094964522001244955354393 + x*(63396227767170561140420 + x*(792888561725024585773 + x*(0 + x*(9151459466332924))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2431923717734092012)))))))))
  S + 772857997125 + (a - v) / d

def keyTop15f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 2227170164000062068531548959154731 + x*(506126102243050980520648033438501 + x*(47570267747139468016710123000576 + x*(2408202967501875811765005018088 + x*(73327982326002560858722018937 + x*(1389069139499956497498278992 + x*(6325329253166048652821686 + x*(830835778004765421710623 + x*(0 + x*(538369720775477099229)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(27436623516517525279428 + x*(0 + x*(3987876253692284405))))))))))
  S + 3918096107926 + (a - v) / d

def keyTop15f (x : ℕ) := cond (Nat.ble x 20) (keyTop15f0 (x-0)) (cond (Nat.ble x 120) (keyTop15f1 (x-20)) (keyTop15f2 (x-120)))

def keyTop15hlll : Hull :=
  (.fork 171 (.ray 18750565317494507077 15296743764012 365750309503983)
    (.ray 18754160913720794023 14634711258464 374901610467343))
theorem keyTop15hlll_ok : keyTop15hlll.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hllr : Hull :=
  (.fork 196 (.ray 18757825535446990876 14001331062529 408861575948448)
    (.fork 207 (.ray 18760632764853306285 13544350984870 440698663869063)
    (.ray 18764545789369206486 12958160828529 399623335487882)))
theorem keyTop15hllr_ok : keyTop15hllr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hll := Hull.fork 183 keyTop15hlll keyTop15hllr
theorem keyTop15hll_ok : keyTop15hll.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hlll_ok, keyTop15hllr_ok⟩

def keyTop15hlrl : Hull :=
  (.fork 236 (.ray 18768573518758411440 12397340577307 333023340371396)
    (.fork 249 (.ray 18771633268538084010 11992712072025 306569836683523)
    (.ray 18774735239495007887 11601289965831 294631607086127)))
theorem keyTop15hlrl_ok : keyTop15hlrl.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hlrr : Hull :=
  (.fork 276 (.ray 18777881160505251599 11222643223899 298531035575591)
    (.fork 291 (.ray 18781088757227725253 10856354879663 303432282536484)
    (.ray 18784355949908632179 10502021575647 313209122597396)))
theorem keyTop15hlrr_ok : keyTop15hlrr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hlr := Hull.fork 262 keyTop15hlrl keyTop15hlrr
theorem keyTop15hlr_ok : keyTop15hlr.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hlrl_ok, keyTop15hlrr_ok⟩

def keyTop15hl := Hull.fork 221 keyTop15hll keyTop15hlr
theorem keyTop15hl_ok : keyTop15hl.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hll_ok, keyTop15hlr_ok⟩

def keyTop15hrll : Hull :=
  (.fork 324 (.ray 18787667578740573923 10159253119292 346263216296320)
    (.ray 18791085535039520238 9827672053271 342033490006568))
theorem keyTop15hrll_ok : keyTop15hrll.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrlr : Hull :=
  (.fork 359 (.ray 18794607191070285653 9506913239837 296938714783955)
    (.fork 378 (.ray 18798177124553214963 9196623458727 268669233390917)
    (.ray 18801807992638640172 8896461018199 249291084020828)))
theorem keyTop15hrlr_ok : keyTop15hrlr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrl := Hull.fork 341 keyTop15hrll keyTop15hrlr
theorem keyTop15hrl_ok : keyTop15hrl.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hrll_ok, keyTop15hrlr_ok⟩

def keyTop15hrrl : Hull :=
  (.fork 421 (.ray 18805498318948325178 8606095378758 244868381544109)
    (.fork 445 (.ray 18809244272402424138 8325206789169 266524005056850)
    (.ray 18813079102026797934 8053485934341 289803796290131)))
theorem keyTop15hrrl_ok : keyTop15hrrl.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrrr : Hull :=
  (.fork 499 (.ray 18817047434634916732 7790633594712 277476697834295)
    (.fork 530 (.ray 18821144947190213850 7536360316748 233212324874228)
    (.ray 18825322273208299304 7290386094194 224896213612787)))
theorem keyTop15hrrr_ok : keyTop15hrrr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrr := Hull.fork 472 keyTop15hrrl keyTop15hrrr
theorem keyTop15hrr_ok : keyTop15hrr.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hrrl_ok, keyTop15hrrr_ok⟩

def keyTop15hr := Hull.fork 399 keyTop15hrl keyTop15hrr
theorem keyTop15hr_ok : keyTop15hr.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hrl_ok, keyTop15hrr_ok⟩

def keyTop15h := Hull.fork 307 keyTop15hl keyTop15hr
theorem keyTop15h_ok : keyTop15h.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hl_ok, keyTop15hr_ok⟩

def keyTop15face := curve 5 160 keyTop15f keyTop15h

def keyTop15 := row keyTop15face 546
theorem keyTop15cdf1 : segment (cdf 5 keyTop15g) keyTop15f 32 1 = true := by decide +kernel
theorem keyTop15cdf33 : segment (cdf 5 keyTop15g) keyTop15f 32 33 = true := by decide +kernel
theorem keyTop15cdf65 : segment (cdf 5 keyTop15g) keyTop15f 32 65 = true := by decide +kernel
theorem keyTop15cdf97 : segment (cdf 5 keyTop15g) keyTop15f 32 97 = true := by decide +kernel
theorem keyTop15cdf129 : segment (cdf 5 keyTop15g) keyTop15f 32 129 = true := by decide +kernel

def keyTop16g := grid Nat.mul 18447261662779191468 546 keyTop12 keyTop15

def keyTop16f (_ : ℕ) := 19118585602327382361

def keyTop16hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 19136063584948021888 196939805164725 5744846320582672)
    (.ray 19149031571580709661 141326060105724 5973844981103494))
    (.fork 6 (.ray 19169984089271750950 93860970616775 6217219109378503)
    (.ray 19185284309522608175 72777938169917 6625247215935690)))
theorem keyTop16hlll_ok : keyTop16hlll.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hllrl : Hull :=
  (.fork 13 (.ray 19210875004322547724 52807086131051 2816223080838986)
    (.ray 19230870241722933843 40945569006211 1750931440659429))
theorem keyTop16hllrl_ok : keyTop16hllrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hllrr : Hull :=
  (.fork 25 (.ray 19250369902392792466 32458543969035 1401370869190737)
    (.fork 33 (.ray 19270509207517138503 26016859176096 1446934726470648)
    (.ray 19287977934332978595 21796940152808 1660139291602461)))
theorem keyTop16hllrr_ok : keyTop16hllrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hllr := Hull.fork 18 keyTop16hllrl keyTop16hllrr
theorem keyTop16hllr_ok : keyTop16hllr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hllrl_ok, keyTop16hllrr_ok⟩

def keyTop16hll := Hull.fork 9 keyTop16hlll keyTop16hllr
theorem keyTop16hll_ok : keyTop16hll.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hlll_ok, keyTop16hllr_ok⟩

def keyTop16hlrl : Hull :=
  (.fork 70 (.fork 55 (.ray 19306921020388948943 18261489475318 1888428834401879)
    (.ray 19328435141209165283 15299486786643 972755576021948))
    (.fork 88 (.ray 19349442383034210294 12960484494857 685317971639727)
    (.ray 19370255467623896647 11101184463578 722705622532985)))
theorem keyTop16hlrl_ok : keyTop16hlrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hlrrl : Hull :=
  (.fork 141 (.ray 19391131989339669270 9614376163872 881992368964922)
    (.ray 19411302122970375635 8512954604784 578855186741860))
theorem keyTop16hlrrl_ok : keyTop16hlrrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hlrrr : Hull :=
  (.fork 193 (.ray 19423420927581260061 7966325859986 691164010815516)
    (.fork 210 (.ray 19451697384666198970 6823483559104 617404481883932)
    (.ray 19465474159948159127 6315099398394 483035276657448)))
theorem keyTop16hlrrr_ok : keyTop16hlrrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hlrr := Hull.fork 175 keyTop16hlrrl keyTop16hlrrr
theorem keyTop16hlrr_ok : keyTop16hlrr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hlrrl_ok, keyTop16hlrrr_ok⟩

def keyTop16hlr := Hull.fork 111 keyTop16hlrl keyTop16hlrr
theorem keyTop16hlr_ok : keyTop16hlr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hlrl_ok, keyTop16hlrr_ok⟩

def keyTop16hl := Hull.fork 43 keyTop16hll keyTop16hlr
theorem keyTop16hl_ok : keyTop16hl.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hll_ok, keyTop16hlr_ok⟩

def keyTop16hrll : Hull :=
  (.fork 297 (.fork 268 (.ray 19477869423546332260 5909598016362 465017981107363)
    (.ray 19490708182976150005 5530134446319 526526319420341))
    (.fork 329 (.ray 19504058309853340266 5175036763869 585949437682130)
    (.ray 19518058224732661915 4842740401226 506695462995923)))
theorem keyTop16hrll_ok : keyTop16hrll.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrlrl : Hull :=
  (.fork 403 (.ray 19532594263531143613 4531781253691 391034338905009)
    (.ray 19547582325573466370 4240789228782 361055329892656))
theorem keyTop16hrlrl_ok : keyTop16hrlrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrlrr : Hull :=
  (.fork 487 (.ray 19560515491212207593 4012621041025 337016941995490)
    (.fork 532 (.ray 19573817869955832267 3796729040340 375819440139885)
    (.ray 19587577843579058232 3592452728125 416556310603895)))
theorem keyTop16hrlrr_ok : keyTop16hrlrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrlr := Hull.fork 446 keyTop16hrlrl keyTop16hrlrr
theorem keyTop16hrlr_ok : keyTop16hrlr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrlrl_ok, keyTop16hrlrr_ok⟩

def keyTop16hrl := Hull.fork 364 keyTop16hrll keyTop16hrlr
theorem keyTop16hrl_ok : keyTop16hrl.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrll_ok, keyTop16hrlr_ok⟩

def keyTop16hrrll : Hull :=
  (.fork 634 (.ray 19601885012415349168 3399167142740 388081448199735)
    (.ray 19616713682997985977 3216280947506 316511007188594))
theorem keyTop16hrrll_ok : keyTop16hrrll.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrlr : Hull :=
  (.fork 758 (.ray 19632028085897115605 3043234621570 269630443832215)
    (.fork 829 (.ray 19647834922821893983 2879498748113 271808948227044)
    (.ray 19664184934735767339 2724572394653 307946025899771)))
theorem keyTop16hrrlr_ok : keyTop16hrrlr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrl := Hull.fork 693 keyTop16hrrll keyTop16hrrlr
theorem keyTop16hrrl_ok : keyTop16hrrl.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrrll_ok, keyTop16hrrlr_ok⟩

def keyTop16hrrrl : Hull :=
  (.fork 993 (.ray 19681127022025375570 2577981580500 347921061567569)
    (.ray 19698796577924368123 2439277826656 271329188972294))
theorem keyTop16hrrrl_ok : keyTop16hrrrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrrr : Hull :=
  (.fork 1229 (.ray 19717073342268116586 2308036783747 228623067794867)
    (.fork 1424 (.ray 19747656979521205510 2112579488307 266977825905661)
    (.ray 19780279183692018342 1933674595588 230113682806255)))
theorem keyTop16hrrrr_ok : keyTop16hrrrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrr := Hull.fork 1086 keyTop16hrrrl keyTop16hrrrr
theorem keyTop16hrrr_ok : keyTop16hrrr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrrrl_ok, keyTop16hrrrr_ok⟩

def keyTop16hrr := Hull.fork 907 keyTop16hrrl keyTop16hrrr
theorem keyTop16hrr_ok : keyTop16hrr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrrl_ok, keyTop16hrrr_ok⟩

def keyTop16hr := Hull.fork 581 keyTop16hrl keyTop16hrr
theorem keyTop16hr_ok : keyTop16hr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrl_ok, keyTop16hrr_ok⟩

def keyTop16h := Hull.fork 240 keyTop16hl keyTop16hr
theorem keyTop16h_ok : keyTop16h.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hl_ok, keyTop16hr_ok⟩

def keyTop16face := curve 7 1 keyTop16f keyTop16h

def keyTop16 := row keyTop16face 1501
theorem keyTop16cdf1 : segment (cdf 7 keyTop16g) keyTop16f 1 1 = true := by decide +kernel

def keyTop17g := grid Nat.mul 18447261662779191468 546 keyTop15 keyTop15

def keyTop17f (_ : ℕ) := 18922007367954012303

def keyTop17hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18937270582589382206 180050127610006 5307845359742668)
    (.ray 18949275764344178475 129205851175549 5388961623627789))
    (.fork 6 (.ray 18968340172302537884 85811396649926 5798425708931884)
    (.ray 18982437067026800446 66536457897511 6221445416020722)))
theorem keyTop17hlll_ok : keyTop17hlll.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hllrl : Hull :=
  (.fork 13 (.ray 19005575770343393223 48815286435177 2488158979455702)
    (.ray 19024911378939110330 37434052087470 1484875995894968))
theorem keyTop17hllrl_ok : keyTop17hllrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hllrr : Hull :=
  (.fork 25 (.ray 19041194580896875634 30338659003288 1326326358439206)
    (.fork 34 (.ray 19059959170734350977 24317684109094 1356310240049826)
    (.ray 19078461757279038941 19927621298997 1568284718298198)))
theorem keyTop17hllrr_ok : keyTop17hllrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hllr := Hull.fork 18 keyTop17hllrl keyTop17hllrr
theorem keyTop17hllr_ok : keyTop17hllr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hllrl_ok, keyTop17hllrr_ok⟩

def keyTop17hll := Hull.fork 9 keyTop17hlll keyTop17hllr
theorem keyTop17hll_ok : keyTop17hll.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hlll_ok, keyTop17hllr_ok⟩

def keyTop17hlrl : Hull :=
  (.fork 74 (.fork 58 (.ray 19097917761912690351 16511723920137 1514360100403568)
    (.ray 19118270998145449617 13833532159700 856930895196669))
    (.fork 95 (.ray 19138411664636112807 11718646616397 670390994065986)
    (.ray 19158592893972614580 10037499586048 711950511600875)))
theorem keyTop17hlrl_ok : keyTop17hlrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hlrrl : Hull :=
  (.fork 150 (.ray 19177343378016203580 8789841412445 959312119157586)
    (.ray 19189982457682011753 8134953610557 547594755981232))
theorem keyTop17hlrrl_ok : keyTop17hlrrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hlrrr : Hull :=
  (.fork 191 (.ray 19199471028556209279 7697266773822 677837654421287)
    (.fork 204 (.ray 19222849337707412721 6740498833516 603207073709409)
    (.ray 19237787882521385763 6169676184071 494317912344448)))
theorem keyTop17hlrrr_ok : keyTop17hlrrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hlrr := Hull.fork 173 keyTop17hlrrl keyTop17hlrrr
theorem keyTop17hlrr_ok : keyTop17hlrr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hlrrl_ok, keyTop17hlrrr_ok⟩

def keyTop17hlr := Hull.fork 120 keyTop17hlrl keyTop17hlrr
theorem keyTop17hlr_ok : keyTop17hlr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hlrl_ok, keyTop17hlrr_ok⟩

def keyTop17hl := Hull.fork 45 keyTop17hll keyTop17hlr
theorem keyTop17hl_ok : keyTop17hl.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hll_ok, keyTop17hlr_ok⟩

def keyTop17hrll : Hull :=
  (.fork 294 (.fork 261 (.ray 19249490105026009367 5773512630419 447716799563573)
    (.ray 19263754526937262809 5343356633479 508381967236680))
    (.fork 327 (.ray 19276498888189530306 5000252216133 592031621759398)
    (.ray 19289935789475399298 4679179014234 493417507673138)))
theorem keyTop17hrll_ok : keyTop17hrll.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrlrl : Hull :=
  (.fork 401 (.ray 19303880055953481476 4378722372565 389930294822502)
    (.ray 19318316772348491345 4097558472902 325548267396161))
theorem keyTop17hrlrl_ok : keyTop17hrlrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrlrr : Hull :=
  (.fork 495 (.ray 19333279869059296198 3834448501245 329598077072014)
    (.fork 542 (.ray 19346189174994128518 3628142759937 366778927526491)
    (.ray 19359540314057215813 3432936935314 432459286280850)))
theorem keyTop17hrlrr_ok : keyTop17hrlrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrlr := Hull.fork 445 keyTop17hrlrl keyTop17hrlrr
theorem keyTop17hrlr_ok : keyTop17hrlr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrlrl_ok, keyTop17hrlrr_ok⟩

def keyTop17hrl := Hull.fork 362 keyTop17hrll keyTop17hrlr
theorem keyTop17hrl_ok : keyTop17hrl.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrll_ok, keyTop17hrlr_ok⟩

def keyTop17hrrll : Hull :=
  (.fork 647 (.ray 19373515204681839552 3248233815928 354237600994740)
    (.ray 19387954403756114850 3073468322241 294266452346624))
theorem keyTop17hrrll_ok : keyTop17hrrll.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrlr : Hull :=
  (.fork 775 (.ray 19402878267953101856 2908105777822 271127899949481)
    (.fork 848 (.ray 19418332623138115065 2751640273565 269402388157766)
    (.ray 19434331539410964072 2603593119909 294828035732938)))
theorem keyTop17hrrlr_ok : keyTop17hrrlr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrl := Hull.fork 708 keyTop17hrrll keyTop17hrrlr
theorem keyTop17hrrl_ok : keyTop17hrrl.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrrll_ok, keyTop17hrrlr_ok⟩

def keyTop17hrrrl : Hull :=
  (.fork 1019 (.ray 19450934753846649851 2463511382341 323162007825517)
    (.ray 19468267694345688938 2330966495693 232809479323811))
theorem keyTop17hrrrl_ok : keyTop17hrrrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrrr : Hull :=
  (.fork 1265 (.ray 19486170956266219038 2205552952989 224704939630057)
    (.fork 1468 (.ray 19516270005359038285 2018774554058 245483100737295)
    (.ray 19548396205647704077 1847813580984 207241550996535)))
theorem keyTop17hrrrr_ok : keyTop17hrrrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrr := Hull.fork 1116 keyTop17hrrrl keyTop17hrrrr
theorem keyTop17hrrr_ok : keyTop17hrrr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrrrl_ok, keyTop17hrrrr_ok⟩

def keyTop17hrr := Hull.fork 930 keyTop17hrrl keyTop17hrrr
theorem keyTop17hrr_ok : keyTop17hrr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrrl_ok, keyTop17hrrr_ok⟩

def keyTop17hr := Hull.fork 592 keyTop17hrl keyTop17hrr
theorem keyTop17hr_ok : keyTop17hr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrl_ok, keyTop17hrr_ok⟩

def keyTop17h := Hull.fork 231 keyTop17hl keyTop17hr
theorem keyTop17h_ok : keyTop17h.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hl_ok, keyTop17hr_ok⟩

def keyTop17face := curve 7 1 keyTop17f keyTop17h

def keyTop17 := row keyTop17face 1501
theorem keyTop17cdf1 : segment (cdf 7 keyTop17g) keyTop17f 1 1 = true := by decide +kernel

def keyTop18g := grid Nat.mul 18447261662779191468 1501 keyTop16 keyTop17

def keyTop18f (_ : ℕ) := 19999706390539708773

def keyTop18hllll : Hull :=
  (.fork 2 (.ray 20033901766046430079 179676992706321 8891647225843297)
    (.ray 20060234799280446069 127519766730979 8295587855441028))
theorem keyTop18hllll_ok : keyTop18hllll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlllrl : Hull :=
  (.ray 20100526108241670495 84691592401575 9009318865978925)
theorem keyTop18hlllrl_ok : keyTop18hlllrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlllrr : Hull :=
  (.fork 11 (.ray 20143240644504456683 59445862116602 9763371349006686)
    (.ray 20192315997279990624 43133439059469 5426045719179408))
theorem keyTop18hlllrr_ok : keyTop18hlllrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlllr := Hull.fork 7 keyTop18hlllrl keyTop18hlllrr
theorem keyTop18hlllr_ok : keyTop18hlllr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlllrl_ok, keyTop18hlllrr_ok⟩

def keyTop18hlll := Hull.fork 4 keyTop18hllll keyTop18hlllr
theorem keyTop18hlll_ok : keyTop18hlll.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hllll_ok, keyTop18hlllr_ok⟩

def keyTop18hllrl : Hull :=
  (.fork 23 (.ray 20236840508519576219 32713075506284 2940665314375142)
    (.ray 20280622425496404970 25365071028987 1851688753202368))
theorem keyTop18hllrl_ok : keyTop18hllrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hllrrl : Hull :=
  (.ray 20328079671079932181 19667573847710 1907523612487512)
theorem keyTop18hllrrl_ok : keyTop18hllrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hllrrr : Hull :=
  (.fork 65 (.ray 20376703908678855552 15590962001366 2076327415582670)
    (.ray 20422747099607714505 12776331210507 2510557373904046))
theorem keyTop18hllrrr_ok : keyTop18hllrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hllrr := Hull.fork 47 keyTop18hllrrl keyTop18hllrrr
theorem keyTop18hllrr_ok : keyTop18hllrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hllrrl_ok, keyTop18hllrrr_ok⟩

def keyTop18hllr := Hull.fork 33 keyTop18hllrl keyTop18hllrr
theorem keyTop18hllr_ok : keyTop18hllr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hllrl_ok, keyTop18hllrr_ok⟩

def keyTop18hll := Hull.fork 16 keyTop18hlll keyTop18hllr
theorem keyTop18hll_ok : keyTop18hll.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlll_ok, keyTop18hllr_ok⟩

def keyTop18hlrll : Hull :=
  (.fork 117 (.ray 20472427709864106413 10586273720022 1108959738065999)
    (.ray 20526816137873539015 8771625392982 894295358679961))
theorem keyTop18hlrll_ok : keyTop18hlrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrlrl : Hull :=
  (.ray 20593125379829210577 7030818844259 872669229944082)
theorem keyTop18hlrlrl_ok : keyTop18hlrlrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrlrr : Hull :=
  (.fork 248 (.ray 20645636082454217662 5955939561104 1092565125629141)
    (.ray 20703654690454138195 5045388999675 831729286248836))
theorem keyTop18hlrlrr_ok : keyTop18hlrlrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrlr := Hull.fork 192 keyTop18hlrlrl keyTop18hlrlrr
theorem keyTop18hlrlr_ok : keyTop18hlrlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrlrl_ok, keyTop18hlrlrr_ok⟩

def keyTop18hlrl := Hull.fork 149 keyTop18hlrll keyTop18hlrlr
theorem keyTop18hlrl_ok : keyTop18hlrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrll_ok, keyTop18hlrlr_ok⟩

def keyTop18hlrrll : Hull :=
  (.ray 20762344076070181328 4321581804918 556212095003021)
theorem keyTop18hlrrll_ok : keyTop18hlrrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrlr : Hull :=
  (.fork 504 (.ray 20825638751719136604 3701611371849 692832040146168)
    (.ray 20889708122543447423 3205845669729 550133172063857))
theorem keyTop18hlrrlr_ok : keyTop18hlrrlr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrl := Hull.fork 400 keyTop18hlrrll keyTop18hlrrlr
theorem keyTop18hlrrl_ok : keyTop18hlrrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrrll_ok, keyTop18hlrrlr_ok⟩

def keyTop18hlrrrl : Hull :=
  (.ray 20959016858597050311 2776479058899 416308741267462)
theorem keyTop18hlrrrl_ok : keyTop18hlrrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrrr : Hull :=
  (.fork 841 (.ray 20998844106453435623 2569617275784 404938056288871)
    (.ray 21034270918450748792 2404618549574 473071085003785))
theorem keyTop18hlrrrr_ok : keyTop18hlrrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrr := Hull.fork 752 keyTop18hlrrrl keyTop18hlrrrr
theorem keyTop18hlrrr_ok : keyTop18hlrrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrrrl_ok, keyTop18hlrrrr_ok⟩

def keyTop18hlrr := Hull.fork 630 keyTop18hlrrl keyTop18hlrrr
theorem keyTop18hlrr_ok : keyTop18hlrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrrl_ok, keyTop18hlrrr_ok⟩

def keyTop18hlr := Hull.fork 316 keyTop18hlrl keyTop18hlrr
theorem keyTop18hlr_ok : keyTop18hlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrl_ok, keyTop18hlrr_ok⟩

def keyTop18hl := Hull.fork 87 keyTop18hll keyTop18hlr
theorem keyTop18hl_ok : keyTop18hl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hll_ok, keyTop18hlr_ok⟩

def keyTop18hrlll : Hull :=
  (.fork 1065 (.ray 21077581623504158046 2225462261944 441292760799916)
    (.ray 21116487037517396264 2082562211454 462968618287854))
theorem keyTop18hrlll_ok : keyTop18hrlll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrllrl : Hull :=
  (.ray 21156979347529429080 1948837973459 331766370233002)
theorem keyTop18hrllrl_ok : keyTop18hrllrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrllrr : Hull :=
  (.fork 1458 (.ray 21199211182897812284 1823700356180 336075003623569)
    (.ray 21235790446427379823 1725579373780 369710249947344))
theorem keyTop18hrllrr_ok : keyTop18hrllrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrllr := Hull.fork 1319 keyTop18hrllrl keyTop18hrllrr
theorem keyTop18hrllr_ok : keyTop18hrllr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrllrl_ok, keyTop18hrllrr_ok⟩

def keyTop18hrll := Hull.fork 1179 keyTop18hrlll keyTop18hrllr
theorem keyTop18hrll_ok : keyTop18hrll.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrlll_ok, keyTop18hrllr_ok⟩

def keyTop18hrlrl : Hull :=
  (.fork 1789 (.ray 21281464284679014010 1614777504050 322958160387340)
    (.ray 21321228295054236707 1527897247368 328551369105697))
theorem keyTop18hrlrl_ok : keyTop18hrlrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrlrrl : Hull :=
  (.ray 21362290831425584859 1445691429723 278567187312624)
theorem keyTop18hrlrrl_ok : keyTop18hrlrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrlrrr : Hull :=
  (.fork 2352 (.ray 21405190551155377187 1367908551165 287280977143170)
    (.ray 21449461584270741488 1294310643252 323407720973050))
theorem keyTop18hrlrrr_ok : keyTop18hrlrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrlrr := Hull.fork 2155 keyTop18hrlrrl keyTop18hrlrrr
theorem keyTop18hrlrr_ok : keyTop18hrlrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrlrrl_ok, keyTop18hrlrrr_ok⟩

def keyTop18hrlr := Hull.fork 1949 keyTop18hrlrl keyTop18hrlrr
theorem keyTop18hrlr_ok : keyTop18hrlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrlrl_ok, keyTop18hrlrr_ok⟩

def keyTop18hrl := Hull.fork 1609 keyTop18hrll keyTop18hrlr
theorem keyTop18hrl_ok : keyTop18hrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrll_ok, keyTop18hrlr_ok⟩

def keyTop18hrrll : Hull :=
  (.fork 2842 (.ray 21495901648223745733 1224672541018 279589185626856)
    (.ray 21543870430963073895 1158781194100 242637206306837))
theorem keyTop18hrrll_ok : keyTop18hrrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrlrl : Hull :=
  (.ray 21594121658896089360 1096435014934 260953677805593)
theorem keyTop18hrrlrl_ok : keyTop18hrrlrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrlrr : Hull :=
  (.fork 3712 (.ray 21635552416410143778 1048982064731 265210229230243)
    (.ray 21678700067042286483 1003582845439 257750458613033))
theorem keyTop18hrrlrr_ok : keyTop18hrrlrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrlr := Hull.fork 3411 keyTop18hrrlrl keyTop18hrrlrr
theorem keyTop18hrrlr_ok : keyTop18hrrlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrlrl_ok, keyTop18hrrlrr_ok⟩

def keyTop18hrrl := Hull.fork 3150 keyTop18hrrll keyTop18hrrlr
theorem keyTop18hrrl_ok : keyTop18hrrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrll_ok, keyTop18hrrlr_ok⟩

def keyTop18hrrrll : Hull :=
  (.ray 21734395095959261619 949586839801 217323134468996)
theorem keyTop18hrrrll_ok : keyTop18hrrrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrlr : Hull :=
  (.fork 4767 (.ray 21780924111183907476 908489377198 220128795755421)
    (.ray 21828860798528983103 869170584393 261069426382660))
theorem keyTop18hrrrlr_ok : keyTop18hrrrlr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrl := Hull.fork 4423 keyTop18hrrrll keyTop18hrrrlr
theorem keyTop18hrrrl_ok : keyTop18hrrrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrrll_ok, keyTop18hrrrlr_ok⟩

def keyTop18hrrrrl : Hull :=
  (.ray 21878672948811212740 831553481785 188599673225629)
theorem keyTop18hrrrrl_ok : keyTop18hrrrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrrr : Hull :=
  (.fork 6662 (.ray 21984266563490922925 761132942690 210263728414479)
    (.ray 22067648397551891196 712259529826 175796945821570))
theorem keyTop18hrrrrr_ok : keyTop18hrrrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrr := Hull.fork 5859 keyTop18hrrrrl keyTop18hrrrrr
theorem keyTop18hrrrr_ok : keyTop18hrrrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrrrl_ok, keyTop18hrrrrr_ok⟩

def keyTop18hrrr := Hull.fork 5166 keyTop18hrrrl keyTop18hrrrr
theorem keyTop18hrrr_ok : keyTop18hrrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrrl_ok, keyTop18hrrrr_ok⟩

def keyTop18hrr := Hull.fork 4027 keyTop18hrrl keyTop18hrrr
theorem keyTop18hrr_ok : keyTop18hrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrl_ok, keyTop18hrrr_ok⟩

def keyTop18hr := Hull.fork 2603 keyTop18hrl keyTop18hrr
theorem keyTop18hr_ok : keyTop18hr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrl_ok, keyTop18hrr_ok⟩

def keyTop18h := Hull.fork 944 keyTop18hl keyTop18hr
theorem keyTop18h_ok : keyTop18h.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hl_ok, keyTop18hr_ok⟩

def keyTop18face := curve 8 1 keyTop18f keyTop18h

def keyTop18 := row keyTop18face 7260
theorem keyTop18cdf1 : segment (cdf 8 keyTop18g) keyTop18f 1 1 = true := by decide +kernel
theorem keyTop18mono1 : segment keyTop18face (later keyTop18face) 2500 1 = true := by decide +kernel
theorem keyTop18mono2501 : segment keyTop18face (later keyTop18face) 2500 2501 = true := by decide +kernel
theorem keyTop18mono5001 : segment keyTop18face (later keyTop18face) 2259 5001 = true := by decide +kernel
theorem troot1 : sparseTest 18447261662779191468 14520 keyTop8face keyTop18face topStep (ur (2^19)) 1441 keyLimit = true := by decide +kernel

theorem keyTop8_major : Major 7260 keyTop8 keyTop8face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok keyTop8mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok keyTop8mono2501 i (by omega) b
  · exact segment_ok keyTop8mono5001 i (by omega) he

theorem keyTop18_major : Major 7260 keyTop18 keyTop18face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok keyTop18mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok keyTop18mono2501 i (by omega) b
  · exact segment_ok keyTop18mono5001 i (by omega) he

theorem keyTop_bound {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ (18447261662779191468 : ℕ))
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18)) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ keyLimit / S := by
  have bal8 := bal.2.1
  have bal18 := bal.2.2
  have bal16 := bal18.2.1
  have bal17 := bal18.2.2
  have bal15 := bal17.2.1
  have bal12 := bal16.2.1
  have bal14 := bal15.2.1
  have bal13 := bal14.2.1
  have bal9 := bal13.2.1
  have bal5 := bal12.2.1
  have bal11 := bal12.2.2
  have bal4 := bal11.2.1
  have bal10 := bal11.2.2
  have bal3 := bal10.2.1
  have bal1 := bal9.2.1
  have bal7 := bal8.2.1
  have bal6 := bal7.2.1
  have bal2 := bal3.2.1

  have len : 5 < t0.length := by rw [t0,List.length_replicate]; decide
  have bd0 : Bd π res z shapeTop0 t0 := by
    intro j hj
    rw [shapeTop0, Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have v1 : Bounds 0 5 12 z keyTop0 keyTop0 keyTop1 := zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have bd1 := v1.join hz t0_tb t0_tb len len rfl rfl bal1 bd0 bd0
  have v2 : Bounds 0 12 114 z keyTop1 keyTop1 keyTop2 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd2 := v2.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal2 bd1 bd1
  have v3 : Bounds 4 114 120 z keyTop2 keyTop2 keyTop3 := by
    refine curve_ok hz hu v2.1 v2.1 (by decide) v2.2.1 v2.2.1 keyTop3h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop3cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop3cdf33 i (by omega) h33
    exact segment_ok keyTop3cdf65 i (by omega) (by omega)
  have bd3 := v3.join hz v2.1 v2.1 v2.2.1 v2.2.1 rfl rfl bal3 bd2 bd2
  have v4 : Bounds 4 120 158 z keyTop3 keyTop3 keyTop4 := by
    refine curve_ok hz hu v3.1 v3.1 (by decide) v3.2.1 v3.2.1 keyTop4h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop4cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop4cdf33 i (by omega) h33
    exact segment_ok keyTop4cdf65 i (by omega) (by omega)
  have bd4 := v4.join hz v3.1 v3.1 v3.2.1 v3.2.1 rfl rfl bal4 bd3 bd3
  have v5 : Bounds 5 158 208 z keyTop4 keyTop4 keyTop5 := by
    refine curve_ok hz hu v4.1 v4.1 (by decide) v4.2.1 v4.2.1 keyTop5h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop5cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop5cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop5cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop5cdf97 i (by omega) h97
    exact segment_ok keyTop5cdf129 i (by omega) (by omega)
  have bd5 := v5.join hz v4.1 v4.1 v4.2.1 v4.2.1 rfl rfl bal5 bd4 bd4
  have v6 : Bounds 5 208 546 z keyTop5 keyTop5 keyTop6 := by
    refine curve_ok hz hu v5.1 v5.1 (by decide) v5.2.1 v5.2.1 keyTop6h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop6cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop6cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop6cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop6cdf97 i (by omega) h97
    exact segment_ok keyTop6cdf129 i (by omega) (by omega)
  have bd6 := v6.join hz v5.1 v5.1 v5.2.1 v5.2.1 rfl rfl bal6 bd5 bd5
  have v7 : Bounds 7 546 1501 z keyTop6 keyTop6 keyTop7 := by
    refine curve_ok hz hu v6.1 v6.1 (by decide) v6.2.1 v6.2.1 keyTop7h_ok ?_
    intro i hi he
    exact segment_ok keyTop7cdf1 i (by omega) (by omega)
  have bd7 := v7.join hz v6.1 v6.1 v6.2.1 v6.2.1 rfl rfl bal7 bd6 bd6
  have v8 : Bounds 8 1501 7260 z keyTop7 keyTop7 keyTop8 := by
    refine curve_ok hz hu v7.1 v7.1 (by decide) v7.2.1 v7.2.1 keyTop8h_ok ?_
    intro i hi he
    exact segment_ok keyTop8cdf1 i (by omega) (by omega)
  have bd8 := v8.join hz v7.1 v7.1 v7.2.1 v7.2.1 rfl rfl bal8 bd7 bd7
  have v9 : Bounds 0 12 120 z keyTop1 keyTop1 keyTop9 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd9 := v9.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal9 bd1 bd1
  have v10 : Bounds 4 120 158 z keyTop3 keyTop9 keyTop10 := by
    refine curve_ok hz hu v3.1 v9.1 (by decide) v3.2.1 v9.2.1 keyTop10h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop10cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop10cdf33 i (by omega) h33
    exact segment_ok keyTop10cdf65 i (by omega) (by omega)
  have bd10 := v10.join hz v3.1 v9.1 v3.2.1 v9.2.1 rfl rfl bal10 bd3 bd9
  have v11 : Bounds 5 158 208 z keyTop4 keyTop10 keyTop11 := by
    refine curve_ok hz hu v4.1 v10.1 (by decide) v4.2.1 v10.2.1 keyTop11h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop11cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop11cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop11cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop11cdf97 i (by omega) h97
    exact segment_ok keyTop11cdf129 i (by omega) (by omega)
  have bd11 := v11.join hz v4.1 v10.1 v4.2.1 v10.2.1 rfl rfl bal11 bd4 bd10
  have v12 : Bounds 5 208 546 z keyTop5 keyTop11 keyTop12 := by
    refine curve_ok hz hu v5.1 v11.1 (by decide) v5.2.1 v11.2.1 keyTop12h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop12cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop12cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop12cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop12cdf97 i (by omega) h97
    exact segment_ok keyTop12cdf129 i (by omega) (by omega)
  have bd12 := v12.join hz v5.1 v11.1 v5.2.1 v11.2.1 rfl rfl bal12 bd5 bd11
  have v13 : Bounds 4 120 158 z keyTop9 keyTop9 keyTop13 := by
    refine curve_ok hz hu v9.1 v9.1 (by decide) v9.2.1 v9.2.1 keyTop13h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop13cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop13cdf33 i (by omega) h33
    exact segment_ok keyTop13cdf65 i (by omega) (by omega)
  have bd13 := v13.join hz v9.1 v9.1 v9.2.1 v9.2.1 rfl rfl bal13 bd9 bd9
  have v14 : Bounds 5 158 208 z keyTop13 keyTop13 keyTop14 := by
    refine curve_ok hz hu v13.1 v13.1 (by decide) v13.2.1 v13.2.1 keyTop14h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop14cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop14cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop14cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop14cdf97 i (by omega) h97
    exact segment_ok keyTop14cdf129 i (by omega) (by omega)
  have bd14 := v14.join hz v13.1 v13.1 v13.2.1 v13.2.1 rfl rfl bal14 bd13 bd13
  have v15 : Bounds 5 208 546 z keyTop14 keyTop14 keyTop15 := by
    refine curve_ok hz hu v14.1 v14.1 (by decide) v14.2.1 v14.2.1 keyTop15h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop15cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop15cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop15cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop15cdf97 i (by omega) h97
    exact segment_ok keyTop15cdf129 i (by omega) (by omega)
  have bd15 := v15.join hz v14.1 v14.1 v14.2.1 v14.2.1 rfl rfl bal15 bd14 bd14
  have v16 : Bounds 7 546 1501 z keyTop12 keyTop15 keyTop16 := by
    refine curve_ok hz hu v12.1 v15.1 (by decide) v12.2.1 v15.2.1 keyTop16h_ok ?_
    intro i hi he
    exact segment_ok keyTop16cdf1 i (by omega) (by omega)
  have bd16 := v16.join hz v12.1 v15.1 v12.2.1 v15.2.1 rfl rfl bal16 bd12 bd15
  have v17 : Bounds 7 546 1501 z keyTop15 keyTop15 keyTop17 := by
    refine curve_ok hz hu v15.1 v15.1 (by decide) v15.2.1 v15.2.1 keyTop17h_ok ?_
    intro i hi he
    exact segment_ok keyTop17cdf1 i (by omega) (by omega)
  have bd17 := v17.join hz v15.1 v15.1 v15.2.1 v15.2.1 rfl rfl bal17 bd15 bd15
  have v18 : Bounds 8 1501 7260 z keyTop16 keyTop17 keyTop18 := by
    refine curve_ok hz hu v16.1 v17.1 (by decide) v16.2.1 v17.2.1 keyTop18h_ok ?_
    intro i hi he
    exact segment_ok keyTop18cdf1 i (by omega) (by omega)
  have bd18 := v18.join hz v16.1 v17.1 v16.2.1 v17.2.1 rfl rfl bal18 bd16 bd17
  exact top_join hz hu bal v8.1 v18.1 v8.2.1 v18.2.1 bd8 bd18
    keyTop8_major keyTop18_major troot1

end
end Next60.Cost.Fraction
