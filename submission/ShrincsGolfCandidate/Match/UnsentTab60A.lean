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
