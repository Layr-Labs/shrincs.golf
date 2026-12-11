import ShrincsGolfCandidate.S2795.PairEC
import ShrincsGolfCandidate.S2795.PairKPs
/-! # Packed numbers (`PairKPk.lean`)

`pv B n f` holds `f 0, ..., f (n - 1)` in slots of base `B`. One product of two such numbers gives a whole convolution (`pv_mul`), one slot of it a scalar product (`dt_eq`). -/
namespace P512K
open Finset P512G
def pv (B n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * B ^ i
theorem pv_succ (B n : ℕ) (f : ℕ → ℕ) : pv B (n + 1) f = f 0 + B * pv B n fun i => f (i + 1) := by
  unfold pv; rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  congr 1; exact sum_congr rfl fun i _ => by ring
theorem pv_congr {B n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : pv B n f = pv B n g := sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem pv_split (B m k : ℕ) (f : ℕ → ℕ) : pv B (m + k) f = pv B m f + B ^ m * pv B k fun i => f (m + i) := by
  unfold pv; rw [sum_range_add, mul_sum]
  congr 1; exact sum_congr rfl fun i _ => by rw [pow_add]; ring
theorem pv_lt {B n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) : pv B n f < B ^ n := by
  induction n with
  | zero => simp [pv]
  | succ n ih =>
    have e : pv B (n + 1) f = pv B n f + f n * B ^ n := sum_range_succ _ _
    have a := ih fun i hi => h i (by omega)
    have b : (f n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ (h n (by omega))
    rw [e, pow_succ']; nlinarith
theorem pv_mod {B m : ℕ} (k : ℕ) {f : ℕ → ℕ} (h : ∀ i < m, f i < B) : pv B (m + k) f % B ^ m = pv B m f := by
  rw [pv_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pv_lt h)]
theorem pv_div {B m : ℕ} (k : ℕ) {f : ℕ → ℕ} (h : ∀ i < m, f i < B) : pv B (m + k) f / B ^ m = pv B k fun i => f (m + i) := by
  have := pv_lt h
  rw [pv_split, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt this, zero_add]
theorem pv_top {B n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) : pv B (n + 1) f / B ^ n = f n := by
  rw [pv_div 1 h]; simp [pv]
theorem pv_slot {B n k : ℕ} {f : ℕ → ℕ} (hk : k < n) (h : ∀ i < n, f i < B) : pv B n f / B ^ k % B = f k := by
  obtain ⟨j, rfl⟩ : ∃ j, n = k + (j + 1) := ⟨n - k - 1, by omega⟩
  rw [pv_div (j + 1) fun i hi => h i (by omega), pv_succ, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (h _ (by omega))
/-- Convolution. -/
def cv (f g : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range (k + 1), f i * g (k - i)
theorem pv_mul {B n : ℕ} {f g : ℕ → ℕ} (h : ∀ k < n, cv f g k < B) : pv B n f * pv B n g % B ^ n = pv B n (cv f g) := by
  have e : ∃ r, pv B n f * pv B n g = pv B n (cv f g) + B ^ n * r := by
    refine ⟨∑ i ∈ range n, ∑ j ∈ range i, f i * g (n - i + j) * B ^ j, ?_⟩
    have a : pv B n (cv f g) = ∑ i ∈ range n, ∑ j ∈ range (n - i), f i * g j * B ^ (i + j) := by
      rw [← sum_range_diag_flip n fun i j => f i * g j * B ^ (i + j)]
      refine sum_congr rfl fun k _ => ?_
      rw [cv, sum_mul]
      exact sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    rw [a, mul_sum, ← sum_add_distrib]
    unfold pv
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [mul_sum, mul_sum]
    have s := sum_range_add (fun j => f i * B ^ i * (g j * B ^ j)) (n - i) i
    rw [Nat.sub_add_cancel hi.le] at s
    rw [s]
    congr 1
    · exact sum_congr rfl fun j _ => by rw [pow_add]; ring
    · refine sum_congr rfl fun j _ => ?_
      have : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add]; congr 1; omega
      rw [this, pow_add]; ring
  obtain ⟨r, hr⟩ := e
  rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pv_lt h)]

/-- `N % 2 ^ w` and `N / 2 ^ w`. -/
def md (w N : ℕ) : ℕ := Nat.land N (Nat.sub (Nat.pow 2 w) 1)
def sr (N w : ℕ) : ℕ := Nat.shiftRight N w
theorem md_eq (w N : ℕ) : md w N = N % 2 ^ w := Nat.and_two_pow_sub_one_eq_mod N w
theorem sr_eq (N w : ℕ) : sr N w = N / 2 ^ w := Nat.shiftRight_eq_div_pow N w
/-- Go on with an evaluated list. -/
def ev {α β : Type} (l : List α) (k : List α → β) : β := List.rec (motive := fun _ => β) (k []) (fun a t _ => k (a :: t)) l
theorem ev_eq {α β : Type} (l : List α) (k : List α → β) : ev l k = k l := by cases l <;> rfl

/-! ### Lists -/
/-- First entry lowest; first entry highest. -/
def pk (B : ℕ) (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add a (Nat.mul B ih)) l
def rk (B : ℕ) (l : List ℕ) : ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun s => s) (fun a _ ih s => fN (Nat.add (Nat.mul s B) a) ih) l
theorem pk_eq (B : ℕ) (l : List ℕ) : pk B l = pv B l.length fun i => l.getD i 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, pv_succ]
    exact congrArg (fun z => a + B * z) ih
theorem rk_eq (B : ℕ) (l : List ℕ) (s : ℕ) : rk B l s = s * B ^ l.length + pk B l.reverse := by
  induction l generalizing s with
  | nil => simp [rk, pk]
  | cons a l ih =>
    refine (fN_eq _ _).trans ((ih _).trans ?_)
    rw [pk_eq, pk_eq, List.reverse_cons, List.length_append, List.length_singleton, List.length_reverse, List.length_cons, pv_split]
    have e : pv B l.length (fun i => (l.reverse ++ [a]).getD i 0) = pv B l.length fun i => l.reverse.getD i 0 := pv_congr fun i hi => by
      rw [List.getD_append _ _ _ _ (by simpa using hi)]
    have e2 : (pv B 1 fun i => (l.reverse ++ [a]).getD (l.length + i) 0) = a := by simp [pv, List.getD_eq_getElem?_getD]
    rw [e, e2]
    change (s * B + a) * B ^ l.length + _ = _
    ring
theorem mem_bd {m : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a ≤ m) (i : ℕ) : l.getD i 0 ≤ m := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
/-- The first `n` entries. -/
def pkn (B n : ℕ) : List ℕ → ℕ := Nat.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0) (fun _ ih l => List.rec (motive := fun _ => ℕ) 0 (fun a l _ => Nat.add a (Nat.mul B (ih l))) l) n
theorem pkn_eq (B n : ℕ) (l : List ℕ) : pkn B n l = pv B n fun i => get 0 l i := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l with
    | nil => exact (sum_eq_zero fun i _ => by dsimp only; rw [get_eq]; simp).symm
    | cons a l => rw [pv_succ]; exact congrArg (fun z => a + B * z) (ih l)
/-- Scalar product of two packed lists, the second one reversed. -/
def dt (w n N M : ℕ) : ℕ := sr (md (Nat.mul w (Nat.succ n)) (Nat.mul N M)) (Nat.mul w n)
theorem dt_eq {α : Type} {w B m m' : ℕ} (hw : B = 2 ^ w) {L : List α} {f g : α → ℕ} (hf : ∀ a ∈ L, f a ≤ m) (hg : ∀ a ∈ L, g a ≤ m') (hB : L.length * (m * m') < B) (hL : L ≠ []) :
    dt w (L.length - 1) (pk B (L.map f)) (rk B (L.map g) 0) = (L.map fun a => f a * g a).sum := by
  have l1 : 0 < L.length := List.length_pos_iff.mpr hL
  obtain ⟨n, hn⟩ : ∃ n, L.length = n + 1 := ⟨L.length - 1, by omega⟩
  have bf : ∀ i, (L.map f).getD i 0 ≤ m := mem_bd fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact hf b hb
  have bg : ∀ i, (L.map g).reverse.getD i 0 ≤ m' := mem_bd fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha); exact hg b hb
  have c : ∀ k < n + 1, cv (fun i => (L.map f).getD i 0) (fun i => (L.map g).reverse.getD i 0) k < B := fun k hk => by
    refine lt_of_le_of_lt ?_ hB
    unfold cv
    refine (sum_le_card_nsmul _ _ (m * m') fun i _ => Nat.mul_le_mul (bf i) (bg _)).trans ?_
    rw [card_range, smul_eq_mul, hn]; exact Nat.mul_le_mul_right _ (by omega)
  have d : dt w (L.length - 1) (pk B (L.map f)) (rk B (L.map g) 0) = pk B (L.map f) * rk B (L.map g) 0 % B ^ (L.length - 1 + 1) / B ^ (L.length - 1) := by
    unfold dt; rw [sr_eq, md_eq, hw, ← pow_mul, ← pow_mul]; rfl
  rw [d]
  rw [rk_eq, zero_mul, zero_add, pk_eq, pk_eq, List.length_reverse, List.length_map, List.length_map, hn, Nat.add_sub_cancel, pv_mul c, pv_top fun i hi => c i (by omega)]
  have e : ∀ (L : List α) (n : ℕ), L.length = n + 1 → ∑ i ∈ range (n + 1), (L.map f).getD i 0 * (L.map g).getD i 0 = (L.map fun a => f a * g a).sum := by
    intro L n hn
    rw [← hn]; clear hn
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.length_cons, sum_range_succ', add_comm, List.map_cons (f := fun a => f a * g a), List.sum_cons, ← ih]; rfl
  rw [← e L n hn]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  congr 1
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by rw [List.length_map, hn]; omega), List.length_map, hn]
  congr 2; omega

/-! ### Packed series -/
/-- The slots of `N` bound the coefficients `0, ..., q` of `p`, at scale `s`; each slot is at most `m`. -/
def PP (B q m : ℕ) (s : ℚ) (N : ℕ) (p : PS) : Prop := ∃ f : ℕ → ℕ, N = pv B (q + 1) f ∧ ∀ i ≤ q, f i ≤ m ∧ 0 ≤ PowerSeries.coeff i p ∧ PowerSeries.coeff i p * s ≤ f i
section
variable {B q m m' : ℕ} {s s' : ℚ} {N M : ℕ} {p r : PS}
theorem PP.zero : PP B q 0 s 0 0 := ⟨fun _ => 0, by simp [pv], fun i _ => by simp⟩
theorem PP.mono (h : PP B q m s N p) (hm : m ≤ m') : PP B q m' s N p := by
  obtain ⟨f, e, h⟩ := h; exact ⟨f, e, fun i hi => ⟨(h i hi).1.trans hm, (h i hi).2⟩⟩
theorem PP.le (h : PP B q m s N p) (s0 : 0 ≤ s) (hr : ∀ i ≤ q, 0 ≤ PowerSeries.coeff i r ∧ PowerSeries.coeff i r ≤ PowerSeries.coeff i p) : PP B q m s N r := by
  obtain ⟨f, e, h⟩ := h; exact ⟨f, e, fun i hi => ⟨(h i hi).1, (hr i hi).1, (mul_le_mul_of_nonneg_right (hr i hi).2 s0).trans (h i hi).2.2⟩⟩
theorem PP.add (h : PP B q m s N p) (h' : PP B q m' s M r) : PP B q (m + m') s (N + M) (p + r) := by
  obtain ⟨f, rfl, h⟩ := h; obtain ⟨g, rfl, h'⟩ := h'
  refine ⟨fun i => f i + g i, by unfold pv; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring, fun i hi => ?_⟩
  obtain ⟨a, b, c⟩ := h i hi; obtain ⟨a', b', c'⟩ := h' i hi
  rw [map_add]
  exact ⟨Nat.add_le_add a a', by linarith, by push_cast; linarith⟩
theorem PP.smul {c : ℕ} {u t : ℚ} (h : PP B q m s N p) (u0 : 0 ≤ u) (s0 : 0 ≤ s) (hu : u * t ≤ c) : PP B q (c * m) (t * s) (c * N) (PowerSeries.C u * p) := by
  obtain ⟨f, rfl, h⟩ := h
  refine ⟨fun i => c * f i, by unfold pv; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring, fun i hi => ?_⟩
  obtain ⟨a, b, d⟩ := h i hi
  rw [PowerSeries.coeff_C_mul]
  refine ⟨Nat.mul_le_mul_left _ a, mul_nonneg u0 b, ?_⟩
  push_cast
  calc _ = (u * t) * (PowerSeries.coeff i p * s) := by ring
    _ ≤ c * f i := mul_le_mul hu d (mul_nonneg b s0) (by positivity)
theorem PP.mul (h : PP B q m s N p) (h' : PP B q m' s' M r) (s0' : 0 ≤ s') (hB : (q + 1) * (m * m') < B) : PP B q ((q + 1) * (m * m')) (s * s') (N * M % B ^ (q + 1)) (p * r) := by
  obtain ⟨f, rfl, h⟩ := h; obtain ⟨g, rfl, h'⟩ := h'
  have c : ∀ k < q + 1, cv f g k ≤ (q + 1) * (m * m') := fun k hk => by
    unfold cv
    refine (sum_le_card_nsmul _ _ (m * m') fun i hi => ?_).trans ?_
    · have := mem_range.mp hi
      exact Nat.mul_le_mul (h i (by omega)).1 (h' (k - i) (by omega)).1
    · rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨cv f g, pv_mul fun k hk => (c k hk).trans_lt hB, fun k hk => ⟨c k (by omega), ?_, ?_⟩⟩
  · rw [cm]
    exact sum_nonneg fun i hi => by
      have := mem_range.mp hi
      exact mul_nonneg (h i (by omega)).2.1 (h' (k - i) (by omega)).2.1
  · rw [cm, sum_mul]; unfold cv; push_cast
    refine sum_le_sum fun i hi => ?_
    have := mem_range.mp hi
    obtain ⟨-, b, d⟩ := h i (by omega); obtain ⟨-, b', d'⟩ := h' (k - i) (by omega)
    calc _ = (PowerSeries.coeff i p * s) * (PowerSeries.coeff (k - i) r * s') := by ring
      _ ≤ _ := mul_le_mul d d' (mul_nonneg b' s0') (by positivity)
theorem PP.sum {n : ℕ} {N : ℕ → ℕ} {p : ℕ → PS} (h : ∀ i < n, PP B q m s (N i) (p i)) : PP B q (n * m) s (∑ i ∈ range n, N i) (∑ i ∈ range n, p i) := by
  induction n with
  | zero => simpa using PP.zero
  | succ n ih => rw [sum_range_succ, sum_range_succ, Nat.succ_mul]; exact (ih fun i hi => h i (by omega)).add (h n (by omega))
/-- Slot `k`. -/
theorem PP.read (h : PP B q m s N p) (hB : m < B) {k : ℕ} (hk : k ≤ q) : PowerSeries.coeff k p * s ≤ (N / B ^ k % B : ℕ) := by
  obtain ⟨f, rfl, h⟩ := h
  rw [pv_slot (by omega) fun i hi => (h i (by omega)).1.trans_lt hB]
  exact (h k hk).2.2
theorem PP.top (h : PP B q m s N p) (hB : m < B) : PowerSeries.coeff q p * s ≤ (N / B ^ q : ℕ) := by
  obtain ⟨f, rfl, h⟩ := h
  rw [pv_top fun i hi => (h i (by omega)).1.trans_lt hB]
  exact (h q le_rfl).2.2
theorem PP.tab {f : ℕ → ℕ} (h : ∀ i ≤ q, f i ≤ m ∧ 0 ≤ PowerSeries.coeff i p ∧ PowerSeries.coeff i p * s ≤ f i) : PP B q m s (pk B (tab (q + 1) f)) p := by
  refine ⟨f, ?_, h⟩
  rw [pk_eq, P512G.tab, mp_eq, List.length_map, List.length_range]
  exact pv_congr fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
end
/-- All entries are at most `m`. -/
def bd (m : ℕ) (l : List ℕ) : Bool := al (fun a => Nat.ble a m) l
theorem bd_ok {m : ℕ} {l : List ℕ} (h : bd m l = true) : ∀ a ∈ l, a ≤ m := fun a ha => Nat.le_of_ble_eq_true (al_ok h a ha)
theorem mem_tab {α : Type} {n : ℕ} {f : ℕ → α} {a : α} : a ∈ tab n f ↔ ∃ i < n, f i = a := by rw [tab, mp_eq]; simp
theorem bd_tab {m n : ℕ} {f : ℕ → ℕ} (h : bd m (tab n f) = true) : ∀ i < n, f i ≤ m := fun i hi => bd_ok h _ (mem_tab.mpr ⟨i, hi, rfl⟩)

/-! ### Draws one at a time -/
/-- Slot `29 j + k` holds `v j k`. One more draw: `A` cells add to `j`, `C` to `k`, `G` to neither. -/
def stp (w W A C G N : ℕ) : ℕ := Nat.add (Nat.mul A (sr N W)) (Nat.add (Nat.mul C (sr N w)) (Nat.mul G N))
def SP (B n m N : ℕ) (v : ℕ → ℕ) : Prop := N = pv B n v ∧ ∀ i, v i ≤ m ∧ (n ≤ i → v i = 0)
theorem SP.sh {B n m N : ℕ} {v : ℕ → ℕ} (h : SP B n m N v) (hB : m < B) (k : ℕ) : SP B n m (N / B ^ k) fun i => v (k + i) := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨?_, fun i => ⟨(h _).1, fun hi => (h _).2 (by omega)⟩⟩
  have B0 : 0 < B := by omega
  have l : ∀ i, v i < B := fun i => (h i).1.trans_lt hB
  rcases le_total k n with hk | hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pv_div j fun i _ => l i, add_comm k j, pv_split]
    have : (pv B k fun i => v (k + (j + i))) = 0 := sum_eq_zero fun i _ => by dsimp only; rw [(h _).2 (by omega), zero_mul]
    rw [this, mul_zero, add_zero]
  · rw [Nat.div_eq_of_lt ((pv_lt fun i _ => l i).trans_le (Nat.pow_le_pow_right B0 hk))]
    exact (sum_eq_zero fun i _ => by dsimp only; rw [(h _).2 (by omega), zero_mul]).symm
theorem SP.stp {w B n m N : ℕ} {v : ℕ → ℕ} (hw : B = 2 ^ w) (h : SP B n m N v) (hB : m < B) (A C G : ℕ) : SP B n ((A + C + G) * m) (stp w (29 * w) A C G N) fun i => A * v (29 + i) + (C * v (1 + i) + G * v i) := by
  obtain ⟨a, a'⟩ := h.sh hB 29; obtain ⟨b, b'⟩ := h.sh hB 1; obtain ⟨c, c'⟩ := h
  rw [pow_one] at b
  refine ⟨?_, fun i => ⟨?_, fun hi => ?_⟩⟩
  · have d : P512K.stp w (29 * w) A C G N = A * (N / B ^ 29) + (C * (N / B) + G * N) := by
      unfold P512K.stp; rw [sr_eq, sr_eq, hw, ← pow_mul, mul_comm w 29]; rfl
    rw [d]
    rw [a, b, c]
    unfold pv; simp only [mul_sum]; rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  · have := Nat.mul_le_mul_left A (a' i).1; have := Nat.mul_le_mul_left C (b' i).1; have := Nat.mul_le_mul_left G (c' i).1
    nlinarith
  · have a := (a' i).2 hi; have b := (b' i).2 hi; have c := (c' i).2 hi
    dsimp only at a b ⊢; rw [a, b, c]; simp
/-- `N, f N, ..., f (... N)`. -/
def its (f : ℕ → ℕ) (n : ℕ) : ℕ → List ℕ := Nat.rec (motive := fun _ => ℕ → List ℕ) (fun N => [N]) (fun _ ih N => N :: fN (f N) ih) n
theorem its_get (f : ℕ → ℕ) (n : ℕ) : ∀ N i, i ≤ n → get 0 (its f n N) i = f^[i] N := by
  induction n with
  | zero => intro N i hi; obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    intro N i hi
    cases i with
    | zero => rfl
    | succ i => exact (ih (f N) i (by omega)).trans (Function.iterate_succ_apply f i N).symm
open P512S in
/-- **Mean over `H` draws.** -/
theorem stp_ok {w B n m N R A C G M : ℕ} {v : ℕ → ℕ} {F : ℕ → ℕ → ℚ} {e : ℚ} (hw : B = 2 ^ w) (h : SP B n m N v) (hM : M = A + C + G) (M0 : 0 < M) (hF : ∀ j k, j + k ≤ R → F j k * e ≤ v (29 * j + k)) (H : ℕ) (hB : m * M ^ H < B) :
    ∃ v', SP B n (m * M ^ H) ((P512K.stp w (29 * w) A C G)^[H] N) v' ∧ ∀ j k, j + k + H ≤ R → tri H (A / M) (C / M) (G / M) (fun j' k' => F (j + j') (k + k')) * (M ^ H * e) ≤ v' (29 * j + k) := by
  have M1 : (0 : ℚ) < M := by exact_mod_cast M0
  induction H with
  | zero => exact ⟨v, by simpa using h, fun j k hj => by simpa [tri, bin] using hF j k (by omega)⟩
  | succ H ih =>
    have le : m * M ^ H ≤ m * M ^ (H + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right M0 (by omega))
    obtain ⟨u, a, b⟩ := ih (le.trans_lt hB)
    refine ⟨fun i => A * u (29 + i) + (C * u (1 + i) + G * u i), ?_, fun j k hj => ?_⟩
    · have := a.stp hw (le.trans_lt hB) A C G
      rw [Function.iterate_succ_apply', show m * M ^ (H + 1) = (A + C + G) * (m * M ^ H) by rw [← hM]; ring]
      exact this
    · rw [tri_succ]
      have x := b (j + 1) k (by omega); have y := b j (k + 1) (by omega); have z := b j k (by omega)
      rw [show 29 * (j + 1) + k = 29 + (29 * j + k) by ring] at x
      rw [show 29 * j + (k + 1) = 1 + (29 * j + k) by ring] at y
      have x := mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℚ) A)
      have y := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℚ) C)
      have z := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℚ) G)
      push_cast
      refine le_trans (le_of_eq ?_) (add_le_add x (add_le_add y z))
      simp only [add_assoc, add_comm 1]
      field_simp
      ring
end P512K
