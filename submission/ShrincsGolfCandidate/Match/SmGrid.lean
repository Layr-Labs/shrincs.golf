import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Shared few-time merges

All counts are over raw answers. We first bound a circular grid intersection,
then count raw preimages by the quotient of the central answer. We retain the
integer endpoints until after marginalising over undisclosed coordinates.
-/

namespace ShrincsGolfCandidate.SmGrid
open Finset

def T : ℕ := 2 ^ 256
def M : ℕ := 135 * 2 ^ 121
def B : ℕ := 2 ^ 64
def L : ℚ := (T : ℚ) / M
def D : ℚ := L / B
def N : ℕ := T / M
def K : ℕ := N / B
def s0 : ℕ := 135 * 2 ^ 57
def s1 : ℕ := 18225 * 2 ^ 50

theorem parameters :
    (s0 : ℚ) = (M : ℚ) / B ∧ (s1 : ℚ) = (M : ℚ) / D ∧
    N < L ∧ L < (N : ℚ) + 1 ∧ K < D ∧ D < (K : ℚ) + 1 := by
  decide +kernel

def X (h : ℕ) := h % M
def Q (h : ℕ) := h / M
def A0 (q : ℕ) := (q % B) * s0
def A1 (q : ℕ) := (q / B) * s1
def syn (A : ℕ → ℕ) (h h' : ℕ) := (X h + X h' + Q h' + A (Q h)) % M
def Y0 := syn A0
def Y1 := syn A1
def Y2 := syn A0

private theorem xpos (h : ℕ) : X h < M := Nat.mod_lt _ (by decide : 0 < M)

private theorem qbound {h : ℕ} (hh : h < T) : Q h < N + 1 := by
  norm_num [Q, N, T, M] at *
  omega

private theorem reconstruct (h : ℕ) : X h + M * Q h = h := Nat.mod_add_div h M

/-- Inject into the quotient rows. The last row may be incomplete. -/
private theorem fresh (f : ℕ → ℕ) (g : ℕ) :
    #{h ∈ range T | (X h + f (Q h)) % M = g} ≤ N + 1 := by
  refine (card_le_card_of_injOn (t := range (N + 1)) Q ?_ ?_).trans (card_range _).le
  · intro h hh
    exact mem_range.mpr (qbound (mem_range.mp (mem_filter.mp hh).1))
  intro a ha b hb he
  have eq := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  rw [he] at eq
  have hx : X a = X b := by
    have ha' := xpos a
    have hb' := xpos b
    unfold M at *
    norm_num at eq ha' hb'
    omega
  calc
    a = X a + M * Q a := (reconstruct a).symm
    _ = b := by rw [he, hx, reconstruct]

/-- Divide both sides by T for the mass bound 1/M + 1/T. -/
theorem modM_mass (g : ℕ) : #{h ∈ range T | X h = g} ≤ T / M + 1 := by
  simpa only [N, Nat.add_zero, X, Nat.mod_mod] using! fresh (fun _ => 0) g

/-- Works for either grid, even for an arbitrary function of the quotient. -/
theorem syn_fresh (A : ℕ → ℕ) (other g : ℕ) :
    #{h ∈ range T | syn A h other = g} ≤ T / M + 1 ∧
    #{h ∈ range T | syn A other h = g} ≤ T / M + 1 := by
  constructor
  · simpa only [N, syn, Nat.add_assoc] using fresh (fun q => X other + Q other + A q) g
  · simpa only [N, syn, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      fresh (fun q => X other + q + A (Q other)) g

/-- Normalization for both fresh-answer estimates. -/
theorem fresh_mass {k : ℕ} (hk : k ≤ T / M + 1) :
    (k : ℚ) / T ≤ 1 / (M : ℚ) + 1 / T := by
  rw [div_le_iff₀ (by decide +kernel : (0 : ℚ) < T)]
  exact le_trans (Nat.cast_le.mpr hk) (by decide +kernel)

/-! ## Counting multiples in a circular interval -/

/-- The quotient required at a satellite when the target after subtracting
the two remainders is t and the central answer contributes offset z. -/
def needed (t z : ℕ) := (t + M - z) % M

def grid (k s t n : ℕ) := {i ∈ range k | needed t (i * s) < n}

private def pref (k s t d : ℕ) := min k ((t + s - d) / s)

private theorem pref_card (k s t d : ℕ) (hs : 0 < s) :
    #{i ∈ range k | i * s + d ≤ t} = pref k s t d := by
  suffices {i ∈ range k | i * s + d ≤ t} = range (pref k s t d) by
    rw [this, card_range]
  ext i
  simp only [mem_filter, mem_range, pref, lt_min_iff, Nat.lt_iff_add_one_le,
    Nat.le_div_iff_mul_le hs, Nat.add_mul, one_mul]
  omega

/-- Count both possible lifts t and t+M. At the second lift every
grid point passes the upper cutoff. The prefix minima retain the wrap gap. -/
private theorem grid_eq (k s t n : ℕ) (hs : 0 < s) (ht : t < M) (hn : n < M)
    (hk : ∀ i < k, i * s < M) :
    (grid k s t n).card + pref k s t n + pref k s (t + M) n = pref k s t 0 + k := by
  rw [← pref_card k s t n hs, ← pref_card k s (t + M) n hs, ← pref_card k s t 0 hs]
  have ones : k = ∑ _i ∈ range k, (1 : ℕ) := by simp
  unfold grid
  simp only [card_filter]
  conv_rhs => rhs; rw [ones]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hz := hk i (mem_range.mp hi)
  simp only [needed, Nat.add_zero]
  norm_num [M] at ht hn hz ⊢
  split_ifs <;> omega

def cols := N / s0
def rows := N / s1

theorem columns_count (t n : ℕ) (ht : t < M) (hn : N ≤ n) (hn' : n ≤ N + 1) :
    cols ≤ (grid B s0 t n).card ∧ (grid B s0 t n).card ≤ cols + 1 := by
  have hc := grid_eq B s0 t n (by decide) ht (hn'.trans_lt (by decide)) (by
    norm_num [B, s0, M]
    intro i hi
    omega)
  norm_num [cols, pref, N, M, T, B, s0] at *
  omega

theorem rows_count (k t n : ℕ) (ht : t < M) (hn : N ≤ n) (hn' : n ≤ N + 1)
    (hk : K ≤ k) (hk' : k ≤ K + 1) :
    rows - 1 ≤ (grid k s1 t n).card ∧ (grid k s1 t n).card ≤ rows + 2 := by
  have hc := grid_eq k s1 t n (by decide) ht (hn'.trans_lt (by decide)) (by
    intro i hi
    have := hi.trans_le hk'
    norm_num [K, N, M, T, B, s1] at this ⊢
    omega)
  norm_num [rows, pref, K, N, M, T, B, s1] at *
  omega

/-! ## Raw answers and the quotient grid -/

abbrev Node := Fin M

/-- Number of quotients at a fixed remainder. -/
def n (x : Node) := if x.val < T % M then N + 1 else N

theorem n_bounds (x : Node) : N ≤ n x ∧ n x ≤ N + 1 := by
  unfold n
  split <;> omega

def pack (x : Node) (q : ℕ) := x.val + M * q

private theorem pack_lt (x : Node) (q : ℕ) : pack x q < T ↔ q < n x := by
  have hx := x.isLt
  norm_num [pack, n, N, T, M] at *
  split <;> omega

@[simp] private theorem pack_X (x : Node) (q : ℕ) : X (pack x q) = x.val := by
  simp [pack, X, Nat.mod_eq_of_lt x.isLt]

@[simp] private theorem pack_Q (x : Node) (q : ℕ) : Q (pack x q) = q := by
  have hx := x.isLt
  norm_num [pack, Q, M] at *
  omega

private theorem pack_of_X {h : ℕ} {x : Node} (hx : X h = x.val) : pack x (Q h) = h := by
  rw [pack, ← hx, reconstruct]

private theorem valid {h : ℕ} {x : Node} (hh : h < T) (hx : X h = x.val) :
    Q h < n x := (pack_lt _ _).mp (by rwa [pack_of_X hx])

/-- Target after removing both fast outputs. -/
def shift (x w y : Node) : ℕ := (y.val + 2 * M - (x.val + w.val)) % M

private theorem shift_lt (x w y : Node) : shift x w y < M :=
  Nat.mod_lt _ (by decide : 0 < M)

private theorem solve (x w y : Node) (q z : ℕ) (hq : q < M) (hz : z < M) :
    (x.val + w.val + q + z) % M = y.val ↔ q = needed (shift x w y) z := by
  have hx := x.isLt
  have hw := w.isLt
  have hy := y.isLt
  norm_num [shift, needed, M] at *
  omega

private theorem A0_lt (q : ℕ) : A0 q < M := by
  norm_num [A0, B, s0, M]
  omega

private theorem A1_lt {q : ℕ} (hq : q < N + 1) : A1 q < M := by
  norm_num [A1, B, s1, M, N, T] at *
  omega

private theorem spoke (A : ℕ → ℕ) {h : ℕ} {x : Node} (hx : X h = x.val)
    (hz : A (Q h) < M) (w y : Node) (b : ℕ) :
    (b < T ∧ X b = w.val ∧ syn A h b = y.val) ↔
      needed (shift x w y) (A (Q h)) < n w ∧
      b = pack w (needed (shift x w y) (A (Q h))) := by
  constructor
  · rintro ⟨hb, hw, he⟩
    rw [syn, hx, hw] at he
    have eq := (solve x w y (Q b) _ ((qbound hb).trans (by decide)) hz).mp he
    rw [← eq]
    exact ⟨valid hb hw, (pack_of_X hw).symm⟩
  · rintro ⟨hn, rfl⟩
    refine ⟨(pack_lt _ _).mpr hn, pack_X _ _, ?_⟩
    rw [syn, hx, pack_X, pack_Q]
    exact (solve x w y _ _ (hn.trans_le ((n_bounds w).2.trans (by decide))) hz).mpr rfl

-- Keep elaboration from trying to enumerate large finite ranges.
attribute [local irreducible] T

abbrev Triple := ℕ × ℕ × ℕ
abbrev Pair := ℕ × ℕ
def triples := range T ×ˢ range T ×ˢ range T
def pairs := range T ×ˢ range T

def fiber5 (x w v y z : Node) := {p ∈ triples |
  X p.1 = x.val ∧ X p.2.1 = w.val ∧ X p.2.2 = v.val ∧
  Y0 p.1 p.2.1 = y.val ∧ Y1 p.1 p.2.2 = z.val}
def fiber3 (x w y : Node) := {p ∈ pairs |
  X p.1 = x.val ∧ X p.2 = w.val ∧ Y2 p.1 p.2 = y.val}

def N5 (x w v y z : Node) := (fiber5 x w v y z).card
def N3 (x w y : Node) := (fiber3 x w y).card

private theorem mem5 (x w v y z : Node) (a b c : ℕ) :
    (a,b,c) ∈ fiber5 x w v y z ↔
    (a < T ∧ X a = x.val) ∧ (b < T ∧ X b = w.val ∧ syn A0 a b = y.val) ∧
      (c < T ∧ X c = v.val ∧ syn A1 a c = z.val) := by
  rw [fiber5, triples, mem_filter, mem_product, mem_product, mem_range, mem_range, mem_range]
  dsimp only [Y0, Y1]
  constructor
  · rintro ⟨⟨ha,hb,hc⟩,hx,hw,hv,hy,hz⟩
    exact ⟨⟨ha,hx⟩, ⟨hb,hw,hy⟩, hc,hv,hz⟩
  · rintro ⟨⟨ha,hx⟩,⟨hb,hw,hy⟩,hc,hv,hz⟩
    exact ⟨⟨ha,hb,hc⟩,hx,hw,hv,hy,hz⟩

private theorem mem3 (x w y : Node) (a b : ℕ) :
    (a,b) ∈ fiber3 x w y ↔
    (a < T ∧ X a = x.val) ∧ (b < T ∧ X b = w.val ∧ syn A0 a b = y.val) := by
  rw [fiber3, pairs, mem_filter, mem_product, mem_range, mem_range]
  dsimp only [Y2]
  constructor
  · rintro ⟨⟨ha,hb⟩,hx,hw,hy⟩
    exact ⟨⟨ha,hx⟩,hb,hw,hy⟩
  · rintro ⟨⟨ha,hx⟩,hb,hw,hy⟩
    exact ⟨⟨ha,hb⟩,hx,hw,hy⟩

/-- Bijection to the central quotients passing both circular tests. -/
theorem count5_eq (x w v y z : Node) :
    N5 x w v y z = #{q ∈ range (n x) |
      needed (shift x w y) (A0 q) < n w ∧ needed (shift x v z) (A1 q) < n v} := by
  unfold N5
  refine card_bij' (fun p _ => Q p.1)
    (fun q _ => (pack x q, pack w (needed (shift x w y) (A0 q)),
      pack v (needed (shift x v z) (A1 q)))) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c⟩ hp
    rw [mem5] at hp
    obtain ⟨⟨ha,hx⟩,hb,hc⟩ := hp
    exact mem_filter.mpr ⟨mem_range.mpr (valid ha hx),
      ((spoke A0 hx (A0_lt _) w y b).mp hb).1,
      ((spoke A1 hx (A1_lt (qbound ha)) v z c).mp hc).1⟩
  · intro q hq
    rw [mem_filter, mem_range] at hq
    have hw := hq.2.1
    have hv := hq.2.2
    have ha := (pack_lt x q).mpr hq.1
    rw [mem5, spoke A0 (pack_X x q) (A0_lt _), spoke A1 (pack_X x q) (A1_lt (qbound ha)),
      pack_Q]
    exact ⟨⟨ha, pack_X _ _⟩, ⟨hw,rfl⟩, hv,rfl⟩
  · rintro ⟨a,b,c⟩ hp
    rw [mem5] at hp
    obtain ⟨⟨ha,hx⟩,hb,hc⟩ := hp
    exact Prod.ext (pack_of_X hx) (Prod.ext
      ((spoke A0 hx (A0_lt _) w y b).mp hb).2.symm
      ((spoke A1 hx (A1_lt (qbound ha)) v z c).mp hc).2.symm)
  · intro q _
    exact pack_Q x q

theorem count3_eq (x w y : Node) :
    N3 x w y = #{q ∈ range (n x) | needed (shift x w y) (A0 q) < n w} := by
  unfold N3
  refine card_bij' (fun p _ => Q p.1)
    (fun q _ => (pack x q, pack w (needed (shift x w y) (A0 q)))) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    rw [mem3] at hp
    obtain ⟨⟨ha,hx⟩,hb⟩ := hp
    exact mem_filter.mpr ⟨mem_range.mpr (valid ha hx), ((spoke A0 hx (A0_lt _) w y b).mp hb).1⟩
  · intro q hq
    rw [mem_filter, mem_range] at hq
    rw [mem3, spoke A0 (pack_X x q) (A0_lt _), pack_Q]
    exact ⟨⟨(pack_lt x q).mpr hq.1, pack_X _ _⟩, hq.2,rfl⟩
  · rintro ⟨a,b⟩ hp
    rw [mem3] at hp
    have hx := hp.1.2
    have hb := hp.2
    exact Prod.ext (pack_of_X hx) ((spoke A0 hx (A0_lt _) w y b).mp hb).2.symm
  · intro q _
    exact pack_Q x q

/-! ## Rectangular bounds including the partial row -/

attribute [local irreducible] B
private theorem rectangle (k : ℕ) (p r : ℕ → Prop) [DecidablePred p] [DecidablePred r] :
    #{q ∈ range (k * B) | p (q % B) ∧ r (q / B)} =
      #{j ∈ range B | p j} * #{i ∈ range k | r i} := by
  rw [← card_product]
  refine card_bij' (fun q _ => (q % B, q / B)) (fun ij _ => ij.1 + B * ij.2) ?_ ?_ ?_ ?_
  · intro q hq
    rw [mem_filter, mem_range] at hq
    rw [mem_product, mem_filter, mem_filter, mem_range, mem_range]
    exact ⟨⟨Nat.mod_lt _ (by decide +kernel), hq.2.1⟩,
      (Nat.div_lt_iff_lt_mul (by decide +kernel : 0 < B)).mpr hq.1, hq.2.2⟩
  · rintro ⟨j,i⟩ hij
    rw [mem_product, mem_filter, mem_filter, mem_range, mem_range] at hij
    have hj : j < B := hij.1.1
    have hi : i < k := hij.2.1
    have ed : (j + B * i) / B = i := by norm_num [B] at hj ⊢; omega
    rw [mem_filter, mem_range, ← Nat.div_lt_iff_lt_mul (by decide +kernel : 0 < B),
      ed, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    exact ⟨hi,hij.1.2,hij.2.2⟩
  · intro q _
    exact Nat.mod_add_div q B
  · rintro ⟨j,i⟩ hij
    have hj : j < B := mem_range.mp (mem_filter.mp (mem_product.mp hij).1).1
    apply Prod.ext
    · exact (Nat.add_mul_mod_self_left j B i).trans (Nat.mod_eq_of_lt hj)
    · change (j + B * i) / B = i
      norm_num [B] at hj ⊢
      omega

private theorem sandwich (x : Node) (p r : ℕ → Prop) [DecidablePred p] [DecidablePred r] :
    #{j ∈ range B | p j} * #{i ∈ range K | r i} ≤
      #{q ∈ range (n x) | p (q % B) ∧ r (q / B)} ∧
    #{q ∈ range (n x) | p (q % B) ∧ r (q / B)} ≤
      #{j ∈ range B | p j} * #{i ∈ range (K+1) | r i} := by
  rw [← rectangle, ← rectangle]
  have hl : K * B ≤ N := Nat.div_mul_le_self _ _
  have hu : N + 1 ≤ (K + 1) * B := by decide +kernel
  exact ⟨card_le_card (filter_subset_filter _ (range_mono (hl.trans (n_bounds x).1))),
    card_le_card (filter_subset_filter _ (range_mono ((n_bounds x).2.trans hu)))⟩

def lo5 := cols * (rows - 1)
def hi5 := (cols + 1) * (rows + 2)
def lo3 := cols * K
def hi3 := (cols + 1) * (K + 1)

/-- Integer endpoints for a prescribed triple output and a prescribed pair output. -/
theorem group_count (x w v y z a b c : Node) :
    (lo5 ≤ N5 x w v y z ∧ N5 x w v y z ≤ hi5) ∧
    (lo3 ≤ N3 a b c ∧ N3 a b c ≤ hi3) := by
  rw [count5_eq, count3_eq]
  constructor
  · have col := columns_count _ _ (shift_lt x w y) (n_bounds w).1 (n_bounds w).2
    have low := rows_count K _ _ (shift_lt x v z) (n_bounds v).1 (n_bounds v).2
      le_rfl (Nat.le_succ _)
    have high := rows_count (K+1) _ _ (shift_lt x v z) (n_bounds v).1 (n_bounds v).2
      (Nat.le_succ _) le_rfl
    have h := sandwich x (fun j => needed (shift x w y) (j * s0) < n w)
      (fun i => needed (shift x v z) (i * s1) < n v)
    exact ⟨(Nat.mul_le_mul col.1 low.1).trans h.1, h.2.trans (Nat.mul_le_mul col.2 high.2)⟩
  · have col := columns_count _ _ (shift_lt a b c) (n_bounds b).1 (n_bounds b).2
    have h := sandwich a (fun j => needed (shift a b c) (j * s0) < n b) (fun _ => True)
    simp only [and_true, filter_true, card_range] at h
    exact ⟨(Nat.mul_le_mul_right K col.1).trans h.1,
      h.2.trans (Nat.mul_le_mul_right (K+1) col.2)⟩

/-- Rational form of the component estimates, relative to uniform counts. -/
theorem group_count_rat (x w v y z a b c : Node) :
    ((1 - 287 / (100 * B : ℚ)) * (T : ℚ)^3 / (M : ℚ)^5 ≤ N5 x w v y z ∧
      (N5 x w v y z : ℚ) ≤ (1 + 177 / (100 * B : ℚ)) * (T : ℚ)^3 / (M : ℚ)^5) ∧
    ((1 - 159 / (100 * B : ℚ)) * (T : ℚ)^2 / (M : ℚ)^3 ≤ N3 a b c ∧
      (N3 a b c : ℚ) ≤ (1 + 58 / (100 * B : ℚ)) * (T : ℚ)^2 / (M : ℚ)^3) := by
  have h := group_count x w v y z a b c
  exact ⟨⟨le_trans (by decide +kernel) (Nat.cast_le.mpr h.1.1),
    le_trans (Nat.cast_le.mpr h.1.2) (by decide +kernel)⟩,
    le_trans (by decide +kernel) (Nat.cast_le.mpr h.2.1),
    le_trans (Nat.cast_le.mpr h.2.2) (by decide +kernel)⟩

/-! ## The eight outputs of a masked group -/

abbrev Raw := Triple × Pair
abbrev Lane := Fin 8
abbrev Values := Lane → Node
def answers : Finset Raw := triples ×ˢ pairs

private def fast (a : ℕ) : Node := ⟨X a, xpos a⟩
private def synth (A : ℕ → ℕ) (a b : ℕ) : Node :=
  ⟨syn A a b, Nat.mod_lt _ (by decide : 0 < M)⟩

/-- Inputs in order ((3,4,5),(6,7)), outputs indexed by lane 0 through 7. -/
def output (h : Raw) : Values :=
  let (a,b,c) := h.1
  let (d,e) := h.2
  ![synth A0 a b, synth A1 a c, synth A0 d e, fast a, fast b, fast c, fast d, fast e]

theorem answers_card : answers.card = T ^ 5 := by
  simp only [answers, triples, pairs, card_product, card_range]
  simp only [pow_succ, pow_zero, one_mul, Nat.mul_assoc]

def lo8 := lo5 * lo3
def hi8 := hi5 * hi3
def N8 (v : Values) := #{h ∈ answers | output h = v}

private theorem output_eq (h : Raw) (v : Values) :
    output h = v ↔
      (X h.1.1 = (v 3).val ∧ X h.1.2.1 = (v 4).val ∧ X h.1.2.2 = (v 5).val ∧
        Y0 h.1.1 h.1.2.1 = (v 0).val ∧ Y1 h.1.1 h.1.2.2 = (v 1).val) ∧
      (X h.2.1 = (v 6).val ∧ X h.2.2 = (v 7).val ∧ Y2 h.2.1 h.2.2 = (v 2).val) := by
  constructor
  · rintro rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  · rintro ⟨⟨ha,hb,hc,hy,hz⟩,hd,he,hu⟩
    funext i
    apply Fin.ext
    fin_cases i
    · exact hy
    · exact hz
    · exact hu
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he

theorem count8_eq (v : Values) :
    N8 v = N5 (v 3) (v 4) (v 5) (v 0) (v 1) * N3 (v 6) (v 7) (v 2) := by
  unfold N8 N5 N3 answers fiber5 fiber3
  rw [← card_product, ← filter_product]
  apply congrArg Finset.card
  ext h
  rw [mem_filter, mem_filter, output_eq]

theorem count8_bounds (v : Values) : lo8 ≤ N8 v ∧ N8 v ≤ hi8 := by
  rw [count8_eq]
  have h := group_count (v 3) (v 4) (v 5) (v 0) (v 1) (v 6) (v 7) (v 2)
  exact ⟨Nat.mul_le_mul h.1.1 h.2.1, Nat.mul_le_mul h.1.2 h.2.2⟩

theorem count8_rat (v : Values) :
    (1 - 446 / (100 * B : ℚ)) * (T : ℚ)^5 / (M : ℚ)^8 ≤ N8 v ∧
    (N8 v : ℚ) ≤ (1 + 235 / (100 * B : ℚ)) * (T : ℚ)^5 / (M : ℚ)^8 := by
  exact ⟨le_trans (by decide +kernel) (Nat.cast_le.mpr (count8_bounds v).1),
    le_trans (Nat.cast_le.mpr (count8_bounds v).2) (by decide +kernel)⟩

/-! ## Conditioning on an arbitrary disclosure -/
attribute [local irreducible] M

/-- d is a transcript padded by arbitrary values off S. -/
def compatible (S : Finset Lane) (d : Values) : Finset Values :=
  {v | ∀ i ∈ S, v i = d i}

def preimages (U : Finset Values) := {h ∈ answers | output h ∈ U}

def given (S : Finset Lane) (d : Values) := preimages (compatible S d)

theorem mem_given (S : Finset Lane) (d : Values) (h : Raw) :
    h ∈ given S d ↔ h ∈ answers ∧ ∀ i ∈ S, output h i = d i := by
  rw [given, preimages, mem_filter, compatible, mem_filter, iff_true_intro (mem_univ _), true_and]

private theorem preimages_bounds (U : Finset Values) :
    U.card * lo8 ≤ (preimages U).card ∧ (preimages U).card ≤ U.card * hi8 := by
  have he : (preimages U).card = ∑ v ∈ U, N8 v :=
    (sum_card_fiberwise_eq_card_filter answers U output).symm
  rw [he]
  constructor
  · exact (sum_const_nat (s := U) (f := fun _ => lo8) (m := lo8) (fun _ _ => rfl)).symm.le.trans
      (sum_le_sum (fun v _ => (count8_bounds v).1))
  · exact (sum_le_sum (s := U) (g := fun _ => hi8) (fun v _ => (count8_bounds v).2)).trans
      (sum_const_nat (fun _ _ => rfl)).le

/-- Each completion having i = g yields exactly M unrestricted completions,
by restoring the old i-coordinate. No independence of raw fibers is assumed. -/
theorem compatible_card (S : Finset Lane) (d : Values) (i : Lane) (hi : i ∉ S) (g : Node) :
    #{v ∈ compatible S d | v i = g} * M = (compatible S d).card := by
  have keep (v : Values) (hv : v ∈ compatible S d) (x : Node) :
      Function.update v i x ∈ compatible S d := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    rw [Function.update_of_ne hji]
    exact (mem_filter.mp hv).2 j hj
  let U := {v ∈ compatible S d | v i = g}
  have eq : (U ×ˢ (univ : Finset Node)).card = U.card * M := by
    rw [card_product, card_fin]
  refine eq.symm.trans ?_
  refine card_bij' (fun vx _ => Function.update vx.1 i vx.2)
    (fun v _ => (Function.update v i g, v i)) ?_ ?_ ?_ ?_
  · intro vx h
    exact keep _ (mem_filter.mp (mem_product.mp h).1).1 _
  · intro v hv
    exact mem_product.mpr ⟨mem_filter.mpr ⟨keep _ hv _, Function.update_self ..⟩, mem_univ _⟩
  · rintro ⟨v,x⟩ hv
    have hg : v i = g := (mem_filter.mp (mem_product.mp hv).1).2
    exact Prod.ext (by simp [← hg]) (Function.update_self ..)
  · intro v _
    simp

private theorem hits_eq (S : Finset Lane) (d : Values) (i : Lane) (g : Node) :
    {h ∈ given S d | output h i = g} = preimages {v ∈ compatible S d | v i = g} := by
  ext h
  simp only [given, preimages, mem_filter, and_assoc]

theorem given_pos (S : Finset Lane) (d : Values) : 0 < (given S d).card := by
  have hd : d ∈ compatible S d := mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
  exact lt_of_lt_of_le (Nat.mul_pos (card_pos.mpr ⟨d,hd⟩) (by decide +kernel : 0 < lo8))
    (preimages_bounds (compatible S d)).1

/-- Retain the *unrounded* integer endpoints in the ratio. -/
theorem group_hidden_count (S : Finset Lane) (d : Values) (i : Lane) (hi : i ∉ S) (g : Node) :
    #{h ∈ given S d | output h i = g} * (M * lo8) ≤ (given S d).card * hi8 := by
  rw [hits_eq]
  let U := {v ∈ compatible S d | v i = g}
  calc
    _ ≤ U.card * hi8 * (M * lo8) := Nat.mul_le_mul_right _ (preimages_bounds U).2
    _ = U.card * M * lo8 * hi8 := by ac_rfl
    _ = (compatible S d).card * lo8 * hi8 := by
      rw [show U.card * M = _ from compatible_card S d i hi g]
    _ ≤ _ := Nat.mul_le_mul_right _ (preimages_bounds (compatible S d)).1

def nC : ℚ := 1 / (M : ℚ) + 1 / 2^185

/-- Conditional point mass of any undisclosed lane, including when all
seven other outputs have been disclosed. The decimal 6.8 is exactly 34/5. -/
theorem group_hidden (S : Finset Lane) (d : Values) (i : Lane) (hi : i ∉ S) (g : Node) :
    ((#{h ∈ given S d | output h i = g} : ℕ) : ℚ) / (given S d).card ≤
      (1 + 34 / (5 * B : ℚ)) / M ∧
    (1 + 34 / (5 * B : ℚ)) / M < nC := by
  refine ⟨le_trans (b := (hi8 : ℚ) / ↑(M * lo8)) ?_ (by decide +kernel), by decide +kernel⟩
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (given_pos S d))
    (by decide +kernel : (0 : ℚ) < ↑(M * lo8)), mul_comm (hi8 : ℚ), ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (group_hidden_count S d i hi g)

theorem group_hidden_le_nC (S : Finset Lane) (d : Values) (i : Lane) (hi : i ∉ S) (g : Node) :
    ((#{h ∈ given S d | output h i = g} : ℕ) : ℚ) / (given S d).card ≤ nC := by
  have h := group_hidden S d i hi g
  exact h.1.trans h.2.le

#print axioms parameters
#print axioms modM_mass
#print axioms syn_fresh
#print axioms fresh_mass
#print axioms columns_count
#print axioms rows_count
#print axioms count5_eq
#print axioms count3_eq
#print axioms group_count
#print axioms group_count_rat
#print axioms answers_card
#print axioms count8_eq
#print axioms count8_bounds
#print axioms count8_rat
#print axioms mem_given
#print axioms compatible_card
#print axioms given_pos
#print axioms group_hidden_count
#print axioms group_hidden
#print axioms group_hidden_le_nC

end ShrincsGolfCandidate.SmGrid
