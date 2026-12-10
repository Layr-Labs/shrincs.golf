import ShrincsGolfCandidate.M167_2832.SplitLaw
import ShrincsGolfCandidate.M167_2832.FracTable

/-!
# Heavy-path split: the bucket law of one round in closed form (`SplitLocal.lean`)

`Tn a b c d` counts the ranks whose digits are below `(a, b, c, d)`. `Ev g z m j` is an integer, linear in the
table `g` over the grid. `sem` shows that the mean of `g (join) / N` over `j` hits is `Ev g / (16 ^ z * N ^ (m + 1))`
(`FracTable.k_table`). Bucket `b` is the table `gB b`; the packed table `gX` is the sum of all buckets.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitLocal

open Finset FracCell FracTable

/-! ### Closed form over the grid -/

/-- A table over the grid, zero outside `n0 .. n3`. -/
abbrev Tab := ℕ → ℕ → ℕ → ℕ → ℤ

/-- Upper difference in all four coordinates, even corners. -/
def cP {β : Type*} [Add β] (g : ℕ → ℕ → ℕ → ℕ → β) (a b c d : ℕ) : β :=
  (g a b c d + g a b (c+1) (d+1) + (g a (b+1) c (d+1) + g a (b+1) (c+1) d)) +
  (g (a+1) b c (d+1) + g (a+1) b (c+1) d + (g (a+1) (b+1) c d + g (a+1) (b+1) (c+1) (d+1)))

/-- The same, odd corners. -/
def cN {β : Type*} [Add β] (g : ℕ → ℕ → ℕ → ℕ → β) (a b c d : ℕ) : β :=
  (g a b c (d+1) + g a b (c+1) d + (g a (b+1) c d + g a (b+1) (c+1) (d+1))) +
  (g (a+1) b c d + g (a+1) b (c+1) (d+1) + (g (a+1) (b+1) c (d+1) + g (a+1) (b+1) (c+1) d))

/-- Upper difference in all four coordinates. -/
def nu (g : Tab) (a b c d : ℕ) : ℤ := cP g a b c d - cN g a b c d

/-- `15 ^ u * miss15 m u`. -/
def mI (m : Finset (Fin 4)) (u : ℕ) : ℤ :=
  ∑ S ∈ m.powerset, (-1) ^ S.card * ∑ k ∈ range ((∑ j ∈ S, 2 ^ (3 - j.val)) + 1),
    (-1) ^ k * ((∑ j ∈ S, 2 ^ (3 - j.val)).choose k : ℤ) * (15 - (k : ℤ)) ^ u

/-- Depths named by four flags. -/
def bs (s0 s1 s2 s3 : Bool) : Finset (Fin 4) := univ.filter fun d => (![s0, s1, s2, s3] : Fin 4 → Bool) d = true

section Spec
variable (T : ℕ → ℕ → ℕ → ℕ → ℕ) (n0 n1 n2 n3 : ℕ)

/-- Numerator of the chance that an own signature at another leaf stays below the grid point. -/
def pbn (a b c d : ℕ) : ℕ :=
  (if a = n0 then 8 * T n0 n1 n2 n3 else 0) + (if b = n1 then 4 * T a n1 n2 n3 else 0) +
  (if c = n2 then 2 * T a b n2 n3 else 0) + (if d = n3 then T a b c n3 else 0)

/-- One term of a cell. -/
def tm (g : Tab) (v o u a b c d : ℕ) : ℤ :=
  nu g a b c d * ((T a b c d ^ v * pbn T n0 n1 n2 n3 a b c d ^ o : ℕ) : ℤ) *
    mI (bs (decide (a < n0)) (decide (b < n1)) (decide (c < n2)) (decide (d < n3))) u

/-- One cell: `v` own signatures at the target leaf, `o` own and `u` foreign ones elsewhere. -/
def cl (g : Tab) (v o u : ℕ) : ℤ :=
  ∑ a ∈ range (n0 + 1), ∑ b ∈ range (n1 + 1), ∑ c ∈ range (n2 + 1), ∑ d ∈ range (n3 + 1),
    tm T n0 n1 n2 n3 g v o u a b c d

/-- The table entry for `z` signatures, `m` of them own, `j` hits. -/
def Ev (g : Tab) (z m j : ℕ) : ℤ :=
  ∑ v ∈ range (j + 1), ((m.choose v * (z - m).choose (j - v) : ℕ) : ℤ) *
    cl T n0 n1 n2 n3 g v (m - v) (z - m - (j - v))

theorem nu_lin {ι : Type*} (s : Finset ι) (x : ι → ℤ) (g : ι → Tab) (a b c d : ℕ) :
    nu (fun a b c d => ∑ i ∈ s, x i * g i a b c d) a b c d = ∑ i ∈ s, x i * nu (g i) a b c d := by
  simp only [nu, cP, cN, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib]

theorem Ev_lin {ι : Type*} (s : Finset ι) (x : ι → ℤ) (g : ι → Tab) (z m j : ℕ) :
    Ev T n0 n1 n2 n3 (fun a b c d => ∑ i ∈ s, x i * g i a b c d) z m j =
      ∑ i ∈ s, x i * Ev T n0 n1 n2 n3 (g i) z m j := by
  have hc : ∀ v o u, cl T n0 n1 n2 n3 (fun a b c d => ∑ i ∈ s, x i * g i a b c d) v o u =
      ∑ i ∈ s, x i * cl T n0 n1 n2 n3 (g i) v o u := by
    intro v o u
    simp only [cl, tm, nu_lin, sum_mul, mul_sum]
    symm
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
    exact sum_congr rfl fun i _ => by ring
  simp only [Ev, hc, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring

end Spec

/-! ### Möbius inversion on the grid -/

theorem tele (f : ℕ → ℤ) {n : ℕ} (hf : f (n + 1) = 0) {s : ℕ} (hs : s ≤ n) :
    ∑ t ∈ range (n + 1), (if s ≤ t then f t - f (t + 1) else 0) = f s := by
  have h : ∀ k, s ≤ k → ∑ t ∈ range k, (if s ≤ t then f t - f (t + 1) else 0) = f s - f k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact sum_eq_zero fun t ht => if_neg (by rw [mem_range] at ht; omega)
    | succ k hk ih => rw [sum_range_succ, ih, if_pos hk]; ring
  rw [h _ (by omega), hf, sub_zero]

theorem mob (g : Tab) {n0 n1 n2 n3 : ℕ}
    (hg : ∀ a b c d, n0 < a ∨ n1 < b ∨ n2 < c ∨ n3 < d → g a b c d = 0)
    {a' b' c' d' : ℕ} (ha : a' ≤ n0) (hb : b' ≤ n1) (hc : c' ≤ n2) (hd : d' ≤ n3) :
    ∑ a ∈ range (n0 + 1), ∑ b ∈ range (n1 + 1), ∑ c ∈ range (n2 + 1), ∑ d ∈ range (n3 + 1),
      (if a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ d' ≤ d then nu g a b c d else 0) = g a' b' c' d' := by
  have e3 : ∀ a b c, ∑ d ∈ range (n3 + 1), (if a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ d' ≤ d then nu g a b c d else 0) =
      if a' ≤ a ∧ b' ≤ b ∧ c' ≤ c then
        ((g a b c d' - g a b (c+1) d') - (g a (b+1) c d' - g a (b+1) (c+1) d')) -
        ((g (a+1) b c d' - g (a+1) b (c+1) d') - (g (a+1) (b+1) c d' - g (a+1) (b+1) (c+1) d')) else 0 := by
    intro a b c
    split_ifs with h
    · rw [← tele (fun d => ((g a b c d - g a b (c+1) d) - (g a (b+1) c d - g a (b+1) (c+1) d)) -
        ((g (a+1) b c d - g (a+1) b (c+1) d) - (g (a+1) (b+1) c d - g (a+1) (b+1) (c+1) d))) (n := n3) (by
          simp [hg _ _ _ (n3 + 1) (by omega)]) hd]
      refine sum_congr rfl fun d _ => if_congr (by tauto) ?_ rfl
      simp only [nu, cP, cN]; ring
    · exact sum_eq_zero fun d _ => if_neg (by tauto)
  have e2 : ∀ a b, ∑ c ∈ range (n2 + 1), (if a' ≤ a ∧ b' ≤ b ∧ c' ≤ c then
        ((g a b c d' - g a b (c+1) d') - (g a (b+1) c d' - g a (b+1) (c+1) d')) -
        ((g (a+1) b c d' - g (a+1) b (c+1) d') - (g (a+1) (b+1) c d' - g (a+1) (b+1) (c+1) d')) else 0) =
      if a' ≤ a ∧ b' ≤ b then (g a b c' d' - g a (b+1) c' d') - (g (a+1) b c' d' - g (a+1) (b+1) c' d') else 0 := by
    intro a b
    split_ifs with h
    · rw [← tele (fun c => (g a b c d' - g a (b+1) c d') - (g (a+1) b c d' - g (a+1) (b+1) c d')) (n := n2) (by
          simp [hg _ _ (n2 + 1) _ (by omega)]) hc]
      exact sum_congr rfl fun d _ => if_congr (by tauto) (by ring) rfl
    · exact sum_eq_zero fun d _ => if_neg (by tauto)
  have e1 : ∀ a, ∑ b ∈ range (n1 + 1), (if a' ≤ a ∧ b' ≤ b then
        (g a b c' d' - g a (b+1) c' d') - (g (a+1) b c' d' - g (a+1) (b+1) c' d') else 0) =
      if a' ≤ a then g a b' c' d' - g (a+1) b' c' d' else 0 := by
    intro a
    split_ifs with h
    · rw [← tele (fun b => g a b c' d' - g (a+1) b c' d') (n := n1) (by
          simp [hg _ (n1 + 1) _ _ (by omega)]) hb]
      exact sum_congr rfl fun d _ => if_congr (by tauto) (by ring) rfl
    · exact sum_eq_zero fun d _ => if_neg (by tauto)
  simp only [e3, e2, e1]
  exact tele (fun a => g a b' c' d') (hg _ _ _ _ (by omega)) ha

/-! ### The mean over one round -/

theorem sumG {c : Fin 4 → ℕ} (F : ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ t : G c, F (t 0).val (t 1).val (t 2).val (t 3).val =
      ∑ a ∈ range (c 0 + 1 + 1), ∑ b ∈ range (c 1 + 1 + 1), ∑ x ∈ range (c 2 + 1 + 1), ∑ d ∈ range (c 3 + 1 + 1),
        F a b x d := by
  let e : G c ≃ Fin (c 0 + 2) × Fin (c 1 + 2) × Fin (c 2 + 2) × Fin (c 3 + 2) :=
    { toFun := fun t => (t 0, t 1, t 2, t 3)
      invFun := fun p d => match d with
        | 0 => p.1
        | 1 => p.2.1
        | 2 => p.2.2.1
        | 3 => p.2.2.2
      left_inv := fun t => by funext d; fin_cases d <;> rfl
      right_inv := fun p => rfl }
  refine (Fintype.sum_equiv e _ (fun p => F p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val) fun t => rfl).trans ?_
  simp only [Fintype.sum_prod_type, sum_range]

theorem miss15_mI (m : Finset (Fin 4)) (u : ℕ) : miss15 m u = (mI m u : ℚ) / 15 ^ u := by
  unfold miss15 mI hitAll
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_div_assoc, sum_div]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [div_pow]; ring

section Sem
variable {Z R : Type*} [Fintype Z] [DecidableEq Z] [Fintype R] {c : Fin 4 → ℕ} (word : R → Fin 4 → ℕ)

/-- Number of ranks with all digits below `(a, b, x, d)`. -/
def Tn (a b x d : ℕ) : ℕ :=
  (univ.filter fun r : R => word r 0 < a ∧ word r 1 < b ∧ word r 2 < x ∧ word r 3 < d).card

theorem mass_Tn (t : G c) :
    mass word t = (Tn word (t 0).val (t 1).val (t 2).val (t 3).val : ℚ) / Fintype.card R := by
  unfold mass Tn
  congr 3
  ext r
  simp [Fin.forall_fin_succ]

theorem act_bs (t : G c) : act t = bs (decide ((t 0).val < c 0 + 1)) (decide ((t 1).val < c 1 + 1))
    (decide ((t 2).val < c 2 + 1)) (decide ((t 3).val < c 3 + 1)) := by
  ext d
  fin_cases d <;> simp [act, bs, Nat.lt_succ_iff]

theorem pb_pbn (t : G c) : (∑ j : Fin 4, (2 : ℚ) ^ (3 - j.val) * pd word j t) =
    (pbn (Tn word) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) (t 0).val (t 1).val (t 2).val (t 3).val : ℚ) /
      Fintype.card R := by
  have h : ∀ d, ((t d).val ≤ c d) ↔ ¬ ((t d).val = c d + 1) := fun d => by have := (t d).isLt; omega
  simp only [Fin.sum_univ_four, pd, h, ite_not, mass_Tn, pbn]
  have h0 := h 0
  simp only [up, Fin.val_last, Fin.le_def]
  norm_num
  split_ifs <;> simp_all <;> ring

variable {word}

theorem cell_cl [Nonempty R] (g : Tab) (v o u : ℕ) :
    cell15 (c := c) word (fun t => (nu g (t 0).val (t 1).val (t 2).val (t 3).val : ℚ)) v o u =
      (cl (Tn word) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) g v o u : ℚ) /
        ((Fintype.card R : ℚ) ^ (v + o) * 15 ^ (o + u)) := by
  have hR : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold cl cell15
  push_cast
  rw [← sumG (c := c) fun a b x d => (tm (Tn word) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) g v o u a b x d : ℚ),
    sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [pb_pbn, miss15_mI, act_bs, mass_Tn, tm]
  push_cast
  rw [div_pow, div_pow, div_pow, pow_add, pow_add]
  field_simp

theorem sem [Nonempty R] (hcap : ∀ x d, word x d ≤ c d) (g : Tab)
    (hg : ∀ a b x d, c 0 + 1 < a ∨ c 1 + 1 < b ∨ c 2 + 1 < x ∨ c 3 + 1 < d → g a b x d = 0)
    (l : Fin 16) (M : Finset Z) {z m j : ℕ} (hz : Fintype.card Z = z) (hm : M.card = m) (hj : j ≤ z) :
    FracTable.umean (Z → Fin 16) (fun r => FracTable.umean (Z → R) fun w =>
      if (univ.filter fun i => r i = l).card = j then
        (fun t : G c => (g (t 0).val (t 1).val (t 2).val (t 3).val : ℚ)) (ownTot word c l M r w) else 0) =
      (Ev (Tn word) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) g z m j : ℚ) /
        (16 ^ z * (Fintype.card R : ℚ) ^ m) := by
  have hR : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmz : m ≤ z := by rw [← hm, ← hz]; exact card_le_univ M
  rw [k_table hcap (fun t : G c => (g (t 0).val (t 1).val (t 2).val (t 3).val : ℚ))
    (fun t => (nu g (t 0).val (t 1).val (t 2).val (t 3).val : ℚ)) ?_ l M hm (f := z - m) (by rw [hz]) j, hz, Ev]
  · push_cast
    rw [sum_div]
    refine sum_congr rfl fun v hv => ?_
    rw [mem_range] at hv
    by_cases h1 : v ≤ m
    · by_cases h2 : j - v ≤ z - m
      · rw [cell_cl, show v + (m - v) = m by omega, show m - v + (z - m - (j - v)) = z - j by omega]
        field_simp
      · rw [Nat.choose_eq_zero_of_lt (show z - m < j - v by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (show m < v by omega)]; simp
  · intro s
    have h := mob g hg (Nat.lt_succ_iff.mp (s 0).isLt) (Nat.lt_succ_iff.mp (s 1).isLt)
      (Nat.lt_succ_iff.mp (s 2).isLt) (Nat.lt_succ_iff.mp (s 3).isLt)
    have h' := congrArg (Int.cast (R := ℚ)) h
    push_cast at h'
    rw [← h', ← sumG (c := c) fun a b x d => if (s 0).val ≤ a ∧ (s 1).val ≤ b ∧ (s 2).val ≤ x ∧ (s 3).val ≤ d then
      (nu g a b x d : ℚ) else 0]
    refine sum_congr rfl fun t _ => if_congr ?_ rfl rfl
    exact ⟨fun h d => by
      fin_cases d
      exacts [h.1, h.2.1, h.2.2.1, h.2.2.2], fun h => ⟨h 0, h 1, h 2, h 3⟩⟩

end Sem

/-! ### Buckets -/

open SplitLaw OccFirewall BgsCode
open PairDPBridge (covProbZ covLocalZ)

/-- Bucket of the mass `t / N`. -/
def bkt (N t : ℕ) : ℕ := Nat.log2 (N ^ 20 / t ^ 20)

/-- `t` if `t / N` lies in bucket `b`. -/
def tB (N b t : ℕ) : ℤ := if t ≠ 0 ∧ bkt N t = b then (t : ℤ) else 0

/-- `t` in the slot of its bucket. -/
def tX (N t : ℕ) : ℕ := t * XB ^ (DM - bkt N t)

/-- `f (T ..)` on the grid, zero outside. -/
def onG (T : ℕ → ℕ → ℕ → ℕ → ℕ) (n0 n1 n2 n3 : ℕ) (f : ℕ → ℤ) : Tab := fun a b c d =>
  if a ≤ n0 ∧ b ≤ n1 ∧ c ≤ n2 ∧ d ≤ n3 then f (T a b c d) else 0

theorem InB_iff {N t : ℕ} (ht : t ≠ 0) (htN : t ≤ N) (b : ℕ) : InB ((t : ℚ) / N) b ↔ bkt N t = b := by
  have hN : 0 < N := by omega
  have ht' : 0 < t ^ 20 := by positivity
  have hq : N ^ 20 / t ^ 20 ≠ 0 := (Nat.div_pos (Nat.pow_le_pow_left htN 20) ht').ne'
  have e1 : ((t : ℚ) / N) ^ RB * 2 ^ b ≤ 1 ↔ 2 ^ b ≤ N ^ 20 / t ^ 20 := by
    rw [Nat.le_div_iff_mul_le ht', div_pow, div_mul_eq_mul_div, div_le_one (by positivity), mul_comm]
    exact_mod_cast Iff.rfl
  have e2 : 1 < ((t : ℚ) / N) ^ RB * 2 ^ (b + 1) ↔ N ^ 20 / t ^ 20 < 2 ^ (b + 1) := by
    rw [Nat.div_lt_iff_lt_mul ht', div_pow, div_mul_eq_mul_div, one_lt_div (by positivity), mul_comm]
    exact_mod_cast Iff.rfl
  rw [InB, e1, e2, bkt, Nat.log2_eq_log_two, Nat.log_eq_iff (Or.inr ⟨by norm_num, hq⟩)]

theorem bkt_le {N t : ℕ} (hN : N ≤ 2 ^ 11) : bkt N t ≤ DM := by
  unfold bkt
  by_cases h0 : N ^ 20 / t ^ 20 = 0
  · rw [h0]; decide
  · have h1 : N ^ 20 / t ^ 20 < 2 ^ 221 :=
      ((Nat.div_le_self _ _).trans (Nat.pow_le_pow_left hN 20)).trans_lt (by norm_num)
    exact Nat.lt_succ_iff.mp ((Nat.log2_lt h0).mpr h1)

theorem tX_sum {N t : ℕ} (hN : N ≤ 2 ^ 11) :
    (tX N t : ℤ) = ∑ b ∈ range (DM + 1), ((XB ^ (DM - b) : ℕ) : ℤ) * tB N b t := by
  by_cases ht : t = 0
  · subst ht; simp [tX, tB]
  · have h := bkt_le (t := t) hN
    rw [sum_eq_single (bkt N t)]
    · simp only [tX, tB, ne_eq, ht, not_false_eq_true, and_self, if_true, Nat.cast_mul]; ring
    · intro b _ hb; rw [tB, if_neg fun h => hb h.2.symm, mul_zero]
    · intro h'; exact absurd (mem_range.mpr (Nat.lt_succ_of_le h)) h'

/-- Digits of a rank. -/
def wd (is0 : Bool) {Rk : Type} (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (x : Rk) (d : Fin 4) : ℕ :=
  ((word x).val ⟨d.val, by cases is0 <;> exact d.isLt⟩).val

section
attribute [local instance] Classical.propDecidable

theorem cov_mass (is0 : Bool) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    {c : Fin 4 → ℕ} (hcap : ∀ x d, wd is0 word x d ≤ c d)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Fin 16) (r : Z → Fin 16) (wi : M → Rk) :
    covProbZ is0 word M l r wi = mass (wd is0 word) (tot (wd is0 word) c l (fun i : M => r i) wi (fgn l r M)) := by
  rw [← T_eq hcap]
  unfold covProbZ OccFirewall.umean FracCell.T
  simp only [sum_boole]
  congr 3
  ext x
  simp only [mem_filter, mem_univ, true_and]
  refine forall_congr' fun d => ?_
  rw [or_comm]
  refine or_congr ?_ Iff.rfl
  simp only [fgn, mem_filter, mem_univ, true_and]
  exact Iff.rfl

theorem Tn_le {R : Type*} [Fintype R] (word : R → Fin 4 → ℕ) (a b x d : ℕ) : Tn word a b x d ≤ Fintype.card R :=
  card_le_univ _

/-- Law of one bucket. -/
theorem wgt_eq (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) {c : Fin 4 → ℕ} (hcap : ∀ x d, wd is0 word x d ≤ c d)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Fin 16) {z m j : ℕ} (hz : Fintype.card Z = z)
    (hm : M.card = m) (hj : j ≤ z) (b : ℕ) :
    wgt is0 word M l j b = (Ev (Tn (wd is0 word)) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1)
      (onG (Tn (wd is0 word)) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) (tB (Fintype.card Rk) b)) z m j : ℚ) /
        (16 ^ z * (Fintype.card Rk : ℚ) ^ (m + 1)) := by
  have hR : (Fintype.card Rk : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pow_succ, ← mul_assoc, ← div_div, ← sem hcap (onG (Tn (wd is0 word))
    (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) (tB (Fintype.card Rk) b)) (fun a b x d h => if_neg (by omega)) l M hz hm hj]
  unfold wgt
  rw [FracTable.umean, OccFirewall.umean, div_right_comm]
  refine congrArg (· / (Fintype.card (Z → Fin 16) : ℚ)) ?_
  rw [sum_div]
  refine sum_congr rfl fun r _ => ?_
  have h := umean_restrict (R := Rk) M fun wi => if (univ.filter fun i => r i = l).card = j then
        (fun t : G c => (onG (Tn (wd is0 word)) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) (tB (Fintype.card Rk) b)
          (t 0).val (t 1).val (t 2).val (t 3).val : ℚ))
          (tot (wd is0 word) c l (fun i : M => r i) wi (fgn l r M)) else 0
  refine Eq.trans ?_ (congrArg (· / (Fintype.card Rk : ℚ)) h.symm)
  rw [OccFirewall.umean, Fintype.card_fun, Nat.cast_pow, div_right_comm]
  refine congrArg (· / (Fintype.card Rk : ℚ) ^ Fintype.card M) ?_
  rw [sum_div]
  refine sum_congr rfl fun wi _ => ?_
  rw [cov_mass is0 word hcap, mass_Tn]
  generalize tot (wd is0 word) c l (fun i : M => r i) wi (fgn l r M) = t
  have ht : (t 0).val ≤ c 0 + 1 ∧ (t 1).val ≤ c 1 + 1 ∧ (t 2).val ≤ c 2 + 1 ∧ (t 3).val ≤ c 3 + 1 :=
    ⟨Nat.lt_succ_iff.mp (t 0).isLt, Nat.lt_succ_iff.mp (t 1).isLt, Nat.lt_succ_iff.mp (t 2).isLt,
      Nat.lt_succ_iff.mp (t 3).isLt⟩
  simp only [onG, if_pos ht]
  have hle := Tn_le (wd is0 word) (t 0).val (t 1).val (t 2).val (t 3).val
  generalize Tn (wd is0 word) (t 0).val (t 1).val (t 2).val (t 3).val = T at hle
  by_cases h1 : (univ.filter fun i => r i = l).card = j
  · by_cases hT : T = 0
    · subst hT; simp [tB]
    · simp only [h1, true_and, InB_iff hT hle, tB, ne_eq, hT, not_false_eq_true, if_true]
      split_ifs <;> simp
  · simp [h1]

/-- The packed entry. -/
noncomputable def Kof {R : Type*} [Fintype R] (word : R → Fin 4 → ℕ) (n0 n1 n2 n3 lg z m j : ℕ) : ℕ :=
  (Ev (Tn word) n0 n1 n2 n3 (onG (Tn word) n0 n1 n2 n3 fun t => (tX (2 ^ lg) t : ℤ)) z m j).toNat *
    2 ^ (77 - lg * (m + 1))

theorem law1 (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) {c : Fin 4 → ℕ} (hcap : ∀ x d, wd is0 word x d ≤ c d)
    {lg : ℕ} (hN : Fintype.card Rk = 2 ^ lg) (hlg : lg ≤ 11) {z m j : ℕ} (hmz : m ≤ z) (hm6 : m ≤ 6) (hj : j ≤ z) :
    KLaw1 is0 word z m j (Kof (wd is0 word) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) lg z m j) := by
  set E : ℕ → ℤ := fun b => Ev (Tn (wd is0 word)) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1)
      (onG (Tn (wd is0 word)) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) (tB (2 ^ lg) b)) z m j with hE
  have hlm : lg * (m + 1) ≤ 77 := (Nat.mul_le_mul hlg (Nat.succ_le_succ hm6)).trans (by norm_num)
  have hN' : 2 ^ lg ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hlg
  have hw : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Fin 16), Fintype.card Z = z → M.card = m →
      ∀ b, wgt is0 word M l j b = (E b : ℚ) / (16 ^ z * ((2 : ℚ) ^ lg) ^ (m + 1)) := by
    intro Z _ _ M l hz hm b
    rw [wgt_eq is0 word hcap M l hz hm hj b, hN]
    push_cast; rfl
  have hpos : ∀ b, 0 ≤ E b := by
    intro b
    obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := (univ : Finset (Fin z))) (n := m) (by simpa using hmz)
    have h := hw M 0 (Fintype.card_fin z) hM b
    have h0 : 0 ≤ wgt is0 word M 0 j b := by
      unfold wgt
      refine umean_nonneg fun r => umean_nonneg fun wi => ?_
      split_ifs
      · exact PairDPBridge.covProbZ_nonneg _ _ _ _ _ _
      · exact le_rfl
    rw [h, le_div_iff₀ (by positivity), zero_mul] at h0
    exact_mod_cast h0
  refine ⟨fun b => (E b).toNat * 2 ^ (77 - lg * (m + 1)), ?_, ?_⟩
  · have h1 : Ev (Tn (wd is0 word)) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) (onG (Tn (wd is0 word)) (c 0 + 1)
        (c 1 + 1) (c 2 + 1) (c 3 + 1) fun t => (tX (2 ^ lg) t : ℤ)) z m j =
        ((∑ b ∈ range (DM + 1), XB ^ (DM - b) * (E b).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      simp only [Nat.cast_mul, Int.toNat_of_nonneg (hpos _)]
      rw [← Ev_lin]
      congr 1
      funext a b x d
      unfold onG
      split_ifs
      · exact tX_sum hN'
      · simp
    rw [Kof, h1, Int.toNat_natCast, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  · intro Z _ _ M l hz hm
    refine ⟨fun b _ => ?_, fun b hb => ?_⟩
    · rw [hw M l hz hm b]
      have e : ((E b).toNat : ℚ) = (E b : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (hpos b)
      have e2 : (2 : ℚ) ^ (77 + 4 * z) = 16 ^ z * ((2 : ℚ) ^ lg) ^ (m + 1) * 2 ^ (77 - lg * (m + 1)) := by
        rw [← pow_mul, mul_assoc, ← pow_add, show lg * (m + 1) + (77 - lg * (m + 1)) = 77 by omega, pow_add, pow_mul]
        norm_num [mul_comm]
      rw [e2]
      push_cast
      rw [e, mul_div_mul_right _ _ (by positivity)]
    · have e : onG (Tn (wd is0 word)) (c 0 + 1) (c 1 + 1) (c 2 + 1) (c 3 + 1) (tB (2 ^ lg) b) =
          fun a b x d => ∑ i ∈ (∅ : Finset ℕ), (0 : ℤ) * (fun _ _ _ _ _ => (0 : ℤ)) i a b x d := by
        funext a b' x d
        rw [sum_empty, onG, tB, ite_eq_right_iff]
        intro _
        exact if_neg fun h => by have := bkt_le (t := Tn (wd is0 word) a b' x d) hN'; omega
      rw [hw M l hz hm b, hE]
      simp only [e]
      rw [Ev_lin]; simp

end

/-! ### The table -/

/-- Digits of a round-0 rank. -/
noncomputable abbrev w0 : BgsRank0 → Fin 4 → ℕ := wd true OccDPBridge.rkWord0
/-- Digits of a middle-round rank. -/
noncomputable abbrev wM : BgsRankM → Fin 4 → ℕ := wd false OccDPBridge.rkWordM

/-- Packed bucket law of one round (`SplitLaw.KLaw`). -/
noncomputable def Ksplit (is0 : Bool) (z m j : ℕ) : ℕ :=
  if is0 then Kof w0 7 9 10 10 9 z m j else Kof wM 7 8 8 5 11 z m j

theorem ksplit_law : KLaw Ksplit := by
  intro z m j _ hmz hm6 hj
  constructor
  · exact law1 true OccDPBridge.rkWord0 (c := ![6, 8, 9, 9])
      (fun x d => by have := (OccDPBridge.rkWord0 x).2.1 d; fin_cases d <;> exact this)
      (lg := 9) (by rw [Fintype.card_fin]; rfl) (by norm_num) hmz hm6 hj
  · exact law1 false OccDPBridge.rkWordM (c := ![6, 7, 7, 4])
      (fun x d => by have := (OccDPBridge.rkWordM x).2.1 d; fin_cases d <;> exact this)
      (lg := 11) (by rw [Fintype.card_fin]; rfl) (by norm_num) hmz hm6 hj

end ShrincsGolfCandidate.M167_2832.SplitLocal
