/-
Big rung, `big/SPEC.md` 5.1: tuples with a fixed sum.

* `cnt r w e`: the number of `r`-tuples in `[0, w-1]^r` with sum `e` (SPEC's recurrence; `cnt_succ_spec`);
* `unrankTuple r w e ρ`: SPEC's `UNRANK_TUPLE`, the same loop structure (for each coordinate, `v` counts up
  from 0 while `ρ ≥ cnt(r-1-t, w, e-v)`, subtracting); the inner `while` is `scan`, run with fuel `w`, which
  is never exhausted on a rank in range (`scan_spec`);
* `rankTuple`: its inverse (tests and proofs only);
* `unrankTupleT_bijective`: `UNRANK_TUPLE` is a bijection from `[0, cnt r w e)` onto
  `TupleSet r w e = {a : Fin r → Fin w // ∑ a = e}`; `card_tupleSet`: the set has `cnt r w e` elements.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ShrincsGolfCandidate.BigRung.Spec

open Finset

/-- `f 0 + ... + f (n-1)` by structural recursion (kernel-friendly). -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sum_range_succ]

/-- `cnt(r, w, e)`: `r`-tuples in `[0, w-1]^r` with sum `e`. A term with `v > e` (a negative remaining sum)
counts 0. -/
def cnt : ℕ → ℕ → ℕ → ℕ
  | 0, _, e => if e = 0 then 1 else 0
  | r + 1, w, e => sumTo (fun v => if v ≤ e then cnt r w (e - v) else 0) w

/-- The term of the recurrence: `cnt(r, w, e - v)`, `0` when `v > e`. -/
def cntTerm (r w e v : ℕ) : ℕ := if v ≤ e then cnt r w (e - v) else 0

theorem cnt_succ (r w e : ℕ) : cnt (r + 1) w e = sumTo (cntTerm r w e) w := rfl

/-- SPEC's recurrence: `cnt(r+1, w, e) = sum_{v=0}^{min(w-1, e)} cnt(r, w, e-v)` (`w ≥ 1`). -/
theorem cnt_succ_spec (r w e : ℕ) (hw : 1 ≤ w) :
    cnt (r + 1) w e = ∑ v ∈ range (min (w - 1) e + 1), cnt r w (e - v) := by
  rw [cnt_succ, sumTo_eq]
  have hsub : range (min (w - 1) e + 1) ⊆ range w := by
    intro v; simp only [mem_range]; omega
  rw [← sum_subset hsub (fun v hv hv' => by
    simp only [mem_range] at hv hv'; simp only [cntTerm]; rw [if_neg (by omega)])]
  refine sum_congr rfl fun v hv => ?_
  simp only [mem_range] at hv
  simp only [cntTerm]; rw [if_pos (by omega)]

/-! ### The inner loop -/

/-- The inner `while` of `UNRANK_TUPLE`, with fuel `n`: from `v`, while `ρ ≥ f v`, subtract `f v` from
`ρ` and increase `v`. Returns the final `(v, ρ)`. -/
def scan (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, ρ, v => (v, ρ)
  | n + 1, ρ, v => if ρ < f v then (v, ρ) else scan f n (ρ - f v) (v + 1)

theorem scan_spec (f : ℕ → ℕ) (n : ℕ) :
    ∀ (v0 ρ : ℕ), ρ < ∑ u ∈ Ico v0 (v0 + n), f u →
      v0 ≤ (scan f n ρ v0).1 ∧ (scan f n ρ v0).1 < v0 + n ∧
        (scan f n ρ v0).2 < f (scan f n ρ v0).1 ∧
        ρ = ∑ u ∈ Ico v0 (scan f n ρ v0).1, f u + (scan f n ρ v0).2 := by
  induction n with
  | zero => intro v0 ρ h; simp at h
  | succ n ih =>
    intro v0 ρ h
    simp only [scan]
    split_ifs with hlt
    · simp only [le_refl, true_and, Ico_self, sum_empty, zero_add]
      exact ⟨by omega, hlt, by simp⟩
    · rw [sum_eq_sum_Ico_succ_bot (by omega), show v0 + (n + 1) = v0 + 1 + n by omega] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (v0 + 1) (ρ - f v0) (by omega)
      refine ⟨by omega, by omega, h3, ?_⟩
      rw [sum_eq_sum_Ico_succ_bot (by omega)]
      omega

theorem scan_unique (f : ℕ → ℕ) (n : ℕ) :
    ∀ (v0 v ρ' : ℕ), v0 ≤ v → v < v0 + n → ρ' < f v →
      scan f n (∑ u ∈ Ico v0 v, f u + ρ') v0 = (v, ρ') := by
  induction n with
  | zero => intro v0 v ρ' h1 h2; omega
  | succ n ih =>
    intro v0 v ρ' h1 h2 h3
    simp only [scan]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · simp [h3]
    · rw [sum_eq_sum_Ico_succ_bot hlt]
      rw [if_neg (by omega)]
      have := ih (v0 + 1) v ρ' (by omega) (by omega) h3
      rw [show f v0 + ∑ u ∈ Ico (v0 + 1) v, f u + ρ' - f v0 = ∑ u ∈ Ico (v0 + 1) v, f u + ρ' by omega]
      exact this

/-! ### `UNRANK_TUPLE` and its inverse -/

/-- `UNRANK_TUPLE(ρ, r, w, e)`: coordinate 0 first; `v` counts up while `ρ ≥ cnt(r-1, w, e-v)`. -/
def unrankTuple : (r : ℕ) → (w e ρ : ℕ) → Fin r → ℕ
  | 0, _, _, _ => Fin.elim0
  | r + 1, w, e, ρ =>
    let p := scan (cntTerm r w e) w ρ 0
    Fin.cons p.1 (unrankTuple r w (e - p.1) p.2)

/-- The lexicographic rank of a tuple (inverse of `unrankTuple`; not used by the programs). -/
def rankTuple : (r : ℕ) → (w e : ℕ) → (Fin r → ℕ) → ℕ
  | 0, _, _, _ => 0
  | r + 1, w, e, a => sumTo (cntTerm r w e) (a 0) + rankTuple r w (e - a 0) (Fin.tail a)

/-- An `r`-tuple in `[0, w-1]^r` with sum `e`. -/
def TupleValid (r w e : ℕ) (a : Fin r → ℕ) : Prop := (∀ i, a i < w) ∧ ∑ i, a i = e

theorem unrankTuple_spec (r w : ℕ) :
    ∀ e ρ, ρ < cnt r w e →
      TupleValid r w e (unrankTuple r w e ρ) ∧ rankTuple r w e (unrankTuple r w e ρ) = ρ := by
  induction r with
  | zero =>
    intro e ρ h
    simp only [cnt] at h
    split_ifs at h with he
    · subst he
      refine ⟨⟨fun i => i.elim0, by simp⟩, ?_⟩
      simp [rankTuple]; omega
    · omega
  | succ r ih =>
    intro e ρ h
    rw [cnt_succ, sumTo_eq, range_eq_Ico] at h
    obtain ⟨-, h2, h3, h4⟩ := scan_spec (cntTerm r w e) w 0 ρ (by simpa using h)
    set v := (scan (cntTerm r w e) w ρ 0).1 with hv
    set ρ' := (scan (cntTerm r w e) w ρ 0).2 with hρ'
    have hve : v ≤ e := by
      by_contra hc; simp only [cntTerm, if_neg hc] at h3; omega
    have h3' : ρ' < cnt r w (e - v) := by simpa [cntTerm, hve] using h3
    obtain ⟨⟨t1, t2⟩, t3⟩ := ih (e - v) ρ' h3'
    simp only [unrankTuple]
    rw [← hv, ← hρ']
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using h2
      | succ i => simpa using t1 i
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [t2]; omega
    · simp only [rankTuple, Fin.cons_zero, Fin.tail_cons, t3, sumTo_eq, range_eq_Ico]
      rw [h4]

theorem rankTuple_spec (r w : ℕ) :
    ∀ e (a : Fin r → ℕ), TupleValid r w e a →
      rankTuple r w e a < cnt r w e ∧ unrankTuple r w e (rankTuple r w e a) = a := by
  induction r with
  | zero =>
    rintro e a ⟨-, h2⟩
    simp at h2; subst h2
    exact ⟨by simp [rankTuple, cnt], funext fun i => i.elim0⟩
  | succ r ih =>
    rintro e a ⟨h1, h2⟩
    rw [Fin.sum_univ_succ] at h2
    have hae : a 0 ≤ e := by omega
    have htail : TupleValid r w (e - a 0) (Fin.tail a) :=
      ⟨fun i => h1 i.succ, by simp only [Fin.tail]; omega⟩
    obtain ⟨t1, t2⟩ := ih (e - a 0) (Fin.tail a) htail
    have hterm : rankTuple r w (e - a 0) (Fin.tail a) < cntTerm r w e (a 0) := by
      simpa [cntTerm, hae] using t1
    have hw := h1 0
    refine ⟨?_, ?_⟩
    · simp only [rankTuple, cnt_succ, sumTo_eq]
      have := sum_range_succ (cntTerm r w e) (a 0)
      have hsub : ∑ i ∈ range (a 0 + 1), cntTerm r w e i ≤ ∑ i ∈ range w, cntTerm r w e i :=
        sum_le_sum_of_subset (range_subset_range.2 (by omega))
      omega
    · simp only [rankTuple, unrankTuple, sumTo_eq, range_eq_Ico]
      rw [scan_unique (cntTerm r w e) w 0 (a 0) _ (Nat.zero_le _) (by omega) hterm]
      simp only
      rw [t2]
      exact Fin.cons_self_tail a

/-! ### The typed bijection -/

/-- `r`-tuples in `[0, w-1]^r` with sum `e` (the type of `Cover.ChainTuple` for `r = s`, `w`, `e = d_g`). -/
abbrev TupleSet (r w e : ℕ) : Type := {a : Fin r → Fin w // ∑ i, (a i : ℕ) = e}

/-- `UNRANK_TUPLE` on a rank in range, as an element of `TupleSet`. -/
def unrankTupleT (r w e : ℕ) (ρ : Fin (cnt r w e)) : TupleSet r w e :=
  ⟨fun i => ⟨unrankTuple r w e ρ i, (unrankTuple_spec r w e ρ ρ.isLt).1.1 i⟩,
    (unrankTuple_spec r w e ρ ρ.isLt).1.2⟩

theorem unrankTupleT_val (r w e : ℕ) (ρ : Fin (cnt r w e)) (i : Fin r) :
    ((unrankTupleT r w e ρ).1 i : ℕ) = unrankTuple r w e ρ i := rfl

/-- `UNRANK_TUPLE` is a bijection from `[0, cnt r w e)` onto the tuples with sum `e`. -/
theorem unrankTupleT_bijective (r w e : ℕ) : Function.Bijective (unrankTupleT r w e) := by
  constructor
  · intro ρ ρ' h
    have hv : unrankTuple r w e ρ = unrankTuple r w e ρ' := by
      funext i
      rw [← unrankTupleT_val, ← unrankTupleT_val, h]
    apply Fin.ext
    rw [← (unrankTuple_spec r w e ρ ρ.isLt).2, ← (unrankTuple_spec r w e ρ' ρ'.isLt).2, hv]
  · intro t
    have hval : TupleValid r w e (fun i => (t.1 i : ℕ)) := ⟨fun i => (t.1 i).isLt, t.2⟩
    obtain ⟨h1, h2⟩ := rankTuple_spec r w e _ hval
    refine ⟨⟨_, h1⟩, Subtype.ext (funext fun i => Fin.ext ?_)⟩
    rw [unrankTupleT_val]
    exact congr_fun h2 i

/-- `|TupleSet r w e| = cnt r w e`. -/
theorem card_tupleSet (r w e : ℕ) : Fintype.card (TupleSet r w e) = cnt r w e := by
  rw [← Fintype.card_of_bijective (unrankTupleT_bijective r w e), Fintype.card_fin]

end ShrincsGolfCandidate.BigRung.Spec
