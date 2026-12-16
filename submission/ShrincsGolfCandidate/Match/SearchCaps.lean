-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SearchAll
import ShrincsGolfCandidate.Match.SearchNum

/-! A table entry `(b, m, n, w)` bounds the probability of failing
to find `n` pairs from two lists of length `m` over `b` residue classes.
Entries include the risk of twins and use units of `2 ^ -200`. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp

namespace Caps

/-- Root pair over `β` residues. -/
def ckRoot (β n t e : ℕ) : Bool :=
  Nat.ble ((β - 1) ^ n * 2 ^ 64) (t * β ^ n) && Nat.ble t (2 ^ 64) && Nat.ble n β &&
    Nat.ble ((t * β + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10)) (1023 * (2 ^ 64 * β) ^ n)

theorem ckRoot_sound (β n t e : ℕ) (one : 1 ≤ β) (h : ckRoot β n t e = true) :
    pT (Fin β) n n 1 ≤ 1023 / 2 ^ (e + 10) := by
  simp only [ckRoot, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have : NeZero β := ⟨by omega⟩
  have h1' : ((β : ℝ) - 1) ^ n * 2 ^ 64 ≤ t * β ^ n := by
    have : (((β - 1) ^ n * 2 ^ 64 : ℕ) : ℝ) ≤ ((t * β ^ n : ℕ) : ℝ) := Nat.cast_le.2 h1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub one] at this
    push_cast at this; norm_num at this ⊢; exact this
  have h2' : (t : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h2
  have h4' : (((t : ℝ) * β + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10)) ≤ 1023 * (2 ^ 64 * β) ^ n := by
    have : (((t * β + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10) : ℕ) : ℝ) ≤
      ((1023 * (2 ^ 64 * β) ^ n : ℕ) : ℝ) := Nat.cast_le.2 h4
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2] at this
    push_cast at this; norm_num at this ⊢; exact this
  have := pT_one_le (R := Fin β) n n (by simpa using h3) (t / 2 ^ 64)
    (by rw [div_le_one (by positivity)]; exact h2') (by
      rw [Fintype.card_fin, le_div_iff₀ (by positivity)]
      have e1 : (1 - 1 / (β : ℝ)) = ((β : ℝ) - 1) / β := by field_simp
      rw [e1, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact h1')
  refine this.trans ?_
  rw [Fintype.card_fin, le_div_iff₀ (by positivity)]
  have e2 : (t : ℝ) / 2 ^ 64 + (1 - t / 2 ^ 64) * (n / (β : ℝ))
      = (t * β + (2 ^ 64 - t) * n) / (2 ^ 64 * β) := by field_simp
  rw [e2, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact h4'

/-- The term of one join in `errF`. -/
noncomputable def jt (κ : ℝ) (b m n : ℕ) : ℝ := pT (Fin (bins b)) m m n
  + ((4 * m : ℕ) : ℝ) ^ 2 * (κ * pE b m n) + ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2

lemma pE_le (b m n : ℕ) : pE b m n ≤ pT (Fin (bins b)) (m - 2) (m - 2) n := by
  exact max_le (pT_anti le_rfl (by omega) n) (max_le (pT_anti (by omega) (by omega) n) (pT_anti (by omega) le_rfl n))

lemma jt_le (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) (b m n e : ℕ) (hm : m ≤ 8000) (he : e ≤ 180)
    (h1 : pT (Fin (bins b)) m m n ≤ 1023 / 2 ^ (e + 10))
    (h2 : pT (Fin (bins b)) (m - 2) (m - 2) n ≤ 1023 / 2 ^ (100 + 10)) : jt κ b m n ≤ 1 / 2 ^ e := by
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 15 := by
    have : 4 * m ≤ 2 ^ 15 := by omega
    exact_mod_cast this
  have e0 : 0 ≤ pE b m n := (pr_nonneg _).trans (le_max_left _ _)
  have a1 : κ * pE b m n ≤ 1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10)) :=
    mul_le_mul hv ((pE_le b m n).trans h2) e0 (by positivity)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (κ * pE b m n) ≤ (2 ^ 15) ^ 2 * (1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10))) :=
    (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by gcongr)
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2 ≤ (2 ^ 15) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : (2 ^ 15 : ℝ) ^ 2 * (1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10))) + (2 ^ 15) ^ 4 * (1 / 2 ^ 126) ^ 2
      ≤ 1 / 2 ^ (180 + 10) := by norm_num
  have a5 : (1 : ℝ) / 2 ^ (180 + 10) ≤ 1 / 2 ^ (e + 10) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have a6 : (1 : ℝ) / 2 ^ e = 1023 / 2 ^ (e + 10) + 1 / 2 ^ (e + 10) := by rw [pow_add]; field_simp; norm_num
  unfold jt
  linarith

/-- Lowest level, `b = 1`: every pair matches, and two lost entries do no harm. -/
lemma jt_zero (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) (m n : ℕ) (hm : m ≤ 64) (h : n ≤ m * (m - 2)) (h' : n ≤ (m - 1) * (m - 1))
    (h'' : n ≤ m * m) : jt κ 1 m n ≤ 1 / 2 ^ 200 := by
  have z : ∀ i j, n ≤ i * j → pT (Fin (bins 1)) i j n = 0 := by
    intro i j hij
    have : ∀ p : (Fin i → Fin (bins 1)) × (Fin j → Fin (bins 1)), cnt p.1 p.2 = i * j := by
      intro p
      have e : ∀ q : Fin i × Fin j, p.1 q.1 = p.2 q.2 := fun q => Subsingleton.elim (α := Fin 1) _ _
      simp [cnt, e]
    rw [pT, pr_congr (Q := fun _ => False) fun p => by rw [this]; simpa using hij]
    simp [pr]
  have pe : pE 1 m n = 0 := by
    rw [pE, z _ _ (by rw [mul_comm]; exact h), z _ _ h', z _ _ h]; simp
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 8 := by
    have : 4 * m ≤ 2 ^ 8 := by omega
    exact_mod_cast this
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2 ≤ (2 ^ 8) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  rw [jt, z _ _ h'', pe]
  norm_num at a3 ⊢
  linarith

/-- Lowest level, `b = 1`, twins allowed: every pair matches and `n ≤ m * m`, but a coincidence (twin answers) may still lose entries.
Only the coincidence term stays: `(4m)^2 κ + (4m)^4 κ^2`, about `2 ^ -115` per join for `m ≤ 10`. -/
lemma jt_zero_tw (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) (m n : ℕ) (hm : m ≤ 64) (h'' : n ≤ m * m) :
    jt κ 1 m n ≤ (((4 * m : ℕ) : ℝ) ^ 2 * 2 ^ 74 + 1) / 2 ^ 200 := by
  have z : pT (Fin (bins 1)) m m n = 0 := by
    have : ∀ p : (Fin m → Fin (bins 1)) × (Fin m → Fin (bins 1)), cnt p.1 p.2 = m * m := by
      intro p
      have e : ∀ q : Fin m × Fin m, p.1 q.1 = p.2 q.2 := fun q => Subsingleton.elim (α := Fin 1) _ _
      simp [cnt, e]
    rw [pT, pr_congr (Q := fun _ => False) fun p => by rw [this]; simpa using h'']
    simp [pr]
  have p1 : pE 1 m n ≤ 1 := (pE_le 1 m n).trans (by unfold pT; exact pr_le_one _)
  have e0 : 0 ≤ pE 1 m n := (pr_nonneg _).trans (le_max_left _ _)
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 8 := by
    have : 4 * m ≤ 2 ^ 8 := by omega
    exact_mod_cast this
  have a1 : κ * pE 1 m n ≤ 1 / 2 ^ 126 := by
    have := mul_le_mul hv p1 e0 (by positivity); rwa [mul_one] at this
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (κ * pE 1 m n) ≤ ((4 * m : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 126) := mul_le_mul_of_nonneg_left a1 (by positivity)
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2 ≤ (2 ^ 8) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : ((4 * m : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 126) + (2 ^ 8) ^ 4 * (1 / 2 ^ 126) ^ 2 = (((4 * m : ℕ) : ℝ) ^ 2 * 2 ^ 74 + 1 / 2 ^ 20) / 2 ^ 200 := by
    ring
  have a5 : (((4 * m : ℕ) : ℝ) ^ 2 * 2 ^ 74 + 1 / 2 ^ 20) / 2 ^ 200 ≤ (((4 * m : ℕ) : ℝ) ^ 2 * 2 ^ 74 + 1) / 2 ^ 200 := by
    gcongr; norm_num
  rw [jt, z]
  linarith

/-- Sum over the joins of a shape, from a table, in units of `2 ^ -200`. -/
def tot (L : List (ℕ × ℕ × ℕ × ℕ)) : Shp → Option ℕ
  | tip _ => some 0
  | join b n l r => match L.find? (fun e => e.1 == b && e.2.1 == l.cap && e.2.2.1 == n), tot L l, tot L r with
    | some e, some x, some y => some (x + y + e.2.2.2)
    | _, _, _ => none

lemma errF_le (κ : ℝ) (L : List (ℕ × ℕ × ℕ × ℕ)) (hL : ∀ e ∈ L, jt κ e.1 e.2.1 e.2.2.1 ≤ e.2.2.2 / 2 ^ 200) :
    ∀ (s : Shp) (k : ℕ), tot L s = some k → errF κ s ≤ k / 2 ^ 200
  | tip _, k, h => by
    simp only [tot, Option.some.injEq] at h
    simp [errF, ← h]
  | join b n l r, k, h => by
    unfold tot at h
    split at h
    · rename_i e x y h1 h2 h3
      have m := List.mem_of_find?_eq_some h1
      have p := List.find?_some h1
      simp only [Bool.and_eq_true, beq_iff_eq] at p
      obtain ⟨⟨p1, p2⟩, p3⟩ := p
      have a := hL e m
      rw [p1, p2, p3] at a
      have b1 := errF_le κ L hL l x h2
      have b2 := errF_le κ L hL r y h3
      simp only [Option.some.injEq] at h
      rw [← h]; push_cast
      have : errF κ (join b n l r) = errF κ l + errF κ r + jt κ b l.cap n := rfl
      rw [this, add_div, add_div]
      linarith
    · simp at h

/-- Hard cap on the calls below a node, one phase. -/
def hard : Shp → ℕ
  | tip _ => 0
  | join _ _ l r => l.cap + r.cap + hard l + hard r

/-- The lazy phase never makes more than `hard` calls, for any functions. -/
theorem lzy_le {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (bins b)) :
    ∀ (s : Shp) (T : ℕ) (o : Orc N V s), lzy π res s T o ≤ hard s
  | tip _, _, _ => le_rfl
  | join b n l r, T, o => by
    have h1 := lzy_le π res l ((tauH (eqr (res b)) (vls π res l o.1) (vls π res r o.2) T + 1) / 2) o.1.1
    have h2 := lzy_le π res r (tauH (eqr (res b)) (vls π res l o.1) (vls π res r o.2) T / 2) o.2.1
    have h3 : tauH (eqr (res b)) (vls π res l o.1) (vls π res r o.2) T ≤ l.cap + r.cap := by
      refine (card_filter_le _ _).trans ?_
      rw [card_range]
      exact add_le_add ((List.length_map _).le.trans (lst_le π res l _)) ((List.length_map _).le.trans (lst_le π res r _))
    simp only [lzy, hard]
    omega

/-- Well-formedness as a check. -/
def wfb : Shp → Bool
  | tip _ => true
  | join _ n l r => Nat.blt 0 n && Nat.blt 0 l.cap && l.cap == r.cap && wfb l && wfb r

lemma wfb_sound : ∀ s, wfb s = true → s.WF
  | tip _, _ => trivial
  | join _ _ l r, h => by
    simp only [wfb, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, wfb_sound l h.1.2, wfb_sound r h.2⟩

end Caps

end ShrincsGolfCandidate.Match
