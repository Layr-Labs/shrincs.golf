import ShrincsGolfCandidate.Match.SearchAll
import ShrincsGolfCandidate.Match.SearchNum

/-! The seven tree shapes of the 2,769 sheet: failure per tree, checked by the kernel. No node value has
more than a share `κ ≤ 2 ^ -126` of the hash answers. Table entries `(b, m, n, w)`: two lists of `m` give `n` matched pairs in `b` bits, also
after one coincidence, except with probability `w / 2 ^ 200`. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp

namespace Caps

/-- Root pair over `2 ^ β` residues. -/
def ckRoot (β n t e : ℕ) : Bool :=
  Nat.ble ((2 ^ β - 1) ^ n * 2 ^ 64) (t * (2 ^ β) ^ n) && Nat.ble t (2 ^ 64) && Nat.ble n (2 ^ β) &&
    Nat.ble ((t * 2 ^ β + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10)) (1023 * (2 ^ 64 * 2 ^ β) ^ n)

theorem ckRoot_sound (β n t e : ℕ) (h : ckRoot β n t e = true) :
    pT (Fin (2 ^ β)) n n 1 ≤ 1023 / 2 ^ (e + 10) := by
  simp only [ckRoot, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have one : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have : Nonempty (Fin (2 ^ β)) := ⟨⟨0, by omega⟩⟩
  have h1' : ((2 : ℝ) ^ β - 1) ^ n * 2 ^ 64 ≤ t * (2 ^ β) ^ n := by
    have : (((2 ^ β - 1) ^ n * 2 ^ 64 : ℕ) : ℝ) ≤ ((t * (2 ^ β) ^ n : ℕ) : ℝ) := Nat.cast_le.2 h1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub one] at this
    push_cast at this; norm_num at this ⊢; exact this
  have h2' : (t : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h2
  have h4' : (((t : ℝ) * 2 ^ β + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10)) ≤ 1023 * (2 ^ 64 * 2 ^ β) ^ n := by
    have : (((t * 2 ^ β + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10) : ℕ) : ℝ) ≤
      ((1023 * (2 ^ 64 * 2 ^ β) ^ n : ℕ) : ℝ) := Nat.cast_le.2 h4
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2] at this
    push_cast at this; norm_num at this ⊢; exact this
  have := pT_one_le (R := Fin (2 ^ β)) n n (by simpa using h3) (t / 2 ^ 64)
    (by rw [div_le_one (by positivity)]; exact h2') (by
      rw [Fintype.card_fin, le_div_iff₀ (by positivity)]
      have e1 : (1 - 1 / (((2 ^ β : ℕ)) : ℝ)) = ((2 : ℝ) ^ β - 1) / 2 ^ β := by push_cast; field_simp
      rw [e1, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact h1')
  refine this.trans ?_
  rw [Fintype.card_fin, le_div_iff₀ (by positivity)]
  have e2 : (t : ℝ) / 2 ^ 64 + (1 - t / 2 ^ 64) * (n / ((2 ^ β : ℕ) : ℝ))
      = (t * 2 ^ β + (2 ^ 64 - t) * n) / (2 ^ 64 * 2 ^ β) := by push_cast; field_simp
  rw [e2, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact h4'

/-- The term of one join in `errF`. -/
noncomputable def jt (κ : ℝ) (b m n : ℕ) : ℝ := pT (Fin (2 ^ b)) m m n
  + ((4 * m : ℕ) : ℝ) ^ 2 * (κ * pE b m n) + ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2

lemma pE_le (b m n : ℕ) : pE b m n ≤ pT (Fin (2 ^ b)) (m - 2) (m - 2) n := by
  have : Nonempty (Fin (2 ^ b)) := ⟨⟨0, by positivity⟩⟩
  exact max_le (pT_anti le_rfl (by omega) n) (max_le (pT_anti (by omega) (by omega) n) (pT_anti (by omega) le_rfl n))

lemma jt_le (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) (b m n e : ℕ) (hm : m ≤ 8192) (he : e ≤ 180)
    (h1 : pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10))
    (h2 : pT (Fin (2 ^ b)) (m - 2) (m - 2) n ≤ 1023 / 2 ^ (100 + 10)) : jt κ b m n ≤ 1 / 2 ^ e := by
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

/-- Lowest level, `b = 0`: every pair matches, and two lost entries do no harm. -/
lemma jt_zero (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) (m n : ℕ) (hm : m ≤ 64) (h : n ≤ m * (m - 2)) (h' : n ≤ (m - 1) * (m - 1))
    (h'' : n ≤ m * m) : jt κ 0 m n ≤ 1 / 2 ^ 200 := by
  have z : ∀ i j, n ≤ i * j → pT (Fin (2 ^ 0)) i j n = 0 := by
    intro i j hij
    have : ∀ p : (Fin i → Fin (2 ^ 0)) × (Fin j → Fin (2 ^ 0)), cnt p.1 p.2 = i * j := by
      intro p
      have e : ∀ q : Fin i × Fin j, p.1 q.1 = p.2 q.2 := fun q => Subsingleton.elim (α := Fin 1) _ _
      simp [cnt, e]
    rw [pT, pr_congr (Q := fun _ => False) fun p => by rw [this]; simpa using hij]
    simp [pr]
  have pe : pE 0 m n = 0 := by
    rw [pE, z _ _ (by rw [mul_comm]; exact h), z _ _ h', z _ _ h]; simp
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 8 := by
    have : 4 * m ≤ 2 ^ 8 := by omega
    exact_mod_cast this
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2 ≤ (2 ^ 8) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  rw [jt, z _ _ h'', pe]
  norm_num at a3 ⊢
  linarith

/-- For `e ≤ 84` and `m ≤ 8192`, `pE ≤ 1` suffices without a separate `m - 2` check. -/
lemma jt_le_s (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) (b m n e : ℕ) (hm : m ≤ 8192) (he : e ≤ 84)
    (h1 : pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10)) : jt κ b m n ≤ 1 / 2 ^ e := by
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 15 := by
    have : 4 * m ≤ 2 ^ 15 := by omega
    exact_mod_cast this
  have e0 : 0 ≤ pE b m n := (pr_nonneg _).trans (le_max_left _ _)
  have e1 : pE b m n ≤ 1 := max_le (pr_le_one _) (max_le (pr_le_one _) (pr_le_one _))
  have a1 : κ * pE b m n ≤ 1 / 2 ^ 126 * 1 := mul_le_mul hv e1 e0 (by positivity)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (κ * pE b m n) ≤ (2 ^ 15) ^ 2 * (1 / 2 ^ 126 * 1) :=
    (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by gcongr)
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2 ≤ (2 ^ 15) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : (2 ^ 15 : ℝ) ^ 2 * (1 / 2 ^ 126 * 1) + (2 ^ 15) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ 1 / 2 ^ (84 + 10) := by norm_num
  have a5 : (1 : ℝ) / 2 ^ (84 + 10) ≤ 1 / 2 ^ (e + 10) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have a6 : (1 : ℝ) / 2 ^ e = 1023 / 2 ^ (e + 10) + 1 / 2 ^ (e + 10) := by rw [pow_add]; field_simp; norm_num
  unfold jt; linarith

/-- Variant of `jt_le_s` taking an exact `pT ≤ 1 / 2 ^ (e + 1)` bound directly. -/
lemma jt_le_exact (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) (b m n e : ℕ) (hm : m ≤ 64) (he : e ≤ 84)
    (h1 : pT (Fin (2 ^ b)) m m n ≤ 1 / 2 ^ (e + 1)) : jt κ b m n ≤ 1 / 2 ^ e := by
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 8 := by
    have : 4 * m ≤ 2 ^ 8 := by omega
    exact_mod_cast this
  have e0 : 0 ≤ pE b m n := (pr_nonneg _).trans (le_max_left _ _)
  have e1 : pE b m n ≤ 1 := max_le (pr_le_one _) (max_le (pr_le_one _) (pr_le_one _))
  have a1 : κ * pE b m n ≤ 1 / 2 ^ 126 * 1 := mul_le_mul hv e1 e0 (by positivity)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (κ * pE b m n) ≤ (2 ^ 8) ^ 2 * (1 / 2 ^ 126 * 1) :=
    (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by gcongr)
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2 ≤ (2 ^ 8) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : (2 ^ 8 : ℝ) ^ 2 * (1 / 2 ^ 126 * 1) + (2 ^ 8) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ 1 / 2 ^ (84 + 1) := by norm_num
  have a5 : (1 : ℝ) / 2 ^ (84 + 1) ≤ 1 / 2 ^ (e + 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have a6 : (1 : ℝ) / 2 ^ e = 1 / 2 ^ (e + 1) + 1 / 2 ^ (e + 1) := by rw [pow_succ]; field_simp; ring
  unfold jt; linarith

/-- Lowest H0-LN level (`b = 0`, `n ≤ m * m`): no `m - 2` margin needed when `e ≤ 108`. -/
lemma jt_zero_lo (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) (m n : ℕ) (hm : m ≤ 64)
    (h'' : n ≤ m * m) : jt κ 0 m n ≤ 1 / 2 ^ 108 := by
  have z : pT (Fin (2 ^ 0)) m m n = 0 := by
    have : ∀ p : (Fin m → Fin (2 ^ 0)) × (Fin m → Fin (2 ^ 0)), cnt p.1 p.2 = m * m := by
      intro p
      have e : ∀ q : Fin m × Fin m, p.1 q.1 = p.2 q.2 := fun q => Subsingleton.elim (α := Fin 1) _ _
      simp [cnt, e]
    rw [pT, pr_congr (Q := fun _ => False) fun p => by rw [this]; simpa using h'']
    simp [pr]
  have e0 : 0 ≤ pE 0 m n := (pr_nonneg _).trans (le_max_left _ _)
  have e1 : pE 0 m n ≤ 1 := max_le (pr_le_one _) (max_le (pr_le_one _) (pr_le_one _))
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 8 := by
    have : 4 * m ≤ 2 ^ 8 := by omega
    exact_mod_cast this
  have a1 : κ * pE 0 m n ≤ 1 / 2 ^ 126 * 1 := mul_le_mul hv e1 e0 (by positivity)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (κ * pE 0 m n) ≤ (2 ^ 8) ^ 2 * (1 / 2 ^ 126 * 1) :=
    (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by gcongr)
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2 ≤ (2 ^ 8) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  rw [jt, z]
  norm_num at a2 a3 ⊢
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
theorem lzy_le {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) :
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

/-- Shape from its levels `(b, n)`, root first, with `R` nonces per lowest node. The last `k` nodes one level
above the bottom are lowest nodes themselves, joined with `b = 0`. -/
def mk (R : ℕ) : ℕ → List (ℕ × ℕ) → Shp
  | _, [] => tip R
  | k, [(b, n)] => if k = 0 then join b n (tip R) (tip R) else tip R
  | k, [(b, n), q] => if k = 2 then join 0 n (tip R) (tip R) else join b n (mk R 0 [q]) (mk R (k - 1) [q])
  | k, (b, n) :: p :: q :: t =>
    join b n (mk R (k - 2 ^ (t.length + 1)) (p :: q :: t)) (mk R (min k (2 ^ (t.length + 1))) (p :: q :: t))


section certs
set_option maxRecDepth 100000

theorem j0 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 19 7235 1 ≤ 1 / 2 ^ 142 :=
  jt_le κ κ0 hv 19 7235 1 142 (by norm_num) (by norm_num) (ckRoot_sound 19 7235 18193933264985311632 142 (by decide +kernel))
    (ckRoot_sound 19 7233 18194002669531356471 100 (by decide +kernel))

theorem j1 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 7 1304 7235 ≤ 1 / 2 ^ 143 :=
  jt_le κ κ0 hv 7 1304 7235 143 (by norm_num) (by norm_num) (Num.check_sound 7 1304 7234 42299 3938 73 143 (by decide +kernel))
    (Num.check_sound 7 1302 7234 42299 3938 73 100 (by decide +kernel))

theorem j2 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 6 498 1304 ≤ 1 / 2 ^ 144 :=
  jt_le κ κ0 hv 6 498 1304 144 (by norm_num) (by norm_num) (Num.check_sound 6 498 1303 32577 3671 67 144 (by decide +kernel))
    (Num.check_sound 6 496 1303 32577 3671 67 100 (by decide +kernel))

theorem j3 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 5 281 498 ≤ 1 / 2 ^ 145 :=
  jt_le κ κ0 hv 5 281 498 145 (by norm_num) (by norm_num) (Num.check_sound 5 281 497 37028 3452 70 145 (by decide +kernel))
    (Num.check_sound 5 279 497 37028 3452 70 100 (by decide +kernel))

theorem j4 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 193 281 ≤ 1 / 2 ^ 146 :=
  jt_le κ κ0 hv 4 193 281 146 (by norm_num) (by norm_num) (Num.check_sound 4 193 280 51164 3381 79 146 (by decide +kernel))
    (Num.check_sound 4 191 280 51164 3381 79 100 (by decide +kernel))

theorem j5 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 3 148 193 ≤ 1 / 2 ^ 147 :=
  jt_le κ κ0 hv 3 148 193 147 (by norm_num) (by norm_num) (Num.check_sound 3 148 192 78852 3455 96 147 (by decide +kernel))
    (Num.check_sound 3 146 192 78852 3455 96 100 (by decide +kernel))

theorem j6 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 168 148 ≤ 1 / 2 ^ 148 :=
  jt_le κ κ0 hv 4 168 148 148 (by norm_num) (by norm_num) (Num.check_sound 4 168 147 44646 3143 75 148 (by decide +kernel))
    (Num.check_sound 4 166 147 44646 3143 75 100 (by decide +kernel))

theorem j7 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 0 14 168 ≤ 1 / 2 ^ 200 :=
  jt_zero κ κ0 hv 14 168 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem j8 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 19 7731 1 ≤ 1 / 2 ^ 162 :=
  jt_le κ κ0 hv 19 7731 1 162 (by norm_num) (by norm_num) (ckRoot_sound 19 7731 18176729109638919519 162 (by decide +kernel))
    (ckRoot_sound 19 7729 18176798448556132235 100 (by decide +kernel))

theorem j9 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 7 1368 7731 ≤ 1 / 2 ^ 163 :=
  jt_le κ κ0 hv 7 1368 7731 163 (by norm_num) (by norm_num) (Num.check_sound 7 1368 7730 44360 3936 74 163 (by decide +kernel))
    (Num.check_sound 7 1366 7730 44360 3936 74 100 (by decide +kernel))

theorem j10 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 6 524 1368 ≤ 1 / 2 ^ 164 :=
  jt_le κ κ0 hv 6 524 1368 164 (by norm_num) (by norm_num) (Num.check_sound 6 524 1367 34259 3662 68 164 (by decide +kernel))
    (Num.check_sound 6 522 1367 34259 3662 68 100 (by decide +kernel))

theorem j11 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 5 299 524 ≤ 1 / 2 ^ 165 :=
  jt_le κ κ0 hv 5 299 524 165 (by norm_num) (by norm_num) (Num.check_sound 5 299 523 39365 3447 71 165 (by decide +kernel))
    (Num.check_sound 5 297 523 39365 3447 71 100 (by decide +kernel))

theorem j12 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 208 299 ≤ 1 / 2 ^ 166 :=
  jt_le κ κ0 hv 4 208 299 166 (by norm_num) (by norm_num) (Num.check_sound 4 208 298 55071 3390 81 166 (by decide +kernel))
    (Num.check_sound 4 206 298 55071 3390 81 100 (by decide +kernel))

theorem j13 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 3 162 208 ≤ 1 / 2 ^ 167 :=
  jt_le κ κ0 hv 3 162 208 167 (by norm_num) (by norm_num) (Num.check_sound 3 162 207 86162 3482 100 167 (by decide +kernel))
    (Num.check_sound 3 160 207 86162 3482 100 100 (by decide +kernel))

theorem j14 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 183 162 ≤ 1 / 2 ^ 168 :=
  jt_le κ κ0 hv 4 183 162 168 (by norm_num) (by norm_num) (Num.check_sound 4 183 161 48558 3174 77 168 (by decide +kernel))
    (Num.check_sound 4 181 161 48558 3174 77 100 (by decide +kernel))

theorem j15 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 0 15 183 ≤ 1 / 2 ^ 200 :=
  jt_zero κ κ0 hv 15 183 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem j16 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 19 7487 1 ≤ 1 / 2 ^ 152 :=
  jt_le κ κ0 hv 19 7487 1 152 (by norm_num) (by norm_num) (ckRoot_sound 19 7487 18185190410168397218 152 (by decide +kernel))
    (ckRoot_sound 19 7485 18185259781363002274 100 (by decide +kernel))

theorem j17 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 8 1808 7487 ≤ 1 / 2 ^ 153 :=
  jt_le κ κ0 hv 8 1808 7487 153 (by norm_num) (by norm_num) (Num.check_sound 8 1808 7486 29264 3908 64 153 (by decide +kernel))
    (Num.check_sound 8 1806 7486 29264 3908 64 100 (by decide +kernel))

theorem j18 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 6 571 1808 ≤ 1 / 2 ^ 154 :=
  jt_le κ κ0 hv 6 571 1808 154 (by norm_num) (by norm_num) (Num.check_sound 6 571 1807 37299 3742 70 154 (by decide +kernel))
    (Num.check_sound 6 569 1807 37299 3742 70 100 (by decide +kernel))

theorem j19 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 5 300 571 ≤ 1 / 2 ^ 155 :=
  jt_le κ κ0 hv 5 300 571 155 (by norm_num) (by norm_num) (Num.check_sound 5 300 570 39495 3488 71 155 (by decide +kernel))
    (Num.check_sound 5 298 570 39495 3488 71 100 (by decide +kernel))

theorem j20 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 202 300 ≤ 1 / 2 ^ 156 :=
  jt_le κ κ0 hv 4 202 300 156 (by norm_num) (by norm_num) (Num.check_sound 4 202 299 53509 3397 80 156 (by decide +kernel))
    (Num.check_sound 4 200 299 53509 3397 80 100 (by decide +kernel))

theorem j21 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 3 156 202 ≤ 1 / 2 ^ 157 :=
  jt_le κ κ0 hv 3 156 202 157 (by norm_num) (by norm_num) (Num.check_sound 3 156 201 83030 3471 98 157 (by decide +kernel))
    (Num.check_sound 3 154 201 83030 3471 98 100 (by decide +kernel))

theorem j22 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 2 132 156 ≤ 1 / 2 ^ 158 :=
  jt_le κ κ0 hv 2 132 156 158 (by norm_num) (by norm_num) (Num.check_sound 2 132 155 140977 3644 132 158 (by decide +kernel))
    (Num.check_sound 2 130 155 140977 3644 132 100 (by decide +kernel))

theorem j23 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 3 146 132 ≤ 1 / 2 ^ 159 :=
  jt_le κ κ0 hv 3 146 132 159 (by norm_num) (by norm_num) (Num.check_sound 3 146 131 77807 3370 95 159 (by decide +kernel))
    (Num.check_sound 3 144 131 77807 3370 95 100 (by decide +kernel))

theorem j24 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 0 14 146 ≤ 1 / 2 ^ 200 :=
  jt_zero κ κ0 hv 14 146 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem j25 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 0 14 132 ≤ 1 / 2 ^ 200 :=
  jt_zero κ κ0 hv 14 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem j26 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 8 1766 7235 ≤ 1 / 2 ^ 143 :=
  jt_le κ κ0 hv 8 1766 7235 143 (by norm_num) (by norm_num) (Num.check_sound 8 1766 7234 28588 3910 64 143 (by decide +kernel))
    (Num.check_sound 8 1764 7234 28588 3910 64 100 (by decide +kernel))

theorem j27 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 6 557 1766 ≤ 1 / 2 ^ 144 :=
  jt_le κ κ0 hv 6 557 1766 144 (by norm_num) (by norm_num) (Num.check_sound 6 557 1765 36394 3746 69 144 (by decide +kernel))
    (Num.check_sound 6 555 1765 36394 3746 69 100 (by decide +kernel))

theorem j28 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 5 290 557 ≤ 1 / 2 ^ 145 :=
  jt_le κ κ0 hv 5 290 557 145 (by norm_num) (by norm_num) (Num.check_sound 5 290 556 38196 3493 70 145 (by decide +kernel))
    (Num.check_sound 5 288 556 38196 3493 70 100 (by decide +kernel))

theorem j29 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 194 290 ≤ 1 / 2 ^ 146 :=
  jt_le κ κ0 hv 4 194 290 146 (by norm_num) (by norm_num) (Num.check_sound 4 194 289 51425 3392 79 146 (by decide +kernel))
    (Num.check_sound 4 192 289 51425 3392 79 100 (by decide +kernel))

theorem j30 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 3 149 194 ≤ 1 / 2 ^ 147 :=
  jt_le κ κ0 hv 3 149 194 147 (by norm_num) (by norm_num) (Num.check_sound 3 149 193 79374 3457 96 147 (by decide +kernel))
    (Num.check_sound 3 147 193 79374 3457 96 100 (by decide +kernel))

theorem j31 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 168 149 ≤ 1 / 2 ^ 148 :=
  jt_le κ κ0 hv 4 168 149 148 (by norm_num) (by norm_num) (Num.check_sound 4 168 148 44646 3146 75 148 (by decide +kernel))
    (Num.check_sound 4 166 148 44646 3146 75 100 (by decide +kernel))

theorem j32 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 18 5002 1 ≤ 1 / 2 ^ 135 :=
  jt_le κ κ0 hv 18 5002 1 135 (by norm_num) (by norm_num) (ckRoot_sound 18 5002 18098095827311316692 135 (by decide +kernel))
    (ckRoot_sound 18 5000 18098233905614737507 100 (by decide +kernel))

theorem j33 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 7 1108 5002 ≤ 1 / 2 ^ 136 :=
  jt_le κ κ0 hv 7 1108 5002 136 (by norm_num) (by norm_num) (Num.check_sound 7 1108 5001 35982 3896 69 136 (by decide +kernel))
    (Num.check_sound 7 1106 5001 35982 3896 69 100 (by decide +kernel))

theorem j34 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 6 464 1108 ≤ 1 / 2 ^ 137 :=
  jt_le κ κ0 hv 6 464 1108 137 (by norm_num) (by norm_num) (Num.check_sound 6 464 1107 30377 3633 65 137 (by decide +kernel))
    (Num.check_sound 6 462 1107 30377 3633 65 100 (by decide +kernel))

theorem j35 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 215 464 ≤ 1 / 2 ^ 138 :=
  jt_le κ κ0 hv 4 215 464 138 (by norm_num) (by norm_num) (Num.check_sound 4 215 463 56894 3550 82 138 (by decide +kernel))
    (Num.check_sound 4 213 463 56894 3550 82 100 (by decide +kernel))

theorem j36 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 176 215 ≤ 1 / 2 ^ 139 :=
  jt_le κ κ0 hv 4 176 215 139 (by norm_num) (by norm_num) (Num.check_sound 4 176 214 46733 3291 76 139 (by decide +kernel))
    (Num.check_sound 4 174 214 46733 3291 76 100 (by decide +kernel))

theorem j37 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 3 142 176 ≤ 1 / 2 ^ 140 :=
  jt_le κ κ0 hv 3 142 176 140 (by norm_num) (by norm_num) (Num.check_sound 3 142 175 75717 3430 94 140 (by decide +kernel))
    (Num.check_sound 3 140 175 75717 3430 94 100 (by decide +kernel))

theorem j38 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 162 142 ≤ 1 / 2 ^ 141 :=
  jt_le κ κ0 hv 4 162 142 141 (by norm_num) (by norm_num) (Num.check_sound 4 162 141 43081 3129 74 141 (by decide +kernel))
    (Num.check_sound 4 160 141 43081 3129 74 100 (by decide +kernel))

theorem j39 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 0 14 162 ≤ 1 / 2 ^ 200 :=
  jt_zero κ κ0 hv 14 162 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem j40 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 0 14 142 ≤ 1 / 2 ^ 200 :=
  jt_zero κ κ0 hv 14 142 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem j41 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 19 7921 1 ≤ 1 / 2 ^ 170 :=
  jt_le κ κ0 hv 19 7921 1 170 (by norm_num) (by norm_num) (ckRoot_sound 19 7921 18170143118510225520 170 (by decide +kernel))
    (ckRoot_sound 19 7919 18170212432303804007 100 (by decide +kernel))

theorem j42 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 7 1392 7921 ≤ 1 / 2 ^ 171 :=
  jt_le κ κ0 hv 7 1392 7921 171 (by norm_num) (by norm_num) (Num.check_sound 7 1392 7920 45134 3935 75 171 (by decide +kernel))
    (Num.check_sound 7 1390 7920 45134 3935 75 100 (by decide +kernel))

theorem j43 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 8 927 1392 ≤ 1 / 2 ^ 172 :=
  jt_le κ κ0 hv 8 927 1392 172 (by norm_num) (by norm_num) (Num.check_sound 8 927 1391 15073 3501 55 172 (by decide +kernel))
    (Num.check_sound 8 925 1391 15073 3501 55 100 (by decide +kernel))

theorem j44 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 0 32 927 ≤ 1 / 2 ^ 200 :=
  jt_zero κ κ0 hv 32 927 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem j45 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 287 927 ≤ 1 / 2 ^ 173 :=
  jt_le κ κ0 hv 4 287 927 173 (by norm_num) (by norm_num) (Num.check_sound 4 287 926 75614 3704 94 173 (by decide +kernel))
    (Num.check_sound 4 285 926 75614 3704 94 100 (by decide +kernel))

theorem j46 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 0 18 287 ≤ 1 / 2 ^ 200 :=
  jt_zero κ κ0 hv 18 287 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem j47 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 19 7944 1 ≤ 1 / 2 ^ 171 :=
  jt_le κ κ0 hv 19 7944 1 171 (by norm_num) (by norm_num) (ckRoot_sound 19 7944 18169346028888351665 171 (by decide +kernel))
    (ckRoot_sound 19 7942 18169415339641265851 100 (by decide +kernel))

theorem j48 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 7 1395 7944 ≤ 1 / 2 ^ 172 :=
  jt_le κ κ0 hv 7 1395 7944 172 (by norm_num) (by norm_num) (Num.check_sound 7 1395 7943 45230 3935 75 172 (by decide +kernel))
    (Num.check_sound 7 1393 7943 45230 3935 75 100 (by decide +kernel))

theorem j49 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 8 929 1395 ≤ 1 / 2 ^ 173 :=
  jt_le κ κ0 hv 8 929 1395 173 (by norm_num) (by norm_num) (Num.check_sound 8 929 1394 15105 3500 55 173 (by decide +kernel))
    (Num.check_sound 8 927 1394 15105 3500 55 100 (by decide +kernel))

theorem j50 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 288 929 ≤ 1 / 2 ^ 174 :=
  jt_le κ κ0 hv 4 288 929 174 (by norm_num) (by norm_num) (Num.check_sound 4 288 928 75873 3704 94 174 (by decide +kernel))
    (Num.check_sound 4 286 928 75873 3704 94 100 (by decide +kernel))

theorem j51 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 4 212 288 ≤ 1 / 2 ^ 175 :=
  jt_le κ κ0 hv 4 212 288 175 (by norm_num) (by norm_num) (Num.check_sound 4 212 287 56113 3374 82 175 (by decide +kernel))
    (Num.check_sound 4 210 287 56113 3374 82 100 (by decide +kernel))

theorem j52 (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : jt κ 0 16 212 ≤ 1 / 2 ^ 200 :=
  jt_zero κ κ0 hv 16 212 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end certs

/-- `t2old`: matched bits 19,7,6,5,4,3,4,0 from the top down, 14 nonces. -/
def t2old : Shp := mk 14 0 [(19, 1), (7, 7235), (6, 1304), (5, 498), (4, 281), (3, 193), (4, 148), (0, 168)]

theorem t2old_err (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : errF κ t2old ≤ 1 / 2 ^ 139 := by
  refine (errF_le κ [(19, 7235, 1, 288230376151711744), (7, 1304, 7235, 144115188075855872), (6, 498, 1304, 72057594037927936), (5, 281, 498, 36028797018963968), (4, 193, 281, 18014398509481984), (3, 148, 193, 9007199254740992), (4, 168, 148, 4503599627370496), (0, 14, 168, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(j0 _ κ0 hv).trans (by norm_num), (j1 _ κ0 hv).trans (by norm_num), (j2 _ κ0 hv).trans (by norm_num), (j3 _ κ0 hv).trans (by norm_num), (j4 _ κ0 hv).trans (by norm_num), (j5 _ κ0 hv).trans (by norm_num), (j6 _ κ0 hv).trans (by norm_num), (j7 _ κ0 hv).trans (by norm_num)⟩) t2old 2017612633061982336 (by decide +kernel)).trans ?_
  norm_num

/-- `t0`: matched bits 19,7,6,5,4,3,4,0 from the top down, 15 nonces. -/
def t0 : Shp := mk 15 0 [(19, 1), (7, 7731), (6, 1368), (5, 524), (4, 299), (3, 208), (4, 162), (0, 183)]

theorem t0_err (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : errF κ t0 ≤ 1 / 2 ^ 159 := by
  refine (errF_le κ [(19, 7731, 1, 274877906944), (7, 1368, 7731, 137438953472), (6, 524, 1368, 68719476736), (5, 299, 524, 34359738368), (4, 208, 299, 17179869184), (3, 162, 208, 8589934592), (4, 183, 162, 4294967296), (0, 15, 183, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(j8 _ κ0 hv).trans (by norm_num), (j9 _ κ0 hv).trans (by norm_num), (j10 _ κ0 hv).trans (by norm_num), (j11 _ κ0 hv).trans (by norm_num), (j12 _ κ0 hv).trans (by norm_num), (j13 _ κ0 hv).trans (by norm_num), (j14 _ κ0 hv).trans (by norm_num), (j15 _ κ0 hv).trans (by norm_num)⟩) t0 1924145348736 (by decide +kernel)).trans ?_
  norm_num

/-- `t1`: matched bits 19,8,6,5,4,3,2,3,0 from the top down, 14 nonces, last 32 nodes one level short. -/
def t1 : Shp := mk 14 32 [(19, 1), (8, 7487), (6, 1808), (5, 571), (4, 300), (3, 202), (2, 156), (3, 132), (0, 146)]

theorem t1_err (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : errF κ t1 ≤ 1 / 2 ^ 149 := by
  refine (errF_le κ [(19, 7487, 1, 281474976710656), (8, 1808, 7487, 140737488355328), (6, 571, 1808, 70368744177664), (5, 300, 571, 35184372088832), (4, 202, 300, 17592186044416), (3, 156, 202, 8796093022208), (2, 132, 156, 4398046511104), (3, 146, 132, 2199023255552), (0, 14, 146, 1), (0, 14, 132, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(j16 _ κ0 hv).trans (by norm_num), (j17 _ κ0 hv).trans (by norm_num), (j18 _ κ0 hv).trans (by norm_num), (j19 _ κ0 hv).trans (by norm_num), (j20 _ κ0 hv).trans (by norm_num), (j21 _ κ0 hv).trans (by norm_num), (j22 _ κ0 hv).trans (by norm_num), (j23 _ κ0 hv).trans (by norm_num), (j24 _ κ0 hv).trans (by norm_num), (j25 _ κ0 hv).trans (by norm_num)⟩) t1 2216615441596656 (by decide +kernel)).trans ?_
  norm_num

/-- `t2`: matched bits 19,8,6,5,4,3,4,0 from the top down, 14 nonces. -/
def t2 : Shp := mk 14 0 [(19, 1), (8, 7235), (6, 1766), (5, 557), (4, 290), (3, 194), (4, 149), (0, 168)]

theorem t2_err (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : errF κ t2 ≤ 1 / 2 ^ 139 := by
  refine (errF_le κ [(19, 7235, 1, 288230376151711744), (8, 1766, 7235, 144115188075855872), (6, 557, 1766, 72057594037927936), (5, 290, 557, 36028797018963968), (4, 194, 290, 18014398509481984), (3, 149, 194, 9007199254740992), (4, 168, 149, 4503599627370496), (0, 14, 168, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(j0 _ κ0 hv).trans (by norm_num), (j26 _ κ0 hv).trans (by norm_num), (j27 _ κ0 hv).trans (by norm_num), (j28 _ κ0 hv).trans (by norm_num), (j29 _ κ0 hv).trans (by norm_num), (j30 _ κ0 hv).trans (by norm_num), (j31 _ κ0 hv).trans (by norm_num), (j7 _ κ0 hv).trans (by norm_num)⟩) t2 2017612633061982336 (by decide +kernel)).trans ?_
  norm_num

/-- `top`: matched bits 18,7,6,4,4,3,4,0 from the top down, 14 nonces, last 48 nodes one level short. -/
def top : Shp := mk 14 48 [(18, 1), (7, 5002), (6, 1108), (4, 464), (4, 215), (3, 176), (4, 142), (0, 162)]

theorem top_err (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : errF κ top ≤ 1 / 2 ^ 132 := by
  refine (errF_le κ [(18, 5002, 1, 36893488147419103232), (7, 1108, 5002, 18446744073709551616), (6, 464, 1108, 9223372036854775808), (4, 215, 464, 4611686018427387904), (4, 176, 215, 2305843009213693952), (3, 142, 176, 1152921504606846976), (4, 162, 142, 576460752303423488), (0, 14, 162, 1), (0, 14, 142, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(j32 _ κ0 hv).trans (by norm_num), (j33 _ κ0 hv).trans (by norm_num), (j34 _ κ0 hv).trans (by norm_num), (j35 _ κ0 hv).trans (by norm_num), (j36 _ κ0 hv).trans (by norm_num), (j37 _ κ0 hv).trans (by norm_num), (j38 _ κ0 hv).trans (by norm_num), (j39 _ κ0 hv).trans (by norm_num), (j40 _ κ0 hv).trans (by norm_num)⟩) top 244419358976651559016 (by decide +kernel)).trans ?_
  norm_num

/-- `c16`: matched bits 19,7,8,0 from the top down, 32 nonces. -/
def c16 : Shp := mk 32 0 [(19, 1), (7, 7921), (8, 1392), (0, 927)]

theorem c16_err (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : errF κ c16 ≤ 1 / 2 ^ 168 := by
  refine (errF_le κ [(19, 7921, 1, 1073741824), (7, 1392, 7921, 536870912), (8, 927, 1392, 268435456), (0, 32, 927, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(j41 _ κ0 hv).trans (by norm_num), (j42 _ κ0 hv).trans (by norm_num), (j43 _ κ0 hv).trans (by norm_num), (j44 _ κ0 hv).trans (by norm_num)⟩) c16 3221225480 (by decide +kernel)).trans ?_
  norm_num

/-- `c32`: matched bits 19,7,8,4,0 from the top down, 18 nonces. -/
def c32 : Shp := mk 18 0 [(19, 1), (7, 7921), (8, 1392), (4, 927), (0, 287)]

theorem c32_err (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : errF κ c32 ≤ 1 / 2 ^ 167 := by
  refine (errF_le κ [(19, 7921, 1, 1073741824), (7, 1392, 7921, 536870912), (8, 927, 1392, 268435456), (4, 287, 927, 134217728), (0, 18, 287, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(j41 _ κ0 hv).trans (by norm_num), (j42 _ κ0 hv).trans (by norm_num), (j43 _ κ0 hv).trans (by norm_num), (j45 _ κ0 hv).trans (by norm_num), (j46 _ κ0 hv).trans (by norm_num)⟩) c32 4294967312 (by decide +kernel)).trans ?_
  norm_num

/-- `c64`: matched bits 19,7,8,4,4,0 from the top down, 16 nonces. -/
def c64 : Shp := mk 16 0 [(19, 1), (7, 7944), (8, 1395), (4, 929), (4, 288), (0, 212)]

theorem c64_err (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) : errF κ c64 ≤ 1 / 2 ^ 168 := by
  refine (errF_le κ [(19, 7944, 1, 536870912), (7, 1395, 7944, 268435456), (8, 929, 1395, 134217728), (4, 288, 929, 67108864), (4, 212, 288, 33554432), (0, 16, 212, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(j47 _ κ0 hv).trans (by norm_num), (j48 _ κ0 hv).trans (by norm_num), (j49 _ κ0 hv).trans (by norm_num), (j50 _ κ0 hv).trans (by norm_num), (j51 _ κ0 hv).trans (by norm_num), (j52 _ κ0 hv).trans (by norm_num)⟩) c64 2684354592 (by decide +kernel)).trans ?_
  norm_num

end Caps

end ShrincsGolfCandidate.Match
