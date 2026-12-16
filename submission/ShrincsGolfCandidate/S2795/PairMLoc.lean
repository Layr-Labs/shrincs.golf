-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairMCtv
import ShrincsGolfCandidate.S2795.PairM2Sound
/-! Local literals and lists of the kernel program of step M. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum pack_add pack_succ pack_congr)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq)
open Finset

/-- The `n` slots of `W` bits are below `L` and nothing is above them. -/
noncomputable def slG (W L n : ℕ) : ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun N => Nat.beq N 0)
  (fun _ ih N => cond (Nat.ble (Nat.succ (Nat.mod N (Nat.pow 2 W))) L) (fn (Nat.div N (Nat.pow 2 W)) ih) false) n
theorem slG_ok {W L : ℕ} (hL : 0 < L) (n N : ℕ) (h : slG W L n N = true) : N = pack W n (slot W N) ∧ ∀ i, slot W N i < L := by
  have : ∀ (n N : ℕ), slG W L n N = true → N < (2 ^ W) ^ n ∧ ∀ i, slot W N i < L := fun n => by
    induction n with
    | zero =>
      intro N h
      have : N = 0 := Nat.eq_of_beq_eq_true h
      subst this; exact ⟨by simp, fun i => by simpa [slot] using hL⟩
    | succ n ih =>
      intro N h
      have e : slG W L (n + 1) N = cond (Nat.ble (Nat.succ (Nat.mod N (Nat.pow 2 W))) L) (fn (Nat.div N (Nat.pow 2 W)) (slG W L n)) false := rfl
      rw [e, fn_eq] at h
      obtain ⟨h1, h2⟩ := cond_tt h
      obtain ⟨h3, h4⟩ := ih _ h2
      refine ⟨by rw [pow_succ]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp h3, fun i => ?_⟩
      cases i with
      | zero => rw [slot_zero]; exact Nat.le_of_ble_eq_true h1
      | succ i => rw [slot_succ]; exact h4 i
  exact ⟨(pack_slot _ _ (this n N h).1).symm, (this n N h).2⟩

/-- Static check of the literals `K2`, `TS`: shapes, all slots below `2 ^ 42`. -/
noncomputable def mtC (q : ℕ) (K2 : List (List ℕ)) (TS : List (List (List ℕ))) : Bool := allL (fun s => fn (cond (Nat.ble s 7) (Nat.succ s) 9) fun n =>
  cond (Nat.beq (len (nth [] K2 s)) (Nat.succ s)) (cond (allL (slG 256 (Nat.pow 2 42) n) (nth [] K2 s)) (cond (Nat.beq (len (nth [] TS s)) (Nat.succ s))
    (allL (fun x => cond (Nat.beq (len (nth [] (nth [] TS s) x)) (Nat.sub (Nat.sub (Nat.succ s) x) x))
      (allL (slG 256 (Nat.pow 2 42) n) (nth [] (nth [] TS s) x)) false) (List.range (Nat.succ s))) false) false) false) (List.range (Nat.succ q))

/-- Slot of owner load `a` at group load `s`. -/
noncomputable def k2s (K2 : List (List ℕ)) (s x i : ℕ) : ℕ := slot 256 (nth 0 (nth [] K2 s) x) i
noncomputable def tss (TS : List (List (List ℕ))) (s x j i : ℕ) : ℕ := slot 256 (at3 TS s x j) i

theorem mtC_ok {Q : ℕ} {K2 : List (List ℕ)} {TS : List (List (List ℕ))} (h : mtC Q K2 TS = true) {s : ℕ} (hs : s ≤ Q) :
    nth [] K2 s = rl (s + 1) (fun x => pack 256 (min s 8 + 1) (k2s K2 s x)) ∧
    nth [] TS s = rl (s + 1) (fun x => rl (s + 1 - x - x) fun j => pack 256 (min s 8 + 1) (tss TS s x j)) ∧
    (∀ x ≤ s, ∀ i, k2s K2 s x i < 2 ^ 42) ∧ ∀ x ≤ s, ∀ j < s + 1 - x - x, ∀ i, tss TS s x j i < 2 ^ 42 := by
  have h0 := allL_ok h s (List.mem_range.mpr (by omega))
  simp only [fn_eq, n9] at h0
  obtain ⟨h1, h0⟩ := cond_tt h0
  obtain ⟨h2, h0⟩ := cond_tt h0
  obtain ⟨h3, h4⟩ := cond_tt h0
  have l1 : (nth [] K2 s).length = s + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h1
  have l2 : (nth [] TS s).length = s + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h3
  have l3 : ∀ x ≤ s, (nth [] (nth [] TS s) x).length = s + 1 - x - x ∧ allL (slG 256 (2 ^ 42) (min s 8 + 1)) (nth [] (nth [] TS s) x) = true := fun x hx => by
    obtain ⟨h5, h6⟩ := cond_tt (allL_ok h4 x (List.mem_range.mpr (by omega)))
    exact ⟨by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h5, h6⟩
  have a1 := fun x (hx : x ≤ s) => slG_ok (L := Nat.pow 2 42) (by norm_num) _ _ (allL_ok h2 _ (nth_mem 0 (show x < (nth [] K2 s).length by omega)))
  have a2 := fun x (hx : x ≤ s) j (hj : j < s + 1 - x - x) =>
    slG_ok (L := 2 ^ 42) (by norm_num) _ _ (allL_ok (l3 x hx).2 _ (nth_mem 0 (show j < (nth [] (nth [] TS s) x).length by rw [(l3 x hx).1]; exact hj)))
  refine ⟨(list_rl 0 _).trans (rl_congr l1 fun x hx => (a1 x (by omega)).1), (list_rl [] _).trans (rl_congr l2 fun x hx => ?_),
    fun x hx => (a1 x hx).2, fun x hx j hj => (a2 x hx j hj).2⟩
  have l := (l3 x (by omega)).1
  exact (list_rl 0 _).trans (rl_congr l fun j hj => (a2 x (by omega) j (by omega)).1)

theorem ddt_rl : ∀ (m n : ℕ) (L M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ), m ≤ n → (∀ x < m, L x ≤ M x) →
    ddt (rl m fun x => rl (L x) (A x)) (rl n fun x => rl (M x) (B x)) = ∑ x ∈ range m, ∑ j ∈ range (L x), A x j * B x j
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, 0, _, _, _, _, h, _ => absurd h (by omega)
  | m + 1, n + 1, L, M, A, B, h, hL => by
    have ih := ddt_rl m n (fun x => L (x + 1)) (fun x => M (x + 1)) (fun x => A (x + 1)) (fun x => B (x + 1)) (by omega) fun x hx => hL (x + 1) (by omega)
    have d := dt_rl (L 0) (M 0) (A 0) (B 0) (hL 0 (by omega))
    rw [sum_range_succ', ← ih, ← d, rl_succ m, rl_succ n, add_comm (ddt _ _)]
    rfl

theorem urow_eq (T : ℕ) : ∀ (n N : ℕ) (acc : List ℕ) (k : List ℕ → ℕ),
    urow T n N acc k = k (rl n (fun c => N / (2 ^ 256) ^ (n - 1 - c) % 2 ^ 256 / T + 1) ++ acc)
  | 0, _, _, _ => rfl
  | n + 1, N, acc, k => by
    have e : urow T (n + 1) N acc k = urow T n (N / 2 ^ 256) ((N % 2 ^ 256 / T + 1) :: acc) k := rfl
    rw [e, urow_eq T n, rl_snoc]
    refine congrArg k (congrArg₂ (· ++ ·) (rl_congr rfl fun c hc => ?_) (congrArg (· :: acc) ?_))
    · rw [Nat.div_div_eq_div_mul, ← pow_succ', show n + 1 - 1 - c = n - 1 - c + 1 by omega]
    · simp

/-- The folded sum for a symmetric value. -/
theorem fold_sym (s : ℕ) (w v : ℕ → ℕ → ℚ) (hv : ∀ x u, v x u = v u x) : ∑ x ∈ range (s + 1), ∑ u ∈ range (s - x + 1), w x u * v x u =
    ∑ x ∈ range (s + 1), ∑ j ∈ range (s + 1 - x - x), (w x (x + j) + if x < x + j then w (x + j) x else 0) * v x (x + j) := by
  have sq : ∀ f : ℕ → ℕ → ℚ, ∑ x ∈ range (s + 1), ∑ u ∈ range (s - x + 1), f x u = ∑ x ∈ range (s + 1), ∑ u ∈ range (s + 1), if x + u ≤ s then f x u else 0 :=
    fun f => sum_congr rfl fun x hx => by
      rw [mem_range] at hx
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
      ext u; simp only [mem_range, mem_filter]; omega
  have up : ∀ f : ℕ → ℕ → ℚ, ∑ x ∈ range (s + 1), ∑ j ∈ range (s + 1 - x - x), f x (x + j) = ∑ x ∈ range (s + 1), ∑ u ∈ range (s + 1), if x + u ≤ s ∧ x ≤ u then f x u else 0 :=
    fun f => sum_congr rfl fun x hx => by
      rw [mem_range] at hx
      rw [← sum_Ico_eq_sum_range (f x) x (s + 1 - x), ← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
      ext u; simp only [mem_range, mem_filter, mem_Ico]; omega
  rw [sq, up fun x u => (w x u + if x < u then w u x else 0) * v x u]
  have e1 : ∀ x u, (if x + u ≤ s then w x u * v x u else 0) =
      (if x + u ≤ s ∧ x ≤ u then w x u * v x u else 0) + if u + x ≤ s ∧ u < x then w x u * v u x else 0 := fun x u => by
    by_cases h : x + u ≤ s
    · by_cases h2 : x ≤ u
      · simp [h, h2, show ¬ u < x by omega]
      · simp [h, h2, show u < x by omega, show u + x ≤ s by omega, hv u x]
    · simp [h, show ¬ u + x ≤ s by omega]
  simp_rw [e1, sum_add_distrib]
  rw [sum_comm (f := fun x u => if u + x ≤ s ∧ u < x then w x u * v u x else 0), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : x + u ≤ s
  · rcases lt_trichotomy x u with h2 | h2 | h2
    · simp [h, h2, h2.le]; ring
    · simp [h2]
    · simp [show ¬ x ≤ u by omega, show ¬ x < u by omega]
  · simp [h]
end P512S
