import ShrincsGolfCandidate.Match.CodeWMeanLawH
import ShrincsGolfCandidate.Match.CodeWMeanLawM
import ShrincsGolfCandidate.Match.CodeWMeanLawO
/-! Weighted middle code: the checks of one load give the mean. -/
section
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace ShrincsGolfCandidate.CodeW.Mean

theorem ct8 : CtOk 3 8 ∧ CtOk 4 8 ∧ CtOk 4 4 := by unfold CtOk; decide +kernel
theorem dM : ∀ s < 24, 255 * 2040 ^ s < 2 ^ 320 ∧ 167 * 2672 ^ s < 2 ^ 320 ∧ 173 * 2768 ^ s < 2 ^ 320 ∧ 173 * 5536 ^ s < 2 ^ 320 := by decide +kernel

theorem c8 {a s : ℕ} (ha : a < 8) (has : a ≤ s) : a < cond (Nat.ble 8 s) 8 (Nat.succ s) := by cases Nat.ble 8 s; exacts [Nat.lt_succ_of_le has, ha]

theorem tabM {r : ℕ} (h2 : 2 ≤ r) (h14 : r < 14) (s : ℕ) (hs : s < 16) (a : ℕ) (ha : a < 8) (has : a ≤ s) : RowOk 50 s (pr r a (s - a)) (lt tM s a) :=
  rowA (parM r h2 h14) (by decide) (okH_ok hhM) ct8.1 (by omega) has rfl (dM s (by omega)).1 (all_eq.mp (all_eq.mp kM s hs) a (c8 ha has))
theorem tab1 (s : ℕ) (hs : s < 20) (a : ℕ) (ha : a < 8) (has : a ≤ s) : RowOk 50 s (pr 1 a (s - a)) (lt t1 s a) :=
  rowA par1 (by decide) (okH_ok hh1) ct8.2.1 (by omega) has rfl (dM s (by omega)).2.1 (all_eq.mp (all_eq.mp k1 s hs) a (c8 ha has))
theorem tab0 (s : ℕ) (hs : s < 24) : RowOk 50 s (pr 0 s (s - s)) (lt t0 s 0) :=
  rowA par0 (by decide) (okH_ok hh0) ct8.2.2 hs le_rfl rfl (dM s hs).2.2.1 (all_eq.mp k0a s hs)
theorem tab0b (s : ℕ) (hs : s < 24) : RowOk 50 s (pU (wts 64) s) (lt t0 s 1) :=
  rowB par0 (by decide) (okH_ok hh0) ct8.2.2 (by decide) (by decide) hs rfl (dM s hs).2.2.2 (all_eq.mp k0b s hs)

/-! ### The checks of one load give the mean -/

theorem ckM_ok {q W : ℕ} {Gs : List (List ℕ)} (hW : 161 ≤ W) (h : ckM q W Gs = true) (r : ℕ) (h1 : 1 ≤ r) (h14 : r ≤ 14) (k i : ℕ) : dg (2 ^ W) (gr Gs r k) i ≤ 2 ^ (160 + 1) - 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have o := all_eq.mp h r (by omega)
  cases hl : Nat.beq (len (nth [] Gs (Nat.succ r))) (Nat.succ q)
  · rw [hl] at o; exact absurd o (by simp)
  rw [hl, cond_true] at o
  rcases Nat.lt_or_ge q k with hk | hk
  · have ln : ∀ l : List ℕ, len l = l.length := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.length_cons, ← ih]; rfl
    have e : gr Gs (r + 1) k = 0 := by
      rw [gr, nth_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [← ln, Nat.eq_of_beq_eq_true hl]; exact hk)]; rfl
    rw [e, dg_zero]; exact Nat.zero_le _
  · exact okM_le hW (Nat.one_lt_two_pow (by omega)) o hk i

theorem load_ok {q W t0' t1' t2' : ℕ} {Gs Rs : List (List ℕ)} (hW : 212 + 4 * q ≤ W) (mG : ckM q W Gs = true) (mR : ckM q W Rs = true)
    (s : okS W 160 q l14 (gr Gs 14) (gr Rs 14) = true) (o : ∀ r, 1 ≤ r → r < 14 → ckR q W Gs Rs r = true) (f : ck0 q W Gs Rs t0' t1' t2' = true) :
    avgSig q (covDir 16) ≤ t0' / 2 ^ 200 ∧ avgSig q (covDir 32) ≤ t1' / 2 ^ 200 ∧ avgSig q (covDir 64) ≤ t2' / 2 ^ 200 := by
  have rl : ∀ r < 14, 2 ≤ r → roundL r = 3 ∧ hb r = 1 := by decide
  have main : ∀ {U t : ℕ} (c : ℕ), U ∈ [16, 32, 64] → (∀ s < 24, RowOk 50 s (pU (wts U) s) (lt t0 s c)) →
      ok0 160 q t (wts U 0 + wts U 1) (wts U 2) (wts U 3) (cel0 W 50 q 24 (lt t0) (gr Gs 1) (gr Rs 1) c) = true → avgSig q (covDir U) ≤ t / 2 ^ 200 := fun {U t} c hU ht hf => by
    refine mean_le (M := 50) (E := 160) (l := l14) c hU (fun r => cond (Nat.ble 2 r) 16 20) (fun r => cond (Nat.ble 2 r) (lt tM) (lt t1)) (lt t0) (gr Gs) (gr Rs) (by omega)
      (last_ok parL kL) ?_ ht (ckM_ok (by omega) mG) (ckM_ok (by omega) mR) s ?_ hf
    · intro r h1 h14
      rcases Nat.lt_or_ge r 2 with h2 | h2
      · obtain rfl : r = 1 := by omega
        exact tab1
      · simp only [Nat.ble_eq_true_of_le h2, cond_true]
        exact tabM h2 h14
    · intro r h1 h14 h hh
      have := all_eq.mp (o r h1 h14) h (Nat.lt_succ_of_le hh)
      rcases Nat.lt_or_ge r 2 with h2 | h2
      · obtain rfl : r = 1 := by omega
        exact this
      · obtain ⟨e1, e2⟩ := rl r h14 h2
        simp only [Nat.ble_eq_true_of_le h2, cond_true] at this ⊢
        rw [e1, e2]; exact this
  unfold ck0 at f
  cases f0 : ok0 160 q t0' 4 28 32 (cel0 W 50 q 24 (lt t0) (gr Gs 1) (gr Rs 1) 0)
  · rw [f0] at f; exact absurd f (by simp)
  rw [f0, cond_true] at f
  cases f1 : ok0 160 q t1' 2 30 32 (cel0 W 50 q 24 (lt t0) (gr Gs 1) (gr Rs 1) 0)
  · rw [f1] at f; exact absurd f (by simp)
  rw [f1, cond_true] at f
  exact ⟨main 0 (by decide) (fun s hs => by rw [pU_own (by decide) (by decide)]; exact tab0 s hs) f0,
    main 0 (by decide) (fun s hs => by rw [pU_own (by decide) (by decide)]; exact tab0 s hs) f1, main 1 (by decide) tab0b f⟩

end ShrincsGolfCandidate.CodeW.Mean

end

