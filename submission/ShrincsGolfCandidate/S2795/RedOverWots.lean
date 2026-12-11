import ShrincsGolfCandidate.S2795.RedBillMass
import ShrincsGolfCandidate.S2795.RedCircuitEval

/-!
# The counter search of one leaf on a table of answers (`RedOverWots.lean`)

`shiftAns l c` is a permutation of the 256-bit answers that swaps the carries 0 and `c`. So the signer's search, which needs the carry of its
lowest path node, is the search for carry 0 on a uniform table that does not depend on the circuit (`eval_search_shift`).

`ReadsFrom` says which counters the signer asks for: it stops at the first word that it may use, and at the 14th word that it must skip.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-! ### Swapping two carries -/

/-- `x` with the digit `x / N % T` replaced by its image under `f`. -/
def putT (N T : Nat) (f : Nat → Nat) (x : Nat) : Nat := x % N + N * (f (x / N % T) + T * (x / N / T))

section
variable {N T : Nat} (hN : 0 < N) (hT : 0 < T) {f : Nat → Nat} (hf : ∀ t < T, f t < T)
include hN

theorem putT_mod (x : Nat) : putT N T f x % N = x % N := by
  unfold putT; rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
theorem putT_div (x : Nat) : putT N T f x / N = f (x / N % T) + T * (x / N / T) := by
  unfold putT; rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (Nat.mod_lt _ hN), Nat.zero_add]
include hT hf
theorem putT_digit (x : Nat) : putT N T f x / N % T = f (x / N % T) := by
  rw [putT_div hN, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf _ (Nat.mod_lt _ hT))]
theorem putT_high (x : Nat) : putT N T f x / N / T = x / N / T := by
  rw [putT_div hN, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt (hf _ (Nat.mod_lt _ hT)), Nat.zero_add]
theorem putT_putT (hi : ∀ t, f (f t) = t) (x : Nat) : putT N T f (putT N T f x) = x := by
  have e : ∀ y, putT N T f y = y % N + N * (f (y / N % T) + T * (y / N / T)) := fun _ => rfl
  rw [e (putT N T f x), putT_mod hN, putT_digit hN hT hf, putT_high hN hT hf, hi, Nat.mod_add_div, Nat.mod_add_div]
theorem putT_lt (K x : Nat) : putT N T f x < K * T * N ↔ x < K * T * N := by
  rw [← Nat.div_lt_iff_lt_mul hN, ← Nat.div_lt_iff_lt_mul hT, putT_high hN hT hf, Nat.div_lt_iff_lt_mul hT, Nat.div_lt_iff_lt_mul hN]
end

theorem hWotsX_eq (y : BitVec 256) : hWotsX y = y.toNat % 2 ^ 144 := by unfold hWotsX; rw [toNat_extract]; simp

/-- Carries 0 and `c` swapped, for `c < htCarryT l`. -/
def swapC (l c : Nat) (t : Nat) : Nat := if c < htCarryT l then Equiv.swap 0 c t else t
def shiftRaw (l c : Nat) (y : BitVec 256) : BitVec 256 :=
  if hWotsX y < K_HIT_144 * htCarryT l * N_HTX l then
    BitVec.ofNat 256 (2 ^ 144 * (y.toNat / 2 ^ 144) + putT (N_HTX l) (htCarryT l) (swapC l c) (hWotsX y)) else y

theorem swapC_lt (l c t : Nat) (ht : t < htCarryT l) : swapC l c t < htCarryT l := by
  unfold swapC; split_ifs with h
  · rw [Equiv.swap_apply_def]; split_ifs <;> omega
  · exact ht
theorem swapC_swapC (l c t : Nat) : swapC l c (swapC l c t) = t := by
  unfold swapC; split_ifs
  · exact congrFun (congrArg DFunLike.coe (Equiv.swap_mul_self 0 c)) t
  · rfl

section
variable (l : Fin 4) (c : Nat)

theorem nums : 0 < N_HTX l.val ∧ 0 < htCarryT l.val ∧ K_HIT_144 * htCarryT l.val * N_HTX l.val ≤ 2 ^ 144 := by
  obtain ⟨hM, hcap⟩ := wots_numbers l.val l.isLt
  exact ⟨Nat.pos_of_mul_pos_left hM, Nat.pos_of_mul_pos_right hM, by rwa [Nat.mul_assoc]⟩

theorem shiftRaw_fields (y : BitVec 256) (h : hWotsX y < K_HIT_144 * htCarryT l.val * N_HTX l.val) :
    hWotsX (shiftRaw l.val c y) = putT (N_HTX l.val) (htCarryT l.val) (swapC l.val c) (hWotsX y) ∧
      (shiftRaw l.val c y).toNat / 2 ^ 144 = y.toNat / 2 ^ 144 := by
  obtain ⟨h1, h2, h3⟩ := nums l
  have hp := lt_of_lt_of_le ((putT_lt h1 h2 (swapC_lt l.val c) K_HIT_144 (hWotsX y)).2 h) h3
  have hy := y.isLt
  rw [hWotsX_eq (shiftRaw l.val c y), shiftRaw, if_pos h, BitVec.toNat_ofNat]
  generalize putT (N_HTX l.val) (htCarryT l.val) (swapC l.val c) (hWotsX y) = z at *
  generalize y.toNat = n at *
  omega

theorem shiftRaw_shiftRaw (y : BitVec 256) : shiftRaw l.val c (shiftRaw l.val c y) = y := by
  obtain ⟨h1, h2, h3⟩ := nums l
  by_cases h : hWotsX y < K_HIT_144 * htCarryT l.val * N_HTX l.val
  · obtain ⟨e1, e2⟩ := shiftRaw_fields l c y h
    have h' : hWotsX (shiftRaw l.val c y) < K_HIT_144 * htCarryT l.val * N_HTX l.val := by
      rw [e1]; exact (putT_lt h1 h2 (swapC_lt l.val c) _ _).2 h
    obtain ⟨e3, e4⟩ := shiftRaw_fields l c _ h'
    rw [e1, putT_putT h1 h2 (swapC_lt l.val c) (swapC_swapC l.val c), hWotsX_eq, hWotsX_eq] at e3
    refine BitVec.eq_of_toNat_eq ?_
    rw [← Nat.div_add_mod (BitVec.toNat (shiftRaw l.val c (shiftRaw l.val c y))) (2 ^ 144), e3, e4, e2, Nat.div_add_mod]
  · have e : shiftRaw l.val c y = y := if_neg h
    rw [e, e]

/-- **Carries 0 and `c` swapped**, as a permutation of the answers. -/
def shiftAns : BitVec 256 ≃ BitVec 256 := ⟨shiftRaw l.val c, shiftRaw l.val c, shiftRaw_shiftRaw l c, shiftRaw_shiftRaw l c⟩

variable {c}
/-- A shifted answer has the carry `c` if the answer has the carry 0, with the same word. -/
theorem decode_shiftAns (hc : c < htCarryT l.val) (y : BitVec 256) :
    decodeHWotsTarget l.val c (shiftAns l c y) = decodeHWotsTarget l.val 0 y := by
  obtain ⟨h1, h2, h3⟩ := nums l
  change decodeHWotsTarget l.val c (shiftRaw l.val c y) = _
  unfold decodeHWotsTarget decodeHWots
  dsimp only
  by_cases h : hWotsX y < K_HIT_144 * htCarryT l.val * N_HTX l.val
  · obtain ⟨e1, -⟩ := shiftRaw_fields l c y h
    rw [e1, if_pos ((putT_lt h1 h2 (swapC_lt l.val c) _ _).2 h), if_pos h]
    dsimp only
    rw [putT_mod h1, putT_digit h1 h2 (swapC_lt l.val c)]
    have e : swapC l.val c (hWotsX y / N_HTX l.val % htCarryT l.val) = c ↔ hWotsX y / N_HTX l.val % htCarryT l.val = 0 := by
      unfold swapC; rw [if_pos hc]
      exact ⟨fun h => by rw [← Equiv.swap_apply_left 0 c] at h; exact (Equiv.swap 0 c).injective h, fun h => by rw [h, Equiv.swap_apply_left]⟩
    simp only [e]
  · have e : shiftRaw l.val c y = y := if_neg h
    rw [e, if_neg h]
end

/-! ### The search on a table -/

section
variable {β : Type} (dec : BitVec 256 → Option β) (ok : β → Bool) (f : Nat → BitVec 256)

/-- `searchSkipM` on the answers `f`. -/
def searchV : Nat → Nat → Nat → Option (Nat × β)
  | 0, _, _ => none
  | fuel + 1, ctr, k =>
    match dec (f ctr) with
    | none => searchV fuel (ctr + 1) k
    | some v => if ok v then some (ctr, v) else match k with
      | 0 => none
      | k' + 1 => searchV fuel (ctr + 1) k'

theorem eval_searchSkipM (h : Hash) (inp : Nat → Query) : ∀ fuel ctr k,
    evalWithAnswerFn h (searchSkipM inp dec ok fuel ctr k) = searchV dec ok (fun c => h (inp c)) fuel ctr k
  | 0, _, _ => rfl
  | fuel + 1, ctr, k => by
    rw [searchSkipM.eq_def]; dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, searchV.eq_def]
    dsimp only
    rcases dec (h (inp ctr)) with _ | v
    · exact eval_searchSkipM h inp fuel (ctr + 1) k
    · dsimp only
      split_ifs
      · rfl
      · rcases k with _ | k
        · rfl
        · exact eval_searchSkipM h inp fuel (ctr + 1) k

/-- A search at `ctr` with `k` skips left goes on to `ctr + n`. -/
def ReadsFrom : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | n + 1, ctr, k =>
    match dec (f ctr) with
    | none => ReadsFrom n (ctr + 1) k
    | some v => ok v = false ∧ ∃ k', k = k' + 1 ∧ ReadsFrom n (ctr + 1) k'

variable {dec ok f}

theorem readsFrom_none {n ctr k : Nat} (h : dec (f ctr) = none) : ReadsFrom dec ok f (n + 1) ctr k ↔ ReadsFrom dec ok f n (ctr + 1) k := by
  rw [ReadsFrom, h]
theorem readsFrom_some {n ctr k : Nat} {v : β} (h : dec (f ctr) = some v) :
    ReadsFrom dec ok f (n + 1) ctr k ↔ ok v = false ∧ ∃ k', k = k' + 1 ∧ ReadsFrom dec ok f n (ctr + 1) k' := by rw [ReadsFrom, h]

/-- Only the answers before `ctr + n` matter. -/
theorem readsFrom_congr {f' : Nat → BitVec 256} : ∀ {n ctr k}, (∀ j, j < ctr + n → f j = f' j) → (ReadsFrom dec ok f n ctr k ↔ ReadsFrom dec ok f' n ctr k)
  | 0, _, _, _ => Iff.rfl
  | n + 1, ctr, k, h => by
    unfold ReadsFrom
    rw [h ctr (by omega)]
    have ih : ∀ k, ReadsFrom dec ok f n (ctr + 1) k ↔ ReadsFrom dec ok f' n (ctr + 1) k := fun k => readsFrom_congr fun j hj => h j (by omega)
    rcases dec (f' ctr) with _ | v
    · exact ih k
    · simp only [ih]

/-- Two searches agree if the answers decode alike at every counter that one of them asks for. -/
theorem searchV_congr {dec' : BitVec 256 → Option β} {f' : Nat → BitVec 256} : ∀ {fuel ctr k},
    (∀ n < fuel, ReadsFrom dec ok f n ctr k → dec' (f' (ctr + n)) = dec (f (ctr + n))) → searchV dec' ok f' fuel ctr k = searchV dec ok f fuel ctr k
  | 0, _, _, _ => rfl
  | fuel + 1, ctr, k, h => by
    unfold searchV
    have h0 := h 0 (by omega) trivial
    rw [Nat.add_zero] at h0
    rw [h0]
    have hs : ∀ n < fuel, ReadsFrom dec ok f (n + 1) ctr k → dec' (f' (ctr + 1 + n)) = dec (f (ctr + 1 + n)) := fun n hn hr => by
      have := h (n + 1) (by omega) hr; rwa [Nat.add_right_comm ctr 1 n]
    rcases hd : dec (f ctr) with _ | v
    · exact searchV_congr fun n hn hr => hs n hn ((readsFrom_none hd).2 hr)
    · dsimp only
      split_ifs with hv
      · rfl
      · rcases k with _ | k
        · rfl
        · exact searchV_congr fun n hn hr => hs n hn ((readsFrom_some hd).2 ⟨by simpa using hv, k, rfl, hr⟩)

/-- The search asks for the counter that it returns, gets the word there, and asks for no later one. -/
theorem searchV_some {c : Nat} {v : β} : ∀ {fuel ctr k}, searchV dec ok f fuel ctr k = some (c, v) →
    ∃ n < fuel, c = ctr + n ∧ ReadsFrom dec ok f n ctr k ∧ dec (f c) = some v ∧ ok v = true ∧ ∀ m, n < m → ¬ ReadsFrom dec ok f m ctr k
  | 0, _, _, h => by cases h
  | fuel + 1, ctr, k, h => by
    unfold searchV at h
    have next : ∀ k', searchV dec ok f fuel (ctr + 1) k' = some (c, v) → (∀ n, ReadsFrom dec ok f (n + 1) ctr k ↔ ReadsFrom dec ok f n (ctr + 1) k') →
        ∃ n < fuel + 1, c = ctr + n ∧ ReadsFrom dec ok f n ctr k ∧ dec (f c) = some v ∧ ok v = true ∧ ∀ m, n < m → ¬ ReadsFrom dec ok f m ctr k := by
      intro k' h hr
      obtain ⟨n, hn, hc, h1, h2, h3, h4⟩ := searchV_some h
      refine ⟨n + 1, by omega, by omega, (hr n).2 h1, h2, h3, fun m hm => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hr]; exact h4 m (by omega)
    rcases hd : dec (f ctr) with _ | u
    · rw [hd] at h
      exact next k h fun n => readsFrom_none hd
    · rw [hd] at h
      dsimp only at h
      split_ifs at h with hu
      · cases h
        refine ⟨0, by omega, rfl, trivial, hd, hu, fun m hm hr => ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have := ((readsFrom_some hd).1 hr).1
        rw [hu] at this; cases this
      · rcases k with _ | k
        · cases h
        · refine next k h fun n => ?_
          rw [readsFrom_some hd]
          exact ⟨fun ⟨_, k', e, hr⟩ => by cases e; exact hr, fun hr => ⟨by simpa using hu, k, rfl, hr⟩⟩
end

end ShrincsGolfCandidate.S2795.Red
