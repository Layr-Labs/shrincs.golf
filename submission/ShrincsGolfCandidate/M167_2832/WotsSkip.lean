-- SKIP SEMANTICS = B (capped continue, K = 13, all layers)
import ShrincsGolfCandidate.M167_2832.WotsCode

/-!
# `M167_2832` PIS-2 skip rule (`WotsSkip.lean`, VAST3 WP3 iface)

SKIP SEMANTICS = B: capped continue, `SKIP_K = 13` on every layer (integrator ruling, final).

The signer accepts a WOTS+C codeword only if it discloses at most 3 chain starts
(`seedDigits l cw ≤ 3`: at most 3 of the `htL l` digits are `w - 1`). A layer search queries the
counters `0, 1, …, htMaxCtr l - 1` in order, one `H_wots` query per counter, decoding each answer
with the filed target decoder. A decoded hit that fails the skip test is skipped, at most
`SKIP_K` times; the next failing hit fails the layer. The verifier decoder and the verifier code
are unchanged.

This file imports only `WotsCode`, so `Scheme` (WP2) and the machine proofs (WP7) can import it.

Frozen names (namespace `ShrincsGolfCandidate.M167_2832.WotsSkip`). The first four are verbatim
the shape of P1's placeholder that `Scheme.signHtLayerM` binds to.
* `SKIP_K`, `seedDigits`, `skipOK`, `searchLoopSkip`: the skip rule and the signer search.
* `searchSkipVal`, `evalWithAnswerFn_searchLoopSkip`: pure form of the search on an answer function.
* `searchVal`, `filterOk`, `skipHits`, `searchSkipVal_eq` (bridge): the capped search is the
  uncapped first hit of the filtered decoder `filterOk decode ok`, rejected when more than `k`
  skipped hits precede it. `searchVal` is the pure form of `Scheme.searchLoop`.
* `decodeHWotsTargetS l c = filterOk (decodeHWotsTarget l c) (skipOK l)`: the signer decoder at
  target carry `c`. `SecPatch.decodeHWots0 l` becomes `decodeHWotsTargetS l 0`.
* `wotsValidS`, `N_SKIP_0`, `N_SKIP_2`, `N_SKIP`, `card_validWotsS` (count certificate),
  `card_decodeHWotsTargetS_some` (accepted signer answers: `K_HIT_144 * N_SKIP l * 2^112`).

Row handling: `N_SKIP l` is the row DP of the current `Params` row (`V = [410, 410, 536, 410]`).
Literals: `N_SKIP_0` (layers 0, 1, 3, `V = 410`) and `N_SKIP_2` (layer 2, `V = 536`), both reproduced
by an independent DP, via `nSkip_eq_0` .. `nSkip_eq_3`.
-/

namespace ShrincsGolfCandidate.M167_2832.WotsSkip

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open scoped BigOperators

set_option maxRecDepth 65536

/-! ### 1. The skip rule and the signer search (shape bound by `Scheme.signHtLayerM`) -/

/-- Skip budget per layer search: at most `SKIP_K` decoded hits failing `skipOK` are skipped; the
next one fails the layer. -/
abbrev SKIP_K : Nat := 13

/-- Number of chains of a layer-`l` codeword whose start a signature discloses (digit `≥ w - 1`;
for a valid codeword, digit `= w - 1`). -/
def seedDigits (l : Nat) (cw : WotsDigits) : Nat :=
  (Finset.univ.filter (fun c : Fin (htL l) => htW l - 1 ≤ wotsNat cw c.val)).card

/-- Skip-valid codeword: at most 3 disclosed starts. -/
def skipOK (l : Nat) (cw : WotsDigits) : Bool := decide (seedDigits l cw ≤ 3)

/-- Counter search with a skip budget: on a decoded hit `v`, return it if `ok v`; otherwise fail
when the budget `k` is `0`, else continue with `k - 1`. -/
def searchLoopSkip {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β) (ok : β → Bool) :
    Nat → Nat → Nat → OracleComp HashSpec (Option (Nat × β))
  | 0, _, _ => pure none
  | fuel + 1, ctr, k => do
      let ans ← HashSpec.query (inputs ctr)
      match decode ans with
      | none => searchLoopSkip inputs decode ok fuel (ctr + 1) k
      | some v =>
          if ok v then pure (some (ctr, v))
          else match k with
            | 0 => pure none
            | k' + 1 => searchLoopSkip inputs decode ok fuel (ctr + 1) k'

theorem skipOK_iff (l : Nat) (cw : WotsDigits) : skipOK l cw = true ↔ seedDigits l cw ≤ 3 := by
  unfold skipOK; exact decide_eq_true_iff

/-! ### 2. Pure forms and the bridge to the uncapped filtered search -/

/-- Pure form of `searchLoopSkip` on an answer function (`ans c` is the answer at counter `c`). -/
def searchSkipVal {β : Type} (ans : Nat → BitVec 256) (decode : BitVec 256 → Option β)
    (ok : β → Bool) : Nat → Nat → Nat → Option (Nat × β)
  | 0, _, _ => none
  | fuel + 1, ctr, k =>
      match decode (ans ctr) with
      | none => searchSkipVal ans decode ok fuel (ctr + 1) k
      | some v =>
          if ok v then some (ctr, v)
          else match k with
            | 0 => none
            | k' + 1 => searchSkipVal ans decode ok fuel (ctr + 1) k'

theorem evalWithAnswerFn_searchLoopSkip {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (ok : β → Bool) :
    ∀ fuel ctr k, evalWithAnswerFn h (searchLoopSkip inputs decode ok fuel ctr k) =
      searchSkipVal (fun c => h (inputs c)) decode ok fuel ctr k := by
  intro fuel
  induction fuel with
  | zero => intro ctr k; rfl
  | succ fuel ih =>
    intro ctr k
    rw [searchLoopSkip.eq_def, searchSkipVal.eq_def]
    dsimp only
    rw [evalWithAnswerFn_bind]
    change evalWithAnswerFn h (match decode (h (inputs ctr)) with
      | none => searchLoopSkip inputs decode ok fuel (ctr + 1) k
      | some v =>
          if ok v = true then pure (some (ctr, v))
          else match k with
            | 0 => pure none
            | k' + 1 => searchLoopSkip inputs decode ok fuel (ctr + 1) k') = _
    cases decode (h (inputs ctr)) with
    | none => exact ih (ctr + 1) k
    | some v =>
      dsimp only
      cases ok v with
      | true => rfl
      | false =>
        cases k with
        | zero => rfl
        | succ k' => exact ih (ctr + 1) k'

/-- Pure form of `Scheme.searchLoop`: the first counter in `[ctr, ctr + fuel)` whose answer decodes. -/
def searchVal {β : Type} (ans : Nat → BitVec 256) (decode : BitVec 256 → Option β) :
    Nat → Nat → Option (Nat × β)
  | 0, _ => none
  | fuel + 1, ctr =>
      match decode (ans ctr) with
      | some v => some (ctr, v)
      | none => searchVal ans decode fuel (ctr + 1)

/-- A decoder followed by an acceptance test. -/
def filterOk {β : Type} (decode : BitVec 256 → Option β) (ok : β → Bool) (a : BitVec 256) :
    Option β :=
  match decode a with
  | some v => if ok v then some v else none
  | none => none

/-- Number of skipped hits (decoded, failing `ok`) among the counters `ctr, …, ctr + n - 1`. -/
def skipHits {β : Type} (ans : Nat → BitVec 256) (decode : BitVec 256 → Option β) (ok : β → Bool) :
    Nat → Nat → Nat
  | _, 0 => 0
  | ctr, n + 1 =>
      (match decode (ans ctr) with
        | some v => if ok v then 0 else 1
        | none => 0) + skipHits ans decode ok (ctr + 1) n

theorem searchVal_some_spec {β : Type} (ans : Nat → BitVec 256) (decode : BitVec 256 → Option β) :
    ∀ fuel ctr p, searchVal ans decode fuel ctr = some p →
      ctr ≤ p.1 ∧ p.1 < ctr + fuel ∧ decode (ans p.1) = some p.2 ∧
        ∀ c, ctr ≤ c → c < p.1 → decode (ans c) = none := by
  intro fuel
  induction fuel with
  | zero => intro ctr p h; simp [searchVal] at h
  | succ fuel ih =>
    intro ctr p h
    simp only [searchVal] at h
    cases hd : decode (ans ctr) with
    | some v =>
      rw [hd] at h
      obtain rfl := (Option.some.inj h).symm
      exact ⟨le_rfl, by omega, hd, fun c h1 h2 => absurd h2 (by omega)⟩
    | none =>
      rw [hd] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (ctr + 1) p h
      refine ⟨by omega, by omega, h3, fun c hc1 hc2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hc1 with rfl | hlt
      · exact hd
      · exact h4 c (by omega) hc2

theorem searchVal_none_spec {β : Type} (ans : Nat → BitVec 256) (decode : BitVec 256 → Option β) :
    ∀ fuel ctr, searchVal ans decode fuel ctr = none ↔
      ∀ c, ctr ≤ c → c < ctr + fuel → decode (ans c) = none := by
  intro fuel
  induction fuel with
  | zero => intro ctr; simp only [searchVal, true_iff]; intro c h1 h2; omega
  | succ fuel ih =>
    intro ctr
    simp only [searchVal]
    cases hd : decode (ans ctr) with
    | some v =>
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨ctr, le_rfl, by omega, by rw [hd]; simp⟩
    | none =>
      dsimp only
      rw [ih (ctr + 1)]
      constructor
      · intro h c hc1 hc2
        rcases Nat.eq_or_lt_of_le hc1 with rfl | hlt
        · exact hd
        · exact h c (by omega) (by omega)
      · intro h c hc1 hc2; exact h c (by omega) (by omega)

theorem filterOk_some_iff {β : Type} (decode : BitVec 256 → Option β) (ok : β → Bool)
    (a : BitVec 256) (v : β) : filterOk decode ok a = some v ↔ decode a = some v ∧ ok v = true := by
  unfold filterOk
  cases h : decode a with
  | none => simp
  | some v' =>
    by_cases hok : ok v' = true
    · simp only [hok, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hok⟩
      · rintro ⟨rfl, _⟩; rfl
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff]
      rintro ⟨rfl, h2⟩; exact hok h2

theorem filterOk_eq_none_iff {β : Type} (decode : BitVec 256 → Option β) (ok : β → Bool)
    (a : BitVec 256) : filterOk decode ok a = none ↔ ∀ v, decode a = some v → ok v = false := by
  unfold filterOk
  cases h : decode a with
  | none => simp
  | some v' =>
    by_cases hok : ok v' = true
    · simp only [hok, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff, not_forall]
      exact ⟨v', rfl, by simp [hok]⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, true_iff]
      rintro v rfl; simpa using hok

/-- **Bridge (B)**: the capped search equals the uncapped first hit of the filtered decoder,
rejected when more than `k` skipped hits precede the found counter. -/
theorem searchSkipVal_eq {β : Type} (ans : Nat → BitVec 256) (decode : BitVec 256 → Option β)
    (ok : β → Bool) : ∀ fuel ctr k,
    searchSkipVal ans decode ok fuel ctr k =
      match searchVal ans (filterOk decode ok) fuel ctr with
      | some p => if skipHits ans decode ok ctr (p.1 - ctr) ≤ k then some p else none
      | none => none := by
  intro fuel
  induction fuel with
  | zero => intro ctr k; rfl
  | succ fuel ih =>
    intro ctr k
    simp only [searchSkipVal, searchVal]
    -- the counter `ctr` contributes `skipHit` to the skipped-hit count
    have hstep : ∀ p : Nat × β, ctr + 1 ≤ p.1 →
        skipHits ans decode ok ctr (p.1 - ctr) =
          (match decode (ans ctr) with
            | some v => if ok v then 0 else 1
            | none => 0) + skipHits ans decode ok (ctr + 1) (p.1 - (ctr + 1)) := by
      intro p hp
      rw [show p.1 - ctr = (p.1 - (ctr + 1)) + 1 by omega, skipHits]
    cases hd : decode (ans ctr) with
    | none =>
      have hf : filterOk decode ok (ans ctr) = none := by simp [filterOk, hd]
      rw [hf]; dsimp only
      rw [ih (ctr + 1) k]
      cases hs : searchVal ans (filterOk decode ok) fuel (ctr + 1) with
      | none => rfl
      | some p =>
        dsimp only
        have hp := (searchVal_some_spec ans _ fuel (ctr + 1) p hs).1
        rw [hstep p hp, hd, Nat.zero_add]
    | some v =>
      dsimp only
      cases hok : ok v with
      | true =>
        have hf : filterOk decode ok (ans ctr) = some v := by simp [filterOk, hd, hok]
        rw [hf]; dsimp only
        simp [skipHits]
      | false =>
        have hf : filterOk decode ok (ans ctr) = none := by simp [filterOk, hd, hok]
        rw [hf]; dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases k with
        | zero =>
          dsimp only
          cases hs : searchVal ans (filterOk decode ok) fuel (ctr + 1) with
          | none => rfl
          | some p =>
            dsimp only
            have hp := (searchVal_some_spec ans _ fuel (ctr + 1) p hs).1
            rw [hstep p hp, hd]
            simp [hok]
        | succ k' =>
          dsimp only
          rw [ih (ctr + 1) k']
          cases hs : searchVal ans (filterOk decode ok) fuel (ctr + 1) with
          | none => rfl
          | some p =>
            dsimp only
            have hp := (searchVal_some_spec ans _ fuel (ctr + 1) p hs).1
            rw [hstep p hp, hd]
            simp only [hok, Bool.false_eq_true, ↓reduceIte]
            by_cases hle : skipHits ans decode ok (ctr + 1) (p.1 - (ctr + 1)) ≤ k'
            · rw [if_pos hle, if_pos (by omega)]
            · rw [if_neg hle, if_neg (by omega)]

theorem searchSkipVal_some_spec {β : Type} (ans : Nat → BitVec 256) (decode : BitVec 256 → Option β)
    (ok : β → Bool) (fuel ctr k : Nat) (p : Nat × β)
    (h : searchSkipVal ans decode ok fuel ctr k = some p) :
    searchVal ans (filterOk decode ok) fuel ctr = some p ∧
      skipHits ans decode ok ctr (p.1 - ctr) ≤ k ∧
      ctr ≤ p.1 ∧ p.1 < ctr + fuel ∧ decode (ans p.1) = some p.2 ∧ ok p.2 = true := by
  rw [searchSkipVal_eq] at h
  cases hs : searchVal ans (filterOk decode ok) fuel ctr with
  | none => rw [hs] at h; cases h
  | some q =>
    rw [hs] at h; dsimp only at h
    split_ifs at h with hle
    obtain rfl := Option.some.inj h
    obtain ⟨h1, h2, h3, _⟩ := searchVal_some_spec ans _ fuel ctr q hs
    obtain ⟨h4, h5⟩ := (filterOk_some_iff decode ok _ _).mp h3
    exact ⟨rfl, hle, h1, h2, h4, h5⟩

/-! ### 3. The signer decoder (carry `c`) -/

/-- Signer decoder at target carry `c`: the filed target decoder followed by `skipOK`. -/
def decodeHWotsTargetS (l c : Nat) (ans : BitVec 256) : Option WotsDigits :=
  filterOk (decodeHWotsTarget l c) (skipOK l) ans

theorem decodeHWotsTargetS_some_iff (l c : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeHWotsTargetS l c ans = some v ↔
      decodeHWotsTarget l c ans = some v ∧ skipOK l v = true := by
  unfold decodeHWotsTargetS; exact filterOk_some_iff _ _ _ _

theorem decodeHWotsTarget_of_S {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsTargetS l c ans = some v) : decodeHWotsTarget l c ans = some v :=
  ((decodeHWotsTargetS_some_iff l c ans v).mp h).1

theorem decodeHWotsTargetS_skipOK {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsTargetS l c ans = some v) : skipOK l v = true :=
  ((decodeHWotsTargetS_some_iff l c ans v).mp h).2

theorem decodeHWotsTargetS_seedDigits_le {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsTargetS l c ans = some v) : seedDigits l v ≤ 3 :=
  (skipOK_iff l v).mp (decodeHWotsTargetS_skipOK h)

/-- Verifier-to-signer bridge on a skip-valid codeword (e.g. the signed one). -/
theorem decodeHWotsTargetS_iff_of_skipOK {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (hok : skipOK l v = true) :
    decodeHWotsTargetS l c ans = some v ↔ decodeHWotsTarget l c ans = some v := by
  rw [decodeHWotsTargetS_some_iff]; exact ⟨fun h => h.1, fun h => ⟨h, hok⟩⟩

theorem decodeHWotsTargetS_isSome_le {l c : Nat} {ans : BitVec 256}
    (h : (decodeHWotsTargetS l c ans).isSome = true) : (decodeHWotsTarget l c ans).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [decodeHWotsTarget_of_S hv]; rfl

/-- Carry-shift link for the signer decoder (signer twin of `carryShift_decodeHWotsTarget`). -/
theorem decodeHWotsTargetS_carryShift {l c : Nat} (hc : c < htCarryT l) (y : BitVec 256) :
    decodeHWotsTargetS l c (carryShift l c y) = decodeHWotsTargetS l 0 y := by
  unfold decodeHWotsTargetS filterOk; rw [carryShift_decodeHWotsTarget hc y]

theorem decodeHWotsTargetS_eq_symm {l c : Nat} (hc : c < htCarryT l) (y : BitVec 256) :
    decodeHWotsTargetS l c y = decodeHWotsTargetS l 0 ((carryShift l c).symm y) := by
  rw [← decodeHWotsTargetS_carryShift hc ((carryShift l c).symm y), Equiv.apply_symm_apply]

/-! ### 4. Count certificate -/

/-- Signer-valid codewords: verifier-valid and skip-valid. -/
def wotsValidS (l : Nat) (v : WotsDigits) : Prop := wotsValidX l v ∧ skipOK l v = true

instance (l : Nat) : DecidablePred (wotsValidS l) := fun v => by unfold wotsValidS; infer_instance

/-! ### 5. Row DP (private copy of the `WotsCode` sliding-window evaluator) -/

private def convWinGo : Nat → Nat → List Nat → List Nat → Nat → List Nat → List Nat
  | 0, _, _, _, _, acc => acc.reverse
  | rem + 1, pref, front, back, lag, acc =>
    let x := front.headD 0
    let front' := front.tail
    let p1 := pref + x
    if lag > 0 then
      convWinGo rem p1 front' back (lag - 1) (p1 :: acc)
    else
      let y := back.headD 0
      let p2 := p1 - y
      convWinGo rem p2 front' back.tail 0 (p2 :: acc)

private def convWin (w maxS : Nat) (cur : List Nat) : List Nat :=
  convWinGo (maxS + 1) 0 cur cur w []

private def convSpec (w : Nat) (f : Nat → Nat) (s : Nat) : Nat :=
  ∑ d ∈ Finset.range w, if d ≤ s then f (s - d) else 0

private theorem convSpec_zero (w : Nat) (f : Nat → Nat) :
    convSpec w f 0 = if w = 0 then 0 else f 0 := by
  cases w with
  | zero => simp [convSpec]
  | succ w =>
    unfold convSpec
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have h0 : ∑ k ∈ Finset.range w, (if k + 1 ≤ 0 then f (0 - (k + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _; simp
    rw [h0, Nat.zero_add]; rfl

private theorem convSpec_succ (w : Nat) (f : Nat → Nat) (s : Nat) :
    convSpec w f (s + 1) =
      if w = 0 then 0
      else convSpec w f s + f (s + 1) - (if w ≤ s + 1 then f (s + 1 - w) else 0) := by
  cases w with
  | zero => simp [convSpec]
  | succ w =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, convSpec]
    have hbal :
        (∑ d ∈ Finset.range (w + 1), if d ≤ s + 1 then f (s + 1 - d) else 0) +
          (if w + 1 ≤ s + 1 then f (s + 1 - (w + 1)) else 0) =
        (∑ d ∈ Finset.range (w + 1), if d ≤ s then f (s - d) else 0) + f (s + 1) := by
      rw [← Finset.sum_range_succ (fun d => if d ≤ s + 1 then f (s + 1 - d) else 0) (w + 1)]
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl; intro d _
      by_cases hd : d ≤ s
      · simp [hd, show d + 1 ≤ s + 1 by omega, show s + 1 - (d + 1) = s - d by omega]
      · simp [hd, show ¬ (d + 1 ≤ s + 1) by omega]
    omega

private theorem getD_drop (l : List Nat) (k i : Nat) :
    (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem headD_drop (l : List Nat) (k : Nat) :
    (l.drop k).headD 0 = l.getD k 0 := by
  have h := getD_drop l k 0; rw [Nat.add_zero] at h; rw [← h]; cases l.drop k <;> rfl

private theorem tail_drop (l : List Nat) (k : Nat) :
    (l.drop k).tail = l.drop (k + 1) := by rw [List.tail_drop]

private theorem convWinGo_spec (w : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s, cur.getD s 0 = f s) :
    ∀ (rem k : Nat) (acc : List Nat),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = convSpec w f i) →
      ∀ (pref : Nat),
      (if k = 0 then pref = 0 else pref = convSpec w f (k - 1)) →
      let res := convWinGo rem pref (cur.drop k) (cur.drop (k - w)) (w - k) acc
      res.length = k + rem ∧ ∀ i < k + rem, res.getD i 0 = convSpec w f i := by
  intro rem
  induction rem with
  | zero =>
    intro k acc hlen hacc pref _
    simp only [convWinGo, List.length_reverse, Nat.add_zero]
    exact ⟨hlen, hacc⟩
  | succ rem ih =>
    intro k acc hlen hacc pref hpref
    simp only [convWinGo, headD_drop, tail_drop, hcur]
    have hstep_val :
        (if w - k > 0 then pref + f k else pref + f k - f (k - w)) = convSpec w f k := by
      cases k with
      | zero =>
        simp only [↓reduceIte] at hpref
        have hpos : w - 0 > 0 := by omega
        simp only [hpos, ↓reduceIte, hpref, Nat.zero_add, convSpec_zero, show w ≠ 0 by omega]
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hpref
        rw [hpref, convSpec_succ w f k']
        simp only [show w ≠ 0 by omega, ↓reduceIte]
        by_cases hlt : k' + 1 < w
        · simp [show w - (k' + 1) > 0 by omega, show ¬ (w ≤ k' + 1) by omega]
        · simp [show w ≤ k' + 1 by omega]
    have hacc' : ∀ (v : Nat), v = convSpec w f k →
        ∀ i < k + 1, (v :: acc).reverse.getD i 0 = convSpec w f i := by
      intro v hv i hi
      rw [List.reverse_cons]
      by_cases hlt : i < k
      · have hlenr : acc.reverse.length = k := by simp [hlen]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < acc.reverse.length)]
        simpa [List.getD_eq_getElem?_getD] using hacc i hlt
      · have heq : i = k := by omega
        have hlenr : acc.reverse.length = k := by simp [hlen]
        subst heq; simp [List.getD_eq_getElem?_getD, hlenr, hv]
    by_cases hlag : w - k > 0
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w) = cur.drop (k + 1 - w) := by
        rw [show k - w = 0 by omega, show k + 1 - w = 0 by omega]
      have hlag' : w - k - 1 = w - (k + 1) := by omega
      rw [hback, hlag']
      have hres := ih (k + 1) ((pref + f k) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k) (by simp [hstep_val])
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w + 1) = cur.drop (k + 1 - w) := by
        rw [show k - w + 1 = k + 1 - w by omega]
      have hres := ih (k + 1) ((pref + f k - f (k - w)) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k - f (k - w)) (by simp [hstep_val])
      rw [show w - (k + 1) = 0 by omega] at hres
      rw [hback]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private theorem convWin_spec (w maxS : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s ≤ maxS, cur.getD s 0 = f s) (hcur0 : ∀ s > maxS, cur.getD s 0 = 0) :
    (convWin w maxS cur).length = maxS + 1 ∧
      ∀ s ≤ maxS, (convWin w maxS cur).getD s 0 = convSpec w f s := by
  let g : Nat → Nat := fun s => if s ≤ maxS then f s else 0
  have hg : ∀ s, cur.getD s 0 = g s := by
    intro s; by_cases hs : s ≤ maxS
    · simp only [g, hs, ↓reduceIte]; exact hcur s hs
    · simp only [g, hs, ↓reduceIte]; exact hcur0 s (by omega)
  have hgo := convWinGo_spec w hw cur g hg (maxS + 1) 0 [] rfl (by intro i hi; cases hi) 0 rfl
  simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_sub, List.drop_zero] at hgo
  refine ⟨hgo.1, fun s hs => ?_⟩
  rw [convWin, hgo.2 s (by omega)]
  apply Finset.sum_congr rfl; intro d _
  by_cases hd : d ≤ s
  · simp [hd, g, show s - d ≤ maxS by omega]
  · simp [hd]

private def dpRowStep (w b V : Nat) (r : List Nat × List Nat × List Nat) :
    List Nat × List Nat × List Nat :=
  (List.zipWith (· - ·) (convWin w V r.1) (List.replicate b 0 ++ r.1),
   List.zipWith (· + ·) (List.zipWith (· - ·) (convWin w V r.2.1) (List.replicate b 0 ++ r.2.1))
     (List.replicate b 0 ++ r.1),
   List.zipWith (· + ·) (List.zipWith (· - ·) (convWin w V r.2.2) (List.replicate b 0 ++ r.2.2))
     (List.replicate b 0 ++ r.2.1))

private def dpRows (w b V : Nat) : Nat → List Nat × List Nat × List Nat
  | 0 => (1 :: List.replicate V 0, List.replicate (V + 1) 0, List.replicate (V + 1) 0)
  | k + 1 => dpRowStep w b V (dpRows w b V k)

private theorem getD_zipWith' (f : Nat → Nat → Nat) (l1 l2 : List Nat) (s : Nat)
    (h1 : s < l1.length) (h2 : s < l2.length) :
    (List.zipWith f l1 l2).getD s 0 = f (l1.getD s 0) (l2.getD s 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2]

private theorem getD_shift (b : Nat) (r : List Nat) (s : Nat) :
    (List.replicate b 0 ++ r).getD s 0 = if b ≤ s then r.getD (s - b) 0 else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp [List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    simp [show s < b by omega]

private theorem dpCnt_succ_split (w b : Nat) (hb : b < w) (k c s : Nat) :
    dpCnt w b (k + 1) c s + (if b ≤ s then dpCnt w b k c (s - b) else 0) =
      convSpec w (dpCnt w b k c) s +
        (if b ≤ s then (if c = 0 then 0 else dpCnt w b k (c - 1) (s - b)) else 0) := by
  have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
  simp only [dpCnt, convSpec]
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : (∑ d ∈ (Finset.range w).erase b,
      if d ≤ s then (if d = b then (if c = 0 then 0 else dpCnt w b k (c - 1) (s - d))
        else dpCnt w b k c (s - d)) else 0) =
      ∑ d ∈ (Finset.range w).erase b, if d ≤ s then dpCnt w b k c (s - d) else 0 := by
    apply Finset.sum_congr rfl; intro d hd
    rw [if_neg (Finset.ne_of_mem_erase hd)]
  rw [hrest]
  by_cases hbs : b ≤ s
  · simp only [hbs, ↓reduceIte]; omega
  · simp only [hbs, ↓reduceIte]

private theorem convSpec_ge (w : Nat) (g : Nat → Nat) (s b : Nat) (hb : b < w) (hbs : b ≤ s) :
    g (s - b) ≤ convSpec w g s := by
  unfold convSpec
  have := Finset.single_le_sum (f := fun d => if d ≤ s then g (s - d) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hb)
  simpa [hbs] using this

private theorem dpRows_spec (w b V : Nat) (hw : 0 < w) (hb : b < w) : ∀ k,
    (dpRows w b V k).1.length = V + 1 ∧
    (dpRows w b V k).2.1.length = V + 1 ∧
    (dpRows w b V k).2.2.length = V + 1 ∧
      ∀ s ≤ V, (dpRows w b V k).1.getD s 0 = dpCnt w b k 0 s ∧
        (dpRows w b V k).2.1.getD s 0 = dpCnt w b k 1 s ∧
        (dpRows w b V k).2.2.getD s 0 = dpCnt w b k 2 s := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [dpRows], by simp [dpRows], by simp [dpRows], fun s hs => ?_⟩
    cases s with
    | zero => simp [dpRows, dpCnt]
    | succ s' =>
      simp [dpRows, dpCnt, List.getD_eq_getElem?_getD, show s' + 1 < V + 1 by omega]
  | succ k ih =>
    obtain ⟨hl0, hl1, hl2, hget⟩ := ih
    set r := dpRows w b V k
    have hc0 := convWin_spec w V hw r.1 (dpCnt w b k 0) (fun s hs => (hget s hs).1)
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hc1 := convWin_spec w V hw r.2.1 (dpCnt w b k 1) (fun s hs => (hget s hs).2.1)
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hc2 := convWin_spec w V hw r.2.2 (dpCnt w b k 2) (fun s hs => (hget s hs).2.2)
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hsh0 : (List.replicate b 0 ++ r.1).length = b + (V + 1) := by simp [hl0]
    have hsh1 : (List.replicate b 0 ++ r.2.1).length = b + (V + 1) := by simp [hl1]
    have hsh2 : (List.replicate b 0 ++ r.2.2).length = b + (V + 1) := by simp [hl2]
    show (dpRowStep w b V r).1.length = V + 1 ∧
      (dpRowStep w b V r).2.1.length = V + 1 ∧
      (dpRowStep w b V r).2.2.length = V + 1 ∧
      ∀ s ≤ V, (dpRowStep w b V r).1.getD s 0 = dpCnt w b (k + 1) 0 s ∧
        (dpRowStep w b V r).2.1.getD s 0 = dpCnt w b (k + 1) 1 s ∧
        (dpRowStep w b V r).2.2.getD s 0 = dpCnt w b (k + 1) 2 s
    simp only [dpRowStep]
    refine ⟨by rw [List.length_zipWith, hc0.1, hsh0]; omega,
      by rw [List.length_zipWith, List.length_zipWith, hc1.1, hsh1, hsh0]; omega,
      by rw [List.length_zipWith, List.length_zipWith, hc2.1, hsh2, hsh1]; omega,
      fun s hs => ⟨?_, ?_, ?_⟩⟩
    · rw [getD_zipWith' _ _ _ _ (by rw [hc0.1]; omega) (by rw [hsh0]; omega), hc0.2 s hs, getD_shift]
      have hsp := dpCnt_succ_split w b hb k 0 s
      have hsh : (if b ≤ s then r.1.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 0 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).1
        · rfl
      rw [hsh]; simp only [↓reduceIte, ite_self, Nat.add_zero] at hsp; omega
    · rw [getD_zipWith' _ _ _ _ (by rw [List.length_zipWith, hc1.1, hsh1]; omega) (by rw [hsh0]; omega),
        getD_zipWith' _ _ _ _ (by rw [hc1.1]; omega) (by rw [hsh1]; omega), hc1.2 s hs,
        getD_shift, getD_shift]
      have hsp := dpCnt_succ_split w b hb k 1 s
      have hsh1' : (if b ≤ s then r.2.1.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 1 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).2.1
        · rfl
      have hsh0' : (if b ≤ s then r.1.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 0 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).1
        · rfl
      rw [hsh1', hsh0']
      by_cases hbs : b ≤ s
      · have hge := convSpec_ge w (dpCnt w b k 1) s b hb hbs
        simp only [hbs, ↓reduceIte, one_ne_zero, Nat.sub_self] at hsp ⊢; omega
      · simp only [hbs, ↓reduceIte] at hsp ⊢; omega
    · rw [getD_zipWith' _ _ _ _ (by rw [List.length_zipWith, hc2.1, hsh2]; omega) (by rw [hsh1]; omega),
        getD_zipWith' _ _ _ _ (by rw [hc2.1]; omega) (by rw [hsh2]; omega), hc2.2 s hs,
        getD_shift, getD_shift]
      have hsp := dpCnt_succ_split w b hb k 2 s
      have hsh2' : (if b ≤ s then r.2.2.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 2 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).2.2
        · rfl
      have hsh1' : (if b ≤ s then r.2.1.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 1 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).2.1
        · rfl
      rw [hsh2', hsh1']
      by_cases hbs : b ≤ s
      · have hge := convSpec_ge w (dpCnt w b k 2) s b hb hbs
        simp only [hbs, ↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) - 1 = 1 by decide] at hsp ⊢; omega
      · simp only [hbs, ↓reduceIte] at hsp ⊢; omega


/-! ### 6. Two special digits: tuple count and top-digit identity -/

/-- Tuples in `[0, w)^k` with sum `s`, exactly `c1` digits `b1` and exactly `c2` digits `b2`. -/
def TupP (w b1 b2 : Nat) {k : Nat} (c1 c2 s : Nat) (u : Fin k → Fin 128) : Prop :=
  (∀ i : Fin k, (u i).val < w) ∧ (∑ i : Fin k, (u i).val) = s ∧
  (∑ i : Fin k, if (u i).val = b1 then 1 else 0) = c1 ∧
  (∑ i : Fin k, if (u i).val = b2 then 1 else 0) = c2

instance (w b1 b2 k c1 c2 s : Nat) : DecidablePred (@TupP w b1 b2 k c1 c2 s) :=
  fun u => by unfold TupP; infer_instance

/-- `dpCnt2 w b1 b2 k c1 c2 s` counts `TupP w b1 b2 c1 c2 s` on `Fin k → Fin 128` (`b1 ≠ b2`). -/
def dpCnt2 (w b1 b2 : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, c1, c2, s => if c1 = 0 ∧ c2 = 0 ∧ s = 0 then 1 else 0
  | k + 1, c1, c2, s =>
    ∑ d ∈ Finset.range w,
      if d ≤ s then
        if d = b2 then (if c2 = 0 then 0 else dpCnt2 w b1 b2 k c1 (c2 - 1) (s - d))
        else if d = b1 then (if c1 = 0 then 0 else dpCnt2 w b1 b2 k (c1 - 1) c2 (s - d))
        else dpCnt2 w b1 b2 k c1 c2 (s - d)
      else 0

private theorem tupP_cons_iff (w b1 b2 : Nat) {k : Nat} (c1 c2 s : Nat) (d : Fin 128)
    (v : Fin k → Fin 128) :
    TupP w b1 b2 c1 c2 s (Fin.cons d v : Fin (k + 1) → Fin 128) ↔
      d.val < w ∧ d.val ≤ s ∧ (if d.val = b1 then 1 else 0) ≤ c1 ∧
        (if d.val = b2 then 1 else 0) ≤ c2 ∧
        TupP w b1 b2 (c1 - (if d.val = b1 then 1 else 0)) (c2 - (if d.val = b2 then 1 else 0))
          (s - d.val) v := by
  unfold TupP
  simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨⟨hd, hv⟩, hs, h1, h2⟩
    refine ⟨hd, by omega, by omega, by omega, hv, by omega, by omega, by omega⟩
  · rintro ⟨hd, hds, h1, h2, hv, hs, hc1, hc2⟩
    exact ⟨⟨hd, hv⟩, by omega, by omega, by omega⟩

private theorem card_fiber2 (w b1 b2 : Nat) (k c1 c2 s d : Nat) (hd64 : d < 128) :
    (Finset.filter (fun u : Fin (k + 1) → Fin 128 => (u 0).val = d)
      (Finset.univ.filter (fun u : Fin (k + 1) → Fin 128 => TupP w b1 b2 c1 c2 s u))).card =
    if d < w ∧ d ≤ s ∧ (if d = b1 then 1 else 0) ≤ c1 ∧ (if d = b2 then 1 else 0) ≤ c2 then
      (Finset.univ.filter (fun v : Fin k → Fin 128 =>
        TupP w b1 b2 (c1 - (if d = b1 then 1 else 0)) (c2 - (if d = b2 then 1 else 0)) (s - d) v)).card
    else 0 := by
  rw [Finset.filter_filter]
  have hsplit : ∀ u : Fin (k + 1) → Fin 128, u = Fin.cons (u 0) (Fin.tail u) := fun u =>
    (Fin.cons_self_tail u).symm
  by_cases hcond : d < w ∧ d ≤ s ∧ (if d = b1 then 1 else 0) ≤ c1 ∧ (if d = b2 then 1 else 0) ≤ c2
  · rw [if_pos hcond]
    apply Finset.card_bij (fun (u : Fin (k + 1) → Fin 128) _ => Fin.tail u)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨hP, hu0⟩ := hu
      rw [hsplit u] at hP
      have := (tupP_cons_iff w b1 b2 c1 c2 s (u 0) (Fin.tail u)).mp hP
      rw [hu0] at this
      exact this.2.2.2.2
    · intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      rw [hsplit u1, hsplit u2, heq, Fin.ext (hu1.2.trans hu2.2.symm)]
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨Fin.cons ⟨d, hd64⟩ v, ?_, Fin.tail_cons _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
      exact ⟨(tupP_cons_iff w b1 b2 c1 c2 s ⟨d, hd64⟩ v).mpr
        ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, hv⟩, by simp⟩
  · rw [if_neg hcond, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro u - ⟨hP, hu0⟩
    rw [hsplit u] at hP
    have := (tupP_cons_iff w b1 b2 c1 c2 s (u 0) (Fin.tail u)).mp hP
    rw [hu0] at this
    exact hcond ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem card_tuples_exact2 (w b1 b2 : Nat) (hw : w ≤ 128) (hb : b1 ≠ b2) :
    ∀ k c1 c2 s, (Finset.univ.filter (fun u : Fin k → Fin 128 => TupP w b1 b2 c1 c2 s u)).card =
      dpCnt2 w b1 b2 k c1 c2 s := by
  intro k
  induction k with
  | zero =>
    intro c1 c2 s
    simp only [dpCnt2]
    split_ifs with hcs
    · obtain ⟨rfl, rfl, rfl⟩ := hcs
      rw [Finset.filter_true_of_mem (fun u _ => by simp [TupP])]
      simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ ⟨_, h1, h2, h3⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1 h2 h3
      exact hcs ⟨h2.symm, h3.symm, h1.symm⟩
  | succ k ih =>
    intro c1 c2 s
    rw [dpCnt2, Finset.card_eq_sum_card_fiberwise
      (f := fun u : Fin (k + 1) → Fin 128 => (u 0).val) (t := Finset.range w)
      (fun u hu => Finset.mem_range.mpr ((Finset.mem_filter.mp hu).2.1 0))]
    apply Finset.sum_congr rfl
    intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    rw [card_fiber2 w b1 b2 k c1 c2 s d (lt_of_lt_of_le hdw hw)]
    by_cases hds : d ≤ s
    · rw [if_pos hds]
      by_cases hd2 : d = b2
      · have hd1 : ¬ d = b1 := fun h => hb (h ▸ hd2)
        have e1 : (if d = b1 then 1 else 0) = 0 := if_neg hd1
        have e2 : (if d = b2 then 1 else 0) = 1 := if_pos hd2
        rw [e1, e2, if_pos hd2, Nat.sub_zero]
        by_cases hc2 : c2 = 0
        · rw [if_pos hc2, if_neg (by omega)]
        · rw [if_neg hc2, if_pos ⟨hdw, hds, Nat.zero_le _, by omega⟩, ih]
      · have e2 : (if d = b2 then 1 else 0) = 0 := if_neg hd2
        rw [e2, Nat.sub_zero]
        by_cases hd1 : d = b1
        · have e1 : (if d = b1 then 1 else 0) = 1 := if_pos hd1
          rw [e1, if_neg hd2, if_pos hd1]
          by_cases hc1 : c1 = 0
          · rw [if_pos hc1, if_neg (by omega)]
          · rw [if_neg hc1, if_pos ⟨hdw, hds, by omega, Nat.zero_le _⟩, ih]
        · have e1 : (if d = b1 then 1 else 0) = 0 := if_neg hd1
          rw [e1, Nat.sub_zero, if_neg hd2, if_neg hd1,
            if_pos ⟨hdw, hds, Nat.zero_le _, Nat.zero_le _⟩, ih]
    · rw [if_neg hds, if_neg (fun h => hds h.2.1)]

private def topG (n m c1 c2 s : Nat) : Nat :=
  if c2 * (n + 1) ≤ s then dpCnt (n + 1) n m c1 (s - c2 * (n + 1)) else 0

private theorem topG_sum (n m c1 c2 s : Nat) :
    (∑ d ∈ Finset.range (n + 1),
      if d ≤ s then
        (if d = n then (if c1 = 0 then 0 else topG n m (c1 - 1) c2 (s - d)) else topG n m c1 c2 (s - d))
      else 0) = topG n (m + 1) c1 c2 s := by
  unfold topG
  by_cases hcs : c2 * (n + 1) ≤ s
  · rw [if_pos hcs, dpCnt]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ≤ s - c2 * (n + 1)
    · rw [if_pos (by omega), if_pos hd]
      by_cases hdn : d = n
      · rw [if_pos hdn, if_pos hdn]
        by_cases hc1 : c1 = 0
        · rw [if_pos hc1, if_pos hc1]
        · rw [if_neg hc1, if_neg hc1, if_pos (by omega)]
          congr 1; omega
      · rw [if_neg hdn, if_neg hdn, if_pos (by omega)]
        congr 1; omega
    · rw [if_neg hd]
      split_ifs <;> first | rfl | omega
  · rw [if_neg hcs]
    apply Finset.sum_eq_zero
    intro d _
    split_ifs <;> first | rfl | omega

private theorem topG_last (n m c1 j s : Nat) :
    (if n + 1 ≤ s then topG n m c1 j (s - (n + 1)) else 0) = topG n m c1 (j + 1) s := by
  unfold topG
  have hmul : (j + 1) * (n + 1) = j * (n + 1) + (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
  by_cases h1 : n + 1 ≤ s
  · rw [if_pos h1]
    by_cases h2 : j * (n + 1) ≤ s - (n + 1)
    · rw [if_pos h2, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h2, if_neg (by omega)]
  · rw [if_neg h1, if_neg (by omega)]

/-- Top-digit identity: with `b1 = n`, `b2 = n + 1` the top two digits of `[0, n + 2)`, the
`b2`-positions are chosen freely and the other digits form a `[0, n + 1)`-tuple. -/
private theorem dpCnt2_top (n : Nat) : ∀ k c1 c2 s,
    dpCnt2 (n + 2) n (n + 1) k c1 c2 s = k.choose c2 * topG n (k - c2) c1 c2 s := by
  intro k
  induction k with
  | zero =>
    intro c1 c2 s
    rcases Nat.eq_zero_or_pos c2 with rfl | hc2
    · simp [dpCnt2, topG, dpCnt]
    · rw [Nat.choose_eq_zero_of_lt hc2, Nat.zero_mul]
      simp only [dpCnt2]
      rw [if_neg (by omega)]
  | succ k ih =>
    intro c1 c2 s
    rw [dpCnt2, Finset.sum_range_succ]
    have hsum : (∑ d ∈ Finset.range (n + 1),
        if d ≤ s then
          if d = n + 1 then (if c2 = 0 then 0 else dpCnt2 (n + 2) n (n + 1) k c1 (c2 - 1) (s - d))
          else if d = n then (if c1 = 0 then 0 else dpCnt2 (n + 2) n (n + 1) k (c1 - 1) c2 (s - d))
          else dpCnt2 (n + 2) n (n + 1) k c1 c2 (s - d)
        else 0) = k.choose c2 * topG n (k - c2 + 1) c1 c2 s := by
      rw [← topG_sum n (k - c2) c1 c2 s, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdn1 : d ≠ n + 1 := by have := Finset.mem_range.mp hd; omega
      by_cases hds : d ≤ s
      · rw [if_pos hds, if_pos hds, if_neg hdn1]
        by_cases hdn : d = n
        · rw [if_pos hdn, if_pos hdn]
          by_cases hc1 : c1 = 0
          · rw [if_pos hc1, if_pos hc1, Nat.mul_zero]
          · rw [if_neg hc1, if_neg hc1, ih]
        · rw [if_neg hdn, if_neg hdn, ih]
      · rw [if_neg hds, if_neg hds, Nat.mul_zero]
    rw [hsum, if_pos (rfl : n + 1 = n + 1)]
    rcases Nat.eq_zero_or_pos c2 with rfl | hc2
    · simp only [Nat.choose_zero_right, one_mul, ↓reduceIte, ite_self, Nat.add_zero, Nat.sub_zero]
    · obtain ⟨j, rfl⟩ : ∃ j, c2 = j + 1 := ⟨c2 - 1, by omega⟩
      have hlast : (if n + 1 ≤ s then
          (if j + 1 = 0 then 0 else dpCnt2 (n + 2) n (n + 1) k c1 (j + 1 - 1) (s - (n + 1))) else 0) =
          k.choose j * topG n (k - j) c1 (j + 1) s := by
        rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel, ← topG_last n (k - j) c1 j s]
        by_cases h : n + 1 ≤ s
        · rw [if_pos h, if_pos h, ih]
        · rw [if_neg h, if_neg h, Nat.mul_zero]
      rw [hlast, Nat.choose_succ_succ, Nat.add_mul, Nat.add_comm (k.choose j * _),
        show k + 1 - (j + 1) = k - j by omega]
      congr 1
      by_cases hjk : j + 1 ≤ k
      · rw [show k - (j + 1) + 1 = k - j by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul, Nat.zero_mul]

/-! ### 7. Count certificate: reduction to tuples, evaluation, assembly -/

/-- `Fin 22` sum form of the seed count (same shape as `wotsStep1Count`). -/
def wotsSeedSum (l : Nat) (v : WotsDigits) : Nat :=
  ∑ i : Fin 22, if i.val < htL l ∧ (v i).val = htW l - 1 then 1 else 0

private theorem sum_fin22_eq {L : Nat} (hL : L ≤ 22) (F : Fin 22 → Nat)
    (hF : ∀ i : Fin 22, L ≤ i.val → F i = 0) :
    ∑ i : Fin 22, F i = ∑ i : Fin L, F ⟨i.val, by omega⟩ := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < L)
    (Finset.subset_univ _)]
  · exact Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      (fun i _ => rfl)
  · intro i _ hi; exact hF i (by simp at hi; omega)

/-- On codewords with digits `< w`, `seedDigits` is the `Fin 22` seed sum. -/
theorem seedDigits_eq_seedSum (l : Nat) (v : WotsDigits) (hv : ∀ i : Fin 22, (v i).val < htW l) :
    seedDigits l v = wotsSeedSum l v := by
  have hL22 := htL_le_22 l
  unfold seedDigits wotsSeedSum
  rw [Finset.card_filter, sum_fin22_eq hL22 _ (fun i hi => by simp [show ¬ i.val < htL l by omega])]
  apply Finset.sum_congr rfl
  intro c _
  have hc22 : c.val < 22 := by omega
  have hwn : wotsNat v c.val = (v ⟨c.val, hc22⟩).val := by simp [wotsNat, hc22]
  have hlt := hv ⟨c.val, hc22⟩
  rw [hwn]
  by_cases h : (v ⟨c.val, hc22⟩).val = htW l - 1
  · rw [if_pos (by omega), if_pos ⟨c.isLt, h⟩]
  · rw [if_neg (by omega), if_neg (fun hh => h hh.2)]

private theorem card_wots_piece (l c1 c2 : Nat) :
    (Finset.univ.filter fun v : WotsDigits =>
        wotsValid l v ∧ wotsStep1Count l v = c1 ∧ wotsSeedSum l v = c2).card =
      (Finset.univ.filter fun u : Fin (htL l) → Fin 128 =>
        TupP (htW l) (htW l - 2) (htW l - 1) c1 c2 (htV l) u).card := by
  have hL22 := htL_le_22 l
  apply Finset.card_bij (fun (v : WotsDigits) _ => fun i : Fin (htL l) => v ⟨i.val, by omega⟩)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨⟨hbw, hzero, hsum⟩, hc1, hc2⟩ := hv
    refine ⟨fun i => hbw _, ?_, ?_, ?_⟩
    · rw [← hsum]; unfold wotsSum
      rw [sum_fin22_eq hL22 (fun i => (v i).val) (fun i hi => hzero i hi)]
    · rw [← hc1]; unfold wotsStep1Count
      rw [sum_fin22_eq hL22 _ (fun i hi => by simp [show ¬ i.val < htL l by omega])]
      apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    · rw [← hc2]; unfold wotsSeedSum
      rw [sum_fin22_eq hL22 _ (fun i hi => by simp [show ¬ i.val < htL l by omega])]
      apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
  · intro v1 hv1 v2 hv2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    funext i
    by_cases hi : i.val < htL l
    · exact congrFun heq ⟨i.val, hi⟩
    · exact Fin.ext ((hv1.1.2.1 i (by omega)).trans (hv2.1.2.1 i (by omega)).symm)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hlt, hsum, hc1, hc2⟩ := hu
    let v : WotsDigits := fun i => if h : i.val < htL l then u ⟨i.val, h⟩ else ⟨0, by decide⟩
    have hvi : ∀ i : Fin (htL l), v ⟨i.val, by omega⟩ = u i := fun i => by simp [v, i.isLt]
    have hz : ∀ i : Fin 22, htL l ≤ i.val → (v i).val = 0 := by
      intro i hi; simp [v, show ¬ i.val < htL l by omega]
    refine ⟨v, ?_, funext hvi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨fun i => ?_, hz, ?_⟩, ?_, ?_⟩
    · by_cases h : i.val < htL l
      · have := hlt ⟨i.val, h⟩; simpa [v, h] using this
      · rw [hz i (by omega)]; exact htW_pos l
    · unfold wotsSum
      rw [sum_fin22_eq hL22 (fun i => (v i).val) hz, ← hsum]
      apply Finset.sum_congr rfl; intro i _; rw [hvi i]
    · unfold wotsStep1Count
      rw [sum_fin22_eq hL22 _ (fun i hi => by simp [show ¬ i.val < htL l by omega]), ← hc1]
      apply Finset.sum_congr rfl; intro i _; simp only [i.isLt, true_and]; rw [hvi i]
    · unfold wotsSeedSum
      rw [sum_fin22_eq hL22 _ (fun i hi => by simp [show ¬ i.val < htL l by omega]), ← hc2]
      apply Finset.sum_congr rfl; intro i _; simp only [i.isLt, true_and]; rw [hvi i]

private theorem card_validWotsS_eq_sum (l : Nat) :
    (Finset.univ.filter (wotsValidS l)).card =
      ∑ c2 ∈ Finset.range 4, ∑ c1 ∈ Finset.range (htC l + 1),
        (Finset.univ.filter fun v : WotsDigits =>
          wotsValid l v ∧ wotsStep1Count l v = c1 ∧ wotsSeedSum l v = c2).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := wotsSeedSum l) (t := Finset.range 4)]
  · apply Finset.sum_congr rfl
    intro c2 hc2
    rw [Finset.filter_filter, Finset.card_eq_sum_card_fiberwise (f := wotsStep1Count l)
      (t := Finset.range (htC l + 1))]
    · apply Finset.sum_congr rfl
      intro c1 hc1
      rw [Finset.filter_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsValidS, wotsValidX, skipOK_iff,
        and_assoc]
      constructor
      · rintro ⟨hv, _, _, h2, h1⟩; exact ⟨hv, h1, h2⟩
      · rintro ⟨hv, h1, h2⟩
        have hc1' := Finset.mem_range.mp hc1
        refine ⟨hv, by omega, ?_, h2, h1⟩
        rw [seedDigits_eq_seedSum l v hv.1, h2]; have := Finset.mem_range.mp hc2; omega
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      exact Finset.mem_range.mpr (by have := hv'.1.1.2; omega)
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have h := (skipOK_iff l v).mp hv'.2
    rw [seedDigits_eq_seedSum l v hv'.1.1.1] at h
    exact Finset.mem_range.mpr (by omega)

/-- List-based evaluator of `∑_{c2 < 4} ∑_{c1 ≤ maxC} dpCnt2 (n+2) n (n+1) L c1 c2 V` via the top-digit
identity and the row DP (`maxC ∈ {1, 2}`). -/
def skipEvalN (n L V maxC : Nat) : Nat :=
  ((List.range 4).map fun c2 =>
    L.choose c2 * (if c2 * (n + 1) ≤ V then
      let row := dpRows (n + 1) n V (L - c2)
      let rem := V - c2 * (n + 1)
      row.1.getD rem 0 + row.2.1.getD rem 0 +
        (if maxC = 2 then row.2.2.getD rem 0 else 0)
    else 0)).sum

private theorem skipEval_term (n L V maxC c2 : Nat) (hmax : maxC = 1 ∨ maxC = 2) :
    L.choose c2 * (if c2 * (n + 1) ≤ V then
      let row := dpRows (n + 1) n V (L - c2)
      let rem := V - c2 * (n + 1)
      row.1.getD rem 0 + row.2.1.getD rem 0 +
        (if maxC = 2 then row.2.2.getD rem 0 else 0)
    else 0) =
    ∑ c1 ∈ Finset.range (maxC + 1), dpCnt2 (n + 2) n (n + 1) L c1 c2 V := by
  have hrows := (dpRows_spec (n + 1) n V (by omega) (by omega) (L - c2)).2.2.2
  rcases hmax with rfl | rfl
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, dpCnt2_top, topG,
      show (1 : Nat) ≠ 2 by decide, ↓reduceIte, Nat.add_zero]
    by_cases h : c2 * (n + 1) ≤ V
    · rw [if_pos h, if_pos h, if_pos h,
        (hrows _ (Nat.sub_le _ _)).1, (hrows _ (Nat.sub_le _ _)).2.1, Nat.mul_add]
    · rw [if_neg h, if_neg h, if_neg h]; simp
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, dpCnt2_top, topG,
      ↓reduceIte]
    by_cases h : c2 * (n + 1) ≤ V
    · rw [if_pos h, if_pos h, if_pos h, if_pos h,
        (hrows _ (Nat.sub_le _ _)).1, (hrows _ (Nat.sub_le _ _)).2.1,
        (hrows _ (Nat.sub_le _ _)).2.2, Nat.mul_add, Nat.mul_add]
    · rw [if_neg h, if_neg h, if_neg h, if_neg h]; simp

private theorem skipEvalN_spec (n L V maxC : Nat) (hmax : maxC = 1 ∨ maxC = 2) :
    skipEvalN n L V maxC = ∑ c2 ∈ Finset.range 4, ∑ c1 ∈ Finset.range (maxC + 1),
      dpCnt2 (n + 2) n (n + 1) L c1 c2 V := by
  unfold skipEvalN
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, skipEval_term _ _ _ _ _ hmax]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_assoc]

/-- Exact number of signer-valid codewords on layer `l` (`wotsValidS l`), as the row DP of the
current `Params` row. Literal values: `nSkip_eq_0`, `nSkip_eq_1`, `nSkip_eq_3` (`= N_SKIP_0`) and
`nSkip_eq_2` (`= N_SKIP_2`). -/
def N_SKIP (l : Nat) : Nat := skipEvalN (htW l - 2) (htL l) (htV l) (htC l)

/-- Signer-valid codewords on layers `0, 1, 3` (`L = 22, w = 43, V = 398, C = 2`). -/
abbrev N_SKIP_0 : Nat := 3246150445731602132171310077828173

/-- Signer-valid codewords on layer `2` (`L = 20, w = 66, V = 516, C = 1`). -/
abbrev N_SKIP_2 : Nat := 3366787555504774573884365808515330

theorem nSkip_eq_0 : N_SKIP 0 = N_SKIP_0 := by decide +kernel
theorem nSkip_eq_1 : N_SKIP 1 = N_SKIP_0 := by decide +kernel
theorem nSkip_eq_3 : N_SKIP 3 = N_SKIP_0 := by decide +kernel
theorem nSkip_eq_2 : N_SKIP 2 = N_SKIP_2 := by decide +kernel

theorem nSkip_pos (l : Nat) : 0 < N_SKIP l := by
  rcases l with _ | _ | _ | _ | k
  · rw [nSkip_eq_0]; decide
  · rw [nSkip_eq_1]; decide
  · rw [nSkip_eq_2]; decide
  · rw [nSkip_eq_3]; decide
  · show 0 < skipEvalN 41 22 398 2
    decide +kernel

/-- **Count certificate**: the signer-valid codewords number exactly `N_SKIP l`. -/
theorem card_validWotsS (l : Nat) :
    (Finset.univ.filter (wotsValidS l)).card = N_SKIP l := by
  rw [card_validWotsS_eq_sum]
  simp_rw [card_wots_piece, card_tuples_exact2 (htW l) (htW l - 2) (htW l - 1) (htW_le_128 l)
    (by have := htW_ge_2 l; omega)]
  obtain ⟨n, hn⟩ : ∃ n, htW l = n + 2 := ⟨htW l - 2, by have := htW_ge_2 l; omega⟩
  unfold N_SKIP
  rw [hn, show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega,
    skipEvalN_spec _ _ _ _ (htC_eq_one_or_two l)]

theorem nSkip_le_nHtx (l : Nat) : N_SKIP l ≤ N_HTX l := by
  rw [← card_validWotsS l, ← card_validWotsX l]
  refine Finset.card_le_card fun v hv => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.1

/-- Accepted signer answers at any target carry: `K_HIT_144 * N_SKIP l * 2^112` of the `2^256`. -/
theorem card_decodeHWotsTargetS_some (l c : Nat) (hc : c < htCarryT l) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsTargetS l c a).isSome)).card =
      K_HIT_144 * N_SKIP l * 2 ^ 112 := by
  classical
  have hval : ∀ x : {a : BitVec 256 // (decodeHWotsTarget l c a).isSome = true},
      ((decodeHWotsTargetEquiv l c hc) x).1.val = hWotsX144 x.1 % N_HTX l := fun x => rfl
  have hdec : ∀ a : BitVec 256, (decodeHWotsTarget l c a).isSome = true →
      decodeHWotsTarget l c a = some (unrankWots l (hWotsX144 a % N_HTX l)) := by
    intro a h
    have hsp := (decodeHWotsTarget_isSome_iff l c a).mp h
    unfold decodeHWotsTarget decodeHWotsCarry
    simp [hsp.1, hsp.2]
  -- accepted signer answers = accepted verifier answers whose unranked codeword passes `skipOK`
  have e1 : {a : BitVec 256 // (decodeHWotsTargetS l c a).isSome = true} ≃
      {x : {a : BitVec 256 // (decodeHWotsTarget l c a).isSome = true} //
        skipOK l (unrankWots l (hWotsX144 x.1 % N_HTX l)) = true} :=
    { toFun := fun a => ⟨⟨a.1, decodeHWotsTargetS_isSome_le a.2⟩, by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp a.2
        have h1 := decodeHWotsTarget_of_S hv
        rw [hdec a.1 (by rw [h1]; rfl)] at h1
        rw [Option.some.inj h1]; exact decodeHWotsTargetS_skipOK hv⟩
      invFun := fun x => ⟨x.1.1, by
        have h := hdec x.1.1 x.1.2
        unfold decodeHWotsTargetS filterOk
        rw [h]; simp [x.2]⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (Subtype.ext rfl) }
  have e2 : {x : {a : BitVec 256 // (decodeHWotsTarget l c a).isSome = true} //
        skipOK l (unrankWots l (hWotsX144 x.1 % N_HTX l)) = true} ≃
      {y : Fin (N_HTX l) × Fin K_HIT_144 × BitVec 112 // skipOK l (unrankWots l y.1.val) = true} :=
    Equiv.subtypeEquiv (decodeHWotsTargetEquiv l c hc) (fun x => by rw [hval x])
  have e3 : {y : Fin (N_HTX l) × Fin K_HIT_144 × BitVec 112 // skipOK l (unrankWots l y.1.val) = true} ≃
      {r : Fin (N_HTX l) // skipOK l (unrankWots l r.val) = true} × (Fin K_HIT_144 × BitVec 112) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun r : Fin (N_HTX l) => skipOK l (unrankWots l r.val) = true)
  have h4 : Fintype.card {r : Fin (N_HTX l) // skipOK l (unrankWots l r.val) = true} = N_SKIP l := by
    rw [Fintype.card_subtype, ← card_validWotsS l]
    apply Finset.card_bij (fun (r : Fin (N_HTX l)) _ => unrankWots l r.val)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨unrankWots_validX r.isLt, hr⟩
    · intro r1 _ r2 _ heq
      exact Fin.ext (unrankWots_inj l r1.isLt r2.isLt heq)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨⟨rankWots l v, rankWots_lt hv.1⟩, ?_, unrankWots_rankWots hv.1⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [unrankWots_rankWots hv.1]; exact hv.2
  rw [← Fintype.card_subtype]
  let iA : Fintype {r : Fin (N_HTX l) // skipOK l (unrankWots l r.val) = true} := inferInstance
  let i2 : Fintype (Fin K_HIT_144) := inferInstance
  let i3 : Fintype (BitVec 112) := inferInstance
  let i23 : Fintype (Fin K_HIT_144 × BitVec 112) := @instFintypeProd _ _ i2 i3
  let iA23 : Fintype ({r : Fin (N_HTX l) // skipOK l (unrankWots l r.val) = true} ×
      (Fin K_HIT_144 × BitVec 112)) := @instFintypeProd _ _ iA i23
  rw [@Fintype.card_congr _ _ _ iA23 (e1.trans (e2.trans e3)), @Fintype.card_prod _ _ iA i23,
    @Fintype.card_prod _ _ i2 i3, h4, Fintype.card_fin, Fintype.card_bitVec]
  ring

end ShrincsGolfCandidate.M167_2832.WotsSkip
