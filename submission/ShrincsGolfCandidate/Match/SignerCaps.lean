import ShrincsGolfCandidate.Match.SignerRand
import ShrincsGolfCandidate.Match.SearchCaps
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.Match.Next60Num

/-!
# The trees of the entry (`SignerCaps.lean`)

`htShape l` and `ftsShape uLog` with the caps and nonce ranges of `SkelParams.lean`; the certificates are those of `Next60Num.lean`.
`fail_ht`, `fail_fts`: failure per tree, with the random oracle.
-/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.Match (Shp errF pT pE pr_nonneg pr_le_one Num.check_sound)
open ShrincsGolfCandidate.Match.Caps
open scoped ENNReal

/-! ### Shapes -/

/-- Everything that a shape must satisfy; nonce nodes have heights from `lo` to `hi`. -/
def okb (lo hi : Nat) : Tr → Nat → Bool
  | .tip r, k => decide (r ≤ 128) && decide (lo ≤ k) && decide (k ≤ hi)
  | .join b n l r, k => decide (0 < k) && decide (lo ≤ k) && decide (b ≤ 120) && decide (0 < n) && decide (0 < l.cap) && decide (l.cap = r.cap) &&
      okb lo hi l (k - 1) && okb lo hi r (k - 1)

theorem okb_sound {lo hi : Nat} : ∀ {t : Tr} {k : Nat}, okb lo hi t k = true → Fits t k ∧ WFt t ∧ Bits t ∧
    ∀ i j i' n, At t k i j i' n → lo ≤ j ∧ n < 128 ∧ (hi < j → n = 0)
  | .tip r, k, e => by
    simp only [okb, Bool.and_eq_true, decide_eq_true_eq] at e
    refine ⟨trivial, trivial, trivial, fun i j i' n g => ?_⟩
    obtain ⟨rfl, rfl, g⟩ := g
    omega
  | .join b n l r, k, e => by
    simp only [okb, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := e
    obtain ⟨l1, l2, l3, l4⟩ := okb_sound e7
    obtain ⟨r1, r2, r3, r4⟩ := okb_sound e8
    refine ⟨⟨e1, l1, r1⟩, ⟨e4, e5, e6, l2, r2⟩, ⟨e3, l3, r3⟩, fun i j i' n g => ?_⟩
    rcases g with ⟨rfl, rfl, rfl⟩ | g | g
    exacts [⟨e2, by norm_num, fun _ => rfl⟩, l4 _ _ _ _ g, r4 _ _ _ _ g]

/-- For H0-LN hypertrees: tips sit exactly where `isLeafTip l k i = true` and `leafAtIdx l k i < htN l`; joins sit where `isLeafTip = false` and `0 < k`. -/
def htTipOk (l : Nat) : Tr → Nat → Nat → Bool
  | .tip _, k, i => isLeafTip l k i && decide (leafAtIdx l k i < htN l) && decide (k = 0 → i < htDeep l) && decide (k = 1 → htDeep l / 2 ≤ i)
  | .join _ _ tl tr, k, i => !isLeafTip l k i && decide (0 < k) && htTipOk l tl (k - 1) (2 * i) && htTipOk l tr (k - 1) (2 * i + 1)

theorem htTipOk_sound {l : Nat} : ∀ {t : Tr} {k i : Nat}, htTipOk l t k i = true →
    (∀ j i' n, At t k i j i' n →
      (isLeafTip l j i' = true → leafAtIdx l j i' < htN l ∧ (j = 0 → i' < htDeep l) ∧ (j = 1 → htDeep l / 2 ≤ i') ∧ (j = 0 ∨ j = 1)) ∧
      (isLeafTip l j i' = false → 0 < j ∧ n = 0))
  | .tip _, k, i, e => by
    simp only [htTipOk, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    intro j i' n g
    obtain ⟨rfl, rfl, _⟩ := g
    have hk : j = 0 ∨ j = 1 := by unfold isLeafTip at e1; simp only [decide_eq_true_eq] at e1; rcases e1 with h | ⟨h, _⟩ <;> omega
    exact ⟨fun _ => ⟨e2, e3, e4, hk⟩, fun h => by rw [e1] at h; cases h⟩
  | .join _ _ tl tr, k, i, e => by
    simp only [htTipOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at e
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    intro j i' n' g
    rcases g with ⟨rfl, rfl, rfl⟩ | g | g
    · exact ⟨fun h => (by rw [e1] at h; cases h), fun _ => ⟨e2, rfl⟩⟩
    · exact htTipOk_sound e3 j i' n' g
    · exact htTipOk_sound e4 j i' n' g

theorem hiMask_lt2 (a b : Node) : hiMaskOf [a, b] < 2 ^ 24 := by
  have ha : nodeHiBit a ≤ 1 := by unfold nodeHiBit; cases a.getLsbD 128 <;> decide
  have hb : nodeHiBit b ≤ 1 := by unfold nodeHiBit; cases b.getLsbD 128 <;> decide
  simp only [hiMaskOf, List.zipIdx, List.foldl]; omega

theorem hiMask_lt3 (a b c : Node) : hiMaskOf [a, b, c] < 2 ^ 24 := by
  have ha : nodeHiBit a ≤ 1 := by unfold nodeHiBit; cases a.getLsbD 128 <;> decide
  have hb : nodeHiBit b ≤ 1 := by unfold nodeHiBit; cases b.getLsbD 128 <;> decide
  have hc : nodeHiBit c ≤ 1 := by unfold nodeHiBit; cases c.getLsbD 128 <;> decide
  simp only [hiMaskOf, List.zipIdx, List.foldl]; omega

theorem wireCircuit_kind_ne {k1 k2 l1 l2 t1 t2 i1 i2 j1 j2 s1 s2 : Nat} {ns1 ns2 : List Node}
    (hk1 : k1 < 16) (hk2 : k2 < 16) (hl1 : l1 < 16) (hl2 : l2 < 16)
    (hi1 : i1 < 4096) (hi2 : i2 < 4096) (hj1 : j1 < 32) (hj2 : j2 < 32)
    (hs1 : s1 < 128) (hs2 : s2 < 128) (hhm1 : hiMaskOf ns1 < 2 ^ 24) (hhm2 : hiMaskOf ns2 < 2 ^ 24)
    (hne : k1 ≠ k2) :
    wireCircuit 1 (by decide) k1 l1 t1 i1 j1 s1 ns1 ≠ wireCircuit 1 (by decide) k2 l2 t2 i2 j2 s2 ns2 := by
  intro h
  have hw0 := congrArg (fun q : Query => unpackWord q.2 0) h
  simp only [wireCircuit, query_word 1 (by decide) _ (by decide : 0 < 8 * 1), ite_true] at hw0
  exact hne (packHdr0_fields (by decide) hk1 hl1 hi1 hj1 hs1 hhm1 (by decide) hk2 hl2 hi2 hj2 hs2 hhm2 hw0).2.1

theorem ok_ht : ∀ l < 4, okb 0 1 (htShape l) (htHeight l) = true ∧ htTipOk l (htShape l) (htHeight l) 0 = true ∧ 0 < (htShape l).hard := by
  decide +kernel
theorem ok_fts : ∀ u < 7, 4 ≤ u → okb 0 0 (ftsShape u) u = true ∧ 0 < (ftsShape u).hard := by decide +kernel

theorem idx_lt {t : Tr} {k j i n : Nat} (hf : Fits t k) (hk : k ≤ 10) (g : At t k 0 j i n) : j ≤ 10 ∧ i < 4096 := by
  obtain ⟨g1, g2⟩ := g.anc hf
  refine ⟨by omega, ((Nat.div_eq_zero_iff_lt (by positivity)).1 g2).trans_le ?_⟩
  exact (Nat.pow_le_pow_right (by norm_num) (by omega : k - j ≤ 10)).trans (by norm_num)

theorem atJoin_anc : ∀ {t : Tr} {k i j i' : Nat}, Fits t k → AtJoin t k i j i' → j ≤ k ∧ i' / 2 ^ (k - j) = i
  | .tip _, _, _, _, _, _, h => h.elim
  | .join _ _ l r, k, i, j, i', hf, h => by
    have hk0 := hf.1
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨le_rfl, by simp⟩
    · obtain ⟨a1, a2⟩ := atJoin_anc hf.2.1 h
      refine ⟨by omega, ?_⟩
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, a2]; omega
    · obtain ⟨a1, a2⟩ := atJoin_anc hf.2.2 h
      refine ⟨by omega, ?_⟩
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, a2]; omega

theorem atJoin_not_tip {l : Nat} : ∀ {t : Tr} {k i j i' : Nat}, Fits t k → htTipOk l t k i = true → AtJoin t k i j i' → isLeafTip l j i' = false
  | .tip _, _, _, _, _, _, _, h => h.elim
  | .join _ _ tl tr, k, i, j, i', hf, e, h => by
    simp only [htTipOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at e
    obtain ⟨⟨⟨e1, _⟩, e3⟩, e4⟩ := e
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact e1
    · exact atJoin_not_tip hf.2.1 e3 h
    · exact atJoin_not_tip hf.2.2 e4 h

/-- Calls of a hypertree tree do not collide (H0-LN: `KIND_WOTS_LEAF` at tips, `KIND_MERKLE_HT` at joins). -/
theorem ask_ht (l tree : Nat) (hl : l < 4) (ht : tree < 2 ^ 64) (tips : List (List Node)) :
    AskInjAt (htCtx l tree tips) (htShape l) (htHeight l) 0 ∧ Fits (htShape l) (htHeight l) := by
  obtain ⟨f1, _, _, f4⟩ := okb_sound (ok_ht l hl).1
  have htip := (ok_ht l hl).2.1
  have hk : htHeight l ≤ 10 := by unfold htHeight; split <;> norm_num
  have hN : htN l < 4096 := by interval_cases l <;> decide
  refine ⟨fun j j' i i' n n' a a' b b' g g' e => ?_, f1⟩
  obtain ⟨u1, u2, _⟩ := f4 _ _ _ _ g
  obtain ⟨v1, v2, _⟩ := f4 _ _ _ _ g'
  obtain ⟨w1, w2⟩ := idx_lt f1 hk g
  obtain ⟨x1, x2⟩ := idx_lt f1 hk g'
  obtain ⟨gt1, gt2⟩ := htTipOk_sound htip j i n g
  obtain ⟨gt1', gt2'⟩ := htTipOk_sound htip j' i' n' g'
  simp only [htCtx, Fold.wireFoldLeafN, wireHN] at e
  by_cases h1 : isLeafTip l j i = true <;> by_cases h2 : isLeafTip l j' i' = true
  · rw [if_pos h1, if_pos h2] at e
    obtain ⟨hlf1, hd1, hs1, hk1⟩ := gt1 h1
    obtain ⟨hlf2, hd2, hs2, hk2⟩ := gt1' h2
    obtain ⟨_, _, _, _, elf, _, rfl, _⟩ := wireCircuit_inj (by decide) (by decide) (by omega) (by omega) ht ht
      (hlf1.trans hN) (hlf2.trans hN) (by decide) (by decide) u2 v2 (by rfl) (by simp) (by simp) e
    have hji : j = j' ∧ i = i' := by
      unfold leafAtIdx at elf
      rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl
      · simp only [ite_true] at elf; exact ⟨rfl, elf⟩
      · simp only [ite_true, Nat.one_ne_zero, ite_false] at elf
        have := hd1 rfl; omega
      · simp only [ite_true, Nat.one_ne_zero, ite_false] at elf
        have := hd2 rfl; omega
      · simp only [Nat.one_ne_zero, ite_false] at elf
        have := hs1 rfl; have := hs2 rfl; omega
    refine ⟨hji.1, hji.2, rfl, fun hJ => ?_⟩
    exact absurd (atJoin_not_tip f1 htip hJ) (by rw [h1]; decide)
  · rw [if_pos h1, if_neg h2] at e
    obtain ⟨hlf1, _, _, _⟩ := gt1 h1
    have h2f : isLeafTip l j' i' = false := Bool.eq_false_iff.2 h2
    obtain ⟨hj'0, rfl⟩ := gt2' h2f
    exact absurd e (wireCircuit_kind_ne (by decide) (by decide) (by omega) (by omega)
      (hlf1.trans hN) x2 (by decide) (by omega) u2 (by decide) (hiMask_lt3 ..) (hiMask_lt2 ..) (by decide))
  · rw [if_neg h1, if_pos h2] at e
    obtain ⟨hlf2, _, _, _⟩ := gt1' h2
    have h1f : isLeafTip l j i = false := Bool.eq_false_iff.2 h1
    obtain ⟨hj0, rfl⟩ := gt2 h1f
    exact absurd e (wireCircuit_kind_ne (by decide) (by decide) (by omega) (by omega)
      w2 (hlf2.trans hN) (by omega) (by decide) (by decide) v2 (hiMask_lt2 ..) (hiMask_lt3 ..) (by decide))
  · rw [if_neg h1, if_neg h2] at e
    have h1f : isLeafTip l j i = false := Bool.eq_false_iff.2 h1
    have h2f : isLeafTip l j' i' = false := Bool.eq_false_iff.2 h2
    obtain ⟨hj0, rfl⟩ := gt2 h1f
    obtain ⟨hj'0, rfl⟩ := gt2' h2f
    obtain ⟨_, _, _, _, rfl, e1, _, e2⟩ := wireCircuit_inj (by decide) (by decide) (by omega) (by omega) ht ht w2 x2 (by omega) (by omega) (by decide) (by decide) (by rfl)
      (by simp) (by simp) e
    simp only [List.cons.injEq, and_true] at e2
    exact ⟨by omega, rfl, rfl, fun _ => ⟨e2.1, e2.2⟩⟩

/-- Calls of a few-time top do not collide. -/
theorem ask_fts (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7) (tops : List (Node × Node)) : AskInjAt (ftsCtx pos tops) (ftsShape u) u 0 ∧ Fits (ftsShape u) u := by
  obtain ⟨f1, _, _, f4⟩ := okb_sound (ok_fts u h7 h4).1
  refine ⟨fun j j' i i' n n' a a' b b' g g' e => ?_, f1⟩
  obtain ⟨_, u2, u3⟩ := f4 _ _ _ _ g
  obtain ⟨_, v2, v3⟩ := f4 _ _ _ _ g'
  obtain ⟨w1, w2⟩ := idx_lt f1 (by omega) g
  obtain ⟨x1, x2⟩ := idx_lt f1 (by omega) g'
  have bl : ∀ x y z, bgsWord1 x y z < 2 ^ 64 := fun x y z => by
    have := Nat.mod_lt x (show 0 < 2 ^ 40 by norm_num); have := Nat.mod_lt y (show 0 < 2 ^ 8 by norm_num); have := Nat.mod_lt z (show 0 < 2 ^ 16 by norm_num)
    unfold bgsWord1; omega
  simp only [ftsCtx, wireRootN, wireBgsMerkle] at e
  split_ifs at e with h1 h2 h2
  · obtain ⟨_, _, _, e0, _, _, rfl, e2⟩ := wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) (by decide) (by decide) (by decide) (by decide) u2 v2 (by rfl)
      (by simp) (by simp) e
    simp only [List.cons.injEq, and_true] at e2
    unfold bgsWord1 at e0
    exact ⟨by omega, by omega, rfl, fun _ => ⟨e2.1, e2.2⟩⟩
  · have := (wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) (by decide) x2 (by decide) (by omega) u2 (by decide) (by rfl) (by simp) (by simp) e).2.1
    exact absurd this (by decide)
  · have := (wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) w2 (by decide) (by omega) (by decide) (by decide) v2 (by rfl) (by simp) (by simp) e).2.1
    exact absurd this (by decide)
  · obtain ⟨_, _, _, _, rfl, e1, _, e2⟩ := wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) w2 x2 (by omega) (by omega) (by decide) (by decide) (by rfl)
      (by simp) (by simp) e
    simp only [List.cons.injEq, and_true] at e2
    exact ⟨by omega, rfl, by rw [u3 (by omega), v3 (by omega)], fun _ => ⟨e2.1, e2.2⟩⟩

/-! ### Failure per tree (from `Next60Num.lean`) -/

def shpEq : Shp → Shp → Bool
  | .tip r1, .tip r2 => r1 == r2
  | .join b1 n1 l1 r1, .join b2 n2 l2 r2 => b1 == b2 && n1 == n2 && shpEq l1 l2 && shpEq r1 r2
  | _, _ => false

theorem shpEq_sound : ∀ {a b : Shp}, shpEq a b = true → a = b
  | .tip _, .tip _, h => by simp only [shpEq, beq_iff_eq] at h; rw [h]
  | .join _ _ _ _, .join _ _ _ _, h => by
    simp only [shpEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hl⟩, hr⟩ := h
    rw [shpEq_sound hl, shpEq_sound hr]
  | .tip _, .join .., h => by simp [shpEq] at h
  | .join .., .tip _, h => by simp [shpEq] at h

theorem shp_ht0 : shp (htShape 0) = Next60.tr 0 := shpEq_sound (by decide +kernel)
theorem shp_ht1 : shp (htShape 1) = Next60.tr 1 := shpEq_sound (by decide +kernel)
theorem shp_ht2 : shp (htShape 2) = Next60.tr 2 := shpEq_sound (by decide +kernel)
theorem shp_ht3 : shp (htShape 3) = Next60.tr 3 := shpEq_sound (by decide +kernel)
theorem shp_fts4 : shp (ftsShape 4) = Next60.tr 4 := shpEq_sound (by decide +kernel)
theorem shp_fts5 : shp (ftsShape 5) = Next60.tr 5 := shpEq_sound (by decide +kernel)
theorem shp_fts6 : shp (ftsShape 6) = Next60.tr 6 := shpEq_sound (by decide +kernel)

theorem err_ht0 : errF (1 / 2 ^ 126) (shp (htShape 0)) ≤ 1 / 2 ^ 36 := shp_ht0 ▸ Next60.err0
theorem err_ht1 : errF (1 / 2 ^ 126) (shp (htShape 1)) ≤ 1 / 2 ^ 38 := shp_ht1 ▸ Next60.err1
theorem err_ht2 : errF (1 / 2 ^ 126) (shp (htShape 2)) ≤ 1 / 2 ^ 44 := shp_ht2 ▸ Next60.err2
theorem err_ht3 : errF (1 / 2 ^ 126) (shp (htShape 3)) ≤ 1 / 2 ^ 132 := shp_ht3 ▸ Next60.err3
theorem err_fts4 : errF (1 / 2 ^ 126) (shp (ftsShape 4)) ≤ 1 / 2 ^ 42 := shp_fts4 ▸ Next60.err4
theorem err_fts5 : errF (1 / 2 ^ 126) (shp (ftsShape 5)) ≤ 1 / 2 ^ 42 := shp_fts5 ▸ Next60.err5
theorem err_fts6 : errF (1 / 2 ^ 126) (shp (ftsShape 6)) ≤ 1 / 2 ^ 42 := shp_fts6 ▸ Next60.err6

/-- Failure per tree of layer `l`. -/
noncomputable def wHt : Nat → ℝ | 0 => 1 / 2 ^ 36 | 1 => 1 / 2 ^ 38 | 2 => 1 / 2 ^ 44 | _ => 1 / 2 ^ 132

theorem fail_ht (l tree : Nat) (hl : l < 4) (ht : tree < 2 ^ 64) (tips : List (List Node)) {c0 : RCache} (h0 : Fresh (htCtx l tree tips) (htShape l) (htHeight l) c0) :
    Pr[fun x => x.1 = none | roRun (searchM (htCtx l tree tips) (htShape l) (htHeight l)) c0] ≤ ENNReal.ofReal (wHt l) := by
  obtain ⟨a1, a2⟩ := ask_ht l tree hl ht tips
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_ht l hl).1
  refine (search2_fail _ (ok_ht l hl).2.2 a1 a2 f2 f3 h0).trans (ENNReal.ofReal_le_ofReal ?_)
  interval_cases l
  exacts [err_ht0, err_ht1, err_ht2, err_ht3]

/-- **A few-time top**, searched alone (the signer offers its pairs to layer 0: `ftsOfferM`). -/
theorem fail_fts (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7) (tops : List (Node × Node)) {c0 : RCache} (h0 : Fresh (ftsCtx pos tops) (ftsShape u) u c0) :
    Pr[fun x => x.1 = none | roRun (searchM (ftsCtx pos tops) (ftsShape u) u) c0] ≤ ENNReal.ofReal (1 / 2 ^ 42) := by
  obtain ⟨a1, a2⟩ := ask_fts pos u h4 h7 tops
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_fts u h7 h4).1
  refine (search2_fail _ (ok_fts u h7 h4).2 a1 a2 f2 f3 h0).trans (ENNReal.ofReal_le_ofReal ?_)
  interval_cases u
  exacts [err_fts4, err_fts5, err_fts6]

/-- **The only search that stops the signer**: the top tree, with the `2 ^ -146` of `BudFTab.table_le`. A failed search below is a failed leaf. -/
theorem fail_sum : wHt 3 + 1 / 2 ^ 146 ≤ (1 / 2 ^ 128 : ℝ) := by
  norm_num [wHt]

end ShrincsGolfCandidate.S2769.Signer
