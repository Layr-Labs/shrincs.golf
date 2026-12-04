import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# Raw hash-call counts of the ideal key generator and verifier

`calls h p` (one unit per hash call, see `Security.FiniteTable.calls`) is bounded above by the
compression count `compBlocks h p`, so the long verifier makes at most `VERIFY_MAX_BLOCKS = 2441`
calls. Key generation makes exactly `387,327` calls (`256` layer-3 leaves of `1512` calls each,
plus `255` Merkle merges); in particular at least `2441`.
-/

namespace ShrincsGolfCandidate.Bgs4.ScanSecurity
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Wire ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme ShrincsGolfCandidate.Bgs4.Security.FiniteTable

theorem calls_le_compBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p ≤ compBlocks h p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) ≤ q.blocks + compBlocks h (k (h q))
    have := ih (h q)
    simp only [Query.blocks]
    omega

theorem calls_verifyIdeal_le (h : Hash) (input : Message × PublicKey × Bytes S_BYTES) :
    calls h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS :=
  (calls_le_compBlocks h _).trans (compBlocks_verifyIdeal_le h input)

theorem calls_chainM (h : Hash) (layer tree leaf chain : Nat) :
    ∀ steps start nd, calls h (chainM layer tree leaf chain start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    unfold chainM
    rw [calls_bind, calls_hQuery, evalWithAnswerFn_hQuery, ih]
    omega

theorem calls_chainWithSave (h : Hash) (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node)
    (hle : ∀ vf, saveV = some vf → vf ci ≤ maxStep) :
    calls h (chainWithSave layer tree leaf ci maxStep saveV s) = maxStep := by
  unfold chainWithSave
  cases saveV with
  | none => rw [calls_bind, calls_chainM, calls_pure]; omega
  | some vf =>
    have hv := hle vf rfl
    rw [calls_bind, calls_chainM, calls_bind, calls_chainM, calls_pure]
    omega

/-- Exact hash calls of one HT leaf: `⌈L/2⌉` PRF calls, `L·(w-1)` chain steps, one leaf call. -/
def htLeafCalls : Nat → Nat
  | 0 => 841
  | 1 => 841
  | 2 => 1331
  | _ => 1512

theorem calls_leafM (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV layer saveV) :
    calls h (leafM skSeed layer tree leaf saveV) = htLeafCalls layer := by
  unfold leafM
  dsimp only
  set L := htL layer
  set maxStep := htW layer - 1
  have hleOf : ∀ ci, ci < L → ∀ vf, saveV = some vf → vf ci ≤ maxStep := by
    intro ci hci vf hvf; subst hvf; exact hsv ci hci
  have hgo : ∀ rem pair ends saved,
      pair + rem = (L + 1) / 2 →
      calls h (leafM.goPairs skSeed layer tree leaf saveV L maxStep pair rem ends saved) =
        rem + (L - 2 * pair) * maxStep := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends saved hsum
      have hge : L ≤ 2 * pair := by omega
      simp [leafM.goPairs, Nat.sub_eq_zero_of_le hge]
    | succ rem ih =>
      intro pair ends saved hsum
      unfold leafM.goPairs
      have h0lt : 2 * pair < L := by omega
      rw [calls_bind, calls_hQuery,
        calls_bind, calls_chainWithSave _ _ _ _ _ _ _ _ (hleOf (2 * pair) h0lt)]
      dsimp only
      by_cases h1lt : 2 * pair + 1 < L
      · simp only [h1lt, ↓reduceIte]
        rw [calls_bind, calls_chainWithSave _ _ _ _ _ _ _ _ (hleOf (2 * pair + 1) h1lt)]
        rw [ih (pair + 1) _ _ (by omega)]
        have hsub : L - 2 * pair = (L - 2 * (pair + 1)) + 2 := by omega
        rw [hsub]; ring
      · simp only [h1lt, ↓reduceIte]
        rw [ih (pair + 1) _ _ (by omega)]
        have hsub1 : L - 2 * pair = 1 := by omega
        have hsub2 : L - 2 * (pair + 1) = 0 := by omega
        rw [hsub1, hsub2]; omega
  rw [calls_bind, hgo ((L + 1) / 2) 0 [] [] (by omega),
    calls_bind, calls_hQuery, calls_pure]
  simp only [L, maxStep, Nat.mul_zero, Nat.sub_zero]
  match layer with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | _ + 3 => simp only [htL, htW, htLeafCalls]

theorem calls_treehashM (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) :
    ∀ height base,
      calls h (treehashM skSeed layer tree none none height base) =
        2 ^ height * htLeafCalls layer + (2 ^ height - 1) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    rw [calls_bind, calls_pure, Nat.add_zero]
    dsimp only
    rw [calls_leafM h skSeed layer tree base none trivial]
    simp
  | succ height ih =>
    intro base
    unfold treehashM
    rw [calls_bind, ih (2 * base), calls_bind, ih (2 * base + 1),
      calls_bind, calls_hQuery]
    dsimp only
    rw [calls_pure, pow_succ]
    have hpos : 1 ≤ 2 ^ height := Nat.one_le_two_pow
    have hmul : 2 ^ height * 2 * htLeafCalls layer = 2 * (2 ^ height * htLeafCalls layer) := by ring
    omega

/-- Key generation makes exactly `387,327` raw hash calls. -/
theorem calls_keygenIdeal (h : Hash) (sk : SecretKey) :
    calls h (keygenIdeal sk) = 387327 := by
  unfold keygenIdeal
  rw [calls_bind, calls_treehashM h (skSeedOf sk) 3 0 (htHeight 3) 0]
  generalize evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = res
  rcases res with ⟨root, a, s⟩
  simp only [calls_pure, htHeight, htLeafCalls]
  norm_num

/-- (a) Key-generation call lower bound used by the discounted base bound. -/
theorem keygen_calls_ge (h : Hash) (sk : SecretKey) :
    VERIFY_MAX_BLOCKS ≤ calls h (keygenIdeal sk) := by
  rw [calls_keygenIdeal]; decide

end ShrincsGolfCandidate.Bgs4.ScanSecurity
