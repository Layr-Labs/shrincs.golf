import ShrincsGolfCandidate.Wct5.Security.FiniteTable

/-! Raw oracle-call count of the H43 key generator. The induction follows the
    compression-block count in Scheme. Here each addressed hash costs one call. -/
namespace GroupedTransfer.H43Cost
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Security.FiniteTable

theorem calls_chainM (h : Hash) (isWct : Bool) (layer tree leaf chain : Nat) :
    ∀ steps start nd,
      calls h (chainM isWct layer tree leaf chain start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    simp only [chainM, calls_bind, calls_hQuery, ih]
    omega

theorem calls_chainWithSave (h : Hash) (isWct : Bool) (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node)
    (hle : ∀ vf, saveV = some vf → vf ci ≤ maxStep) :
    calls h (chainWithSave isWct layer tree leaf ci maxStep saveV s) = maxStep := by
  unfold chainWithSave
  cases saveV with
  | none =>
    simp only [calls_bind, calls_chainM, calls_pure, Nat.add_zero]
  | some vf =>
    have hvle := hle vf rfl
    simp only [calls_bind, calls_chainM, calls_pure, Nat.add_zero]
    omega

theorem calls_leafM (h : Hash) (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV isWct layer saveV) :
    calls h (leafM isWct skSeed layer tree leaf saveV) = if isWct then 171 else if layer < 2 then 1167 else 1431 := by
  unfold leafM
  dsimp only
  set L := leafL isWct layer
  set maxStep := leafMaxStep isWct layer
  have hleOf : ∀ ci, ci < L → ∀ vf, saveV = some vf → vf ci ≤ maxStep := by
    intro ci hci vf hvf; subst hvf; exact hsv ci hci
  have hgo : ∀ rem pair ends saved,
      2 * pair ≤ L → L ≤ 2 * (pair + rem) → 2 * (pair + rem) ≤ L + 1 →
      calls h (leafM.goPairs isWct skSeed layer tree leaf saveV L maxStep pair rem ends saved) =
        rem + (L - 2 * pair) * maxStep := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends saved h1 h2 _
      have heq : L - 2 * pair = 0 := by omega
      simp [leafM.goPairs, heq]
    | succ rem ih =>
      intro pair ends saved h1 h2 h3
      unfold leafM.goPairs
      rw [calls_bind, calls_hQuery, calls_bind,
          calls_chainWithSave _ _ _ _ _ _ _ _ _ (hleOf (2 * pair) (by omega))]
      by_cases hci1 : 2 * pair + 1 < L
      · simp only [hci1, ↓reduceIte]
        rw [calls_bind, calls_chainWithSave _ _ _ _ _ _ _ _ _ (hleOf (2 * pair + 1) hci1)]
        rw [ih (pair + 1) _ _ (by omega) (by omega) (by omega)]
        have hsub : L - 2 * pair = (L - 2 * (pair + 1)) + 2 := by omega
        rw [hsub, Nat.add_mul]
        omega
      · simp only [hci1, ↓reduceIte]
        have hrem0 : rem = 0 := by omega
        subst hrem0
        simp only [leafM.goPairs, calls_pure]
        have hsub : L - 2 * pair = 1 := by omega
        rw [hsub]; omega
  rw [calls_bind, hgo ((L + 1) / 2) 0 [] [] (by omega) (by omega) (by omega),
      calls_bind, calls_hQuery, calls_pure]
  cases isWct <;> simp only [L,maxStep,leafL,leafMaxStep,htL,htW,WCT_LC,WCT_WC, ↓reduceIte,Bool.false_eq_true] <;> split_ifs <;> rfl

theorem calls_treehashM (h : Hash) (isWct : Bool) (skSeed : BitVec 128) (layer tree : Nat) :
    ∀ height base,
      calls h (treehashM isWct skSeed layer tree none none height base) =
        2 ^ height * (if isWct then 171 else if layer < 2 then 1167 else 1431) + (2 ^ height - 1) := by
  intro height
  induction height with
  | zero =>
    intro base
    simp only [treehashM,calls_bind,calls_pure,Nat.add_zero]
    simpa using calls_leafM h isWct skSeed layer tree base none trivial
  | succ height ih =>
    intro base
    simp only [treehashM,calls_bind,calls_hQuery,calls_pure,ih]
    have hpow : 2 ^ (height + 1) = 2 ^ height + 2 ^ height := by rw [pow_succ]; omega
    have hpos : 1 ≤ 2 ^ height := Nat.one_le_pow height 2 (by decide)
    rw [hpow,Nat.add_mul]
    omega

theorem calls_keygenIdeal (h : Hash) (sk : SecretKey) :
    calls h (keygenIdeal sk) = 366591 := by
  unfold keygenIdeal
  rw [calls_bind, calls_treehashM h false (skSeedOf sk) 4 0 (htHeight 4) 0]
  generalize evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0) = res
  rcases res with ⟨root, a, s⟩
  simp only [calls_pure, Bool.false_eq_true, ↓reduceIte, htHeight]
  norm_num

/-- Every oracle query hashes at least one 64-byte block, including repeated queries. -/
theorem calls_le_compBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p ≤ compBlocks h p := by
  induction p using OracleComp.inductionOn with
  | pure a => exact le_rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) ≤ (q.1 + 1) + compBlocks h (k (h q))
    exact Nat.add_le_add (by omega) (ih (h q))

theorem calls_verifyIdeal_le (h : Hash) (input : Message × PublicKey × Bytes S_BYTES) :
    calls h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS :=
  (calls_le_compBlocks h _).trans (compBlocks_verifyIdeal_le h input)

end GroupedTransfer.H43Cost
