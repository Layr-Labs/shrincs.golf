import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf OracleComp OracleSpec Scheme Wire Codebook Security.FiniteTable
def htLeafCalls : Nat → Nat
  | 0 | 1 => 841
  | 2 => 1331
  | _ => 1512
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

theorem calls_treehashM (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) : ∀ height base,
      calls h (treehashM skSeed layer tree none none height base) =
        2 ^ height * htLeafCalls layer + (2 ^ height - 1) := by
  intro height
  induction height with
  | zero =>
    intro base
    simp only [treehashM,calls_bind,calls_pure,Nat.add_zero,pow_zero,Nat.one_mul,Nat.sub_self]
    exact calls_leafM h skSeed layer tree base none trivial
  | succ height ih =>
    intro base
    simp only [treehashM,calls_bind,ih,calls_hQuery,calls_pure,Nat.add_zero,pow_succ]
    obtain ⟨_,_,_⟩ := evalWithAnswerFn h (treehashM skSeed layer tree none none height (2*base))
    obtain ⟨_,_,_⟩ := evalWithAnswerFn h (treehashM skSeed layer tree none none height (2*base+1))
    have hpos : 1 ≤ 2 ^ height := Nat.one_le_two_pow
    have hmul : 2 ^ height * 2 * htLeafCalls layer = 2 * (2 ^ height * htLeafCalls layer) := by ring
    omega

theorem calls_keygenIdeal (h : Hash) (sk : SecretKey) :
    calls h (keygenIdeal sk) = 387327 := by
  unfold keygenIdeal
  rw [calls_bind, calls_treehashM h (skSeedOf sk) 3 0 (htHeight 3) 0]
  generalize evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = res
  rcases res with ⟨root, a, s⟩
  simp only [calls_pure, htHeight, htLeafCalls]
  norm_num


#print axioms calls_keygenIdeal
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
