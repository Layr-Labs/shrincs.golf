import ShrincsGolfCandidate.Bgs4.Security.BlindGame

/-!
# Final Probability Bound for the Online Blind Simulator (`BlindBound.lean`)

Proves the online potential bound on `runBlindGame` and exports the top-level ideal
strong-unforgeability theorem for Wave B `Bgs4-S1` (narrow-level variant, `S = 2,995` B):
  `ideal_secure : IdealSecure (sizes := bgs4Sizes) idealProgram`.

Proof architecture:
1. Elementary `ENNReal` arithmetic, list/expectation helpers, and exact uniform bitvector
   collision probabilities (`2⁻¹²⁸`, `2⁻¹²⁹`, `decodeWots`, `skSeedOf`, `skPrfOf`).
2. `FullDomain (allDomain Q adv)` and marginal hit probability for every `PendingGuess`
   under `sampleFullSecrets` when `PendingUnsampled st g`.
3. State potential `phi tape st` (`badNonTag3` indicator + `tag3Sum tape` + `pendSum`)
   and self-inductive invariant `BoundInv tape st`, giving the terminal bound
   `Pr[blindBad st (extendSecrets st ωRest) = true] ≤ phi tape st`.
4. Supermartingale property (`E[phi tape st'] ≤ phi tape st`) for every `reveal*`, `ensure*`,
   and `blindSignStep` transition.
5. Per-query potential increment bound (`≤ 3 / 2^129 + coverageDensity tape`) for `blindQuery`.
6. Budget induction on `blindRunHash (cut ...)` and `blindInteract`, combined with
   `BgsOccupancy.expected_coverageDensity_le` (`≤ 1 / 2^129`) to obtain
   `Q * (4 / 2^129) = Q / 2 ^ SECURITY_BITS`.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.BlindBound

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (hMsgCovered coverageDensity)
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.BlindGame
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000

attribute [local irreducible] M_FTS M_WOTS htMaxCtr htSearchCap LIFETIME treehashM searchLoop sampleVec firstSome patchAt

/-! ### 1. Arithmetic, List, Expectation, and Uniform BitVec Lemmas -/

private theorem inv_pow128_eq_two_mul_inv_pow129 :
    ((2 ^ 128 : ENNReal))⁻¹ = (2 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by
  have hpow : (2 ^ 129 : ENNReal) = 2 * 2 ^ 128 := by
    rw [show (129 : Nat) = 128 + 1 by decide, pow_succ, mul_comm]
  rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem inv_pow129_le_inv_pow128 :
    ((2 ^ 129 : ENNReal))⁻¹ ≤ ((2 ^ 128 : ENNReal))⁻¹ := by
  rw [inv_pow128_eq_two_mul_inv_pow129]
  calc
    ((2 ^ 129 : ENNReal))⁻¹ = 1 * ((2 ^ 129 : ENNReal))⁻¹ := (one_mul _).symm
    _ ≤ 2 * ((2 ^ 129 : ENNReal))⁻¹ := mul_le_mul' (by norm_num) le_rfl

private theorem four_mul_inv_pow129_eq_inv_securityBits :
    (4 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ = ((2 ^ SECURITY_BITS : ENNReal))⁻¹ := by
  have hpow : (2 ^ 129 : ENNReal) = 4 * 2 ^ SECURITY_BITS := by
    unfold SECURITY_BITS
    rw [show (129 : Nat) = 2 + 127 by decide, pow_add]
    norm_num
  rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem expectedValue_const_mul {α : Type} (m : ProbComp α) (c : ENNReal)
    (f : α → ENNReal) :
    expectedValue m (fun a => c * f a) = c * expectedValue m f := by
  simp only [expectedValue_def]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro a; ring

private theorem expectedValue_zero {α : Type} (m : ProbComp α) :
    expectedValue m (fun _ => (0 : ENNReal)) = 0 := by
  simp [expectedValue_def]

private theorem expectedValue_list_sum {α β : Type} (m : ProbComp α) (l : List β)
    (f : β → α → ENNReal) :
    expectedValue m (fun a => (l.map fun b => f b a).sum) =
      (l.map fun b => expectedValue m (f b)).sum := by
  induction l with
  | nil => simp [expectedValue_zero]
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [expectedValue_add, ih]

private theorem ite_or_le_add (b1 b2 : Bool) :
    (if (b1 || b2) = true then (1 : ENNReal) else 0) ≤
      (if b1 = true then (1 : ENNReal) else 0) + (if b2 = true then (1 : ENNReal) else 0) := by
  cases b1 <;> cases b2 <;> simp

private theorem ite_any_le_sum_map {α : Type} (l : List α) (p : α → Bool) :
    (if l.any p = true then (1 : ENNReal) else 0) ≤
      (l.map fun a => if p a = true then (1 : ENNReal) else 0).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact (ite_or_le_add (p a) (as.any p)).trans (add_le_add le_rfl ih)

private theorem one_le_sum_map_of_mem {α : Type} {l : List α} {f : α → ENNReal}
    {a : α} (ha : a ∈ l) (h1 : (1 : ENNReal) ≤ f a) :
    (1 : ENNReal) ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact h1.trans le_self_add
    · exact (ih hmem).trans le_add_self

private theorem sum_map_le_sum_map {α : Type} {l : List α} {f g : α → ENNReal}
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem sum_map_filter_eq {α : Type} (l : List α) (p : α → Bool) (f : α → ENNReal) :
    ((l.filter p).map f).sum = (l.map fun a => if p a = true then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp, ih]

private theorem sum_map_add {α : Type} (l : List α) (f g : α → ENNReal) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

private theorem probEvent_bind_le_of_le {α β : Type} (m : ProbComp α) (k : α → ProbComp β)
    (p : β → Prop) (c : ENNReal) (h : ∀ a, Pr[p | k a] ≤ c) :
    Pr[p | m >>= k] ≤ c := by
  rw [probEvent_bind_eq_expectedValue]
  exact expectedValue_le_of_le m h

private theorem probEvent_bind_le_probEvent {α β : Type} (m : ProbComp α) (k : α → ProbComp β)
    (p : β → Prop) (q : α → Prop) [DecidablePred q]
    (h : ∀ a, Pr[p | k a] ≤ if q a then 1 else 0) :
    Pr[p | m >>= k] ≤ Pr[q | m] := by
  rw [probEvent_bind_eq_expectedValue, ← expectedValue_ite_one]
  exact expectedValue_mono m h

private theorem probEvent_uniform_eq_bitVec (n : Nat) (v : BitVec n) :
    Pr[fun x : BitVec n => v = x | ($ᵗ BitVec n : ProbComp (BitVec n))] =
      ((2 ^ n : ENNReal))⁻¹ := by
  rw [probEvent_eq_tsum_ite, tsum_eq_single v (fun x hx => by simp [Ne.symm hx])]
  simp [probOutput_uniformSample, card_bitVec_any n]

private def split128 : BitVec 256 ≃ BitVec 128 × BitVec 128 where
  toFun a := (a.extractLsb' 0 128, a.extractLsb' 128 128)
  invFun p := combinePrfAns p.1 p.2
  left_inv a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [combinePrfAns, BitVec.getLsbD_append]
    by_cases h128 : i < 128
    · simp [h128]
    · simp [h128, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
  right_inv p := by
    rcases p with ⟨lo, hi⟩; simp

private theorem probEvent_uniform_extractLo128_eq (v : BitVec 128) :
    Pr[fun y : BitVec 256 => y.extractLsb' 0 128 = v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 ^ 128 : ENNReal))⁻¹ := by
  rw [probEvent_eq_tsum_ite]
  simp_rw [probOutput_uniformSample, card_bitVec_any 256]
  rw [← Equiv.tsum_eq split128.symm, ENNReal.tsum_prod']
  have hsymm : ∀ lo hi : BitVec 128, (split128.symm (lo, hi)).extractLsb' 0 128 = lo :=
    fun lo hi => extractLo_combinePrfAns lo hi
  simp_rw [hsymm]
  rw [tsum_eq_single v (fun lo hne => ENNReal.tsum_eq_zero.mpr fun hi => by simp [hne])]
  simp only [↓reduceIte, tsum_fintype, Finset.sum_const, Finset.card_univ, card_bitVec_any 128,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 ^ 256 : ENNReal) = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
  rw [hpow, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

private theorem probEvent_uniform_extractHi128_eq (v : BitVec 128) :
    Pr[fun y : BitVec 256 => y.extractLsb' 128 128 = v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 ^ 128 : ENNReal))⁻¹ := by
  rw [probEvent_eq_tsum_ite]
  simp_rw [probOutput_uniformSample, card_bitVec_any 256]
  rw [← Equiv.tsum_eq split128.symm, ENNReal.tsum_prod', ENNReal.tsum_comm]
  have hsymm : ∀ lo hi : BitVec 128, (split128.symm (lo, hi)).extractLsb' 128 128 = hi :=
    fun lo hi => extractHi_combinePrfAns lo hi
  simp_rw [hsymm]
  rw [tsum_eq_single v (fun hi hne => ENNReal.tsum_eq_zero.mpr fun lo => by simp [hne])]
  simp only [↓reduceIte, tsum_fintype, Finset.sum_const, Finset.card_univ, card_bitVec_any 128,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 ^ 256 : ENNReal) = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
  rw [hpow, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

private theorem probEvent_uniform_ansNode_eq (nd : Node) :
    Pr[fun y : BitVec 256 => ansNode y = nd | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 ^ 129 : ENNReal))⁻¹ := by
  rw [probEvent_eq_tsum_ite]
  simp_rw [probOutput_uniformSample, card_bitVec_any 256]
  rw [← Equiv.tsum_eq splitSiteAns.symm, ENNReal.tsum_prod']
  have hsymm : ∀ nd' (hi : BitVec 127), ansNode (splitSiteAns.symm (nd', hi)) = nd' :=
    fun nd' hi => ansNode_combineSiteAns nd' hi
  simp_rw [hsymm]
  rw [tsum_eq_single nd (fun nd' hne => ENNReal.tsum_eq_zero.mpr fun hi => by simp [hne])]
  simp only [↓reduceIte, tsum_fintype, Finset.sum_const, Finset.card_univ, card_bitVec_any 127,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 ^ 256 : ENNReal) = 2 ^ 127 * 2 ^ 129 := by rw [← pow_add]
  rw [hpow, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

private theorem nodeLo_ansNode_eq (y : BitVec 256) :
    nodeLo (ansNode y) = y.extractLsb' 0 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [nodeLo, ansNode, hi]

private theorem probEvent_uniform_nodeLo_ansNode_eq (v : BitVec 128) :
    Pr[fun y : BitVec 256 => nodeLo (ansNode y) = v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 ^ 128 : ENNReal))⁻¹ := by
  simp_rw [nodeLo_ansNode_eq]
  exact probEvent_uniform_extractLo128_eq v

private theorem probEvent_uniform_decodeWots_eq {l : Nat} (tgt : ValidWots l) :
    Pr[fun y : BitVec 256 => decodeWots l y = some tgt.1 | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 ^ 128 : ENNReal))⁻¹ := by
  have hiff : ∀ y : BitVec 256, decodeWots l y = some tgt.1 ↔ y.extractLsb' 0 128 = encodeWots l tgt.1 := by
    intro y
    rw [decodeWots_some_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, tgt.2⟩⟩
  simp_rw [hiff]
  exact probEvent_uniform_extractLo128_eq (encodeWots l tgt.1)

private theorem probEvent_sampleFn_apply_le {α β : Type} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (dflt : β) (m : ProbComp β)
    (a : α) (ha : a ∈ L) (p : β → Prop) [DecidablePred p] :
    Pr[fun f => p (f a) | sampleFn L dflt m] ≤ Pr[p | m] := by
  rw [← probEvent_evalSPMF, sampleFn_erase L hnd dflt m a ha, probEvent_evalSPMF]
  apply probEvent_bind_le_probEvent _ _ _ p
  intro v
  apply probEvent_bind_le_of_le
  intro f
  simp only [probEvent_pure, Function.update_self]
  exact le_rfl

private theorem mem_support_sampleTape_length :
    ∀ {n : Nat} {tape : List GoodDigest}, tape ∈ support (BgsOccupancy.sampleTape n) → tape.length = n
  | 0, tape, h => by
    simp only [BgsOccupancy.sampleTape, support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | n + 1, tape, h => by
    simp only [BgsOccupancy.sampleTape, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨_, _, xs, hxs, rfl⟩
    simp [mem_support_sampleTape_length hxs]

/-! ### 2. Marginal Hit Probability of `PendingGuess` under `sampleFullSecrets` -/

/-- Weight of a single pending guess against an unsampled secret (`2⁻¹²⁸` or `2⁻¹²⁹`). -/
private def splitNode : Node ≃ BitVec 128 × Bool where
  toFun x := (nodeLo x, nodeHi x)
  invFun p := mkNode p.1 p.2
  left_inv x := mkNode_eta x
  right_inv p := by rcases p with ⟨lo, hi⟩; simp [nodeLo_mkNode, nodeHi_mkNode]

private theorem probEvent_uniform_nodeLo_eq (c : BitVec 128) :
    Pr[fun x : Node => nodeLo x = c | ($ᵗ Node : ProbComp Node)] = ((2 ^ 128 : ENNReal))⁻¹ := by
  rw [probEvent_eq_tsum_ite]
  simp_rw [probOutput_uniformSample, card_bitVec_any 129]
  rw [← Equiv.tsum_eq splitNode.symm, ENNReal.tsum_prod']
  have hsymm : ∀ (lo : BitVec 128) (hi : Bool), nodeLo (splitNode.symm (lo, hi)) = lo :=
    fun lo hi => nodeLo_mkNode lo hi
  simp_rw [hsymm]
  rw [tsum_eq_single c (fun lo hne => ENNReal.tsum_eq_zero.mpr fun hi => by simp [hne])]
  simp only [↓reduceIte, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_pow128_eq_two_mul_inv_pow129]

private theorem probEvent_uniform_eq_nz (b : Bool) (v : Node) :
    Pr[fun x : Node => v = nz b x | ($ᵗ Node : ProbComp Node)] ≤
      (if b then ((2 ^ 128 : ENNReal))⁻¹ else ((2 ^ 129 : ENNReal))⁻¹) := by
  cases b
  · simp only [nz, Bool.false_eq_true, ↓reduceIte]; exact (probEvent_uniform_eq_bitVec 129 v).le
  · simp only [↓reduceIte]
    refine (probEvent_mono (fun x _ hx => ?_)).trans (probEvent_uniform_nodeLo_eq (nodeLo v)).le
    rw [hx, nodeLo_nz]

private theorem probEvent_uniform_ansNode_nz_eq (b : Bool) (nd : Node) :
    Pr[fun y : BitVec 256 => nz b (ansNode y) = nz b nd | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      (if b then ((2 ^ 128 : ENNReal))⁻¹ else ((2 ^ 129 : ENNReal))⁻¹) := by
  cases b
  · simp only [nz, Bool.false_eq_true, ↓reduceIte]; exact (probEvent_uniform_ansNode_eq nd).le
  · simp only [↓reduceIte]
    refine (probEvent_mono (fun y _ hy => ?_)).trans (probEvent_uniform_nodeLo_ansNode_eq (nodeLo nd)).le
    have := congrArg nodeLo hy; rwa [nodeLo_nz, nodeLo_nz] at this

/-- Guess weight of a site value: `2⁻¹²⁸` for a narrow site, `2⁻¹²⁹` for a wide one. -/
noncomputable def siteWeight (b : Bool) : ENNReal :=
  if b then ((2 ^ 128 : ENNReal))⁻¹ else ((2 ^ 129 : ENNReal))⁻¹

/-- Bound on the parent-guess weight of a frame query at a narrow (`b`) or wide site. -/
noncomputable def parBound (b : Bool) : ENNReal :=
  if b then ((2 ^ 129 : ENNReal))⁻¹ else ((2 ^ 128 : ENNReal))⁻¹

theorem siteWeight_add_parBound (b : Bool) :
    siteWeight b + parBound b = (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by
  cases b
  · simp only [siteWeight, parBound, Bool.false_eq_true, ↓reduceIte]
    rw [inv_pow128_eq_two_mul_inv_pow129]; ring
  · simp only [siteWeight, parBound, ↓reduceIte]
    rw [inv_pow128_eq_two_mul_inv_pow129]; ring

theorem siteWeight_le (b : Bool) : siteWeight b ≤ ((2 ^ 128 : ENNReal))⁻¹ := by
  cases b
  · exact inv_pow129_le_inv_pow128
  · exact le_rfl

noncomputable def guessWeight : PendingGuess → ENNReal
  | .skSeed _ => ((2 ^ 128 : ENNReal))⁻¹
  | .skPrf _  => ((2 ^ 128 : ENNReal))⁻¹
  | .seed _ _ => ((2 ^ 128 : ENNReal))⁻¹
  | .site s _ => siteWeight (siteNarrow s)
  | .rLo _ _  => ((2 ^ 128 : ENNReal))⁻¹

private theorem probEvent_pendingHit_extendSecrets_le {mFts mWots : Nat}
    {D : Finset Query} (hD : FullDomain D) (st : BlindState mFts mWots) (g : PendingGuess)
    (hu : PendingUnsampled st g) :
    Pr[fun ωRest => pendingHit (extendSecrets st ωRest) g = true | sampleFullSecrets mFts mWots D] ≤
      guessWeight g := by
  cases g with
  | skSeed v =>
    unfold sampleFullSecrets sampleFullSecretsForSk
    refine (probEvent_bind_le_probEvent _ _ _ (fun sk : SecretKey => sk.extractLsb' 128 128 = v) ?_).trans ?_
    · intro sk
      apply probEvent_bind_le_of_le; intro _sv
      apply probEvent_bind_le_of_le; intro _nv
      apply probEvent_bind_le_of_le; intro _nh
      apply probEvent_bind_le_of_le; intro _rLo
      apply probEvent_bind_le_of_le; intro _rHi
      apply probEvent_bind_le_of_le; intro _fts
      apply probEvent_bind_le_of_le; intro _wots
      simp only [probEvent_pure, pendingHit, extendSecrets, skSeedOf, decide_eq_true_eq]
      by_cases h : sk.extractLsb' 128 128 = v
      · simp [h]
      · simp [h, Ne.symm h]
    · exact (probEvent_uniform_extractHi128_eq v).le
  | skPrf v =>
    unfold sampleFullSecrets sampleFullSecretsForSk
    refine (probEvent_bind_le_probEvent _ _ _ (fun sk : SecretKey => sk.extractLsb' 0 128 = v) ?_).trans ?_
    · intro sk
      apply probEvent_bind_le_of_le; intro _sv
      apply probEvent_bind_le_of_le; intro _nv
      apply probEvent_bind_le_of_le; intro _nh
      apply probEvent_bind_le_of_le; intro _rLo
      apply probEvent_bind_le_of_le; intro _rHi
      apply probEvent_bind_le_of_le; intro _fts
      apply probEvent_bind_le_of_le; intro _wots
      simp only [probEvent_pure, pendingHit, extendSecrets, skPrfOf, decide_eq_true_eq]
      by_cases h : sk.extractLsb' 0 128 = v
      · simp [h]
      · simp [h, Ne.symm h]
    · exact (probEvent_uniform_extractLo128_eq v).le
  | seed sd v =>
    have hnone : st.svMap sd = none := hu
    unfold sampleFullSecrets sampleFullSecretsForSk
    apply probEvent_bind_le_of_le; intro _sk
    refine (probEvent_bind_le_probEvent _ _ _ (fun sv => v = sv sd) ?_).trans ?_
    · intro sv
      apply probEvent_bind_le_of_le; intro _nv
      apply probEvent_bind_le_of_le; intro _nh
      apply probEvent_bind_le_of_le; intro _rLo
      apply probEvent_bind_le_of_le; intro _rHi
      apply probEvent_bind_le_of_le; intro _fts
      apply probEvent_bind_le_of_le; intro _wots
      simp only [probEvent_pure, pendingHit, extendSecrets, hnone, Option.getD_none,
        decide_eq_true_eq]
      exact le_rfl
    · exact (probEvent_sampleFn_apply_le _ (listSeed_nodup D) 0 _ sd (hD.seed sd) (fun x => v = x)).trans
        (probEvent_uniform_eq_bitVec 128 v).le
  | site s v =>
    have hnone : st.nvMap s = none := hu
    unfold sampleFullSecrets sampleFullSecretsForSk
    apply probEvent_bind_le_of_le; intro _sk
    apply probEvent_bind_le_of_le; intro _sv
    refine (probEvent_bind_le_probEvent _ _ _ (fun nv => v = nz (siteNarrow s) (nv s)) ?_).trans ?_
    · intro nv
      apply probEvent_bind_le_of_le; intro _nh
      apply probEvent_bind_le_of_le; intro _rLo
      apply probEvent_bind_le_of_le; intro _rHi
      apply probEvent_bind_le_of_le; intro _fts
      apply probEvent_bind_le_of_le; intro _wots
      simp only [probEvent_pure, pendingHit, siteVal, extendSecrets, hnone, Option.getD_none,
        decide_eq_true_eq]
      exact le_rfl
    · exact (probEvent_sampleFn_apply_le _ (listSite_nodup D) 0 _ s (hD.site s)
        (fun nd => v = nz (siteNarrow s) nd)).trans (probEvent_uniform_eq_nz _ v)
  | rLo msg v =>
    have hnone : st.rLoMap msg = none := hu
    unfold sampleFullSecrets sampleFullSecretsForSk
    apply probEvent_bind_le_of_le; intro _sk
    apply probEvent_bind_le_of_le; intro _sv
    apply probEvent_bind_le_of_le; intro _nv
    apply probEvent_bind_le_of_le; intro _nh
    refine (probEvent_bind_le_probEvent _ _ _ (fun rLo => v = rLo msg) ?_).trans ?_
    · intro rLo
      apply probEvent_bind_le_of_le; intro _rHi
      apply probEvent_bind_le_of_le; intro _fts
      apply probEvent_bind_le_of_le; intro _wots
      simp only [probEvent_pure, pendingHit, extendSecrets, hnone, Option.getD_none,
        decide_eq_true_eq]
      exact le_rfl
    · exact (probEvent_sampleFn_apply_le _ (listMsg_nodup D) 0 _ msg (hD.msg msg) (fun r => v = r)).trans
        (probEvent_uniform_eq_bitVec 128 v).le

/-! ### 3. Potential Function `phi`, Invariant `BoundInv`, and Terminal Bound -/

noncomputable def pendSum (ps : List PendingGuess) : ENNReal :=
  (ps.map guessWeight).sum

noncomputable def tag3Sum (tape : List GoodDigest) (ys : List (BitVec 256)) : ENNReal :=
  (ys.map fun y => if hMsgCovered tape y then (1 : ENNReal) else 0).sum

noncomputable def phi {mFts mWots : Nat}
    (tape : List GoodDigest) (st : BlindState mFts mWots) : ENNReal :=
  (if st.badNonTag3 = true then (1 : ENNReal) else 0) +
  tag3Sum tape st.tag3Ans +
  pendSum st.pending

noncomputable def stepCost (tape : List GoodDigest) : ENNReal :=
  (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ + coverageDensity tape

noncomputable def remCredit {α : Type} (tape : List GoodDigest) : Option (α × Nat) → ENNReal
  | some (_, remAfter) => (remAfter : ENNReal) * stepCost tape
  | none => 0

/-- Self-inductive state invariant maintained throughout `runBlindGame` for a fixed `tape`. -/
structure BoundInv {mFts mWots : Nat}
    (tape : List GoodDigest) (st : BlindState mFts mWots) : Prop where
  hcons : SignedConsistent st.sd st.sw
  hsv : ∀ sd, (st.svMap sd).isSome = true → Disclosed st.sd st.sw (.inl sd)
  hnv : ∀ s, (st.nvMap s).isSome = true → Disclosed st.sd st.sw (.inr s)
  hrLo : ∀ m, (st.rLoMap m).isSome = true → m ∈ st.signedMsgs
  hwotsSigned : ∀ w ctr0 cw0, st.sw w = some (ctr0, cw0) →
    ∃ raw, st.wotsRawMap w = some raw ∧
      firstSome (decodeWots w.l.val) (htSearchCap mWots w.l.val)
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) = some (ctr0, cw0)
  hpending : ∀ g ∈ st.pending, PendingUnsampled st g
  htapeRest : ∀ gd ∈ st.tapeRest, gd ∈ tape
  hftsTape : ∀ m raw ctr gd, st.ftsMap m = some raw →
    firstSome decodeHMsg mFts raw = some (ctr, gd) → gd ∈ tape
  hsdTape : ∀ gd ∈ st.sd, gd ∈ tape

private theorem pendingUnsampled_congr {mFts mWots : Nat}
    {st1 st2 : BlindState mFts mWots}
    (hsv : st1.svMap = st2.svMap) (hnv : st1.nvMap = st2.nvMap) (hrLo : st1.rLoMap = st2.rLoMap)
    {g : PendingGuess} (h : PendingUnsampled st1 g) : PendingUnsampled st2 g := by
  cases g with
  | skSeed _ => trivial
  | skPrf _ => trivial
  | seed sd _ => simpa [PendingUnsampled, hsv] using h
  | site s _ => simpa [PendingUnsampled, hnv] using h
  | rLo m _ => simpa [PendingUnsampled, hrLo] using h

private theorem boundInv_of_fields {mFts mWots : Nat}
    {tape : List GoodDigest} {st1 st2 : BlindState mFts mWots} (h : BoundInv tape st1)
    (hsv : st2.svMap = st1.svMap) (hnv : st2.nvMap = st1.nvMap)
    (hrLo : st2.rLoMap = st1.rLoMap) (hfts : st2.ftsMap = st1.ftsMap)
    (hw : st2.wotsRawMap = st1.wotsRawMap) (hsd : st2.sd = st1.sd)
    (hsw : st2.sw = st1.sw) (hsm : st2.signedMsgs = st1.signedMsgs)
    (ht : st2.tapeRest = st1.tapeRest) (hp : st2.pending = st1.pending) :
    BoundInv tape st2 := by
  refine ⟨hsd ▸ hsw ▸ h.hcons, fun sd hs => hsd ▸ hsw ▸ h.hsv sd (hsv ▸ hs),
    fun s hs => hsd ▸ hsw ▸ h.hnv s (hnv ▸ hs), fun m hm => hsm ▸ h.hrLo m (hrLo ▸ hm),
    fun w c cw hs => hw ▸ h.hwotsSigned w c cw (hsw ▸ hs),
    fun g hg => pendingUnsampled_congr hsv.symm hnv.symm hrLo.symm (h.hpending g (hp ▸ hg)),
    fun gd hgd => h.htapeRest gd (ht ▸ hgd),
    fun m r c gd hm hf => h.hftsTape m r c gd (hfts ▸ hm) hf,
    fun gd hgd => h.hsdTape gd (hsd ▸ hgd)⟩

private theorem boundInv_init {mFts mWots : Nat}
    (topNd : Node) (tape : List GoodDigest) :
    BoundInv tape (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) := by
  refine ⟨(blindInv_init (mFts := mFts) (mWots := mWots) topNd tape).hcons,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sd h; simp [initBlindState] at h
  · intro s h
    simp only [initBlindState] at h
    by_cases hs : s = topRootSite
    · subst hs; exact disclosed_topRootSite _ _
    · simp [hs] at h
  · intro m h; simp [initBlindState] at h
  · intro w ctr0 cw0 h; cases h
  · intro g hg; cases hg
  · intro gd hgd; exact hgd
  · intro m raw ctr gd h _; cases h
  · intro gd hgd; cases hgd

private theorem phi_init {mFts mWots : Nat}
    (topNd : Node) (tape : List GoodDigest) :
    phi tape (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) = 0 := by
  simp [phi, tag3Sum, pendSum, initBlindState]

private theorem terminal_blindBad_le {mFts mWots : Nat}
    {D : Finset Query} (hD : FullDomain D)
    {tape : List GoodDigest} {st : BlindState mFts mWots} (hinv : BoundInv tape st) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
      pure (blindBad st (extendSecrets st ωRest))] ≤ phi tape st := by
  rw [probOutput_bind_eq_expectedValue]
  have hpt : ∀ ωRest : FullSecrets mFts mWots,
      Pr[= true | (pure (blindBad st (extendSecrets st ωRest)) : ProbComp Bool)] ≤
        ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans) +
        (st.pending.map fun g =>
          if pendingHit (extendSecrets st ωRest) g = true then (1 : ENNReal) else 0).sum := by
    intro ωRest
    rw [probOutput_pure]
    by_cases hbb : blindBad st (extendSecrets st ωRest) = true
    · rw [if_pos hbb.symm]
      unfold blindBad at hbb
      rcases Bool.or_eq_true_iff.mp hbb with h12 | hpend
      · rcases Bool.or_eq_true_iff.mp h12 with hnt3 | htag3
        · rw [if_pos hnt3]
          exact le_trans le_self_add le_self_add
        · obtain ⟨y, hyMem, hyCov⟩ := List.any_eq_true.mp htag3
          have hcovT : hMsgCovered tape y :=
            BgsOccupancy.hMsgCovered_mono hinv.hsdTape (of_decide_eq_true hyCov)
          have h1 : (1 : ENNReal) ≤ tag3Sum tape st.tag3Ans :=
            one_le_sum_map_of_mem hyMem (by rw [if_pos hcovT])
          exact h1.trans (le_add_self.trans le_self_add)
      · have h1 := ite_any_le_sum_map st.pending (pendingHit (extendSecrets st ωRest))
        rw [if_pos hpend] at h1
        exact h1.trans le_add_self
    · have hne : true ≠ blindBad st (extendSecrets st ωRest) := fun heq => hbb heq.symm
      rw [if_neg hne]; exact bot_le
  calc
    expectedValue (sampleFullSecrets mFts mWots D)
        (fun ωRest => Pr[= true | (pure (blindBad st (extendSecrets st ωRest)) : ProbComp Bool)])
      ≤ expectedValue (sampleFullSecrets mFts mWots D)
          (fun ωRest =>
            ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans) +
            (st.pending.map fun g =>
              if pendingHit (extendSecrets st ωRest) g = true then (1 : ENNReal) else 0).sum) :=
        expectedValue_mono _ hpt
    _ = expectedValue (sampleFullSecrets mFts mWots D)
          (fun _ => (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans) +
        (st.pending.map fun g =>
          expectedValue (sampleFullSecrets mFts mWots D)
            (fun ωRest => if pendingHit (extendSecrets st ωRest) g = true then (1 : ENNReal) else 0)).sum := by
        rw [expectedValue_add, expectedValue_list_sum]
    _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans) +
        pendSum st.pending := by
        apply add_le_add (expectedValue_le_of_le _ fun _ => le_rfl)
        unfold pendSum
        apply sum_map_le_sum_map
        intro g hg
        rw [expectedValue_ite_one]
        exact probEvent_pendingHit_extendSecrets_le hD st g (hinv.hpending g hg)
    _ = phi tape st := rfl

/-! ### 4. Supermartingale Bounds for `reveal*`, `ensure*`, and `blindSignStep` -/

private theorem revealSeed_expected_phi_le {mFts mWots : Nat}
    (tape : List GoodDigest) (st : BlindState mFts mWots) (sd : Seed) :
    expectedValue (revealSeed st sd) (phi tape) ≤ phi tape st := by
  unfold revealSeed
  cases h : st.svMap sd with
  | some _ => simp
  | none =>
    simp only [expectedValue_bind, expectedValue_pure]
    let p : BitVec 128 → PendingGuess → Bool := fun x g =>
      match g with
      | .seed sd' v => decide (sd' = sd ∧ v = x)
      | _ => false
    let keep : PendingGuess → Bool := fun g =>
      match g with
      | .seed sd' _ => decide (sd' ≠ sd)
      | _ => true
    have hpt : ∀ x : BitVec 128,
        phi tape { st with
          svMap := Function.update st.svMap sd (some x)
          badNonTag3 := st.badNonTag3 || st.pending.any (p x)
          pending := st.pending.filter keep } ≤
        ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
          pendSum (st.pending.filter keep)) +
        (st.pending.map fun g => if p x g = true then (1 : ENNReal) else 0).sum := by
      intro x
      unfold phi
      dsimp only
      have h1 := ite_or_le_add st.badNonTag3 (st.pending.any (p x))
      have h2 := ite_any_le_sum_map st.pending (p x)
      calc
        (if (st.badNonTag3 || st.pending.any (p x)) = true then (1 : ENNReal) else 0) +
            tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep)
          ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
              (if st.pending.any (p x) = true then (1 : ENNReal) else 0)) +
            tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep) := by gcongr
        _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
              (st.pending.map fun g => if p x g = true then (1 : ENNReal) else 0).sum) +
            tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep) := by gcongr
        _ = ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum (st.pending.filter keep)) +
            (st.pending.map fun g => if p x g = true then (1 : ENNReal) else 0).sum := by ac_rfl
    calc
      expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128)) _
        ≤ expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128)) (fun x =>
            ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum (st.pending.filter keep)) +
            (st.pending.map fun g => if p x g = true then (1 : ENNReal) else 0).sum) :=
          expectedValue_mono _ hpt
      _ = expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128)) (fun _ =>
            (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum (st.pending.filter keep)) +
          (st.pending.map fun g =>
            expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128))
              (fun x => if p x g = true then (1 : ENNReal) else 0)).sum := by
          rw [expectedValue_add, expectedValue_list_sum]
      _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
            pendSum (st.pending.filter keep)) +
          (st.pending.map fun g =>
            expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128))
              (fun x => if p x g = true then (1 : ENNReal) else 0)).sum :=
          add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl
      _ = (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
          (st.pending.map fun g =>
            (if keep g = true then guessWeight g else 0) +
            expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128))
              (fun x => if p x g = true then (1 : ENNReal) else 0)).sum := by
          rw [add_assoc, pendSum, sum_map_filter_eq, ← sum_map_add]
      _ = phi tape st := by
          unfold phi pendSum
          congr 1; congr 1
          apply List.map_congr_left; intro g _
          cases g with
          | seed sd' v =>
            by_cases he : sd' = sd
            · subst he
              simp only [keep, p, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                ↓reduceIte, true_and, zero_add, decide_eq_true_eq]
              rw [expectedValue_ite_one, probEvent_uniform_eq_bitVec 128 v]
              rfl
            · simp only [keep, p, ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte,
                false_and, decide_false, Bool.false_eq_true, expectedValue_zero, add_zero]
          | skSeed v => simp [keep, p, expectedValue_zero]
          | skPrf v => simp [keep, p, expectedValue_zero]
          | site s v => simp [keep, p, expectedValue_zero]
          | rLo m v => simp [keep, p, expectedValue_zero]

private theorem revealSite_expected_phi_le {mFts mWots : Nat}
    (tape : List GoodDigest) (st : BlindState mFts mWots) (s : Site) :
    expectedValue (revealSite st s) (phi tape) ≤ phi tape st := by
  unfold revealSite
  cases h : st.nvMap s with
  | some _ => simp
  | none =>
    simp only [expectedValue_bind, expectedValue_pure]
    let p : Node → PendingGuess → Bool := fun nd g =>
      match g with
      | .site s' v => decide (s' = s ∧ v = nz (siteNarrow s) nd)
      | _ => false
    let keep : PendingGuess → Bool := fun g =>
      match g with
      | .site s' _ => decide (s' ≠ s)
      | _ => true
    have hpt : ∀ nd : Node,
        phi tape { st with
          nvMap := Function.update st.nvMap s (some nd)
          badNonTag3 := st.badNonTag3 || st.pending.any (p nd)
          pending := st.pending.filter keep } ≤
        ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
          pendSum (st.pending.filter keep)) +
        (st.pending.map fun g => if p nd g = true then (1 : ENNReal) else 0).sum := by
      intro nd
      unfold phi
      dsimp only
      have h1 := ite_or_le_add st.badNonTag3 (st.pending.any (p nd))
      have h2 := ite_any_le_sum_map st.pending (p nd)
      calc
        (if (st.badNonTag3 || st.pending.any (p nd)) = true then (1 : ENNReal) else 0) +
            tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep)
          ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
              (if st.pending.any (p nd) = true then (1 : ENNReal) else 0)) +
            tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep) := by gcongr
        _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
              (st.pending.map fun g => if p nd g = true then (1 : ENNReal) else 0).sum) +
            tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep) := by gcongr
        _ = ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum (st.pending.filter keep)) +
            (st.pending.map fun g => if p nd g = true then (1 : ENNReal) else 0).sum := by ac_rfl
    calc
      expectedValue ($ᵗ Node : ProbComp Node) _
        ≤ expectedValue ($ᵗ Node : ProbComp Node) (fun nd =>
            ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum (st.pending.filter keep)) +
            (st.pending.map fun g => if p nd g = true then (1 : ENNReal) else 0).sum) :=
          expectedValue_mono _ hpt
      _ = expectedValue ($ᵗ Node : ProbComp Node) (fun _ =>
            (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum (st.pending.filter keep)) +
          (st.pending.map fun g =>
            expectedValue ($ᵗ Node : ProbComp Node)
              (fun nd => if p nd g = true then (1 : ENNReal) else 0)).sum := by
          rw [expectedValue_add, expectedValue_list_sum]
      _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
            pendSum (st.pending.filter keep)) +
          (st.pending.map fun g =>
            expectedValue ($ᵗ Node : ProbComp Node)
              (fun nd => if p nd g = true then (1 : ENNReal) else 0)).sum :=
          add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl
      _ = (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
          (st.pending.map fun g =>
            (if keep g = true then guessWeight g else 0) +
            expectedValue ($ᵗ Node : ProbComp Node)
              (fun nd => if p nd g = true then (1 : ENNReal) else 0)).sum := by
          rw [add_assoc, pendSum, sum_map_filter_eq, ← sum_map_add]
      _ ≤ phi tape st := by
          unfold phi pendSum
          gcongr
          apply List.sum_le_sum; intro g _
          cases g with
          | site s' v =>
            by_cases he : s' = s
            · subst he
              simp only [keep, p, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                ↓reduceIte, true_and, zero_add, decide_eq_true_eq]
              rw [expectedValue_ite_one]
              exact probEvent_uniform_eq_nz _ v
            · simp only [keep, p, ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte,
                false_and, decide_false, Bool.false_eq_true, expectedValue_zero, add_zero, le_refl]
          | skSeed v => simp [keep, p, expectedValue_zero]
          | skPrf v => simp [keep, p, expectedValue_zero]
          | seed sd v => simp [keep, p, expectedValue_zero]
          | rLo m v => simp [keep, p, expectedValue_zero]

private theorem revealRLo_expected_phi_le {mFts mWots : Nat}
    (tape : List GoodDigest) (st : BlindState mFts mWots) (msg : Message) :
    expectedValue (revealRLo st msg) (fun p => phi tape p.2) ≤ phi tape st := by
  unfold revealRLo
  cases h : st.rLoMap msg with
  | some _ => simp
  | none =>
    simp only [expectedValue_bind, expectedValue_pure]
    let p : BitVec 128 → PendingGuess → Bool := fun r g =>
      match g with
      | .rLo m' v => decide (m' = msg ∧ v = r)
      | _ => false
    let keep : PendingGuess → Bool := fun g =>
      match g with
      | .rLo m' _ => decide (m' ≠ msg)
      | _ => true
    have hpt : ∀ r : BitVec 128,
        phi tape { st with
          rLoMap := Function.update st.rLoMap msg (some r)
          badNonTag3 := st.badNonTag3 || st.pending.any (p r)
          pending := st.pending.filter keep } ≤
        ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
          pendSum (st.pending.filter keep)) +
        (st.pending.map fun g => if p r g = true then (1 : ENNReal) else 0).sum := by
      intro r
      unfold phi
      dsimp only
      have h1 := ite_or_le_add st.badNonTag3 (st.pending.any (p r))
      have h2 := ite_any_le_sum_map st.pending (p r)
      calc
        (if (st.badNonTag3 || st.pending.any (p r)) = true then (1 : ENNReal) else 0) +
            tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep)
          ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
              (if st.pending.any (p r) = true then (1 : ENNReal) else 0)) +
            tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep) := by gcongr
        _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
              (st.pending.map fun g => if p r g = true then (1 : ENNReal) else 0).sum) +
            tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep) := by gcongr
        _ = ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum (st.pending.filter keep)) +
            (st.pending.map fun g => if p r g = true then (1 : ENNReal) else 0).sum := by ac_rfl
    calc
      expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128)) _
        ≤ expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128)) (fun r =>
            ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum (st.pending.filter keep)) +
            (st.pending.map fun g => if p r g = true then (1 : ENNReal) else 0).sum) :=
          expectedValue_mono _ hpt
      _ = expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128)) (fun _ =>
            (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum (st.pending.filter keep)) +
          (st.pending.map fun g =>
            expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128))
              (fun r => if p r g = true then (1 : ENNReal) else 0)).sum := by
          rw [expectedValue_add, expectedValue_list_sum]
      _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
            pendSum (st.pending.filter keep)) +
          (st.pending.map fun g =>
            expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128))
              (fun r => if p r g = true then (1 : ENNReal) else 0)).sum :=
          add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl
      _ = (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
          (st.pending.map fun g =>
            (if keep g = true then guessWeight g else 0) +
            expectedValue ($ᵗ BitVec 128 : ProbComp (BitVec 128))
              (fun r => if p r g = true then (1 : ENNReal) else 0)).sum := by
          rw [add_assoc, pendSum, sum_map_filter_eq, ← sum_map_add]
      _ = phi tape st := by
          unfold phi pendSum
          congr 1; congr 1
          apply List.map_congr_left; intro g _
          cases g with
          | rLo m' v =>
            by_cases he : m' = msg
            · subst he
              simp only [keep, p, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                ↓reduceIte, true_and, zero_add, decide_eq_true_eq]
              rw [expectedValue_ite_one, probEvent_uniform_eq_bitVec 128 v]
              rfl
            · simp only [keep, p, ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte,
                false_and, decide_false, Bool.false_eq_true, expectedValue_zero, add_zero]
          | skSeed v => simp [keep, p, expectedValue_zero]
          | skPrf v => simp [keep, p, expectedValue_zero]
          | seed sd v => simp [keep, p, expectedValue_zero]
          | site s v => simp [keep, p, expectedValue_zero]

private theorem revealLabel_expected_phi_le {mFts mWots : Nat}
    (tape : List GoodDigest) (st : BlindState mFts mWots) (u : Label) :
    expectedValue (revealLabel st u) (phi tape) ≤ phi tape st := by
  cases u with
  | inl sd => exact revealSeed_expected_phi_le tape st sd
  | inr s => exact revealSite_expected_phi_le tape st s

private theorem revealLabels_expected_phi_le {mFts mWots : Nat}
    (tape : List GoodDigest) :
    ∀ (L : List Label) (st : BlindState mFts mWots),
      expectedValue (revealLabels st L) (phi tape) ≤ phi tape st
  | [], st => by simp [revealLabels]
  | u :: rest, st => by
    unfold revealLabels
    rw [expectedValue_bind]
    exact (expectedValue_mono _ fun st' => revealLabels_expected_phi_le tape rest st').trans
      (revealLabel_expected_phi_le tape st u)

/-- Support preservation for `revealSeed`. -/
private theorem revealSeed_support {mFts mWots : Nat}
    {st st' : BlindState mFts mWots} {sd : Seed}
    (hp : ∀ g ∈ st.pending, PendingUnsampled st g)
    (hmem : st' ∈ support (revealSeed st sd)) :
    (∀ g ∈ st'.pending, PendingUnsampled st' g) ∧
    (∀ sd', (st'.svMap sd').isSome = true → (st.svMap sd').isSome = true ∨ sd' = sd) ∧
    st'.nvMap = st.nvMap ∧ st'.rLoMap = st.rLoMap ∧ st'.ftsMap = st.ftsMap ∧
    st'.wotsRawMap = st.wotsRawMap ∧ st'.sd = st.sd ∧ st'.sw = st.sw ∧
    st'.signedMsgs = st.signedMsgs ∧ st'.tapeRest = st.tapeRest := by
  unfold revealSeed at hmem
  cases h : st.svMap sd with
  | some _ =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hp, fun _ hs => Or.inl hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨x, _, rfl⟩
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro g hg
      rw [List.mem_filter] at hg
      have hu := hp g hg.1
      cases g with
      | skSeed _ => trivial
      | skPrf _ => trivial
      | seed sd' _ =>
        have hne : sd' ≠ sd := of_decide_eq_true hg.2
        simpa [PendingUnsampled, Function.update_of_ne hne] using hu
      | site _ _ => exact hu
      | rLo _ _ => exact hu
    · intro sd' hs
      by_cases he : sd' = sd
      · exact Or.inr he
      · left; simpa [Function.update_of_ne he] using hs

/-- Support preservation for `revealSite`. -/
private theorem revealSite_support {mFts mWots : Nat}
    {st st' : BlindState mFts mWots} {s : Site}
    (hp : ∀ g ∈ st.pending, PendingUnsampled st g)
    (hmem : st' ∈ support (revealSite st s)) :
    (∀ g ∈ st'.pending, PendingUnsampled st' g) ∧
    (∀ s', (st'.nvMap s').isSome = true → (st.nvMap s').isSome = true ∨ s' = s) ∧
    st'.svMap = st.svMap ∧ st'.rLoMap = st.rLoMap ∧ st'.ftsMap = st.ftsMap ∧
    st'.wotsRawMap = st.wotsRawMap ∧ st'.sd = st.sd ∧ st'.sw = st.sw ∧
    st'.signedMsgs = st.signedMsgs ∧ st'.tapeRest = st.tapeRest := by
  unfold revealSite at hmem
  cases h : st.nvMap s with
  | some _ =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hp, fun _ hs => Or.inl hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨nd, _, rfl⟩
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro g hg
      rw [List.mem_filter] at hg
      have hu := hp g hg.1
      cases g with
      | skSeed _ => trivial
      | skPrf _ => trivial
      | seed _ _ => exact hu
      | site s' _ =>
        have hne : s' ≠ s := of_decide_eq_true hg.2
        simpa [PendingUnsampled, Function.update_of_ne hne] using hu
      | rLo _ _ => exact hu
    · intro s' hs
      by_cases he : s' = s
      · exact Or.inr he
      · left; simpa [Function.update_of_ne he] using hs

/-- Support preservation for `revealLabels`. -/
private theorem revealLabels_support {mFts mWots : Nat} :
    ∀ (L : List Label) {st st' : BlindState mFts mWots},
      (∀ g ∈ st.pending, PendingUnsampled st g) →
      st' ∈ support (revealLabels st L) →
      (∀ g ∈ st'.pending, PendingUnsampled st' g) ∧
      (∀ sd, (st'.svMap sd).isSome = true → (st.svMap sd).isSome = true ∨ .inl sd ∈ L) ∧
      (∀ s, (st'.nvMap s).isSome = true → (st.nvMap s).isSome = true ∨ .inr s ∈ L) ∧
      st'.rLoMap = st.rLoMap ∧ st'.ftsMap = st.ftsMap ∧ st'.wotsRawMap = st.wotsRawMap ∧
      st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.signedMsgs = st.signedMsgs ∧ st'.tapeRest = st.tapeRest
  | [], st, st', hp, hmem => by
    simp only [revealLabels, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hp, fun _ h => Or.inl h, fun _ h => Or.inl h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | u :: rest, st, st', hp, hmem => by
    unfold revealLabels at hmem
    rw [mem_support_bind_iff] at hmem
    rcases hmem with ⟨st1, h1, h2⟩
    cases u with
    | inl sd =>
      obtain ⟨hp1, hsv1, hnv1, hrLo1, hfts1, hw1, hsd1, hsw1, hsm1, ht1⟩ := revealSeed_support hp h1
      obtain ⟨hp2, hsv2, hnv2, hrLo2, hfts2, hw2, hsd2, hsw2, hsm2, ht2⟩ :=
        revealLabels_support rest hp1 h2
      refine ⟨hp2, ?_, ?_, hrLo2.trans hrLo1, hfts2.trans hfts1, hw2.trans hw1,
        hsd2.trans hsd1, hsw2.trans hsw1, hsm2.trans hsm1, ht2.trans ht1⟩
      · intro sd' hs'
        rcases hsv2 sd' hs' with h1' | hin
        · rcases hsv1 sd' h1' with h0 | rfl
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hin)
      · intro s' hs'
        rcases hnv2 s' hs' with h1' | hin
        · rw [hnv1] at h1'; exact Or.inl h1'
        · exact Or.inr (List.mem_cons_of_mem _ hin)
    | inr s =>
      obtain ⟨hp1, hnv1, hsv1, hrLo1, hfts1, hw1, hsd1, hsw1, hsm1, ht1⟩ := revealSite_support hp h1
      obtain ⟨hp2, hsv2, hnv2, hrLo2, hfts2, hw2, hsd2, hsw2, hsm2, ht2⟩ :=
        revealLabels_support rest hp1 h2
      refine ⟨hp2, ?_, ?_, hrLo2.trans hrLo1, hfts2.trans hfts1, hw2.trans hw1,
        hsd2.trans hsd1, hsw2.trans hsw1, hsm2.trans hsm1, ht2.trans ht1⟩
      · intro sd' hs'
        rcases hsv2 sd' hs' with h1' | hin
        · rw [hsv1] at h1'; exact Or.inl h1'
        · exact Or.inr (List.mem_cons_of_mem _ hin)
      · intro s' hs'
        rcases hnv2 s' hs' with h1' | hin
        · rcases hnv1 s' h1' with h0 | rfl
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hin)

/-- Support preservation for `revealRLo`. -/
private theorem revealRLo_support {mFts mWots : Nat}
    {st : BlindState mFts mWots} {msg : Message}
    {res : BitVec 128 × BlindState mFts mWots}
    (hp : ∀ g ∈ st.pending, PendingUnsampled st g)
    (hmem : res ∈ support (revealRLo st msg)) :
    (∀ g ∈ res.2.pending, PendingUnsampled res.2 g) ∧
    (∀ m, (res.2.rLoMap m).isSome = true → (st.rLoMap m).isSome = true ∨ m = msg) ∧
    res.2.svMap = st.svMap ∧ res.2.nvMap = st.nvMap ∧ res.2.ftsMap = st.ftsMap ∧
    res.2.wotsRawMap = st.wotsRawMap ∧ res.2.sd = st.sd ∧ res.2.sw = st.sw ∧
    res.2.signedMsgs = st.signedMsgs ∧ res.2.tapeRest = st.tapeRest := by
  unfold revealRLo at hmem
  cases h : st.rLoMap msg with
  | some r =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hp, fun _ hs => Or.inl hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨r, _, rfl⟩
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro g hg
      rw [List.mem_filter] at hg
      have hu := hp g hg.1
      cases g with
      | skSeed _ => trivial
      | skPrf _ => trivial
      | seed _ _ => exact hu
      | site _ _ => exact hu
      | rLo m' _ =>
        have hne : m' ≠ msg := of_decide_eq_true hg.2
        simpa [PendingUnsampled, Function.update_of_ne hne] using hu
    · intro m hs
      by_cases he : m = msg
      · exact Or.inr he
      · left; simpa [Function.update_of_ne he] using hs

private theorem ensureNh_support {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {s : Site}
    {res : BitVec 127 × BlindState mFts mWots}
    (hinv : BoundInv tape st) (hmem : res ∈ support (ensureNh st s)) :
    BoundInv tape res.2 ∧ res.2.tapeRest = st.tapeRest ∧ phi tape res.2 = phi tape st := by
  unfold ensureNh at hmem
  cases h : st.nhMap s with
  | some _ =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact ⟨hinv, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨_, _, rfl⟩
    exact ⟨boundInv_of_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩

private theorem ensureWotsTgt_support {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {w : WotsLeaf}
    {res : ValidWots w.l.val × BlindState mFts mWots}
    (hinv : BoundInv tape st) (hmem : res ∈ support (ensureWotsTgt st w)) :
    BoundInv tape res.2 ∧ res.2.tapeRest = st.tapeRest ∧ phi tape res.2 = phi tape st := by
  unfold ensureWotsTgt at hmem
  cases h : st.wotsTgtMap w with
  | some _ =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact ⟨hinv, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨_, _, rfl⟩
    exact ⟨boundInv_of_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩

private theorem ensureWotsRaw_support {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {w : WotsLeaf}
    {res : (Fin mWots → BitVec 256) × BlindState mFts mWots}
    (hinv : BoundInv tape st) (hmem : res ∈ support (ensureWotsRaw st w)) :
    BoundInv tape res.2 ∧
    res.2.wotsRawMap w = some res.1 ∧
    (∀ w' raw', st.wotsRawMap w' = some raw' → res.2.wotsRawMap w' = some raw') ∧
    res.2.tapeRest = st.tapeRest ∧
    phi tape res.2 = phi tape st := by
  unfold ensureWotsRaw at hmem
  cases h : st.wotsRawMap w with
  | some raw =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hinv, h, fun _ _ hx => hx, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨⟨tgt, st1⟩, h1, raw0, _, rfl⟩
    have hinv1 := (ensureWotsTgt_support hinv h1).1
    have ht1 := (ensureWotsTgt_support hinv h1).2.1
    have hphi1 := (ensureWotsTgt_support hinv h1).2.2
    have hw1 : st1.wotsRawMap = st.wotsRawMap := by
      unfold ensureWotsTgt at h1
      cases h' : st.wotsTgtMap w with
      | some _ => rw [h', support_pure, Set.mem_singleton_iff] at h1; cases h1; rfl
      | none =>
        rw [h'] at h1
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1
        rcases h1 with ⟨_, _, h1eq⟩; cases h1eq; rfl
    have hmono : ∀ w' raw', st.wotsRawMap w' = some raw' →
        Function.update st1.wotsRawMap w (some (patchWotsPrefix w mWots raw0 tgt)) w' =
          some raw' := by
      intro w' raw' hw'
      by_cases he : w' = w
      · subst he; rw [h] at hw'; cases hw'
      · rw [Function.update_of_ne he, hw1]; exact hw'
    have hinv2 : BoundInv tape { st1 with
        wotsRawMap := Function.update st1.wotsRawMap w (some (patchWotsPrefix w mWots raw0 tgt)) } := by
      refine ⟨hinv1.hcons, hinv1.hsv, hinv1.hnv, hinv1.hrLo, ?_,
        fun g hg => pendingUnsampled_congr rfl rfl rfl (hinv1.hpending g hg),
        hinv1.htapeRest, hinv1.hftsTape, hinv1.hsdTape⟩
      intro w' ctr0 cw0 hsw
      obtain ⟨raw', hraw', hfs'⟩ := hinv1.hwotsSigned w' ctr0 cw0 hsw
      rw [hw1] at hraw'
      exact ⟨raw', hmono w' raw' hraw', hfs'⟩
    exact ⟨hinv2, by simp, hmono, ht1, hphi1⟩

private theorem blindEnsureFts_support {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {msg : Message}
    {res : (Fin mFts → BitVec 256) × BlindState mFts mWots}
    (hinv : BoundInv tape st) (hlen : 1 ≤ st.tapeRest.length)
    (hmem : res ∈ support (blindEnsureFts st msg)) :
    BoundInv tape res.2 ∧
    st.tapeRest.length - 1 ≤ res.2.tapeRest.length ∧
    (∀ ctr gd, firstSome decodeHMsg mFts res.1 = some (ctr, gd) → gd ∈ tape) ∧
    phi tape res.2 = phi tape st := by
  unfold blindEnsureFts at hmem
  cases hfts : st.ftsMap msg with
  | some raw =>
    rw [hfts, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hinv, Nat.sub_le _ _, fun ctr gd hf => hinv.hftsTape msg raw ctr gd hfts hf, rfl⟩
  | none =>
    rw [hfts] at hmem
    cases ht : st.tapeRest with
    | nil => rw [ht] at hlen; simp at hlen
    | cons gd rest =>
      rw [ht] at hmem
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨raw0, _, rfl⟩
      have hgdMem : gd ∈ tape := hinv.htapeRest gd (by rw [ht]; exact List.mem_cons_self ..)
      have hrestMem : ∀ x ∈ rest, x ∈ tape := fun x hx =>
        hinv.htapeRest x (by rw [ht]; exact List.mem_cons_of_mem gd hx)
      have hrawTape : ∀ ctr gd',
          firstSome decodeHMsg mFts (patchAt decodeHMsg reencodeHMsg mFts raw0 gd) = some (ctr, gd') →
          gd' ∈ tape := by
        intro ctr gd' hf
        rw [firstSome_patchAt decodeHMsg reencodeHMsg decodeHMsg_reencodeHMsg mFts raw0 gd] at hf
        cases h0 : firstSome decodeHMsg mFts raw0 with
        | none => rw [h0] at hf; cases hf
        | some p =>
          rw [h0] at hf
          have hp := Option.some.inj hf
          rw [← (Prod.mk.inj hp).2]; exact hgdMem
      have hinv' : BoundInv tape { st with
          ftsMap := Function.update st.ftsMap msg (some (patchAt decodeHMsg reencodeHMsg mFts raw0 gd))
          tapeRest := rest } := by
        refine ⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned,
          fun g hg => pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hg),
          hrestMem, ?_, hinv.hsdTape⟩
        intro m' raw' ctr gd' hm' hf'
        dsimp only at hm'
        by_cases he : m' = msg
        · subst he
          simp only [Function.update_self, Option.some.injEq] at hm'
          subst hm'
          exact hrawTape ctr gd' hf'
        · rw [Function.update_of_ne he] at hm'
          exact hinv.hftsTape m' raw' ctr gd' hm' hf'
      refine ⟨hinv', ?_, hrawTape, rfl⟩
      simp

private theorem disclosed_of_updateSw4 {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (gd : GoodDigest)
    (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits)
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some p → p = (ctrs l, cws l))
    {u : Label} (hu : Disclosed sd sw u ∨ u ∈ sigDisclosedLabels gd cws) :
    Disclosed (gd :: sd) (updateSw4 sw ⟨gd.pos.toNat, gd.pos.isLt⟩ ctrs cws) u := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  have hswIsSome : ∀ w, (sw w).isSome = true ∨ w = wotsLeafOfPos w.l pos →
      (updateSw4 sw pos ctrs cws w).isSome = true := by
    intro w hw
    unfold updateSw4
    by_cases he : w = wotsLeafOfPos w.l pos
    · rw [if_pos he]; rfl
    · rw [if_neg he]; exact hw.resolve_right he
  have hswSome : ∀ w ctr cw, sw w = some (ctr, cw) ∨
      (w = wotsLeafOfPos w.l pos ∧ ctr = ctrs w.l ∧ cw = cws w.l) →
      updateSw4 sw pos ctrs cws w = some (ctr, cw) := by
    intro w ctr cw hw
    unfold updateSw4
    by_cases he : w = wotsLeafOfPos w.l pos
    · rw [if_pos he]
      rcases hw with hsw | ⟨_, rfl, rfl⟩
      · have hEq := hagree w.l (ctr, cw) (he ▸ hsw)
        rw [← hEq]
      · rfl
    · rw [if_neg he]
      exact hw.resolve_right (fun h => he h.1)
  have hmem := (mem_sigDisclosedLabels_iff (gd := gd) (cws := cws) u).mp
  cases u with
  | inl sd' =>
    cases sd' with
    | bgs p layer owner leaf =>
      rcases hu with ⟨gd', hsd', hp, hown, hlf, hr⟩ | hin
      · exact ⟨gd', List.mem_cons_of_mem gd hsd', hp, hown, hlf, hr⟩
      · rcases hmem hin with ⟨rfl, hown, hlf, hr⟩
        exact ⟨gd, List.mem_cons_self .., rfl, hown, hlf, hr⟩
    | ht l tr lf ci =>
      rcases hu with ⟨ctr, cw, hsw, hmax⟩ | hin
      · exact ⟨ctr, cw, hswSome ⟨l, tr, lf⟩ ctr cw (Or.inl hsw), hmax⟩
      · rcases hmem hin with ⟨hw, hmax⟩
        exact ⟨ctrs l, cws l, hswSome ⟨l, tr, lf⟩ (ctrs l) (cws l) (Or.inr ⟨hw.symm, rfl, rfl⟩), hmax⟩
  | inr s =>
    cases s with
    | bgsLeafChain p layer owner leaf step =>
      rcases hu with ⟨gd', hsd', hp, hown, hlf, hr⟩ | hin
      · exact ⟨gd', List.mem_cons_of_mem gd hsd', hp, hown, hlf, hr⟩
      · rcases hmem hin with ⟨rfl, hown, hlf, hr⟩
        exact ⟨gd, List.mem_cons_self .., rfl, hown, hlf, hr⟩
    | bgsLeaf p layer owner leaf =>
      rcases hu with ⟨gd', hsd', hp, hown, hlf⟩ | hin
      · exact ⟨gd', List.mem_cons_of_mem gd hsd', hp, hown, hlf⟩
      · rcases hmem hin with ⟨rfl, hown, hlf⟩
        exact ⟨gd, List.mem_cons_self .., rfl, hown, hlf⟩
    | bgsEdgeChain p layer owner depth nodeIdx step =>
      rcases hu with ⟨gd', hsd', hp, hown, hnode⟩ | hin
      · exact ⟨gd', List.mem_cons_of_mem gd hsd', hp, hown, hnode⟩
      · rcases hmem hin with ⟨rfl, hown, hnode⟩
        exact ⟨gd, List.mem_cons_self .., rfl, hown, hnode⟩
    | bgsNode p layer owner depth idx =>
      rcases hu with ⟨gd', hsd', hp, hidx⟩ | hin
      · exact ⟨gd', List.mem_cons_of_mem gd hsd', hp, hidx⟩
      · rcases hmem hin with ⟨rfl, hidx⟩
        exact ⟨gd, List.mem_cons_self .., rfl, hidx⟩
    | bgsMerkle p h idx =>
      rcases hu with ⟨gd', hsd', hp, hidx⟩ | hin
      · exact ⟨gd', List.mem_cons_of_mem gd hsd', hp, hidx⟩
      · rcases hmem hin with ⟨rfl, hidx⟩
        exact ⟨gd, List.mem_cons_self .., rfl, hidx⟩
    | htF l tr lf ci step =>
      rcases hu with ⟨ctr, cw, hsw, hle⟩ | hin
      · exact ⟨ctr, cw, hswSome ⟨l, tr, lf⟩ ctr cw (Or.inl hsw), hle⟩
      · rcases hmem hin with ⟨hw, hle⟩
        exact ⟨ctrs l, cws l, hswSome ⟨l, tr, lf⟩ (ctrs l) (cws l) (Or.inr ⟨hw.symm, rfl, rfl⟩), hle⟩
    | htLeaf l tr lf =>
      rcases hu with ⟨lf', hsw, hc⟩ | hin
      · exact ⟨lf', hswIsSome ⟨l, tr, lf'⟩ (Or.inl hsw), hc⟩
      · rcases hmem hin with ⟨htr, hc⟩
        refine ⟨(wotsLeafOfPos l pos).leaf, hswIsSome _ (Or.inr ?_), hc⟩
        unfold wotsLeafOfPos at htr ⊢
        congr 1; exact htr.symm
    | htH l tr h idx =>
      rcases hu with (htop | ⟨lf', hsw, hc⟩) | hin
      · exact Or.inl htop
      · exact Or.inr ⟨lf', hswIsSome ⟨l, tr, lf'⟩ (Or.inl hsw), hc⟩
      · rcases hmem hin with ⟨htr, hc⟩
        refine Or.inr ⟨(wotsLeafOfPos l pos).leaf, hswIsSome _ (Or.inr ?_), hc⟩
        unfold wotsLeafOfPos at htr ⊢
        congr 1; exact htr.symm

private theorem signedConsistent_updateSw4 {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits)
    (hvalid : ∀ l : Fin D_LAYERS, wotsValid l.val (cws l)) :
    SignedConsistent (gd :: sd) (updateSw4 sw ⟨gd.pos.toNat, gd.pos.isLt⟩ ctrs cws) := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro gd' hgd' l
    unfold updateSw4
    rcases List.mem_cons.mp hgd' with rfl | hmem
    · have he : wotsLeafOfPos l pos = wotsLeafOfPos (wotsLeafOfPos l pos).l pos := rfl
      rw [if_pos he]; rfl
    · by_cases he : wotsLeafOfPos l ⟨gd'.pos.toNat, gd'.pos.isLt⟩ =
          wotsLeafOfPos (wotsLeafOfPos l ⟨gd'.pos.toNat, gd'.pos.isLt⟩).l pos
      · rw [if_pos he]; rfl
      · rw [if_neg he]; exact hcons.ofDigest gd' hmem l
  · intro w hw
    unfold updateSw4 at hw
    by_cases he : w = wotsLeafOfPos w.l pos
    · exact ⟨gd, List.mem_cons_self .., he⟩
    · rw [if_neg he] at hw
      obtain ⟨gd', hgd', hw'⟩ := hcons.toDigest w hw
      exact ⟨gd', List.mem_cons_of_mem gd hgd', hw'⟩
  · intro w ctr0 cw0 hsw
    unfold updateSw4 at hsw
    by_cases he : w = wotsLeafOfPos w.l pos
    · rw [if_pos he] at hsw
      have hp := Option.some.inj hsw
      have hcw : cw0 = cws w.l := (Prod.mk.inj hp).2.symm
      rw [hcw]; exact hvalid w.l
    · rw [if_neg he] at hsw
      exact hcons.validWots w ctr0 cw0 hsw

private theorem blindSignFromRaw_step {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {msg : Message}
    {rawFts : Fin mFts → BitVec 256}
    (hinv : BoundInv tape st)
    (hraw : ∀ ctr gd, firstSome decodeHMsg mFts rawFts = some (ctr, gd) → gd ∈ tape) :
    (∀ p ∈ support (blindSignFromRaw st msg rawFts),
      BoundInv tape p.2 ∧ p.2.tapeRest = st.tapeRest) ∧
    expectedValue (blindSignFromRaw st msg rawFts) (fun p => phi tape p.2) ≤ phi tape st := by
  unfold blindSignFromRaw
  cases hfs : firstSome decodeHMsg mFts rawFts with
  | none =>
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨boundInv_of_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
    · simp [phi]
  | some pair =>
    rcases pair with ⟨ctrFts, gd⟩
    have hgdTape : gd ∈ tape := hraw ctrFts gd hfs
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    constructor
    · intro p hp
      simp only [mem_support_bind_iff] at hp
      rcases hp with ⟨⟨r0, st0⟩, h0, ⟨r1, st1⟩, h1, ⟨r2, st2⟩, h2, ⟨r3, st3⟩, h3, hrest⟩
      obtain ⟨hinv0, hr0_0, _, ht0, _⟩ := ensureWotsRaw_support hinv h0
      obtain ⟨hinv1, hr1_1, hm1, ht1, _⟩ := ensureWotsRaw_support hinv0 h1
      obtain ⟨hinv2, hr2_2, hm2, ht2, _⟩ := ensureWotsRaw_support hinv1 h2
      obtain ⟨hinv3, hr3_3, hm3, ht3, _⟩ := ensureWotsRaw_support hinv2 h3
      have ht3eq : st3.tapeRest = st.tapeRest := ht3.trans (ht2.trans (ht1.trans ht0))
      have hfailInv : BoundInv tape { st3 with log := st3.log ++ [⟨msg, none⟩] } :=
        boundInv_of_fields hinv3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      cases hf0 : firstSome (decodeWots 0) (htSearchCap mWots 0)
          (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0) with
      | none =>
        simp only [hf0, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht3eq⟩
      | some p0 =>
      cases hf1 : firstSome (decodeWots 1) (htSearchCap mWots 1)
          (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1) with
      | none =>
        simp only [hf0, hf1, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht3eq⟩
      | some p1 =>
      cases hf2 : firstSome (decodeWots 2) (htSearchCap mWots 2)
          (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2) with
      | none =>
        simp only [hf0, hf1, hf2, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht3eq⟩
      | some p2 =>
      cases hf3 : firstSome (decodeWots 3) (htSearchCap mWots 3)
          (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) with
      | none =>
        simp only [hf0, hf1, hf2, hf3, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht3eq⟩
      | some p3 =>
      simp only [hf0, hf1, hf2, hf3] at hrest
      rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩
      rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrest
      generalize hLdef : sigDisclosedLabels gd ![cw0, cw1, cw2, cw3] = LL at hrest
      rcases hrest with ⟨⟨r, st4⟩, h4, st5, h5, rfl⟩
      let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
      let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
      have hwRaw : ∀ l : Fin D_LAYERS,
          st3.wotsRawMap (wotsLeafOfPos l pos) = some (![r0, r1, r2, r3] l) := by
        intro l; fin_cases l
        · exact hm3 _ _ (hm2 _ _ (hm1 _ _ hr0_0))
        · exact hm3 _ _ (hm2 _ _ hr1_1)
        · exact hm3 _ _ hr2_2
        · exact hr3_3
      have hfsAll : ∀ l : Fin D_LAYERS,
          firstSome (decodeWots l.val) (htSearchCap mWots l.val)
            (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) (![r0, r1, r2, r3] l)) =
          some (ctrs l, cws l) := by
        intro l; fin_cases l
        · exact hf0
        · exact hf1
        · exact hf2
        · exact hf3
      have hvalid : ∀ l : Fin D_LAYERS, wotsValid l.val (cws l) := by
        intro l
        obtain ⟨_, hdec, _⟩ := firstSome_some_spec (decodeWots l.val) (htSearchCap mWots l.val) _ _ _ (hfsAll l)
        exact ((decodeWots_some_iff l.val _ _).mp hdec).2
      have hagree : ∀ l : Fin D_LAYERS, ∀ q, st3.sw (wotsLeafOfPos l pos) = some q → q = (ctrs l, cws l) := by
        intro l ⟨ctrOld, cwOld⟩ hswOld
        obtain ⟨rawOld, hrawOld, hfsOld⟩ := hinv3.hwotsSigned _ ctrOld cwOld hswOld
        have hrawEq : rawOld = ![r0, r1, r2, r3] l := Option.some.inj (hrawOld.symm.trans (hwRaw l))
        subst hrawEq
        exact Option.some.inj (hfsOld.symm.trans (hfsAll l))
      obtain ⟨hp4, hrLo4, hsv4, hnv4, hfts4, hw4, hsd4, hsw4, hsm4, ht4⟩ :=
        revealRLo_support hinv3.hpending h4
      obtain ⟨hp5, hsv5, hnv5, hrLo5, hfts5, hw5, hsd5, hsw5, hsm5, ht5⟩ :=
        revealLabels_support LL hp4 h5
      subst hLdef
      refine ⟨?_, ht5.trans (ht4.trans ht3eq)⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsd5, hsd4, hsw5, hsw4]
        exact signedConsistent_updateSw4 hinv3.hcons gd ctrs cws hvalid
      · intro sd' hsd'
        rw [hsd5, hsd4, hsw5, hsw4]
        apply disclosed_of_updateSw4 gd ctrs cws hagree
        rcases hsv5 sd' hsd' with h4' | hin
        · rw [hsv4] at h4'; exact Or.inl (hinv3.hsv sd' h4')
        · exact Or.inr hin
      · intro s' hs'
        rw [hsd5, hsd4, hsw5, hsw4]
        apply disclosed_of_updateSw4 gd ctrs cws hagree
        rcases hnv5 s' hs' with h4' | hin
        · rw [hnv4] at h4'; exact Or.inl (hinv3.hnv s' h4')
        · exact Or.inr hin
      · intro m hm
        rw [hrLo5] at hm
        rw [hsm5, hsm4]
        rcases hrLo4 m hm with h3' | rfl
        · exact List.mem_cons_of_mem msg (hinv3.hrLo m h3')
        · exact List.mem_cons_self ..
      · intro w ctr0 cw0 hsw
        dsimp only at hsw
        rw [hsw5, hsw4] at hsw
        rw [hw5, hw4]
        unfold updateSw4 at hsw
        by_cases he : w = wotsLeafOfPos w.l pos
        · rw [if_pos he] at hsw
          have hpEq := Option.some.inj hsw
          rcases Prod.mk.inj hpEq with ⟨rfl, rfl⟩
          rw [he]
          exact ⟨![r0, r1, r2, r3] w.l, hwRaw w.l, hfsAll w.l⟩
        · rw [if_neg he] at hsw
          exact hinv3.hwotsSigned w ctr0 cw0 hsw
      · intro g hg
        have hu := hp5 g hg
        cases g <;> exact hu
      · intro gd' hgd'
        rw [ht5, ht4] at hgd'
        exact hinv3.htapeRest gd' hgd'
      · intro m raw ctr gd' hm hf
        rw [hfts5, hfts4] at hm
        exact hinv3.hftsTape m raw ctr gd' hm hf
      · intro gd' hgd'
        rcases List.mem_cons.mp hgd' with rfl | hmem
        · exact hgdTape
        · rw [hsd5, hsd4] at hmem
          exact hinv3.hsdTape gd' hmem
    · -- Expected potential bound for `blindSignFromRaw`:
      have hrawBound : ∀ {stA : BlindState mFts mWots} {w : WotsLeaf}
          (hinvA : BoundInv tape stA)
          (f : (Fin mWots → BitVec 256) × BlindState mFts mWots → ENNReal),
          (∀ p ∈ support (ensureWotsRaw stA w), f p ≤ phi tape p.2) →
          expectedValue (ensureWotsRaw stA w) f ≤ phi tape stA := by
        intro stA w hinvA f hf
        apply expectedValue_le_of_support
        intro p hp
        exact (hf p hp).trans (ensureWotsRaw_support hinvA hp).2.2.2.2.le
      rw [expectedValue_bind]; apply hrawBound hinv; intro ⟨r0, st0⟩ h0
      have hinv0 := (ensureWotsRaw_support hinv h0).1
      rw [expectedValue_bind]; apply hrawBound hinv0; intro ⟨r1, st1⟩ h1
      have hinv1 := (ensureWotsRaw_support hinv0 h1).1
      rw [expectedValue_bind]; apply hrawBound hinv1; intro ⟨r2, st2⟩ h2
      have hinv2 := (ensureWotsRaw_support hinv1 h2).1
      rw [expectedValue_bind]; apply hrawBound hinv2; intro ⟨r3, st3⟩ h3
      dsimp only
      cases hf0 : firstSome (decodeWots 0) (htSearchCap mWots 0)
          (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0) with
      | none => simp [phi]
      | some p0 =>
      cases hf1 : firstSome (decodeWots 1) (htSearchCap mWots 1)
          (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1) with
      | none => simp [phi]
      | some p1 =>
      cases hf2 : firstSome (decodeWots 2) (htSearchCap mWots 2)
          (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2) with
      | none => simp [phi]
      | some p2 =>
      cases hf3 : firstSome (decodeWots 3) (htSearchCap mWots 3)
          (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) with
      | none => simp [phi]
      | some p3 =>
      rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩
      rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
      dsimp only
      generalize sigDisclosedLabels gd ![cw0, cw1, cw2, cw3] = LL
      rw [expectedValue_bind]
      calc
        expectedValue (revealRLo st3 msg) _
          = expectedValue (revealRLo st3 msg) (fun p =>
              expectedValue (revealLabels p.2 LL)
                (phi tape)) := by
            congr 1; funext p
            rw [expectedValue_bind]
            congr 1; funext st5
            simp only [expectedValue_pure]
            rfl
        _ ≤ expectedValue (revealRLo st3 msg) (fun p => phi tape p.2) :=
            expectedValue_mono _ fun p => revealLabels_expected_phi_le tape _ p.2
        _ ≤ phi tape st3 := revealRLo_expected_phi_le tape st3 msg

private theorem blindSignStep_step {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {msg : Message}
    (hinv : BoundInv tape st) (hlen : 1 ≤ st.tapeRest.length) :
    (∀ p ∈ support (blindSignStep st msg),
      BoundInv tape p.2 ∧ st.tapeRest.length - 1 ≤ p.2.tapeRest.length) ∧
    expectedValue (blindSignStep st msg) (fun p => phi tape p.2) ≤ phi tape st := by
  unfold blindSignStep
  constructor
  · intro p hp
    rw [mem_support_bind_iff] at hp
    rcases hp with ⟨⟨rawFts, stA⟩, hA, hB⟩
    obtain ⟨hinvA, hlenA, hrawA, _⟩ := blindEnsureFts_support hinv hlen hA
    obtain ⟨hinvB, htB⟩ := (blindSignFromRaw_step hinvA hrawA).1 p hB
    exact ⟨hinvB, by rw [htB]; exact hlenA⟩
  · rw [expectedValue_bind]
    apply expectedValue_le_of_support
    intro ⟨rawFts, stA⟩ hA
    obtain ⟨hinvA, _, hrawA, hphiA⟩ := blindEnsureFts_support hinv hlen hA
    exact (blindSignFromRaw_step hinvA hrawA).2.trans hphiA.le

/-! ### 5. Per-Query Potential Bound for `blindQuery` -/

private theorem firstUndisclosedIdx_spec (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (ps : List Label) :
    ∀ k i u, firstUndisclosedIdx sd sw k ps = some (i, u) →
      u ∈ ps ∧ ¬ Disclosed sd sw u := by
  induction ps with
  | nil => intro k i u h; cases h
  | cons v vs ih =>
    intro k i u h
    unfold firstUndisclosedIdx at h
    by_cases hd : Disclosed sd sw v
    · rw [if_pos hd] at h
      obtain ⟨hmem, hnd⟩ := ih (k + 1) i u h
      exact ⟨List.mem_cons_of_mem v hmem, hnd⟩
    · rw [if_neg hd] at h
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self .., hd⟩

private theorem parents_topRootSite_isRight {u : Label} (hu : u ∈ parents topRootSite) :
    ∃ sPar, u = .inr sPar := by
  simp only [topRootSite, parents, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> exact ⟨_, rfl⟩

private theorem blindAllowed_step {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {q : Query}
    {act : ProbComp (BitVec 256 × BlindState mFts mWots)}
    (hinv : BoundInv tape st) (ha : blindAllowed st q = some act) :
    (∀ p ∈ support act, BoundInv tape p.2 ∧ p.2.tapeRest = st.tapeRest) ∧
    expectedValue act (fun p => phi tape p.2) ≤ phi tape st := by
  classical
  unfold blindAllowed at ha
  cases hfr : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    rw [hfr] at ha; dsimp only at ha
    split_ifs at ha with hcond
    injection ha with hact; subst hact
    constructor
    · intro r hr
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨q', hq', rfl⟩
      exact ⟨(ensureNh_support hinv hq').1, (ensureNh_support hinv hq').2.1⟩
    · rw [expectedValue_bind]
      apply expectedValue_le_of_support
      intro q' hq'
      simp only [expectedValue_pure]
      exact (ensureNh_support hinv hq').2.2.le
  | none =>
    rw [hfr] at ha; dsimp only at ha
    cases hh : hMsgFrame q with
    | some p =>
      rcases p with ⟨c, r, msg⟩
      rw [hh] at ha; dsimp only at ha
      cases hfts : st.ftsMap msg with
      | none => rw [hfts] at ha; cases ha
      | some raw =>
        rw [hfts] at ha; dsimp only at ha
        split_ifs at ha with hcond
        injection ha with hact; subst hact
        exact ⟨fun x hx => by simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hinv, rfl⟩,
          by simp⟩
    | none =>
      rw [hh] at ha; dsimp only at ha
      cases hw : wotsFrame q with
      | none => rw [hw] at ha; cases ha
      | some p =>
        rcases p with ⟨w, c, nd⟩
        rw [hw] at ha; dsimp only at ha
        cases hwr : st.wotsRawMap w with
        | none => rw [hwr] at ha; cases ha
        | some raw =>
          rw [hwr] at ha; dsimp only at ha
          split_ifs at ha with hcond
          injection ha with hact; subst hact
          exact ⟨fun x hx => by simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hinv, rfl⟩,
            by simp⟩

private theorem blindRecordBad_inv {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots}
    (hinv : BoundInv tape st) (q : Query) (y : BitVec 256) :
    BoundInv tape (blindRecordBad st q y) ∧ (blindRecordBad st q y).tapeRest = st.tapeRest := by
  classical
  unfold blindRecordBad
  dsimp only
  cases hfr : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    dsimp only
    have hpendPar : ∀ g ∈
        (match firstUndisclosedIdx st.sd st.sw 0 (parents s) with
        | none => st.pending
        | some (i, u) =>
            match xs[i]? with
            | none => st.pending
            | some nd_i =>
                match u with
                | .inl sd => .seed sd (nodeLo nd_i) :: st.pending
                | .inr sPar => .site sPar nd_i :: st.pending), PendingUnsampled st g := by
      cases hfu : firstUndisclosedIdx st.sd st.sw 0 (parents s) with
      | none => exact hinv.hpending
      | some iu =>
        rcases iu with ⟨i, u⟩
        dsimp only
        obtain ⟨_, hnd⟩ := firstUndisclosedIdx_spec st.sd st.sw (parents s) 0 i u hfu
        cases hxi : xs[i]? with
        | none => exact hinv.hpending
        | some nd_i =>
          dsimp only
          cases u with
          | inl sd =>
            dsimp only
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hmem
            · cases hsv : st.svMap sd with
              | none => exact hsv
              | some _ => exact absurd (hinv.hsv sd (by simp [hsv])) hnd
            · exact hinv.hpending g hmem
          | inr sPar =>
            dsimp only
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hmem
            · cases hnv : st.nvMap sPar with
              | none => exact hnv
              | some _ => exact absurd (hinv.hnv sPar (by simp [hnv])) hnd
            · exact hinv.hpending g hmem
    split_ifs with htop
    · exact ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned,
        fun g hg => pendingUnsampled_congr rfl rfl rfl (hpendPar g hg),
        hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
    · cases hnv : st.nvMap s with
      | some nd_s =>
        exact ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned,
          fun g hg => pendingUnsampled_congr rfl rfl rfl (hpendPar g hg),
          hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
      | none =>
        refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned, ?_,
          hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact hnv
        · exact pendingUnsampled_congr rfl rfl rfl (hpendPar g hmem)
  | none =>
    dsimp only
    split_ifs with ht1 ht2
    · refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned, ?_,
        hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · trivial
      · exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hmem)
    · refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned, ?_,
        hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · trivial
      · exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hmem)
    · cases hh : hMsgFrame q with
      | some p =>
        rcases p with ⟨_, r, msg⟩
        dsimp only
        refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned, ?_,
          hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
        intro g hg
        dsimp only at hg
        by_cases hnot : msg ∉ st.signedMsgs
        · rw [if_pos hnot] at hg
          rcases List.mem_cons.mp hg with rfl | hmem
          · cases hr : st.rLoMap msg with
            | none => exact hr
            | some _ => exact absurd (hinv.hrLo msg (by simp [hr])) hnot
          · exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hmem)
        · rw [if_neg hnot] at hg
          exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hg)
      | none =>
        cases hw : wotsFrame q with
        | some p =>
          rcases p with ⟨w, _, nd⟩
          dsimp only
          refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned, ?_,
            hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
          intro g hg
          dsimp only at hg
          by_cases hsw : st.sw w = none
          · simp only [hsw, ↓reduceIte] at hg
            rcases List.mem_cons.mp hg with rfl | hmem
            · cases hnv : st.nvMap (honestMsgSite w) with
              | none => exact hnv
              | some _ =>
                exact absurd (hinv.hnv (honestMsgSite w) (by simp [hnv]))
                  (not_disclosed_honestMsgSite hinv.hcons hsw)
            · exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hmem)
          · simp only [hsw, ↓reduceIte] at hg
            exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hg)
        | none =>
          exact ⟨boundInv_of_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩

private theorem blindRecordBad_expected_phi_le {mFts mWots : Nat}
    (tape : List GoodDigest) (st : BlindState mFts mWots) (q : Query) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => phi tape (blindRecordBad st q y)) ≤
      phi tape st + stepCost tape := by
  classical
  have h3le : (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ ≤ stepCost tape := le_self_add
  have h2le : ((2 ^ 128 : ENNReal))⁻¹ ≤ stepCost tape := by
    rw [inv_pow128_eq_two_mul_inv_pow129]
    exact (mul_le_mul' (by norm_num : (2 : ENNReal) ≤ 3) le_rfl).trans h3le
  unfold blindRecordBad
  dsimp only
  cases hfr : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    let pendPar : List PendingGuess :=
      match firstUndisclosedIdx st.sd st.sw 0 (parents s) with
      | none => st.pending
      | some (i, u) =>
          match xs[i]? with
          | none => st.pending
          | some nd_i =>
              match u with
              | .inl sd => .seed sd (nodeLo nd_i) :: st.pending
              | .inr sPar => .site sPar nd_i :: st.pending
    have hpendParLe : pendSum pendPar ≤ pendSum st.pending + parBound (siteNarrow s) := by
      dsimp only [pendPar]
      cases hfu : firstUndisclosedIdx st.sd st.sw 0 (parents s) with
      | none => exact le_self_add
      | some iu =>
        rcases iu with ⟨i, u⟩
        dsimp only
        obtain ⟨huMem, _⟩ := firstUndisclosedIdx_spec st.sd st.sw (parents s) 0 i u hfu
        cases xs[i]? with
        | none => exact le_self_add
        | some nd_i =>
          dsimp only
          cases u with
          | inl sd =>
            have hcons : pendSum (.seed sd (nodeLo nd_i) :: st.pending) =
                ((2 ^ 128 : ENNReal))⁻¹ + pendSum st.pending := rfl
            rw [hcons, add_comm]
            cases hn : siteNarrow s
            · exact le_rfl
            · obtain ⟨_, hp, _⟩ := parents_of_narrow hn huMem; cases hp
          | inr sPar =>
            have hcons : pendSum (.site sPar nd_i :: st.pending) =
                siteWeight (siteNarrow sPar) + pendSum st.pending := rfl
            rw [hcons, add_comm]
            apply add_le_add le_rfl
            cases hn : siteNarrow s
            · exact siteWeight_le _
            · obtain ⟨p, hp, hpw⟩ := parents_of_narrow hn huMem
              cases hp
              rw [hpw]; exact le_rfl
    have hsum3 := siteWeight_add_parBound (siteNarrow s)
    by_cases htop : s = topRootSite
    · subst htop
      simp only [↓reduceIte]
      have hpendTopLe : pendSum pendPar ≤ pendSum st.pending + ((2 ^ 129 : ENNReal))⁻¹ := by
        have := hpendParLe; rwa [siteNarrow_topRootSite] at this
      let target := nodeLo ((st.nvMap topRootSite).getD 0)
      have hpt : ∀ y : BitVec 256,
          phi tape { st with
            cache := st.cache.cacheQuery q y
            badNonTag3 := st.badNonTag3 || decide (nodeLo (ansNode y) = target)
            pending := pendPar } ≤
          ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
          (if nodeLo (ansNode y) = target then (1 : ENNReal) else 0) := by
        intro y
        unfold phi; dsimp only
        have h1 := ite_or_le_add st.badNonTag3 (decide (nodeLo (ansNode y) = target))
        simp only [decide_eq_true_eq] at h1
        calc
          (if (st.badNonTag3 || decide (nodeLo (ansNode y) = target)) = true then (1 : ENNReal) else 0) +
              tag3Sum tape st.tag3Ans + pendSum pendPar
            ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
                (if nodeLo (ansNode y) = target then (1 : ENNReal) else 0)) +
              tag3Sum tape st.tag3Ans + pendSum pendPar := by gcongr
          _ = ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
              (if nodeLo (ansNode y) = target then (1 : ENNReal) else 0) := by ac_rfl
      calc
        expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _
          ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y =>
              ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
              (if nodeLo (ansNode y) = target then (1 : ENNReal) else 0)) :=
            expectedValue_mono _ hpt
        _ = expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun _ =>
              (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
            Pr[fun y => nodeLo (ansNode y) = target | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
            rw [expectedValue_add, expectedValue_ite_one]
        _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
            ((2 ^ 128 : ENNReal))⁻¹ := by
            rw [probEvent_uniform_nodeLo_ansNode_eq target]
            exact add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl
        _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              (pendSum st.pending + ((2 ^ 129 : ENNReal))⁻¹)) +
            ((2 ^ 128 : ENNReal))⁻¹ := by gcongr
        _ = phi tape st + ((2 ^ 129 : ENNReal))⁻¹ + ((2 ^ 128 : ENNReal))⁻¹ := by
            unfold phi; ac_rfl
        _ = phi tape st + (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by
            rw [add_assoc, inv_pow128_eq_two_mul_inv_pow129]
            congr 1; ring
        _ ≤ phi tape st + stepCost tape := add_le_add le_rfl h3le
    · simp only [htop, ↓reduceIte]
      cases hnv : st.nvMap s with
      | some nd_s =>
        have hpt : ∀ y : BitVec 256,
            phi tape { st with
              cache := st.cache.cacheQuery q y
              badNonTag3 := st.badNonTag3 || decide (nz (siteNarrow s) (ansNode y) = nz (siteNarrow s) nd_s)
              pending := pendPar } ≤
            ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
            (if nz (siteNarrow s) (ansNode y) = nz (siteNarrow s) nd_s then (1 : ENNReal) else 0) := by
          intro y
          unfold phi; dsimp only
          have h1 := ite_or_le_add st.badNonTag3 (decide (nz (siteNarrow s) (ansNode y) = nz (siteNarrow s) nd_s))
          simp only [decide_eq_true_eq] at h1
          calc
            (if (st.badNonTag3 || decide (nz (siteNarrow s) (ansNode y) = nz (siteNarrow s) nd_s)) = true
                then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar
              ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
                  (if nz (siteNarrow s) (ansNode y) = nz (siteNarrow s) nd_s then (1 : ENNReal) else 0)) +
                tag3Sum tape st.tag3Ans + pendSum pendPar := by gcongr
            _ = ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
                (if nz (siteNarrow s) (ansNode y) = nz (siteNarrow s) nd_s then (1 : ENNReal) else 0) := by ac_rfl
        calc
          expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _
            ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y =>
                ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
                (if nz (siteNarrow s) (ansNode y) = nz (siteNarrow s) nd_s then (1 : ENNReal) else 0)) :=
              expectedValue_mono _ hpt
          _ = expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun _ =>
                (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
              Pr[fun y => nz (siteNarrow s) (ansNode y) = nz (siteNarrow s) nd_s |
                ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
              rw [expectedValue_add, expectedValue_ite_one]
          _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
              siteWeight (siteNarrow s) := by
              exact add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) (probEvent_uniform_ansNode_nz_eq _ nd_s)
          _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                (pendSum st.pending + parBound (siteNarrow s))) +
              siteWeight (siteNarrow s) := by gcongr
          _ = phi tape st + (siteWeight (siteNarrow s) + parBound (siteNarrow s)) := by
              unfold phi; ac_rfl
          _ ≤ phi tape st + stepCost tape := by rw [hsum3]; exact add_le_add le_rfl h3le
      | none =>
        apply expectedValue_le_of_le
        intro y
        unfold phi; dsimp only
        change (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
            pendSum (.site s (nz (siteNarrow s) (ansNode y)) :: pendPar) ≤ _
        have hcons : pendSum (.site s (nz (siteNarrow s) (ansNode y)) :: pendPar) =
            siteWeight (siteNarrow s) + pendSum pendPar := rfl
        rw [hcons]
        calc
          (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              (siteWeight (siteNarrow s) + pendSum pendPar)
            ≤ (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              (siteWeight (siteNarrow s) + (pendSum st.pending + parBound (siteNarrow s))) := by
              gcongr
          _ = ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                pendSum st.pending) + (siteWeight (siteNarrow s) + parBound (siteNarrow s)) := by ac_rfl
          _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                pendSum st.pending) + stepCost tape := by rw [hsum3]; exact add_le_add le_rfl h3le
  | none =>
    by_cases ht1 : queryTag q = TAG_PRF
    · simp only [ht1, ↓reduceIte]
      apply expectedValue_le_of_le; intro y
      unfold phi; dsimp only
      have hcons : pendSum (.skSeed (extractSkSeed q) :: st.pending) =
          ((2 ^ 128 : ENNReal))⁻¹ + pendSum st.pending := rfl
      rw [hcons, add_comm ((2 ^ 128 : ENNReal)⁻¹), ← add_assoc]
      exact add_le_add le_rfl h2le
    · simp only [ht1, ↓reduceIte]
      by_cases ht2 : queryTag q = TAG_PRF_MSG
      · simp only [ht2, ↓reduceIte]
        apply expectedValue_le_of_le; intro y
        unfold phi; dsimp only
        have hcons : pendSum (.skPrf (extractSkPrf q) :: st.pending) =
            ((2 ^ 128 : ENNReal))⁻¹ + pendSum st.pending := rfl
        rw [hcons, add_comm ((2 ^ 128 : ENNReal)⁻¹), ← add_assoc]
        exact add_le_add le_rfl h2le
      · simp only [ht2, ↓reduceIte]
        cases hh : hMsgFrame q with
        | some p =>
          rcases p with ⟨_, r, msg⟩
          let pend' := if msg ∉ st.signedMsgs then .rLo msg r :: st.pending else st.pending
          have hpend'Le : pendSum pend' ≤ pendSum st.pending + ((2 ^ 128 : ENNReal))⁻¹ := by
            dsimp only [pend']
            by_cases hnot : msg ∉ st.signedMsgs
            · rw [if_pos hnot]
              have hcons : pendSum (.rLo msg r :: st.pending) =
                  ((2 ^ 128 : ENNReal))⁻¹ + pendSum st.pending := rfl
              rw [hcons, add_comm]
            · rw [if_neg hnot]; exact le_self_add
          have hpt : ∀ y : BitVec 256,
              phi tape { st with
                cache := st.cache.cacheQuery q y
                pending := pend'
                tag3Ans := y :: st.tag3Ans } ≤
              ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pend') +
              (if hMsgCovered tape y then (1 : ENNReal) else 0) := by
            intro y
            unfold phi tag3Sum; dsimp only
            simp only [List.map_cons, List.sum_cons]
            exact le_of_eq (by ac_rfl)
          have hcov : Pr[hMsgCovered tape | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = coverageDensity tape := rfl
          calc
            expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _
              ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y =>
                  ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pend') +
                  (if hMsgCovered tape y then (1 : ENNReal) else 0)) :=
                expectedValue_mono _ hpt
            _ = expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun _ =>
                  (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pend') +
                coverageDensity tape := by
                rw [expectedValue_add, expectedValue_ite_one, hcov]
            _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pend') +
                coverageDensity tape := add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl
            _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                  (pendSum st.pending + ((2 ^ 128 : ENNReal))⁻¹)) + coverageDensity tape := by gcongr
            _ = phi tape st + (((2 ^ 128 : ENNReal))⁻¹ + coverageDensity tape) := by
                unfold phi; ac_rfl
            _ ≤ phi tape st + stepCost tape := by
                unfold stepCost
                rw [inv_pow128_eq_two_mul_inv_pow129]
                gcongr; norm_num
        | none =>
          cases hw : wotsFrame q with
          | some p =>
            rcases p with ⟨w, _, nd⟩
            let pend' := if st.sw w = none then .site (honestMsgSite w) nd :: st.pending else st.pending
            have hpend'Le : pendSum pend' ≤ pendSum st.pending + ((2 ^ 129 : ENNReal))⁻¹ := by
              dsimp only [pend']
              by_cases hsw : st.sw w = none
              · simp only [hsw, ↓reduceIte]
                have hcons : pendSum (.site (honestMsgSite w) nd :: st.pending) =
                    ((2 ^ 129 : ENNReal))⁻¹ + pendSum st.pending := by
                  show siteWeight (siteNarrow (honestMsgSite w)) + pendSum st.pending = _
                  rw [siteNarrow_honestMsgSite]; rfl
                rw [hcons, add_comm]
              · simp only [hsw, ↓reduceIte]; exact le_self_add
            let hit4 : BitVec 256 → Bool := fun y =>
              match st.wotsTgtMap w with
              | some tgt => decide (decodeWots w.l.val y = some tgt.1)
              | none => false
            have hhit4Exp : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                (fun y => if hit4 y = true then (1 : ENNReal) else 0) ≤ ((2 ^ 128 : ENNReal))⁻¹ := by
              rw [expectedValue_ite_one]
              cases htgt : st.wotsTgtMap w with
              | none =>
                have h0 : ∀ y : BitVec 256, ¬ (hit4 y = true) := fun y => by simp [hit4, htgt]
                simp [probEvent_eq_tsum_ite, h0]
              | some tgt =>
                have heq : (fun y : BitVec 256 => hit4 y = true) = (fun y => decodeWots w.l.val y = some tgt.1) := by
                  funext y; simp [hit4, htgt]
                rw [heq, probEvent_uniform_decodeWots_eq tgt]
            have hpt : ∀ y : BitVec 256,
                phi tape { st with
                  cache := st.cache.cacheQuery q y
                  badNonTag3 := st.badNonTag3 || hit4 y
                  pending := pend' } ≤
                ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pend') +
                (if hit4 y = true then (1 : ENNReal) else 0) := by
              intro y
              unfold phi; dsimp only
              have h1 := ite_or_le_add st.badNonTag3 (hit4 y)
              calc
                (if (st.badNonTag3 || hit4 y) = true then (1 : ENNReal) else 0) +
                    tag3Sum tape st.tag3Ans + pendSum pend'
                  ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
                      (if hit4 y = true then (1 : ENNReal) else 0)) +
                    tag3Sum tape st.tag3Ans + pendSum pend' := by gcongr
                _ = ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pend') +
                    (if hit4 y = true then (1 : ENNReal) else 0) := by ac_rfl
            calc
              expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _
                ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y =>
                    ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pend') +
                    (if hit4 y = true then (1 : ENNReal) else 0)) :=
                  expectedValue_mono _ hpt
              _ = expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun _ =>
                    (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pend') +
                  expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                    (fun y => if hit4 y = true then (1 : ENNReal) else 0) := expectedValue_add _ _ _
              _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pend') +
                  ((2 ^ 128 : ENNReal))⁻¹ :=
                  add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) hhit4Exp
              _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                    (pendSum st.pending + ((2 ^ 129 : ENNReal))⁻¹)) + ((2 ^ 128 : ENNReal))⁻¹ := by gcongr
              _ = phi tape st + (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by
                  unfold phi
                  rw [inv_pow128_eq_two_mul_inv_pow129]; ring
              _ ≤ phi tape st + stepCost tape := add_le_add le_rfl h3le
          | none =>
            apply expectedValue_le_of_le; intro y
            unfold phi; dsimp only
            exact le_self_add

private theorem blindQuery_step {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots}
    (hinv : BoundInv tape st) (q : Query) :
    (∀ p ∈ support (blindQuery st q), BoundInv tape p.2 ∧ p.2.tapeRest = st.tapeRest) ∧
    expectedValue (blindQuery st q) (fun p => phi tape p.2) ≤ phi tape st + stepCost tape := by
  unfold blindQuery
  cases ha : blindAllowed st q with
  | some act =>
    obtain ⟨hsup, hexp⟩ := blindAllowed_step hinv ha
    exact ⟨hsup, hexp.trans le_self_add⟩
  | none =>
    cases hc : st.cache q with
    | some y =>
      refine ⟨fun p hp => ?_, ?_⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨hinv, rfl⟩
      · simp only [expectedValue_pure]; exact le_self_add
    | none =>
      cases hw : wotsFrame q with
      | some p =>
        rcases p with ⟨w, _, _⟩
        constructor
        · intro r hr
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨⟨_, st1⟩, h1, y, _, rfl⟩
          obtain ⟨hinv1, ht1, _⟩ := ensureWotsTgt_support hinv h1
          obtain ⟨hinv2, ht2⟩ := blindRecordBad_inv hinv1 q y
          exact ⟨hinv2, ht2.trans ht1⟩
        · rw [expectedValue_bind]
          apply expectedValue_le_of_support
          intro ⟨_, st1⟩ h1
          obtain ⟨_, _, hphi1⟩ := ensureWotsTgt_support hinv h1
          simp only [expectedValue_bind, expectedValue_pure]
          rw [← hphi1]
          exact blindRecordBad_expected_phi_le tape st1 q
      | none =>
        constructor
        · intro r hr
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨y, _, rfl⟩
          exact blindRecordBad_inv hinv q y
        · simp only [expectedValue_bind, expectedValue_pure]
          exact blindRecordBad_expected_phi_le tape st q

/-! ### 6. Induction on `blindRunHash` / `blindInteract`, `runBlindGame` Bound, and `ideal_secure` -/

private theorem blindRunHash_pure' {α : Type} {mFts mWots : Nat}
    (a : α) (st : BlindState mFts mWots) :
    blindRunHash (pure a) st = pure (a, st) := by
  simp [blindRunHash]

private theorem blindRunHash_query' {α : Type} {mFts mWots : Nat}
    (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (st : BlindState mFts mWots) :
    blindRunHash ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      blindQuery st q >>= fun p => blindRunHash (k p.1) p.2 := by
  simp [blindRunHash]

private theorem blindInteract_pure' {α : Type} {mFts mWots : Nat}
    (a : α) (rem srem : Nat) (st : BlindState mFts mWots) :
    blindInteract (pure a) rem srem st = pure (some (a, rem), st) := by
  simp [blindInteract]

private theorem blindInteract_query' {α : Type} {mFts mWots : Nat}
    (q : (World + SigningSpec bgs4Sizes).Domain)
    (k : (World + SigningSpec bgs4Sizes).Range q → OracleComp (World + SigningSpec bgs4Sizes) α)
    (rem srem : Nat) (st : BlindState mFts mWots) :
    blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) q) :
        OracleComp (World + SigningSpec bgs4Sizes) _) >>= k) rem srem st =
      match q with
      | .inl (.inl coin) =>
          query (spec := unifSpec) coin >>= fun x => blindInteract (k x) rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else blindQuery st hq >>= fun p => blindInteract (k p.1) (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else blindSignStep st msg >>= fun p => blindInteract (k p.1) (rem - 1) (srem - 1) p.2 := by
  cases q with
  | inl qW => cases qW <;> simp [blindInteract]
  | inr _ => simp [blindInteract]

private theorem nat_mul_stepCost_succ (rem : Nat) (hrem : 1 ≤ rem) (tape : List GoodDigest) :
    stepCost tape + ((rem - 1 : Nat) : ENNReal) * stepCost tape =
      (rem : ENNReal) * stepCost tape := by
  have h : (rem : ENNReal) = 1 + ((rem - 1 : Nat) : ENNReal) := by
    exact_mod_cast (show rem = 1 + (rem - 1) by omega)
  rw [h, add_mul, one_mul]

private theorem blindRunHash_cut_step {α : Type} {mFts mWots : Nat}
    (tape : List GoodDigest) (p : OracleComp HashSpec α) :
    ∀ (rem : Nat) (st : BlindState mFts mWots), BoundInv tape st →
      (∀ r ∈ support (blindRunHash (cut (fun _ => 1) p rem) st), BoundInv tape r.2) ∧
      expectedValue (blindRunHash (cut (fun _ => 1) p rem) st) (fun r => phi tape r.2) ≤
        phi tape st + (rem : ENNReal) * stepCost tape := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem st hinv
    rw [cut_pure, blindRunHash_pure']
    exact ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hinv,
      by simp only [expectedValue_pure]; exact le_self_add⟩
  | query_bind q k ih =>
    intro rem st hinv
    rw [cut_query]
    by_cases h1 : 1 ≤ rem
    · rw [if_pos h1, blindRunHash_query']
      obtain ⟨hqSup, hqExp⟩ := blindQuery_step hinv q
      constructor
      · intro r hr
        rw [mem_support_bind_iff] at hr
        rcases hr with ⟨p, hp, hrest⟩
        exact (ih p.1 (rem - 1) p.2 (hqSup p hp).1).1 r hrest
      · rw [expectedValue_bind]
        calc
          expectedValue (blindQuery st q) (fun p =>
              expectedValue (blindRunHash (cut (fun _ => 1) (k p.1) (rem - 1)) p.2) (fun r => phi tape r.2))
            ≤ expectedValue (blindQuery st q) (fun p =>
                phi tape p.2 + ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
              expectedValue_mono_of_support fun p hp => (ih p.1 (rem - 1) p.2 (hqSup p hp).1).2
          _ = expectedValue (blindQuery st q) (fun p => phi tape p.2) +
              expectedValue (blindQuery st q) (fun _ => ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
              expectedValue_add _ _ _
          _ ≤ (phi tape st + stepCost tape) + ((rem - 1 : Nat) : ENNReal) * stepCost tape :=
              add_le_add hqExp (expectedValue_le_of_le _ fun _ => le_rfl)
          _ = phi tape st + (rem : ENNReal) * stepCost tape := by
              rw [add_assoc, nat_mul_stepCost_succ rem h1 tape]
    · rw [if_neg h1, blindRunHash_pure']
      exact ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hinv,
        by simp only [expectedValue_pure]; exact le_self_add⟩

private theorem blindInteract_step {α : Type} {mFts mWots : Nat}
    (tape : List GoodDigest) (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ (rem srem : Nat) (st : BlindState mFts mWots),
      BoundInv tape st → srem ≤ st.tapeRest.length →
      (∀ r ∈ support (blindInteract p rem srem st), BoundInv tape r.2) ∧
      expectedValue (blindInteract p rem srem st) (fun r => phi tape r.2 + remCredit tape r.1) ≤
        phi tape st + (rem : ENNReal) * stepCost tape := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st hinv _
    rw [blindInteract_pure']
    exact ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hinv,
      by simp [remCredit]⟩
  | query_bind q k ih =>
    intro rem srem st hinv hlen
    rw [blindInteract_query']
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        dsimp only
        constructor
        · intro r hr
          rw [mem_support_bind_iff] at hr
          rcases hr with ⟨x, _, hrest⟩
          exact (ih x rem srem st hinv hlen).1 r hrest
        · rw [expectedValue_bind]
          exact expectedValue_le_of_le _ fun x => (ih x rem srem st hinv hlen).2
      | inr hq =>
        dsimp only
        by_cases h0 : rem = 0
        · rw [if_pos h0]
          exact ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hinv,
            by simp [remCredit]⟩
        · rw [if_neg h0]
          have h1 : 1 ≤ rem := Nat.pos_of_ne_zero h0
          obtain ⟨hqSup, hqExp⟩ := blindQuery_step hinv hq
          constructor
          · intro r hr
            rw [mem_support_bind_iff] at hr
            rcases hr with ⟨p, hp, hrest⟩
            have hinv' := (hqSup p hp).1
            have hlen' : srem ≤ p.2.tapeRest.length := by rw [(hqSup p hp).2]; exact hlen
            exact (ih p.1 (rem - 1) srem p.2 hinv' hlen').1 r hrest
          · rw [expectedValue_bind]
            calc
              expectedValue (blindQuery st hq) (fun p =>
                  expectedValue (blindInteract (k p.1) (rem - 1) srem p.2)
                    (fun r => phi tape r.2 + remCredit tape r.1))
                ≤ expectedValue (blindQuery st hq) (fun p =>
                    phi tape p.2 + ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
                  expectedValue_mono_of_support fun p hp =>
                    (ih p.1 (rem - 1) srem p.2 (hqSup p hp).1 (by rw [(hqSup p hp).2]; exact hlen)).2
              _ = expectedValue (blindQuery st hq) (fun p => phi tape p.2) +
                  expectedValue (blindQuery st hq) (fun _ => ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
                  expectedValue_add _ _ _
              _ ≤ (phi tape st + stepCost tape) + ((rem - 1 : Nat) : ENNReal) * stepCost tape :=
                  add_le_add hqExp (expectedValue_le_of_le _ fun _ => le_rfl)
              _ = phi tape st + (rem : ENNReal) * stepCost tape := by
                  rw [add_assoc, nat_mul_stepCost_succ rem h1 tape]
    | inr msg =>
      dsimp only
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [if_pos h0]
        exact ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hinv,
          by simp only [expectedValue_pure, remCredit, add_zero]; exact le_self_add⟩
      · rw [if_neg h0]
        have hrem1 : 1 ≤ rem := by omega
        have hsrem1 : 1 ≤ srem := by omega
        have hlen1 : 1 ≤ st.tapeRest.length := le_trans hsrem1 hlen
        obtain ⟨hsSup, hsExp⟩ := blindSignStep_step hinv hlen1
        constructor
        · intro r hr
          rw [mem_support_bind_iff] at hr
          rcases hr with ⟨p, hp, hrest⟩
          have hinv' := (hsSup p hp).1
          have hlen' : srem - 1 ≤ p.2.tapeRest.length :=
            le_trans (Nat.sub_le_sub_right hlen 1) (hsSup p hp).2
          exact (ih p.1 (rem - 1) (srem - 1) p.2 hinv' hlen').1 r hrest
        · rw [expectedValue_bind]
          calc
            expectedValue (blindSignStep st msg) (fun p =>
                expectedValue (blindInteract (k p.1) (rem - 1) (srem - 1) p.2)
                  (fun r => phi tape r.2 + remCredit tape r.1))
              ≤ expectedValue (blindSignStep st msg) (fun p =>
                  phi tape p.2 + ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
                expectedValue_mono_of_support fun p hp =>
                  (ih p.1 (rem - 1) (srem - 1) p.2 (hsSup p hp).1
                    (le_trans (Nat.sub_le_sub_right hlen 1) (hsSup p hp).2)).2
            _ = expectedValue (blindSignStep st msg) (fun p => phi tape p.2) +
                expectedValue (blindSignStep st msg) (fun _ => ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
                expectedValue_add _ _ _
            _ ≤ (phi tape st + stepCost tape) + ((rem - 1 : Nat) : ENNReal) * stepCost tape :=
                add_le_add (hsExp.trans le_self_add) (expectedValue_le_of_le _ fun _ => le_rfl)
            _ = phi tape st + (rem : ENNReal) * stepCost tape := by
                rw [add_assoc, nat_mul_stepCost_succ rem hrem1 tape]

private theorem runBlindGame_step {mFts mWots : Nat}
    (Q : Nat) (adv : Adversary bgs4Sizes)
    {tape : List GoodDigest} (htlen : tape.length = min Q LIFETIME) :
    (∀ st ∈ support (runBlindGame mFts mWots Q adv tape), BoundInv tape st) ∧
    expectedValue (runBlindGame mFts mWots Q adv tape) (phi tape) ≤
      (Q : ENNReal) * stepCost tape := by
  unfold runBlindGame
  constructor
  · intro stF hstF
    simp only [mem_support_bind_iff] at hstF
    rcases hstF with ⟨topNd, _, ⟨res, st1⟩, h1, h2⟩
    have hinv1 := (blindInteract_step tape (adv (nodeLo topNd)) Q (min Q LIFETIME)
      (initBlindState topNd tape) (boundInv_init topNd tape) (by simp [initBlindState, htlen])).1
      (res, st1) h1
    cases res with
    | none =>
      simp only [support_pure, Set.mem_singleton_iff] at h2
      subst h2; exact hinv1
    | some pair =>
      rcases pair with ⟨osig, remAfter⟩
      cases osig with
      | none =>
        simp only [support_pure, Set.mem_singleton_iff] at h2
        subst h2; exact hinv1
      | some forgery =>
        dsimp only at h2
        split_ifs at h2 with hlog
        · simp only [support_pure, Set.mem_singleton_iff] at h2
          subst h2; exact hinv1
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h2
          rcases h2 with ⟨r2, hr2, rfl⟩
          exact (blindRunHash_cut_step tape
            (verifyIdeal (forgery.message, nodeLo topNd, forgery.signature)) remAfter st1 hinv1).1 r2 hr2
  · rw [expectedValue_bind]
    apply expectedValue_le_of_le
    intro topNd
    rw [expectedValue_bind]
    have hinit := blindInteract_step tape (adv (nodeLo topNd)) Q (min Q LIFETIME)
      (initBlindState (mFts := mFts) (mWots := mWots) topNd tape)
      (boundInv_init topNd tape) (by simp [initBlindState, htlen])
    have hpost : ∀ r ∈ support (blindInteract (adv (nodeLo topNd)) Q (min Q LIFETIME)
        (initBlindState (mFts := mFts) (mWots := mWots) topNd tape)),
        expectedValue (match r.1 with
          | some (some forgery, remAfter) =>
              if r.2.log.Contains forgery.message forgery.signature then pure r.2
              else blindRunHash
                (cut (fun _ => 1) (verifyIdeal (forgery.message, nodeLo topNd, forgery.signature)) remAfter)
                r.2 >>= fun p => pure p.2
          | _ => pure r.2) (phi tape) ≤ phi tape r.2 + remCredit tape r.1 := by
      intro ⟨res, st1⟩ hr
      have hinv1 := hinit.1 (res, st1) hr
      cases res with
      | none => simp [remCredit]
      | some pair =>
        rcases pair with ⟨osig, remAfter⟩
        cases osig with
        | none => simp [remCredit]
        | some forgery =>
          dsimp only [remCredit]
          split_ifs with hlog
          · simp only [expectedValue_pure]; exact le_self_add
          · simp only [expectedValue_bind, expectedValue_pure]
            exact (blindRunHash_cut_step tape
              (verifyIdeal (forgery.message, nodeLo topNd, forgery.signature)) remAfter st1 hinv1).2
    calc
      expectedValue (blindInteract (adv (nodeLo topNd)) Q (min Q LIFETIME)
          (initBlindState topNd tape)) _
        ≤ expectedValue (blindInteract (adv (nodeLo topNd)) Q (min Q LIFETIME)
            (initBlindState topNd tape)) (fun r => phi tape r.2 + remCredit tape r.1) :=
          expectedValue_mono_of_support hpost
      _ ≤ phi tape (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) +
          (Q : ENNReal) * stepCost tape := hinit.2
      _ = (Q : ENNReal) * stepCost tape := by rw [phi_init, zero_add]

/-- Final probability bound on the online blind game, symbolic in `mFts`, `mWots`. -/
theorem blind_bound {mFts mWots : Nat}
    (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
      runBlindGame mFts mWots Q adv tape >>= fun st =>
      sampleFullSecrets mFts mWots (allDomain Q adv) >>= fun ωRest =>
        pure (blindBad st (extendSecrets st ωRest))] ≤
    (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  have hD : FullDomain (allDomain Q adv) := fullDomain_allDomain Q adv
  rw [probOutput_bind_eq_expectedValue]
  have hinner : ∀ tape ∈ support (BgsOccupancy.sampleTape (min Q LIFETIME)),
      Pr[= true | runBlindGame mFts mWots Q adv tape >>= fun st =>
        sampleFullSecrets mFts mWots (allDomain Q adv) >>= fun ωRest =>
          pure (blindBad st (extendSecrets st ωRest))] ≤
      (Q : ENNReal) * stepCost tape := by
    intro tape htape
    have htlen : tape.length = min Q LIFETIME := mem_support_sampleTape_length htape
    obtain ⟨hsup, hexp⟩ := runBlindGame_step (mFts := mFts) (mWots := mWots) Q adv htlen
    rw [probOutput_bind_eq_expectedValue]
    exact (expectedValue_mono_of_support fun st hst =>
      terminal_blindBad_le hD (hsup st hst)).trans hexp
  calc
    expectedValue (BgsOccupancy.sampleTape (min Q LIFETIME)) _
      ≤ expectedValue (BgsOccupancy.sampleTape (min Q LIFETIME))
          (fun tape => (Q : ENNReal) * stepCost tape) :=
        expectedValue_mono_of_support hinner
    _ = (Q : ENNReal) * expectedValue (BgsOccupancy.sampleTape (min Q LIFETIME)) stepCost :=
        expectedValue_const_mul _ _ _
    _ = (Q : ENNReal) *
          (expectedValue (BgsOccupancy.sampleTape (min Q LIFETIME))
              (fun _ => (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹) +
           expectedValue (BgsOccupancy.sampleTape (min Q LIFETIME)) coverageDensity) := by
        unfold stepCost
        rw [expectedValue_add]
    _ ≤ (Q : ENNReal) *
          ((3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ + (1 : ENNReal) / 2 ^ 129) := by
        apply mul_le_mul' le_rfl
        exact add_le_add
          (expectedValue_le_of_le _ fun _ => le_rfl)
          (BgsOccupancy.expected_coverageDensity_le (min Q LIFETIME) (Nat.min_le_right Q LIFETIME))
    _ = (Q : ENNReal) * ((4 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹) := by
        congr 1
        rw [one_div]
        ring
    _ = (Q : ENNReal) / 2 ^ SECURITY_BITS := by
        rw [four_mul_inv_pow129_eq_inv_securityBits, div_eq_mul_inv]

/-- **Main Ideal Strong-Unforgeability Theorem for Wave B (`Bgs4_S1_H37_b0_2998`)**:
    Any adaptive adversary making at most `Q ≥ 1` total hash calls (honest signing/verification
    calls included) succeeds in forging with probability at most `Q / 2 ^ 127`. -/
theorem ideal_secure : IdealSecure (sizes := bgs4Sizes) idealProgram := by
  intro adv Q _hQ
  exact (real_le_trimmed adv Q).trans
    ((trimmed_le_detached_shared adv Q).trans
      ((detached_le_blind adv Q).trans (blind_bound adv Q)))

end ShrincsGolfCandidate.Bgs4.Security.BlindBound
