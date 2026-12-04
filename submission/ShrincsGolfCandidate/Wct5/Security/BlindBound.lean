import ShrincsGolfCandidate.Wct5.Security.BlindGame

/-!
# Final Probability Bound for the Online Blind Simulator (`BlindBound.lean`)

Proves the online potential bound on `runBlindGame` and exports the top-level ideal
strong-unforgeability theorem for `WCT5-H43`:
  `ideal_secure : IdealSecure (sizes := wct5Sizes) idealProgram`.

Proof architecture:
1. Elementary ENNReal arithmetic, list/expectation helpers, and exact uniform bitvector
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
   `WctOccupancy.expected_coverageDensity_le` (`≤ 1 / 2^129`) to obtain
   `Q * (4 / 2^129) = Q / 2 ^ SECURITY_BITS`.
-/

namespace ShrincsGolfCandidate.Wct5.Security.BlindBound

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Security.FiniteTable
open ShrincsGolfCandidate.Wct5.Security.WctOccupancy
open ShrincsGolfCandidate.Wct5.Security.Circuit
open ShrincsGolfCandidate.Wct5.Security.BlindGame
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000

attribute [local irreducible] M_FTS M_WOTS LIFETIME treehashM searchLoop sampleVec firstSome patchAt
  wctUnrankA wctUnrankB wctUnrankFun nHt sampleValidWots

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

private theorem inv_pow256_le_inv_pow129 :
    ((2 ^ 256 : ENNReal))⁻¹ ≤ ((2 ^ 129 : ENNReal))⁻¹ := by
  have h : (2 ^ 129 : ENNReal) ≤ 2 ^ 256 := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 129 ≤ 256)
  exact ENNReal.inv_le_inv.mpr h

private theorem wots_hit_plus_site256_le :
    ((3 * (2 ^ 127 - 1) : Nat) : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ + ((2 ^ 256 : ENNReal))⁻¹ ≤
      (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by
  have hnum : (((3 * (2 ^ 127 - 1) : Nat) : ENNReal) + 1) ≤ (3 * 2 ^ 127 : ENNReal) := by
    have hnat : 3 * (2 ^ 127 - 1) + 1 ≤ 3 * 2 ^ 127 := by
      have : 1 ≤ 2 ^ 127 := Nat.one_le_pow _ _ (by decide)
      omega
    exact_mod_cast hnat
  have hpow : (2 ^ 256 : ENNReal) = 2 ^ 127 * 2 ^ 129 := by rw [← pow_add]
  calc
    ((3 * (2 ^ 127 - 1) : Nat) : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ + ((2 ^ 256 : ENNReal))⁻¹
      = (((3 * (2 ^ 127 - 1) : Nat) : ENNReal) + 1) * ((2 ^ 256 : ENNReal))⁻¹ := by ring
    _ ≤ (3 * 2 ^ 127 : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ := mul_le_mul' hnum le_rfl
    _ = (3 : ENNReal) * (2 ^ 127 * ((2 ^ 127 : ENNReal)⁻¹ * ((2 ^ 129 : ENNReal))⁻¹)) := by
        rw [hpow, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]; ring
    _ = (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by
        rw [← mul_assoc (2 ^ 127 : ENNReal), ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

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

private def splitNodeLo : Node ≃ BitVec 128 × BitVec 1 where
  toFun nd := (nodeLo nd, nd.extractLsb' 128 1)
  invFun p := p.2 ++ p.1
  left_inv nd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeLo, BitVec.getLsbD_append]
    by_cases h128 : i < 128
    · simp [h128]
    · simp [h128, show i - 128 < 1 by omega, show 128 + (i - 128) = i by omega]
  right_inv p := by
    rcases p with ⟨lo, hi⟩
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq; intro i hi'
      unfold nodeLo
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi']
    · apply BitVec.eq_of_getLsbD_eq; intro i hi'
      have hi0 : i = 0 := by omega
      subst hi0
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp

private theorem probEvent_uniform_nodeLo_eq (v : BitVec 128) :
    Pr[fun nd : Node => v = nodeLo nd | ($ᵗ Node : ProbComp Node)] =
      ((2 ^ 128 : ENNReal))⁻¹ := by
  rw [probEvent_eq_tsum_ite]
  simp_rw [probOutput_uniformSample, card_bitVec_any 129]
  rw [← Equiv.tsum_eq splitNodeLo.symm, ENNReal.tsum_prod']
  have hsymm : ∀ lo (hi : BitVec 1), nodeLo (splitNodeLo.symm (lo, hi)) = lo := fun lo hi =>
    congrArg Prod.fst (splitNodeLo.apply_symm_apply (lo, hi))
  simp_rw [hsymm]
  rw [tsum_eq_single v (fun lo hne => ENNReal.tsum_eq_zero.mpr fun hi => by simp [Ne.symm hne])]
  simp only [↓reduceIte, tsum_fintype, Finset.sum_const, Finset.card_univ, card_bitVec_any 1,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 ^ 129 : ENNReal) = 2 ^ 1 * 2 ^ 128 := by rw [← pow_add]
  rw [hpow, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

private theorem probEvent_uniform_combineSiteAns_eq (v : BitVec 256) :
    expectedValue ($ᵗ Node : ProbComp Node) (fun nd =>
      expectedValue ($ᵗ BitVec 127 : ProbComp (BitVec 127)) (fun nh =>
        if v = combineSiteAns nd nh then (1 : ENNReal) else 0)) =
      ((2 ^ 256 : ENNReal))⁻¹ := by
  simp_rw [expectedValue_ite_one, probEvent_eq_tsum_ite, probOutput_uniformSample, card_bitVec_any 127]
  rw [expectedValue_def]
  simp_rw [probOutput_uniformSample, card_bitVec_any 129]
  have hvEq : combineSiteAns (splitSiteAns v).1 (splitSiteAns v).2 = v := splitSiteAns.symm_apply_apply v
  rw [tsum_eq_single (splitSiteAns v).1]
  · rw [tsum_eq_single (splitSiteAns v).2]
    · rw [hvEq, if_pos rfl]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← pow_add]
    · intro nh hne
      rw [if_neg (fun heq => hne (by
        have h := congrArg (fun x => (splitSiteAns x).2) heq
        change (splitSiteAns v).2 = (splitSiteAns (splitSiteAns.symm ((splitSiteAns v).1, nh))).2 at h
        rw [splitSiteAns.apply_symm_apply] at h; exact h.symm))]
  · intro nd hne
    have hz : (∑' nh : BitVec 127, if v = combineSiteAns nd nh then ((2 ^ 127 : Nat) : ENNReal)⁻¹ else 0) = 0 := by
      refine ENNReal.tsum_eq_zero.mpr fun nh => ?_
      rw [if_neg (fun heq => hne (by
        have h := congrArg (fun x => (splitSiteAns x).1) heq
        change (splitSiteAns v).1 = (splitSiteAns (splitSiteAns.symm (nd, nh))).1 at h
        rw [splitSiteAns.apply_symm_apply] at h; exact h.symm))]
    rw [hz, mul_zero]

private theorem probEvent_uniform_decodeWots_eq (l : Nat) (tgt : WotsDigits) (hv : isValidWots l tgt) :
    Pr[fun y : BitVec 256 => decodeWots l y = some tgt | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((3 * (2 ^ 127 - 1) : Nat) : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ := by
  rw [probEvent_eq_tsum_ite]
  simp_rw [probOutput_uniformSample, card_bitVec_any 256]
  rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Codebook.card_decodeWots_eq_some l tgt hv]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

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

private theorem expectedValue_sampleFn_apply_le {α β : Type} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (dflt : β) (m : ProbComp β)
    (a : α) (ha : a ∈ L) (f : β → ENNReal) :
    expectedValue (sampleFn L dflt m) (fun g => f (g a)) ≤ expectedValue m f := by
  have heq : expectedValue (sampleFn L dflt m) (fun g => f (g a)) =
      expectedValue (m >>= fun v => sampleFn (L.erase a) dflt m >>= fun g => pure (Function.update g a v))
        (fun g => f (g a)) := by
    simp only [expectedValue_def]
    apply tsum_congr; intro g
    rw [← probOutput_evalSPMF, sampleFn_erase L hnd dflt m a ha, probOutput_evalSPMF]
  rw [heq, expectedValue_bind]
  apply expectedValue_mono; intro v
  rw [expectedValue_bind]
  apply expectedValue_le_of_le; intro g
  simp only [expectedValue_pure, Function.update_self, le_rfl]

private theorem hMsgCovered_mono {h1 h2 : List GoodDigest}
    (hsub : ∀ gd ∈ h1, gd ∈ h2) {y : BitVec 256} (hc : hMsgCovered h1 y) :
    hMsgCovered h2 y := by
  unfold hMsgCovered at hc ⊢
  cases hdec : decodeHMsg y with
  | none => rw [hdec] at hc; exact hc
  | some gd =>
    rw [hdec] at hc
    intro j i
    rcases hc j i with ⟨x, hxMem, hx1, hle⟩
    rw [List.mem_map] at hxMem
    rcases hxMem with ⟨gd', hgd'Filt, rfl⟩
    rw [List.mem_filter] at hgd'Filt
    refine ⟨gd'.2 j, ?_, hx1, hle⟩
    rw [List.mem_map]
    exact ⟨gd', List.mem_filter.mpr ⟨hsub gd' hgd'Filt.1, hgd'Filt.2⟩, rfl⟩

private theorem mem_support_sampleTape_length :
    ∀ {n : Nat} {tape : List GoodDigest}, tape ∈ support (WctOccupancy.sampleTape n) → tape.length = n
  | 0, tape, h => by
    simp only [WctOccupancy.sampleTape, support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | n + 1, tape, h => by
    simp only [WctOccupancy.sampleTape, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨_, _, xs, hxs, rfl⟩
    simp [mem_support_sampleTape_length hxs]

/-! ### 2. Marginal Hit Probability of `PendingGuess` under `sampleFullSecrets` -/

/-- Weight of a single pending guess against an unsampled secret (`2⁻¹²⁸`, `2⁻¹²⁹`, or `2⁻²⁵⁶`). -/
noncomputable def guessWeight : PendingGuess → ENNReal
  | .skSeed _  => ((2 ^ 128 : ENNReal))⁻¹
  | .skPrf _   => ((2 ^ 128 : ENNReal))⁻¹
  | .seed _ _  => ((2 ^ 128 : ENNReal))⁻¹
  | .site128 _ _ => ((2 ^ 128 : ENNReal))⁻¹
  | .site129 _ _ => ((2 ^ 129 : ENNReal))⁻¹
  | .site256 _ _ => ((2 ^ 256 : ENNReal))⁻¹
  | .rLo _ _   => ((2 ^ 128 : ENNReal))⁻¹

private theorem probEvent_pendingHit_extendSecrets_le {mFts mWots : Nat} {D : Finset Query}
    (hD : FullDomain D) (st : BlindState mFts mWots) (g : PendingGuess)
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
  | site128 s v =>
    have hnone : st.nvMap s = none := hu.1
    unfold sampleFullSecrets sampleFullSecretsForSk
    apply probEvent_bind_le_of_le; intro _sk
    apply probEvent_bind_le_of_le; intro _sv
    refine (probEvent_bind_le_probEvent _ _ _ (fun nv => v = nodeLo (nv s)) ?_).trans ?_
    · intro nv
      apply probEvent_bind_le_of_le; intro _nh
      apply probEvent_bind_le_of_le; intro _rLo
      apply probEvent_bind_le_of_le; intro _rHi
      apply probEvent_bind_le_of_le; intro _fts
      apply probEvent_bind_le_of_le; intro _wots
      simp only [probEvent_pure, pendingHit, extendSecrets, hnone, Option.getD_none,
        decide_eq_true_eq]
      exact le_rfl
    · exact (probEvent_sampleFn_apply_le _ (listSite_nodup D) 0 _ s (hD.site s) (fun nd => v = nodeLo nd)).trans
        (probEvent_uniform_nodeLo_eq v).le
  | site129 s v =>
    have hnone : st.nvMap s = none := hu.1
    unfold sampleFullSecrets sampleFullSecretsForSk
    apply probEvent_bind_le_of_le; intro _sk
    apply probEvent_bind_le_of_le; intro _sv
    refine (probEvent_bind_le_probEvent _ _ _ (fun nv => v = nv s) ?_).trans ?_
    · intro nv
      apply probEvent_bind_le_of_le; intro _nh
      apply probEvent_bind_le_of_le; intro _rLo
      apply probEvent_bind_le_of_le; intro _rHi
      apply probEvent_bind_le_of_le; intro _fts
      apply probEvent_bind_le_of_le; intro _wots
      simp only [probEvent_pure, pendingHit, extendSecrets, hnone, Option.getD_none,
        decide_eq_true_eq]
      exact le_rfl
    · exact (probEvent_sampleFn_apply_le _ (listSite_nodup D) 0 _ s (hD.site s) (fun nd => v = nd)).trans
        (probEvent_uniform_eq_bitVec 129 v).le
  | site256 s v =>
    have hnvNone : st.nvMap s = none := hu.1
    have hnhNone : st.nhMap s = none := hu.2.1
    unfold sampleFullSecrets sampleFullSecretsForSk
    apply probEvent_bind_le_of_le; intro _sk
    apply probEvent_bind_le_of_le; intro _sv
    rw [probEvent_bind_eq_expectedValue]
    calc
      expectedValue (sampleFn (listSite D) 0 ($ᵗ Node)) _
        ≤ expectedValue (sampleFn (listSite D) 0 ($ᵗ Node))
            (fun nv => Pr[fun nh => v = combineSiteAns (nv s) nh | ($ᵗ BitVec 127 : ProbComp (BitVec 127))]) := by
          apply expectedValue_mono; intro nv
          refine (probEvent_bind_le_probEvent _ _ _ (fun nh => v = combineSiteAns (nv s) (nh s)) ?_).trans ?_
          · intro nh
            apply probEvent_bind_le_of_le; intro _rLo
            apply probEvent_bind_le_of_le; intro _rHi
            apply probEvent_bind_le_of_le; intro _fts
            apply probEvent_bind_le_of_le; intro _wots
            simp only [probEvent_pure, pendingHit, extendSecrets, siteFull, hnvNone, hnhNone,
              Option.getD_none, decide_eq_true_eq]
            exact le_rfl
          · exact probEvent_sampleFn_apply_le _ (listSite_nodup D) 0 _ s (hD.site s)
              (fun h => v = combineSiteAns (nv s) h)
      _ ≤ expectedValue ($ᵗ Node : ProbComp Node)
            (fun nd => Pr[fun nh => v = combineSiteAns nd nh | ($ᵗ BitVec 127 : ProbComp (BitVec 127))]) :=
          expectedValue_sampleFn_apply_le _ (listSite_nodup D) 0 _ s (hD.site s)
            (fun nd => Pr[fun nh => v = combineSiteAns nd nh | ($ᵗ BitVec 127 : ProbComp (BitVec 127))])
      _ = ((2 ^ 256 : ENNReal))⁻¹ := by
          simp_rw [← expectedValue_ite_one]
          exact probEvent_uniform_combineSiteAns_eq v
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

noncomputable def phi {mFts mWots : Nat} (tape : List GoodDigest) (st : BlindState mFts mWots) : ENNReal :=
  (if st.badNonTag3 = true then (1 : ENNReal) else 0) +
  tag3Sum tape st.tag3Ans +
  pendSum st.pending

noncomputable def stepCost (tape : List GoodDigest) : ENNReal :=
  (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ + coverageDensity tape

noncomputable def remCredit {α : Type} (tape : List GoodDigest) : Option (α × Nat) → ENNReal
  | some (_, remAfter) => (remAfter : ENNReal) * stepCost tape
  | none => 0

/-- Self-inductive state invariant maintained throughout `runBlindGame` for a fixed `tape`. -/
structure BoundInv {mFts mWots : Nat} (tape : List GoodDigest) (st : BlindState mFts mWots) : Prop where
  hcons : SignedConsistent st.sd st.sw
  hsv : ∀ sd, (st.svMap sd).isSome = true → Disclosed st.sd st.sw (.inl sd)
  hnv : ∀ s, (st.nvMap s).isSome = true ↔ Disclosed st.sd st.sw (.inr s)
  hnh : ∀ s, (st.nhMap s).isSome = true → (st.nvMap s).isSome = true
  hrLo : ∀ m, (st.rLoMap m).isSome = true → m ∈ st.signedMsgs
  hwotsTgtValid : ∀ w tgt, st.wotsTgtMap w = some tgt → isValidWots w.l.val tgt
  hwotsSigned : ∀ w ctr0 cw0, st.sw w = some (ctr0, cw0) →
    ∃ raw, st.wotsRawMap w = some raw ∧ firstSome (decodeWots w.l.val) mWots raw = some (ctr0, cw0)
  hpending : ∀ g ∈ st.pending, PendingUnsampled st g
  htapeRest : ∀ gd ∈ st.tapeRest, gd ∈ tape
  hftsTape : ∀ m raw ctr gd, st.ftsMap m = some raw →
    firstSome decodeHMsg mFts raw = some (ctr, gd) → gd ∈ tape
  hsdTape : ∀ gd ∈ st.sd, gd ∈ tape

private theorem pendingUnsampled_congr {mFts mWots : Nat} {st1 st2 : BlindState mFts mWots}
    (hsv : st1.svMap = st2.svMap) (hnv : st1.nvMap = st2.nvMap)
    (hnh : st1.nhMap = st2.nhMap) (hrLo : st1.rLoMap = st2.rLoMap)
    {g : PendingGuess} (h : PendingUnsampled st1 g) : PendingUnsampled st2 g := by
  cases g with
  | skSeed _ => trivial
  | skPrf _ => trivial
  | seed sd _ => simpa [PendingUnsampled, hsv] using h
  | site128 s _ => simpa [PendingUnsampled, hnv] using h
  | site129 s _ => simpa [PendingUnsampled, hnv] using h
  | site256 s _ => simpa [PendingUnsampled, hnv, hnh] using h
  | rLo m _ => simpa [PendingUnsampled, hrLo] using h

private theorem boundInv_of_fields {mFts mWots : Nat} {tape : List GoodDigest}
    {st1 st2 : BlindState mFts mWots} (h : BoundInv tape st1)
    (hsv : st2.svMap = st1.svMap) (hnv : st2.nvMap = st1.nvMap)
    (hnh : st2.nhMap = st1.nhMap) (hrLo : st2.rLoMap = st1.rLoMap)
    (hfts : st2.ftsMap = st1.ftsMap) (hwt : st2.wotsTgtMap = st1.wotsTgtMap)
    (hw : st2.wotsRawMap = st1.wotsRawMap) (hsd : st2.sd = st1.sd)
    (hsw : st2.sw = st1.sw) (hsm : st2.signedMsgs = st1.signedMsgs)
    (ht : st2.tapeRest = st1.tapeRest) (hp : st2.pending = st1.pending) :
    BoundInv tape st2 := by
  refine ⟨hsd ▸ hsw ▸ h.hcons, fun sd hs => hsd ▸ hsw ▸ h.hsv sd (hsv ▸ hs),
    fun s => by rw [hnv, hsd, hsw]; exact h.hnv s,
    fun s hs => hnv ▸ h.hnh s (hnh ▸ hs),
    fun m hm => hsm ▸ h.hrLo m (hrLo ▸ hm),
    fun w tgt htgt => h.hwotsTgtValid w tgt (hwt ▸ htgt),
    fun w c cw hs => hw ▸ h.hwotsSigned w c cw (hsw ▸ hs),
    fun g hg => pendingUnsampled_congr hsv.symm hnv.symm hnh.symm hrLo.symm (h.hpending g (hp ▸ hg)),
    fun gd hgd => h.htapeRest gd (ht ▸ hgd),
    fun m r c gd hm hf => h.hftsTape m r c gd (hfts ▸ hm) hf,
    fun gd hgd => h.hsdTape gd (hsd ▸ hgd)⟩

private theorem boundInv_init {mFts mWots : Nat} (topNd : Node) (tape : List GoodDigest) :
    BoundInv tape (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) := by
  have hi := blindInv_init (mFts := mFts) (mWots := mWots) topNd tape
  refine ⟨hi.hcons, fun sd h => (hi.hsv sd).mp h, hi.hnv, hi.hnh,
    fun m h => (hi.hrLo m).mp h, hi.hwotsTgtValid, ?_, ?_, ?_, ?_, ?_⟩
  · intro w ctr0 cw0 h; cases h
  · intro g hg; cases hg
  · intro gd hgd; exact hgd
  · intro m raw ctr gd h _; cases h
  · intro gd hgd; cases hgd

private theorem phi_init {mFts mWots : Nat} (topNd : Node) (tape : List GoodDigest) :
    phi tape (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) = 0 := by
  simp [phi, tag3Sum, pendSum, initBlindState]

private theorem terminal_blindBad_le {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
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
          have hcovT : hMsgCovered tape y := hMsgCovered_mono hinv.hsdTape (of_decide_eq_true hyCov)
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

private theorem revealSeed_expected_phi_le {mFts mWots : Nat} (tape : List GoodDigest)
    (st : BlindState mFts mWots) (sd : Seed) :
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
          | site128 s v => simp [keep, p, expectedValue_zero]
          | site129 s v => simp [keep, p, expectedValue_zero]
          | site256 s v => simp [keep, p, expectedValue_zero]
          | rLo m v => simp [keep, p, expectedValue_zero]

private theorem revealSite_expected_phi_le {mFts mWots : Nat} (tape : List GoodDigest)
    (st : BlindState mFts mWots) (s : Site) :
    expectedValue (revealSite st s) (phi tape) ≤ phi tape st := by
  unfold revealSite
  cases h : st.nvMap s with
  | some _ => simp
  | none =>
    cases hk : siteKind s with
    | b128 =>
      simp only [expectedValue_bind, expectedValue_pure]
      let p : Node → PendingGuess → Bool := fun nd g =>
        match g with
        | .site128 s' v => decide (s' = s ∧ v = nodeLo nd)
        | _ => false
      let keep : PendingGuess → Bool := fun g =>
        match g with
        | .site128 s' _ => decide (s' ≠ s)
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
        unfold phi; dsimp only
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
        _ = phi tape st := by
            unfold phi pendSum
            congr 1; congr 1
            apply List.map_congr_left; intro g _
            cases g with
            | site128 s' v =>
              by_cases he : s' = s
              · subst he
                simp only [keep, p, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                  ↓reduceIte, true_and, zero_add, decide_eq_true_eq]
                rw [expectedValue_ite_one, probEvent_uniform_nodeLo_eq v]
                rfl
              · simp only [keep, p, ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte,
                  false_and, decide_false, Bool.false_eq_true, expectedValue_zero, add_zero]
            | skSeed _ => simp [keep, p, expectedValue_zero]
            | skPrf _ => simp [keep, p, expectedValue_zero]
            | seed _ _ => simp [keep, p, expectedValue_zero]
            | site129 _ _ => simp [keep, p, expectedValue_zero]
            | site256 _ _ => simp [keep, p, expectedValue_zero]
            | rLo _ _ => simp [keep, p, expectedValue_zero]
    | b129 =>
      simp only [expectedValue_bind, expectedValue_pure]
      let p : Node → PendingGuess → Bool := fun nd g =>
        match g with
        | .site129 s' v => decide (s' = s ∧ v = nd)
        | _ => false
      let keep : PendingGuess → Bool := fun g =>
        match g with
        | .site129 s' _ => decide (s' ≠ s)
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
        unfold phi; dsimp only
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
        _ = phi tape st := by
            unfold phi pendSum
            congr 1; congr 1
            apply List.map_congr_left; intro g _
            cases g with
            | site129 s' v =>
              by_cases he : s' = s
              · subst he
                simp only [keep, p, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                  ↓reduceIte, true_and, zero_add, decide_eq_true_eq]
                rw [expectedValue_ite_one, probEvent_uniform_eq_bitVec 129 v]
                rfl
              · simp only [keep, p, ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte,
                  false_and, decide_false, Bool.false_eq_true, expectedValue_zero, add_zero]
            | skSeed _ => simp [keep, p, expectedValue_zero]
            | skPrf _ => simp [keep, p, expectedValue_zero]
            | seed _ _ => simp [keep, p, expectedValue_zero]
            | site128 _ _ => simp [keep, p, expectedValue_zero]
            | site256 _ _ => simp [keep, p, expectedValue_zero]
            | rLo _ _ => simp [keep, p, expectedValue_zero]
    | b256 =>
      simp only [expectedValue_bind, expectedValue_pure]
      let p : Node → BitVec 127 → PendingGuess → Bool := fun nd nh g =>
        match g with
        | .site256 s' v => decide (s' = s ∧ v = combineSiteAns nd nh)
        | _ => false
      let keep : PendingGuess → Bool := fun g =>
        match g with
        | .site256 s' _ => decide (s' ≠ s)
        | _ => true
      have hpt : ∀ (nd : Node) (nh : BitVec 127),
          phi tape { st with
            nvMap := Function.update st.nvMap s (some nd)
            nhMap := Function.update st.nhMap s (some nh)
            badNonTag3 := st.badNonTag3 || st.pending.any (p nd nh)
            pending := st.pending.filter keep } ≤
          ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
            pendSum (st.pending.filter keep)) +
          (st.pending.map fun g => if p nd nh g = true then (1 : ENNReal) else 0).sum := by
        intro nd nh
        unfold phi; dsimp only
        have h1 := ite_or_le_add st.badNonTag3 (st.pending.any (p nd nh))
        have h2 := ite_any_le_sum_map st.pending (p nd nh)
        calc
          (if (st.badNonTag3 || st.pending.any (p nd nh)) = true then (1 : ENNReal) else 0) +
              tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep)
            ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
                (if st.pending.any (p nd nh) = true then (1 : ENNReal) else 0)) +
              tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep) := by gcongr
          _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
                (st.pending.map fun g => if p nd nh g = true then (1 : ENNReal) else 0).sum) +
              tag3Sum tape st.tag3Ans + pendSum (st.pending.filter keep) := by gcongr
          _ = ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                pendSum (st.pending.filter keep)) +
              (st.pending.map fun g => if p nd nh g = true then (1 : ENNReal) else 0).sum := by ac_rfl
      calc
        expectedValue ($ᵗ Node : ProbComp Node) (fun nd =>
            expectedValue ($ᵗ BitVec 127 : ProbComp (BitVec 127)) _)
          ≤ expectedValue ($ᵗ Node : ProbComp Node) (fun nd =>
              ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                pendSum (st.pending.filter keep)) +
              (st.pending.map fun g =>
                expectedValue ($ᵗ BitVec 127 : ProbComp (BitVec 127))
                  (fun nh => if p nd nh g = true then (1 : ENNReal) else 0)).sum) := by
            apply expectedValue_mono; intro nd
            calc
              expectedValue ($ᵗ BitVec 127 : ProbComp (BitVec 127)) _
                ≤ expectedValue ($ᵗ BitVec 127 : ProbComp (BitVec 127)) (fun nh =>
                    ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                      pendSum (st.pending.filter keep)) +
                    (st.pending.map fun g => if p nd nh g = true then (1 : ENNReal) else 0).sum) :=
                  expectedValue_mono _ (hpt nd)
              _ = expectedValue ($ᵗ BitVec 127 : ProbComp (BitVec 127)) (fun _ =>
                    (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                      pendSum (st.pending.filter keep)) +
                  (st.pending.map fun g =>
                    expectedValue ($ᵗ BitVec 127 : ProbComp (BitVec 127))
                      (fun nh => if p nd nh g = true then (1 : ENNReal) else 0)).sum := by
                  rw [expectedValue_add, expectedValue_list_sum]
              _ ≤ _ := add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl
        _ = expectedValue ($ᵗ Node : ProbComp Node) (fun _ =>
              (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                pendSum (st.pending.filter keep)) +
            (st.pending.map fun g =>
              expectedValue ($ᵗ Node : ProbComp Node) (fun nd =>
                expectedValue ($ᵗ BitVec 127 : ProbComp (BitVec 127))
                  (fun nh => if p nd nh g = true then (1 : ENNReal) else 0))).sum := by
            rw [expectedValue_add, expectedValue_list_sum]
        _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum (st.pending.filter keep)) +
            (st.pending.map fun g =>
              expectedValue ($ᵗ Node : ProbComp Node) (fun nd =>
                expectedValue ($ᵗ BitVec 127 : ProbComp (BitVec 127))
                  (fun nh => if p nd nh g = true then (1 : ENNReal) else 0))).sum :=
            add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl
        _ = (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
            (st.pending.map fun g =>
              (if keep g = true then guessWeight g else 0) +
              expectedValue ($ᵗ Node : ProbComp Node) (fun nd =>
                expectedValue ($ᵗ BitVec 127 : ProbComp (BitVec 127))
                  (fun nh => if p nd nh g = true then (1 : ENNReal) else 0))).sum := by
            rw [add_assoc, pendSum, sum_map_filter_eq, ← sum_map_add]
        _ = phi tape st := by
            unfold phi pendSum
            congr 1; congr 1
            apply List.map_congr_left; intro g _
            cases g with
            | site256 s' v =>
              by_cases he : s' = s
              · subst he
                simp only [keep, p, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                  ↓reduceIte, true_and, zero_add, decide_eq_true_eq]
                exact probEvent_uniform_combineSiteAns_eq v
              · simp only [keep, p, ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte,
                  false_and, decide_false, Bool.false_eq_true, expectedValue_zero, add_zero]
            | skSeed _ => simp [keep, p, expectedValue_zero]
            | skPrf _ => simp [keep, p, expectedValue_zero]
            | seed _ _ => simp [keep, p, expectedValue_zero]
            | site128 _ _ => simp [keep, p, expectedValue_zero]
            | site129 _ _ => simp [keep, p, expectedValue_zero]
            | rLo _ _ => simp [keep, p, expectedValue_zero]

private theorem revealRLo_expected_phi_le {mFts mWots : Nat} (tape : List GoodDigest)
    (st : BlindState mFts mWots) (msg : Message) :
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
          | skSeed _ => simp [keep, p, expectedValue_zero]
          | skPrf _ => simp [keep, p, expectedValue_zero]
          | seed _ _ => simp [keep, p, expectedValue_zero]
          | site128 _ _ => simp [keep, p, expectedValue_zero]
          | site129 _ _ => simp [keep, p, expectedValue_zero]
          | site256 _ _ => simp [keep, p, expectedValue_zero]

private theorem revealLabel_expected_phi_le {mFts mWots : Nat} (tape : List GoodDigest)
    (st : BlindState mFts mWots) (u : Label) :
    expectedValue (revealLabel st u) (phi tape) ≤ phi tape st := by
  cases u with
  | inl sd => exact revealSeed_expected_phi_le tape st sd
  | inr s => exact revealSite_expected_phi_le tape st s

private theorem revealLabels_expected_phi_le {mFts mWots : Nat} (tape : List GoodDigest) :
    ∀ (L : List Label) (st : BlindState mFts mWots),
      expectedValue (revealLabels st L) (phi tape) ≤ phi tape st
  | [], st => by simp [revealLabels]
  | u :: rest, st => by
    unfold revealLabels
    rw [expectedValue_bind]
    exact (expectedValue_mono _ fun st' => revealLabels_expected_phi_le tape rest st').trans
      (revealLabel_expected_phi_le tape st u)

/-- Support preservation for `revealSeed`. -/
private theorem revealSeed_support {mFts mWots : Nat} {st st' : BlindState mFts mWots} {sd : Seed}
    (hp : ∀ g ∈ st.pending, PendingUnsampled st g)
    (hmem : st' ∈ support (revealSeed st sd)) :
    (∀ g ∈ st'.pending, PendingUnsampled st' g) ∧
    (∀ sd', (st'.svMap sd').isSome = true → (st.svMap sd').isSome = true ∨ sd' = sd) ∧
    st'.nvMap = st.nvMap ∧ st'.nhMap = st.nhMap ∧ st'.rLoMap = st.rLoMap ∧
    st'.ftsMap = st.ftsMap ∧ st'.wotsTgtMap = st.wotsTgtMap ∧ st'.wotsRawMap = st.wotsRawMap ∧
    st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.signedMsgs = st.signedMsgs ∧ st'.tapeRest = st.tapeRest := by
  unfold revealSeed at hmem
  cases h : st.svMap sd with
  | some _ =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hp, fun _ hs => Or.inl hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨x, _, rfl⟩
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro g hg
      rw [List.mem_filter] at hg
      have hu := hp g hg.1
      cases g with
      | skSeed _ => trivial
      | skPrf _ => trivial
      | seed sd' _ =>
        have hne : sd' ≠ sd := of_decide_eq_true hg.2
        simpa [PendingUnsampled, Function.update_of_ne hne] using hu
      | site128 _ _ => exact hu
      | site129 _ _ => exact hu
      | site256 _ _ => exact hu
      | rLo _ _ => exact hu
    · intro sd' hs
      by_cases he : sd' = sd
      · exact Or.inr he
      · left; simpa [Function.update_of_ne he] using hs

/-- Support preservation for `revealSite`. -/
private theorem revealSite_support {mFts mWots : Nat} {st st' : BlindState mFts mWots} {s : Site}
    (hnh : ∀ s', (st.nhMap s').isSome = true → (st.nvMap s').isSome = true)
    (hp : ∀ g ∈ st.pending, PendingUnsampled st g)
    (hmem : st' ∈ support (revealSite st s)) :
    (∀ g ∈ st'.pending, PendingUnsampled st' g) ∧
    (∀ s', (st'.nvMap s').isSome = true ↔ (st.nvMap s').isSome = true ∨ s' = s) ∧
    (∀ s', (st'.nhMap s').isSome = true → (st'.nvMap s').isSome = true) ∧
    st'.svMap = st.svMap ∧ st'.rLoMap = st.rLoMap ∧ st'.ftsMap = st.ftsMap ∧
    st'.wotsTgtMap = st.wotsTgtMap ∧ st'.wotsRawMap = st.wotsRawMap ∧ st'.sd = st.sd ∧
    st'.sw = st.sw ∧ st'.signedMsgs = st.signedMsgs ∧ st'.tapeRest = st.tapeRest := by
  unfold revealSite at hmem
  cases h : st.nvMap s with
  | some _ =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    refine ⟨hp, fun s' => ⟨Or.inl, fun hs => hs.elim id fun he => by subst he; simp [h]⟩, hnh,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    cases hk : siteKind s with
    | b128 =>
      rw [hk] at hmem
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨nd, _, rfl⟩
      refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · intro g hg
        rw [List.mem_filter] at hg
        have hu := hp g hg.1
        cases g with
        | skSeed _ => trivial
        | skPrf _ => trivial
        | seed _ _ => exact hu
        | site128 s' _ =>
          have hne : s' ≠ s := of_decide_eq_true hg.2
          exact ⟨by simpa [Function.update_of_ne hne] using hu.1, hu.2⟩
        | site129 s' _ =>
          have hne : s' ≠ s := fun he => by subst he; dsimp only [PendingUnsampled] at hu; rw [hk] at hu; cases hu.2
          exact ⟨by simpa [Function.update_of_ne hne] using hu.1, hu.2⟩
        | site256 s' _ =>
          have hne : s' ≠ s := fun he => by subst he; dsimp only [PendingUnsampled] at hu; rw [hk] at hu; cases hu.2.2
          exact ⟨by simpa [Function.update_of_ne hne] using hu.1, hu.2.1, hu.2.2⟩
        | rLo _ _ => exact hu
      · intro s'
        by_cases he : s' = s
        · subst he; simp
        · simp [he]
      · intro s' hs
        by_cases he : s' = s
        · subst he; simp
        · simpa [Function.update_of_ne he] using hnh s' hs
    | b129 =>
      rw [hk] at hmem
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨nd, _, rfl⟩
      refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · intro g hg
        rw [List.mem_filter] at hg
        have hu := hp g hg.1
        cases g with
        | skSeed _ => trivial
        | skPrf _ => trivial
        | seed _ _ => exact hu
        | site128 s' _ =>
          have hne : s' ≠ s := fun he => by subst he; dsimp only [PendingUnsampled] at hu; rw [hk] at hu; cases hu.2
          exact ⟨by simpa [Function.update_of_ne hne] using hu.1, hu.2⟩
        | site129 s' _ =>
          have hne : s' ≠ s := of_decide_eq_true hg.2
          exact ⟨by simpa [Function.update_of_ne hne] using hu.1, hu.2⟩
        | site256 s' _ =>
          have hne : s' ≠ s := fun he => by subst he; dsimp only [PendingUnsampled] at hu; rw [hk] at hu; cases hu.2.2
          exact ⟨by simpa [Function.update_of_ne hne] using hu.1, hu.2.1, hu.2.2⟩
        | rLo _ _ => exact hu
      · intro s'
        by_cases he : s' = s
        · subst he; simp
        · simp [he]
      · intro s' hs
        by_cases he : s' = s
        · subst he; simp
        · simpa [Function.update_of_ne he] using hnh s' hs
    | b256 =>
      rw [hk] at hmem
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨nd, _, nh, _, rfl⟩
      refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · intro g hg
        rw [List.mem_filter] at hg
        have hu := hp g hg.1
        cases g with
        | skSeed _ => trivial
        | skPrf _ => trivial
        | seed _ _ => exact hu
        | site128 s' _ =>
          have hne : s' ≠ s := fun he => by subst he; dsimp only [PendingUnsampled] at hu; rw [hk] at hu; cases hu.2
          exact ⟨by simpa [Function.update_of_ne hne] using hu.1, hu.2⟩
        | site129 s' _ =>
          have hne : s' ≠ s := fun he => by subst he; dsimp only [PendingUnsampled] at hu; rw [hk] at hu; cases hu.2
          exact ⟨by simpa [Function.update_of_ne hne] using hu.1, hu.2⟩
        | site256 s' _ =>
          have hne : s' ≠ s := of_decide_eq_true hg.2
          exact ⟨by simpa [Function.update_of_ne hne] using hu.1,
                 by simpa [Function.update_of_ne hne] using hu.2.1, hu.2.2⟩
        | rLo _ _ => exact hu
      · intro s'
        by_cases he : s' = s
        · subst he; simp
        · simp [he]
      · intro s' hs
        by_cases he : s' = s
        · subst he; simp
        · simp only [Function.update_of_ne he] at hs ⊢; exact hnh s' hs

/-- Support preservation for `revealLabels`. -/
private theorem revealLabels_support {mFts mWots : Nat} :
    ∀ (L : List Label) {st st' : BlindState mFts mWots},
      (∀ s, (st.nhMap s).isSome = true → (st.nvMap s).isSome = true) →
      (∀ g ∈ st.pending, PendingUnsampled st g) →
      st' ∈ support (revealLabels st L) →
      (∀ g ∈ st'.pending, PendingUnsampled st' g) ∧
      (∀ sd, (st'.svMap sd).isSome = true → (st.svMap sd).isSome = true ∨ .inl sd ∈ L) ∧
      (∀ s, (st'.nvMap s).isSome = true ↔ (st.nvMap s).isSome = true ∨ .inr s ∈ L) ∧
      (∀ s, (st'.nhMap s).isSome = true → (st'.nvMap s).isSome = true) ∧
      st'.rLoMap = st.rLoMap ∧ st'.ftsMap = st.ftsMap ∧ st'.wotsTgtMap = st.wotsTgtMap ∧
      st'.wotsRawMap = st.wotsRawMap ∧ st'.sd = st.sd ∧ st'.sw = st.sw ∧
      st'.signedMsgs = st.signedMsgs ∧ st'.tapeRest = st.tapeRest
  | [], st, st', hnh, hp, hmem => by
    simp only [revealLabels, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hp, fun _ h => Or.inl h, fun _ => by simp, hnh, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | u :: rest, st, st', hnh, hp, hmem => by
    unfold revealLabels at hmem
    rw [mem_support_bind_iff] at hmem
    rcases hmem with ⟨st1, h1, h2⟩
    cases u with
    | inl sd =>
      obtain ⟨hp1, hsv1, hnv1, hnh1, hrLo1, hfts1, hwt1, hw1, hsd1, hsw1, hsm1, ht1⟩ := revealSeed_support hp h1
      have hnh1' : ∀ s, (st1.nhMap s).isSome = true → (st1.nvMap s).isSome = true := by
        intro s hs; rw [hnv1]; exact hnh s (hnh1 ▸ hs)
      obtain ⟨hp2, hsv2, hnv2, hnh2, hrLo2, hfts2, hwt2, hw2, hsd2, hsw2, hsm2, ht2⟩ :=
        revealLabels_support rest hnh1' hp1 h2
      refine ⟨hp2, ?_, ?_, hnh2, hrLo2.trans hrLo1, hfts2.trans hfts1, hwt2.trans hwt1, hw2.trans hw1,
        hsd2.trans hsd1, hsw2.trans hsw1, hsm2.trans hsm1, ht2.trans ht1⟩
      · intro sd' hs'
        rcases hsv2 sd' hs' with h1' | hin
        · rcases hsv1 sd' h1' with h0 | rfl
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hin)
      · intro s'
        rw [hnv2 s', hnv1, List.mem_cons]
        constructor
        · rintro (h0 | hin)
          · exact Or.inl h0
          · exact Or.inr (Or.inr hin)
        · rintro (h0 | heq | hin)
          · exact Or.inl h0
          · cases heq
          · exact Or.inr hin
    | inr s =>
      obtain ⟨hp1, hnv1, hnh1, hsv1, hrLo1, hfts1, hwt1, hw1, hsd1, hsw1, hsm1, ht1⟩ := revealSite_support hnh hp h1
      obtain ⟨hp2, hsv2, hnv2, hnh2, hrLo2, hfts2, hwt2, hw2, hsd2, hsw2, hsm2, ht2⟩ :=
        revealLabels_support rest hnh1 hp1 h2
      refine ⟨hp2, ?_, ?_, hnh2, hrLo2.trans hrLo1, hfts2.trans hfts1, hwt2.trans hwt1, hw2.trans hw1,
        hsd2.trans hsd1, hsw2.trans hsw1, hsm2.trans hsm1, ht2.trans ht1⟩
      · intro sd' hs'
        rcases hsv2 sd' hs' with h1' | hin
        · rw [hsv1] at h1'; exact Or.inl h1'
        · exact Or.inr (List.mem_cons_of_mem _ hin)
      · intro s'
        rw [hnv2 s', hnv1 s', List.mem_cons]
        constructor
        · rintro ((h0 | rfl) | hin)
          · exact Or.inl h0
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hin)
        · rintro (h0 | heq | hin)
          · exact Or.inl (Or.inl h0)
          · injection heq with hsEq; exact Or.inl (Or.inr hsEq)
          · exact Or.inr hin

/-- Support preservation for `revealRLo`. -/
private theorem revealRLo_support {mFts mWots : Nat} {st : BlindState mFts mWots} {msg : Message}
    {res : BitVec 128 × BlindState mFts mWots}
    (hp : ∀ g ∈ st.pending, PendingUnsampled st g)
    (hmem : res ∈ support (revealRLo st msg)) :
    (∀ g ∈ res.2.pending, PendingUnsampled res.2 g) ∧
    (∀ m, (res.2.rLoMap m).isSome = true → (st.rLoMap m).isSome = true ∨ m = msg) ∧
    res.2.svMap = st.svMap ∧ res.2.nvMap = st.nvMap ∧ res.2.nhMap = st.nhMap ∧
    res.2.ftsMap = st.ftsMap ∧ res.2.wotsTgtMap = st.wotsTgtMap ∧ res.2.wotsRawMap = st.wotsRawMap ∧
    res.2.sd = st.sd ∧ res.2.sw = st.sw ∧ res.2.signedMsgs = st.signedMsgs ∧ res.2.tapeRest = st.tapeRest := by
  unfold revealRLo at hmem
  cases h : st.rLoMap msg with
  | some r =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hp, fun _ hs => Or.inl hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨r, _, rfl⟩
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro g hg
      rw [List.mem_filter] at hg
      have hu := hp g hg.1
      cases g with
      | skSeed _ => trivial
      | skPrf _ => trivial
      | seed _ _ => exact hu
      | site128 _ _ => exact hu
      | site129 _ _ => exact hu
      | site256 _ _ => exact hu
      | rLo m' _ =>
        have hne : m' ≠ msg := of_decide_eq_true hg.2
        simpa [PendingUnsampled, Function.update_of_ne hne] using hu
    · intro m hs
      by_cases he : m = msg
      · exact Or.inr he
      · left; simpa [Function.update_of_ne he] using hs

private theorem ensureNh_support {mFts mWots : Nat} {tape : List GoodDigest}
    {st : BlindState mFts mWots} {s : Site} {res : BitVec 127 × BlindState mFts mWots}
    (hinv : BoundInv tape st) (hnvS : (st.nvMap s).isSome = true)
    (hmem : res ∈ support (ensureNh st s)) :
    BoundInv tape res.2 ∧ res.2.tapeRest = st.tapeRest ∧ phi tape res.2 = phi tape st := by
  unfold ensureNh at hmem
  cases h : st.nhMap s with
  | some _ =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact ⟨hinv, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨hi, _, rfl⟩
    refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, ?_, hinv.hrLo, hinv.hwotsTgtValid, hinv.hwotsSigned,
      ?_, hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl, rfl⟩
    · intro s' hs'
      by_cases he : s' = s
      · subst he; exact hnvS
      · simp only [Function.update_of_ne he] at hs'; exact hinv.hnh s' hs'
    · intro g hg
      have hu := hinv.hpending g hg
      cases g with
      | skSeed _ => trivial
      | skPrf _ => trivial
      | seed _ _ => exact hu
      | site128 _ _ => exact hu
      | site129 _ _ => exact hu
      | site256 s' _ =>
        have hne : s' ≠ s := fun he => by subst he; dsimp only [PendingUnsampled] at hu; rw [hu.1] at hnvS; cases hnvS
        exact ⟨hu.1, by simpa [Function.update_of_ne hne] using hu.2.1, hu.2.2⟩
      | rLo _ _ => exact hu

private theorem ensureWotsTgt_support {mFts mWots : Nat} {tape : List GoodDigest}
    {st : BlindState mFts mWots} {w : WotsLeaf} {res : WotsDigits × BlindState mFts mWots}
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
    rcases hmem with ⟨tgt, htgt, rfl⟩
    refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hnh, hinv.hrLo, ?_, hinv.hwotsSigned,
      fun g hg => pendingUnsampled_congr rfl rfl rfl rfl (hinv.hpending g hg),
      hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl, rfl⟩
    intro w' tgt' hw'
    by_cases he : w' = w
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hw'
      subst hw'
      exact mem_support_sampleValidWotsVal w'.l.val htgt
    · dsimp only at hw'
      rw [Function.update_of_ne he] at hw'
      exact hinv.hwotsTgtValid w' tgt' hw'

private theorem ensureWotsRaw_support {mFts mWots : Nat} {tape : List GoodDigest}
    {st : BlindState mFts mWots} {w : WotsLeaf}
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
        Function.update st1.wotsRawMap w (some (patchAt (decodeWots w.l.val) reencodeWots mWots raw0 tgt)) w' =
          some raw' := by
      intro w' raw' hw'
      by_cases he : w' = w
      · subst he; rw [h] at hw'; cases hw'
      · rw [Function.update_of_ne he, hw1]; exact hw'
    have hinv2 : BoundInv tape { st1 with
        wotsRawMap := Function.update st1.wotsRawMap w
          (some (patchAt (decodeWots w.l.val) reencodeWots mWots raw0 tgt)) } := by
      refine ⟨hinv1.hcons, hinv1.hsv, hinv1.hnv, hinv1.hnh, hinv1.hrLo, hinv1.hwotsTgtValid, ?_,
        fun g hg => pendingUnsampled_congr rfl rfl rfl rfl (hinv1.hpending g hg),
        hinv1.htapeRest, hinv1.hftsTape, hinv1.hsdTape⟩
      intro w' ctr0 cw0 hsw
      obtain ⟨raw', hraw', hfs'⟩ := hinv1.hwotsSigned w' ctr0 cw0 hsw
      rw [hw1] at hraw'
      exact ⟨raw', hmono w' raw' hraw', hfs'⟩
    exact ⟨hinv2, by simp, hmono, ht1, hphi1⟩

private theorem blindEnsureFts_support {mFts mWots : Nat} {tape : List GoodDigest}
    {st : BlindState mFts mWots} {msg : Message}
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
        refine ⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hnh, hinv.hrLo, hinv.hwotsTgtValid, hinv.hwotsSigned,
          fun g hg => pendingUnsampled_congr rfl rfl rfl rfl (hinv.hpending g hg),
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

private theorem disclosed_updateSw5_iff {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (gd : GoodDigest)
    (ctrs : Fin 5 → Nat) (cws : Fin 5 → WotsDigits)
    (hagree : ∀ l : Fin 5, ∀ p, sw (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩) = some p → p = (ctrs l, cws l))
    (u : Label) :
    Disclosed (gd :: sd) (updateSw5 sw ⟨gd.1.toNat, gd.1.isLt⟩ ctrs cws) u ↔
      Disclosed sd sw u ∨ u ∈ sigDisclosedLabels gd cws := by
  let pos : Fin (2 ^ 43) := ⟨gd.1.toNat, gd.1.isLt⟩
  have hmem := mem_sigDisclosedLabels_iff (gd := gd) (cws := cws) u
  dsimp only at hmem
  rw [hmem]
  have hswUpd : ∀ w, updateSw5 sw pos ctrs cws w =
      if w = wotsLeafOfPos w.l pos then some (ctrs w.l, cws w.l) else sw w := fun _ => rfl
  have hswIsSome : ∀ w, (updateSw5 sw pos ctrs cws w).isSome = true ↔
      (sw w).isSome = true ∨ w = wotsLeafOfPos w.l pos := by
    intro w; rw [hswUpd]
    by_cases hw : w = wotsLeafOfPos w.l pos
    · rw [if_pos hw]; exact ⟨fun _ => Or.inr hw, fun _ => rfl⟩
    · rw [if_neg hw]; exact ⟨Or.inl, fun h => h.elim id fun hc => absurd hc hw⟩
  have hswSome : ∀ w ctr cw, updateSw5 sw pos ctrs cws w = some (ctr, cw) ↔
      sw w = some (ctr, cw) ∨ (w = wotsLeafOfPos w.l pos ∧ ctr = ctrs w.l ∧ cw = cws w.l) := by
    intro w ctr cw; rw [hswUpd]
    by_cases hw : w = wotsLeafOfPos w.l pos
    · rw [if_pos hw]
      constructor
      · intro h; injection h with hp
        exact Or.inr ⟨hw, (Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
      · rintro (hsw | ⟨_, rfl, rfl⟩)
        · have := hagree w.l (ctr, cw) (hw ▸ hsw)
          rw [← this]
        · rfl
    · rw [if_neg hw]
      exact ⟨Or.inl, fun h => h.elim id fun hc => absurd hc.1 hw⟩
  cases u with
  | inl sd' =>
    cases sd' with
    | wct j p c ci =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, hc, hr⟩
        · exact Or.inr ⟨Fin.ext hp.symm, hc, hr⟩
        · exact Or.inl ⟨gd', hsd', hp, hc, hr⟩
      · rintro (⟨gd', hsd', hp, hc, hr⟩ | ⟨rfl, hc, hr⟩)
        · exact ⟨gd', Or.inr hsd', hp, hc, hr⟩
        · exact ⟨gd, Or.inl rfl, rfl, hc, hr⟩
    | ht l tr lf ci =>
      dsimp only [Disclosed]
      constructor
      · rintro ⟨ctr, cw, hsw, h63⟩
        rcases (hswSome ⟨l, tr, lf⟩ ctr cw).mp hsw with h1 | ⟨hw, rfl, rfl⟩
        · exact Or.inl ⟨ctr, cw, h1, h63⟩
        · exact Or.inr ⟨hw.symm, h63⟩
      · rintro (⟨ctr, cw, hsw, h63⟩ | ⟨hw, h63⟩)
        · exact ⟨ctr, cw, (hswSome ⟨l, tr, lf⟩ ctr cw).mpr (Or.inl hsw), h63⟩
        · exact ⟨ctrs l, cws l, (hswSome ⟨l, tr, lf⟩ (ctrs l) (cws l)).mpr (Or.inr ⟨hw.symm, rfl, rfl⟩), h63⟩
  | inr s =>
    cases s with
    | wctF j p c ci step =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, hc, hr⟩
        · exact Or.inr ⟨Fin.ext hp.symm, hc, hr⟩
        · exact Or.inl ⟨gd', hsd', hp, hc, hr⟩
      · rintro (⟨gd', hsd', hp, hc, hr⟩ | ⟨rfl, hc, hr⟩)
        · exact ⟨gd', Or.inr hsd', hp, hc, hr⟩
        · exact ⟨gd, Or.inl rfl, rfl, hc, hr⟩
    | wctLeaf j p c =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, hc⟩
        · exact Or.inr ⟨Fin.ext hp.symm, hc⟩
        · exact Or.inl ⟨gd', hsd', hp, hc⟩
      · rintro (⟨gd', hsd', hp, hc⟩ | ⟨rfl, hc⟩)
        · exact ⟨gd', Or.inr hsd', hp, hc⟩
        · exact ⟨gd, Or.inl rfl, rfl, hc⟩
    | wctH j p h idx =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, hc⟩
        · exact Or.inr ⟨Fin.ext hp.symm, hc⟩
        · exact Or.inl ⟨gd', hsd', hp, hc⟩
      · rintro (⟨gd', hsd', hp, hc⟩ | ⟨rfl, hc⟩)
        · exact ⟨gd', Or.inr hsd', hp, hc⟩
        · exact ⟨gd, Or.inl rfl, rfl, hc⟩
    | forestRoot p =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp⟩
        · exact Or.inr (Fin.ext hp.symm)
        · exact Or.inl ⟨gd', hsd', hp⟩
      · rintro (⟨gd', hsd', hp⟩ | rfl)
        · exact ⟨gd', Or.inr hsd', hp⟩
        · exact ⟨gd, Or.inl rfl, rfl⟩
    | htF l tr lf ci step =>
      dsimp only [Disclosed]
      constructor
      · rintro ⟨ctr, cw, hsw, hle⟩
        rcases (hswSome ⟨l, tr, lf⟩ ctr cw).mp hsw with h1 | ⟨hw, rfl, rfl⟩
        · exact Or.inl ⟨ctr, cw, h1, hle⟩
        · exact Or.inr ⟨hw.symm, hle⟩
      · rintro (⟨ctr, cw, hsw, hle⟩ | ⟨hw, hle⟩)
        · exact ⟨ctr, cw, (hswSome ⟨l, tr, lf⟩ ctr cw).mpr (Or.inl hsw), hle⟩
        · exact ⟨ctrs l, cws l, (hswSome ⟨l, tr, lf⟩ (ctrs l) (cws l)).mpr (Or.inr ⟨hw.symm, rfl, rfl⟩), hle⟩
    | htLeaf l tr lf =>
      dsimp only [Disclosed]
      constructor
      · rintro ⟨lf', hsw, hc⟩
        rcases (hswIsSome ⟨l, tr, lf'⟩).mp hsw with h1 | hw
        · exact Or.inl ⟨lf', h1, hc⟩
        · have htr : (wotsLeafOfPos l pos).tree = tr := by
            have := congrArg (fun x : WotsLeaf => x.tree.val) hw; exact Fin.ext this.symm
          have hlf : (wotsLeafOfPos l pos).leaf.val = lf'.val :=
            (congrArg (fun x : WotsLeaf => x.leaf.val) hw).symm
          exact Or.inr ⟨htr, hlf ▸ hc⟩
      · rintro (⟨lf', hsw, hc⟩ | ⟨htr, hc⟩)
        · exact ⟨lf', (hswIsSome ⟨l, tr, lf'⟩).mpr (Or.inl hsw), hc⟩
        · refine ⟨(wotsLeafOfPos l pos).leaf, (hswIsSome _).mpr (Or.inr ?_), hc⟩
          unfold wotsLeafOfPos at htr ⊢
          congr 1; exact htr.symm
    | htH l tr h idx =>
      dsimp only [Disclosed]
      constructor
      · rintro (htop | ⟨lf', hsw, hc⟩)
        · exact Or.inl (Or.inl htop)
        · rcases (hswIsSome ⟨l, tr, lf'⟩).mp hsw with h1 | hw
          · exact Or.inl (Or.inr ⟨lf', h1, hc⟩)
          · have htr : (wotsLeafOfPos l pos).tree = tr := by
              have := congrArg (fun x : WotsLeaf => x.tree.val) hw; exact Fin.ext this.symm
            have hlf : (wotsLeafOfPos l pos).leaf.val = lf'.val :=
              (congrArg (fun x : WotsLeaf => x.leaf.val) hw).symm
            exact Or.inr ⟨htr, hlf ▸ hc⟩
      · rintro ((htop | ⟨lf', hsw, hc⟩) | ⟨htr, hc⟩)
        · exact Or.inl htop
        · exact Or.inr ⟨lf', (hswIsSome ⟨l, tr, lf'⟩).mpr (Or.inl hsw), hc⟩
        · refine Or.inr ⟨(wotsLeafOfPos l pos).leaf, (hswIsSome _).mpr (Or.inr ?_), hc⟩
          unfold wotsLeafOfPos at htr ⊢
          congr 1; exact htr.symm

private theorem signedConsistent_updateSw5 {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    (gd : GoodDigest) (ctrs : Fin 5 → Nat) (cws : Fin 5 → WotsDigits)
    (hvalid : ∀ l : Fin 5, isValidWots l.val (cws l)) :
    SignedConsistent (gd :: sd) (updateSw5 sw ⟨gd.1.toNat, gd.1.isLt⟩ ctrs cws) := by
  let pos : Fin (2 ^ 43) := ⟨gd.1.toNat, gd.1.isLt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro gd' hgd' l
    unfold updateSw5
    rcases List.mem_cons.mp hgd' with rfl | hmem
    · have he : wotsLeafOfPos l pos = wotsLeafOfPos (wotsLeafOfPos l pos).l pos := rfl
      rw [if_pos he]; rfl
    · by_cases he : wotsLeafOfPos l ⟨gd'.1.toNat, gd'.1.isLt⟩ =
          wotsLeafOfPos (wotsLeafOfPos l ⟨gd'.1.toNat, gd'.1.isLt⟩).l pos
      · rw [if_pos he]; rfl
      · rw [if_neg he]; exact hcons.ofDigest gd' hmem l
  · intro w hw
    unfold updateSw5 at hw
    by_cases he : w = wotsLeafOfPos w.l pos
    · exact ⟨gd, List.mem_cons_self .., he⟩
    · rw [if_neg he] at hw
      obtain ⟨gd', hgd', hw'⟩ := hcons.toDigest w hw
      exact ⟨gd', List.mem_cons_of_mem gd hgd', hw'⟩
  · intro w ctr0 cw0 hsw
    unfold updateSw5 at hsw
    by_cases he : w = wotsLeafOfPos w.l pos
    · rw [if_pos he] at hsw
      have hp := Option.some.inj hsw
      have hcw : cw0 = cws w.l := (Prod.mk.inj hp).2.symm
      rw [hcw]; exact hvalid w.l
    · rw [if_neg he] at hsw
      exact hcons.validWots w ctr0 cw0 hsw

private theorem blindSignFromRaw_step {mFts mWots : Nat} {tape : List GoodDigest}
    {st : BlindState mFts mWots} {msg : Message} {rawFts : Fin mFts → BitVec 256}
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
      exact ⟨boundInv_of_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
    · simp [phi]
  | some pair =>
    rcases pair with ⟨ctrFts, gd⟩
    have hgdTape : gd ∈ tape := hraw ctrFts gd hfs
    let pos : Fin (2 ^ 43) := ⟨gd.1.toNat, gd.1.isLt⟩
    constructor
    · intro p hp
      simp only [mem_support_bind_iff] at hp
      rcases hp with ⟨⟨r0, st0⟩, h0, ⟨r1, st1⟩, h1, ⟨r2, st2⟩, h2, ⟨r3, st3⟩, h3, ⟨r4, st4⟩, h4, hrest⟩
      obtain ⟨hinv0, hr0_0, _, ht0, _⟩ := ensureWotsRaw_support hinv h0
      obtain ⟨hinv1, hr1_1, hm1, ht1, _⟩ := ensureWotsRaw_support hinv0 h1
      obtain ⟨hinv2, hr2_2, hm2, ht2, _⟩ := ensureWotsRaw_support hinv1 h2
      obtain ⟨hinv3, hr3_3, hm3, ht3, _⟩ := ensureWotsRaw_support hinv2 h3
      obtain ⟨hinv4, hr4_4, hm4, ht4, _⟩ := ensureWotsRaw_support hinv3 h4
      have ht4eq : st4.tapeRest = st.tapeRest := ht4.trans (ht3.trans (ht2.trans (ht1.trans ht0)))
      have hwRaw : ∀ l : Fin 5,
          st4.wotsRawMap (wotsLeafOfPos l pos) = some (![r0, r1, r2, r3, r4] l) := by
        intro l; fin_cases l
        · exact hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hr0_0)))
        · exact hm4 _ _ (hm3 _ _ (hm2 _ _ hr1_1))
        · exact hm4 _ _ (hm3 _ _ hr2_2)
        · exact hm4 _ _ hr3_3
        · exact hr4_4
      have hfailInv : BoundInv tape { st4 with log := st4.log ++ [⟨msg, none⟩] } :=
        boundInv_of_fields hinv4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      cases hf0 : firstSome (decodeWots 0) mWots r0 with
      | none =>
        simp only [hf0, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht4eq⟩
      | some p0 =>
      cases hf1 : firstSome (decodeWots 1) mWots r1 with
      | none =>
        simp only [hf0, hf1, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht4eq⟩
      | some p1 =>
      cases hf2 : firstSome (decodeWots 2) mWots r2 with
      | none =>
        simp only [hf0, hf1, hf2, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht4eq⟩
      | some p2 =>
      cases hf3 : firstSome (decodeWots 3) mWots r3 with
      | none =>
        simp only [hf0, hf1, hf2, hf3, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht4eq⟩
      | some p3 =>
      cases hf4 : firstSome (decodeWots 4) mWots r4 with
      | none =>
        simp only [hf0, hf1, hf2, hf3, hf4, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht4eq⟩
      | some p4 =>
      simp only [hf0, hf1, hf2, hf3, hf4] at hrest
      rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩; rcases p2 with ⟨c2, cw2⟩
      rcases p3 with ⟨c3, cw3⟩; rcases p4 with ⟨c4, cw4⟩
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrest
      rcases hrest with ⟨⟨r, st5⟩, h5, st6, h6, rfl⟩
      let ctrs : Fin 5 → Nat := ![c0, c1, c2, c3, c4]
      let cws : Fin 5 → WotsDigits := ![cw0, cw1, cw2, cw3, cw4]
      have hfsAll : ∀ l : Fin 5,
          firstSome (decodeWots l.val) mWots (![r0, r1, r2, r3, r4] l) = some (ctrs l, cws l) := by
        intro l; fin_cases l
        · exact hf0
        · exact hf1
        · exact hf2
        · exact hf3
        · exact hf4
      have hvalid : ∀ l : Fin 5, isValidWots l.val (cws l) := by
        intro l
        obtain ⟨_, hdec, _⟩ := firstSome_some_spec (decodeWots l.val) mWots _ _ _ (hfsAll l)
        exact ((decodeWots_some_iff l.val _ _).mp hdec).2.2.2
      have hagree : ∀ l : Fin 5, ∀ q, st4.sw (wotsLeafOfPos l pos) = some q → q = (ctrs l, cws l) := by
        intro l ⟨ctrOld, cwOld⟩ hswOld
        obtain ⟨rawOld, hrawOld, hfsOld⟩ := hinv4.hwotsSigned _ ctrOld cwOld hswOld
        rw [hwRaw l] at hrawOld
        injection hrawOld with hrawEq
        change firstSome (decodeWots l.val) mWots rawOld = some (ctrOld, cwOld) at hfsOld
        rw [← hrawEq, hfsAll l] at hfsOld
        injection hfsOld with hpEq
        exact hpEq.symm
      obtain ⟨hp5, hrLo5, hsv5, hnv5, hnh5, hfts5, hwt5, hw5, hsd5, hsw5, hsm5, ht5⟩ :=
        revealRLo_support hinv4.hpending h5
      have hnh5' : ∀ s, (st5.nhMap s).isSome = true → (st5.nvMap s).isSome = true := by
        intro s hs; rw [hnv5]; exact hinv4.hnh s (hnh5 ▸ hs)
      obtain ⟨hp6, hsv6, hnv6, hnh6, hrLo6, hfts6, hwt6, hw6, hsd6, hsw6, hsm6, ht6⟩ :=
        revealLabels_support (sigDisclosedLabels gd cws) hnh5' hp5 h6
      refine ⟨?_, ht6.trans (ht5.trans ht4eq)⟩
      refine ⟨?_, ?_, ?_, hnh6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsd6, hsd5, hsw6, hsw5]
        exact signedConsistent_updateSw5 hinv4.hcons gd ctrs cws hvalid
      · intro sd' hsd'
        rw [hsd6, hsd5, hsw6, hsw5]
        rw [disclosed_updateSw5_iff gd ctrs cws hagree (.inl sd')]
        rcases hsv6 sd' hsd' with h5' | hin
        · rw [hsv5] at h5'; exact Or.inl (hinv4.hsv sd' h5')
        · exact Or.inr hin
      · intro s'
        rw [hsd6, hsd5, hsw6, hsw5, disclosed_updateSw5_iff gd ctrs cws hagree (.inr s'), hnv6 s', hnv5, hinv4.hnv s']
      · intro m hm
        rw [hrLo6] at hm
        rw [hsm6, hsm5]
        rcases hrLo5 m hm with h4' | rfl
        · exact List.mem_cons_of_mem msg (hinv4.hrLo m h4')
        · exact List.mem_cons_self ..
      · intro w tgt htgt
        rw [hwt6, hwt5] at htgt
        exact hinv4.hwotsTgtValid w tgt htgt
      · intro w ctr0 cw0 hsw
        dsimp only at hsw
        rw [hsw6, hsw5] at hsw
        rw [hw6, hw5]
        unfold updateSw5 at hsw
        by_cases he : w = wotsLeafOfPos w.l pos
        · rw [if_pos he] at hsw
          have hpEq := Option.some.inj hsw
          rcases Prod.mk.inj hpEq with ⟨rfl, rfl⟩
          rw [he]
          exact ⟨![r0, r1, r2, r3, r4] w.l, hwRaw w.l, hfsAll w.l⟩
        · rw [if_neg he] at hsw
          exact hinv4.hwotsSigned w ctr0 cw0 hsw
      · intro g hg
        have hu := hp6 g hg
        cases g <;> exact hu
      · intro gd' hgd'
        rw [ht6, ht5] at hgd'
        exact hinv4.htapeRest gd' hgd'
      · intro m raw ctr gd' hm hf
        rw [hfts6, hfts5] at hm
        exact hinv4.hftsTape m raw ctr gd' hm hf
      · intro gd' hgd'
        rcases List.mem_cons.mp hgd' with rfl | hmem
        · exact hgdTape
        · rw [hsd6, hsd5] at hmem
          exact hinv4.hsdTape gd' hmem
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
      have hinv3 := (ensureWotsRaw_support hinv2 h3).1
      rw [expectedValue_bind]; apply hrawBound hinv3; intro ⟨r4, st4⟩ h4
      dsimp only
      cases hf0 : firstSome (decodeWots 0) mWots r0 with
      | none => simp [phi]
      | some p0 =>
      cases hf1 : firstSome (decodeWots 1) mWots r1 with
      | none => simp [phi]
      | some p1 =>
      cases hf2 : firstSome (decodeWots 2) mWots r2 with
      | none => simp [phi]
      | some p2 =>
      cases hf3 : firstSome (decodeWots 3) mWots r3 with
      | none => simp [phi]
      | some p3 =>
      cases hf4 : firstSome (decodeWots 4) mWots r4 with
      | none => simp [phi]
      | some p4 =>
      rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩; rcases p2 with ⟨c2, cw2⟩
      rcases p3 with ⟨c3, cw3⟩; rcases p4 with ⟨c4, cw4⟩
      dsimp only
      rw [expectedValue_bind]
      calc
        expectedValue (revealRLo st4 msg) _
          = expectedValue (revealRLo st4 msg) (fun p =>
              expectedValue (revealLabels p.2 (sigDisclosedLabels gd ![cw0, cw1, cw2, cw3, cw4]))
                (phi tape)) := by
            congr 1; funext p
            rw [expectedValue_bind]
            congr 1; funext st6
            simp only [expectedValue_pure]
            rfl
        _ ≤ expectedValue (revealRLo st4 msg) (fun p => phi tape p.2) :=
            expectedValue_mono _ fun p => revealLabels_expected_phi_le tape _ p.2
        _ ≤ phi tape st4 := revealRLo_expected_phi_le tape st4 msg

private theorem blindSignStep_step {mFts mWots : Nat} {tape : List GoodDigest}
    {st : BlindState mFts mWots} {msg : Message}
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

noncomputable def siteWeight (s : Site) : ENNReal :=
  match siteKind s with
  | .b128 => ((2 ^ 128 : ENNReal))⁻¹
  | .b129 => ((2 ^ 129 : ENNReal))⁻¹
  | .b256 => ((2 ^ 256 : ENNReal))⁻¹

noncomputable def labelWeight : Label → ENNReal
  | .inl _ => ((2 ^ 128 : ENNReal))⁻¹
  | .inr s => siteWeight s

private theorem siteWeight_le_inv_pow128 (s : Site) :
    siteWeight s ≤ ((2 ^ 128 : ENNReal))⁻¹ := by
  unfold siteWeight
  cases siteKind s with
  | b128 => exact le_rfl
  | b129 => exact inv_pow129_le_inv_pow128
  | b256 => exact inv_pow256_le_inv_pow129.trans inv_pow129_le_inv_pow128

private theorem labelWeight_le_inv_pow128 (u : Label) :
    labelWeight u ≤ ((2 ^ 128 : ENNReal))⁻¹ := by
  cases u with
  | inl _ => exact le_rfl
  | inr s => exact siteWeight_le_inv_pow128 s

private theorem inv128_add_inv129 :
    ((2 ^ 128 : ENNReal))⁻¹ + ((2 ^ 129 : ENNReal))⁻¹ = (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by
  rw [inv_pow128_eq_two_mul_inv_pow129]; ring

private theorem inv129_add_inv128 :
    ((2 ^ 129 : ENNReal))⁻¹ + ((2 ^ 128 : ENNReal))⁻¹ = (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by
  rw [add_comm, inv128_add_inv129]

private theorem parent_plus_site_le (s : Site) {u : Label} (hu : u ∈ parents s) :
    labelWeight u + siteWeight s ≤ (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by
  cases s with
  | wctF j pos child ci step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rcases step with ⟨sv, hsv⟩
    cases sv with
    | zero =>
      simp only [wctChainLabel, labelWeight, siteWeight, siteKind, Nat.zero_add, Nat.one_mod, ↓reduceIte]
      exact inv128_add_inv129.le
    | succ k =>
      simp only [wctChainLabel, labelWeight, siteWeight, siteKind]
      by_cases hpar : (k + 1) % 2 = 1
      · have hpar2 : ¬ (k + 1 + 1) % 2 = 1 := by omega
        simp only [hpar, hpar2, ↓reduceIte]; exact inv129_add_inv128.le
      · have hpar2 : (k + 1 + 1) % 2 = 1 := by omega
        simp only [hpar, hpar2, ↓reduceIte]; exact inv128_add_inv129.le
  | wctLeaf j pos child =>
    simp only [parents, List.mem_map] at hu
    rcases hu with ⟨c, _, rfl⟩
    have hodd := wctWc_sub_one_odd j.val
    have hcl : wctChainLabel j pos child c (wctWc j.val - 1) le_rfl =
        .inr (.wctF j pos child c ⟨wctWc j.val - 2, by omega⟩) := by
      have hgen : ∀ (n : Nat) (hn : n ≤ wctWc j.val - 1), n = (wctWc j.val - 2) + 1 →
          wctChainLabel j pos child c n hn =
            .inr (.wctF j pos child c ⟨wctWc j.val - 2, by omega⟩) := by
        rintro _ hn rfl; rfl
      exact hgen _ le_rfl (by omega)
    have hpar : (wctWc j.val - 2 + 1) % 2 = 1 := by omega
    rw [hcl]
    simp only [labelWeight, siteWeight, siteKind, hpar, ↓reduceIte]
    exact inv129_add_inv128.le
  | wctH j pos h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;>
    · simp only [labelWeight, siteWeight]
      rw [siteKind_wctTreeLabel]
      simp only [siteKind]
      by_cases hpar : h.val % 2 = 1
      · have hpar2 : ¬ (h.val + 1) % 2 = 1 := by omega
        simp only [hpar, hpar2, ↓reduceIte]; exact inv129_add_inv128.le
      · have hpar2 : (h.val + 1) % 2 = 1 := by omega
        simp only [hpar, hpar2, ↓reduceIte]; exact inv128_add_inv129.le
  | forestRoot pos =>
    simp only [parents, List.mem_map] at hu
    rcases hu with ⟨j, _, rfl⟩
    simp only [labelWeight, siteWeight, siteKind, show (8 + 1) % 2 = 1 by decide, ↓reduceIte]
    exact (add_le_add le_rfl (inv_pow256_le_inv_pow129.trans inv_pow129_le_inv_pow128)).trans inv129_add_inv128.le
  | htF l tree leaf ci step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rcases step with ⟨sv, hsv⟩
    cases sv with
    | zero =>
      simp only [htChainLabel, labelWeight, siteWeight, siteKind, Nat.zero_add, Nat.one_mod, ↓reduceIte]
      exact inv128_add_inv129.le
    | succ k =>
      simp only [htChainLabel, labelWeight, siteWeight, siteKind]
      by_cases hpar : (k + 1) % 2 = 1
      · have hpar2 : ¬ (k + 1 + 1) % 2 = 1 := by omega
        simp only [hpar, hpar2, ↓reduceIte]; exact inv129_add_inv128.le
      · have hpar2 : (k + 1 + 1) % 2 = 1 := by omega
        simp only [hpar, hpar2, ↓reduceIte]; exact inv128_add_inv129.le
  | htLeaf l tree leaf =>
    simp only [parents, List.mem_map] at hu
    rcases hu with ⟨c, _, rfl⟩
    simp only [htChainLabel, labelWeight, siteWeight, siteKind, show (70 + 1) % 2 = 1 by decide, ↓reduceIte]
    exact inv129_add_inv128.le
  | htH l tree h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;>
    · simp only [labelWeight, siteWeight]
      rw [siteKind_htTreeLabel_lt _ _ _ _ h.isLt]
      simp only [siteKind]
      by_cases htop : h.val + 1 = htHeight l.val
      · by_cases hl4 : l.val < 4
        · simp only [htop, hl4, ↓reduceIte]
          have h1 : (match (if h.val % 2 = 1 then SiteKind.b129 else SiteKind.b128) with
              | .b128 => ((2 ^ 128 : ENNReal))⁻¹
              | .b129 => ((2 ^ 129 : ENNReal))⁻¹
              | .b256 => ((2 ^ 256 : ENNReal))⁻¹) ≤ ((2 ^ 128 : ENNReal))⁻¹ := by
            split_ifs
            · exact inv_pow129_le_inv_pow128
            · exact le_rfl
          exact (add_le_add h1 inv_pow256_le_inv_pow129).trans inv128_add_inv129.le
        · have hlEq4 : l.val = 4 := by have := l.isLt; omega
          have hh7 : h.val = 7 := by
            have : htHeight l.val = 8 := by rw [hlEq4]; decide
            omega
          simp only [htop, hl4, ↓reduceIte]
          rw [hh7]
          simp only [show 7 % 2 = 1 by decide, ↓reduceIte]
          exact inv129_add_inv128.le
      · simp only [htop, ↓reduceIte]
        by_cases hpar : h.val % 2 = 1
        · have hpar2 : ¬ (h.val + 1) % 2 = 1 := by omega
          simp only [hpar, hpar2, ↓reduceIte]; exact inv129_add_inv128.le
        · have hpar2 : (h.val + 1) % 2 = 1 := by omega
          simp only [hpar, hpar2, ↓reduceIte]; exact inv128_add_inv129.le

private theorem guessWeight_mkSiteGuess (s : Site) (y : BitVec 256) :
    guessWeight (mkSiteGuess s y) = siteWeight s := by
  unfold mkSiteGuess siteWeight
  cases siteKind s <;> rfl

private theorem guessWeight_mkParentGuess {s sPar : Site} (hmem : .inr sPar ∈ parents s) (nd : Node) :
    guessWeight (mkParentGuess sPar nd) = siteWeight sPar := by
  unfold mkParentGuess siteWeight
  have hne := siteKind_parent_ne_b256 s hmem
  cases hk : siteKind sPar with
  | b128 => rfl
  | b129 => rfl
  | b256 => exact absurd hk hne

private theorem probEvent_uniform_siteAnsEq (s : Site) (v : CircuitVals) :
    Pr[fun y : BitVec 256 => siteAnsEq s y v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      siteWeight s := by
  unfold siteAnsEq siteWeight
  cases siteKind s with
  | b128 => exact probEvent_uniform_extractLo128_eq (nodeLo (v.nv s))
  | b129 => exact probEvent_uniform_ansNode_eq (v.nv s)
  | b256 =>
    have heq : (fun y : BitVec 256 => y = siteFull v s) = (fun y => siteFull v s = y) := by
      funext y; exact propext eq_comm
    rw [heq]
    exact probEvent_uniform_eq_bitVec 256 (siteFull v s)

private theorem blindAllowed_step {mFts mWots : Nat} {tape : List GoodDigest}
    {st : BlindState mFts mWots} {q : Query}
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
    have hnvS : (st.nvMap s).isSome = true := (hinv.hnv s).mpr (disclosed_upward st.sd st.sw s hcond.2)
    constructor
    · intro r hr
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨q', hq', rfl⟩
      exact ⟨(ensureNh_support hinv hnvS hq').1, (ensureNh_support hinv hnvS hq').2.1⟩
    · rw [expectedValue_bind]
      apply expectedValue_le_of_support
      intro q' hq'
      simp only [expectedValue_pure]
      exact (ensureNh_support hinv hnvS hq').2.2.le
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

private theorem blindRecordBad_inv {mFts mWots : Nat} {tape : List GoodDigest}
    {st : BlindState mFts mWots} (hinv : BoundInv tape st) (q : Query) (y : BitVec 256) :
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
                | .inr sPar => mkParentGuess sPar nd_i :: st.pending), PendingUnsampled st g := by
      cases hfu : firstUndisclosedIdx st.sd st.sw 0 (parents s) with
      | none => exact hinv.hpending
      | some iu =>
        rcases iu with ⟨i, u⟩
        dsimp only
        obtain ⟨huMem, hnd⟩ := firstUndisclosedIdx_spec st.sd st.sw (parents s) 0 i u hfu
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
            · have hnv : st.nvMap sPar = none := by
                cases h : st.nvMap sPar with
                | none => rfl
                | some _ => exact absurd ((hinv.hnv sPar).mp (by simp [h])) hnd
              have hne256 := siteKind_parent_ne_b256 s huMem
              unfold mkParentGuess
              cases hk : siteKind sPar with
              | b128 => exact ⟨hnv, hk⟩
              | b129 => exact ⟨hnv, hk⟩
              | b256 => exact absurd hk hne256
            · exact hinv.hpending g hmem
    cases hnv : st.nvMap s with
    | some _ =>
      exact ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hnh, hinv.hrLo, hinv.hwotsTgtValid, hinv.hwotsSigned,
        fun g hg => pendingUnsampled_congr rfl rfl rfl rfl (hpendPar g hg),
        hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
    | none =>
      refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hnh, hinv.hrLo, hinv.hwotsTgtValid, hinv.hwotsSigned, ?_,
        hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · unfold mkSiteGuess
        cases hk : siteKind s with
        | b128 => exact ⟨hnv, hk⟩
        | b129 => exact ⟨hnv, hk⟩
        | b256 =>
          have hnhNone : st.nhMap s = none := by
            cases hnh : st.nhMap s with
            | none => rfl
            | some _ =>
              have := hinv.hnh s (by simp [hnh])
              simp [hnv] at this
          exact ⟨hnv, hnhNone, hk⟩
      · exact pendingUnsampled_congr rfl rfl rfl rfl (hpendPar g hmem)
  | none =>
    dsimp only
    split_ifs with ht1 ht2
    · refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hnh, hinv.hrLo, hinv.hwotsTgtValid, hinv.hwotsSigned, ?_,
        hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · trivial
      · exact pendingUnsampled_congr rfl rfl rfl rfl (hinv.hpending g hmem)
    · refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hnh, hinv.hrLo, hinv.hwotsTgtValid, hinv.hwotsSigned, ?_,
        hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · trivial
      · exact pendingUnsampled_congr rfl rfl rfl rfl (hinv.hpending g hmem)
    · cases hh : hMsgFrame q with
      | some p =>
        rcases p with ⟨_, r, msg⟩
        dsimp only
        refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hnh, hinv.hrLo, hinv.hwotsTgtValid, hinv.hwotsSigned, ?_,
          hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
        intro g hg
        dsimp only at hg
        by_cases hnot : msg ∉ st.signedMsgs
        · rw [if_pos hnot] at hg
          rcases List.mem_cons.mp hg with rfl | hmem
          · cases hr : st.rLoMap msg with
            | none => exact hr
            | some _ => exact absurd (hinv.hrLo msg (by simp [hr])) hnot
          · exact pendingUnsampled_congr rfl rfl rfl rfl (hinv.hpending g hmem)
        · rw [if_neg hnot] at hg
          exact pendingUnsampled_congr rfl rfl rfl rfl (hinv.hpending g hg)
      | none =>
        cases hw : wotsFrame q with
        | some p =>
          rcases p with ⟨w, _, nd⟩
          dsimp only
          refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hnh, hinv.hrLo, hinv.hwotsTgtValid, hinv.hwotsSigned, ?_,
            hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
          intro g hg
          dsimp only at hg
          by_cases hsw : st.sw w = none
          · simp only [hsw, ↓reduceIte] at hg
            rcases List.mem_cons.mp hg with rfl | hmem
            · have hnv : st.nvMap (honestMsgSite w) = none := by
                cases h : st.nvMap (honestMsgSite w) with
                | none => rfl
                | some _ =>
                  exact absurd ((hinv.hnv (honestMsgSite w)).mp (by simp [h]))
                    (not_disclosed_honestMsgSite hinv.hcons hsw)
              have hnh : st.nhMap (honestMsgSite w) = none := by
                cases h : st.nhMap (honestMsgSite w) with
                | none => rfl
                | some _ =>
                  have := hinv.hnh (honestMsgSite w) (by simp [h])
                  simp [hnv] at this
              exact ⟨hnv, hnh, siteKind_honestMsgSite w⟩
            · exact pendingUnsampled_congr rfl rfl rfl rfl (hinv.hpending g hmem)
          · simp only [hsw, ↓reduceIte] at hg
            exact pendingUnsampled_congr rfl rfl rfl rfl (hinv.hpending g hg)
        | none =>
          exact ⟨boundInv_of_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩

private theorem blindRecordBad_expected_phi_le {mFts mWots : Nat} (tape : List GoodDigest)
    {st : BlindState mFts mWots} (hinv : BoundInv tape st) (q : Query) :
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
              | .inr sPar => mkParentGuess sPar nd_i :: st.pending
    have hpendParPlus : pendSum pendPar + siteWeight s ≤
        pendSum st.pending + (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by
      have hswLe3 : siteWeight s ≤ (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ :=
        (siteWeight_le_inv_pow128 s).trans
          (by rw [inv_pow128_eq_two_mul_inv_pow129]; exact mul_le_mul' (by norm_num) le_rfl)
      dsimp only [pendPar]
      cases hfu : firstUndisclosedIdx st.sd st.sw 0 (parents s) with
      | none => exact add_le_add le_rfl hswLe3
      | some iu =>
        rcases iu with ⟨i, u⟩
        dsimp only
        obtain ⟨huMem, _⟩ := firstUndisclosedIdx_spec st.sd st.sw (parents s) 0 i u hfu
        cases xs[i]? with
        | none => exact add_le_add le_rfl hswLe3
        | some nd_i =>
          dsimp only
          cases u with
          | inl sd =>
            have hcons : pendSum (.seed sd (nodeLo nd_i) :: st.pending) =
                labelWeight (.inl sd) + pendSum st.pending := rfl
            rw [hcons]
            calc
              labelWeight (.inl sd) + pendSum st.pending + siteWeight s
                = pendSum st.pending + (labelWeight (.inl sd) + siteWeight s) := by ac_rfl
              _ ≤ pendSum st.pending + (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ :=
                add_le_add le_rfl (parent_plus_site_le s huMem)
          | inr sPar =>
            have hcons : pendSum (mkParentGuess sPar nd_i :: st.pending) =
                labelWeight (.inr sPar) + pendSum st.pending := by
              change guessWeight (mkParentGuess sPar nd_i) + pendSum st.pending = _
              rw [guessWeight_mkParentGuess huMem nd_i]; rfl
            rw [hcons]
            calc
              labelWeight (.inr sPar) + pendSum st.pending + siteWeight s
                = pendSum st.pending + (labelWeight (.inr sPar) + siteWeight s) := by ac_rfl
              _ ≤ pendSum st.pending + (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ :=
                add_le_add le_rfl (parent_plus_site_le s huMem)
    cases hnv : st.nvMap s with
    | some _ =>
      simp only [hnv]
      have hpt : ∀ y : BitVec 256,
          phi tape { st with
            cache := st.cache.cacheQuery q y
            badNonTag3 := st.badNonTag3 || decide (siteAnsEq s y (partialCircuitVals st))
            pending := pendPar } ≤
          ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
          (if siteAnsEq s y (partialCircuitVals st) then (1 : ENNReal) else 0) := by
        intro y
        unfold phi; dsimp only
        have h1 := ite_or_le_add st.badNonTag3 (decide (siteAnsEq s y (partialCircuitVals st)))
        simp only [decide_eq_true_eq] at h1
        calc
          (if (st.badNonTag3 || decide (siteAnsEq s y (partialCircuitVals st))) = true then (1 : ENNReal) else 0) +
              tag3Sum tape st.tag3Ans + pendSum pendPar
            ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) +
                (if siteAnsEq s y (partialCircuitVals st) then (1 : ENNReal) else 0)) +
              tag3Sum tape st.tag3Ans + pendSum pendPar := by gcongr
          _ = ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
              (if siteAnsEq s y (partialCircuitVals st) then (1 : ENNReal) else 0) := by ac_rfl
      calc
        expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _
          ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y =>
              ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
              (if siteAnsEq s y (partialCircuitVals st) then (1 : ENNReal) else 0)) :=
            expectedValue_mono _ hpt
        _ = expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun _ =>
              (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
            Pr[fun y => siteAnsEq s y (partialCircuitVals st) | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
            rw [expectedValue_add, expectedValue_ite_one]
        _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans + pendSum pendPar) +
            siteWeight s := by
            rw [probEvent_uniform_siteAnsEq s (partialCircuitVals st)]
            exact add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl
        _ = (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
            (pendSum pendPar + siteWeight s) := by ac_rfl
        _ ≤ (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
            (pendSum st.pending + (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹) := by gcongr
        _ = phi tape st + (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by unfold phi; ac_rfl
        _ ≤ phi tape st + stepCost tape := add_le_add le_rfl h3le
    | none =>
      simp only [hnv]
      apply expectedValue_le_of_le
      intro y
      unfold phi; dsimp only
      change (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
          pendSum (mkSiteGuess s y :: pendPar) ≤ _
      have hcons : pendSum (mkSiteGuess s y :: pendPar) = pendSum pendPar + siteWeight s := by
        change guessWeight (mkSiteGuess s y) + pendSum pendPar = _
        rw [guessWeight_mkSiteGuess s y, add_comm]
      rw [hcons]
      calc
        (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
            (pendSum pendPar + siteWeight s)
          ≤ (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
            (pendSum st.pending + (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹) := by gcongr
        _ = ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum st.pending) + (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ := by ac_rfl
        _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
              pendSum st.pending) + stepCost tape := add_le_add le_rfl h3le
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
            let pend' := if st.sw w = none then .site256 (honestMsgSite w) nd :: st.pending else st.pending
            have hpend'Le : pendSum pend' ≤ pendSum st.pending + ((2 ^ 256 : ENNReal))⁻¹ := by
              dsimp only [pend']
              by_cases hsw : st.sw w = none
              · simp only [hsw, ↓reduceIte]
                have hcons : pendSum (.site256 (honestMsgSite w) nd :: st.pending) =
                    ((2 ^ 256 : ENNReal))⁻¹ + pendSum st.pending := rfl
                rw [hcons, add_comm]
              · simp only [hsw, ↓reduceIte]; exact le_self_add
            let hit4 : BitVec 256 → Bool := fun y =>
              match st.wotsTgtMap w with
              | some tgt => decide (decodeWots w.l.val y = some tgt)
              | none => false
            have hhit4Exp : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                (fun y => if hit4 y = true then (1 : ENNReal) else 0) ≤
                ((3 * (2 ^ 127 - 1) : Nat) : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ := by
              rw [expectedValue_ite_one]
              cases htgt : st.wotsTgtMap w with
              | none =>
                have h0 : ∀ y : BitVec 256, ¬ (hit4 y = true) := fun y => by simp [hit4, htgt]
                simp [probEvent_eq_tsum_ite, h0]
              | some tgt =>
                have heq : (fun y : BitVec 256 => hit4 y = true) = (fun y => decodeWots w.l.val y = some tgt) := by
                  funext y; simp [hit4, htgt]
                rw [heq, probEvent_uniform_decodeWots_eq w.l.val tgt (hinv.hwotsTgtValid w tgt htgt)]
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
                  ((3 * (2 ^ 127 - 1) : Nat) : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ :=
                  add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) hhit4Exp
              _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans +
                    (pendSum st.pending + ((2 ^ 256 : ENNReal))⁻¹)) +
                  ((3 * (2 ^ 127 - 1) : Nat) : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ := by gcongr
              _ = phi tape st +
                    (((3 * (2 ^ 127 - 1) : Nat) : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ + ((2 ^ 256 : ENNReal))⁻¹) := by
                  unfold phi; ac_rfl
              _ ≤ phi tape st + (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ :=
                  add_le_add le_rfl wots_hit_plus_site256_le
              _ ≤ phi tape st + stepCost tape := add_le_add le_rfl h3le
          | none =>
            apply expectedValue_le_of_le; intro y
            unfold phi; dsimp only
            exact le_self_add

private theorem blindQuery_step {mFts mWots : Nat} {tape : List GoodDigest}
    {st : BlindState mFts mWots} (hinv : BoundInv tape st) (q : Query) :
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
          obtain ⟨hinv1, _, hphi1⟩ := ensureWotsTgt_support hinv h1
          simp only [expectedValue_bind, expectedValue_pure]
          rw [← hphi1]
          exact blindRecordBad_expected_phi_le tape hinv1 q
      | none =>
        constructor
        · intro r hr
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨y, _, rfl⟩
          exact blindRecordBad_inv hinv q y
        · simp only [expectedValue_bind, expectedValue_pure]
          exact blindRecordBad_expected_phi_le tape hinv q

/-! ### 6. Induction on `blindRunHash` / `blindInteract`, `runBlindGame` Bound, and `ideal_secure` -/

private theorem blindRunHash_pure' {α : Type} {mFts mWots : Nat} (a : α) (st : BlindState mFts mWots) :
    blindRunHash (pure a) st = pure (a, st) := by
  simp [blindRunHash]

private theorem blindRunHash_query' {α : Type} {mFts mWots : Nat} (q : Query)
    (k : BitVec 256 → OracleComp HashSpec α) (st : BlindState mFts mWots) :
    blindRunHash ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      blindQuery st q >>= fun p => blindRunHash (k p.1) p.2 := by
  simp [blindRunHash]

private theorem blindInteract_pure' {α : Type} {mFts mWots : Nat} (a : α) (rem srem : Nat)
    (st : BlindState mFts mWots) :
    blindInteract (pure a) rem srem st = pure (some (a, rem), st) := by
  simp [blindInteract]

private theorem blindInteract_query' {α : Type} {mFts mWots : Nat}
    (q : (World + SigningSpec wct5Sizes).Domain)
    (k : (World + SigningSpec wct5Sizes).Range q → OracleComp (World + SigningSpec wct5Sizes) α)
    (rem srem : Nat) (st : BlindState mFts mWots) :
    blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec wct5Sizes) q) :
        OracleComp (World + SigningSpec wct5Sizes) _) >>= k) rem srem st =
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

private theorem blindRunHash_cut_step {α : Type} {mFts mWots : Nat} (tape : List GoodDigest)
    (p : OracleComp HashSpec α) :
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

private theorem blindInteract_step {α : Type} {mFts mWots : Nat} (tape : List GoodDigest)
    (p : OracleComp (World + SigningSpec wct5Sizes) α) :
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

private theorem runBlindGame_step {mFts mWots : Nat} (Q : Nat) (adv : Adversary wct5Sizes)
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
theorem blind_bound {mFts mWots : Nat} (adv : Adversary wct5Sizes) (Q : Nat) :
    Pr[= true | WctOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
      runBlindGame mFts mWots Q adv tape >>= fun st =>
      sampleFullSecrets mFts mWots (allDomain Q adv) >>= fun ωRest =>
        pure (blindBad st (extendSecrets st ωRest))] ≤
    (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  have hD : FullDomain (allDomain Q adv) := fullDomain_allDomain Q adv
  rw [probOutput_bind_eq_expectedValue]
  have hinner : ∀ tape ∈ support (WctOccupancy.sampleTape (min Q LIFETIME)),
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
    expectedValue (WctOccupancy.sampleTape (min Q LIFETIME)) _
      ≤ expectedValue (WctOccupancy.sampleTape (min Q LIFETIME))
          (fun tape => (Q : ENNReal) * stepCost tape) :=
        expectedValue_mono_of_support hinner
    _ = (Q : ENNReal) * expectedValue (WctOccupancy.sampleTape (min Q LIFETIME)) stepCost :=
        expectedValue_const_mul _ _ _
    _ = (Q : ENNReal) *
          (expectedValue (WctOccupancy.sampleTape (min Q LIFETIME))
              (fun _ => (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹) +
           expectedValue (WctOccupancy.sampleTape (min Q LIFETIME)) coverageDensity) := by
        unfold stepCost
        rw [expectedValue_add]
    _ ≤ (Q : ENNReal) *
          ((3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ + (1 : ENNReal) / 2 ^ 129) := by
        apply mul_le_mul' le_rfl
        exact add_le_add
          (expectedValue_le_of_le _ fun _ => le_rfl)
          (WctOccupancy.expected_coverageDensity_le (min Q LIFETIME) (Nat.min_le_right Q LIFETIME))
    _ = (Q : ENNReal) * ((4 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹) := by
        congr 1
        rw [one_div]
        ring
    _ = (Q : ENNReal) / 2 ^ SECURITY_BITS := by
        rw [four_mul_inv_pow129_eq_inv_securityBits, div_eq_mul_inv]

/-- **Main Ideal Strong-Unforgeability Theorem for WCT5-H43**:
    Any adaptive adversary making at most `Q ≥ 1` total hash calls (honest signing/verification
    calls included) succeeds in forging with probability at most `Q / 2 ^ 127`. -/
theorem ideal_secure : IdealSecure (sizes := wct5Sizes) idealProgram := by
  intro adv Q _hQ
  exact (real_le_trimmed adv Q).trans
    ((trimmed_le_detached_shared adv Q).trans
      ((detached_le_blind adv Q).trans (blind_bound adv Q)))

end ShrincsGolfCandidate.Wct5.Security.BlindBound
