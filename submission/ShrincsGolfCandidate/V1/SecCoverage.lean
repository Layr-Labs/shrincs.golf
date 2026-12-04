import ShrincsGolfCandidate.V1.SecAdvance
import ShrincsGolfCandidate.V1.ForsOccupancy

namespace ShrincsGolfCandidate.V1.SecCoverage

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.style.haveILetI false

/-- The used digest bits comprise one 40-bit address, eight 16-bit FORS+C indices, and one 16-bit PoW field (slot 8). -/
abbrev Fields := BitVec 40 × (Fin 9 → BitVec 16)

def fields (x : BitVec 256) : Fields :=
  (x.extractLsb' 0 40, fun k => x.extractLsb' (64 + 16 * k.val) 16)

theorem parse_fields (x : BitVec 256) :
    Spec.parseDigest x = (BitVec.ofNat 64 (fields x).1.toNat, fun k => ((fields x).2 k.castSucc).toNat) := rfl

theorem powField_fields (x : BitVec 256) :
    Spec.powField x = (fields x).2 ⟨8, by decide⟩ := rfl

private def splitAt (a b : Nat) : BitVec (a + b) ≃ BitVec b × BitVec a where
  toFun x := (x.extractLsb' 0 b, x.extractLsb' b a)
  invFun p := p.2 ++ p.1
  left_inv x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split
    · simp_all
    · simp_all
      omega
  right_inv p := by
    apply Prod.ext
    · change (p.2 ++ p.1).extractLsb' 0 b = p.1
      rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
      exact BitVec.extractLsb'_eq_self
    · change (p.2 ++ p.1).extractLsb' b a = p.2
      rw [BitVec.extractLsb'_append_eq_of_le (by omega), Nat.sub_self]
      exact BitVec.extractLsb'_eq_self

private def finCons (n : Nat) : BitVec 16 × (Fin n → BitVec 16) ≃ (Fin (n + 1) → BitVec 16) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    apply Prod.ext
    · simp
    · simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]

private def blocks : (n : Nat) → BitVec (16 * n) ≃ (Fin n → BitVec 16)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 0#0
      left_inv := by intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi; omega
      right_inv := by intro f; funext i; exact Fin.elim0 i }
  | n + 1 => (splitAt (16 * n) 16).trans
      ((Equiv.prodCongr (Equiv.refl _) (blocks n)).trans (finCons n))

private theorem extract_extract {n : Nat} (x : BitVec n) (p m j w : Nat)
    (bound : j + w ≤ m) :
    (x.extractLsb' p m).extractLsb' j w = x.extractLsb' (p + j) w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have him : j + i < m := by omega
  simp only [BitVec.getLsbD_extractLsb', hi, him, decide_true, Bool.true_and, Nat.add_assoc]

private theorem blocks_apply (n : Nat) (x : BitVec (16 * n)) (i : Fin n) :
    blocks n x i = x.extractLsb' (16 * i.val) 16 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => simp [blocks, splitAt, finCons]
    | succ i =>
      simp only [blocks, Equiv.trans_apply, Equiv.prodCongr_apply, finCons, splitAt,
        Equiv.coe_fn_mk, Fin.cons_succ, Fin.val_succ, Prod.map_snd]
      rw [ih, extract_extract _ _ _ _ _ (by have := i.isLt; omega)]
      rw [show 16 + 16 * i.val = 16 * (i.val + 1) by omega]

private def full : BitVec 256 ≃ Fields × (BitVec 24 × BitVec 48) :=
  let first := splitAt 216 40
  let rest := (splitAt 192 24).trans
    (Equiv.prodCongr (Equiv.refl _) ((splitAt 48 144).trans
      (Equiv.prodCongr (blocks 9) (Equiv.refl _))))
  (first.trans (Equiv.prodCongr (Equiv.refl _) rest)).trans
    { toFun := fun p => ((p.1, p.2.2.1), (p.2.1, p.2.2.2))
      invFun := fun p => (p.1.1, p.2.1, p.1.2, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem full_fst (x : BitVec 256) : (full x).1 = fields x := by
  apply Prod.ext
  · rfl
  · funext k
    change blocks 9 (((x.extractLsb' 40 216).extractLsb' 24 192).extractLsb' 0 144) k = _
    have hk : 16 * k.val + 16 ≤ 144 := by have := k.isLt; omega
    rw [blocks_apply, extract_extract _ _ _ _ _ hk,
      extract_extract _ _ _ _ _ (by omega), extract_extract _ _ _ _ _ (by omega)]
    simp only [fields, Nat.zero_add, ← Nat.add_assoc]

/-- A fresh uniform oracle reply induces a uniform address and FORS indices. -/
theorem uniform_fields : 𝒮[fields <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ Fields] := by
  have h := evalSPMF_map_bijective_uniform_cross (BitVec 256) full full.bijective
  calc
    _ = 𝒮[Prod.fst <$> (full <$> ($ᵗ BitVec 256))] := by
      simp only [Functor.map_map, full_fst]
    _ = 𝒮[Prod.fst <$> ($ᵗ (Fields × (BitVec 24 × BitVec 48)))] := by
      simpa only [evalSPMF_map] using congrArg (fun m => Prod.fst <$> m) h
    _ = _ := evalSPMF_map_fst_uniformSample_prod

def Covered (history : List Fields) (d : Fields) : Prop :=
  d.2 ⟨8, by decide⟩ = 0#16 ∧ ∀ k : Fin 8, ∃ d' ∈ history, d'.1 = d.1 ∧ d'.2 k.castSucc = d.2 k.castSucc

noncomputable def density (history : List Fields) : ENNReal :=
  Pr[Covered history | ($ᵗ Fields)]

theorem fresh_coverage (history : List Fields) :
    Pr[fun x : BitVec 256 => Covered history (fields x) | ($ᵗ BitVec 256)] = density history := by
  change Pr[Covered history ∘ fields | ($ᵗ BitVec 256)] = _
  rw [← probEvent_map, density, probEvent_def, uniform_fields, ← probEvent_def]

/-- Connect the coverage event on uniformly sampled fields to the parser used
    by the functional signer and verifier. -/
theorem covered_parse (history : List (BitVec 256)) (x : BitVec 256) :
    Covered (history.map fields) (fields x) ↔
      Spec.powField x = 0#16 ∧
      ∀ k : Fin 8, ∃ d ∈ history,
        (Spec.parseDigest d).1 = (Spec.parseDigest x).1 ∧
          (Spec.parseDigest d).2 k = (Spec.parseDigest x).2 k := by
  have address (a b : BitVec 40) :
      BitVec.ofNat 64 a.toNat = BitVec.ofNat 64 b.toNat ↔ a = b := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have ha := a.isLt
    have hb := b.isLt
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), BitVec.toNat_inj]
  simp only [Covered, List.mem_map, parse_fields, powField_fields, address, BitVec.toNat_inj]
  constructor
  · intro ⟨hpow, h⟩
    refine ⟨hpow, fun k => ?_⟩
    obtain ⟨_, ⟨d, hd, rfl⟩, ha, hi⟩ := h k
    exact ⟨d, hd, ha, hi⟩
  · intro ⟨hpow, h⟩
    refine ⟨hpow, fun k => ?_⟩
    obtain ⟨d, hd, ha, hi⟩ := h k
    exact ⟨fields d, ⟨d, hd, rfl⟩, ha, hi⟩

/-- The signer exposes one index per FORS+C tree at each visited address. -/
def atAddress (history : List Fields) (a : BitVec 40) : List Fields :=
  history.filter (fun d => d.1 == a)

def indices (history : List Fields) (a : BitVec 40) (k : Fin 8) : Finset (BitVec 16) :=
  ((atAddress history a).map (fun d => d.2 k.castSucc)).toFinset

private theorem mem_indices (history : List Fields) (a : BitVec 40) (k : Fin 8) (x : BitVec 16) :
    x ∈ indices history a k ↔ ∃ d ∈ history, d.1 = a ∧ d.2 k.castSucc = x := by
  simp only [indices, atAddress, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq,
    and_assoc]

private def coveredEquiv (history : List Fields) :
    {d : Fields // Covered history d} ≃ (Σ a : BitVec 40, (k : Fin 8) → ↥(indices history a k)) where
  toFun d := ⟨d.1.1, fun k => ⟨d.1.2 k.castSucc, (mem_indices history d.1.1 k _).mpr (d.2.2 k)⟩⟩
  invFun a :=
    ⟨(a.1, fun k => if hk : k.val < 8 then (a.2 ⟨k.val, hk⟩).1 else 0#16),
      ⟨by simp, fun k => by
        have hk : k.castSucc.val < 8 := k.isLt
        simpa [hk] using (mem_indices history a.1 k _).mp (a.2 k).2⟩⟩
  left_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext k
      by_cases hk : k.val < 8
      · simp [hk]; rfl
      · have hk8 : k = ⟨8, by decide⟩ := Fin.ext (by omega)
        subst hk8
        simp [hk, d.2.1]
  right_inv a := by
    apply Sigma.ext rfl
    simp only [heq_eq_eq]
    funext k
    apply Subtype.ext
    have hk : k.castSucc.val < 8 := k.isLt
    simp [hk]

/-- The conditional density is the sum of products of distinct exposed index
    counts over all 40-bit addresses, divided by `2^184` (40 address + 128 FORS + 16 PoW bits). -/
theorem density_eq (history : List Fields) :
    density history = ((∑ a : BitVec 40, ∏ k : Fin 8, (indices history a k).card : Nat) : ENNReal) / 2 ^ 184 := by
  classical
  rw [density, probEvent_uniformSample]
  have hnum : ((Finset.univ : Finset Fields).filter (Covered history)).card =
      ∑ a : BitVec 40, ∏ k : Fin 8, (indices history a k).card := by
    have he (x : Fields) : x ∈ Finset.univ.filter (Covered history) ↔ x ∈ {d | Covered history d} := by simp
    rw [← Fintype.card_ofFinset _ he]
    change Fintype.card {d : Fields // Covered history d} = _
    rw [Fintype.card_congr (coveredEquiv history), Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe]
  have hden : Fintype.card Fields = 2 ^ 184 := by
    norm_num [Fields, Fintype.card_prod, Fintype.card_fun]
  rw [hnum, hden, Nat.cast_pow, Nat.cast_ofNat]

/-- Even with repeated indices, the eighth power of the address occupancy
    bounds the number of covered tuples at that address. -/
theorem density_le (history : List Fields) :
    density history ≤ ((∑ a : BitVec 40, (atAddress history a).length ^ 8 : Nat) : ENNReal) / 2 ^ 184 := by
  rw [density_eq]
  apply ENNReal.div_le_div_right
  have h : (∑ a : BitVec 40, ∏ k : Fin 8, (indices history a k).card) ≤
      ∑ a : BitVec 40, (atAddress history a).length ^ 8 := by
    refine Finset.sum_le_sum fun a _ => ?_
    have he : (∏ _k : Fin 8, (atAddress history a).length) = (atAddress history a).length ^ 8 := by simp
    rw [← he]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun k _ => ?_
    exact (List.toFinset_card_le _).trans_eq (List.length_map _)
  exact_mod_cast h

/-- The rational occupancy estimate gives the reuse allowance in the
    probability type of the experiment. -/
theorem occupancy_allowance (n : Nat) (hn : n ≤ LIFETIME) :
    ENNReal.ofReal ((∑ r ∈ Finset.range (n + 1),
      ForsOccupancy.binomWeight ((1 : ℚ) / 2 ^ 40) n r * ForsOccupancy.forsCover r : ℚ) : ℝ) ≤
      ((2 : ENNReal) ^ (129 : Nat))⁻¹ := by
  have hq := ForsOccupancy.fors_occupancy_bound n hn
  have hr := Rat.cast_le (K := ℝ).mpr hq
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at hr
  refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  norm_num [ENNReal.ofReal_pow]

def sampleFields : Nat → ProbComp (List Fields)
  | 0 => pure []
  | n + 1 => do
    let f ← $ᵗ Fields
    let t ← sampleFields n
    return f :: t

def history (t : List SecAdvance.Row) : List Fields := t.map (fields ∘ Prod.snd)

theorem history_law (n : Nat) : 𝒮[history <$> SecAdvance.sample n] = 𝒮[sampleFields n] := by
  have rowLaw : 𝒮[(fields ∘ Prod.snd) <$> SecAdvance.draw] = 𝒮[$ᵗ Fields] := by
    have he : 𝒮[fields <$> (Prod.snd <$> SecAdvance.draw)] = 𝒮[fields <$> ($ᵗ BitVec 256)] := by
      simpa only [evalSPMF_map] using congrArg (fun m => fields <$> m) SecAdvance.draw_digest
    simpa only [Functor.map_map, Function.comp_def] using he.trans uniform_fields
  induction n with
  | zero => simp [SecAdvance.sample, sampleFields, history]
  | succ n ih =>
    have he : history <$> SecAdvance.sample (n+1) =
        ((fields ∘ Prod.snd) <$> SecAdvance.draw) >>= fun f => (List.cons f) <$> (history <$> SecAdvance.sample n) := by
      simp only [SecAdvance.sample, map_bind, map_pure, bind_map_left, Functor.map_map, history,
        List.map_cons, Function.comp_def]
      simp only [map_eq_pure_bind]
    rw [he, evalSPMF_bind, rowLaw]
    unfold sampleFields
    simp only [evalSPMF_bind, ← map_eq_pure_bind, evalSPMF_map, ih]

theorem mean_bind {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (f : β → ENNReal) :
    expectedValue (p >>= k) f = expectedValue p (fun x => expectedValue (k x) f) := by
  simp only [expectedValue, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_right, mul_assoc]
  exact ENNReal.tsum_comm

theorem mean_pure {α : Type} (a : α) (f : α → ENNReal) :
    expectedValue (pure a : ProbComp α) f = f a := by
  letI : DecidableEq α := Classical.decEq α
  simp [expectedValue, probOutput_pure, eq_comm]

theorem mean_const {α : Type} (p : ProbComp α) (c : ENNReal) :
    expectedValue p (fun _ => c) = c := by
  have total : (∑' r : α, Pr[= r | p]) = 1 := by simp
  rw [expectedValue, ENNReal.tsum_mul_right, total, one_mul]

private theorem mean_mul {α : Type} (p : ProbComp α) (f : α → ENNReal) (c : ENNReal) :
    expectedValue p (fun x => f x * c) = expectedValue p f * c := by
  simp only [expectedValue, ← mul_assoc, ENNReal.tsum_mul_right]

theorem mean_sum {ι α : Type} (p : ProbComp α) (s : Finset ι) (f : ι → α → ENNReal) :
    expectedValue p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expectedValue p (f i) := by
  letI : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mean_const]
  | insert i s hi ih => simp only [Finset.sum_insert hi, expectedValue_add, ih]

private noncomputable abbrev addressRate : ENNReal := ((2 : ENNReal) ^ 40)⁻¹

private theorem address_probability (a : BitVec 40) :
    Pr[fun f : Fields => f.1 = a | ($ᵗ Fields)] = addressRate := by
  change Pr[(· = a) ∘ Prod.fst | ($ᵗ Fields)] = _
  rw [← probEvent_map, probEvent_def, evalSPMF_map_fst_uniformSample_prod, ← probEvent_def]
  rw [probEvent_eq_tsum_ite, tsum_eq_single a]
  · norm_num [probOutput_uniformSample]
  · intro b hb
    simp [hb]

theorem fall_head (r j : Nat) :
    ForsOccupancy.fall (r + 1) (j + 1) = (r + 1) * ForsOccupancy.fall r j := by
  induction j with
  | zero => simp [ForsOccupancy.fall]
  | succ j ih =>
    change ForsOccupancy.fall (r + 1) (j + 1) * (r + 1 - (j + 1)) =
      (r + 1) * (ForsOccupancy.fall r j * (r - j))
    rw [ih, Nat.add_sub_add_right, Nat.mul_assoc]

private theorem fall_zero (r j : Nat) (h : r < j) : ForsOccupancy.fall r j = 0 := by
  cases j with
  | zero => omega
  | succ j => simp [ForsOccupancy.fall, show r - j = 0 by omega]

private theorem fall_delta (r j : Nat) :
    ForsOccupancy.fall (r + 1) (j + 1) =
      ForsOccupancy.fall r (j + 1) + (j + 1) * ForsOccupancy.fall r j := by
  rw [fall_head, ForsOccupancy.fall]
  by_cases hj : j ≤ r
  · have hr : r + 1 = (r - j) + (j + 1) := by omega
    rw [hr]
    ring
  · rw [fall_zero r j (by omega)]
    simp

private theorem indicator (a : BitVec 40) (c : ENNReal) :
    expectedValue ($ᵗ Fields) (fun f => if f.1 = a then c else 0) = addressRate * c := by
  classical
  rw [← address_probability a, probEvent_eq_tsum_ite, expectedValue, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro f
  by_cases h : f.1 = a <;> simp [h]

/-- The matching-address count in an independent signing tape has the
    factorial moments of a binomial draw with success probability `2⁻⁴⁰`. -/
theorem address_moment (a : BitVec 40) (n j : Nat) :
    expectedValue (sampleFields n) (fun t => (ForsOccupancy.fall (atAddress t a).length j : ENNReal)) =
      (ForsOccupancy.fall n j : ENNReal) * addressRate ^ j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [sampleFields, mean_pure, ForsOccupancy.fall]
    | succ j => simp [sampleFields, mean_pure, atAddress, fall_zero 0 (j + 1) (by omega)]
  | succ n ih =>
    cases j with
    | zero => simp [ForsOccupancy.fall, mean_const]
    | succ j =>
      simp only [sampleFields]
      have law (f : List Fields → ENNReal) :
          expectedValue (($ᵗ Fields) >>= fun a => sampleFields n >>= fun t => pure (a :: t)) f =
            expectedValue (sampleFields n >>= fun t => ($ᵗ Fields) >>= fun a => pure (a :: t)) f := by
        simp only [expectedValue, probOutput_def, evalSPMF_bind_bind_swap ($ᵗ Fields) (sampleFields n)]
      rw [law]
      simp only [mean_bind, mean_pure]
      have step (f : Fields) (t : List Fields) :
          (ForsOccupancy.fall (atAddress (f :: t) a).length (j + 1) : ENNReal) =
            (ForsOccupancy.fall (atAddress t a).length (j + 1) : ENNReal) +
              if f.1 = a then (ForsOccupancy.fall (atAddress t a).length j : ENNReal) * (j + 1) else 0 := by
        by_cases h : f.1 = a
        · simp only [atAddress, List.filter_cons, beq_iff_eq, h, if_true, List.length_cons,
            fall_delta, Nat.cast_add, Nat.cast_mul, Nat.cast_succ, mul_comm]
        · simp [atAddress, h]
      simp only [step, expectedValue_add, mean_const, indicator, mul_left_comm addressRate,
        ← mul_assoc, mean_mul, ih]
      rw [fall_delta, Nat.cast_add, Nat.cast_mul, Nat.cast_succ, pow_succ]
      ring

private theorem address_moment_le (a : BitVec 40) (n j : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (sampleFields n) (fun t => (ForsOccupancy.fall (atAddress t a).length j : ENNReal)) ≤ 1 := by
  rw [address_moment]
  have h : (ForsOccupancy.fall n j : ENNReal) ≤ ((2 : ENNReal) ^ 40) ^ j := by
    exact_mod_cast (ForsOccupancy.fall_le_pow n j).trans (Nat.pow_le_pow_left hn j)
  refine (mul_le_mul' h le_rfl).trans_eq ?_
  rw [← mul_pow, ENNReal.mul_inv_cancel (by positivity) (by simp), one_pow]

private noncomputable def jointWeight (s : Finset (BitVec 40)) (j : BitVec 40 → Nat)
    (t : List Fields) : ENNReal :=
  ∏ a ∈ s, (ForsOccupancy.fall (atAddress t a).length (j a) : ENNReal)

private def decOrder (j : BitVec 40 → Nat) (a : BitVec 40) : BitVec 40 → Nat :=
  Function.update j a (j a - 1)

private theorem joint_step (s : Finset (BitVec 40)) (j : BitVec 40 → Nat)
    (f : Fields) (t : List Fields) :
    jointWeight s j (f :: t) = jointWeight s j t +
      ∑ a ∈ s, if f.1 = a then (j a : ENNReal) * jointWeight s (decOrder j a) t else 0 := by
  have miss (a : BitVec 40) (h : f.1 ≠ a) : atAddress (f :: t) a = atAddress t a := by
    simp [atAddress, h]
  by_cases mem : f.1 ∈ s
  · rw [Finset.sum_eq_single f.1]
    · simp only [if_true]
      let a := f.1
      have count : (atAddress (f :: t) a).length = (atAddress t a).length + 1 := by
        simp [atAddress, a]
      let prod := ∏ b ∈ s.erase a, (ForsOccupancy.fall (atAddress t b).length (j b) : ENNReal)
      have stepProd :
          (∏ b ∈ s.erase a, (ForsOccupancy.fall (atAddress (f :: t) b).length (j b) : ENNReal)) = prod := by
        apply Finset.prod_congr rfl
        intro b hb
        rw [miss b (Finset.ne_of_mem_erase hb).symm]
      have decProd :
          (∏ b ∈ s.erase a, (ForsOccupancy.fall (atAddress t b).length (decOrder j a b) : ENNReal)) = prod := by
        apply Finset.prod_congr rfl
        intro b hb
        rw [decOrder, Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      simp only [jointWeight, ← Finset.prod_erase_mul s _ mem]
      change (∏ b ∈ s.erase a, (ForsOccupancy.fall (atAddress (f :: t) b).length (j b) : ENNReal)) *
          (ForsOccupancy.fall (atAddress (f :: t) a).length (j a) : ENNReal) =
        prod * (ForsOccupancy.fall (atAddress t a).length (j a) : ENNReal) +
          (j a : ENNReal) * ((∏ b ∈ s.erase a,
            (ForsOccupancy.fall (atAddress t b).length (decOrder j a b) : ENNReal)) *
              (ForsOccupancy.fall (atAddress t a).length (decOrder j a a) : ENNReal))
      rw [stepProd, decProd, count]
      simp only [decOrder, Function.update_self]
      cases j a with
      | zero => simp [ForsOccupancy.fall]
      | succ k =>
        simp only [Nat.add_sub_cancel, fall_delta, Nat.cast_add, Nat.cast_mul, mul_add]
        ac_rfl
    · intro a _ hne
      simp [Ne.symm hne]
    · exact fun h => (h mem).elim
  · have zero :
        (∑ a ∈ s, if f.1 = a then (j a : ENNReal) * jointWeight s (decOrder j a) t else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have h : f.1 ≠ a := fun e => mem (e ▸ ha)
      rw [if_neg h]
    rw [zero, add_zero]
    apply Finset.prod_congr rfl
    intro a ha
    rw [miss a (fun e => mem (e ▸ ha))]

private theorem order_dec_sum (s : Finset (BitVec 40)) (j : BitVec 40 → Nat)
    (a : BitVec 40) (ha : a ∈ s) (h : j a ≠ 0) :
    (∑ b ∈ s, decOrder j a b) = (∑ b ∈ s, j b) - 1 := by
  have he : (∑ b ∈ s.erase a, decOrder j a b) = ∑ b ∈ s.erase a, j b := by
    refine Finset.sum_congr rfl fun b hb => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
  rw [← Finset.sum_erase_add _ _ ha, he, decOrder, Function.update_self,
    ← Finset.sum_erase_add s j ha]
  omega

private theorem joint_moment (n : Nat) (s : Finset (BitVec 40)) (j : BitVec 40 → Nat) :
    let order := ∑ a ∈ s, j a
    expectedValue (sampleFields n) (jointWeight s j) =
      (ForsOccupancy.fall n order : ENNReal) * addressRate ^ order := by
  dsimp only
  induction n generalizing j with
  | zero =>
    rw [sampleFields, mean_pure]
    by_cases hz : (∑ a ∈ s, j a) = 0
    · have hzero := Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Nat.zero_le (j a)) |>.mp hz
      simp only [hz, ForsOccupancy.fall, Nat.cast_one, pow_zero, mul_one, jointWeight]
      exact Finset.prod_eq_one fun a ha => by simp [hzero a ha, ForsOccupancy.fall]
    · have exists_pos : ∃ a ∈ s, 0 < j a := by
        by_contra! h
        exact hz (Finset.sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (h a ha))
      obtain ⟨a, ha, hp⟩ := exists_pos
      rw [fall_zero 0 _ (Nat.pos_of_ne_zero hz), Nat.cast_zero, zero_mul, jointWeight]
      refine Finset.prod_eq_zero ha ?_
      simp [atAddress, fall_zero 0 _ hp]
  | succ n ih =>
    let order := ∑ a ∈ s, j a
    have order_eq : (∑ a ∈ s, j a) = order := rfl
    simp only [sampleFields, order_eq]
    have swap :
        expectedValue (($ᵗ Fields) >>= fun a => sampleFields n >>= fun t => pure (a :: t)) (jointWeight s j) =
        expectedValue (sampleFields n >>= fun t => ($ᵗ Fields) >>= fun a => pure (a :: t)) (jointWeight s j) := by
      simp only [expectedValue, probOutput_def, evalSPMF_bind_bind_swap ($ᵗ Fields) (sampleFields n)]
    rw [swap]
    simp only [mean_bind, mean_pure, joint_step, expectedValue_add, mean_const, mean_sum, indicator,
      mul_comm _ (jointWeight s (decOrder j _) _), ← mul_assoc, mean_mul, ih, order_eq]
    by_cases hz : order = 0
    · have hzero := Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Nat.zero_le (j a)) |>.mp (order_eq.trans hz)
      simp only [hz, ForsOccupancy.fall, Nat.cast_one, pow_zero, mul_one]
      have sumZero : (∑ a ∈ s, ((ForsOccupancy.fall n (∑ b ∈ s, decOrder j a b) : ENNReal) *
          addressRate ^ (∑ b ∈ s, decOrder j a b)) * addressRate * (j a : ENNReal)) = 0 := by
        exact Finset.sum_eq_zero fun a ha => by simp [hzero a ha]
      rw [sumZero, add_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have factor :
          (∑ a ∈ s, ((ForsOccupancy.fall n (∑ b ∈ s, decOrder j a b) : ENNReal) *
            addressRate ^ (∑ b ∈ s, decOrder j a b)) * addressRate * (j a : ENNReal)) =
            (order : ENNReal) * ((ForsOccupancy.fall n k : ENNReal) * addressRate ^ order) := by
        rw [← order_eq, Nat.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        by_cases h : j a = 0
        · simp [h]
        · rw [order_dec_sum s j a ha h, order_eq, hk]
          simp only [Nat.succ_sub_one, pow_succ]
          ac_rfl
      rw [factor, hk, fall_delta, Nat.cast_add, Nat.cast_mul, add_mul]
      congr 1
      exact (mul_assoc (k.succ : ENNReal) (ForsOccupancy.fall n k : ENNReal) (addressRate ^ k.succ)).symm

/-- Mixed factorial moments for distinct addresses are bounded by one at
    lifetime. This accounts for all the occupancies in the same tape. -/
theorem mixed_address_moment (n : Nat) (hn : n ≤ LIFETIME) (s : Finset (BitVec 40))
    (j : BitVec 40 → Nat) :
    expectedValue (sampleFields n) (fun t =>
      ∏ a ∈ s, (ForsOccupancy.fall (atAddress t a).length (j a) : ENNReal)) ≤ 1 := by
  change expectedValue (sampleFields n) (jointWeight s j) ≤ 1
  rw [joint_moment]
  let order := ∑ a ∈ s, j a
  have h : (ForsOccupancy.fall n order : ENNReal) ≤ ((2 : ENNReal) ^ 40) ^ order := by
    exact_mod_cast (ForsOccupancy.fall_le_pow n order).trans (Nat.pow_le_pow_left hn order)
  refine (mul_le_mul' h le_rfl).trans_eq ?_
  rw [← mul_pow, ENNReal.mul_inv_cancel (by positivity) (by simp), one_pow]

private theorem eighth_moment (a : BitVec 40) (n : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (sampleFields n) (fun t => ((atAddress t a).length : ENNReal) ^ 8) ≤ 4140 := by
  have series (r : Nat) : (r : ENNReal) ^ 8 =
      (ForsOccupancy.fall r 1 : ENNReal) + 127 * (ForsOccupancy.fall r 2 : ENNReal) +
        966 * (ForsOccupancy.fall r 3 : ENNReal) + 1701 * (ForsOccupancy.fall r 4 : ENNReal) +
        1050 * (ForsOccupancy.fall r 5 : ENNReal) + 266 * (ForsOccupancy.fall r 6 : ENNReal) +
        28 * (ForsOccupancy.fall r 7 : ENNReal) + (ForsOccupancy.fall r 8 : ENNReal) := by
    have he : r ^ 8 = ForsOccupancy.fall r 1 + 127 * ForsOccupancy.fall r 2 +
        966 * ForsOccupancy.fall r 3 + 1701 * ForsOccupancy.fall r 4 + 1050 * ForsOccupancy.fall r 5 +
        266 * ForsOccupancy.fall r 6 + 28 * ForsOccupancy.fall r 7 +
        ForsOccupancy.fall r 8 := by exact_mod_cast ForsOccupancy.pow8_eq_stirling_fall r
    exact_mod_cast he
  simp only [series, expectedValue_add, mul_comm (127 : ENNReal), mul_comm (966 : ENNReal),
    mul_comm (1701 : ENNReal), mul_comm (1050 : ENNReal), mul_comm (266 : ENNReal),
    mul_comm (28 : ENNReal), mean_mul]
  let hb := fun j => address_moment_le a n j hn
  calc
    _ ≤ 1 + 1 * 127 + 1 * 966 + 1 * 1701 + 1 * 1050 + 1 * 266 + 1 * 28 + 1 := by
      gcongr <;> apply hb
    _ = (4140 : ENNReal) := by norm_num

/-- Mean coverage density over the full lifetime tape. A fresh digest answer
    is tested against all the rows, including unused rows. -/
theorem mean_density (n : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (SecAdvance.sample n) (density ∘ history) ≤ ((2 : ENNReal) ^ 129)⁻¹ := by
  have hm : expectedValue (SecAdvance.sample n) (density ∘ history) =
      expectedValue (sampleFields n) density := by
    calc
      _ = expectedValue (history <$> SecAdvance.sample n) density := by
        simp only [map_eq_pure_bind, mean_bind, mean_pure, Function.comp_def]
      _ = _ := by simp only [expectedValue, probOutput_def, history_law]
  rw [hm]
  calc
    _ ≤ expectedValue (sampleFields n) (fun t =>
        ((∑ a : BitVec 40, (atAddress t a).length ^ 8 : Nat) : ENNReal) / 2 ^ 184) :=
      expectedValue_mono _ density_le
    _ = (∑ a : BitVec 40, expectedValue (sampleFields n) (fun t => ((atAddress t a).length : ENNReal)^8)) / 2^184 := by
      simp only [Nat.cast_sum, Nat.cast_pow, div_eq_mul_inv, mean_mul, mean_sum]
    _ ≤ (∑ _a : BitVec 40, (4140 : ENNReal)) / 2^184 :=
      ENNReal.div_le_div_right (Finset.sum_le_sum (fun a _ => eighth_moment a n hn)) _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
      have hc : (Fintype.card (BitVec 40) : ENNReal) * 4140 ≤ (2 : ENNReal)^55 := by norm_num
      refine (mul_le_mul' hc le_rfl).trans_eq ?_
      have hp : (2 : ENNReal)^184 = 2^55 * 2^129 := by rw [← pow_add]
      have h55 : (2 : ENNReal)^55 ≠ 0 := by positivity
      have h129 : (2 : ENNReal)^129 ≠ 0 := by positivity
      rw [hp, ENNReal.mul_inv (Or.inl h55) (Or.inr h129), ← mul_assoc,
        ENNReal.mul_inv_cancel h55 (by simp), one_mul]

section Monitor

open Requests

abbrev TapeState := SecAdvance.State × List SecAdvance.Row

noncomputable def rate (h : List Fields) (q : Query) : ENNReal :=
  if tagOf q = 3 then density h else 0

def probes : SecAdvance.TapeSpec.Domain → List Query
  | .inl (.inr q) => [q]
  | _ => []

def step (q : SecAdvance.TapeSpec.Domain) (s : TapeState) :
    ProbComp (SecAdvance.TapeSpec.Range q × TapeState) :=
  match q with
  | .inl q => (fun z => (z.1, z.2, s.2)) <$> (SecAdvance.ordinary q).run s.1
  | .inr m => SecAdvance.signFrom s.1 m s.2

def marked (h : List Fields) (s : TapeState) :
    (q : SecAdvance.TapeSpec.Domain) → SecAdvance.TapeSpec.Range q → Prop
  | .inl (.inr q), x => tagOf q = 3 ∧ s.1.cache q = none ∧ Covered h (fields x)
  | _, _ => False

theorem raw_coverage_charge (h : List Fields) (s : SecAdvance.State) (q : Query) :
    Pr[fun x => s.cache q = none ∧ Covered h (fields x.1) | SecAdvance.raw q s] ≤ density h := by
  rw [SecAdvance.raw, probEvent_map, randomOracle.run_eq]
  cases hc : s.cache q with
  | some _ => simp
  | none =>
    simp only [true_and, ← map_eq_pure_bind, probEvent_map, Function.comp_def]
    exact (fresh_coverage h).le

theorem step_charge (h : List Fields) (q : SecAdvance.TapeSpec.Domain) (s : TapeState) :
    Pr[fun z => marked h s q z.1 | step q s] ≤ ((probes q).map (rate h)).sum := by
  cases q with
  | inr m => simp [marked, probes]
  | inl w =>
    cases w with
    | inl n => simp [marked, probes]
    | inr q =>
      by_cases ht : tagOf q = 3
      swap
      · simp [marked, probes, rate, ht]
      simp only [step, SecAdvance.ordinary, StateT.run,
        probEvent_map, marked, probes, rate, ht, true_and, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, if_true, Function.comp_def]
      exact raw_coverage_charge h s.1 q

structure Observed (α : Type) where
  value : α
  state : TapeState
  calls : List Query
  hit : Bool

noncomputable def record {α : Type} (h : List Fields) (s : TapeState)
    (q : SecAdvance.TapeSpec.Domain) (v : SecAdvance.TapeSpec.Range q) (z : Observed α) : Observed α := by
  classical
  exact {z with calls := probes q ++ z.calls, hit := decide (marked h s q v) || z.hit}

/-- The monitor records whether a fresh raw digest was covered, including a
    digest first read during the verifier. Its flags do not affect its choices. -/
noncomputable def observe {α : Type} (h : List Fields) (p : OracleComp SecAdvance.TapeSpec α) :
    TapeState → ProbComp (Observed α) :=
  OracleComp.construct (fun a s => pure ⟨a, s, [], false⟩) (fun q _ rec s => do
    let (v, s') ← step q s
    record h s q v <$> rec v s') p

/-- Forgetting the monitor restores the programmed experiment with the same
    tape and public cache. -/
theorem observe_projection {α : Type} (h : List Fields) (p : OracleComp SecAdvance.TapeSpec α)
    (s : TapeState) :
    (fun z => (z.value, z.state.1)) <$> observe h p s = SecAdvance.run p s.1 s.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [observe, SecAdvance.run, construct_pure]
  | query_bind q k ih =>
    simp only [observe, SecAdvance.run, construct_query_bind, map_bind, Functor.map_map]
    change (step q s >>= fun x => (fun z => (z.value, z.state.1)) <$> observe h (k x.1) x.2) = _
    simp only [ih]
    cases q with
    | inl w => simp only [step, bind_map_left]; rfl
    | inr m => rfl

theorem mean_indicator {α : Type} (p : ProbComp α) (e : α → Prop) [DecidablePred e] :
    expectedValue p (fun x => if e x then 1 else 0) = Pr[e | p] := by
  classical
  rw [expectedValue, probEvent_eq_tsum_ite]
  apply tsum_congr
  intro x
  by_cases hx : e x <;> simp [hx]

/-- With the signing tape held fixed, the coverage loss is charged only to
    raw digest-domain queries actually made on the adaptive run. -/
theorem coverage_charge {α : Type} (h : List Fields) (p : OracleComp SecAdvance.TapeSpec α)
    (s : TapeState) :
    Pr[fun z => z.hit = true | observe h p s] ≤
      expectedValue (observe h p s) (fun z => (z.calls.map (rate h)).sum) := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [observe, construct_pure]
  | query_bind q k ih =>
    simp only [observe, construct_query_bind]
    change Pr[fun z : Observed α => z.hit = true | step q s >>= fun x =>
      record h s q x.1 <$> observe h (k x.1) x.2] ≤
        expectedValue (step q s >>= fun x => record h s q x.1 <$> observe h (k x.1) x.2)
          (fun z => (z.calls.map (rate h)).sum)
    rw [probEvent_bind_eq_expectedValue, mean_bind]
    have he (x : SecAdvance.TapeSpec.Range q × TapeState) :
        expectedValue (record h s q x.1 <$> observe h (k x.1) x.2) (fun z => (z.calls.map (rate h)).sum) =
          ((probes q).map (rate h)).sum + expectedValue (observe h (k x.1) x.2) (fun z => (z.calls.map (rate h)).sum) := by
      simp only [map_eq_pure_bind, mean_bind, mean_pure, record, List.map_append, List.sum_append,
        expectedValue_add, mean_const]
    simp only [he, expectedValue_add, mean_const]
    refine le_trans ?_ (add_le_add (step_charge h q s) le_rfl)
    rw [← mean_indicator, ← expectedValue_add]
    apply expectedValue_mono
    intro x
    rw [probEvent_map]
    by_cases hx : marked h s q x.1
    · simp only [hx, if_true]
      exact probEvent_le_one.trans le_self_add
    · simp only [Function.comp_def, record, hx, decide_false, Bool.false_or, if_false, zero_add]
      exact ih x.1 x.2

/-- A cached covered digest is charged at the first public draw unless it
    came from signing. Later reads can use the same cached answer. -/
def Programmed (s : SecAdvance.State) (q : Query) : Prop :=
  ∃ m r, s.signed m = some r ∧ SecAdvance.digestQuery m r = q

def GoodCache (h : List Fields) (s : SecAdvance.State) : Prop :=
  ∀ q x, tagOf q = 3 → s.cache q = some x → Covered h (fields x) → Programmed s q

theorem initial_goodCache (h : List Fields) : GoodCache h SecAdvance.initial := by
  simp [GoodCache, SecAdvance.initial]

private theorem install_goodCache {h : List Fields} {s : SecAdvance.State} (good : GoodCache h s)
    (m : Message) (r : SecAdvance.Row) (fresh : s.signed m = none) :
    GoodCache h (SecAdvance.install s m r) := by
  intro q x tag cached covered
  by_cases he : q = SecAdvance.digestQuery m r
  · exact ⟨m, r, by simp only [SecAdvance.install, Function.update_self], he.symm⟩
  · change s.cache.cacheQuery (SecAdvance.digestQuery m r) r.2 q = some x at cached
    rw [QueryCache.cacheQuery_of_ne _ _ he] at cached
    obtain ⟨m', r', hm', eq⟩ := good q x tag cached covered
    have hn : m' ≠ m := by
      rintro rfl
      rw [fresh] at hm'
      cases hm'
    exact ⟨m', r', by simpa only [SecAdvance.install, Function.update_of_ne hn] using hm', eq⟩

private theorem raw_goodCache {h : List Fields} {s : TapeState} (good : GoodCache h s.1)
    (q : Query) (out : BitVec 256 × SecAdvance.State) (run : out ∈ support (SecAdvance.raw q s.1))
    (clear : ¬ marked h s (.inl (.inr q)) out.1) : GoodCache h out.2 := by
  rw [SecAdvance.raw, support_map] at run
  obtain ⟨⟨y, c⟩, hc, rfl⟩ := run
  rw [randomOracle.run_eq] at hc
  cases hq : s.1.cache q with
  | some x =>
    simp only [hq, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, rfl⟩ := hc
    exact good
  | none =>
    simp only [hq, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, _, rfl, rfl⟩ := hc
    intro r x tag cached covered
    change s.1.cache.cacheQuery q y r = some x at cached
    by_cases he : r = q
    · subst r
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at cached
      subst x
      exact (clear ⟨tag, hq, covered⟩).elim
    · rw [QueryCache.cacheQuery_of_ne _ _ he] at cached
      exact good r x tag cached covered

theorem step_goodCache (h : List Fields) (s : TapeState) (good : GoodCache h s.1)
    (q : SecAdvance.TapeSpec.Domain) (out : SecAdvance.TapeSpec.Range q × TapeState)
    (run : out ∈ support (step q s)) (clear : ¬ marked h s q out.1) : GoodCache h out.2.1 := by
  cases q with
  | inl w =>
    cases w with
    | inl n =>
      simp only [step, SecAdvance.ordinary, StateT.run, Functor.map_map, support_map] at run
      obtain ⟨_, _, rfl⟩ := run
      exact good
    | inr q =>
      simp only [step, SecAdvance.ordinary, StateT.run, support_map] at run
      obtain ⟨x, hit, rfl⟩ := run
      exact raw_goodCache good q x hit clear
  | inr m =>
    cases hm : s.1.signed m with
    | some row =>
      simp only [step, SecAdvance.signFrom, hm, mem_support_pure_iff] at run
      subst out
      exact good
    | none =>
      cases ht : s.2 with
      | nil =>
        simp only [step, SecAdvance.signFrom, hm, ht, support_map] at run
        obtain ⟨r, _, rfl⟩ := run
        exact install_goodCache good m r hm
      | cons r rs =>
        simp only [step, SecAdvance.signFrom, hm, ht, mem_support_pure_iff] at run
        subst out
        exact install_goodCache good m r hm

theorem observe_goodCache {α : Type} (h : List Fields) (p : OracleComp SecAdvance.TapeSpec α)
    (s : TapeState) (good : GoodCache h s.1) (out : Observed α)
    (run : out ∈ support (observe h p s)) (clear : out.hit = false) : GoodCache h out.state.1 := by
  classical
  induction p using OracleComp.inductionOn generalizing s out with
  | pure a =>
    simp only [observe, construct_pure, mem_support_pure_iff] at run
    subst out
    exact good
  | query_bind q k ih =>
    simp only [observe, construct_query_bind, mem_support_bind_iff, support_map] at run
    obtain ⟨x, hx, tail, ht, rfl⟩ := run
    change (decide (marked h s q x.1) || tail.hit) = false at clear
    obtain ⟨noHit, tailClear⟩ := Bool.or_eq_false_iff.mp clear
    exact ih x.1 x.2 (step_goodCache h s good q x hx (of_decide_eq_false noHit)) tail ht tailClear

end Monitor

end ShrincsGolfCandidate.V1.SecCoverage
