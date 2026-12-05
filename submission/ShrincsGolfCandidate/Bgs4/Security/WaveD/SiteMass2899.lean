import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel

/-!
# `S = 2,899 B`: point masses of the per-site reductions of a uniform 256-bit answer (`SiteMass2899.lean`)

EXT-8 port of the Wave D `SiteMass.lean` onto the 2,899 B reductions (`CONTRACT_2899.md` §2). For
`x ← $ᵗ BitVec 256`:
* `step1NodeOf x = g` w.p. `≤ 1/(141·2¹²¹) + 2⁻¹⁸⁵` (true-width step-1 slots, `w2 % 141`);
* `chainNodeOf x = g` w.p. `≤ 1/(134·2¹²¹) + 2⁻¹⁸⁵`, `merkleNodeOf x = g` w.p. `≤ 1/(134·2¹²⁰) + 2⁻¹⁸⁴`;
* `pkRootOf x = g` w.p. `≤ 2⁻¹²⁸`, `x = g` w.p. `≤ 2⁻²⁵⁶`;
* `decodeHWots l x = some v` w.p. `≤ 489/2¹³⁶` (hit multiplicity, 72-bit `w1'`).
All bounds reduce to counting `n < 2²⁵⁶` through `n ↦ (n % A, n / A)`; the FRAC bound `frac_mass_le` is
generic in the radix `A ≤ 2⁶⁴` (instantiated at `134`, `141`, and at Wave D's `151` as a cross-check).

The per-tag cost table at the 2,899 B widths (`M_c = 134·2¹²¹`, `M_a = 134·2¹²⁰`, `M_1 = 141·2¹²¹`, hit
`489/2¹³⁶`) holds at `c − 2⁻¹⁸²` with `c = 2/M_c + 2⁻¹⁷⁹ = (2⁵⁸ + 67)/(67·2¹⁷⁹)` (`table2899`, one kernel
`decide`), and `stepCost2899_biased` gives `tagCost + 2⁻¹⁸² ≤ c` (`clauses.json`: `c_exact`,
`tag_ok`). `pair_bias_le` / `row_bias_lt` absorb the FRAC biases of a row.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.SiteMass

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

/-! ### Counting through `n ↦ (n % A, n / A)` -/

theorem card_range_mul_filter (A : Nat) (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    ∀ B : Nat, ((Finset.range (A * B)).filter (fun n => P (n % A) ∧ Q (n / A))).card =
      ((Finset.range A).filter P).card * ((Finset.range B).filter Q).card := by
  intro B
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show A * (B + 1) = A * B + A by ring, Finset.range_add, Finset.filter_union,
      Finset.card_union_of_disjoint]
    · rw [ih, Finset.range_add_one, Finset.filter_insert]
      have himg : (Finset.map (addLeftEmbedding (A * B)) (Finset.range A)).filter
          (fun n => P (n % A) ∧ Q (n / A)) =
          if Q B then (Finset.map (addLeftEmbedding (A * B)) ((Finset.range A).filter P)) else ∅ := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hP, hQ⟩
          have hmod : (A * B + a) % A = a := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt ha
          have hdiv : (A * B + a) / A = B := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero]
          rw [hmod] at hP; rw [hdiv] at hQ
          rw [if_pos hQ]; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range,
            addLeftEmbedding_apply]
          exact ⟨a, ⟨ha, hP⟩, rfl⟩
        · intro h
          by_cases hQ : Q B
          · rw [if_pos hQ] at h
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range, addLeftEmbedding_apply] at h
            obtain ⟨a, ⟨ha, hP⟩, rfl⟩ := h
            have hmod : (A * B + a) % A = a := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt ha
            have hdiv : (A * B + a) / A = B := by
              rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero]
            exact ⟨⟨a, ha, rfl⟩, by rw [hmod]; exact hP, by rw [hdiv]; exact hQ⟩
          · rw [if_neg hQ] at h; simp at h
      rw [himg]
      by_cases hQ : Q B
      · rw [if_pos hQ, if_pos hQ, Finset.card_map, Finset.card_insert_of_notMem (by simp)]; ring
      · rw [if_neg hQ, if_neg hQ]; simp
    · rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at h1 h2
      obtain ⟨a, _, rfl⟩ := h2.1
      omega

theorem probEvent_uniform_toNat (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    Pr[fun x : BitVec n => P x.toNat | ($ᵗ BitVec n : ProbComp (BitVec n))] =
      fr ((Finset.range (2 ^ n)).filter P).card (2 ^ n) := by
  rw [probEvent_eq_tsum_ite]
  simp_rw [probOutput_uniformSample, card_bitVec_any n]
  rw [tsum_fintype]
  have h1 : ∀ x : BitVec n, (if P x.toNat then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      (if P x.toNat then 1 else 0) * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    intro x; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_mul, fr, div_eq_mul_inv]
  congr 1
  rw [← HitMult.map_bvEmb_univ, Finset.filter_map, Finset.card_map, Finset.card_filter]
  push_cast
  rfl

theorem probEvent_uniform_toNat_le (n : Nat) (P : Nat → Prop) [DecidablePred P] (Q : BitVec n → Prop)
    [DecidablePred Q] (hQ : ∀ x, Q x → P x.toNat) :
    Pr[Q | ($ᵗ BitVec n : ProbComp (BitVec n))] ≤
      fr ((Finset.range (2 ^ n)).filter P).card (2 ^ n) := by
  rw [← probEvent_uniform_toNat n P]
  exact probEvent_mono fun x _ hx => hQ x hx

theorem card_filter_eq_le (A : Nat) (a : Nat) :
    ((Finset.range A).filter (fun x => x = a)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  rw [hx.2, hy.2]

theorem card_true (B : Nat) : ((Finset.range B).filter (fun _ : Nat => True)).card = B := by
  simp

theorem toNat_extract (x : BitVec 256) (s w : Nat) : (x.extractLsb' s w).toNat = x.toNat / 2 ^ s % 2 ^ w := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

/-- Count of `n < 2^(k+m)` with `n % 2^k = a`. -/
theorem card_low_eq_le (k m a : Nat) :
    ((Finset.range (2 ^ (k + m))).filter (fun n => n % 2 ^ k = a ∧ True)).card ≤ 2 ^ m := by
  rw [pow_add, card_range_mul_filter (2 ^ k) (fun x => x = a) (fun _ => True), card_true]
  calc _ ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ (card_filter_eq_le _ _)
    _ = _ := one_mul _

/-! ### The masses -/

theorem probEvent_uniform_lowBits_le (k m : Nat) (hkm : k + m = 256) (g : Nat) (Q : BitVec 256 → Prop)
    [DecidablePred Q] (hQ : ∀ x, Q x → x.toNat % 2 ^ k = g) :
    Pr[Q | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (2 ^ k) := by
  refine (probEvent_uniform_toNat_le 256 (fun n => n % 2 ^ k = g ∧ True) Q
    (fun x hx => ⟨hQ x hx, trivial⟩)).trans ?_
  have hc := card_low_eq_le k m g
  rw [hkm] at hc
  refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ hc)).trans ?_
  apply fr_le_fr (by positivity) (by positivity)
  rw [← hkm, pow_add, one_mul, Nat.mul_comm]

theorem probEvent_uniform_eq256_le (g : BitVec 256) :
    Pr[fun x : BitVec 256 => x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (2 ^ 256) := by
  apply probEvent_uniform_lowBits_le 256 0 rfl g.toNat
  intro x hx; subst hx; exact Nat.mod_eq_of_lt x.isLt

theorem probEvent_uniform_pkRootOf_le (g : BitVec 128) :
    Pr[fun x : BitVec 256 => pkRootOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (2 ^ 128) := by
  apply probEvent_uniform_lowBits_le 128 128 rfl g.toNat
  intro x hx; subst hx
  rw [pkRootOf, toNat_extract]; simp

/-- Generic FRAC count at radix `A ≤ 2⁶⁴`: `lo = n % 2^k`, `hi = (n / 2^128 % 2^64) % A` (`k + j = 128`). -/
theorem frac_mass_le (A : Nat) (hA0 : 0 < A) (_hA : A ≤ 2 ^ 64) (k j : Nat) (hkj : k + j = 128)
    (a b : Nat) (Q : BitVec 256 → Prop) [DecidablePred Q]
    (hQ : ∀ x, Q x → x.toNat % 2 ^ k = a ∧ x.toNat / 2 ^ 128 % 2 ^ 64 % A = b) :
    Pr[Q | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (A * 2 ^ k) + fr 1 (2 ^ (k + 64)) := by
  refine (probEvent_uniform_toNat_le 256
    (fun n => (n % 2 ^ 128) % 2 ^ k = a ∧ (n / 2 ^ 128 % 2 ^ 64) % A = b) Q ?_).trans ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := hQ x hx
    refine ⟨?_, h2⟩
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k ≤ 128))]; exact h1
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 128) (fun a' => a' % 2 ^ k = a)
      (fun m => m % 2 ^ 64 % A = b) (2 ^ 128)
    have hP : ((Finset.range (2 ^ 128)).filter (fun a' => a' % 2 ^ k = a)).card ≤ 2 ^ j := by
      have h := card_low_eq_le k j a
      rw [hkj] at h
      simpa only [and_true] using h
    have hQc : ((Finset.range (2 ^ 128)).filter (fun m => m % 2 ^ 64 % A = b)).card ≤
        (2 ^ 64 / A + 1) * 2 ^ 64 := by
      have h := card_range_mul_filter (2 ^ 64) (fun y => y % A = b) (fun _ => True) (2 ^ 64)
      rw [← pow_add, card_true] at h
      have h' : ((Finset.range (2 ^ 128)).filter (fun m => m % 2 ^ 64 % A = b)).card =
          ((Finset.range (2 ^ 64)).filter (fun y => y % A = b)).card * 2 ^ 64 := by
        simpa only [and_true] using h
      rw [h']
      exact Nat.mul_le_mul_right _ (card_fiber_mod_le (2 ^ 64) A b)
    have hcard : ((Finset.range (2 ^ 256)).filter
        (fun n => (n % 2 ^ 128) % 2 ^ k = a ∧ (n / 2 ^ 128 % 2 ^ 64) % A = b)).card ≤
        2 ^ j * ((2 ^ 64 / A + 1) * 2 ^ 64) := by
      rw [h256, hc]; exact Nat.mul_le_mul hP hQc
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right (2 ^ 256) hcard)).trans ?_
    rw [fr_add (by positivity) (by positivity)]
    apply fr_le_fr (by positivity) (by positivity)
    have hq : A * (2 ^ 64 / A) ≤ 2 ^ 64 := Nat.mul_div_le _ _
    have h256' : (2 : Nat) ^ 256 = 2 ^ j * 2 ^ k * 2 ^ 64 * 2 ^ 64 := by
      rw [← pow_add, ← pow_add, ← pow_add, show j + k + 64 + 64 = 256 by omega]
    rw [h256']
    have e : 2 ^ j * ((2 ^ 64 / A + 1) * 2 ^ 64) * (A * 2 ^ k * 2 ^ (k + 64)) =
        (2 ^ j * 2 ^ k * 2 ^ 64) * (2 ^ k * 2 ^ 64) * (A * (2 ^ 64 / A) + A) := by
      rw [pow_add]; ring
    have e2 : (1 * 2 ^ (k + 64) + A * 2 ^ k * 1) * (2 ^ j * 2 ^ k * 2 ^ 64 * 2 ^ 64) =
        (2 ^ j * 2 ^ k * 2 ^ 64) * (2 ^ k * 2 ^ 64) * (2 ^ 64 + A) := by
      rw [pow_add]; ring
    rw [e, e2]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Shape of every FRAC reduction: `lo(k bits) + (w2 % A)·2^k`, `w2 = ans[128,192)`. -/
theorem frac_red_fields (A k : Nat) (x : BitVec 256) (g : Node)
    (hg : g.toNat = (x.extractLsb' 0 k).toNat + ((x.extractLsb' 128 64).toNat % A) * 2 ^ k) :
    x.toNat % 2 ^ k = g.toNat % 2 ^ k ∧ x.toNat / 2 ^ 128 % 2 ^ 64 % A = g.toNat / 2 ^ k := by
  rw [hg, toNat_extract, toNat_extract]
  have hlo : x.toNat / 2 ^ 0 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  simp only [pow_zero, Nat.div_one] at hlo ⊢
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- **Step-1 slot** (`M_1 = 141·2¹²¹`): `≤ 1/(141·2¹²¹) + 2⁻¹⁸⁵`. -/
theorem probEvent_uniform_step1NodeOf_le (g : Node) :
    Pr[fun x : BitVec 256 => step1NodeOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (141 * 2 ^ 121) + fr 1 (2 ^ 185) := by
  apply frac_mass_le 141 (by norm_num) (by norm_num) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx
  exact frac_red_fields 141 121 x _ (step1NodeOf_toNat x)

/-- **Chain node** (`M_c = 134·2¹²¹`): `≤ 1/(134·2¹²¹) + 2⁻¹⁸⁵`. -/
theorem probEvent_uniform_chainNodeOf_le (g : Node) :
    Pr[fun x : BitVec 256 => chainNodeOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (134 * 2 ^ 121) + fr 1 (2 ^ 185) := by
  apply frac_mass_le 134 (by norm_num) (by norm_num) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx
  exact frac_red_fields 134 121 x _ (chainNodeOf_toNat x)

/-- **Merkle node** (`M_a = 134·2¹²⁰`): `≤ 1/(134·2¹²⁰) + 2⁻¹⁸⁴`. -/
theorem probEvent_uniform_merkleNodeOf_le (g : Node) :
    Pr[fun x : BitVec 256 => merkleNodeOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (134 * 2 ^ 120) + fr 1 (2 ^ 184) := by
  apply frac_mass_le 134 (by norm_num) (by norm_num) 120 8 rfl (g.toNat % 2 ^ 120) (g.toNat / 2 ^ 120)
  intro x hx; subst hx
  exact frac_red_fields 134 120 x _ (merkleNodeOf_toNat x)

/-- Wave D cross-check (`M_c = 151·2¹²¹`): the generic bound at radix `151` is the Wave D one. -/
theorem frac_mass_le_151_chain (Q : BitVec 256 → Prop) [DecidablePred Q] (a b : Nat)
    (hQ : ∀ x, Q x → x.toNat % 2 ^ 121 = a ∧ x.toNat / 2 ^ 128 % 2 ^ 64 % 151 = b) :
    Pr[Q | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (151 * 2 ^ 121) + fr 1 (2 ^ 185) :=
  frac_mass_le 151 (by norm_num) (by norm_num) 121 7 rfl a b Q hQ

/-- **`H_wots` hit** (`489/2¹³⁶`): `decodeHWots l x = some v` w.p. `≤ 489/2¹³⁶`. -/
theorem probEvent_uniform_decodeHWots_le (l : Nat) (v : WotsDigits) :
    Pr[fun x : BitVec 256 => decodeHWots l x = some v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr WOTS_HIT_K (2 ^ 136) := by
  refine (probEvent_uniform_toNat_le 256
    (fun n => n % 2 ^ 64 = wotsEnc0 l v ∧
      ((n / 2 ^ 64) % 2 ^ 72 < WOTS_HIT_K * htW1 l ∧ (n / 2 ^ 64) % 2 ^ 72 % htW1 l = wotsEnc1 l v)) _ ?_).trans ?_
  · intro x hx
    obtain ⟨_, h0, h1, h2⟩ := (decodeHWots_some_iff l x v).mp hx
    simp only [hWotsW0, hWotsW1, toNat_extract, pow_zero, Nat.div_one] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 64 * 2 ^ 192 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 64) (fun a => a = wotsEnc0 l v)
      (fun m => m % 2 ^ 72 < WOTS_HIT_K * htW1 l ∧ m % 2 ^ 72 % htW1 l = wotsEnc1 l v) (2 ^ 192)
    have h1 := card_filter_eq_le (2 ^ 64) (wotsEnc0 l v)
    have hc2 := card_range_mul_filter (2 ^ 72) (fun y => y < WOTS_HIT_K * htW1 l ∧ y % htW1 l = wotsEnc1 l v)
      (fun _ => True) (2 ^ 120)
    rw [← pow_add, card_true] at hc2
    have hc2' : ((Finset.range (2 ^ 192)).filter
        (fun m => m % 2 ^ 72 < WOTS_HIT_K * htW1 l ∧ m % 2 ^ 72 % htW1 l = wotsEnc1 l v)).card =
        ((Finset.range (2 ^ 72)).filter
          (fun y => y < WOTS_HIT_K * htW1 l ∧ y % htW1 l = wotsEnc1 l v)).card * 2 ^ 120 := by
      simpa only [and_true] using hc2
    have hwin : ((Finset.range (2 ^ 72)).filter
        (fun y => y < WOTS_HIT_K * htW1 l ∧ y % htW1 l = wotsEnc1 l v)).card ≤ WOTS_HIT_K := by
      by_cases hb : wotsEnc1 l v < htW1 l
      · exact (HitMult.card_mod_window hb (wots_cap1 l)).le
      · have : (Finset.range (2 ^ 72)).filter
            (fun y => y < WOTS_HIT_K * htW1 l ∧ y % htW1 l = wotsEnc1 l v) = ∅ := by
          apply Finset.filter_false_of_mem
          intro y _ ⟨_, hy⟩
          exact hb (hy ▸ Nat.mod_lt _ (htW1_pos l))
        rw [this]; exact Nat.zero_le _
    have hcard : ((Finset.range (2 ^ 256)).filter
        (fun n => n % 2 ^ 64 = wotsEnc0 l v ∧
          ((n / 2 ^ 64) % 2 ^ 72 < WOTS_HIT_K * htW1 l ∧ (n / 2 ^ 64) % 2 ^ 72 % htW1 l = wotsEnc1 l v))).card ≤
        1 * (WOTS_HIT_K * 2 ^ 120) := by
      rw [h256, hc, hc2']
      exact Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ hwin)
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right (2 ^ 256) hcard)).trans ?_
    apply fr_le_fr (by positivity) (by positivity)
    have : (2 : Nat) ^ 256 = 2 ^ 120 * 2 ^ 136 := by rw [← pow_add]
    rw [this]; ring_nf; exact le_rfl

/-- **`H_wots` hit with the carry** (`489/2¹³⁶` for every codeword and target): `decodeHWotsT l t x = some v` w.p. `≤ 489/2¹³⁶`. -/
theorem probEvent_uniform_decodeHWotsT_le (l t : Nat) (v : WotsDigits) :
    Pr[fun x : BitVec 256 => decodeHWotsT l t x = some v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr WOTS_HIT_K (2 ^ 136) := by
  refine (probEvent_uniform_toNat_le 256
    (fun n => n % 2 ^ 64 = (wotsEnc0 l v % htC0 l + htC0 l * t) ∧
      ((n / 2 ^ 64) % 2 ^ 72 < WOTS_HIT_K * htW1 l ∧ (n / 2 ^ 64) % 2 ^ 72 % htW1 l = wotsEnc1 l v)) _ ?_).trans ?_
  · intro x hx
    obtain ⟨_, h0, h1, h2⟩ := (decodeHWotsT_some_iff l t x v).mp hx
    simp only [hWotsW0, hWotsW1, toNat_extract, pow_zero, Nat.div_one] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 64 * 2 ^ 192 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 64) (fun a => a = (wotsEnc0 l v % htC0 l + htC0 l * t))
      (fun m => m % 2 ^ 72 < WOTS_HIT_K * htW1 l ∧ m % 2 ^ 72 % htW1 l = wotsEnc1 l v) (2 ^ 192)
    have h1 := card_filter_eq_le (2 ^ 64) ((wotsEnc0 l v % htC0 l + htC0 l * t))
    have hc2 := card_range_mul_filter (2 ^ 72) (fun y => y < WOTS_HIT_K * htW1 l ∧ y % htW1 l = wotsEnc1 l v)
      (fun _ => True) (2 ^ 120)
    rw [← pow_add, card_true] at hc2
    have hc2' : ((Finset.range (2 ^ 192)).filter
        (fun m => m % 2 ^ 72 < WOTS_HIT_K * htW1 l ∧ m % 2 ^ 72 % htW1 l = wotsEnc1 l v)).card =
        ((Finset.range (2 ^ 72)).filter
          (fun y => y < WOTS_HIT_K * htW1 l ∧ y % htW1 l = wotsEnc1 l v)).card * 2 ^ 120 := by
      simpa only [and_true] using hc2
    have hwin : ((Finset.range (2 ^ 72)).filter
        (fun y => y < WOTS_HIT_K * htW1 l ∧ y % htW1 l = wotsEnc1 l v)).card ≤ WOTS_HIT_K := by
      by_cases hb : wotsEnc1 l v < htW1 l
      · exact (HitMult.card_mod_window hb (wots_cap1 l)).le
      · have : (Finset.range (2 ^ 72)).filter
            (fun y => y < WOTS_HIT_K * htW1 l ∧ y % htW1 l = wotsEnc1 l v) = ∅ := by
          apply Finset.filter_false_of_mem
          intro y _ ⟨_, hy⟩
          exact hb (hy ▸ Nat.mod_lt _ (htW1_pos l))
        rw [this]; exact Nat.zero_le _
    have hcard : ((Finset.range (2 ^ 256)).filter
        (fun n => n % 2 ^ 64 = (wotsEnc0 l v % htC0 l + htC0 l * t) ∧
          ((n / 2 ^ 64) % 2 ^ 72 < WOTS_HIT_K * htW1 l ∧ (n / 2 ^ 64) % 2 ^ 72 % htW1 l = wotsEnc1 l v))).card ≤
        1 * (WOTS_HIT_K * 2 ^ 120) := by
      rw [h256, hc, hc2']
      exact Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ hwin)
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right (2 ^ 256) hcard)).trans ?_
    apply fr_le_fr (by positivity) (by positivity)
    have : (2 : Nat) ^ 256 = 2 ^ 120 * 2 ^ 136 := by rw [← pow_add]
    rw [this]; ring_nf; exact le_rfl

/-! ### The 2,899 B per-tag table at `c − 2⁻¹⁸²` -/

/-- `c = 2/M_c + 2⁻¹⁷⁹ = (2⁵⁸ + 67)/(67·2¹⁷⁹)`. -/
def cNum : ℕ := 2 ^ 58 + 67
def cDen : ℕ := 67 * 2 ^ 179

/-- `c = 2/(134·2¹²¹) + 2⁻¹⁷⁹` exactly (`CONTRACT_2899.md` §1). -/
theorem c_eq : (cNum : ℝ) / cDen = 2 / (134 * 2 ^ 121) + 1 / 2 ^ 179 := by
  unfold cNum cDen; push_cast; norm_num

/-- `c/u = 288230376151711811/75435293758455808` (`clauses.json` `c_exact`, `u = 2⁻¹²⁹`). -/
theorem c_over_u_eq :
    (cNum : ℝ) / cDen = (288230376151711811 / 75435293758455808) * (1 / 2 ^ 129) := by
  unfold cNum cDen; push_cast; norm_num

/-- The 2,899 B widths: `M_c = 134·2¹²¹`, `M_a = 134·2¹²⁰`, true-width step 1 `M_1 = 141·2¹²¹`, 128-bit
    seeds / PK / PRF halves, 256-bit `H_wots` child roots, hit `489/2¹³⁶`. -/
def widths2899 : Widths where
  Mc := 134 * 2 ^ 121
  Ma := 134 * 2 ^ 120
  Ms := 2 ^ 128
  M1 := 141 * 2 ^ 121
  Mpk := 2 ^ 128
  Mroot := 2 ^ 256
  Mprf := 2 ^ 128
  hitNum := 489
  hitDen := 2 ^ 136

theorem widths2899_pos : widths2899.Pos := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [widths2899]

/-- **Tag table** (one kernel `decide`): every non-`H_msg` tag costs `≤ c − 2⁻¹⁸² = (2⁶¹ + 469)/(67·2¹⁸²)`.
    Binding rows: Merkle (`1/M_a + 1/M_a² = 3.8209u`), `H_wots` (`2⁻²⁵⁶ + 489/2¹³⁶ = 3.8203u`), step-1
    (`2⁻¹²⁸ + 1/(141·2¹²¹) = 3.8156u`). -/
theorem table2899 : tableCheck widths2899 (2 ^ 61 + 469) (67 * 2 ^ 182) = true := by
  decide

theorem slack_eq : fr (2 ^ 61 + 469) (67 * 2 ^ 182) + fr 1 (2 ^ 182) = fr cNum cDen := by
  rw [fr_add (by norm_num) (by norm_num)]
  unfold fr cNum cDen
  rw [ENNReal.div_eq_div_iff (by norm_num) (by simp) (by norm_num) (by simp)]
  norm_num

/-- Every non-`H_msg` tag costs `≤ c − 2⁻¹⁸²`. -/
theorem stepCost2899 (t : Tag) : tagCost widths2899 t ≤ fr (2 ^ 61 + 469) (67 * 2 ^ 182) :=
  tagCost_le widths2899_pos (by norm_num) table2899 t

/-- **Per-tag cost with the FRAC bias slack**: `tagCost t + 2⁻¹⁸² ≤ c`. -/
theorem stepCost2899_biased (t : Tag) : tagCost widths2899 t + fr 1 (2 ^ 182) ≤ fr cNum cDen := by
  rw [← slack_eq]
  exact add_le_add (stepCost2899 t) le_rfl

/-- The step-1 row (`2⁻¹²⁸ + 1/(141·2¹²¹)`) of the contract, as an explicit instance. -/
theorem step1_row_le : tagCost widths2899 .chainSeed + fr 1 (2 ^ 182) ≤ fr cNum cDen :=
  stepCost2899_biased .chainSeed

/-- The `H_wots` row (`2⁻²⁵⁶ + 489/2¹³⁶`). -/
theorem hWots_row_le : tagCost widths2899 .hWots + fr 1 (2 ^ 182) ≤ fr cNum cDen :=
  stepCost2899_biased .hWots

/-- Merkle-type node `lo + hi·2¹²⁰`, `hi = w2 % 134`: point mass `1/M_a + 2⁻¹⁸⁴`. -/
theorem merkle_bias_eq :
    (1 / 2 ^ 120 : ℝ) * (1 / 134 + 1 / 2 ^ 64) = 1 / (134 * 2 ^ 120) + 1 / 2 ^ 184 := by norm_num

/-- Chain node `lo + hi·2¹²¹`, `hi = w2 % 134`: point mass `1/M_c + 2⁻¹⁸⁵`. -/
theorem chain_bias_eq :
    (1 / 2 ^ 121 : ℝ) * (1 / 134 + 1 / 2 ^ 64) = 1 / (134 * 2 ^ 121) + 1 / 2 ^ 185 := by norm_num

/-- Step-1 node `lo + hi·2¹²¹`, `hi = w2 % 141`: point mass `1/M_1 + 2⁻¹⁸⁵`. -/
theorem step1_bias_eq :
    (1 / 2 ^ 121 : ℝ) * (1 / 141 + 1 / 2 ^ 64) = 1 / (141 * 2 ^ 121) + 1 / 2 ^ 185 := by norm_num

/-- A pair guess of two biased values (`a, b ≤ 1/4`, bias `ε ≤ 2⁻¹⁸⁴`) gains at most `ε`, so a row
    (at most two reduced values) gains at most `3·2⁻¹⁸⁴ < 2⁻¹⁸²`. -/
theorem pair_bias_le {a b ε : ℝ} (ha1 : a ≤ 1 / 4) (hb1 : b ≤ 1 / 4)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2 ^ 184) : (a + ε) * (b + ε) ≤ a * b + ε := by
  have h4 : ε ≤ 1 / 4 := hε1.trans (by norm_num)
  have h := mul_le_mul_of_nonneg_left (show a + b + ε ≤ 1 by linarith) hε
  nlinarith

theorem row_bias_lt : 3 * (1 / 2 ^ 184 : ℝ) < 1 / 2 ^ 182 := by norm_num

end ShrincsGolfCandidate.Bgs4.Security.WaveD.SiteMass
