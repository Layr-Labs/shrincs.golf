import ShrincsGolfCandidate.S2795.RedBillGen
import ShrincsGolfCandidate.S2795.RedCircuit
import ShrincsGolfCandidate.S2795.WotsProof
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel

/-!
# How likely one uniform answer hits a given value (`RedBillMass.lean`)

A node with radix `A * 2^k` (low `k` bits, and 64 other bits modulo `A`) is hit with probability at most `1 / (A * 2^k) + 1 / 2^(k+64)`
(`frac_mass_le`). Counting lemmas as in `M167_2832/SiteMass.lean`. `decodeHWotsTarget_le`: a given word and carry.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel ShrincsGolfCandidate.Bgs4.Security.WaveD
open scoped ENNReal

/-! ### 1. Counting through `n ↦ (n % A, n / A)` -/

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
  have hcard : Fintype.card (BitVec n) = 2 ^ n := by simp
  simp_rw [probOutput_uniformSample, hcard]
  rw [tsum_fintype]
  have h1 : ∀ x : BitVec n, (if P x.toNat then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      (if P x.toNat then 1 else 0) * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    intro x; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_mul, fr, div_eq_mul_inv]
  congr 1
  rw [← HitMult.map_bvEmb_univ, Finset.filter_map, Finset.card_map, Finset.card_filter]
  push_cast; rfl

theorem probEvent_uniform_toNat_le (n : Nat) (P : Nat → Prop) [DecidablePred P] (Q : BitVec n → Prop)
    [DecidablePred Q] (hQ : ∀ x, Q x → P x.toNat) :
    Pr[Q | ($ᵗ BitVec n : ProbComp (BitVec n))] ≤
      fr ((Finset.range (2 ^ n)).filter P).card (2 ^ n) := by
  rw [← probEvent_uniform_toNat n P]
  exact probEvent_mono fun x _ hx => hQ x hx

theorem card_filter_eq_le (A a : Nat) : ((Finset.range A).filter (fun x => x = a)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy; simp only [Finset.mem_filter] at hx hy; rw [hx.2, hy.2]

theorem card_true (B : Nat) : ((Finset.range B).filter (fun _ : Nat => True)).card = B := by simp

theorem toNat_extract (x : BitVec 256) (s w : Nat) : (x.extractLsb' s w).toNat = x.toNat / 2 ^ s % 2 ^ w := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

theorem card_low_eq_le (k m a : Nat) :
    ((Finset.range (2 ^ (k + m))).filter (fun n => n % 2 ^ k = a ∧ True)).card ≤ 2 ^ m := by
  rw [pow_add, card_range_mul_filter (2 ^ k) (fun x => x = a) (fun _ => True), card_true]
  calc _ ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ (card_filter_eq_le _ _)
    _ = _ := one_mul _

theorem probEvent_uniform_lowBits_le (k m : Nat) (hkm : k + m = 256) (g : Nat) (Q : BitVec 256 → Prop)
    [DecidablePred Q] (hQ : ∀ x, Q x → x.toNat % 2 ^ k = g) :
    Pr[Q | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (2 ^ k) := by
  refine (probEvent_uniform_toNat_le 256 (fun n => n % 2 ^ k = g ∧ True) Q
    (fun x hx => ⟨hQ x hx, trivial⟩)).trans ?_
  have hc := card_low_eq_le k m g; rw [hkm] at hc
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
  intro x hx; subst hx; rw [pkRootOf, toNat_extract]; simp

theorem probEvent_uniform_skSeed_le (g : BitVec 128) :
    Pr[fun x : BitVec 256 => skSeedOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (2 ^ 128) := by
  refine (probEvent_uniform_toNat_le 256 (fun n => True ∧ n / 2 ^ 128 = g.toNat) _ ?_).trans ?_
  · intro x hx; subst hx; refine ⟨trivial, ?_⟩
    rw [skSeedOf, toNat_extract]
    have hlt : x.toNat / 2 ^ 128 < 2 ^ 128 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact x.isLt
    exact (Nat.mod_eq_of_lt hlt).symm
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 128) (fun _ => True) (fun y => y = g.toNat) (2 ^ 128)
    rw [← h256, card_true] at hc
    have hle : ((Finset.range (2 ^ 256)).filter (fun n => True ∧ n / 2 ^ 128 = g.toNat)).card ≤ 2 ^ 128 := by
      rw [hc]; calc _ ≤ 2 ^ 128 * 1 := Nat.mul_le_mul_left _ (card_filter_eq_le _ _)
        _ = 2 ^ 128 := mul_one _
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ hle)).trans ?_
    apply fr_le_fr (by positivity) (by positivity)
    rw [h256, one_mul]

theorem probEvent_uniform_skPrf_le (g : BitVec 128) :
    Pr[fun x : BitVec 256 => skPrfOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (2 ^ 128) := by
  apply probEvent_uniform_lowBits_le 128 128 rfl g.toNat
  intro x hx; subst hx; rw [skPrfOf, toNat_extract]; simp

theorem frac_mass_le (A : Nat) (hA0 : 0 < A) (_hA : A ≤ 2 ^ 64) (k j : Nat) (hkj : k + j = 128)
    (a b : Nat) (Q : BitVec 256 → Prop) [DecidablePred Q]
    (hQ : ∀ x, Q x → x.toNat % 2 ^ k = a ∧ x.toNat / 2 ^ 128 % 2 ^ 64 % A = b) :
    Pr[Q | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (A * 2 ^ k) + fr 1 (2 ^ (k + 64)) := by
  refine (probEvent_uniform_toNat_le 256
    (fun n => (n % 2 ^ 128) % 2 ^ k = a ∧ (n / 2 ^ 128 % 2 ^ 64) % A = b) Q ?_).trans ?_
  · intro x hx; obtain ⟨h1, h2⟩ := hQ x hx
    exact ⟨by rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k ≤ 128))]; exact h1, h2⟩
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 128) (fun a' => a' % 2 ^ k = a)
      (fun m => m % 2 ^ 64 % A = b) (2 ^ 128)
    have hP : ((Finset.range (2 ^ 128)).filter (fun a' => a' % 2 ^ k = a)).card ≤ 2 ^ j := by
      have h := card_low_eq_le k j a; rw [hkj] at h; simpa only [and_true] using h
    have hQc : ((Finset.range (2 ^ 128)).filter (fun m => m % 2 ^ 64 % A = b)).card ≤
        (2 ^ 64 / A + 1) * 2 ^ 64 := by
      have h := card_range_mul_filter (2 ^ 64) (fun y => y % A = b) (fun _ => True) (2 ^ 64)
      rw [← pow_add, card_true] at h
      have h' : ((Finset.range (2 ^ 128)).filter (fun m => m % 2 ^ 64 % A = b)).card =
          ((Finset.range (2 ^ 64)).filter (fun y => y % A = b)).card * 2 ^ 64 := by
        simpa only [and_true] using h
      rw [h']; exact Nat.mul_le_mul_right _ (card_fiber_mod_le (2 ^ 64) A b)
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
        (2 ^ j * 2 ^ k * 2 ^ 64) * (2 ^ k * 2 ^ 64) * (A * (2 ^ 64 / A) + A) := by rw [pow_add]; ring
    have e2 : (1 * 2 ^ (k + 64) + A * 2 ^ k * 1) * (2 ^ j * 2 ^ k * 2 ^ 64 * 2 ^ 64) =
        (2 ^ j * 2 ^ k * 2 ^ 64) * (2 ^ k * 2 ^ 64) * (2 ^ 64 + A) := by rw [pow_add]; ring
    rw [e, e2]; exact Nat.mul_le_mul_left _ (by omega)

theorem frac_red_fields (A k : Nat) (x : BitVec 256) (g : Node)
    (hg : g.toNat = (x.extractLsb' 0 k).toNat + ((x.extractLsb' 128 64).toNat % A) * 2 ^ k) :
    x.toNat % 2 ^ k = g.toNat % 2 ^ k ∧ x.toNat / 2 ^ 128 % 2 ^ 64 % A = g.toNat / 2 ^ k := by
  rw [hg, toNat_extract, toNat_extract]
  have hlo : x.toNat / 2 ^ 0 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  simp only [pow_zero, Nat.div_one] at hlo ⊢
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-! ### Nodes -/

theorem mass_step1 (g : Node) : Pr[fun x : BitVec 256 => step1NodeOf x = g | ($ᵗ BitVec 256)] ≤ fr 1 STEP1_RADIX + fr 1 (2 ^ 185) := by
  apply frac_mass_le HI_1 (by decide) (by decide) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx; exact frac_red_fields HI_1 121 x _ (step1NodeOf_toNat x)
theorem mass_chain (g : Node) : Pr[fun x : BitVec 256 => chainNodeOf x = g | ($ᵗ BitVec 256)] ≤ fr 1 CHAIN_RADIX + fr 1 (2 ^ 185) := by
  apply frac_mass_le HI_A (by decide) (by decide) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx; exact frac_red_fields HI_A 121 x _ (chainNodeOf_toNat x)
theorem mass_merkle (e : Nat) (g : Node) :
    Pr[fun x : BitVec 256 => merkleNodeOf e x = g | ($ᵗ BitVec 256)] ≤ fr 1 (MERKLE_RADIX e) + fr 1 (2 ^ 184) := by
  apply frac_mass_le (mHi e) (mHi_pos e) ((mHi_le e).trans (by decide)) 120 8 rfl (g.toNat % 2 ^ 120) (g.toNat / 2 ^ 120)
  intro x hx; subst hx; exact frac_red_fields (mHi e) 120 x _ (merkleNodeOf_toNat e x)

theorem mass_seed (g : Node) : Pr[fun x : BitVec 128 => seedNode x = g | ($ᵗ BitVec 128)] ≤ fr 1 (2 ^ 128) := by
  rw [Gen.prob_uniform]
  have h1 : Nat.card {u // seedNode u = g} ≤ 1 := by
    have : Subsingleton {u // seedNode u = g} := ⟨fun a b => Subtype.ext (by
      have h := congrArg (BitVec.setWidth 128) (a.2.trans b.2.symm)
      simpa [seedNode] using h)⟩
    exact Finite.card_le_one_iff_subsingleton.2 this
  have h2 : Nat.card (BitVec 128) = 2 ^ 128 := by rw [Nat.card_eq_fintype_card, HitMult.card_bitVec]
  rw [h2]
  exact ENNReal.div_le_div_right (by exact_mod_cast h1) _

/-- A start below the prime. -/
theorem mass_start {p : Nat} [NeZero p] (g : Fin p) : Pr[fun x : Fin p => x = g | ($ᵗ Fin p)] ≤ fr 1 p := by
  rw [Gen.prob_uniform, Nat.card_fin]
  refine ENNReal.div_le_div_right ?_ _
  have : Subsingleton {u // u = g} := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact_mod_cast Finite.card_le_one_iff_subsingleton.2 this

/-! ### Counter hash -/

theorem wots_numbers : ∀ l < 4, 0 < htCarryT l * N_HTX l ∧ K_HIT_144 * (htCarryT l * N_HTX l) ≤ 2 ^ 144 := by decide +kernel

/-- **`H_wots`**: the answer gives the word `ds` and the carry `c`. -/
theorem mass_wots {l : Nat} (hl : l < 4) (c : Nat) (ds : List Nat) :
    Pr[fun x : BitVec 256 => decodeHWotsTarget l c x = some ds | ($ᵗ BitVec 256)] ≤ fr K_HIT_144 (2 ^ 144) := by
  classical
  obtain ⟨hM, hcap⟩ := wots_numbers l hl
  have hN : 0 < N_HTX l := Nat.pos_of_mul_pos_left hM
  have hT : 0 < htCarryT l := Nat.pos_of_mul_pos_right hM
  by_cases hex : ∃ r < N_HTX l, unrankWots l r = ds
  swap
  · have h0 : Pr[fun x : BitVec 256 => decodeHWotsTarget l c x = some ds | ($ᵗ BitVec 256)] = 0 := by
      rw [probEvent_eq_zero_iff]
      intro x _ hx
      simp only [decodeHWotsTarget, decodeHWots] at hx
      split_ifs at hx with h1
      · dsimp only at hx; split_ifs at hx with h2
        exact hex ⟨_, Nat.mod_lt _ hN, Option.some.inj hx⟩
    rw [h0]; exact bot_le
  obtain ⟨r, hr, rfl⟩ := hex
  set M := htCarryT l * N_HTX l with hMd
  refine (probEvent_uniform_toNat_le 256 (fun n => (n % 2 ^ 144 < K_HIT_144 * M ∧ n % 2 ^ 144 % M = r + c * N_HTX l) ∧ True) _ ?_).trans ?_
  · intro x hx
    have hX : hWotsX x = x.toNat % 2 ^ 144 := by unfold hWotsX; rw [toNat_extract]; simp
    simp only [decodeHWotsTarget, decodeHWots] at hx
    split_ifs at hx with h1
    dsimp only at hx; split_ifs at hx with h2
    have h3 := unrankWots_inj hl (Nat.mod_lt _ hN) hr (Option.some.inj hx)
    rw [hX] at h1 h2 h3
    refine ⟨⟨by rwa [hMd, ← Nat.mul_assoc], ?_⟩, trivial⟩
    rw [hMd, Nat.mul_comm (htCarryT l), Nat.mod_mul, h2, h3, Nat.mul_comm (N_HTX l)]
  · have hc := card_range_mul_filter (2 ^ 144) (fun y => y < K_HIT_144 * M ∧ y % M = r + c * N_HTX l) (fun _ => True) (2 ^ 112)
    rw [← pow_add, card_true] at hc
    have hwin : ((Finset.range (2 ^ 144)).filter (fun y => y < K_HIT_144 * M ∧ y % M = r + c * N_HTX l)).card ≤ K_HIT_144 := by
      by_cases hb : r + c * N_HTX l < M
      · exact (HitMult.card_mod_window hb hcap).le
      · rw [Finset.filter_false_of_mem fun y _ (a : y < K_HIT_144 * M ∧ y % M = r + c * N_HTX l) => hb (a.2 ▸ Nat.mod_lt _ hM)]; exact Nat.zero_le _
    have hle := (hc.trans_le (Nat.mul_le_mul_right _ hwin))
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right (2 ^ 256) hle)).trans ?_
    refine fr_le_fr (by positivity) (by positivity) ?_
    rw [show (2 : Nat) ^ 256 = 2 ^ 144 * 2 ^ 112 from (pow_add 2 144 112)]
    exact le_of_eq (by ring)

end ShrincsGolfCandidate.S2795.Red
