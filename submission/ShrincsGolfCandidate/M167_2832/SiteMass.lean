import ShrincsGolfCandidate.M167_2832.MaxFormClosure
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel

/-!
# `M167_2832` Per-Site Reduction Point Masses & Tag Cost Table (`SiteMass.lean`)

Exact point-mass upper bounds for every `M167_2832` reduction of a uniform `x ← $ᵗ BitVec 256`:
- `step1NodeOf x = g` (`M_1 = HI_1 · 2^121`, `w2 % HI_1`): `≤ 1 / M_1 + 2^-185`
- `chainNodeOf x = g` (`M_c = HI_A · 2^121`, `w2 % HI_A`): `≤ 1 / M_c + 2^-185`
- `merkleNodeOf x = g` (`M_a = HI_M · 2^120`, `w2 % HI_M`): `≤ 1 / M_a + 2^-184`; a repeated node pays half of
  this per call (`merkleRep_charge_le`)
- `pkRootOf x = g` (`2^128`): `≤ 2^-128`
- `x = g`: `≤ 2^-256`
- `decodeHWotsTarget l c x = some v` (`K_HIT_144` in 144 bits): `≤ K_HIT_144 / 2^144`

And exact `WaveDKernel.tableCheck` witness at `cMax = (2^59 + HI_A) / (HI_A · 2^179) = 1 / (HI_A · 2^120) + 2^-179`:
every non-`H_msg` tag satisfies `tagCost widthsM167 t + 2^-182 ≤ cMax` (absorbing all `3 · 2^-184 < 2^-182` FRAC biases).
-/

namespace ShrincsGolfCandidate.M167_2832.SiteMass

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.MaxFormClosure
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.Bgs4.Security.WaveD
open scoped ENNReal

set_option maxHeartbeats 800000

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

/-! ### 2. Exact Point Masses for Every `M167_2832` Reduction -/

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

/-- **Step-1 slot** (`M_1 = HI_1 · 2^121`): `≤ 1 / M_1 + 2^-185`. -/
theorem probEvent_uniform_step1NodeOf_le (g : Node) :
    Pr[fun x : BitVec 256 => step1NodeOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (HI_1 * 2 ^ 121) + fr 1 (2 ^ 185) := by
  apply frac_mass_le HI_1 (by decide) (by decide) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx; exact frac_red_fields HI_1 121 x _ (step1NodeOf_toNat x)

/-- **Chain node** (`M_c = HI_A · 2^121`): `≤ 1 / M_c + 2^-185`. -/
theorem probEvent_uniform_chainNodeOf_le (g : Node) :
    Pr[fun x : BitVec 256 => chainNodeOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (HI_A * 2 ^ 121) + fr 1 (2 ^ 185) := by
  apply frac_mass_le HI_A (by decide) (by decide) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx; exact frac_red_fields HI_A 121 x _ (chainNodeOf_toNat x)

/-- **Merkle node with `e` extra calls** (radix `mHi e · 2^120`): `≤ 1 / (mHi e · 2^120) + 2^-184`. -/
theorem probEvent_uniform_merkleNodeOf_le (e : Nat) (g : Node) :
    Pr[fun x : BitVec 256 => merkleNodeOf e x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (mHi e * 2 ^ 120) + fr 1 (2 ^ 184) := by
  apply frac_mass_le (mHi e) (mHi_pos e) ((mHi_le e).trans (by decide)) 120 8 rfl (g.toNat % 2 ^ 120) (g.toNat / 2 ^ 120)
  intro x hx; subst hx; exact frac_red_fields (mHi e) 120 x _ (merkleNodeOf_toNat e x)

/-- **`H_wots` hit** (`K_HIT_144 / 2^144`, `C = 1` Unranked Carry):
    `decodeHWotsTarget l c x = some v` w.p. `≤ K_HIT_144 / 2^144`. -/
theorem probEvent_uniform_decodeHWotsTarget_le (l c : Nat) (v : WotsDigits) :
    Pr[fun x : BitVec 256 => decodeHWotsTarget l c x = some v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr K_HIT_144 (2 ^ 144) := by
  let M : Nat := htCarryT l * N_HTX l
  let r : Nat := rankWots l v + c * N_HTX l
  have hM_pos : 0 < M := Nat.mul_pos (htCarryT_pos l) (nHtx_pos l)
  have hcap : K_HIT_144 * M ≤ 2 ^ 144 := by
    have h := wots_x144_cap l
    dsimp only [M]; rw [← Nat.mul_assoc]; omega
  refine (probEvent_uniform_toNat_le 256
    (fun n => n % 2 ^ 144 < K_HIT_144 * M ∧ n % 2 ^ 144 % M = r) _ ?_).trans ?_
  · intro x hx
    obtain ⟨_, _, hlt, hmod, hcy⟩ :=
      (decodeHWotsCarry_some_iff l x v c).mp ((decodeHWotsTarget_some_iff l c x v).mp hx)
    have hx144 : hWotsX144 x = x.toNat % 2 ^ 144 := by
      unfold hWotsX144; rw [toNat_extract]; simp
    rw [hx144] at hlt hmod hcy
    refine ⟨by simpa [M, Nat.mul_assoc] using hlt, ?_⟩
    set y := x.toNat % 2 ^ 144
    have hdiv_mod : y = M * ((y / N_HTX l) / htCarryT l) +
        (y % N_HTX l + ((y / N_HTX l) % htCarryT l) * N_HTX l) := by
      have h1' := (Nat.div_add_mod y (N_HTX l)).symm
      have h2' := (Nat.div_add_mod (y / N_HTX l) (htCarryT l)).symm
      dsimp only [M]
      calc y = N_HTX l * (y / N_HTX l) + y % N_HTX l := h1'
        _ = N_HTX l * (htCarryT l * ((y / N_HTX l) / htCarryT l) + (y / N_HTX l) % htCarryT l) +
              y % N_HTX l := by rw [← h2']
        _ = htCarryT l * N_HTX l * ((y / N_HTX l) / htCarryT l) +
              (y % N_HTX l + ((y / N_HTX l) % htCarryT l) * N_HTX l) := by ring
    have hltM : y % N_HTX l + ((y / N_HTX l) % htCarryT l) * N_HTX l < M := by
      have ha : y % N_HTX l < N_HTX l := Nat.mod_lt _ (nHtx_pos l)
      have hb : (y / N_HTX l) % htCarryT l < htCarryT l := Nat.mod_lt _ (htCarryT_pos l)
      have hm : N_HTX l + ((y / N_HTX l) % htCarryT l) * N_HTX l ≤ M := by
        dsimp only [M]
        calc N_HTX l + ((y / N_HTX l) % htCarryT l) * N_HTX l
            = (((y / N_HTX l) % htCarryT l) + 1) * N_HTX l := by ring
          _ ≤ htCarryT l * N_HTX l := Nat.mul_le_mul_right _ hb
      omega
    conv_lhs => rw [hdiv_mod]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltM, hmod, hcy]
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 144 * 2 ^ 112 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 144) (fun y => y < K_HIT_144 * M ∧ y % M = r)
      (fun _ => True) (2 ^ 112)
    rw [← h256, card_true] at hc
    have hwin : ((Finset.range (2 ^ 144)).filter
        (fun y => y < K_HIT_144 * M ∧ y % M = r)).card ≤ K_HIT_144 := by
      by_cases hb : r < M
      · exact (HitMult.card_mod_window hb hcap).le
      · have : (Finset.range (2 ^ 144)).filter
            (fun y => y < K_HIT_144 * M ∧ y % M = r) = ∅ := by
          apply Finset.filter_false_of_mem
          intro y _ ⟨_, hy⟩; exact hb (hy ▸ Nat.mod_lt _ hM_pos)
        rw [this]; exact Nat.zero_le _
    have hcard : ((Finset.range (2 ^ 256)).filter
        (fun n => n % 2 ^ 144 < K_HIT_144 * M ∧ n % 2 ^ 144 % M = r)).card ≤
        K_HIT_144 * 2 ^ 112 := by
      have heq : ((Finset.range (2 ^ 256)).filter
          (fun n => n % 2 ^ 144 < K_HIT_144 * M ∧ n % 2 ^ 144 % M = r)).card =
          ((Finset.range (2 ^ 144)).filter
            (fun y => y < K_HIT_144 * M ∧ y % M = r)).card * 2 ^ 112 := by
        simpa only [and_true] using hc
      rw [heq]; exact Nat.mul_le_mul_right _ hwin
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right (2 ^ 256) hcard)).trans ?_
    apply fr_le_fr (by positivity) (by positivity)
    rw [h256]; ring_nf; exact le_rfl

/-! ### 3. `M167_2832` `WaveDKernel` Per-Tag Table (`tagCost + 2^-182 ≤ cMax`) -/

/-- `Ma` bounds the cost of one call at a Merkle site: single nodes have radix `HI_A · 2^120`, and a node with
    `e` extra calls needs `e + 1` calls per guess (`merkleRep_charge_le`). -/
def widthsM167 : Widths where
  Mc := HI_A * 2 ^ 121
  Ma := HI_A * 2 ^ 120
  Ms := 2 ^ 128
  M1 := HI_1 * 2 ^ 121
  Mpk := 2 ^ 128
  Mroot := 2 ^ 256
  Mprf := 2 ^ 128
  hitNum := K_HIT_144
  hitDen := 2 ^ 144

theorem widthsM167_pos : widthsM167.Pos := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [widthsM167, K_HIT_144, HI_A, HI_1]

/-- Exact `cMax` equality between `WaveDKernel.fr` and `MaxFormClosure.cMax`. -/
theorem fr_cMax_eq : fr cNumM167 cDenM167 = cMax := by
  unfold fr cMax cMaxR
  rw [ENNReal.ofReal_div_of_pos (by unfold cDenM167; positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- One kernel `decide`: every non-`H_msg` tag costs `≤ cMax - 2^-182 = (2^62 + 7 * HI_A) / (HI_A * 2^182)`. -/
theorem tableM167 : tableCheck widthsM167 (2 ^ 62 + 7 * HI_A) (HI_A * 2 ^ 182) = true := by decide

theorem slack_eq_m167 : fr (2 ^ 62 + 7 * HI_A) (HI_A * 2 ^ 182) + fr 1 (2 ^ 182) = cMax := by
  rw [← fr_cMax_eq, fr_add (by norm_num [HI_A]) (by norm_num)]
  unfold fr cNumM167 cDenM167
  rw [ENNReal.div_eq_div_iff (by norm_num [HI_A]) (ENNReal.natCast_ne_top _) (by norm_num [HI_A])
    (ENNReal.natCast_ne_top _)]
  norm_num [HI_A]

/-- Every non-`H_msg` tag satisfies `tagCost widthsM167 t + 2^-182 ≤ cMax`. -/
theorem stepCostM167_biased (t : Tag) : tagCost widthsM167 t + fr 1 (2 ^ 182) ≤ cMax := by
  rw [← slack_eq_m167]
  exact add_le_add (tagCost_le widthsM167_pos (by norm_num) tableM167 t) le_rfl

/-- The charge of every Merkle class, as one exact check over the repeat counts `e ≤ REP_MAX`. -/
private theorem merkleRep_nat : ∀ e ≤ REP_MAX,
    ((2 ^ 184 + mHi e * 2 ^ 120) * 2 ^ 184 + mHi e * 2 ^ 120 * 2 ^ 184 * (e + 1)) * cDenM167 ≤
      cNumM167 * (mHi e * 2 ^ 120 * 2 ^ 184 * (e + 1) * 2 ^ 184) := by
  decide +kernel

/-- Charge per call at a Merkle node with `e` extra calls: its share of the biased point mass, plus the `2^-184` of
    `RepeatCore` (`Params.charge`), stays below `cMax`. -/
theorem merkleRep_charge_le {e : Nat} (he : e ≤ REP_MAX) :
    (fr 1 (mHi e * 2 ^ 120) + fr 1 (2 ^ 184)) / ((e + 1 : Nat) : ℝ≥0∞) + fr 1 (2 ^ 184) ≤ cMax := by
  have hm : mHi e ≠ 0 := (mHi_pos e).ne'
  have hM : mHi e * 2 ^ 120 ≠ 0 := by positivity
  have hdiv : ∀ {a b : Nat}, b ≠ 0 → fr a b / ((e + 1 : Nat) : ℝ≥0∞) = fr a (b * (e + 1)) := by
    intro a b hb
    unfold fr
    rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← ENNReal.mul_inv (Or.inl (by exact_mod_cast hb)) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [fr_add hM (by positivity), hdiv (by positivity), fr_add (by positivity) (by positivity), ← fr_cMax_eq]
  apply fr_le_fr (by positivity) (by norm_num [cDenM167])
  simpa only [Nat.one_mul, Nat.mul_one] using merkleRep_nat e he

private theorem fr_mul {a b c d : Nat} (hb : b ≠ 0) (_hd : d ≠ 0) :
    fr a b * fr c d = fr (a * c) (b * d) := by
  unfold fr
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
  ring

/-- Pair-bias absorption in `ℝ≥0∞`: `(fr 1 M + fr 1 (2^184)) * (fr 1 M + fr 1 (2^184)) ≤ fr 1 (M * M) + fr 1 (2^184)`
    whenever `4 ≤ M`. -/
theorem pair_bias_ennreal {M : Nat} (hM : 4 ≤ M) :
    (fr 1 M + fr 1 (2 ^ 184)) * (fr 1 M + fr 1 (2 ^ 184)) ≤ fr 1 (M * M) + fr 1 (2 ^ 184) := by
  have hM0 : M ≠ 0 := by omega
  have hMM0 : M * M ≠ 0 := mul_ne_zero hM0 hM0
  have h20 : (2 : Nat) ^ 184 ≠ 0 := by positivity
  rw [fr_add hM0 h20, fr_mul (mul_ne_zero hM0 h20) (mul_ne_zero hM0 h20), fr_add hMM0 h20]
  apply fr_le_fr (by positivity) (by positivity)
  have h1 : (1 * 2 ^ 184 + M * 1) * (1 * 2 ^ 184 + M * 1) * (M * M * 2 ^ 184) =
      (2 ^ 184 * 2 ^ 184 * 2 ^ 184) * (M * M) +
      2 ^ 184 * (2 * 2 ^ 184 * (M * M * M) + M * M * M * M) := by ring
  have h2 : (1 * 2 ^ 184 + M * M * 1) * (M * 2 ^ 184 * (M * 2 ^ 184)) =
      (2 ^ 184 * 2 ^ 184 * 2 ^ 184) * (M * M) +
      2 ^ 184 * (2 ^ 184 * (M * M * M * M)) := by ring
  rw [h1, h2]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have h4 : 4 * (M * M * M) ≤ M * M * M * M := by
    have := Nat.mul_le_mul_right (M * M * M) hM
    simpa [Nat.mul_assoc] using this
  have hhalf : 2 * 2 ^ 184 = 4 * (2 ^ 184 / 2) := by decide
  have hstep1 : 2 * 2 ^ 184 * (M * M * M) ≤ (2 ^ 184 / 2) * (M * M * M * M) := by
    calc 2 * 2 ^ 184 * (M * M * M) = (2 ^ 184 / 2) * (4 * (M * M * M)) := by rw [hhalf]; ring
      _ ≤ (2 ^ 184 / 2) * (M * M * M * M) := Nat.mul_le_mul_left _ h4
  have hstep2 : (2 ^ 184 / 2 + 1) ≤ 2 ^ 184 := by decide
  calc 2 * 2 ^ 184 * (M * M * M) + M * M * M * M
      ≤ (2 ^ 184 / 2) * (M * M * M * M) + M * M * M * M := Nat.add_le_add_right hstep1 _
    _ = (2 ^ 184 / 2 + 1) * (M * M * M * M) := by ring
    _ ≤ 2 ^ 184 * (M * M * M * M) := Nat.mul_le_mul_right _ hstep2

theorem three_bias_le : fr 1 (2 ^ 184) + fr 1 (2 ^ 184) + fr 1 (2 ^ 184) ≤ fr 1 (2 ^ 182) := by
  rw [fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity)]
  apply fr_le_fr (by positivity) (by positivity)
  decide

end ShrincsGolfCandidate.M167_2832.SiteMass
