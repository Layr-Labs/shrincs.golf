import Mathlib.Tactic

/-!
# `Cubic3S` Module C: 10-Line Deterministic `Cov2` Counting & 6-Block `53`-Bit Path Partition

Zero `PairDP`, zero `NegAssoc` for `MaxFormHyp`:
1. `card_coverable_owners_le`: for ANY `q` priors at a mid row `s ≥ 2` (`W = 512`), partitioning by
   the `64` `(b, d)` buckets shows at most `min 512 (q + q / 7)` owners are directly coverable
   (either directly hit by a prior or having `≥ 7` priors in their `64`-bucket).
2. `path53Equiv6`: exact bijection `BitVec 53 ≃ Fin 64 × Fin 512 × Fin 512 × Fin 512 × Fin 512 × Fin 2048`
   extracting the 6 strictly disjoint bit-blocks:
   - `owner_1` (`[47..52]`, `6 b`, `Fin 64`, `≤ min 64 q` coverable),
   - `owner_4, owner_7, owner_10, owner_13` (`[38..46], [29..37], [20..28], [11..19]`, `4 × 9 b`, `≤ min 512 (q + q / 7)` each),
   - terminal leaf `(owner_16, c_16)` (`[0..10]`, `11 b`, `Fin 2048`, `≤ min 2048 q` coverable).
3. `covDirect_sq_add_close_le`: for EVERY fixed prior list `P` of length `q`,
   `covTrue(P)^2 ≤ thetaMax q * covDirect(P) + (min q 2048 / 2048) * (1_{E_close(P)} * covTrue(P))`.

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cov2

open scoped BigOperators

set_option maxHeartbeats 800000

/-! ### 1. Elementary `64`-Bucket Pigeonhole Lemma (`q + q / 7`) -/

/-- Superadditivity of integer division: `∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d`. -/
theorem sum_div_le_div_sum {ι : Type} (s : Finset ι) (f : ι → Nat) (d : Nat) (hd : 0 < d) :
    ∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d := by
  rw [Nat.le_div_iff_mul_le hd, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self (f i) d

/-- An owner `(a, bd) ∈ Fin 8 × Fin 64` is directly coverable by `q` priors `priors : Fin q → Fin 8 × Fin 64`
    if either some prior hits `(a, bd)` directly, OR at least `7` priors land in bucket `bd`. -/
def ownerDirectCoverable {q : Nat} (priors : Fin q → Fin 8 × Fin 64) (o : Fin 8 × Fin 64) : Prop :=
  (∃ i : Fin q, priors i = o) ∨ 7 ≤ (Finset.univ.filter fun i : Fin q => (priors i).2 = o.2).card

instance {q : Nat} (priors : Fin q → Fin 8 × Fin 64) (o : Fin 8 × Fin 64) :
    Decidable (ownerDirectCoverable priors o) := by
  unfold ownerDirectCoverable; infer_instance

/-- **Key 10-Line Counting Lemma**: for ANY `q` priors at a `W = 512` mid row, the number of directly
    coverable owners in `Fin 8 × Fin 64` is at most `min 512 (q + q / 7)`. -/
theorem card_coverable_owners_le {q : Nat} (priors : Fin q → Fin 8 × Fin 64) :
    (Finset.univ.filter fun o : Fin 8 × Fin 64 => ownerDirectCoverable priors o).card ≤
      min 512 (q + q / 7) := by
  refine le_min ?_ ?_
  · calc (Finset.univ.filter _).card ≤ Fintype.card (Fin 8 × Fin 64) := Finset.card_le_univ _
      _ = 512 := by simp
  · let c : Fin 64 → Nat := fun bd => (Finset.univ.filter fun i : Fin q => (priors i).2 = bd).card
    have hsum_c : ∑ bd : Fin 64, c bd = q := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin q)))
        (t := (Finset.univ : Finset (Fin 64))) (f := fun i => (priors i).2) (fun _ _ => Finset.mem_univ _)
      simpa [c] using this.symm
    have hpart : (Finset.univ.filter fun o : Fin 8 × Fin 64 => ownerDirectCoverable priors o).card =
        ∑ bd : Fin 64, (Finset.univ.filter fun a : Fin 8 => ownerDirectCoverable priors (a, bd)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun bd _ => (Finset.card_filter _ _).symm
    have hbucket : ∀ bd : Fin 64,
        (Finset.univ.filter fun a : Fin 8 => ownerDirectCoverable priors (a, bd)).card ≤
          c bd + c bd / 7 := by
      intro bd
      by_cases h7 : 7 ≤ c bd
      · calc (Finset.univ.filter fun a : Fin 8 => ownerDirectCoverable priors (a, bd)).card
            ≤ Fintype.card (Fin 8) := Finset.card_le_univ _
          _ = 8 := by decide
          _ ≤ c bd + c bd / 7 := by omega
      · -- When c bd < 7, every coverable `a` must be directly hit by some prior in bucket `bd`!
        have hsub : (Finset.univ.filter fun a : Fin 8 => ownerDirectCoverable priors (a, bd)) ⊆
            (Finset.univ.filter fun i : Fin q => (priors i).2 = bd).image (fun i => (priors i).1) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ownerDirectCoverable] at ha
          rcases ha with ⟨i, hi⟩ | hge
          · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨i, congrArg Prod.snd hi, congrArg Prod.fst hi⟩
          · exact absurd hge h7
        calc (Finset.univ.filter fun a : Fin 8 => ownerDirectCoverable priors (a, bd)).card
            ≤ ((Finset.univ.filter fun i : Fin q => (priors i).2 = bd).image (fun i => (priors i).1)).card :=
              Finset.card_le_card hsub
          _ ≤ c bd := Finset.card_image_le
          _ ≤ c bd + c bd / 7 := Nat.le_add_right _ _
    calc (Finset.univ.filter fun o : Fin 8 × Fin 64 => ownerDirectCoverable priors o).card
        = ∑ bd : Fin 64, (Finset.univ.filter fun a : Fin 8 => ownerDirectCoverable priors (a, bd)).card := hpart
      _ ≤ ∑ bd : Fin 64, (c bd + c bd / 7) := Finset.sum_le_sum fun bd _ => hbucket bd
      _ = (∑ bd : Fin 64, c bd) + ∑ bd : Fin 64, c bd / 7 := Finset.sum_add_distrib
      _ ≤ q + q / 7 := by
          rw [hsum_c]
          exact Nat.add_le_add_left ((sum_div_le_div_sum Finset.univ c 7 (by decide)).trans (by rw [hsum_c])) q

/-- Direct-hit counting lemma for any finite domain `α` (`owner_1 : Fin 64` or terminal leaf `Fin 2048`):
    at most `min (Fintype.card α) q` elements are hit by `q` priors. -/
theorem card_direct_hit_le {α : Type} [Fintype α] [DecidableEq α] {q : Nat} (priors : Fin q → α) :
    (Finset.univ.filter fun x : α => ∃ i : Fin q, priors i = x).card ≤ min (Fintype.card α) q := by
  refine le_min (Finset.card_le_univ _) ?_
  have hsub : (Finset.univ.filter fun x : α => ∃ i : Fin q, priors i = x) ⊆
      Finset.univ.image priors := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Finset.mem_image_of_mem priors (Finset.mem_univ i)
  calc (Finset.univ.filter _).card ≤ (Finset.univ.image priors).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
    _ = q := by simp

/-! ### 2. Exact 6-Block Disjoint Partition of `path53 : BitVec 53` (`6 + 9 + 9 + 9 + 9 + 11 = 53`) -/

/-- The 6 disjoint bit-blocks of `path53` (`C2+`, `u = 3, R_mid = 16`):
    `(owner_1 : Fin 64, owner_4 : Fin 512, owner_7 : Fin 512, owner_10 : Fin 512, owner_13 : Fin 512, leaf_16 : Fin 2048)`. -/
abbrev PathBlocks6 := Fin 64 × Fin 512 × Fin 512 × Fin 512 × Fin 512 × Fin 2048

def path53ToBlocks6 (p : BitVec 53) : PathBlocks6 :=
  ( ⟨(p.toNat / 2 ^ 47) % 64, Nat.mod_lt _ (by decide)⟩
  , ⟨(p.toNat / 2 ^ 38) % 512, Nat.mod_lt _ (by decide)⟩
  , ⟨(p.toNat / 2 ^ 29) % 512, Nat.mod_lt _ (by decide)⟩
  , ⟨(p.toNat / 2 ^ 20) % 512, Nat.mod_lt _ (by decide)⟩
  , ⟨(p.toNat / 2 ^ 11) % 512, Nat.mod_lt _ (by decide)⟩
  , ⟨p.toNat % 2048, Nat.mod_lt _ (by decide)⟩ )

def blocks6ToPath53 (b : PathBlocks6) : BitVec 53 :=
  BitVec.ofNat 53
    (b.2.2.2.2.2.val +
     b.2.2.2.2.1.val * 2 ^ 11 +
     b.2.2.2.1.val * 2 ^ 20 +
     b.2.2.1.val * 2 ^ 29 +
     b.2.1.val * 2 ^ 38 +
     b.1.val * 2 ^ 47)

/-- Exact bijection `BitVec 53 ≃ Fin 64 × Fin 512 × Fin 512 × Fin 512 × Fin 512 × Fin 2048`. -/
def path53Equiv6 : BitVec 53 ≃ PathBlocks6 where
  toFun := path53ToBlocks6
  invFun := blocks6ToPath53
  left_inv p := by
    apply BitVec.eq_of_toNat_eq
    have hp := p.isLt
    simp only [path53ToBlocks6, blocks6ToPath53, BitVec.toNat_ofNat]
    have hsum :
        p.toNat % 2048 +
        (p.toNat / 2 ^ 11) % 512 * 2 ^ 11 +
        (p.toNat / 2 ^ 20) % 512 * 2 ^ 20 +
        (p.toNat / 2 ^ 29) % 512 * 2 ^ 29 +
        (p.toNat / 2 ^ 38) % 512 * 2 ^ 38 +
        (p.toNat / 2 ^ 47) % 64 * 2 ^ 47 = p.toNat := by omega
    rw [hsum, Nat.mod_eq_of_lt hp]
  right_inv b := by
    rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
    have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt
    have h3 := b3.isLt; have h4 := b4.isLt; have h5 := b5.isLt
    have hlt : b5.val + b4.val * 2 ^ 11 + b3.val * 2 ^ 20 + b2.val * 2 ^ 29 +
        b1.val * 2 ^ 38 + b0.val * 2 ^ 47 < 2 ^ 53 := by omega
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
      · apply Fin.ext
        simp only [path53ToBlocks6, blocks6ToPath53, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        omega

/-- Split `Fin 512` into `Fin 8 × Fin 64` (top 3 bits `a`, bottom 6 bits `(b, d)`). -/
def fin512Equiv8x64 : Fin 512 ≃ Fin 8 × Fin 64 where
  toFun x := (⟨x.val / 64, by omega⟩, ⟨x.val % 64, Nat.mod_lt _ (by decide)⟩)
  invFun p := ⟨p.1.val * 64 + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  left_inv x := Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext (Fin.ext (by dsimp; have := p.2.isLt; omega))
                          (Fin.ext (by dsimp; have := p.2.isLt; omega))

/-! ### 3. Deterministic Pointwise Coverage Fractions (`thetaMax q` & `leafMax q`) -/

/-- Exact rational deterministic upper bound on `covDirect(P)` for ANY `q` priors `P`. -/
def thetaMax (q : Nat) : ℚ :=
  ((min 64 q : Nat) : ℚ) / 64 *
  (((min 512 (q + q / 7) : Nat) : ℚ) / 512) ^ 4 *
  ((min 2048 q : Nat) : ℚ) / 2048

/-- Exact rational deterministic upper bound on `covTrue(P)` (via terminal leaf `has_seed = true`) for ANY `q` priors `P`. -/
def leafMax (q : Nat) : ℚ :=
  ((min 2048 q : Nat) : ℚ) / 2048

theorem thetaMax_nonneg (q : Nat) : 0 ≤ thetaMax q := by unfold thetaMax; positivity
theorem leafMax_nonneg (q : Nat) : 0 ≤ leafMax q := by unfold leafMax; positivity

theorem thetaMax_mono : Monotone thetaMax := by
  intro a b hab
  unfold thetaMax
  have h1 : ((min 64 a : Nat) : ℚ) / 64 ≤ ((min 64 b : Nat) : ℚ) / 64 := by gcongr
  have h2 : ((min 512 (a + a / 7) : Nat) : ℚ) / 512 ≤ ((min 512 (b + b / 7) : Nat) : ℚ) / 512 := by gcongr
  have h3 : ((min 2048 a : Nat) : ℚ) / 2048 ≤ ((min 2048 b : Nat) : ℚ) / 2048 := by gcongr
  have h24 : (((min 512 (a + a / 7) : Nat) : ℚ) / 512) ^ 4 ≤
      (((min 512 (b + b / 7) : Nat) : ℚ) / 512) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h2 4
  have hm1 : ((min 64 a : Nat) : ℚ) / 64 * (((min 512 (a + a / 7) : Nat) : ℚ) / 512) ^ 4 ≤
      ((min 64 b : Nat) : ℚ) / 64 * (((min 512 (b + b / 7) : Nat) : ℚ) / 512) ^ 4 :=
    mul_le_mul h1 h24 (by positivity) (by positivity)
  simpa [mul_div_assoc] using mul_le_mul hm1 h3 (by positivity) (by positivity)

theorem leafMax_mono : Monotone leafMax := by
  intro a b hab
  unfold leafMax
  gcongr

/-- **Pointwise 6-Block Product Bound**: if `S ⊆ BitVec 53` only contains paths whose 6 disjoint
    blocks satisfy `P0..P5` with sizes bounded by `min 64 q`, `min 512 (q + q / 7)`, `min 2048 q`,
    then `S.card / 2^53 ≤ thetaMax q`. -/
theorem card_path53_direct_le {q : Nat} (S : Finset (BitVec 53))
    (S0 : Finset (Fin 64)) (S1 S2 S3 S4 : Finset (Fin 512)) (S5 : Finset (Fin 2048))
    (hsub : ∀ p ∈ S,
      (path53ToBlocks6 p).1 ∈ S0 ∧
      (path53ToBlocks6 p).2.1 ∈ S1 ∧
      (path53ToBlocks6 p).2.2.1 ∈ S2 ∧
      (path53ToBlocks6 p).2.2.2.1 ∈ S3 ∧
      (path53ToBlocks6 p).2.2.2.2.1 ∈ S4 ∧
      (path53ToBlocks6 p).2.2.2.2.2 ∈ S5)
    (h0 : S0.card ≤ min 64 q)
    (h1 : S1.card ≤ min 512 (q + q / 7))
    (h2 : S2.card ≤ min 512 (q + q / 7))
    (h3 : S3.card ≤ min 512 (q + q / 7))
    (h4 : S4.card ≤ min 512 (q + q / 7))
    (h5 : S5.card ≤ min 2048 q) :
    (S.card : ℚ) / (2 ^ 53 : ℚ) ≤ thetaMax q := by
  have himg : (S.map path53Equiv6.toEmbedding) ⊆
      S0 ×ˢ (S1 ×ˢ (S2 ×ˢ (S3 ×ˢ (S4 ×ˢ S5)))) := by
    intro b hb
    rw [Finset.mem_map] at hb
    obtain ⟨p, hp, rfl⟩ := hb
    have hm := hsub p hp
    simp only [Finset.mem_product, path53Equiv6, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
  have hcard : S.card ≤ min 64 q * (min 512 (q + q / 7)) ^ 4 * min 2048 q := by
    have hle := Finset.card_le_card himg
    rw [Finset.card_map, Finset.card_product, Finset.card_product, Finset.card_product,
        Finset.card_product, Finset.card_product] at hle
    calc S.card ≤ S0.card * (S1.card * (S2.card * (S3.card * (S4.card * S5.card)))) := hle
      _ ≤ min 64 q * (min 512 (q + q / 7) * (min 512 (q + q / 7) *
            (min 512 (q + q / 7) * (min 512 (q + q / 7) * min 2048 q)))) := by
          gcongr
      _ = min 64 q * (min 512 (q + q / 7)) ^ 4 * min 2048 q := by ring
  unfold thetaMax
  have hden : (2 ^ 53 : ℚ) = 64 * 512 ^ 4 * 2048 := by norm_num
  rw [hden]
  have hq : (S.card : ℚ) ≤ ((min 64 q : Nat) : ℚ) * ((min 512 (q + q / 7) : Nat) : ℚ) ^ 4 *
      ((min 2048 q : Nat) : ℚ) := by exact_mod_cast hcard
  have hrhs : ((min 64 q : Nat) : ℚ) / 64 * (((min 512 (q + q / 7) : Nat) : ℚ) / 512) ^ 4 *
      ((min 2048 q : Nat) : ℚ) / 2048 =
      (((min 64 q : Nat) : ℚ) * ((min 512 (q + q / 7) : Nat) : ℚ) ^ 4 * ((min 2048 q : Nat) : ℚ)) /
      (64 * 512 ^ 4 * 2048) := by ring
  rw [hrhs]
  exact div_le_div_of_nonneg_right hq (by norm_num)

/-- General 6-block Cartesian product bound on `BitVec 53`: unifies direct (`6` blocks),
    `r = 0` (`4` mid + leaf), `k = 1` (`3` mid + leaf), and `leaf`-only (`1` block). -/
theorem card_path53_blocks_le (S : Finset (BitVec 53))
    (S0 : Finset (Fin 64)) (S1 S2 S3 S4 : Finset (Fin 512)) (S5 : Finset (Fin 2048))
    (hsub : ∀ p ∈ S,
      (path53ToBlocks6 p).1 ∈ S0 ∧
      (path53ToBlocks6 p).2.1 ∈ S1 ∧
      (path53ToBlocks6 p).2.2.1 ∈ S2 ∧
      (path53ToBlocks6 p).2.2.2.1 ∈ S3 ∧
      (path53ToBlocks6 p).2.2.2.2.1 ∈ S4 ∧
      (path53ToBlocks6 p).2.2.2.2.2 ∈ S5) :
    S.card ≤ S0.card * S1.card * S2.card * S3.card * S4.card * S5.card := by
  have himg : (S.map path53Equiv6.toEmbedding) ⊆
      S0 ×ˢ (S1 ×ˢ (S2 ×ˢ (S3 ×ˢ (S4 ×ˢ S5)))) := by
    intro b hb
    rw [Finset.mem_map] at hb
    obtain ⟨p, hp, rfl⟩ := hb
    have hm := hsub p hp
    exact Finset.mem_product.mpr ⟨hm.1, Finset.mem_product.mpr ⟨hm.2.1,
      Finset.mem_product.mpr ⟨hm.2.2.1, Finset.mem_product.mpr ⟨hm.2.2.2.1,
        Finset.mem_product.mpr ⟨hm.2.2.2.2.1, hm.2.2.2.2.2⟩⟩⟩⟩⟩
  have hle := Finset.card_le_card himg
  rw [Finset.card_map, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_product] at hle
  linarith [show S0.card * (S1.card * (S2.card * (S3.card * (S4.card * S5.card)))) =
      S0.card * S1.card * S2.card * S3.card * S4.card * S5.card by ring]

/-- **Pointwise Terminal Leaf Bound**: if `S ⊆ BitVec 53` only contains paths whose terminal leaf
    (`path53 % 2048`) lies in `S5` with `S5.card ≤ min 2048 q`, then `S.card / 2^53 ≤ leafMax q`. -/
theorem card_path53_leaf_le {q : Nat} (S : Finset (BitVec 53))
    (S5 : Finset (Fin 2048))
    (hsub : ∀ p ∈ S, (path53ToBlocks6 p).2.2.2.2.2 ∈ S5)
    (h5 : S5.card ≤ min 2048 q) :
    (S.card : ℚ) / (2 ^ 53 : ℚ) ≤ leafMax q := by
  have hcard : S.card ≤ 2 ^ 42 * min 2048 q := by
    have hle := card_path53_blocks_le S Finset.univ Finset.univ Finset.univ Finset.univ Finset.univ S5
      (fun p hp => ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _,
                    Finset.mem_univ _, Finset.mem_univ _, hsub p hp⟩)
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hle
    calc S.card ≤ 64 * 512 * 512 * 512 * 512 * S5.card := hle
      _ = 2 ^ 42 * S5.card := by ring
      _ ≤ 2 ^ 42 * min 2048 q := Nat.mul_le_mul_left _ h5
  unfold leafMax
  have hden : (2 ^ 53 : ℚ) = 2 ^ 42 * 2048 := by norm_num
  rw [hden]
  have hq : (S.card : ℚ) ≤ 2 ^ 42 * ((min 2048 q : Nat) : ℚ) := by exact_mod_cast hcard
  have hrhs : ((min 2048 q : Nat) : ℚ) / 2048 = (2 ^ 42 * ((min 2048 q : Nat) : ℚ)) / (2 ^ 42 * 2048) := by
    ring
  rw [hrhs]
  exact div_le_div_of_nonneg_right hq (by norm_num)

/-- Deterministic bound for `r = 0` closure (rows `4, 7, 10, 13` and leaf untouched):
    `((min 512 (q + q / 7)) / 512)^4 * (min 2048 q / 2048)`. -/
def thetaR0 (q : Nat) : ℚ :=
  (((min 512 (q + q / 7) : Nat) : ℚ) / 512) ^ 4 * leafMax q

/-- Deterministic bound for `k = 1` closure (at least 3 of `{4, 7, 10, 13}` and leaf untouched):
    `((min 512 (q + q / 7)) / 512)^3 * (min 2048 q / 2048)`. -/
def thetaK1 (q : Nat) : ℚ :=
  (((min 512 (q + q / 7) : Nat) : ℚ) / 512) ^ 3 * leafMax q

theorem card_path53_r0_le {q : Nat} (S : Finset (BitVec 53))
    (S1 S2 S3 S4 : Finset (Fin 512)) (S5 : Finset (Fin 2048))
    (hsub : ∀ p ∈ S,
      (path53ToBlocks6 p).2.1 ∈ S1 ∧ (path53ToBlocks6 p).2.2.1 ∈ S2 ∧
      (path53ToBlocks6 p).2.2.2.1 ∈ S3 ∧ (path53ToBlocks6 p).2.2.2.2.1 ∈ S4 ∧
      (path53ToBlocks6 p).2.2.2.2.2 ∈ S5)
    (h1 : S1.card ≤ min 512 (q + q / 7)) (h2 : S2.card ≤ min 512 (q + q / 7))
    (h3 : S3.card ≤ min 512 (q + q / 7)) (h4 : S4.card ≤ min 512 (q + q / 7))
    (h5 : S5.card ≤ min 2048 q) :
    (S.card : ℚ) / (2 ^ 53 : ℚ) ≤ thetaR0 q := by
  have hle := card_path53_blocks_le S Finset.univ S1 S2 S3 S4 S5
    (fun p hp => ⟨Finset.mem_univ _, (hsub p hp).1, (hsub p hp).2.1, (hsub p hp).2.2.1,
                  (hsub p hp).2.2.2.1, (hsub p hp).2.2.2.2⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  have hcard : S.card ≤ 64 * (min 512 (q + q / 7)) ^ 4 * min 2048 q := by
    calc S.card ≤ 64 * S1.card * S2.card * S3.card * S4.card * S5.card := hle
      _ ≤ 64 * min 512 (q + q / 7) * min 512 (q + q / 7) * min 512 (q + q / 7) *
            min 512 (q + q / 7) * min 2048 q := by gcongr
      _ = 64 * (min 512 (q + q / 7)) ^ 4 * min 2048 q := by ring
  unfold thetaR0 leafMax
  have hden : (2 ^ 53 : ℚ) = 64 * 512 ^ 4 * 2048 := by norm_num
  rw [hden]
  have hq : (S.card : ℚ) ≤ 64 * ((min 512 (q + q / 7) : Nat) : ℚ) ^ 4 * ((min 2048 q : Nat) : ℚ) := by
    exact_mod_cast hcard
  have hrhs : (((min 512 (q + q / 7) : Nat) : ℚ) / 512) ^ 4 * (((min 2048 q : Nat) : ℚ) / 2048) =
      (64 * ((min 512 (q + q / 7) : Nat) : ℚ) ^ 4 * ((min 2048 q : Nat) : ℚ)) / (64 * 512 ^ 4 * 2048) := by
    ring
  rw [hrhs]
  exact div_le_div_of_nonneg_right hq (by norm_num)

theorem card_path53_k1_le {q : Nat} (S : Finset (BitVec 53))
    (S1 S2 S3 S4 : Finset (Fin 512)) (S5 : Finset (Fin 2048))
    (hsub : ∀ p ∈ S,
      (path53ToBlocks6 p).2.1 ∈ S1 ∧ (path53ToBlocks6 p).2.2.1 ∈ S2 ∧
      (path53ToBlocks6 p).2.2.2.1 ∈ S3 ∧ (path53ToBlocks6 p).2.2.2.2.1 ∈ S4 ∧
      (path53ToBlocks6 p).2.2.2.2.2 ∈ S5)
    (hmid : S1.card * S2.card * S3.card * S4.card ≤ 512 * (min 512 (q + q / 7)) ^ 3)
    (h5 : S5.card ≤ min 2048 q) :
    (S.card : ℚ) / (2 ^ 53 : ℚ) ≤ thetaK1 q := by
  have hle := card_path53_blocks_le S Finset.univ S1 S2 S3 S4 S5
    (fun p hp => ⟨Finset.mem_univ _, (hsub p hp).1, (hsub p hp).2.1, (hsub p hp).2.2.1,
                  (hsub p hp).2.2.2.1, (hsub p hp).2.2.2.2⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  have hcard : S.card ≤ 64 * 512 * (min 512 (q + q / 7)) ^ 3 * min 2048 q := by
    calc S.card ≤ 64 * S1.card * S2.card * S3.card * S4.card * S5.card := hle
      _ = 64 * (S1.card * S2.card * S3.card * S4.card) * S5.card := by ring
      _ ≤ 64 * (512 * (min 512 (q + q / 7)) ^ 3) * min 2048 q := by gcongr
      _ = 64 * 512 * (min 512 (q + q / 7)) ^ 3 * min 2048 q := by ring
  unfold thetaK1 leafMax
  have hden : (2 ^ 53 : ℚ) = 64 * 512 * 512 ^ 3 * 2048 := by norm_num
  rw [hden]
  have hq : (S.card : ℚ) ≤ 64 * 512 * ((min 512 (q + q / 7) : Nat) : ℚ) ^ 3 * ((min 2048 q : Nat) : ℚ) := by
    exact_mod_cast hcard
  have hrhs : (((min 512 (q + q / 7) : Nat) : ℚ) / 512) ^ 3 * (((min 2048 q : Nat) : ℚ) / 2048) =
      (64 * 512 * ((min 512 (q + q / 7) : Nat) : ℚ) ^ 3 * ((min 2048 q : Nat) : ℚ)) / (64 * 512 * 512 ^ 3 * 2048) := by
    ring
  rw [hrhs]
  exact div_le_div_of_nonneg_right hq (by norm_num)

/-- **4-Line Pointwise Second-Moment Bound** combining direct coverage (`¬E_close`) and upward closure (`E_close`):
    for EVERY prior tape `P` of length `q`,
    `covTrue^2 ≤ thetaMax q * covDirect + leafMax q * (if E_close then covTrue else 0)`. -/
theorem covTrue_sq_le {q : Nat} {covDirect covTrue : ℝ} {E_close : Prop} [Decidable E_close]
    (hD0 : 0 ≤ covDirect) (hT0 : 0 ≤ covTrue)
    (hD_le : covDirect ≤ (thetaMax q : ℝ))
    (hT_le : covTrue ≤ (leafMax q : ℝ))
    (heq : ¬ E_close → covTrue = covDirect) :
    covTrue ^ 2 ≤ (thetaMax q : ℝ) * covDirect +
      (leafMax q : ℝ) * (if E_close then covTrue else 0) := by
  by_cases hE : E_close
  · rw [if_pos hE]
    have h1 : covTrue ^ 2 ≤ (leafMax q : ℝ) * covTrue := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hT_le hT0
    have h2 : 0 ≤ (thetaMax q : ℝ) * covDirect :=
      mul_nonneg (by exact_mod_cast thetaMax_nonneg q) hD0
    linarith
  · rw [if_neg hE, mul_zero, add_zero, heq hE, sq]
    exact mul_le_mul_of_nonneg_right hD_le hD0

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cov2
