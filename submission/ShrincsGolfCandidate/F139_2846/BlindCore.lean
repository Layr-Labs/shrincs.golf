import ShrincsGolf
import ShrincsGolfCandidate.F139_2846.Requests
import ShrincsGolfCandidate.F139_2846.Rates

/-!
# F139_2846 blind-oracle core

Blind probes charge a single planted label at most `rHi` and a pair of distinct
planted labels at most `pairRisk`. Each WOTS seed probe reads one independent
138-bit seed label.
-/

namespace ShrincsGolfCandidate.F139_2846.BlindCore

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F139_2846.Requests
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false

def splitWord (low high : Nat) : BitVec (high + low) ≃ BitVec low × BitVec high where
  toFun value := (value.extractLsb' 0 low, value.extractLsb' low high)
  invFun pair := pair.2 ++ pair.1
  left_inv value := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split <;> simp_all
    omega
  right_inv pair := by
    dsimp
    apply Prod.ext
    · dsimp only
      rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
      exact BitVec.extractLsb'_eq_self
    · dsimp only
      rw [BitVec.extractLsb'_append_eq_of_le (by omega), Nat.sub_self]
      exact BitVec.extractLsb'_eq_self

def splitAnswer : BitVec 256 ≃ BitVec 256 × BitVec 0 := splitWord 256 0

theorem uniform_split_low (low high : Nat) :
    𝒮[(fun value : BitVec (high + low) => value.extractLsb' 0 low) <$>
        ($ᵗ BitVec (high + low))] = 𝒮[$ᵗ BitVec low] := by
  let split := splitWord low high
  have equidistributed := evalSPMF_map_bijective_uniform_cross _ split split.bijective
  have projected := congrArg (fun distribution => Prod.fst <$> distribution) equidistributed
  calc
    _ = 𝒮[Prod.fst <$> (split <$> ($ᵗ BitVec (high + low)))] := by
      simp only [Functor.map_map, split, splitWord, Equiv.coe_fn_mk]
    _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec low × BitVec high))] := by
      simpa only [evalSPMF_map] using projected
    _ = _ := evalSPMF_map_fst_uniformSample_prod

noncomputable abbrev risk : ENNReal := Rates.risk
noncomputable abbrev unitRisk : ENNReal := Rates.unitRisk
noncomputable abbrev baseUnit : ENNReal := Rates.baseUnit
noncomputable abbrev bindingRisk : ENNReal := Rates.rHi
noncomputable abbrev coverageRisk : ENNReal := Rates.rLo

/-- Pricing bound for one specified WOTS rank and carry payload. -/
noncomputable abbrev wotsRisk : ENNReal := ((256 * 2 ^ 128 : Nat) : ENNReal) * baseUnit

abbrev pairWeight : Nat := 4 * 139

theorem baseUnit_ne_zero : baseUnit ≠ 0 := by
  rw [baseUnit, Rates.baseUnit, ne_eq, ENNReal.inv_eq_zero]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))

theorem baseUnit_ne_top : baseUnit ≠ ⊤ := by
  rw [baseUnit, Rates.baseUnit, ne_eq, ENNReal.inv_eq_top]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

theorem risk_mul_risk : risk * risk = unitRisk := by
  have hn : (2 : ENNReal) ^ 128 ≠ 0 := pow_ne_zero _ (by norm_num)
  change _ = ((2 : ENNReal) ^ (128 + 128 : Nat))⁻¹
  rw [pow_add, ENNReal.mul_inv (Or.inl hn) (Or.inr hn)]

theorem nat_mul_baseUnit_eq_div (n : Nat) :
    (n : ENNReal) * baseUnit = (n : ENNReal) / (139 * (2 : ENNReal) ^ 256) := rfl

theorem risk_eq_baseUnit : risk = ((139 * 2 ^ 128 : Nat) : ENNReal) * baseUnit := by
  rw [risk, Rates.risk_eq, Rates.nat_mul_unit_eq_base]

theorem risk_le_bindingRisk : risk ≤ bindingRisk := Rates.risk_le_rHi

theorem wotsRisk_le_bindingRisk : wotsRisk ≤ bindingRisk :=
  Rates.nat_mul_base_le (by decide)

theorem bindingRisk_add_coverageRisk :
    bindingRisk + coverageRisk = ((2 : ENNReal) ^ 127)⁻¹ := Rates.rHi_add_rLo

theorem uniform_low_answer (target : BitVec 128) :
    Pr[fun value : BitVec 256 => value.extractLsb' 0 128 = target |
      ($ᵗ BitVec 256)] = risk := by
  rw [← probOutput_map, probOutput_def, uniform_split_low 128 128]
  change Pr[= target | ($ᵗ BitVec 128)] = risk
  norm_num [probOutput_uniformSample, risk]

theorem uniform_split_high128 :
    𝒮[(fun value : BitVec 256 => value.extractLsb' 128 128) <$> ($ᵗ BitVec 256)] =
      𝒮[$ᵗ BitVec 128] := by
  let splitHigh := (splitWord 128 128).trans (Equiv.prodComm _ _)
  have he := evalSPMF_map_bijective_uniform_cross (BitVec 256) splitHigh splitHigh.bijective
  have he' := congrArg (fun distribution => Prod.fst <$> distribution) he
  calc
    _ = 𝒮[Prod.fst <$> (splitHigh <$> ($ᵗ BitVec 256))] := by
      simp only [Functor.map_map, splitHigh, splitWord, Equiv.trans_apply,
        Equiv.prodComm_apply, Prod.swap, Equiv.coe_fn_mk]
    _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec 128 × BitVec 128))] := by
      simpa only [evalSPMF_map] using he'
    _ = _ := evalSPMF_map_fst_uniformSample_prod

theorem uniform_high_answer (target : BitVec 128) :
    Pr[fun value : BitVec 256 => value.extractLsb' 128 128 = target | ($ᵗ BitVec 256)] = risk := by
  rw [← probOutput_map, probOutput_def, uniform_split_high128]
  change Pr[= target | ($ᵗ BitVec 128)] = risk
  norm_num [probOutput_uniformSample, risk, Rates.risk]

private theorem card_bv (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by simp

theorem probEvent_uniform_bv256 (P : BitVec 256 → Prop) [DecidablePred P] :
    Pr[P | ($ᵗ BitVec 256)] = ((Finset.univ.filter P).card : ENNReal) * unitRisk := by
  simp only [probEvent_uniformSample, card_bv, Nat.cast_pow, Nat.cast_ofNat, unitRisk,
    Rates.unitRisk, div_eq_mul_inv]

theorem uniform_loNodeC_le (x : NodeC) :
    Pr[fun v : BitVec 256 => loNodeC v = x | ($ᵗ BitVec 256)] ≤
      ((128 * 2 ^ 128 + 13952 : Nat) : ENNReal) * baseUnit := by
  rw [← Rates.chainMass_eq_base]
  exact Rates.uniform_loNodeC x

theorem uniform_loNodeM_le (x : NodeM) :
    Pr[fun v : BitVec 256 => loNodeM v = x | ($ᵗ BitVec 256)] ≤
      ((256 * 2 ^ 128 + 27904 : Nat) : ENNReal) * baseUnit := by
  rw [← Rates.merkleMass_eq_base]
  exact Rates.uniform_loNodeM x

/-- A word can be reconstructed from its bits in least-significant-first order. -/
def wordFromBits {n : Nat} (bits : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn bits)).cast List.length_ofFn

@[simp] theorem wordFromBits_getLsb {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    (wordFromBits bits).getLsb i = bits i := by
  change (wordFromBits bits).getLsbD i.val = _
  rw [wordFromBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dif_pos i.isLt]
  rfl

def wordBits (I : Type) (n : Nat) : (I → BitVec n) ≃ (I × Fin n → Bool) where
  toFun words p := (words p.1).getLsb p.2
  invFun bits i := wordFromBits (fun b => bits (i, b))
  left_inv words := by
    funext i
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    exact wordFromBits_getLsb _ ⟨b, hb⟩
  right_inv bits := by
    funext p
    exact wordFromBits_getLsb _ p.2

def gatherBits {I J : Type} {n m : Nat} (coord : J × Fin m → I × Fin n)
    (words : I → BitVec n) : J → BitVec m :=
  fun i => wordFromBits fun b => (words (coord (i, b)).1).getLsb (coord (i, b)).2

theorem uniform_gatherBits {I J : Type} [Fintype I] [Fintype J] {n m : Nat}
    [SampleableType (I → BitVec n)] [SampleableType (J → BitVec m)]
    (coord : J × Fin m → I × Fin n) (inj : Function.Injective coord) :
    𝒮[gatherBits coord <$> ($ᵗ (I → BitVec n))] = 𝒮[$ᵗ (J → BitVec m)] := by
  classical
  let src := wordBits I n
  let dst := wordBits J m
  have take : 𝒮[(fun f : I × Fin n → Bool => f ∘ coord) <$>
      ($ᵗ (I × Fin n → Bool))] = 𝒮[$ᵗ (J × Fin m → Bool)] := by
    rw [map_eq_bind_pure_comp]
    exact evalSPMF_uniformSample_map_comp_injective (R := Bool) inj
  calc
    _ = 𝒮[dst.symm <$> ((fun f : I × Fin n → Bool => f ∘ coord) <$>
        (src <$> ($ᵗ (I → BitVec n))))] := by simp only [Functor.map_map]; rfl
    _ = 𝒮[dst.symm <$> ($ᵗ (J × Fin m → Bool))] := by
      have middle : 𝒮[(fun f : I × Fin n → Bool => f ∘ coord) <$>
          (src <$> ($ᵗ (I → BitVec n)))] = 𝒮[$ᵗ (J × Fin m → Bool)] := by
        rw [evalSPMF_map, evalSPMF_map_bijective_uniform_cross _ src src.bijective,
          ← evalSPMF_map]
        exact take
      exact (evalSPMF_map _ _).trans ((congrArg (fun law => dst.symm <$> law) middle).trans
        (evalSPMF_map _ _).symm)
    _ = _ := evalSPMF_map_bijective_uniform_cross _ dst.symm dst.symm.bijective

/-- Reply bit for a chain's half-word or extension bit. -/
def leafSeedBit {L : Nat} (limit : L ≤ 24) (c : Fin L) (bit : Fin 138) :
    (Fin ((L + 1) / 2) ⊕ Unit) × Fin 256 :=
  if lo : bit.val < 128 then
    (.inl ⟨c.val / 2, by have := c.isLt; omega⟩,
      ⟨128 * (c.val % 2) + bit.val, by omega⟩)
  else
    (.inr (), ⟨64 * (c.val / 6) + 10 * (c.val % 6) + (bit.val - 128), by
      have := c.isLt
      omega
    ⟩)
theorem leafSeedBit_injective {L : Nat} (limit : L ≤ 24) :
    Function.Injective (fun p : Fin L × Fin 138 => leafSeedBit limit p.1 p.2) := by
  intro ⟨c, b⟩ ⟨c', b'⟩ eq
  change (c, b) = (c', b')
  have hc := c.isLt
  have hc' := c'.isLt
  have hb := b.isLt
  have hb' := b'.isLt
  simp only [leafSeedBit] at eq
  split at eq <;> split at eq
  · have pair := congrArg Prod.fst eq
    injection pair with pair
    have idx := congrArg Fin.val pair
    have bit := congrArg (fun x => x.2.val) eq
    dsimp only at idx bit
    have col : c.val = c'.val := by omega
    have offset : b.val = b'.val := by omega
    exact Prod.ext (Fin.ext col) (Fin.ext offset)
  · have h := congrArg (fun x : (Fin ((L + 1) / 2) ⊕ Unit) × Fin 256 => x.1) eq
    cases h
  · have h := congrArg (fun x : (Fin ((L + 1) / 2) ⊕ Unit) × Fin 256 => x.1) eq
    cases h
  · have bit := congrArg (fun x => x.2.val) eq
    dsimp only at bit
    have group : c.val / 6 = c'.val / 6 := by omega
    rw [group] at bit
    have rem : c.val % 6 = c'.val % 6 := by omega
    have col : c.val = c'.val := by omega
    have offset : b.val = b'.val := by omega
    exact Prod.ext (Fin.ext col) (Fin.ext offset)

theorem leafSeedBit_pair {L : Nat} (limit : L ≤ 24) (c : Fin L)
    (f : (Fin ((L + 1) / 2) ⊕ Unit) → BitVec 256) :
    (gatherBits (fun p => leafSeedBit limit p.1 p.2) f c).extractLsb' 0 128 =
      if c.val % 2 = 0 then (f (.inl ⟨c.val / 2, by have := c.isLt; omega⟩)).extractLsb' 0 128
      else (f (.inl ⟨c.val / 2, by have := c.isLt; omega⟩)).extractLsb' 128 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have low : 0 + i < 128 := by omega
  have all : 0 + i < 138 := by omega
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  change (gatherBits _ f c).getLsb (⟨0 + i, all⟩ : Fin 138) = _
  simp only [gatherBits, wordFromBits_getLsb, leafSeedBit, dif_pos low]
  by_cases even : c.val % 2 = 0
  · simp only [even, if_true, Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    rfl
  · have odd : c.val % 2 = 1 := by omega
    rw [if_neg even]
    simp only [odd, Nat.mul_one, Nat.zero_add, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    rfl

theorem leafSeedBit_ext {L : Nat} (limit : L ≤ 24) (c : Fin L)
    (f : (Fin ((L + 1) / 2) ⊕ Unit) → BitVec 256) :
    (gatherBits (fun p => leafSeedBit limit p.1 p.2) f c).extractLsb' 128 10 =
      seedExt10 (f (.inr ())) c.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have all : 128 + i < 138 := by omega
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, seedExt10]
  change (gatherBits _ f c).getLsb (⟨128 + i, all⟩ : Fin 138) = _
  simp only [gatherBits, wordFromBits_getLsb, leafSeedBit,
    dif_neg (show ¬ 128 + i < 128 by omega)]
  have offset : 64 * (c.val / 6) + 10 * (c.val % 6) + (128 + i - 128) =
      64 * (c.val / 6) + 10 * (c.val % 6) + i := by omega
  simp [BitVec.getLsb, BitVec.getLsbD, offset]

/-- The selected halves and extension slices have the exact joint uniform law. -/
theorem uniform_leaf_seeds {L : Nat} (limit : L ≤ 24) :
    𝒮[(fun f : (Fin ((L + 1) / 2) ⊕ Unit) → BitVec 256 => fun c : Fin L =>
        (if c.val % 2 = 0 then (f (.inl ⟨c.val / 2, by have := c.isLt; omega⟩)).extractLsb' 0 128
          else (f (.inl ⟨c.val / 2, by have := c.isLt; omega⟩)).extractLsb' 128 128,
         seedExt10 (f (.inr ())) c.val)) <$>
      ($ᵗ ((Fin ((L + 1) / 2) ⊕ Unit) → BitVec 256))] =
    𝒮[$ᵗ (Fin L → BitVec 128 × BitVec 10)] := by
  classical
  let split : (Fin L → BitVec 138) ≃ (Fin L → BitVec 128 × BitVec 10) :=
    Equiv.piCongrRight fun _ => splitWord 128 10
  have eq (f : (Fin ((L + 1) / 2) ⊕ Unit) → BitVec 256) (c : Fin L) :
      split (gatherBits (fun p => leafSeedBit limit p.1 p.2) f) c =
        (if c.val % 2 = 0 then (f (.inl ⟨c.val / 2, by have := c.isLt; omega⟩)).extractLsb' 0 128
          else (f (.inl ⟨c.val / 2, by have := c.isLt; omega⟩)).extractLsb' 128 128,
         seedExt10 (f (.inr ())) c.val) :=
    Prod.ext (leafSeedBit_pair limit c f) (leafSeedBit_ext limit c f)
  calc
    _ = 𝒮[split <$> (gatherBits (fun p => leafSeedBit limit p.1 p.2) <$>
        ($ᵗ ((Fin ((L + 1) / 2) ⊕ Unit) → BitVec 256)))] := by
      rw [Functor.map_map]
      exact congrArg (fun g => 𝒮[g <$> ($ᵗ ((Fin ((L + 1) / 2) ⊕ Unit) → BitVec 256))])
        (funext fun f => funext fun c => (eq f c).symm)
    _ = 𝒮[split <$> ($ᵗ (Fin L → BitVec 138))] := by
      have gathered :
          𝒮[gatherBits (fun p => leafSeedBit limit p.1 p.2) <$>
            ($ᵗ ((Fin ((L + 1) / 2) ⊕ Unit) → BitVec 256))] = 𝒮[$ᵗ (Fin L → BitVec 138)] :=
        uniform_gatherBits _ (leafSeedBit_injective limit)
      exact (evalSPMF_map _ _).trans ((congrArg (fun law => split <$> law) gathered).trans
        (evalSPMF_map _ _).symm)
    _ = _ := evalSPMF_map_bijective_uniform_cross _ split split.bijective

theorem uniform_seedLabelNode_le (x : NodeC) :
    Pr[fun v : BitVec 256 => seedLabelNode v = x | ($ᵗ BitVec 256)] ≤ Rates.seedMass := by
  let split := splitWord 128 10
  have low := uniform_split_low 138 118
  have image := congrArg (fun d => split <$> d) low
  rw [← evalSPMF_map, ← evalSPMF_map, Functor.map_map] at image
  have eq : (fun v : BitVec 256 => split (v.extractLsb' 0 138)) =
      fun v => (v.extractLsb' 0 128, v.extractLsb' 128 10) := by
    funext v
    exact Prod.ext (BitVec.extractLsb'_extractLsb'_of_le (by decide))
      (BitVec.extractLsb'_extractLsb'_of_le (by decide))
  rw [eq] at image
  have law := image.trans (evalSPMF_map_bijective_uniform_cross _ split split.bijective)
  let hit := fun p : BitVec 128 × BitVec 10 => seedNodeCExt p.1 p.2 = x
  let take := fun v : BitVec 256 => (v.extractLsb' 0 128, v.extractLsb' 128 10)
  change Pr[hit ∘ take | ($ᵗ BitVec 256)] ≤ Rates.seedMass
  rw [← probEvent_map, probEvent_def, law, ← probEvent_def]
  exact Rates.uniform_seedNodeCExt_le x

theorem seedWeight_add_chainWeight :
    Rates.seedWeight + (128 * 2 ^ 128 + 13952) ≤ 256 * 2 ^ 128 + 2 * 10 ^ 36 := by decide

/-- Target labels for blind verification: Merkle (`NodeM`), chain (`NodeC`), full 256-bit (`raw`), or low 128-bit (`low`). -/
inductive Label where
  | merkle (v : NodeM)
  | chain (v : NodeC)
  | seed (v : NodeC)
  | raw (v : BitVec 256)
  | low (v : BitVec 128)
  deriving DecidableEq

def Label.Matches : Label → BitVec 256 → Prop
  | .merkle v, value => loNodeM value = v
  | .chain v, value => loNodeC value = v
  | .seed v, value => seedLabelNode value = v
  | .raw v, value => value = v
  | .low v, value => value.extractLsb' 0 128 = v

abbrev Label.Hit (x : Label) (value : BitVec 256) : Prop := x.Matches value

instance (x : Label) (v : BitVec 256) : Decidable (x.Matches v) := by
  cases x <;> unfold Label.Matches <;> infer_instance

def Label.weight : Label → Nat
  | .merkle _ => 256 * 2 ^ 128 + 27904
  | .chain _ => 128 * 2 ^ 128 + 13952
  | .seed _ => Rates.seedWeight
  | .raw _ => 139
  | .low _ => 139 * 2 ^ 128

noncomputable def Label.hitRisk (x : Label) : ENNReal :=
  (x.weight : ENNReal) * baseUnit

theorem Label.hitRisk_le_bindingRisk (x : Label) : x.hitRisk ≤ bindingRisk := by
  unfold Label.hitRisk bindingRisk Rates.rHi
  exact mul_le_mul' (by exact_mod_cast (by cases x <;> simp only [Label.weight] <;> decide : x.weight ≤ 256 * 2 ^ 128 + 2 * 10 ^ 36)) le_rfl

theorem uniform_hit_le (x : Label) :
    Pr[x.Hit | ($ᵗ BitVec 256)] ≤ x.hitRisk := by
  cases x with
  | merkle v => exact uniform_loNodeM_le v
  | chain v => exact uniform_loNodeC_le v
  | seed v => exact uniform_seedLabelNode_le v
  | raw v =>
    rw [Label.hitRisk, Label.weight, Nat.cast_ofNat, ← Rates.unitRisk_eq_radix_baseUnit]
    change Pr[fun value : BitVec 256 => value = v | ($ᵗ BitVec 256)] ≤ unitRisk
    rw [probEvent_eq_eq_probOutput, probOutput_uniformSample, card_bv 256]
    simp only [unitRisk, Nat.cast_pow, Nat.cast_ofNat, le_refl]
  | low v =>
    rw [Label.hitRisk, Label.weight, ← risk_eq_baseUnit]
    exact (uniform_low_answer v).le

theorem Label.weight_le_merkle (x : Label) : x.weight ≤ 256 * 2 ^ 128 + 27904 := by
  cases x <;> simp only [Label.weight] <;> decide

/-- The form in which a site's planted answer is consumed. -/
inductive Form where
  | merkle | chain | raw | low
  | seed
  deriving DecidableEq

def Form.label : Form → BitVec 256 → Label
  | .merkle, v => .merkle (loNodeM v)
  | .chain, v => .chain (loNodeC v)
  | .seed, v => .seed (seedLabelNode v)
  | .raw, v => .raw v
  | .low, v => .low (v.extractLsb' 0 128)

def Form.weight : Form → Nat
  | .merkle => 256 * 2 ^ 128 + 27904
  | .chain => 128 * 2 ^ 128 + 13952
  | .seed => Rates.seedWeight
  | .raw => 139
  | .low => 139 * 2 ^ 128

theorem Form.label_weight (f : Form) (v : BitVec 256) : (f.label v).weight = f.weight := by
  cases f <;> rfl

private theorem pair_risk_le (x₁ x₂ : Label) :
    x₁.hitRisk * x₂.hitRisk ≤ (pairWeight : ENNReal) * baseUnit := by
  rw [← show Rates.pairRisk = (pairWeight : ENNReal) * baseUnit from Rates.nat_mul_unit_eq_base 4]
  exact (mul_le_mul' x₁.hitRisk_le_bindingRisk x₂.hitRisk_le_bindingRisk).trans Rates.rHi_mul_rHi

variable (D : Type)
abbrev Table := D → BitVec 256
abbrev Record := D → Option (BitVec 256)
variable {D}

/-- Silent probes of one planted label or two distinct planted labels. -/
inductive Test (D : Type) where
  | single (d : D) (x : Label)
  | pair (d₁ d₂ : D) (distinct : d₁ ≠ d₂) (x₁ x₂ : Label)

def Test.Hit (t : Test D) (st : Record D) (g : Table D) : Prop :=
  match t with
  | .single d x => st d = none ∧ x.Matches (g d)
  | .pair d₁ d₂ _ x₁ x₂ =>
    st d₁ = none ∧ st d₂ = none ∧ x₁.Matches (g d₁) ∧ x₂.Matches (g d₂)

def Test.weight : Test D → Nat
  | .single _ x => x.weight
  | .pair .. => pairWeight

noncomputable def Test.rate (t : Test D) : ENNReal :=
  (t.weight : ENNReal) * baseUnit

theorem Test.weight_rate (t : Test D) : (t.weight : ENNReal) * baseUnit = t.rate := rfl

instance (t : Test D) (st : Record D) (g : Table D) : Decidable (t.Hit st g) := by
  cases t <;> unfold Test.Hit <;> infer_instance

abbrev Interaction (D : Type) := World + ((D →ₒ BitVec 256) + (Test D →ₒ Unit))
variable [Fintype D] [DecidableEq D] [SampleableType (Table D)]

def cost : (Interaction D).Domain → Nat
  | .inl q => hashCost q
  | .inr (.inl _) => 0
  | .inr (.inr t) => t.weight

def observe : (q : World.Domain) → ProbComp (World.Range q)
  | .inl n => query (spec := unifSpec) n
  | .inr _ => ($ᵗ BitVec 256)

def records (table : Table D) : QueryImpl (Interaction D) (StateT (Record D × Bool) ProbComp)
  | .inl q => fun (st, bad) => (fun y => (y, st, bad)) <$> observe q
  | .inr (.inl d) => fun (st, bad) => pure (table d, Function.update st d (some (table d)), bad)
  | .inr (.inr t) => fun (st, bad) => pure ((), st, bad || decide (t.Hit st table))

def table (seen : D → Option (BitVec 256)) (raw : Table D) : Table D := fun d => (seen d).getD (raw d)

theorem resample {α : Type} (d : D) (k : Table D → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ Table D; k (Function.update g d v)] =
      𝒮[($ᵗ Table D) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) d
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

omit [Fintype D] [SampleableType (Table D)] in
theorem seen_update (seen : D → Option (BitVec 256)) (g : Table D) (d : D) (v : BitVec 256)
    (fresh : seen d = none) : table seen (Function.update g d v) = table (Function.update seen d (some v)) g := by
  funext e
  by_cases h : e = d
  · subst e; simp [table, fresh]
  · simp [table, Function.update_of_ne h]

omit [Fintype D] [DecidableEq D] in
private theorem discard_table {α : Type} (x : α) :
    𝒮[($ᵗ Table D) >>= fun _ => pure x] = 𝒮[(pure x : ProbComp α)] := by
  apply evalSPMF_ext
  intro y
  rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

private theorem coordinate_law (d : D) :
    𝒮[(fun g : Table D => g d) <$> ($ᵗ Table D)] = 𝒮[$ᵗ BitVec 256] := by
  rw [map_eq_bind_pure_comp, ← resample d]
  simp only [Function.comp_def, Function.update_self]
  exact (evalSPMF_bind_congr' _ discard_table).trans (by rw [bind_pure])

theorem coordinate_hit (d : D) (x : Label) :
    Pr[fun g : Table D => x.Matches (g d) | ($ᵗ Table D)] ≤ x.hitRisk := by
  change Pr[x.Hit ∘ (fun g : Table D => g d) | ($ᵗ Table D)] ≤ x.hitRisk
  rw [← probEvent_map, probEvent_def, coordinate_law d, ← probEvent_def]
  exact uniform_hit_le x

theorem coordinate_pair_law (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    𝒮[(fun g : Table D => (g d₁, g d₂)) <$> ($ᵗ Table D)] =
      𝒮[(do let v ← $ᵗ BitVec 256
            let w ← $ᵗ BitVec 256
            pure (v, w))] := by
  rw [map_eq_bind_pure_comp, ← resample d₁]
  simp only [Function.comp_def, Function.update_self, Function.update_of_ne hne.symm]
  apply evalSPMF_bind_congr' _
  intro v
  rw [← resample d₂]
  simp only [Function.update_self]
  exact evalSPMF_bind_congr' _ (fun w => discard_table (v, w))

theorem coordinate_pair (d₁ d₂ : D) (hne : d₁ ≠ d₂) (x₁ x₂ : Label) :
    Pr[fun g : Table D => x₁.Matches (g d₁) ∧ x₂.Matches (g d₂) | ($ᵗ Table D)] ≤
      (pairWeight : ENNReal) * baseUnit := by
  classical
  let event := fun z : BitVec 256 × BitVec 256 => x₁.Hit z.1 ∧ x₂.Hit z.2
  change Pr[event ∘ (fun g : Table D => (g d₁, g d₂)) | ($ᵗ Table D)] ≤ _
  rw [← probEvent_map, probEvent_def, coordinate_pair_law d₁ d₂ hne, ← probEvent_def,
    probEvent_bind_eq_expectedValue]
  have step (v : BitVec 256) :
      Pr[event | (($ᵗ BitVec 256) >>= fun w => pure (v, w))] =
        if x₁.Hit v then Pr[x₂.Hit | ($ᵗ BitVec 256)] else 0 := by
    rw [← show (fun w : BitVec 256 => (v, w)) <$> ($ᵗ BitVec 256) =
        (($ᵗ BitVec 256) >>= fun w => pure (v, w)) by simp only [map_eq_bind_pure_comp, Function.comp_def],
      probEvent_map]
    by_cases h : x₁.Hit v
    · simp only [event, Function.comp_def, h, true_and, if_true]
    · simp [event, h, Function.comp_def]
  calc
    _ = Pr[x₁.Hit | ($ᵗ BitVec 256)] * Pr[x₂.Hit | ($ᵗ BitVec 256)] := by
      simp only [step, expectedValue, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro v
      by_cases hv : x₁.Hit v
      · simp only [hv, if_true]
      · simp only [hv, if_false, mul_zero, zero_mul]
    _ ≤ x₁.hitRisk * x₂.hitRisk := mul_le_mul' (uniform_hit_le x₁) (uniform_hit_le x₂)
    _ ≤ (pairWeight : ENNReal) * baseUnit := pair_risk_le x₁ x₂

theorem Test.charge (t : Test D) (st : Record D) :
    Pr[fun g : Table D => t.Hit st (table st g) | ($ᵗ Table D)] ≤ t.rate := by
  cases t with
  | single d x =>
    cases hd : st d with
    | none =>
      simpa only [Test.Hit, Test.rate, Test.weight, Label.hitRisk, hd, table, Option.getD_none,
        true_and] using coordinate_hit d x
    | some v => simp [Test.Hit, Test.rate, hd]
  | pair d₁ d₂ hne x₁ x₂ =>
    cases h₁ : st d₁ <;> cases h₂ : st d₂
    · simpa only [Test.Hit, Test.rate, Test.weight, h₁, h₂, table, Option.getD_none,
        true_and] using coordinate_pair d₁ d₂ hne x₁ x₂
    · simp [Test.Hit, Test.rate, h₁, h₂]
    · simp [Test.Hit, Test.rate, h₁, h₂]
    · simp [Test.Hit, Test.rate, h₁, h₂]

/-- A target can be an undisclosed site label (in a given form) or an explicit label. -/
abbrev Target (D : Type) := (D × Form) ⊕ Label

def resolveTarget {D : Type} (g : Table D) : Target D → Label
  | .inl (d, f) => f.label (g d)
  | .inr x => x

def Target.weight : Target D → Nat
  | .inl (_, f) => f.weight
  | .inr x => x.weight

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem Target.weight_rate (g : Table D) (t : Target D) :
    (t.weight : ENNReal) * baseUnit = (resolveTarget g t).hitRisk := by
  rcases t with ⟨d, f⟩ | x
  · simp only [Target.weight, resolveTarget, Label.hitRisk, Form.label_weight]
  · rfl

abbrev Blind (D : Type) := Interaction D + ((Query × Target D) →ₒ BitVec 256)

def monitor (g : Table D) : QueryImpl (Blind D) (StateT (Record D × Bool) ProbComp)
  | .inl q => records g q
  | .inr (_, d) => fun (st, bad) =>
      (fun y : BitVec 256 => (y, st, bad || decide ((resolveTarget g d).Hit y))) <$> ($ᵗ BitVec 256)

def billed {α : Type} (g : Table D) (p : OracleComp (Blind D) α) : ProbComp (α × Nat) :=
  OracleComp.construct (fun a => pure (a, 0)) (fun q _ tail =>
    match q with
    | .inl (.inl q) => observe q >>= tail
    | .inl (.inr (.inl d)) => tail (g d)
    | .inl (.inr (.inr t)) => (fun z => (z.1, z.2 + t.weight)) <$> tail ()
    | .inr (_, t) => do
        let y ← $ᵗ BitVec 256
        (fun z => (z.1, z.2 + t.weight)) <$> tail y) p

def answer (g : Table D) : QueryImpl (Blind D) ProbComp
  | .inl (.inl q) => observe q
  | .inl (.inr (.inl d)) => pure (g d)
  | .inl (.inr (.inr _)) => pure ()
  | .inr _ => $ᵗ BitVec 256

omit [Fintype D] [SampleableType (Table D)] in
private theorem monitor_answer (g : Table D) (q : (Blind D).Domain) (s : Record D × Bool) :
    Prod.fst <$> (monitor g q).run s = answer g q := by
  rcases s with ⟨seen, flag⟩
  rcases q with ((w | (d | p)) | ⟨q, target⟩)
  · cases w <;> simp [monitor, records, StateT.run, answer]
  · simp [monitor, records, StateT.run, answer]
  · simp [monitor, records, StateT.run, answer]
  · simp [monitor, StateT.run, answer]

omit [Fintype D] [SampleableType (Table D)] in
theorem monitor_projection {α : Type} (g : Table D) (p : OracleComp (Blind D) α)
    (s : Record D × Bool) :
    Prod.fst <$> (simulateQ (monitor g) p).run s = simulateQ (answer g) p := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, map_bind, simulateQ_bind, simulateQ_spec_query]
    simp only [ih]
    have step := congrArg (fun p : ProbComp ((Blind D).Range q) =>
      p >>= fun x => simulateQ (answer g) (k x)) (monitor_answer g q s)
    rw [bind_map_left] at step
    exact step

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem answer_support {α : Type} (g : Table D) (p : OracleComp (Blind D) α) :
    support (simulateQ (answer g) p) ⊆ support p := by
  intro z hz
  induction p using OracleComp.inductionOn with
  | pure x => simpa only [simulateQ_pure, mem_support_pure_iff] using hz
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hz
    rw [mem_support_bind_iff]
    obtain ⟨x, _, tail⟩ := hz
    exact ⟨x, by simp, ih x tail⟩

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_projection {α : Type} (g : Table D) (p : OracleComp (Blind D) α) :
    Prod.fst <$> billed g p = simulateQ (answer g) p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [billed, construct_pure]
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with ((w | (d | p)) | ⟨r, t⟩)
    · change Prod.fst <$> (observe w >>= fun u => billed g (k u)) = _
      simp only [answer, map_bind, ih]
      rfl
    · change Prod.fst <$> billed g (k (g d)) = _
      simpa only [answer, pure_bind] using ih (g d)
    · change Prod.fst <$> ((fun z : α × Nat => (z.1, z.2 + p.weight)) <$> billed g (k ())) = _
      simp only [answer, pure_bind, Functor.map_map]
      exact ih ()
    · change Prod.fst <$> (($ᵗ BitVec 256) >>= fun u =>
        (fun z : α × Nat => (z.1, z.2 + t.weight)) <$> billed g (k u)) = _
      simp only [answer, map_bind, Functor.map_map]
      exact bind_congr fun u => ih u

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_bind {α β : Type} (g : Table D) (p : OracleComp (Blind D) α)
    (k : α → OracleComp (Blind D) β) :
    billed g (p >>= k) = billed g p >>= fun a =>
      (fun z : β × Nat => (z.1, z.2 + a.2)) <$> billed g (k a.1) := by
  have next {γ : Type} (q' : (Blind D).Domain) (f' : (Blind D).Range q' → OracleComp (Blind D) γ) :
      billed g ((liftM ((Blind D).query q') : OracleComp (Blind D) _) >>= f') =
        match q', f' with
        | .inl (.inl w), f' => observe w >>= fun u => billed g (f' u)
        | .inl (.inr (.inl d)), f' => billed g (f' (g d))
        | .inl (.inr (.inr t)), f' => (fun z => (z.1, z.2 + t.weight)) <$> billed g (f' ())
        | .inr (_, t), f' => ($ᵗ BitVec 256) >>= fun u => (fun z => (z.1, z.2 + t.weight)) <$> billed g (f' u) := by
    rcases q' with ((w | (d | p)) | ⟨r, t⟩) <;> rfl
  induction p using OracleComp.inductionOn with
  | pure x =>
    simp only [pure_bind]
    change billed g (k x) = (pure (x, 0) : ProbComp _) >>= _
    simp only [pure_bind, Nat.add_zero]
    exact (id_map _).symm
  | query_bind q f ih =>
    rw [bind_assoc]
    rw [next, next]
    rcases q with ((w | (d | p)) | ⟨r, t⟩)
    · simp only [bind_assoc, ih]
    · exact ih (g d)
    · simp only [ih, map_bind, bind_map_left, Functor.map_map, Nat.add_assoc]
    · simp only [ih, bind_assoc, map_bind, bind_map_left, Functor.map_map, Nat.add_assoc]

noncomputable def invoice {α : Type} (out : α × Nat) : ENNReal := (out.2 : ENNReal) * baseUnit

theorem invoice_add {α : Type} (out : α × Nat) (weight : Nat) :
    invoice (out.1, out.2 + weight) = (weight : ENNReal) * baseUnit + invoice out := by
  simp only [invoice, Nat.cast_add, add_mul, add_comm]

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_pure {α : Type} (g : Table D) (x : α) :
    billed g (pure x) = pure (x, 0) := rfl

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_map {α β : Type} (g : Table D) (p : OracleComp (Blind D) α) (f : α → β) :
    billed g (f <$> p) = (fun z => (f z.1, z.2)) <$> billed g p := by
  simp only [map_eq_pure_bind, billed_bind, billed_pure, pure_bind, Nat.zero_add]

private theorem expectedValue_congr {α : Type} {p q : ProbComp α}
    (law : ∀ x, Pr[= x | p] = Pr[= x | q]) (f : α → ENNReal) :
    expectedValue p f = expectedValue q f := by
  simp only [expectedValue, law]

private theorem expectedValue_bind {α β : Type} (p : ProbComp α) (q : α → ProbComp β)
    (f : β → ENNReal) :
    expectedValue (p >>= q) f = expectedValue p (fun x => expectedValue (q x) f) := by
  simp only [expectedValue, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_right, mul_assoc]
  exact ENNReal.tsum_comm

private theorem expectedValue_pure {α : Type} (x : α) (f : α → ENNReal) :
    expectedValue (pure x : ProbComp α) f = f x := by
  letI : DecidableEq α := Classical.decEq α
  simp [expectedValue, probOutput_pure, eq_comm]

private theorem expectedValue_map {α β : Type} (p : ProbComp α) (f : α → β)
    (g : β → ENNReal) :
    expectedValue (f <$> p) g = expectedValue p (fun x => g (f x)) := by
  simp only [map_eq_pure_bind, expectedValue_bind, expectedValue_pure]

private theorem expectedValue_add {α : Type} (p : ProbComp α) (f g : α → ENNReal) :
    expectedValue p (fun x => f x + g x) = expectedValue p f + expectedValue p g := by
  simp only [expectedValue, mul_add, ENNReal.tsum_add]

private theorem expectedValue_const {α : Type} {p : ProbComp α} (c : ENNReal) :
    expectedValue p (fun _ => c) = c := by
  have total : (∑' x : α, Pr[= x | p]) = 1 := by simp
  rw [expectedValue, ENNReal.tsum_mul_right, total, one_mul]

private theorem same_mean {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q]) (f : α → ENNReal) :
    expectedValue p f = expectedValue q f := expectedValue_congr (evalSPMF_ext_iff.mp e) f

private theorem fresh_step {α : Type} (target : Label) (k : BitVec 256 → Bool → ProbComp α) (ev : α → Prop) :
    Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y (decide (target.Hit y)))] ≤
      target.hitRisk + Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y false)] := by
  classical
  refine le_trans ?_ (add_le_add (uniform_hit_le target) le_rfl)
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hit : target.Hit y
  · simp only [hit, if_true, decide_true]
    exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
  · simp only [hit, if_false, decide_false, zero_add]; exact le_rfl

theorem charged {α : Type} (p : OracleComp (Blind D) α) (st : Record D) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor (table st g)) p).run (st, false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) p) invoice := by
  classical
  induction p using OracleComp.inductionOn generalizing st with
  | pure a =>
    change _ ≤ expectedValue (($ᵗ Table D) >>= fun _ => pure (a, 0)) invoice
    simp
  | query_bind q k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind]
    cases q with
    | inl op =>
      cases op with
      | inl q =>
        change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
          ((fun y => (y, st, false)) <$> observe q) >>= fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
          expectedValue (($ᵗ Table D) >>= fun g => observe q >>= fun y => billed (table st g) (k y)) invoice
        simp only [bind_map_left]
        rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue,
          same_mean (evalSPMF_bind_bind_swap _ _ _) invoice, expectedValue_bind]
        exact expectedValue_mono _ fun y => ih y st
      | inr q =>
        cases q with
        | inl d =>
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure (table st g d, Function.update st d (some (table st g d)), false) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k (table st g d))) invoice
          simp only [pure_bind]
          cases hd : st d with
          | some v =>
            have hv (g : Table D) : table st g d = v := by simp [table, hd]
            have hu : Function.update st d (some v) = st := by funext e; by_cases he : e = d <;> simp [he, hd, Function.update_of_ne]
            simp only [hv, hu]
            exact ih v st
          | none =>
            let K := fun g : Table D => (simulateQ (monitor (table st g)) (k (table st g d))).run
              (Function.update st d (some (table st g d)), false)
            let L := fun g : Table D => billed (table st g) (k (table st g d))
            change Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= K)] ≤ expectedValue (($ᵗ Table D) >>= L) invoice
            rw [probEvent_def, ← resample d K, ← probEvent_def, ← same_mean (resample d L) invoice,
              probEvent_bind_eq_expectedValue, expectedValue_bind]
            apply expectedValue_mono
            intro v
            have hv (g : Table D) : table st (Function.update g d v) d = v := by simp [table, hd]
            simp only [K, L, hv, seen_update _ _ _ _ hd]
            exact ih v (Function.update st d (some v))
        | inr probe =>
          let miss (g : Table D) := (simulateQ (monitor (table st g)) (k ())).run (st, false)
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure ((), st, false || decide (probe.Hit st (table st g))) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => (fun z : α × Nat => (z.1, z.2 + probe.weight)) <$> billed (table st g) (k ())) invoice
          simp only [pure_bind, Bool.false_or]
          rw [← map_bind, expectedValue_map]
          simp only [invoice_add, Test.weight_rate, expectedValue_add, expectedValue_const]
          calc
            _ ≤ Pr[fun g : Table D => probe.Hit st (table st g) | ($ᵗ Table D)] +
                Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= miss)] := by
              rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
              apply ENNReal.tsum_le_tsum
              intro g
              by_cases hit : probe.Hit st (table st g)
              · simp only [hit, if_true, decide_true]
                exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
              · simp only [hit, if_false, decide_false, zero_add, miss]
                exact le_rfl
            _ ≤ _ := add_le_add (Test.charge probe st) (ih () st)
    | inr test =>
      obtain ⟨request, d⟩ := test
      let rest (g : Table D) (y : BitVec 256) (b : Bool) := (simulateQ (monitor (table st g)) (k y)).run (st, b)
      let rate := (d.weight : ENNReal) * baseUnit
      let ev := fun z : α × Record D × Bool => z.2.2 = true
      change Pr[ev | (($ᵗ Table D) >>= fun g =>
        ((fun y : BitVec 256 => (y, st, false || decide ((resolveTarget (table st g) d).Hit y))) <$> ($ᵗ BitVec 256)) >>=
          fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
        expectedValue (($ᵗ Table D) >>= fun g => ($ᵗ BitVec 256) >>= fun y =>
          (fun z : α × Nat => (z.1, z.2 + d.weight)) <$> billed (table st g) (k y)) invoice
      simp only [bind_map_left, Bool.false_or]
      rw [probEvent_bind_eq_expectedValue, same_mean (evalSPMF_bind_bind_swap _ _ _) invoice, expectedValue_bind]
      calc
        _ ≤ expectedValue ($ᵗ Table D) (fun g => rate + Pr[ev | (($ᵗ BitVec 256) >>= fun y => rest g y false)]) := by
          apply expectedValue_mono
          intro g
          rw [show rate = (resolveTarget (table st g) d).hitRisk from d.weight_rate _]
          exact fresh_step (resolveTarget (table st g) d) (rest g) ev
        _ = rate + expectedValue ($ᵗ BitVec 256) (fun y => Pr[ev | (($ᵗ Table D) >>= fun g => rest g y false)]) := by
          rw [expectedValue_add, expectedValue_const, ← probEvent_bind_eq_expectedValue,
            probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue]
        _ ≤ rate + expectedValue ($ᵗ BitVec 256) (fun y => expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k y)) invoice) :=
          add_le_add le_rfl (expectedValue_mono _ (fun y => ih y st))
        _ = _ := by
          conv_rhs => arg 2; ext y; rw [← map_bind, expectedValue_map]; simp only [invoice_add, expectedValue_add, expectedValue_const]
          rw [expectedValue_add, expectedValue_const]

theorem from_empty {α : Type} (p : OracleComp (Blind D) α) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor g) p).run (fun _ => none, false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed g p) invoice := charged p (fun _ => none)

def probe {D : Type} (t : Test D) : OracleComp (Blind D) Unit :=
  (Blind D).query (.inl (.inr (.inr t)))

def labelTest {D : Type} (d : D) (x : Label) : Test D := .single d x

def guess {D : Type} (d : D) (value : Label) : OracleComp (Blind D) Unit :=
  probe (labelTest d value)

theorem labelTest_hit {D : Type} (d : D) (x : Label) (st : Record D) (g : Table D) :
    (labelTest d x).Hit st g ↔ (st d).isNone = true ∧ x.Matches (g d) := by
  cases hs : st d <;> simp [labelTest, Test.Hit, hs]

def test {D : Type} (q : Query) (target : Target D) : OracleComp (Blind D) (BitVec 256) :=
  (Blind D).query (.inr (q, target))

def fixedMonitor {D : Type} [DecidableEq D] (g : Table D) (residual : Hash) :
    QueryImpl (Blind D) (StateT (Record D × Bool) ProbComp)
  | .inl (.inl (.inr q)) => fun st => pure (residual q, st)
  | .inl q => records g q
  | .inr (q, target) => fun (st, bad) =>
    let y := residual q
    pure (y, st, bad || decide ((resolveTarget g target).Hit y))

end ShrincsGolfCandidate.F139_2846.BlindCore
