import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Codebook
import ShrincsGolfCandidate.Cubic3S.Security.HitMult4

/-!
# Cubic3S Track S1: Per-Site Point Masses & `WaveDKernel` Table (`SiteMass.lean`)

Instantiates the 64-bit FRAC point masses (`HitMult4`) and `WaveDKernel` per-tag cost table
at FROZEN `C2+` (`S = 2,851 B`):
- `step1NodeOf x = g` w.p. `≤ 1/(141·2^121) + 2^-185` (`M_1 = 141·2^121`);
- `chainNodeOf x = g` w.p. `≤ 1/(134·2^121) + 2^-185` (`M_c = 134·2^121`);
- `merkleNodeOf x = g` w.p. `≤ 1/(134·2^120) + 2^-184` (`M_a = 134·2^120`);
- `pkRootOf x = g`, `x[0..127] = g`, `x[128..255] = g` w.p. `≤ 2^-128`;
- `decodeHWots l hl x = some d` w.p. `≤ htFiber l / 2^256 ≤ MAX_HT_FIBER / 2^256`;
- `decodeHMsg x = some out` w.p. `= (T_GATE * Q2_HMSG * Q3_HMSG) / 2^256`;
- Every non-`H_msg` tag (including merged `H_wots` with `Mroot = M_a^2` and 1-block `EXT-PAD`
  `H_wots_pk` with `(2^128)^2 = 2^256 ≥ M_a^2`) satisfies `tagCost widthsCubic3S t + 2^-182 ≤ c`
  where `c = 2/M_c + 2^-179 = (2^58 + 67) / (67·2^179)`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.SiteMass

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Security.HitMult4
open ShrincsGolfCandidate.Lib.Kernel
open scoped ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

/-! ### 1. Exact FRAC & Seed Point Masses -/

/-- **Step-1 slot** (`M_1 = 141·2^121`): `≤ 1/(141·2^121) + 2^-185`. -/
theorem probEvent_uniform_step1NodeOf_le (g : Node) :
    Pr[fun x : BitVec 256 => step1NodeOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (141 * 2 ^ 121) + fr 1 (2 ^ 185) := by
  apply frac_mass_le 141 (by norm_num) (by norm_num) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx
  exact frac_red_fields 141 121 x _ (step1NodeOf_toNat x)

/-- **Chain node** (`M_c = 134·2^121`): `≤ 1/(134·2^121) + 2^-185`. -/
theorem probEvent_uniform_chainNodeOf_le (g : Node) :
    Pr[fun x : BitVec 256 => chainNodeOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (134 * 2 ^ 121) + fr 1 (2 ^ 185) := by
  apply frac_mass_le 134 (by norm_num) (by norm_num) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx
  exact frac_red_fields 134 121 x _ (chainNodeOf_toNat x)

/-- **Merkle node** (`M_a = 134·2^120`): `≤ 1/(134·2^120) + 2^-184`. -/
theorem probEvent_uniform_merkleNodeOf_le (g : Node) :
    Pr[fun x : BitVec 256 => merkleNodeOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (134 * 2 ^ 120) + fr 1 (2 ^ 184) := by
  apply frac_mass_le 134 (by norm_num) (by norm_num) 120 8 rfl (g.toNat % 2 ^ 120) (g.toNat / 2 ^ 120)
  intro x hx; subst hx
  exact frac_red_fields 134 120 x _ (merkleNodeOf_toNat x)

/-- **Top root = PK** (`ans[0..127]`): `≤ 2^-128`. -/
theorem probEvent_uniform_pkRootOf_le (g : PublicKey) :
    Pr[fun x : BitVec 256 => pkRootOf x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (2 ^ 128) := by
  apply probEvent_uniform_lowBits_le 128 128 rfl g.toNat
  intro x hx; subst hx
  simp [pkRootOf]

/-- **Low 128-bit PRF seed half** (`ans[0..127]`): `≤ 2^-128`. -/
theorem probEvent_uniform_seedLo_le (g : BitVec 128) :
    Pr[fun x : BitVec 256 => x.extractLsb' 0 128 = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (2 ^ 128) :=
  probEvent_uniform_pkRootOf_le g

/-- **High 128-bit PRF seed half** (`ans[128..255]`): `≤ 2^-128`. -/
theorem probEvent_uniform_seedHi_le (g : BitVec 128) :
    Pr[fun x : BitVec 256 => x.extractLsb' 128 128 = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr 1 (2 ^ 128) := by
  refine (probEvent_uniform_toNat_le 256 (fun n => True ∧ n / 2 ^ 128 = g.toNat) _ ?_).trans ?_
  · intro x hx; subst hx
    refine ⟨trivial, ?_⟩
    rw [toNat_extract, Nat.mod_eq_of_lt]
    exact Nat.div_lt_of_lt_mul (by
      have hxlt := x.isLt
      have : 2 ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
      omega)
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 128) (fun _ => True) (fun m => m = g.toNat) (2 ^ 128)
    rw [h256, hc, card_true]
    have h1 := card_filter_eq_le (2 ^ 128) g.toNat
    have hcard : 2 ^ 128 * ((Finset.range (2 ^ 128)).filter (fun m => m = g.toNat)).card ≤ 2 ^ 128 := by
      calc _ ≤ 2 ^ 128 * 1 := Nat.mul_le_mul_left _ h1
        _ = 2 ^ 128 := Nat.mul_one _
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ hcard)).trans ?_
    apply fr_le_fr (by positivity) (by positivity)
    rw [one_mul]

/-! ### 2. Exact `H_wots` & `H_msg` Constant-Fiber Point Masses -/

/-- Exact preimage bijection for `decodeHWots l hl` at any valid codeword `d`. -/
def wotsPreimageEquiv (l : Nat) (hl : l < D_LAYERS) (d : WotsDigits l) (hd : ValidWots l d) :
    {a : BitVec 256 // decodeHWots l a = some d} ≃ WotsFiber l where
  toFun s := (wotsAcceptEquiv l hl ⟨s.1, by simp [s.2]⟩).2
  invFun f :=
    let s := (wotsAcceptEquiv l hl).symm (⟨d, hd⟩, f)
    ⟨s.1, by
      have h := wotsAcceptEquiv_fst l hl s
      simp only [s, Equiv.apply_symm_apply] at h
      exact h⟩
  left_inv s := by
    apply Subtype.ext
    have hfst : (wotsAcceptEquiv l hl ⟨s.1, by simp [s.2]⟩).1 = ⟨d, hd⟩ :=
      Subtype.ext (Option.some.inj ((wotsAcceptEquiv_fst l hl ⟨s.1, by simp [s.2]⟩).symm.trans s.2))
    have hpair : (⟨d, hd⟩, (wotsAcceptEquiv l hl ⟨s.1, by simp [s.2]⟩).2) =
        wotsAcceptEquiv l hl ⟨s.1, by simp [s.2]⟩ := Prod.ext hfst.symm rfl
    dsimp only
    rw [hpair, Equiv.symm_apply_apply]
  right_inv f := by
    dsimp only
    have hsub : (⟨((wotsAcceptEquiv l hl).symm (⟨d, hd⟩, f)).1,
        by simp [((wotsAcceptEquiv l hl).symm (⟨d, hd⟩, f)).2]⟩ :
        {a : BitVec 256 // (decodeHWots l a).isSome}) =
        (wotsAcceptEquiv l hl).symm (⟨d, hd⟩, f) := Subtype.ext rfl
    rw [hsub, Equiv.apply_symm_apply]

theorem card_decodeHWots_preimage (l : Nat) (hl : l < D_LAYERS) (d : WotsDigits l)
    (hd : ValidWots l d) :
    Fintype.card {a : BitVec 256 // decodeHWots l a = some d} = htFiber l := by
  rw [Fintype.card_congr (wotsPreimageEquiv l hl d hd)]
  simp only [WotsFiber, Fintype.card_prod, Fintype.card_fin, htFiber]
  ring

theorem probEvent_uniform_decodeHWots_le (l : Nat) (hl : l < D_LAYERS) (d : WotsDigits l) :
    Pr[fun x : BitVec 256 => decodeHWots l x = some d |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr (htFiber l) (2 ^ 256) := by
  classical
  by_cases hd : ValidWots l d
  · rw [probEvent_uniform_card_eq, card_decodeHWots_preimage l hl d hd]
  · have hemp : ∀ x : BitVec 256, decodeHWots l x ≠ some d := by
      intro x hx
      have hs : (decodeHWots l x).isSome := by simp [hx]
      have h1 := wotsAcceptEquiv_fst l hl ⟨x, hs⟩
      rw [hx] at h1
      have hdeq : d = (wotsAcceptEquiv l hl ⟨x, hs⟩).1.1 := Option.some.inj h1
      exact hd (hdeq ▸ (wotsAcceptEquiv l hl ⟨x, hs⟩).1.2)
    have hzero : Pr[fun x : BitVec 256 => decodeHWots l x = some d |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 0 := by
      rw [probEvent_uniform_card_eq]
      have hc : Fintype.card {x : BitVec 256 // decodeHWots l x = some d} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨x, hx⟩ => absurd hx (hemp x)⟩
      simp [hc, fr]
    rw [hzero]
    exact bot_le

/-- Maximum `H_wots` single-codeword fiber across all `4` hypertree layers. -/
def MAX_HT_FIBER : Nat :=
  max (htFiber 0) (max (htFiber 1) (max (htFiber 2) (htFiber 3)))

theorem htFiber_le_max (l : Nat) (hl : l < D_LAYERS) : htFiber l ≤ MAX_HT_FIBER := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> unfold MAX_HT_FIBER <;> omega

theorem probEvent_uniform_decodeHWots_le_max (l : Nat) (hl : l < D_LAYERS) (d : WotsDigits l) :
    Pr[fun x : BitVec 256 => decodeHWots l x = some d |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr MAX_HT_FIBER (2 ^ 256) :=
  (probEvent_uniform_decodeHWots_le l hl d).trans
    (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ (htFiber_le_max l hl)))

/-- Exact preimage bijection for `decodeHMsg` at any `HMsgOut`. -/
def hmsgPreimageEquiv (out : HMsgOut) :
    {a : BitVec 256 // decodeHMsg a = some out} ≃ HMsgFiber where
  toFun s := (hmsgAcceptEquiv ⟨s.1, by simp [s.2]⟩).2
  invFun f :=
    let s := hmsgAcceptEquiv.symm (out, f)
    ⟨s.1, by
      have h := hmsgAcceptEquiv_fst s
      simp only [s, Equiv.apply_symm_apply] at h
      exact h⟩
  left_inv s := by
    apply Subtype.ext
    have hfst : (hmsgAcceptEquiv ⟨s.1, by simp [s.2]⟩).1 = out :=
      Option.some.inj ((hmsgAcceptEquiv_fst ⟨s.1, by simp [s.2]⟩).symm.trans s.2)
    have hpair : (out, (hmsgAcceptEquiv ⟨s.1, by simp [s.2]⟩).2) =
        hmsgAcceptEquiv ⟨s.1, by simp [s.2]⟩ := Prod.ext hfst.symm rfl
    dsimp only
    rw [hpair, Equiv.symm_apply_apply]
  right_inv f := by
    dsimp only
    have hsub : (⟨(hmsgAcceptEquiv.symm (out, f)).1,
        by simp [(hmsgAcceptEquiv.symm (out, f)).2]⟩ :
        {a : BitVec 256 // (decodeHMsg a).isSome}) =
        hmsgAcceptEquiv.symm (out, f) := Subtype.ext rfl
    rw [hsub, Equiv.apply_symm_apply]

theorem card_decodeHMsg_preimage (out : HMsgOut) :
    Fintype.card {a : BitVec 256 // decodeHMsg a = some out} = T_GATE * Q2_HMSG * Q3_HMSG := by
  rw [Fintype.card_congr (hmsgPreimageEquiv out)]
  simp only [HMsgFiber, Fintype.card_prod, Fintype.card_fin]
  ring

theorem probEvent_uniform_decodeHMsg_eq (out : HMsgOut) :
    Pr[fun x : BitVec 256 => decodeHMsg x = some out |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      fr (T_GATE * Q2_HMSG * Q3_HMSG) (2 ^ 256) := by
  classical
  rw [probEvent_uniform_card_eq, card_decodeHMsg_preimage out]

/-! ### 3. The Frozen `C2+` Per-Tag Table at `c − 2^-182` -/

/-- `c = 2/M_c + 2^-179 = (2^58 + 67) / (67·2^179)`. -/
def cNum : ℕ := 2 ^ 58 + 67
def cDen : ℕ := 67 * 2 ^ 179

theorem c_eq : (cNum : ℝ) / cDen = 2 / (134 * 2 ^ 121) + 1 / 2 ^ 179 := by
  unfold cNum cDen; push_cast; norm_num

/-- Frozen `C2+` widths:
    - `M_c = 134·2^121`, `M_a = 134·2^120`, `M_1 = 141·2^121`
    - `M_s = M_pk = M_prf = 2^128`
    - Merged `H_wots` takes two Merkle-width children (`M_root = M_a^2`), hit `MAX_HT_FIBER / 2^256`. -/
def widthsCubic3S : Widths where
  Mc := M_CHAIN
  Ma := M_MERKLE
  Ms := 2 ^ 128
  M1 := M_STEP1
  Mpk := 2 ^ 128
  Mroot := M_MERKLE ^ 2
  Mprf := 2 ^ 128
  hitNum := MAX_HT_FIBER
  hitDen := 2 ^ 256

theorem widthsCubic3S_pos : widthsCubic3S.Pos := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [widthsCubic3S, M_CHAIN, M_MERKLE, M_STEP1, FRAC_HI, STEP1_HI,
      CHAIN_LO_BITS, MERKLE_LO_BITS, STEP1_LO_BITS]

/-- **Tag table** (one kernel `decide`): every non-`H_msg` tag costs `≤ c − 2^-182 = (2^61 + 469)/(67·2^182)`. -/
theorem tableCubic3S : tableCheck widthsCubic3S (2 ^ 61 + 469) (67 * 2 ^ 182) = true := by
  decide

theorem slack_eq : fr (2 ^ 61 + 469) (67 * 2 ^ 182) + fr 1 (2 ^ 182) = fr cNum cDen := by
  rw [fr_add (by norm_num) (by norm_num)]
  unfold fr cNum cDen
  rw [ENNReal.div_eq_div_iff (by norm_num) (by simp) (by norm_num) (by simp)]
  norm_num

/-- Every non-`H_msg` tag costs `≤ c − 2^-182`. -/
theorem stepCostCubic3S (t : Tag) : tagCost widthsCubic3S t ≤ fr (2 ^ 61 + 469) (67 * 2 ^ 182) :=
  tagCost_le widthsCubic3S_pos (by norm_num) tableCubic3S t

/-- **Per-tag cost with FRAC bias slack**: `tagCost t + 2^-182 ≤ c`. -/
theorem stepCostCubic3S_biased (t : Tag) : tagCost widthsCubic3S t + fr 1 (2 ^ 182) ≤ fr cNum cDen := by
  rw [← slack_eq]
  exact add_le_add (stepCostCubic3S t) le_rfl

/-- `EXT-PAD` 1-block `H_wots_pk` (`L3`, `leaf ≥ 480`): two 128-bit seeds `(s0, s1)` → `merkleNodeOf`
    has pair-guess mass `1/2^256 ≤ 1/M_a^2`, so its cost is bounded by `.merkle`. -/
theorem extPad_pair_le_merkle :
    fr 1 (2 ^ 256) + fr 1 M_MERKLE ≤ tagCost widthsCubic3S .merkle := by
  simp only [tagCost, widthsCubic3S, Widths.pairDen]
  refine add_le_add ?_ le_rfl
  apply fr_le_fr (by positivity) (by
    unfold M_CHAIN M_MERKLE FRAC_HI CHAIN_LO_BITS MERKLE_LO_BITS; positivity)
  rw [one_mul, one_mul]
  unfold M_CHAIN M_MERKLE FRAC_HI CHAIN_LO_BITS MERKLE_LO_BITS
  decide

theorem extPad_row_le :
    fr 1 (2 ^ 256) + fr 1 M_MERKLE + fr 1 (2 ^ 182) ≤ fr cNum cDen :=
  (add_le_add extPad_pair_le_merkle le_rfl).trans (stepCostCubic3S_biased .merkle)

/-- `H_wots` row at any layer `l < 4` with its exact `htFiber l`. -/
theorem hWots_layer_row_le (l : Nat) (hl : l < D_LAYERS) :
    fr 1 (M_MERKLE ^ 2) + fr (htFiber l) (2 ^ 256) + fr 1 (2 ^ 182) ≤ fr cNum cDen := by
  have h1 : fr 1 (M_MERKLE ^ 2) + fr (htFiber l) (2 ^ 256) ≤ tagCost widthsCubic3S .hWots := by
    simp only [tagCost, widthsCubic3S]
    exact add_le_add le_rfl
      (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ (htFiber_le_max l hl)))
  exact (add_le_add h1 le_rfl).trans (stepCostCubic3S_biased .hWots)

/-- Merkle-type node `lo + hi·2^120`, `hi = w2 % 134`: point mass `1/M_a + 2^-184`. -/
theorem merkle_bias_eq :
    (1 / 2 ^ 120 : ℝ) * (1 / 134 + 1 / 2 ^ 64) = 1 / (134 * 2 ^ 120) + 1 / 2 ^ 184 := by norm_num

/-- Chain node `lo + hi·2^121`, `hi = w2 % 134`: point mass `1/M_c + 2^-185`. -/
theorem chain_bias_eq :
    (1 / 2 ^ 121 : ℝ) * (1 / 134 + 1 / 2 ^ 64) = 1 / (134 * 2 ^ 121) + 1 / 2 ^ 185 := by norm_num

/-- Step-1 node `lo + hi·2^121`, `hi = w2 % 141`: point mass `1/M_1 + 2^-185`. -/
theorem step1_bias_eq :
    (1 / 2 ^ 121 : ℝ) * (1 / 141 + 1 / 2 ^ 64) = 1 / (141 * 2 ^ 121) + 1 / 2 ^ 185 := by norm_num

/-- A pair guess of two biased values (`a, b ≤ 1/4`, bias `ε ≤ 2^-184`) gains at most `ε`, so a row
    (at most two reduced values) gains at most `3·2^-184 < 2^-182`. -/
theorem pair_bias_le {a b ε : ℝ} (ha1 : a ≤ 1 / 4) (hb1 : b ≤ 1 / 4)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2 ^ 184) : (a + ε) * (b + ε) ≤ a * b + ε := by
  have h4 : ε ≤ 1 / 4 := hε1.trans (by norm_num)
  have h := mul_le_mul_of_nonneg_left (show a + b + ε ≤ 1 by linarith) hε
  nlinarith

theorem row_bias_lt : 3 * (1 / 2 ^ 184 : ℝ) < 1 / 2 ^ 182 := by norm_num

end ShrincsGolfCandidate.Cubic3S.Security.SiteMass
