import ShrincsGolfCandidate.F5_2871.Digits
import ShrincsGolfCandidate.F5_2871.Requests
import ShrincsGolfCandidate.F5d.DenseGate
import ShrincsGolfCandidate.F5d.DenseFiber
import ShrincsGolfCandidate.F5d.DenseRank

/-!
# F5_2871 One-Pass WOTS+C Digest Carry on Dense Layer Labels (Radix-35 Merkle Form)

Derived from submission ecf9306b's file of the same name (Apache 2.0), with FF-GardenFn's dense layer labels
(submissions 8e750bc8 and c25fe452, Apache 2.0). Changed for the dense layer labels: the rectangle decoder (`htR`,
`htQ1`, `htLHiC`, `htLimHiC`, `carryDigit`, `carryPrefix` and their lemmas) is replaced by the ranking decoder of
`F5d.DenseFiber` and `F5d.DenseRank`; `acceptC_inj` is restated over all `extractDigitC` coordinates.
S 2843: the label count `htT l = F5d.denseT l` is mixed radix (not a power of two); `htP`, `htP_le_16` and the
bit-mask carry are replaced by the 26-bit field `F = q * T + t` with subtract/add (`carryClear`, `carrySplice`)
and the verify-side check `spliceOK`; bounds `< 2^htP l` become `< htT l`. Every other public name keeps its type and, where still true, its statement. The 256-bit fiber part
(`card_loNodeM_eq` to `card_wotsAcceptAns_le`) is unchanged.

The digest words `(lo, hi) = merkleWords ans` (`lo = w0`, `hi = (w1 & (2^58-1)) + quintOf(ans)*2^58`) are
read as one number `X = F5d.flat (lo, hi) = lo + 2^64 * hi < 35 * 2^122`. With `T = htT l` labels and
`C = layerCount l` tuples (the arithmetic is `F5d.DenseFiber`'s, the ranking `F5d.DenseRank`'s):
- valid iff `1 ≤ X ≤ T * C` (`F5d.denseValid`; `X = 0` is invalid on purpose: the all-zero answer stays invalid);
- the carried payload (label) is `t = (X - 1) % T` (`F5d.denseLabel`), the rank `r = (X - 1) / T < C`
  (`F5d.denseRank`);
- the digits are `F5d.unrank l r`, the `r`-th tuple of `(Fin w)^L` with sum `S` in the frozen rank order.

For EVERY target `t < T` the accepted `(lo, hi)` are exactly the `C` words `X = 1 + t + T * r`, `r < C`:
exact cardinality `layerCount l`, hence between `layerCount l * (64 * QUINT_PAIR_NZ)` and
`layerCount l * (64 * QUINT_PAIR_0)` accepting 256-bit oracle answers (the two bounds of the original file).
-/

namespace ShrincsGolfCandidate.F5_2871.Digits

open BigOperators Requests

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

/-- S 2843: number of labels of layer `l` (`= F5d.denseT l`, mixed radix, not a power of two). -/
def htT (l : Fin 4) : Nat := F5d.denseT l

theorem htT_pos (l : Fin 4) : 0 < htT l := F5d.denseT_pos l

theorem htT_le (l : Fin 4) : htT l ≤ 2 ^ 16 := F5d.denseT_le l

/-- S 2843: width of the carried field `F = v122 mod 2^26` of a WOTS-carried `auth[l][0]` (`F = q * T + t`). -/
def CARRY_FIELD_BITS : Nat := 26

/-! ### The ranking decoder (on `F5d.flat`, `F5d.denseValid`, `F5d.denseLabel`, `F5d.denseRank`) -/

/-- The carried payload (label): `(X - 1) % T` with `X = F5d.flat (lo, hi)`. -/
def payloadC (l : Fin 4) (lo hi : BitVec 64) : Nat :=
  F5d.denseLabel l (lo, hi)

/-- Structural validity: `1 ≤ X ≤ T * C`. -/
def wotsValidC (l : Fin 4) (lo hi : BitVec 64) : Bool :=
  F5d.denseValid l (lo, hi)

/-- All `L` digits: the tuple of rank `(X - 1) / T` on valid input, `0` on invalid input. -/
def extractDigitC (l : Fin 4) (lo hi : BitVec 64) (c : Fin (htL l)) : Nat :=
  if wotsValidC l lo hi then F5d.unrank l (F5d.denseRank l (lo, hi)) c else 0

/-- Signer-side acceptance for a target payload `t`. -/
def wotsAcceptC (l : Fin 4) (lo hi : BitVec 64) (t : Nat) : Bool :=
  wotsValidC l lo hi && decide (payloadC l lo hi = t)

/-- Answer-level validity directly on a 256-bit oracle reply (`merkleWords ans`). -/
def wotsValidAns (l : Fin 4) (ans : BitVec 256) : Bool :=
  let w := merkleWords ans
  wotsValidC l w.1 w.2

/-- Answer-level acceptance directly on a 256-bit oracle reply for target `t`. -/
def wotsAcceptAns (l : Fin 4) (ans : BitVec 256) (t : Nat) : Bool :=
  let w := merkleWords ans
  wotsAcceptC l w.1 w.2 t

theorem wotsValidC_iff (l : Fin 4) (lo hi : BitVec 64) :
    wotsValidC l lo hi = true ↔
      1 ≤ F5d.flat (lo, hi) ∧ F5d.flat (lo, hi) ≤ F5d.denseT l * layerCount l :=
  F5d.denseValid_iff l (lo, hi)

theorem wotsAcceptC_iff (l : Fin 4) (lo hi : BitVec 64) (t : Nat) :
    wotsAcceptC l lo hi t = true ↔ wotsValidC l lo hi = true ∧ payloadC l lo hi = t := by
  simp only [wotsAcceptC, Bool.and_eq_true, decide_eq_true_eq]

/-- `wotsAcceptC` is `F5d.denseAccept` on the pair. -/
theorem wotsAcceptC_eq_denseAccept (l : Fin 4) (lo hi : BitVec 64) (t : Nat) :
    wotsAcceptC l lo hi t = F5d.denseAccept l (lo, hi) t := rfl

/-- The all-zero pair is invalid (`X = 0`). -/
theorem wotsValidC_zero (l : Fin 4) : wotsValidC l 0#64 0#64 = false :=
  F5d.denseValid_zero l

theorem payloadC_lt (l : Fin 4) (lo hi : BitVec 64) : payloadC l lo hi < htT l := by
  unfold payloadC htT
  exact F5d.denseLabel_lt l (lo, hi)

theorem validC_payload_lt (l : Fin 4) (lo hi : BitVec 64) (_valid : wotsValidC l lo hi = true) :
    payloadC l lo hi < htT l :=
  payloadC_lt l lo hi

theorem validC_rank_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    F5d.denseRank l (lo, hi) < layerCount l :=
  F5d.denseRank_lt l (lo, hi) valid

theorem validC_hi_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    hi.toNat < 35 * 2 ^ 58 := by
  have hX : F5d.flat (lo, hi) < 2 ^ 64 * (35 * 2 ^ 58) :=
    calc F5d.flat (lo, hi) < 35 * 2 ^ 122 := F5d.flat_lt_of_valid l (lo, hi) valid
      _ = 2 ^ 64 * (35 * 2 ^ 58) := by norm_num
  have hdiv : F5d.flat (lo, hi) / 2 ^ 64 = hi.toNat := F5d.flat_div (lo, hi)
  rw [← hdiv]
  exact Nat.div_lt_of_lt_mul hX

theorem extractDigitC_of_valid (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true)
    (c : Fin (htL l)) : extractDigitC l lo hi c = F5d.unrank l (F5d.denseRank l (lo, hi)) c :=
  if_pos valid

theorem extractDigitC_of_invalid (l : Fin 4) (lo hi : BitVec 64) (invalid : wotsValidC l lo hi = false)
    (c : Fin (htL l)) : extractDigitC l lo hi c = 0 := by
  simp [extractDigitC, invalid]

/-! ### Carried target, clear and splice (S 2843: mixed radix on the 26-bit field `F = n.1 mod 2^26`)

The field `F = n.1.toNat % 2^26` of a carried node is `q * T + t` with label `t = F % T`. Clearing subtracts the
label (`F` becomes `q * T`), splicing adds a payload back. Verify accepts a splice only if it stays inside the
field (`spliceOK`: `F + t < 2^26`); with that check the splice gives back exactly the payload
(`carryTarget_carrySplice`). -/

/-- The carried label of a node: `(n.1 mod 2^26) mod T`. -/
def carryTarget (l : Fin 4) (n : NodeM) : Nat :=
  (n.1.toNat % 2 ^ 26) % htT l

theorem carryTarget_lt (l : Fin 4) (n : NodeM) : carryTarget l n < htT l :=
  Nat.mod_lt _ (htT_pos l)

/-- Clear the label of a node (subtract it) for canonical wire encoding. -/
def carryClear (l : Fin 4) (n : NodeM) : NodeM :=
  (n.1 - BitVec.ofNat 64 (carryTarget l n), n.2.1, n.2.2)

/-- Splice a payload `t` into a cleared node (add it). -/
def carrySplice (l : Fin 4) (n : NodeM) (t : Nat) : NodeM :=
  (n.1 + BitVec.ofNat 64 t, n.2.1, n.2.2)

/-- The verify-side splice check: the payload fits in the 26-bit field of the cleared node. -/
def spliceOK (_l : Fin 4) (n : NodeM) (t : Nat) : Bool :=
  decide (n.1.toNat % 2 ^ 26 + t < 2 ^ 26)

private theorem carryTarget_le_field (l : Fin 4) (n : NodeM) :
    carryTarget l n ≤ n.1.toNat % 2 ^ 26 := Nat.mod_le _ _

private theorem carryClear_toNat (l : Fin 4) (n : NodeM) :
    (carryClear l n).1.toNat = n.1.toNat - carryTarget l n := by
  have h1 := carryTarget_le_field l n
  have h2 : n.1.toNat % 2 ^ 26 ≤ n.1.toNat := Nat.mod_le _ _
  have hlt : carryTarget l n < 2 ^ 64 := by have := n.1.isLt; omega
  unfold carryClear
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem carryTarget_carryClear (l : Fin 4) (n : NodeM) :
    carryTarget l (carryClear l n) = 0 := by
  have h1 := carryTarget_le_field l n
  have hT := htT_pos l
  unfold carryTarget
  rw [carryClear_toNat]
  unfold carryTarget at h1 ⊢
  generalize hx : n.1.toNat = x at h1 ⊢
  have hdm := Nat.mod_add_div x (2 ^ 26)
  have hmod : (x - (x % 2 ^ 26) % htT l) % 2 ^ 26 = x % 2 ^ 26 - (x % 2 ^ 26) % htT l := by
    have he : x - (x % 2 ^ 26) % htT l = (x % 2 ^ 26 - (x % 2 ^ 26) % htT l) + 2 ^ 26 * (x / 2 ^ 26) := by omega
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt x (show 0 < 2 ^ 26 by decide); omega)]
  rw [hmod]
  exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm

theorem carrySplice_carryClear (l : Fin 4) (n : NodeM) :
    carrySplice l (carryClear l n) (carryTarget l n) = n := by
  rcases n with ⟨lo, hi, q⟩
  unfold carrySplice carryClear
  simp only [BitVec.sub_add_cancel]

/-- Splicing an in-field payload into a cleared node adds it to the field. -/
theorem carrySplice_toNat (l : Fin 4) (n : NodeM) (t : Nat)
    (hfit : spliceOK l n t = true) : (carrySplice l n t).1.toNat = n.1.toNat + t := by
  unfold spliceOK at hfit
  have hf := of_decide_eq_true hfit
  have hdm := Nat.mod_add_div n.1.toNat (2 ^ 26)
  have hq : n.1.toNat / 2 ^ 26 < 2 ^ 38 := by
    have := n.1.isLt
    exact Nat.div_lt_of_lt_mul (by omega)
  have hsum : n.1.toNat + t < 2 ^ 64 := by omega
  unfold carrySplice
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hsum]

theorem carryTarget_carrySplice (l : Fin 4) (n : NodeM) (t : Nat)
    (hclear : carryTarget l n = 0) (ht : t < htT l) (hfit : spliceOK l n t = true) :
    carryTarget l (carrySplice l n t) = t := by
  have hs := carrySplice_toNat l n t hfit
  unfold spliceOK at hfit
  have hf := of_decide_eq_true hfit
  unfold carryTarget at hclear ⊢
  rw [hs]
  have hmod : (n.1.toNat + t) % 2 ^ 26 = n.1.toNat % 2 ^ 26 + t := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show t < 2 ^ 26 by omega)]
    exact Nat.mod_eq_of_lt hf
  rw [hmod, Nat.add_mod, hclear, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht]

theorem carryClear_carrySplice (l : Fin 4) (n : NodeM) (t : Nat)
    (hclear : carryTarget l n = 0) (ht : t < htT l) (hfit : spliceOK l n t = true) :
    carryClear l (carrySplice l n t) = n := by
  have htgt := carryTarget_carrySplice l n t hclear ht hfit
  rcases n with ⟨lo, hi, q⟩
  unfold carryClear
  rw [htgt]
  simp only [carrySplice, BitVec.add_sub_cancel]

/-- A cleared node is its own clear. -/
theorem carryClear_of_cleared (l : Fin 4) (n : NodeM) (hclear : carryTarget l n = 0) :
    carryClear l n = n := by
  rcases n with ⟨lo, hi, q⟩
  unfold carryClear
  rw [hclear]
  simp

/-- The honest node passes the splice check: its own label fits in its cleared field. -/
theorem spliceOK_carryClear (l : Fin 4) (n : NodeM) :
    spliceOK l (carryClear l n) (carryTarget l n) = true := by
  have h1 := carryTarget_le_field l n
  unfold spliceOK
  apply decide_eq_true
  rw [carryClear_toNat]
  unfold carryTarget at h1 ⊢
  have hdm := Nat.mod_add_div n.1.toNat (2 ^ 26)
  have hlt := Nat.mod_lt n.1.toNat (show 0 < 2 ^ 26 by decide)
  have he : n.1.toNat - (n.1.toNat % 2 ^ 26) % htT l =
      (n.1.toNat % 2 ^ 26 - (n.1.toNat % 2 ^ 26) % htT l) + 2 ^ 26 * (n.1.toNat / 2 ^ 26) := by omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ### Digits on valid input -/

theorem extractDigitC_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true)
    (c : Fin (htL l)) : extractDigitC l lo hi c < htW l := by
  rw [extractDigitC_of_valid l lo hi valid]
  exact F5d.unrank_lt l (validC_rank_lt l lo hi valid) c

theorem extractDigitC_le_max (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true)
    (c : Fin (htL l)) : extractDigitC l lo hi c ≤ htW l - 1 := by
  have := extractDigitC_lt l lo hi valid c
  have := htW_pos l
  omega

theorem extractDigitC_sum (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    ∑ c : Fin (htL l), extractDigitC l lo hi c = htTargetSum l := by
  simp only [extractDigitC_of_valid l lo hi valid]
  exact F5d.unrank_sum l (validC_rank_lt l lo hi valid)

/-! ### Exact Bijection: Accepted `(lo, hi)` Pairs for Any Target `t < 2^P` ↔ Valid WOTS Digit Tuples -/

/-- Two pairs accepted for the same target with equal digits in every coordinate are equal
    (the rank inverse gives equal ranks, the label is the target, and `X` determines the pair). -/
theorem acceptC_inj (l : Fin 4) (t : Nat) {p q : BitVec 64 × BitVec 64}
    (hp : wotsAcceptC l p.1 p.2 t = true) (hq : wotsAcceptC l q.1 q.2 t = true)
    (hd : ∀ c : Fin (htL l), extractDigitC l p.1 p.2 c = extractDigitC l q.1 q.2 c) : p = q := by
  obtain ⟨vp, tp⟩ := (wotsAcceptC_iff l p.1 p.2 t).mp hp
  obtain ⟨vq, tq⟩ := (wotsAcceptC_iff l q.1 q.2 t).mp hq
  have hu : F5d.unrank l (F5d.denseRank l (p.1, p.2)) = F5d.unrank l (F5d.denseRank l (q.1, q.2)) := by
    funext c
    rw [← extractDigitC_of_valid l _ _ vp, ← extractDigitC_of_valid l _ _ vq]
    exact hd c
  have hr : F5d.denseRank l (p.1, p.2) = F5d.denseRank l (q.1, q.2) :=
    calc F5d.denseRank l (p.1, p.2) = F5d.rankOf l (F5d.unrank l (F5d.denseRank l (p.1, p.2))) :=
          (F5d.rankOf_unrank l (validC_rank_lt l _ _ vp)).symm
      _ = F5d.rankOf l (F5d.unrank l (F5d.denseRank l (q.1, q.2))) := by rw [hu]
      _ = F5d.denseRank l (q.1, q.2) := F5d.rankOf_unrank l (validC_rank_lt l _ _ vq)
  have hpq : ((p.1, p.2) : Node) = (q.1, q.2) :=
    F5d.dense_eq_of_label_rank (p := (p.1, p.2)) (q := (q.1, q.2)) vp vq (tp.trans tq.symm) hr
  exact Prod.ext (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)

/-- Exact acceptance count in `(BitVec 64 × BitVec 64)` for ANY target `t < T`: `layerCount l`
    (the accepted words are `X = 1 + t + T * r`, `r < C`: `F5d.card_denseAccept_eq_layerCount`). -/
theorem card_wotsAcceptC_eq_layerCount (l : Fin 4) (t : Nat) (ht : t < htT l) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => wotsAcceptC l p.1 p.2 t = true)).card =
      layerCount l := by
  exact F5d.card_denseAccept_eq_layerCount l t ht

/-! ### Exact 256-Bit Fiber Bounds Over `merkleWords : BitVec 256 → Node` (unchanged) -/

private def splitMerkle256 :
    BitVec 256 ≃ ((BitVec 64 × BitVec 58) × BitVec 6) × (BitVec 64 × BitVec 64) where
  toFun y := (((y.extractLsb' 0 64, y.extractLsb' 64 58), y.extractLsb' 122 6),
    (y.extractLsb' 128 64, y.extractLsb' 192 64))
  invFun p := (p.2.2 ++ p.2.1) ++ ((p.1.2 ++ p.1.1.2) ++ p.1.1.1)
  left_inv y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h1 : i < 128
    · rw [if_pos h1, BitVec.getLsbD_append]
      by_cases h2 : i < 64
      · rw [if_pos h2, BitVec.getLsbD_extractLsb']; simp [h2]
      · rw [if_neg h2, BitVec.getLsbD_append]
        by_cases h3 : i - 64 < 58
        · rw [if_pos h3, BitVec.getLsbD_extractLsb']
          have h4 : 64 + (i - 64) = i := by omega
          simp [h3, h4]
        · rw [if_neg h3, BitVec.getLsbD_extractLsb']
          have h4 : i - 64 - 58 < 6 := by omega
          have h5 : 122 + (i - 64 - 58) = i := by omega
          simp [h4, h5]
    · rw [if_neg h1, BitVec.getLsbD_append]
      by_cases h2 : i - 128 < 64
      · rw [if_pos h2, BitVec.getLsbD_extractLsb']
        have h4 : 128 + (i - 128) = i := by omega
        simp [h2, h4]
      · rw [if_neg h2, BitVec.getLsbD_extractLsb']
        have h3 : i - 128 - 64 < 64 := by omega
        have h4 : 192 + (i - 128 - 64) = i := by omega
        simp [h3, h4]
  right_inv p := by
    rcases p with ⟨⟨⟨a, b⟩, pad⟩, ⟨c, d⟩⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) (Prod.ext ?_ ?_)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
      rw [BitVec.getLsbD_append, if_pos (by omega : i < 128), BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)), Nat.add_sub_cancel_left,
        BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_pos (by omega : 122 + i < 128),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (122 + i < 64)),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (122 + i - 64 < 58))]
      have : 122 + i - 64 - 58 = i := by omega
      rw [this]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)),
        Nat.add_sub_cancel_left, BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i < 128)),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i - 128 < 64))]
      have : 192 + i - 128 - 64 = i := by omega
      rw [this]

/-- Exact fiber size of `loNodeM : BitVec 256 → NodeM` at `target`. -/
theorem card_loNodeM_eq (target : NodeM) :
    (Finset.univ.filter (fun x : BitVec 256 => loNodeM x = target)).card =
      64 * (if target.2.2.val < 11 then QUINT_PAIR_0 else QUINT_PAIR_NZ) := by
  have hbij :
      (Finset.univ.filter (fun y : BitVec 256 => loNodeM y = target)).card =
      ((Finset.univ.filter (fun p : (BitVec 64 × BitVec 58) × BitVec 6 => p.1 = (target.1, target.2.1))) ×ˢ
       (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
         (q.1.toNat % 35 + 16 * (q.2.toNat % 35)) % 35 = target.2.2.val))).card := by
    refine Finset.card_bij (fun y _ => splitMerkle256 y)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          loNodeM, quintOf, splitMerkle256, Prod.ext_iff, Fin.ext_iff] at hy ⊢
        exact ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩)
      (fun _ _ _ _ h => splitMerkle256.injective h)
      (fun z hz => ⟨splitMerkle256.symm z, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
        have hs := splitMerkle256.apply_symm_apply z
        have h1 : (splitMerkle256.symm z).extractLsb' 0 64 = z.1.1.1 := congrArg (fun u => u.1.1.1) hs
        have h2 : (splitMerkle256.symm z).extractLsb' 64 58 = z.1.1.2 := congrArg (fun u => u.1.1.2) hs
        have h3 : (splitMerkle256.symm z).extractLsb' 128 64 = z.2.1 := congrArg (fun u => u.2.1) hs
        have h4 : (splitMerkle256.symm z).extractLsb' 192 64 = z.2.2 := congrArg (fun u => u.2.2) hs
        simp only [loNodeM, quintOf, h1, h2, h3, h4, Prod.ext_iff, Fin.ext_iff] at hz ⊢
        exact ⟨hz.1.1, hz.1.2, hz.2⟩, splitMerkle256.apply_symm_apply z⟩)
  rw [hbij, Finset.card_product, card_bv64_pair_quint target.2.2]
  have hlow : (Finset.univ.filter (fun p : (BitVec 64 × BitVec 58) × BitVec 6 => p.1 = (target.1, target.2.1))).card = 64 := by
    rw [show Finset.univ.filter (fun p : (BitVec 64 × BitVec 58) × BitVec 6 => p.1 = (target.1, target.2.1)) =
        ({(target.1, target.2.1)} : Finset (BitVec 64 × BitVec 58)) ×ˢ (Finset.univ : Finset (BitVec 6)) by
      ext ⟨a, b⟩; simp [eq_comm]]
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    let e : BitVec 6 ≃ Fin (2 ^ 6) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]
    decide
  rw [hlow]

/-- Unpack any Merkle-form `p : Node` with `p.2.toNat < 35 * 2^58` back to its unique `NodeM`. -/
def unpackNodeM (p : Node) (h : p.2.toNat < 35 * 2 ^ 58) : NodeM :=
  (p.1, p.2.extractLsb' 0 58, ⟨p.2.toNat / 2 ^ 58, by omega⟩)

theorem packNodeM_unpackNodeM (p : Node) (h : p.2.toNat < 35 * 2 ^ 58) :
    packNodeM (unpackNodeM p h) = p := by
  unfold packNodeM unpackNodeM
  refine Prod.ext rfl ?_
  apply BitVec.eq_of_toNat_eq
  have h1 := packNodeM_snd_toNat (p.1, p.2.extractLsb' 0 58, ⟨p.2.toNat / 2 ^ 58, by omega⟩)
  unfold packNodeM at h1
  dsimp only at h1 ⊢
  rw [h1, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mul_comm, add_comm]
  exact Nat.div_add_mod p.2.toNat (2 ^ 58)

private theorem card_wotsAcceptAns_eq_sum (l : Fin 4) (t : Nat) :
    (Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)).card =
      ∑ p ∈ Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true),
        (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card := by
  have hmaps : Set.MapsTo merkleWords
      (↑(Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)))
      (↑(Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true))) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    unfold wotsAcceptAns at hx
    exact hx
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter] at hp
  have hacc : wotsAcceptC l p.1 p.2 t = true := hp.2
  apply congrArg Finset.card
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  constructor
  · intro h; exact ⟨Finset.mem_univ _, h.2⟩
  · intro h
    refine ⟨⟨Finset.mem_univ _, ?_⟩, h.2⟩
    unfold wotsAcceptAns; rw [h.2]; exact hacc

private theorem card_merkleWords_fiber (l : Fin 4) (p : Node) (hvalid : wotsValidC l p.1 p.2 = true) :
    (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card =
      if (unpackNodeM p (validC_hi_lt l p.1 p.2 hvalid)).2.2.val < 11 then
        64 * QUINT_PAIR_0 else 64 * QUINT_PAIR_NZ := by
  let hlt35 := validC_hi_lt l p.1 p.2 hvalid
  let m : NodeM := unpackNodeM p hlt35
  have heq : (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)) =
      Finset.univ.filter (fun x : BitVec 256 => loNodeM x = m) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold merkleWords
    constructor
    · intro h; exact packNodeM_injective (h.trans (packNodeM_unpackNodeM p hlt35).symm)
    · intro h; rw [h]; exact packNodeM_unpackNodeM p hlt35
  rw [heq, card_loNodeM_eq m]
  split_ifs <;> rfl

set_option linter.constructorNameAsVariable false in
/-- Lower bound on 256-bit oracle replies accepting for ANY target `t < T`:
    at least `layerCount l * (64 * QUINT_PAIR_NZ)` (within `2^-128` of `layerCount l / (35 * 2^122)`). -/
theorem card_wotsAcceptAns_ge (l : Fin 4) (t : Nat) (ht : t < htT l) :
    layerCount l * (64 * QUINT_PAIR_NZ) ≤
      (Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)).card := by
  let S := Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true)
  have hS : S.card = layerCount l := card_wotsAcceptC_eq_layerCount l t ht
  rw [card_wotsAcceptAns_eq_sum l t]
  calc layerCount l * (64 * QUINT_PAIR_NZ)
      = ∑ _p ∈ S, (64 * QUINT_PAIR_NZ) := by rw [Finset.sum_const, smul_eq_mul, hS]
    _ ≤ ∑ p ∈ S, (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card := by
        refine Finset.sum_le_sum fun p hp => ?_
        dsimp only [S] at hp
        rw [Finset.mem_filter] at hp
        have hvalid : wotsValidC l p.1 p.2 = true := (Bool.and_eq_true _ _ |>.mp hp.2).1
        rw [card_merkleWords_fiber l p hvalid]
        split_ifs
        · exact Nat.mul_le_mul_left 64 (by unfold QUINT_PAIR_0 QUINT_PAIR_NZ; omega)
        · exact le_rfl

set_option linter.constructorNameAsVariable false in
/-- Upper bound on 256-bit oracle replies accepting for ANY target `t < T`:
    at most `layerCount l * (64 * QUINT_PAIR_0)`. -/
theorem card_wotsAcceptAns_le (l : Fin 4) (t : Nat) (ht : t < htT l) :
    (Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)).card ≤
      layerCount l * (64 * QUINT_PAIR_0) := by
  let S := Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true)
  have hS : S.card = layerCount l := card_wotsAcceptC_eq_layerCount l t ht
  rw [card_wotsAcceptAns_eq_sum l t]
  calc ∑ p ∈ S, (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card
      ≤ ∑ _p ∈ S, (64 * QUINT_PAIR_0) := by
        refine Finset.sum_le_sum fun p hp => ?_
        dsimp only [S] at hp
        rw [Finset.mem_filter] at hp
        have hvalid : wotsValidC l p.1 p.2 = true := (Bool.and_eq_true _ _ |>.mp hp.2).1
        rw [card_merkleWords_fiber l p hvalid]
        split_ifs
        · exact le_rfl
        · exact Nat.mul_le_mul_left 64 (by unfold QUINT_PAIR_0 QUINT_PAIR_NZ; omega)
    _ = layerCount l * (64 * QUINT_PAIR_0) := by rw [Finset.sum_const, smul_eq_mul, hS]

end ShrincsGolfCandidate.F5_2871.Digits

#print axioms ShrincsGolfCandidate.F5_2871.Digits.acceptC_inj
#print axioms ShrincsGolfCandidate.F5_2871.Digits.card_wotsAcceptC_eq_layerCount
#print axioms ShrincsGolfCandidate.F5_2871.Digits.card_wotsAcceptAns_ge
#print axioms ShrincsGolfCandidate.F5_2871.Digits.card_wotsAcceptAns_le
