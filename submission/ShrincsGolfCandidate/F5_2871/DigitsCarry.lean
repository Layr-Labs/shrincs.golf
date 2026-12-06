import ShrincsGolfCandidate.F5_2871.Digits
import ShrincsGolfCandidate.F5_2871.Requests
import ShrincsGolfCandidate.F5_2871.UnrankL

/-!
# F5_2871 One-Pass WOTS+C Digest Carry (PR #291, Radix-5 Merkle Form)

n2850 (ercument 2,854 tree, C3 + n2851 Radix-19): every layer carries a payload `t < T_l` in the node field
`X = hi59 >>> 32` (X-form carry), and every layer decodes by rank (n2868 a1, extended to layers 0·1 in n2850):
`v = lo + 2^64·hi`, `t = v mod T`, digits `unrankL (v / T)`, valid iff `v / T < layerCount`;
`T = ⌊19·2^123 / N⌋ = 46,611 / 46,611 / 40,393 / 33,093` (`S = 508 / 508 / 624 / 834`).

The n2852 rational split of layers 0·1 (`R = ⌊2^64 / 43^11⌋ = 19`, `Q1 = ⌊19·2^59 / 43^10⌋ = 506`, `T = 9,614`) is
no longer used by the specification; `htR`, `htQ1`, `htLimHiC`, `carryDigit`, `carryPrefix` stay as definitions
(the machine's rodata `HT_PARAMS` still names them).

For EVERY target `t < T_l`, the accepted `(lo, hi)` set has exact cardinality `layerCount l`,
giving at least `layerCount l * (32 * QUINT_PAIR_NZ)` accepting 256-bit oracle answers.

Radix-19 node form adapted from dadon's promoted submission b2fc7259 (n2851: `NodeM = 19·2^123`, the
carry field `X` is the top 27 bits of `hi59`).
-/

namespace ShrincsGolfCandidate.F5_2871.Digits

open BigOperators Requests

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

/-- Quotient radix of the first digest word: `t = q0 + R * q1` with `q0 < R`. -/
def htR : Fin 4 → Nat
  | ⟨0, _⟩ => 19
  | ⟨1, _⟩ => 19
  | ⟨2, _⟩ => 64
  | _ => 512

/-- High-word quotient bound (`⌊19·2^59 / w^lHiC⌋` on layers 0·1; layers 2·3 do not use it). -/
def htQ1 : Fin 4 → Nat
  | ⟨0, _⟩ => 506
  | ⟨1, _⟩ => 506
  | ⟨2, _⟩ => 64
  | _ => 4

/-- The 2,854 power-of-2 payload widths `[13, 13, 12, 11]` (no longer the carry width; see `htT`). -/
def htP : Fin 4 → Nat
  | ⟨0, _⟩ => 13
  | ⟨1, _⟩ => 13
  | ⟨2, _⟩ => 12
  | _ => 11

theorem htR_pos (l : Fin 4) : 0 < htR l := by fin_cases l <;> decide
theorem htQ1_pos (l : Fin 4) : 0 < htQ1 l := by fin_cases l <;> decide

/-- Explicit digits stored in the second word (`L - lLo - 1`). -/
def htLHiC (l : Fin 4) : Nat := htLHi l - 1

def htLimHiC (l : Fin 4) : Nat := htW l ^ htLHiC l

theorem htLHi_pos (l : Fin 4) : 1 ≤ htLHi l := by fin_cases l <;> decide

theorem htL_eq (l : Fin 4) : htL l = htLLo l + htLHiC l + 1 := by
  unfold htL htLHiC; have := htLHi_pos l; omega

theorem limLo_payload (l : Fin 4) : htLimLo l * htR l ≤ 2 ^ 64 := by
  fin_cases l <;> decide

/-- Layers 0·1 only (n2851: `53^10 · 64 > 19 · 2^59`; layers 2·3 decode by rank and never use `htQ1`). -/
theorem limHiC_payload5 (l : Fin 4) (hl : l.val < 2) : htLimHiC l * htQ1 l ≤ 19 * 2 ^ 59 := by
  fin_cases l
  · decide
  · decide
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)

theorem limHiC_payload (l : Fin 4) : htLimHiC l * htQ1 l ≤ 2 ^ 64 := by
  fin_cases l <;> decide

theorem htLimHiC_pos (l : Fin 4) : 0 < htLimHiC l := by
  unfold htLimHiC; exact Nat.pos_of_ne_zero (pow_ne_zero _ (htW_pos l).ne')

/-- Carried target radix `T_l = ⌊19·2^123 / N_l⌋` (rank form on every layer, n2850). -/
def htT : Fin 4 → Nat
  | ⟨0, _⟩ => 46611 | ⟨1, _⟩ => 46611 | ⟨2, _⟩ => 40393 | _ => 33093

theorem htT_pos (l : Fin 4) : 0 < htT l := by fin_cases l <;> decide

theorem htT_lt (l : Fin 4) : htT l < 2 ^ 16 := by fin_cases l <;> decide

theorem htT_mul_layerCount (l : Fin 4) : htT l * layerCount l ≤ 19 * 2 ^ 123 := by
  fin_cases l <;> decide

/-- The digest value `lo + 2^64·hi`. -/
def rankV (lo hi : BitVec 64) : Nat := lo.toNat + 2 ^ 64 * hi.toNat

/-- Explicit digit `c` (for `c < L - 1`). -/
def carryDigit (l : Fin 4) (lo hi : BitVec 64) (c : Nat) : Nat :=
  if c < htLLo l then baseWDigit (htW l) (lo.toNat % htLimLo l) c
  else baseWDigit (htW l) (hi.toNat % htLimHiC l) (c - htLLo l)

/-- Sum of the `L - 1` explicit digits. -/
def carryPrefix (l : Fin 4) (lo hi : BitVec 64) : Nat :=
  ∑ c ∈ Finset.range (htL l - 1), carryDigit l lo hi c

/-- The carried payload `rankV % T_l` (all layers). -/
def payloadC (l : Fin 4) (lo hi : BitVec 64) : Nat :=
  rankV lo hi % htT l

/-- Structural validity `rankV / T_l < layerCount l` (all layers). -/
def wotsValidC (l : Fin 4) (lo hi : BitVec 64) : Bool :=
  decide (rankV lo hi / htT l < layerCount l)

/-- All `L` digits, rank-unranked (all layers). -/
def extractDigitC (l : Fin 4) (lo hi : BitVec 64) (c : Fin (htL l)) : Nat :=
  UnrankL.unrankL l (rankV lo hi / htT l) c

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

/-- Node carry field (all layers): the top 27 bits of `nodeM123`, i.e. `hi59 >>> 32`. -/
def carryX (n : NodeM) : Nat := n.2.1.toNat / 2 ^ 32

/-- Carried target extracted from `auth[l][0]`. -/
def carryTarget (l : Fin 4) (n : NodeM) : Nat :=
  carryX n % htT l

/-- Clear the carried residue of a `NodeM` for canonical wire encoding. -/
def carryClear (l : Fin 4) (n : NodeM) : NodeM :=
  (n.1, n.2.1 - BitVec.ofNat 59 (carryX n % htT l * 2 ^ 32), n.2.2)

/-- Splice a carried payload `t` back into a cleared `NodeM`. -/
def carrySplice (l : Fin 4) (n : NodeM) (t : Nat) : NodeM :=
  (n.1, n.2.1 + BitVec.ofNat 59 (t % htT l * 2 ^ 32), n.2.2)

/-- Verifier condition (all layers): the spliced field must not overflow 27 bits. -/
def carryFits (l : Fin 4) (n : NodeM) (t : Nat) : Bool :=
  decide (carryX n + t % htT l < 2 ^ 27)

theorem htP_le_14 (l : Fin 4) : htP l ≤ 14 := by fin_cases l <;> decide

private theorem carryX_lt (n : NodeM) : carryX n < 2 ^ 27 := by
  unfold carryX
  have hpow : 2 ^ 59 = 2 ^ 32 * 2 ^ 27 := by decide
  exact Nat.div_lt_of_lt_mul (hpow ▸ n.2.1.isLt)

private theorem carryX_carryClear_hi (l : Fin 4) (n : NodeM) :
    carryX (carryClear l n) = carryX n - carryX n % htT l := by
  have hhi : n.2.1.toNat < 2 ^ 59 := n.2.1.isLt
  have hle : carryX n % htT l ≤ carryX n := Nat.mod_le _ _
  set r := carryX n % htT l
  have hpos32 : 0 < 2 ^ 32 := by decide
  have hdm : 2 ^ 32 * carryX n + n.2.1.toNat % 2 ^ 32 = n.2.1.toNat :=
    Nat.div_add_mod n.2.1.toNat (2 ^ 32)
  have hab : r * 2 ^ 32 ≤ carryX n * 2 ^ 32 := Nat.mul_le_mul_right _ hle
  have hr_mul_le : r * 2 ^ 32 ≤ n.2.1.toNat := by
    calc r * 2 ^ 32 ≤ carryX n * 2 ^ 32 := hab
      _ = 2 ^ 32 * carryX n := Nat.mul_comm _ _
      _ ≤ 2 ^ 32 * carryX n + n.2.1.toNat % 2 ^ 32 := Nat.le_add_right _ _
      _ = n.2.1.toNat := hdm
  have hr_mul_lt : r * 2 ^ 32 < 2 ^ 59 := lt_of_le_of_lt hr_mul_le hhi
  have htoNat : (n.2.1 - BitVec.ofNat 59 (r * 2 ^ 32)).toNat = n.2.1.toNat - r * 2 ^ 32 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_mul_lt]
    have hrearr : 2 ^ 59 - r * 2 ^ 32 + n.2.1.toNat = (n.2.1.toNat - r * 2 ^ 32) + 2 ^ 59 := by
      rw [← Nat.sub_add_comm (Nat.le_of_lt hr_mul_lt), Nat.add_comm (2 ^ 59), Nat.sub_add_comm hr_mul_le]
    rw [hrearr, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hhi)]
  have hsub_eq : n.2.1.toNat - r * 2 ^ 32 = n.2.1.toNat % 2 ^ 32 + (carryX n - r) * 2 ^ 32 := by
    conv_lhs => rw [← hdm, Nat.mul_comm (2 ^ 32) (carryX n)]
    rw [Nat.sub_add_comm hab, Nat.add_comm, ← Nat.sub_mul]
  unfold carryX
  simp only [carryClear]
  change (n.2.1 - BitVec.ofNat 59 (r * 2 ^ 32)).toNat / 2 ^ 32 = carryX n - r
  rw [htoNat, hsub_eq, Nat.add_mul_div_right _ _ hpos32,
    Nat.div_eq_of_lt (Nat.mod_lt _ hpos32), Nat.zero_add]

/-- The cleared hi word, numerically (n2852: used by the machine `clear` stubs). -/
theorem carryClear_hi_toNat (l : Fin 4) (n : NodeM) :
    (carryClear l n).2.1.toNat = n.2.1.toNat - carryTarget l n * 2 ^ 32 := by
  have hhi : n.2.1.toNat < 2 ^ 59 := n.2.1.isLt
  set r := carryX n % htT l
  have hle : r ≤ carryX n := Nat.mod_le _ _
  have hdm : 2 ^ 32 * carryX n + n.2.1.toNat % 2 ^ 32 = n.2.1.toNat :=
    Nat.div_add_mod n.2.1.toNat (2 ^ 32)
  have hr_mul_le : r * 2 ^ 32 ≤ n.2.1.toNat := by
    calc r * 2 ^ 32 ≤ carryX n * 2 ^ 32 := Nat.mul_le_mul_right _ hle
      _ = 2 ^ 32 * carryX n := Nat.mul_comm _ _
      _ ≤ 2 ^ 32 * carryX n + n.2.1.toNat % 2 ^ 32 := Nat.le_add_right _ _
      _ = n.2.1.toNat := hdm
  have hr_mul_lt : r * 2 ^ 32 < 2 ^ 59 := lt_of_le_of_lt hr_mul_le hhi
  simp only [carryClear]
  change (n.2.1 - BitVec.ofNat 59 (r * 2 ^ 32)).toNat = n.2.1.toNat - r * 2 ^ 32
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_mul_lt]
  have hrearr : 2 ^ 59 - r * 2 ^ 32 + n.2.1.toNat = (n.2.1.toNat - r * 2 ^ 32) + 2 ^ 59 := by
    rw [← Nat.sub_add_comm (Nat.le_of_lt hr_mul_lt), Nat.add_comm (2 ^ 59), Nat.sub_add_comm hr_mul_le]
  rw [hrearr, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hhi)]

private theorem carryX_carrySplice_hi (l : Fin 4) (n : NodeM) (t : Nat)
    (hfit : carryFits l n t = true) :
    carryX (carrySplice l n t) = carryX n + t % htT l := by
  simp only [carryFits, decide_eq_true_eq] at hfit
  set r := t % htT l
  have hpos32 : 0 < 2 ^ 32 := by decide
  have hpow : 2 ^ 27 * 2 ^ 32 = 2 ^ 59 := by decide
  have hdm : 2 ^ 32 * carryX n + n.2.1.toNat % 2 ^ 32 = n.2.1.toNat :=
    Nat.div_add_mod n.2.1.toNat (2 ^ 32)
  have hadd_eq : n.2.1.toNat + r * 2 ^ 32 = n.2.1.toNat % 2 ^ 32 + (carryX n + r) * 2 ^ 32 := by
    conv_lhs => rw [← hdm, Nat.mul_comm (2 ^ 32) (carryX n)]
    rw [Nat.add_mul]
    ac_rfl
  have hmod_lt : n.2.1.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ hpos32
  have hsum_lt : n.2.1.toNat + r * 2 ^ 32 < 2 ^ 59 := by
    rw [hadd_eq, ← hpow]
    calc n.2.1.toNat % 2 ^ 32 + (carryX n + r) * 2 ^ 32
        < 2 ^ 32 + (carryX n + r) * 2 ^ 32 := Nat.add_lt_add_right hmod_lt _
      _ = (carryX n + r + 1) * 2 ^ 32 := by ring
      _ ≤ 2 ^ 27 * 2 ^ 32 := Nat.mul_le_mul_right _ hfit
  have hr_mul_lt : r * 2 ^ 32 < 2 ^ 59 := lt_of_le_of_lt (Nat.le_add_left _ _) hsum_lt
  have htoNat : (n.2.1 + BitVec.ofNat 59 (r * 2 ^ 32)).toNat = n.2.1.toNat + r * 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_mul_lt, Nat.mod_eq_of_lt hsum_lt]
  unfold carryX
  simp only [carrySplice]
  change (n.2.1 + BitVec.ofNat 59 (r * 2 ^ 32)).toNat / 2 ^ 32 = carryX n + r
  rw [htoNat, hadd_eq, Nat.add_mul_div_right _ _ hpos32,
    Nat.div_eq_of_lt hmod_lt, Nat.zero_add]

private theorem bv_add_sub_self {w : Nat} (a b : BitVec w) : (a + b) - b = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have ha : a.toNat < 2 ^ w := a.isLt
  have hb : b.toNat < 2 ^ w := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h,
      show 2 ^ w - b.toNat + (a.toNat + b.toNat) = a.toNat + 2 ^ w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hmod : (a.toNat + b.toNat) % 2 ^ w = a.toNat + b.toNat - 2 ^ w := by
      conv_lhs => rw [show a.toNat + b.toNat = (a.toNat + b.toNat - 2 ^ w) + 2 ^ w by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show 2 ^ w - b.toNat + (a.toNat + b.toNat - 2 ^ w) = a.toNat by omega,
      Nat.mod_eq_of_lt ha]

private theorem bv_sub_ofNat_zero {w : Nat} (a : BitVec w) : a - BitVec.ofNat w 0 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero,
    Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]

private theorem rankV_inj {p q : BitVec 64 × BitVec 64} (h : rankV p.1 p.2 = rankV q.1 q.2) : p = q := by
  have hpos : 0 < 2 ^ 64 := by decide
  have h1 : p.1.toNat = q.1.toNat := by
    have hm := congrArg (· % 2 ^ 64) h
    simp only [rankV, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt,
      Nat.mod_eq_of_lt q.1.isLt] at hm
    exact hm
  have h2 : p.2.toNat = q.2.toNat := by
    have hd := congrArg (· / 2 ^ 64) h
    simp only [rankV, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt p.1.isLt,
      Nat.div_eq_of_lt q.1.isLt, Nat.zero_add] at hd
    exact hd
  exact Prod.ext (BitVec.eq_of_toNat_eq h1) (BitVec.eq_of_toNat_eq h2)

theorem carryTarget_lt (l : Fin 4) (n : NodeM) : carryTarget l n < htT l := by
  simp only [carryTarget]
  exact Nat.mod_lt _ (htT_pos l)

theorem carryTarget_carryClear (l : Fin 4) (n : NodeM) :
    carryTarget l (carryClear l n) = 0 := by
  simp only [carryTarget]
  rw [carryX_carryClear_hi l n]
  have hdm := Nat.div_add_mod (carryX n) (htT l)
  have hsub : carryX n - carryX n % htT l = htT l * (carryX n / htT l) := by omega
  rw [hsub, Nat.mul_mod_right]

theorem carrySplice_carryClear (l : Fin 4) (n : NodeM) :
    carrySplice l (carryClear l n) (carryTarget l n) = n := by
  rcases n with ⟨lo, hi, q⟩
  simp only [carrySplice, carryClear, carryTarget, Nat.mod_mod]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact BitVec.sub_add_cancel _ _

theorem carryFits_carryClear (l : Fin 4) (n : NodeM) :
    carryFits l (carryClear l n) (carryTarget l n) = true := by
  simp only [carryFits, carryTarget, decide_eq_true_eq, Nat.mod_mod]
  rw [carryX_carryClear_hi l n]
  have hle : carryX n % htT l ≤ carryX n := Nat.mod_le _ _
  have hlt : carryX n < 2 ^ 27 := carryX_lt n
  omega

theorem carryClear_carrySplice (l : Fin 4) (n : NodeM) (t : Nat)
    (hclear : carryTarget l n = 0) (hfit : carryFits l n t = true) :
    carryClear l (carrySplice l n t) = carryClear l n := by
  have hX0 : carryX n % htT l = 0 := by
    simpa only [carryTarget] using hclear
  have hXs : carryX (carrySplice l n t) = carryX n + t % htT l :=
    carryX_carrySplice_hi l n t hfit
  have hmod : carryX (carrySplice l n t) % htT l = t % htT l := by
    rw [hXs, Nat.add_mod, hX0, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]
  rcases n with ⟨lo, hi, q⟩
  simp only [carryClear]
  rw [hmod, hX0, Nat.zero_mul]
  simp only [carrySplice]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  rw [bv_add_sub_self, bv_sub_ofNat_zero]

theorem carryTarget_carrySplice (l : Fin 4) (n : NodeM) (t : Nat)
    (hclear : carryTarget l n = 0) (ht : t < htT l)
    (hfit : carryFits l n t = true) :
    carryTarget l (carrySplice l n t) = t := by
  have hX0 : carryX n % htT l = 0 := by
    simpa only [carryTarget] using hclear
  simp only [carryTarget]
  rw [carryX_carrySplice_hi l n t hfit, Nat.add_mod, hX0, Nat.zero_add, Nat.mod_mod,
    Nat.mod_mod, Nat.mod_eq_of_lt ht]

theorem validC_payload_lt (l : Fin 4) (lo hi : BitVec 64) (_valid : wotsValidC l lo hi = true) :
    payloadC l lo hi < htT l := by
  simp only [payloadC]
  exact Nat.mod_lt _ (htT_pos l)

theorem validC_hi_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    hi.toNat < 19 * 2 ^ 59 := by
  simp only [wotsValidC, decide_eq_true_eq] at valid
  have hT := htT_pos l
  have hbound := htT_mul_layerCount l
  have hv : rankV lo hi < 19 * 2 ^ 123 :=
    calc rankV lo hi < htT l * (rankV lo hi / htT l + 1) := Nat.lt_mul_div_succ _ hT
      _ ≤ htT l * layerCount l := Nat.mul_le_mul_left _ valid
      _ ≤ 19 * 2 ^ 123 := hbound
  unfold rankV at hv
  have hpow : 19 * 2 ^ 123 = 2 ^ 64 * (19 * 2 ^ 59) := by decide
  have hmul : 2 ^ 64 * hi.toNat < 2 ^ 64 * (19 * 2 ^ 59) :=
    lt_of_le_of_lt (Nat.le_add_left _ _) (hpow ▸ hv)
  exact Nat.lt_of_mul_lt_mul_left hmul

theorem carryDigit_lt (l : Fin 4) (lo hi : BitVec 64) (c : Nat) : carryDigit l lo hi c < htW l := by
  unfold carryDigit baseWDigit
  split_ifs <;> exact Nat.mod_lt _ (htW_pos l)

theorem extractDigitC_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true)
    (c : Fin (htL l)) : extractDigitC l lo hi c < htW l := by
  simp only [extractDigitC]
  simp only [wotsValidC, decide_eq_true_eq] at valid
  exact UnrankL.unrankL_lt l (rankV lo hi / htT l) valid c

theorem extractDigitC_le_max (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true)
    (c : Fin (htL l)) : extractDigitC l lo hi c ≤ htW l - 1 := by
  have := extractDigitC_lt l lo hi valid c
  have := htW_pos l
  omega

theorem extractDigitC_sum (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    ∑ c : Fin (htL l), extractDigitC l lo hi c = htTargetSum l := by
  simp only [wotsValidC, decide_eq_true_eq] at valid
  simp only [extractDigitC]
  exact UnrankL.unrankL_sum l (rankV lo hi / htT l) valid

/-! ### Exact Bijection: Accepted `(lo, hi)` Pairs for Any Target `t < htT l` ↔ Valid WOTS Digit Tuples -/

theorem acceptC_inj (l : Fin 4) (t : Nat) {p q : BitVec 64 × BitVec 64}
    (hp : wotsAcceptC l p.1 p.2 t = true) (hq : wotsAcceptC l q.1 q.2 t = true)
    (hd : ∀ c : Fin (htL l), extractDigitC l p.1 p.2 c = extractDigitC l q.1 q.2 c) : p = q := by
  simp only [wotsAcceptC, wotsValidC, payloadC, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  obtain ⟨hpv, hpt⟩ := hp
  obtain ⟨hqv, hqt⟩ := hq
  have hpt : rankV p.1 p.2 % htT l = t := of_decide_eq_true hpt
  have hqt : rankV q.1 q.2 % htT l = t := of_decide_eq_true hqt
  have hunr : UnrankL.unrankL l (rankV p.1 p.2 / htT l) = UnrankL.unrankL l (rankV q.1 q.2 / htT l) := by
    funext c
    have h := hd c
    simpa only [extractDigitC] using h
  have hdiv : rankV p.1 p.2 / htT l = rankV q.1 q.2 / htT l :=
    UnrankL.unrankL_inj l hpv hqv hunr
  have hv : rankV p.1 p.2 = rankV q.1 q.2 := by
    rw [← Nat.div_add_mod (rankV p.1 p.2) (htT l), ← Nat.div_add_mod (rankV q.1 q.2) (htT l),
      hdiv, hpt, hqt]
  exact rankV_inj hv

set_option linter.constructorNameAsVariable false in
/-- Exact acceptance count in `(BitVec 64 × BitVec 64)` for ANY target `t < htT l`: `layerCount l`. -/
theorem card_wotsAcceptC_eq_layerCount (l : Fin 4) (t : Nat) (ht : t < htT l) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => wotsAcceptC l p.1 p.2 t = true)).card =
      layerCount l := by
  rw [← Finset.card_range (layerCount l)]
  refine Finset.card_bij (fun p _ => rankV p.1 p.2 / htT l) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAcceptC, wotsValidC,
      Bool.and_eq_true, decide_eq_true_eq, Finset.mem_range] at hp ⊢
    exact hp.1
  · intro p hp q hq hdiv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAcceptC, wotsValidC, payloadC,
      Bool.and_eq_true, decide_eq_true_eq] at hp hq
    have hv : rankV p.1 p.2 = rankV q.1 q.2 := by
      rw [← Nat.div_add_mod (rankV p.1 p.2) (htT l), ← Nat.div_add_mod (rankV q.1 q.2) (htT l),
        hdiv, (of_decide_eq_true hp.2 : rankV p.1 p.2 % htT l = t), (of_decide_eq_true hq.2 : rankV q.1 q.2 % htT l = t)]
    exact rankV_inj hv
  · intro r hr
    rw [Finset.mem_range] at hr
    let v := t + htT l * r
    have hv_lt : v < 2 ^ 128 := by
      have h1 : v < htT l * (r + 1) := by
        dsimp only [v]; rw [Nat.mul_add, mul_one, Nat.add_comm t]; exact Nat.add_lt_add_left ht _
      have h2 : htT l * (r + 1) ≤ htT l * layerCount l := Nat.mul_le_mul_left _ hr
      have h3 : htT l * layerCount l ≤ 19 * 2 ^ 123 := htT_mul_layerCount l
      exact lt_trans (lt_of_lt_of_le h1 (le_trans h2 h3)) (by decide)
    let p : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 (v % 2 ^ 64), BitVec.ofNat 64 (v / 2 ^ 64))
    have hp1 : p.1.toNat = v % 2 ^ 64 := by
      simp only [p, BitVec.toNat_ofNat, Nat.mod_mod]
    have hdiv64 : v / 2 ^ 64 < 2 ^ 64 := by
      have hpow : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
      exact Nat.div_lt_of_lt_mul (hpow ▸ hv_lt)
    have hp2 : p.2.toNat = v / 2 ^ 64 := by
      simp only [p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv64]
    have hrv : rankV p.1 p.2 = v := by
      unfold rankV; rw [hp1, hp2, add_comm]; exact Nat.div_add_mod v (2 ^ 64)
    have hT := htT_pos l
    have hdiv : rankV p.1 p.2 / htT l = r := by
      rw [hrv]; dsimp only [v]
      rw [Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt ht, Nat.zero_add]
    have hmod : rankV p.1 p.2 % htT l = t := by
      rw [hrv]; dsimp only [v]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    refine ⟨p, ?_, hdiv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAcceptC, wotsValidC, payloadC,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [hdiv]; exact hr, decide_eq_true hmod⟩

/-! ### Exact 256-Bit Fiber Bounds Over `merkleWords : BitVec 256 → Node` -/

private def splitMerkle256 :
    BitVec 256 ≃ ((BitVec 64 × BitVec 59) × BitVec 5) × (BitVec 64 × BitVec 64) where
  toFun y := (((y.extractLsb' 0 64, y.extractLsb' 64 59), y.extractLsb' 123 5),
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
        by_cases h3 : i - 64 < 59
        · rw [if_pos h3, BitVec.getLsbD_extractLsb']
          have h4 : 64 + (i - 64) = i := by omega
          simp [h3, h4]
        · rw [if_neg h3, BitVec.getLsbD_extractLsb']
          have h4 : i - 64 - 59 < 5 := by omega
          have h5 : 123 + (i - 64 - 59) = i := by omega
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
      rw [BitVec.getLsbD_append, if_pos (by omega : 123 + i < 128),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (123 + i < 64)),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (123 + i - 64 < 59))]
      have : 123 + i - 64 - 59 = i := by omega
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
      32 * (if target.2.2.val < 17 then QUINT_PAIR_0 else QUINT_PAIR_NZ) := by
  have hbij :
      (Finset.univ.filter (fun y : BitVec 256 => loNodeM y = target)).card =
      ((Finset.univ.filter (fun p : (BitVec 64 × BitVec 59) × BitVec 5 => p.1 = (target.1, target.2.1))) ×ˢ
       (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
         q.1.toNat % 19 = target.2.2.val))).card := by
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
        have h2 : (splitMerkle256.symm z).extractLsb' 64 59 = z.1.1.2 := congrArg (fun u => u.1.1.2) hs
        have h3 : (splitMerkle256.symm z).extractLsb' 128 64 = z.2.1 := congrArg (fun u => u.2.1) hs
        simp only [loNodeM, quintOf, h1, h2, h3, Prod.ext_iff, Fin.ext_iff] at hz ⊢
        exact ⟨hz.1.1, hz.1.2, hz.2⟩, splitMerkle256.apply_symm_apply z⟩)
  rw [hbij, Finset.card_product, card_bv64_pair_quint target.2.2]
  have hlow : (Finset.univ.filter (fun p : (BitVec 64 × BitVec 59) × BitVec 5 => p.1 = (target.1, target.2.1))).card = 32 := by
    rw [show Finset.univ.filter (fun p : (BitVec 64 × BitVec 59) × BitVec 5 => p.1 = (target.1, target.2.1)) =
        ({(target.1, target.2.1)} : Finset (BitVec 64 × BitVec 59)) ×ˢ (Finset.univ : Finset (BitVec 5)) by
      ext ⟨a, b⟩; simp [eq_comm]]
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    let e : BitVec 5 ≃ Fin (2 ^ 5) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]
    decide
  rw [hlow]

/-- Unpack any Merkle-form `p : Node` with `p.2.toNat < 19 * 2^59` back to its unique `NodeM`. -/
def unpackNodeM (p : Node) (h : p.2.toNat < 19 * 2 ^ 59) : NodeM :=
  (p.1, p.2.extractLsb' 0 59, ⟨p.2.toNat / 2 ^ 59, by omega⟩)

theorem packNodeM_unpackNodeM (p : Node) (h : p.2.toNat < 19 * 2 ^ 59) :
    packNodeM (unpackNodeM p h) = p := by
  unfold packNodeM unpackNodeM
  refine Prod.ext rfl ?_
  apply BitVec.eq_of_toNat_eq
  have h1 := packNodeM_snd_toNat (p.1, p.2.extractLsb' 0 59, ⟨p.2.toNat / 2 ^ 59, by omega⟩)
  unfold packNodeM at h1
  dsimp only at h1 ⊢
  rw [h1, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mul_comm, add_comm]
  exact Nat.div_add_mod p.2.toNat (2 ^ 59)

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
      if (unpackNodeM p (validC_hi_lt l p.1 p.2 hvalid)).2.2.val < 17 then
        32 * QUINT_PAIR_0 else 32 * QUINT_PAIR_NZ := by
  let hlt19 := validC_hi_lt l p.1 p.2 hvalid
  let m : NodeM := unpackNodeM p hlt19
  have heq : (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)) =
      Finset.univ.filter (fun x : BitVec 256 => loNodeM x = m) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold merkleWords
    constructor
    · intro h; exact packNodeM_injective (h.trans (packNodeM_unpackNodeM p hlt19).symm)
    · intro h; rw [h]; exact packNodeM_unpackNodeM p hlt19
  rw [heq, card_loNodeM_eq m]
  split_ifs <;> rfl

set_option linter.constructorNameAsVariable false in
/-- Lower bound on 256-bit oracle replies accepting for ANY target `t < htT l`:
    at least `layerCount l * (32 * QUINT_PAIR_NZ)`. -/
theorem card_wotsAcceptAns_ge (l : Fin 4) (t : Nat) (ht : t < htT l) :
    layerCount l * (32 * QUINT_PAIR_NZ) ≤
      (Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)).card := by
  let S := Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true)
  have hS : S.card = layerCount l := card_wotsAcceptC_eq_layerCount l t ht
  rw [card_wotsAcceptAns_eq_sum l t]
  calc layerCount l * (32 * QUINT_PAIR_NZ)
      = ∑ _p ∈ S, (32 * QUINT_PAIR_NZ) := by rw [Finset.sum_const, smul_eq_mul, hS]
    _ ≤ ∑ p ∈ S, (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card := by
        refine Finset.sum_le_sum fun p hp => ?_
        dsimp only [S] at hp
        rw [Finset.mem_filter] at hp
        have hvalid : wotsValidC l p.1 p.2 = true := (Bool.and_eq_true _ _ |>.mp hp.2).1
        rw [card_merkleWords_fiber l p hvalid]
        split_ifs
        · exact Nat.mul_le_mul_left 32 (by unfold QUINT_PAIR_0 QUINT_PAIR_NZ; omega)
        · exact le_rfl

set_option linter.constructorNameAsVariable false in
/-- Upper bound on 256-bit oracle replies accepting for ANY target `t < htT l`:
    at most `layerCount l * (32 * QUINT_PAIR_0)`. -/
theorem card_wotsAcceptAns_le (l : Fin 4) (t : Nat) (ht : t < htT l) :
    (Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)).card ≤
      layerCount l * (32 * QUINT_PAIR_0) := by
  let S := Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true)
  have hS : S.card = layerCount l := card_wotsAcceptC_eq_layerCount l t ht
  rw [card_wotsAcceptAns_eq_sum l t]
  calc ∑ p ∈ S, (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card
      ≤ ∑ _p ∈ S, (32 * QUINT_PAIR_0) := by
        refine Finset.sum_le_sum fun p hp => ?_
        dsimp only [S] at hp
        rw [Finset.mem_filter] at hp
        have hvalid : wotsValidC l p.1 p.2 = true := (Bool.and_eq_true _ _ |>.mp hp.2).1
        rw [card_merkleWords_fiber l p hvalid]
        split_ifs
        · exact le_rfl
        · exact Nat.mul_le_mul_left 32 (by unfold QUINT_PAIR_0 QUINT_PAIR_NZ; omega)
    _ = layerCount l * (32 * QUINT_PAIR_0) := by rw [Finset.sum_const, smul_eq_mul, hS]

end ShrincsGolfCandidate.F5_2871.Digits
