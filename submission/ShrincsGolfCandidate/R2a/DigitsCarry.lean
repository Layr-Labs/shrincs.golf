import ShrincsGolfCandidate.R2a.Digits

/-!
# WOTS+C digest carry (B1), R2a form

The digest words `(lo, hi)` of layer `l` are the radix-5 Merkle form of the digest answer
(`lo = a0`, `hi = (a1 mod 2^61) + 2^61 d5 < 5 2^61`). They hold the first `L - 1` base-`w` digits
and a payload:
`lo = d_0 … d_{Llo-1} + w^Llo · q0` and `hi = d_Llo … d_{L-2} + w^(Lhi-1) · q1`. The last digit is
derived as `V - Σ`. A digest is accepted for a target `t` iff both payload fields are in range,
`q0 < R`, `q0 + R · q1 = t < 2^P`, and the derived digit lies in `[0, w)`.

For EVERY target `t < 2^P` the accepted set has exactly `layerCount l` elements, the same as the
plain V3 test, so the signing law, completeness and moment bounds are unchanged. The payload carries
`P = [12, 13, 12, 11]` bits of the layer's level-0 authentication node, with power-of-two quotient
radices `R = [8, 16, 8, 64]`; the complete bins of the second word stay inside `[0, 5 2^61)`.
-/

namespace ShrincsGolfCandidate.R2a.Digits

open BigOperators

/-- Quotient radix of the first digest word: the payload is `q0 + R · q1` with `q0 < R`. -/
def htR : Fin 4 → Nat
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ => 16
  | ⟨2, _⟩ => 8
  | _ => 64

/-- Payload bits of layer `l`: `[12, 13, 12, 11]` (48 in total). -/
def htP : Fin 4 → Nat
  | ⟨0, _⟩ => 12
  | ⟨1, _⟩ => 13
  | ⟨2, _⟩ => 12
  | _ => 11

theorem htR_pos (l : Fin 4) : 0 < htR l := by fin_cases l <;> decide

/-- Explicit digits in the second word (its last digit is derived). -/
def htLHiC (l : Fin 4) : Nat := htLHi l - 1

def htLimHiC (l : Fin 4) : Nat := htW l ^ htLHiC l

theorem htLHi_pos (l : Fin 4) : 1 ≤ htLHi l := by fin_cases l <;> decide

theorem htL_eq (l : Fin 4) : htL l = htLLo l + htLHiC l + 1 := by
  unfold htL htLHiC; have := htLHi_pos l; omega

theorem limLo_payload (l : Fin 4) : htLimLo l * htR l ≤ 2 ^ 64 := by
  fin_cases l <;> decide

/-- R2a: complete bins inside the Merkle-form word domain `[0, 5 * 2^61)`. -/
theorem limHiC_payload5 (l : Fin 4) : htLimHiC l * ((2 ^ htP l - 1) / htR l + 1) ≤ 5 * 2 ^ 61 := by
  fin_cases l <;> decide

theorem limHiC_payload (l : Fin 4) : htLimHiC l * ((2 ^ htP l - 1) / htR l + 1) ≤ 2 ^ 64 :=
  (limHiC_payload5 l).trans (by decide)

theorem htLimLo_pos (l : Fin 4) : 0 < htLimLo l := by
  unfold htLimLo; exact Nat.pos_of_ne_zero (pow_ne_zero _ (htW_pos l).ne')

theorem htLimHiC_pos (l : Fin 4) : 0 < htLimHiC l := by
  unfold htLimHiC; exact Nat.pos_of_ne_zero (pow_ne_zero _ (htW_pos l).ne')

/-- Explicit digit `c` (for `c < L - 1`). -/
def carryDigit (l : Fin 4) (lo hi : BitVec 64) (c : Nat) : Nat :=
  if c < htLLo l then baseWDigit (htW l) lo.toNat c
  else baseWDigit (htW l) hi.toNat (c - htLLo l)

/-- Sum of the `L - 1` explicit digits. -/
def carryPrefix (l : Fin 4) (lo hi : BitVec 64) : Nat :=
  ∑ c ∈ Finset.range (htL l - 1), carryDigit l lo hi c

/-- All `L` digits; the last one is derived from the target sum. -/
def extractDigitC (l : Fin 4) (lo hi : BitVec 64) (c : Fin (htL l)) : Nat :=
  if c.val < htL l - 1 then carryDigit l lo hi c.val
  else htTargetSum l - carryPrefix l lo hi

/-- The carried payload. -/
def payloadC (l : Fin 4) (lo hi : BitVec 64) : Nat :=
  lo.toNat / htLimLo l + htR l * (hi.toNat / htLimHiC l)

/-- Structural validity: payload fields in range and the derived digit is a digit. -/
def wotsValidC (l : Fin 4) (lo hi : BitVec 64) : Bool :=
  decide (lo.toNat / htLimLo l < htR l) &&
  decide (payloadC l lo hi < 2 ^ htP l) &&
  decide (carryPrefix l lo hi ≤ htTargetSum l) &&
  decide (htTargetSum l - carryPrefix l lo hi < htW l)

/-- Signer-side acceptance for a target payload `t`. -/
def wotsAcceptC (l : Fin 4) (lo hi : BitVec 64) (t : Nat) : Bool :=
  wotsValidC l lo hi && decide (payloadC l lo hi = t)

/-- R2a: the second word of a structurally valid digest lies in the Merkle-form domain. -/
theorem validC_hi_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    hi.toNat < 5 * 2 ^ 61 := by
  simp only [wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨-, hp⟩, -⟩, -⟩ := valid
  have hR := htR_pos l
  have hprod : htR l * (hi.toNat / htLimHiC l) < 2 ^ htP l := by
    unfold payloadC at hp
    exact lt_of_le_of_lt (Nat.le_add_left _ _) hp
  have hq1 : hi.toNat / htLimHiC l ≤ (2 ^ htP l - 1) / htR l := by
    apply (Nat.le_div_iff_mul_le hR).mpr
    rw [Nat.mul_comm] at hprod
    exact Nat.le_sub_one_of_lt hprod
  calc hi.toNat < htLimHiC l * (hi.toNat / htLimHiC l + 1) := Nat.lt_mul_div_succ _ (htLimHiC_pos l)
    _ ≤ htLimHiC l * ((2 ^ htP l - 1) / htR l + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 5 * 2 ^ 61 := limHiC_payload5 l

theorem carryDigit_lt (l : Fin 4) (lo hi : BitVec 64) (c : Nat) : carryDigit l lo hi c < htW l := by
  unfold carryDigit baseWDigit
  split_ifs <;> exact Nat.mod_lt _ (htW_pos l)

theorem extractDigitC_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true)
    (c : Fin (htL l)) : extractDigitC l lo hi c < htW l := by
  unfold extractDigitC
  split_ifs
  · exact carryDigit_lt l lo hi c.val
  · simp only [wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.2

/-- The digits of an accepted digest sum to the target sum. -/
theorem extractDigitC_sum (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    ∑ c : Fin (htL l), extractDigitC l lo hi c = htTargetSum l := by
  simp only [wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at valid
  have hL : 1 ≤ htL l := by rw [htL_eq]; omega
  unfold extractDigitC
  rw [Fin.sum_univ_eq_sum_range (fun c => if c < htL l - 1 then carryDigit l lo hi c
    else htTargetSum l - carryPrefix l lo hi) (htL l)]
  rw [show htL l = (htL l - 1) + 1 by omega, Finset.sum_range_succ]
  simp only [lt_irrefl, if_false, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl (fun c hc => if_pos (Finset.mem_range.mp hc))]
  change carryPrefix l lo hi + (htTargetSum l - carryPrefix l lo hi) = htTargetSum l
  omega

/-! ### Exact acceptance count for every target -/

open private card_tuples_sum_eq_inclExcl inclExclCount_eq_layerCount from ShrincsGolfCandidate.R2a.Digits

/-- Digits of `x` below `w^k` only depend on `x mod w^k`. -/
theorem baseWDigit_mod (w k x i : Nat) (hi : i < k) :
    baseWDigit w (x % w ^ k) i = baseWDigit w x i := by
  unfold baseWDigit
  have hk : w ^ k = w ^ i * w ^ (k - i) := by rw [← pow_add]; congr 1; omega
  rw [hk, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self w (by omega)

/-- Digits below `w^k` of `a + w^k * q` are those of `a`. -/
theorem baseWDigit_add_mul (w k a q i : Nat) (hi : i < k) :
    baseWDigit w (a + w ^ k * q) i = baseWDigit w a i := by
  rw [← baseWDigit_mod w k _ i hi, ← baseWDigit_mod w k a i hi, Nat.add_mul_mod_self_left]

/-- Accepted pairs are determined by their explicit digits and payload. -/
theorem acceptC_inj (l : Fin 4) (t : Nat) {p q : BitVec 64 × BitVec 64}
    (hp : wotsAcceptC l p.1 p.2 t = true) (hq : wotsAcceptC l q.1 q.2 t = true)
    (hd : ∀ c, c < htL l - 1 → carryDigit l p.1 p.2 c = carryDigit l q.1 q.2 c) : p = q := by
  have hw := htW_pos l
  have hLe := htL_eq l
  simp only [wotsAcceptC, wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  obtain ⟨⟨⟨⟨hp0, hp1⟩, -⟩, -⟩, hpt⟩ := hp
  obtain ⟨⟨⟨⟨hq0, hq1⟩, -⟩, -⟩, hqt⟩ := hq
  unfold payloadC at hpt hqt
  -- quotient parts from the payload
  have hqlo : p.1.toNat / htLimLo l = q.1.toNat / htLimLo l := by
    have e1 : p.1.toNat / htLimLo l = t % htR l := by
      rw [← hpt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp0]
    have e2 : q.1.toNat / htLimLo l = t % htR l := by
      rw [← hqt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq0]
    rw [e1, e2]
  have hqhi : p.2.toNat / htLimHiC l = q.2.toNat / htLimHiC l := by
    have hpos := htR_pos l
    have e1 : p.2.toNat / htLimHiC l = t / htR l := by
      rw [← hpt, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hp0, Nat.zero_add]
    have e2 : q.2.toNat / htLimHiC l = t / htR l := by
      rw [← hqt, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hq0, Nat.zero_add]
    rw [e1, e2]
  -- residues from the digits
  have hrlo : p.1.toNat % htLimLo l = q.1.toNat % htLimLo l := by
    apply baseW_eq_of_digits_eq (htW l) (htLLo l) _ _ hw (Nat.mod_lt _ (htLimLo_pos l))
      (Nat.mod_lt _ (htLimLo_pos l))
    intro i
    have h := hd i.val (by omega)
    simp only [carryDigit, i.isLt, if_true] at h
    rw [baseWDigit_mod _ _ _ _ i.isLt, baseWDigit_mod _ _ _ _ i.isLt]
    exact h
  have hrhi : p.2.toNat % htLimHiC l = q.2.toNat % htLimHiC l := by
    apply baseW_eq_of_digits_eq (htW l) (htLHiC l) _ _ hw (Nat.mod_lt _ (htLimHiC_pos l))
      (Nat.mod_lt _ (htLimHiC_pos l))
    intro i
    have h := hd (htLLo l + i.val) (by omega)
    simp only [carryDigit, show ¬ (htLLo l + i.val < htLLo l) by omega, if_false,
      Nat.add_sub_cancel_left] at h
    rw [baseWDigit_mod _ _ _ _ i.isLt, baseWDigit_mod _ _ _ _ i.isLt]
    exact h
  have e1 : p.1.toNat = q.1.toNat := by
    rw [← Nat.mod_add_div p.1.toNat (htLimLo l), ← Nat.mod_add_div q.1.toNat (htLimLo l), hrlo, hqlo]
  have e2 : p.2.toNat = q.2.toNat := by
    rw [← Nat.mod_add_div p.2.toNat (htLimHiC l), ← Nat.mod_add_div q.2.toNat (htLimHiC l), hrhi, hqhi]
  exact Prod.ext (BitVec.eq_of_toNat_eq e1) (BitVec.eq_of_toNat_eq e2)

theorem sum_range_split (n m : Nat) (hnm : n = m + 1) (g : Nat → Nat) :
    ∑ c ∈ Finset.range n, g c = ∑ c ∈ Finset.range m, g c + g m := by
  subst hnm; exact Finset.sum_range_succ g m

set_option linter.constructorNameAsVariable false in
theorem card_wotsAcceptC_pairs (l : Fin 4) (t : Nat) (ht : t < 2 ^ htP l) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => wotsAcceptC l p.1 p.2 t = true)).card =
      layerCount l := by
  have hw := htW_pos l
  have hLe := htL_eq l
  have hk : 1 ≤ htL l := by omega
  have hcount :
      (Finset.univ.filter (fun f : Fin (htL l) → Fin (htW l) =>
        (∑ i : Fin (htL l), (f i).val) = htTargetSum l)).card = layerCount l := by
    have hz := card_tuples_sum_eq_inclExcl (htW l) (htL l) (htTargetSum l) hk
    rw [inclExclCount_eq_layerCount l] at hz
    exact Int.ofNat.inj hz
  rw [← hcount]
  refine Finset.card_bij
    (fun p hp => fun c : Fin (htL l) => ⟨extractDigitC l p.1 p.2 c, extractDigitC_lt l p.1 p.2 (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAcceptC, Bool.and_eq_true] at hp
      exact hp.1) c⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAcceptC, Bool.and_eq_true] at hp ⊢
    exact extractDigitC_sum l p.1 p.2 hp.1
  · intro p hp q hq heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    apply acceptC_inj l t hp hq
    intro c hc
    have h := congrArg Fin.val (congrFun heq ⟨c, by omega⟩)
    simp only [extractDigitC, hc, if_true] at h
    exact h
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hR := htR_pos l
    let a := ofBaseW (htW l) (htLLo l) (fun i => (f ⟨i.val, by omega⟩).val)
    let b := ofBaseW (htW l) (htLHiC l) (fun i => (f ⟨htLLo l + i.val, by omega⟩).val)
    have ha : a < htLimLo l := ofBaseW_lt (htW l) hw (htLLo l) _ (fun i => (f _).isLt)
    have hb : b < htLimHiC l := ofBaseW_lt (htW l) hw (htLHiC l) _ (fun i => (f _).isLt)
    have ht0 : t % htR l < htR l := Nat.mod_lt _ hR
    have ht1 : t / htR l ≤ (2 ^ htP l - 1) / htR l := Nat.div_le_div_right (by omega)
    let loN := a + htLimLo l * (t % htR l)
    let hiN := b + htLimHiC l * (t / htR l)
    have hlo64 : loN < 2 ^ 64 := by
      calc loN < htLimLo l + htLimLo l * (t % htR l) := by omega
        _ = htLimLo l * (t % htR l + 1) := by ring
        _ ≤ htLimLo l * htR l := Nat.mul_le_mul_left _ ht0
        _ ≤ 2 ^ 64 := limLo_payload l
    have hhi64 : hiN < 2 ^ 64 := by
      calc hiN < htLimHiC l + htLimHiC l * (t / htR l) := by omega
        _ = htLimHiC l * (t / htR l + 1) := by ring
        _ ≤ htLimHiC l * ((2 ^ htP l - 1) / htR l + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ 64 := limHiC_payload l
    let p : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 loN, BitVec.ofNat 64 hiN)
    have hp1 : p.1.toNat = loN := by simp only [p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo64]
    have hp2 : p.2.toNat = hiN := by simp only [p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi64]
    have hq0 : p.1.toNat / htLimLo l = t % htR l := by
      rw [hp1, Nat.add_mul_div_left _ _ (htLimLo_pos l), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hq1 : p.2.toNat / htLimHiC l = t / htR l := by
      rw [hp2, Nat.add_mul_div_left _ _ (htLimHiC_pos l), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hdig : ∀ c, (hc : c < htL l - 1) → carryDigit l p.1 p.2 c = (f ⟨c, by omega⟩).val := by
      intro c hc
      unfold carryDigit
      split_ifs with hlt
      · rw [hp1]
        change baseWDigit (htW l) (a + htW l ^ htLLo l * (t % htR l)) c = _
        rw [baseWDigit_add_mul _ _ _ _ _ hlt]
        exact baseWDigit_ofBaseW (htW l) hw (htLLo l) _ (fun i => (f _).isLt) ⟨c, hlt⟩
      · rw [hp2]
        have hsub : c - htLLo l < htLHiC l := by omega
        change baseWDigit (htW l) (b + htW l ^ htLHiC l * (t / htR l)) (c - htLLo l) = _
        rw [baseWDigit_add_mul _ _ _ _ _ hsub]
        have h := baseWDigit_ofBaseW (htW l) hw (htLHiC l)
          (fun i : Fin (htLHiC l) => (f ⟨htLLo l + i.val, by omega⟩).val) (fun i => (f _).isLt)
          ⟨c - htLLo l, hsub⟩
        have hidx : (⟨htLLo l + (c - htLLo l), by omega⟩ : Fin (htL l)) = ⟨c, by omega⟩ := by
          ext; dsimp only; omega
        simp only at h
        rw [h, hidx]
    have hsumf : ∑ c ∈ Finset.range (htL l), (if h : c < htL l then (f ⟨c, h⟩).val else 0) =
        htTargetSum l := by
      rw [← hf, Finset.sum_range (fun c => if h : c < htL l then (f ⟨c, h⟩).val else 0)]
      exact Finset.sum_congr rfl fun c _ => by simp [c.isLt]
    have hpre : carryPrefix l p.1 p.2 + (f ⟨htL l - 1, by omega⟩).val = htTargetSum l := by
      rw [← hsumf, sum_range_split (htL l) (htL l - 1) (by omega)]
      rw [dif_pos (show htL l - 1 < htL l by omega)]
      congr 1
      unfold carryPrefix
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := Finset.mem_range.mp hc
      rw [dif_pos (by omega), hdig c hc']
    have hlast : (f ⟨htL l - 1, by omega⟩).val < htW l := (f _).isLt
    refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAcceptC, wotsValidC,
        Bool.and_eq_true, decide_eq_true_eq]
      have hpay : payloadC l p.1 p.2 = t := by
        unfold payloadC; rw [hq0, hq1]; exact Nat.mod_add_div t _
      refine ⟨⟨⟨⟨by rw [hq0]; exact ht0, by rw [hpay]; exact ht⟩, by omega⟩, by omega⟩, hpay⟩
    · funext c
      apply Fin.ext
      simp only [extractDigitC]
      split_ifs with hc
      · exact hdig c.val hc
      · have hcl : c = ⟨htL l - 1, by omega⟩ := by ext; dsimp only; omega
        rw [hcl]
        omega

end ShrincsGolfCandidate.R2a.Digits
