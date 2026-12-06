import ShrincsGolfCandidate.F5_2871.Digits
import ShrincsGolfCandidate.F5_2871.Requests

/-!
# F5_2871 One-Pass WOTS+C Digest Carry (PR #291, Radix-5 Merkle Form)

The digest words `(lo, hi) = merkleWords ans` (`lo = w0`, `hi = (w1 & (2^61-1)) + quintOf(ans)*2^61 < 5*2^61`)
hold the first `L - 1` base-`w` digits and a power-of-2 carried payload `t < 2^P`:
- `lo = d_0 … d_{lLo-1} + w^lLo · q0` (`q0 < R`),
- `hi = d_{lLo} … d_{L-2} + w^lHiC · q1` (`q1 < Q1`, `R * Q1 = 2^P`),
- `t = q0 + R · q1 < 2^P`,
- `d_{L-1} = S - Σ_{c < L-1} d_c ∈ [0, w)`.

Layer carry parameters (`P = [13, 13, 12, 11]`, 49 carried bits total):
- `L0`: `lLo = 11, lHiC = 10, R = 16,   Q1 = 512,  P = 13`
- `L1`: `lLo = 11, lHiC = 10, R = 16,   Q1 = 512,  P = 13`
- `L2`: `lLo = 10, lHiC = 10, R = 64,   Q1 = 64,   P = 12`
- `L3`: `lLo = 9,  lHiC = 10, R = 512,  Q1 = 4,    P = 11`

For EVERY target `t < 2^P`, the accepted `(lo, hi)` set has exact cardinality `layerCount l`,
giving at least `layerCount l * (8 * QUINT_PAIR_NZ)` accepting 256-bit oracle answers.
-/

namespace ShrincsGolfCandidate.F5_2871.Digits

open BigOperators Requests

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

/-- Quotient radix of the first digest word: `t = q0 + R * q1` with `q0 < R`. -/
def htR : Fin 4 → Nat
  | ⟨0, _⟩ => 16
  | ⟨1, _⟩ => 16
  | ⟨2, _⟩ => 64
  | _ => 512

/-- High-word quotient bound `Q1 = 2^P / R`. -/
def htQ1 : Fin 4 → Nat
  | ⟨0, _⟩ => 512
  | ⟨1, _⟩ => 512
  | ⟨2, _⟩ => 64
  | _ => 4

/-- Payload bits carried into `auth[l][0].lo`: `[13, 13, 12, 11]` (49 bits total). -/
def htP : Fin 4 → Nat
  | ⟨0, _⟩ => 13
  | ⟨1, _⟩ => 13
  | ⟨2, _⟩ => 12
  | _ => 11

theorem htR_pos (l : Fin 4) : 0 < htR l := by fin_cases l <;> decide
theorem htQ1_pos (l : Fin 4) : 0 < htQ1 l := by fin_cases l <;> decide
theorem htR_mul_Q1 (l : Fin 4) : htR l * htQ1 l = 2 ^ htP l := by fin_cases l <;> decide

/-- Explicit digits stored in the second word (`L - lLo - 1`). -/
def htLHiC (l : Fin 4) : Nat := htLHi l - 1

def htLimHiC (l : Fin 4) : Nat := htW l ^ htLHiC l

theorem htLHi_pos (l : Fin 4) : 1 ≤ htLHi l := by fin_cases l <;> decide

theorem htL_eq (l : Fin 4) : htL l = htLLo l + htLHiC l + 1 := by
  unfold htL htLHiC; have := htLHi_pos l; omega

theorem limLo_payload (l : Fin 4) : htLimLo l * htR l ≤ 2 ^ 64 := by
  fin_cases l <;> decide

theorem limHiC_payload5 (l : Fin 4) : htLimHiC l * htQ1 l ≤ 5 * 2 ^ 61 := by
  fin_cases l <;> decide

theorem limHiC_payload (l : Fin 4) : htLimHiC l * htQ1 l ≤ 2 ^ 64 :=
  (limHiC_payload5 l).trans (by decide)

theorem htLimHiC_pos (l : Fin 4) : 0 < htLimHiC l := by
  unfold htLimHiC; exact Nat.pos_of_ne_zero (pow_ne_zero _ (htW_pos l).ne')

/-- Explicit digit `c` (for `c < L - 1`). -/
def carryDigit (l : Fin 4) (lo hi : BitVec 64) (c : Nat) : Nat :=
  if c < htLLo l then baseWDigit (htW l) (lo.toNat % htLimLo l) c
  else baseWDigit (htW l) (hi.toNat % htLimHiC l) (c - htLLo l)

/-- Sum of the `L - 1` explicit digits. -/
def carryPrefix (l : Fin 4) (lo hi : BitVec 64) : Nat :=
  ∑ c ∈ Finset.range (htL l - 1), carryDigit l lo hi c

/-- All `L` digits; the last one is derived as `S - carryPrefix`. -/
def extractDigitC (l : Fin 4) (lo hi : BitVec 64) (c : Fin (htL l)) : Nat :=
  if c.val < htL l - 1 then carryDigit l lo hi c.val
  else htTargetSum l - carryPrefix l lo hi

/-- The carried payload `q0 + R * q1`. -/
def payloadC (l : Fin 4) (lo hi : BitVec 64) : Nat :=
  lo.toNat / htLimLo l + htR l * (hi.toNat / htLimHiC l)

/-- Structural validity matching `f5_2871_ref.c` (`q0 < R ∧ q1 < Q1 ∧ 0 ≤ d_last < w`). -/
def wotsValidC (l : Fin 4) (lo hi : BitVec 64) : Bool :=
  decide (lo.toNat / htLimLo l < htR l) &&
  decide (hi.toNat / htLimHiC l < htQ1 l) &&
  decide (carryPrefix l lo hi ≤ htTargetSum l) &&
  decide (htTargetSum l - carryPrefix l lo hi < htW l)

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

/-- Low `htP l` bits of a `NodeM` (the carried target extracted from `auth[l][0]`). -/
def carryTarget (l : Fin 4) (n : NodeM) : Nat :=
  n.1.toNat % 2 ^ htP l

theorem carryTarget_lt (l : Fin 4) (n : NodeM) : carryTarget l n < 2 ^ htP l :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- Clear the low `htP l` bits of a `NodeM` for canonical wire encoding. -/
def carryClear (l : Fin 4) (n : NodeM) : NodeM :=
  (n.1 &&& ~~~(BitVec.ofNat 64 (2 ^ htP l - 1)), n.2.1, n.2.2)

/-- Splice a `htP l`-bit payload `t` back into a cleared `NodeM`. -/
def carrySplice (l : Fin 4) (n : NodeM) (t : Nat) : NodeM :=
  (n.1 ||| BitVec.ofNat 64 (t % 2 ^ htP l), n.2.1, n.2.2)

theorem htP_le_14 (l : Fin 4) : htP l ≤ 14 := by fin_cases l <;> decide

theorem carryTarget_carryClear (l : Fin 4) (n : NodeM) :
    carryTarget l (carryClear l n) = 0 := by
  have hP := htP_le_14 l
  have hlt : 2 ^ htP l - 1 < 2 ^ 64 := by
    have : 2 ^ htP l ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hP
    omega
  unfold carryTarget carryClear
  have hzero : ∀ i < htP l, (n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).getLsbD i = false := by
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      show i < 64 by omega, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one, hi,
      Bool.not_true, Bool.and_false]
  have hdvd : 2 ^ htP l ∣ (n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).toNat := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have hpos : 0 < (n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).toNat % 2 ^ htP l :=
      Nat.pos_of_ne_zero hne
    have hlt2 : (n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).toNat % 2 ^ htP l < 2 ^ htP l :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    -- find a set bit < htP l
    have hex : ∃ i < htP l, ((n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).toNat % 2 ^ htP l).testBit i = true := by
      by_contra hall; push Not at hall
      have h0 : (n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).toNat % 2 ^ htP l = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.zero_testBit]
        by_cases hi : i < htP l
        · exact Bool.eq_false_iff.mpr (hall i hi)
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega)))
      omega
    obtain ⟨i, hi, hbit⟩ := hex
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at hbit
    have hz := hzero i hi
    rw [BitVec.getLsbD] at hz
    rw [hz] at hbit
    exact Bool.false_ne_true hbit
  exact Nat.mod_eq_zero_of_dvd hdvd

theorem carrySplice_carryClear (l : Fin 4) (n : NodeM) :
    carrySplice l (carryClear l n) (carryTarget l n) = n := by
  have hP := htP_le_14 l
  rcases n with ⟨lo, hi, q⟩
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [carrySplice, carryClear, carryTarget, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and,
    Nat.testBit_two_pow_sub_one, Nat.mod_mod]
  by_cases hiP : i < htP l
  · simp only [hiP, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
      Nat.testBit_mod_two_pow, Bool.true_and]
    rfl
  · simp only [hiP, decide_false, Bool.not_false, Bool.and_true,
      Nat.testBit_mod_two_pow, Bool.false_and, Bool.or_false]

theorem carryClear_carrySplice (l : Fin 4) (n : NodeM) (t : Nat) :
    carryClear l (carrySplice l n t) = carryClear l n := by
  have hP := htP_le_14 l
  rcases n with ⟨lo, hi, q⟩
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [carryClear, carrySplice, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  by_cases hiP : i < htP l
  · simp [hiP]
  · simp [hiP, Nat.testBit_mod_two_pow]

theorem carryTarget_carrySplice (l : Fin 4) (n : NodeM) (t : Nat)
    (hclear : carryTarget l n = 0) (ht : t < 2 ^ htP l) :
    carryTarget l (carrySplice l n t) = t := by
  have hP := htP_le_14 l
  unfold carryTarget carrySplice
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hiP : i < htP l
  · simp only [hiP, decide_true, Bool.true_and]
    have hi64 : i < 64 := by omega
    have hbit : (n.1 ||| BitVec.ofNat 64 (t % 2 ^ htP l)).getLsbD i =
        (n.1.getLsbD i || (BitVec.ofNat 64 (t % 2 ^ htP l)).getLsbD i) := BitVec.getLsbD_or
    change (n.1 ||| BitVec.ofNat 64 (t % 2 ^ htP l)).getLsbD i = t.testBit i
    rw [hbit, BitVec.getLsbD_ofNat]
    simp only [hi64, decide_true, Bool.true_and, Nat.mod_eq_of_lt ht]
    have h0 : n.1.getLsbD i = false := by
      have := Nat.testBit_mod_two_pow n.1.toNat (htP l) i
      rw [show n.1.toNat % 2 ^ htP l = 0 from hclear, Nat.zero_testBit,
        decide_eq_true hiP, Bool.true_and] at this
      exact this.symm
    rw [h0, Bool.false_or]
  · simp only [hiP, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem validC_payload_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    payloadC l lo hi < 2 ^ htP l := by
  simp only [wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨hq0, hq1⟩, _⟩, _⟩ := valid
  unfold payloadC
  rw [← htR_mul_Q1 l]
  have h1 : hi.toNat / htLimHiC l + 1 ≤ htQ1 l := hq1
  have h2 : htR l * (hi.toNat / htLimHiC l + 1) ≤ htR l * htQ1 l := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_add, mul_one] at h2
  omega

theorem validC_hi_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    hi.toNat < 5 * 2 ^ 61 := by
  simp only [wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, hq1⟩, _⟩, _⟩ := valid
  calc hi.toNat < htLimHiC l * (hi.toNat / htLimHiC l + 1) := Nat.lt_mul_div_succ _ (htLimHiC_pos l)
    _ ≤ htLimHiC l * htQ1 l := Nat.mul_le_mul_left _ hq1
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

theorem extractDigitC_le_max (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true)
    (c : Fin (htL l)) : extractDigitC l lo hi c ≤ htW l - 1 := by
  have := extractDigitC_lt l lo hi valid c
  have := htW_pos l
  omega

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

/-! ### Exact Bijection: Accepted `(lo, hi)` Pairs for Any Target `t < 2^P` ↔ Valid WOTS Digit Tuples -/

theorem acceptC_inj (l : Fin 4) (t : Nat) {p q : BitVec 64 × BitVec 64}
    (hp : wotsAcceptC l p.1 p.2 t = true) (hq : wotsAcceptC l q.1 q.2 t = true)
    (hd : ∀ c, c < htL l - 1 → carryDigit l p.1 p.2 c = carryDigit l q.1 q.2 c) : p = q := by
  have hw := htW_pos l
  have hLe := htL_eq l
  simp only [wotsAcceptC, wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  obtain ⟨⟨⟨⟨hp0, hp1⟩, -⟩, -⟩, hpt⟩ := hp
  obtain ⟨⟨⟨⟨hq0, hq1⟩, -⟩, -⟩, hqt⟩ := hq
  unfold payloadC at hpt hqt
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
  have hrlo : p.1.toNat % htLimLo l = q.1.toNat % htLimLo l := by
    rw [← ofBaseW_baseWDigit (htW l) hw (htLLo l) (p.1.toNat % htLimLo l) (Nat.mod_lt _ (htLimLo_pos l)),
        ← ofBaseW_baseWDigit (htW l) hw (htLLo l) (q.1.toNat % htLimLo l) (Nat.mod_lt _ (htLimLo_pos l))]
    unfold ofBaseW
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := hd i.val (by omega)
    simp only [carryDigit, i.isLt, ↓reduceIte] at hc
    dsimp only; rw [hc]
  have hrhi : p.2.toNat % htLimHiC l = q.2.toNat % htLimHiC l := by
    rw [← ofBaseW_baseWDigit (htW l) hw (htLHiC l) (p.2.toNat % htLimHiC l) (Nat.mod_lt _ (htLimHiC_pos l)),
        ← ofBaseW_baseWDigit (htW l) hw (htLHiC l) (q.2.toNat % htLimHiC l) (Nat.mod_lt _ (htLimHiC_pos l))]
    unfold ofBaseW
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := hd (htLLo l + i.val) (by omega)
    have hnot : ¬ (htLLo l + i.val < htLLo l) := by omega
    simp only [carryDigit, hnot, ↓reduceIte, Nat.add_sub_cancel_left] at hc
    dsimp only; rw [hc]
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    rw [← Nat.div_add_mod p.1.toNat (htLimLo l), ← Nat.div_add_mod q.1.toNat (htLimLo l), hqlo, hrlo]
  · apply BitVec.eq_of_toNat_eq
    rw [← Nat.div_add_mod p.2.toNat (htLimHiC l), ← Nat.div_add_mod q.2.toNat (htLimHiC l), hqhi, hrhi]

set_option linter.constructorNameAsVariable false in
/-- Exact acceptance count in `(BitVec 64 × BitVec 64)` for ANY target `t < 2^P`: `layerCount l`. -/
theorem card_wotsAcceptC_eq_layerCount (l : Fin 4) (t : Nat) (ht : t < 2 ^ htP l) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => wotsAcceptC l p.1 p.2 t = true)).card =
      layerCount l := by
  rw [← card_tuples_sum_eq_layerCount l]
  have hw := htW_pos l
  have hLe := htL_eq l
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
    have ht1 : t / htR l < htQ1 l := by
      rw [Nat.div_lt_iff_lt_mul hR, mul_comm, htR_mul_Q1 l]
      exact ht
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
        _ ≤ htLimHiC l * htQ1 l := Nat.mul_le_mul_left _ ht1
        _ ≤ 2 ^ 64 := limHiC_payload l
    let p : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 loN, BitVec.ofNat 64 hiN)
    have hp1 : p.1.toNat = loN := by simp only [p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo64]
    have hp2 : p.2.toNat = hiN := by simp only [p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi64]
    have hq0 : p.1.toNat / htLimLo l = t % htR l := by
      rw [hp1, Nat.add_mul_div_left _ _ (htLimLo_pos l), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hq1 : p.2.toNat / htLimHiC l = t / htR l := by
      rw [hp2, Nat.add_mul_div_left _ _ (htLimHiC_pos l), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hrm0 : p.1.toNat % htLimLo l = a := by
      rw [hp1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hrm1 : p.2.toNat % htLimHiC l = b := by
      rw [hp2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdig : ∀ c, (hc : c < htL l - 1) → carryDigit l p.1 p.2 c = (f ⟨c, by omega⟩).val := by
      intro c hc
      unfold carryDigit
      split_ifs with hlt
      · rw [hrm0]
        exact baseWDigit_ofBaseW (htW l) hw (htLLo l) _ (fun i => (f _).isLt) ⟨c, hlt⟩
      · rw [hrm1]
        have hsub : c - htLLo l < htLHiC l := by omega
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
      let g : Nat → Nat := fun c => if h : c < htL l then (f ⟨c, h⟩).val else 0
      have hsplit : ∑ c ∈ Finset.range (htL l), g c =
          (∑ c ∈ Finset.range (htL l - 1), g c) + g (htL l - 1) := by
        conv_lhs => rw [show htL l = (htL l - 1) + 1 by omega]
        exact Finset.sum_range_succ g (htL l - 1)
      have hlastg : g (htL l - 1) = (f ⟨htL l - 1, by omega⟩).val := dif_pos (by omega)
      rw [hsplit, hlastg] at hsumf
      rw [← hsumf]
      congr 1
      unfold carryPrefix
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := Finset.mem_range.mp hc
      simp only [g, show c < htL l by omega, ↓reduceDIte]
      exact hdig c hc'
    have hlast : (f ⟨htL l - 1, by omega⟩).val < htW l := (f _).isLt
    refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAcceptC, wotsValidC,
        Bool.and_eq_true, decide_eq_true_eq]
      have hpay : payloadC l p.1 p.2 = t := by
        unfold payloadC; rw [hq0, hq1]; exact Nat.mod_add_div t _
      refine ⟨⟨⟨⟨by rw [hq0]; exact ht0, by rw [hq1]; exact ht1⟩, by omega⟩, by omega⟩, hpay⟩
    · funext c
      apply Fin.ext
      simp only [extractDigitC]
      split_ifs with hc
      · exact hdig c.val hc
      · have hcl : c = ⟨htL l - 1, by omega⟩ := by ext; dsimp only; omega
        rw [hcl]
        omega

/-! ### Exact 256-Bit Fiber Bounds Over `merkleWords : BitVec 256 → Node` -/

private def splitMerkle256 :
    BitVec 256 ≃ ((BitVec 64 × BitVec 61) × BitVec 3) × (BitVec 64 × BitVec 64) where
  toFun y := (((y.extractLsb' 0 64, y.extractLsb' 64 61), y.extractLsb' 125 3),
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
        by_cases h3 : i - 64 < 61
        · rw [if_pos h3, BitVec.getLsbD_extractLsb']
          have h4 : 64 + (i - 64) = i := by omega
          simp [h3, h4]
        · rw [if_neg h3, BitVec.getLsbD_extractLsb']
          have h4 : i - 64 - 61 < 3 := by omega
          have h5 : 125 + (i - 64 - 61) = i := by omega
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
      rw [BitVec.getLsbD_append, if_pos (by omega : 125 + i < 128),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (125 + i < 64)),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (125 + i - 64 < 61))]
      have : 125 + i - 64 - 61 = i := by omega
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

/-- Exact fiber size of the WOTS digest parse `digestNodeM : BitVec 256 → NodeM` at `target`. -/
theorem card_digestNodeM_eq (target : NodeM) :
    (Finset.univ.filter (fun x : BitVec 256 => digestNodeM x = target)).card =
      8 * (if target.2.2.val = 0 then QUINT_PAIR_0 else QUINT_PAIR_NZ) := by
  have hbij :
      (Finset.univ.filter (fun y : BitVec 256 => digestNodeM y = target)).card =
      ((Finset.univ.filter (fun p : (BitVec 64 × BitVec 61) × BitVec 3 => p.1 = (target.1, target.2.1))) ×ˢ
       (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
         (q.1.toNat % 5 + q.2.toNat % 5) % 5 = target.2.2.val))).card := by
    refine Finset.card_bij (fun y _ => splitMerkle256 y)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          digestNodeM, quintOf, splitMerkle256, Prod.ext_iff, Fin.ext_iff] at hy ⊢
        exact ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩)
      (fun _ _ _ _ h => splitMerkle256.injective h)
      (fun z hz => ⟨splitMerkle256.symm z, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
        have hs := splitMerkle256.apply_symm_apply z
        have h1 : (splitMerkle256.symm z).extractLsb' 0 64 = z.1.1.1 := congrArg (fun u => u.1.1.1) hs
        have h2 : (splitMerkle256.symm z).extractLsb' 64 61 = z.1.1.2 := congrArg (fun u => u.1.1.2) hs
        have h3 : (splitMerkle256.symm z).extractLsb' 128 64 = z.2.1 := congrArg (fun u => u.2.1) hs
        have h4 : (splitMerkle256.symm z).extractLsb' 192 64 = z.2.2 := congrArg (fun u => u.2.2) hs
        simp only [digestNodeM, quintOf, h1, h2, h3, h4, Prod.ext_iff, Fin.ext_iff] at hz ⊢
        exact ⟨hz.1.1, hz.1.2, hz.2⟩, splitMerkle256.apply_symm_apply z⟩)
  rw [hbij, Finset.card_product, card_bv64_pair_quint target.2.2]
  have hlow : (Finset.univ.filter (fun p : (BitVec 64 × BitVec 61) × BitVec 3 => p.1 = (target.1, target.2.1))).card = 8 := by
    rw [show Finset.univ.filter (fun p : (BitVec 64 × BitVec 61) × BitVec 3 => p.1 = (target.1, target.2.1)) =
        ({(target.1, target.2.1)} : Finset (BitVec 64 × BitVec 61)) ×ˢ (Finset.univ : Finset (BitVec 3)) by
      ext ⟨a, b⟩; simp [eq_comm]]
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    let e : BitVec 3 ≃ Fin (2 ^ 3) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]
    decide
  rw [hlow]

/-- Unpack any Merkle-form `p : Node` with `p.2.toNat < 5 * 2^61` back to its unique `NodeM`. -/
def unpackNodeM (p : Node) (h : p.2.toNat < 5 * 2 ^ 61) : NodeM :=
  (p.1, p.2.extractLsb' 0 61, ⟨p.2.toNat / 2 ^ 61, by omega⟩)

theorem packNodeM_unpackNodeM (p : Node) (h : p.2.toNat < 5 * 2 ^ 61) :
    packNodeM (unpackNodeM p h) = p := by
  unfold packNodeM unpackNodeM
  refine Prod.ext rfl ?_
  apply BitVec.eq_of_toNat_eq
  have h1 := packNodeM_snd_toNat (p.1, p.2.extractLsb' 0 61, ⟨p.2.toNat / 2 ^ 61, by omega⟩)
  unfold packNodeM at h1
  dsimp only at h1 ⊢
  rw [h1, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mul_comm, add_comm]
  exact Nat.div_add_mod p.2.toNat (2 ^ 61)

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
      if (unpackNodeM p (validC_hi_lt l p.1 p.2 hvalid)).2.2.val = 0 then
        8 * QUINT_PAIR_0 else 8 * QUINT_PAIR_NZ := by
  let hlt5 := validC_hi_lt l p.1 p.2 hvalid
  let m : NodeM := unpackNodeM p hlt5
  have heq : (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)) =
      Finset.univ.filter (fun x : BitVec 256 => digestNodeM x = m) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold merkleWords
    constructor
    · intro h; exact packNodeM_injective (h.trans (packNodeM_unpackNodeM p hlt5).symm)
    · intro h; rw [h]; exact packNodeM_unpackNodeM p hlt5
  rw [heq, card_digestNodeM_eq m]
  split_ifs <;> rfl

set_option linter.constructorNameAsVariable false in
/-- Lower bound on 256-bit oracle replies accepting for ANY target `t < 2^P`:
    at least `layerCount l * (8 * QUINT_PAIR_NZ)` (within `2^-128` of `layerCount l / (5 * 2^125)`). -/
theorem card_wotsAcceptAns_ge (l : Fin 4) (t : Nat) (ht : t < 2 ^ htP l) :
    layerCount l * (8 * QUINT_PAIR_NZ) ≤
      (Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)).card := by
  let S := Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true)
  have hS : S.card = layerCount l := card_wotsAcceptC_eq_layerCount l t ht
  rw [card_wotsAcceptAns_eq_sum l t]
  calc layerCount l * (8 * QUINT_PAIR_NZ)
      = ∑ _p ∈ S, (8 * QUINT_PAIR_NZ) := by rw [Finset.sum_const, smul_eq_mul, hS]
    _ ≤ ∑ p ∈ S, (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card := by
        refine Finset.sum_le_sum fun p hp => ?_
        dsimp only [S] at hp
        rw [Finset.mem_filter] at hp
        have hvalid : wotsValidC l p.1 p.2 = true := (Bool.and_eq_true _ _ |>.mp hp.2).1
        rw [card_merkleWords_fiber l p hvalid]
        split_ifs
        · exact Nat.mul_le_mul_left 8 (by unfold QUINT_PAIR_0 QUINT_PAIR_NZ; omega)
        · exact le_rfl
    
set_option linter.constructorNameAsVariable false in
/-- Upper bound on 256-bit oracle replies accepting for ANY target `t < 2^P`:
    at most `layerCount l * (8 * QUINT_PAIR_0)`. -/
theorem card_wotsAcceptAns_le (l : Fin 4) (t : Nat) (ht : t < 2 ^ htP l) :
    (Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)).card ≤
      layerCount l * (8 * QUINT_PAIR_0) := by
  let S := Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true)
  have hS : S.card = layerCount l := card_wotsAcceptC_eq_layerCount l t ht
  rw [card_wotsAcceptAns_eq_sum l t]
  calc ∑ p ∈ S, (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card
      ≤ ∑ _p ∈ S, (8 * QUINT_PAIR_0) := by
        refine Finset.sum_le_sum fun p hp => ?_
        dsimp only [S] at hp
        rw [Finset.mem_filter] at hp
        have hvalid : wotsValidC l p.1 p.2 = true := (Bool.and_eq_true _ _ |>.mp hp.2).1
        rw [card_merkleWords_fiber l p hvalid]
        split_ifs
        · exact le_rfl
        · exact Nat.mul_le_mul_left 8 (by unfold QUINT_PAIR_0 QUINT_PAIR_NZ; omega)
    _ = layerCount l * (8 * QUINT_PAIR_0) := by rw [Finset.sum_const, smul_eq_mul, hS]

end ShrincsGolfCandidate.F5_2871.Digits
