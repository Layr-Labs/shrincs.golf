import ShrincsGolfCandidate.F5_2871.Digits
import ShrincsGolfCandidate.F5_2871.Requests
import ShrincsGolfCandidate.F5_2871.OccNumeric
import ShrincsGolfCandidate.F5_2871.OccLocalTables
import ShrincsGolfCandidate.F5_2871.BgsCode

set_option Elab.async false

section

/-!
# F5_2871 One-Pass WOTS+C Digest Carry (PR #291, Radix-5 Merkle Form)

The digest words `(lo, hi) = merkleWords ans` (`lo = w0`, `hi = (w1 & (2^61-1)) + quintOf(ans)*2^61 < 5*2^61`)
hold the first `L - 1` base-`w` digits and a power-of-2 carried payload `t < 2^P`:
- `lo = d_0 … d_{lLo-1} + w^lLo · q0` (`q0 < R`),
- `hi = d_{lLo} … d_{L-2} + w^lHiC · q1` (`q1 < Q1`, `R * Q1 = 2^P`),
- `t = q0 + R · q1 < 2^P`,
- `d_{L-1} = S - Σ_{c < L-1} d_c ∈ [0, w)`.

Layer carry parameters (`P = [13, 14, 13, 11]`, 51 carried bits total):
- `L0`: `lLo = 11, lHiC = 11, R = 128,  Q1 = 64,   P = 13`
- `L1`: `lLo = 10, lHiC = 11, R = 1024, Q1 = 16,   P = 14`
- `L2`: `lLo = 11, lHiC = 9,  R = 2,    Q1 = 4096, P = 13`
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
  | ⟨0, _⟩ => 128
  | ⟨1, _⟩ => 1024
  | ⟨2, _⟩ => 2
  | _ => 512

/-- High-word quotient bound `Q1 = 2^P / R`. -/
def htQ1 : Fin 4 → Nat
  | ⟨0, _⟩ => 64
  | ⟨1, _⟩ => 16
  | ⟨2, _⟩ => 4096
  | _ => 4

/-- Payload bits carried into `auth[l][0].lo`: `[13, 14, 13, 11]` (51 bits total). -/
def htP : Fin 4 → Nat
  | ⟨0, _⟩ => 13
  | ⟨1, _⟩ => 14
  | ⟨2, _⟩ => 13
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

/-- Exact fiber size of `loNodeM : BitVec 256 → NodeM` at `target`. -/
theorem card_loNodeM_eq (target : NodeM) :
    (Finset.univ.filter (fun x : BitVec 256 => loNodeM x = target)).card =
      8 * (if target.2.2.val = 0 then QUINT_PAIR_0 else QUINT_PAIR_NZ) := by
  have hbij :
      (Finset.univ.filter (fun y : BitVec 256 => loNodeM y = target)).card =
      ((Finset.univ.filter (fun p : (BitVec 64 × BitVec 61) × BitVec 3 => p.1 = (target.1, target.2.1))) ×ˢ
       (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
         (q.1.toNat % 5 + q.2.toNat % 5) % 5 = target.2.2.val))).card := by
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
        have h2 : (splitMerkle256.symm z).extractLsb' 64 61 = z.1.1.2 := congrArg (fun u => u.1.1.2) hs
        have h3 : (splitMerkle256.symm z).extractLsb' 128 64 = z.2.1 := congrArg (fun u => u.2.1) hs
        have h4 : (splitMerkle256.symm z).extractLsb' 192 64 = z.2.2 := congrArg (fun u => u.2.2) hs
        simp only [loNodeM, quintOf, h1, h2, h3, h4, Prod.ext_iff, Fin.ext_iff] at hz ⊢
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
      Finset.univ.filter (fun x : BitVec 256 => loNodeM x = m) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold merkleWords
    constructor
    · intro h; exact packNodeM_injective (h.trans (packNodeM_unpackNodeM p hlt5).symm)
    · intro h; rw [h]; exact packNodeM_unpackNodeM p hlt5
  rw [heq, card_loNodeM_eq m]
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
end

section

/-!
# F5_2871 12-Round Model E & Firewall Occupancy DP, Soundness, and Pricing Certificate

Defines the exact `2^224`-scaled integer DP (`f5Inside`, `f5InLower6`, `f5InUpper6`, `pBUHi`),
rational DP soundness lemmas (`scoreTerm_le`, `scoreStepG_le`, `scoreStepGL_le`, `scoreInitial_le`),
and the Pure-Additive Fermat-5 pricing theorem:
`5 * HMSG_ACCEPT_COUNT * grandUpper ≤ (2 * 2^128 - 45) * unit`.
-/

namespace ShrincsGolfCandidate.F5_2871.OccDP

open scoped BigOperators
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccLocalTables
open ShrincsGolfCandidate.F5_2871.BgsCode

set_option maxRecDepth 65536
set_option exponentiation.threshold 10000

/-! ### Exact `2^224`-Scaled Integer DP Definitions -/

/-- Terminal round `11` (`shapeL`, `L = 3`, `d = 8`) starting matrix. -/
def f5TermL (q : Nat) : Mat :=
  tab (q + 1) fun z => tab (z + 1) fun m =>
    round (sum (m + 1) fun v => read (bins 8 q) m v * f5LocalGHi true m v)

/-- Terminal round `5` (`shapeG`, `L = 4`, `d = 16`) starting matrix for Upper-6 DP. -/
def f5TermG (q : Nat) : Mat :=
  tab (q + 1) fun z => tab (z + 1) fun m =>
    round (sum (m + 1) fun v => read (bins 16 q) m v * f5LocalGHi false m v)

/-- Guarded firewall transition tensor `KG` (round `5`, `shapeG`, `L = 4`). -/
def f5KernelG (q : Nat) : Tensor :=
  tab (q + 1) fun z => tab (z + 1) fun m => tab (z + 1) fun j =>
    round2 (sum (m + 1) fun v =>
      if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v)
      else 0)

/-- Guardless Model E transition tensor `KGL` (`is0 = false`, rounds `1..4, 6..10`) or `K0` (`is0 = true`, round `0`). -/
def f5KernelGL (is0 : Bool) (q : Nat) : Tensor :=
  tab (q + 1) fun z => tab (z + 1) fun m => tab (z + 1) fun j =>
    round2 (sum (m + 1) fun v =>
      if v ≤ j then
        read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
      else 0)

/-- Main 12-round DP snapshot after rounds `11, 10, 9, 8, 7, 6` (used for both main DP and Lower-6!). -/
def f5State5 (q : Nat) : Mat :=
  iterate q (bins 16 q) (f5KernelGL false q) 5 (f5TermL q)

/-- Main 12-round DP state after round `0` (before initial `uInit` averaging). -/
def f5State0 (q : Nat) : Mat :=
  step q (bins 16 q) (f5KernelGL true q)
    (iterate q (bins 16 q) (f5KernelGL false q) 4
      (step q (bins 16 q) (f5KernelG q) (f5State5 q)))

/-- Main 12-round Model E DP value at `q` prior signatures in subtree `pos`. -/
def f5Inside (q : Nat) : Nat :=
  initial q (bins 16 q) (bins 4 q) (f5State0 q)

/-- Lower-6 bound extracted directly from the diagonal of `f5State5 q` (valid whenever `rowMaxOK` holds). -/
def f5InLower6 (q : Nat) : Nat :=
  round (sum (q + 1) fun z => read (bins 16 q) q z * read (f5State5 q) z z)

/-- Upper-6 DP state (`r = 5` guarded terminal → `4× KGL` → `1× K0`, 100% disjoint from `l_6..l_10`). -/
def f5UpState0 (q : Nat) : Mat :=
  step q (bins 16 q) (f5KernelGL true q)
    (iterate q (bins 16 q) (f5KernelGL false q) 4 (f5TermG q))

/-- Upper-6 Model E DP value at `q` prior signatures in subtree `pos`. -/
def f5InUpper6 (q : Nat) : Nat :=
  initial q (bins 16 q) (bins 4 q) (f5UpState0 q)

/-! ### Exact Surjection & Firewall Bottom-Up Bound `pBUHi` -/

/-- Exact surjection count `surj(k, 16)` computed via `List.foldl` for fast kernel reduction. -/
def surj16Nat (k : Nat) : Nat :=
  ((List.range 17).foldl (fun (acc : Int) j =>
    let sg : Int := if j % 2 = 1 then -1 else 1
    acc + sg * (chooseFast 16 j : Int) * (((16 - j) ^ k : Nat) : Int)) 0).toNat

/-- Upper bound `min unit (64 * ceil(p_1x(q) * unit))` on `Pr[BU_Upper | q]` and `Pr[BU_Lower | q]`. -/
def pBUHi (q : Nat) : Nat :=
  if q < 16 then 0
  else
    let num := (List.range (q + 1 - 16)).foldl (fun acc d =>
      let k := 16 + d
      acc + chooseFast q k * 240 ^ (q - k) * surj16Nat k) 0
    min unit (64 * ceilDiv (num * unit) (256 ^ q))

theorem pBUHi_le_unit (q : Nat) : pBUHi q ≤ unit := by
  unfold pBUHi; split_ifs
  · exact Nat.zero_le _
  · exact min_le_left _ _

/-! ### Exact Predicted Values (`q = 0..67`) & Pure-Additive Pricing Certificate -/

def f5PredArr : Array Nat := #[
  0, 647526040474850741596357,
  2201125456753179497397328361, 29618880233032909323918631493,
  220023142298886091934272809264, 1187907563704008241577212168229,
  5192880872256767717065922246746, 19456529290348247855945385788537,
  64693675886659634652195218681822, 195392748554997154515358215557735,
  545005353771609838095776240178201, 1421321451636660911973387718609228,
  3498662292870578006797075380150677, 8189988408940650995930248285864451,
  18342586755579032835253826902583690, 39499181823697080723775299805433990,
  82122068898429539610620134273889028, 165420225178651487276419765937646972,
  323789963945083228781881688968934011, 617437559180162006978271201899702918,
  1149580014710150446336504235703280931, 2093832300913728381504623415719594476,
  3737143113870545346327969235237525183, 6546150342881223451868932175122537627,
  11268380418835343172213776304670511988, 19084698715631089209970352636940131020,
  31836344425893183831399073537462135628, 52359430373257226986272343918266028897,
  84972844852688346972718437806360967495, 136183217787400817178440475565809101409,
  215694510067483164035304766504925934150, 337841791195653324072801656542820585156,
  523611373736256079339923473200889173100, 803465850427730101181781353998952796749,
  1221266770210196969517342898821406212083, 1839684805812510537978443222122732335735,
  2747613753735113467485287278207233006672, 4070268661536805837862782499748282846773,
  5982859922886368947529243568213523640420, 8729006939232035197766383332964862674424,
  12645402596075932757465693729652856485146, 18194682751771347308378397215311133443432,
  26009017141527535786405838384063936633435, 36947649030033522578962969160929940561485,
  52172506754599736279153451493542644952112, 73247135207586951441949378453530861237698,
  102265603253894135461850592390357720018163, 142019799691735150471653535250439032963329,
  196215715277643669771586483143467649631117, 269752017944876519985830231065777402274353,
  369077579051238522790630604340636200543999, 502648740534623649240729840052252196570327,
  681512194801744758737959917041383003273995, 920045583210700004656389543354079977466219,
  1236895547115649786467076744285418393782428, 1656162276645576365600249609475654244772952,
  2208890941203515679102778937650174914639391, 2934944161956856334922200064576206007588397,
  3885346387015843503535756241985884697944529, 5125211231381251357420323182168221140247024,
  6737387228507577415858590954686654682303247, 8826986814430118922047330719464552979282404,
  11526998679064338046900131480860982325264728, 15005225990949837036454321899758625843321411,
  19472843745692737272704246499169251126836743, 25194929146694210775725305097341783426185074,
  32503391305852376636539149924284784412399664, 41812812764712447018581947930591883056777343
]

def f5Lo6Arr : Array Nat := #[
  0, 5936727831065316710297461298003303899564648160,
  617724660696270256725090621294359392044234334423, 3335394523019615341500910513319653431405268498420,
  11405075131516419453609317742277525454748805070045, 31013988359230150428042537045217905209038129163845,
  72988191590277992819140778544589484532673215464513, 155120074212411982980982622287389392002306063668204,
  305271025074876264510197530704867735420415081175435, 565414918296358074107045131488786920133685350423466,
  996810375911308716310412460158298759090988170859033, 1686514448262337890166048352626411034041293151308241,
  2755477722765469513659379685436880290015846167286460, 4368491264663812209990525077427414158645615834259550,
  6746289559937853987445637735992934828601979341160266, 10180151129473807785332384460449181935662753154879574,
  15049380076480880995815250610313041698462235112975030, 21842097874760638259315475245957097104159234716314538,
  31179825554485934703249747097194368129090338230127488, 43846392432516530624778818906171863892527212501259437,
  60821768986719188635883202136658211345165245988042918, 83321488688228614654712048252193874826844952018359881,
  112842396858191337088576660366546460708646441492754042, 151215544156146239489114137587149560129416522066085383,
  200667128357708919956589460823431347656069300337497595, 263888480832484486645940308322688318097710459362192949,
  344116193752470668530751960706847806928941885982177028, 445223590680602770416150795632104546161256286467427808,
  571824856913840224528736124609704184219341552616482050, 729393266863144261869340365256969869231013561750598988,
  924395073895884330424760768377525510783679150794122081, 1164440763472923755963985441800739260883909648295631932,
  1458455513089807040304599519465173318948609954046286598, 1816870852467368211464310351823611496436515256394877401,
  2251839674604213890319002040885492715824813929223354741, 2777476912661754984249432888418197507518154528348890903,
  3410128369152168406061842404534029942135355002481813518, 4168670362485111511059719893446096623702147211651219201,
  5074843041541604060176541601138048032627324868377002671, 6153620411525139365016756643495414060730674125858511810,
  7433620313836449381993805822201868118209777218968908984, 8947557809082039001804379538213547473096520779001307467,
  10732745625520267513088150624872437496824504994851347812, 12831645555248020378608759471676130085650028844000247543,
  15292474907227295342386038097480858426446352186805499172, 18169872359854147009221267414260897131600225579781914912,
  21525627796213070342101179730673801648539976651430696223, 25429480952491836237406920670570020333531681938796887984,
  29959993964333955937126225169447559241714043963839187699, 35205503157284284457512971061188054079512670124658508010,
  41265155696072371372177855597464162302052725997284149909, 48250036983442739919218278489493249719726646714960924992,
  56284394982777423383227225688983784164434872309841804654, 65506967930092411446652534470618519688160854220217557626,
  76072422200388218447453621274438064957092345813895665064, 88152907401091934930779732089042300046255203042105352387,
  101939736081775254834380512306753560207991382140169897011, 117645195774837194835323227338506978019538979910383717545,
  135504501416805041192934225566769584180941799358770625023, 155777896544773069040211141266448328060159785760748173601,
  178752912017744270447381145559703415541298853621708289876, 204746791378783048982374089898789599040929993428462082625,
  234109092351483998369907725751181798065559231983604390332, 267224474353912481115435065879773017038530727328393687519,
  304515682315519310244770192356631100661912145276112445887, 346446737498263013682760323905677678390215321111928090889,
  393526346453026738027302120853269324018130066846129370752, 446311539687183813033434485814292946785813788451311697832
]

def f5Up6Arr : Array Nat := #[
  0, 183784611800838836935219664829629918016735513,
  10729540170306558573139105802943125022028060928, 59050272920252924541046558650570633768127816868,
  207131909492928129820643937747834535031546566233, 577528261976303829548280269547827972961889146094,
  1391714466978725501287431267104925159478179965162, 3024544101947796923459305027634312282301558337823,
  6079281465567719970705742145055449472832056748539, 11488501500432390876454611548924312337234789299315,
  20647074301002434476510227757730416247121367307245, 35584488466955705057966650225378886579621110455424,
  59184927756419024138219018327213088366335566816398, 95464809270358187969268403640915733167862276020256,
  149918930179026756490330193670032166457317655103811, 229947965955827562030098556025155897161477253310421,
  345381829174234061136845088739885856618187298124317, 509115347938191376041908963582168276233065845218362,
  737874871611745585117303902055014112484222009670796, 1053136774254061755951655825681897807529484148551510,
  1482221419566702521306390273567766660507859904216207, 2059588992730433496232942766451315546915273098637400,
  2828366712797186810348074146849149564316684819955667, 3842140333942349299033164492323375622303302285364027,
  5167046545638658024090529474870998434005020726133913, 6884206912631906927383617765615007851889270237885981,
  9092548378657354703936444263012806569376827326506756, 11912060117593127842688858909541498707642654165414153,
  15487541677996582680468656601805173152991201675812657, 19992902958893634637747215891583366687894577642412965,
  25636082604915485674202624658438175970582854700536438, 32664657947528600592588730540761496664541599402180403,
  41372226677867541629089117222144208559092695790228126, 52105648048859945946928533676593204252742955736466911,
  65273239604911251111406966194622532003929847772330825, 81354034263117949256311381954381744346221025249837607,
  100908212059331617557180294329486741536641994705168302, 124588831065801557099384038976277232645413882636912345,
  153154992926918375209618992191993113100682275395857448, 187486590190106049637232269868565364005543335664877761,
  228600795176582108984855723043090611017119179150525216, 277670463590086011515703735260762184227226088419667463,
  336044640451543618411181154609204887664451347041957135, 405271371327061140789669235957275577874724876216057114,
  487123038241061881316010380821901310959449071454462212, 583624457193673460023472877863036182370289371129697322,
  697083992892043400030410418833861539281400271485266904, 830127966222109625670947797289596577985425794959152063,
  985738651196165141659948886744665595822726211431344048, 1167296180680784811937487054992221865156289718096525101,
  1378624704210630539529491813896855040832778790699990444, 1624043166700562890385362648397343428755740251200368943,
  1908421103958636416884759429667065536736962018424916212, 2237239879656341094253939044492283763669310161048857857,
  2616659818913493935031217381301350983902378967699884924, 3053593725990427962415988663695618718925374061053760389,
  3555787307839947662236801978948227954254042738242245896, 4131907061549845382462595153524475689914662322814776941,
  4791636222101196961880547588860977696372745358197205479, 5545779407479576180644180747631915222798805147254444640,
  6406376641111095521062455503433745605973028474366015509, 7386827476962255710632314469977820182458438019689088529,
  8502026000555720450424871728453462062325637371906554514, 9768507529731571226727125343908292196672714458617422141,
  11204607892348308979955534604878485242666526831048740346, 12830636214397808535421349205915143859287635750598512335,
  14669062211336837519207332703100494300218926999311033563, 16744719037953495356529860210524165639188237754946457900
]

def f5Predicted (q : Nat) : Nat := f5PredArr.getD q 0
def f5PredLo6 (q : Nat) : Nat := f5Lo6Arr.getD q 0
def f5PredUp6 (q : Nat) : Nat := f5Up6Arr.getD q 0

def pBUArr : Array Nat := #[
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  106091148639889314455118055563112640151552000, 1747188604163177147432725477555011292495872000,
  15233630882329233612762889406653562735296512000, 93468725126610044847177863836469378219507712000,
  452768580572363714055761294761589706533634048000, 1842361898534896896236515985124022822788661248000,
  6544932284675137164499945624580571815485636608000, 20835462676746481250826625916833998666159095808000,
  60562251161803152202720258237456967872114851840000, 162999595174989671081402772521590446819398123520000,
  410635318372015435654620775832920616823863377920000, 976637090719094166591906546008061722343946321920000,
  2208133071322073953368909872912123147531704074240000, 4773144016500205900800325826919844445674864803840000,
  9911327212057904966193494117256914812888245668640000, 19849323579634350845980407180832115705766263474265024,
  38470565900350616964813230438355550362151547105012928, 72369548805048321403415727553812024515528966353662976,
  132475007222844897160967677705211736667253072357172480, 236499089245658343065978695234426458760537662751347968,
  412565071091634931876236597677212889658934417786878592, 704489890781917647680575057975655704666052715207681728,
  1179356107873950397488286700503371306617232933731947776, 1938208124730228011902832090265072084968725602265733888,
  3130957953660218453386326054680218459071110914564150144, 4976895895775420741864950864169034910193393227672753408,
  7792581765919021109514189443018778851233046896381473344, 12029354496019531017191762050540152259632685435017962752,
  18323255043467187060771798307475561375766590300860733632, 27560823738700965923145709988411844764474527720896342528,
  40965024009191369958264729183211051832804781604908971328, 60206476565187763196438165517907353980263442077528777280,
  87546279633563624089707283888838562159956870879826388736, 126017960922262936098548480357514178615780040111342389888,
  179657576130064367800679126055107075921906966840380339904, 253792658573858856207646499622277606203937519367178961472,
  355402657562304412289927170217948753893119007433077400384, 493565703181981803285644260129748607078427457780453564096,
  680009026778396922201615601363111109216501842688632362304, 929783175021293644602327889455087221301336933820633841792,
  1262083307151474308823678493598732115943669633818440994944, 1701244386494678353336667763219034439864168592435538252352,
  2277940995708870191749217023795589575174154873905742782400, 3030626847899626250231004074062970231889137938886936870592,
  4007253860214850143471753091674887220233920217957693558208, 5267315930295231811326394480625877543295674507373616693376,
  6884268336278171770583262531278569154965218718047164829760, 8948379994806242699858800959691824564431216157289422758656,
  11570082684977891421259983023639703356126652459370337089664, 14883888804938058998713359979486191706982600737353661970176,
  19052957296430084927832740400669500330810442591336325044416, 24274396074569058950032566412147043697387485137664406179840
]

theorem pBUArr_eq : (List.range (Q_CUT + 1)).all (fun q => decide (pBUArr.getD q 0 = pBUHi q)) = true := by
  decide +kernel

theorem pBUArr_spec {q : Nat} (hq : q ≤ Q_CUT) : pBUArr.getD q 0 = pBUHi q :=
  of_decide_eq_true (List.all_eq_true.mp pBUArr_eq q (List.mem_range.mpr (by omega)))

def f5Upper : Nat :=
  sum (Q_CUT + 1) (fun q => round (massT37 q * f5Predicted q)) + tail68

def buUpperTerm : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massT37 q * pBUArr.getD q 0 * f5PredLo6 q))

def buLowerTerm : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massT37 q * pBUArr.getD q 0 * f5PredUp6 q))

def buBothTerm : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massT37 q * pBUArr.getD q 0 * pBUArr.getD q 0))

def grandUpper : Nat := f5Upper + buUpperTerm + buLowerTerm + buBothTerm

theorem f5_checked_f5Upper : f5Upper = 3045888377506405924414428265689902 := by decide +kernel
theorem f5_checked_buUpper : buUpperTerm = 10145454621718105180734747032634 := by decide +kernel
theorem f5_checked_buLower : buLowerTerm = 268103578317995395040586050935 := by decide +kernel
theorem f5_checked_buBoth  : buBothTerm  = 47188816223733361586061251369 := by decide +kernel

theorem f5_checked_grand_upper : grandUpper = 3056349124522665758351789660024840 := by
  unfold grandUpper
  rw [f5_checked_f5Upper, f5_checked_buUpper, f5_checked_buLower, f5_checked_buBoth]

/-- Exact Pure-Additive Fermat-5 pricing certificate (`coverageRisk = (2 * 2^128 - 45) * baseUnit`). -/
theorem f5_priced : 5 * HMSG_ACCEPT_COUNT * grandUpper ≤ (2 * 2 ^ 128 - 45) * unit := by
  rw [f5_checked_grand_upper]
  decide +kernel

/-! ### Exact Rational DP Operators & Soundness Lemmas -/

def scoreTerm (d : Nat) (loc : Nat → Nat → ℚ) (m : Nat) : ℚ :=
  ∑ v ∈ Finset.range (m + 1), binomPmf (1 / (d : ℚ)) m v * loc m v

def scoreStepG (loc : Nat → Nat → ℚ) (old : Nat → Nat → ℚ) (q z m : Nat) : ℚ :=
  ∑ v ∈ Finset.range (m + 1),
    binomPmf (1 / 16) m v * loc m v *
      ∑ a ∈ Finset.range (z - m + 1),
        binomPmf (1 / 16) (z - m) a *
          ∑ b ∈ Finset.range (q - z + 1),
            binomPmf (1 / 16) (q - z) b * old (v + a + b) (v + a)

def scoreStepGL (loc : Nat → Nat → Nat → ℚ) (old : Nat → Nat → ℚ) (q z m : Nat) : ℚ :=
  ∑ v ∈ Finset.range (m + 1),
    binomPmf (1 / 16) m v *
      ∑ a ∈ Finset.range (z - m + 1),
        binomPmf (1 / 16) (z - m) a * loc v (m - v) (z - m - a) *
          ∑ b ∈ Finset.range (q - z + 1),
            binomPmf (1 / 16) (q - z) b * old (v + a + b) (v + a)

def scoreInitial (old : Nat → Nat → ℚ) (q : Nat) : ℚ :=
  ∑ z ∈ Finset.range (q + 1),
    binomPmf (1 / 16) q z *
      ∑ m ∈ Finset.range (z + 1),
        binomPmf (1 / 4) z m * old z m

theorem scoreTerm_le (isL : Bool) (d q z m : Nat) (hd : d = if isL then 8 else 16)
    (hz : z ≤ q) (hm : m ≤ z) {loc : Nat → Nat → ℚ}
    (h0 : ∀ v ≤ m, 0 ≤ loc m v) (hloc : ∀ v ≤ m, loc m v ≤ interp (f5LocalGHi isL m v)) :
    scoreTerm d loc m ≤ interp (read (if isL then f5TermL q else f5TermG q) z m) := by
  have hd1 : 1 ≤ d := by subst hd; cases isL <;> decide
  have hm' : m ≤ q := le_trans hm hz
  have hread : read (if isL then f5TermL q else f5TermG q) z m =
      round (sum (m + 1) fun v => bin d m v * f5LocalGHi isL m v) := by
    cases isL
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, f5TermG]
      change ((tab (q + 1) _).getD z #[]).getD m 0 = _
      rw [tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
      congr 1; apply list_sum_congr; intro v hv
      have hv' := List.mem_range.mp hv; rw [read_bins _ _ _ _ hm' (by omega)]
    · simp only [hd, ↓reduceIte, f5TermL]
      change ((tab (q + 1) _).getD z #[]).getD m 0 = _
      rw [tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
      congr 1; apply list_sum_congr; intro v hv
      have hv' := List.mem_range.mp hv; rw [read_bins _ _ _ _ hm' (by omega)]
  rw [hread]
  unfold scoreTerm
  exact sum_mul_round
    (fun v _ => binomPmf_inv_nonneg d m v hd1)
    (fun v hv => h0 v (by omega))
    (fun v hv => bin_spec d m v hd1 (by omega))
    (fun v hv => hloc v (by omega))

private theorem reindex_va_sum (z m : Nat) (hm : m ≤ z) (F : Nat → Nat → ℚ) (G : Nat → ℚ) :
    (∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (z - m + 1), F v a * G (v + a)) =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1), if v ≤ j ∧ j - v ≤ z - m then F v (j - v) else 0) * G j := by
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v hv
  have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have hsplit : (∑ j ∈ Finset.range (z + 1),
      (if v ≤ j ∧ j - v ≤ z - m then F v (j - v) else 0) * G j) =
      ∑ j ∈ (Finset.range (z + 1)).filter (fun j => v ≤ j ∧ j - v ≤ z - m), F v (j - v) * G j := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [hsplit]
  refine (Finset.sum_bij (fun a _ => v + a) ?_ ?_ ?_ ?_)
  · intro a ha; have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · intro a₁ _ a₂ _ h; omega
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact ⟨j - v, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a _; rw [Nat.add_sub_cancel_left]

theorem scoreStepG_le (q z m : Nat) (hz : z ≤ q) (hm : m ≤ z)
    {loc : Nat → Nat → ℚ} {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hloc0 : ∀ v ≤ m, 0 ≤ loc m v)
    (hloc : ∀ v ≤ m, loc m v ≤ interp (f5LocalGHi false m v))
    (hold0 : ∀ z' ≤ q, ∀ m' ≤ z', 0 ≤ old z' m')
    (hold : ∀ z' ≤ q, ∀ m' ≤ z', old z' m' ≤ interp (read oldMat z' m')) :
    scoreStepG loc old q z m ≤ interp (read (step q (bins 16 q) (f5KernelG q) oldMat) z m) := by
  let tmpQ (j : Nat) : ℚ :=
    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b * old (j + b) j
  let tmpN (j : Nat) : Nat :=
    round (sum (q - z + 1) fun b => read (bins 16 q) (q - z) b * read oldMat (j + b) j)
  have htmp0 (j : Nat) (hj : j ≤ z) : 0 ≤ tmpQ j :=
    Finset.sum_nonneg fun b hb => by
      have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hold0 (j + b) (by omega) j (by omega))
  have htmp (j : Nat) (hj : j ≤ z) : tmpQ j ≤ interp (tmpN j) := by
    unfold tmpQ tmpN
    refine sum_mul_round
      (fun b _ => binomPmf_inv_nonneg 16 _ _ (by decide))
      (fun b hb => hold0 (j + b) (by omega) j (by omega))
      (fun b hb => by
        rw [read_bins 16 q (q - z) b (by omega) (by omega)]
        exact bin_spec 16 (q - z) b (by decide) (by omega))
      (fun b hb => hold (j + b) (by omega) j (by omega))
  have hrew : scoreStepG loc old q z m =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1),
          if v ≤ j ∧ j - v ≤ z - m then
            binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) (j - v)
          else 0) * tmpQ j := by
    rw [← reindex_va_sum z m hm (fun v a => binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) a) tmpQ]
    unfold scoreStepG
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    simp only [tmpQ]; ring
  rw [hrew]
  have hstep_read : read (step q (bins 16 q) (f5KernelG q) oldMat) z m =
      round (sum (z + 1) fun j => read ((f5KernelG q).getD z #[]) m j * tmpN j) := by
    simp only [step, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
    congr 1; apply list_sum_congr; intro j hj
    have hj' := List.mem_range.mp hj
    rw [tab_get _ _ _ hj']; rfl
  rw [hstep_read]
  refine sum_mul_round
    (fun j _ => Finset.sum_nonneg fun v hv => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hloc0 v (by have := Finset.mem_range.mp hv; omega)))
          (binomPmf_inv_nonneg 16 _ _ (by decide))
      · exact le_rfl)
    (fun j hj => htmp0 j (by omega))
    (fun j hj => ?_)
    (fun j hj => htmp j (by omega))
  have hj' : j ≤ z := by omega
  have hk_read : read ((f5KernelG q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v) else 0) := by
    simp only [f5KernelG, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj')]
  rw [hk_read]
  have hsum_le :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j ∧ j - v ≤ z - m then
          binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) (j - v)
        else 0) ≤
      ∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGHi false m v) * interp (read (bins 16 q) (z - m) (j - v))
        else 0 := by
    apply Finset.sum_le_sum; intro v hv
    have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    by_cases hvj : v ≤ j
    · by_cases hzm : j - v ≤ z - m
      · rw [if_pos ⟨hvj, hzm⟩, if_pos hvj, read_bins 16 q m v (by omega) hv',
          read_bins 16 q (z - m) (j - v) (by omega) hzm]
        exact mul_le_mul
          (mul_le_mul (bin_spec 16 m v (by decide) hv') (hloc v hv') (hloc0 v hv') (interp_nonneg _))
          (bin_spec 16 (z - m) (j - v) (by decide) hzm)
          (binomPmf_inv_nonneg 16 _ _ (by decide))
          (mul_nonneg (interp_nonneg _) (interp_nonneg _))
      · rw [if_neg (by omega), if_pos hvj]
        exact mul_nonneg (mul_nonneg (interp_nonneg _) (interp_nonneg _)) (interp_nonneg _)
    · rw [if_neg (by omega), if_neg hvj]
  refine hsum_le.trans ?_
  have hcast :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGHi false m v) * interp (read (bins 16 q) (z - m) (j - v))
        else 0) =
      ((sum (m + 1) fun v =>
        if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v) else 0 : Nat) : ℚ) /
        ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp [interp] <;> ring
  rw [hcast]
  exact interp_round2 _

theorem scoreStepGL_le (is0 : Bool) (q z m : Nat) (hz : z ≤ q) (hm : m ≤ z)
    {loc : Nat → Nat → Nat → ℚ} {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hloc0 : ∀ v ≤ m, ∀ u ≤ z - m, 0 ≤ loc v (m - v) u)
    (hloc : ∀ v ≤ m, ∀ u ≤ z - m, loc v (m - v) u ≤ interp (f5LocalGLHi is0 v (m - v) u))
    (hold0 : ∀ z' ≤ q, ∀ m' ≤ z', 0 ≤ old z' m')
    (hold : ∀ z' ≤ q, ∀ m' ≤ z', old z' m' ≤ interp (read oldMat z' m')) :
    scoreStepGL loc old q z m ≤ interp (read (step q (bins 16 q) (f5KernelGL is0 q) oldMat) z m) := by
  let tmpQ (j : Nat) : ℚ :=
    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b * old (j + b) j
  let tmpN (j : Nat) : Nat :=
    round (sum (q - z + 1) fun b => read (bins 16 q) (q - z) b * read oldMat (j + b) j)
  have htmp0 (j : Nat) (hj : j ≤ z) : 0 ≤ tmpQ j :=
    Finset.sum_nonneg fun b hb => by
      have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hold0 (j + b) (by omega) j (by omega))
  have htmp (j : Nat) (hj : j ≤ z) : tmpQ j ≤ interp (tmpN j) := by
    unfold tmpQ tmpN
    refine sum_mul_round
      (fun b _ => binomPmf_inv_nonneg 16 _ _ (by decide))
      (fun b hb => hold0 (j + b) (by omega) j (by omega))
      (fun b hb => by
        rw [read_bins 16 q (q - z) b (by omega) (by omega)]
        exact bin_spec 16 (q - z) b (by decide) (by omega))
      (fun b hb => hold (j + b) (by omega) j (by omega))
  have hrew : scoreStepGL loc old q z m =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1),
          if v ≤ j ∧ j - v ≤ z - m then
            binomPmf (1 / 16) m v * loc v (m - v) (z - m - (j - v)) * binomPmf (1 / 16) (z - m) (j - v)
          else 0) * tmpQ j := by
    rw [← reindex_va_sum z m hm (fun v a => binomPmf (1 / 16) m v * loc v (m - v) (z - m - a) * binomPmf (1 / 16) (z - m) a) tmpQ]
    unfold scoreStepGL
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    simp only [tmpQ]; ring
  rw [hrew]
  have hstep_read : read (step q (bins 16 q) (f5KernelGL is0 q) oldMat) z m =
      round (sum (z + 1) fun j => read ((f5KernelGL is0 q).getD z #[]) m j * tmpN j) := by
    simp only [step, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
    congr 1; apply list_sum_congr; intro j hj
    have hj' := List.mem_range.mp hj
    rw [tab_get _ _ _ hj']; rfl
  rw [hstep_read]
  refine sum_mul_round
    (fun j _ => Finset.sum_nonneg fun v hv => by
      split_ifs with hcond
      · exact mul_nonneg (mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide))
          (hloc0 v (by have := Finset.mem_range.mp hv; omega) _ (by omega)))
          (binomPmf_inv_nonneg 16 _ _ (by decide))
      · exact le_rfl)
    (fun j hj => htmp0 j (by omega))
    (fun j hj => ?_)
    (fun j hj => htmp j (by omega))
  have hj' : j ≤ z := by omega
  have hk_read : read ((f5KernelGL is0 q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then
          read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
        else 0) := by
    simp only [f5KernelGL, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj')]
  rw [hk_read]
  have hsum_le :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j ∧ j - v ≤ z - m then
          binomPmf (1 / 16) m v * loc v (m - v) (z - m - (j - v)) * binomPmf (1 / 16) (z - m) (j - v)
        else 0) ≤
      ∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGLHi is0 v (m - v) (z - m - (j - v))) *
            interp (read (bins 16 q) (z - m) (j - v))
        else 0 := by
    apply Finset.sum_le_sum; intro v hv
    have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    by_cases hvj : v ≤ j
    · by_cases hzm : j - v ≤ z - m
      · rw [if_pos ⟨hvj, hzm⟩, if_pos hvj, read_bins 16 q m v (by omega) hv',
          read_bins 16 q (z - m) (j - v) (by omega) hzm]
        exact mul_le_mul
          (mul_le_mul (bin_spec 16 m v (by decide) hv') (hloc v hv' _ (by omega))
            (hloc0 v hv' _ (by omega)) (interp_nonneg _))
          (bin_spec 16 (z - m) (j - v) (by decide) hzm)
          (binomPmf_inv_nonneg 16 _ _ (by decide))
          (mul_nonneg (interp_nonneg _) (interp_nonneg _))
      · rw [if_neg (by omega), if_pos hvj]
        exact mul_nonneg (mul_nonneg (interp_nonneg _) (interp_nonneg _)) (interp_nonneg _)
    · rw [if_neg (by omega), if_neg hvj]
  refine hsum_le.trans ?_
  have hcast :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGLHi is0 v (m - v) (z - m - (j - v))) *
            interp (read (bins 16 q) (z - m) (j - v))
        else 0) =
      ((sum (m + 1) fun v =>
        if v ≤ j then
          read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
        else 0 : Nat) : ℚ) / ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp [interp] <;> ring
  rw [hcast]
  exact interp_round2 _

theorem scoreInitial_le (q : Nat) {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hold0 : ∀ z ≤ q, ∀ m ≤ z, 0 ≤ old z m)
    (hold : ∀ z ≤ q, ∀ m ≤ z, old z m ≤ interp (read oldMat z m)) :
    scoreInitial old q ≤ interp (initial q (bins 16 q) (bins 4 q) oldMat) := by
  have hsum_le :
      scoreInitial old q ≤
        ∑ z ∈ Finset.range (q + 1),
          ∑ m ∈ Finset.range (z + 1),
            interp (read (bins 16 q) q z) * interp (read (bins 4 q) z m) * interp (read oldMat z m) := by
    unfold scoreInitial
    apply Finset.sum_le_sum; intro z hz
    have hz' : z ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    have hm' : m ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← mul_assoc, read_bins 16 q q z le_rfl hz', read_bins 4 q z m hz' hm']
    exact mul_le_mul
      (mul_le_mul (bin_spec 16 q z (by decide) hz') (bin_spec 4 z m (by decide) hm')
        (binomPmf_inv_nonneg 4 z m (by decide)) (interp_nonneg _))
      (hold z hz' m hm')
      (hold0 z hz' m hm')
      (mul_nonneg (interp_nonneg _) (interp_nonneg _))
  refine hsum_le.trans ?_
  have hcast :
      (∑ z ∈ Finset.range (q + 1),
        ∑ m ∈ Finset.range (z + 1),
          interp (read (bins 16 q) q z) * interp (read (bins 4 q) z m) * interp (read oldMat z m)) =
      ((sum (q + 1) fun z => sum (z + 1) fun m =>
        read (bins 16 q) q z * read (bins 4 q) z m * read oldMat z m : Nat) : ℚ) /
        ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro z _
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    simp only [interp, Nat.cast_mul]; ring
  rw [hcast]
  exact interp_round2 _

end ShrincsGolfCandidate.F5_2871.OccDP
end
