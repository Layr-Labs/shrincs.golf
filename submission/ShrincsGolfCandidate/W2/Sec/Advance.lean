import ShrincsGolf.Oracle
import VCVio.EvalDist.Expectation

/-!
# Wave 2 Pre-Signing `R`-Prediction (`Advance`) Amortized Accounting

Proves:
1. `prob_mem_list_bv134`: a fresh uniform `134`-bit randomizer `R` (zero-extended to 17 bytes)
   hits a list `rs` with probability at most `rs.length * 2^-134`.
2. `RLedger` (`List (Message × BitVec 136)`): exact deposit/withdraw potential accounting
   (`deposit` charges `2^-134` per pre-signing `H_msg` query; `withdraw` pays all prior
   queries on `m` out of the potential at cost `0`).
3. `amortized_flag_le`: generic VCVio induction proving that for any adaptive `OracleComp`,
   if each step's flag-raising probability is covered by `paid q + pending l - pending (next q l)`,
   then `Pr[flag = true]` is at most the expected sum of `paid q` on the actual execution.
-/

namespace ShrincsGolfCandidate.W2.Sec.Advance

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

/-- Per-`H_msg`-query `R` prediction fee: `2^-134` (`R` carries `134` uniform bits). -/
noncomputable abbrev advanceFee : ENNReal := ((2 : ENNReal) ^ 134)⁻¹

private theorem card_bv134 : Fintype.card (BitVec 134) = 2 ^ 134 := by simp

/-- A uniform 134-bit randomizer (zero-extended to 136 bits) equals any fixed target with
probability at most `2^-134`. -/
theorem prob_eq_bv134 (target : BitVec 136) :
    Pr[fun r : BitVec 134 => r.setWidth 136 = target | ($ᵗ BitVec 134 : ProbComp (BitVec 134))] ≤
      advanceFee := by
  calc Pr[fun r : BitVec 134 => r.setWidth 136 = target | ($ᵗ BitVec 134 : ProbComp (BitVec 134))]
      ≤ Pr[fun r : BitVec 134 => r = target.setWidth 134 | ($ᵗ BitVec 134 : ProbComp (BitVec 134))] := by
        refine probEvent_mono'' fun r hr => ?_
        rw [← hr]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_setWidth, hi, show i < 136 by omega]
    _ = advanceFee := by
        rw [probEvent_eq_eq_probOutput, probOutput_uniformSample, card_bv134, advanceFee]
        norm_num

/-- A uniform 134-bit randomizer (zero-extended) hits a list `rs` with probability at most
`rs.length * 2^-134`. -/
theorem prob_mem_list_bv134 (rs : List (BitVec 136)) :
    Pr[fun r : BitVec 134 => r.setWidth 136 ∈ rs | ($ᵗ BitVec 134 : ProbComp (BitVec 134))] ≤
      (rs.length : ENNReal) * advanceFee := by
  induction rs with
  | nil =>
      rw [probEvent_eq_zero (fun _ _ h => by simp at h)]
      exact zero_le
  | cons x xs ih =>
      have hsub : Pr[fun r : BitVec 134 => r.setWidth 136 ∈ x :: xs | ($ᵗ BitVec 134 : ProbComp (BitVec 134))] ≤
          Pr[fun r : BitVec 134 => r.setWidth 136 = x | ($ᵗ BitVec 134 : ProbComp (BitVec 134))] +
          Pr[fun r : BitVec 134 => r.setWidth 136 ∈ xs | ($ᵗ BitVec 134 : ProbComp (BitVec 134))] := by
        simpa only [List.mem_cons] using probEvent_or_le ($ᵗ BitVec 134 : ProbComp (BitVec 134))
          (fun r => r.setWidth 136 = x) (fun r => r.setWidth 136 ∈ xs)
      refine hsub.trans ?_
      rw [List.length_cons, Nat.cast_add_one, add_mul, one_mul]
      exact (add_le_add (prob_eq_bv134 x) ih).trans_eq (add_comm _ _)

/-! ### Message-keyed `R` prediction ledger -/

abbrev RLedger := List (Message × BitVec 136)

/-- Stored credit: `2^-134` per unconsumed pre-signing `(m, R*)` query. -/
noncomputable def pending (l : RLedger) : ENNReal := (l.length : ENNReal) * advanceFee

/-- Candidate `R*` values previously queried for message `m`. -/
def targetsFor (l : RLedger) (m : Message) : List (BitVec 136) :=
  (l.filter fun e => decide (e.1 = m)).map Prod.snd

/-- Record a pre-signing `H_msg` query `(m, R*)`. -/
def deposit (m : Message) (r : BitVec 136) (l : RLedger) : RLedger := (m, r) :: l

/-- Consume all pre-signing queries for message `m` when `Sign(m)` draws `R(m)`. -/
def withdraw (m : Message) (l : RLedger) : RLedger :=
  l.filter fun e => decide (e.1 ≠ m)

theorem pending_nil : pending [] = 0 := by simp [pending]

theorem credit_deposit (m : Message) (r : BitVec 136) (l : RLedger) :
    0 + pending (deposit m r l) ≤ advanceFee + pending l := by
  rw [zero_add, pending, pending, deposit, List.length_cons, Nat.cast_add_one, add_mul, one_mul, add_comm]

private theorem length_filter_eq_add_ne (l : RLedger) (m : Message) :
    (l.filter fun e => decide (e.1 = m)).length + (l.filter fun e => decide (e.1 ≠ m)).length =
      l.length := by
  induction l with
  | nil => simp
  | cons e es ih =>
      by_cases h : e.1 = m
      · simp [h] at ih ⊢
        omega
      · simp [h] at ih ⊢
        omega

theorem credit_withdraw (m : Message) (l : RLedger) :
    ((targetsFor l m).length : ENNReal) * advanceFee + pending (withdraw m l) ≤ 0 + pending l := by
  rw [zero_add, targetsFor, List.length_map, pending, pending, withdraw, ← add_mul, ← Nat.cast_add,
    length_filter_eq_add_ne]

/-! ### Generic amortized union bound over adaptive `OracleComp` -/

section Generic
variable {I S L : Type} {spec : OracleSpec I}
variable (step : QueryImpl spec (StateT S ProbComp))
variable (flag : S → Bool) (fee : S → ENNReal)
variable (Inv : S → L → Prop) (next : I → L → L)
variable (pot : L → ENNReal) (risk : I → L → ENNReal) (paid : I → ENNReal)
variable (hit : I → S → (q : I) → spec.Range q → Bool)

/-- Cumulative expected step charge along an adaptive `OracleComp`. -/
noncomputable def sumCharge {α : Type} (charge : I → L → ENNReal)
    (p : OracleComp spec α) (s : S) (l : L) : ENNReal :=
  OracleComp.construct (fun _ _ _ => 0)
    (fun q _ rec s l => charge q l + expectedValue ((step q).run s) (fun x => rec x.1 x.2 (next q l)))
    p s l

theorem unite_flag {α : Type}
    (hstep_hit : (q : I) → S → spec.Range q → Bool)
    (hloss : ∀ q s l, Inv s l →
      Pr[fun x => hstep_hit q s x.1 = true | (step q).run s] ≤ risk q l)
    (hkeeps : ∀ q s l, Inv s l → ∀ z ∈ support ((step q).run s),
      Inv z.2 (next q l) ∧ flag z.2 = (flag s || hstep_hit q s z.1))
    (p : OracleComp spec α) (s : S) (l : L) (hinv : Inv s l) (hclean : flag s = false) :
    Pr[fun z => flag z.2 = true | (simulateQ step p).run s] ≤
      sumCharge step next risk p s l := by
  classical
  induction p using OracleComp.inductionOn generalizing s l with
  | pure v =>
      simp [sumCharge, hclean]
  | query_bind q k ih =>
      rw [run_simulateQ_query_bind, probEvent_bind_eq_expectedValue]
      simp only [sumCharge, OracleComp.construct_query_bind]
      refine le_trans ?_ (add_le_add (hloss q s l hinv) le_rfl)
      rw [← expectedValue_ite_one, ← expectedValue_add]
      apply expectedValue_mono_of_support
      intro z hz
      obtain ⟨hinv', hflag'⟩ := hkeeps q s l hinv z hz
      cases hh : hstep_hit q s z.1
      · simp only [Bool.false_eq_true, if_false, zero_add]
        exact ih z.1 z.2 (next q l) hinv' (by simpa [hh, hclean] using hflag')
      · simp only [if_true]
        exact probEvent_le_one.trans le_self_add

theorem amortize_charge {α : Type}
    (hcredit : ∀ q l, risk q l + pot (next q l) ≤ paid q + pot l)
    (p : OracleComp spec α) (s : S) (l : L) :
    sumCharge step next risk p s l ≤ sumCharge step next (fun q _ => paid q) p s l + pot l := by
  induction p using OracleComp.inductionOn generalizing s l with
  | pure v => simp [sumCharge]
  | query_bind q k ih =>
      simp only [sumCharge, OracleComp.construct_query_bind]
      refine (add_le_add le_rfl (expectedValue_mono ((step q).run s) (fun z => ih z.1 z.2 (next q l)))).trans ?_
      rw [expectedValue_add, expectedValue_const probFailure_eq_zero]
      calc risk q l + (expectedValue ((step q).run s) (fun z => sumCharge step next (fun q _ => paid q) (k z.1) z.2 (next q l)) + pot (next q l))
          = (risk q l + pot (next q l)) + expectedValue ((step q).run s) (fun z => sumCharge step next (fun q _ => paid q) (k z.1) z.2 (next q l)) := by ac_rfl
        _ ≤ (paid q + pot l) + expectedValue ((step q).run s) (fun z => sumCharge step next (fun q _ => paid q) (k z.1) z.2 (next q l)) :=
            add_le_add (hcredit q l) le_rfl
        _ = (paid q + expectedValue ((step q).run s) (fun z => sumCharge step next (fun q _ => paid q) (k z.1) z.2 (next q l))) + pot l := by ac_rfl

theorem accounted_fee {α : Type}
    (hfee : ∀ q s, ∀ z ∈ support ((step q).run s), fee z.2 = paid q + fee s)
    (p : OracleComp spec α) (s : S) (l : L) :
    expectedValue ((simulateQ step p).run s) (fun z => fee z.2) =
      sumCharge step next (fun q _ => paid q) p s l + fee s := by
  induction p using OracleComp.inductionOn generalizing s l with
  | pure v => simp [sumCharge]
  | query_bind q k ih =>
      rw [run_simulateQ_query_bind, expectedValue_bind]
      simp only [sumCharge, OracleComp.construct_query_bind]
      have heq := expectedValue_congr_of_support (mx := (step q).run s) fun z hz =>
        (ih z.1 z.2 (next q l)).trans (congrArg _ (hfee q s z hz))
      rw [heq]
      have hassoc : (fun z : spec.Range q × S =>
            sumCharge step next (fun q _ => paid q) (k z.1) z.2 (next q l) + (paid q + fee s)) =
          (fun z => sumCharge step next (fun q _ => paid q) (k z.1) z.2 (next q l) + (paid q + fee s)) := rfl
      rw [expectedValue_add, expectedValue_const probFailure_eq_zero]
      ac_rfl

/-- **Main amortized bound**: starting with `flag s₀ = false`, `fee s₀ = 0`, and `pot l₀ = 0`,
`Pr[flag = true]` is bounded by the expected accumulated `fee` on the exact same run. -/
theorem amortized_flag_le {α : Type}
    (hstep_hit : (q : I) → S → spec.Range q → Bool)
    (hloss : ∀ q s l, Inv s l →
      Pr[fun x => hstep_hit q s x.1 = true | (step q).run s] ≤ risk q l)
    (hkeeps : ∀ q s l, Inv s l → ∀ z ∈ support ((step q).run s),
      Inv z.2 (next q l) ∧ flag z.2 = (flag s || hstep_hit q s z.1))
    (hcredit : ∀ q l, risk q l + pot (next q l) ≤ paid q + pot l)
    (hfee : ∀ q s, ∀ z ∈ support ((step q).run s), fee z.2 = paid q + fee s)
    (p : OracleComp spec α) (s₀ : S) (l₀ : L)
    (hinv₀ : Inv s₀ l₀) (hclean₀ : flag s₀ = false)
    (hpot₀ : pot l₀ = 0) (hfee₀ : fee s₀ = 0) :
    Pr[fun z => flag z.2 = true | (simulateQ step p).run s₀] ≤
      expectedValue ((simulateQ step p).run s₀) (fun z => fee z.2) := by
  rw [accounted_fee step fee next paid hfee p s₀ l₀, hfee₀, add_zero]
  refine (unite_flag step flag Inv next risk hstep_hit hloss hkeeps p s₀ l₀ hinv₀ hclean₀).trans ?_
  simpa [hpot₀] using amortize_charge step next pot risk paid hcredit p s₀ l₀

end Generic

end ShrincsGolfCandidate.W2.Sec.Advance

#print axioms ShrincsGolfCandidate.W2.Sec.Advance.prob_mem_list_bv134
#print axioms ShrincsGolfCandidate.W2.Sec.Advance.credit_withdraw
#print axioms ShrincsGolfCandidate.W2.Sec.Advance.amortized_flag_le
