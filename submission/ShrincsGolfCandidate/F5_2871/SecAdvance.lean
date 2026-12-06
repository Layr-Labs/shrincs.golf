import ShrincsGolfCandidate.F5_2871.SaltLedger

/-!
# R2a advance monitor (folded salt)

The monitor flags a first signing whose fresh row is predicted (`SecAdvance.advance`). The ledger
keeps one entry per cached fresh raw `H_MSG` query, with the bit "its answer passed the gate". A
fresh raw query deposits `Selective.deposit` for its entry (expected value at most `rHi`,
`Selective.raw_charge`); the first signing of a message spends the deposits of the entries that
address it (`Selective.sign_charge`) and removes them. `advance_monitor_bound` is the resulting
amortised bound over an adaptive run.
-/

namespace ShrincsGolfCandidate.F5_2871.SecAdvance

open ShrincsGolf Requests SecCodec Spec BgsCode OracleComp OracleSpec OracleComp.EvalDist
open Selective (Entry escrow deposit)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

open private expectedValue_bind expectedValue_pure expectedValue_const from ShrincsGolfCandidate.F5_2871.BlindCore

private def probes : TapeSpec.Domain → List Query
  | .inl (.inr q) => [q]
  | _ => []

variable (tgt) in
private def AdvanceMark (s : SecAdvance.State) :
    (q : TapeSpec.Domain) → TapeSpec.Range q → Prop
  | .inr m, r => s.signed m = none ∧ (SecAdvance.advance tgt) s m r
  | _, _ => False

/-! ### The ledger -/

/-- Entries that address message `m`. -/
private noncomputable def owed (m : Message) (L : List Entry) : List Entry := by
  classical
  exact L.filter fun e => decide (Addresses m e.1)

/-- Entries that remain after the first signing of `m`. -/
private noncomputable def kept (m : Message) (L : List Entry) : List Entry := by
  classical
  exact L.filter fun e => !decide (Addresses m e.1)

private theorem escrow_cons (e : Entry) (L : List Entry) : escrow (e :: L) = deposit e.2 + escrow L := by
  unfold escrow
  rw [List.map_cons, List.sum_cons]

private theorem owed_kept (m : Message) (L : List Entry) :
    escrow (owed m L) + escrow (kept m L) = escrow L := by
  classical
  induction L with
  | nil => simp [owed, kept, escrow]
  | cons e L ih =>
    by_cases h : Addresses m e.1
    · have o : owed m (e :: L) = e :: owed m L := by simp [owed, h]
      have k : kept m (e :: L) = kept m L := by simp [kept, h]
      rw [o, k, escrow_cons, escrow_cons, add_assoc, ih]
    · have o : owed m (e :: L) = owed m L := by simp [owed, h]
      have k : kept m (e :: L) = e :: kept m L := by simp [kept, h]
      rw [o, k, escrow_cons, escrow_cons, ← add_assoc, add_comm (escrow (owed m L)), add_assoc, ih]

variable (tgt) in
/-- Every cached `H_MSG` answer of a message that is not yet signed has a ledger entry. -/
private def Covers (s : State) (L : List Entry) : Prop :=
  ∀ m, s.signed m = none → ∀ q a, Addresses m q → s.cache q = some a → (q, (hmsgAcceptT tgt) a) ∈ L

private theorem covers_initial : (Covers tgt) initial [] := by
  intro m _ q a _ seen
  simp [initial] at seen

variable (tgt) in
/-- The ledger after one oracle call. -/
private noncomputable def debt (s : State) (L : List Entry) :
    (q : TapeSpec.Domain) → TapeSpec.Range q → List Entry
  | .inl (.inr q), a => if (s.cache q).isNone && (tagOf q == 3) then (q, (hmsgAcceptT tgt) a) :: L else L
  | .inr m, _ => if (s.signed m).isNone then kept m L else L
  | _, _ => L

private theorem install_covers {s : State} {L : List Entry} (h : (Covers tgt) s L)
    (m : Message) (r : Row) : (Covers tgt) ((install tgt) s m r) (kept m L) := by
  intro n fresh q a addr seen
  have ne : n ≠ m := by
    rintro rfl
    simp [install] at fresh
  have old : s.signed n = none := by simpa only [install, Function.update_of_ne ne] using fresh
  have miss : (programmedAnswer tgt) m r q = none := by
    cases eq : (programmedAnswer tgt) m r q with
    | none => rfl
    | some _ =>
      exact (ne (addresses_message addr (matches_addresses (programmedAnswer_address eq)))).elim
  rw [install_cache, miss, Option.none_or] at seen
  simp only [kept, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨h _ old q a addr seen, fun other => ne (addresses_message addr other)⟩

private theorem raw_covers {s : State} {L : List Entry} (h : (Covers tgt) s L) (q : Query)
    (out : BitVec 256 × State) (run : out ∈ support (raw q s)) :
    (Covers tgt) out.2 ((debt tgt) s L (.inl (.inr q)) out.1) := by
  rw [raw, support_map] at run
  obtain ⟨⟨v, c⟩, ran, rfl⟩ := run
  rw [randomOracle.run_eq] at ran
  cases memo : s.cache q with
  | some prev =>
    simp only [memo, mem_support_pure_iff, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    simpa [debt, memo] using h
  | none =>
    simp only [memo, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at ran
    obtain ⟨v, _, rfl, rfl⟩ := ran
    intro m unsigned qr a addr seen
    by_cases eq : qr = q
    · subst qr
      have va : v = a := Option.some.inj ((QueryCache.cacheQuery_self s.cache q v).symm.trans seen)
      have tag : tagOf q = 3 := by
        obtain ⟨s0, rfl⟩ := addr
        apply tagOf_reqHMsgFolded
      simp [debt, memo, tag, va]
    · have old : s.cache qr = some a := by
        change s.cache.cacheQuery q v qr = some a at seen
        rwa [QueryCache.cacheQuery_of_ne _ _ eq] at seen
      have member := h m unsigned qr a addr old
      change (qr, (hmsgAcceptT tgt) a) ∈
        (if (s.cache q).isNone && (tagOf q == 3) then (q, (hmsgAcceptT tgt) v) :: L else L)
      split
      · exact List.mem_cons_of_mem _ member
      · exact member

private theorem advance_covers (s : State) (L : List Entry) (h : (Covers tgt) s L)
    (q : TapeSpec.Domain) (out : TapeSpec.Range q × State) (run : out ∈ support (((programmed tgt) q).run s)) :
    (Covers tgt) out.2 ((debt tgt) s L q out.1) := by
  cases q with
  | inl w =>
    cases w with
    | inl n =>
      simp only [programmed, ordinary, StateT.run, support_map] at run
      obtain ⟨_, _, rfl⟩ := run
      exact h
    | inr q => exact raw_covers h _ _ run
  | inr m =>
    cases prev : s.signed m with
    | some r =>
      simp only [programmed, StateT.run, signFrom, prev, map_pure, mem_support_pure_iff] at run
      subst out
      simpa [debt, prev] using h
    | none =>
      simp only [programmed, StateT.run, signFrom, prev, Functor.map_map, support_map] at run
      obtain ⟨r, _, rfl⟩ := run
      simpa [debt, prev, Function.comp_def] using install_covers h m ((effective tgt) s m r)

private noncomputable def rate : TapeSpec.Domain → ENNReal
  | .inl (.inr q) => advanceRate q
  | _ => 0

/-- One step: the flag probability plus the expected ledger afterwards is paid by the fee of the
call and the ledger before. -/
private theorem balance (s : State) (L : List Entry) (cov : (Covers tgt) s L) (q : TapeSpec.Domain) :
    Pr[fun out => (AdvanceMark tgt) s q out.1 | ((programmed tgt) q).run s] +
        expectedValue (((programmed tgt) q).run s) (fun out => escrow ((debt tgt) s L q out.1)) ≤
      rate q + escrow L := by
  classical
  cases q with
  | inl w =>
    cases w with
    | inl n => simp [AdvanceMark, debt, rate, expectedValue_const]
    | inr q =>
      have noMark : Pr[fun out => (AdvanceMark tgt) s (.inl (.inr q)) out.1 |
          ((programmed tgt) (.inl (.inr q))).run s] = 0 := by
        simp [AdvanceMark]
      rw [noMark, zero_add]
      by_cases fresh : s.cache q = none
      · by_cases tag : tagOf q = 3
        · have step : expectedValue (((programmed tgt) (.inl (.inr q))).run s)
              (fun out => escrow ((debt tgt) s L (.inl (.inr q)) out.1)) =
              expectedValue ($ᵗ BitVec 256) (fun a => deposit ((hmsgAcceptT tgt) a)) + escrow L := by
            have shape (a : BitVec 256) : escrow ((debt tgt) s L (.inl (.inr q)) a) =
                deposit ((hmsgAcceptT tgt) a) + escrow L := by
              simp [debt, fresh, tag, escrow_cons]
            simp only [shape]
            change expectedValue (raw q s) (fun out => deposit ((hmsgAcceptT tgt) out.1) + escrow L) = _
            rw [raw, randomOracle.run_eq, fresh]
            simp only [map_eq_pure_bind, bind_assoc, pure_bind, expectedValue_bind, expectedValue_pure]
            rw [← expectedValue_const (p := ($ᵗ BitVec 256 : ProbComp (BitVec 256))) (escrow L)]
            simp only [expectedValue_const]
            rw [OracleComp.EvalDist.expectedValue_add]
            simp only [expectedValue_const]
          rw [step]
          simp only [rate, advanceRate, tag, if_true]
          exact add_le_add Selective.raw_charge le_rfl
        · have same (a : BitVec 256) : (debt tgt) s L (.inl (.inr q)) a = L := by
            have b : (tagOf q == 3) = false := by simp [tag]
            simp [debt, b]
          simp only [same, expectedValue_const]
          exact le_add_self
      · have same (a : BitVec 256) : (debt tgt) s L (.inl (.inr q)) a = L := by
          have seen : (s.cache q).isNone = false := by
            cases h : s.cache q with
            | none => exact (fresh h).elim
            | some _ => rfl
          simp [debt, seen]
        simp only [same, expectedValue_const]
        exact le_add_self
  | inr m =>
    cases prev : s.signed m with
    | some r =>
      simp [AdvanceMark, debt, rate, prev, expectedValue_const]
    | none =>
      have mark : Pr[fun out => (AdvanceMark tgt) s (.inr m) out.1 | ((programmed tgt) (.inr m)).run s] =
          Pr[fun r : Row => (advance tgt) s m r | draw] := by
        simp only [programmed, StateT.run, signFrom, prev, Functor.map_map, probEvent_map,
          Function.comp_def, AdvanceMark, true_and, effective_advance]
      have ledger (out : Row × State) : (debt tgt) s L (.inr m) out.1 = kept m L := by
        simp [debt, prev]
      have owedCov : ∀ q a, Addresses m q → s.cache q = some a → (q, (hmsgAcceptT tgt) a) ∈ owed m L := by
        intro q a addr seen
        simp only [owed, List.mem_filter, decide_eq_true_eq]
        exact ⟨cov m prev q a addr seen, addr⟩
      rw [mark]
      simp only [ledger, expectedValue_const, rate, zero_add]
      exact (add_le_add (Selective.sign_charge s m (owed m L) owedCov) le_rfl).trans (owed_kept m L).le

structure AdvanceObserved (α : Type) where
  output : α
  state : SecAdvance.State
  calls : List Query
  hit : Bool

variable (tgt) in
noncomputable def advanceObserved {α : Type} (p : OracleComp TapeSpec α) :
    SecAdvance.State → ProbComp (AdvanceObserved α) := by
  classical
  exact OracleComp.construct (fun a s => pure ⟨a, s, [], false⟩) (fun q _ rec s => do
    let (v, s') ← ((programmed tgt) q).run s
    (fun z => {z with
      calls := probes q ++ z.calls
      hit := decide ((AdvanceMark tgt) s q v) || z.hit}) <$> rec v s') p

private theorem advance_charge {α : Type} (p : OracleComp TapeSpec α) (s : State) (L : List Entry)
    (inv : (Covers tgt) s L) :
    Pr[fun z => z.hit = true | (advanceObserved tgt) p s] ≤
      expectedValue ((advanceObserved tgt) p s) (fun z => (z.calls.map advanceRate).sum) + escrow L := by
  classical
  induction p using OracleComp.inductionOn generalizing s L with
  | pure a => simp [advanceObserved, construct_pure, expectedValue_pure]
  | query_bind q k ih =>
    let next := ((programmed tgt) q).run s
    let rest (x : TapeSpec.Range q × State) := (advanceObserved tgt) (k x.1) x.2
    let upd (x : TapeSpec.Range q × State) (z : AdvanceObserved α) := {z with
      calls := probes q ++ z.calls, hit := decide ((AdvanceMark tgt) s q x.1) || z.hit}
    let bill (z : AdvanceObserved α) := (z.calls.map advanceRate).sum
    have ident : (probes q |>.map advanceRate).sum = rate q := by
      cases q with
      | inl w => cases w <;> simp [probes, rate]
      | inr m => rfl
    change Pr[fun z => z.hit = true | next >>= fun x => upd x <$> rest x] ≤
      expectedValue (next >>= fun x => upd x <$> rest x) bill + escrow L
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    calc
      _ ≤ expectedValue next (fun x => expectedValue (rest x) bill + escrow ((debt tgt) s L q x.1) +
              if (AdvanceMark tgt) s q x.1 then 1 else 0) := by
        apply expectedValue_mono_of_support
        intro x hx
        rw [probEvent_map]
        by_cases hit : (AdvanceMark tgt) s q x.1
        · simp only [hit, if_true]
          exact probEvent_le_one.trans le_add_self
        · simp only [hit, if_false, add_zero, upd, Function.comp_def, decide_false, Bool.false_or]
          exact ih x.1 x.2 _ (advance_covers s L inv q x hx)
      _ = expectedValue next (fun x => expectedValue (rest x) bill) +
          (Pr[fun x => (AdvanceMark tgt) s q x.1 | next] +
            expectedValue next (fun x => escrow ((debt tgt) s L q x.1))) := by
        simp only [OracleComp.EvalDist.expectedValue_add, expectedValue_ite_one]
        ac_rfl
      _ ≤ expectedValue next (fun x => expectedValue (rest x) bill) + (rate q + escrow L) :=
        add_le_add le_rfl (balance s L inv q)
      _ = _ := by
        simp only [map_eq_pure_bind, expectedValue_bind, expectedValue_pure, upd, bill, List.map_append,
          List.sum_append, ident, OracleComp.EvalDist.expectedValue_add, expectedValue_const]
        ac_rfl

/-- The prior-digest event is paid for by the raw-query transcript. The ledger discharges the
entries of a message at the signer's first use of it. -/
theorem advance_monitor_bound {α : Type} (p : OracleComp TapeSpec α) :
    Pr[fun z => z.hit = true | (advanceObserved tgt) p SecAdvance.initial] ≤
      expectedValue ((advanceObserved tgt) p SecAdvance.initial) (fun z => (z.calls.map advanceRate).sum) := by
  simpa [escrow] using advance_charge p SecAdvance.initial [] covers_initial

private theorem advanceObserved_query {α : Type} (q : TapeSpec.Domain)
    (k : TapeSpec.Range q → OracleComp TapeSpec α) (s : SecAdvance.State) :
    (advanceObserved tgt) ((TapeSpec.query q : OracleComp TapeSpec _) >>= k) s =
      (((programmed tgt) q).run s >>= fun x =>
        (fun z => {z with
          calls := probes q ++ z.calls
          hit := @decide ((AdvanceMark tgt) s q x.1) (Classical.propDecidable _) || z.hit}) <$>
        (advanceObserved tgt) (k x.1) x.2) := by
  simp only [advanceObserved, construct_query_bind]


end ShrincsGolfCandidate.F5_2871.SecAdvance
