import ShrincsGolfCandidate.W3.Sec.Circuit
import ShrincsGolfCandidate.W3.Sec.Events

/-!
# Blind Circuit Inspection, Billing, Exposed Spec & Relaxed Cutoff (`BlindScheme`)

Provides the clean middle layer between `BlindCore`/`Circuit`/`Events` and `BlindReduction`:
1. `InspectResult` & `inspectParents`: deterministic parent-list inspection against partial
   knowledge `seen : Record D`, returning `.known`, `.different`, or `.guess u x` with full
   soundness lemmas (`inspectParents_known`, `inspectParents_different`, `inspectParents_guess`).
2. `blindAnswer`, `blindUnits`, `blindMeter`, `BlindUnitBound`: observable (flag-erased)
   interpreter for `BlindSpec D` and structural unit-budget accounting (`blindMonitor_fst`,
   `blindBilled_fst`, `blindMeter_eq_billed`, `blindBilled_spent`, `sum_bindingUnits_mul_risk128`).
3. `MarkedDomain Sig` / `MarkedSpec Sig`: clean selective-disclosure query interface separating
   coins, `.honestKeygen`, `.honestSignR`, `.honestSignPow`, `.honestSignBody`, and `.pub`,
   together with:
   - `counted_expand_le_cut`: relaxed-cutoff inequality for any expansion `expand : MarkedSpec → World`
     whose steps each spend at least `markedCost q` hash calls;
   - `HasReservedHonest` & `cut_pub_bound_lt`: proves strictly `< Q` public probes for `Q ≥ 1`;
   - `probes_length_of_pub_bound` & `four_flag_union_bound`.
-/

namespace ShrincsGolfCandidate.W3.Sec.BlindScheme

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Sec.BlindCore
open ShrincsGolfCandidate.W3.Sec.FtsCoverage
open ShrincsGolfCandidate.W3.Sec.Occupancy
open ShrincsGolfCandidate.W3.Sec.Events
open scoped ENNReal

/-! ### 1. Deterministic Parent-List Inspection (`inspectParents`) -/

inductive InspectResult (D : Type) where
  | known
  | different
  | guess (u : D) (x : BitVec 128)
  deriving DecidableEq

/-- Inspect submitted parent inputs `xs` against partial record `seen` for expected parents `ps`. -/
def inspectParents {D : Type} (seen : Record D) :
    List D → List (BitVec 128) → InspectResult D
  | [], [] => .known
  | u :: ps, x :: xs =>
      match seen u with
      | some y =>
          if x == y then inspectParents seen ps xs else .different
      | none =>
          match inspectParents seen ps xs with
          | .different => .different
          | _ => .guess u x
  | _, _ => .different

theorem inspectParents_known {D : Type} {g : Table D} {seen : Record D}
    (hsound : ∀ u y, seen u = some y → y = g u) :
    ∀ {ps : List D} {xs : List (BitVec 128)},
      inspectParents seen ps xs = .known → xs = ps.map g
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [inspectParents] at h
  | [], _ :: _, h => by simp [inspectParents] at h
  | u :: ps, x :: xs, h => by
      simp only [inspectParents] at h
      cases hu : seen u with
      | none =>
          rw [hu] at h
          cases hrest : inspectParents seen ps xs <;> simp [hrest] at h
      | some y =>
          rw [hu] at h
          by_cases hxy : (x == y) = true
          · simp only [hxy, ↓reduceIte] at h
            have hxe : x = y := beq_iff_eq.mp hxy
            rw [List.map_cons, hxe, hsound u y hu, inspectParents_known hsound h]
          · simp [hxy] at h

theorem inspectParents_different {D : Type} {g : Table D} {seen : Record D}
    (hsound : ∀ u y, seen u = some y → y = g u) :
    ∀ {ps : List D} {xs : List (BitVec 128)},
      inspectParents seen ps xs = .different → xs ≠ ps.map g
  | [], [], h => by simp [inspectParents] at h
  | _ :: _, [], _ => by simp
  | [], _ :: _, _ => by simp
  | u :: ps, x :: xs, h => by
      simp only [inspectParents] at h
      cases hu : seen u with
      | none =>
          rw [hu] at h
          cases hrest : inspectParents seen ps xs with
          | known => simp [hrest] at h
          | guess _ _ => simp [hrest] at h
          | different =>
              intro heq
              exact inspectParents_different hsound hrest (List.cons.inj heq).2
      | some y =>
          rw [hu] at h
          by_cases hxy : (x == y) = true
          · simp only [hxy, ↓reduceIte] at h
            intro heq
            exact inspectParents_different hsound h (List.cons.inj heq).2
          · intro heq
            have hxe : x = g u := (List.cons.inj heq).1
            have hyv : x = y := hxe.trans (hsound u y hu).symm
            exact hxy (beq_iff_eq.mpr hyv)

theorem inspectParents_guess {D : Type} {g : Table D} {seen : Record D}
    (hsound : ∀ u y, seen u = some y → y = g u) :
    ∀ {ps : List D} {xs : List (BitVec 128)} {u : D} {x : BitVec 128},
      inspectParents seen ps xs = .guess u x →
        seen u = none ∧ (g u ≠ x → xs ≠ ps.map g)
  | [], [], _, _, h => by simp [inspectParents] at h
  | _ :: _, [], _, _, h => by simp [inspectParents] at h
  | [], _ :: _, _, _, h => by simp [inspectParents] at h
  | v :: ps, y :: xs, u, x, h => by
      simp only [inspectParents] at h
      cases hv : seen v with
      | none =>
          rw [hv] at h
          cases hrest : inspectParents seen ps xs with
          | different => simp [hrest] at h
          | known =>
              simp only [hrest, InspectResult.guess.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨hv, fun hne heq => hne (List.cons.inj heq).1.symm⟩
          | guess _ _ =>
              simp only [hrest, InspectResult.guess.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨hv, fun hne heq => hne (List.cons.inj heq).1.symm⟩
      | some val =>
          rw [hv] at h
          by_cases hyv : (y == val) = true
          · simp only [hyv, ↓reduceIte] at h
            obtain ⟨hnone, himp⟩ := inspectParents_guess hsound h
            exact ⟨hnone, fun hne heq => himp hne (List.cons.inj heq).2⟩
          · simp [hyv] at h

/-! ### 2. Observable Marginal and Structural Billing on `BlindSpec D` -/

section Billing
variable {D : Type}

def blindAnswer (g : Table D) : QueryImpl (BlindSpec D) ProbComp
  | .inl (.inl w) => observeWorld w
  | .inl (.inr (.inl d)) => pure (g d)
  | .inl (.inr (.inr _)) => pure ()
  | .inr _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256))

def blindUnits : (BlindSpec D).Domain → Nat
  | .inl (.inr (.inr _)) => 1
  | .inr _ => 1
  | _ => 0

def blindMeter (g : Table D) : QueryImpl (BlindSpec D) (StateT Nat ProbComp) :=
  fun q n => (fun y => (y, n + blindUnits q)) <$> blindAnswer g q

theorem blindMonitor_fst [DecidableEq D] {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α)
    (gs : Record D × Bool) :
    Prod.fst <$> (simulateQ (blindMonitor g) p).run gs = simulateQ (blindAnswer g) p := by
  induction p using OracleComp.inductionOn generalizing gs with
  | pure a => simp
  | query_bind q k ih =>
      rw [run_simulateQ_query_bind, simulateQ_query_bind, map_bind]
      cases q with
      | inl op =>
          cases op with
          | inl w =>
              change ((((fun y => (y, gs.1, gs.2)) <$> observeWorld w) >>= fun s =>
                  Prod.fst <$> (simulateQ (blindMonitor g) (k s.1)).run s.2) = _)
              rw [bind_map_left]
              exact bind_congr fun y => ih y (gs.1, gs.2)
          | inr op2 =>
              cases op2 with
              | inl d =>
                  change ((pure (g d, Function.update gs.1 d (some (g d)), gs.2) >>= fun s =>
                      Prod.fst <$> (simulateQ (blindMonitor g) (k s.1)).run s.2) = _)
                  simp only [blindAnswer, pure_bind]
                  exact ih (g d) (Function.update gs.1 d (some (g d)), gs.2)
              | inr gx =>
                  obtain ⟨d, x⟩ := gx
                  change ((pure ((), gs.1, gs.2 || ((gs.1 d).isNone && decide (g d = x))) >>= fun s =>
                      Prod.fst <$> (simulateQ (blindMonitor g) (k s.1)).run s.2) = _)
                  simp only [blindAnswer, pure_bind]
                  exact ih () (gs.1, gs.2 || ((gs.1 d).isNone && decide (g d = x)))
      | inr test =>
          cases test with
          | inl pair =>
              obtain ⟨bp, d⟩ := pair
              change ((((fun y : BitVec 256 => (y, gs.1, gs.2 || decide (bp.proj y = g d))) <$> ($ᵗ BitVec 256)) >>=
                  fun s => Prod.fst <$> (simulateQ (blindMonitor g) (k s.1)).run s.2) = _)
              rw [bind_map_left]
              exact bind_congr fun y => ih y (gs.1, gs.2 || decide (bp.proj y = g d))
          | inr pair =>
              obtain ⟨bp, tgt⟩ := pair
              change ((((fun y : BitVec 256 => (y, gs.1, gs.2 || decide (bp.proj y = tgt))) <$> ($ᵗ BitVec 256)) >>=
                  fun s => Prod.fst <$> (simulateQ (blindMonitor g) (k s.1)).run s.2) = _)
              rw [bind_map_left]
              exact bind_congr fun y => ih y (gs.1, gs.2 || decide (bp.proj y = tgt))

theorem blindBilled_fst {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α) :
    Prod.fst <$> blindBilled g p = simulateQ (blindAnswer g) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [blindBilled]
  | query_bind q k ih =>
      rw [simulateQ_query_bind]
      cases q with
      | inl op =>
          cases op with
          | inl w =>
              simp only [blindBilled, OracleComp.construct_query_bind, map_bind, blindAnswer]
              exact bind_congr fun y => ih y
          | inr op2 =>
              cases op2 with
              | inl d =>
                  simp only [blindBilled, OracleComp.construct_query_bind, blindAnswer]
                  exact ih (g d)
              | inr _ =>
                  simp only [blindBilled, OracleComp.construct_query_bind, Functor.map_map, blindAnswer]
                  exact ih ()
      | inr _ =>
          simp only [blindBilled, OracleComp.construct_query_bind, map_bind, Functor.map_map, blindAnswer]
          exact bind_congr fun y => ih y

theorem blindMeter_eq_billed {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α) (n : Nat) :
    (simulateQ (blindMeter g) p).run n = (fun z => (z.1, n + z.2)) <$> blindBilled g p := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure a => simp [blindBilled]
  | query_bind q k ih =>
      rw [run_simulateQ_query_bind]
      simp only [blindMeter, StateT.run, bind_map_left]
      cases q with
      | inl op =>
          cases op with
          | inl w =>
              change (observeWorld w >>= fun y => (simulateQ (blindMeter g) (k y)).run (n + 0)) = _
              simp only [Nat.add_zero, blindBilled, OracleComp.construct_query_bind, map_bind, ih]
          | inr op2 =>
              cases op2 with
              | inl d =>
                  change ((pure (g d) : ProbComp _) >>= fun y => (simulateQ (blindMeter g) (k y)).run (n + 0)) = _
                  rw [pure_bind, Nat.add_zero]
                  exact ih (g d) n
              | inr _ =>
                  change ((pure () : ProbComp _) >>= fun y => (simulateQ (blindMeter g) (k y)).run (n + 1)) = _
                  simp only [pure_bind, blindBilled, OracleComp.construct_query_bind, Functor.map_map, ih]
                  apply congrArg (fun f => f <$> blindBilled g (k ()))
                  funext z
                  simp [Nat.add_comm, Nat.add_left_comm]
      | inr _ =>
          change (($ᵗ BitVec 256) >>= fun y => (simulateQ (blindMeter g) (k y)).run (n + 1)) = _
          simp only [blindBilled, OracleComp.construct_query_bind, map_bind, Functor.map_map, ih]
          apply bind_congr; intro y
          apply congrArg (fun f => f <$> blindBilled g (k y))
          funext z
          simp [Nat.add_comm, Nat.add_left_comm]

def BlindUnitBound {α : Type} (p : OracleComp (BlindSpec D) α) (b : Nat) : Prop :=
  IsQueryBound p b (fun q m => blindUnits q ≤ m) (fun q m => m - blindUnits q)

theorem blindMeter_spent {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α) (b n : Nat)
    (hb : BlindUnitBound p b) :
    ∀ z ∈ support ((simulateQ (blindMeter g) p).run n), z.2 ≤ n + b := by
  induction p using OracleComp.inductionOn generalizing b n with
  | pure a => simp
  | query_bind q k ih =>
      change blindUnits q ≤ b ∧ ∀ y, BlindUnitBound (k y) (b - blindUnits q) at hb
      rw [run_simulateQ_query_bind]
      simp only [blindMeter, StateT.run, bind_map_left]
      intro z hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨y, _, ht⟩ := hz
      have he := ih y (b - blindUnits q) (n + blindUnits q) (hb.2 y) z ht
      omega

theorem blindBilled_spent {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α) (b : Nat)
    (hb : BlindUnitBound p b) :
    ∀ z ∈ support (blindBilled g p), z.2 ≤ b := by
  intro z hz
  have hm : (z.1, 0 + z.2) ∈ support ((simulateQ (blindMeter g) p).run 0) := by
    rw [blindMeter_eq_billed, support_map]
    exact Set.mem_image_of_mem _ hz
  have hle := blindMeter_spent g p b 0 hb (z.1, 0 + z.2) hm
  simpa using hle

theorem sum_bindingUnits_mul_risk128 (qs : List DomainTag) :
    ((qs.map bindingUnits).sum : ENNReal) * risk128 = (qs.map bindingRate).sum := by
  induction qs with
  | nil => simp
  | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, ih, bindingRate]

end Billing

/-! ### 3. Selective-Disclosure Marked Queries (`MarkedDomain Sig`) & Relaxed Cutoff -/

/-- Query domain separating coins, selective honest disclosures (`.honestKeygen`, `.honestSignR`,
`.honestSignPow`, `.honestSignBody`), and public (adversary/verify) queries `.pub`. -/
inductive MarkedDomain (Sig : Type) where
  | coin (n : Nat)
  | honestKeygen
  | honestSignR (m : Message)
  | honestSignPow (m : Message) (r : BitVec 132) (ctr : BitVec 28)
  | honestSignBody (pos : Pos) (idxs : CporsIdx) (hs : CporsH) (r : BitVec 132) (powCtr : BitVec 28)
  | pub (q : Query)

abbrev MarkedSpec (Sig : Type) : OracleSpec (MarkedDomain Sig)
  | .coin n => unifSpec.Range n
  | .honestKeygen => PublicKey
  | .honestSignR _ => BitVec 256
  | .honestSignPow _ _ _ => BitVec 256
  | .honestSignBody _ _ _ _ _ => Option Sig
  | .pub _ => BitVec 256

/-- Lower-bound hash-call cost charged in `cut`: `1` on `.honestKeygen`, `.honestSignR`,
`.honestSignPow`, and `.pub`; `0` on `.coin` and `.honestSignBody` (relaxed lower bound). -/
def markedCost {Sig : Type} : MarkedDomain Sig → Nat
  | .coin _ => 0
  | .honestKeygen => Q_KG
  | .honestSignBody _ _ _ _ _ => 0
  | _ => 1

def isPub {Sig : Type} : MarkedDomain Sig → Bool
  | .pub _ => true
  | _ => false

/-- Erasing the additive call counter from `countedOracle` yields `worldOracle`. -/
theorem counted_erase_eq_world {α : Type} (p : OracleComp World α) (c : QueryCache HashSpec) :
    (fun z => (z.1.1, z.2)) <$> (simulateQ countedOracle p).run.run c =
      (simulateQ worldOracle p).run c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a =>
      simp [WriterT.run_pure, StateT.run_pure]
  | query_bind q k ih =>
      rw [simulateQ_query_bind, WriterT.run_bind, StateT.run_bind, run_simulateQ_query_bind]
      simp [countedOracle, worldOracle, QueryImpl.withAddCost_apply, WriterT.run_bind,
        AddWriterT.run_addTell, WriterT.run_liftM, StateT.run_map, map_bind, Functor.map_map]
      exact bind_congr fun a => ih a.1 a.2

private theorem runCounted_world_bind {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (c : QueryCache HashSpec) :
    (simulateQ countedOracle (p >>= k)).run.run c =
      (simulateQ countedOracle p).run.run c >>= fun step =>
        (fun r => ((r.1.1, Multiplicative.ofAdd
            (Multiplicative.toAdd step.1.2 + Multiplicative.toAdd r.1.2)), r.2)) <$>
          (simulateQ countedOracle (k step.1.1)).run.run step.2 := by
  rw [simulateQ_bind, WriterT.run_bind, StateT.run_bind]
  refine bind_congr fun step => ?_
  rw [StateT.run_map]
  exact congrArg (fun f => f <$> (simulateQ countedOracle (k step.1.1)).run.run step.2)
    (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

/-- **Relaxed cutoff bound** for any macro expansion `expand : MarkedSpec Sig → OracleComp World`:
if each macro step `expand q` spends at least `markedCost q` hash calls under `countedOracle`,
then winning within budget `Q` is bounded by winning under `cut markedCost p Q` in `worldOracle`! -/
theorem counted_expand_le_cut {Sig α : Type}
    (expand : QueryImpl (MarkedSpec Sig) (OracleComp World))
    (hmin : ∀ q c, ∀ z ∈ support ((simulateQ countedOracle (expand q)).run.run c),
      markedCost q ≤ Multiplicative.toAdd z.1.2)
    (p : OracleComp (MarkedSpec Sig) α) (Q : Nat) (c : QueryCache HashSpec) (ev : α → Prop) :
    Pr[fun z => ev z.1.1 ∧ Multiplicative.toAdd z.1.2 ≤ Q |
        (simulateQ countedOracle (simulateQ expand p)).run.run c] ≤
    Pr[fun z => ∃ a, z.1 = some a ∧ ev a |
        (simulateQ worldOracle (simulateQ expand (cut markedCost p Q))).run c] := by
  classical
  induction p using OracleComp.inductionOn generalizing Q c with
  | pure a =>
      simp only [cut_pure, simulateQ_pure, WriterT.run_pure, StateT.run_pure, probEvent_pure]
      by_cases he : ev a <;> simp [he]
  | query_bind q k ih =>
      have hsq : simulateQ expand ((liftM (OracleSpec.query q) : OracleComp (MarkedSpec Sig) _) >>= k) =
          expand q >>= fun y => simulateQ expand (k y) := by
        rw [simulateQ_query_bind]; rfl
      rw [hsq, runCounted_world_bind, probEvent_bind_eq_expectedValue]
      rw [cut_query_bind]
      by_cases hle : markedCost q ≤ Q
      · rw [if_pos hle]
        have hsq2 : simulateQ expand
            ((liftM (OracleSpec.query q) : OracleComp (MarkedSpec Sig) _) >>=
              fun y => cut markedCost (k y) (Q - markedCost q)) =
            expand q >>= fun y => simulateQ expand (cut markedCost (k y) (Q - markedCost q)) := by
          rw [simulateQ_query_bind]; rfl
        rw [hsq2, simulateQ_bind, StateT.run_bind,
          probEvent_bind_eq_expectedValue, ← counted_erase_eq_world (expand q) c, expectedValue_map]
        apply expectedValue_mono_of_support
        intro step hstep
        have hd : markedCost q ≤ Multiplicative.toAdd step.1.2 := hmin q c step hstep
        have hmono : Pr[fun r => ev r.1.1 ∧ Multiplicative.toAdd r.1.2 ≤ Q |
            (fun r => ((r.1.1, Multiplicative.ofAdd
              (Multiplicative.toAdd step.1.2 + Multiplicative.toAdd r.1.2)), r.2)) <$>
              (simulateQ countedOracle (simulateQ expand (k step.1.1))).run.run step.2] ≤
            Pr[fun r => ev r.1.1 ∧ Multiplicative.toAdd r.1.2 ≤ Q - markedCost q |
              (simulateQ countedOracle (simulateQ expand (k step.1.1))).run.run step.2] := by
          rw [probEvent_map]
          apply probEvent_mono
          intro r _ hr
          refine ⟨hr.1, ?_⟩
          have hsum : Multiplicative.toAdd step.1.2 + Multiplicative.toAdd r.1.2 ≤ Q := hr.2
          omega
        exact hmono.trans (ih step.1.1 (Q - markedCost q) step.2)
      · rw [if_neg hle]
        have hzero : expectedValue ((simulateQ countedOracle (expand q)).run.run c)
            (fun step => Pr[fun r => ev r.1.1 ∧ Multiplicative.toAdd r.1.2 ≤ Q |
              (fun r => ((r.1.1, Multiplicative.ofAdd
                (Multiplicative.toAdd step.1.2 + Multiplicative.toAdd r.1.2)), r.2)) <$>
                (simulateQ countedOracle (simulateQ expand (k step.1.1))).run.run step.2]) = 0 := by
          rw [← expectedValue_const (mx := (simulateQ countedOracle (expand q)).run.run c)
            probFailure_eq_zero 0]
          apply expectedValue_congr_of_support
          intro step hstep
          have hd : markedCost q ≤ Multiplicative.toAdd step.1.2 := hmin q c step hstep
          rw [probEvent_map]
          exact probEvent_eq_zero fun r _ hr => by
            have hsum : Multiplicative.toAdd step.1.2 + Multiplicative.toAdd r.1.2 ≤ Q := hr.2
            omega
        rw [hzero]
        exact zero_le

/-- Predicate: `p` unconditionally executes `.honestKeygen` (spending `Q_KG` hash queries)
before any other non-coin query can occur. -/
def StartsWithKeygen {Sig α : Type} : OracleComp (MarkedSpec Sig) α → Prop :=
  OracleComp.construct (fun _ => False) fun q _ rec =>
    match q with
    | .coin _ => ∀ y, rec y
    | .honestKeygen => True
    | _ => False

theorem cut_none_of_lt_qkg {Sig α : Type}
    (expand : QueryImpl (MarkedSpec Sig) (OracleComp World))
    (p : OracleComp (MarkedSpec Sig) α) (hkg : StartsWithKeygen p)
    (Q : Nat) (hlt : Q < Q_KG) (c : QueryCache HashSpec) (ev : α → Prop) :
    Pr[fun z => ∃ a, z.1 = some a ∧ ev a |
        (simulateQ worldOracle (simulateQ expand (cut markedCost p Q))).run c] = 0 := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => exact False.elim hkg
  | query_bind q k ih =>
      rw [cut_query_bind]
      cases q with
      | coin n =>
          simp only [markedCost, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
          have hsq : simulateQ expand
              ((liftM (OracleSpec.query (spec := MarkedSpec Sig) (.coin n))) >>=
                fun y => cut markedCost (k y) Q) =
              expand (.coin n) >>= fun y => simulateQ expand (cut markedCost (k y) Q) := by
            rw [simulateQ_query_bind]; rfl
          rw [hsq, simulateQ_bind, StateT.run_bind, probEvent_bind_eq_expectedValue]
          rw [← expectedValue_const (mx := (simulateQ worldOracle (expand (.coin n))).run c)
            probFailure_eq_zero 0]
          apply expectedValue_congr_of_support
          intro step _
          exact ih step.1 (hkg step.1) step.2
      | honestKeygen =>
          have hnot : ¬ (Q_KG ≤ Q) := by omega
          simp only [markedCost, hnot, ↓reduceIte, simulateQ_pure, StateT.run_pure]
          simp
      | honestSignR _ => exact False.elim hkg
      | honestSignPow _ _ _ => exact False.elim hkg
      | honestSignBody _ _ _ _ _ => exact False.elim hkg
      | pub _ => exact False.elim hkg

theorem cut_pub_bound {Sig α : Type} (p : OracleComp (MarkedSpec Sig) α) :
    ∀ (Q : Nat),
      IsQueryBound (cut markedCost p Q) Q
        (fun q b => (if isPub q then 1 else 0) ≤ b)
        (fun q b => b - (if isPub q then 1 else 0)) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro Q; simp
  | query_bind q k ih =>
      intro Q
      rw [cut_query_bind]
      by_cases hle : markedCost q ≤ Q
      · rw [if_pos hle]
        have hcost : (if isPub q then 1 else 0) ≤ markedCost q := by
          cases q <;> simp [isPub, markedCost, Q_KG]
        refine ⟨hcost.trans hle, fun y => ?_⟩
        have hsub : Q - markedCost q ≤ Q - (if isPub q then 1 else 0) := by omega
        have hmono : ∀ {β : Type} (r : OracleComp (MarkedSpec Sig) β) {b₁ b₂ : Nat}, b₁ ≤ b₂ →
            IsQueryBound r b₁ (fun q b => (if isPub q then 1 else 0) ≤ b)
              (fun q b => b - (if isPub q then 1 else 0)) →
            IsQueryBound r b₂ (fun q b => (if isPub q then 1 else 0) ≤ b)
              (fun q b => b - (if isPub q then 1 else 0)) := by
          intro β r
          induction r using OracleComp.inductionOn with
          | pure _ => intro _ _ _ _; trivial
          | query_bind q' k' ih' =>
              intro b₁ b₂ hle' hb
              exact ⟨hb.1.trans hle', fun y' => ih' y' (Nat.sub_le_sub_right hle' _) (hb.2 y')⟩
        exact hmono (cut markedCost (k y) (Q - markedCost q)) hsub (ih y (Q - markedCost q))
      · rw [if_neg hle]; simp

theorem cut_pub_bound_sub_qkg {Sig α : Type} (p : OracleComp (MarkedSpec Sig) α)
    (hkg : StartsWithKeygen p) (Q : Nat) (hQ : Q_KG ≤ Q) :
    IsQueryBound (cut markedCost p Q) (Q - Q_KG)
      (fun q b => (if isPub q then 1 else 0) ≤ b)
      (fun q b => b - (if isPub q then 1 else 0)) := by
  induction p using OracleComp.inductionOn with
  | pure a => exact False.elim hkg
  | query_bind q k ih =>
      rw [cut_query_bind]
      cases q with
      | coin n =>
          simp only [markedCost, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
          refine ⟨by simp [isPub], fun y => ?_⟩
          change IsQueryBound (pure y >>= fun y' => cut markedCost (k y') Q) ((Q - Q_KG) - 0) _ _
          simpa only [pure_bind, Nat.sub_zero] using ih y (hkg y)
      | honestKeygen =>
          simp only [markedCost, hQ, ↓reduceIte]
          refine ⟨by simp [isPub], fun y => ?_⟩
          change IsQueryBound (pure y >>= fun y' => cut markedCost (k y') (Q - Q_KG)) ((Q - Q_KG) - 0) _ _
          simpa only [pure_bind, Nat.sub_zero] using cut_pub_bound (k y) (Q - Q_KG)
      | honestSignR _ => exact False.elim hkg
      | honestSignPow _ _ _ => exact False.elim hkg
      | honestSignBody _ _ _ _ _ => exact False.elim hkg
      | pub _ => exact False.elim hkg

theorem probes_length_of_pub_bound {Sig α S : Type}
    (step : QueryImpl (MarkedSpec Sig) (StateT S ProbComp))
    (probes : S → List DomainTag)
    (hstep : ∀ q s, ∀ z ∈ support ((step q).run s),
      (probes z.2).length = (probes s).length + (if isPub q then 1 else 0))
    (p : OracleComp (MarkedSpec Sig) α) (B : Nat)
    (hb : IsQueryBound p B (fun q b => (if isPub q then 1 else 0) ≤ b)
      (fun q b => b - (if isPub q then 1 else 0)))
    (s : S) :
    ∀ z ∈ support ((simulateQ step p).run s), (probes z.2).length ≤ (probes s).length + B := by
  induction p using OracleComp.inductionOn generalizing B s with
  | pure a =>
      intro z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; dsimp only; omega
  | query_bind q k ih =>
      rw [run_simulateQ_query_bind]
      intro z hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      have hlen := hstep q s y hy
      have hrest := ih y.1 (B - (if isPub q then 1 else 0)) (hb.2 y.1) y.2 z hz
      have hle : (if isPub q then 1 else 0) ≤ B := hb.1
      omega

/-! ### 4. Four-Flag Union Bound -/

theorem four_flag_union_bound {X Y : Type} (m : ProbComp (X × Y))
    (won : X × Y → Prop) (k a c : X → Prop) (b : Y → Prop)
    (hclass : ∀ z ∈ support m, won z → ((k z.1 ∨ a z.1) ∨ c z.1) ∨ b z.2) :
    Pr[won | m] ≤
      Pr[k | Prod.fst <$> m] + Pr[a | Prod.fst <$> m] +
      Pr[c | Prod.fst <$> m] + Pr[fun z => b z.2 | m] := by
  have h1 : Pr[won | m] ≤ Pr[fun z => ((k z.1 ∨ a z.1) ∨ c z.1) ∨ b z.2 | m] :=
    probEvent_mono hclass
  have h2 := probEvent_or_le m (fun z => (k z.1 ∨ a z.1) ∨ c z.1) (fun z => b z.2)
  have h3 := probEvent_or_le m (fun z => k z.1 ∨ a z.1) (fun z => c z.1)
  have h4 := probEvent_or_le m (fun z => k z.1) (fun z => a z.1)
  have hf (P : X → Prop) : Pr[fun z : X × Y => P z.1 | m] = Pr[P | Prod.fst <$> m] := by
    rw [probEvent_map]; rfl
  refine h1.trans (h2.trans (add_le_add ?_ le_rfl))
  refine h3.trans (add_le_add ?_ (hf c).le)
  exact h4.trans (add_le_add (hf k).le (hf a).le)

end ShrincsGolfCandidate.W3.Sec.BlindScheme

#print axioms ShrincsGolfCandidate.W3.Sec.BlindScheme.inspectParents_known
#print axioms ShrincsGolfCandidate.W3.Sec.BlindScheme.blindMonitor_fst
#print axioms ShrincsGolfCandidate.W3.Sec.BlindScheme.blindBilled_spent
#print axioms ShrincsGolfCandidate.W3.Sec.BlindScheme.counted_expand_le_cut
#print axioms ShrincsGolfCandidate.W3.Sec.BlindScheme.cut_none_of_lt_qkg
#print axioms ShrincsGolfCandidate.W3.Sec.BlindScheme.cut_pub_bound_sub_qkg
#print axioms ShrincsGolfCandidate.W3.Sec.BlindScheme.four_flag_union_bound
