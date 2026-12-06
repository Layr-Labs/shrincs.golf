import ShrincsGolfCandidate.Cubic3S.Security.Proj.BlindProjHFam

/-!
# EXT-15C-H · `BlindProjHTape2899.lean`: the adversary's coins on a pre-sampled tape

`tapeRun tp p i` answers the `i`-th, `(i+1)`-th, … coin query of `p` from the tape `tp` (no coin query remains).
`cb p` bounds both the number of coin queries on any branch and every coin range. `detachedInteract_tape`: under
any fixed hash, the detached interaction with live coins has the law of the interaction with tape coins, the tape
drawn uniformly on `[0, K)²` for any `K ≥ i + cb p`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjH

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Cubic3S.Security.Sim
open ShrincsGolfCandidate.Cubic3S.Security.Circuit (topRootSite)
open ShrincsGolfCandidate.Lib.ProjHGen
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend

abbrev Spec : OracleSpec ((ℕ ⊕ Query) ⊕ Message) := World + SigningSpec cubicSizes
abbrev Tape : Type := ℕ × ℕ → ℕ

def coinOf (tp : Tape) (i n : ℕ) : Fin (n + 1) := ⟨tp (i, n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Answer coin queries from the tape (the `i`-th coin query reads `tp (i, n)`). -/
noncomputable def tapeRun {α : Type} (tp : Tape) : OracleComp Spec α → ℕ → OracleComp Spec α :=
  OracleComp.construct (fun a _ => pure a) (fun q _ recur i =>
    match q, recur with
    | .inl (.inl n), recur => recur (coinOf tp i n) (i + 1)
    | .inl (.inr hq), recur =>
        (liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq))) : OracleComp Spec _) >>= fun u => recur u i
    | .inr msg, recur =>
        (liftM (OracleSpec.query (spec := Spec) (.inr msg)) : OracleComp Spec _) >>= fun u => recur u i)

theorem tapeRun_pure {α : Type} (tp : Tape) (a : α) (i : ℕ) : tapeRun tp (pure a) i = pure a := by
  simp [tapeRun]

theorem tapeRun_coin {α : Type} (tp : Tape) (n : ℕ) (k : Spec.Range (.inl (.inl n)) → OracleComp Spec α) (i : ℕ) :
    tapeRun tp ((liftM (OracleSpec.query (spec := Spec) (.inl (.inl n))) : OracleComp Spec _) >>= k) i =
      tapeRun tp (k (coinOf tp i n)) (i + 1) := by
  simp [tapeRun]

theorem tapeRun_hash {α : Type} (tp : Tape) (hq : Query) (k : Spec.Range (.inl (.inr hq)) → OracleComp Spec α)
    (i : ℕ) :
    tapeRun tp ((liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq)))  : OracleComp Spec _) >>= k) i =
      (liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq))) : OracleComp Spec _) >>= fun u =>
        tapeRun tp (k u) i := by
  simp [tapeRun]

theorem tapeRun_sign {α : Type} (tp : Tape) (msg : Message) (k : Spec.Range (.inr msg) → OracleComp Spec α)
    (i : ℕ) :
    tapeRun tp ((liftM (OracleSpec.query (spec := Spec) (.inr msg))  : OracleComp Spec _) >>= k) i =
      (liftM (OracleSpec.query (spec := Spec) (.inr msg)) : OracleComp Spec _) >>= fun u =>
        tapeRun tp (k u) i := by
  simp [tapeRun]

theorem tapeRun_congr {α : Type} (p : OracleComp Spec α) :
    ∀ (i : ℕ) (tp tp' : Tape), (∀ j n, i ≤ j → tp (j, n) = tp' (j, n)) → tapeRun tp p i = tapeRun tp' p i := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i tp tp' _; simp [tapeRun_pure]
  | query_bind q k ih =>
    intro i tp tp' h
    rcases q with (n | hq) | msg
    · rw [tapeRun_coin, tapeRun_coin]
      have hc : coinOf tp i n = coinOf tp' i n := Fin.ext (by unfold coinOf; dsimp only; rw [h i n le_rfl])
      rw [hc]
      exact ih _ (i + 1) tp tp' (fun j n' hj => h j n' (by omega))
    · rw [tapeRun_hash, tapeRun_hash]
      congr 1; funext u; exact ih u i tp tp' h
    · rw [tapeRun_sign, tapeRun_sign]
      congr 1; funext u; exact ih u i tp tp' h

/-- Coin bound: number of coin queries on any branch, and every coin range, are below `cb p`. -/
noncomputable def cb {α : Type} : OracleComp Spec α → ℕ :=
  OracleComp.construct (fun _ => 0) (fun q _ recur =>
    match q, recur with
    | .inl (.inl n), recur => max (n + 1) (1 + Finset.univ.sup (fun x : Fin (n + 1) => recur x))
    | .inl (.inr _), recur => Finset.univ.sup (fun x : BitVec 256 => recur x)
    | .inr _, recur => Finset.univ.sup (fun x : Option (Bytes cubicSizes.signature) => recur x))

theorem cb_coin {α : Type} (n : ℕ) (k : Spec.Range (.inl (.inl n)) → OracleComp Spec α) :
    cb ((liftM (OracleSpec.query (spec := Spec) (.inl (.inl n))) : OracleComp Spec _) >>= k) =
      max (n + 1) (1 + Finset.univ.sup (fun x : Fin (n + 1) => cb (k x))) := by
  simp [cb]

theorem cb_hash {α : Type} (hq : Query) (k : Spec.Range (.inl (.inr hq)) → OracleComp Spec α) :
    cb ((liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq)))  : OracleComp Spec _) >>= k) =
      Finset.univ.sup (fun x : BitVec 256 => cb (k x)) := by
  simp [cb]

theorem cb_sign {α : Type} (msg : Message) (k : Spec.Range (.inr msg) → OracleComp Spec α) :
    cb ((liftM (OracleSpec.query (spec := Spec) (.inr msg)) : OracleComp Spec _) >>= k) =
      Finset.univ.sup (fun x : Option (Bytes cubicSizes.signature) => cb (k x)) := by
  simp [cb]

/-! ### The tape coupling -/

def tapeList (K : ℕ) : List (ℕ × ℕ) := (List.range K) ×ˢ (List.range K)

theorem tapeList_nodup (K : ℕ) : (tapeList K).Nodup := (List.nodup_range).product (List.nodup_range)

theorem mem_tapeList {K i n : ℕ} (hi : i < K) (hn : n < K) : (i, n) ∈ tapeList K := by
  unfold tapeList; simp [List.mem_product, hi, hn]

/-- The coin law at tape cell `(i, n)`. -/
noncomputable def coinLaw (k : ℕ × ℕ) : ProbComp ℕ :=
  (fun x : Fin (k.2 + 1) => x.val) <$> (query (spec := unifSpec) k.2 : ProbComp (Fin (k.2 + 1)))

noncomputable def TS (K : ℕ) : ProbComp Tape := ShrincsGolfCandidate.Lib.ProjHGen.sampleFnD (tapeList K) 0 coinLaw

/-- One detached hash step under a fixed oracle. -/
noncomputable def detQF (H : Hash) (ω : Sec) (st : DetState) (q : Query) : BitVec 256 × DetState :=
  match allowedAns ω st q with
  | some ans => (ans, st)
  | none => (H q, recordBadDet ω st q (H q))

theorem simulateQ_fixed_detachedQuery (H : Hash) (ω : Sec) (st : DetState) (q : Query) :
    simulateQ (fixed H) (detachedQuery ω st q) = pure (detQF H ω st q) := by
  unfold detachedQuery detQF
  cases allowedAns ω st q with
  | some ans => simp
  | none => simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure]; rfl

theorem coinOf_update (tp : Tape) (i n : ℕ) (x : Fin (n + 1)) :
    coinOf (Function.update tp (i, n) x.val) i n = x := by
  apply Fin.ext; simp [coinOf, Nat.mod_eq_of_lt x.isLt]

theorem detachedInteract_tape (sgn : SignProg) (ω : Sec) (H : Hash) (K : ℕ) {α : Type} :
    ∀ (p : OracleComp Spec α) (i rem srem : ℕ) (st : DetState), i + cb p ≤ K →
      𝒮[simulateQ (fixed H) (detachedInteract sgn ω p rem srem st)] =
        𝒮[TS K >>= fun tp => simulateQ (fixed H) (detachedInteract sgn ω (tapeRun tp p i) rem srem st)] := by
  intro p
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i rem srem st _
    simp only [tapeRun_pure, detachedInteract_pure]
    exact (ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
  | query_bind q k ih =>
    intro i rem srem st hK
    rcases q with (n | hq) | msg
    · rw [cb_coin] at hK
      have hn : n < K := by omega
      have hi : i < K := by omega
      have hk : ∀ x : Fin (n + 1), i + 1 + cb (k x) ≤ K := by
        intro x
        have := Finset.le_sup (f := fun x : Fin (n + 1) => cb (k x)) (Finset.mem_univ x)
        omega
      rw [detachedInteract_query]
      simp only [tapeRun_coin]
      simp only [simulateQ_bind, simulateQ_spec_query]
      change 𝒮[(query (spec := unifSpec) n : ProbComp _) >>= fun x =>
        simulateQ (fixed H) (detachedInteract sgn ω (k x) rem srem st)] = _
      rw [show TS K = ShrincsGolfCandidate.Lib.ProjHGen.sampleFnD (tapeList K) 0 coinLaw from rfl]
      rw [← ShrincsGolfCandidate.Lib.ProjHGen.sampleFnD_absorb (tapeList K) (tapeList_nodup K) 0 coinLaw (i, n) (mem_tapeList hi hn)
        (fun tp => simulateQ (fixed H) (detachedInteract sgn ω (tapeRun tp (k (coinOf tp i n)) (i + 1)) rem srem st))]
      unfold coinLaw
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
      apply evalSPMF_bind_congr'; intro x
      rw [ih x (i + 1) rem srem st (hk x), show TS K = ShrincsGolfCandidate.Lib.ProjHGen.sampleFnD (tapeList K) 0 coinLaw from rfl]
      apply evalSPMF_bind_congr'; intro tp
      rw [coinOf_update, tapeRun_congr (k x) (i + 1) (Function.update tp (i, n) x.val) tp (fun j n' hj => ?_)]
      rw [Function.update_of_ne (fun h => by have := congrArg Prod.fst h; simp at this; omega)]
    · rw [cb_hash] at hK
      have hk : ∀ u : BitVec 256, i + cb (k u) ≤ K := by
        intro u
        have := Finset.le_sup (f := fun x : BitVec 256 => cb (k x)) (Finset.mem_univ u)
        omega
      simp only [tapeRun_hash]
      simp only [detachedInteract_query]
      by_cases h0 : rem = 0
      · simp only [h0, if_true]
        exact (ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
      · simp only [h0, if_false, simulateQ_bind, simulateQ_fixed_detachedQuery, pure_bind]
        exact ih _ i (rem - 1) srem _ (hk _)
    · rw [cb_sign] at hK
      have hk : ∀ u : Option (Bytes cubicSizes.signature), i + cb (k u) ≤ K := by
        intro u
        have := Finset.le_sup (f := fun x : Option (Bytes cubicSizes.signature) => cb (k x)) (Finset.mem_univ u)
        omega
      simp only [tapeRun_sign]
      simp only [detachedInteract_query]
      by_cases h0 : rem = 0 ∨ srem = 0
      · simp only [h0, if_true]
        exact (ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
      · simp only [h0, if_false, simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind]
        exact ih _ i (rem - 1) (srem - 1) _ (hk _)

/-- The tape-coin adversary. -/
noncomputable def advT (tp : Tape) (adv : Adversary cubicSizes) : Adversary cubicSizes := fun pk => tapeRun tp (adv pk) 0

theorem detachedFinal_tape (sgn : SignProg) (ω : Sec) (H : Hash) (Q : ℕ) (adv : Adversary cubicSizes) (K : ℕ)
    (hK : cb (adv (pkRootOf (ω.v.av topRootSite))) ≤ K) :
    𝒮[simulateQ (fixed H) (detachedFinal sgn ω Q adv)] =
      𝒮[TS K >>= fun tp => simulateQ (fixed H) (detachedFinal sgn ω Q (advT tp adv))] := by
  unfold detachedFinal advT
  simp only [simulateQ_bind]
  rw [ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_left (detachedInteract_tape sgn ω H K _ 0 Q (min Q LIFETIME) initDetState
    (by omega))]
  simp only [bind_assoc]

end ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjH
