import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.AssemblyHonest

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyHonest

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Spec
open AssemblyGame Sites
open BlindRates (Table)
open PrivateCoupling (SplitWorld)
open SecBase.FiniteTable (fixed)

set_option backward.isDefEq.respectTransparency false

private def splitFixed (H : Hash) (sk : SecretKey) : QueryImpl SplitWorld ProbComp
  | .inl n => fixed H (.inl n)
  | .inr x => pure (H (PrivateEncoding.wire sk x))

private theorem splitFixed_eq (H : Hash) (sk : SecretKey) :
    QueryImpl.compose (fixed H) (PrivateCoupling.realize sk) = splitFixed H sk := by
  funext op
  cases op with
  | inl n => exact simulateQ_spec_query (fixed H) (.inl n)
  | inr x => exact simulateQ_spec_query (fixed H) (.inr (PrivateEncoding.wire sk x))

private def compiled (H : Hash) (sk : SecretKey) : QueryImpl R3 ProbComp :=
  QueryImpl.compose (splitFixed H sk) (LayerStatements.compile3 nD (LayerStatements.realizeLayer nL))

private theorem forwarded (H : Hash) (sk : SecretKey) (op : SplitWorld.Domain) :
    simulateQ (compiled H sk) (liftM (R3.query (.inl (.inl op))) : OracleComp R3 (SplitWorld.Range op)) =
      splitFixed H sk op :=
  (simulateQ_spec_query (compiled H sk) (.inl (.inl op))).trans (simulateQ_spec_query (splitFixed H sk) op)

private theorem compiled_world (H : Hash) (sk : SecretKey) :
    QueryImpl.compose (compiled H sk) worldR = fixed H := by
  funext op
  cases op with
  | inl n => exact forwarded H sk (.inl n)
  | inr q => exact forwarded H sk (.inr (.inl q))

private theorem split_search (H : Hash) (sk : SecretKey) (accept : BitVec 256 → Prop) [DecidablePred accept]
    (pts : ℕ → Query) (ctr fuel : ℕ) :
    simulateQ (splitFixed H sk) (TapeSplit.splitSearch accept (fun j => pts (ctr + j)) fuel) =
      pure (Labels.transcriptOf H pts (fun a => decide (accept a)) ctr fuel) := by
  induction fuel generalizing ctr with
  | zero => rfl
  | succ fuel ih =>
    rw [TapeSplit.splitSearch, simulateQ_bind, simulateQ_spec_query]
    change (pure (H (pts (ctr + 0))) >>= _) = _
    rw [Nat.add_zero, pure_bind, Labels.transcriptOf]
    by_cases ha : accept (H (pts ctr))
    · simp only [ha, if_true, decide_true, simulateQ_pure]
    · simp only [ha, if_false, decide_false, Bool.false_eq_true, simulateQ_map]
      have hnext : (fun j => pts (ctr + (j + 1))) = (fun j => pts (ctr + 1 + j)) := by
        funext j; congr 1; omega
      rw [hnext, ih, map_pure]

private theorem split_search_zero (H : Hash) (sk : SecretKey) (accept : BitVec 256 → Prop)
    [DecidablePred accept] (pts : ℕ → Query) (fuel : ℕ) :
    simulateQ (splitFixed H sk) (TapeSplit.splitSearch accept pts fuel) =
      pure (Labels.transcriptOf H pts (fun a => decide (accept a)) 0 fuel) := by
  simpa only [Nat.zero_add] using split_search H sk accept pts 0 fuel

private theorem digest_fixed (H : Hash) (sk : SecretKey) (op : TapeDigest.DigestSpec.Domain) :
    simulateQ (splitFixed H sk) (TapeSplit.realize nD op) = simulateQ (fixed H) (honestL3 H sk (.inr op)) := by
  cases op with
  | probe q =>
    rw [TapeSplit.realize, simulateQ_spec_query, honestL3, Circuit.hashCall, simulateQ_spec_query]; rfl
  | request m =>
    rw [TapeSplit.realize, simulateQ_bind, simulateQ_spec_query]
    change (pure (H (randQuery sk m)) >>= _) = _
    rw [pure_bind, simulateQ_map, split_search_zero, map_pure, honestL3, simulateQ_pure]
    have hacc : (fun a => decide (Admissible a)) = fun a => (frozen.parseDigest a).isSome := by
      funext a
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (Spec.frozen_parseDigest_isSome a).symm)
    rw [hacc]; rfl

private theorem layer_fixed (H : Hash) (sk : SecretKey) (op : LayerDigest.LayerSpec.Domain) :
    simulateQ (splitFixed H sk) (LayerStatements.realizeLayer nL op) =
      simulateQ (fixed H) (honestL3 H sk (.inl (.inr op))) := by
  cases op with
  | probe q target =>
    rw [LayerStatements.realizeLayer, simulateQ_spec_query, honestL3, Circuit.hashCall, simulateQ_spec_query]; rfl
  | request key => rw [LayerStatements.realizeLayer, split_search_zero, honestL3, simulateQ_pure]

private noncomputable abbrev honestTab (H : Hash) (sk : SecretKey) :=
  CircuitScheme.honestTable H (LabelsStatements.startOf H sk)

private theorem compiled_labels (H : Hash) (sk : SecretKey) :
    QueryImpl.compose (compiled H sk) (J3 (honestTab H sk)) = QueryImpl.compose (fixed H) (honestL3 H sk) := by
  funext op
  rcases op with (siteOp | layerOp) | digestOp
  · rcases siteOp with w | (disc | node)
    · change simulateQ (compiled H sk) (worldR w) = simulateQ (fixed H) (liftM (World.query w))
      rw [simulateQ_spec_query]; exact congrFun (compiled_world H sk) w
    · rfl
    · rfl
  · exact (simulateQ_spec_query (compiled H sk) (.inl (.inr layerOp))).trans (layer_fixed H sk layerOp)
  · exact (simulateQ_spec_query (compiled H sk) (.inr digestOp)).trans (digest_fixed H sk digestOp)

private def readSeed (acc : Table sites.Site) (v : Site) : OracleComp R3 (Table sites.Site) :=
  match privOf v with
  | some x => (fun y => Function.update acc v y) <$> privateR x
  | none => pure acc

private def setSeed (H : Hash) (sk : SecretKey) (acc : Table sites.Site) (v : Site) : Table sites.Site :=
  match privOf v with
  | some x => Function.update acc v (H (PrivateEncoding.request sk x))
  | none => acc

private theorem read_seed (H : Hash) (sk : SecretKey) (acc : Table sites.Site) (v : Site) :
    simulateQ (compiled H sk) (readSeed acc v) = pure (setSeed H sk acc v) := by
  unfold readSeed setSeed
  cases privOf v with
  | none => rfl
  | some x =>
    have hp : simulateQ (compiled H sk) (privateR x) = pure (H (PrivateEncoding.request sk x)) :=
      forwarded H sk (.inr (.inr x))
    rw [simulateQ_map, hp, map_pure]

private theorem seed_fold (H : Hash) (sk : SecretKey) (vs : List Site) (acc : Table sites.Site) :
    simulateQ (compiled H sk) (vs.foldlM readSeed acc) = pure (vs.foldl (setSeed H sk) acc) := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v vs ih => rw [List.foldlM_cons, simulateQ_bind, read_seed, pure_bind, ih, List.foldl_cons]

private theorem seed_fold_at (H : Hash) (sk : SecretKey) (vs : List Site) (acc : Table sites.Site)
    (v : Site) (x : PrivateEncoding.PrivateInput) (hx : privOf v = some x) :
    vs.foldl (setSeed H sk) acc v = if v ∈ vs then H (PrivateEncoding.request sk x) else acc v := by
  induction vs generalizing acc with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    by_cases hmem : v ∈ ws
    · simp only [hmem, List.mem_cons, or_true, if_true]
    · by_cases he : v = w
      · subst w; simp [hmem, setSeed, hx]
      · simp only [hmem, he, List.mem_cons, or_false, if_false]
        unfold setSeed
        cases privOf w with
        | some _ => exact Function.update_of_ne he _ _
        | none => rfl

private theorem start_eq (H : Hash) (sk : SecretKey) : startOfA H sk = LabelsStatements.startOf H sk := by
  funext v
  cases v <;> try rfl
  case oseed i q c =>
    have hc : c.val < 2 ^ 8 := (c.isLt.trans_le (Spec.layer_chains_le i).1).trans_le (by decide)
    apply congrArg H
    change oseedQuery i q (BitVec.ofNat 8 c.val) sk = seedQuery (wordAH 1 i.val 0 q.toNat) c.val sk
    rw [Spec.oseed_bridge i q.toNat c.val q.isLt hc sk, LabelsProofs.ofNat_addr]
  case fseed idx gc g c =>
    have hg : g.val < 2 ^ 4 := g.isLt.trans_le (by decide)
    have hc : c.val < 2 ^ 8 := c.isLt.trans_le (by decide)
    apply congrArg H
    change fseedQuery idx gc (BitVec.ofNat 4 g.val) (BitVec.ofNat 8 c.val) sk =
      seedQuery (wordAF 6 gc.toNat g.val idx.toNat) c.val sk
    rw [Spec.fseed_bridge idx.toNat gc.toNat g.val c.val idx.isLt gc.isLt hg hc sk,
      LabelsProofs.ofNat_addr, LabelsProofs.ofNat_addr]

private theorem honest_seed_fold (H : Hash) (sk : SecretKey) (junk : Table sites.Site) :
    CircuitScheme.honestTable H ((Finset.univ : Finset Site).toList.foldl (setSeed H sk) junk) = honestTab H sk := by
  apply CircuitScheme.honestTable_unique H _ (CircuitScheme.honestTable_honest H _)
  intro v hv
  obtain ⟨x, hx⟩ : ∃ x, privOf v = some x := by cases v <;> first | exact ⟨_, rfl⟩ | cases hv
  rw [CircuitScheme.honestTable_source _ _ _ hv, seed_fold_at H sk _ _ v x hx, if_pos (by simp), ← start_eq]
  simp only [startOfA, hx]

private theorem psplit_fixed {α : Type} (H : Hash) (sk : SecretKey) (p : LProg3 α) (start : Table sites.Site)
    (hs : CircuitScheme.honestTable H start = honestTab H sk) :
    simulateQ (compiled H sk) (Psplit p start) = run3 H sk p := by
  rw [Psplit, simulateQ_bind, ← QueryImpl.simulateQ_compose (compiled H sk) worldR, compiled_world,
    CircuitScheme.fixed_eval, pure_bind, hs, ← QueryImpl.simulateQ_compose (compiled H sk) (J3 _),
    compiled_labels, QueryImpl.simulateQ_compose, run3]

private theorem pfull_law {α : Type} (H : Hash) (sk : SecretKey) (p : LProg3 α) :
    𝒮[simulateQ (compiled H sk) (Pfull p)] = 𝒮[run3 H sk p] := by
  let base : OracleComp R3 (Table sites.Site) := liftM ($ᵗ Table sites.Site : ProbComp (Table sites.Site))
  unfold Pfull sourcesR
  change 𝒮[simulateQ (compiled H sk) ((base >>= fun junk =>
    (Finset.univ : Finset Site).toList.foldlM readSeed junk) >>= Psplit p)] = _
  simp only [simulateQ_bind, bind_assoc, seed_fold, pure_bind, psplit_fixed H sk p _ (honest_seed_fold H sk _)]
  apply evalSPMF_ext
  intro y
  simp only [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

theorem perHash : AssemblyStatements.PerHash := by
  intro α c H sk
  have hop : QueryImpl.compose (QueryImpl.compose (fixed H) (honestL3 H sk)) labelImpl =
      QueryImpl.compose (fixed H) (realImpl sk) := by
    funext op
    rw [QueryImpl.apply_compose, QueryImpl.simulateQ_compose]
    exact perOpHonest H sk op
  calc
    _ = 𝒮[run3 H sk (simulateQ labelImpl c)] := by
      rw [run3, ← QueryImpl.simulateQ_compose (fixed H) (honestL3 H sk),
        ← QueryImpl.simulateQ_compose _ labelImpl, hop, QueryImpl.simulateQ_compose]
    _ = 𝒮[simulateQ (compiled H sk) (Pfull (simulateQ labelImpl c))] := (pfull_law H sk _).symm
    _ = _ := by rw [compiled, QueryImpl.simulateQ_compose, ← splitFixed_eq, QueryImpl.simulateQ_compose]

end ShrincsGolfCandidate.BigRung.Sec.AssemblyHonest

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyHonest.perHash
