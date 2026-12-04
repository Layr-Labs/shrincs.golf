import ShrincsGolfCandidate.BigRung.Sec.Labels
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecFrames

namespace ShrincsGolfCandidate.BigRung.Sec.Labels

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec
open Sites BlindRates Extract.SpecBridge
open BlindDisclosure (Disc)

theorem search_transcript {α : Type} (H : Hash) (inp : ℕ → Query) (acc : BitVec 256 → Option α)
    (ctr fuel : ℕ) :
    Spec.eval H (Spec.search inp acc ctr fuel) =
      let tr := transcriptOf H inp (fun a => (acc a).isSome) ctr fuel
      tr.2.bind fun a => (acc a).map fun x => (ctr + tr.1.length, x) := by
  induction fuel generalizing ctr with
  | zero => rfl
  | succ fuel ih =>
    rw [Spec.search, Spec.eval_ask_bind, transcriptOf]
    cases ha : acc (H (inp ctr)) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, TapeSearch.reject,
        List.length_cons]
      simp only [ih, Nat.add_assoc, Nat.add_comm 1]
    | some x => simp [ha]

theorem digest_search_transcript (H : Hash) (sk : SecretKey) (m : Message) :
    Spec.eval H (Spec.search (Spec.digestInput (T128 (H (randQuery sk m))) m) frozen.parseDigest 0
        (2 ^ frozen.dctrBits)) =
      (honestOutcome H sk m).2.2.bind fun a =>
        (frozen.parseDigest a).map fun f => ((honestOutcome H sk m).2.1.length, f) := by
  simpa only [honestOutcome, Nat.zero_add] using search_transcript H _ frozen.parseDigest 0 _

noncomputable def codeFor (f : Gen.DigestFields) (t : Fin FOREST_TREES) :
    BigRung.Cover.Codeword child := frozenConv (frozen.unrankCodeword (f.ranks.getD t.val 0))

theorem codesOf_parse (a : BitVec 256) (f : Gen.DigestFields) (hf : frozen.parseDigest a = some f) :
    codesOf f = some (codeFor f) := by
  have hr (t : Fin FOREST_TREES) : f.ranks.getD t.val 0 < CODEWORDS := by
    rw [← Spec.frozen_ncode.2.2.2]
    exact parseDigest_rank_lt _ a f hf t.val t.isLt
  have hu (t : Fin FOREST_TREES) : Sec.Cover.unrankCodeword (f.ranks.getD t.val 0) =
      some (codeFor f t) := by
    rw [Sec.Cover.unrankCodeword, dif_pos (hr t), codeFor, (frozenConv_unrank _ (hr t)).1]
  have hs (t : Fin FOREST_TREES) : (Sec.Cover.unrankCodeword (f.ranks.getD t.val 0)).isSome := by
    rw [hu]; rfl
  unfold codesOf
  rw [dif_pos hs]
  apply congrArg some
  funext t
  exact Option.get_of_eq_some _ (hu t)

noncomputable def runL {α : Type} (H : Hash) (sk : SecretKey) (p : LProg α) : ProbComp α :=
  simulateQ (SecBase.FiniteTable.fixed H) (simulateQ (honestL H sk) p)

theorem runL_pure {α : Type} (H : Hash) (sk : SecretKey) (x : α) :
    runL H sk (pure x) = pure x := by simp only [runL, simulateQ_pure]

theorem runL_bind {α β : Type} (H : Hash) (sk : SecretKey) (p : LProg α) (next : α → LProg β) :
    runL H sk (p >>= next) = (runL H sk p >>= fun x => runL H sk (next x)) := by
  simp only [runL, simulateQ_bind]

theorem runL_hash (H : Hash) (sk : SecretKey) (q : Query) :
    runL H sk (hashL q) = pure (H q) := by
  simp only [runL, hashL, simulateQ_spec_query, honestL, Circuit.honestImpl, SecBase.FiniteTable.fixed]

theorem runL_node (H : Hash) (sk : SecretKey) (v : Site) (hv : sites.width v = .w128) :
    runL H sk (nodeL v) = pure (nodeVal H sk v) := by
  simp only [runL, nodeL, simulateQ_spec_query, honestL, Circuit.honestImpl,
    simulateQ_pure, nodeVal]
  exact congrArg (fun y : BitVec 128 => (pure y : ProbComp _)) (if_pos hv)

noncomputable def honestLabs (H : Hash) (sk : SecretKey) (d : Disc) (u : sites.Site) : Option (BitVec 129) :=
  if u ∈ BlindDisclosure.slots d then some (low .w129 (CircuitScheme.honestTable H
    (LabelsStatements.startOf H sk) u)) else none

theorem runL_disc (H : Hash) (sk : SecretKey) (d : Disc) :
    runL H sk (discL d) = pure (honestLabs H sk d) := by
  have hr : simulateQ (honestL H sk) (discL d) = pure (honestLabs H sk d) :=
    simulateQ_spec_query (honestL H sk) (.inl (.inr (.inl d)))
  rw [runL, hr]
  rfl

theorem runL_request (H : Hash) (sk : SecretKey) (m : Message) :
    runL H sk (requestL m) = pure (honestOutcome H sk m) := by
  have hr : simulateQ (honestL H sk) (requestL m) = pure (honestOutcome H sk m) :=
    simulateQ_spec_query (honestL H sk) (.inr (.request m))
  rw [runL, hr, simulateQ_pure]

theorem runL_mapM {α β : Type} (H : Hash) (sk : SecretKey) (xs : List α) (act : α → LProg β)
    (val : α → β) (h : ∀ x ∈ xs, runL H sk (act x) = pure (val x)) :
    runL H sk (xs.mapM act) = pure (xs.map val) := by
  induction xs with
  | nil => exact runL_pure ..
  | cons x xs ih =>
    simp only [List.mapM_cons, runL_bind, h x List.mem_cons_self, pure_bind,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), runL_pure, List.map_cons]

theorem runL_search {α : Type} (H : Hash) (sk : SecretKey) (inp : ℕ → Query)
    (acc : BitVec 256 → Option α) (ctr fuel : ℕ) : runL H sk (searchL inp acc ctr fuel) =
      pure (Spec.eval H (Spec.search inp acc ctr fuel)) := by
  induction fuel generalizing ctr with
  | zero => exact runL_pure ..
  | succ fuel ih =>
    rw [searchL, runL_bind, runL_hash, pure_bind, Spec.search, Spec.eval_ask_bind]
    cases acc (H (inp ctr)) with
    | none => exact ih _
    | some x => exact runL_pure ..

theorem onodeAt_width (i : Fin LAYERS) (e : Fin ((layer i).height + 1)) (g : BitVec 40) :
    sites.width (Site.onodeAt i e g) = .w128 := by
  rcases e with ⟨_ | n, hn⟩ <;> rfl

theorem fnodeAt_width (idx : BitVec 40) (e : Fin (FOREST_HEIGHT + 1)) (g : BitVec 12) :
    sites.width (Site.fnodeAt idx e g) = .w128 := by
  rcases e with ⟨_ | n, hn⟩ <;> rfl

theorem runL_layers (H : Hash) (sk : SecretKey) (idx i : ℕ) (M : BitVec 128) (fuel : ℕ) :
    runL H sk (layersL idx i M fuel) = pure (layersPure H sk idx i M fuel) := by
  induction fuel generalizing i M with
  | zero => exact runL_pure ..
  | succ fuel ih =>
    rw [layersL, runL_bind, runL_search, pure_bind, layersPure]
    cases Spec.eval H (Spec.search (Spec.layerInput i (keyOf idx i) M) (Spec.decodeDigits (frozen.layer i))
      0 (2 ^ (frozen.layer i).ctrBits)) with
    | none => exact runL_pure ..
    | some cx =>
      obtain ⟨ctr, digits⟩ := cx
      by_cases hi : i < LAYERS <;> simp only [hi, dite_true, dite_false,
        runL_bind, runL_node _ _ _ (onodeAt_width ..), pure_bind, ih]
      all_goals split <;> simp_all only [runL_pure, Option.map_none, Option.map_some]

end ShrincsGolfCandidate.BigRung.Sec.Labels

#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.digest_search_transcript
#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.codesOf_parse
#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.runL_layers
