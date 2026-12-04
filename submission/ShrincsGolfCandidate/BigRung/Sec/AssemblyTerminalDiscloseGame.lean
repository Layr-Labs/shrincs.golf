import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalDiscipline

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf OracleComp OracleSpec AssemblyGame Sites BlindRates Spec
open DiscPolicy
open BlindDisclosure (Disc slots)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

def requestOrFail (ds : TapeDigest.DState) (m : Message) : TapeDigest.Outcome :=
  (ds.out m).getD (0, [], none)

private theorem guardNode (pol : DiscPolicy) (sk : SecretKey)
    (hl : pol.labels = CircuitScheme.honestTable pol.hash (LabelsStatements.startOf pol.hash sk))
    (v : Site) (hv : sites.width v = .w128) :
    pol.Guard (fun x => x = Labels.nodeVal pol.hash sk v) (nodeL3 v) := by
  apply queryG (pol := pol) (.inl (.inl (.inr (.inr v)))) trivial
  intro val h
  exact (h hv).trans (congrArg (fun t : Table sites.Site => low .w128 (t v)) hl)

private theorem layer_read (hash : Hash) (i : Fin LAYERS) (q : ℕ) (msg : BitVec 128) :
    TapeSplit.readSearch (Spec.decodeDigits (frozen.layer i)) 0 (layerAnswer hash (i, BitVec.ofNat 40 q, msg)) =
      Spec.eval hash (Spec.search (Spec.layerInput i q msg) (Spec.decodeDigits (frozen.layer i)) 0
        (2 ^ (frozen.layer i).ctrBits)) := by
  have hcut : 2 ^ (frozen.layer i).ctrBits = nL := by rw [Spec.frozen_layer i]; exact (Spec.layer_cutoff_eq i).symm
  have hacc : (fun a => decide (LayerAccept (Spec.layer i) a)) = fun a => (Spec.decodeDigits (frozen.layer i) a).isSome := by
    funext a
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (Spec.frozen_decode_isSome i a).symm)
  rw [Labels.search_transcript, hcut]
  change TapeSplit.readSearch _ 0 (Labels.transcriptOf _ _ (fun a => decide (LayerAccept (Spec.layer i) a)) 0 nL) = _
  rw [hacc]; rfl

private theorem guardLayers (pol : DiscPolicy) (sk : SecretKey)
    (hl : pol.labels = CircuitScheme.honestTable pol.hash (LabelsStatements.startOf pol.hash sk))
    (idx i : ℕ) (msg : BitVec 128) (fuel : ℕ) (hi : i + fuel ≤ LAYERS) :
    pol.Guard (fun x => x = Labels.layersPure pol.hash sk idx i msg fuel) (layersL3 idx i msg fuel) := by
  induction fuel generalizing i msg with
  | zero => exact pureG rfl
  | succ fuel ih =>
    have hlt : i < LAYERS := by omega
    rw [layersL3, dif_pos hlt]
    let key : LayerDigest.LKey := (⟨i, hlt⟩, BitVec.ofNat 40 (Labels.keyOf idx i), msg)
    apply bindG (queryG (pol := pol) (.inl (.inr (.request key))) (post := fun val => val = layerAnswer pol.hash key)
      trivial (fun _ hv => hv))
    intro tr htr
    subst tr
    dsimp only [key]
    rw [layer_read pol.hash ⟨i, hlt⟩ (Labels.keyOf idx i) msg, Labels.layersPure]
    cases hs : Spec.eval pol.hash (Spec.search (Spec.layerInput i (Labels.keyOf idx i) msg)
        (Spec.decodeDigits (frozen.layer i)) 0 (2 ^ (frozen.layer i).ctrBits)) with
    | none => exact pureG rfl
    | some row =>
      obtain ⟨ctr, digits⟩ := row
      apply bindG (guardNode pol sk hl _ (Labels.onodeAt_width ..))
      intro root hroot
      subst root
      apply bindG (ih _ _ (by omega))
      intro rest hrest
      simp only [dif_pos hlt, ← hrest]
      cases rest <;> exact pureG rfl

private theorem guardParts (pol : DiscPolicy) {α : Type} {p : Labels.LProg α}
    (hp : SecBase.Only.Only AssemblyInv.onlyNode p) : pol.Guard (fun _ => True) (simulateQ emb p) := by
  induction p using OracleComp.inductionOn with
  | pure val => rw [simulateQ_pure]; exact pureG trivial
  | query_bind op cont ih =>
    rw [simulateQ_query_bind]
    have h := hp.1
    rcases op with ((n | q) | (d | v)) | op <;> try contradiction
    exact bindG (atomG _ trivial) (fun val _ => ih val (hp.2 val))

private theorem guardSign (pol : DiscPolicy) (sk : SecretKey) (ds : TapeDigest.DState)
    (hl : pol.labels = CircuitScheme.honestTable pol.hash (LabelsStatements.startOf pol.hash sk))
    (hr : pol.requests = requestOrFail ds)
    (hout : ∀ m o, ds.out m = some o → Labels.honestOutcome pol.hash sk m = o)
    (allowed : ∀ m, ds.out m ≠ none → ∀ d, Labels.discPure pol.hash sk m = some d → slots d ⊆ pol.allowed)
    (m : Message) : pol.Guard (fun _ => True) (signL3 m) := by
  rw [signL3]
  apply bindG (queryG (pol := pol) (.inr (.request m)) (post := fun val => val = pol.requests m) trivial (fun _ hv => hv))
  intro out hv
  rw [hv, hr, requestOrFail]
  cases ho : ds.out m with
  | none => exact pureG trivial
  | some out =>
    have hm : ds.out m ≠ none := by rw [ho]; exact Option.some_ne_none _
    obtain ⟨rand, rejected, _ | answer⟩ := out
    · exact pureG trivial
    have he := hout _ _ ho
    simp only [Option.getD_some]
    cases hf : frozen.parseDigest answer with
    | none => exact pureG trivial
    | some f =>
      simp only [Functor.map, Option.map_some, Labels.codesOf_parse answer f hf]
      apply bindG (guardNode pol sk hl _ rfl)
      intro root hroot
      subst root
      apply bindG (guardLayers pol sk hl _ _ _ _ (by rw [Nat.zero_add, Spec.frozen_d]))
      intro result hresult
      cases result with
      | none => exact pureG trivial
      | some layers =>
        apply bindG (atomG (.inl (.inl (.inr (.inl _)))) (allowed m hm _ ?_))
        · intro labs _
          exact bindG (guardParts pol (AssemblyInv.onlyFparts ..)) fun _ _ =>
            bindG (guardParts pol (AssemblyInv.onlyLparts ..)) fun _ _ => pureG trivial
        · simp only [Labels.discPure, he, hf, Labels.codesOf_parse answer f hf, ← hresult, Option.map_some]

private theorem guardRoute (pol : DiscPolicy) (q : Query) : pol.Guard (fun _ => True) (routeL q) := by
  have target : pol.Guard (fun _ => True) (targetL q) := by
    unfold targetL
    cases hpo : parseOdig q with
    | none => exact pureG trivial
    | some f =>
      by_cases hin : f.2.1.toNat < 2 ^ keyBits f.1
      · simp only [hin, if_true, ← bind_pure_comp]
        apply bindG (atomG (pol := pol) (.inl (.inl (.inr (.inr (rootSite f.1 f.2.1))))) trivial)
        intro val _
        exact pureG (val := some val) (post := fun _ => True) trivial
      · simp only [hin, if_false]; exact pureG trivial
  have hO : pol.Guard (fun _ => True) (targetL q >>= fun val => lprobeL q val) :=
    bindG target fun _ _ => atomG _ trivial
  unfold routeL
  cases classOf q with
  | none => exact atomG _ trivial
  | some cls => cases cls <;> first | exact hO | exact atomG _ trivial

/-- No label-reading marked operation can disclose anything beyond the honest disclosures of its
stored messages. The restriction survives arbitrary adversary control flow and the cut. -/
theorem disclosureGuard (pol : DiscPolicy) (sk : SecretKey) (ds : TapeDigest.DState)
    (hl : pol.labels = CircuitScheme.honestTable pol.hash (LabelsStatements.startOf pol.hash sk))
    (hr : pol.requests = requestOrFail ds)
    (hout : ∀ m o, ds.out m = some o → Labels.honestOutcome pol.hash sk m = o)
    (allowed : ∀ m, ds.out m ≠ none → ∀ d, Labels.discPure pol.hash sk m = some d → slots d ⊆ pol.allowed)
    {α : Type} (p : MProg α) : pol.Guard (fun _ => True) (simulateQ labelImpl p) := by
  have marked (op : MSpec.Domain) : pol.Guard (fun _ => True) (labelImpl op) := by
    rcases op with (n | q) | (u | m)
    · exact atomG _ trivial
    · exact guardRoute pol q
    · unfold labelImpl keygenL3; rw [← bind_pure_comp]
      exact bindG (atomG _ trivial) fun _ _ => pureG trivial
    · exact guardSign pol sk ds hl hr hout allowed m
  induction p using OracleComp.inductionOn with
  | pure val => rw [simulateQ_pure]; exact pureG trivial
  | query_bind op cont ih => rw [simulateQ_query_bind]; exact bindG (marked op) fun val _ => ih val

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.disclosureGuard
