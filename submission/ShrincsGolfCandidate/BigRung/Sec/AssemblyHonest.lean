import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.LabelsHonest

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyHonest

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec
open AssemblyGame Sites BlindRates Extract.SpecBridge
open SecBase.FiniteTable (fixed)

set_option backward.isDefEq.respectTransparency false

noncomputable def run3 {α : Type} (H : Hash) (sk : SecretKey) (p : LProg3 α) : ProbComp α :=
  simulateQ (fixed H) (simulateQ (honestL3 H sk) p)

private theorem run3_pure {α : Type} (H : Hash) (sk : SecretKey) (x : α) :
    run3 H sk (pure x) = pure x := by simp only [run3, simulateQ_pure]

private theorem run3_bind {α β : Type} (H : Hash) (sk : SecretKey) (p : LProg3 α) (next : α → LProg3 β) :
    run3 H sk (p >>= next) = (run3 H sk p >>= fun x => run3 H sk (next x)) := by
  simp only [run3, simulateQ_bind]

private theorem run3_map {α β : Type} (H : Hash) (sk : SecretKey) (fn : α → β) (p : LProg3 α) :
    run3 H sk (fn <$> p) = fn <$> run3 H sk p := by simp only [run3, simulateQ_map]

private theorem run3_emb {α : Type} (H : Hash) (sk : SecretKey) (p : Labels.LProg α) :
    run3 H sk (simulateQ emb p) = Labels.runL H sk p := by
  have he : QueryImpl.compose (honestL3 H sk) emb = Labels.honestL H sk := by
    funext op
    cases op with
    | inl op => exact simulateQ_spec_query (honestL3 H sk) (.inl (.inl op))
    | inr op => cases op <;> exact simulateQ_spec_query (honestL3 H sk) (.inr _)
  rw [run3, ← QueryImpl.simulateQ_compose (honestL3 H sk) emb p, he, Labels.runL]

private theorem run3_node (H : Hash) (sk : SecretKey) (v : Site) : run3 H sk (nodeL3 v) =
    pure (if sites.width v = .w128 then Labels.nodeVal H sk v else 0) := by
  have he : simulateQ (honestL3 H sk) (nodeL3 v) = pure (if sites.width v = .w128 then
      Labels.nodeVal H sk v else 0) := simulateQ_spec_query (honestL3 H sk) (.inl (.inl (.inr (.inr v))))
  rw [run3, he, simulateQ_pure]

private theorem run3_drequest (H : Hash) (sk : SecretKey) (m : Message) :
    run3 H sk (drequestL m) = pure (Labels.honestOutcome H sk m) := by
  have he : simulateQ (honestL3 H sk) (drequestL m) = pure (Labels.honestOutcome H sk m) :=
    simulateQ_spec_query (honestL3 H sk) (.inr (.request m))
  rw [run3, he, simulateQ_pure]

private theorem run3_disc (H : Hash) (sk : SecretKey) (d : BlindDisclosure.Disc) :
    run3 H sk (discL3 d) = pure (Labels.honestLabs H sk d) := by
  have he : simulateQ (honestL3 H sk) (discL3 d) = pure (Labels.honestLabs H sk d) :=
    simulateQ_spec_query (honestL3 H sk) (.inl (.inl (.inr (.inl d))))
  rw [run3, he, simulateQ_pure]

private theorem run3_lrequest (H : Hash) (sk : SecretKey) (key : LayerDigest.LKey) :
    run3 H sk (lrequestL key) = pure (Labels.transcriptOf H (LayerDigest.lpts key)
      (fun a => decide (LayerDigest.LAccept key a)) 0 nL) := by
  have he : simulateQ (honestL3 H sk) (lrequestL key) = pure (Labels.transcriptOf H (LayerDigest.lpts key)
      (fun a => decide (LayerDigest.LAccept key a)) 0 nL) :=
    simulateQ_spec_query (honestL3 H sk) (.inl (.inr (.request key)))
  rw [run3, he, simulateQ_pure]

private theorem layer_read (H : Hash) (i : Fin LAYERS) (q : ℕ) (msg : BitVec 128) :
    TapeSplit.readSearch (Spec.decodeDigits (frozen.layer i)) 0 (Labels.transcriptOf H
      (LayerDigest.lpts (i, BitVec.ofNat 40 q, msg)) (fun a => decide (LayerAccept (layer i) a)) 0 nL) =
      Spec.eval H (Spec.search (Spec.layerInput i q msg) (Spec.decodeDigits (frozen.layer i)) 0
        (2 ^ (frozen.layer i).ctrBits)) := by
  have hcut : 2 ^ (frozen.layer i).ctrBits = nL := by
    rw [Spec.frozen_layer i]; exact (Spec.layer_cutoff_eq i).symm
  have hacc : (fun a => decide (LayerAccept (layer i) a)) =
      fun a => (Spec.decodeDigits (frozen.layer i) a).isSome := by
    funext a
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (Spec.frozen_decode_isSome i a).symm)
  rw [Labels.search_transcript, hcut, hacc]
  rfl

private theorem run3_layers (H : Hash) (sk : SecretKey) (idx i : ℕ) (msg : BitVec 128) (fuel : ℕ)
    (hi : i + fuel ≤ LAYERS) : run3 H sk (layersL3 idx i msg fuel) =
      pure (Labels.layersPure H sk idx i msg fuel) := by
  induction fuel generalizing i msg with
  | zero => exact run3_pure ..
  | succ fuel ih =>
    have hlt : i < LAYERS := by omega
    rw [layersL3, dif_pos hlt, run3_bind, run3_lrequest, pure_bind,
      layer_read H ⟨i, hlt⟩ (Labels.keyOf idx i) msg, Labels.layersPure]
    cases Spec.eval H (Spec.search (Spec.layerInput i (Labels.keyOf idx i) msg)
      (Spec.decodeDigits (frozen.layer i)) 0 (2 ^ (frozen.layer i).ctrBits)) with
    | none => exact run3_pure ..
    | some row =>
      obtain ⟨ctr, digits⟩ := row
      simp only [run3_bind, run3_node, if_pos (Labels.onodeAt_width ..), pure_bind,
        dif_pos hlt, ih (i + 1) _ (by omega)]
      split <;> simp_all only [run3_pure, Option.map_none, Option.map_some]

private theorem run3_sign (H : Hash) (sk : SecretKey) (m : Message) :
    run3 H sk (signL3 m) = pure (Spec.eval H (Spec.sign frozen sk m)) := by
  trans Labels.runL H sk (Labels.signL m)
  · rw [signL3, Labels.signL, run3_bind, Labels.runL_bind, run3_drequest,
      Labels.runL_request, pure_bind, pure_bind]
    rcases Labels.honestOutcome H sk m with ⟨rand, rejects, _ | accepted⟩
    · exact (run3_pure ..).trans (Labels.runL_pure ..).symm
    cases hf : frozen.parseDigest accepted with
    | none => simp only [hf, Functor.map, run3_pure, Labels.runL_pure]
    | some fields =>
      have hw : sites.width (.froot (BitVec.ofNat 40 fields.idx)) = .w128 := rfl
      simp only [hf, Functor.map, Option.map_some, Labels.codesOf_parse accepted fields hf,
        run3_bind, Labels.runL_bind, run3_node, if_pos hw, Labels.runL_node _ _ _ hw, pure_bind,
        run3_layers _ _ _ 0 _ frozen.d (by rw [Nat.zero_add, Spec.frozen_d]), Labels.runL_layers]
      cases Labels.layersPure H sk fields.idx 0 (Labels.nodeVal H sk (.froot (BitVec.ofNat 40 fields.idx)))
        frozen.d <;> simp only [run3_bind, Labels.runL_bind, run3_disc, Labels.runL_disc, run3_emb,
          run3_pure, Labels.runL_pure]
  · exact Labels.signerHonest H sk m

private theorem run3_route (H : Hash) (sk : SecretKey) (q : Query) : run3 H sk (routeL q) = pure (H q) := by
  have hp (target : Option (BitVec 128)) : run3 H sk (lprobeL q target) = pure (H q) := by
    rw [run3, lprobeL, simulateQ_spec_query, honestL3, Circuit.hashCall, simulateQ_spec_query]; rfl
  have ht : ∃ target, run3 H sk (targetL q) = pure target := by
    unfold targetL
    split
    · split
      · simp only [run3_map, run3_node, map_pure]; exact ⟨_, rfl⟩
      · exact ⟨_, run3_pure ..⟩
    · exact ⟨_, run3_pure ..⟩
  obtain ⟨target, ht⟩ := ht
  unfold routeL
  split
  · rw [run3, dprobeL, simulateQ_spec_query, honestL3, Circuit.hashCall, simulateQ_spec_query]; rfl
  · rw [run3_bind, ht, pure_bind, hp]
  · rw [run3, hashL3, simulateQ_spec_query, honestL3, Circuit.honestImpl, simulateQ_spec_query]; rfl

private theorem fixed_lift_hash {α : Type} (H : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed H) (liftM p : OracleComp World α) = pure (Spec.eval H p) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q next ih =>
    rw [liftM_bind, simulateQ_bind]
    have hq : simulateQ (fixed H) (liftM (liftM (HashSpec.query q) : OracleComp HashSpec _) :
        OracleComp World _) = pure (H q) := simulateQ_spec_query (fixed H) (.inr q)
    rw [hq, pure_bind, ih]
    rfl

private theorem top_label (H : Hash) (sk : SecretKey) : Labels.nodeVal H sk topRoot =
    Spec.eval H (Spec.keygen frozen sk) := by
  rw [keygen_eq frozen H sk frozenConv (octrOf frozen H sk frozenConv) (by decide)]
  exact Labels.node_at_layer H sk ⟨LAYERS - 1, by decide⟩ ⟨_, Nat.lt_succ_self _⟩ 0 (by decide) (by decide)

theorem perOpHonest : AssemblyStatements.PerOpHonest := by
  intro H sk op
  rcases op with (coin | q) | (_ | msg)
  · exact congrArg (simulateQ (fixed H)) (simulateQ_spec_query (honestL3 H sk) (.inl (.inl (.inl (.inl coin)))))
  · change run3 H sk (routeL q) = simulateQ (fixed H) (liftM (World.query (.inr q)))
    rw [run3_route, simulateQ_spec_query]; rfl
  · change run3 H sk (some <$> nodeL3 topRoot) = simulateQ (fixed H) (liftM (Skeleton.Spec.program .keygen sk))
    have hw : sites.width topRoot = .w128 := rfl
    rw [run3_map, run3_node, if_pos hw, map_pure, top_label, fixed_lift_hash]
    simp only [Skeleton.Spec.program, Spec.eval_bind, Spec.eval_pure, Skeleton.Spec.keygen, Spec.keygenF]
  · change run3 H sk (signL3 msg) = simulateQ (fixed H) (liftM (Skeleton.Spec.program .sign (sk, msg)))
    rw [run3_sign, fixed_lift_hash]; rfl

end ShrincsGolfCandidate.BigRung.Sec.AssemblyHonest

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyHonest.perOpHonest
