import ShrincsGolfCandidate.Bgs4.WidthFullLayers

/-! Addressed finite-table reprogramming for the variable-width BGS circuit.
The proof is adapted from the five-layer argument in competition entry #167.
Every stored circuit answer is raw and uniformly distributed on 256 bits. -/
namespace ShrincsGolfCandidate.Bgs4.WidthFull
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
theorem addressedTable_eq_layers {mFts mWots : Nat} (hmFts : mFts < 2 ^ 32)
    (hmWots : mWots ≤ 2 ^ 24) (D : Finset Query) (ω : FullSecrets mFts mWots) (g : D → BitVec 256) :
    (fun q : D => addressedTable (extend D ∅ g) ω q.val) =
      layer4 mWots D ω.v.nv ω.wotsRaw (listWots D)
        (layer3 mFts D ω.rLo ω.ftsRaw (listMsg D)
          (layer2 D (skPrfOf ω.sk) ω.rLo ω.rHi (listMsg D)
            (WidthPeel.layer0 D ω.v.sv ω.v.nv ω.v.nh (listSite D)
              (layer1 D (skSeedOf ω.sk) ω.v.sv
                ((D.filter fun q => (prfFrame (skSeedOf ω.sk) q).isSome).toList) g)))) := by
  classical
  funext q
  set Q1 := (D.filter fun q => (prfFrame (skSeedOf ω.sk) q).isSome).toList
  have hQ1nd : Q1.Nodup := Finset.nodup_toList _
  have hext : extend D ∅ g q.val = g q := by simp [extend, q.property]
  cases h2 : prfMsgFrame (skPrfOf ω.sk) q.val with
  | some msg =>
    have htag : queryTag q.val = TAG_PRF_MSG := (queryTag_of_prfMsgFrame h2).1
    have h4 : wotsFrame q.val = none := by
      cases h : wotsFrame q.val with | none => rfl | some r =>
        have := queryTag_of_wotsFrame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this
    have h3 : hMsgFrame q.val = none := by
      cases h : hMsgFrame q.val with | none => rfl | some r =>
        have := queryTag_of_hMsgFrame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_H_MSG] at this
    have hmsg : msg ∈ listMsg D := (mem_listMsg D msg).mpr (mem_domMsg_of_prfMsgFrame q.property h2)
    rw [addressedTable_of_prfMsgFrame _ ω h2, layer4_of_none hmWots _ _ _ _ _ h4,
        layer3_of_none hmFts _ _ _ _ _ h3, layer2_apply_eq, h2]; dsimp only
    rw [if_pos hmsg]
  | none =>
    cases h3 : hMsgFrame q.val with
    | some p3 =>
      rcases p3 with ⟨c, r, msg⟩
      have htag : queryTag q.val = TAG_H_MSG := queryTag_of_hMsgFrame h3
      have h4 : wotsFrame q.val = none := by
        cases h : wotsFrame q.val with | none => rfl | some rr =>
          have := queryTag_of_wotsFrame h; rw [htag] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this
      have h0 : frame q.val = none := by
        cases h : frame q.val with | none => rfl | some rr =>
          have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_MSG, TAG_CIRCUIT] at this
      have h1 : prfFrame (skSeedOf ω.sk) q.val = none := by
        cases h : prfFrame (skSeedOf ω.sk) q.val with | none => rfl | some rr =>
          have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF] at this
      have hmsg : msg ∈ listMsg D := (mem_listMsg D msg).mpr (mem_domMsg_of_hMsgFrame q.property h3)
      rw [addressedTable_of_hMsgFrame _ ω h3, layer4_of_none hmWots _ _ _ _ _ h4, layer3_apply_eq hmFts, h3]
      dsimp only
      by_cases hc : r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c
      · rw [dif_pos hc, dif_pos ⟨hmsg, hc⟩]
      · rw [dif_neg hc, dif_neg (fun h => hc h.2), hext,
            layer2_of_none _ _ _ _ _ _ h2, layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    | none =>
      cases h4 : wotsFrame q.val with
      | some p4 =>
        rcases p4 with ⟨w, c, nd⟩
        have htag : queryTag q.val = TAG_H_WOTS := queryTag_of_wotsFrame h4
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some rr =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf ω.sk) q.val = none := by
          cases h : prfFrame (skSeedOf ω.sk) q.val with | none => rfl | some rr =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF] at this
        have hw : w ∈ listWots D := (mem_listWots D w).mpr (mem_domWots_of_wotsFrame q.property h4)
        rw [addressedTable_of_wotsFrame _ ω h4, layer4_apply_eq hmWots, h4]
        dsimp only
        by_cases hc : nd = ω.v.nv (honestMsgSite w) ∧ inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c
        · rw [dif_pos hc, dif_pos ⟨hw, hc⟩]
        · rw [dif_neg hc, dif_neg (fun h => hc h.2), hext,
              layer3_of_none hmFts _ _ _ _ _ h3, layer2_of_none _ _ _ _ _ _ h2,
              layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
      | none =>
        rw [layer4_of_none hmWots _ _ _ _ _ h4, layer3_of_none hmFts _ _ _ _ _ h3, layer2_of_none _ _ _ _ _ _ h2]
        have hfo : addressedTable (extend D ∅ g) ω q.val = WidthAction.overlay (extend D ∅ g) (skSeedOf ω.sk) ω.v q.val := by
          unfold addressedTable; rw [h2, h3, h4]
        rw [hfo]
        unfold WidthAction.overlay
        cases h1 : prfFrame (skSeedOf ω.sk) q.val with
        | some p1 =>
          have h0 : frame q.val = none := frame_eq_none_of_prfFrame h1
          have hmemQ1 : q.val ∈ Q1 := by
            simp only [Q1, Finset.mem_toList, Finset.mem_filter, q.property, h1, Option.isSome_some, and_self]
          rw [layer0_of_none _ _ _ _ _ _ h0, layer1_apply_eq D _ _ Q1 hQ1nd, if_pos hmemQ1, h1]
          rcases p1 with ⟨s0, os1⟩
          cases os1 <;> simp [hext]
        | none =>
          rw [WidthPeel.layer0_apply_eq]
          cases h0 : frame q.val with
          | none =>
            rw [layer1_of_none _ _ _ Q1 hQ1nd _ h1, hext]
          | some p0 =>
            rcases p0 with ⟨s, xs⟩
            dsimp only
            have hs : s ∈ listSite D := (mem_listSite D s).mpr (mem_domSite_of_frame q.property h0)
            by_cases hxs : xs = (parents s).map (labelNode (WidthAction.values ω.v))
            · rw [if_pos hxs, if_pos ⟨hs, hxs⟩]
            · rw [if_neg hxs, if_neg (fun h => hxs h.2), layer1_of_none _ _ _ Q1 hQ1nd _ h1, hext]

theorem peel_layer4 {α : Type} {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (nv : Site → Node)
    (L : List WotsLeaf) (hnd : L.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
      tableDraw D >>= fun g => k (layer4 mWots D nv wotsRaw L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer4]
  | cons w rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hwNot, hndRest⟩
    simp only [sampleFn, layer4, bind_assoc, pure_bind]
    have hEq : ∀ (raw : Fin mWots → BitVec 256) (f : WotsLeaf → Fin mWots → BitVec 256) (g : D → BitVec 256),
        layer4 mWots D nv (Function.update f w raw) rest g = layer4 mWots D nv f rest g := by
      intro raw f g
      funext q
      rw [layer4_apply_eq hmWots, layer4_apply_eq hmWots]
      cases wotsFrame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨w', c', nd'⟩
        dsimp only
        by_cases hmem : w' ∈ rest
        · have hne : w' ≠ w := fun h => hwNot (h ▸ hmem)
          have huf : Function.update f w raw w' = f w' := Function.update_of_ne hne raw f
          rw [huf]
        · simp [hmem]
    simp_rw [Function.update_self, hEq]
    rw [evalSPMF_bind_bind_swap]
    have hinner : ∀ f : WotsLeaf → Fin mWots → BitVec 256,
        𝒮[sampleVec mWots >>= fun raw => tableDraw D >>= fun g =>
          k (overlaySearchAux (WidthBook.decode w.l.val)
            (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (nv (honestMsgSite w)))
            D (htSearchCap mWots w.l.val) 0
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw)
            (layer4 mWots D nv f rest g))] =
        𝒮[tableDraw D >>= fun g => k (layer4 mWots D nv f rest g)] := by
      intro f
      let kw := htSearchCap mWots w.l.val
      have hkw : kw ≤ mWots := htSearchCap_le mWots w.l.val
      rw [sampleVec_prefix_map kw hkw (fun raw => tableDraw D >>= fun g =>
        k (overlaySearchAux (WidthBook.decode w.l.val)
          (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (nv (honestMsgSite w)))
          D kw 0 raw (layer4 mWots D nv f rest g)))]
      have hcomm : ∀ (raw : Fin kw → BitVec 256) (g : D → BitVec 256),
          overlaySearchAux (WidthBook.decode w.l.val)
            (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (nv (honestMsgSite w)))
            D kw 0 raw (layer4 mWots D nv f rest g) =
          layer4 mWots D nv f rest
            (overlaySearchAux (WidthBook.decode w.l.val)
              (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (nv (honestMsgSite w)))
              D kw 0 raw g) := by
        intro raw g; funext q
        rw [overlaySearchAux_apply_eq (WidthBook.decode w.l.val) _ D kw 0 raw _ (wireHWots_inj_on_fuel hmWots hkw w _) q,
            layer4_apply_eq hmWots, layer4_apply_eq hmWots,
            overlaySearchAux_apply_eq (WidthBook.decode w.l.val) _ D kw 0 raw _ (wireHWots_inj_on_fuel hmWots hkw w _) q]
        cases hw : wotsFrame q.val with
        | none => rfl
        | some p =>
          rcases p with ⟨w', c', nd'⟩
          by_cases hmem : w' ∈ rest
          · have hne : w' ≠ w := fun h => hwNot (h ▸ hmem)
            have hnot : ¬ ∃ c : Fin kw, inSearchPrefix (WidthBook.decode w.l.val) kw raw c.val ∧
                q.val = wireHWots w.l.val w.tree.val w.leaf.val (0 + c.val) (nv (honestMsgSite w)) := by
              rintro ⟨c, _, heq⟩
              simp only [Nat.zero_add] at heq
              rw [heq, wotsFrame_wireHWots w] at hw
              injection hw with hp; exact hne (Prod.mk.inj hp).1.symm
            rw [dif_neg hnot, dif_neg hnot]
          · simp only [hmem, false_and, ↓reduceDIte]
      simp_rw [hcomm]
      exact overlaySearch_law (WidthBook.decode w.l.val) _ D kw 0 (wireHWots_inj_on_fuel hmWots hkw w _) (fun g => k (layer4 mWots D nv f rest g))
    rw [evalSPMF_bind_congr' _ hinner]
    exact ih hndRest k

theorem peel_layer3 {α : Type} {mFts : Nat} (hmFts : mFts < 2 ^ 32)
    (D : Finset Query) (rLo : Message → BitVec 128)
    (L : List Message) (hnd : L.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L (fun _ => 0) (sampleVec mFts) >>= fun ftsRaw =>
      tableDraw D >>= fun g => k (layer3 mFts D rLo ftsRaw L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer3]
  | cons msg rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hmsgNot, hndRest⟩
    simp only [sampleFn, layer3, bind_assoc, pure_bind]
    have hEq : ∀ (raw : Fin mFts → BitVec 256) (f : Message → Fin mFts → BitVec 256) (g : D → BitVec 256),
        layer3 mFts D rLo (Function.update f msg raw) rest g = layer3 mFts D rLo f rest g := by
      intro raw f g
      funext q
      rw [layer3_apply_eq hmFts, layer3_apply_eq hmFts]
      cases hMsgFrame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨c', r', msg'⟩
        dsimp only
        by_cases hmem : msg' ∈ rest
        · have hne : msg' ≠ msg := fun h => hmsgNot (h ▸ hmem)
          have huf : Function.update f msg raw msg' = f msg' := Function.update_of_ne hne raw f
          rw [huf]
        · simp [hmem]
    simp_rw [Function.update_self, hEq]
    rw [evalSPMF_bind_bind_swap]
    have hinner : ∀ f : Message → Fin mFts → BitVec 256,
        𝒮[sampleVec mFts >>= fun raw => tableDraw D >>= fun g =>
          k (overlaySearchAux decodeHMsg (fun c => wireHMsg c (rLo msg) msg) D mFts 0 raw (layer3 mFts D rLo f rest g))] =
        𝒮[tableDraw D >>= fun g => k (layer3 mFts D rLo f rest g)] := by
      intro f
      have hcomm : ∀ (raw : Fin mFts → BitVec 256) (g : D → BitVec 256),
          overlaySearchAux decodeHMsg (fun c => wireHMsg c (rLo msg) msg) D mFts 0 raw (layer3 mFts D rLo f rest g) =
          layer3 mFts D rLo f rest (overlaySearchAux decodeHMsg (fun c => wireHMsg c (rLo msg) msg) D mFts 0 raw g) := by
        intro raw g; funext q
        rw [overlaySearchAux_apply_eq decodeHMsg _ D mFts 0 raw _ (wireHMsg_inj_on_fuel hmFts _ _) q,
            layer3_apply_eq hmFts, layer3_apply_eq hmFts,
            overlaySearchAux_apply_eq decodeHMsg _ D mFts 0 raw _ (wireHMsg_inj_on_fuel hmFts _ _) q]
        cases hm : hMsgFrame q.val with
        | none => rfl
        | some p =>
          rcases p with ⟨c', r', msg'⟩
          by_cases hmem : msg' ∈ rest
          · have hne : msg' ≠ msg := fun h => hmsgNot (h ▸ hmem)
            have hnot : ¬ ∃ c : Fin mFts, inSearchPrefix decodeHMsg mFts raw c.val ∧
                q.val = wireHMsg (0 + c.val) (rLo msg) msg := by
              rintro ⟨c, _, heq⟩
              simp only [Nat.zero_add] at heq
              rw [heq, hMsgFrame_wireHMsg] at hm
              injection hm with hp; exact hne (Prod.mk.inj (Prod.mk.inj hp).2).2.symm
            rw [dif_neg hnot, dif_neg hnot]
          · simp only [hmem, false_and, ↓reduceDIte]
      simp_rw [hcomm]
      exact overlaySearch_law decodeHMsg _ D mFts 0 (wireHMsg_inj_on_fuel hmFts _ _) (fun g => k (layer3 mFts D rLo f rest g))
    rw [evalSPMF_bind_congr' _ hinner]
    exact ih hndRest k

theorem peel_layer2 {α : Type} (D : Finset Query) (skPrf : BitVec 128)
    (L : List Message) (hnd : L.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rLo =>
      sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rHi =>
      tableDraw D >>= fun g => k (layer2 D skPrf rLo rHi L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer2]
  | cons msg rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hmsgNot, hndRest⟩
    simp only [sampleFn, layer2, bind_assoc, pure_bind]
    have hEq : ∀ (vLo vHi : BitVec 128) (fLo fHi : Message → BitVec 128) (g : D → BitVec 256),
        layer2 D skPrf (Function.update fLo msg vLo) (Function.update fHi msg vHi) rest g =
        layer2 D skPrf fLo fHi rest g := by
      intro vLo vHi fLo fHi g; funext q
      rw [layer2_apply_eq, layer2_apply_eq]
      cases prfMsgFrame skPrf q.val with
      | none => rfl
      | some msg' =>
        by_cases hmem : msg' ∈ rest
        · have hne : msg' ≠ msg := fun h => hmsgNot (h ▸ hmem)
          simp only [hmem, ↓reduceIte, Function.update_of_ne hne]
        · simp [hmem]
    simp_rw [Function.update_self, hEq]
    -- Reorder draws: fLo, fHi outer; vLo, vHi inner next to g
    trans 𝒮[sampleFn rest 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun fLo =>
        sampleFn rest 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun fHi =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vLo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vHi =>
        tableDraw D >>= fun g =>
        k (if hq : wirePrfMsg skPrf msg ∈ D then
            Function.update (layer2 D skPrf fLo fHi rest g) ⟨wirePrfMsg skPrf msg, hq⟩ (combinePrfAns vLo vHi)
          else layer2 D skPrf fLo fHi rest g)]
    · rw [evalSPMF_bind_bind_swap]
      apply evalSPMF_bind_congr' _; intro fLo
      trans 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vLo =>
          sampleFn rest 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun fHi =>
          ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vHi =>
          tableDraw D >>= fun g =>
          k (if hq : wirePrfMsg skPrf msg ∈ D then
              Function.update (layer2 D skPrf fLo fHi rest g) ⟨wirePrfMsg skPrf msg, hq⟩ (combinePrfAns vLo vHi)
            else layer2 D skPrf fLo fHi rest g)]
      · apply evalSPMF_bind_congr' _; intro vLo
        exact evalSPMF_bind_bind_swap _ _ _
      · exact evalSPMF_bind_bind_swap _ _ _
    have hinner : ∀ (fLo fHi : Message → BitVec 128),
        𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vLo =>
          ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vHi =>
          tableDraw D >>= fun g =>
          k (if hq : wirePrfMsg skPrf msg ∈ D then
              Function.update (layer2 D skPrf fLo fHi rest g) ⟨wirePrfMsg skPrf msg, hq⟩ (combinePrfAns vLo vHi)
            else layer2 D skPrf fLo fHi rest g)] =
        𝒮[tableDraw D >>= fun g => k (layer2 D skPrf fLo fHi rest g)] := by
      intro fLo fHi
      by_cases hmem : wirePrfMsg skPrf msg ∈ D
      · simp only [hmem, ↓reduceDIte]
        have hcomm : ∀ (v : BitVec 256) (g : D → BitVec 256),
            Function.update (layer2 D skPrf fLo fHi rest g) ⟨wirePrfMsg skPrf msg, hmem⟩ v =
            layer2 D skPrf fLo fHi rest (Function.update g ⟨wirePrfMsg skPrf msg, hmem⟩ v) := by
          intro v g; funext q
          by_cases hq : q = ⟨wirePrfMsg skPrf msg, hmem⟩
          · have hp : prfMsgFrame skPrf q.val = some msg := by rw [hq]; exact prfMsgFrame_wirePrfMsg skPrf msg
            rw [layer2_apply_eq, hp]; dsimp only
            rw [if_neg hmsgNot, hq, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hq, layer2_apply_eq, layer2_apply_eq]
            cases prfMsgFrame skPrf q.val with
            | none => exact (Function.update_of_ne hq v g).symm
            | some msg' =>
              by_cases hm' : msg' ∈ rest
              · simp [hm']
              · simp [hm', Function.update_of_ne hq]
        have hcomb :
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vLo =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vHi =>
              tableDraw D >>= fun g =>
              k (layer2 D skPrf fLo fHi rest (Function.update g ⟨wirePrfMsg skPrf msg, hmem⟩ (combinePrfAns vLo vHi)))] =
            𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              tableDraw D >>= fun g =>
              k (layer2 D skPrf fLo fHi rest (Function.update g ⟨wirePrfMsg skPrf msg, hmem⟩ v))] := by
          simpa only [bind_assoc, pure_bind] using
            evalSPMF_bind_left uniform_combinePrfAns
              (fun v => tableDraw D >>= fun g =>
                k (layer2 D skPrf fLo fHi rest (Function.update g ⟨wirePrfMsg skPrf msg, hmem⟩ v)))
        simp_rw [hcomm]
        rw [hcomb]
        exact tableDraw_update_absorb D (wirePrfMsg skPrf msg) hmem (fun g => k (layer2 D skPrf fLo fHi rest g))
      · simp only [hmem, ↓reduceDIte]
        rw [evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 128) (by simp),
            evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 128) (by simp)]
    trans 𝒮[sampleFn rest 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun fLo =>
        sampleFn rest 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun fHi =>
        tableDraw D >>= fun g => k (layer2 D skPrf fLo fHi rest g)]
    · apply evalSPMF_bind_congr' _; intro fLo
      apply evalSPMF_bind_congr' _; intro fHi
      exact hinner fLo fHi
    · exact ih hndRest k

theorem prfFrame_seeds_ne {skSeed : BitVec 128} {q : Query} {s0 s1 : Seed}
    (hf : prfFrame skSeed q = some (s0, some s1)) : s0 ≠ s1 := by
  unfold prfFrame prfFrameFromFields at hf
  dsimp only at hf
  split_ifs at hf
  · injection hf with hp; rcases Prod.mk.inj hp with ⟨rfl, hs1⟩
    injection hs1 with h1; subst h1
    intro heq; injection heq with _ _ _ hlf; have := congrArg Fin.val hlf; dsimp only at this; omega
  · injection hf with hp; rcases Prod.mk.inj hp with ⟨rfl, hs1⟩
    injection hs1 with h1; subst h1
    intro heq; injection heq with _ _ _ hci; have := congrArg Fin.val hci; dsimp only at this; omega
  · injection hf with hp; cases (Prod.mk.inj hp).2

theorem peel_layer1 {α : Type} (D : Finset Query) (skSeed : BitVec 128) :
    ∀ (Q1 : List Query) (_hQnd : Q1.Nodup) (L : List Seed) (_hLnd : L.Nodup)
      (_hsub : ∀ q ∈ Q1, q ∈ D ∧
        ∀ s0 os1, prfFrame skSeed q = some (s0, os1) → s0 ∈ L ∧ ∀ s1, os1 = some s1 → s1 ∈ L)
      (k : (D → BitVec 256) → ProbComp α),
      𝒮[sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
        tableDraw D >>= fun g => k (layer1 D skSeed sv Q1 g)] =
      𝒮[tableDraw D >>= k] := by
  intro Q1
  induction Q1 with
  | nil =>
    intro _ L _ _ k
    simp only [layer1]
    exact evalSPMF_bind_const_of_probFailure_zero (sampleFn L 0 ($ᵗ BitVec 128)) (probFailure_sampleFn _ _ _) _
  | cons q0 rest ih =>
    intro hQnd L hLnd hsub k
    rw [List.nodup_cons] at hQnd
    rcases hQnd with ⟨hq0Not, hndRest⟩
    have hq0Mem : q0 ∈ D := (hsub q0 List.mem_cons_self).1
    cases hp0 : prfFrame skSeed q0 with
    | none =>
      have hEq : ∀ (sv : Seed → BitVec 128) (g : D → BitVec 256),
          layer1 D skSeed sv (q0 :: rest) g = layer1 D skSeed sv rest g := by
        intro sv g; funext q
        rw [layer1_apply_eq D skSeed sv (q0 :: rest) (List.nodup_cons.mpr ⟨hq0Not, hndRest⟩),
            layer1_apply_eq D skSeed sv rest hndRest]
        by_cases hq : q.val = q0
        · rw [if_pos (by rw [hq]; exact List.mem_cons_self), if_neg (by rwa [hq]), hq, hp0]
        · have hiff : q.val ∈ q0 :: rest ↔ q.val ∈ rest := by simp [hq]
          simp only [hiff]
      simp_rw [hEq]
      exact ih hndRest L hLnd (fun q hq => hsub q (List.mem_cons_of_mem q0 hq)) k
    | some p0 =>
      rcases p0 with ⟨s0, os1⟩
      obtain ⟨hs0L, hs1L⟩ := (hsub q0 List.mem_cons_self).2 s0 os1 hp0
      have hdisj : ∀ q ∈ rest, ∀ s0' os1', prfFrame skSeed q = some (s0', os1') →
          s0' ≠ s0 ∧ (∀ s1', os1' = some s1' → s1' ≠ s0) ∧
          (∀ s1, os1 = some s1 → s0' ≠ s1 ∧ ∀ s1', os1' = some s1' → s1' ≠ s1) := by
        intro q hq s0' os1' hp'
        have hqne : q ≠ q0 := fun h => hq0Not (h ▸ hq)
        have h0 := (wirePrf_of_prfFrame hp0).1
        have h0' := (wirePrf_of_prfFrame hp').1
        refine ⟨fun he => hqne (h0'.trans (he ▸ h0.symm)),
                fun s1' hs1' he => hqne (((wirePrf_of_prfFrame hp').2 s1' hs1').trans (he ▸ h0.symm)),
                fun s1 hs1 => ⟨fun he => hqne (h0'.trans (he ▸ ((wirePrf_of_prfFrame hp0).2 s1 hs1).symm)),
                  fun s1' hs1' he => hqne (((wirePrf_of_prfFrame hp').2 s1' hs1').trans (he ▸ ((wirePrf_of_prfFrame hp0).2 s1 hs1).symm))⟩⟩
      cases os1 with
      | none =>
        rw [evalSPMF_bind_left (sampleFn_erase L hLnd 0 ($ᵗ BitVec 128) s0 hs0L)]
        simp only [bind_assoc, pure_bind]
        have hStep : ∀ (v0 : BitVec 128) (f : Seed → BitVec 128) (g : D → BitVec 256),
            layer1 D skSeed (Function.update f s0 v0) (q0 :: rest) g =
            layer1 D skSeed f rest
              (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 ((g ⟨q0, hq0Mem⟩).extractLsb' 128 128))) := by
          intro v0 f g; funext q
          rw [layer1_apply_eq D skSeed _ (q0 :: rest) (List.nodup_cons.mpr ⟨hq0Not, hndRest⟩),
              layer1_apply_eq D skSeed f rest hndRest]
          by_cases hq : q = ⟨q0, hq0Mem⟩
          · subst hq
            rw [if_pos List.mem_cons_self, if_neg hq0Not, hp0]; dsimp only
            rw [Function.update_self, Function.update_self]
          · have hqne : q.val ≠ q0 := fun h => hq (Subtype.ext h)
            have hupd : Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 ((g ⟨q0, hq0Mem⟩).extractLsb' 128 128)) q = g q :=
              Function.update_of_ne hq _ g
            by_cases hqr : q.val ∈ rest
            · rw [if_pos (List.mem_cons_of_mem q0 hqr), if_pos hqr, hupd]
              cases hp' : prfFrame skSeed q.val with
              | none => rfl
              | some p' =>
                rcases p' with ⟨s0', os1'⟩
                have hd := hdisj q.val hqr s0' os1' hp'
                cases os1' with
                | none => simp only [Function.update_of_ne hd.1]
                | some s1' => simp only [Function.update_of_ne hd.1, Function.update_of_ne (hd.2.1 s1' rfl)]
            · have hnot : q.val ∉ q0 :: rest := by simp [hqne, hqr]
              rw [if_neg hnot, if_neg hqr, hupd]
        simp_rw [hStep]
        rw [evalSPMF_bind_bind_swap]
        have hinner : ∀ f : Seed → BitVec 128,
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 => tableDraw D >>= fun g =>
              k (layer1 D skSeed f rest
                (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 ((g ⟨q0, hq0Mem⟩).extractLsb' 128 128))))] =
            𝒮[tableDraw D >>= fun g => k (layer1 D skSeed f rest g)] := fun f =>
          tableDraw_update_lo_absorb D q0 hq0Mem (fun g => k (layer1 D skSeed f rest g))
        rw [evalSPMF_bind_congr' _ hinner]
        refine ih hndRest (L.erase s0) (hLnd.erase s0) (fun q hq => ?_) k
        obtain ⟨hqD, hqS⟩ := hsub q (List.mem_cons_of_mem q0 hq)
        refine ⟨hqD, fun s0' os1' hp' => ?_⟩
        obtain ⟨h0L, h1L⟩ := hqS s0' os1' hp'
        have hd := hdisj q hq s0' os1' hp'
        exact ⟨(List.mem_erase_of_ne hd.1).mpr h0L, fun s1' hs1' => (List.mem_erase_of_ne (hd.2.1 s1' hs1')).mpr (h1L s1' hs1')⟩
      | some s1 =>
        have hs01 : s0 ≠ s1 := prfFrame_seeds_ne hp0
        have hs1L' : s1 ∈ L.erase s0 := (List.mem_erase_of_ne hs01.symm).mpr (hs1L s1 rfl)
        have herase2 :
            𝒮[sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))] =
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
              sampleFn ((L.erase s0).erase s1) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun f =>
              pure (Function.update (Function.update f s1 v1) s0 v0)] := by
          rw [sampleFn_erase L hLnd 0 _ s0 hs0L]
          apply evalSPMF_bind_congr' _; intro v0
          simpa only [bind_assoc, pure_bind] using
            evalSPMF_bind_left (sampleFn_erase (L.erase s0) (hLnd.erase s0) 0 _ s1 hs1L')
              (fun f => pure (Function.update f s0 v0))
        rw [evalSPMF_bind_left herase2]
        simp only [bind_assoc, pure_bind]
        have hStep : ∀ (v0 v1 : BitVec 128) (f : Seed → BitVec 128) (g : D → BitVec 256),
            layer1 D skSeed (Function.update (Function.update f s1 v1) s0 v0) (q0 :: rest) g =
            layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)) := by
          intro v0 v1 f g; funext q
          rw [layer1_apply_eq D skSeed _ (q0 :: rest) (List.nodup_cons.mpr ⟨hq0Not, hndRest⟩),
              layer1_apply_eq D skSeed f rest hndRest]
          by_cases hq : q = ⟨q0, hq0Mem⟩
          · subst hq
            rw [if_pos List.mem_cons_self, if_neg hq0Not, hp0]; dsimp only
            rw [Function.update_self, Function.update_of_ne hs01.symm, Function.update_self, Function.update_self]
          · have hqne : q.val ≠ q0 := fun h => hq (Subtype.ext h)
            have hupd : Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1) q = g q :=
              Function.update_of_ne hq _ g
            by_cases hqr : q.val ∈ rest
            · rw [if_pos (List.mem_cons_of_mem q0 hqr), if_pos hqr, hupd]
              cases hp' : prfFrame skSeed q.val with
              | none => rfl
              | some p' =>
                rcases p' with ⟨s0', os1'⟩
                have hd := hdisj q.val hqr s0' os1' hp'
                cases os1' with
                | none => simp only [Function.update_of_ne hd.1, Function.update_of_ne (hd.2.2 s1 rfl).1]
                | some s1' =>
                  simp only [Function.update_of_ne hd.1, Function.update_of_ne (hd.2.2 s1 rfl).1,
                             Function.update_of_ne (hd.2.1 s1' rfl), Function.update_of_ne ((hd.2.2 s1 rfl).2 s1' rfl)]
            · have hnot : q.val ∉ q0 :: rest := by simp [hqne, hqr]
              rw [if_neg hnot, if_neg hqr, hupd]
        simp_rw [hStep]
        trans 𝒮[sampleFn ((L.erase s0).erase s1) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun f =>
            ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
            ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
            tableDraw D >>= fun g =>
            k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))]
        · trans 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
              sampleFn ((L.erase s0).erase s1) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun f =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
              tableDraw D >>= fun g =>
              k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))]
          · apply evalSPMF_bind_congr' _; intro v0
            exact evalSPMF_bind_bind_swap _ _ _
          · exact evalSPMF_bind_bind_swap _ _ _
        have hinner : ∀ f : Seed → BitVec 128,
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
              tableDraw D >>= fun g =>
              k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))] =
            𝒮[tableDraw D >>= fun g => k (layer1 D skSeed f rest g)] := by
          intro f
          have hcomb :
              𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
                ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
                tableDraw D >>= fun g =>
                k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))] =
              𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
                tableDraw D >>= fun g =>
                k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ v))] := by
            simpa only [bind_assoc, pure_bind] using
              evalSPMF_bind_left uniform_combinePrfAns
                (fun v => tableDraw D >>= fun g => k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ v)))
          rw [hcomb]
          exact tableDraw_update_absorb D q0 hq0Mem (fun g => k (layer1 D skSeed f rest g))
        rw [evalSPMF_bind_congr' _ hinner]
        refine ih hndRest ((L.erase s0).erase s1) ((hLnd.erase s0).erase s1) (fun q hq => ?_) k
        obtain ⟨hqD, hqS⟩ := hsub q (List.mem_cons_of_mem q0 hq)
        refine ⟨hqD, fun s0' os1' hp' => ?_⟩
        obtain ⟨h0L, h1L⟩ := hqS s0' os1' hp'
        have hd := hdisj q hq s0' os1' hp'
        exact ⟨(List.mem_erase_of_ne (hd.2.2 s1 rfl).1).mpr ((List.mem_erase_of_ne hd.1).mpr h0L),
          fun s1' hs1' => (List.mem_erase_of_ne ((hd.2.2 s1 rfl).2 s1' hs1')).mpr ((List.mem_erase_of_ne (hd.2.1 s1' hs1')).mpr (h1L s1' hs1'))⟩

theorem layer1_congr_at (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer1 D skSeed sv Q1 g1 q = layer1 D skSeed sv Q1 g2 q := by
  rw [layer1_apply_eq D skSeed sv Q1 hnd, layer1_apply_eq D skSeed sv Q1 hnd, hg]

theorem layer0_congr_at (D : Finset Query) (sv : Seed → BitVec 128) (nv : Site → Node)
    (nh : Site → BitVec 127) (L : List Site) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    WidthPeel.layer0 D sv nv nh L g1 q = WidthPeel.layer0 D sv nv nh L g2 q := by
  rw [WidthPeel.layer0_apply_eq, WidthPeel.layer0_apply_eq, hg]

theorem layer2_congr_at (D : Finset Query) (skPrf : BitVec 128)
    (rLo rHi : Message → BitVec 128) (L : List Message) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer2 D skPrf rLo rHi L g1 q = layer2 D skPrf rLo rHi L g2 q := by
  rw [layer2_apply_eq, layer2_apply_eq, hg]

theorem layer3_congr_at {mFts : Nat} (hmFts : mFts < 2 ^ 32) (D : Finset Query)
    (rLo : Message → BitVec 128) (ftsRaw : Message → Fin mFts → BitVec 256)
    (L : List Message) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer3 mFts D rLo ftsRaw L g1 q = layer3 mFts D rLo ftsRaw L g2 q := by
  rw [layer3_apply_eq hmFts, layer3_apply_eq hmFts, hg]


end ShrincsGolfCandidate.Bgs4.WidthFull
