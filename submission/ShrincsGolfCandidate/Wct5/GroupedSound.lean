import ShrincsGolfCandidate.Wct5.GroupedScheme

namespace ShrincsGolfCandidate.Wct5.GroupedScheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Wire Codebook Scheme GroupedWire

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

theorem collect_sound (h : Hash) (nodes : Fin TOTAL_NODES → Node)
    (starts final : Fin D_LAYERS → BitVec 24) :
    ∀ rem pos cur top cs, rem ≤ D_LAYERS →
      evalWithAnswerFn h (collectHt nodes starts rem pos cur) = some (top,cs) →
      (∀ i : Fin D_LAYERS, D_LAYERS-rem ≤ i.val → (final i).toNat = cs i.val) →
      evalWithAnswerFn h (verifyHtLoop nodes final rem pos cur) = some top := by
  intro rem
  induction rem with
  | zero =>
    intro pos cur top cs _ hit _
    simp only [collectHt,evalWithAnswerFn_pure,Option.some.injEq,Prod.mk.injEq] at hit
    simp [verifyHtLoop, hit.1]
  | succ rem ih =>
    intro pos cur top cs within hit agree
    let l : Fin D_LAYERS := ⟨D_LAYERS-(rem+1),by unfold D_LAYERS; omega⟩
    let hl := htHeight l.val
    let tree := pos / 2^hl
    let leaf := pos % 2^hl
    let query := fun c => wireHWots l.val tree leaf c cur
    unfold collectHt at hit
    rw [evalWithAnswerFn_bind] at hit
    cases hs : evalWithAnswerFn h (searchLoop query decodeWots 8 (starts l).toNat) with
    | none =>
      rw [show evalWithAnswerFn h (searchLoop _ _ _ _) = none from hs] at hit
      simp at hit
    | some pair =>
      obtain ⟨ctr,digits⟩ := pair
      rw [show evalWithAnswerFn h (searchLoop _ _ _ _) = some (ctr,digits) from hs] at hit
      dsimp only at hit
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind] at hit
      let vf := fun ci => if hi : ci < HT_L then (digits ⟨ci,hi⟩).val else 0
      let body := verifyTreeM false l.val tree leaf hl vf
        (sliceNodes nodes (htSigBase l.val) HT_L) (sliceNodes nodes (htSigBase l.val+HT_L) hl)
      let next := evalWithAnswerFn h body
      cases hx : evalWithAnswerFn h (collectHt nodes starts rem tree next) with
      | none =>
        rw [show evalWithAnswerFn h (collectHt _ _ _ _ _) = none from hx] at hit
        simp at hit
      | some result =>
        obtain ⟨rt,rest⟩ := result
        rw [show evalWithAnswerFn h (collectHt _ _ _ _ _) = some (rt,rest) from hx] at hit
        simp only [evalWithAnswerFn_pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        have thisLayer : (final l).toNat = ctr := by simpa only [l,if_pos rfl,if_true] using agree l le_rfl
        have good := (evalWithAnswerFn_searchLoop_some h query decodeWots _ _ _ _ hs).2.2
        have nextOK := ih tree next rt rest (by omega) hx (by
          intro i afterLayer
          have neq : i.val ≠ D_LAYERS-(rem+1) := by omega
          simpa only [if_neg neq] using agree i (by omega))
        unfold verifyHtLoop
        rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
        have hg : decodeWots (h (query (final l).toNat)) = some digits := by rw [thisLayer]; exact good
        rw [show decodeWots (h (wireHWots _ _ _ _ _)) = some digits from hg]
        dsimp only
        rw [evalWithAnswerFn_bind]
        exact nextOK

theorem expand_sound (h : Hash) (msg : Message) (pk : PublicKey) (s : Short) (w : Long)
    (hit : evalWithAnswerFn h (expand msg pk s) = some w) :
    pack w = s ∧ evalWithAnswerFn h (verifyIdeal (msg,pk,w)) = some () := by
  unfold expand at hit
  cases hd : decodeSig (baseWire s) with
  | none => simp [hd] at hit
  | some p =>
    rw [hd] at hit
    rw [evalWithAnswerFn_bind] at hit
    cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHMsg c p.r msg) decodeHMsg 8 p.ctrFts.toNat) with
    | none => simp [hs] at hit
    | some pair =>
      obtain ⟨f,pos,coords⟩ := pair
      rw [hs] at hit
      dsimp only at hit
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_bind] at hit
      let roots := evalWithAnswerFn h (verifyWctLoop pos.toNat coords p.nodes WCT_K [])
      let fr := ansNode (h (wireForestRoot pos.toNat roots))
      cases hx : evalWithAnswerFn h (collectHt p.nodes p.ctrsHt D_LAYERS pos.toNat fr) with
      | none =>
        rw [show evalWithAnswerFn h (collectHt _ _ _ _ _) = none from hx] at hit
        simp at hit
      | some result =>
        obtain ⟨top,cs⟩ := result
        rw [show evalWithAnswerFn h (collectHt _ _ _ _ _) = some (top,cs) from hx] at hit
        dsimp only at hit
        by_cases correct : nodeLo top = pk
        · rw [if_pos correct,evalWithAnswerFn_pure] at hit
          obtain ⟨packed,smallF,smallH,full⟩ := finish_spec _ _ _ _ _ hit
          refine ⟨packed,?_⟩
          have good := (evalWithAnswerFn_searchLoop_some h _ _ _ _ _ _ hs).2.2
          have ht := collect_sound h _ _ (fun i => BitVec.ofNat 24 (cs i.val))
            _ _ _ _ _ le_rfl hx (by intro i _; exact Nat.mod_eq_of_lt (smallH i))
          unfold verifyIdeal
          dsimp only
          rw [full]
          dsimp only
          rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt smallF,good]
          dsimp only
          rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_bind]
          rw [show evalWithAnswerFn h (verifyHtLoop _ _ _ _ _) = some top from ht]
          simp [correct]
        · simp [correct] at hit

end ShrincsGolfCandidate.Wct5.GroupedScheme
