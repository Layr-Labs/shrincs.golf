import ShrincsGolfCandidate.Wct5.GroupedFastBridge

namespace ShrincsGolfCandidate.Wct5.GroupedFast

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Wire Codebook Scheme GroupedWire GroupedScheme

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

theorem collect_range (h : Hash) (nodes : Fin TOTAL_NODES → Node) (starts : Fin D_LAYERS → BitVec 24) :
    ∀ rem pos cur root cs, rem ≤ D_LAYERS →
      evalWithAnswerFn h (collectHt nodes starts rem pos cur) = some (root,cs) →
      ∀ i : Fin D_LAYERS, D_LAYERS-rem ≤ i.val →
      (starts i).toNat ≤ cs i.val ∧ cs i.val < (starts i).toNat+8 := by
  intro rem
  induction rem with
  | zero => intro pos cur root cs bound hit i hi; have := i.isLt; omega
  | succ rem ih =>
    intro pos cur root cs bound hit i hi
    let l : Fin D_LAYERS := ⟨D_LAYERS-(rem+1),by unfold D_LAYERS; omega⟩
    let hl := htHeight l.val
    let tree := pos / 2^hl
    let leaf := pos % 2^hl
    let q := fun c => wireHWots l.val tree leaf c cur
    unfold collectHt at hit
    rw [evalWithAnswerFn_bind] at hit
    cases hs : evalWithAnswerFn h (searchLoop q decodeWots 8 (starts l).toNat) with
    | none =>
      rw [show evalWithAnswerFn h (searchLoop _ _ _ _) = none from hs] at hit
      simp at hit
    | some pair =>
      obtain ⟨ctr,digits⟩ := pair
      rw [show evalWithAnswerFn h (searchLoop _ _ _ _) = some (ctr,digits) from hs] at hit
      dsimp only at hit
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind] at hit
      let vf := fun ci => if hi : ci < HT_L then (digits ⟨ci,hi⟩).val else 0
      let next := evalWithAnswerFn h (verifyTreeM false l.val tree leaf hl vf
        (sliceNodes nodes (htSigBase l.val) HT_L) (sliceNodes nodes (htSigBase l.val+HT_L) hl))
      cases hx : evalWithAnswerFn h (collectHt nodes starts rem tree next) with
      | none =>
        rw [show evalWithAnswerFn h (collectHt _ _ _ _ _) = none from hx] at hit
        simp at hit
      | some result =>
        obtain ⟨rt,rest⟩ := result
        rw [show evalWithAnswerFn h (collectHt _ _ _ _ _) = some (rt,rest) from hx] at hit
        simp only [evalWithAnswerFn_pure,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        by_cases here : i.val = D_LAYERS-(rem+1)
        · have hlEq : i = l := Fin.ext here
          have hb := evalWithAnswerFn_searchLoop_some h q decodeWots _ _ _ _ hs
          dsimp only
          rw [if_pos here,hlEq]
          exact ⟨hb.1,hb.2.1⟩
        · dsimp only
          rw [if_neg here]
          exact ih tree next rt rest (by omega) hx i (by omega)

theorem scan_range (h : Hash) (msg : Message) (pk : PublicKey) (s : Short) (p : ParsedSig)
    (f : Nat) (cs : Nat → Nat) (hit : evalWithAnswerFn h (scan msg pk s) = some (p,f,cs)) :
    decodeSig (baseWire s)=some p ∧
    (p.ctrFts.toNat ≤ f ∧ f < p.ctrFts.toNat+8) ∧
    (∀ i : Fin D_LAYERS, (p.ctrsHt i).toNat ≤ cs i.val ∧ cs i.val < (p.ctrsHt i).toNat+8) := by
  unfold scan at hit
  cases hd : decodeSig (baseWire s) with
  | none => simp [hd] at hit
  | some p0 =>
    rw [hd,evalWithAnswerFn_bind] at hit
    cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHMsg c p0.r msg) decodeHMsg 8 p0.ctrFts.toNat) with
    | none => simp [hs] at hit
    | some pair =>
      obtain ⟨c,pos,coords⟩ := pair
      rw [hs] at hit
      dsimp only at hit
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_bind] at hit
      let roots := evalWithAnswerFn h (verifyWctLoop pos.toNat coords p0.nodes WCT_K [])
      let fr := ansNode (h (wireForestRoot pos.toNat roots))
      cases hx : evalWithAnswerFn h (collectHt p0.nodes p0.ctrsHt D_LAYERS pos.toNat fr) with
      | none =>
        rw [show evalWithAnswerFn h (collectHt _ _ _ _ _) = none from hx] at hit
        simp at hit
      | some result =>
        obtain ⟨top,rest⟩ := result
        rw [show evalWithAnswerFn h (collectHt _ _ _ _ _) = some (top,rest) from hx] at hit
        dsimp only [evalWithAnswerFn_pure,Option.bind_some] at hit
        split at hit
        next =>
          obtain ⟨rfl,rfl,rfl⟩ := Option.some.inj hit
          have hb := evalWithAnswerFn_searchLoop_some h _ _ _ _ _ _ hs
          exact ⟨rfl,⟨hb.1,hb.2.1⟩,fun i => collect_range h _ _ _ _ _ _ _ le_rfl hx i (by omega)⟩
        next => contradiction

end ShrincsGolfCandidate.Wct5.GroupedFast
