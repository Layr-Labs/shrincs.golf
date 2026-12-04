import ShrincsGolfCandidate.Wct5.GroupedSearch
import ShrincsGolfCandidate.Wct5.GroupedScheme

/-! This proof refines Scheme.honest_correct at each search, following its tree
    construction/verification induction while preserving the six first-hit counters. -/
namespace ShrincsGolfCandidate.Wct5.GroupedHonest
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Wire Codebook Scheme GroupedScheme
set_option maxHeartbeats 700000
set_option maxRecDepth 10000

private theorem sliceNodes_eq (nodes : Fin TOTAL_NODES → Node) (start len : Nat) (sub : List Node)
    (hlen : sub.length = len) (hbound : start + len ≤ TOTAL_NODES)
    (hget : ∀ i (hi : i < len), nodes ⟨start + i, by omega⟩ = sub.getD i 0) :
    sliceNodes nodes start len = sub := by
  apply List.ext_getElem
  · simp [sliceNodes, hlen]
  · intro i hi1 hi2
    simp only [sliceNodes, List.getElem_map, List.getElem_range]
    have hi : i < len := by simp [sliceNodes] at hi1; exact hi1
    rw [dif_pos (by omega), hget i hi]
    simp [List.getD_eq_getElem?_getD, hi2]

private theorem getD_append_left {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : l1.length ≤ i) : (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private def remPosBound (rem : Nat) : Nat :=
  if rem = 5 then 2 ^ 43 else if rem = 4 then 2 ^ 34 else if rem = 3 then 2 ^ 25 else 2 ^ (8 * rem)

private theorem signHtLoop_counter_bounds (h : Hash) (seed : BitVec 128) (rem pos : Nat) (root : Node)
    (ns : List Node) (cs : List (BitVec 24)) (ons : List Node) (ocs : List (BitVec 24))
    (good : ∀ c ∈ cs, c.toNat < M_WOTS)
    (signed : evalWithAnswerFn h (signHtLoop seed rem pos root ns cs) = some (ons, ocs)) :
    ∀ c ∈ ocs, c.toNat < M_WOTS := by
  induction rem generalizing pos root ns cs with
  | zero =>
    simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at signed
    rw [← signed.2]; simpa using good
  | succ rem ih =>
    unfold signHtLoop at signed
    rw [evalWithAnswerFn_bind] at signed
    generalize hs : evalWithAnswerFn h (searchLoop _ (decodeWots _) M_WOTS 0) = found at signed
    cases found with
    | none => simp at signed
    | some pair =>
      rcases pair with ⟨ctr, digits⟩
      obtain ⟨_, hc, _⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_WOTS 0 ctr digits hs
      simp only [evalWithAnswerFn_bind] at signed
      apply ih _ _ _ _ _ signed
      intro c hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hc
      · exact good _ hm

private theorem getD_counter_bounded (xs : List (BitVec 24)) (i : Nat) (good : ∀ c ∈ xs, c.toNat < M_WOTS) :
    (xs.getD i 0).toNat < M_WOTS := by
  rw [List.getD_eq_getElem?_getD]
  cases he : xs[i]? with
  | none => decide
  | some c => exact good c (List.mem_of_getElem? he)

theorem honest_first_hits (h : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : Bytes S_BYTES)
    (hkg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    ∃ p, decodeSig sig = some p ∧ Encodable p ∧ ∃ posBv coords,
      evalWithAnswerFn h (searchLoop (fun c => wireHMsg c p.r msg) decodeHMsg 4 (p.ctrFts.toNat/4*4)) =
        some (p.ctrFts.toNat,posBv,coords) ∧
      ∀ starts : Fin D_LAYERS → BitVec 24, (∀ i, (starts i).toNat = (p.ctrsHt i).toNat/2*2) →
        let roots := evalWithAnswerFn h (verifyWctLoop posBv.toNat coords p.nodes WCT_K [])
        let fr := ansNode (h (wireForestRoot posBv.toNat roots))
        ∃ top cs, evalWithAnswerFn h (collectHt p.nodes starts D_LAYERS posBv.toNat fr) = some (top,cs) ∧
          nodeLo top = pk ∧ ∀ i : Fin D_LAYERS, cs i.val = (p.ctrsHt i).toNat := by
  unfold keygenIdeal at hkg
  rw [evalWithAnswerFn_bind] at hkg
  generalize hkg_th : evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0) = kgRes at hkg
  rcases kgRes with ⟨topRoot, kgAuth, kgSv⟩
  simp only [evalWithAnswerFn_pure, Option.some.injEq] at hkg
  unfold signIdeal at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
  set r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
  cases hf : evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) with
  | none => rw [hf] at hsg; simp at hsg
  | some pFts =>
    rw [hf] at hsg
    rcases pFts with ⟨ctrFts, posBv, coords⟩
    obtain ⟨_, hctrFtsLt, hdecHMsg⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_FTS 0 ctrFts (posBv, coords) hf
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
    set wctRes := evalWithAnswerFn h (signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] [])
    set frRoot := ansNode (h (wireForestRoot posBv.toNat wctRes.1))
    cases hht : evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS posBv.toNat frRoot wctRes.2 []) with
    | none => rw [hht] at hsg; simp at hsg
    | some htRes =>
      rw [hht] at hsg
      rcases htRes with ⟨allNodes, ctrsHt⟩
      simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
      set pSig : ParsedSig := {
        r := r
        nodes := fun k => allNodes.getD k.val 0
        ctrFts := BitVec.ofNat 28 ctrFts
        ctrsHt := fun l => ctrsHt.getD l.val 0
      }
      -- Analyze WCT loop: roots, length, prefix preservation, and verification agreement
      have hwctInv : ∀ rem roots accNodes, rem ≤ WCT_K → accNodes.length = wctSigBase (WCT_K - rem) →
          let res := evalWithAnswerFn h (signWctLoop (skSeedOf sk) posBv.toNat coords rem roots accNodes)
          res.2.length = 66 ∧
          (∀ i < accNodes.length, res.2.getD i 0 = accNodes.getD i 0) ∧
          (∀ (nodes : Fin TOTAL_NODES → Node),
            (∀ k : Fin TOTAL_NODES, k.val < 66 → nodes k = res.2.getD k.val 0) →
            evalWithAnswerFn h (verifyWctLoop posBv.toNat coords nodes rem roots) = res.1) := by
        intro rem
        induction rem with
        | zero =>
          intro roots accNodes _ hlen
          simp only [signWctLoop, verifyWctLoop, evalWithAnswerFn_pure]
          exact ⟨by simpa [WCT_K, wctSigBase] using hlen, fun _ _ => trivial, fun _ _ => trivial⟩
        | succ rem ih =>
          intro roots accNodes hrem hlen
          unfold signWctLoop
          rw [evalWithAnswerFn_bind]
          set j := WCT_K - (rem + 1)
          set cr := coords ⟨j, by dsimp only [j]; unfold WCT_K; omega⟩
          set vf : Nat → Nat := fun ci => if hi : ci < WCT_LC then (wctUnrank cr.2 ⟨ci, hi⟩).val else 0
          have hsv : validSaveV true j (some vf) := by
            intro ci hci; simp only [leafL, leafMaxStep, ite_true] at hci ⊢
            simp only [vf, hci, ↓reduceDIte]
            have := (wctUnrank cr.2 ⟨ci, hci⟩).isLt; simp only [WCT_WC]; omega
          have hdiv : cr.1.val / 2 ^ wctHeight j = 0 := Nat.div_eq_of_lt cr.1.isLt
          have hthSpec := (evalWithAnswerFn_treehashM_spec h true (skSeedOf sk) j posBv.toNat (some cr.1.val) (some vf) hsv (wctHeight j) 0).2
            cr.1.val vf rfl rfl hdiv
          generalize hthEq : evalWithAnswerFn h (treehashM true (skSeedOf sk) j posBv.toNat (some cr.1.val) (some vf) (wctHeight j) 0) = th
          rw [hthEq] at hthSpec
          rcases th with ⟨rootJ, authJ, chainsJ⟩
          obtain ⟨hlenCh, hlenAuth, hverTree⟩ := hthSpec
          dsimp only at hlenCh hlenAuth hverTree ⊢
          simp only [leafL, ↓reduceIte] at hlenCh
          have hjLt : j < 5 := by dsimp only [j]; unfold WCT_K; omega
          have hstepJ := wctSigBase_step j hjLt
          have hjSucc : j + 1 = WCT_K - rem := by dsimp only [j]; unfold WCT_K at hrem ⊢; omega
          have haccNewLen : (accNodes ++ chainsJ ++ authJ).length = wctSigBase (WCT_K - rem) := by
            simp only [List.length_append, hlen, hlenCh, hlenAuth]
            rw [← hjSucc, ← hstepJ]
          obtain ⟨hfinLen, hpres, hihVer⟩ := ih (rootJ :: roots) (accNodes ++ chainsJ ++ authJ) (by omega) haccNewLen
          refine ⟨hfinLen, fun i hi => ?_, fun nodes hnodes => ?_⟩
          · rw [hpres i (by simp [List.length_append]; omega)]
            rw [List.append_assoc, getD_append_left _ _ i 0 hi]
          · unfold verifyWctLoop
            rw [evalWithAnswerFn_bind]
            have hbase : wctSigBase j = accNodes.length := by
              rw [hlen]
            have hle66 := wctSigBase_le (j + 1)
            have hLC : WCT_LC = 4 := rfl
            have hchEq : sliceNodes nodes (wctSigBase j) WCT_LC = chainsJ := by
              apply sliceNodes_eq nodes (wctSigBase j) WCT_LC chainsJ hlenCh
                (by simp only [TOTAL_NODES]; omega)
              intro i hi
              have hlt70 : wctSigBase j + i < 66 := by omega
              rw [hnodes ⟨wctSigBase j + i, by simp [TOTAL_NODES]; omega⟩ hlt70]
              have hltNew : wctSigBase j + i < (accNodes ++ chainsJ ++ authJ).length := by
                simp only [List.length_append, hlenCh, hlenAuth, hbase] at *; omega
              rw [hpres _ hltNew, getD_append_left (accNodes ++ chainsJ) authJ _ 0 (by simp [List.length_append, hbase, hlenCh]; omega)]
              rw [getD_append_right accNodes chainsJ _ 0 (by omega)]
              rw [show wctSigBase j + i - accNodes.length = i by omega]
            have hauthEq : sliceNodes nodes (wctSigBase j + WCT_LC) (wctHeight j) = authJ := by
              apply sliceNodes_eq nodes (wctSigBase j + WCT_LC) (wctHeight j) authJ hlenAuth
                (by simp only [TOTAL_NODES]; omega)
              intro i hi
              have hlt70 : wctSigBase j + WCT_LC + i < 66 := by omega
              rw [hnodes ⟨wctSigBase j + WCT_LC + i, by simp [TOTAL_NODES]; omega⟩ hlt70]
              have hltNew : wctSigBase j + WCT_LC + i < (accNodes ++ chainsJ ++ authJ).length := by
                simp only [List.length_append, hlenCh, hlenAuth, hbase] at *; omega
              rw [hpres _ hltNew, getD_append_right (accNodes ++ chainsJ) authJ _ 0
                (by simp [List.length_append, hbase, hlenCh])]
              have hsub : wctSigBase j + WCT_LC + i - (accNodes ++ chainsJ).length = i := by
                simp only [List.length_append, hbase, hlenCh]; omega
              rw [hsub]
            change evalWithAnswerFn h (verifyWctLoop posBv.toNat coords nodes rem
              (evalWithAnswerFn h (verifyTreeM true j posBv.toNat cr.1.val (wctHeight j) vf
                (sliceNodes nodes (wctSigBase j) WCT_LC) (sliceNodes nodes (wctSigBase j + WCT_LC) (wctHeight j))) :: roots)) = _
            rw [hchEq, hauthEq, hverTree]
            exact hihVer nodes hnodes
      -- Analyze HT loop: prefix preservation, ctr preservation, and top-root recovery
      have htopEq0 : topRoot = (evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0)).1 := by
        rw [hkg_th]
      have hhtInv : ∀ rem remPos curRoot accNodes accCtrs resNodes resCtrs,
          rem ≤ D_LAYERS →
          remPos < remPosBound rem →
          accNodes.length = htSigBase (D_LAYERS - rem) →
          accCtrs.length = D_LAYERS - rem →
          (rem = 0 → curRoot = topRoot) →
          evalWithAnswerFn h (signHtLoop (skSeedOf sk) rem remPos curRoot accNodes accCtrs) = some (resNodes, resCtrs) →
          (∀ i < accNodes.length, resNodes.getD i 0 = accNodes.getD i 0) ∧
          (∀ i < accCtrs.length, resCtrs.getD i 0 = accCtrs.reverse.getD i 0) ∧
          ∀ starts : Fin D_LAYERS → BitVec 24, (∀ i, (starts i).toNat = (resCtrs.getD i.val 0).toNat/2*2) →
            ∃ cs, evalWithAnswerFn h (collectHt (fun k => resNodes.getD k.val 0) starts rem remPos curRoot) =
              some (topRoot,cs) ∧
              ∀ i : Fin D_LAYERS, D_LAYERS-rem ≤ i.val → cs i.val = (resCtrs.getD i.val 0).toNat := by
        intro rem
        induction rem with
        | zero =>
          intro remPos curRoot accNodes accCtrs resNodes resCtrs _ _ _ _ htop hEq
          simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
          intro starts _
          exact ⟨fun _ => 0,by simp [collectHt,htop rfl],fun i hi => by have := i.isLt; omega⟩
        | succ rem ih =>
          intro remPos curRoot accNodes accCtrs resNodes resCtrs hrem hposB hlenN hlenC _ hEq
          unfold signHtLoop at hEq
          rw [evalWithAnswerFn_bind] at hEq
          set l := D_LAYERS - (rem + 1)
          set hl := htHeight l
          set leaf := remPos % 2 ^ hl
          set tree := remPos / 2 ^ hl
          cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) M_WOTS 0) with
          | none => rw [hs] at hEq; simp at hEq
          | some pWots =>
            rw [hs] at hEq
            rcases pWots with ⟨ctrL, vHt⟩
            obtain ⟨_, hctrLt, hdecWots⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_WOTS 0 ctrL vHt hs
            dsimp only at hEq
            rw [evalWithAnswerFn_bind] at hEq
            set vf : Nat → Nat := htVf vHt
            have hsv : validSaveV false l (some vf) :=
              htVf_validSaveV ((decodeWots_some_iff _ _ vHt).mp hdecWots).2
            have hdiv : leaf / 2 ^ hl = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
            have hthAll := evalWithAnswerFn_treehashM_spec h false (skSeedOf sk) l tree (some leaf) (some vf) hsv hl 0
            generalize hthEq : evalWithAnswerFn h (treehashM false (skSeedOf sk) l tree (some leaf) (some vf) hl 0) = th at hEq
            rw [hthEq] at hthAll
            rcases th with ⟨nextRoot, authL, chainsL⟩
            obtain ⟨hlenCh, hlenAuth, hverTree⟩ := hthAll.2 leaf vf rfl rfl hdiv
            dsimp only at hlenCh hlenAuth hverTree hEq
            have hlLt : l < D_LAYERS := by dsimp only [l]; unfold D_LAYERS at *; omega
            have hnextLenN : (accNodes ++ chainsL ++ authL).length = htSigBase (D_LAYERS - rem) := by
              have hstep := htSigBase_step l hlLt
              have hsucc : l + 1 = D_LAYERS - rem := by omega
              simp only [List.length_append, hlenN, hlenCh, hlenAuth, leafL, Bool.false_eq_true, ↓reduceIte]
              rw [← hsucc]; exact hstep
            have hnextLenC : (BitVec.ofNat 24 ctrL :: accCtrs).length = D_LAYERS - rem := by
              simp only [List.length_cons, hlenC]; omega
            have htreeB : tree < remPosBound rem := by
              have hdivPow : remPosBound (rem + 1) = 2 ^ hl * remPosBound rem := by
                have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by unfold D_LAYERS at hrem; omega
                rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
                  (simp only [remPosBound, hl, l, D_LAYERS, htHeight]; norm_num)
              exact Nat.div_lt_of_lt_mul (by rw [← hdivPow]; exact hposB)
            have htopNext : rem = 0 → nextRoot = topRoot := by
              intro hrem0
              subst hrem0
              have hl4 : l = 4 := by simp [l, D_LAYERS]
              have htree0 : tree = 0 := by simp [remPosBound] at htreeB; omega
              have htopEq := hthAll.1
              dsimp only at htopEq
              simp only [hl4, htree0, hl] at htopEq
              exact htopEq.trans htopEq0.symm
            obtain ⟨hpresN, hpresC, hihVer⟩ := ih tree nextRoot (accNodes ++ chainsL ++ authL)
              (BitVec.ofNat 24 ctrL :: accCtrs) resNodes resCtrs (by omega) htreeB hnextLenN hnextLenC htopNext hEq
            refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
            · rw [hpresN i (by simp [List.length_append]; omega)]
              rw [List.append_assoc, getD_append_left _ _ i 0 hi]
            · rw [hpresC i (by simp [List.length_cons]; omega)]
              rw [List.reverse_cons, getD_append_left _ _ i 0 (by simp [hi])]
            · intro starts hstarts
              obtain ⟨rest,hrest,hcRest⟩ := hihVer starts hstarts
              refine ⟨(fun i => if i=l then ctrL else rest i),?_,?_⟩
              · unfold collectHt
                rw [evalWithAnswerFn_bind]
                have hctrGet : resCtrs.getD l 0 = BitVec.ofNat 24 ctrL := by
                  rw [hpresC l (by simp [List.length_cons, hlenC, l])]
                  rw [List.reverse_cons, getD_append_right _ _ l 0 (by simp [hlenC, l])]
                  simp [hlenC, l]
                have hctrNat : (resCtrs.getD l 0).toNat = ctrL := by
                  rw [hctrGet, BitVec.toNat_ofNat]
                  exact Nat.mod_eq_of_lt (lt_trans hctrLt (by unfold M_WOTS; norm_num))
                have hfound : evalWithAnswerFn h
                    (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) 2
                      (starts ⟨l,hlLt⟩).toNat) = some (ctrL,vHt) := by
                  rw [hstarts ⟨l,hlLt⟩]
                  change evalWithAnswerFn h (searchLoop _ _ 2 ((resCtrs.getD l 0).toNat/2*2)) = _
                  rw [hctrNat]
                  exact searchLoop_replay2 h _ _ M_WOTS ctrL vHt hs
                rw [hfound]
                dsimp only
                rw [evalWithAnswerFn_bind]
                have hbase : htSigBase l = accNodes.length := hlenN.symm.trans (by rfl)
                have hboundN : htSigBase l + htL l + hl ≤ TOTAL_NODES := by
                  rw [htSigBase_step l hlLt]; exact htSigBase_le _
                have hlenCh' : chainsL.length = htL l := by simpa [leafL] using hlenCh
                have hchEq : sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l) (htL l) = chainsL := by
                  apply sliceNodes_eq _ (htSigBase l) (htL l) chainsL hlenCh' (by omega)
                  intro i hi
                  dsimp only
                  rw [hpresN (htSigBase l + i) (by simp [List.length_append, hbase, hlenCh']; omega)]
                  rw [getD_append_left (accNodes ++ chainsL) authL _ 0 (by simp [List.length_append, hbase, hlenCh']; omega)]
                  rw [getD_append_right accNodes chainsL _ 0 (by omega)]
                  rw [show htSigBase l + i - accNodes.length = i by omega]
                have hauthEq : sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l + htL l) hl = authL := by
                  apply sliceNodes_eq _ (htSigBase l + htL l) hl authL hlenAuth hboundN
                  intro i hi
                  dsimp only
                  rw [hpresN (htSigBase l + htL l + i) (by simp [List.length_append, hbase, hlenCh', hlenAuth]; omega)]
                  rw [getD_append_right (accNodes ++ chainsL) authL _ 0 (by simp [List.length_append, hbase, hlenCh'])]
                  have hsub : htSigBase l + htL l + i - (accNodes ++ chainsL).length = i := by
                    simp only [List.length_append, hbase, hlenCh']; omega
                  rw [hsub]
                rw [hchEq,hauthEq,hverTree,evalWithAnswerFn_bind,hrest]
                rfl
              · intro i hi
                dsimp only
                by_cases ieq : i.val=l
                · rw [if_pos ieq,ieq]
                  have get : resCtrs.getD l 0 = BitVec.ofNat 24 ctrL := by
                    rw [hpresC l (by simp [List.length_cons,hlenC,l])]
                    rw [List.reverse_cons,getD_append_right _ _ l 0 (by simp [hlenC,l])]
                    simp [hlenC,l]
                  rw [get,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_trans hctrLt (by unfold M_WOTS; norm_num))]
                · rw [if_neg ieq]
                  exact hcRest i (by dsimp only [l] at ieq; omega)
      -- Combine WCT and HT invariants on verifyIdeal
      obtain ⟨hwctLen, _, hwctVer⟩ := hwctInv WCT_K [] [] le_rfl (by simp [WCT_K, wctSigBase])
      have hposB5 : posBv.toNat < remPosBound D_LAYERS := by
        simpa [remPosBound, D_LAYERS] using posBv.isLt
      obtain ⟨hhtPresN, _, hhtVer⟩ := hhtInv D_LAYERS posBv.toNat frRoot wctRes.2 [] allNodes ctrsHt
        le_rfl hposB5 (by simpa [htSigBase, D_LAYERS] using hwctLen) (by simp [D_LAYERS]) (by simp [D_LAYERS]) hht
      have hctrBounds := signHtLoop_counter_bounds h _ _ _ _ _ [] _ _ (by simp) hht
      have hfits : Encodable pSig := by
        constructor
        · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hctrFtsLt
        · intro i; exact getD_counter_bounded _ i.val hctrBounds
      refine ⟨pSig,by rw [← hsg]; exact decodeSig_encodeSig pSig hfits,hfits,posBv,coords,?_,?_⟩
      · have hftsNat : pSig.ctrFts.toNat = ctrFts := by
          simp only [pSig,BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (lt_trans hctrFtsLt (by unfold M_FTS; norm_num))
        rw [hftsNat]
        exact searchLoop_replay4 h _ _ M_FTS ctrFts _ hf
      · intro starts hstarts
        dsimp only
        have hwctNodes : ∀ k : Fin TOTAL_NODES, k.val < 66 → pSig.nodes k = wctRes.2.getD k.val 0 := by
          intro k hk
          exact hhtPresN k.val (by rw [hwctLen]; exact hk)
        rw [hwctVer pSig.nodes hwctNodes]
        obtain ⟨cs,hcs,hraw⟩ := hhtVer starts hstarts
        exact ⟨topRoot,cs,hcs,hkg,fun i => hraw i (by omega)⟩

/-- Wire-independent bridge from the exact signer to the public grouped expander. -/
theorem honest_expand_with (h : Hash) (sk : SecretKey) (msg : Message) (pk : PublicKey)
    (w : GroupedWire.Long)
    (kg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (sg : evalWithAnswerFn h (signIdeal (sk,msg)) = some w)
    (base : ∀ p, decodeSig w = some p → Encodable p →
      ∃ b, decodeSig (baseWire (GroupedWire.pack w)) = some b ∧
        b.r = p.r ∧ b.nodes = p.nodes ∧ b.ctrFts.toNat = p.ctrFts.toNat/4*4 ∧
        (∀ i, (b.ctrsHt i).toNat = (p.ctrsHt i).toNat/2*2) ∧
        (∀ cs, (∀ i : Fin D_LAYERS, cs i.val = (p.ctrsHt i).toNat) →
          finish (GroupedWire.pack w) b p.ctrFts.toNat cs = some w)) :
    evalWithAnswerFn h (expand msg pk (GroupedWire.pack w)) = some w := by
  obtain ⟨p,hd,enc,pos,coords,hfts,hht⟩ := honest_first_hits h sk msg pk w kg sg
  obtain ⟨b,hb,hr,hn,hf,hs,hfin⟩ := base p hd enc
  rw [expand,hb,evalWithAnswerFn_bind,hr,hf,hfts]
  simp only [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,hn]
  obtain ⟨top,cs,hcol,hpk,hcs⟩ := hht b.ctrsHt hs
  rw [hcol]
  simpa only [hpk,if_true,evalWithAnswerFn_pure] using hfin cs hcs

end ShrincsGolfCandidate.Wct5.GroupedHonest
