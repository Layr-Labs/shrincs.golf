import ShrincsGolfCandidate.Bgs4.WidthFullLaw
import ShrincsGolfCandidate.Bgs4.WidthHonest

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
/-- Pure deterministic signing from `ω : FullSecrets mFts mWots` (zero dependency on `base`!). -/
noncomputable def signPlanted {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) :
    Option (Bytes S_BYTES) :=
  match firstSome decodeHMsg mFts (ω.ftsRaw msg) with
  | none => none
  | some (ctrFts, gd) =>
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      let w0 := firstSome (WidthBook.decode 0) (htSearchCap mWots 0)
        (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos)))
      let w1 := firstSome (WidthBook.decode 1) (htSearchCap mWots 1)
        (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos)))
      let w2 := firstSome (WidthBook.decode 2) (htSearchCap mWots 2)
        (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos)))
      let w3 := firstSome (WidthBook.decode 3) (htSearchCap mWots 3)
        (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos)))
      match w0, w1, w2, w3 with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
          let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
          let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
          some (encodeSig {
            r := ω.rLo msg
            nodes := canonicalSigNodes (WidthAction.values ω.v) gd cws
            ctrFts := BitVec.ofNat 26 ctrFts
            ctrsHt := fun l => BitVec.ofNat 24 (ctrs l)
          })
      | _, _, _, _ => none
theorem addressed_agrees {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    AgreesOnCircuit (WidthProjected.hash (addressedTable base ω)) (skSeedOf ω.sk) (WidthAction.values ω.v) := by
  have hag := WidthAction.agrees WidthProjected.wots base (skSeedOf ω.sk) ω.v
  have hq {q} (ht : queryTag q < 2) :
      WidthProjected.hash (addressedTable base ω) q =
      WidthProjected.hash (WidthAction.overlay base (skSeedOf ω.sk) ω.v) q :=
    congrArg (WidthAction.reply WidthProjected.wots q) (addressedTable_of_queryTag_lt_two base ω ht)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pos layer owner pair
    rw [hq (by rw [queryTag_wireBgsPrf]; decide)]
    exact hag.prfBgsLo pos layer owner pair
  · intro pos layer owner pair
    rw [hq (by rw [queryTag_wireBgsPrf]; decide)]
    exact hag.prfBgsHi pos layer owner pair
  · intro l tree leaf pair
    rw [hq (by rw [queryTag_wirePrfHt]; decide)]
    exact hag.prfHtLo l tree leaf pair
  · intro l tree leaf pair h1
    rw [hq (by rw [queryTag_wirePrfHt]; decide)]
    exact hag.prfHtHi l tree leaf pair h1
  · intro s
    have htag : queryTag (canonicalQuery (WidthAction.values ω.v) s) = TAG_CIRCUIT :=
      queryTag_eq_zero_of_frame (frame_siteQuery s _ (List.length_map _))
    rw [hq (by rw [htag]; decide)]
    exact hag.site s

theorem keygenPlanted {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    evalWithAnswerFn (addressedTable base ω) (WidthProjected.keygen ω.sk) =
      some (nodeLo (ω.v.nv topRootSite)) := by
  rw [WidthProjected.keygen, WidthAction.eval_run, eval_keygenIdeal_honest (addressed_agrees base ω),
      WidthAction.values_nv,WidthAction.node_lo]

private theorem eval_signHtLoop_isSome_of_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (accNodes : List Node)
    (hall : ∀ l : Fin D_LAYERS,
      let w := wotsLeafOfPos l pos
      (evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
        (decodeWots l.val) (htMaxCtr l.val) 0)).isSome) :
    (evalWithAnswerFn h (signHtLoop skSeed D_LAYERS pos.val (v.nv (forestRootSite pos)) accNodes [])).isSome := by
  let curMsg : (rem : Nat) → rem ≤ 4 → Node := fun rem _ =>
    if h4 : rem = 4 then v.nv (forestRootSite pos)
    else
      let prevL : Fin D_LAYERS := ⟨3 - rem, by unfold D_LAYERS; omega⟩
      v.nv (htTreeLabel prevL ⟨htTree prevL.val pos.val, htTree_lt prevL.val prevL.isLt pos.isLt⟩
        (htHeight prevL.val) 0 le_rfl (by simp))
  have hsome : ∀ (rem : Nat) (hrem : rem ≤ 4) (accN : List Node) (accC : List (BitVec 24)),
      (evalWithAnswerFn h (signHtLoop skSeed rem (pos.val / 2 ^ htBitOffset (4 - rem))
        (curMsg rem hrem) accN accC)).isSome := by
    intro rem
    induction rem with
    | zero => intro _ _ _; simp [signHtLoop]
    | succ rem ih =>
      intro hrem accN accC
      unfold signHtLoop
      rw [evalWithAnswerFn_bind]
      set l : Fin D_LAYERS := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩
      set w := wotsLeafOfPos l pos
      have hl_eq : l.val = 4 - (rem + 1) := rfl
      have htree_eq : (pos.val / 2 ^ htBitOffset (4 - (rem + 1))) / 2 ^ htHeight l.val = w.tree.val := by
        rw [← hl_eq, ht_remPos_div]; rfl
      have hleaf_eq : (pos.val / 2 ^ htBitOffset (4 - (rem + 1))) % 2 ^ htHeight l.val = w.leaf.val := by
        rw [← hl_eq, ht_remPos_mod]; rfl
      have hcur_eq : curMsg (rem + 1) hrem = v.nv (honestMsgSite w) := by
        by_cases hrem3 : rem = 3
        · subst hrem3
          have hl0 : l = ⟨0, by decide⟩ := Fin.ext (by dsimp only [l, D_LAYERS])
          simp only [curMsg, ↓reduceDIte, w, hl0, honestMsgSite_wotsLeafOfPos_zero]
        · have hne4 : rem + 1 ≠ 4 := by omega
          have hl_mk : l = ⟨(3 - (rem + 1)) + 1, by unfold D_LAYERS; omega⟩ :=
            Fin.ext (by simp only [hl_eq]; omega)
          simp only [curMsg, hne4, ↓reduceDIte, w, hl_mk]
          rw [honestMsgSite_wotsLeafOfPos_succ (3 - (rem + 1)) (by omega) pos, htTreeLabel_top]
      have hfnEq :
          (fun c => wireHWots l.val ((pos.val / 2 ^ htBitOffset (4 - (rem + 1))) / 2 ^ htHeight l.val)
            ((pos.val / 2 ^ htBitOffset (4 - (rem + 1))) % 2 ^ htHeight l.val) c (curMsg (rem + 1) hrem)) =
          (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w))) := by
        funext c; rw [htree_eq, hleaf_eq, hcur_eq]
      have hsearchEq := congrArg (fun f => searchLoop f (decodeWots l.val) (htMaxCtr l.val) 0) hfnEq
      rw [hsearchEq]
      obtain ⟨⟨ctrL, vHt⟩, hfound⟩ := Option.isSome_iff_exists.mp (hall l)
      rw [hfound]
      dsimp only
      rw [evalWithAnswerFn_bind]
      obtain ⟨_, _, hdecW⟩ := evalWithAnswerFn_searchLoop_some h _ (decodeWots l.val) (htMaxCtr l.val) 0 ctrL vHt hfound
      have hvalW := ((decodeWots_some_iff l.val _ vHt).mp hdecW).2
      have hsv : validSaveV l.val (some (htVf vHt)) := htVf_validSaveV hvalW
      rw [htree_eq, hleaf_eq]
      have hth := eval_treehashM_ht_honest hag l w.tree (some w.leaf.val) (some (htVf vHt)) hsv (htHeight l.val) le_rfl 0 (by simp)
      generalize hthEq : evalWithAnswerFn h (treehashM skSeed l.val w.tree.val (some w.leaf.val) (some (htVf vHt)) (htHeight l.val) 0) = th
      rw [hthEq] at hth
      rcases th with ⟨nextRoot, authL, chainsL⟩
      dsimp only at hth ⊢
      have htreeNext : w.tree.val = pos.val / 2 ^ htBitOffset (4 - rem) := by
        by_cases hrem0 : rem = 0
        · subst hrem0
          have hl3 : l.val = 3 := by dsimp only [l, D_LAYERS]
          change htTree l.val pos.val = pos.val / 2 ^ htBitOffset 4
          rw [hl3, htTree_three_eq_zero pos.isLt]
          exact (Nat.div_eq_of_lt (by simp only [htBitOffset, H_TOTAL]; exact pos.isLt)).symm
        · have hlLt3 : l.val < 3 := by omega
          have h4eq : 4 - rem = l.val + 1 := by omega
          rw [h4eq]
          exact ht_remPos_next l.val hlLt3 pos.val
      have hrootNext : nextRoot = curMsg rem (by omega) := by
        rw [hth.1]
        have hne4 : rem ≠ 4 := by omega
        simp only [curMsg, hne4, ↓reduceDIte]
        have hlEq : l = ⟨3 - rem, by unfold D_LAYERS; omega⟩ := Fin.ext (by dsimp only [l, D_LAYERS]; omega)
        have hfn : ∀ l1 l2 : Fin D_LAYERS, l1 = l2 →
            v.nv (htTreeLabel l1 (wotsLeafOfPos l1 pos).tree (htHeight l1.val) 0 le_rfl (by simp)) =
            v.nv (htTreeLabel l2 (wotsLeafOfPos l2 pos).tree (htHeight l2.val) 0 le_rfl (by simp)) := by
          rintro l1 _ rfl; rfl
        exact hfn l ⟨3 - rem, by unfold D_LAYERS; omega⟩ hlEq
      rw [htreeNext, hrootNext]
      exact ih (by omega) _ _
  have h4 := hsome 4 le_rfl accNodes []
  simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, curMsg, ↓reduceDIte] at h4
  have h4Eq : signHtLoop skSeed 4 pos.val (v.nv (forestRootSite pos)) accNodes [] =
      signHtLoop skSeed D_LAYERS pos.val (v.nv (forestRootSite pos)) accNodes [] :=
    congrArg (fun d => signHtLoop skSeed d pos.val (v.nv (forestRootSite pos)) accNodes []) (rfl : (4 : Nat) = D_LAYERS)
  rwa [h4Eq] at h4

private theorem eval_signIdeal_isSome_of_honest {h : Hash} {sk : SecretKey} {v : CircuitVals}
    (hag : AgreesOnCircuit h (skSeedOf sk) v) (msg : Message)
    (ctrFts : Nat) (gd : GoodDigest)
    (hFts : evalWithAnswerFn h
      (searchLoop (fun c => wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg)
        decodeHMsg M_FTS 0) = some (ctrFts, gd))
    (hWots : ∀ l : Fin D_LAYERS,
      let w := wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩
      (evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
        (decodeWots l.val) (htMaxCtr l.val) 0)).isSome) :
    (evalWithAnswerFn h (signIdeal (sk, msg))).isSome := by
  unfold signIdeal; dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, hFts]
  dsimp only
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  rw [evalWithAnswerFn_bind, eval_bgsSignFtsM_honest hag gd]
  dsimp only
  rw [evalWithAnswerFn_bind]
  obtain ⟨⟨allNodes, ctrsHt⟩, hhtSome⟩ :=
    Option.isSome_iff_exists.mp (eval_signHtLoop_isSome_of_honest hag pos (canonicalBgsFtsNodes v gd) hWots)
  rw [hhtSome]; dsimp only
  rw [evalWithAnswerFn_pure]; rfl
theorem eval_signIdeal_addressedTable (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message) :
    evalWithAnswerFn (addressedTable base ω) (WidthProjected.sign (ω.sk, msg)) = signPlanted ω msg := by
  rw [WidthProjected.sign,WidthAction.eval_run]
  have hag := addressed_agrees base ω
  have hr : (WidthProjected.hash (addressedTable base ω) (wirePrfMsg (skPrfOf ω.sk) msg)).extractLsb' 0 128 = ω.rLo msg := by
    rw [WidthProjected.hash_prfmsg,addressedTable_wirePrfMsg, extractLo_combinePrfAns]
  have hfts : evalWithAnswerFn (WidthProjected.hash (addressedTable base ω))
      (searchLoop (fun c => wireHMsg c (ω.rLo msg) msg) decodeHMsg M_FTS 0) =
      firstSome decodeHMsg M_FTS (ω.ftsRaw msg) := by
    rw [WidthProjected.eval_search_mdig]
    have hev := eval_searchLoop_eq_firstSome (addressedTable base ω)
      (fun c => wireHMsg c (ω.rLo msg) msg) decodeHMsg M_FTS 0 (ω.ftsRaw msg)
      (fun c hc => by
        rw [Nat.zero_add]
        exact addressedTable_wireHMsg (by decide) base ω msg c hc)
    rw [hev]
    generalize firstSome decodeHMsg M_FTS (ω.ftsRaw msg) = o
    cases o with
    | none => rfl
    | some p => simp only [Option.map_eq_map, Option.map_some, Nat.zero_add]
  have hwAll : ∀ (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS),
      let w := wotsLeafOfPos l pos
      evalWithAnswerFn (WidthProjected.hash (addressedTable base ω))
        (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (ω.v.nv (honestMsgSite w)))
          (decodeWots l.val) (htMaxCtr l.val) 0) =
        firstSome (WidthBook.decode l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (ω.wotsRaw w)) := by
    intro pos l; dsimp only
    rw [WidthProjected.eval_search_wots]
    let k := htSearchCap M_WOTS l.val
    have hkEq : htMaxCtr l.val = k := (htSearchCap_M_WOTS l.val l.isLt).symm
    have hev := eval_searchLoop_eq_firstSome (addressedTable base ω)
      (fun c => wireHWots l.val (wotsLeafOfPos l pos).tree.val (wotsLeafOfPos l pos).leaf.val c
        (ω.v.nv (honestMsgSite (wotsLeafOfPos l pos))))
      (WidthBook.decode l.val) k 0 (vecPrefix k (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l pos)))
      (fun c hc => by
        rw [Nat.zero_add]
        exact addressedTable_wireHWots M_WOTS_le_pow24 base ω (wotsLeafOfPos l pos) c hc)
    rw [hkEq, hev]
    cases firstSome (WidthBook.decode l.val) k (vecPrefix k (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) <;> simp
  change evalWithAnswerFn (WidthProjected.hash (addressedTable base ω)) (signIdeal (ω.sk,msg)) = signPlanted ω msg
  generalize hh : WidthProjected.hash (addressedTable base ω) = h at hag hr hfts hwAll ⊢
  cases hsg : evalWithAnswerFn h (signIdeal (ω.sk, msg)) with
  | some sig =>
    obtain ⟨ctrFts, gd, ctrs, cws, hF, hS, hEqSig⟩ := eval_signIdeal_honest hag hsg
    rw [hr] at hF hEqSig
    simp only [WidthProjected.honest_message] at hS
    have hF' : firstSome decodeHMsg M_FTS (ω.ftsRaw msg) = some (ctrFts, gd) := hfts.symm.trans hF
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    have hS' : ∀ l : Fin D_LAYERS,
        firstSome (WidthBook.decode l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) =
          some (ctrs l, cws l) :=
      fun l => (hwAll pos l).symm.trans (hS l)
    unfold signPlanted
    rw [hF']; dsimp only
    rw [hS' ⟨0, by decide⟩, hS' ⟨1, by decide⟩, hS' ⟨2, by decide⟩, hS' ⟨3, by decide⟩]
    dsimp only
    have hctrsEq : ![ctrs ⟨0, by decide⟩, ctrs ⟨1, by decide⟩, ctrs ⟨2, by decide⟩, ctrs ⟨3, by decide⟩] = ctrs := by
      funext l; fin_cases l <;> rfl
    have hcwsEq : ![cws ⟨0, by decide⟩, cws ⟨1, by decide⟩, cws ⟨2, by decide⟩, cws ⟨3, by decide⟩] = cws := by
      funext l; fin_cases l <;> rfl
    rw [hctrsEq, hcwsEq, hEqSig]
  | none =>
    unfold signPlanted
    by_contra hne
    generalize hf0 : firstSome decodeHMsg M_FTS (ω.ftsRaw msg) = oFts at hne
    rcases oFts with _ | ⟨ctrFts, gd⟩
    · exact hne rfl
    · dsimp only at hne
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      generalize hw0 : firstSome (WidthBook.decode 0) (htSearchCap M_WOTS 0)
        (vecPrefix (htSearchCap M_WOTS 0) (htSearchCap_le M_WOTS 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos))) = o0 at hne
      generalize hw1 : firstSome (WidthBook.decode 1) (htSearchCap M_WOTS 1)
        (vecPrefix (htSearchCap M_WOTS 1) (htSearchCap_le M_WOTS 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos))) = o1 at hne
      generalize hw2 : firstSome (WidthBook.decode 2) (htSearchCap M_WOTS 2)
        (vecPrefix (htSearchCap M_WOTS 2) (htSearchCap_le M_WOTS 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos))) = o2 at hne
      generalize hw3 : firstSome (WidthBook.decode 3) (htSearchCap M_WOTS 3)
        (vecPrefix (htSearchCap M_WOTS 3) (htSearchCap_le M_WOTS 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos))) = o3 at hne
      rcases o0 with _ | ⟨c0, cw0⟩; · exact hne rfl
      rcases o1 with _ | ⟨c1, cw1⟩; · exact hne rfl
      rcases o2 with _ | ⟨c2, cw2⟩; · exact hne rfl
      rcases o3 with _ | ⟨c3, cw3⟩; · exact hne rfl
      have hFtsSome : evalWithAnswerFn h
          (searchLoop (fun c => wireHMsg c ((h (wirePrfMsg (skPrfOf ω.sk) msg)).extractLsb' 0 128) msg)
            decodeHMsg M_FTS 0) = some (ctrFts, gd) := by
        rw [hr, hfts, hf0]
      have hall : ∀ l : Fin D_LAYERS,
          let w := wotsLeafOfPos l pos
          (evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c
            (ω.v.nv (honestMsgSite w))) (decodeWots l.val) (htMaxCtr l.val) 0)).isSome := by
        intro l; dsimp only; rw [hwAll pos l]
        fin_cases l
        · change (firstSome (WidthBook.decode 0) (htSearchCap M_WOTS 0) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos)))).isSome = true; rw [hw0]; rfl
        · change (firstSome (WidthBook.decode 1) (htSearchCap M_WOTS 1) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos)))).isSome = true; rw [hw1]; rfl
        · change (firstSome (WidthBook.decode 2) (htSearchCap M_WOTS 2) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos)))).isSome = true; rw [hw2]; rfl
        · change (firstSome (WidthBook.decode 3) (htSearchCap M_WOTS 3) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos)))).isSome = true; rw [hw3]; rfl
      simp only [← WidthProjected.honest_message ω.v] at hall
      have hSome := eval_signIdeal_isSome_of_honest hag msg ctrFts gd hFtsSome hall
      rw [hsg] at hSome; cases hSome

end ShrincsGolfCandidate.Bgs4.WidthFull
