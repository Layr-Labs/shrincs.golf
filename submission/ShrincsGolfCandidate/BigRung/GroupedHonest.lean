import ShrincsGolfCandidate.BigRung.SmallLayerCounters
import ShrincsGolfCandidate.BigRung.GroupedSpec
import ShrincsGolfCandidate.BigRung.GroupedReplay

namespace ShrincsGolfCandidate.BigRung.GroupedSpec
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Skeleton (SearchSucceeds searchInput cutoff pathKey digestIndex randomizer)

/-- When all original searches succeed, the grouped verifier identifies the same
counter on each path. The construction of the original well-formed signature
below specializes the A39 correctness proof. -/
theorem correct_given_searches (hash : Hash) (sk : SecretKey)
    (good : ∀ s, SmallCompleteness.Succeeds hash sk s) (msg : Message) :
    ∃ (pk : PublicKey) (s : GroupedWire.Short),
      evalWithAnswerFn hash (programs .keygen sk)=some pk ∧
      evalWithAnswerFn hash (programs .sign (sk,msg))=some s ∧
      evalWithAnswerFn hash (programs .verify (msg,pk,s))=some () := by
  classical
  have hs (s) := SmallCompleteness.original (good s)
  have hinp : digestInput (T128 (hash (randQuery sk msg))) msg = searchInput hash sk (.inl msg) := rfl
  obtain ⟨_, hN, accepted⟩ := search_skeleton hash sk (.inl msg) frozen.parseDigest frozen_parseDigest_isSome
  rcases search_cases hash (searchInput hash sk (.inl msg)) frozen.parseDigest (searchInput_blocks hash sk _)
    (cutoff (.inl msg)) 0 with ⟨h1, _, _⟩ | ⟨c, hc, f, h1, h2, _, _⟩
  · exact absurd (hN.mp h1) (not_not.mpr (hs _))
  rw [Nat.zero_add] at h1 h2
  have fcap := SmallCompleteness.counter_lt (good (.inl msg)) (accepted c f h1).1
  obtain ⟨hidx, hcsl, hrl, hcs⟩ := parseDigest_facts frozen _ f h2
  have hidx' := frozen_parseDigest_idx _ f h2
  have hwgetD : ∀ t < frozen.kt, (f.ranks.map frozen.unrankCodeword).getD t [] =
      frozen.unrankCodeword (f.ranks.getD t 0) := by
    intro t ht
    rw [← hrl] at ht
    simp [List.getD_eq_getElem?_getD, ht]
  have hwok : ∀ t, WordOk frozen.child ((f.ranks.map frozen.unrankCodeword).getD t []) := by
    intro t
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases f.ranks[t]? with _ | r
    · exact wordOk_nil _
    · exact unrankCodeword_ok _ _
  have hwlen : ∀ t < frozen.kt, ((f.ranks.map frozen.unrankCodeword).getD t []).length = frozen.child.k := by
    intro t ht; rw [hwgetD t ht, unrankCodeword_length]
  have hM0 : (eval hash (forest frozen sk f.idx f.cs (some (f.ranks.map frozen.unrankCodeword)))).1 =
      pathMessage hash frozen sk f.idx 0 := by
    rw [forest_fst _ _ _ _ _ _ hwok, pathMessage, layerMessage_zero, Gen.off_zero, pow_zero, Nat.div_one]
  have hlay : ∀ k < frozen.d, eval hash (search (layerInput (0 + k) (f.idx / 2 ^ frozen.off (0 + k))
      (pathMessage hash frozen sk f.idx (0 + k))) (decodeDigits (frozen.layer (0 + k))) 0
        (2 ^ (frozen.layer (0 + k)).ctrBits)) ≠ none := by
    intro k hk
    rw [Nat.zero_add, pathMessage, hidx', layerSearch_frozen hash sk _ k hk]
    exact fun h => (search_skeleton hash sk (.inr (pathKey (digestIndex _) ⟨k, hk⟩))
      (decodeDigits (frozen.layer k)) (frozen_decode_isSome ⟨k, hk⟩)).2.1.mp h (hs _)
  obtain ⟨ls, hls, hlslen, hlsb, hver⟩ := layers_correct hash frozen sk f.idx
    (fun j a x hj h => frozen_digitsOk j a x hj h) frozen.d 0 (by simp) hlay
  have caps := SmallCompleteness.layer_limits hash sk (hash (searchInput hash sk (.inl msg) c)) good
    frozen.d 0 (by simp) ls (by rw [←hidx']; exact hls)
  rw [hM0.symm] at hls
  set fo := eval hash (forest frozen sk f.idx f.cs (some (f.ranks.map frozen.unrankCodeword))) with hfo
  set parts : SigParts := ⟨T128 (hash (randQuery sk msg)), c, ls.map Prod.fst, fo.2, ls.map Prod.snd⟩
    with hparts
  have hsign : eval hash (sign frozen sk msg) = some (encodeSig frozen parts) := by
    simp only [sign, eval_bind, eval_ask]
    rw [hinp, show 2 ^ frozen.dctrBits = cutoff (.inl msg) from rfl, h1]
    simp only [eval_bind]
    rw [← hfo, Nat.zero_add] at *
    rw [hls]
    rfl
  simp only [Nat.zero_add] at hlsb hver hlay
  have hd4 : frozen.d = 4 := rfl
  have hfo2 : ∀ t < frozen.kt, fo.2.getD t ([], []) = (eval hash (forestTree frozen sk f.idx t (f.cs.getD t 0)
      (some ((f.ranks.map frozen.unrankCodeword).getD t [])))).2 := by
    intro t ht
    rw [hfo]
    simp only [forest, eval_bind, eval_pure, eval_mapM, List.map_map, Function.comp_def, Option.map_some]
    rw [getD_map_range _ _ _ _ ht]
  have hwf : SigWellFormed frozen parts := by
    refine ⟨hc, by simp [hparts, hlslen], ?_, ?_, ?_, by simp [hparts, hlslen], ?_⟩
    · intro i hi
      simp only [hparts]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      have := (hlsb i hi).1
      rw [List.getD_eq_getElem?_getD] at this
      rcases h : ls[i]? with _ | e
      · simp
      · rw [h] at this; simpa using this
    · simp [hparts, hfo, forest]
    · intro t ht
      simp only [hparts]
      rw [hfo2 t ht]
      constructor
      · unfold forestTree
        rw [tree_record _ _ _ _ _ (hcs t ht), if_pos rfl, hwgetD t ht]
        exact frozen_childSigLength hash sk f.idx _ _
      · simp [forestTree, tree]
    · intro i hi
      simp only [hparts]
      have := hlsb i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      simp only [List.getD_eq_getElem?_getD] at this
      rcases h : ls[i]? with _ | e
      · rw [← hlslen] at hi; simp [List.getElem?_eq_getElem hi] at h
      · rw [h] at this; simpa using this.2

  have decoded := roundTrip frozen (by decide) parts hwf
  let raw := encodeSig frozen parts
  let short := GroupedWire.pack raw
  have part_c (k : Nat) : parts.ctrs.getD k 0 = (ls.getD k default).1 :=
    List.getD_map ls default Prod.fst
  have part_l (k : Nat) : parts.lparts.getD k ([],[]) = (ls.getD k default).2 :=
    List.getD_map ls default Prod.snd
  have layer_cap (i : Fin 4) :
      parts.ctrs.getD i.val 0 < SmallCuts.capacity i.succ := by
    rw [part_c]
    have e : (⟨0+i.val+1,by omega⟩ : Fin 5) = i.succ := Fin.ext (by simp)
    rw [← e]
    exact caps i.val i.isLt
  have fits : GroupedWire.Fits raw := GroupedWire.fits_of_parts raw parts decoded fcap
    (layer_cap 0) (layer_cap 1) (layer_cap 2) (layer_cap 3)
  obtain ⟨p0,pd,pr,pf,pl,pdc,pcs⟩ := GroupedWire.decode_base_of_decode raw parts decoded fits
  have ds : eval hash (search (digestInput p0.R msg) frozen.parseDigest (base p0.dctr) 106)=some (c,f) := by
    rw [pr]
    have bg : base p0.dctr=base c := by unfold base; rw [pdc]
    rw [bg]
    apply hit_group hash _ _ (fun _ => rfl)
    exact h1
  have fr : eval hash (forestRoot f p0)=fo.1 := by
    apply forestRoot_honest hash sk _ f h2 p0
    exact pf
  obtain ⟨top,lsok⟩ := layers_replay hash sk f.idx frozen.d 0 fo.1 ls (by simp) hls p0 (by
    intro k hk
    simp only [Nat.zero_add]
    constructor
    · unfold base
      rw [pcs ⟨k,hk⟩,part_c]
    · rw [pl,part_l])
  have layer_value := (layers_sound hash f.idx p0 frozen.d 0 fo.1 _ top lsok).2.2 parts pl.symm
    (fun k _ => by simp only [Nat.zero_add]; rfl)
  have parent_value := hver parts (fun k _ => ⟨part_c k,part_l k⟩)
  rw [←hM0] at parent_value
  have endvalue : top=pathMessage hash frozen sk f.idx frozen.d := Option.some.inj
    (layer_value.symm.trans parent_value)
  have pub : top=eval hash (keygen frozen sk) := by
    rw [endvalue,pathMessage,show frozen.d=3+1 from rfl,layerMessage_succ,← show frozen.d=3+1 from rfl,
      frozen_off_top,Nat.div_eq_of_lt (by rw [←frozen_Htot]; exact hidx)]
    simp [keygen]
    rfl
  have all : eval hash (scan msg p0)=some (c,ls.map Prod.fst,top) := by
    simp only [scan,eval_bind,ds,fr,lsok,eval_pure]
  have recover : GroupedWire.expandWith short c (ls.map Prod.fst)=raw :=
    GroupedWire.expandWith_pack_encode parts hwf fits
  change decodeSig frozen (GroupedWire.expand0 short)=some p0 at pd
  have ep : eval hash (expand msg top short)=some raw := by
    simp only [expand,pd,eval_bind,all,eval_pure,ite_true,recover]
    rfl
  refine ⟨top,short,?_,?_,?_⟩
  · change eval hash (keygen frozen sk >>= fun pk => pure (some pk))=some top
    rw [eval_bind,eval_pure,pub]
  · change eval hash ((fun y => y.bind (fun w => some (GroupedWire.pack w))) <$> sign frozen sk msg)=some short
    rw [eval_map,hsign]; rfl
  · change eval hash ((fun y => y.map (fun _ => ())) <$> expand msg top short)=some ()
    rw [eval_map,ep]; rfl

end ShrincsGolfCandidate.BigRung.GroupedSpec
