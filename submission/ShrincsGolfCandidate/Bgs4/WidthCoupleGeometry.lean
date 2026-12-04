import ShrincsGolfCandidate.Bgs4.WidthCoupleInv
namespace ShrincsGolfCandidate.Bgs4.WidthCouple
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open Security.BgsOccupancy (hMsgCovered coverageDensity sampleGoodDigest)
open WidthBlind WidthFull WidthDetach
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
attribute [local irreducible] treehashM searchLoop bgsUnrank decodeHMsg encodeGoodHMsg extractHMsgFiber footprint tableDraw WidthFull.projectedProgram
theorem disclosed_updateSw4_iff {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (gd : GoodDigest)
    (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits)
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some p → p = (ctrs l, cws l))
    (u : Label) :
    Disclosed (gd :: sd) (updateSw4 sw ⟨gd.pos.toNat, gd.pos.isLt⟩ ctrs cws) u ↔
      Disclosed sd sw u ∨ u ∈ sigDisclosedLabels gd cws := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  have hmem := mem_sigDisclosedLabels_iff (gd := gd) (cws := cws) u
  dsimp only at hmem
  rw [hmem]
  have hswUpd : ∀ w, updateSw4 sw pos ctrs cws w =
      if w = wotsLeafOfPos w.l pos then some (ctrs w.l, cws w.l) else sw w := fun _ => rfl
  have hswIsSome : ∀ w, (updateSw4 sw pos ctrs cws w).isSome = true ↔
      (sw w).isSome = true ∨ w = wotsLeafOfPos w.l pos := by
    intro w; rw [hswUpd]
    by_cases hw : w = wotsLeafOfPos w.l pos
    · rw [if_pos hw]; exact ⟨fun _ => Or.inr hw, fun _ => rfl⟩
    · rw [if_neg hw]; exact ⟨Or.inl, fun h => h.elim id fun hc => absurd hc hw⟩
  have hswSome : ∀ w ctr cw, updateSw4 sw pos ctrs cws w = some (ctr, cw) ↔
      sw w = some (ctr, cw) ∨ (w = wotsLeafOfPos w.l pos ∧ ctr = ctrs w.l ∧ cw = cws w.l) := by
    intro w ctr cw; rw [hswUpd]
    by_cases hw : w = wotsLeafOfPos w.l pos
    · rw [if_pos hw]
      constructor
      · intro h; injection h with hp
        exact Or.inr ⟨hw, (Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
      · rintro (hsw | ⟨_, rfl, rfl⟩)
        · have := hagree w.l (ctr, cw) (hw ▸ hsw)
          rw [← this]
        · rfl
    · rw [if_neg hw]
      exact ⟨Or.inl, fun h => h.elim id fun hc => absurd hc.1 hw⟩
  cases u with
  | inl sd' =>
    cases sd' with
    | bgs p s own lf =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, ho, hl, hr⟩
        · exact Or.inr ⟨Fin.ext hp.symm, ho, hl, hr⟩
        · exact Or.inl ⟨gd', hsd', hp, ho, hl, hr⟩
      · rintro (⟨gd', hsd', hp, ho, hl, hr⟩ | ⟨rfl, ho, hl, hr⟩)
        · exact ⟨gd', Or.inr hsd', hp, ho, hl, hr⟩
        · exact ⟨gd, Or.inl rfl, rfl, ho, hl, hr⟩
    | ht l tr lf ci =>
      dsimp only [Disclosed]
      constructor
      · rintro ⟨ctr, cw, hsw, h63⟩
        rcases (hswSome ⟨l, tr, lf⟩ ctr cw).mp hsw with h1 | ⟨hw, rfl, rfl⟩
        · exact Or.inl ⟨ctr, cw, h1, h63⟩
        · exact Or.inr ⟨hw.symm, h63⟩
      · rintro (⟨ctr, cw, hsw, h63⟩ | ⟨hw, h63⟩)
        · exact ⟨ctr, cw, (hswSome ⟨l, tr, lf⟩ ctr cw).mpr (Or.inl hsw), h63⟩
        · exact ⟨ctrs l, cws l, (hswSome ⟨l, tr, lf⟩ (ctrs l) (cws l)).mpr (Or.inr ⟨hw.symm, rfl, rfl⟩), h63⟩
  | inr s =>
    cases s with
    | bgsLeafChain p s own lf step =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, ho, hl, hr⟩
        · exact Or.inr ⟨Fin.ext hp.symm, ho, hl, hr⟩
        · exact Or.inl ⟨gd', hsd', hp, ho, hl, hr⟩
      · rintro (⟨gd', hsd', hp, ho, hl, hr⟩ | ⟨rfl, ho, hl, hr⟩)
        · exact ⟨gd', Or.inr hsd', hp, ho, hl, hr⟩
        · exact ⟨gd, Or.inl rfl, rfl, ho, hl, hr⟩
    | bgsLeaf p s own lf =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, ho, hl⟩
        · exact Or.inr ⟨Fin.ext hp.symm, ho, hl⟩
        · exact Or.inl ⟨gd', hsd', hp, ho, hl⟩
      · rintro (⟨gd', hsd', hp, ho, hl⟩ | ⟨rfl, ho, hl⟩)
        · exact ⟨gd', Or.inr hsd', hp, ho, hl⟩
        · exact ⟨gd, Or.inl rfl, rfl, ho, hl⟩
    | bgsEdgeChain p s own d nodeIdx step =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, ho, hc⟩
        · exact Or.inr ⟨Fin.ext hp.symm, ho, hc⟩
        · exact Or.inl ⟨gd', hsd', hp, ho, hc⟩
      · rintro (⟨gd', hsd', hp, ho, hc⟩ | ⟨rfl, ho, hc⟩)
        · exact ⟨gd', Or.inr hsd', hp, ho, hc⟩
        · exact ⟨gd, Or.inl rfl, rfl, ho, hc⟩
    | bgsNode p s own d nodeIdx =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, hc⟩
        · exact Or.inr ⟨Fin.ext hp.symm, hc⟩
        · exact Or.inl ⟨gd', hsd', hp, hc⟩
      · rintro (⟨gd', hsd', hp, hc⟩ | ⟨rfl, hc⟩)
        · exact ⟨gd', Or.inr hsd', hp, hc⟩
        · exact ⟨gd, Or.inl rfl, rfl, hc⟩
    | bgsMerkle p h idx =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, hc⟩
        · exact Or.inr ⟨Fin.ext hp.symm, hc⟩
        · exact Or.inl ⟨gd', hsd', hp, hc⟩
      · rintro (⟨gd', hsd', hp, hc⟩ | ⟨rfl, hc⟩)
        · exact ⟨gd', Or.inr hsd', hp, hc⟩
        · exact ⟨gd, Or.inl rfl, rfl, hc⟩
    | htF l tr lf ci step =>
      dsimp only [Disclosed]
      constructor
      · rintro ⟨ctr, cw, hsw, hle⟩
        rcases (hswSome ⟨l, tr, lf⟩ ctr cw).mp hsw with h1 | ⟨hw, rfl, rfl⟩
        · exact Or.inl ⟨ctr, cw, h1, hle⟩
        · exact Or.inr ⟨hw.symm, hle⟩
      · rintro (⟨ctr, cw, hsw, hle⟩ | ⟨hw, hle⟩)
        · exact ⟨ctr, cw, (hswSome ⟨l, tr, lf⟩ ctr cw).mpr (Or.inl hsw), hle⟩
        · exact ⟨ctrs l, cws l, (hswSome ⟨l, tr, lf⟩ (ctrs l) (cws l)).mpr (Or.inr ⟨hw.symm, rfl, rfl⟩), hle⟩
    | htLeaf l tr lf =>
      dsimp only [Disclosed]
      constructor
      · rintro ⟨lf', hsw, hc⟩
        rcases (hswIsSome ⟨l, tr, lf'⟩).mp hsw with h1 | hw
        · exact Or.inl ⟨lf', h1, hc⟩
        · have htr : (wotsLeafOfPos l pos).tree = tr := by
            have := congrArg (fun x : WotsLeaf => x.tree.val) hw; exact Fin.ext this.symm
          have hlf : (wotsLeafOfPos l pos).leaf.val = lf'.val :=
            (congrArg (fun x : WotsLeaf => x.leaf.val) hw).symm
          exact Or.inr ⟨htr, hlf ▸ hc⟩
      · rintro (⟨lf', hsw, hc⟩ | ⟨htr, hc⟩)
        · exact ⟨lf', (hswIsSome ⟨l, tr, lf'⟩).mpr (Or.inl hsw), hc⟩
        · refine ⟨(wotsLeafOfPos l pos).leaf, (hswIsSome _).mpr (Or.inr ?_), hc⟩
          unfold wotsLeafOfPos at htr ⊢
          congr 1; exact htr.symm
    | htH l tr h idx =>
      dsimp only [Disclosed]
      constructor
      · rintro (htop | ⟨lf', hsw, hc⟩)
        · exact Or.inl (Or.inl htop)
        · rcases (hswIsSome ⟨l, tr, lf'⟩).mp hsw with h1 | hw
          · exact Or.inl (Or.inr ⟨lf', h1, hc⟩)
          · have htr : (wotsLeafOfPos l pos).tree = tr := by
              have := congrArg (fun x : WotsLeaf => x.tree.val) hw; exact Fin.ext this.symm
            have hlf : (wotsLeafOfPos l pos).leaf.val = lf'.val :=
              (congrArg (fun x : WotsLeaf => x.leaf.val) hw).symm
            exact Or.inr ⟨htr, hlf ▸ hc⟩
      · rintro ((htop | ⟨lf', hsw, hc⟩) | ⟨htr, hc⟩)
        · exact Or.inl htop
        · exact Or.inr ⟨lf', (hswIsSome ⟨l, tr, lf'⟩).mpr (Or.inl hsw), hc⟩
        · refine Or.inr ⟨(wotsLeafOfPos l pos).leaf, (hswIsSome _).mpr (Or.inr ?_), hc⟩
          unfold wotsLeafOfPos at htr ⊢
          congr 1; exact htr.symm
theorem canonicalSigNodes_congr {v1 v2 : CircuitVals} {gd : GoodDigest}
    {cws : Fin D_LAYERS → WotsDigits}
    (hag : ∀ u ∈ sigDisclosedLabels gd cws, labelNode v1 u = labelNode v2 u) :
    canonicalSigNodes v1 gd cws = canonicalSigNodes v2 gd cws := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  have hnv : ∀ s, .inr s ∈ sigDisclosedLabels gd cws → v1.nv s = v2.nv s :=
    fun s hs => hag (.inr s) hs
  funext k
  unfold canonicalSigNodes canonicalSigNodesList
  dsimp only
  congr 1; congr 1
  · unfold canonicalBgsFtsNodes
    congr 1
    · apply List.flatMap_congr; intro k _
      let s : Fin BGS_R := ⟨BGS_R - 1 - k.val, by have := k.isLt; unfold BGS_R at *; omega⟩
      change canonicalBgsLayerNodes v1 gd s = canonicalBgsLayerNodes v2 gd s
      rw [show canonicalBgsLayerNodes v1 gd s =
            bgsSavedNodes v1 ⟨gd.pos.toNat, gd.pos.isLt⟩ s (openOwner gd s) (gd.leaves s) (bgsUnrank (gd.ranks s)) from rfl,
          show canonicalBgsLayerNodes v2 gd s =
            bgsSavedNodes v2 ⟨gd.pos.toNat, gd.pos.isLt⟩ s (openOwner gd s) (gd.leaves s) (bgsUnrank (gd.ranks s)) from rfl]
      unfold bgsSavedNodes bgsSavedEdges
      congr 1
      · apply List.map_congr_left; intro d _
        apply hag; rw [mem_sigDisclosedLabels_iff]
        dsimp only
        have hdlt : d.val < 7 := lt_trans d.isLt (by decide)
        by_cases hst : bgsCap d.val - (bgsUnrank (gd.ranks s) ⟨d.val, hdlt⟩).val = 0
        · rw [bgsEdgeLabel_congr_st hst _ (Nat.zero_le _)]
          simp only [bgsEdgeLabel]
          by_cases h5 : d.val = 5
          · rw [dif_pos h5]
            refine ⟨rfl, rfl, Or.inr ⟨by simp [h5, BGS_L], ?_⟩⟩
            have hcw5 : (bgsUnrank (gd.ranks s) ⟨5, by decide⟩).val = bgsCap 5 := by
              have hd5 : d = ⟨5, by decide⟩ := Fin.ext h5
              subst hd5
              have h5' : (bgsUnrank (gd.ranks s) ⟨5, by decide⟩).val ≤ bgsCap 5 :=
                Codebook.bgsUnrank_cap (gd.ranks s) ⟨5, by decide⟩
              exact Nat.le_antisymm h5' (Nat.le_of_sub_eq_zero hst)
            exact hcw5
          · rw [dif_neg h5]
            refine ⟨rfl, ?_⟩
            have hne0 : (⟨d.val + 1, by have := d.isLt; unfold BGS_L at *; omega⟩ : Fin BGS_L).val ≠ 0 := by
              dsimp only; omega
            rw [if_neg hne0]
            refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
            · simp [BGS_L]
            · have : (bgsUnrank (gd.ranks s) ⟨d.val, hdlt⟩).val ≤ bgsCap d.val := Codebook.bgsUnrank_cap (gd.ranks s) ⟨d.val, hdlt⟩
              have heqf : (⟨d.val + 1 - 1, by have := d.isLt; unfold BGS_L at *; omega⟩ : Fin 7) = ⟨d.val, hdlt⟩ := rfl
              rw [heqf]; exact Nat.le_antisymm this (Nat.le_of_sub_eq_zero hst)
        · obtain ⟨st', hstV⟩ := Nat.exists_eq_succ_of_ne_zero hst
          have hkLe : st' + 1 ≤ bgsCap d.val := by
            have := Nat.sub_le (bgsCap d.val) (bgsUnrank (gd.ranks s) ⟨d.val, hdlt⟩).val; omega
          rw [bgsEdgeLabel_congr_st hstV _ hkLe]
          simp only [bgsEdgeLabel]
          refine ⟨rfl, by simp, Or.inr ⟨by simp [BGS_L], Nat.le_of_eq hstV⟩⟩
      · congr 1
        apply hag; rw [mem_sigDisclosedLabels_iff]
        dsimp only
        have hcap6 : (bgsUnrank (gd.ranks s) ⟨6, by decide⟩).val ≤ bgsCap BGS_L :=
          Codebook.bgsUnrank_cap (gd.ranks s) ⟨6, by decide⟩
        by_cases hst : bgsCap BGS_L - (bgsUnrank (gd.ranks s) ⟨6, by decide⟩).val = 0
        · rw [bgsLeafLabel_congr_st hst _ (Nat.zero_le _)]
          simp only [bgsLeafLabel]
          exact ⟨rfl, by simp, by simp, Nat.le_antisymm hcap6 (Nat.le_of_sub_eq_zero hst)⟩
        · obtain ⟨st', hstV⟩ := Nat.exists_eq_succ_of_ne_zero hst
          have hkLe : st' + 1 ≤ bgsCap BGS_L := by
            have := Nat.sub_le (bgsCap BGS_L) (bgsUnrank (gd.ranks s) ⟨6, by decide⟩).val; omega
          rw [bgsLeafLabel_congr_st hstV _ hkLe]
          simp only [bgsLeafLabel]
          exact ⟨rfl, by simp, by simp, Nat.le_of_eq hstV⟩
    · unfold bgsMerkleAuthPath
      apply List.map_congr_left; intro h _
      rcases h with ⟨hv, hlt⟩
      cases hv with
      | zero =>
        apply hnv; rw [mem_sigDisclosedLabels_iff]
        dsimp only [bgsMerkleSite, bgsOwnerRootSite]
        exact ⟨rfl, ⟨Or.inr ⟨rfl, by simp⟩, rfl⟩⟩
      | succ k' =>
        apply hnv; rw [mem_sigDisclosedLabels_iff]
        dsimp only [bgsMerkleSite]
        exact ⟨rfl, Or.inr ⟨hlt, rfl⟩⟩
  · apply List.flatMap_congr; intro l _
    unfold canonicalHtLayerNodes
    congr 1
    · unfold htSavedChains
      apply List.map_congr_left; intro ci _
      apply hag
      have hcl : ∀ (s : Nat) (hs : s ≤ htW l.val - 1),
          htW l.val - 1 - (cws l ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)⟩).val ≤ s →
          htChainLabel l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf ci s hs ∈ sigDisclosedLabels gd cws := by
        intro s hs hle
        cases s with
        | zero => rw [mem_sigDisclosedLabels_iff]; exact ⟨rfl, by omega⟩
        | succ k => rw [mem_sigDisclosedLabels_iff]; exact ⟨rfl, by dsimp only; omega⟩
      exact hcl _ (Nat.sub_le _ _) le_rfl
    · unfold htAuthPath
      apply List.map_congr_left; intro lvl _
      apply hnv; rw [mem_sigDisclosedLabels_iff]
      rcases lvl with ⟨lv, hlv⟩
      cases lv with
      | zero => simp [htTreeLabel]

      | succ h => simp [htTreeLabel, show h + 1 < htHeight l.val by omega]
end ShrincsGolfCandidate.Bgs4.WidthCouple
