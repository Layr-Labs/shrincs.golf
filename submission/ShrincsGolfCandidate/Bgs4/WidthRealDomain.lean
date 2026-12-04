import ShrincsGolfCandidate.Bgs4.WidthReal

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
attribute [local irreducible] treehashM searchLoop bgsUnrank decodeHMsg encodeGoodHMsg extractHMsgFiber
attribute [local irreducible] footprint tableDraw extend projectedProgram WidthProjected.sign WidthProjected.keygen WidthProjected.verify

theorem finite_seed : Finite Seed := by
  let enc : Seed → Fin 2 × Fin BGS_R × Fin (2 ^ H_TOTAL) × Fin 1024 × Fin BGS_T := fun s =>
    match s with
    | .bgs pos layer owner leaf =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        (0, layer, pos, ⟨owner.val, hown⟩, leaf)
    | .ht l tr lf ci =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
        have hci : ci.val < BGS_T := lt_trans (lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)) (by decide)
        (1, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, ⟨ci.val, hci⟩)
  refine Finite.of_injective enc ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  · rcases h with ⟨_, rfl, rfl, hown, rfl⟩
    congr 1; exact Fin.ext (Fin.mk.inj hown)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rcases h with ⟨_, hl, htr, hlf, hci⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    congr 1
    · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hci)

theorem finite_site : Finite Site := by
  let enc : Site → Fin 8 × Fin BGS_R × Fin (2 ^ H_TOTAL) × Fin 1024 × Fin 1024 × Fin 64 × Fin 80 := fun s =>
    match s with
    | .bgsLeafChain pos layer owner leaf step =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hlf : leaf.val < 1024 := lt_trans leaf.isLt (by decide)
        have hst : step.val < 80 := lt_trans step.isLt (by decide)
        (0, layer, pos, ⟨owner.val, hown⟩, ⟨leaf.val, hlf⟩, 0, ⟨step.val, hst⟩)
    | .bgsLeaf pos layer owner leaf =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hlf : leaf.val < 1024 := lt_trans leaf.isLt (by decide)
        (1, layer, pos, ⟨owner.val, hown⟩, ⟨leaf.val, hlf⟩, 0, 0)
    | .bgsEdgeChain pos layer owner depth nodeIdx step =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hni : nodeIdx.val < 1024 :=
          lt_of_lt_of_le nodeIdx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show depth.val + 1 ≤ 10 by have := depth.isLt; unfold BGS_L at *; omega)) (by decide))
        have hd : depth.val < 64 := lt_trans depth.isLt (by decide)
        have hst : step.val < 80 := lt_trans (lt_of_lt_of_le step.isLt (Codebook.bgsCap_le_five depth.val)) (by decide)
        (2, layer, pos, ⟨owner.val, hown⟩, ⟨nodeIdx.val, hni⟩, ⟨depth.val, hd⟩, ⟨step.val, hst⟩)
    | .bgsNode pos layer owner depth nodeIdx =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hni : nodeIdx.val < 1024 :=
          lt_of_lt_of_le nodeIdx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show depth.val ≤ 10 by have := depth.isLt; unfold BGS_L at *; omega)) (by decide))
        have hd : depth.val < 64 := lt_trans depth.isLt (by decide)
        (3, layer, pos, ⟨owner.val, hown⟩, ⟨nodeIdx.val, hni⟩, ⟨depth.val, hd⟩, 0)
    | .bgsMerkle pos h idx =>
        have hh : h.val < BGS_R := lt_trans h.isLt (by decide)
        have hidx : idx.val < 1024 :=
          lt_of_lt_of_le idx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show BGS_U - 1 - h.val ≤ 10 by unfold BGS_U at *; omega)) (by decide))
        (4, ⟨h.val, hh⟩, pos, ⟨idx.val, hidx⟩, 0, 0, 0)
    | .htF l tr lf ci step =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
        have hci : ci.val < 1024 := lt_trans (lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)) (by decide)
        have hst : step.val < 80 := lt_of_lt_of_le step.isLt (le_trans (htW_sub_one_le_79 l.val) (by decide))
        (5, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, ⟨ci.val, hci⟩, 0, ⟨step.val, hst⟩)
    | .htLeaf l tr lf =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
        (6, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, 0, 0, 0)
    | .htH l tr h idx =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
        have hidx : idx.val < 1024 :=
          lt_of_lt_of_le idx.isLt (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show htHeight l.val - 1 - h.val ≤ 10 by have := htHeight_le_ten l.val; omega))
        have hh : h.val < 64 := lt_trans h.isLt (lt_of_le_of_lt (htHeight_le_ten l.val) (by decide))
        (7, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨idx.val, hidx⟩, 0, ⟨h.val, hh⟩, 0)
  refine Finite.of_injective enc ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  all_goals try exact absurd h.1 (by decide)
  · rcases h with ⟨_, rfl, rfl, hown, hlf, _, hst⟩
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, rfl, rfl, hown, hlf, _, _⟩
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hlf)
  · rcases h with ⟨_, rfl, rfl, hown, hni, hd, hst⟩
    have hdEq : _ = _ := Fin.ext (Fin.mk.inj hd)
    subst hdEq
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hni)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, rfl, rfl, hown, hni, hd, _⟩
    have hdEq : _ = _ := Fin.ext (Fin.mk.inj hd)
    subst hdEq
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hni)
  · rcases h with ⟨_, hh, rfl, hidx, _, _, _⟩
    have hhEq : _ = _ := Fin.ext (Fin.mk.inj hh)
    subst hhEq
    congr 1; exact Fin.ext (Fin.mk.inj hidx)
  · rcases h with ⟨_, hl, htr, hlf, hci, _, hst⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    congr 1; · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hci)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, hl, htr, hlf, _, _, _⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    congr 1; · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
  · rcases h with ⟨_, hl, htr, hidx, _, hh, _⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    have htrEq : _ = _ := Fin.ext (Fin.mk.inj htr)
    have hhEq : _ = _ := Fin.ext (Fin.mk.inj hh)
    subst htrEq; subst hhEq
    congr 1; exact Fin.ext (Fin.mk.inj hidx)

theorem finite_wotsLeaf : Finite WotsLeaf := by
  let enc : WotsLeaf → Fin D_LAYERS × Fin (2 ^ 27) × Fin 1024 := fun w =>
    have htr : w.tree.val < 2 ^ 27 :=
      lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htTreeBits_le_27 w.l.val))
    have hlf : w.leaf.val < 1024 :=
      lt_of_lt_of_le w.leaf.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten w.l.val))
    (w.l, ⟨w.tree.val, htr⟩, ⟨w.leaf.val, hlf⟩)
  refine Finite.of_injective enc ?_
  intro a b h
  rcases a with ⟨la, ta, lfa⟩; rcases b with ⟨lb, tb, lfb⟩
  simp only [enc, Prod.mk.injEq] at h
  rcases h with ⟨rfl, htr, hlf⟩
  congr 1
  · exact Fin.ext (Fin.mk.inj htr)
  · exact Fin.ext (Fin.mk.inj hlf)


/-- All queries reachable by `cut (fun _ => 1) (WidthProjected.verify (msg, pk, sig)) rem` across all `(msg, sig)`. -/
@[local simp] theorem mem_projected_finsetUniv {α : Type} [Finite α] (x : α) : x ∈ finsetUniv α := by simp [finsetUniv]

noncomputable def projectedVerifyFootprint (pk : PublicKey) (rem : Nat) : Finset Query :=
  (finsetUniv Message).biUnion fun msg =>
    (finsetUniv (Bytes S_BYTES)).biUnion fun sig =>
      footprint (liftM (cut (fun _ => 1) (WidthProjected.verify (msg, pk, sig)) rem) : OracleComp World _)

/-- Universal finite query domain covering `gameTrimmed`, `detachedGame`, and every `Seed`,
    `Site`, `WotsLeaf`, and `Message`. -/
noncomputable def projectedDomain (Q : Nat) (adv : Adversary bgs4Sizes) : Finset Query :=
  footprint (gameTrimmed projectedProgram Q adv) ∪
    ((finsetUniv PublicKey).biUnion fun pk => interactFootprint (adv pk) Q ∪ projectedVerifyFootprint pk Q) ∪
    ((@finsetUniv Site finite_site).image fun s => siteQuery s (List.replicate (parents s).length 0)) ∪
    ((@finsetUniv Seed finite_seed).image fun s => seedPrfQuery 0 s) ∪
    ((@finsetUniv WotsLeaf finite_wotsLeaf).image fun w => wireHWots w.l.val w.tree.val w.leaf.val 0 0) ∪
    ((finsetUniv Message).image fun m => wireHMsg 0 0 m)

theorem footprint_gameTrimmed_subset_projectedDomain (Q : Nat) (adv : Adversary bgs4Sizes) :
    footprint (gameTrimmed projectedProgram Q adv) ⊆ projectedDomain Q adv := by
  unfold projectedDomain
  intro q hq
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))

theorem interactFootprint_subset_projectedDomain (Q : Nat) (adv : Adversary bgs4Sizes) (pk : PublicKey) :
    interactFootprint (adv pk) Q ⊆ projectedDomain Q adv := by
  unfold projectedDomain
  intro q hq
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨pk, mem_projected_finsetUniv pk, Or.inl hq⟩))))

theorem projectedVerifyFootprint_subset_projectedDomain (Q : Nat) (adv : Adversary bgs4Sizes) (pk : PublicKey) :
    projectedVerifyFootprint pk Q ⊆ projectedDomain Q adv := by
  unfold projectedDomain
  intro q hq
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨pk, mem_projected_finsetUniv pk, Or.inr hq⟩))))

theorem mem_listSite_projectedDomain (Q : Nat) (adv : Adversary bgs4Sizes) (s : Site) :
    s ∈ listSite (projectedDomain Q adv) := by
  rw [mem_listSite]
  have hqMem : siteQuery s (List.replicate (parents s).length 0) ∈ projectedDomain Q adv := by
    unfold projectedDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, @mem_projected_finsetUniv Site finite_site s, rfl⟩)))
  exact mem_domSite_of_frame hqMem (frame_siteQuery s _ (List.length_replicate))

theorem mem_listSeed_projectedDomain (Q : Nat) (adv : Adversary bgs4Sizes) (sd : Seed) :
    sd ∈ listSeed (projectedDomain Q adv) := by
  rw [mem_listSeed]
  have hqMem : seedPrfQuery 0 sd ∈ projectedDomain Q adv := by
    unfold projectedDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨sd, @mem_projected_finsetUniv Seed finite_seed sd, rfl⟩))
  unfold domSeed
  rw [Finset.mem_union]
  left
  rw [Finset.mem_biUnion]
  refine ⟨seedPrfQuery 0 sd, hqMem, ?_⟩
  rw [List.mem_toFinset]
  cases sd with
  | bgs pos layer owner leaf =>
    have hlf64 : leaf.val < BGS_T := leaf.isLt
    have hprf := prfFrame_wireBgsPrf 0 pos layer owner ⟨leaf.val / 2, by unfold BGS_T at *; omega⟩
    have hqEq : seedPrfQuery 0 (.bgs pos layer owner leaf) =
        wireBgsPrf pos.val 0 layer.val owner.val (leaf.val / 2) 0 := rfl
    rw [hqEq]
    have hm := prfSeedsOfQuery_mem_of_prfFrame hprf
    by_cases hev : leaf.val % 2 = 0
    · have hc : (⟨2 * (leaf.val / 2), by unfold BGS_T at *; omega⟩ : Fin BGS_T) = leaf := Fin.ext (by dsimp only; omega)
      simpa [hc] using hm.1
    · have hc : (⟨2 * (leaf.val / 2) + 1, by unfold BGS_T at *; omega⟩ : Fin BGS_T) = leaf := Fin.ext (by dsimp only; omega)
      have h2 := hm.2 (.bgs pos layer owner ⟨2 * (leaf.val / 2) + 1, by unfold BGS_T at *; omega⟩) rfl
      simpa [hc] using h2
  | ht l tr lf ci =>
    have hp : ci.val / 2 < (htL l.val + 1) / 2 := by have := ci.isLt; omega
    have hprf := prfFrame_wirePrfHt 0 l tr lf ⟨ci.val / 2, hp⟩
    have hqEq : seedPrfQuery 0 (.ht l tr lf ci) = wirePrfHt l.val tr.val lf.val (ci.val / 2) 0 := rfl
    rw [hqEq]
    have hm := prfSeedsOfQuery_mem_of_prfFrame hprf
    by_cases hev : ci.val % 2 = 0
    · have hc : (⟨2 * (ci.val / 2), by have := ci.isLt; omega⟩ : Fin (htL l.val)) = ci := Fin.ext (by dsimp only; omega)
      simpa [hc] using hm.1
    · have h1 : 2 * (ci.val / 2) + 1 < htL l.val := by have := ci.isLt; omega
      have hc : (⟨2 * (ci.val / 2) + 1, h1⟩ : Fin (htL l.val)) = ci := Fin.ext (by dsimp only; omega)
      have h2 := hm.2 (.ht l tr lf ⟨2 * (ci.val / 2) + 1, h1⟩) (by simp [h1])
      simpa [hc] using h2

theorem mem_listWots_projectedDomain (Q : Nat) (adv : Adversary bgs4Sizes) (w : WotsLeaf) :
    w ∈ listWots (projectedDomain Q adv) := by
  rw [mem_listWots]
  have hqMem : wireHWots w.l.val w.tree.val w.leaf.val 0 0 ∈ projectedDomain Q adv := by
    unfold projectedDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨w, @mem_projected_finsetUniv WotsLeaf finite_wotsLeaf w, rfl⟩)
  exact mem_domWots_of_wotsFrame hqMem (wotsFrame_wireHWots w 0 0)

theorem mem_listMsg_projectedDomain (Q : Nat) (adv : Adversary bgs4Sizes) (m : Message) :
    m ∈ listMsg (projectedDomain Q adv) := by
  rw [mem_listMsg]
  have hqMem : wireHMsg 0 0 m ∈ projectedDomain Q adv := by
    unfold projectedDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨m, mem_projected_finsetUniv m, rfl⟩
  exact mem_domMsg_of_hMsgFrame hqMem (hMsgFrame_wireHMsg 0 0 m)

theorem footprint_bind_subset {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (x : α) (hx : x ∈ support p) :
    footprint (k x) ⊆ footprint (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp only [pure_bind]; exact Finset.Subset.refl _
  | query_bind q f ih =>
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨v, _, hv⟩
    rw [bind_assoc]
    intro r hr
    cases q with
    | inl coin => exact (mem_footprint_query_inl coin _ r).mpr ⟨v, ih v hv hr⟩
    | inr hq => exact (mem_footprint_query_inr hq _ r).mpr (Or.inr ⟨v, ih v hv hr⟩)

theorem simulateQ_fixed_congr_on_footprint {α : Type} {h1 h2 : Hash}
    (p : OracleComp World α) (hag : ∀ q ∈ footprint p, h1 q = h2 q) :
    simulateQ (fixed h1) p = simulateQ (fixed h2) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
    cases q with
    | inl coin =>
      change (query (spec := unifSpec) coin >>= fun v => simulateQ (fixed h1) (k v)) =
        (query (spec := unifSpec) coin >>= fun v => simulateQ (fixed h2) (k v))
      congr 1; funext v
      exact ih v (fun r hr => hag r ((mem_footprint_query_inl coin k r).mpr ⟨v, hr⟩))
    | inr hq =>
      have heq : h1 hq = h2 hq := hag hq ((mem_footprint_query_inr hq k hq).mpr (Or.inl rfl))
      change (pure (h1 hq) >>= fun v => simulateQ (fixed h1) (k v)) =
        (pure (h2 hq) >>= fun v => simulateQ (fixed h2) (k v))
      simp only [pure_bind, ← heq]
      exact ih (h1 hq) (fun r hr => hag r ((mem_footprint_query_inr hq k r).mpr (Or.inr ⟨h1 hq, hr⟩)))

theorem simulateQ_fixed_liftProb {α : Type} (h : Hash) (p : ProbComp α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind coin k ih =>
    change simulateQ (fixed h) ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => liftM (k x)) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change (query (spec := unifSpec) coin >>= fun x => simulateQ (fixed h) (liftM (k x) : OracleComp World α)) = _
    simp_rw [ih]; rfl

theorem mem_support_liftProb {α : Type} (p : ProbComp α) {x : α} (hx : x ∈ support p) :
    x ∈ support (liftM p : OracleComp World α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hx
  | query_bind coin k ih =>
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨v, hv, hkv⟩
    change x ∈ support ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun u => liftM (k u))
    rw [mem_support_bind_iff]
    exact ⟨v, by simp, ih v hkv⟩

theorem evalSPMF_bind_congr_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx, 𝒮[f x] = 𝒮[g x]) :
    𝒮[mx >>= f] = 𝒮[mx >>= g] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply tsum_congr; intro x
  by_cases hx : x ∈ support mx
  · congr 1
    rw [← probOutput_evalSPMF, h x hx, probOutput_evalSPMF]
  · have hz : Pr[= x | mx] = 0 := probOutput_eq_zero mx x hx
    rw [hz, zero_mul, zero_mul]

theorem sampleFullSecretsForSk_sk_eq {mFts mWots : Nat} (D : Finset Query) (sk : SecretKey)
    {ω : FullSecrets mFts mWots} (hω : ω ∈ support (sampleFullSecretsForSk mFts mWots D sk)) :
    ω.sk = sk := by
  unfold sampleFullSecretsForSk at hω
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hω
  rcases hω with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rfl

/-- Step 5a: Replace the shared lazy random oracle on `gameTrimmed` with eager
    `ω ← sampleFullSecrets M_FTS M_WOTS (projectedDomain Q adv)` and `g ← tableDraw (projectedDomain Q adv)`
    combined via `addressedTable`. -/
theorem projectedTrimmed_eager (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed projectedProgram Q adv)).run' ∅] =
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (projectedDomain Q adv) >>= fun ω =>
        tableDraw (projectedDomain Q adv) >>= fun g =>
        simulateQ (fixed (addressedTable (extend (projectedDomain Q adv) ∅ g) ω))
          (gameTrimmedWithSk projectedProgram Q adv ω.sk)] := by
  set D := projectedDomain Q adv
  rw [← probOutput_evalSPMF, shared_eager (gameTrimmed projectedProgram Q adv) D
      (footprint_gameTrimmed_subset_projectedDomain Q adv) ∅]
  have hStep1 :
      𝒮[tableDraw D >>= fun g => simulateQ (fixed (extend D ∅ g)) (gameTrimmed projectedProgram Q adv)] =
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk projectedProgram Q adv sk)] := by
    have hgm : ∀ g : D → BitVec 256,
        simulateQ (fixed (extend D ∅ g)) (gameTrimmed projectedProgram Q adv) =
        (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
          simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk projectedProgram Q adv sk)) := by
      intro g
      unfold gameTrimmed
      rw [simulateQ_bind, simulateQ_fixed_liftProb]
    simp_rw [hgm]
    exact evalSPMF_bind_bind_swap _ _ _
  rw [hStep1]
  have hStep2 :
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk projectedProgram Q adv sk)] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω => tableDraw D >>= fun g =>
        simulateQ (fixed (addressedTable (extend D ∅ g) ω)) (gameTrimmedWithSk projectedProgram Q adv ω.sk)] := by
    unfold sampleFullSecrets
    simp only [bind_assoc]
    apply evalSPMF_bind_congr' _; intro sk
    rw [← addressedTable_law (show M_FTS < 2^32 by decide) M_WOTS_le_pow24 D sk
      (fun t => simulateQ (fixed (extend D ∅ t)) (gameTrimmedWithSk projectedProgram Q adv sk))]
    apply evalSPMF_bind_congr_support; intro ω hω
    have hskEq : ω.sk = sk := sampleFullSecretsForSk_sk_eq D sk hω
    rw [hskEq]
    apply evalSPMF_bind_congr' _; intro g
    have hfpSub : footprint (gameTrimmedWithSk projectedProgram Q adv sk) ⊆ D := by
      have hskMem : sk ∈ support (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) :=
        mem_support_liftProb ($ᵗ SecretKey) (by simp)
      have hsub1 : footprint (gameTrimmedWithSk projectedProgram Q adv sk) ⊆
          footprint (gameTrimmed projectedProgram Q adv) :=
        footprint_bind_subset (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)
          (gameTrimmedWithSk projectedProgram Q adv) sk hskMem
      exact hsub1.trans (footprint_gameTrimmed_subset_projectedDomain Q adv)
    have hsimEq :
        simulateQ (fixed (extend D ∅ (fun q : D => addressedTable (extend D ∅ g) ω q.val)))
          (gameTrimmedWithSk projectedProgram Q adv sk) =
        simulateQ (fixed (addressedTable (extend D ∅ g) ω))
          (gameTrimmedWithSk projectedProgram Q adv sk) := by
      apply simulateQ_fixed_congr_on_footprint
      intro q hq
      have hqD : q ∈ D := hfpSub hq
      simp [extend, hqD]
    rw [hsimEq]
  rw [hStep2, probOutput_evalSPMF]


end ShrincsGolfCandidate.Bgs4.WidthFull
