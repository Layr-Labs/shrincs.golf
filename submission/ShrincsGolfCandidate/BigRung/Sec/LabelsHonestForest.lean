import ShrincsGolfCandidate.BigRung.Sec.LabelsHonestPaths

namespace ShrincsGolfCandidate.BigRung.Sec.Labels

open ShrincsGolf
open ShrincsGolfCandidate.BigRung.Spec
open Sites Extract.SpecBridge
open BlindDisclosure (Disc)

theorem labOf_carried (H : Hash) (sk : SecretKey) (d : Disc) (u : sites.Site) (hu : u ∈ BlindDisclosure.slots d) :
    labOf (honestLabs H sk d) u = T129 (LabelsProofs.labelTable H sk u) := by
  unfold labOf honestLabs
  rw [if_pos hu]
  rfl

theorem groupVals_record (H : Hash) (sk : SecretKey) (d : Disc) (t : Fin FOREST_TREES) (g : Fin child.k) :
    groupVals (honestLabs H sk d) d.idx (d.opened t) g (d.word t g) =
      (Spec.eval H (Spec.group child sk d.idx.toNat (d.opened t).toNat g.val (some (gwOf (d.word t g))))).2 := by
  cases hw : d.word t g with
  | inl a =>
    have hok : GwOk child (some (.revealed (List.ofFn fun c => (a.1 c).val))) := by
      intro n hn
      rw [getD_ofFn_val (fun c => (a.1 c).val) ⟨n, hn⟩]
      have hb := (a.1 ⟨n, hn⟩).isLt
      omega
    simp only [gwOf]
    rw [Spec.group_revealed_record _ _ _ _ _ _ _ hok, ← ofFn_val]
    apply congrArg List.ofFn
    funext c
    rw [labOf_carried H sk d _ (BlindDisclosure.fslot_mem_slots.mpr ⟨t, a, rfl, rfl, hw, rfl⟩),
      LabelsProofs.fslot_eq, chainRec_eq, getD_ofFn_val]
    have hpos : (a.1 c).rev.val = child.w - 1 - (a.1 c).val := by rw [Fin.val_rev]; omega
    rw [hpos]
    rfl
  | inr b =>
    simp only [gwOf]
    change [labOf (honestLabs H sk d) (Site.gslot d.idx (d.opened t) g b.rev)] = _
    rw [Spec.group_hidden_record, labOf_carried H sk d _
      (BlindDisclosure.gslot_mem_slots.mpr ⟨t, b, rfl, rfl, hw, rfl⟩), LabelsProofs.gslot_eq]
    have hpos : b.rev.val = child.w2 - 1 - b.val := by rw [Fin.val_rev]; omega
    rw [hpos]
    exact congrArg (fun y => [y]) (gval_eq frozen H sk frozenConv _ d.idx.toNat (d.opened t).toNat g _).symm

theorem childVals_record (H : Hash) (sk : SecretKey) (d : Disc) (t : Fin FOREST_TREES)
    (code : BigRung.Cover.Codeword child) (hw : d.word t = code.1) :
    (List.finRange child.k).flatMap (fun g => groupVals (honestLabs H sk d) d.idx (d.opened t) g (d.word t g)) =
      (Spec.eval H (Spec.childKey child sk d.idx.toNat (d.opened t).toNat (some (listForm code)))).2 := by
  simp only [Spec.childKey, Spec.eval_bind, Spec.eval_pure, Spec.eval_mapM, List.map_map, Function.comp_def,
    Option.map_some]
  rw [← flatMap_finRange_val]
  apply congrArg (fun act => (List.finRange child.k).flatMap act)
  funext g
  rw [listForm_getD, ← hw]
  exact groupVals_record H sk d t g

def forestTreeAt (H : Hash) (sk : SecretKey) (f : Gen.DigestFields) (t : Fin FOREST_TREES)
    (word : List GroupW) := Spec.eval H (Spec.forestTree frozen sk f.idx t.val (f.cs.getD t.val 0) (some word))

theorem forestAt_parts (H : Hash) (sk : SecretKey) {a : BitVec 256} {f : Gen.DigestFields}
    (hf : frozen.parseDigest a = some f) :
    (forestAt H sk f).2 = (List.finRange FOREST_TREES).map fun t =>
      (forestTreeAt H sk f t (listForm (codeFor f t))).2 := by
  simp only [forestAt, Spec.forest, Spec.eval_bind, Spec.eval_pure, Spec.eval_mapM, List.map_map,
    Function.comp_def, Option.map_some]
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro t _
  have hr : t.val < f.ranks.length := by rw [(Spec.parseDigest_facts _ _ _ hf).2.2.1]; exact t.isLt
  have hw : (f.ranks.map frozen.unrankCodeword).getD t.val [] = listForm (codeFor f t) := by
    refine Eq.trans ?_ (frozen_words a f hf t.val t.isLt)
    simp [List.getD_eq_getElem?_getD, hr]
  simp only [Function.comp_apply, hw, forestTreeAt]

theorem runL_fparts (H : Hash) (sk : SecretKey) {a : BitVec 256} {f : Gen.DigestFields}
    (hf : frozen.parseDigest a = some f) (ls : List Row) :
    let d := discOf f (codeFor f) ls
    runL H sk (fpartsL (honestLabs H sk d) d f) = pure (forestAt H sk f).2 := by
  let d := discOf f (codeFor f) ls
  change runL H sk (fpartsL (honestLabs H sk d) d f) = _
  rw [forestAt_parts H sk hf]
  apply runL_mapM
  intro t _
  let code := codeFor f t
  let word := listForm code
  have hw : ∀ w, some word = some w → WordOk child w := by
    rintro w heq; cases heq; exact listForm_wordOk frozen code
  have hsel := (Spec.parseDigest_facts _ _ _ hf).2.2.2 t.val t.isLt
  have hid : d.idx.toNat = f.idx := toNat_addr (parsed_idx_lt hf)
  have hgc : (d.opened t).toNat = openedOf f t.val := toNat_addr (opened_lt hf t)
  rw [runL_bind, runL_forestPath H sk d.idx t _ hsel (some word) hw, pure_bind, runL_pure, hid]
  apply congrArg (fun p : Part => (pure p : ProbComp _))
  have hv : (List.finRange child.k).flatMap (fun g => groupVals (honestLabs H sk d) d.idx (d.opened t) g
      (d.word t g)) = (forestTreeAt H sk f t word).2.1 := by
    rw [childVals_record H sk d t code (by simp only [d, code, discOf]), hid, hgc]
    unfold forestTreeAt Spec.forestTree
    rw [Spec.tree_record _ _ _ _ _ hsel, if_pos rfl]
    simp only [openedOf, word, frozen]
  simp only [forestTreeAt, word, code] at hv ⊢
  apply Prod.ext
  · dsimp only [Prod.fst]
    exact hv
  · dsimp only [Prod.snd]

end ShrincsGolfCandidate.BigRung.Sec.Labels

#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.groupVals_record
#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.runL_fparts
