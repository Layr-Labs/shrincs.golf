import ShrincsGolfCandidate.BigRung.Sec.LabelsHonestLayers

namespace ShrincsGolfCandidate.BigRung.Sec.Labels

open ShrincsGolf
open ShrincsGolfCandidate.BigRung.Spec
open Sites Extract.SpecBridge

theorem gather_fin {α : Type} {n : ℕ} (xs : List α) (defaultVal : α) (hn : xs.length = n) :
    (List.finRange n).map (fun e => xs.getD e.val defaultVal) = xs := by
  apply List.ext_getElem
  · simp [hn]
  · intro j _ hj
    simp [List.getD_eq_getElem?_getD, hj]

private theorem xor_sibling (x : ℕ) : x ^^^ 1 = Extract.sibling x := by
  unfold Extract.sibling
  rcases Spec.xor_one_cases x with ⟨hp, hx, hc⟩ | ⟨hp, hx, hc⟩ <;> split <;> omega

theorem global_sibling (tau h sel e : ℕ) (he : e < h) :
    tau * 2 ^ h / 2 ^ e + ((sel / 2 ^ e) ^^^ 1) = Extract.sibling ((tau * 2 ^ h + sel) / 2 ^ e) := by
  rw [xor_sibling, mul_pow_div tau h e he.le, sibling_global tau h sel e he]

theorem sibling_div_lt {w e x : ℕ} (he : e < w) (hx : x < 2 ^ w) :
    Extract.sibling (x / 2 ^ e) < 2 ^ (w - e) := by
  have hu := div_level_lt he.le hx
  have hn : w - e = (w - e - 1) + 1 := by omega
  rw [hn, pow_succ] at hu ⊢
  generalize 2 ^ (w - e - 1) = n at hu ⊢
  generalize x / 2 ^ e = y at hu ⊢
  unfold Extract.sibling
  split <;> omega

theorem node_at_forest (H : Hash) (sk : SecretKey) (idx : BitVec 40)
    (e : Fin (FOREST_HEIGHT + 1)) (y : ℕ) (he : e.val ≤ 12) (hy : y < 2 ^ (12 - e.val)) :
    nodeVal H sk (Site.fnodeAt idx e (BitVec.ofNat 12 y)) = (FS H sk).fnodeH idx.toNat e.val y := by
  have ht := toNat_addr (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  have hb := fits_level he hy
  change T128 (LabelsProofs.labelTable H sk _) = _
  simpa only [ht] using LabelsProofs.fnodeAt_eq H sk idx e (BitVec.ofNat 12 y) (by rwa [ht])

theorem runL_forestPath (H : Hash) (sk : SecretKey) (idx : BitVec 40) (t : Fin FOREST_TREES) (sel : ℕ)
    (hsel : sel < 2 ^ frozen.a) (word : Option (List GroupW)) (hw : ∀ w, word = some w → WordOk child w) :
    runL H sk (forestPathL idx t.val sel) =
      pure ((Spec.eval H (Spec.forestTree frozen sk idx.toNat t.val sel word)).2.2) := by
  let path := (Spec.eval H (Spec.forestTree frozen sk idx.toNat t.val sel word)).2.2
  have hn : path.length = FOREST_HEIGHT := by simp [path, Spec.forestTree, Spec.tree]; rfl
  have hg : t.val * 2 ^ frozen.a + sel < 2 ^ 12 := by
    have ht := t.isLt
    change t.val < 4 at ht
    change sel < 128 at hsel
    change t.val * 128 + sel < 4096
    omega
  calc runL H sk (forestPathL idx t.val sel) = pure ((List.finRange FOREST_HEIGHT).map
      fun e => path.getD e.val 0) := by
        apply runL_mapM
        intro e _
        rw [runL_node _ _ _ (fnodeAt_width ..)]
        apply congrArg (fun y : BitVec 128 => (pure y : ProbComp _))
        change nodeVal H sk (Site.fnodeAt idx _ (BitVec.ofNat 12
          (t.val * 2 ^ frozen.a / 2 ^ e.val + ((sel / 2 ^ e.val) ^^^ 1)))) = _
        have he : e.val < 12 := lt_of_lt_of_le e.isLt (by decide : FOREST_HEIGHT ≤ 12)
        rw [global_sibling t.val frozen.a sel e.val e.isLt,
          node_at_forest H sk idx _ _ he.le (sibling_div_lt he hg)]
        exact (forestTree_path frozen H sk frozenConv _ idx.toNat t.val sel word hw hsel e.val e.isLt).symm
    _ = pure path := congrArg _ (gather_fin path 0 hn)

theorem runL_layerPath (H : Hash) (sk : SecretKey) (idx : ℕ) (hb : idx < 2 ^ 40) (i : Fin LAYERS)
    (x : List ℕ) (hx : DigitsOk (frozen.layer i.val) x) :
    runL H sk (layerPathL i (keyOf idx i.val)) = pure (treeAt H sk idx i.val x).2.2 := by
  let path := (treeAt H sk idx i.val x).2.2
  let q := keyOf idx i.val
  let h := (layer i).height
  have hn : path.length = h := (Spec.otsTree_record_length H _ sk i.val q x hx).2.trans (can_layer_h i)
  calc runL H sk (layerPathL i q) = pure ((List.finRange h).map fun e => path.getD e.val 0) := by
        apply runL_mapM
        intro e _
        rw [runL_node _ _ _ (onodeAt_width ..)]
        apply congrArg (fun y : BitVec 128 => (pure y : ProbComp _))
        have hh : ∀ j : Fin LAYERS, (layer j).height ≤ 40 := by decide
        have he : e.val < 40 := lt_of_lt_of_le e.isLt (hh i)
        rw [global_sibling (q / 2 ^ h) h (q % 2 ^ h) e.val e.isLt, Nat.div_add_mod',
          node_at_layer H sk i _ _ he.le (sibling_div_lt he (key_lt hb i.val))]
        exact (otsTree_path frozen H sk frozenConv _ i.val q (some x) (by rintro _ heq; cases heq; exact hx)
          e.val (by rw [can_layer_h]; exact e.isLt)).symm
    _ = pure path := congrArg _ (gather_fin path 0 hn)

end ShrincsGolfCandidate.BigRung.Sec.Labels

#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.runL_layerPath
#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.runL_forestPath
