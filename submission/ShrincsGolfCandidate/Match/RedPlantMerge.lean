import ShrincsGolfCandidate.Match.RedPlantSite2
import ShrincsGolfCandidate.S2795.RedFts

/-! The shared signer row and the verifier read the same physical merge sites. -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsMerge)
open ShrincsGolfCandidate.S2795.Scheme (hQuery eval_seqM evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range map_finRange asked Within)

private theorem raw_at_pair (h : Hash) (v : CircuitVals)
    (ha : ∀ s, siteAns h v s = v.av s) (s : Site) (tp : Node × Node)
    (hp : (parents s).map (labelNode v) = [tp.1, tp.2]) (hv : s.virtual = false) :
    h (siteQuery s [tp.1, tp.2]) = v.av s := by
  have hn : ∀ l tree lf, s = .htLeaf l tree lf → DBL l.val = false := by
    rintro l tree lf rfl
    have := congrArg List.length hp
    simp [parents] at this
  rw [← hp]
  exact (siteAns_of_single h v s hv hn).symm.trans (ha s)

theorem eval_merge_canonical (h : Hash) (v : CircuitVals)
    (ha : ∀ s, siteAns h v s = v.av s) (p : PosN) (r : Fin 14)
    (o : OwnerN p.val r.val) (x : Fin (2 ^ roundL r.val)) (tp : Node × Node)
    (hp : (parents (.bgsMerge p r o x)).map (labelNode v) = [tp.1, tp.2]) :
    mergeEval h (.bgsMerge p r o x) tp = labelNode v (.inr (.bgsMerge p r o x)) := by
  let s := Site.bgsMerge p r o x
  refine siteValue_congr (f := fun a => h (siteQuery a [tp.1, tp.2])) (f' := v.av) s ?_
  intro a hm
  refine raw_at_pair h v ha a tp ?_ (readSites_depth hm).1
  have ep : parents a = parents s := by
    unfold Site.readSites at hm
    rcases he : s.sources with _ | ⟨b, c⟩
    · rw [he] at hm
      rw [List.mem_singleton.mp hm]
    · rw [he] at hm
      obtain ⟨_, _, _, hb, hc, _⟩ := Site.sources_ok he
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hb
      · rw [List.mem_singleton.mp hm]; exact hc
  rw [ep]
  exact hp

private theorem raw_lookup (f : Nat → BitVec 256) (k : Nat) (lo : 3 ≤ k) (hi : k < 8) :
    ((List.range' 3 5).map f).getD (k - 3) 0 = f k := by
  have hk : k - 3 < 5 := by omega
  simp [List.getD_eq_getElem?_getD, hk, Nat.add_sub_of_le lo]

theorem eval_group_shared (h : Hash) (v : CircuitVals)
    (ha : ∀ s, siteAns h v s = v.av s) (g : MergeGroup) (tp : Node × Node)
    (hp : (parents (g.site 0)).map (labelNode v) = [tp.1, tp.2]) :
    evalWithAnswerFn h (ftsGroupM g.pos.val g.r.val g.t.val tp) =
      (List.finRange 8).map (fun j => labelNode v (.inr (g.site j))) := by
  let f := fun k => h (wireBgsMerge g.pos.val g.r.val (smOwner g.t.val k) (g.t.val % 8) tp.1 tp.2)
  have read : ∀ k, 3 ≤ k → k < 8 →
      ((List.range' 3 5).map f).getD (k - 3) 0 =
        v.av (g.site ⟨k % 8, Nat.mod_lt _ (by decide)⟩) := by
    intro k lo hi
    rw [raw_lookup f k lo hi, show (⟨k % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨k, hi⟩ from
      Fin.ext (Nat.mod_eq_of_lt hi)]
    exact raw_at_pair h v ha (g.site ⟨k, hi⟩) tp (by rw [g.parents_eq _ 0]; exact hp)
      (by simp [g.virtual_site, Nat.not_lt.mpr lo])
  rw [ftsGroupM, if_pos g.masked, evalWithAnswerFn_bind, eval_seqM, evalWithAnswerFn_pure]
  simp only [evalWithAnswerFn_hQuery]
  rw [← map_finRange]
  refine List.map_congr_left fun j _ => ?_
  rw [g.value_site]
  unfold smValue
  split_ifs with hj
  · have bounds : ∀ i : Fin 8, 3 ≤ smFst i.val ∧ 3 ≤ smSnd i.val := by decide
    exact congrArg₂ (smSyn (smA j.val)) (read _ (bounds j).1 (firstLane j.val).isLt)
      (read _ (bounds j).2 (secondLane j.val).isLt)
  · exact congrArg mergeNodeOf (read j.val (Nat.le_of_not_lt hj) j.isLt)

theorem unshared_value (h : Hash) (v : CircuitVals)
    (ha : ∀ s, siteAns h v s = v.av s) (p : PosN) (r : Fin 14)
    (o : OwnerN p.val r.val) (x : Fin (2 ^ roundL r.val)) (tp : Node × Node)
    (hp : (parents (.bgsMerge p r o x)).map (labelNode v) = [tp.1, tp.2])
    (hm : smMasked r.val (child r.val o.val x.val) = false) :
    chainNodeOf (h (wireBgsMerge p.val r.val o.val x.val tp.1 tp.2)) =
      labelNode v (.inr (.bgsMerge p r o x)) := by
  rw [← eval_merge_canonical h v ha p r o x tp hp]
  have hs : (Site.bgsMerge p r o x).shared = false := hm
  simp only [mergeEval, siteValue, Site.sources, Site.virtual, hs, Bool.false_and,
    Bool.false_eq_true, siteRed, if_false]
  rfl

/-- At the owner's lookup, recover the original address from child and lane. -/
theorem eval_merge_row (h : Hash) (v : CircuitVals)
    (ha : ∀ s, siteAns h v s = v.av s) (p : PosN) (r : Fin 14) (hr : 2 ≤ r.val)
    (o : OwnerN p.val r.val) (x : Fin (2 ^ roundL r.val)) (tops : List (Node × Node))
    (hp : (parents (.bgsMerge p r o x)).map (labelNode v) =
      [(tops.getD (child r.val o.val x.val) 0).1, (tops.getD (child r.val o.val x.val) 0).2]) :
    ((evalWithAnswerFn h (ftsMergeRowM p.val r.val tops)).getD
      (child r.val o.val x.val) []).getD (smLane o.val) 0 =
        labelNode v (.inr (.bgsMerge p r o x)) := by
  let t := child r.val o.val x.val
  have ht : t < 512 := Nat.mod_lt _ (by decide)
  have ho := o.isLt.trans_le (nOwners_posU_le _ _)
  have hl : smLane o.val < 8 := by unfold smLane; omega
  rw [ftsMergeRowM, if_pos ⟨hr, r.isLt⟩, eval_seqM_range, getD_map_range _ _ ht]
  let tp := tops.getD t 0
  cases hm : smMasked r.val t with
  | true =>
    let g : MergeGroup := ⟨p, r, ⟨t, ht⟩, hm⟩
    let s := Site.bgsMerge p r o x
    obtain ⟨j, hj⟩ : ∃ j, g.site j = s := s.shared_index hm
    have hp' : (parents (g.site 0)).map (labelNode v) = [tp.1, tp.2] := by
      rw [g.parents_eq 0 j, hj]; exact hp
    have ej : smLane o.val = j.val := (congrArg Site.lane hj).symm.trans (g.lane_site j)
    change (evalWithAnswerFn h (ftsGroupM g.pos.val g.r.val g.t.val tp)).getD _ _ = _
    rw [eval_group_shared h v ha g tp hp', ej]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp : j.val < (List.finRange 8).length),
      List.getElem_finRange, Option.map_some, Option.getD_some]
    exact congrArg (fun a => labelNode v (.inr a)) hj
  | false =>
    have hw : roundL r.val = 3 := by simp [roundL, Nat.not_lt.mpr hr, r.isLt]
    have hx : x.val < 8 := lt_of_lt_of_eq x.isLt (by rw [hw]; rfl)
    have eo : smOwner t (smLane o.val) = o.val := by
      unfold smOwner smLane t child; simp only [hw]; omega
    have ex : t % 8 = x.val := by unfold t child; simp only [hw]; omega
    change (evalWithAnswerFn h (ftsGroupM p.val r.val t tp)).getD _ _ = _
    rw [ftsGroupM, if_neg (by simp [hm]), eval_seqM_range, getD_map_range _ _ hl,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, eo, ex]
    exact unshared_value h v ha p r o x tp hp hm

/-! Compare the two-call program at abstract query addresses first. Only the
address proof needs the arithmetic of children, owners and leaf indices. -/

private theorem two_reads (h : Hash) (s a b : Site) (tp : Node × Node)
    (hs : s.sources = some (a, b)) (q₁ q₂ : Query)
    (e₁ : q₁ = siteQuery a [tp.1, tp.2]) (e₂ : q₂ = siteQuery b [tp.1, tp.2]) :
    let run : OracleComp HashSpec Node := do
      let x ← hQuery q₁
      let y ← hQuery q₂
      pure (smSyn (smA s.lane) x y)
    asked h run = mergeQueries s tp ∧ evalWithAnswerFn h run = mergeEval h s tp := by
  subst q₁ q₂
  simp only [mergeQueries, Site.readSites, mergeEval, siteValue, hs,
    S2795.Red.asked_bind, S2795.Red.asked_hQuery, S2795.Red.asked_pure,
    evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  exact ⟨rfl, True.intro⟩

private theorem single_read (h : Hash) (s : Site) (tp : Node × Node) (hs : s.sources = none)
    (red : BitVec 256 → Node) (hr : ∀ x, red x = siteRed s x) :
    let run : OracleComp HashSpec Node := do
      let x ← hQuery (siteQuery s [tp.1, tp.2])
      pure (red x)
    asked h run = mergeQueries s tp ∧ evalWithAnswerFn h run = mergeEval h s tp := by
  simp only [mergeQueries, Site.readSites, mergeEval, siteValue, hs,
    S2795.Red.asked_bind, S2795.Red.asked_hQuery, S2795.Red.asked_pure,
    evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  exact ⟨rfl, hr _⟩

theorem verify_merge_spec (h : Hash) (p : PosN) (r : Fin 14)
    (o : OwnerN p.val r.val) (x : Fin (2 ^ roundL r.val)) (tp : Node × Node) :
    asked h (ftsVerifyMergeM p.val r.val o.val x.val tp) =
      mergeQueries (.bgsMerge p r o x) tp ∧
    evalWithAnswerFn h (ftsVerifyMergeM p.val r.val o.val x.val tp) =
      mergeEval h (.bgsMerge p r o x) tp := by
  let s := Site.bgsMerge p r o x
  let t := child r.val o.val x.val
  unfold ftsVerifyMergeM
  dsimp only
  by_cases hv : smExtra r.val o.val x.val = true
  · rw [if_pos hv]
    have virt : s.virtual = true := hv
    let g := s.group (Bool.and_eq_true_iff.mp virt).1
    have hs : s.sources = some (g.site (firstLane s.lane), g.site (secondLane s.lane)) :=
      dif_pos virt
    have ex : t % 8 = x.val := by
      have hw : roundL r.val = 3 := g.width
      have hx : x.val < 8 := lt_of_lt_of_eq x.isLt (by rw [hw]; rfl)
      unfold t child
      simp only [hw]
      omega
    have addr (i : Fin 8) :
        wireBgsMerge p.val r.val (smOwner t i.val) x.val tp.1 tp.2 =
          siteQuery (g.site i) [tp.1, tp.2] :=
      congrArg (fun lf => wireBgsMerge p.val r.val (smOwner t i.val) lf tp.1 tp.2) ex.symm
    exact two_reads h s _ _ tp hs _ _ (addr (firstLane s.lane)) (addr (secondLane s.lane))
  · rw [if_neg hv]
    have hn : ¬ s.virtual = true := hv
    have hs : s.sources = none := dif_neg hn
    refine single_read h s tp hs
      (fun a => if smMasked r.val t then mergeNodeOf a else chainNodeOf a) ?_
    intro a
    change _ = (if smMasked r.val t then mergeNodeOf else chainNodeOf) a
    split <;> rfl

theorem eval_verify_merge (h : Hash) (p : PosN) (r : Fin 14)
    (o : OwnerN p.val r.val) (x : Fin (2 ^ roundL r.val)) (tp : Node × Node) :
    evalWithAnswerFn h (ftsVerifyMergeM p.val r.val o.val x.val tp) =
      mergeEval h (.bgsMerge p r o x) tp :=
  (verify_merge_spec h p r o x tp).2

theorem within_verify_merge (h : Hash) (Q : Query → Prop) (p : PosN) (r : Fin 14)
    (o : OwnerN p.val r.val) (x : Fin (2 ^ roundL r.val)) (tp : Node × Node) :
    Within h Q (ftsVerifyMergeM p.val r.val o.val x.val tp) ↔
      ∀ q ∈ mergeQueries (.bgsMerge p r o x) tp, Q q := by
  rw [Within, (verify_merge_spec h p r o x tp).1]

end ShrincsGolfCandidate.S2769.Red
