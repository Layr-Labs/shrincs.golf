import ShrincsGolfCandidate.Bgs4.Security.BlindGame
import ShrincsGolfCandidate.Bgs4.WidthOverlay

/-! Random-table reprogramming with public address-dependent widths. Adapted from
the depth-ordered peeling proof in competition entry #167. The reprogrammed
word includes every original raw bit; only parent labels are projected. -/
namespace ShrincsGolfCandidate.Bgs4.WidthPeel
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security.FiniteTable Security.Circuit Security.BlindGame
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

private theorem uniform_combineSiteAns :
    𝒮[($ᵗ Node : ProbComp Node) >>= fun nd =>
        ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun hi => pure (combineSiteAns nd hi)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hnd : ∀ nd : Node,
      Pr[= y | ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun hi => pure (combineSiteAns nd hi)] =
      if nd = ansNode y then ((2 ^ 127 : Nat) : ENNReal)⁻¹ else 0 := by
    intro nd
    rw [probOutput_bind_eq_tsum]
    by_cases h : nd = ansNode y
    · subst h
      rw [if_pos rfl, tsum_eq_single (y.extractLsb' 129 127)]
      · have hre : combineSiteAns (ansNode y) (y.extractLsb' 129 127) = y := splitSiteAns.left_inv y
        simp [hre, probOutput_uniformSample, card_bitVec_any 127]
      · intro hi hne
        have hne' : y ≠ combineSiteAns (ansNode y) hi := fun heq => by
          have := congrArg (fun a => a.extractLsb' 129 127) heq
          simp at this
          exact hne this.symm
        simp [hne']
    · rw [if_neg h]
      refine ENNReal.tsum_eq_zero.mpr fun hi => ?_
      have hne' : y ≠ combineSiteAns nd hi := fun heq => by
        have := congrArg ansNode heq
        simp at this
        exact h this.symm
      simp [hne']
  simp_rw [hnd]
  rw [tsum_eq_single (ansNode y) (fun nd hne => by simp [hne])]
  simp only [↓reduceIte, probOutput_uniformSample, card_bitVec_any 129]
  rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  congr 1; norm_cast

private theorem tableDraw_update_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ v)] =
      𝒮[tableDraw D >>= k] := by
  classical
  unfold tableDraw
  let _ : SampleableType (D → BitVec 256) := Security.FiniteTable.tableSampler D
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) (⟨q, hq⟩ : D)
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

def layer0 (D : Finset Query) (sv : Seed → BitVec 128) (nv : Site → Node)
    (nh : Site → BitVec 127) (L : List Site) (g : D → BitVec 256) : D → BitVec 256 :=
  match L with
  | [] => g
  | s :: rest =>
      let g0 := layer0 D sv nv nh rest g
      let cq := canonicalQuery (WidthAction.values ⟨sv, nv, nh⟩) s
      if hq : cq ∈ D then Function.update g0 ⟨cq, hq⟩ (combineSiteAns (nv s) (nh s)) else g0
theorem layer0_apply_eq (D : Finset Query) (sv : Seed → BitVec 128) (nv : Site → Node)
    (nh : Site → BitVec 127) (L : List Site) (g : D → BitVec 256) (q : D) :
    layer0 D sv nv nh L g q =
      match frame q.val with
      | some (s, xs) =>
          if s ∈ L ∧ xs = (parents s).map (labelNode (WidthAction.values ⟨sv, nv, nh⟩)) then
            combineSiteAns (nv s) (nh s)
          else g q
      | none => g q := by
  induction L with
  | nil =>
    unfold layer0
    cases frame q.val <;> simp
  | cons s rest ih =>
    unfold layer0; dsimp only
    by_cases hq : q.val = canonicalQuery (WidthAction.values ⟨sv, nv, nh⟩) s
    · have hmem : canonicalQuery (WidthAction.values ⟨sv, nv, nh⟩) s ∈ D := hq ▸ q.property
      have hqSub : q = ⟨canonicalQuery (WidthAction.values ⟨sv, nv, nh⟩) s, hmem⟩ := Subtype.ext hq
      have hfr : frame q.val = some (s, (parents s).map (labelNode (WidthAction.values ⟨sv, nv, nh⟩))) := by
        rw [hq]; exact frame_siteQuery s _ (List.length_map _)
      rw [dif_pos hmem, hfr]; dsimp only; rw [if_pos ⟨List.mem_cons_self, rfl⟩, hqSub, Function.update_self]
    · have hupd : (if h : canonicalQuery (WidthAction.values ⟨sv, nv, nh⟩) s ∈ D then
          Function.update (layer0 D sv nv nh rest g) ⟨canonicalQuery (WidthAction.values ⟨sv, nv, nh⟩) s, h⟩ (combineSiteAns (nv s) (nh s))
          else layer0 D sv nv nh rest g) q = layer0 D sv nv nh rest g q := by
        by_cases hmem : canonicalQuery (WidthAction.values ⟨sv, nv, nh⟩) s ∈ D
        · rw [dif_pos hmem]
          exact Function.update_of_ne (fun he : q = ⟨canonicalQuery (WidthAction.values ⟨sv, nv, nh⟩) s, hmem⟩ => hq (congrArg Subtype.val he)) _ _
        · rw [dif_neg hmem]
      rw [hupd, ih]
      cases hfr : frame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨s', xs'⟩
        by_cases heq : s' = s ∧ xs' = (parents s).map (labelNode (WidthAction.values ⟨sv, nv, nh⟩))
        · rcases heq with ⟨rfl, rfl⟩
          exact absurd (siteQuery_of_frame hfr).1 hq
        · have hiff : (s' ∈ s :: rest ∧ xs' = (parents s').map (labelNode (WidthAction.values ⟨sv, nv, nh⟩))) ↔
              (s' ∈ rest ∧ xs' = (parents s').map (labelNode (WidthAction.values ⟨sv, nv, nh⟩))) := by
            constructor
            · rintro ⟨hmem, hxs⟩
              rcases List.mem_cons.mp hmem with rfl | hr
              · exact absurd ⟨rfl, hxs⟩ heq
              · exact ⟨hr, hxs⟩
            · rintro ⟨hr, hxs⟩; exact ⟨List.mem_cons_of_mem s hr, hxs⟩
          simp only [hiff]
theorem law {α : Type} (D : Finset Query) (sv : Seed → BitVec 128)
    (L : List Site) (hnd : L.Nodup)
    (hpw : L.Pairwise (fun s1 s2 => labelDepth (.inr s2) ≤ labelDepth (.inr s1)))
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L 0 ($ᵗ Node : ProbComp Node) >>= fun nv =>
      sampleFn L 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun nh =>
      tableDraw D >>= fun g => k (layer0 D sv nv nh L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer0]
  | cons s rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hpw
    rcases hnd with ⟨hsNot, hndRest⟩
    rcases hpw with ⟨hsMax, hpwRest⟩
    simp only [sampleFn, layer0, bind_assoc, pure_bind]
    have hnotPar : ∀ s' ∈ rest, Sum.inr s ∉ parents s' := fun s' hs' hpar => by
      have hlt := labelDepth_parent_lt s' hpar
      have hle := hsMax s' hs'
      omega
    have hnotParSelf : Sum.inr s ∉ parents s := fun hpar => by
      have hlt := labelDepth_parent_lt s hpar
      omega
    have hcqSelf : ∀ (vnd : Node) (vhi : BitVec 127) (fnv : Site → Node) (fnh : Site → BitVec 127),
        canonicalQuery (WidthAction.values ⟨sv, Function.update fnv s vnd, Function.update fnh s vhi⟩) s =
        canonicalQuery (WidthAction.values ⟨sv, fnv, fnh⟩) s := by
      intro vnd vhi fnv fnh
      unfold canonicalQuery
      congr 1
      apply List.map_congr_left
      intro u hu
      cases u with
      | inl sd => rfl
      | inr p =>
        have hne : p ≠ s := fun h => hnotParSelf (h ▸ hu)
        simp only [labelNode, WidthAction.values_nv, Function.update_of_ne hne]
    have hEqRest : ∀ (vnd : Node) (vhi : BitVec 127) (fnv : Site → Node) (fnh : Site → BitVec 127)
        (g : D → BitVec 256),
        layer0 D sv (Function.update fnv s vnd) (Function.update fnh s vhi) rest g =
        layer0 D sv fnv fnh rest g := by
      intro vnd vhi fnv fnh g; funext q
      rw [layer0_apply_eq, layer0_apply_eq]
      cases frame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨s', xs'⟩
        by_cases hmem : s' ∈ rest
        · have hne : s' ≠ s := fun h => hsNot (h ▸ hmem)
          have hmap : (parents s').map (labelNode (WidthAction.values ⟨sv, Function.update fnv s vnd, Function.update fnh s vhi⟩)) =
              (parents s').map (labelNode (WidthAction.values ⟨sv, fnv, fnh⟩)) := by
            apply List.map_congr_left; intro u hu
            cases u with
            | inl sd => rfl
            | inr sp =>
              have hne' : sp ≠ s := fun h => hnotPar s' hmem (h ▸ hu)
              simp only [labelNode, WidthAction.values_nv, Function.update_of_ne hne']
          simp only [hmem, true_and, hmap, Function.update_of_ne hne]
        · simp [hmem]
    simp_rw [Function.update_self, hcqSelf, hEqRest]
    trans 𝒮[sampleFn rest 0 ($ᵗ Node : ProbComp Node) >>= fun fnv =>
        sampleFn rest 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun fnh =>
        ($ᵗ Node : ProbComp Node) >>= fun vnd =>
        ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun vhi =>
        tableDraw D >>= fun g =>
        k (if hq : canonicalQuery (WidthAction.values ⟨sv, fnv, fnh⟩) s ∈ D then
            Function.update (layer0 D sv fnv fnh rest g) ⟨canonicalQuery (WidthAction.values ⟨sv, fnv, fnh⟩) s, hq⟩ (combineSiteAns vnd vhi)
          else layer0 D sv fnv fnh rest g)]
    · rw [evalSPMF_bind_bind_swap]
      apply evalSPMF_bind_congr' _; intro fnv
      trans 𝒮[($ᵗ Node : ProbComp Node) >>= fun vnd =>
          sampleFn rest 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun fnh =>
          ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun vhi =>
          tableDraw D >>= fun g =>
          k (if hq : canonicalQuery (WidthAction.values ⟨sv, fnv, fnh⟩) s ∈ D then
              Function.update (layer0 D sv fnv fnh rest g) ⟨canonicalQuery (WidthAction.values ⟨sv, fnv, fnh⟩) s, hq⟩ (combineSiteAns vnd vhi)
            else layer0 D sv fnv fnh rest g)]
      · apply evalSPMF_bind_congr' _; intro vnd
        exact evalSPMF_bind_bind_swap _ _ _
      · exact evalSPMF_bind_bind_swap _ _ _
    have hinner : ∀ (fnv : Site → Node) (fnh : Site → BitVec 127),
        𝒮[($ᵗ Node : ProbComp Node) >>= fun vnd =>
          ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun vhi =>
          tableDraw D >>= fun g =>
          k (if hq : canonicalQuery (WidthAction.values ⟨sv, fnv, fnh⟩) s ∈ D then
              Function.update (layer0 D sv fnv fnh rest g) ⟨canonicalQuery (WidthAction.values ⟨sv, fnv, fnh⟩) s, hq⟩ (combineSiteAns vnd vhi)
            else layer0 D sv fnv fnh rest g)] =
        𝒮[tableDraw D >>= fun g => k (layer0 D sv fnv fnh rest g)] := by
      intro fnv fnh
      set cq := canonicalQuery (WidthAction.values ⟨sv, fnv, fnh⟩) s
      by_cases hmem : cq ∈ D
      · simp only [hmem, ↓reduceDIte]
        have hcomm : ∀ (v : BitVec 256) (g : D → BitVec 256),
            Function.update (layer0 D sv fnv fnh rest g) ⟨cq, hmem⟩ v =
            layer0 D sv fnv fnh rest (Function.update g ⟨cq, hmem⟩ v) := by
          intro v g; funext q
          by_cases hq : q = ⟨cq, hmem⟩
          · subst hq
            have hfr : frame cq = some (s, (parents s).map (labelNode (WidthAction.values ⟨sv, fnv, fnh⟩))) :=
              frame_siteQuery s _ (List.length_map _)
            rw [Function.update_self, layer0_apply_eq, hfr]
            simp only [hsNot, false_and, ↓reduceIte, Function.update_self]
          · rw [Function.update_of_ne hq, layer0_apply_eq, layer0_apply_eq]
            cases frame q.val with
            | none => exact (Function.update_of_ne hq v g).symm
            | some p =>
              rcases p with ⟨s', xs'⟩
              by_cases hm' : s' ∈ rest ∧ xs' = (parents s').map (labelNode (WidthAction.values ⟨sv, fnv, fnh⟩))
              · simp [hm']
              · simp [hm', Function.update_of_ne hq]
        have hcomb :
            𝒮[($ᵗ Node : ProbComp Node) >>= fun vnd =>
              ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun vhi =>
              tableDraw D >>= fun g =>
              k (layer0 D sv fnv fnh rest (Function.update g ⟨cq, hmem⟩ (combineSiteAns vnd vhi)))] =
            𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              tableDraw D >>= fun g =>
              k (layer0 D sv fnv fnh rest (Function.update g ⟨cq, hmem⟩ v))] := by
          simpa only [bind_assoc, pure_bind] using
            evalSPMF_bind_left uniform_combineSiteAns
              (fun v => tableDraw D >>= fun g => k (layer0 D sv fnv fnh rest (Function.update g ⟨cq, hmem⟩ v)))
        simp_rw [hcomm]
        rw [hcomb]
        exact tableDraw_update_absorb D cq hmem (fun g => k (layer0 D sv fnv fnh rest g))
      · simp only [hmem, ↓reduceDIte]
        rw [evalSPMF_bind_const_of_probFailure_zero ($ᵗ Node) (by simp),
            evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 127) (by simp)]
    trans 𝒮[sampleFn rest 0 ($ᵗ Node : ProbComp Node) >>= fun fnv =>
        sampleFn rest 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun fnh =>
        tableDraw D >>= fun g => k (layer0 D sv fnv fnh rest g)]
    · apply evalSPMF_bind_congr' _; intro fnv
      apply evalSPMF_bind_congr' _; intro fnh
      exact hinner fnv fnh
    · exact ih hndRest hpwRest k

end ShrincsGolfCandidate.Bgs4.WidthPeel
