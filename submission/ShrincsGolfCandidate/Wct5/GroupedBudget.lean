import ShrincsGolfCandidate.Wct5.GroupedScheme

namespace ShrincsGolfCandidate.Wct5.GroupedBudget

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Wire Codebook Scheme GroupedWire GroupedScheme

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

/-- Every failed counter consumes one block. A successful counter consumes one more. -/
theorem search_blocks {β : Type} (h : Hash) (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (unitCost : ∀ i, (inputs i).blocks = 1) (fuel start : Nat) :
    compBlocks h (searchLoop inputs decode fuel start) =
      match evalWithAnswerFn h (searchLoop inputs decode fuel start) with
      | none => fuel
      | some (ctr, _) => ctr + 1 - start := by
  induction fuel generalizing start with
  | zero => simp [searchLoop]
  | succ fuel ih =>
    simp only [searchLoop, compBlocks_bind, compBlocks_hQuery, unitCost,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases first : decode (h (inputs start)) with
    | some v => simp
    | none =>
      rw [ih]
      cases next : evalWithAnswerFn h (searchLoop inputs decode fuel (start+1)) with
      | none => simp [Nat.add_comm]
      | some cv =>
        rcases cv with ⟨c,v⟩
        have bounds := evalWithAnswerFn_searchLoop_some h inputs decode fuel (start+1) c v next
        simp only
        omega

theorem search_blocks_le {β : Type} (h : Hash) (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (unitCost : ∀ i, (inputs i).blocks = 1) (fuel start : Nat) :
    compBlocks h (searchLoop inputs decode fuel start) ≤ fuel := by
  rw [search_blocks h inputs decode unitCost]
  cases result : evalWithAnswerFn h (searchLoop inputs decode fuel start) with
  | none => rfl
  | some cv =>
    rcases cv with ⟨c,v⟩
    have bounds := evalWithAnswerFn_searchLoop_some h inputs decode fuel start c v result
    simp only
    omega

private theorem sum_range_dite_fin {n : Nat} (f : Fin n → Nat) :
    (∑ i ∈ Finset.range n, if hi : i < n then f ⟨i, hi⟩ else 0) = ∑ i : Fin n, f i := by
  symm
  have same : (∑ i : Fin n, f i) = ∑ i : Fin n, (if hi : i.val < n then f ⟨i.val,hi⟩ else 0) :=
    Finset.sum_congr rfl (fun i _ => by simp)
  rw [same, Fin.sum_univ_eq_sum_range (fun i => if hi : i < n then f ⟨i,hi⟩ else 0) n]

theorem forest_blocks (h : Hash) (pos : Nat) (coords : Fin 5 → Fin 512 × Fin WCT_M)
    (nodes : Fin TOTAL_NODES → Node) :
    ∀ rem roots, rem ≤ WCT_K → compBlocks h (verifyWctLoop pos coords nodes rem roots) = 46 * rem := by
  intro rem
  induction rem with
  | zero => intro roots _; simp [verifyWctLoop]
  | succ rem ih =>
    intro roots bounded
    simp only [verifyWctLoop, compBlocks_bind, compBlocks_verifyTreeM, ih _ (by omega),
      sliceNodes, List.length_map, List.length_range, ite_true]
    have sum : (∑ i ∈ Finset.range WCT_LC, if hi : i < WCT_LC then
        (wctUnrank (coords ⟨WCT_K-(rem+1),by unfold WCT_K;omega⟩).2 ⟨i,hi⟩).val else 0) = WCT_VC := by
      change (∑ i ∈ Finset.range 5, if hi : i < 5 then
        (wctUnrank (coords ⟨WCT_K-(rem+1),by unfold WCT_K;omega⟩).2 ⟨i,hi⟩).val else 0) = WCT_VC
      rw [sum_range_dite_fin (fun i : Fin 5 => (wctUnrank (coords ⟨WCT_K-(rem+1),by unfold WCT_K;omega⟩).2 i).val)]
      exact wctUnrank_sum _
    rw [sum]; simp [WCT_VC, WCT_HC]; omega

/-- Eight one-block WOTS digest trials, 495 chain steps, six leaf blocks, and eight or nine
    authentication blocks per reached layer. -/
theorem collectHt_blocks (h : Hash) (nodes : Fin TOTAL_NODES → Node)
    (starts : Fin D_LAYERS → BitVec 24) :
    ∀ rem pos cur, rem ≤ D_LAYERS → compBlocks h (collectHt nodes starts rem pos cur) ≤
      517 * rem + (if rem = 5 then 2 else if rem = 4 then 1 else 0) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [collectHt]
  | succ rem ih =>
    intro pos cur bounded
    let l := D_LAYERS - (rem+1)
    let ht := htHeight l
    let start := (starts ⟨l, by dsimp [l,D_LAYERS];omega⟩).toNat
    let q := fun i => wireHWots l (pos/2^ht) (pos%2^ht) i cur
    have cost := search_blocks_le h q decodeWots (fun _ => blocks_wireHWots ..) 8 start
    simp only [collectHt, compBlocks_bind]
    cases found : evalWithAnswerFn h (searchLoop q decodeWots 8 start) with
    | none => simp only [compBlocks_pure, Nat.add_zero]; exact cost.trans (by omega)
    | some cd =>
      rcases cd with ⟨c,digits⟩
      have valid := (evalWithAnswerFn_searchLoop_some h q decodeWots 8 start c digits found).2.2
      have sum : (∑ i ∈ Finset.range HT_L, if hi : i < HT_L then (digits ⟨i,hi⟩).val else 0) = HT_V := by
        change (∑ i ∈ Finset.range 20, if hi : i < 20 then (digits ⟨i,hi⟩).val else 0) = HT_V
        rw [sum_range_dite_fin (fun i : Fin 20 => (digits i).val)]
        exact ((decodeWots_some_iff _ digits).mp valid).2
      dsimp only
      rw [compBlocks_bind, compBlocks_verifyTreeM, compBlocks_bind]
      simp only [sliceNodes, List.length_map, List.length_range, Bool.false_eq_true, ↓reduceIte,
        compBlocks_pure, Nat.add_zero, sum]
      have lower := ih (pos/2^ht) (evalWithAnswerFn h (verifyTreeM false l
        (pos/2^ht) (pos%2^ht) ht (fun ci => if hi : ci < HT_L then (digits ⟨ci,hi⟩).val else 0)
        (sliceNodes nodes (htSigBase l) HT_L) (sliceNodes nodes (htSigBase l+HT_L) ht))) (by omega)
      have height : ht = if rem+1 ≥ 4 then 9 else 8 := by
        dsimp only [ht,l,htHeight,D_LAYERS]
        unfold D_LAYERS at bounded
        split_ifs <;> omega
      calc
        _ ≤ 8 + ((HT_V+6+ht) + (517*rem + (if rem=5 then 2 else if rem=4 then 1 else 0))) :=
          Nat.add_le_add cost (Nat.add_le_add_left lower _)
        _ ≤ _ := by
          rw [height]
          simp only [HT_V,D_LAYERS] at bounded ⊢
          split_ifs <;> omega

/-- Maximum over every public input and every oracle, including all early returns. -/
theorem expand_blocks (h : Hash) (msg : Message) (pk : PublicKey) (s : Short) :
    compBlocks h (expand msg pk s) ≤ 2827 := by
  unfold expand
  cases decoded : decodeSig (baseWire s) with
  | none => simp
  | some p =>
    dsimp only
    rw [compBlocks_bind]
    let q := fun c => wireHMsg c p.r msg
    have first := search_blocks_le h q decodeHMsg (fun _ => blocks_wireHMsg ..) 8 p.ctrFts.toNat
    cases found : evalWithAnswerFn h (searchLoop q decodeHMsg 8 p.ctrFts.toNat) with
    | none => simp only [compBlocks_pure, Nat.add_zero]; exact first.trans (by decide)
    | some result =>
      rcases result with ⟨f,pos,coords⟩
      dsimp only
      rw [compBlocks_bind, compBlocks_bind, compBlocks_hQuery, blocks_wireForestRoot,
        evalWithAnswerFn_hQuery, compBlocks_bind, forest_blocks h _ _ _ _ _ le_rfl]
      have last := collectHt_blocks h p.nodes p.ctrsHt D_LAYERS pos.toNat
        (ansNode (h (wireForestRoot pos.toNat (evalWithAnswerFn h (verifyWctLoop pos.toNat coords p.nodes WCT_K []))))) le_rfl
      dsimp only [q] at first
      generalize evalWithAnswerFn h (collectHt ..) = outcome
      cases outcome with
      | none =>
        simp only [compBlocks_pure, Nat.add_zero]
        norm_num [D_LAYERS,WCT_K] at last ⊢
        omega
      | some result =>
        rcases result with ⟨top,cs⟩
        dsimp only
        by_cases ok : nodeLo top = pk <;> simp only [ok, ↓reduceIte, compBlocks_pure, Nat.add_zero]
          <;> norm_num [D_LAYERS,WCT_K] at last ⊢ <;> omega

theorem grouped_compression_limit :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * 2827 ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * 3449 := by decide

end ShrincsGolfCandidate.Wct5.GroupedBudget
