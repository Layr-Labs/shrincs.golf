import ShrincsGolfCandidate.ShrincsSecurityOccupancyTape
import VCVio.EvalDist.IndepProduct

/-! Factorial moments for the number of positions occupied at least j times.
The samples used here are precisely the candidate's independent digest tape. -/
namespace ShrincsGolfCandidate.ShrincsSecurityOccupancyJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage ShrincsSecurityOccupancyTape
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false

abbrev vec (n : Nat) := Fin.mOfFn n fun _ => ($ᵗ Fields : ProbComp Fields)

theorem vector_law (n : Nat) : sample n = List.ofFn <$> vec n := by
  induction n with
  | zero => simp [sample,vec,Fin.mOfFn]
  | succ n ih =>
    simp only [sample,ih,vec,Fin.mOfFn,map_bind,map_pure,bind_map_left,List.ofFn_cons]

def visits {n : Nat} (v : Fin n → Fields) (p : Position) := Finset.univ.filter fun i => (v i).1 = p

theorem visits_length {n : Nat} (v : Fin n → Fields) (p : Position) :
    (atPosition (List.ofFn v) p).length = (visits v p).card := by
  induction n with
  | zero => simp [atPosition,visits]
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [visits, Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_succ]
    have ht := ih (fun i => v i.succ)
    simp only [visits,Finset.card_eq_sum_ones,Finset.sum_filter] at ht
    by_cases h : (v 0).1=p <;> simp [atPosition,h,Nat.add_comm] at ht ⊢ <;> exact ht

private theorem one_position (p : Position) :
    Pr[fun f : Fields => f.1 = p | ($ᵗ Fields)] = ((2 : ENNReal)^45)⁻¹ := by
  trans Pr[(· = p) | Prod.fst <$> ($ᵗ Fields)]
  · simpa only [Function.comp_def] using (probEvent_map ($ᵗ Fields) Prod.fst (· = p)).symm
  rw [probEvent_eq_eq_probOutput,probOutput_def,evalSPMF_map_fst_uniformSample_prod]
  change Pr[= p | $ᵗ Position] = _
  norm_num [probOutput_uniformSample,Position]

private theorem forced {n : Nat} (ix : Finset (Fin n)) (atIx : Fin n → Position) :
    Pr[fun v => ∀ i, i ∈ ix → (v i).1 = atIx i | vec n] = (((2:ENNReal)^45)⁻¹)^ix.card := by
  rw [probEvent_forall_coord_mOfFn n (fun _ => ($ᵗ Fields)) (fun i f => i∈ix → f.1=atIx i)]
  have he (i : Fin n) : Pr[(fun f : Fields => i ∈ ix → f.1=atIx i) | ($ᵗ Fields)] =
      if i ∈ ix then ((2:ENNReal)^45)⁻¹ else 1 := by
    by_cases h : i ∈ ix
    · simp only [h,true_implies,if_true,one_position]
    · simp only [h,false_implies,if_false,probEvent_True_eq_sub,probFailure_eq_zero,tsub_zero]
  simp only [he,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

private def assigned {n : Nat} {s : Finset Position} (w : s → Finset (Fin n)) (v : Fin n → Fields) :=
  ∀ p : s, ∀ i ∈ w p, (v i).1 = p.val

private theorem witness {n j : Nat} {s : Finset Position} (w : s → Finset (Fin n))
    (sizes : ∀ p, (w p).card = j) :
    Pr[assigned w | vec n] ≤ (((2 : ENNReal)^45)⁻¹)^(s.card*j) := by
  classical
  let ids := Finset.univ.biUnion w
  by_cases disj : ((Finset.univ : Finset s) : Set s).PairwiseDisjoint w
  · have hc : ids.card = s.card*j := by
      rw [show ids = Finset.univ.biUnion w by rfl, Finset.card_biUnion disj]
      simp [sizes]
    let chosen (i : Fin n) : Position := if hi : i∈ids then
      ((Finset.mem_biUnion.mp hi).choose : s).val else (0,0)
    refine (probEvent_mono'' (q:=fun v => ∀ i, i∈ids → (v i).1=chosen i) ?_).trans_eq ?_
    · intro v hv i hi
      simp only [chosen,dif_pos hi]
      exact hv _ i (Finset.mem_biUnion.mp hi).choose_spec.2
    · rw [forced,hc]
  · have noMatch (v : Fin n → Fields) : ¬assigned w v := by
      intro hm
      apply disj
      intro p hp q hq hne
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact hne (Subtype.ext ((hm p i hi).symm.trans (hm q i hj)))
    rw [probEvent_eq_zero (fun v _ => noMatch v)]
    exact zero_le

/-- All positions of a fixed set seeing j visits requires disjoint rows.
Each position has at most choose(n,j) possible sets of those rows. -/
theorem simultaneous {n j : Nat} (s : Finset Position) :
    Pr[(fun v => ∀ p : s, j ≤ (visits v p.val).card) | vec n] ≤
      (n.choose j : ENNReal)^s.card * ((((2 : ENNReal)^45)⁻¹)^(s.card*j)) := by
  classical
  let witnesses := Fintype.piFinset fun _ : s => Finset.univ.powersetCard j (α:=Fin n)
  refine (probEvent_mono'' (q:=fun v => ∃ w ∈ witnesses, assigned w v) ?_).trans ?_
  · intro v hv
    choose ww sub card using fun p => Finset.exists_subset_card_eq (hv p)
    refine ⟨ww, Fintype.mem_piFinset.mpr (fun p => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card p⟩), ?_⟩
    exact fun p i hi => (Finset.mem_filter.mp (sub p hi)).2
  · refine (probEvent_exists_finset_le_sum witnesses _ assigned).trans ((Finset.sum_le_sum (g:=fun _ => (((2 : ENNReal)^45)⁻¹)^(s.card*j)) ?_).trans_eq ?_)
    · intro w hw
      exact witness w (fun p => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hw p)).2)
    · simp [witnesses,Fintype.card_piFinset,Finset.card_powersetCard,nsmul_eq_mul]

def bins (j : Nat) (h : History) : Finset Position := Finset.univ.filter fun p => j ≤ (atPosition h p).length

private theorem count_sets {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P] (k : Nat) :
    (((Finset.univ.filter P).card.choose k : Nat) : ENNReal) =
      ∑ s ∈ (Finset.univ : Finset α).powersetCard k, if (∀ p : s, P p.val) then 1 else 0 := by
  classical
  have filt : ((Finset.univ : Finset α).powersetCard k).filter (fun (s : Finset α) => ∀ p : s, P p.val) =
      (Finset.univ.filter P).powersetCard k := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and]
    constructor
    · rintro ⟨hk,hp⟩
      exact ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,hp ⟨x,hx⟩⟩,hk⟩
    · rintro ⟨hs,hk⟩
      exact ⟨hk,fun x => (Finset.mem_filter.mp (hs x.property)).2⟩
  rw [Finset.sum_boole,filt,Finset.card_powersetCard]

private theorem set_size {α : Type} [Fintype α] [DecidableEq α] {k : Nat} (s : Finset α)
    (hs : s ∈ (Finset.univ : Finset α).powersetCard k) : s.card = k := (Finset.mem_powersetCard.mp hs).2

theorem factorial_moment (n j k : Nat) :
    expectedValue (sample n) (fun h => ((bins j h).card.choose k : ENNReal)) ≤
      ((2^45 : Nat).choose k : ENNReal) * (n.choose j : ENNReal)^k * (((2 : ENNReal)^45)⁻¹)^(k*j) := by
  let sets := (Finset.univ : Finset Position).powersetCard k
  have count (h : History) : ((bins j h).card.choose k : ENNReal) =
      ∑ s ∈ sets, if (∀ p : s, j ≤ (atPosition h p.val).length) then 1 else 0 := by
    exact count_sets (fun p : Position => j ≤ (atPosition h p).length) k
  simp only [count,expectedValue_finsetSum,expectedValue_ite_one]
  refine (Finset.sum_le_sum (s:=sets) (g:=fun _ => (n.choose j : ENNReal)^k * (((2 : ENNReal)^45)⁻¹)^(k*j)) ?_).trans_eq ?_
  · intro s hs
    rw [vector_law,probEvent_map]
    simp only [Function.comp_def,visits_length]
    dsimp only [sets] at hs
    rw [Finset.mem_powersetCard] at hs
    have hk := hs.2
    have joint := simultaneous (n:=n) (j:=j) s
    rw [hk] at joint
    exact joint
  · simp [sets,Finset.card_powersetCard,Position,nsmul_eq_mul,mul_assoc]

end ShrincsGolfCandidate.ShrincsSecurityOccupancyJoint
#print axioms ShrincsGolfCandidate.ShrincsSecurityOccupancyJoint.factorial_moment
