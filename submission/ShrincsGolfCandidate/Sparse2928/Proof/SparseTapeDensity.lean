import ShrincsGolfCandidate.Sparse2928.Proof.SparseCompletedField

namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.SparseAdvance
open scoped ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable sampleFields
set_option maxHeartbeats 190000
set_option maxRecDepth 6800

theorem route_mono {I J : Type} (prior : I→Fields) (next : J→Fields)
    (cover : ∀i,∃j,next j=prior i) (t : Fields) (old : registeredRoute prior t) : registeredRoute next t := by
  constructor
  · intro s j
    obtain ⟨i,hi⟩:=old.1 s j
    obtain ⟨k,eq⟩:=cover i
    exact ⟨k,eq ▸ hi⟩
  · intro j
    obtain ⟨i,hi⟩:=old.2 j
    obtain ⟨k,eq⟩:=cover i
    exact ⟨k,eq ▸ hi⟩

def listed (hist : List Fields) (ans : BitVec 256) : Prop :=
  ∃ t,decode ans=some t ∧ registeredRoute (fun v : {v // v∈hist}=>v.val) t

noncomputable def density (hist : List Fields) : ENNReal := Pr[listed hist | $ᵗ BitVec 256]

theorem list_mono {a b : List Fields} (sub : a⊆b) (x : BitVec 256) (old : listed a x) : listed b x := by
  obtain ⟨t,eq,covered⟩:=old
  refine ⟨t,eq,route_mono _ _ ?_ t covered⟩
  intro i
  exact ⟨⟨i.val,sub i.property⟩,rfl⟩

theorem density_mono {a b : List Fields} (sub : a⊆b) : density a≤density b :=
  probEvent_mono fun x _ h=>list_mono sub x h

theorem listed_full (f : Fin life→Fields) (x : BitVec 256) : listed (List.ofFn f) x ↔ paid f x := by
  constructor
  · rintro ⟨t,eq,covered⟩
    refine ⟨t,eq,route_mono _ _ ?_ t covered⟩
    intro i;exact List.mem_ofFn.mp i.property
  · rintro ⟨t,eq,covered⟩
    refine ⟨t,eq,route_mono _ _ ?_ t covered⟩
    intro i;exact ⟨⟨f i,List.mem_ofFn.mpr ⟨i,rfl⟩⟩,rfl⟩

theorem mean_uniform_list : expectedValue (List.ofFn <$> ($ᵗ (Fin life→Fields))) density ≤ V3.BlindCore.risk := by
  rw [expectedValue_map]
  apply le_trans _ fresh_density
  apply expectedValue_mono
  intro f
  exact probEvent_mono fun x _ hx=>(listed_full f x).mp hx

noncomputable def signingHistory : List Row→List Fields := List.filterMap acceptedField

theorem history_subset (pairs : List (Row × Fields)) :
    signingHistory (pairs.map Prod.fst) ⊆ pairs.map (fun p=>completedField p.1 p.2) := by
  intro x hx
  obtain ⟨r,hr,accept⟩:=List.mem_filterMap.mp hx
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
  refine List.mem_map.mpr ⟨p,hp,?_⟩
  simp only [completedField,accept,Option.getD_some]

theorem mean_physical_tape :
    expectedValue (V3.SparseAdvance.sample life) (density ∘ signingHistory) ≤ V3.BlindCore.risk := by
  let tape:=V3.SecFinish.sampleList ($ᵗ (Row × Fields)) life
  have rowLaw : 𝒮[(Prod.fst : Row × Fields → Row) <$> ($ᵗ (Row × Fields))] =
      𝒮[V3.SparseAdvance.draw] := by
    rw [evalSPMF_map_fst_uniformSample_prod,V3.SecPlanting.Circuit.uniform_product]
    rfl
  have eq (k : Nat) : V3.SecFinish.sampleList V3.SparseAdvance.draw k=V3.SparseAdvance.sample k := by
    induction k with
    | zero=>rfl
    | succ n ih=>simp only [V3.SecFinish.sampleList,V3.SparseAdvance.sample,ih]
  have bare : 𝒮[List.map Prod.fst <$> tape]=𝒮[V3.SparseAdvance.sample life]:=by
    rw [←eq]
    exact V3.SecFinish.sampleList_map _ _ _ rowLaw life
  have fields : 𝒮[List.map (fun p : Row × Fields=>completedField p.1 p.2) <$> tape]=
      𝒮[List.ofFn <$> ($ᵗ (Fin life→Fields))]:=
    (V3.SecFinish.sampleList_map _ _ _ completedField_uniform life).trans (V3.SecFinish.uniformList life)
  have swapMean {α : Type} (p q : ProbComp α) (law : 𝒮[p]=𝒮[q]) (f : α→ENNReal) :
      expectedValue p f=expectedValue q f := by simp only [expectedValue,probOutput_def,law]
  rw [←swapMean _ _ bare,expectedValue_map]
  refine (expectedValue_mono _ (fun rows=>density_mono (history_subset rows))).trans ?_
  rw [←expectedValue_map,swapMean _ _ fields]
  exact mean_uniform_list

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.mean_physical_tape
