import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperPlanting

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

theorem PlantRow.query_injective (key : Node) : Function.Injective (PlantRow.query key) := by
  intro r s eq
  have tags:= (r.output key).symm.trans ((congrArg decodeSite eq).trans (s.output key))
  cases r with
  | seed l t i j=>
    cases s with
    | seed l' t' i' j'=>
      change some (Site.seed l t i j)=some (Site.seed l' t' i' j') at tags
      obtain ⟨rfl,rfl,rfl,rfl⟩:=Site.seed.inj (Option.some.inj tags)
      rfl
    | gate b=>cases b <;> cases tags
  | gate a=>
    cases s with
    | seed=>cases a <;> cases tags
    | gate b=>exact congrArg PlantRow.gate (UpperSecurity.query_injective eq)

theorem plant_decode_row (key : Node) (r : PlantRow) (ok : r.admissible) :
    plantDecode key (r.query key)=some (legacy r.frame) := by
  classical
  have ex:∃ a : PlantRow,a.query key=r.query key ∧ a.admissible:=⟨r,rfl,ok⟩
  simp only [plantDecode,choosePlant,dif_pos ex,Option.map_some]
  exact congrArg (fun a : PlantRow=>some (legacy a.frame)) (PlantRow.query_injective key ex.choose_spec.1)

noncomputable def plantFootprint : Finset Query := by
  classical
  exact Finset.univ.image (fun w : Bytes (64*(0+1))=> (⟨0,w⟩ : Query)) ∪
    Finset.univ.image (fun w : Bytes (64*(5+1))=> (⟨5,w⟩ : Query))

theorem plant_shape (key : Node) (r : PlantRow) : (r.query key).1=0 ∨ (r.query key).1=5 := by
  cases r with
  | seed=>exact Or.inl rfl
  | gate a=>cases a with
    | step | branch=>exact Or.inl rfl
    | leaf=>exact Or.inr rfl

theorem plant_covers (key : Node) (r : PlantRow) : r.query key∈plantFootprint := by
  classical
  generalize eq:r.query key=q
  have shape:=plant_shape key r
  rw [eq] at shape
  obtain ⟨n,w⟩:=q
  obtain rfl|rfl:=shape
  · apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩

def highTable (w : V3.SecPlanting.Words Site) : HighTable Site:=fun s=>(w s).extractLsb' 129 127

theorem word_split (w : V3.SecPlanting.Words Site) (s : Site) : w s=highTable w s ++ lowTable w s :=
  (V3.BlindCore.splitAnswer.left_inv (w s)).symm

noncomputable def plantRef (key : Node) (w : V3.SecPlanting.Words Site) (r : Hash) : Hash :=
  V3.SecBlindGame.reference (plantDecode key) (lowTable w) (highTable w) r

theorem plant_reference (key : Node) (E : Finset Query) (inside : plantFootprint⊆E)
    (w : V3.SecPlanting.Words Site) (z : V3.SecPlanting.Words E) :
    plantRef key w (V3.SecTransfer.extend E ∅ z)=
      V3.SecTransfer.extend E ∅ ((plantCircuit key E).overlay w z) := by
  apply V3.SecFinalTransfer.referenceHash_eq_programmed
  · intro q outside
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro f hf
    obtain ⟨r,rfl,_,_⟩:=plant_spec key q f hf
    exact outside (inside (plant_covers key r))
  · exact V3.SecFinalTransfer.circuitOfDecoder_lookup E (plantDecode key) inputRank lowTable (plant_law key E) w
  · intro q i f hi hf
    obtain rfl:=V3.SecFinalTransfer.circuitOfDecoder_output E (plantDecode key) inputRank lowTable (plant_law key E) w q i f hi hf
    exact word_split w f.site

/-- Upper seed, link, leaf and branch outputs can be independently sampled
    at their actual keyed and public addresses throughout any finite experiment. -/
theorem planted_hash_uniform (key : Node) (E : Finset Query) (inside : plantFootprint⊆E)
    {α : Type} (observe : Hash→ProbComp α) :
    𝒮[(($ᵗ V3.SecPlanting.Words E) >>= fun z=>observe (V3.SecTransfer.extend E ∅ z))]=
    𝒮[(($ᵗ (V3.SecPlanting.Words Site × V3.SecPlanting.Words E)) >>= fun w=>
      observe (plantRef key w.1 (V3.SecTransfer.extend E ∅ w.2)))] := by
  simp_rw [plant_reference key E inside]
  exact plant_law_uniform key E (fun z=>observe (V3.SecTransfer.extend E ∅ z))

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.planted_hash_uniform
