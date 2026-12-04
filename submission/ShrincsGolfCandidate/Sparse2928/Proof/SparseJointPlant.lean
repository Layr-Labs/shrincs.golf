import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerPublicRef
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperOverlay
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests V3.SparseBlindGame
set_option maxHeartbeats 850000
set_option maxRecDepth 8500
abbrev LowerWords := V3.SecPlanting.Words LowerSecurity.Site
abbrev UpperWords := V3.SecPlanting.Words UpperSecurity.Site

theorem plant_exclusive (keyL keyU : Node) (q : Query) (l : V3.SecBlindGame.Frame LowerSecurity.Site)
    (present : LowerSecurity.plantDecode keyL q=some l) : UpperSecurity.plantDecode keyU q=none := by
  obtain ⟨g,rfl,_,_⟩:=LowerSecurity.plant_spec keyL q l present
  have out:=LowerSecurity.full_disjoint _ _ (g.output keyL)
  cases v:UpperSecurity.plantDecode keyU (g.query keyL) with
  | none=>rfl
  | some f=>
    obtain ⟨a,eq,_,_⟩:=UpperSecurity.plant_spec keyU (g.query keyL) f v
    rw [←eq,a.output] at out
    cases out

theorem commute (keyL keyU : Node) (l : LowerWords) (u : UpperWords) (base : Hash) :
    UpperSecurity.plantRef keyU u (LowerSecurity.plantRef keyL l base)=
    LowerSecurity.plantRef keyL l (UpperSecurity.plantRef keyU u base) := by
  funext q
  cases hl:LowerSecurity.plantDecode keyL q with
  | none=>cases hu:UpperSecurity.plantDecode keyU q <;>
    simp only [UpperSecurity.plantRef,LowerSecurity.plantRef,V3.SecBlindGame.reference,hl,hu]
  | some f=>
    have hu:=plant_exclusive keyL keyU q f hl
    simp only [UpperSecurity.plantRef,LowerSecurity.plantRef,V3.SecBlindGame.reference,hl,hu]

noncomputable def hybrid (key : Node) (l : LowerWords) (u : UpperWords) (base : Hash) :=
  UpperSecurity.plantRef key u (LowerSecurity.plantRef key l base)

theorem hybrid_lower (key : Node) (l : LowerWords) (u : UpperWords) (base : Hash) :
    hybrid key l u base=LowerSecurity.plantRef key l (UpperSecurity.plantRef key u base) := commute key key l u base

theorem uniform (key : Node) (E : Finset Query) (inside : UpperSecurity.plantFootprint⊆E)
    {A : Type} (observe : Hash→ProbComp A) :
    𝒮[(($ᵗ V3.SecPlanting.Words E) >>= fun z=>observe (V3.SecTransfer.extend E ∅ z))]=
      𝒮[(do
        let u←$ᵗ UpperWords
        let l←$ᵗ LowerWords
        let z←$ᵗ V3.SecPlanting.Words E
        observe (hybrid key l u (V3.SecTransfer.extend E ∅ z)))] := by
  have outer : 𝒮[(($ᵗ V3.SecPlanting.Words E) >>= fun z=>observe (V3.SecTransfer.extend E ∅ z))]=
      𝒮[(do
        let u←$ᵗ UpperWords
        let z←$ᵗ V3.SecPlanting.Words E
        observe (UpperSecurity.plantRef key u (V3.SecTransfer.extend E ∅ z)))] := by
    simp_rw [UpperSecurity.plant_reference key E inside]
    exact (UpperSecurity.plantCircuit key E).overlay_draw_bind _
  rw [outer,evalSPMF_bind,evalSPMF_bind]
  apply congrArg (fun f=>𝒮[($ᵗ UpperWords)] >>= f)
  funext u
  change 𝒮[(($ᵗ V3.SecPlanting.Words E) >>= fun z=>observe (UpperSecurity.plantRef key u (V3.SecTransfer.extend E ∅ z)))]=_
  simp only [hybrid]
  simp_rw [LowerSecurity.plant_reference key E inside]
  exact (LowerSecurity.plantCircuit key E).overlay_draw_bind _
end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.uniform
