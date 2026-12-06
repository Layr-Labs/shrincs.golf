import ShrincsGolfCandidate.Caps2833.Security.PlantScheme
import ShrincsGolfCandidate.Caps2833.Forest.PublicFields
import ShrincsGolfCandidate.Caps2833.Security.LabelTreeRead
import ShrincsGolfCandidate.Caps2833.Security.PhysicalLabels

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open F5Caps2833.PublicOracle ShrincsGolf ForestRecipe Logical PacketWords F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem kind_of_candidate (a:Address) (n:Node) (selected:candidate a=some n) :
  a.1.toNat%256=4 ∨ a.1.toNat%256=8 ∨ a.1.toNat%256=12 ∨ a.1.toNat%256=16 ∨ a.1.toNat%256=20 := by
  by_contra absent
  push Not at absent
  cases hp:positionOf a.2.toNat with
  | none=>simp [candidate,hp] at selected
  | some p=>
    simp only [candidate,hp,Option.bind_some,if_neg absent.2.2.2.2] at selected
    split at selected
    next hr=>
      by_cases good:a.1.toNat/4096%256<Forest.nOwners (Forest.canonical p) ⟨_,hr⟩
      · simp only [guard,good,if_true,pure,SeqRight.seqRight,Bind.bind,Option.bind] at selected
        split at selected <;>simp_all
      · simp [guard,good] at selected
    next=>contradiction

/-- All rank-checked forest nodes, including every chronologically selected opening,
have the planted raw value at the exact physical SHA frame. -/
theorem forest_fixed (E:Finset Query) (all:structuredQueries⊆E) (f:Family) (g:Words Address) (base:Words E) :
  Fixed (schemeHash E f g base) (guards f) g := by
  intro a q emitted
  cases node:checkedNode rank a with
  | none=>simp [requestFor,node] at emitted
  | some n=>
    simp only [requestFor,node,Option.map_some,Option.some.injEq] at emitted
    subst q
    obtain ⟨hdr,xp,yp⟩:=checked rank a n node
    have ca : candidate a=some n := by
      cases c:candidate a with
      | none=>simp [checkedNode,c,filterNode] at node
      | some v=>
        simp only [checkedNode,c,filterNode] at node
        split at node
        next=>exact node
        next=>contradiction
    have kinds:=kind_of_candidate a n ca
    have kind : forestKind (a.1.toNat%256)=true:=by rcases kinds with k|k|k|k|k <;>rw [k] <;>decide
    have ch:a.1.toNat%256≠24:=by omega
    have lf:a.1.toNat%256≠28:=by omega
    have me:a.1.toNat%256≠32:=by omega
    have pred (i) (hi:rank i<rank a): earlier g a i=g i := if_pos hi
    have same : n.query (guards f) (earlier g a)=n.query (guards f) g:=by
      unfold Node.query
      rw [Input.causal rank (guards f) (earlier g a) g a pred n.x xp,Input.causal rank (guards f) (earlier g a) g a pred n.y yp]
    apply read_at E (labelStart f) (schemeForest f) g base a (n.query (guards f) g)
    · apply all;apply (mem_structuredQueries _).2
      unfold Node.query Forest.nodeQuery;split <;>exact (by decide : 0<7)
    · exact (forest_address ..).trans hdr
    · simp only [publicWire,htWire,fromHeader,if_neg ch,if_neg lf,if_neg me,Option.orElse_none,
        schemeForest,kind,if_true,requestFor,node,Option.map_some,same]

#print axioms forest_fixed
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf OracleComp OracleSpec Logical F5_2871.SecPlanting F5_2871.SecTransfer PacketWords F5Caps2833.PublicOracle
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

abbrev keySite := rowSite 3 0 9 0

/-- The key shown to the adversary depends on the single 128-bit public
projection of the designated top site for every independent packet family. -/
theorem public_key (E:Finset Query) (all:structuredQueries⊆E) (f:Family) (g:Words Address) (base:Words E) :
 evalWithAnswerFn (schemeHash E f g base) (Labelled.publicKey f)=BitVec.ofNat 128 (project 112 (g keySite)) := by
  let h:=schemeHash E f g base
  have root:=scheme_root E all f g base (0,0) 3
  change treeRootWith h (labelStart f) false 3 0=g keySite at root
  simp only [Labelled.publicKey,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  change BitVec.ofNat 128 (project 112 (evalWithAnswerFn h (Labelled.tree (labelStart f) false 3 0 none)).root)=_
  let keyRoot:=Labelled.readRoot h (labelStart f) false (3:Fin 4) 0 none
  exact congrArg (fun x=>BitVec.ofNat 128 (project 112 x)) (keyRoot.trans root)

theorem digest_tag (l lf tree counter:Nat) (child:Dig) :
 (address (digestQuery l lf tree counter child)).1.toNat%256=36 := by
  simp only [address,site,LeafWords.limb,digestQuery,BitVec.toNat_ofNat,LeafWords.R]
  omega

theorem fresh_digest (E:Finset Query) (f:Family) (g:Words Address) (base:Words E) (l lf tree counter:Nat) (child:Dig)
 (hq:digestQuery l lf tree counter child∈E) : schemeHash E f g base (digestQuery l lf tree counter child)=base ⟨_,hq⟩ :=
 unstructured E f g base ⟨_,hq⟩ (by rw [digest_tag];decide) (by rw [digest_tag];decide) (by rw [digest_tag];decide) (by rw [digest_tag];decide)

#print axioms public_key
#print axioms fresh_digest
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end
