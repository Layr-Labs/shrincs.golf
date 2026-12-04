import ShrincsGolfCandidate.Sparse2928.Proof.SparseForestRounds

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem forest_replays (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) :
    let output:=run h (forestSign sk t)
    output.2.length=60 ∧ ∀ p : Wire.Decoded,
      (∀ k : Fin 60,atSlot p k.val=output.2.getD k.val zero) →
      run h (forest t p)=output.1 := by
  let r:=SampleTape.terminalRow t
  let start:=run h (owners sk (Fin.last 10) r 256 none)
  let all:=(List.finRange 10).reverse
  let state:=run h (all.foldlM (forestMiddle sk t) start)
  let i:=(routeOwner t 0).addr
  let addr:=BitVec.ofNat 64 t.1.val
  let tree:=run h (merkle 6 0 addr 0 6 i state.1)
  have small : i<2^6 := by
    change t.2.1.1.val*16+t.2.1.2.val<64
    have := t.2.1.1.isLt; have := t.2.1.2.isLt; omega
  have answer : run h (forestSign sk t)=(tree.1,state.2++tree.2) := by
    simp only [run,forestSign,evalWithAnswerFn_bind,evalWithAnswerFn_pure];rfl
  have terminal:=owner_check h sk (Fin.last 10) r 256 r.owner.addr_lt none
  change start.2.length=4 ∧ _ at terminal
  obtain ⟨more,len,split,pass⟩:=middle_rounds h sk t 10 (le_refl _) start
  rw [stages_all] at split pass
  change state.2=start.2++more at split
  have bound : state.2.length=54 := by rw [split,List.length_append,terminal.1,len]
  have mt:=eval_merkle h 6 0 addr 0 6 i state.1 small
  change tree.2.length=6 ∧ _ at mt
  rw [answer]
  simp only
  refine ⟨by rw [List.length_append,bound,mt.1],?_⟩
  intro p given
  have fg (k : Nat) (hk:k<54) : atSlot p k=state.2.getD k zero := by
    have e:=given ⟨k,by omega⟩
    change atSlot p k=(state.2++tree.2).getD k zero at e
    rwa [List.getD_append _ _ _ _ (by omega)] at e
  have first (j : Fin (terminalShape.depth+1)) :
      p.nodes ⟨j.val,by have:=j.isLt;change j.val<4 at this;omega⟩=start.2.getD j.val zero := by
    have jsize : j.val<4 := j.isLt
    have e:=fg j.val (by omega)
    rw [split,List.getD_append _ _ _ _ (by omega)] at e
    exact (show atSlot p j.val=_ from dif_pos (by omega)).symm.trans e
  have middle (k : Nat) (hk:k<more.length) : atSlot p (4+5*(10-10)+k)=more.getD k zero := by
    have e:=fg (4+k) (by omega)
    rw [split,List.getD_append_right _ _ _ _ (by omega),terminal.1,show 4+k-4=k by omega] at e
    exact e
  have am:=pass p middle
  have root:=terminal.2 _ first
  change run h (row (Fin.last 10) r _ none)=start.1 r.owner.addr at root
  change run h (all.foldlM (middleVerify t p) (start.1 r.owner.addr))=state.1 i at am
  let sibling (k : Nat):=atSlot p (54+k)
  have same (k : Nat) (hk:k<tree.2.length) : sibling k=tree.2.getD k zero := by
    have e:=given ⟨54+k,by omega⟩
    change atSlot p (54+k)=(state.2++tree.2).getD (54+k) zero at e
    rwa [List.getD_append_right _ _ _ _ (by omega),bound,show 54+k-54=k by omega] at e
  have auth:=auth_climb h 6 0 addr 0 i (state.1 i) tree.2 sibling same
  rw [mt.1,mt.2] at auth
  simp only [run,forest,evalWithAnswerFn_bind]
  let round := fun (x : Label) (j : Fin 6) => parent 6 0 (i/2^j.val) j.val addr x (p.nodes ⟨54+j.val,by omega⟩)
  change run h ((List.finRange 6).foldlM round (run h (all.foldlM (middleVerify t p) (run h (row (Fin.last 10) r _ none)))))=tree.1
  rw [root,am,←auth]
  unfold authPath
  have er : round=fun (x : Label) (j : Fin 6) => parent 6 0 (i/2^j.val) (0+j.val) addr x (sibling j.val) := by
    funext x j
    simp only [round,Nat.zero_add,sibling,atSlot,extend,dif_pos (show 54+j.val<180 by omega)]
  rw [er]

end ShrincsGolfCandidate.Sparse2928.PublicSign
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.forest_replays
