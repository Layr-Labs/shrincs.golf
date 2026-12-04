import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestStages
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
set_option maxHeartbeats 150000
set_option maxRecDepth 2500
attribute [local irreducible] forestSign owners guardedRow merkle forestMiddle plantRef
theorem forest_eq (w : Words) (base : Hash) (sk : SecretKey) (t : SampleTape.Fields) :
    run (plantRef (Frames.seed sk) w base) (forestSign sk t)=
      (Frames.asWide (loNode (w (.outer (BitVec.ofNat 64 t.1.val) 0 5))),wires w t) := by
  let h:=plantRef (Frames.seed sk) w base
  let p:=SampleTape.terminalRow t
  let start:=run h (owners sk (Fin.last 10) p 256 none)
  let state:=run h ((List.finRange 10).reverse.foldlM (forestMiddle sk t) start)
  let i:=initialSlot t
  let tree:=run h (merkle 6 0 (BitVec.ofNat 64 t.1.val) 0 6 i state.1)
  have form : run h (forestSign sk t)=(tree.1,state.2++tree.2) := by
    simp only [run,forestSign,evalWithAnswerFn_bind,evalWithAnswerFn_pure];rfl
  have term:=owners_eq w base sk .terminal p 256 p.owner.addr_lt none True.intro
  have init : rootsAt w t.1 10 start.1 := fun o ho=>(term.1 o ho).trans (root_agrees w t.1 .terminal o)
  have go:=descendAppend h (forestMiddle sk t) (rootsAt w t.1) (middleLabels w t)
    (middle_state w base sk t) 10 (le_refl _) start init
  rw [stages_all] at go
  have leaf (k : Nat) (hk:k<64) : state.1 k=outerNode w t.1 0 k := by
    let ix : Fin 64:=⟨k,hk⟩
    have eq:=go.1 (ownerOf ix) (by rw [owner_addr];exact hk)
    rw [owner_addr] at eq
    have dest : rootLabel w t.1 0 (ownerOf ix)=outerNode w t.1 0 k := by
      simp only [rootLabel,outerNode,outerSite,if_true,Nat.mod_eq_of_lt hk];rfl
    exact eq.trans dest
  have cr:=crown_eq w h (plant_gates (Frames.seed sk) w base) t.1 i state.1 leaf
  change tree=(_,_) at cr
  change run h _=_
  rw [form,cr]
  unfold wires
  change (_,state.2++_)=(_,_)
  rw [show state.2=start.2++_ from go.2,show start.2=rowLabels w t .terminal from term.2]

end ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest.forest_eq
