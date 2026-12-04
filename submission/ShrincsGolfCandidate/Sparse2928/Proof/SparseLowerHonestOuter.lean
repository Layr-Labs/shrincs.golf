import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestNodes
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestFolds
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

def outerSite (p : Position) (lev i : Nat) : Site :=
  if lev=0 then .localTree 0 (domain p (ownerOf ⟨i%64,Nat.mod_lt _ (by decide)⟩)) 0 0
  else .outer (BitVec.ofNat 64 p.val) ⟨i%32,Nat.mod_lt _ (by decide)⟩ ⟨(lev-1)%6,Nat.mod_lt _ (by decide)⟩
def outerNode (w : Words) (p : Position) (lev i : Nat) : Label:=Frames.asWide (loNode (w (outerSite p lev i)))

theorem outer_site_at (p : Position) (lev : Fin 6) (i : Fin 64) :
    outerSite p lev i=outerAt p i lev := by
  by_cases z:lev.val=0
  · simp only [outerSite,outerAt,z,if_true,Nat.mod_eq_of_lt i.isLt]
  · simp only [outerSite,outerAt,if_neg z,Nat.mod_eq_of_lt (show lev.val-1<6 by omega)]

theorem outer_join (w : Words) (h : Hash) (pl : IsPlanted h w) (pos : Position) (lev n : Nat)
    (height:lev+n+1=6) (p : Nat) (small:p<2^n) :
    run h (parent 6 0 (2*p) lev (BitVec.ofNat 64 pos.val) (outerNode w pos lev (2*p)) (outerNode w pos lev (2*p+1)))=
        outerNode w pos (lev+1) p := by
  have lim:p<32:=lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0<2) (by omega : n≤5))
  let ii : Fin 32:=⟨p,lim⟩
  let j : Fin 6:=⟨lev,by omega⟩
  let x:=loNode (w (outerAt pos (outerLeft ii) j))
  let y:=loNode (w (outerAt pos (outerRight ii) j))
  let g:=Physical.outer pos ii j x y
  have valid : g.admissible := by
    intro nz
    have nlim:n≤4:=by change lev≠0 at nz;omega
    have small':p<16:=lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0<2) nlim)
    change 2*p+1<32;omega
  have hit:=pl g valid (by
    intro z m;change z∈[_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact UpperSecurity.low_answer _)
  have ex : outerNode w pos lev (2*p)=Frames.asWide x :=
    congrArg (fun t=>Frames.asWide (loNode (w t))) (outer_site_at pos j (outerLeft ii))
  have ey : outerNode w pos lev (2*p+1)=Frames.asWide y :=
    congrArg (fun t=>Frames.asWide (loNode (w t))) (outer_site_at pos j (outerRight ii))
  rw [ex,ey]
  simp only [run,parent,ordered,Nat.mul_mod_right,if_true,Nat.mul_div_cancel_left _ (by decide : 0<2),
    evalWithAnswerFn_bind,eval_queryH,evalWithAnswerFn_pure,true_or,or_true]
  change Frames.asWide (loNode (h g.query))=_
  rw [hit]
  simp only [outerNode,outerSite,Nat.add_one_ne_zero,if_false,Nat.add_one_sub_one,
    Nat.mod_eq_of_lt lim,Nat.mod_eq_of_lt (show lev<6 by omega)]
  rfl

theorem crown_eq (w : Words) (h : Hash) (pl : IsPlanted h w) (p : Position) (i : Fin 64) (tab : Table)
    (atLeaf : ∀k<64,tab k=outerNode w p 0 k) :
    run h (merkle 6 0 (BitVec.ofNat 64 p.val) 0 6 i tab)=
      (Frames.asWide (loNode (w (.outer (BitVec.ofNat 64 p.val) 0 5))),pathSlots (outerNode w p) 0 i 6) :=
  merkle_outputs h 6 0 _ _ 6 (outer_join w h pl p) 6 0 i tab rfl i.isLt atLeaf

end ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
