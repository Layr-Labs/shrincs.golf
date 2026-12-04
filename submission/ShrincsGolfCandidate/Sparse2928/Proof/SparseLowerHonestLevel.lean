import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestNodes
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestFolds

namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

theorem node_start (w : Words) (r : RowRef) (addr : Word) (j : Fin r.shape.depth) (i : Nat) :
    rowNode w r addr (j.val+1) i=atChain w r addr i j.castSucc 0 := by
  simp only [rowNode,atChain,chainAt,if_true,Fin.val_castSucc,if_neg (Nat.ne_of_lt j.isLt)]
  by_cases last:j.val+1=r.shape.depth <;> simp only [last,if_true,if_false,Nat.add_one_ne_zero,and_false,j4]

theorem local_node (w : Words) (h : Hash) (pl : IsPlanted h w) (r : RowRef) (addr : Word) (j : Fin r.shape.depth)
    (i : Fin (2^j.val)) :
    let tip:=fun n=>loNode129 (w (endpoint r addr (i16 n) j.castSucc))
    run h (parent 5 r.number (2*i.val) j addr (tip (2*i.val)) (tip (2*i.val+1)))=rowNode w r addr j i := by
  dsimp only
  have hj:j.val<4:=lt_of_lt_of_le j.isLt (row_depth r).2
  have hi:i.val<8:=lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j.val≤3))
  let p : Fin 8:=⟨i.val,hi⟩
  let x:=loNode129 (w (endpoint r addr (localLeft p) j.castSucc))
  let y:=loNode129 (w (endpoint r addr (localRight p) j.castSucc))
  let g:=Physical.localTree r addr p j x y
  have e:=pl g i.isLt (by
    intro z m;change z∈[_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact UpperSecurity.wide_answer _)
  have left:i16 (2*i.val)=localLeft p:=Fin.ext (Nat.mod_eq_of_lt (by omega))
  have right:i16 (2*i.val+1)=localRight p:=Fin.ext (Nat.mod_eq_of_lt (by omega))
  have cur:i16 i.val=⟨p.val,by omega⟩:=Fin.ext (Nat.mod_eq_of_lt (by omega))
  simp only [run,parent,ordered,Nat.mul_mod_right,if_true,Nat.mul_div_cancel_left _ (by decide : 0<2),
    evalWithAnswerFn_bind,eval_queryH,evalWithAnswerFn_pure,left,right,show ¬(5:Nat)=2 by decide,show ¬(5:Nat)=6 by decide,true_and,false_or, rowNode,if_neg (Nat.ne_of_lt j.isLt),cur]
  change (if r.number.val=0 ∧ j.val=0 then Frames.asWide (loNode (h g.query))
      else loNode129 (h g.query))=_
  rw [e];rfl

def guardOpen (w : Words) (r : RowRef) (p : OpenRow r.shape) (o : Owner) (n : Nat) : Label :=
  let j : Coordinate r.shape:=⟨n%(r.shape.depth+1),Nat.mod_lt _ (by omega)⟩
  let k:=if n=r.shape.depth then p.edge.val else (p.edge.val/2^(r.shape.depth-1-n))^^^1
  atChain w r (domain p.pos o) k j (r.shape.caps j-p.word.val j)

theorem level_eq (w : Words) (h : Hash) (pl : IsPlanted h w) (r : RowRef) (p : OpenRow r.shape)
    (o : Owner) (j : Fin r.shape.depth) (a : Table × List Label)
    (source : ∀i<2^(j.val+1),a.1 i=rowNode w r (domain p.pos o) (j.val+1) i) :
    let z:=run h (guardLevel r.number p o.addr a j)
    (∀i<2^j.val,z.1 i=rowNode w r (domain p.pos o) j.val i) ∧ z.2=guardOpen w r p o j.val::a.2 := by
  let addr:=domain p.pos o
  let cap:=r.shape.caps j.castSucc
  let dig:=p.word.val j.castSucc
  let count:=2^(j.val+1)
  let tip (i : Nat):=loNode129 (w (endpoint r addr (i16 i) j.castSucc))
  let opening (i : Nat):=atChain w r addr i j.castSucc (cap-dig)
  have hi (i : Fin count) : i.val<16:=lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide : 0<2)
    (le_trans j.isLt (row_depth r).2))
  have exp (i : Fin count) : run h (expose 3 r.number i.val j.val addr (a.1 i.val) cap dig)=(tip i.val,opening i.val) := by
    let v : Fin 16:=⟨i.val,hi i⟩
    have eq:i16 i.val=v := Fin.ext (Nat.mod_eq_of_lt (hi i))
    have ix : ProperIndex r j.castSucc v := by simp only [ProperIndex,Fin.val_castSucc,if_neg (Nat.ne_of_lt j.isLt)];exact i.isLt
    have start:= (source i.val i.isLt).trans (node_start w r addr j i.val)
    simp only [atChain,eq] at start
    have ex:=expose_eq w h pl r addr v j.castSucc ix _ start dig
    simp only [tip,opening,atChain,eq];exact ex
  let tips:=extend zero (n:=count) (fun k=>tip k.val)
  let opens:=extend zero (n:=count) (fun k=>opening k.val)
  let parents:=fun i : Fin (2^j.val)=>run h (parent 5 r.number (2*i.val) j.val addr (tips (2*i.val)) (tips (2*i.val+1)))
  let ix := p.edge.val/2^(r.shape.depth-1-j.val)
  have eq : run h (guardLevel r.number p o.addr a j)=(extend zero parents,opens (ix^^^1)::a.2) := by
    simp only [run,guardLevel,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
    have direct (i : Fin count) : evalWithAnswerFn h (expose 3 r.number i.val j.val (BitVec.ofNat 64 (p.pos.val+2^48*o.addr))
      (a.1 i.val) (r.shape.caps j.castSucc) (p.word.val j.castSucc))=(tip i.val,opening i.val):= exp i
    simp only [direct];rfl
  rw [eq]
  constructor
  · intro i lim
    have b:2*i+1<count:=by dsimp [count];rw [pow_succ];omega
    change extend zero parents i=_
    rw [extend,dif_pos lim]
    change run h (parent 5 r.number (2*i) j.val addr (tips (2*i)) (tips (2*i+1)))=_
    rw [show tips (2*i)=tip (2*i) from dif_pos (by omega),show tips (2*i+1)=tip (2*i+1) from dif_pos b]
    exact local_node w h pl r addr j ⟨i,lim⟩
  · have b:ix<count := by
      have q:=row_index_lt p (j.val+1) j.isLt
      simpa only [rowIndex,ix,count,show r.shape.depth-1-j.val=r.shape.depth-(j.val+1) by omega] using q
    have bound:ix^^^1<count:=xor_bound b
    change opens (ix^^^1)::_= _
    rw [show opens (ix^^^1)=opening (ix^^^1) from dif_pos bound]
    simp only [guardOpen,Nat.mod_eq_of_lt (show j.val<r.shape.depth+1 by omega),if_neg (Nat.ne_of_lt j.isLt)]
    rfl

end ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
