import ShrincsGolfCandidate.Caps2833.Forest.PublicLabelled
import ShrincsGolfCandidate.Caps2833.Forest.ChainDisclosure

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address F5Caps2833.Occupancy Disclosure ForestReceipt ChainDisclosure
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

/-- The chain input at phase zero, addressed by the semantic disclosure coordinate. -/
def cutSeed (z:Guards) (g:Location→BitVec 256) (a:Slot) :=
  if a.col.val=depth a.row then ((z (canonical a.site) a.row)[a.owner*2^rowDepth a.row+a.idx]?).getD 0
  else treeLabel g a.site a.row a.owner (rowDepth a.row-(a.col.val+1)) a.idx

def cutIndex (r:Fin 12) (c:Fin 5):Nat :=
  if c.val=depth r then offset r else offset r+(guarded r).toNat+c.val

theorem guard_slot (h:Hash) (z:Guards) (g:Location→BitVec 256) (raw:BitVec 256) (d:Decoded) (hit:decode raw=some d)
    (r:Fin 12) (c:Fin 5) (endCol:c.val=depth r) (k:Nat) :
    let a:=cut (receipt d) r c
    value h a (cutSeed z g a) k=chainM (m:=Id) h (flat d.position) (guardTag r (ownerAt d r) (d.leaves r) 0) 24 0
      (((z (canonical d.position) r)[ownerAt d r*2^rowDepth r+d.leaves r]?).getD 0) k :=by
  simp only [value,cutSeed,tag,shift,cut,chosen,endCol,if_true,exact_owner hit,exact_edge hit]
  change chainM (m:=Id) h _ (guardStartTag _ _ _) _ _ _ _=_
  rw [guard_start_eq]
  rfl

theorem sibling_slot (h:Hash) (z:Guards) (g:Location→BitVec 256) (raw:BitVec 256) (d:Decoded) (hit:decode raw=some d)
    (r:Fin 12) (c:Fin 5) (mid:c.val<depth r) (k:Nat) :
    let a:=cut (receipt d) r c
    let n:=rowDepth r-(c.val+1)
    let side:=(d.leaves r>>>n)^^^1
    let o:=ownerAt d r
    value h a (cutSeed z g a) k=chainM (m:=Id) h (flat d.position) (chainTag r o c.val side 0) 28 0 (treeLabel g d.position r o n side) k :=by
  simp only [value,cutSeed,tag,shift,cut,Nat.ne_of_lt mid,if_false,exact_owner hit,ForestReceipt.sibling_cut hit r c mid]
  rw [Nat.add_assoc 12 (256*r.val+4096*ownerAt d r) (c.val*2^20),chain_start_eq]
  rfl

theorem cut_value (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g)
    (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d) (same:∀r,z d r=z (canonical d.position) r)
    (r:Fin 12) (c:Fin 5) (live:ChainDisclosure.active r c) :
    let a:=cut (receipt d) r c
    openAt (materialWith h z d).2 (cutIndex r c)=value h a (cutSeed z g a) (phase d r c) :=by
  dsimp only
  let op:=openAt (materialWith h z d).2
  let next:=(stageWith h z d (11-r.val)).1
  let o:=ownerAt d r
  have limits:=decoded_limits _ _ hit
  have owner:=owner_path d limits.1 limits.2.1 r
  have route:d.route=(canonical d.position).route:=decoded_route raw d hit
  have legal:o<nOwners (canonical d.position) r:=by simpa only[nOwners,route] using owner
  have row:=row_agreeWith h z d raw hit r
  by_cases endCol:c.val=depth r
  · have meets:guarded r=true:=by
      have cert:∀(i:Fin 12)(j:Fin 5),ChainDisclosure.active i j → j.val=depth i→guarded i=true:=by unfold ChainDisclosure.active;decide +kernel
      exact cert r c live endCol
    have ag:=guard_capture h d r next (z d r) op (limits.2.1 r) row
    rw [same r] at ag
    have exactCut:=guard_cut h d r _ op meets ag
    rw [cutIndex,if_pos endCol,guard_slot h z g raw d hit r c endCol]
    change c.val=rowDepth r at endCol
    simpa only [phase,endCol,rowLimit] using exactCut
  · have mid:c.val<depth r:=by
      have chk:∀(i:Fin 12)(j:Fin 5),ChainDisclosure.active i j → j.val≠depth i→j.val<depth i:=by unfold ChainDisclosure.active;decide +kernel
      exact chk r c live endCol
    let n:=rowDepth r-(c.val+1)
    let i:=(d.leaves r>>>n)^^^1
    have less:c.val<rowDepth r:=mid
    have hn:n<rowDepth r:=by dsimp[n];omega
    have ck:rowDepth r-(n+1)=c.val:=by dsimp[n];omega
    have ag:=match_sibling h d r next (z d r) op n hn (limits.2.1 r) row
    have exactCut:=ForestRecipe.sibling_cut h d r n _ op ag
    have eq:=subtreeWith h z g fixed d route same r o n i legal (Nat.le_of_lt hn) (side_bound r (d.leaves r) n (limits.2.1 r) hn)
    dsimp only at exactCut
    rw [ck,eq] at exactCut
    rw [cutIndex,if_neg endCol,sibling_slot h z g raw d hit r c mid]
    exact exactCut
#print axioms cut_value
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ChainDisclosure
open ShrincsGolf Forest OracleComp OracleSpec F5Caps2833.Address F5Caps2833.Occupancy Disclosure ForestReceipt PublicPlant.ForestRecipe
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section

/-- Definitionally the same chronological query list as Security.SecretRead.reads. -/
def log {A:Type} (h:Hash) (p:OracleComp HashSpec A) : List Query :=
  OracleComp.construct (fun _=>[]) (fun q _ k=>q::k (h q)) p

theorem log_bind {A B:Type} (h:Hash) (p:OracleComp HashSpec A) (f:A→OracleComp HashSpec B) :
    log h (p>>=f)=log h p++log h (f (evalWithAnswerFn h p)) :=by
  induction p using OracleComp.inductionOn with
  | pure a=>rfl
  | query_bind q f ih=>
    change q::log h (f (h q)>>=_) = (q::log h (f (h q)))++_
    rw [ih]
    rfl

theorem log_fold {A B:Type} (h:Hash) (f:A→B→OracleComp HashSpec A) (xs:List B) (s:A) (j:B) (inside:j∈xs) :
    ∃v,∀q∈log h (f v j),q∈log h (xs.foldlM f s) :=by
  induction xs generalizing s with
  | nil=>simp at inside
  | cons a as ih=>
    change ∃ v,∀q∈log h (f v j),q∈log h ((f s a)>>=as.foldlM f)
    rw [log_bind]
    rcases List.mem_cons.mp inside with eq|m
    · subst j;exact ⟨s,fun _ hp=>List.mem_append_left _ hp⟩
    · obtain ⟨v,hv⟩:=ih (evalWithAnswerFn h (f s a)) m
      exact ⟨v,fun _ hp=>List.mem_append_right _ (hv _ hp)⟩

abbrev ask (q:Query) : OracleComp HashSpec (BitVec 256):=HashSpec.query q
theorem head_read (h:Hash) (p t sh start v n:Nat) (live:0<n) :
    nodeQuery p (t+start*2^sh) v 0 false∈log h (chainM ask p t sh start v n) :=by
  cases n with
  | zero=>omega
  | succ n=>exact List.mem_cons_self

def receiveMerge (d:Decoded) (r:Fin 12) (c:Fin 5) (op:Nat→Nat) (other:Nat) : Query :=
  let n:=rowDepth r-(c.val+1)
  let idx:=d.leaves r>>>n
  let v:=op (cutIndex r c)
  let pair:=if idx%2=0 then (other,v) else (v,other)
  nodeQuery (flat d.position) (16+(256*r.val+4096*ownerAt d r)+c.val*2^20+(idx/2)*2^23) pair.1 pair.2 false

/-- Exactly the SHA query that first consumes the row's indicated signed opening. The
zero-length remaining chain is consumed directly by its leaf/merge hash. -/
inductive Receives (d:Decoded) (r:Fin 12) (c:Fin 5) (op:Nat→Nat) : Query→Prop
  | advancing (digit:0<d.digits r c.val) :
      Receives d r c op (request (cut (receipt d) r c) (phase d r c) (op (cutIndex r c)))
  | leaf (last:c.val=depth r) (zero:d.digits r c.val=0) (child:Nat) :
      Receives d r c op (nodeQuery (flat d.position) (8+(256*r.val+4096*ownerAt d r)+d.leaves r*2^20)
        (op (cutIndex r c)) child false)
  | merge (ordinary:c.val<depth r) (zero:d.digits r c.val=0) (other:Nat) :
      Receives d r c op (receiveMerge d r c op other)

#print axioms log_fold
end
end ShrincsGolfCandidate.Caps2833.Security.ChainDisclosure
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ChainDisclosure
open ShrincsGolf Forest OracleComp OracleSpec F5Caps2833.Address F5Caps2833.Occupancy Disclosure ForestReceipt PublicPlant.ForestRecipe
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section

def baseTag (d:Decoded) (r:Fin 12) := 256*r.val+4096*ownerAt d r
def guardM (d:Decoded) (r:Fin 12) (op:Nat→Nat) : OracleComp HashSpec Nat :=
  if guarded r then chainM ask (flat d.position) (4+baseTag d r+d.leaves r*2^20) 24
    (rowLimit d r (rowDepth r)-d.digits r (rowDepth r)) (op (offset r)) (d.digits r (rowDepth r))
  else pure 0
def leafQ (d:Decoded) (r:Fin 12) (g child:Nat) :=nodeQuery (flat d.position) (8+baseTag d r+d.leaves r*2^20) g child false

def levelOp (d:Decoded) (r:Fin 12) (op:Nat→Nat) (val j:Nat) : OracleComp HashSpec Nat :=do
  let k:=rowDepth r-1-j
  let idx:=d.leaves r>>>j
  let cap:=rowLimit d r k
  let dig:=d.digits r k
  let tag:=12+baseTag d r+k*2^20
  let a←chainM ask (flat d.position) (tag+idx*2^23) 28 0 val cap
  let b←chainM ask (flat d.position) (tag+(idx^^^1)*2^23) 28 (cap-dig) (op (offset r+(guarded r).toNat+k)) dig
  let pair:=if idx%2=0 then (a,b) else (b,a)
  let w←ask (nodeQuery (flat d.position) (16+baseTag d r+k*2^20+(idx/2)*2^23) pair.1 pair.2 false)
  pure (project false w)

theorem row_parts (d:Decoded) (r:Fin 12) (op:Nat→Nat) (val:Nat) :
    rowM ask d op val r=(do
      let g←guardM d r op
      let raw←ask (leafQ d r g val)
      (List.range (rowDepth r)).foldlM (levelOp d r op) (project false raw)) :=by
  unfold rowM guardM levelOp baseTag leafQ rowLimit
  cases b:guarded r <;>simp only[b,Bool.false_eq_true,if_false,if_true] <;>rfl

theorem guard_used (h:Hash) (d:Decoded) (r:Fin 12) (c:Fin 5) (endCol:c.val=depth r) (on:guarded r=true)
    (raw:BitVec 256) (hit:decode raw=some d) (op:Nat→Nat) (v:Nat) :
    ∃q∈log h (rowM ask d op v r),Receives d r c op q :=by
  rw [row_parts,log_bind]
  by_cases positive:0<d.digits r c.val
  · refine ⟨_,List.mem_append_left _ ?_,Receives.advancing positive⟩
    rw [guard_request hit r c endCol,guardM,if_pos on,cutIndex,if_pos endCol]
    change c.val=rowDepth r at endCol
    simp only [phase,endCol]
    exact head_read h _ _ _ _ _ _ (endCol ▸ positive)
  · have zero:d.digits r c.val=0:=by omega
    let q:=leafQ d r (op (cutIndex r c)) v
    refine ⟨q,List.mem_append_right _ ?_,Receives.leaf endCol zero v⟩
    rw [log_bind]
    apply List.mem_append_left
    have e:d.digits r (rowDepth r)=0:=by rw [←show c.val=rowDepth r from endCol];exact zero
    have z:evalWithAnswerFn h (guardM d r op)=op (cutIndex r c):=by
      rw [guardM,if_pos on,e,cutIndex,if_pos endCol];rfl
    rw [z];exact List.mem_cons_self

theorem sibling_used (h:Hash) (d:Decoded) (r:Fin 12) (c:Fin 5) (mid:c.val<depth r)
    (raw:BitVec 256) (hit:decode raw=some d) (op:Nat→Nat) (v:Nat) :
    ∃q∈log h (levelOp d r op v (rowDepth r-(c.val+1))),Receives d r c op q :=by
  let height:=rowDepth r-(c.val+1)
  let idx:=d.leaves r>>>height
  let tag:=12+baseTag d r+c.val*2^20
  let cap:=rowLimit d r c.val
  let phase':=cap-d.digits r c.val
  let off:=offset r+(guarded r).toNat+c.val
  let a:=chainM ask (flat d.position) (tag+idx*2^23) 28 0 v cap
  let b:=chainM ask (flat d.position) (tag+(idx^^^1)*2^23) 28 phase' (op off) (d.digits r c.val)
  have hc:c.val<rowDepth r:=mid
  have coord:rowDepth r-1-height=c.val:=by dsimp[height];omega
  have key:cutIndex r c=off:=by rw[cutIndex,if_neg (Nat.ne_of_lt mid)]
  unfold levelOp
  change ∃q∈log h (chainM ask _ _ _ _ _ _ >>= _),_
  simp only [show rowDepth r-1-(rowDepth r-(c.val+1))=c.val from coord]
  rw [log_bind,log_bind]
  by_cases positive:0<d.digits r c.val
  · refine ⟨_,List.mem_append_right _ (List.mem_append_left _ ?_),Receives.advancing positive⟩
    rw [sibling_request hit r c mid,key]
    exact head_read h _ _ _ _ _ _ positive
  · have zero:d.digits r c.val=0:=by omega
    let v':=evalWithAnswerFn h a
    refine ⟨_,List.mem_append_right _ (List.mem_append_right _ ?_),Receives.merge mid zero v'⟩
    have final:evalWithAnswerFn h b=op off:=by dsimp only [b];rw[zero];rfl
    rw [log_bind]
    apply List.mem_append_left
    change receiveMerge d r c op v' ∈ [_]
    unfold receiveMerge
    rw [key]
    change _∈[nodeQuery _ _ (if idx%2=0 then (v',evalWithAnswerFn h b) else (evalWithAnswerFn h b,v')).1
      (if idx%2=0 then (v',evalWithAnswerFn h b) else (evalWithAnswerFn h b,v')).2 false]
    rw [final];exact List.mem_cons_self
#print axioms guard_used
#print axioms sibling_used
end
end ShrincsGolfCandidate.Caps2833.Security.ChainDisclosure
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open Forest F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 600000
theorem cutIndex_opening (d:Decoded) (r:Fin 12) (c:Fin 5) (ha:ChainDisclosure.active r c):
    cutIndex r c<49 ∧ openingInput d (cutIndex r c) =
      if c.val=depth r then guardInput d r else siblingInput d r (rowDepth r-(c.val+1)):=by
  have data:∀r:Fin 12,∀c:Fin 5,decide (c.val <rowDepth r.val+(if r.val=5∨r.val=11 then 1 else 0))=true →
      cutIndex r c<49 ∧ rowFor (cutIndex r c)=r ∧
      ((guarded r=true ∧ cutIndex r c=offset r) ↔ c.val=depth r) ∧
      (c.val≠depth r → rowDepth r-1-(cutIndex r c-(offset r+(guarded r).toNat))=rowDepth r-(c.val+1)):=by decide +kernel
  obtain ⟨small,row,g,adj⟩:=data r c (decide_eq_true ha)
  refine ⟨small,?_⟩
  simp only [openingInput,if_pos small,row,g]
  split <;>rename_i same
  · rfl
  · rw [adj same]
#print axioms cutIndex_opening
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end
