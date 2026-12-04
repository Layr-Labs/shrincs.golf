import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardInner
namespace ShrincsGolfCandidate.Sparse2928.SignGuardIdeal
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign SignGuardClimb
set_option maxRecDepth 18000
set_option maxHeartbeats 830000
structure Alignment (shape:GuardShape) (r:OpenRow shape) (row:Fin 11) (e:Fin 16)
    (digits:Fin 4→Fin 12) (addr own chosen:Word) (who:Nat):Prop where
  depth:shape.depth=VerifyForestRows.depth row.val
  edge:e.val=r.edge.val
  address:addr=W (r.pos.val+2^48*who)
  owner:own=W who
  selectedWord:chosen=W r.owner.addr
  equality:own=chosen ↔ who=r.owner.addr
  cap (j:Fin shape.depth) (l:Fin 4):l.val=j.val→(SignGuardRoute.cap row l).val=shape.caps j.castSucc
  digit (j:Fin shape.depth) (l:Fin 4):l.val=j.val→(digits l).val=r.word.val j.castSucc
def agreed (n:Nat) (a b:Table):Prop:=∀ j,j<n→a j=b j
def response (h:Hash) {shape:GuardShape} (r:OpenRow shape) (row:Fin 11) (j:Fin shape.depth)
    (addr:Word) (old:Table) (i:Nat):=evalWithAnswerFn h (expose 3 row.val i j.val addr (old i) (shape.caps j.castSucc) (r.word.val j.castSucc))
def sibling {shape:GuardShape} (r:OpenRow shape) (j:Fin shape.depth):Nat:=(r.edge.val/2^(shape.depth-1-j.val))^^^1
def opened (h:Hash) {shape:GuardShape} (r:OpenRow shape) (row:Fin 11) (j:Fin shape.depth) (addr:Word) (old:Table):Label:=
  (response h r row j addr old (sibling r j)).2
private theorem view {shape:GuardShape} (r:OpenRow shape) (row:Fin 11) (edge:Fin 16) (l:Fin 4) (j:Fin shape.depth)
    (hs:shape.depth=VerifyForestRows.depth row.val) (he:edge.val=r.edge.val) (hl:l.val=j.val):
    (SignGuardRoute.shifted row l edge).val^^^1=sibling r j :=by
  change edge.val/2^(VerifyForestRows.depth row.val-1-l.val)^^^1=r.edge.val/2^(shape.depth-1-j.val)^^^1
  rw [hl,he];rw [←hs]
private theorem sibling_lt {shape:GuardShape} (r:OpenRow shape) (row:Fin 11) (edge:Fin 16) (l:Fin 4) (j:Fin shape.depth)
    (hs:shape.depth=VerifyForestRows.depth row.val) (he:edge.val=r.edge.val) (hl:l.val=j.val):
    sibling r j<2^(j.val+1):=by
  have f (row:Fin 11) (l:Fin 4) (e:Fin 16) (ok:l.val<VerifyForestRows.depth row.val) (fit:e.val<2^VerifyForestRows.depth row.val):
      ((SignGuardRoute.shifted row l e).val^^^1)<2^(l.val+1):=by revert row l e;decide +kernel
  rw [←view r row edge l j hs he hl,←hl]
  apply f <;> rw [←hs]
  · rw [hl];exact j.isLt
  · rw [he];exact r.edge.isLt
theorem getLevel (h:Hash) (shape:GuardShape) (r:OpenRow shape) (row:Fin 11) (edge:Fin 16)
    (digits:Fin 4→Fin 12) (addr own selected:Word) (who:Nat) (context:Alignment shape r row edge digits addr own selected who)
    (off:Nat) (l:Fin 4) (j:Fin shape.depth) (hl:l.val=j.val) (old source:Table) (xs:List Label)
    (agree:agreed (2^(j.val+1)) old source):
    let out:=evalWithAnswerFn h (guardLevel row r who (source,xs) j)
    let vals:=SignGuardLevel.roots (fun _=>h) off row l edge (digits l) addr own selected old
    let capture:=SignGuardLevel.opening (fun _=>h) off row l edge (digits l) addr own selected old
    agreed (2^j.val) vals out.1 ∧ out.2=opened h r row j addr source::xs ∧
    capture=(if who=r.owner.addr then some (opened h r row j addr source) else none):=by
  intro out vals capture
  have sibl:=sibling_lt r row edge l j context.depth context.edge hl
  have loc:=view r row edge l j context.depth context.edge hl
  let native:=SignGuardLevel.ends (fun _=>h) off row l edge (digits l) addr own selected old
  have perm (i:Nat) (fit:i<2^(j.val+1)): (native i).1=(response h r row j addr source i).1:=by
    change (SignGuardNodes.words _ _ _ _ _ _ _ _ _ _ _ _).1=_
    rw [SignGuardMeaning.node];change (evalWithAnswerFn h (expose _ _ _ _ _ _ _ _)).1=_
    rw [hl,context.cap j l hl,context.digit j l hl,agree i fit];rfl
  have outForm:out=(extend zero (fun i:Fin (2^j.val)=>evalWithAnswerFn h
    (parent 5 row.val (2*i.val) j.val addr
      (response h r row j addr source (2*i.val)).1 (response h r row j addr source (2*i.val+1)).1)),
    opened h r row j addr source::xs):=by
    dsimp only [out,guardLevel]
    simp only [evalWithAnswerFn_bind,PublicKeygen.eval_gather,evalWithAnswerFn_pure]
    rw [show BitVec.ofNat 64 (r.pos.val+2^48*who)=addr from context.address.symm]
    apply Prod.ext <;> dsimp only [Prod.fst,Prod.snd]
    · apply congrArg (@extend Label zero (2^j.val));funext i
      have lim:2*i.val+1<2^(j.val+1):=by rw [pow_succ];have:=i.isLt;omega
      simp only [extend,dif_pos (show 2*i.val<2^(j.val+1) by omega),dif_pos lim];rfl
    · unfold opened;change extend zero _ (sibling r j)::xs=_
      rw [extend,dif_pos sibl];rfl
  refine ⟨?_,congrArg Prod.snd outForm,?_⟩
  · intro i fit
    rw [outForm];dsimp only [Prod.fst]
    rw [extend,dif_pos fit]
    change SignGuardParents.parents _ _ _ _ _ (fun k=>(native k).1) i=_
    rw [SignGuardMeaning.parents,hl]
    have small:2*i+1<2^(j.val+1):=by rw [pow_succ];omega
    rw [perm _ (by omega),perm _ small]
  · change SignGuardNodes.opening _ _=_
    dsimp only [SignGuardLevel.ends]
    rw [SignGuardMeaning.chosen,loc]
    have bound:sibling r j<(SignGuardRoute.n l).val:=by change sibling r j<2*2^l.val;rw [hl];rw [pow_succ] at sibl;omega
    simp only [bound,and_true,context.equality]
    unfold opened response
    rw [hl,context.cap j l hl,context.digit j l hl,agree _ sibl]
end ShrincsGolfCandidate.Sparse2928.SignGuardIdeal
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardIdeal.getLevel
