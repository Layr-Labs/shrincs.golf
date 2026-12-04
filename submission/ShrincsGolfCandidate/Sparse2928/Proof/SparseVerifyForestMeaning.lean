import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestItinerary
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestMeaning
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestRows VerifyForestRuntime
open VerifyForestTier (digitOrd)
set_option maxRecDepth 16000
set_option maxHeartbeats 650000

theorem chain (h:Hash) (n l i j:Nat) (a:Word) (k:Nat) (x:Node129) (d:Nat) :
    evalWithAnswerFn h (PublicVerify.walk 3 l i j a k x d)=VerifyForestChain.chainOn (fun _=>h) n l i j a k x d := by
  induction d generalizing n k x with
  | zero=>rfl
  | succ d ih=>
    rw [PublicVerify.walk,evalWithAnswerFn_bind,VerifyForestChain.chainOn]
    exact ih (n+1) (k+1) _

theorem parent (h:Hash) (l:Fin 11) (j:Fin 4) (i:Fin 16) (addr:Word) (x y:Node129) :
    evalWithAnswerFn h (PublicVerify.parent 5 l.val i.val j.val addr x y)=
      VerifyForestMerge.projected l j (h (VerifyForestMerge.queryFor l i j addr x y)) := by
  have order:PublicVerify.ordered i.val x y=(VerifyForestMerge.left i x y,VerifyForestMerge.right i x y) := by
    by_cases even:i.val%2=0 <;> simp [PublicVerify.ordered,VerifyForestMerge.left,VerifyForestMerge.right,VerifyForestMerge.isOdd,even]
  unfold PublicVerify.parent
  rw [order]
  by_cases cut:l.val=0 ∧ j.val=0
  · change (if 5=2 ∨ 5=6 ∨ (5=5 ∧ l.val=0 ∧ j.val=0) then _ else _)=_
    rw [if_pos (Or.inr (Or.inr ⟨rfl,cut⟩))]
    simp only [VerifyForestMerge.projected,cut];rfl
  · change (if 5=2 ∨ 5=6 ∨ (5=5 ∧ l.val=0 ∧ j.val=0) then _ else _)=_
    rw [if_neg (by rintro (h|h|⟨_,b⟩); cases h;cases h;exact cut b)]
    simp only [VerifyForestMerge.projected,cut,if_false];rfl

def down {d:Nat} : (f:Nat) → f≤d → List (Fin d)
  | 0,_=>[]
  | f+1,h=>⟨f,by omega⟩::down f (by omega)
theorem fullDown (d:Nat) (h:d≤4) : down d (Nat.le_refl d)=(List.finRange d).reverse := by interval_cases d <;> decide

def grow {g:GuardShape} (l:Fin 11) (r:OpenRow g) (given:Fin (g.depth+1)→Node129)
    (cur:Node129) (j:Fin g.depth) : PublicVerify.M Node129 := do
  let a:=BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr)
  let i:=r.edge.val/2^(g.depth-1-j.val)
  let c:=g.caps j.castSucc
  let v:=r.word.val j.castSucc
  let left←PublicVerify.walk 3 l.val i j.val a 0 cur c
  let right←PublicVerify.walk 3 l.val (i^^^1) j.val a (c-v) (given j.castSucc) v
  PublicVerify.parent 5 l.val i j.val a left right

structure Link (co:DigestGate.Coordinates) (p:Wire.Decoded) (l:Fin 11) (g:GuardShape) (r:OpenRow g)
    (given:Fin (g.depth+1)→Node129) : Prop where
  depthEq : g.depth=depth l.val
  idx : r.edge.val=(VerifyForestRowRun.index co l).val
  addressEq : BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr)=address co l
  caps : ∀ (k:Fin (g.depth+1)) (j:Fin 5),k.val=j.val  → g.caps k=count l j.val
  vals : ∀ (k:Fin (g.depth+1)) (j:Fin 5),k.val=j.val  → r.word.val k=rawDigit co l j
  nodes : ∀ (k:Fin (g.depth+1)) (j:Fin 5),k.val=j.val  → given k=p.nodes (slot l j)

theorem growStep (h:Hash) (n:Nat) (co:DigestGate.Coordinates) (p:Wire.Decoded) (l:Fin 11) {g:GuardShape}
    (r:OpenRow g) (given:Fin (g.depth+1)→Node129) (link:Link co p l g r given)
    (j:Fin 4) (i:Fin 16) (jj:Fin g.depth) (index:i.val=r.edge.val/2^(g.depth-1-jj.val))
    (level:jj.val=j.val) (cur:Node129) :
    evalWithAnswerFn h (grow l r given cur jj)=VerifyForestTier.value (fun _=>h) n co p l j i cur := by
  have cv:=link.caps jj.castSucc (digitOrd j) level
  have dv:=link.vals jj.castSucc (digitOrd j) level
  have nv:=link.nodes jj.castSucc (digitOrd j) level
  unfold grow
  rw [level] at index
  simp only [evalWithAnswerFn_bind,cv,dv,nv,link.addressEq,level,←index]
  rw [chain h n,chain h (n+count l j.val),parent];rfl

theorem tiers (h:Hash) (n:Nat) (co:DigestGate.Coordinates) (p:Wire.Decoded) (l:Fin 11) {g:GuardShape}
    (r:OpenRow g) (given:Fin (g.depth+1)→Node129) (link:Link co p l g r given)
    (f:Nat) (small:f≤g.depth) (i:Fin 16) (index:i.val=r.edge.val/2^(g.depth-f)) (cur:Node129) :
    evalWithAnswerFn h ((down f small).foldlM (grow l r given) cur)=VerifyForestTiers.treeOn (fun _=>h) co p l f n i cur := by
  induction f generalizing n i cur with
  | zero=>rfl
  | succ f ih=>
    have max:g.depth≤4:=by rw [link.depthEq];unfold depth;split <;> decide
    have f4:f<4:=by omega
    let j:Fin 4:=⟨f,f4⟩
    let jj:Fin g.depth:=⟨f,by omega⟩
    have ix:i.val=r.edge.val/2^(g.depth-1-jj.val) := by
      change i.val=r.edge.val/2^(g.depth-1-f)
      rw [show g.depth-1-f=g.depth-(f+1) by omega];exact index
    have next:(VerifyForestTiers.halve i).val=r.edge.val/2^(g.depth-f) := by
      change i.val/2=_;rw [index,Nat.div_div_eq_div_mul,show g.depth-f=g.depth-(f+1)+1 by omega,pow_succ]
    simp only [down,List.foldlM_cons,evalWithAnswerFn_bind,VerifyForestTiers.treeOn,dif_pos f4]
    rw [growStep h n co p l r given link j i jj ix rfl cur]
    exact ih (n+VerifyForestTier.calls co l j) (by omega) _ next _

theorem row (h:Hash) (n:Nat) (co:DigestGate.Coordinates) (p:Wire.Decoded) (l:Fin 11) {g:GuardShape}
    (r:OpenRow g) (given:Fin (g.depth+1)→Node129) (link:Link co p l g r given) (child:Option Node129) :
    evalWithAnswerFn h (PublicVerify.row l r given child)=VerifyForestRowRun.rowOn (fun _=>h) n co p l child := by
  let c:=capLast l
  let d:=terminalDigit co l
  let i:=VerifyForestRowRun.index co l
  let k:=Fin.last g.depth
  have same:k.val=(last l).val:=link.depthEq
  have cv : g.caps k=c.val:=link.caps k (last l) same
  have dv:r.word.val k=d.val:=link.vals k (last l) same
  have nv:=link.nodes k (last l) same
  have max:g.depth≤4:=by rw [link.depthEq];unfold depth;split <;> decide
  let a:=address co l
  let tip:=tipOn (fun _=>h) n l co p
  let q:=VerifyForestLeaves.guardQuery l.val i.val a tip child
  have t : evalWithAnswerFn h (PublicVerify.walk 3 l.val r.edge.val k.val (BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr))
      (g.caps k-r.word.val k) (given k) (r.word.val k))=tip := by
    rw [link.idx,same,cv,dv,nv,link.addressEq,chain h n];rfl
  unfold PublicVerify.row
  simp only [evalWithAnswerFn_bind]
  rw [t]
  change evalWithAnswerFn h (((List.finRange g.depth).reverse).foldlM (grow l r given) (loNode129
    (h (VerifyForestLeaves.guardQuery l.val r.edge.val (BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr)) tip child))))=_
  have x:VerifyForestLeaves.guardQuery l.val r.edge.val (BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr)) tip child=q := by
    rw [link.idx,link.addressEq]
  rw [x,←fullDown g.depth max]
  change evalWithAnswerFn h ((down g.depth _).foldlM (grow l r given) (loNode129 (h q)))=_
  have ix:i.val=r.edge.val/2^(g.depth-g.depth):=by simp [link.idx,i]
  exact (tiers h (n+(d.val+1)) co p l r given link g.depth (by omega) i ix _).trans (by rw [link.depthEq];rfl)

end ShrincsGolfCandidate.Sparse2928.VerifyForestMeaning
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestMeaning.row
