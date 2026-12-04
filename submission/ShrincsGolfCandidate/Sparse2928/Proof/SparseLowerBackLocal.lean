import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerBackChain
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame PublicVerify
open UpperSecurity (fieldWide)
set_option maxHeartbeats 900000
set_option maxRecDepth 9500
variable {I K : Type}

def localOutput (r : RowRef) (t : Word) (p : Fin 8) (j : Fin r.shape.depth) : Site :=
  .localTree r.number t ⟨p.val,by omega⟩ ⟨j.val%4,Nat.mod_lt _ (by decide)⟩
def localShort (r : RowRef) (j : Fin r.shape.depth) := decide (r.number.val=0 ∧ j.val=0)
def parentIx (i : Fin 16) : Fin 8:=⟨i.val/2,by omega⟩
def mate (i : Fin 16) : Fin 16:=⟨i.val^^^1,PublicSign.xor_bound (n:=3) i.isLt⟩

theorem local_ordered (c : TraceContext I K) (r : RowRef) (t : Word) (p : Fin 8) (j : Fin r.shape.depth)
    (valid : p.val<2^j.val) (x y : Expr K)
    (left : c.Checks x (endpoint r t (localLeft p) j.castSucc) false)
    (right : c.Checks y (endpoint r t (localRight p) j.castSucc) false) :
    c.Checks (.join ⟨5,r.number,p,j,t⟩ x y) (localOutput r t p j) (localShort r j) := by
  let a:=Physical.localTree r t p j (c.val x) (c.val y)
  let f : Binary:=⟨5,r.number,p,j,t⟩
  have sh : decide f.short=localShort r j := by simp [f,Binary.short,localShort]
  have width : wideOutput a.query=!(decide f.short) := by
    apply actual_width _ _ _ a.fields
    by_cases z:r.number.val=0 <;> by_cases k:j.val=0 <;> simp [a,f,fieldWide,Physical.header,Binary.short,z,k]
  rw [←sh]
  exact back_pair c a valid f x y _ _ false false left right rfl width
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_singleton_self _))

theorem back_local (c : TraceContext I K) (r : RowRef) (t : Word) (i : Fin 16) (j : Fin r.shape.depth)
    (small : i.val<2^(j.val+1)) (x y : Expr K) (own : c.Checks x (endpoint r t i j.castSucc) false)
    (side : c.Checks y (endpoint r t (mate i) j.castSucc) false) :
    c.Checks (joinAt 5 r.number i.val j.val t x y) (localOutput r t (parentIx i) j) (localShort r j) := by
  let p:=parentIx i
  have valid:p.val<2^j.val:=by change i.val/2<2^j.val;rw [pow_succ] at small;omega
  by_cases even:i.val%2=0
  · obtain ⟨e1,e2⟩:=even_children i.val even
    have l : localLeft p=i:=Fin.ext e1
    have h : localRight p=mate i:=Fin.ext e2
    simp only [joinAt,if_pos even]
    exact local_ordered c r t p j valid x y (l ▸ own) (h ▸ side)
  · obtain ⟨e1,e2⟩:=odd_children i.val even
    have l : localLeft p=mate i:=Fin.ext e1
    have h : localRight p=i:=Fin.ext e2
    simp only [joinAt,if_neg even]
    exact local_ordered c r t p j valid y x (l ▸ side) (h ▸ own)
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.back_local
