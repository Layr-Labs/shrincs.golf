import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerBackChain
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerShortRisk
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame PublicVerify PublicSign
set_option maxHeartbeats 850000
set_option maxRecDepth 8500
variable {I K : Type}

theorem outer_ordered (c : TraceContext I K) (pos : Position) (p : Fin 32) (j : Fin 6)
    (bound : j.val≠0→2*p.val+1<32) (x y : Expr K) (nx : Narrow (c.val x)) (ny : Narrow (c.val y))
    (left : c.Checks x (outerAt pos (outerLeft p) j) true) (right : c.Checks y (outerAt pos (outerRight p) j) true) :
    c.Checks (.join ⟨6,0,p,j,BitVec.ofNat 64 pos.val⟩ x y) (.outer (BitVec.ofNat 64 pos.val) p j) true := by
  let a:=Physical.outer pos p j (node129To128 (c.val x)) (node129To128 (c.val y))
  let f : Binary:=⟨6,0,p,j,BitVec.ofNat 64 pos.val⟩
  have sh : decide f.short=true:=rfl
  have q : a.query=f.query (c.val x) (c.val y) := by
    change Frames.pairRequest _ _ _ _ _ (Frames.asWide _) (Frames.asWide _)=_
    rw [narrow_reset _ nx,narrow_reset _ ny];rfl
  exact back_pair c a bound f x y _ _ true true left right q (outer_width ..) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))

def outerParent (i : Fin 64) : Fin 32:=⟨i.val/2,by omega⟩
def outerMate (i : Fin 64) : Fin 64:=⟨i.val^^^1,PublicSign.xor_bound (n:=5) i.isLt⟩

theorem back_outer (c : TraceContext I K) (pos : Position) (i : Fin 64) (j : Fin 6)
    (small : j.val≠0→i.val<32) (x y : Expr K) (nx : Narrow (c.val x)) (ny : Narrow (c.val y))
    (own : c.Checks x (outerAt pos i j) true) (side : c.Checks y (outerAt pos (outerMate i) j) true) :
    c.Checks (joinAt 6 0 i.val j.val (BitVec.ofNat 64 pos.val) x y) (.outer (BitVec.ofNat 64 pos.val) (outerParent i) j) true := by
  let p:=outerParent i
  have bound (z:j.val≠0) : 2*p.val+1<32:=by have:=small z;change 2*(i.val/2)+1<32;omega
  by_cases even:i.val%2=0
  · obtain ⟨e1,e2⟩:=even_children i.val even
    have l : outerLeft p=i:=Fin.ext e1
    have h : outerRight p=outerMate i:=Fin.ext e2
    simp only [joinAt,if_pos even]
    exact outer_ordered c pos p j bound x y nx ny (l ▸ own) (h ▸ side)
  · obtain ⟨e1,e2⟩:=odd_children i.val even
    have l : outerLeft p=outerMate i:=Fin.ext e1
    have h : outerRight p=i:=Fin.ext e2
    simp only [joinAt,if_neg even]
    exact outer_ordered c pos p j bound y x ny nx (l ▸ side) (h ▸ own)

def outerIndex (i : Fin 64) (j : Nat) : Fin 64:=⟨i.val/2^j,lt_of_le_of_lt (Nat.div_le_self ..) i.isLt⟩

def outerLocation (pos : Position) (i : Fin 64) (j : Nat) : Site :=
  if j=0 then .localTree 0 (domain pos (ownerOf i)) 0 0
  else .outer (BitVec.ofNat 64 pos.val) ⟨(outerIndex i j).val%32,Nat.mod_lt _ (by decide)⟩
    ⟨(j-1)%6,Nat.mod_lt _ (by decide)⟩

theorem index_bound (i : Fin 64) (j : Nat) (nonzero : j≠0) : (outerIndex i j).val<32 := by
  have two : 2≤2^j:=show 2^1≤2^j from Nat.pow_le_pow_right (by omega) (by omega)
  have cap:i.val<64:=i.isLt
  change i.val/2^j<32
  apply Nat.div_lt_of_lt_mul
  have enough:=Nat.mul_le_mul_left 32 two;omega

theorem location_outer (pos : Position) (i : Fin 64) (j : Fin 6) :
    outerAt pos (outerIndex i j.val) j=outerLocation pos i j.val := by
  by_cases z:j.val=0
  · have e : outerIndex i j.val=i:=by apply Fin.ext;simp [outerIndex,z]
    simp [outerAt,outerLocation,z,outerIndex]
  · simp only [outerAt,outerLocation,if_neg z,Nat.mod_eq_of_lt (show j.val-1<6 by omega)]

theorem location_next (pos : Position) (i : Fin 64) (j : Fin 6) :
    Site.outer (BitVec.ofNat 64 pos.val) (outerParent (outerIndex i j.val)) j=outerLocation pos i (j.val+1) := by
  have sm:=(index_bound i (j.val+1) (by omega))
  simp only [outerLocation,if_neg (show j.val+1≠0 by omega),Nat.mod_eq_of_lt sm,
    Nat.add_one_sub_one,Nat.mod_eq_of_lt j.isLt,Site.outer.injEq,true_and,and_true]
  apply Fin.ext
  simp only [outerParent,outerIndex,Nat.div_div_eq_div_mul,pow_succ]

theorem location_last (pos : Position) (i : Fin 64) :
    outerLocation pos i 6=.outer (BitVec.ofNat 64 pos.val) 0 5 := by
  have e : i.val/64=0:=Nat.div_eq_of_lt i.isLt
  simp [outerLocation,outerIndex,e]
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.back_outer
