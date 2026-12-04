import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerRegistered
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperWidths
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
set_option maxHeartbeats 800000
set_option maxRecDepth 7500
variable {I : Type}

def OuterVisible (prior : I→SampleTape.Fields) (pos : Position) (height index : Nat) : Prop :=
  (height=6 ∧ index=0) ∨
  ∃ i,(prior i).1=pos ∧ index/2=(Owner.initial (prior i).2.1.1 (prior i).2.1.2).addr/2^(height+1)

theorem outer_pair (prior : I→SampleTape.Fields) (pos : Position) (h p : Nat) (inside : h<6) :
    OuterVisible prior pos h (2*p) ↔ OuterVisible prior pos h (2*p+1) := by
  simp [OuterVisible,ne_of_lt inside,show (2*p)/2=p by omega,show (2*p+1)/2=p by omega]

theorem outer_closed (prior : I→SampleTape.Fields) (pos : Position) (h p b : Nat) (inside : h<6) (bit : b<2)
    (left : OuterVisible prior pos h (2*p+b)) : OuterVisible prior pos (h+1) p := by
  rcases left with left|⟨i,eq,mem⟩
  · omega
  · right;refine ⟨i,eq,?_⟩
    rw [show (2*p+b)/2=p by omega] at mem
    rw [mem,Nat.div_div_eq_div_mul,pow_succ (2:Nat) (h+1)]

def rowRootVisible (prior : I→SampleTape.Fields) (s : Rounds) (t : Word) : Prop :=
  if s.val=0 then ∃p o,domain p o=t ∧ OuterVisible prior p 0 o.addr
  else ∃ i,let row:=(RowRef.fromNumber s).opened (prior i);domain row.pos row.owner=t

def Visible (prior : I→SampleTape.Fields) : Site→Prop
  | .seed s t i=>let r:=RowRef.fromNumber s;ChainVisible prior r t i r.shape.depth 0
  | .step s t i j k=>ChainVisible prior (RowRef.fromNumber s) t i j (k.val+1)
  | .mix s t i=>let r:=RowRef.fromNumber s;ChainVisible prior r t i (r.shape.depth-1) 0
  | .localTree s t i j=>if j.val=0 then i.val=0 ∧ rowRootVisible prior s t
      else ChainVisible prior (RowRef.fromNumber s) t i (j.val-1) 0
  | .outer t i j=>∃pos : Position,BitVec.ofNat 64 pos.val=t ∧ OuterVisible prior pos (j.val+1) i.val

def ownerOf (k : Fin 64) : Owner := ⟨⟨k.val/16,by omega⟩,⟨k.val%16,by omega⟩⟩
theorem owner_addr (k : Fin 64) : (ownerOf k).addr=k.val := by simp only [ownerOf,Owner.addr];omega

def outerAt (pos : Position) (k : Fin 64) (h : Fin 6) : Site :=
  if h.val=0 then .localTree 0 (domain pos (ownerOf k)) 0 0
  else .outer (BitVec.ofNat 64 pos.val) ⟨k.val%32,Nat.mod_lt _ (by decide)⟩ ⟨h.val-1,by omega⟩

theorem outer_known (prior : I→SampleTape.Fields) (pos : Position) (k : Fin 64) (h : Fin 6)
    (small : h.val≠0→k.val<32) : Visible prior (outerAt pos k h) ↔ OuterVisible prior pos h.val k.val := by
  by_cases e:h.val=0
  · simp only [outerAt,if_pos e,Visible,Fin.val_zero,if_true,rowRootVisible,true_and,e]
    constructor
    · rintro ⟨p,o,same,known⟩
      obtain ⟨rfl,rfl⟩:=(domain_eq ..).mp same
      rwa [owner_addr] at known
    · intro m;exact ⟨pos,ownerOf k,rfl,(owner_addr k).symm ▸ m⟩
  · simp only [outerAt,if_neg e,Visible,Nat.mod_eq_of_lt (small e),show h.val-1+1=h.val by omega]
    constructor
    · rintro ⟨p,eq,m⟩
      have same:p=pos:=by
        apply Fin.ext;have q:=congrArg BitVec.toNat eq
        simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show p.val<2^64 by have:=p.isLt;omega),
          Nat.mod_eq_of_lt (show pos.val<2^64 by have:=pos.isLt;omega)] using q
      rwa [same] at m
    · intro m;exact ⟨pos,rfl,m⟩

def endpoint (r : RowRef) (addr : Word) (i : Fin 16) (j : Coordinate r.shape) : Site :=
  .step r.number addr i ⟨j.val%5,Nat.mod_lt _ (by decide)⟩ ⟨(r.shape.caps j-1)%12,Nat.mod_lt _ (by decide)⟩
theorem shape_bounds (r : RowRef) (j : Coordinate r.shape) : j.val<5 ∧ 0<r.shape.caps j ∧ r.shape.caps j≤12 := by
  cases r with
  | middle s=>revert j;change ∀j : Coordinate middleShape, j.val<5 ∧ 0<middleShape.caps j ∧ middleShape.caps j≤12;decide
  | terminal=>revert j;decide

theorem endpoint_known (prior : I→SampleTape.Fields) (r : RowRef) (addr : Word) (i : Fin 16) (j : Coordinate r.shape) :
    Visible prior (endpoint r addr i j) ↔ ChainVisible prior r addr i.val j.val (r.shape.caps j) := by
  have b:=shape_bounds r j
  simp only [endpoint,Visible,RowRef.restore,Nat.mod_eq_of_lt b.1,
    Nat.mod_eq_of_lt (show r.shape.caps j-1<12 by omega),show r.shape.caps j-1+1=r.shape.caps j by omega]
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.outer_known
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.endpoint_known
