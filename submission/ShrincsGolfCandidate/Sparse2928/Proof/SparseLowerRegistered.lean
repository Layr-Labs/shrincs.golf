import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerSites
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerVisibility
import ShrincsGolfCandidate.Sparse2928.Proof.SparseTranscript
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests
set_option maxHeartbeats 800000
set_option maxRecDepth 7500
variable {I : Type}

inductive RowRef where
  | middle (s : Fin 10)
  | terminal
  deriving DecidableEq

def RowRef.number : RowRef → Rounds | .middle s=>s.castSucc | .terminal=>Fin.last 10
def RowRef.shape : RowRef → GuardShape | .middle _=>middleShape | .terminal=>terminalShape
def RowRef.opened (t : SampleTape.Fields) : (r : RowRef) → OpenRow r.shape
  | .middle s=>SampleTape.middleRow t s
  | .terminal=>SampleTape.terminalRow t
def RowRef.fromNumber (s : Rounds) : RowRef := Fin.lastCases .terminal .middle s
theorem RowRef.restore (r : RowRef) : fromNumber r.number=r := by
  cases r with
  | middle s=>exact Fin.lastCases_castSucc s
  | terminal=>rfl

def domain (pos : Position) (owner : Owner) : Word := BitVec.ofNat 64 (pos.val+2^48*owner.addr)

theorem domain_eq (a b : Position) (u v : Owner) : domain a u=domain b v ↔ a=b ∧ u=v := by
  constructor
  · intro e
    have d:=congrArg BitVec.toNat e
    have a64 : a.val+2^48*u.addr<2^64 := by have:=u.addr_lt;have:=a.isLt;omega
    have b64 : b.val+2^48*v.addr<2^64 := by have:=v.addr_lt;have:=b.isLt;omega
    simp only [domain,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a64,Nat.mod_eq_of_lt b64] at d
    refine ⟨Fin.ext (by have:=a.isLt;have:=b.isLt;omega),Owner.addr_injective ?_⟩
    have:=a.isLt;have:=b.isLt;omega
  · rintro ⟨rfl,rfl⟩;rfl

def ChainVisible (prior : I→SampleTape.Fields) (r : RowRef) (addr : Word) (index coord cursor : Nat) : Prop :=
  ∃ i, ∃j : Coordinate r.shape, j.val=coord ∧
    let o:=r.opened (prior i)
    domain o.pos o.owner=addr ∧ registered r.number o (guardAddr r.number o j index) cursor

theorem visible_at (prior : I→SampleTape.Fields) (r : RowRef) (target : OpenRow r.shape) (j : Coordinate r.shape) (index k : Nat) :
    ChainVisible prior r (domain target.pos target.owner) index j.val k ↔
    ∃i,registered r.number (r.opened (prior i)) (guardAddr r.number target j index) k := by
  constructor
  · rintro ⟨i,b,eq,loc,known⟩
    have same : b=j:=Fin.ext eq
    subst b
    obtain ⟨pos,owner⟩ := (domain_eq ..).mp loc
    obtain ⟨_,_,eligible⟩:=(registered_at ..).mp known
    exact ⟨i,(registered_at ..).mpr ⟨pos,owner,eligible⟩⟩
  · rintro ⟨i,was⟩
    obtain ⟨pos,owner,h⟩:=(registered_at ..).mp was
    exact ⟨i,j,rfl,(domain_eq ..).mpr ⟨pos,owner⟩,(registered_at ..).mpr ⟨rfl,rfl,h⟩⟩

theorem visible_forward (prior : I→SampleTape.Fields) (r : RowRef) (addr : Word) (index coord k k' : Nat)
    (known : ChainVisible prior r addr index coord k) (le : k≤k') : ChainVisible prior r addr index coord k' := by
  obtain ⟨i,j,c,loc,known⟩:=known
  exact ⟨i,j,c,loc,registered_forward _ _ _ _ _ le known⟩

theorem endpoints_together (prior : I→SampleTape.Fields) (r : RowRef) (addr : Word) (j : Fin r.shape.depth) (p : Nat) :
    ChainVisible prior r addr (2*p) j.val (r.shape.caps j.castSucc) ↔
    ChainVisible prior r addr (2*p+1) j.val (r.shape.caps j.castSucc) := by
  have atChild (n : Nat) : ChainVisible prior r addr n j.val (r.shape.caps j.castSucc) ↔
      ∃ i,let o:=r.opened (prior i);domain o.pos o.owner=addr ∧ n/2=pathChild j.castSucc o.edge/2 := by
    constructor
    · rintro ⟨i,b,e,loc,known⟩
      have b' : b=j.castSucc := Fin.ext e
      subst b
      exact ⟨i,loc,((full_child ..).mp known).2.2⟩
    · rintro ⟨i,loc,whereAt⟩
      exact ⟨i,j.castSucc,rfl,loc,(full_child ..).mpr ⟨rfl,rfl,whereAt⟩⟩
  rw [atChild,atChild,show (2*p)/2=p by omega,show (2*p+1)/2=p by omega]

theorem chain_to_parent (prior : I→SampleTape.Fields) (r : RowRef) (addr : Word) (j k : Fin r.shape.depth)
    (next : j.val=k.val+1) (p b : Nat) (bit : b<2)
    (tip : ChainVisible prior r addr (2*p+b) j.val (r.shape.caps j.castSucc)) :
    ChainVisible prior r addr p k.val 0 := by
  obtain ⟨i,a,e,loc,known⟩:=tip
  have a' : a=j.castSucc:=Fin.ext e
  subst a
  exact ⟨i,k.castSucc,rfl,loc,local_closed _ _ _ j k next p b bit known⟩

theorem terminal_to_parent (prior : I→SampleTape.Fields) (r : RowRef) (addr : Word) (j : Fin r.shape.depth)
    (last : j.val+1=r.shape.depth) (i : Nat)
    (tip : ChainVisible prior r addr i r.shape.depth (r.shape.caps (Fin.last r.shape.depth))) :
    ChainVisible prior r addr i j.val 0 := by
  obtain ⟨a,b,e,loc,known⟩:=tip
  have b' : b=Fin.last r.shape.depth:=Fin.ext e
  subst b
  exact ⟨a,j.castSucc,rfl,loc,mix_closed _ _ _ j last i known⟩
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.endpoints_together
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.visible_at
