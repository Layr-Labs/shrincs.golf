import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyCost
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicSign
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLedger

open Sparse2928.Digits
namespace ShrincsGolfCandidate.Sparse2928.SignCost
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign QueryCost KeygenCost VerifyCost
attribute [local irreducible] Exact Cap All
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

theorem expose_exact (b : Bool) (kind layer index digit : Nat) (addr : BitVec 64) (x : Label) (len rem : Nat) :
    Exact (weight b) (expose kind layer index digit addr x len rem) len := by
  unfold expose
  conv_rhs => rw [show len=(len-rem)+(len-(len-rem)+0) by omega]
  apply exact_bind (walk_cost _ _ _ _ _ _ _ _ _);intro y
  exact exact_bind (walk_cost _ _ _ _ _ _ _ _ _) fun z => exact_pure _ _

theorem merkle_exact (b : Bool) (kind layer : Nat) (addr : BitVec 64) (level depth i : Nat) (tab : Table) :
    Exact (weight b) (merkle kind layer addr level depth i tab) (2^depth-1) := by
  induction depth generalizing level i tab with
  | zero => exact exact_pure _ _
  | succ n ih =>
    unfold merkle
    rw [show 2^(n+1)-1=2^n*1+((2^n-1)+0) by rw [pow_succ];have:=Nat.two_pow_pos n;omega]
    apply exact_bind (constant_gather _ _ _ (fun j=>parent_cost _ _ _ _ _ _ _ _))
    intro next
    apply exact_bind (ih _ _ _)
    exact fun _=>exact_pure _ _

def leafBlocks (b : Bool) (l : Fin 4) := htL l * (1+(htW l-1)) + leafRate b

theorem leaf_exact (b : Bool) (sk : SecretKey) (l : Fin 4) (addr : BitVec 64) (i : Nat) (v : Fin (htL l)→Nat) :
    Exact (weight b) (htLeaf sk l addr i v) (leafBlocks b l) := by
  unfold htLeaf leafBlocks
  apply exact_bind (constant_gather _ _ _ (fun j=>?chain))
  · intro xs
    exact exact_bind (m:=0) (packet _ (leafRate b) (by cases b <;> rfl)) fun y=>exact_pure _ _
  · exact exact_bind (packet _ 1 (by cases b <;> rfl)) fun y=>expose_exact _ _ _ _ _ _ _ _ _

def treeRate (b : Bool) (l : Fin 4) := (2^htH l)*leafBlocks b l + (2^htH l-1)

theorem tree_exact (b : Bool) (sk : SecretKey) (l : Fin 4) (i : Nat) (addr : BitVec 64) (v : Fin (htL l)→Nat) :
    Exact (weight b) (htTree sk l i addr v) (treeRate b l) := by
  unfold htTree treeRate
  apply exact_bind (constant_gather _ _ _ (fun j=>leaf_exact _ _ _ _ _ _))
  intro leaves
  exact exact_bind (m:=0) (merkle_exact _ _ _ _ _ _ _ _) fun _ => exact_pure _ _

theorem tree_blocks (sk : SecretKey) (l : Fin 4) (i : Nat) (addr : BitVec 64) (v : Fin (htL l)→Nat) :
    Exact (weight true) (htTree sk l i addr v) (_root_.Sparse2928.Cost.tree l) := by
  rw [show _root_.Sparse2928.Cost.tree l=treeRate true l by clear v; revert l;decide +kernel]
  exact tree_exact _ _ _ _ _ _

def endRate (shape : GuardShape) := 1+(shape.caps (Fin.last shape.depth)+1)
def layerRate (shape : GuardShape) (j : Fin shape.depth) := 2^(j.val+1)*shape.caps j.castSucc+2^j.val*1
def ownerRate (shape : GuardShape) := 2^shape.depth*endRate shape+(((List.finRange shape.depth).reverse.map (layerRate shape)).sum)

theorem guard_leaf (b : Bool) {shape : GuardShape} (sk : SecretKey) (s : Fin 11) (r : OpenRow shape)
    (who i : Nat) (next : Option Table) : Exact (weight b) (guardedLeaf sk s r who i next) (endRate shape) := by
  unfold guardedLeaf endRate
  apply exact_bind (packet _ 1 (by cases b <;> rfl));intro v
  apply exact_bind (expose_exact _ _ _ _ _ _ _ _ _);rintro ⟨z,opening⟩
  exact exact_bind (m:=0) (packet _ 1 (by cases next <;> cases b <;> rfl)) fun y=>exact_pure _ _

theorem guard_level (b : Bool) {shape : GuardShape} (s : Fin 11) (r : OpenRow shape)
    (who : Nat) (acc : Table×List Label) (j : Fin shape.depth) :
    Exact (weight b) (guardLevel s r who acc j) (layerRate shape j) := by
  unfold guardLevel layerRate
  apply exact_bind (constant_gather _ _ _ (fun i=>expose_exact _ _ _ _ _ _ _ _ _));intro v
  apply exact_bind (m:=0) (constant_gather _ _ _ (fun i=>parent_cost _ _ _ _ _ _ _ _))
  exact fun parents=>exact_pure _ _

theorem guard_row (b : Bool) {shape : GuardShape} (sk : SecretKey) (s : Fin 11) (r : OpenRow shape)
    (who : Nat) (next : Option Table) : Exact (weight b) (guardedRow sk s r who next) (ownerRate shape) := by
  unfold guardedRow ownerRate
  apply exact_bind (constant_gather _ _ _ (fun i=>guard_leaf _ _ _ _ _ _ _));intro leaves
  apply exact_bind (m:=0)
  · exact exact_fold (weight b) (guardLevel s r who) (layerRate shape) (guard_level b s r who) _ _
  · rintro ⟨a,z⟩;exact exact_pure _ _

theorem owner_exact (b : Bool) {shape : GuardShape} (sk : SecretKey) (s : Fin 11) (r : OpenRow shape)
    (n : Nat) (next : Option Table) : Exact (weight b) (owners sk s r n next) (n*ownerRate shape) := by
  unfold owners
  exact exact_bind (m:=0) (constant_gather _ _ _ (fun i=>guard_row _ _ _ _ _ _)) fun _=>exact_pure _ _

def middleRate (s : Fin 10) := (if s.val=0 then 64 else 256)*ownerRate middleShape

theorem middle_exact (b : Bool) (sk : SecretKey) (t : SampleTape.Fields) (acc : Table×List Label) (s : Fin 10) :
    Exact (weight b) (forestMiddle sk t acc s) (middleRate s) := by
  unfold forestMiddle middleRate
  exact exact_bind (m:=0) (owner_exact _ _ _ _ _ _) fun _=>exact_pure _ _

attribute [local irreducible] guardedRow owners forestMiddle merkle gather

theorem forest_exact (b : Bool) (sk : SecretKey) (t : SampleTape.Fields) :
    Exact (weight b) (forestSign sk t) 818431 := by
  unfold forestSign
  rw [show 818431=256*ownerRate terminalShape+(((List.finRange 10).reverse.map middleRate).sum+(2^6-1+0)) by decide +kernel]
  apply exact_bind (owner_exact _ _ _ _ _ _);intro term
  apply exact_bind (exact_fold (weight b) (forestMiddle sk t) middleRate (middle_exact b sk t) (List.finRange 10).reverse term);rintro ⟨rs,opens⟩
  exact exact_bind (merkle_exact _ _ _ _ _ _ _ _) fun _=>exact_pure _ _

theorem forest_blocks (sk : SecretKey) (t : SampleTape.Fields) :
    Exact (weight true) (forestSign sk t) _root_.Sparse2928.Cost.forest := by
  rw [_root_.Sparse2928.Cost.forest_blocks];exact forest_exact _ _ _

end ShrincsGolfCandidate.Sparse2928.SignCost
#print axioms ShrincsGolfCandidate.Sparse2928.SignCost.tree_blocks
#print axioms ShrincsGolfCandidate.Sparse2928.SignCost.forest_blocks
