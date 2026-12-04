import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperSites
import ShrincsGolfCandidate.Sparse2928.Proof.SparseHtReplay

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 750000

/-- One real upper signing operation fixes all its chain starting heights. -/
structure Issued where
  layer : Fin 4
  tree : Word
  leaf : Nat
  remaining : Nat → Nat

def Visited (history : List Issued) (l : Fin 4) (t : Word) (i : Nat) : Prop :=
  ∃ r ∈ history, r.layer=l ∧ r.tree=t ∧ r.leaf=i

def ChainVisible (history : List Issued) (l : Fin 4) (t : Word) (i j k : Nat) : Prop :=
  j < htL l ∧ k ≤ htW l-1 ∧
    ∃ r ∈ history, r.layer=l ∧ r.tree=t ∧ r.leaf=i ∧ htW l-1-r.remaining j ≤ k

def MerkleVisible (history : List Issued) (l : Fin 4) (t : Word) (height i : Nat) : Prop :=
  (l=3 ∧ t=0 ∧ height=htH l ∧ i=0) ∨
    ∃ r ∈ history, r.layer=l ∧ r.tree=t ∧ i/2 = r.leaf/2^(height+1)

def Visible (history : List Issued) : Site → Prop
  | .seed l t i j => ChainVisible history l t i j 0
  | .link l t i j k => ChainVisible history l t i j (k.val+1)
  | .leaf l t i => MerkleVisible history l t 0 i
  | .branch l t i h => MerkleVisible history l t (h.val+1) i

theorem both_children (history : List Issued) (l : Fin 4) (t : Word) (h p : Nat)
    (below : h<htH l) :
    MerkleVisible history l t h (2*p) ↔ MerkleVisible history l t h (2*p+1) := by
  have a : 2*p/2=p := by omega
  have b : (2*p+1)/2=p := by omega
  simp only [MerkleVisible,ne_of_lt below,and_false,false_and,false_or,a,b]

theorem ends_visible (history : List Issued) (l : Fin 4) (t : Word) (i j : Nat)
    (range : j<htL l) : ChainVisible history l t i j (htW l-1) ↔ Visited history l t i := by
  simp [ChainVisible,Visited,range]

theorem chain_monotone (history : List Issued) (l : Fin 4) (t : Word) (i j k : Nat)
    (before : k<htW l-1) (visible : ChainVisible history l t i j k) :
    ChainVisible history l t i j (k+1) := by
  obtain ⟨hj,_,r,hr,hl,ht,hi,hk⟩ := visible
  exact ⟨hj,before,r,hr,hl,ht,hi,by omega⟩

theorem leaf_closed (history : List Issued) (l : Fin 4) (t : Word) (i : Nat) :
    Visited history l t i → MerkleVisible history l t 0 i := by
  rintro ⟨r,hr,hl,ht,hi⟩
  exact Or.inr ⟨r,hr,hl,ht,by simp [hi]⟩

theorem parent_closed (history : List Issued) (l : Fin 4) (t : Word) (h p : Nat)
    (below : h<htH l) (a : MerkleVisible history l t h (2*p)) :
    MerkleVisible history l t (h+1) p := by
  obtain a|⟨r,hr,hl,ht,hi⟩ := a
  · omega
  · right
    refine ⟨r,hr,hl,ht,?_⟩
    have root : p = r.leaf/2^(h+1) := by omega
    rw [root,Nat.div_div_eq_div_mul,pow_succ (2:Nat) (h+1)]

/-- Every actual upper authentication level places a pair of siblings together
in the revealed/derivable closure of the signed path. -/
theorem issued_path (r : Issued) (history : List Issued) (old : r ∈ history) (h : Nat)
    (below : h<htH r.layer) :
    MerkleVisible history r.layer r.tree h (2*(r.leaf/2^(h+1))) ∧
      MerkleVisible history r.layer r.tree h (2*(r.leaf/2^(h+1))+1) := by
  have left : MerkleVisible history r.layer r.tree h (2*(r.leaf/2^(h+1))) :=
    Or.inr ⟨r,old,rfl,rfl,by omega⟩
  exact ⟨left,(both_children history r.layer r.tree h _ below).mp left⟩

theorem start_disclosed (r : Issued) (history : List Issued) (old : r ∈ history) (j : Fin (htL r.layer)) :
    ChainVisible history r.layer r.tree r.leaf j.val (htW r.layer-1-r.remaining j.val) :=
  ⟨j.isLt,Nat.sub_le _ _,r,old,rfl,rfl,rfl,le_rfl⟩

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.issued_path
