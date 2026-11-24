import ShrincsGolfCandidate.ShrincsSecurityCircuitWots
import ShrincsGolfCandidate.ShrincsSecurityCircuitIndices
/-! Honest FORS and XMSS subtree values, including the public root, in the sampled SHA2 circuit. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCircuitTrees
open ShrincsGolf SLHDSA
open ShrincsSecurityHashSites ShrincsSecurityCircuitWots
open ShrincsWotsSecurity (rawPrimitives)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def forestBase (t : BitVec 36) (k : BitVec 9) : Adrs := ⟨0,t.toNat,3,k.toNat,0,0⟩

def forestRoot (hash : ShrincsGolf.Hash) (seed : Node) (t : BitVec 36) (k : BitVec 9) :=
  PerfectMerkleTree.merkleRoot (forsLeaf (rawPrimitives hash) seed pub (forestBase t k))
    (forsNodeHash (rawPrimitives hash) pub (forestBase t k))

theorem forest (hash : ShrincsGolf.Hash) (seed : Node) (t : BitVec 36) (k : BitVec 9) (n : Nat) (hn : n < 14)
    (i : BitVec 17) (hi : i.toNat < 2^(17-n)) :
    label hash seed (.forest t k ⟨n,hn⟩ i) = forestRoot hash seed t k n i.toNat := by
  induction n generalizing i with
  | zero => rw [equation,forestRoot,PerfectMerkleTree.merkleRoot_zero,forsLeaf_eq_f]; rfl
  | succ n ih =>
    obtain ⟨hl,hr,hbl,hbr⟩ := ShrincsSecurityCircuitIndices.children (by decide) (by omega) i hi
    have el := ih (by omega) (i+i) hbl
    have er := ih (by omega) (i+i+1) hbr
    rw [hl] at el; rw [hr] at er
    rw [equation,forestRoot,PerfectMerkleTree.merkleRoot_succ,forsNodeHash_eq_h]
    change (rawPrimitives hash).H pub (address (.forest t k ⟨n+1,hn⟩ i))
      (label hash seed (.forest t k ⟨n,by omega⟩ (i+i))) (label hash seed (.forest t k ⟨n,by omega⟩ (i+i+1))) = _
    rw [el,er]; rfl

theorem forest_public (hash : ShrincsGolf.Hash) (seed : Node) (t : BitVec 36) (k : BitVec 9) :
    label hash seed (.roots t k) = forsPkGen (rawPrimitives hash) seed pub (forestBase t k) := by
  rw [equation,forsPkGen_eq_tl,Vector.toList_ofFn]
  apply congrArg ((rawPrimitives hash).Tl pub (address (.roots t k)))
  change (List.ofFn (fun i : Fin 10 => (Sum.inr (.forest t k 13 (BitVec.ofNat 17 i.val)) : Source))).map _ = List.ofFn _
  rw [List.map_ofFn]
  apply congrArg (fun f : Fin 10 → Node => List.ofFn f)
  funext i
  have he : (BitVec.ofNat 17 i.val).toNat = i.val := Nat.mod_eq_of_lt (by omega)
  have h := forest hash seed t k 13 (by decide) (BitVec.ofNat 17 i.val) (by rw [he]; omega)
  rw [he] at h
  rw [forsRoot_eq_merkleRoot]
  exact h

def xmssSite (l : Fin 5) (t : BitVec 36) : (n : Nat) → n ≤ 9 → BitVec 9 → Site
  | 0,_,i => .wots l t i
  | n+1,hn,i => .xmss l t ⟨n,by omega⟩ i

def xmssRoot (hash : ShrincsGolf.Hash) (seed : Node) (l : Fin 5) (t : BitVec 36) :=
  PerfectMerkleTree.merkleRoot (xmssLeaf (rawPrimitives hash) seed pub (base l t 0))
    (xmssNodeHash (rawPrimitives hash) pub (base l t 0))

private theorem xmss_children (hash : ShrincsGolf.Hash) (seed : Node) (l : Fin 5) (t : BitVec 36) (n : Nat) (hn : n < 9) (i : BitVec 9) :
    label hash seed (.xmss l t ⟨n,hn⟩ i) = (rawPrimitives hash).H pub (address (.xmss l t ⟨n,hn⟩ i))
      (label hash seed (xmssSite l t n (by omega) (i+i))) (label hash seed (xmssSite l t n (by omega) (i+i+1))) := by
  rw [equation]; cases n <;> rfl

theorem xmss (hash : ShrincsGolf.Hash) (seed : Node) (l : Fin 5) (t : BitVec 36) (n : Nat) (hn : n ≤ 9)
    (i : BitVec 9) (hi : i.toNat < 2^(9-n)) :
    label hash seed (xmssSite l t n hn i) = xmssRoot hash seed l t n i.toNat := by
  induction n generalizing i with
  | zero => rw [xmssRoot,PerfectMerkleTree.merkleRoot_zero,xmssLeaf_eq_wotsPkGen]; exact wots hash seed l t i
  | succ n ih =>
    obtain ⟨hl,hr,hbl,hbr⟩ := ShrincsSecurityCircuitIndices.children (by decide) (by omega) i hi
    have el := ih (by omega) (i+i) hbl
    have er := ih (by omega) (i+i+1) hbr
    rw [hl] at el; rw [hr] at er
    rw [xmssSite,xmss_children,xmssRoot,PerfectMerkleTree.merkleRoot_succ,xmssNodeHash_eq_h,el,er]
    rfl

end ShrincsGolfCandidate.ShrincsSecurityCircuitTrees
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitTrees.forest_public
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitTrees.xmss
