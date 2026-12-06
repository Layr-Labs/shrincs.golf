import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Semantics.TopTree
import ShrincsGolfCandidate.Caps2833.Logical.GateMass
import ShrincsGolfCandidate.Caps2833.PacketModel

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The signer exposes the projected sibling, even though its final merge result is
carried to the next WOTS challenge as the full 256-bit digest. -/
def siblings (row : Nat→Nat→Dig) : Nat → Nat → Nat → List Nat
 | 0,_,_=>[]
 | k+1,d,i=>project 112 (row d (if i%2=0 then i+1 else i-1)) :: siblings row k (d+1) (i/2)

def climbWire (merge : Nat→Nat→Nat→Nat→Dig) : List Nat → Nat → Nat → Dig → Dig
 | [],_,_,raw=>raw
 | sib::tail,d,i,raw=>
    let j:=i/2
    let cur:=project 112 raw
    let parent:=if i%2=0 then merge (d+1) j cur sib else merge (d+1) j sib cur
    climbWire merge tail (d+1) j parent

def rawMerge (merge : Nat→Nat→Nat→Nat→Dig) (d i : Nat) (a b : Dig) : Dig :=
  merge d i (project 112 a) (project 112 b)

theorem siblings_size (row : Nat→Nat→Dig) (k d i : Nat) : (siblings row k d i).length=k := by
  induction k generalizing d i with
  | zero=>rfl
  | succ k ih=>simp [siblings,ih]

theorem plainPath (leaf : Nat→Dig) (merge : Nat→Nat→Nat→Nat→Dig) (k d i : Nat) (x : Dig) :
  climbWire merge (siblings (HonestLayer.full leaf (rawMerge merge)) k d i) d i x =
  HonestLayer.climb (rawMerge merge) (HonestLayer.full leaf (rawMerge merge)) k d i x := by
  induction k generalizing d i x with
  | zero=>rfl
  | succ k ih=>simp only [siblings,climbWire,HonestLayer.climb,rawMerge];split <;> simp only [*] <;> apply ih

theorem mixedPath (leaf : Nat→Dig) (merge : Nat→Nat→Nat→Nat→Dig) (k d i : Nat) (x : Dig) :
  climbWire merge (siblings (TopTree.row leaf (rawMerge merge)) k d i) d i x =
  TopTree.climb leaf (rawMerge merge) k d i x := by
  induction k generalizing d i x with
  | zero=>rfl
  | succ k ih=>simp only [siblings,climbWire,TopTree.climb,rawMerge];split <;> simp only [*] <;> apply ih

theorem pathNormal (leaf : Nat→Dig) (merge : Nat→Nat→Nat→Nat→Dig) (k : Nat) (idx : Fin (2^k)) :
   climbWire merge (siblings (HonestLayer.full leaf (rawMerge merge)) k 0 idx.val) 0 idx.val (leaf idx.val) =
      HonestLayer.full leaf (rawMerge merge) k 0 := by
  rw [plainPath,HonestLayer.normal_path]

theorem pathDeep (leaf : Nat→Dig) (merge : Nat→Nat→Nat→Nat→Dig) (idx : Fin 124) :
   climbWire merge (siblings (TopTree.row leaf (rawMerge merge)) 9 0 idx.val) 0 idx.val (leaf idx.val) =
      TopTree.row leaf (rawMerge merge) 9 0 := by rw [mixedPath,TopTree.deep_path]

theorem pathShort (leaf : Nat→Dig) (merge : Nat→Nat→Nat→Nat→Dig) (idx : Fin 194) :
   climbWire merge (siblings (TopTree.row leaf (rawMerge merge)) 8 1 (idx.val+62)) 1 (idx.val+62) (leaf (idx.val+124)) =
      TopTree.row leaf (rawMerge merge) 9 0 := by rw [mixedPath,TopTree.short_path]

#print axioms pathNormal
#print axioms pathDeep
#print axioms pathShort
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Route, layer, tree, leaf, chain. The top-level route is selected per top leaf. -/
abbrev StartFn := Bool → Nat → Nat → Nat → Nat → Nat

def leafRoute (r : Bool) (l lf : Nat) := if l=3 then decide (124≤lf) else r

def step (h : Hash) (l tree lf c j v : Nat) := chainValue h (chainQuery l lf tree c j v)

def endpoints (h : Hash) (seeds : StartFn) (r : Bool) (l tree lf : Nat)
    (digits : Nat→Nat) : List Nat :=
   let s:=params r l
   List.ofFn (fun c : Fin s.len=>HonestLayer.chain (step h l tree lf c.val) 0 (digits c.val) (seeds r l tree lf c.val))

def leafFull (h : Hash) (seeds : StartFn) (r : Bool) (l tree lf : Nat) : Dig :=
   let cls:=leafRoute r l lf
   let s:=params cls l
   h (leafQuery l lf tree (endpoints h seeds cls l tree lf s.cap))

def merge (h : Hash) (l tree level idx left right : Nat) : Dig := h (mergeQuery l level idx tree left right)

def treeRow (h : Hash) (seeds : StartFn) (r : Bool) (l tree : Nat) : Nat→Nat→Dig :=
  if l=3 then TopTree.row (leafFull h seeds false l tree) (rawMerge (merge h l tree))
  else HonestLayer.full (leafFull h seeds r l tree) (rawMerge (merge h l tree))

def treeRootWith (h : Hash) (seeds : StartFn) (r : Bool) (l tree : Nat) : Dig :=
  treeRow h seeds r l tree (if l=3 then 9 else (params r l).height) 0

def authWith (h : Hash) (seeds : StartFn) (p : Position) (l : Fin 4) : List Nat :=
  siblings (treeRow h seeds (route p) l.val (treeId p l)) (params (route p) l.val).height
    (firstLevel p l) (pathIndex p l)

theorem leafClass (p : Position) (l : Fin 4) : leafRoute (route p) l.val (leafId p l)=route p := by
  by_cases h : l.val=3 <;> simp [leafRoute,leafId,Address.physical,h,route]

theorem topLeaf (h : Hash) (seeds : StartFn) (r : Bool) (tree lf : Nat) :
  leafFull h seeds r 3 tree lf=leafFull h seeds false 3 tree lf := rfl

theorem authWith_size (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) :
 (authWith h s p l).length=(params (route p) l.val).height := siblings_size ..

theorem leafCanonical (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) :
  h (leafQuery l.val (leafId p l) (treeId p l)
      (endpoints h s (route p) l.val (treeId p l) (leafId p l) (params (route p) l.val).cap)) =
  leafFull h s (route p) l.val (treeId p l) (leafId p l) := by
  unfold leafFull;rw [leafClass]

theorem authenticated (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) :
  climbWire (merge h l.val (treeId p l)) (authWith h s p l) (firstLevel p l) (pathIndex p l)
    (leafFull h s (route p) l.val (treeId p l) (leafId p l)) =
  treeRootWith h s (route p) l.val (treeId p l) := by
  by_cases ht : l.val=3
  · have el : l=3:=Fin.ext ht
    subst l
    have bound:=p.1.isLt
    by_cases deep : p.1.val<124
    · have r : route p=false:=by simp [route,show ¬124≤p.1.val by omega]
      simp only [authWith,treeRootWith,treeRow,firstLevel,pathIndex,leafId,treeId,Address.physical,
        ht,r,Bool.false_eq_true,and_false,if_false,if_true]
      exact pathDeep _ _ ⟨p.1.val,deep⟩
    · have r : route p=true:=by simp [route,show 124≤p.1.val by omega]
      let idx : Fin 194 := ⟨p.1.val-124,by omega⟩
      have hx : idx.val+62=p.1.val-62 := by dsimp [idx];omega
      have hy : idx.val+124=p.1.val := by dsimp [idx];omega
      have ex:=pathShort (leafFull h s false 3 0) (merge h 3 0) idx
      rw [hx,hy] at ex
      simpa only [authWith,treeRootWith,treeRow,firstLevel,pathIndex,leafId,treeId,Address.physical,
        ht,r,and_self,if_true,topLeaf,show (params true 3).height=8 by decide] using ex
  · have idx : leafId p l < 2^(params (route p) l.val).height := by simpa [pathIndex,ht] using pathIndex_lt p l
    simpa only [authWith,treeRootWith,treeRow,firstLevel,pathIndex,ht,false_and,if_false] using
       (pathNormal (leafFull h s (route p) l.val (treeId p l)) (merge h l.val (treeId p l))
          (params (route p) l.val).height ⟨leafId p l,idx⟩)

theorem top_shared (h : Hash) (s : StartFn) (r : Bool) :
  treeRootWith h s r 3 0=treeRootWith h s false 3 0 := rfl

#print axioms leafCanonical
#print axioms authenticated
#print axioms top_shared
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf
set_option autoImplicit false

structure Location where
  first : Nat
  size : Nat
  slot : Nat
 deriving Repr, DecidableEq

def startLocation (r : Bool) (l lf c : Nat) : Location :=
 if l=3 then
   if lf<124 then
     let v:=lf*21+c
     if v<2560 then ⟨258*(v/512),512,v%512⟩ else ⟨1290,44,v-2560⟩
   else
     let v:=(lf-124)*20+c
     if v<3584 then ⟨1314+258*(v/512),512,v%512⟩ else ⟨3120,296,v-3584⟩
 else
   let v:=lf*(params r l).len+c
   ⟨258*(v/512),512,v%512⟩

def start (h : Hash) (sk : SecretKey) : StartFn := fun r l tree lf c =>
  let loc:=startLocation r l lf c
  PacketModel.node loc.size (fun i=>h (privateQuery sk 45 l tree (loc.first+i))) loc.slot

theorem start_lt (h : Hash) (sk : SecretKey) (r : Bool) (l tree lf c : Nat) :
  start h sk r l tree lf c < ChainSize := by
  exact PacketModel.node_lt _ _ _

def treeRoot (h : Hash) (sk : SecretKey) (r : Bool) (l tree : Nat) : Dig :=
  treeRootWith h (start h sk) r l tree

def keygen (h : Hash) (sk : SecretKey) : PublicKey := BitVec.ofNat 128 (project 112 (treeRoot h sk false 3 0))

#print axioms start_lt
end ShrincsGolfCandidate.Caps2833.Logical
end
