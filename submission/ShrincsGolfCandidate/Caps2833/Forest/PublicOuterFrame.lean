import ShrincsGolfCandidate.Caps2833.Forest.Root
import ShrincsGolfCandidate.Caps2833.Forest.DigitFacts
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Forest.Opening

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

def outerInput (g : Location→BitVec 256) (p : Position) (n i : Nat) : Nat :=
  if n=3+(canonical p).route.toNat then project false (g (headerSite (mergeTag 0 i 0 0) (flat p)))
  else project true (g (headerSite (outerTag n i) (flat p)))

theorem outer_query (z : Guards) (g : Location→BitVec 256) (p:Position) (n i:Nat) :
    (outerNode p n i).query z g=nodeQuery (flat p) (outerTag n i)
      (outerInput g p (n+1) (2*i)) (outerInput g p (n+1) (2*i+1)) (decide (¬n+1=3+(canonical p).route.toNat)) := by
  by_cases first:n+1=3+(canonical p).route.toNat
  · simp [Node.query,outerNode,outerInput,first,outputFrom,Input.read]
  · simp [Node.query,outerNode,outerInput,first,outputFrom,Input.read]

#print axioms outer_query
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem site_pos (p : Position) (t : Nat) : positionOf (headerSite t (flat p)).2.toNat=some p := by
  have b:=flat_bound p
  simpa only [headerSite,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : flat p<2^64)] using position_of_flat p

theorem guard_parts (r o idx k : Nat) (a : r<12) (b : o<256) (c : idx<16) (d : k<16) :
    let t:=guardTag r o idx k
    t<2^64 ∧ t%256=4 ∧ t/256%16=r ∧ t/4096%256=o ∧ t/2^20%16=idx ∧ t/2^24=k ∧ t/2^24%16=k := by
  unfold guardTag;dsimp;omega

theorem leaf_parts (r o idx : Nat) (a : r<12) (b : o<256) (c : idx<16) :
    let t:=leafTag r o idx
    t<2^64 ∧ t%256=8 ∧ t/256%16=r ∧ t/4096%256=o ∧ t/2^20=idx := by
  unfold leafTag;dsimp;omega

theorem chain_parts (r o col idx k : Nat) (a : r<12) (b : o<256) (c : col<4) (d : idx<32) (e : k<32) :
    let t:=chainTag r o col idx k
    t<2^64 ∧ t%256=12 ∧ t/256%16=r ∧ t/4096%256=o ∧ t/2^20%8=col ∧ t/2^23%32=idx ∧
    t/2^28=k ∧ t/2^28%32=k := by
  unfold chainTag;dsimp;omega

theorem merge_parts (r o col idx : Nat) (a : r<12) (b : o<256) (c : col<4) (d : idx<16) :
    let t:=mergeTag r o col idx
    t<2^64 ∧ t%256=16 ∧ t/256%16=r ∧ t/4096%256=o ∧ t/2^20%8=col ∧ t/2^23=idx := by
  unfold mergeTag;dsimp;omega

theorem outer_parts (l idx : Nat) (a : l<4) (b : idx<16) :
    let t:=outerTag l idx
    t<2^64 ∧ t%256=20 ∧ t/256%16=l ∧ t/4096=idx := by
  unfold outerTag;dsimp;omega

end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem owner_le_256 (p : Position) (r : Fin 12) : nOwners (canonical p) r≤256 := by
  unfold nOwners
  cases h : (canonical p).route <;> split <;> (first | decide | split <;>decide)
theorem depth_le_four (r : Fin 12) : rowDepth r≤4 := by
  unfold rowDepth;split <;> decide
theorem cap_range (p : Position) (r : Fin 12) (col : Nat) (inside : col< (rowCaps (canonical p).route r).length) :
    0<cap p r col ∧ cap p r col≤16 := by
  have check : ∀ (route : Bool) (row : Fin 12) (k : Fin 5), k.val<(rowCaps route row).length →
      0<((rowCaps route row)[k.val]?).getD 0 ∧ ((rowCaps route row)[k.val]?).getD 0≤16 := by decide +kernel
  have dims : ∀ (route : Bool) (row : Fin 12), (rowCaps route row).length≤5 := by decide +kernel
  exact check _ _ ⟨col,by have := dims (canonical p).route r;omega⟩ inside

theorem select_guard (p : Position) (r : Fin 12) (o idx k : Nat) (owner : o<nOwners (canonical p) r)
    (active : guarded r=true) (leaf : idx<2^(rowDepth r)) (step : k<cap p r (rowDepth r)) (phase : k<16) :
    candidate (headerSite (guardTag r o idx k) (flat p))=some (guardNode p r o idx k) := by
  have b : o<256 := lt_of_lt_of_le owner (owner_le_256 p r)
  have c : idx<16 := lt_of_lt_of_le leaf (Nat.pow_le_pow_right (by decide) (depth_le_four r))
  obtain ⟨bound,kind,row,own,col,st,_⟩:=guard_parts r o idx k r.isLt b c phase
  have pos := flat_bound p
  simp only [candidate,Option.bind_some,headerSite,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : flat p<2^64),position_of_flat p,Nat.mod_eq_of_lt bound,
    kind,row,own,col,st]
  simp [guard,r.isLt,owner,active,leaf,step]

theorem select_leaf (p : Position) (r : Fin 12) (o idx : Nat) (owner : o<nOwners (canonical p) r)
    (leaf : idx<2^(rowDepth r)) :
    candidate (headerSite (leafTag r o idx) (flat p))=some (leafNode p r o idx) := by
  have b : o<256 := lt_of_lt_of_le owner (owner_le_256 p r)
  have c : idx<16 := lt_of_lt_of_le leaf (Nat.pow_le_pow_right (by decide) (depth_le_four r))
  obtain ⟨bound,kind,row,own,col⟩:=leaf_parts r o idx r.isLt b c
  have pos := flat_bound p
  simp only [candidate,Option.bind_some,headerSite,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : flat p<2^64),position_of_flat p,Nat.mod_eq_of_lt bound,kind,row,own,col]
  simp [guard,r.isLt,owner,leaf]

theorem select_chain (p : Position) (r : Fin 12) (o col idx k : Nat) (owner : o<nOwners (canonical p) r)
    (depth : col<rowDepth r) (index : idx<2^(col+1)) (step : k<cap p r col) (phase : k<32) :
    candidate (headerSite (chainTag r o col idx k) (flat p))=some (chainNode p r o col idx k) := by
  have b : o<256 := lt_of_lt_of_le owner (owner_le_256 p r)
  have c : col<4 := lt_of_lt_of_le depth (depth_le_four r)
  have d : idx<32 := lt_of_lt_of_le index (Nat.pow_le_pow_right (by decide) (by omega : col+1≤5))
  obtain ⟨bound,kind,row,own,column,atIdx,st,_⟩:=chain_parts r o col idx k r.isLt b c d phase
  have pos := flat_bound p
  simp only [candidate,Option.bind_some,headerSite,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : flat p<2^64),position_of_flat p,Nat.mod_eq_of_lt bound,kind,row,own,column,atIdx,st]
  simp [guard,r.isLt,owner,depth,index,step]

theorem select_merge (p : Position) (r : Fin 12) (o col idx : Nat) (owner : o<nOwners (canonical p) r)
    (depth : col<rowDepth r) (index : idx<2^col) :
    candidate (headerSite (mergeTag r o col idx) (flat p))=some (mergeNode p r o col idx) := by
  have b : o<256 := lt_of_lt_of_le owner (owner_le_256 p r)
  have c : col<4 := lt_of_lt_of_le depth (depth_le_four r)
  have d : idx<16 := lt_of_lt_of_le index (Nat.pow_le_pow_right (by decide) (by omega : col≤4))
  obtain ⟨bound,kind,row,own,column,atIdx⟩:=merge_parts r o col idx r.isLt b c d
  have pos := flat_bound p
  simp only [candidate,Option.bind_some,headerSite,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : flat p<2^64),position_of_flat p,Nat.mod_eq_of_lt bound,kind,row,own,column,atIdx]
  simp [guard,r.isLt,owner,depth,index]

theorem select_outer (p : Position) (level idx : Nat) (depth : level<3+(canonical p).route.toNat)
    (index : idx<2^level) :
    candidate (headerSite (outerTag level idx) (flat p))=some (outerNode p level idx) := by
  have c : level<4 := by cases h : (canonical p).route <;> simp [h] at depth <;> omega
  have d : idx<16 := lt_of_lt_of_le index (Nat.pow_le_pow_right (by decide) (by omega : level≤4))
  obtain ⟨bound,kind,row,atIdx⟩:=outer_parts level idx c d
  have pos := flat_bound p
  simp only [candidate,Option.bind_some,headerSite,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : flat p<2^64),position_of_flat p,Nat.mod_eq_of_lt bound,kind,row,atIdx]
  simp [guard,depth,index]
#print axioms select_guard
#print axioms select_chain
#print axioms select_outer
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def chainHead (g : Location→BitVec 256) (pos tag shift seed : Nat) : Nat→Nat
 | 0=>seed
 | k+1=>project false (g (headerSite (tag+k*2^shift) pos))

theorem chain_value (h : Hash) (g : Location→BitVec 256) (pos tag shift seed n : Nat)
    (fixed : ∀ k < n,h (nodeQuery pos (tag+k*2^shift) (chainHead g pos tag shift seed k) 0 false)=
      g (headerSite (tag+k*2^shift) pos)) :
    chainM (m:=Id) h pos tag shift 0 seed n=chainHead g pos tag shift seed n := by
  induction n with
  | zero=>rfl
  | succ k ih=>
    rw [chain_add h pos tag shift 0 seed k 1,Nat.zero_add,ih (fun j lt=>fixed j (by omega))]
    change project false (h (nodeQuery pos (tag+k*2^shift) _ 0 false))=_
    exact congrArg (project false) (fixed k (by omega))

theorem guard_query (z : Guards) (g : Location→BitVec 256)
    (p : Position) (r : Fin 12) (o idx k : Nat) :
    (guardNode p r o idx k).query z g=nodeQuery (flat p) (guardTag r o idx k)
      (chainHead g (flat p) (guardTag r o idx 0) 24
        ((z (canonical p) r)[o*2^(rowDepth r)+idx]?.getD 0) k) 0 false := by
  cases k with
  | zero=>rfl
  | succ k=>
    unfold guardNode Node.query
    simp [Input.read,chainHead,outputFrom,guardTag]

theorem chain_query (z : Guards) (g : Location→BitVec 256) (p : Position)
    (r : Fin 12) (o col idx k : Nat) :
    (chainNode p r o col idx k).query z g=nodeQuery (flat p) (chainTag r o col idx k)
      (chainHead g (flat p) (chainTag r o col idx 0) 28
        (if col+1=rowDepth r then project false (g (headerSite (leafTag r o idx) (flat p)))
         else project false (g (headerSite (mergeTag r o (col+1) idx) (flat p)))) k) 0 false := by
  cases k with
  | zero=>
    by_cases leaf : col+1=rowDepth r <;> simp [chainNode,Node.query,Input.read,outputFrom,chainHead,leaf]
  | succ k=>simp [chainNode,Node.query,Input.read,outputFrom,chainHead,chainTag]

theorem guard_value (h : Hash) (z : Guards) (g : Location→BitVec 256)
    (p : Position) (r : Fin 12) (o idx n : Nat)
    (fixed : ∀ k < n,h ((guardNode p r o idx k).query z g)=g (headerSite (guardTag r o idx k) (flat p))) :
    chainM (m:=Id) h (flat p) (guardTag r o idx 0) 24 0
      ((z (canonical p) r)[o*2^(rowDepth r)+idx]?.getD 0) n=
      chainHead g (flat p) (guardTag r o idx 0) 24 ((z (canonical p) r)[o*2^(rowDepth r)+idx]?.getD 0) n := by
  apply chain_value
  intro k hk
  have eq:=fixed k hk
  rw [guard_query z g p r o idx k] at eq
  rw [show guardTag r o idx 0+k*2^24=guardTag r o idx k by simp [guardTag]]
  exact eq

theorem internal_value (h : Hash) (z : Guards) (g : Location→BitVec 256)
    (p : Position) (r : Fin 12) (o col idx n : Nat)
    (fixed : ∀ k < n,h ((chainNode p r o col idx k).query z g)=g (headerSite (chainTag r o col idx k) (flat p))) :
    let seed:=if col+1=rowDepth r then project false (g (headerSite (leafTag r o idx) (flat p)))
         else project false (g (headerSite (mergeTag r o (col+1) idx) (flat p)))
    chainM (m:=Id) h (flat p) (chainTag r o col idx 0) 28 0 seed n=
      chainHead g (flat p) (chainTag r o col idx 0) 28 seed n := by
  apply chain_value
  intro k hk
  have eq:=fixed k hk
  rw [chain_query z g p r o col idx k] at eq
  rw [show chainTag r o col idx 0+k*2^28=chainTag r o col idx k by simp [chainTag]]
  exact eq
#print axioms guard_value
#print axioms internal_value
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 240000

def guardAt (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (guards : Array Nat)
    (idx : Nat) : Nat × Saved :=
  let dep:=rowDepth r
  let cap:=(rowCaps d.route r)[dep]?.getD 0
  if guarded r then chainOpen (m:=Id) h (flat d.position) (4+(256*r.val+4096*ow)+idx*2^20) 24
    cap (guards[(ow*2^dep+idx)]?.getD 0)
    (if ow=ownerAt d r ∧ idx=d.leaves r then some (offset r,cap-d.digits r dep) else none)
  else (0,[])

def siblingAt (h : Hash) (d : Decoded) (r : Fin 12) (ow height child : Nat)
    (value : Nat × Saved) : Nat × Saved :=
  let k:=rowDepth r-(height+1)
  let cap:=(rowCaps d.route r)[k]?.getD 0
  let slot:=offset r+(guarded r).toNat+k
  let active:=ow=ownerAt d r ∧ child=((d.leaves r >>> height) ^^^ 1)
  let opened:=chainOpen (m:=Id) h (flat d.position) (12+(256*r.val+4096*ow+k*2^20)+child*2^23) 28
    cap value.1 (if active then some (slot,cap-d.digits r k) else none)
  (opened.1,value.2++opened.2)

theorem treeLeaf (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat) (idx : Nat) :
    treeM (m:=Id) h d r ow next guards 0 idx=
    (let g:=guardAt h d r ow guards idx
     let c:=if r.val=11 then 0 else next[ow%16*16+idx]?.getD 0
     (project false (h (nodeQuery (flat d.position) (8+(256*r.val+4096*ow)+idx*2^20) g.1 c false)),g.2)) := by
  change Query → Id (BitVec 256) at h
  cases hg : guarded r <;> simp only [treeM,guardAt,hg,if_true,if_false,Bool.false_eq_true] <;> rfl

theorem treeFork (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat) (n i : Nat) :
    treeM (m:=Id) h d r ow next guards (n+1) i=
    (let k:=rowDepth r-(n+1)
     let t:=256*r.val+4096*ow+k*2^20
     let l:=siblingAt h d r ow n (2*i) (treeM (m:=Id) h d r ow next guards n (2*i))
     let b:=siblingAt h d r ow n (2*i+1) (treeM (m:=Id) h d r ow next guards n (2*i+1))
     (project false (h (nodeQuery (flat d.position) (16+t+i*2^23) l.1 b.1 false)),l.2++b.2)) := rfl

theorem sibling_root (h : Hash) (d : Decoded) (r : Fin 12) (ow n child : Nat) (v : Nat×Saved) :
    (siblingAt h d r ow n child v).1=
    (let k:=rowDepth r-(n+1)
     chainM (m:=Id) h (flat d.position) (12+(256*r.val+4096*ow+k*2^20)+child*2^23) 28 0 v.1
      ((rowCaps d.route r)[k]?.getD 0)) := chainOpen_value .. 

theorem subtree_mem (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat) (height i : Nat)
    (q : Nat×Nat) (hq : q∈(treeM (m:=Id) h d r ow next guards height i).2) :
    q∈(treeM (m:=Id) h d r ow next guards (height+1) (i/2)).2 := by
  rw [treeFork]
  change q∈_++_
  by_cases even : i%2=0
  · have eq : 2*(i/2)=i := by omega
    apply List.mem_append_left
    change q∈_++_
    apply List.mem_append_left
    rwa [eq]
  · have eq : 2*(i/2)+1=i := by omega
    apply List.mem_append_right
    change q∈_++_
    apply List.mem_append_left
    rwa [eq]

theorem subtree_to_root (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat)
    (height max leaf : Nat) (bh : height≤max) (bl : leaf<2^max) (q : Nat×Nat)
    (hq : q∈(treeM (m:=Id) h d r ow next guards height (leaf >>> height)).2) :
    q∈(treeM (m:=Id) h d r ow next guards max 0).2 := by
  have up : ∀ a, height≤a → q∈(treeM (m:=Id) h d r ow next guards a (leaf >>> a)).2 := by
    intro a ha
    induction a,ha using Nat.le_induction with
    | base=>exact hq
    | succ a _ ih => rw [Nat.shiftRight_succ];exact subtree_mem _ _ _ _ _ _ _ _ _ ih
  have zero : leaf >>> max=0 := by rw [Nat.shiftRight_eq_div_pow];exact Nat.div_eq_of_lt bl
  simpa only [zero] using up max bh

#print axioms subtree_to_root
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 250000

def topHash (h : Hash) (d : Decoded) (j n : Nat) (v : Array Nat) (i : Nat) : BitVec 256 :=
  h (nodeQuery (flat d.position) (20+256*n+4096*i) (v[2*i]?.getD 0) (v[2*i+1]?.getD 0) (decide (0<j)))

def nextTop (h : Hash) (d : Decoded) (j n : Nat) (v : Array Nat) :=
  tabulateTree (fun i => (project true (topHash h d j n v i),topHash h d j n v i)) 0 (2^n)

def topSibling (d : Decoded) (j : Nat) (v : Array Nat) : Nat × Nat :=
  (49+j,v[((d.owner >>> j) ^^^ 1)]?.getD 0)

theorem top_unfold (h : Hash) (d : Decoded) (j n : Nat) (v : Array Nat) (saved : Saved) :
    topBuild (m:=Id) h d j v saved (n+1)=
    (let more:=topSibling d j v::saved
     let s:=nextTop h d j n v
     if n=0 then (s.2,more) else topBuild (m:=Id) h d (j+1) s.1 more n) := by rfl

theorem top_mem (h : Hash) (d : Decoded) (j n : Nat) (v : Array Nat) (saved : Saved) :
    ∀ q∈saved, q∈(topBuild (m:=Id) h d j v saved n).2 := by
  induction n generalizing j v saved with
  | zero=>exact fun _ hq=>hq
  | succ n ih =>
    rw [top_unfold]
    intro q hq
    split
    · exact List.mem_cons_of_mem _ hq
    · exact ih _ _ _ q (List.mem_cons_of_mem _ hq)

theorem top_input (h : Hash) (d : Decoded) (j n : Nat) (v : Array Nat) (saved : Saved) :
   topSibling d j v∈(topBuild (m:=Id) h d j v saved (n+1)).2 := by
  rw [top_unfold]
  split
  · exact List.mem_cons_self
  · apply top_mem
    exact List.mem_cons_self

theorem top_pair (v : Array Nat) (i : Nat) :
    (if i%2=0 then (v[i]?.getD 0,v[i^^^1]?.getD 0) else
      (v[i^^^1]?.getD 0,v[i]?.getD 0))=(v[2*(i/2)]?.getD 0,v[2*(i/2)+1]?.getD 0) := by
  rw [sibling_parity]
  split <;> rename_i hh
  · have eq : 2*(i/2)=i := by omega
    simp [hh,eq]
  · have eq : 2*(i/2)=i-1 := by omega
    have eq' : 2*(i/2)+1=i := by omega
    rw [eq',eq]

theorem top_auth (h : Hash) (d : Decoded) (op : Nat→Nat) (j n : Nat)
    (v : Array Nat) (saved : Saved) (bound : d.owner >>> j<2^n)
    (matchSaved : ∀ q∈(topBuild (m:=Id) h d j v saved n).2,op q.1=q.2) :
    finishM (m:=Id) h d op j (j+n) (v[d.owner >>> j]?.getD 0) n=
      (topBuild (m:=Id) h d j v saved n).1 := by
  change Query → Id (BitVec 256) at h
  have ib {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
  have ip {α : Type} (x : α) : (pure x : Id α) = x := rfl
  induction n generalizing j v saved with
  | zero=>rfl
  | succ n ih =>
    have sibling:=matchSaved _ (top_input h d j n v saved)
    change op (49+j) = v[(d.owner >>> j) ^^^ 1]?.getD 0 at sibling
    have level : j+(n+1)-1-j=n := by omega
    let i:=d.owner >>> j
    have hi : i/2<2^n := by change i<2^(n+1) at bound;rw [pow_succ] at bound;omega
    have val := top_pair v (d.owner >>> j)
    simp only [finishM,ib,ip,level,sibling]
    rw [val]
    change (if n=0 then topHash h d j n v (i/2) else
      finishM (m:=Id) h d op (j+1) (j+(n+1)) (project true (topHash h d j n v (i/2))) n)=_
    rw [top_unfold]
    by_cases zero : n=0
    · subst n
      simp only [if_true]
      have idx : i/2=0 := by simpa only [pow_zero,Nat.lt_one_iff] using hi
      rw [idx]
      rfl
    · simp only [zero,if_false]
      let next:=nextTop h d j n v
      let more:=topSibling d j v::saved
      have idx : d.owner >>> (j+1)=i/2 := Nat.shiftRight_succ ..
      have hv : next.1[d.owner >>> (j+1)]?.getD 0=project true (topHash h d j n v (i/2)) := by
        rw [idx]
        exact congrArg (fun q : Option Nat=>q.getD 0) (tabulateTree_read _ _ _ _ hi)
      have recur := ih (j+1) next.1 more (by simpa only [idx] using hi) (by
        intro q hq
        apply matchSaved
        rwa [top_unfold,if_neg zero])
      rw [show j+(n+1)=j+1+n by omega,←hv]
      exact recur

#print axioms top_auth
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem outer_bounds (j n h i:Nat) (span:j+(n+1)=h) (inside:i<2^n) :
    n<h ∧ 2*i<2^(n+1) ∧ 2*i+1<2^(n+1) ∧ decide (0<j)=decide (n+1≠h) :=by
  rw [pow_succ]
  refine ⟨by omega,by omega,by omega,?_⟩
  by_cases a:0<j
  · have b:n+1≠h:=by omega
    simp only [decide_eq_true a,decide_eq_true b]
  · have b:n+1=h:=by omega
    simp only [decide_eq_false a,decide_eq_false (not_not_intro b)]

theorem args_hash (h:Hash) (z:Guards) (g:Location→BitVec 256) (p:Position) (j n i:Nat) (v:Array Nat)
    (x:v[2*i]?.getD 0=outerInput g p (n+1) (2*i)) (y:v[2*i+1]?.getD 0=outerInput g p (n+1) (2*i+1))
    (flag:decide (0<j)=decide (¬n+1=3+(canonical p).route.toNat)) :
    topHash h (canonical p) j n v i=h ((outerNode p n i).query z g) :=by
  have swap: (outerNode p n i).query z g=nodeQuery (flat p) (outerTag n i)
      (v[2*i]?.getD 0) (v[2*i+1]?.getD 0) (decide (0<j)) :=by
    rw [outer_query,x,y,flag]
  exact congrArg h swap.symm
#print axioms args_hash
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 240000
def Agrees (op : Nat→Nat) (captured : Saved) : Prop := ∀ p∈captured,op p.1=p.2

theorem agree_append {op : Nat→Nat} {a b : Saved} (h : Agrees op (a++b)) : Agrees op a ∧ Agrees op b :=
  ⟨fun p hp=>h p (List.mem_append_left _ hp),fun p hp=>h p (List.mem_append_right _ hp)⟩

theorem agree_subtree (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat)
    (height max leaf : Nat) (bh : height≤max) (bl : leaf<2^max) (op : Nat→Nat)
    (all : Agrees op (treeM (m:=Id) h d r ow next guards max 0).2) :
    Agrees op (treeM (m:=Id) h d r ow next guards height (leaf >>> height)).2 :=
    fun p hp=>all p (subtree_to_root h d r ow next guards height max leaf bh bl p hp)

theorem agree_chain (h : Hash) (pos tag shift n node slot digit : Nat) (bound : digit≤n)
    (op : Nat→Nat) (all : Agrees op (chainOpen (m:=Id) h pos tag shift n node (some (slot,n-digit))).2) :
    chainM (m:=Id) h pos tag shift (n-digit) (op slot) digit=chainM (m:=Id) h pos tag shift 0 node n := by
  obtain ⟨v,capture,replay,expected⟩:=chainOpen_capture h pos tag shift n node slot digit bound
  have pulled := all (slot,v) (by rw [capture];exact List.mem_cons_self)
  rw [show op slot=v from pulled,replay,expected]

theorem guard_read (h : Hash) (d : Decoded) (r : Fin 12) (op : Nat→Nat) (guard : guarded r=true)
    (gs : Array Nat) (bound :d.digits r (rowDepth r)≤(rowCaps d.route r)[rowDepth r]?.getD 0)
    (all : Agrees op (guardAt h d r (ownerAt d r) gs (d.leaves r)).2) :
    (let dep:=rowDepth r
     let tag:=4+(256*r.val+4096*ownerAt d r)+d.leaves r*2^20
     let cap:=(rowCaps d.route r)[dep]?.getD 0
     chainM (m:=Id) h (flat d.position) tag 24 (cap-d.digits r dep) (op (offset r)) (d.digits r dep))=
      (guardAt h d r (ownerAt d r) gs (d.leaves r)).1 := by
  simp only [guardAt,guard,if_true,and_self,chainOpen_value] at all ⊢
  exact agree_chain h _ _ _ _ _ _ _ bound op all

theorem sibling_read (h : Hash) (d : Decoded) (r : Fin 12) (height : Nat) (v : Nat×Saved)
    (op : Nat→Nat) (k : Nat) (hk : k=rowDepth r-(height+1))
    (bound : d.digits r k≤(rowCaps d.route r)[k]?.getD 0)
    (all : Agrees op (siblingAt h d r (ownerAt d r) height ((d.leaves r >>> height)^^^1) v).2) :
    (let c:=(rowCaps d.route r)[k]?.getD 0
     let idx:=(d.leaves r >>> height)^^^1
     let tag:=12+(256*r.val+4096*ownerAt d r+k*2^20)+idx*2^23
     chainM (m:=Id) h (flat d.position) tag 28 (c-d.digits r k)
       (op (offset r+(guarded r).toNat+k)) (d.digits r k))=
    (siblingAt h d r (ownerAt d r) height ((d.leaves r >>> height)^^^1) v).1 := by
  subst k
  simp only [siblingAt,and_self,if_true,chainOpen_value] at all ⊢
  exact agree_chain h _ _ _ _ _ _ _ bound op (agree_append all).2

#print axioms sibling_read
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def checkedLeaf (h : Hash) (d : Decoded) (r : Fin 12) (op : Nat→Nat) (child : Nat) : Nat :=
  let dep:=rowDepth r
  let base:=256*r.val+4096*ownerAt d r
  let pos:=flat d.position
  let idx:=d.leaves r
  let g:=if guarded r then
    chainM (m:=Id) h pos (4+base+idx*2^20) 24 ((rowCaps d.route r)[dep]?.getD 0-d.digits r dep)
      (op (offset r)) (d.digits r dep) else 0
  project false (h (nodeQuery pos (8+base+idx*2^20) g child false))

def checkedLevel (h : Hash) (d : Decoded) (r : Fin 12) (op : Nat→Nat) (cur j : Nat) : Nat :=
  let k:=rowDepth r-1-j
  let idx:=d.leaves r >>> j
  let side:=idx^^^1
  let cap:=(rowCaps d.route r)[k]?.getD 0
  let base:=256*r.val+4096*ownerAt d r
  let prefixTag:=12+base+k*2^20
  let pos:=flat d.position
  let a:=chainM (m:=Id) h pos (prefixTag+idx*2^23) 28 0 cur cap
  let b:=chainM (m:=Id) h pos (prefixTag+side*2^23) 28 (cap-d.digits r k)
    (op (offset r+(guarded r).toNat+k)) (d.digits r k)
  let pair:=if idx%2=0 then (a,b) else (b,a)
  project false (h (nodeQuery pos (16+base+k*2^20+(idx/2)*2^23) pair.1 pair.2 false))

theorem row_eval (h : Hash) (d : Decoded) (r : Fin 12) (op : Nat→Nat) (cur : Nat) :
    rowM (m:=Id) h d op cur r=(List.range (rowDepth r)).foldlM (m:=Id) (checkedLevel h d r op)
      (checkedLeaf h d r op cur) := by
  unfold rowM checkedLevel checkedLeaf
  cases hg : guarded r <;> simp only [hg,if_true,if_false,Bool.false_eq_true] <;> rfl

theorem leaf_matches (h : Hash) (d : Decoded) (r : Fin 12) (op : Nat→Nat) (next guards : Array Nat)
    (child : Nat) (hc : child=(if r.val=11 then 0 else next[(ownerAt d r)%16*16+d.leaves r]?.getD 0))
    (bounds : guarded r=true → d.digits r (rowDepth r)≤(rowCaps d.route r)[rowDepth r]?.getD 0)
    (agree : Agrees op (treeM (m:=Id) h d r (ownerAt d r) next guards 0 (d.leaves r)).2) :
    checkedLeaf h d r op child=(treeM (m:=Id) h d r (ownerAt d r) next guards 0 (d.leaves r)).1 := by
  change Query → Id (BitVec 256) at h
  rw [treeLeaf] at agree ⊢
  cases hg : guarded r
  · simp only [checkedLeaf,guardAt,hg,Bool.false_eq_true,if_false,hc]
  · have eq:=guard_read h d r op hg guards (bounds hg) agree
    simp only [checkedLeaf,hg,if_true,hc,eq]

theorem merge_matches (h : Hash) (d : Decoded) (r : Fin 12) (op : Nat→Nat) (next guards : Array Nat)
    (j : Nat) (hj : j<rowDepth r)
    (bound : d.digits r (rowDepth r-(j+1))≤(rowCaps d.route r)[rowDepth r-(j+1)]?.getD 0)
    (all : Agrees op (treeM (m:=Id) h d r (ownerAt d r) next guards (j+1) (d.leaves r >>> (j+1))).2) :
    checkedLevel h d r op (treeM (m:=Id) h d r (ownerAt d r) next guards j (d.leaves r >>> j)).1 j=
      (treeM (m:=Id) h d r (ownerAt d r) next guards (j+1) (d.leaves r >>> (j+1))).1 := by
  change Query → Id (BitVec 256) at h
  let idx:=d.leaves r >>> j
  let ow:=ownerAt d r
  let node:=fun i=>treeM (m:=Id) h d r ow next guards j i
  let ex:=fun i=>siblingAt h d r ow j i (node i)
  let k:=rowDepth r-(j+1)
  have ij : d.leaves r >>> (j+1)=idx/2 := Nat.shiftRight_succ ..
  have lev : rowDepth r-1-j=k := by dsimp [k];omega
  rw [treeFork,ij] at all ⊢
  have parts : Agrees op (ex (2*(idx/2))).2 ∧ Agrees op (ex (2*(idx/2)+1)).2 := agree_append all
  have ab : Agrees op (ex (idx^^^1)).2 := by
    rw [sibling_parity]
    split <;> rename_i eq
    · have e : idx+1=2*(idx/2)+1 := by omega
      rw [e];exact parts.2
    · have e : idx-1=2*(idx/2) := by omega
      rw [e];exact parts.1
  have cut:=sibling_read h d r j (node (idx^^^1)) op k rfl bound ab
  have full:=sibling_root h d r ow j idx (node idx)
  have comm (a b c : Nat) : a+b+c=a+(b+c) := Nat.add_assoc ..
  dsimp only [checkedLevel]
  rw [lev]
  change project false (h (nodeQuery _ _ _ _ false))=_
  rw [comm 12 (256*r.val+4096*ownerAt d r) (k*2^20)]
  dsimp only [ow,idx,node] at cut full
  rw [←full,cut]
  change project false (h (nodeQuery _ (16+(256*r.val+4096*ow)+k*2^20+(idx/2)*2^23)
      (if idx%2=0 then ((ex idx).1,(ex (idx^^^1)).1) else ((ex (idx^^^1)).1,(ex idx).1)).1
      (if idx%2=0 then ((ex idx).1,(ex (idx^^^1)).1) else ((ex (idx^^^1)).1,(ex idx).1)).2 false))=_
  rw [show 16+(256*r.val+4096*ow)+k*2^20=16+(256*r.val+4096*ow+k*2^20) by omega]
  rw [sibling_parity]
  by_cases even : idx%2=0
  · simp only [even,if_true,show 2*(idx/2)=idx by omega] <;> rfl
  · have nz : 0 < idx := Nat.pos_of_ne_zero (fun eq=>even (by simp [eq]))
    simp only [even,if_false,show 2*(idx/2)=idx-1 by omega,Nat.sub_add_cancel nz] <;> rfl

#print axioms merge_matches
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 260000

theorem rowWidth (route : Bool) (r : Fin 12) :
    (rowCaps route r).length=rowDepth r+(guarded r).toNat := by fin_cases r <;> cases route <;> decide

theorem row_auth (h : Hash) (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d)
    (r : Fin 12) (op : Nat→Nat) (next guards : Array Nat) (child : Nat)
    (hc : child=(if r.val=11 then 0 else next[(ownerAt d r)%16*16+d.leaves r]?.getD 0))
    (all : Agrees op (treeM (m:=Id) h d r (ownerAt d r) next guards (rowDepth r) 0).2) :
    rowM (m:=Id) h d op child r=(treeM (m:=Id) h d r (ownerAt d r) next guards (rowDepth r) 0).1 := by
  let root:=fun j i=>(treeM (m:=Id) h d r (ownerAt d r) next guards j i).1
  have limits:=(decoded_digits raw d hit r).1
  have hi:=(decoded_limits raw d hit).2.1 r
  have part (j : Nat) (hj : j≤rowDepth r) := agree_subtree h d r (ownerAt d r) next guards j
    (rowDepth r) (d.leaves r) hj hi op all
  have base : checkedLeaf h d r op child=root 0 (d.leaves r) := by
    apply leaf_matches _ _ _ _ _ _ _ hc
    · intro hg
      apply limits
      rw [rowWidth,hg]
      simp
    · simpa only [Nat.shiftRight_zero] using part 0 (by omega)
  have partialWalk (j : Nat) (hj : j≤rowDepth r) :
      (List.range j).foldlM (m:=Id) (checkedLevel h d r op) (checkedLeaf h d r op child)=
        root j (d.leaves r >>> j) := by
    induction j with
    | zero=>
      change checkedLeaf h d r op child=root 0 (d.leaves r >>> 0)
      rw [Nat.shiftRight_zero]
      exact base
    | succ j ih =>
      rw [List.range_succ,List.foldlM_append]
      change checkedLevel h d r op ((List.range j).foldlM (m:=Id) (checkedLevel h d r op) _) j=_
      rw [ih (by omega)]
      apply merge_matches h d r op next guards j (by omega)
      · apply limits
        rw [rowWidth]
        omega
      · exact part (j+1) hj
  rw [row_eval,partialWalk _ le_rfl]
  have zero : d.leaves r >>> rowDepth r=0 := by rw [Nat.shiftRight_eq_div_pow];exact Nat.div_eq_of_lt hi
  rw [zero]

#print axioms row_auth
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 260000

theorem chain_count (h : Hash) (pos tag shift n node : Nat) (save : Option (Nat×Nat)) (slot : Nat) :
    slotCount slot (chainOpen (m:=Id) h pos tag shift n node save).2=
      (match save with | some (s,_)=>if s=slot then 1 else 0 | none=>0) := by
  cases save with
  | none=>rfl
  | some p=>obtain ⟨s,t⟩:=p;exact slotCount_one .. 

theorem guard_count (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (g : Array Nat) (idx slot : Nat) :
    slotCount slot (guardAt h d r ow g idx).2=
      (if ow=ownerAt d r ∧ idx=d.leaves r then activeSlots (offset r) (rowDepth r) (guarded r) 0 slot else 0) := by
  rw [activeSlots_zero]
  unfold guardAt
  by_cases want : ow=ownerAt d r ∧ idx=d.leaves r <;> cases hg : guarded r <;>
    simp only [hg,want,if_true,if_false,Bool.false_eq_true,true_and,false_and,chain_count,slotCount_nil]

theorem sibling_count (h : Hash) (d : Decoded) (r : Fin 12) (ow n child : Nat)
    (val : Nat×Saved) (slot : Nat) :
    slotCount slot (siblingAt h d r ow n child val).2 = slotCount slot val.2+
    (if ow=ownerAt d r ∧ child=((d.leaves r >>> n)^^^1) then
      (if offset r+(guarded r).toNat+(rowDepth r-(n+1))=slot then 1 else 0) else 0) := by
  unfold siblingAt
  simp only [slotCount_append,chain_count]
  by_cases a : ow=ownerAt d r ∧ child=((d.leaves r >>> n)^^^1) <;> simp only [a,true_and,if_true,if_false]

theorem join_counts (p t a b : Nat) :
    ((if 2*p=t then a else 0)+(if 2*p=(t^^^1) then b else 0)) +
      ((if 2*p+1=t then a else 0)+(if 2*p+1=(t^^^1) then b else 0))=
       if p=t/2 then a+b else 0 := by
  rw [Nat.add_add_add_comm,both_children,both_children,sibling_div]
  split <;> simp

theorem tree_count (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat)
    (n idx slot : Nat) (bound : n≤rowDepth r) :
    slotCount slot (treeM (m:=Id) h d r ow next guards n idx).2=
      (if ow=ownerAt d r ∧ idx=d.leaves r >>> n then activeSlots (offset r) (rowDepth r) (guarded r) n slot else 0) := by
  induction n generalizing idx with
  | zero=>rw [treeLeaf,guard_count,Nat.shiftRight_zero]
  | succ n ih =>
    rw [treeFork]
    simp only [slotCount_append,sibling_count,ih _ (by omega),Nat.shiftRight_succ]
    by_cases active : ow=ownerAt d r
    · simp only [active,true_and,join_counts,activeSlots_succ (offset r) (rowDepth r) (guarded r) n slot (by omega)]
    · simp only [active,false_and,if_false,Nat.add_zero]

#print axioms tree_count
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 215000

def fullTree (h : Hash) (sk : SecretKey) (d : Decoded) (r : Fin 12) (values : Array Nat) (ow : Nat) :=
  treeM (m:=Id) h d r ow values (guardTape (m:=Id) h sk d r) (rowDepth r) 0

theorem row_collect (h : Hash) (sk : SecretKey) (d : Decoded) (s : Array Nat×Saved) (r : Fin 12) :
    signRow (m:=Id) h sk d s r=collectTrees (fullTree h sk d r s.1) s.2 (nOwners d r) := rfl

theorem selected_root (h : Hash) (sk : SecretKey) (d : Decoded) (s : Array Nat×Saved) (r : Fin 12)
    (bound : ownerAt d r<nOwners d r) :
    (signRow (m:=Id) h sk d s r).1[ownerAt d r]?.getD 0=(fullTree h sk d r s.1 (ownerAt d r)).1 := by
  rw [row_collect,collect_read _ _ _ _ bound];rfl

theorem row_count (h : Hash) (sk : SecretKey) (d : Decoded) (s : Array Nat×Saved) (r : Fin 12)
    (leaf : d.leaves r<2^rowDepth r) (own : ownerAt d r<nOwners d r) (slot : Nat) :
    slotCount slot (signRow (m:=Id) h sk d s r).2=slotCount slot s.2+
      (if offset r≤slot ∧ slot<offset r+(guarded r).toNat+rowDepth r then 1 else 0) := by
  have zero : d.leaves r >>> rowDepth r=0 := by rw [Nat.shiftRight_eq_div_pow];exact Nat.div_eq_of_lt leaf
  rw [row_collect,collect_count _ _ _ slot (ownerAt d r)
    (activeSlots (offset r) (rowDepth r) (guarded r) (rowDepth r) slot)]
  · rw [if_pos own,activeSlots_full]
  · intro j
    simp only [fullTree,tree_count _ _ _ _ _ _ _ _ _ (by rfl),zero,and_true]

theorem row_mem {h : Hash} {sk : SecretKey} {d : Decoded} {s : Array Nat×Saved} {r : Fin 12} {q : Nat×Nat} :
    q∈(signRow (m:=Id) h sk d s r).2 ↔ q∈s.2 ∨ ∃ ow<nOwners d r, q∈(fullTree h sk d r s.1 ow).2 := by
  rw [row_collect,collect_mem]

#print axioms row_count
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def rowTick (r : Fin 12) (i : Nat) : Nat :=
  if offset r ≤ i ∧ i<offset r+(guarded r).toNat+rowDepth r then 1 else 0

def innerMaterial (h : Hash) (sk : SecretKey) (d : Decoded) :=
  (List.finRange 12).reverse.foldlM (signRow (m:=Id) h sk d) (#[],[])

def fullMaterial (h : Hash) (sk : SecretKey) (d : Decoded) :=
  let layers:=innerMaterial h sk d
  topBuild (m:=Id) h d 0 layers.1 layers.2 (3+d.route.toNat)

theorem row_cover (i : Nat) :
    ((List.finRange 12).reverse.map (fun r=>rowTick r i)).sum=if i<49 then 1 else 0 := by
  by_cases hi : i<49
  · rw [if_pos hi]
    interval_cases i <;> decide
  · rw [if_neg hi]
    have bound (r : Fin 12) : offset r+(guarded r).toNat+rowDepth r≤49 := by fin_cases r <;> decide
    have z (r : Fin 12) : rowTick r i=0 := if_neg (by have :=bound r;omega)
    simp [z]

theorem inner_count (h : Hash) (sk : SecretKey) (d : Decoded) (raw : BitVec 256) (hit : decode raw=some d) (i : Nat) :
    slotCount i (innerMaterial h sk d).2=if i<49 then 1 else 0 := by
  obtain ⟨own,leaves,_⟩:=decoded_limits _ _ hit
  have work (rows : List (Fin 12)) (s : Array Nat×Saved) :
      slotCount i (rows.foldlM (m:=Id) (signRow h sk d) s).2=
      slotCount i s.2+(rows.map (fun r=>rowTick r i)).sum := by
    induction rows generalizing s with
    | nil=>rfl
    | cons r rs ih =>
      change slotCount i (rs.foldlM (m:=Id) (signRow h sk d) (signRow (m:=Id) h sk d s r)).2=_
      rw [ih,row_count _ _ _ _ _ (leaves r) (owner_path d own leaves r)]
      simp only [rowTick,List.map_cons,List.sum_cons,Nat.add_assoc]
  simpa only [innerMaterial,slotCount_nil,Nat.zero_add,row_cover] using
    work (List.finRange 12).reverse (#[],[])

theorem outer_count (h : Hash) (d : Decoded) (j n : Nat) (v : Array Nat) (saved : Saved) (i : Nat) :
    slotCount i (topBuild (m:=Id) h d j v saved n).2=slotCount i saved+
      (if 49+j ≤ i ∧ i<49+j+n then 1 else 0) := by
  induction n generalizing j v saved with
  | zero=>
    change slotCount i saved=slotCount i saved + (if 49+j ≤ i ∧ i<49+j+0 then 1 else 0)
    rw [if_neg (by omega),Nat.add_zero]
  | succ n ih =>
    rw [top_unfold]
    have one : slotCount i (topSibling d j v::saved)=
        (if 49+j=i then 1 else 0)+slotCount i saved := by
      change slotCount i ([topSibling d j v]++saved)=_
      rw [slotCount_append,show [topSibling d j v]=[(49+j,v[(d.owner >>> j) ^^^ 1]?.getD 0)] from rfl,slotCount_one]
    by_cases hz : n=0
    · subst n
      simp only [if_true,one]
      split <;> split <;> omega
    · simp only [hz,if_false,ih,one]
      split <;> split <;> split <;> omega

theorem material_count (h : Hash) (sk : SecretKey) (d : Decoded) (raw : BitVec 256) (hit : decode raw=some d)
    (i : Nat) : slotCount i (fullMaterial h sk d).2=if i<52+d.route.toNat then 1 else 0 := by
  rw [fullMaterial,outer_count,inner_count h sk d raw hit]
  split <;> split <;> split <;> omega

theorem material_agrees (h : Hash) (sk : SecretKey) (d : Decoded) (raw : BitVec 256) (hit : decode raw=some d) :
    Agrees (openAt (authMaterial h sk d).2) (fullMaterial h sk d).2 := by
  intro p hp
  rcases p with ⟨i,x⟩
  have eq:=material_count h sk d raw hit i
  have m : (i,x)∈((fullMaterial h sk d).2.filter (fun v=>decide (v.1=i))) := List.mem_filter.mpr ⟨hp,by simp⟩
  have pos:=List.length_pos_of_mem m
  change 0<slotCount i (fullMaterial h sk d).2 at pos
  have hi : i<52+d.route.toNat := by by_contra hn;rw [if_neg hn] at eq;omega
  rw [if_pos hi] at eq
  simp only [openAt,dif_pos hi]
  exact slotCount_read (fullMaterial h sk d).2 i x hp (Nat.le_of_eq eq)

#print axioms material_agrees
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 320000

def stageRow (j : Nat) : Fin 12 := ⟨11-j,by omega⟩
def stageRows (n : Nat) := (List.range n).map stageRow
theorem stageRows_full : stageRows 12=(List.finRange 12).reverse := by decide
theorem stageRows_step (n : Nat) : stageRows (n+1)=stageRows n++[stageRow n] := by simp [stageRows,List.range_succ]

def stageTrees (h : Hash) (sk : SecretKey) (d : Decoded) (n : Nat) :=
  (stageRows n).foldlM (m:=Id) (signRow h sk d) (#[],[])
def stageWalk (h : Hash) (d : Decoded) (op : Nat→Nat) (n : Nat) :=
  (stageRows n).foldlM (m:=Id) (rowM h d op) 0

theorem stageTrees_step (h : Hash) (sk : SecretKey) (d : Decoded) (n : Nat) :
    stageTrees h sk d (n+1)=signRow (m:=Id) h sk d (stageTrees h sk d n) (stageRow n) := by
  unfold stageTrees;rw [stageRows_step,List.foldlM_append];rfl

theorem stageWalk_step (h : Hash) (d : Decoded) (op : Nat→Nat) (n : Nat) :
    stageWalk h d op (n+1)=rowM (m:=Id) h d op (stageWalk h d op n) (stageRow n) := by
  unfold stageWalk;rw [stageRows_step,List.foldlM_append];rfl

theorem stages_auth (h : Hash) (sk : SecretKey) (d : Decoded) (raw : BitVec 256) (hit : decode raw=some d)
    (op : Nat→Nat) (n : Nat) (bound : n≤12) (all : Agrees op (stageTrees h sk d n).2) :
    stageWalk h d op n=if n=0 then 0 else (stageTrees h sk d n).1[ownerAt d (12-n)]?.getD 0 := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    let r:=stageRow n
    let s:=stageTrees h sk d n
    have rr : r.val=11-n := rfl
    have prior : Agrees op s.2 := by
      intro q hq;apply all q;rw [stageTrees_step,row_mem];exact Or.inl hq
    have cur:=ih (by omega) prior
    obtain ⟨own,leaves,_⟩:=decoded_limits _ _ hit
    have live:=owner_path d own leaves r
    have sub : Agrees op (fullTree h sk d r s.1 (ownerAt d r)).2 := by
      intro q hq
      apply all q
      rw [stageTrees_step,row_mem]
      exact Or.inr ⟨ownerAt d r,live,hq⟩
    have child : stageWalk h d op n=(if r.val=11 then 0 else s.1[(ownerAt d r)%16*16+d.leaves r]?.getD 0) := by
      by_cases zero : n=0
      · subst n;rfl
      · have nr : r.val≠11 := by omega
        have rel : 12-n=r.val+1 := by omega
        have id : (⟨r.val%12,Nat.mod_lt _ (by decide)⟩ : Fin 12)=r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
        simpa only [zero,if_false,nr,rel,ownerAt,id,Nat.mul_comm 16] using cur
    have row:=row_auth h raw d hit r op s.1 (guardTape (m:=Id) h sk d r) _ child sub
    rw [stageWalk_step,stageTrees_step,if_neg (by omega : ¬n+1=0),
      show 12-(n+1)=r.val by omega,selected_root h sk d s r live]
    exact row

theorem verify_authMaterial (h : Hash) (sk : SecretKey) (d : Decoded) (raw : BitVec 256)
    (hit : decode raw=some d) :
    verify h d (authMaterial h sk d).2=(authMaterial h sk d).1 := by
  let op:=openAt (authMaterial h sk d).2
  let layers:=innerMaterial h sk d
  let n:=3+d.route.toNat
  have matchAll:=material_agrees h sk d raw hit
  have stage12 : stageTrees h sk d 12=layers := by unfold stageTrees;rw [stageRows_full];rfl
  have inside : Agrees op (stageTrees h sk d 12).2 := by
    rw [stage12]
    exact fun q hq=>matchAll q (top_mem h d 0 n layers.1 layers.2 q hq)
  have path := stages_auth h sk d raw hit op 12 (by decide) inside
  rw [stage12] at path
  change stageWalk h d op 12=layers.1[d.owner]?.getD 0 at path
  have own := (decoded_limits _ _ hit).1
  have top:=top_auth h d op 0 n layers.1 layers.2 (by simpa only [Nat.shiftRight_zero] using own) matchAll
  simp only [Nat.zero_add,Nat.shiftRight_zero] at top
  unfold verify verifyWith
  change finishM (m:=Id) h d op 0 n ((List.finRange 12).reverse.foldlM (rowM (m:=Id) h d op) 0) n=_
  rw [←stageRows_full]
  change finishM (m:=Id) h d op 0 n (stageWalk h d op 12) n=_
  rw [path]
  exact top

theorem sign_verify (h : Hash) (sk : SecretKey) (msg : Message) (f : Signed) (hs : sign h sk msg=some f) :
    verify h f.decode f.openings=f.claim := by
  have eq:=sign_authMaterial h sk msg f hs
  have nodes : f.openings=(authMaterial h sk f.decode).2 := congrArg Prod.snd eq
  have val : f.claim=(authMaterial h sk f.decode).1 := congrArg Prod.fst eq
  rw [nodes,val]
  exact verify_authMaterial h sk f.decode _ (sign_hmsg h sk msg f hs)

theorem sign_complete (h : Hash) (sk : SecretKey) (msg : Message) (f : Signed) (hs : sign h sk msg=some f) :
    decode (h (hmsgQuery f.salt msg))=some f.decode ∧ verify h f.decode f.openings=f.claim ∧
    f.claim=rootAt h sk f.decode.position ∧ f.salt < 36079*2^113 ∧
    (∀ i, f.openings i < (if i.val<50 then 2 else 1)*36079*2^112) ∧
    f.decode.route=decide (124≤f.decode.position.1.val) :=
  ⟨sign_hmsg h sk msg f hs,sign_verify h sk msg f hs,sign_root h sk msg f hs,
    sign_salt h sk msg f hs,sign_opening h sk msg f hs,sign_route h sk msg f hs⟩

#print axioms sign_complete
#print axioms verify_authMaterial
#print axioms sign_verify
end ShrincsGolfCandidate.Caps2833.Forest
end
