import ShrincsGolfCandidate.Caps2833.Forest.PublicOuterFrame
import ShrincsGolfCandidate.Caps2833.Security.PublicRanks
import ShrincsGolfCandidate.Caps2833.Forest.PublicFilter

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem rank_guard (p : Position) (r o idx k : Nat) (a : r<12) (b : o<256) (c : idx<16) (d : k<16) :
    rank (site (guardTag r o idx k) (flat p))=(11-r)*512+1+k := by
  obtain ⟨bound,kind,row,_,_,_,step⟩:=guard_parts r o idx k a b c d
  simp only [rank,site,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,kind,row,step] <;> norm_num1 <;> simp only [if_false,if_true]

theorem rank_leaf (p : Position) (r o idx : Nat) (a : r<12) (b : o<256) (c : idx<16) :
    rank (site (leafTag r o idx) (flat p))=(11-r)*512+40 := by
  obtain ⟨bound,kind,row,_,_⟩:=leaf_parts r o idx a b c
  simp only [rank,site,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,kind,row] <;> norm_num1 <;> simp only [if_false,if_true]

theorem rank_chain (p : Position) (r o col idx k : Nat) (a : r<12) (b : o<256) (c : col<4) (d : idx<32) (e : k<32) :
    rank (site (chainTag r o col idx k) (flat p))=(11-r)*512+41+(3-col)*64+k := by
  obtain ⟨bound,kind,row,_,column,_,_,step⟩:=chain_parts r o col idx k a b c d e
  simp only [rank,site,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,kind,row,column,step] <;> norm_num1 <;> simp only [if_false,if_true]

theorem rank_merge (p : Position) (r o col idx : Nat) (a : r<12) (b : o<256) (c : col<4) (d : idx<16) :
    rank (site (mergeTag r o col idx) (flat p))=(11-r)*512+40+(4-col)*64 := by
  obtain ⟨bound,kind,row,_,column,_⟩:=merge_parts r o col idx a b c d
  simp only [rank,site,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,kind,row,column] <;> norm_num1 <;> simp only [if_false,if_true]

theorem rank_outer (p : Position) (l idx : Nat) (a : l<4) (b : idx<16) :
    rank (site (outerTag l idx) (flat p))=6000+(5-l) := by
  obtain ⟨bound,kind,row,_⟩:=outer_parts l idx a b
  simp only [rank,site,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,kind,row] <;> norm_num1 <;> simp only [if_false,if_true]

#print axioms guard_parts
#print axioms chain_parts
#print axioms rank_outer
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem cap_small (p : Position) (r : Fin 12) (c : Nat) (hc:c≤4) : cap p r c≤16 := by
  have check : ∀ (rt : Bool) (row : Fin 12) (k : Fin 5),((rowCaps rt row)[k.val]?).getD 0≤16 := by decide +kernel
  exact check (canonical p).route r ⟨c,by omega⟩

theorem before_of_lt (p : Position) (i j : Nat) (merkle : Bool)
    (lt : rank (site i (flat p))<rank (site j (flat p))) :
    (outputFrom p i merkle).before rank (headerSite j (flat p))=true := decide_eq_true lt

theorem guard_order (p : Position) (r : Fin 12) (o i k : Nat) (ho:o<256) (hi:i<16) (hk:k<16) :
    admissible rank (headerSite (guardTag r o i k) (flat p)) (guardNode p r o i k) := by
  refine ⟨rfl,?_,rfl⟩
  cases k with
  | zero=>rfl
  | succ k=>
    apply before_of_lt p (guardTag r o i k) (guardTag r o i (k+1)) false
    rw [rank_guard p _ o i k r.isLt ho hi (by omega),rank_guard p _ o i (k+1) r.isLt ho hi hk]
    omega

theorem leaf_order (p : Position) (r : Fin 12) (o i : Nat) (ho:o<256) (hi:i<16) :
    admissible rank (headerSite (leafTag r o i) (flat p)) (leafNode p r o i) := by
  refine ⟨rfl,?_,?_⟩
  · by_cases g : guarded r=true
    · simp only [leafNode,g,if_true]
      apply before_of_lt
      have c:=cap_small p r (rowDepth r) (depth_le_four r)
      rw [rank_guard p _ _ _ _ r.isLt ho hi (by omega),rank_leaf p _ _ _ r.isLt ho hi];omega
    · simp [leafNode,g,Input.before]
  · by_cases last : r.val=11
    · simp [leafNode,last,Input.before]
    · simp only [leafNode,if_neg last]
      apply before_of_lt
      have rb:=r.isLt
      rw [rank_merge p _ _ _ _ (by omega) (by omega) (by decide) (by decide),rank_leaf p _ _ _ r.isLt ho hi];omega

theorem chain_order (p : Position) (r : Fin 12) (o c i k : Nat)
    (ho:o<256) (hc:c<rowDepth r) (hi:i<2^(c+1)) (hk:k<32) :
    admissible rank (headerSite (chainTag r o c i k) (flat p)) (chainNode p r o c i k) := by
  have d:=depth_le_four r
  have col:c<4:=by omega
  have idx:i<16:=lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega : c+1≤4))
  refine ⟨rfl,?_,rfl⟩
  cases k with
  | succ k=>
    apply before_of_lt p (chainTag r o c i k) (chainTag r o c i (k+1)) false
    rw [rank_chain p _ _ _ _ _ r.isLt ho col (by omega) (by omega),rank_chain p _ _ _ _ _ r.isLt ho col (by omega) hk];omega
  | zero=>
    by_cases leaf:c+1=rowDepth r
    · simp only [chainNode,show ¬0>0 by decide,if_false,if_pos leaf]
      apply before_of_lt
      rw [rank_leaf p _ _ _ r.isLt ho idx,rank_chain p _ _ _ _ _ r.isLt ho col (by omega) (by decide)];omega
    · simp only [chainNode,show ¬0>0 by decide,if_false,if_neg leaf]
      apply before_of_lt
      rw [rank_merge p _ _ _ _ r.isLt ho (by omega) idx,rank_chain p _ _ _ _ _ r.isLt ho col (by omega) (by decide)];omega

theorem merge_order (p : Position) (r : Fin 12) (o c i : Nat) (ho:o<256) (hc:c<4) (hi:i<2^c) :
    admissible rank (headerSite (mergeTag r o c i) (flat p)) (mergeNode p r o c i) := by
  have idx:i<8:=lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega : c≤3))
  have capBound:=cap_small p r c (by omega)
  refine ⟨rfl,?_,?_⟩ <;> apply before_of_lt <;>
    rw [rank_chain p _ _ _ _ _ r.isLt ho hc (by omega) (by omega),rank_merge p _ _ _ _ r.isLt ho hc (by omega)] <;> omega

theorem outer_order (p : Position) (l i : Nat) (hl:l<3+(canonical p).route.toNat) (hi:i<2^l) :
    admissible rank (headerSite (outerTag l i) (flat p)) (outerNode p l i) := by
  have hTop : 3+(canonical p).route.toNat≤4 := by cases (canonical p).route <;> decide
  have ll : l<4:=by omega
  have ii:i<8:=lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega : l≤3))
  refine ⟨rfl,?_,?_⟩ <;> dsimp only [outerNode] <;> split
  all_goals apply before_of_lt
  all_goals first
    | rw [rank_merge p _ _ _ _ (by decide) (by omega) (by decide) (by decide),rank_outer p _ _ ll (by omega)];omega
    | rw [rank_outer p _ _ (by omega) (by omega),rank_outer p _ _ ll (by omega)];omega
#print axioms guard_order
#print axioms leaf_order
#print axioms chain_order
#print axioms merge_order
#print axioms outer_order
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

theorem emit (z : Guards) (g : Location→BitVec 256) (a : Location) (n : Node)
    (chosen : candidate a=some n) (valid : admissible rank a n) :
    requestFor rank z g a=some (n.query z g) := by
  unfold requestFor checkedNode
  rw [chosen]
  change (if admissible rank a n then some n else none).map (Node.query z g)=_
  rw [if_pos valid];rfl

theorem emit_guard (z : Guards) (g : Location→BitVec 256) (p : Position) (r : Fin 12) (o i k : Nat)
    (ho:o<nOwners (canonical p) r) (active:guarded r=true) (hi:i<2^rowDepth r) (hk:k<cap p r (rowDepth r)) :
    requestFor rank z g (headerSite (guardTag r o i k) (flat p))=some ((guardNode p r o i k).query z g) := by
  have K:=cap_small p r (rowDepth r) (depth_le_four r)
  have idx:i<16:=lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (depth_le_four r))
  exact emit z g _ _ (select_guard p r o i k ho active hi hk (by omega))
    (guard_order p r o i k (lt_of_lt_of_le ho (owner_le_256 p r)) idx (by omega))

theorem emit_leaf (z : Guards) (g : Location→BitVec 256) (p : Position) (r : Fin 12) (o i : Nat)
    (ho:o<nOwners (canonical p) r) (hi:i<2^rowDepth r) :
    requestFor rank z g (headerSite (leafTag r o i) (flat p))=some ((leafNode p r o i).query z g) :=
  emit z g _ _ (select_leaf p r o i ho hi) (leaf_order p r o i (lt_of_lt_of_le ho (owner_le_256 p r))
    (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (depth_le_four r))))

theorem emit_chain (z : Guards) (g : Location→BitVec 256) (p : Position) (r : Fin 12) (o c i k : Nat)
    (ho:o<nOwners (canonical p) r) (hc:c<rowDepth r) (hi:i<2^(c+1)) (hk:k<cap p r c) :
    requestFor rank z g (headerSite (chainTag r o c i k) (flat p))=some ((chainNode p r o c i k).query z g) := by
  have d:=depth_le_four r
  have K:=cap_small p r c (by omega)
  exact emit z g _ _ (select_chain p r o c i k ho hc hi hk (by omega))
    (chain_order p r o c i k (lt_of_lt_of_le ho (owner_le_256 p r)) hc hi (by omega))

theorem emit_merge (z : Guards) (g : Location→BitVec 256) (p : Position) (r : Fin 12) (o c i : Nat)
    (ho:o<nOwners (canonical p) r) (hc:c<rowDepth r) (hi:i<2^c) :
    requestFor rank z g (headerSite (mergeTag r o c i) (flat p))=some ((mergeNode p r o c i).query z g) :=
  emit z g _ _ (select_merge p r o c i ho hc hi) (merge_order p r o c i (lt_of_lt_of_le ho (owner_le_256 p r))
    (lt_of_lt_of_le hc (depth_le_four r)) hi)

theorem emit_outer (z : Guards) (g : Location→BitVec 256) (p : Position) (l i : Nat)
    (hl:l<3+(canonical p).route.toNat) (hi:i<2^l) :
    requestFor rank z g (headerSite (outerTag l i) (flat p))=some ((outerNode p l i).query z g) :=
  emit z g _ _ (select_outer p l i hl hi) (outer_order p l i hl hi)
#print axioms emit_guard
#print axioms emit_leaf
#print axioms emit_chain
#print axioms emit_merge
#print axioms emit_outer
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def Fixed (h : Hash) (z : Guards) (g : Location→BitVec 256) : Prop :=
  ∀ a q,requestFor rank z g a=some q→h q=g a

theorem guard_positive (p : Position) (r : Fin 12) (on:guarded r=true) :
    0<cap p r (rowDepth r) := by
  have yes : ∀ (rt:Bool) (j:Fin 12),guarded j=true→0<((rowCaps rt j)[rowDepth j]?).getD 0 := by decide +kernel
  exact yes _ r on

theorem guard_input (h : Hash) (z : Guards) (g : Location→BitVec 256) (fixed : Fixed h z g)
    (p : Position) (r : Fin 12) (o i : Nat) (ho:o<nOwners (canonical p) r) (hi:i<2^rowDepth r) :
    (guardAt h (canonical p) r o (z (canonical p) r) i).1=(leafNode p r o i).x.read z g := by
  by_cases on:guarded r=true
  · have positive:=guard_positive p r on
    let size:=cap p r (rowDepth r)
    let seed:=((z (canonical p) r)[o*2^rowDepth r+i]?).getD 0
    have chain := guard_value h z g p r o i size (fun k hk=>fixed _ _ (emit_guard z g p r o i k ho on hi hk))
    have endVal : chainHead g (flat p) (guardTag r o i 0) 24 seed size=
        project false (g (headerSite (guardTag r o i (size-1)) (flat p))) := by
      cases eq:size with
      | zero=>exfalso;change 0<size at positive;omega
      | succ k=>simp [chainHead,guardTag]
    calc
      _=chainM (m:=Id) h (flat p) (guardTag r o i 0) 24 0 seed size:=by
        simp only [guardAt,on,if_true,chainOpen_value]
        simp [canonical,guardTag,cap,size,seed,Nat.add_assoc]
      _=chainHead g (flat p) (guardTag r o i 0) 24 seed size:=chain
      _=_:=by simpa only [leafNode,on,if_true,outputFrom,Input.read,size] using endVal
  · simp [guardAt,leafNode,on,Input.read]

theorem leaf_value (h : Hash) (z : Guards) (g : Location→BitVec 256) (fixed : Fixed h z g)
    (p : Position) (r : Fin 12) (o i : Nat) (ho:o<nOwners (canonical p) r) (hi:i<2^rowDepth r)
    (next : Array Nat)
    (child:r.val≠11→next[o%16*16+i]?.getD 0=project false (g (headerSite (mergeTag (r.val+1) (o%16*16+i) 0 0) (flat p)))) :
    (treeM (m:=Id) h (canonical p) r o next (z (canonical p) r) 0 i).1=
      project false (g (headerSite (leafTag r o i) (flat p))) := by
  have gx:=guard_input h z g fixed p r o i ho hi
  have gy : (if r.val=11 then 0 else next[o%16*16+i]?.getD 0)=(leafNode p r o i).y.read z g := by
    by_cases last:r.val=11
    · simp [leafNode,last,Input.read]
    · simpa only [leafNode,if_neg last,outputFrom,Input.read] using child last
  have tag : 8+(256*r.val+4096*o)+i*2^20=leafTag r o i := by simp [leafTag,Nat.add_assoc]
  rw [treeLeaf]
  dsimp only [Prod.fst]
  rw [gx,gy,tag]
  exact congrArg (project false) (fixed _ _ (emit_leaf z g p r o i ho hi))
#print axioms guard_input
#print axioms leaf_value
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem top_hash (h : Hash) (z : Guards) (g : Location→BitVec 256) (fixed : Fixed h z g) (p : Position)
    (j n i : Nat) (span : j+(n+1)=3+(canonical p).route.toNat) (hi:i<2^n) (v:Array Nat)
    (read : ∀u<2^(n+1),v[u]?.getD 0=outerInput g p (n+1) u) :
    topHash h (canonical p) j n v i=g (headerSite (outerTag n i) (flat p)) := by
  obtain ⟨geo,left,right,flag⟩:=outer_bounds j n (3+(canonical p).route.toNat) i span hi
  have eq:=args_hash h z g p j n i v (read _ left) (read _ right) flag
  exact eq.trans (fixed (headerSite (outerTag n i) (flat p)) ((outerNode p n i).query z g) (emit_outer z g p n i geo hi))
#print axioms top_hash
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 320000

theorem saved_cut (h : Hash) (pos tag shift n node slot digit : Nat) (op : Nat→Nat)
    (all : Agrees op (chainOpen (m:=Id) h pos tag shift n node (some (slot,n-digit))).2) :
    op slot=chainM (m:=Id) h pos tag shift 0 node (n-digit) := by
  apply all (slot,_)
  change (slot,_) ∈ [(slot,chainM (m:=Id) h pos tag shift 0 node (min (n-digit) n))]
  rw [Nat.min_eq_left (Nat.sub_le ..)]
  exact List.mem_cons_self

theorem guard_open (h : Hash) (z : Guards) (g : Location→BitVec 256) (fixed : Fixed h z g)
    (p : Position) (r : Fin 12) (o i digit slot : Nat) (ho:o<nOwners (canonical p) r)
    (on:guarded r=true) (hi:i<2^rowDepth r) (op : Nat→Nat) :
    let n:=cap p r (rowDepth r)
    let seed:=((z (canonical p) r)[o*2^rowDepth r+i]?).getD 0
    Agrees op (chainOpen (m:=Id) h (flat p) (guardTag r o i 0) 24 n seed (some (slot,n-digit))).2 →
    op slot=chainHead g (flat p) (guardTag r o i 0) 24 seed (n-digit) := by
  dsimp only
  intro matched
  exact (saved_cut _ _ _ _ _ _ _ _ op matched).trans (guard_value h z g p r o i _ (fun k hk=>
    fixed _ _ (emit_guard z g p r o i k ho on hi (lt_of_lt_of_le hk (Nat.sub_le ..)))))

theorem sibling_open (h : Hash) (z : Guards) (g : Location→BitVec 256) (fixed : Fixed h z g)
    (p : Position) (r : Fin 12) (o col idx digit slot : Nat) (ho:o<nOwners (canonical p) r)
    (hc:col<rowDepth r) (hi:idx<2^(col+1)) (op : Nat→Nat) :
    let size:=cap p r col
    let seed:=if col+1=rowDepth r then project false (g (headerSite (leafTag r o idx) (flat p)))
      else project false (g (headerSite (mergeTag r o (col+1) idx) (flat p)))
    Agrees op (chainOpen (m:=Id) h (flat p) (chainTag r o col idx 0) 28 size seed (some (slot,size-digit))).2 →
    op slot=chainHead g (flat p) (chainTag r o col idx 0) 28 seed (size-digit) := by
  dsimp only
  intro matched
  exact (saved_cut _ _ _ _ _ _ _ _ op matched).trans (internal_value h z g p r o col idx _ (fun k hk=>
    fixed _ _ (emit_chain z g p r o col idx k ho hc hi (lt_of_lt_of_le hk (Nat.sub_le ..)))))
#print axioms sibling_open
#print axioms guard_open
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 320000

abbrev rowLimit (d:Decoded) (r:Fin 12) (k:Nat):Nat:=((rowCaps d.route r)[k]?).getD 0

def guardStartTag (r o i:Nat) := 4+(256*r+4096*o)+i*2^20

theorem zero_phase (tag a b c stride:Nat):tag+(a+b)+c=tag+a+b+c+0*stride:=by
  rw [Nat.zero_mul,Nat.add_zero,Nat.add_assoc tag a b]

theorem guard_start_eq (r o i:Nat) : guardStartTag r o i=guardTag r o i 0 :=
  zero_phase 4 (256*r) (4096*o) (i*2^20) (2^24)

theorem captured_plain (h:Hash) (d:Decoded) (r:Fin 12) (gs:Array Nat) (op:Nat→Nat) (on:guarded r=true)
    (ag:Agrees op (guardAt h d r (ownerAt d r) gs (d.leaves r)).2) :
    let o:=ownerAt d r
    let i:=d.leaves r
    let n:=rowLimit d r (rowDepth r)
    let seed:=(gs[o*2^rowDepth r+i]?).getD 0
    Agrees op (chainOpen (m:=Id) h (flat d.position) (guardStartTag r o i) 24 n seed
      (some (offset r,n-d.digits r (rowDepth r)))).2 :=by
  simpa only [guardAt,on,if_true,and_self,guardStartTag,rowLimit] using ag

#print axioms captured_plain
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 320000

theorem guard_cut (h:Hash) (d:Decoded) (r:Fin 12) (gs:Array Nat) (op:Nat→Nat) (on:guarded r=true)
    (ag:Agrees op (guardAt h d r (ownerAt d r) gs (d.leaves r)).2) :
    let o:=ownerAt d r
    let i:=d.leaves r
    let n:=rowLimit d r (rowDepth r)
    let seed:=(gs[o*2^rowDepth r+i]?).getD 0
    op (offset r)=chainM (m:=Id) h (flat d.position) (guardTag r o i 0) 24 0 seed (n-d.digits r (rowDepth r)) :=by
  dsimp only
  let n:=rowLimit d r (rowDepth r)
  let a:=flat d.position
  let tag:=guardStartTag r (ownerAt d r) (d.leaves r)
  let seed:=gs[ownerAt d r*2^rowDepth r + d.leaves r]?.getD 0
  let dig:=d.digits r (rowDepth r)
  have exactSaved:=captured_plain h d r gs op on ag
  have cut:=saved_cut h a tag 24 n seed (offset r) dig op exactSaved
  have eq:tag=guardTag r (ownerAt d r) (d.leaves r) 0:=guard_start_eq ..
  exact cut.trans (congrArg (fun t=>chainM (m:=Id) h a t 24 0 seed (n-dig)) eq)

theorem guard_capture (h:Hash) (d:Decoded) (r:Fin 12) (next guards:Array Nat) (op:Nat→Nat)
    (inside:d.leaves r<2^rowDepth r) (all:Agrees op (treeM (m:=Id) h d r (ownerAt d r) next guards (rowDepth r) 0).2) :
    Agrees op (guardAt h d r (ownerAt d r) guards (d.leaves r)).2 :=by
  have cut:=agree_subtree h d r (ownerAt d r) next guards 0 (rowDepth r) (d.leaves r) (Nat.zero_le _) inside op all
  rw [Nat.shiftRight_zero,treeLeaf] at cut
  exact cut

theorem labelled_guard (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g)
    (d:Decoded) (r:Fin 12) (op:Nat→Nat) (route:d.route=(canonical d.position).route)
    (live:ownerAt d r<nOwners (canonical d.position) r) (inside:d.leaves r<2^rowDepth r) (on:guarded r=true)
    (ag:Agrees op (guardAt h d r (ownerAt d r) (z (canonical d.position) r) (d.leaves r)).2) :
    let o:=ownerAt d r
    let i:=d.leaves r
    let n:=cap d.position r (rowDepth r)
    let seed:=((z (canonical d.position) r)[o*2^rowDepth r+i]?).getD 0
    op (offset r)=chainHead g (flat d.position) (guardTag r o i 0) 24 seed (n-d.digits r (rowDepth r)) :=by
  have cut:=guard_cut h d r _ op on ag
  have eq:rowLimit d r (rowDepth r)=cap d.position r (rowDepth r):=by simp only [rowLimit,cap,route]
  dsimp only at cut ⊢
  rw [eq] at cut
  apply cut.trans
  apply guard_value h z g d.position r (ownerAt d r) (d.leaves r)
  intro k hk
  exact fixed _ _ (emit_guard z g d.position r _ _ k live on inside (lt_of_lt_of_le hk (Nat.sub_le ..)))
#print axioms labelled_guard
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem match_sibling (h:Hash) (d:Decoded) (r:Fin 12) (next guards:Array Nat) (op:Nat→Nat)
    (j:Nat) (hj:j<rowDepth r) (leaf:d.leaves r<2^rowDepth r)
    (all:Agrees op (treeM (m:=Id) h d r (ownerAt d r) next guards (rowDepth r) 0).2) :
    let side:=(d.leaves r>>>j)^^^1
    Agrees op (siblingAt h d r (ownerAt d r) j side (treeM (m:=Id) h d r (ownerAt d r) next guards j side)).2 :=by
  have above:=agree_subtree h d r (ownerAt d r) next guards (j+1) (rowDepth r) (d.leaves r) (by omega) leaf op all
  let idx:=d.leaves r>>>j
  let o:=ownerAt d r
  let val:=fun i=>treeM (m:=Id) h d r o next guards j i
  let ex:=fun i=>siblingAt h d r o j i (val i)
  have ij:d.leaves r>>>(j+1)=idx/2:=Nat.shiftRight_succ ..
  rw [treeFork,ij] at above
  have parts : Agrees op (ex (2*(idx/2))).2 ∧ Agrees op (ex (2*(idx/2)+1)).2 :=agree_append above
  change Agrees op (ex (idx^^^1)).2
  rw [sibling_parity];split <;>rename_i eq
  · rw [show idx+1=2*(idx/2)+1 by omega];exact parts.2
  · rw [show idx-1=2*(idx/2) by omega];exact parts.1

theorem chain_start_eq (r o col i:Nat) :
    12+(256*r+4096*o+col*2^20)+i*2^23=chainTag r o col i 0 :=by
  have ar (tag a b c e stride:Nat):tag+(a+b+c)+e=tag+a+b+c+e+0*stride:=by omega
  exact ar 12 (256*r) (4096*o) (col*2^20) (i*2^23) (2^28)

theorem sibling_cut (h:Hash) (d:Decoded) (r:Fin 12) (j:Nat) (v:Nat×Saved) (op:Nat→Nat)
    (ag:Agrees op (siblingAt h d r (ownerAt d r) j ((d.leaves r>>>j)^^^1) v).2) :
    let k:=rowDepth r-(j+1)
    let size:=rowLimit d r k
    let tag:=chainTag r (ownerAt d r) k ((d.leaves r>>>j)^^^1) 0
    op (offset r+(guarded r).toNat+k)=chainM (m:=Id) h (flat d.position) tag 28 0 v.1 (size-d.digits r k) :=by
  dsimp only
  simp only [siblingAt,and_self,if_true] at ag
  have cut:=saved_cut _ _ _ _ _ _ _ _ op (agree_append ag).2
  rw [chain_start_eq] at cut
  exact cut
#print axioms match_sibling
#print axioms sibling_cut
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem top (h : Hash) (z : Guards) (g : Location→BitVec 256) (fixed : Fixed h z g) (p : Position)
    (j n : Nat) (span:j+(n+1)=3+(canonical p).route.toNat) (v:Array Nat) (saved:Saved)
    (read:∀u<2^(n+1),v[u]?.getD 0=outerInput g p (n+1) u) :
    (topBuild (m:=Id) h (canonical p) j v saved (n+1)).1=g (headerSite (outerTag 0 0) (flat p)) := by
  induction n generalizing j v saved with
  | zero=>
    rw [top_unfold,if_pos rfl]
    change (nextTop h (canonical p) j 0 v).2=_
    rw [nextTop,show 2^0=0+1 by rfl,tabulateTree_last]
    exact top_hash h z g fixed p j 0 0 span (by decide) v read
  | succ n ih=>
    rw [top_unfold,if_neg (Nat.succ_ne_zero _)]
    apply ih (j+1) (by omega) _ _
    intro i hi
    unfold nextTop
    rw [tabulateTree_read _ _ _ _ hi]
    have past:n+1≠3+(canonical p).route.toNat:=by omega
    rw [outerInput,if_neg past]
    exact congrArg (project true) (top_hash h z g fixed p j (n+1) i span hi v read)

#print axioms top
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

def treeLabel (g : Location→BitVec 256) (p : Position) (r : Fin 12) (o height i : Nat) :=
  project false (g (headerSite (if height=0 then leafTag r o i else mergeTag r o (rowDepth r-height) i) (flat p)))

theorem internal_positive (p : Position) (r : Fin 12) (c : Nat) (hc:c<rowDepth r) : 0<cap p r c := by
  have yes : ∀ (rt:Bool) (j:Fin 12) (k:Fin 4),k.val<rowDepth j→0<((rowCaps rt j)[k.val]?).getD 0 := by decide +kernel
  exact yes _ r ⟨c,lt_of_lt_of_le hc (depth_le_four r)⟩ hc

theorem internal_end (h : Hash) (z : Guards) (g : Location→BitVec 256) (fixed : Fixed h z g)
    (p : Position) (r : Fin 12) (o n i : Nat) (ho:o<nOwners (canonical p) r)
    (hn:n+1≤rowDepth r) (hi:i<2^(rowDepth r-(n+1)+1))
    (v : Nat×Saved) (child:v.1=treeLabel g p r o n i) :
    let c:=rowDepth r-(n+1)
    (siblingAt h (canonical p) r o n i v).1=project false (g (headerSite (chainTag r o c i (cap p r c-1)) (flat p))) := by
  let c:=rowDepth r-(n+1)
  have hc : c<rowDepth r:=by dsimp[c];omega
  have ncol : rowDepth r-n=c+1:=by dsimp[c];omega
  let seed:=if c+1=rowDepth r then project false (g (headerSite (leafTag r o i) (flat p)))
    else project false (g (headerSite (mergeTag r o (c+1) i) (flat p)))
  have eq:v.1=seed:=by
    rw [child]
    by_cases zero:n=0
    · have h:c+1=rowDepth r:=by dsimp[c];omega
      simp only [treeLabel,seed,if_pos zero,if_pos h]
    · have h:c+1≠rowDepth r:=by dsimp[c];omega
      simp only [treeLabel,seed,if_neg zero,if_neg h,ncol]
  have result:=internal_value h z g p r o c i (cap p r c) (fun k hk =>
    fixed _ _ (emit_chain z g p r o c i k ho hc hi hk))
  have positive:=internal_positive p r c hc
  have final : chainHead g (flat p) (chainTag r o c i 0) 28 seed (cap p r c)=
      project false (g (headerSite (chainTag r o c i (cap p r c-1)) (flat p))) := by
    cases number:cap p r c with
    | zero=>omega
    | succ k=>simp [chainHead,chainTag]
  rw [sibling_root]
  change chainM (m:=Id) h (flat p) (12+(256*r.val+4096*o+c*2^20)+i*2^23) 28 0 v.1 (cap p r c)=_
  rw [eq,show 12+(256*r.val+4096*o+c*2^20)+i*2^23=chainTag r o c i 0 by simp [chainTag,Nat.add_assoc]]
  exact result.trans final

theorem tree_value (h : Hash) (z : Guards) (g : Location→BitVec 256) (fixed : Fixed h z g)
    (p : Position) (r : Fin 12) (o : Nat) (ho:o<nOwners (canonical p) r) (next:Array Nat)
    (next_values : ∀i<2^rowDepth r,r.val≠11→next[o%16*16+i]?.getD 0=
      project false (g (headerSite (mergeTag (r.val+1) (o%16*16+i) 0 0) (flat p))))
    (height i : Nat) (hh:height≤rowDepth r) (hi:i<2^(rowDepth r-height)) :
    (treeM (m:=Id) h (canonical p) r o next (z (canonical p) r) height i).1=treeLabel g p r o height i := by
  induction height generalizing i with
  | zero=>exact leaf_value h z g fixed p r o i ho (by simpa using hi) next (next_values i (by simpa using hi))
  | succ n ih=>
    let c:=rowDepth r-(n+1)
    have hc : c<rowDepth r:=by dsimp[c];omega
    have d : rowDepth r-n=c+1:=by dsimp[c];omega
    have left : 2*i<2^(c+1):=by change i<2^c at hi;rw[pow_succ];omega
    have right : 2*i+1<2^(c+1):=by change i<2^c at hi;rw[pow_succ];omega
    have x:=internal_end h z g fixed p r o n (2*i) ho hh left _ (ih _ (by omega) (by rwa [d]))
    have y:=internal_end h z g fixed p r o n (2*i+1) ho hh right _ (ih _ (by omega) (by rwa [d]))
    rw [treeFork];dsimp only [Prod.fst]
    rw [x,y]
    have tag : 16+(256*r.val+4096*o+c*2^20)+i*2^23=mergeTag r o c i := by simp [mergeTag,Nat.add_assoc]
    rw [tag]
    exact congrArg (project false) (fixed _ _ (emit_merge z g p r o c i ho hc hi))
#print axioms internal_end
#print axioms tree_value
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem stages (h : Hash) (z : Guards) (g : Location→BitVec 256) (fixed : Fixed h z g)
    (sk : SecretKey) (p : Position)
    (guard_eq : ∀r,guardTape (m:=Id) h sk (canonical p) r=z (canonical p) r)
    (n : Nat) (hn:n<12) (o : Nat) (ho:o<nOwners (canonical p) (stageRow n)) :
    (stageTrees h sk (canonical p) (n+1)).1[o]?.getD 0=
      project false (g (headerSite (mergeTag (11-n) o 0 0) (flat p))) := by
  induction n generalizing o with
  | zero=>
    let r:=stageRow 0
    rw [stageTrees_step,row_collect,collect_read _ _ _ _ ho]
    change (fullTree h sk (canonical p) r (stageTrees h sk (canonical p) 0).1 o).1=_
    unfold fullTree
    rw [guard_eq]
    have eq:=tree_value h z g fixed p r o ho (stageTrees h sk (canonical p) 0).1 (fun i _ notLast=>False.elim (notLast rfl))
      (rowDepth r) 0 (Nat.le_refl _) (by simp)
    simp only [treeLabel,show rowDepth r≠0 by decide,if_false,Nat.sub_self] at eq
    rw [show (11-0:Nat)=r.val by rfl]
    exact eq
  | succ n ih=>
    let r:=stageRow (n+1)
    let e:=stageRow n
    have rr:r.val=11-(n+1):=rfl
    have er:e.val=r.val+1:=by change 11-n=(11-(n+1))+1;omega
    let row:=(stageTrees h sk (canonical p) (n+1)).1
    have read : ∀i<2^rowDepth r,r.val≠11 → row[o%16*16+i]?.getD 0=
      project false (g (headerSite (mergeTag (r.val+1) (o%16*16+i) 0 0) (flat p))) := by
      intro i index _
      have live:=Logical.Count.childOwner_lt (canonical p).route r.val o i (by rwa [←owner_count])
        (lt_of_lt_of_le index (Nat.pow_le_pow_right (by decide) (depth_le_four r)))
      have inside:o%16*16+i<nOwners (canonical p) e:=by rw [owner_count,er];exact live
      change row[o%16*16+i]?.getD 0=_
      rw [←er]
      exact ih (by omega) _ inside
    rw [stageTrees_step,row_collect,collect_read _ _ _ _ ho]
    change (fullTree h sk (canonical p) r row o).1=_
    unfold fullTree
    rw [guard_eq]
    have eq:=tree_value h z g fixed p r o ho row read (rowDepth r) 0 (Nat.le_refl _) (by simp)
    have dep:rowDepth r≠0:=by unfold rowDepth;split <;>decide
    simp only [treeLabel,if_neg dep,Nat.sub_self] at eq
    rw [←rr]
    exact eq
#print axioms stages
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def rowWith (h:Hash) (z:Guards) (d:Decoded) (v:Array Nat×Saved) (r:Fin 12) : Id (Array Nat×Saved) :=
  collectTrees (fun o=>treeM (m:=Id) h d r o v.1 (z d r) (rowDepth r) 0) v.2 (nOwners d r)

def stageWith (h:Hash) (z:Guards) (d:Decoded) (n:Nat) :=
  (stageRows n).foldlM (m:=Id) (rowWith h z d) (#[],[])

def fullWith (h:Hash) (z:Guards) (d:Decoded) :=
  let inner:=stageWith h z d 12
  topBuild (m:=Id) h d 0 inner.1 inner.2 (3+d.route.toNat)

def materialWith (h:Hash) (z:Guards) (d:Decoded) : BitVec 256×(Fin (52+d.route.toNat)→Nat) :=
  let v:=fullWith h z d
  (v.1,fun i=>((v.2.find? (fun p=>p.1=i.val)).map Prod.snd).getD 0)

theorem stepWith (h:Hash) (z:Guards) (d:Decoded) (n:Nat) :
    stageWith h z d (n+1)=rowWith h z d (stageWith h z d n) (stageRow n) :=by
  unfold stageWith; rw [stageRows_step,List.foldlM_append];rfl

theorem row_transport (h:Hash) (z:Guards) (d e:Decoded) (rd:d.route=e.route) (pd:d.position=e.position)
    (r:Fin 12) (guarded:z d r=z e r) (x y:Array Nat×Saved) (hv:x.1=y.1) :
    (rowWith h z d x r).1=(rowWith h z e y r).1 :=by
  have owners:nOwners d r=nOwners e r:=by simp only [nOwners,rd]
  unfold rowWith collectTrees
  rw [owners,guarded,hv]
  apply fold_rel (fun (v w:Array Nat×Saved)=>v.1=w.1) _ _ _ (#[],x.2) (#[],y.2) rfl
  intro a b o agree
  change a.1.push _=b.1.push _
  rw [agree,Forest.tree_value h d e rd pd]

theorem transportWith (h:Hash) (z:Guards) (d e:Decoded) (rd:d.route=e.route) (pd:d.position=e.position)
    (same:∀r,z d r=z e r) (n:Nat) : (stageWith h z d n).1=(stageWith h z e n).1 :=
  fold_rel (fun (x y:Array Nat×Saved)=>x.1=y.1) _ _ _ _ _ rfl (fun x y r eq=>row_transport h z d e rd pd r (same r) x y eq)
#print axioms transportWith
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
theorem countRowWith (h : Hash) (z : Guards) (d : Decoded) (s : Array Nat×Saved) (r : Fin 12)
    (leaf : d.leaves r<2^rowDepth r) (own : ownerAt d r<nOwners d r) (slot : Nat) :
    slotCount slot (rowWith h z d s r).2=slotCount slot s.2+
      (if offset r≤slot ∧ slot<offset r+(guarded r).toNat+rowDepth r then 1 else 0) := by
  have zero : d.leaves r >>> rowDepth r=0 := by rw [Nat.shiftRight_eq_div_pow];exact Nat.div_eq_of_lt leaf
  rw [rowWith,collect_count _ _ _ slot (ownerAt d r)
    (activeSlots (offset r) (rowDepth r) (guarded r) (rowDepth r) slot)]
  · rw [if_pos own,activeSlots_full]
  · intro j
    simp only [tree_count _ _ _ _ _ _ _ _ _ (by rfl),zero,and_true]

theorem countStageWith (h : Hash) (z : Guards) (d : Decoded) (raw : BitVec 256) (hit : decode raw=some d) (i : Nat) :
    slotCount i (stageWith h z d 12).2=if i<49 then 1 else 0 := by
  obtain ⟨own,leaves,_⟩:=decoded_limits _ _ hit
  have work (rows : List (Fin 12)) (s : Array Nat×Saved) :
      slotCount i (rows.foldlM (m:=Id) (rowWith h z d) s).2=
      slotCount i s.2+(rows.map (fun r=>rowTick r i)).sum := by
    induction rows generalizing s with
    | nil=>rfl
    | cons r rs ih =>
      change slotCount i (rs.foldlM (m:=Id) (rowWith h z d) (rowWith h z d s r)).2=_
      rw [ih,countRowWith _ _ _ _ _ (leaves r) (owner_path d own leaves r)]
      simp only [rowTick,List.map_cons,List.sum_cons,Nat.add_assoc]
  simpa only [stageWith,stageRows_full,slotCount_nil,Nat.zero_add,row_cover] using
    work (List.finRange 12).reverse (#[],[])

theorem countFullWith (h : Hash) (z : Guards) (d : Decoded) (raw : BitVec 256) (hit : decode raw=some d)
    (i : Nat) : slotCount i (fullWith h z d).2=if i<52+d.route.toNat then 1 else 0 := by
  rw [fullWith,outer_count,countStageWith h z d raw hit]
  split <;> split <;> split <;> omega

theorem agreeFullWith (h : Hash) (z : Guards) (d : Decoded) (raw : BitVec 256) (hit : decode raw=some d) :
    Agrees (openAt (materialWith h z d).2) (fullWith h z d).2 := by
  intro p hp
  rcases p with ⟨i,x⟩
  have eq:=countFullWith h z d raw hit i
  have m : (i,x)∈((fullWith h z d).2.filter (fun v=>decide (v.1=i))) := List.mem_filter.mpr ⟨hp,by simp⟩
  have pos:=List.length_pos_of_mem m
  change 0<slotCount i (fullWith h z d).2 at pos
  have hi : i<52+d.route.toNat := by by_contra hn;rw [if_neg hn] at eq;omega
  rw [if_pos hi] at eq
  simp only [openAt,dif_pos hi]
  exact slotCount_read (fullWith h z d).2 i x hp (Nat.le_of_eq eq)

#print axioms agreeFullWith
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end
