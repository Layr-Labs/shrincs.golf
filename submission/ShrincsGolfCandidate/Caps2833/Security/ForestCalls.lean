import ShrincsGolfCandidate.Caps2833.Security.LabelSession
import ShrincsGolfCandidate.Caps2833.Security.SaltKey
import ShrincsGolfCandidate.Caps2833.Security.PublicRanks
import ShrincsGolfCandidate.Caps2833.Logical.Digits

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.RawCalls
open ShrincsGolf OracleComp OracleSpec F5_2871.SecTransfer Logical Signer Forest Forest.Evaluation
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem follow {A B:Type} (h:Hash) {a b:OracleComp HashSpec A} (first:Erases h a b)
    {f g:A→OracleComp HashSpec B} (next:∀v,Erases h (f v) (g v)) : Erases h (a >>= f) (b >>= g) :=
    Erases.next h first (next _)

theorem fold {A B:Type} (h:Hash) (a b:A→B→OracleComp HashSpec A) (xs:List B) (v:A)
    (step:∀v i,Erases h (a v i) (b v i)) : Erases h (xs.foldlM a v) (xs.foldlM b v) := by
   induction xs generalizing v with
   | nil=>exact Erases.same .. 
   | cons j xs ih=>
      rw [List.foldlM_cons,List.foldlM_cons]
      apply Erases.next h (step v j)
      exact ih _

theorem row_calls (h:Hash) (sk:SecretKey) (guards:Labelled.Guards) (d:Decoded) (v:Array Nat×Saved) (r:Fin 12)
    (same:guards d r=guardTape (m:=Id) h sk d r) :
    Erases h (Labelled.row guards d v r) (signRow ask sk d v r) := by
   unfold signRow
   apply Erases.unbilled
   rw [eval_guard,←same]
   apply Erases.same

theorem forest_calls (h:Hash) (sk:SecretKey) (guards:Labelled.Guards) (msg:Message)
     (atGuard:∀d r,guards d r=guardTape (m:=Id) h sk d r) :
   Erases h (Labelled.forest (h (seedQuery sk msg)) guards msg) (signM sk msg) := by
   unfold signM signWith
   apply Erases.unbilled
   simp only [eval_ask]
   unfold Labelled.forest
   apply Erases.next h (Erases.same ..)
   cases picked:evalWithAnswerFn h (seekSalt ask msg (initialSalt (h (seedQuery sk msg))) 0 (2^25)) with
   | none=>apply Erases.same
   | some arg=>
      rcases arg with ⟨salt,n,d⟩
      apply follow h
      · apply fold
        intro v r
        exact row_calls h sk guards d v r (atGuard d r)
      · rintro ⟨values,inner⟩
        apply Erases.same

#print axioms forest_calls
end
end ShrincsGolfCandidate.Caps2833.Security.RawCalls
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical F5_2871.SecPlanting F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

/-- The state before an addressed WOTS step is either the packet seed or the
113-bit-plane projection of the unique preceding public SHA output. -/
def before (seeds:StartFn) (g:Words Address) (l tree lf c : Nat) : Nat→Nat
  | 0=>seeds (region l tree lf) l tree lf c
  | j+1=>project 113 (g (chainSite l lf tree c j))

def rowSite (l tree level i : Nat) : Address :=
  if level=0 then leafSite l i tree else
  if l=3 ∧ level=1 ∧ 62 ≤ i then leafSite 3 (i+62) tree else mergeSite l level i tree

def ends (seeds:StartFn) (g:Words Address) (l tree lf : Nat) : List Nat :=
  let s:=params (region l tree lf) l
  List.ofFn (fun c : Fin s.len=>before seeds g l tree lf c (s.cap c))

/-- Reconstruct the exact input payload using only its public address, raw
predecessor SHA outputs, and independent private packet coordinates. -/
def fromHeader (seeds:StartFn) (g:Words Address) (a tree:Nat) : Option Query :=
  let l:=a/256%16
  let lf:=a/4096%4096
  if a%256=24 then
    let c:=a/2^24%256
    let j:=a/2^32%256
    some (chainQuery l lf tree c j (before seeds g l tree lf c j))
  else if a%256=28 then
    let t:=a/2^24
    some (leafQuery l lf t (ends seeds g l t lf))
  else if a%256=32 then
    let level:=a/4096%16
    let i:=a/65536
    some (mergeQuery l level i tree (project 112 (g (rowSite l tree (level-1) (2*i))))
       (project 112 (g (rowSite l tree (level-1) (2*i+1)))))
  else none

def htWire (s:StartFn) (g:Words Address) (d:Address) := fromHeader s g d.1.toNat d.2.toNat

theorem chain_wire (s:StartFn) (g:Words Address) (l lf tree c j : Nat)
    (hl:l<16) (hf:lf<4096) (ht:tree<2^64) (hc:c<256) (hj:j<256) :
  htWire s g (chainSite l lf tree c j)=some (chainQuery l lf tree c j (before s g l tree lf c j)) := by
  let a:=24+256*l+4096*lf+2^24*c+2^32*j
  have t:a<2^64:=by dsimp [a];omega
  have t0:a%256=24:=by dsimp [a];omega
  have t1:a/256%16=l:=by dsimp [a];omega
  have t2:a/4096%4096=lf:=by dsimp [a];omega
  have t3:a/2^24%256=c:=by dsimp [a];omega
  have t4:a/2^32%256=j:=by dsimp [a];omega
  change fromHeader s g (a%2^64) (tree%2^64)=_
  rw [Nat.mod_eq_of_lt t,Nat.mod_eq_of_lt ht]
  simp only [fromHeader,t0,t1,t2,t3,t4,if_true]

theorem leaf_wire (s:StartFn) (g:Words Address) (l lf tree : Nat)
    (hl:l<16) (hf:lf<4096) (ht:tree<2^40) :
  htWire s g (leafSite l lf tree)=some (leafQuery l lf tree (ends s g l tree lf)) := by
  let a:=28+256*l+4096*lf+2^24*tree
  have t:a<2^64:=by dsimp [a];omega
  have t0:a%256=28:=by dsimp [a];omega
  have t1:a/256%16=l:=by dsimp [a];omega
  have t2:a/4096%4096=lf:=by dsimp [a];omega
  have t3:a/2^24=tree:=by dsimp [a];omega
  change fromHeader s g (a%2^64) 0=_
  rw [Nat.mod_eq_of_lt t]
  simp only [fromHeader,t0,t1,t2,t3,if_true,if_neg (by decide : ¬(28:Nat)=24)]

theorem merge_wire (s:StartFn) (g:Words Address) (l level j tree : Nat)
    (hl:l<16) (hd:level<16) (hj:j<2^48) (ht:tree<2^64) :
  htWire s g (mergeSite l level j tree)=some (mergeQuery l level j tree
    (project 112 (g (rowSite l tree (level-1) (2*j))))
    (project 112 (g (rowSite l tree (level-1) (2*j+1))))) := by
  let a:=32+256*l+4096*level+65536*j
  have t:a<2^64:=by dsimp [a];omega
  have t0:a%256=32:=by dsimp [a];omega
  have t1:a/256%16=l:=by dsimp [a];omega
  have t2:a/4096%16=level:=by dsimp [a];omega
  have t3:a/65536=j:=by dsimp [a];omega
  change fromHeader s g (a%2^64) (tree%2^64)=_
  rw [Nat.mod_eq_of_lt t,Nat.mod_eq_of_lt ht]
  simp only [fromHeader,t0,t1,t2,t3,if_true,if_neg (by decide : ¬(32:Nat)=24),if_neg (by decide : ¬(32:Nat)=28)]

#print axioms chain_wire
#print axioms leaf_wire
#print axioms merge_wire
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

abbrev Generator := Words Address→Address→Option Query

def earlier (g:Words Address) (a:Address) : Words Address := fun t=>if rank t<rank a then g t else 0

def publicWire (s:StartFn) (forest:Generator) (g:Words Address) (a:Address) : Option Query :=
  (htWire s g a).orElse (fun _=>forest g a)

def inTable (E:Finset Query) (wire:Generator) (g:Words Address) (a:Address) : Option E := by
  classical
  exact (wire g a).bind (fun q=>if h:q∈E then some ⟨q,h⟩ else none)

def circuit (E:Finset Query) (s:StartFn) (forest:Generator) : Circuit Address E :=
  Circuit.ofAddresses (fun q:E=>address q.val) rank (inTable E (publicWire s forest))

theorem read_at (E:Finset Query) (s:StartFn) (forest:Generator) (g:Words Address) (base:Words E) (a:Address)
  (q:Query) (inside:q∈E) (hdr:address q=a) (physical:publicWire s forest (earlier g a) a=some q) :
  extend E ∅ ((circuit E s forest).overlay g base) q=g a := by
  apply Circuit.extend_at E (circuit E s forest) (r:=⟨q,inside⟩)
  apply Circuit.request_ofAddresses (fun x:E=>address x.val) rank (inTable E (publicWire s forest)) g a (r:=⟨q,inside⟩) (hd:=hdr)
  change inTable E (publicWire s forest) (earlier g a) a=some ⟨q,inside⟩
  simp only [inTable,physical,Option.bind_some,dif_pos inside]

theorem ends_size (s:StartFn) (g:Words Address) (l tree lf : Nat) :
    (ends s g l tree lf).length≤23 := by
  simp only [ends,List.length_ofFn]
  cases r:region l tree lf <;> unfold params <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split <;> decide

theorem before_smaller (s:StartFn) (g:Words Address) (a:Address) (l tree lf c n:Nat)
   (hl:l<16) (hf:lf<4096) (hc:c<256) (hn:n≤256) (below:6100+n≤rank a) :
    before s (earlier g a) l tree lf c n=before s g l tree lf c n := by
  cases n with
  | zero=>rfl
  | succ j=>
    have r:rank (chainSite l lf tree c j)<rank a := by rw [chain_rank l lf tree c j hl hf hc (by omega)];omega
    simp only [before,earlier,if_pos r]

theorem chain_at (E:Finset Query) (s:StartFn) (F:Generator) (g:Words Address) (base:Words E)
   (l tree lf c j:Nat) (hl:l<16) (hf:lf<4096) (ht:tree<2^64) (hc:c<256) (hj:j<256)
   (inside:chainQuery l lf tree c j (before s g l tree lf c j)∈E) :
    extend E ∅ ((circuit E s F).overlay g base) (chainQuery l lf tree c j (before s g l tree lf c j))=
      g (chainSite l lf tree c j) := by
  let a:=chainSite l lf tree c j
  apply read_at E s F g base a _ inside (chain_address ..)
  simp only [publicWire,a,chain_wire s _ l lf tree c j hl hf ht hc hj,Option.orElse_some]
  rw [before_smaller _ _ _ l tree lf c j hl hf hc (by omega) (by exact (chain_rank l lf tree c j hl hf hc hj).ge)]

private theorem small_cap (r:Bool) (l c:Nat) : (params r l).cap c≤65 := by
  cases r <;> unfold params Layer.cap <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split <;> split <;> decide

private theorem small_len (r:Bool) (l:Nat) : (params r l).len≤23 := by
  cases r <;> unfold params <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split <;> decide

theorem leaf_at (E:Finset Query) (s:StartFn) (F:Generator) (g:Words Address) (base:Words E)
   (l tree lf:Nat) (hl:l<16) (hf:lf<4096) (ht:tree<2^40) (inside:leafQuery l lf tree (ends s g l tree lf)∈E) :
    extend E ∅ ((circuit E s F).overlay g base) (leafQuery l lf tree (ends s g l tree lf))=g (leafSite l lf tree) := by
  let a := leafSite l lf tree
  apply read_at E s F g base a _ inside (leaf_address _ _ _ _ (ends_size ..))
  simp only [publicWire,a,leaf_wire s _ l lf tree hl hf ht,Option.orElse_some]
  have en : ends s (earlier g a) l tree lf=ends s g l tree lf := by
    apply congrArg List.ofFn;funext c
    have bound:=small_cap (region l tree lf) l c
    have clen:=(small_len (region l tree lf) l);have ci:=c.isLt
    apply before_smaller _ _ _ _ _ _ _ _ hl hf (by omega) (by omega)
    rw [show rank a=6400 from leaf_rank _ _ _ hl hf ht];omega
  rw [en]

theorem row_smaller (l tree level j i : Nat) (hl:l<16) (ht:tree<2^40) (hd:0<level) (hd':level<16) (hj:j<2^48) (hi:i<2048) :
  rank (rowSite l tree (level-1) i)<rank (mergeSite l level j tree) := by
  rw [merge_rank l level j tree hl hd' hj];unfold rowSite
  split
  · rw [leaf_rank l i tree hl (by omega) ht];omega
  · split
    · rw [leaf_rank 3 (i+62) tree (by decide) (by omega) ht];omega
    · rw [merge_rank l (level-1) i tree hl (by omega) (by omega)];omega

theorem merge_at (E:Finset Query) (s:StartFn) (F:Generator) (g:Words Address) (base:Words E)
   (l tree level j:Nat) (hl:l<16) (ht:tree<2^40) (hd:0<level) (hd':level<16) (hj:j<1024)
   (inside:mergeQuery l level j tree (project 112 (g (rowSite l tree (level-1) (2*j))))
     (project 112 (g (rowSite l tree (level-1) (2*j+1))))∈E) :
    extend E ∅ ((circuit E s F).overlay g base) (mergeQuery l level j tree
      (project 112 (g (rowSite l tree (level-1) (2*j)))) (project 112 (g (rowSite l tree (level-1) (2*j+1)))))=g (mergeSite l level j tree) := by
  apply read_at E s F g base (mergeSite l level j tree) _ inside (merge_address ..)
  have rb (i:Nat) (hi:i<2048):=row_smaller l tree level j i hl ht hd hd' (by omega) hi
  simp only [publicWire,merge_wire s _ l level j tree hl hd' (by omega) (by omega),Option.orElse_some,
    earlier,if_pos (rb (2*j) (by omega)),if_pos (rb (2*j+1) (by omega))]

#print axioms chain_at
#print axioms leaf_at
#print axioms merge_at
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical F5_2871.SecPlanting F5_2871.SecTransfer F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev painted (E:Finset Query) (s:StartFn) (F:Generator) (g:Words Address) (base:Words E) : Hash :=
  extend E ∅ ((circuit E s F).overlay g base)

variable (E:Finset Query) (all:structuredQueries⊆E) (s:StartFn) (F:Generator) (g:Words Address) (base:Words E)

include all in
theorem chain_read (l tree lf c j n:Nat) (hl:l<16) (hf:lf<4096) (ht:tree<2^40) (hc:c<256) (bound:j+n≤256) :
  HonestLayer.chain (step (painted E s F g base) l tree lf c) j n (before s g l tree lf c j)=before s g l tree lf c (j+n) := by
  induction n generalizing j with
  | zero=>rfl
  | succ k ih=>
    rw [HonestLayer.chain]
    have query:=chain_at E s F g base l tree lf c j hl hf (by omega) hc (by omega)
      (all ((mem_structuredQueries _).2 (by decide : 0<7)))
    have step_eq : step (painted E s F g base) l tree lf c j (before s g l tree lf c j)=before s g l tree lf c (j+1) := congrArg (project 113) query
    rw [step_eq,ih (j+1) (by omega)];congr 1;omega

include all in
theorem leaf_full_read (r:Bool) (l tree lf:Nat) (hl:l<16) (hf:lf<4096) (ht:tree<2^40)
    (cls: leafRoute r l lf=region l tree lf) :
    leafFull (painted E s F g base) s r l tree lf=g (leafSite l lf tree) := by
  unfold leafFull;rw [cls]
  have en : endpoints (painted E s F g base) s (region l tree lf) l tree lf (params (region l tree lf) l).cap=
      ends s g l tree lf := by
    apply congrArg List.ofFn;funext c
    have clen:(params (region l tree lf) l).len≤23 := by
      simpa only [ends,List.length_ofFn] using ends_size s g l tree lf
    have cap (r:Bool) (k:Nat) : (params r l).cap k≤65 := by
      cases r <;> unfold params Layer.cap <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split <;> split <;> decide
    have b:=cap (region l tree lf) c
    have ci:=c.isLt
    simpa only [Nat.zero_add,before] using chain_read E all s F g base l tree lf c 0 ((params (region l tree lf) l).cap c) hl hf ht (by omega) (by omega)
  dsimp only
  rw [en]
  exact leaf_at E s F g base l tree lf hl hf ht (all ((mem_structuredQueries _).2 (by decide : 5<7)))

private theorem index_succ (j d:Nat) (b:j*2^(d+1)+2^(d+1)≤1024) :
    (2*j)*2^d+2^d≤1024 ∧ (2*j+1)*2^d+2^d≤1024 ∧ j<1024 := by
  rw [Nat.pow_succ] at b
  have p:=Nat.two_pow_pos d
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith [Nat.mul_le_mul_left j (show 1≤2^d by omega)]

include all in
theorem tree_row_read (p:Position) (l:Fin 4) (ht:treeId p l<2^40) (d i:Nat) (hd:d≤10) (bound:i*2^d+2^d≤1024) :
  treeRow (painted E s F g base) s (route p) l.val (treeId p l) d i=g (rowSite l (treeId p l) d i) := by
  let t:=treeId p l
  have hl:l.val<16:=by have:=l.isLt;omega
  have leaf (i:Nat) (hi:i<4096):leafFull (painted E s F g base) s (route p) l.val t i=g (leafSite l i t) :=
    leaf_full_read E all s F g base (route p) l.val t i hl hi ht (region_real p l i).symm
  induction d generalizing i with
  | zero=>
    have small:i<4096:=by simp only [Nat.pow_zero,Nat.mul_one] at bound;omega
    unfold treeRow;split
    · rename_i h;simpa only [h,topLeaf,TopTree.row,rowSite,if_true,t] using leaf i small
    · exact leaf i small
  | succ d ih=>
    obtain ⟨le,ri,ij⟩:=index_succ i d bound
    have dh:d≤10:=by omega
    have query:=merge_at E s F g base l t (d+1) i hl ht (by omega) (by omega) ij
       (all ((mem_structuredQueries _).2 (by decide : 0<7)))
    by_cases shortcut:l.val=3 ∧ d=0 ∧ 62 ≤ i
    · rcases shortcut with ⟨top,rfl,lo⟩
      simpa only [treeRow,top,if_true,TopTree.row,lo,true_and,topLeaf,rowSite,Nat.succ_ne_zero,if_false,t] using leaf (i+62) (by omega)
    · have children : treeRow (painted E s F g base) s (route p) l t (d+1) i=
          rawMerge (merge (painted E s F g base) l t) (d+1) i
            (treeRow (painted E s F g base) s (route p) l t d (2*i))
            (treeRow (painted E s F g base) s (route p) l t d (2*i+1)) := by
        by_cases top:l.val=3
        · have e:¬(d=0 ∧ 62 ≤ i):=fun h=>shortcut ⟨top,h⟩
          simp only [treeRow,top,if_true,TopTree.row,e,if_false]
        · simp only [treeRow,top,if_false,HonestLayer.full]
      have dst:rowSite l t (d+1) i=mergeSite l (d+1) i t := by
        simp [rowSite,shortcut]
      rw [children,ih (2*i) dh le,ih (2*i+1) dh ri,dst]
      exact query

#print axioms chain_read
#print axioms leaf_full_read
#print axioms tree_row_read
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical F5_2871.SecPlanting F5_2871.SecTransfer F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

theorem tree_domain (p:Position) (l:Fin 4) : treeId p l<2^40 := by
  have t:=p.1.isLt;have u:=p.2.isLt
  by_cases b:Address.deep p <;>fin_cases l <;>
    simp [treeId,Address.physical,Address.flag,Address.loc,Address.afterSize,Address.heightSize,Address.stride,b] <;>omega

private theorem levels (p:Position) (l:Fin 4) :
  firstLevel p l+(params (route p) l.val).height ≤ 10 ∧
  (if l.val=3 then 9 else (params (route p) l.val).height)≤10 := by
  cases h:route p <;>fin_cases l <;>simp [firstLevel,params,h]

variable (E:Finset Query) (all:structuredQueries⊆E) (s:StartFn) (F:Generator) (g:Words Address) (base:Words E)
include all in
theorem root_read (p:Position) (l:Fin 4) :
  rootAt (painted E s F g base) s p l = g (rowSite l (treeId p l) (if l.val=3 then 9 else (params (route p) l.val).height) 0) := by
  have depth:=(levels p l).2
  apply tree_row_read E all s F g base p l (tree_domain p l) _ _ depth
  simpa only [Nat.zero_mul,Nat.zero_add] using (Nat.pow_le_pow_right (by decide : 0<2) depth)

private theorem siblings_agree (a b:Nat→Nat→Dig) (k d i:Nat) (fit:d+k≤10) (pos:i<2^k)
 (read:∀d i,d≤10→i*2^d+2^d≤1024→a d i=b d i) : siblings a k d i=siblings b k d i := by
  induction k generalizing i d with
  | zero=>rfl
  | succ k ih=>
    have half:i/2<2^k:=by rw [Nat.div_lt_iff_lt_mul (by decide : 0<2)];simpa only [Nat.pow_succ] using pos
    let j:=if i%2=0 then i+1 else i-1
    have bound:j+1≤2^(k+1):=by unfold j;rw [Nat.pow_succ];split <;>omega
    have total:(j+1)*2^d≤1024:=(Nat.mul_le_mul_right _ bound).trans (by
      rw [←Nat.pow_add];exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1+d≤10))
    have small:j*2^d+2^d≤1024:=by simpa only [Nat.add_mul,Nat.one_mul] using total
    unfold siblings
    rw [read d j (by omega) small,ih _ _ (by omega) half]

include all in
theorem auth_read (p:Position) (l:Fin 4) : authWith (painted E s F g base) s p l =
  siblings (fun d i=>g (rowSite l (treeId p l) d i)) (params (route p) l.val).height (firstLevel p l) (pathIndex p l) := by
  apply siblings_agree _ _ _ _ _ (levels p l).1 (pathIndex_lt p l)
  exact fun d i hd bound=>tree_row_read E all s F g base p l (tree_domain p l) d i hd bound

#print axioms root_read
#print axioms auth_read
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end
