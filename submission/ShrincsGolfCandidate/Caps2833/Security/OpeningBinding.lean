import ShrincsGolfCandidate.Caps2833.Security.MerklePath
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.Security.Disclosure

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.OpeningBinding
open Logical ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 650000

structure View where
  carry : Nat
  rank : Nat
  siblings : List Nat
  leaf : Dig

def view (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (o : Opening) : Option View := do
  let (carry,rank) ← answerAt h p l child o.counter
  let s:=params (route p) l.val
  let sibling:=o.quotient*s.divisor+carry
  if sibling≥MerkleSize then return ← none
  let leaf:=h (leafQuery l.val (leafId p l) (treeId p l)
       (continueEnds h (route p) l.val (treeId p l) (leafId p l) rank o.chains))
  return ⟨carry,rank,sibling::o.outer,leaf⟩

theorem verify_view (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (o : Opening) :
    verifyOpening h p l child o =
      (view h p l child o).map (fun v=>climbWire (merge h l.val (treeId p l)) v.siblings
        (firstLevel p l) (pathIndex p l) v.leaf) := by
   cases hh : answerAt h p l child o.counter with
   | none=>simp [verifyOpening,view,hh]
   | some v=> rcases v with ⟨c,r⟩
              by_cases too : o.quotient*(params (route p) l.val).divisor+c≥MerkleSize <;>
                simp [verifyOpening,view,hh,too]

/-- Every checked sibling and leaf projection is recoverable from the canonical
root and the collision checks on the actual path. -/
theorem authenticate (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) (child root : Dig)
    (o : Opening) (v : View) (hv : view h p l child o=some v)
    (ok : verifyOpening h p l child o=some root)
    (lengths : v.siblings.length=(params (route p) l.val).height)
    (rootEq : project 112 root=project 112 (treeRootWith h s (route p) l.val (treeId p l)))
    (check : MerklePath.CollisionFree (merge h l.val (treeId p l))
      (MerklePath.pairs (merge h l.val (treeId p l)) v.siblings (authWith h s p l) (firstLevel p l)
        (pathIndex p l) v.leaf (leafFull h s (route p) l.val (treeId p l) (leafId p l)))) :
    v.siblings=authWith h s p l ∧
      project 112 v.leaf=project 112 (leafFull h s (route p) l.val (treeId p l) (leafId p l)) := by
  rw [verify_view,hv] at ok
  have eq:=Option.some.inj ok
  apply MerklePath.recover _ _ _ _ _ _ _ (lengths.trans (authWith_size _ _ _ _).symm) check
  rw [authenticated]
  exact (congrArg (project 112) eq).trans rootEq

#print axioms authenticate
end ShrincsGolfCandidate.Caps2833.Security.OpeningBinding
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.WotsChain
open ShrincsGolf Logical F5Caps2833.HonestLayer
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem one_words {as bs : List Nat} (ha : as.length=8) (hb : bs.length=8)
    (eq : oneBlock as=oneBlock bs) (i : Nat) :
    ((as[i]?).getD 0)%2^64=((bs[i]?).getD 0)%2^64 := by
   have e:=congrArg (fun q:Query=>q.2.toNat) eq
   have ax:=LeafWords.pack_bound as;have bx:=LeafWords.pack_bound bs
   rw [ha] at ax;rw [hb] at bx
   change packWords as % 2^512=packWords bs % 2^512 at e
   rw [Nat.mod_eq_of_lt ax,Nat.mod_eq_of_lt bx] at e
   simpa only [LeafWords.limb_pack] using congrArg (LeafWords.limb i) e

theorem input {l lf tree c j a b : Nat} (ha : a<ChainSize) (hb : b<ChainSize)
    (eq : chainQuery l lf tree c j a=chainQuery l lf tree c j b) : a=b := by
   let tag:=24+256*l+4096*lf+2^24*c+2^32*j
   let req (x:Nat):=[tag,tree,x,x/2^64%2^49,0,0,x/2^113,0]
   have ws := one_words (as:=req a) (bs:=req b) (by rfl) (by rfl) eq
   have low:=ws 2;have mid:=ws 3;have hi:=ws 6
   change a%2^64=b%2^64 at low
   change (a/2^64%2^49)%2^64=(b/2^64%2^49)%2^64 at mid
   change a/2^113%2^64=b/2^113%2^64 at hi
   change a<36079*2^113 at ha;change b<36079*2^113 at hb
   omega

/-- Compared requests at corresponding steps of the actual WOTS chain. -/
def pairs (h : Hash) (l tree lf c : Nat) : Nat → Nat → Nat → Nat → List (Query×Query)
 | _,0,_,_=>[]
 | j,n+1,a,b=>
   let p:=chainQuery l lf tree c j a
   let q:=chainQuery l lf tree c j b
   (p,q)::pairs h l tree lf c (j+1) n (chainValue h p) (chainValue h q)

theorem recover (h : Hash) (l tree lf c j n a b : Nat) (ha : a<ChainSize) (hb : b<ChainSize)
    (eq : chain (step h l tree lf c) j n a=chain (step h l tree lf c) j n b)
    (clean : ∀p q,(p,q)∈pairs h l tree lf c j n a b → chainValue h p=chainValue h q → p=q) : a=b := by
   induction n generalizing j a b with
   | zero=>exact eq
   | succ n ih=>
     let p:=chainQuery l lf tree c j a
     let q:=chainQuery l lf tree c j b
     change ∀u v,(u,v)∈(p,q)::pairs h l tree lf c (j+1) n (chainValue h p) (chainValue h q) →
        chainValue h u=chainValue h v → u=v at clean
     have next:=ih (j+1) (chainValue h p) (chainValue h q) (project_lt 113 _) (project_lt 113 _) eq
       (fun u v mem prop=>clean u v (List.mem_cons_of_mem _ mem) prop)
     exact input ha hb (clean p q List.mem_cons_self next)

#print axioms recover
end ShrincsGolfCandidate.Caps2833.Security.WotsChain
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.WotsInputs
open ShrincsGolf Logical F5Caps2833.HonestLayer OpeningBinding
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem chain_bound (h : Hash) (l tree lf c pos n x : Nat) (hx : x<ChainSize) :
    chain (step h l tree lf c) pos n x<ChainSize := by
   induction n generalizing pos x with
   | zero=>exact hx
   | succ n ih=>exact ih (pos+1) _ (project_lt 113 _)

theorem endpoints_lt (h : Hash) (s : StartFn) (r : Bool) (l tree lf : Nat) (d : Nat→Nat)
    (bound : ∀j,s r l tree lf j<ChainSize) : ∀v∈endpoints h s r l tree lf d,v<ChainSize := by
   simp only [endpoints,List.mem_ofFn]
   rintro v ⟨i,rfl⟩
   exact chain_bound _ _ _ _ _ _ _ _ (bound i.val)

theorem continue_lt (h : Hash) (r : Bool) (l tree lf rank : Nat) (opened : List Nat)
    (bound : ∀x∈opened,x<ChainSize) : ∀x∈continueEnds h r l tree lf rank opened,x<ChainSize := by
   simp only [continueEnds,List.mem_ofFn]
   rintro v ⟨i,rfl⟩
   apply chain_bound
   cases e:opened[i.val]? with
   | none=>exact (by decide : 0<ChainSize)
   | some v=>exact bound _ (List.mem_of_getElem? e)

theorem vector (h : Hash) (r : Bool) (l : Fin 4) (tree lf rank : Nat) (xs ys : List Nat)
   (xlen : xs.length=(params r l.val).len) (ylen : ys.length=(params r l.val).len)
   (xb : ∀x∈xs,x<ChainSize) (yb : ∀y∈ys,y<ChainSize)
   (ends : continueEnds h r l.val tree lf rank xs=continueEnds h r l.val tree lf rank ys)
   (clean : ∀i:Fin (params r l.val).len, let z:=params r l.val;let d:=digits z rank i.val
       ∀p q,(p,q)∈WotsChain.pairs h l.val tree lf i.val d (z.cap i.val-d)
         ((xs[i.val]?).getD 0) ((ys[i.val]?).getD 0) → chainValue h p=chainValue h q → p=q) :
   xs=ys := by
   apply List.ext_getElem (xlen.trans ylen.symm)
   intro i ix iy
   let c : Fin (params r l.val).len:=⟨i,xlen ▸ ix⟩
   have e:=congrArg (fun ls : List Nat=>(ls[i]?).getD 0) ends
   simp only [continueEnds,List.getElem?_ofFn,c.isLt,Fin.eta,Option.getD_some] at e
   have ci : i<(params r l.val).len:=c.isLt
   simp only [ci,dif_pos,List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy,Option.getD_some] at e
   have cl:=clean c
   simp only [c,List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy,Option.getD_some] at cl
   exact WotsChain.recover _ _ _ _ _ _ _ _ _ (xb _ (List.getElem_mem ix)) (yb _ (List.getElem_mem iy)) e cl

theorem fields {h : Hash} {p : Position} {l : Fin 4} {child : Dig} {o : Opening} {v : View}
    (found : view h p l child o=some v) :
    answerAt h p l child o.counter=some (v.carry,v.rank) ∧
    v.siblings=(o.quotient*(params (route p) l.val).divisor+v.carry)::o.outer ∧
    v.leaf=h (leafQuery l.val (leafId p l) (treeId p l)
       (continueEnds h (route p) l.val (treeId p l) (leafId p l) v.rank o.chains)) := by
   cases hit:answerAt h p l child o.counter with
   | none=>simp [view,hit] at found
   | some z=>
     obtain ⟨c,r⟩:=z
     by_cases bad : o.quotient*(params (route p) l.val).divisor+c≥MerkleSize
     · simp [view,hit,bad] at found
     · simp [view,hit,bad] at found
       subst v;exact ⟨rfl,rfl,rfl⟩

/-- All WOTS input words are determined by an authenticated leaf and the
absence of projected collisions at the actual compressed leaf request *and*
at the aligned steps between each supplied cut and its canonical cut. -/
theorem opening (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) (child : Dig) (o : Opening) (v : View)
    (found : view h p l child o=some v)
    (lengths : o.chains.length=(params (route p) l.val).len)
    (chainRange : ∀x∈o.chains,x<ChainSize)
    (starts : ∀j,s (route p) l.val (treeId p l) (leafId p l) j<ChainSize)
    (leafEq : project 112 v.leaf=project 112 (leafFull h s (route p) l.val (treeId p l) (leafId p l)))
    (leafSafe : let a:=leafQuery l.val (leafId p l) (treeId p l) (continueEnds h (route p) l.val
        (treeId p l) (leafId p l) v.rank o.chains)
        let b:=leafQuery l.val (leafId p l) (treeId p l) (endpoints h s (route p) l.val
           (treeId p l) (leafId p l) (params (route p) l.val).cap)
        project 112 (h a)=project 112 (h b) → a=b)
    (safe : let z:=params (route p) l.val
       let cuts:=endpoints h s (route p) l.val (treeId p l) (leafId p l) (digits z v.rank)
       ∀ i:Fin z.len,let d:=digits z v.rank i.val
       ∀ q t,(q,t)∈WotsChain.pairs h l.val (treeId p l) (leafId p l) i.val d (z.cap i.val-d)
         ((o.chains[i.val]?).getD 0) ((cuts[i.val]?).getD 0) → chainValue h q=chainValue h t → q=t) :
    o.chains=endpoints h s (route p) l.val (treeId p l) (leafId p l) (digits (params (route p) l.val) v.rank) := by
   let r:=route p
   let z:=params r l.val
   have len : z.len≤23:=by cases hh:route p <;> fin_cases l <;> simp [z,r,hh,params]
   have num : ChainSize≤2^129:=by decide
   have eq:=leafSafe (by rw [←(fields found).2.2,leafCanonical h s p l];exact leafEq)
   have cEq:=LeafWords.equal (by simp [continueEnds,endpoints]) (by simpa only [continueEnds,List.length_ofFn] using len)
      (fun x mem=>(continue_lt _ _ _ _ _ _ _ chainRange x mem).trans_le num)
      (fun y mem=>(endpoints_lt _ _ _ _ _ _ _ starts y mem).trans_le num) eq
   apply vector h r l (treeId p l) (leafId p l) v.rank _ _ lengths (by simp [endpoints,r]) chainRange
      (endpoints_lt _ _ _ _ _ _ _ starts) _ safe
   exact cEq.trans (continue_honest h s r l (treeId p l) (leafId p l) v.rank).symm

#print axioms opening
end ShrincsGolfCandidate.Caps2833.Security.WotsInputs
end
