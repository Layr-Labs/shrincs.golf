import ShrincsGolfCandidate.Caps2833.Security.NarrowVerify
import ShrincsGolfCandidate.Caps2833.Security.OpeningBinding
import ShrincsGolfCandidate.Caps2833.Security.ByteBinding

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

/-- Conditions preserved by the clean monitor. A request still needs to occur in
the actual cache and have a well-formed encoding before this result can bind it. -/
structure CleanHt (E:Finset Query) (t:Table Vertex) (base:Words E) (kind:Query→Form) (cache:Cache Vertex) : Prop where
 all : structuredQueries⊆E
 origin : Origins t decodePublic kind (paddedHash (extend E ∅ base)) cache
 kindAt : ∀q, forestKind ((address q).1.toNat%256)=false → kind q=htKind q

theorem canonical_bound (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E) (q:Query)
    (f:Frame Vertex) (dec:decodePublic q=some f) (good:f.Matches t):
    schemeHash E (familyAt t) (publicAt t) base q=publicAt t (address q):=by
  rw [←hash_every E all t base]
  simp only [canonical,dec,good,if_true,decoded_site q f dec,publicAt]

theorem CleanHt.binding {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
    (clean:CleanHt E t base kind s) {q canon:Query} (f:Frame Vertex) (form:decodePublic q=some f)
    (shared:address q=address canon)
    (real:∃f,decodePublic canon=some f ∧ f.Matches t)
    (mem:s.memo q=some (schemeHash E (familyAt t) (publicAt t) base q))
    (hit:((kind q).label (t f.site)).Hit (paddedHash (schemeHash E (familyAt t) (publicAt t) base) q)):
    q=canon:=by
  have observed:=(observed_edge E clean.all t base kind s clean.origin q f form mem hit).1
  have canonical:=(decoded_public t canon).mp real
  rw [shared,canonical] at observed
  exact Option.some.inj observed.symm

theorem CleanHt.projected {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
    (clean:CleanHt E t base kind s) {q canon:Query} (n:Nat)
    (shape:(n=113 ∧ kind q=.chain) ∨ (n=112 ∧ kind q=.merkle))
    (dec:∃f,decodePublic q=some f) (shared:address q=address canon)
    (real:∃f,decodePublic canon=some f ∧ f.Matches t)
    (mem:s.memo q=some (schemeHash E (familyAt t) (publicAt t) base q))
    (eq:let h:=schemeHash E (familyAt t) (publicAt t) base;project n (h q)=project n (h canon)):
    q=canon:=by
  obtain ⟨f,df⟩:=dec
  obtain ⟨g,dg,valid⟩:=real
  apply clean.binding f df shared ⟨g,dg,valid⟩ mem
  have val:=canonical_bound E clean.all t base canon g dg valid
  dsimp only at eq
  rw [val,←shared] at eq
  rw [decoded_site q f df]
  rcases shape with ⟨rfl,k⟩|⟨rfl,k⟩ <;> rw [k] <;> exact eq

theorem chain_decode (x:Chain) (n:Nat) (lt:n<256) (v:ChainIn):
    let q:=chainFrame x.l.val x.leaf x.tree x.col n v
    (address q).1.toNat%256=24 ∧ ∃f,decodePublic q=some f:=by
  let q:=chainFrame x.l.val x.leaf x.tree x.col n v
  let a:=chainSite x.l.val x.leaf x.tree x.col n
  let hdr:=24+256*x.l.val+4096*x.leaf+2^24*x.col+2^32*n
  have hl:=x.l.isLt;have hf:=x.leaf_bound;have hc:=x.col_bound
  have addressOk:address q=a:=chain_address ..
  have wh:(address q).1.toNat=hdr:=by
    rw [addressOk];exact Nat.mod_eq_of_lt (by dsimp [hdr];omega)
  have wt:(address q).2.toNat=x.tree:=by rw [addressOk];exact Nat.mod_eq_of_lt x.tree_bound
  have tag:hdr%256=24:=by dsimp [hdr];omega
  refine ⟨wh ▸ tag,?_⟩
  change ∃f,decodePublic q=some f
  simp only [decodePublic,htDecode,wh,wt,tag,show forestKind 24=false from rfl,Bool.false_eq_true,if_false,if_true,
    show hdr/256%16=x.l.val by dsimp [hdr];omega, show hdr/4096%4096=x.leaf by dsimp [hdr];omega,
    show hdr/2^24%256=x.col by dsimp [hdr];omega,show hdr/2^32%256=n by dsimp [hdr];omega]
  rw [addressOk]
  have inp:unpack (chainFrame x.l.val x.leaf x.tree x.col n) q=some v:=unpack_ok (chainFrame_inj ..) _
  rcases stepArg_present x n lt with ⟨i,sv,_⟩|⟨i,sv,_⟩ <;>
    simp [chainRead,PublicPlant.read,inp,sv,claims,Arg.claim,v.isLt,a]

theorem CleanHt.chain_step {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
   (clean:CleanHt E t base kind s) (x:Chain) (n:Nat) (lt:n<256) (v:ChainIn)
   (mem:let q:=chainFrame x.l.val x.leaf x.tree x.col n v
        s.memo q=some (schemeHash E (familyAt t) (publicAt t) base q)):
   let h:=schemeHash E (familyAt t) (publicAt t) base
   let q:=chainFrame x.l.val x.leaf x.tree x.col n v
   chainValue h q=chainValue h (firstQuery t x n) → q=firstQuery t x n:=by
   intro h q eq
   obtain ⟨tag,df⟩:=chain_decode x n lt v
   obtain ⟨f,dec,valid,_⟩:=first_frame t x n lt
   have shape:kind q=.chain:=by
     rw [clean.kindAt q (by rw [show (address q).1.toNat%256=24 from tag];rfl)]
     simp only [htKind,show (address q).1.toNat%256=24 from tag,if_true]
   exact clean.projected 113 (Or.inl ⟨rfl,shape⟩) df ((chain_address ..).trans (chain_address ..).symm)
      ⟨f,dec,valid⟩ mem eq

#print axioms CleanHt.projected
#print axioms chain_decode
#print axioms CleanHt.chain_step
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

variable {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
local notation "plant" => schemeHash E (familyAt t) (publicAt t) base

theorem CleanHt.canonical_next (clean:CleanHt E t base kind s) (x:Chain) (n:Nat) (lt:n<256):
 chainValue plant (firstQuery t x n)=readCut (n+1) (t (x.vertex (n+1))):=by
 obtain ⟨f,dec,valid,site⟩:=first_frame t x n lt
 rw [←hash_every E clean.all t base]
 change project 113 (canonical t decodePublic _ (firstQuery t x n))=_
 simp only [canonical,dec,valid,if_true,site,readCut]

/-- At every step reached during verification, the compared authentic request
really uses the canonical predecessor at this stage of the same chain. -/
theorem CleanHt.chain_pairs (clean:CleanHt E t base kind s) (x:Chain) (count n:Nat)
   (v:Nat) (bound:v<ChainSize) (limit:n+count≤256)
   (recorded:∀q∈SecretRead.reads plant (HtOracle.chain x.l.val x.leaf x.tree x.col count n v),s.memo q=some (plant q)):
   ∀a b,(a,b)∈WotsChain.pairs plant x.l.val x.tree x.leaf x.col n count v (readCut n (t (x.vertex n))) →
      chainValue plant a=chainValue plant b → a=b:=by
 induction count generalizing n v with
 | zero=>simp [WotsChain.pairs]
 | succ k ih=>
   let p:=chainQuery x.l.val x.leaf x.tree x.col n v
   let b:=firstQuery t x n
   have lt:n<256:=by omega
   have mem:s.memo p=some (plant p):=recorded _ (List.mem_cons_self ..)
   have tail:∀q∈SecretRead.reads plant (HtOracle.chain x.l.val x.leaf x.tree x.col k (n+1) (chainValue plant p)),
     s.memo q=some (plant q):=fun q m=>recorded _ (List.mem_cons_of_mem _ m)
   intro a c pair eq
   change (a,c)∈(p,b)::WotsChain.pairs plant x.l.val x.tree x.leaf x.col (n+1) k (chainValue plant p) (chainValue plant b) at pair
   rcases List.mem_cons.mp pair with head|more
   · cases head
     exact clean.chain_step x n lt ⟨v,bound⟩ mem eq
   · have next:chainValue plant b=readCut (n+1) (t (x.vertex (n+1))):=clean.canonical_next x n lt
     rw [next] at more
     exact ih (n+1) (chainValue plant p) (project_lt 113 _) (by omega) tail a c more eq

theorem CleanHt.opening_chains (clean:CleanHt E t base kind s) (p:Position) (l:Fin 4) (rank:Nat) (o:Opening)
  (range:∀x∈o.chains,x<ChainSize)
  (memo:∀q∈SecretRead.reads plant (HtOracle.ends (route p) l.val (treeId p l) (leafId p l) rank o.chains),s.memo q=some (plant q)):
  let z:=params (route p) l.val
  let cuts:=endpoints plant (labelStart (familyAt t)) (route p) l.val (treeId p l) (leafId p l) (digits z rank)
  ∀i:Fin z.len,let d:=digits z rank i.val
    ∀ q a,(q,a)∈WotsChain.pairs plant l.val (treeId p l) (leafId p l) i.val d (z.cap i.val-d)
         ((o.chains[i.val]?).getD 0) ((cuts[i.val]?).getD 0) →
      chainValue plant q=chainValue plant a → q=a:=by
  intro z cuts i d
  let x:=actual p l i
  have cap: z.cap i.val≤65:=(cap_bounds ..).2
  have dcap:d≤z.cap i.val:=digits_le .. 
  have vRange:(o.chains[i.val]?.getD 0)<ChainSize:=by
    cases el:o.chains[i.val]? with
    | none=>exact (by decide : 0<ChainSize)
    | some v=>exact range _ (List.mem_of_getElem? el)
  have cut:cuts[i.val]?=some (readCut d (t (x.vertex d))):=cut_value E clean.all t base p l (digits z rank) i (by omega)
  simp only [cut,Option.getD_some]
  apply clean.chain_pairs x (z.cap i.val-d) d _ vRange (by omega)
  intro q qread
  apply memo
  exact vector_contains plant _ _ i (List.mem_ofFn.mpr ⟨i,rfl⟩) q qread

#print axioms CleanHt.chain_pairs
#print axioms CleanHt.opening_chains
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

private theorem list_claims (xs:List Arg) (ys:List Nat) (len:xs.length=ys.length)
    (allowed:∀a∈xs,∀v:Nat,∃vs,a.claim v=some vs):∃vs,claims xs ys=some vs:=by
 induction xs generalizing ys with
 | nil=>cases ys with
        | nil=>exact ⟨[],rfl⟩
        | cons=>simp at len
 | cons a xs ih=>
   cases ys with
   | nil=>simp at len
   | cons b ys=>
     obtain ⟨u,hu⟩:=allowed a (List.mem_cons_self ..) b
     obtain ⟨v,hv⟩:=ih ys (by simpa only [List.length_cons,Nat.succ.injEq] using len)
       (fun c m=>allowed c (List.mem_cons_of_mem _ m))
     exact ⟨u++v,by simp [claims,hu,hv]⟩

private theorem leaf_terms (l lf tree:Nat) (hl:l<16) (hf:lf<4096) (ht:tree<2^40)
    (i:Fin (params (region l tree lf) l).len) (v:Nat):
    ∃vs,(stepArg (leafSite l lf tree) l tree lf i.val ((params (region l tree lf) l).cap i.val)).claim v=some vs:=by
 have ci:=i.isLt;have len:=params_len (region l tree lf) l
 have cap:=cap_bounds (region l tree lf) l i.val
 generalize eq:(params (region l tree lf) l).cap i.val=n
 cases n with
 | zero=>omega
 | succ j=>
   have small:rank (chainSite l lf tree i.val j)<rank (leafSite l lf tree):=by
     rw [chain_rank l lf tree i.val j hl hf (by omega) (by omega),leaf_rank l lf tree hl hf ht];omega
   exact ⟨[(.inr (chainSite l lf tree i.val j),.chain v)],by simp only [stepArg,small,if_true,Arg.claim]⟩

theorem leaf_decode (l lf tree:Nat) (hl:l<16) (hf:lf<4096) (ht:tree<2^40)
     (xs:List Nat) (len:xs.length=(params (region l tree lf) l).len) (bound:∀v∈xs,v<ChainSize):
     let q:=leafQuery l lf tree xs
     (address q).1.toNat%256=28 ∧ ∃f,decodePublic q=some f:=by
 let z:=params (region l tree lf) l
 let q:=leafQuery l lf tree xs
 let a:=leafSite l lf tree
 let hdr:=28+256*l+4096*lf+2^24*tree
 have width:z.len≤23:=params_len .. 
 have addressOk:address q=a:=leaf_address _ _ _ _ (len ▸ width)
 have wh:(address q).1.toNat=hdr:=by rw [addressOk];exact Nat.mod_eq_of_lt (by dsimp [hdr];omega)
 have tag:hdr%256=28:=by dsimp [hdr];omega
 refine ⟨wh ▸ tag,?_⟩
 change ∃f,decodePublic q=some f
 simp only [decodePublic,htDecode,wh,tag,show forestKind 28=false from rfl,Bool.false_eq_true,if_false,if_true,
    show ¬(28:Nat)=24 by decide,show hdr/256%16=l by dsimp [hdr];omega, show hdr/4096%4096=lf by dsimp [hdr];omega,
    show hdr/2^24=tree by dsimp [hdr];omega]
 rw [addressOk]
 let vals:LeafIn z.len:=fun i=>⟨xs[i.val]'(len.symm ▸ i.isLt),bound _ (List.getElem_mem _)⟩
 have observed:List.ofFn (fun i=>(vals i).val)=xs:=by
   apply List.ext_getElem (by simp only [List.length_ofFn];exact len.symm)
   intro i h1 h2;simp only [List.getElem_ofFn];rfl
 have coded:leafFrame l lf tree z.len vals=q:=by unfold leafFrame;rw [observed]
 have inp:unpack (leafFrame l lf tree z.len) q=some vals:=coded ▸ unpack_ok (leafFrame_inj _ _ _ _ width) vals
 let terms:=List.ofFn (fun i:Fin z.len=>stepArg a l tree lf i.val (z.cap i.val))
 obtain ⟨out,found⟩:=list_claims terms (List.ofFn (fun i=>(vals i).val)) (by simp [terms])
   (by intro term mem v;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem;exact leaf_terms l lf tree hl hf ht i v)
 refine ⟨⟨.inr a,out⟩,?_⟩
 change PublicPlant.read (.inr a) (leafFrame l lf tree z.len) (fun v=>List.ofFn (fun i=>(v i).val)) terms q=_
 unfold PublicPlant.read
 rw [inp];change (claims terms (List.ofFn (fun i=>(vals i).val)) >>= _) = _
 rw [found];rfl

variable {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
local notation "plant" => schemeHash E (familyAt t) (publicAt t) base
local notation "seeds" => labelStart (familyAt t)

theorem CleanHt.leaf_step (clean:CleanHt E t base kind s) (p:Position) (l:Fin 4) (xs:List Nat)
   (len:xs.length=(params (route p) l.val).len) (bound:∀v∈xs,v<ChainSize)
   (mem:let q:=leafQuery l.val (leafId p l) (treeId p l) xs;s.memo q=some (plant q)):
   let q:=leafQuery l.val (leafId p l) (treeId p l) xs
   let c:=leafQuery l.val (leafId p l) (treeId p l) (endpoints plant seeds (route p) l.val (treeId p l) (leafId p l) (params (route p) l.val).cap)
   project 112 (plant q)=project 112 (plant c) → q=c:=by
   intro q c eq
   let lf:=leafId p l
   let tr:=treeId p l
   let a:=leafSite l.val lf tr
   let g:=publicAt t
   have hl:l.val<16:=by have:=l.isLt;omega
   have hf:lf<4096:=(real_bounds p l).2.1
   have ht:tr<2^40:=tree_domain p l
   have cls:region l.val tr lf=route p:=(region_real p l lf).trans (leafClass p l)
   have small:=params_len (route p) l.val
   have qaddr:address q=a:=leaf_address _ _ _ _ (len.trans_le small)
   have caddr:address c=a:=leaf_address _ _ _ _ (by simpa only [endpoints,List.length_ofFn] using small)
   obtain ⟨tag,df⟩:=leaf_decode l.val lf tr hl hf ht xs (by simpa only [cls] using len) bound
   have shape:kind q=.merkle:=by
     rw [clean.kindAt q (by rw [show (address q).1.toNat%256=28 from tag];rfl)]
     simp only [htKind,show (address q).1.toNat%256=28 from tag];decide
   apply clean.projected 112 (Or.inr ⟨rfl,shape⟩) df (qaddr.trans caddr.symm) _ mem eq
   apply (decoded_public t c).mpr
   rw [caddr,publicWire,leaf_wire _ _ _ _ _ hl hf ht,Option.orElse_some]
   apply congrArg some
   apply congrArg (leafQuery l.val lf tr)
   unfold ends
   dsimp only
   rw [cls]
   apply congrArg List.ofFn;funext i
   have cap:= (cap_bounds (route p) l.val i.val).2;have ci:=i.isLt
   rw [before_smaller _ _ a _ _ _ _ _ hl hf (by omega) (by omega) (by rw [show rank a=6400 from leaf_rank _ _ _ hl hf ht];omega)]
   have run:=chain_read E clean.all seeds (schemeForest (familyAt t)) g base l.val tr lf i.val 0 ((params (route p) l.val).cap i.val) hl hf ht (by omega) (by omega)
   have zero:before seeds g l.val tr lf i.val 0=seeds (route p) l.val tr lf i.val:=by rw [before,cls]
   rw [zero,Nat.zero_add] at run
   exact run.symm

#print axioms leaf_decode
#print axioms CleanHt.leaf_step
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

theorem merge_decode (l tree d j:Nat) (hl:l<16) (ht:tree<2^40) (hd:0<d) (hd':d<16) (hj:j<1024)
    (u v:MerkleIn):
    let q:=mergeFrame l d j tree (u,v)
    (address q).1.toNat%256=32 ∧ ∃f,decodePublic q=some f:=by
 let q:=mergeFrame l d j tree (u,v)
 let a:=mergeSite l d j tree
 let hdr:=32+256*l+4096*d+65536*j
 have addressOk:address q=a:=merge_address ..
 have wh:(address q).1.toNat=hdr:=by rw [addressOk];exact Nat.mod_eq_of_lt (by dsimp [hdr];omega)
 have wt:(address q).2.toNat=tree:=by rw [addressOk];exact Nat.mod_eq_of_lt (by omega)
 have tag:hdr%256=32:=by dsimp [hdr];omega
 refine ⟨wh ▸ tag,?_⟩
 change ∃f,decodePublic q=some f
 simp only [decodePublic,htDecode,wh,wt,tag,show forestKind 32=false from rfl,Bool.false_eq_true,if_false,if_true,
    show ¬(32:Nat)=24 by decide,show ¬(32:Nat)=28 by decide,show hdr/256%16=l by dsimp [hdr];omega,
    show hdr/4096%16=d by dsimp [hdr];omega,show hdr/65536=j by dsimp [hdr];omega]
 rw [addressOk]
 have inp:unpack (mergeFrame l d j tree) q=some (u,v):=unpack_ok (mergeFrame_inj ..) _
 have rb (i:Nat) (hi:i<2048):rank (rowSite l tree (d-1) i)<rank a:=row_smaller l tree d j i hl ht hd hd' (by omega) hi
 simp [mergeRead,PublicPlant.read,inp,claims,childArg,rb (2*j) (by omega),rb (2*j+1) (by omega),Arg.claim]

variable {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
local notation "plant" => schemeHash E (familyAt t) (publicAt t) base
local notation "g" => publicAt t

theorem CleanHt.merge_step (clean:CleanHt E t base kind s) (l tree d j:Nat) (hl:l<16) (ht:tree<2^40)
   (hd:0<d) (hd':d<16) (hj:j<1024) (u v:MerkleIn)
   (mem:let q:=mergeFrame l d j tree (u,v);s.memo q=some (plant q))
   (equal:project 112 (plant (mergeFrame l d j tree (u,v)))=project 112 (g (mergeSite l d j tree))):
   u.val=project 112 (g (rowSite l tree (d-1) (2*j))) ∧ v.val=project 112 (g (rowSite l tree (d-1) (2*j+1))):=by
   let left:MerkleIn:=⟨project 112 (g (rowSite l tree (d-1) (2*j))),project_lt 112 _⟩
   let right:MerkleIn:=⟨project 112 (g (rowSite l tree (d-1) (2*j+1))),project_lt 112 _⟩
   let q:=mergeFrame l d j tree (u,v)
   let c:=mergeFrame l d j tree (left,right)
   let a:=mergeSite l d j tree
   obtain ⟨tag,df⟩:=merge_decode l tree d j hl ht hd hd' hj u v
   have shape:kind q=.merkle:=by
     rw [clean.kindAt q (by rw [show (address q).1.toNat%256=32 from tag];rfl)]
     simp only [htKind,show (address q).1.toNat%256=32 from tag];decide
   have rb (i:Nat) (hi:i<2048):rank (rowSite l tree (d-1) i)<rank a:=row_smaller l tree d j i hl ht hd hd' (by omega) hi
   have qc:address q=a:=merge_address ..
   have cc:address c=a:=merge_address ..
   have canonical:∃f,decodePublic c=some f ∧ f.Matches t:=by
     apply (decoded_public t c).mpr
     rw [cc,publicWire,merge_wire _ _ _ _ _ _ hl hd' (by omega) (by omega),Option.orElse_some]
     simp only [earlier,if_pos (rb (2*j) (by omega)),if_pos (rb (2*j+1) (by omega))];rfl
   have cval:plant c=g a:=merge_at E _ _ g base l tree d j hl ht hd hd' hj (clean.all ((mem_structuredQueries _).2 (by decide : 0<7)))
   have same:q=c:=clean.projected 112 (Or.inr ⟨rfl,shape⟩) df (qc.trans cc.symm) canonical mem (by change project 112 (plant q)=project 112 (plant c);rw [cval];exact equal)
   have words: (u,v)=(left,right):=mergeFrame_inj l d j tree same
   exact ⟨congrArg (fun x:MerkleIn×MerkleIn=>x.1.val) words,congrArg (fun x:MerkleIn×MerkleIn=>x.2.val) words⟩

#print axioms merge_decode
#print axioms CleanHt.merge_step
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

variable {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
local notation "plant" => schemeHash E (familyAt t) (publicAt t) base
local notation "g" => publicAt t

/-- Clean authentication of every physical merge on either side of the
uneven top tree, starting only with the public projection of its final node. -/
theorem CleanHt.path (clean:CleanHt E t base kind s) (l tree:Nat) (hl:l<16) (ht:tree<2^40)
    (xs:List Nat) (d i:Nat) (raw:Dig) (fit:d+xs.length≤10) (pos:i<2^xs.length)
    (deep:l=3 → d=0 → i<124) (bound:∀v∈xs,v<MerkleSize)
    (memo:∀q∈SecretRead.reads plant (HtOracle.climb l tree xs d i raw),s.memo q=some (plant q))
    (finalEq:project 112 (climbWire (merge plant l tree) xs d i raw)=
       project 112 (g (rowSite l tree (d+xs.length) 0))):
    xs=siblings (fun dep idx=>g (rowSite l tree dep idx)) xs.length d i ∧
       project 112 raw=project 112 (g (rowSite l tree d i)):=by
 induction xs generalizing d i raw with
 | nil=>
   have zero:i=0:=by simpa only [List.length_nil,Nat.pow_zero,Nat.lt_one_iff] using pos
   subst i
   exact ⟨rfl,finalEq⟩
 | cons z zs ih=>
   let cur:=project 112 raw
   let x:=if i%2=0 then cur else z
   let y:=if i%2=0 then z else cur
   let q:=mergeQuery l (d+1) (i/2) tree x y
   have wrap:(if i%2=0 then mergeQuery l (d+1) (i/2) tree cur z else mergeQuery l (d+1) (i/2) tree z cur)=q:=by
     by_cases ev:i%2=0 <;>simp [q,x,y,ev]
   have read:
       SecretRead.reads plant (HtOracle.climb l tree (z::zs) d i raw)=
       q::SecretRead.reads plant (HtOracle.climb l tree zs (d+1) (i/2) (plant q)):=by
     rw [HtOracle.climb]
     rw [show (if i%2=0 then mergeQuery l (d+1) (i/2) tree (project 112 raw) z else mergeQuery l (d+1) (i/2) tree z (project 112 raw))=q from wrap]
     rfl
   rw [read] at memo
   have first:s.memo q=some (plant q):=memo q (List.mem_cons_self ..)
   have next:∀r∈SecretRead.reads plant (HtOracle.climb l tree zs (d+1) (i/2) (plant q)),s.memo r=some (plant r):=
     fun r m=>memo r (List.mem_cons_of_mem _ m)
   simp only [List.length_cons] at fit pos
   have half:i/2<2^zs.length:=by rw [Nat.div_lt_iff_lt_mul (by decide : 0<2)];simpa only [Nat.pow_succ] using pos
   have parent:i/2<1024:=half.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : zs.length≤10))
   have tailFit:d+1+zs.length≤10:=by omega
   have sameDepth:d+(z::zs).length=d+1+zs.length:=by simp;omega
   have convert:climbWire (merge plant l tree) (z::zs) d i raw=climbWire (merge plant l tree) zs (d+1) (i/2) (plant q):=by
     rw [climbWire]
     apply congrArg (climbWire (merge plant l tree) zs (d+1) (i/2))
     by_cases ev:i%2=0
     · rw [if_pos ev]
       apply congrArg plant
       dsimp only [q,x,y];rw [if_pos ev,if_pos ev]
     · rw [if_neg ev]
       apply congrArg plant
       dsimp only [q,x,y];rw [if_neg ev,if_neg ev]
   rw [convert,sameDepth] at finalEq
   obtain ⟨tail,subroot⟩:=ih (d+1) (i/2) (plant q) tailFit half (by omega) (fun u m=>bound u (List.mem_cons_of_mem _ m)) next finalEq
   have alive:¬(l=3 ∧ d + 1 = 1 ∧ 62 ≤ (i / 2)):=by intro ⟨lh,lv,hh⟩;have upper := deep lh (by omega);omega
   have dest:rowSite l tree (d+1) (i/2)=mergeSite l (d+1) (i/2) tree:=by unfold rowSite;rw [if_neg (by omega),if_neg alive]
   rw [dest] at subroot
   have cb:cur<MerkleSize:=project_lt 112 _
   have zb:z<MerkleSize:=bound z (List.mem_cons_self ..)
   have xb:x<MerkleSize:=by unfold x;split <;>assumption
   have yb:y<MerkleSize:=by unfold y;split <;>assumption
   obtain ⟨left,right⟩:=clean.merge_step l tree (d+1) (i/2) hl ht (by omega) (by omega) parent ⟨x,xb⟩ ⟨y,yb⟩ first subroot
   change x=project 112 (g (rowSite l tree (d+1-1) (2*(i/2)))) at left
   change y=project 112 (g (rowSite l tree (d+1-1) (2*(i/2)+1))) at right
   simp only [Nat.add_sub_cancel] at left right
   by_cases even:i%2=0
   · have orig:2*(i/2)=i:=by omega
     have sib:2*(i/2)+1=i+1:=by omega
     simp only [x,y,even,if_true,orig,sib] at left right
     exact ⟨by simp only [List.length_cons,siblings,even,if_true];rw [←tail,right],left⟩
   · have orig:2*(i/2)+1=i:=by omega
     have sib:2*(i/2)=i-1:=by omega
     simp only [x,y,even,if_false] at left right
     rw [sib] at left;rw [orig] at right
     exact ⟨by simp only [List.length_cons,siblings,even,if_false];rw [←tail,left],right⟩

#print axioms CleanHt.path
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

theorem opening_segments (h:Hash) (p:Position) (l:Fin 4) (child:Dig) (o:Opening) (v:OpeningBinding.View)
    (hv:OpeningBinding.view h p l child o=some v):
    let q:=digestQuery l.val (leafId p l) (treeId p l) o.counter child
    let ends:=HtOracle.ends (route p) l.val (treeId p l) (leafId p l) v.rank o.chains
    let leaf:=leafQuery l.val (leafId p l) (treeId p l) (evalWithAnswerFn h ends)
    let climb:=HtOracle.climb l.val (treeId p l) v.siblings (firstLevel p l) (pathIndex p l) v.leaf
    SecretRead.reads h (HtOracle.opening p l child o)=q::(SecretRead.reads h ends ++ leaf::SecretRead.reads h climb):=by
   obtain ⟨hit,sibs,lf⟩:=WotsInputs.fields hv
   have fit:¬o.quotient*(params (route p) l.val).divisor+v.carry≥MerkleSize:=by
     intro bad
     simp only [OpeningBinding.view,hit,Bind.bind,Option.bind,bad,if_true] at hv
     contradiction
   have single (q:Query):SecretRead.reads h (liftM (OracleSpec.query (spec:=HashSpec) q))=[q]:=rfl
   have value (q:Query):evalWithAnswerFn h (liftM (OracleSpec.query (spec:=HashSpec) q))=h q:=rfl
   have blank {A:Type} (x:A):SecretRead.reads h (pure x)=[]:=rfl
   dsimp only
   unfold HtOracle.opening
   unfold answerAt at hit
   simp only [trace_bind,single,value,hit,fit,if_false,blank,List.append_nil,List.singleton_append,HtOracle.ends_eval,sibs,lf]

   rw [HtOracle.ends_eval]

variable {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
local notation "plant" => schemeHash E (familyAt t) (publicAt t) base
local notation "seeds" => labelStart (familyAt t)

theorem CleanHt.cuts (clean:CleanHt E t base kind s) (p:Position) (l:Fin 4) (child:Dig) (o:Opening) (v:OpeningBinding.View)
    (hv:OpeningBinding.view plant p l child o=some v) (olen:o.chains.length=(params (route p) l.val).len)
    (range:∀x∈o.chains,x<ChainSize)
    (memo:∀q∈SecretRead.reads plant (HtOracle.opening p l child o),s.memo q=some (plant q))
    (leafEq:project 112 v.leaf=project 112 (leafFull plant seeds (route p) l.val (treeId p l) (leafId p l))):
    o.chains=endpoints plant seeds (route p) l.val (treeId p l) (leafId p l) (digits (params (route p) l.val) v.rank) ∧
       CutsRead p l v.rank s.seen:=by
   have allMemo:=memo
   rw [opening_segments plant p l child o v hv] at allMemo
   have eMemo:∀q∈SecretRead.reads plant (HtOracle.ends (route p) l.val (treeId p l) (leafId p l) v.rank o.chains),s.memo q=some (plant q):=
     fun q m=>allMemo q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl m)))
   have leafMemo:=allMemo _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_cons_self ..))))
   rw [HtOracle.ends_eval] at leafMemo
   have starts j:seeds (route p) l.val (treeId p l) (leafId p l) j<ChainSize:=by
     unfold labelStart fetch
     dsimp only
     split
     · exact Fin.isLt _
     · decide
   have cuts:=WotsInputs.opening plant seeds p l child o v hv olen range starts leafEq
     (clean.leaf_step p l _ (by simp [continueEnds]) (WotsInputs.continue_lt _ _ _ _ _ _ _ range) leafMemo)
     (clean.opening_chains p l v.rank o range eMemo)
   refine ⟨cuts,?_⟩
   obtain ⟨hit,_,_⟩:=WotsInputs.fields hv
   have fit:o.quotient*(params (route p) l.val).divisor+v.carry<MerkleSize:=by
     by_contra! bad
     simp only [OpeningBinding.view,hit,Bind.bind,Option.bind,bad,if_true] at hv
     contradiction
   apply cuts_from_opening E clean.all t base _ kind s clean.origin p l child o v.carry v.rank hit fit cuts
   intro q m;rw [memo q m];rfl

#print axioms opening_segments
#print axioms CleanHt.cuts
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

private theorem current_leaf (p:Position) (l:Fin 4):
  rowSite l.val (treeId p l) (firstLevel p l) (pathIndex p l)=leafSite l.val (leafId p l) (treeId p l):=by
 by_cases top:l.val=3
 · have el:l=3:=Fin.ext top
   subst l
   by_cases deep:p.1.val<124
   · have rt:route p=false:=by simp [route,show ¬124≤p.1.val by omega]
     simp [firstLevel,pathIndex,rowSite,rt]
   · have rt:route p=true:=by simp [route,show 124≤p.1.val by omega]
     have hk:62≤p.1.val-62:=by omega
     have recover:p.1.val-62+62=p.1.val:=by omega
     simp [firstLevel,pathIndex,rowSite,rt,hk,recover,leafId,F5Caps2833.Address.physical]
 · simp [firstLevel,pathIndex,rowSite,top]

private theorem starting_depth (p:Position) (l:Fin 4):
 (firstLevel p l+(params (route p) l.val).height=if l.val=3 then 9 else (params (route p) l.val).height) ∧
 firstLevel p l+(params (route p) l.val).height≤10:=by
 cases rt:route p <;>fin_cases l <;> simp [firstLevel,rt,params]

theorem unprojected_root (f:MerklePath.Merge) (xs:List Nat) (nonempty:xs≠[]) (d i:Nat) (a b:Dig)
   (eq:project 112 a=project 112 b):climbWire f xs d i a=climbWire f xs d i b:=by
 cases xs with
 | nil=>contradiction
 | cons z zs=>simp only [climbWire,eq]

variable {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
local notation "plant" => schemeHash E (familyAt t) (publicAt t) base
local notation "seeds" => labelStart (familyAt t)
local notation "g" => publicAt t

theorem CleanHt.authenticate (clean:CleanHt E t base kind s) (p:Position) (l:Fin 4) (child root:Dig) (o:Opening) (v:OpeningBinding.View)
    (hv:OpeningBinding.view plant p l child o=some v) (ret:verifyOpening plant p l child o=some root)
    (len:v.siblings.length=(params (route p) l.val).height) (range:∀z∈v.siblings,z<MerkleSize)
    (memo:∀q∈SecretRead.reads plant (HtOracle.opening p l child o),s.memo q=some (plant q))
    (key:project 112 root=project 112 (rootAt plant seeds p l)):
   v.siblings=authWith plant seeds p l ∧
     project 112 v.leaf=project 112 (leafFull plant seeds (route p) l.val (treeId p l) (leafId p l)) ∧
     root=rootAt plant seeds p l:=by
   rw [OpeningBinding.verify_view,hv] at ret
   have actualRoot:climbWire (merge plant l.val (treeId p l)) v.siblings (firstLevel p l) (pathIndex p l) v.leaf=root:=Option.some.inj ret
   let row:=fun d i=>g (rowSite l.val (treeId p l) d i)
   have ht:=tree_domain p l
   have hl:l.val<16:=by have:=l.isLt;omega
   have fit: firstLevel p l+v.siblings.length≤10:=len ▸ (starting_depth p l).2
   have top:l.val=3→firstLevel p l=0→pathIndex p l<124:=by
     intro top f
     have el:l=3:=Fin.ext top
     subst l
     by_cases deep:p.1.val<124
     · have rt:route p=false:=by simp [route,show ¬124≤p.1.val by omega]
       simp only [pathIndex,rt,Bool.false_eq_true,and_false,if_false,leafId,F5Caps2833.Address.physical];exact deep
     · have rt:route p=true:=by simp [route,show 124≤p.1.val by omega]
       simp [firstLevel,rt] at f
   have hm:=memo
   rw [opening_segments plant p l child o v hv] at hm
   have pm:∀q∈SecretRead.reads plant (HtOracle.climb l.val (treeId p l) v.siblings (firstLevel p l) (pathIndex p l) v.leaf),s.memo q=some (plant q):=
     fun q m=>hm q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ m))))
   have publicRoot:=root_read E clean.all seeds (schemeForest (familyAt t)) g base p l
   have eq:project 112 (climbWire (merge plant l.val (treeId p l)) v.siblings (firstLevel p l) (pathIndex p l) v.leaf)=project 112 (row (firstLevel p l+v.siblings.length) 0):=by
     rw [actualRoot,key,len,(starting_depth p l).1]
     exact congrArg (project 112) publicRoot
   obtain ⟨siblingsAgree,leaf⟩:=clean.path l.val _ hl ht v.siblings _ _ v.leaf fit (len ▸ pathIndex_lt p l) top range pm eq
   have pathEq:v.siblings=authWith plant seeds p l:=by
     have canon:authWith plant seeds p l=siblings row (params (route p) l.val).height (firstLevel p l) (pathIndex p l):=auth_read E clean.all seeds (schemeForest (familyAt t)) g base p l
     rw [canon,←len]
     exact siblingsAgree
   rw [current_leaf] at leaf
   have canonicalLeaf:=leaf_full_read E clean.all seeds (schemeForest (familyAt t)) g base (route p) l.val (treeId p l) (leafId p l) hl
     (real_bounds p l).2.1 ht (region_real p l (leafId p l)).symm
   have lfEq:=leaf.trans (congrArg (project 112) canonicalLeaf).symm
   refine ⟨pathEq,lfEq,?_⟩
   rw [←actualRoot,pathEq]
   have nz:authWith plant seeds p l≠[]:=by
     intro empty
     have depth:=authWith_size plant seeds p l
     have positive:0<(params (route p) l.val).height:=(layerFacts ..).2.2.2.1
     rw [empty,List.length_nil] at depth;omega
   exact (unprojected_root _ _ nz _ _ _ _ lfEq).trans (authenticated ..)

#print axioms CleanHt.authenticate
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

structure OpeningShape (r:Bool) (l:Fin 4) (o:Opening) : Prop where
 chains : o.chains.length=(params r l.val).len
 outer : o.outer.length=(params r l.val).height-1
 chainBound : ∀u∈o.chains,u<ChainSize
 outerBound : ∀u∈o.outer,u<MerkleSize

theorem decoded_shape (r:Bool) (m:Wire.Material) (l:Fin 4) (valid:Wire.Valid r m):
    OpeningShape r l ((htNodes r m).atLayer l.val):=by
 rw [ByteBinding.atLayer]
 refine ⟨by simp [layerNodes],by simp [layerNodes],?_,?_⟩
 · intro u present
   obtain ⟨j,rfl⟩:=List.mem_ofFn.mp present
   have inside:ci r l j.val<172:=(locateChain r l j.val j.isLt).1
   have below:ci r l j.val<136:=by
     have size:=j.isLt
     cases r <;>fin_cases l <;>simp [ci,chainBase,params] at * <;>omega
   have b:=valid.1 ⟨_,inside⟩
   rw [show Wire.nodeFactor (⟨ci r l j.val,inside⟩:Fin 172).val=2 from if_pos below] at b
   rw [show Wire.radix*(2*Wire.nodeBase)=ChainSize by decide +kernel] at b
   simpa only [Wire.atN,dif_pos inside] using b
 · intro u present
   obtain ⟨j,rfl⟩:=List.mem_ofFn.mp present
   have inside:mi r l j.val<172:=(locateOuter r l j.val j.isLt).1
   have above:¬mi r l j.val<136:=by cases r <;>simp [mi] <;>omega
   have b:=valid.1 ⟨_,inside⟩
   rw [show Wire.nodeFactor (⟨mi r l j.val,inside⟩:Fin 172).val=1 from if_neg above,Nat.one_mul] at b
   simpa only [Wire.atN,dif_pos inside] using b

variable {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
local notation "plant" => schemeHash E (familyAt t) (publicAt t) base
local notation "seeds" => labelStart (familyAt t)

/-- A clean actual layer discloses its exact signed rank inputs, every
projected sibling, and the complete unprojected 256-bit parent. -/
theorem CleanHt.layer (clean:CleanHt E t base kind s) (p:Position) (l:Fin 4) (child root:Dig) (o:Opening)
  (shape:OpeningShape (route p) l o) (evaluated:evalWithAnswerFn plant (HtOracle.opening p l child o)=some root)
  (memo:∀q∈SecretRead.reads plant (HtOracle.opening p l child o),s.memo q=some (plant q))
  (key:project 112 root=project 112 (rootAt plant seeds p l)):
  ∃v,OpeningBinding.view plant p l child o=some v ∧
     answerAt plant p l child o.counter=some (v.carry,v.rank) ∧ v.rank<(params (route p) l.val).words ∧
     v.siblings=(o.quotient*(params (route p) l.val).divisor+v.carry)::o.outer ∧
     v.siblings=authWith plant seeds p l ∧
     o.chains=endpoints plant seeds (route p) l.val (treeId p l) (leafId p l) (digits (params (route p) l.val) v.rank) ∧
     CutsRead p l v.rank s.seen ∧ root=rootAt plant seeds p l:=by
   rw [HtOracle.opening_eval] at evaluated
   have map:=evaluated
   rw [OpeningBinding.verify_view] at map
   cases hv:OpeningBinding.view plant p l child o with
   | none=>rw [hv] at map;contradiction
   | some v=>
     obtain ⟨hit,sibs,_⟩:=WotsInputs.fields hv
     have fit:o.quotient*(params (route p) l.val).divisor+v.carry<MerkleSize:=by
       by_contra! bad
       simp only [OpeningBinding.view,hit,Bind.bind,Option.bind,bad,if_true] at hv;contradiction
     have depth:(params (route p) l.val).height>0:=(layerFacts ..).2.2.2.1
     have len:v.siblings.length=(params (route p) l.val).height:=by rw [sibs,List.length_cons,shape.outer];omega
     have bound:∀z∈v.siblings,z<MerkleSize:=by rw [sibs];exact fun _ m=> (List.mem_cons.mp m).elim (fun eq=>eq ▸ fit) (shape.outerBound _)
     obtain ⟨auth,lf,result⟩:=clean.authenticate p l child root o v hv evaluated len bound memo key
     obtain ⟨chains,cuts⟩:=clean.cuts p l child o v hv shape.chains shape.chainBound memo lf
     exact ⟨v,rfl,hit,(Wots.readRank_exact _ _ _ _ (layerFacts ..).2.1 hit).2.1,sibs,auth,chains,cuts,result⟩

#print axioms decoded_shape
#print axioms CleanHt.layer
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end
