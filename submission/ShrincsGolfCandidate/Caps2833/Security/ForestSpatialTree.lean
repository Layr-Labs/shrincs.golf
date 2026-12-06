import ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
import ShrincsGolfCandidate.Caps2833.Forest.PublicFields
import ShrincsGolfCandidate.Caps2833.Forest.PublicCutSeed
import ShrincsGolfCandidate.Caps2833.Forest.PublicCausalEdge

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open F5Caps2833.Occupancy Disclosure
set_option autoImplicit false
set_option maxHeartbeats 550000

abbrev slot (p:Site)(r:Fin 12)(o:Nat)(j:Fin 5)(idx:Nat):Slot:=⟨p,r,o,j,idx⟩
abbrev available (hist:List Receipt)(p:Site)(r:Fin 12)(o:Nat)(j:Fin 5)(i n:Nat):Prop:=
 Available hist ForestReceipt.caps (slot p r o j i) n
abbrev childKnown (hist:List Receipt)(p:Site)(r:Fin 12)(o:Nat)(x:Fin 16):Prop:=
 RootKnown hist p (11-(r.val+1)) (childOwner o x.val)
abbrev ordinary (r:Fin 12):Prop:= r.val≠5 ∧ r.val≠11
abbrev startFromChildren {hist:List Receipt}{p:Site}{r:Fin 12}{o i:Nat}{j:Fin 5}
 (ord:ordinary r)(hj:j.val<depth r)(z:∀x:Fin 16,block r j x=i→childKnown hist p r o x):
 available hist p r o j i 0 := .start (.subtree p r o j i ord hj z)

theorem signed_start (hist:List Receipt)(d:Receipt)(h:d∈hist)(r:Fin 12)(j:Fin 5):
 Available hist ForestReceipt.caps (cut d r j) (ForestReceipt.caps d.pos r j-d.digit r j):=.start (.signed d h r j)

def InParent (hist:List Receipt)(p:Site)(r:Fin 12)(o:Nat)(j:Fin 5)(b:Nat):Prop:=
 (∃d∈hist,d.pos=p ∧ ownerNat d r.val=o ∧ block r j (d.edge r)/2=b) ∨
 (ordinary r ∧ ∀x:Fin 16,block r j x/2=b→childKnown hist p r o x)

private theorem parent_xor (r:Fin 12)(j:Fin 5)(e:Fin 16): (block r j e^^^1)/2=block r j e/2:=
 (show ∀(r:Fin 12)(j:Fin 5)(e:Fin 16), (block r j e^^^1)/2=block r j e/2 by decide +kernel) r j e

/-- An exposed edge has either a signer passing its parent or a completely
    reconstructed underlying block. This holds even for an advanced edge. -/
theorem parent_source {hist:List Receipt}{p:Site}{r:Fin 12}{o i stage:Nat}{j:Fin 5}
 (hj:j.val<depth r)(h:available hist p r o j i stage):
 (∃d∈hist,d.pos=p ∧ ownerNat d r.val=o ∧ block r j (d.edge r)/2=i/2) ∨
 ordinary r ∧ ∀x:Fin 16,block r j x=i→childKnown hist p r o x:=by
 obtain ⟨k,_,source⟩:=origin h
 generalize z:slot p r o j i=a at source
 cases source with
 | signed d hd rr jj=>
   obtain ⟨pp,rr',oo,jj',ii⟩:=Slot.mk.inj z
   subst rr;subst jj;left;refine ⟨d,hd,pp.symm,oo.symm,?_⟩
   rw [ii,chosen,if_neg (Nat.ne_of_lt hj),parent_xor]
 | pathStart d hd rr jj small=>
   obtain ⟨pp,rr',oo,jj',ii⟩:=Slot.mk.inj z
   subst rr;subst jj;exact Or.inl ⟨d,hd,pp.symm,oo.symm,by rw [ii]⟩
 | subtree p' rr o' jj b ord _ children=>
   obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=Slot.mk.inj z
   exact Or.inr ⟨ord,children⟩

private theorem partition (n b:Nat)(h:n/2=b):n=2*b∨n=2*b+1:=by omega

theorem merge_sources {hist:List Receipt}{p:Site}{r:Fin 12}{o b sl sr:Nat}{j:Fin 5}
 (hj:j.val<depth r)(l:available hist p r o j (2*b) sl)(v:available hist p r o j (2*b+1) sr):
 InParent hist p r o j b:=by
 rcases parent_source hj l with ⟨d,hd,hp,ho,idx⟩|⟨ord,left⟩
 · exact Or.inl ⟨d,hd,hp,ho,by omega⟩
 rcases parent_source hj v with ⟨d,hd,hp,ho,idx⟩|⟨_,right⟩
 · exact Or.inl ⟨d,hd,hp,ho,by omega⟩
 exact Or.inr ⟨ord,fun x hx=>(partition _ _ hx).elim (left x) (right x)⟩

private theorem parent_block (r:Fin 12)(x:Fin 16)(j k:Fin 5)(h:j.val=k.val+1)(hj:j.val<depth r):
 block r j x/2=block r k x:=by
 revert h hj
 exact (show ∀(r:Fin 12)(x:Fin 16)(j k:Fin 5),j.val=k.val+1→j.val<depth r→block r j x/2=block r k x by decide +kernel) r x j k

theorem merge_child {hist:List Receipt}{p:Site}{r:Fin 12}{o b:Nat}{j k:Fin 5}
 (hcol:j.val=k.val+1)(hj:j.val<depth r)(src:InParent hist p r o j b):available hist p r o k b 0:=by
 have hk:k.val<depth r:=by omega
 rcases src with ⟨d,hd,hp,ho,hb⟩|⟨ord,chs⟩
 · rw [parent_block r _ j k hcol hj] at hb
   have e:path d r k=slot p r o k b:=by simp only [path,slot,hp,ho,hb]
   change Available hist ForestReceipt.caps (slot p r o k b) 0
   rw [←e];exact .start (.pathStart d hd r k hk)
 · exact startFromChildren ord hk (fun x hx=>chs x ((parent_block r x j k hcol hj).trans hx))

theorem merge_root {hist:List Receipt}{p:Site}{r:Fin 12}{o:Nat}(src:InParent hist p r o 0 0):
 RootKnown hist p (11-r.val) o:=by
 rcases src with ⟨d,hd,hp,ho,_⟩|⟨ord,chs⟩
 · exact .signed ⟨d,hd,hp,ho⟩
 · have lim:=r.isLt
   have rr:r.val≠11:=ord.2
   have g:r.val≠5:=ord.1
   have idx:11-r.val=(11-(r.val+1))+1:=by omega
   rw [idx]
   exact .combined (by omega) (by omega) (fun x=>chs x (by
     exact (show ∀(r:Fin 12),r.val≠11→∀x:Fin 16,block r 0 x/2=0 by decide +kernel) r rr x))

theorem guard_source {hist:List Receipt}{p:Site}{r:Fin 12}{o i n:Nat}{j:Fin 5}
 (hj:j.val=depth r)(h:available hist p r o j i n):
 ∃d∈hist,d.pos=p ∧ ownerNat d r.val=o ∧ (d.edge r).val=i:=by
 obtain ⟨k,_,source⟩:=origin h
 generalize z:slot p r o j i=a at source
 cases source with
 | signed d hd rr jj=>
   obtain ⟨pp,rr',oo,jj',ii⟩:=Slot.mk.inj z
   subst rr;subst jj
   exact ⟨d,hd,pp.symm,oo.symm,by simpa only [chosen,if_pos hj] using ii.symm⟩
 | pathStart d hd rr jj small=>
   obtain ⟨_,rfl,_,rfl,_⟩:=Slot.mk.inj z;omega
 | subtree p' rr o' jj b ord small children=>
   obtain ⟨_,rfl,_,rfl,_⟩:=Slot.mk.inj z;omega

end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy Disclosure
open F5Caps2833.Address (flat)
set_option autoImplicit false
set_option maxHeartbeats 550000

abbrev col (c:Nat):Fin 5:=⟨c%5,Nat.mod_lt _ (by decide)⟩
abbrev row (r:Nat):Fin 12:=⟨r%12,Nat.mod_lt _ (by decide)⟩

inductive Cell where
 | cut (p:Site)(r:Fin 12)(o:Nat)(j:Fin 5)(idx step:Nat)
 | root (p:Site)(r:Fin 12)(o:Nat)
 deriving DecidableEq

def Cell.allowed (hist:List Receipt):Cell→Prop
 | .cut p r o j i k=>available hist p r o j i k
 | .root p r o=>r.val=0 ∨ RootKnown hist p (11-r.val) o

def rawCell (p:Site)(t:Nat):Option Cell:=
 let r:=row (t/256%16)
 let o:=t/4096%256
 match t%256 with
 | 4=>some (.cut p r o (col (depth r)) (t/2^20%16) (t/2^24+1))
 | 8=>some (.cut p r o (col (depth r-1)) (t/2^20) 0)
 | 12=>some (.cut p r o (col (t/2^20%8)) (t/2^23%32) (t/2^28+1))
 | 16=>let c:=t/2^20%8
       if c=0 then some (.root p r o) else some (.cut p r o (col (c-1)) (t/2^23) 0)
 | _=>none
def addressCell (a:PublicPlant.Address):Option Cell:=(positionOf a.2.toNat).bind (fun p=>rawCell p a.1.toNat)

private theorem row_eq (r:Fin 12):row r.val=r:=Fin.ext (Nat.mod_eq_of_lt r.isLt)
private theorem at_tag (p:Site)(t:Nat)(ht:t<2^64):addressCell (headerSite t (flat p))=rawCell p t:=by
 unfold addressCell;rw [site_pos];change rawCell p ((BitVec.ofNat 64 t).toNat)=_;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht]
theorem guard_cell (p:Site)(r:Fin 12)(o i k:Nat)(ho:o<256)(hi:i<16)(hk:k<16):
 addressCell (headerSite (guardTag r o i k) (flat p))=some (.cut p r o (col (depth r)) i (k+1)):=by
 obtain ⟨z,t,a,b,c,d,_⟩:=guard_parts r o i k r.isLt ho hi hk
 rw [at_tag _ _ z];simp only [rawCell,t,a,b,c,d,row_eq]
theorem leaf_cell (p:Site)(r:Fin 12)(o i:Nat)(ho:o<256)(hi:i<16):
 addressCell (headerSite (leafTag r o i) (flat p))=some (.cut p r o (col (depth r-1)) i 0):=by
 obtain ⟨z,t,a,b,c⟩:=leaf_parts r o i r.isLt ho hi
 rw [at_tag _ _ z];simp only [rawCell,t,a,b,c,row_eq]
theorem chain_cell (p:Site)(r:Fin 12)(o c i k:Nat)(ho:o<256)(hc:c<4)(hi:i<32)(hk:k<32):
 addressCell (headerSite (chainTag r o c i k) (flat p))=some (.cut p r o (col c) i (k+1)):=by
 obtain ⟨z,t,a,b,c',d,e,_⟩:=chain_parts r o c i k r.isLt ho hc hi hk
 rw [at_tag _ _ z];simp only [rawCell,t,a,b,c',d,e,row_eq]
theorem merge_cell (p:Site)(r:Fin 12)(o c i:Nat)(ho:o<256)(hc:c<4)(hi:i<16):
 addressCell (headerSite (mergeTag r o c i) (flat p))=
 (if c=0 then some (.root p r o) else some (.cut p r o (col (c-1)) i 0)):=by
 obtain ⟨z,t,a,b,c',d⟩:=merge_parts r o c i r.isLt ho hc hi
 rw [at_tag _ _ z];simp only [rawCell,t,a,b,c',d,row_eq]

theorem outside_public {a:PublicPlant.Address}(h:Outside (.inr a)){u:Cell}(eq:addressCell a=some u)(hist:List Receipt):u.allowed hist:=by
 cases pos:positionOf a.2.toNat with
 |none=>simp [addressCell,pos] at eq
 |some p=>
  change (forestKind _=false ∨ topSite a=true) at h
  simp only [addressCell,pos,Option.bind_some] at eq
  rcases h with nf|top
  · have f:(a.1.toNat%256≠4 ∧ a.1.toNat%256≠8 ∧ a.1.toNat%256≠12 ∧ a.1.toNat%256≠16):=by
      rcases eq_or_ne (a.1.toNat%256) 4 with e|e
      · rw [e] at nf;contradiction
      rcases eq_or_ne (a.1.toNat%256) 8 with f|f
      · rw [f] at nf;contradiction
      rcases eq_or_ne (a.1.toNat%256) 12 with g|g
      · rw [g] at nf;contradiction
      rcases eq_or_ne (a.1.toNat%256) 16 with k|k
      · rw [k] at nf;contradiction
      exact ⟨e,f,g,k⟩
    unfold rawCell at eq;split at eq <;>simp_all
  · rcases of_decide_eq_true top with outer|⟨kind,small⟩
    · simp [rawCell,outer] at eq
    · have tag:a.1.toNat%256=16:=by omega
      have r:a.1.toNat/256%16=0:=by omega
      have c:a.1.toNat/2^20%8=0:=by omega
      simp only [rawCell,tag,r,c,if_true,Option.some.injEq] at eq
      subst u;exact Or.inl rfl

end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy Disclosure
open F5Caps2833.Address (flat)
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

abbrev guardArg (p:Site)(r:Fin 12)(o i:Nat) := term (.guard p r (o*2^rowDepth r+i))
def LegalGuard (p:Site)(r:Fin 12)(o i:Nat):Prop:=guarded r=true ∧ o<nOwners (canonical p) r ∧ i<2^rowDepth r

inductive Names : Vertex→Cell→Prop
| publicWord {a u}(name:addressCell a=some u):Names (.inr a) u
| guardSeed {p r o i k}(live:LegalGuard p r o i)(exactSeed:guardArg p r o i=.seed k):
  Names (.inl k) (.cut p r o (col (depth r)) i 0)

/-- Encoders need a genuine seed for every geometrically valid guard coordinate. -/
def PrivateCode:Prop:= (∀p r o i,LegalGuard p r o i→∃ k,guardArg p r o i=.seed k) ∧
 (∀p r o i q s h j k, LegalGuard p r o i→LegalGuard q s h j→guardArg p r o i=.seed k→guardArg q s h j=.seed k→
 p=q ∧ r=s ∧ o=h ∧ i=j) ∧
 (∀p r o i k,LegalGuard p r o i→guardArg p r o i=.seed k→¬Outside (.inl k))

theorem Names.unique (privateCode:PrivateCode){v:Vertex}{a b:Cell}(x:Names v a)(y:Names v b):a=b:=by
 cases x with
 | publicWord x=>cases y with | publicWord y=>exact Option.some.inj (x.symm.trans y)
 | guardSeed l x=>cases y with | guardSeed m y=>
     obtain ⟨rfl,rfl,rfl,rfl⟩:=privateCode.2.1 _ _ _ _ _ _ _ _ _ l m x y
     rfl

abbrev names (arg:Arg)(c:Cell):Prop:=∃v,vertex arg=some v ∧ Names v c

theorem private_name (code:PrivateCode)(p:Site)(r:Fin 12)(o i:Nat)(live:LegalGuard p r o i):
 names (guardArg p r o i) (.cut p r o (col (depth r)) i 0):=by
 obtain ⟨k,eq⟩:=code.1 p r o i live
 exact ⟨.inl k,by rw [eq];rfl,.guardSeed live eq⟩

private theorem named_public (p:Site)(tag:Nat)(c:Cell)(h:addressCell (headerSite tag (flat p))=some c):
 names (term (outputFrom p tag)) c := ⟨_,rfl,.publicWord h⟩

theorem guarded_word (priv:PrivateCode)(p:Site)(r:Fin 12)(o i n:Nat)(live:LegalGuard p r o i)(hn:n≤16):
 names (term (chainInput p (guardTag r o i 0) 24 (.guard p r (o*2^rowDepth r+i)) n)) (.cut p r o (col (depth r)) i n):=by
 cases n with
 |zero=>exact private_name priv p r o i live
 |succ n=>
   have ho:=lt_of_lt_of_le live.2.1 (owner_le_256 p r)
   have hi:=lt_of_lt_of_le live.2.2 (Nat.pow_le_pow_right (by decide:0<2) (depth_le_four r))
   have eq:guardTag r o i 0+n*2^24=guardTag r o i n:=by simp [guardTag]
   simp only [chainInput,eq]
   exact named_public _ _ _ (guard_cell p r o i n ho hi (by omega))

theorem tree_word (p:Site)(r:Fin 12)(o n i:Nat)(ho:o<256)(hn:n<rowDepth r)(hi:i<16):
 names (term (treeInput p r o n i)) (.cut p r o (col (rowDepth r-(n+1))) i 0):=by
 unfold treeInput;split
 next z=>subst n;exact named_public _ _ _ (leaf_cell p r o i ho hi)
 next nz=>
   have dep:=depth_le_four r
   have h:=merge_cell p r o (rowDepth r-n) i ho (by omega) hi
   rw [if_neg (show rowDepth r-n≠0 by omega),show rowDepth r-n-1=rowDepth r-(n+1) by omega] at h
   exact named_public _ _ _ h

theorem sibling_word (p:Site)(r:Fin 12)(o n i phase:Nat)(ho:o<256)(hn:n<rowDepth r)(hi:i<16)(hs:phase≤16):
 names (term (chainInput p (chainTag r o (rowDepth r-(n+1)) i 0) 28 (treeInput p r o n i) phase))
       (.cut p r o (col (rowDepth r-(n+1))) i phase):=by
 cases phase with
 |zero=>exact tree_word p r o n i ho hn hi
 |succ k=>
   have dep:=depth_le_four r
   generalize ec:rowDepth r-(n+1)=c
   have eq:chainTag r o c i 0+k*2^28=chainTag r o c i k:=by simp [chainTag]
   simp only [chainInput,eq]
   exact named_public _ _ _ (chain_cell p r o c i k ho (by omega) (by omega) (by omega))

end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy Disclosure
open F5Caps2833.Address (flat)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def Permitted (hist:List Receipt)(v:Vertex):Prop:=∀c,Names v c→c.allowed hist
def Informed (hist:List Receipt)(a:Arg):Prop:=∀v,vertex a=some v→Permitted hist v
theorem Informed.cell {hist:List Receipt}{a:Arg}{c:Cell}(h:Informed hist a)(n:names a c):c.allowed hist:=by
 obtain ⟨v,e,k⟩:=n;exact h _ e _ k

theorem hash_name (p:Site)(tag:Nat)(c:Cell)(h:addressCell (headerSite tag (flat p))=some c):
 names (term (outputFrom p tag)) c := ⟨_,rfl,.publicWord h⟩

private theorem rowCap_pos (p:Site)(r:Fin 12)(j:Nat)(good:j<rowDepth r):0<cap p r j:=by
 apply (cap_range p r j _).1
 exact (show ∀(b:Bool)(r:Fin 12),rowDepth r≤(rowCaps b r).length by decide +kernel) (canonical p).route r |> fun le=>good.trans_le le

theorem true_guard (priv:PrivateCode)(hist:List Receipt)(p:Site)(r:Fin 12)(o i k:Nat)(g:LegalGuard p r o i)
 (step:k<16)(h:Informed hist (term (ForestRecipe.guardNode p r o i k).x)):
 available hist p r o (col (depth r)) i (k+1):=by
 apply Available.advance
 have bound:=guarded_word priv p r o i k g step.le
 have eq:(ForestRecipe.guardNode p r o i k).x=chainInput p (guardTag r o i 0) 24 (.guard p r (o*2^rowDepth r+i)) k:=by
   cases k with
   |zero=>rfl
   |succ k=>simp [ForestRecipe.guardNode,chainInput,guardTag]
 rw [eq] at h;exact h.cell bound

theorem true_chain (hist:List Receipt)(p:Site)(r:Fin 12)(o j i k:Nat)(ho:o<256)(hj:j<rowDepth r)
 (hi:i<2^(j+1))(hk:k<32)(h:Informed hist (term (chainNode p r o j i k).x)):
 available hist p r o (col j) i (k+1):=by
 apply Available.advance
 have D:=depth_le_four r
 have inRange:i<16:=hi.trans_le (Nat.pow_le_pow_right (by decide:0<2) (show j+1≤4 by omega))
 cases k with
 |zero=>
   by_cases edge:j+1=rowDepth r
   · have ix:depth r-1=j:=by change rowDepth r-1=j;omega
     have H:=hash_name p _ _ (leaf_cell p r o i ho inRange)
     rw [ix] at H
     exact (show Informed hist (term (outputFrom p (leafTag r o i))) by
       simpa only [chainNode,show ¬0>0 by decide,if_false,if_pos edge] using h).cell H
   · have H:=merge_cell p r o (j+1) i ho (by omega) inRange
     rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel] at H
     exact (show Informed hist (term (outputFrom p (mergeTag r o (j+1) i))) by
       simpa only [chainNode,show ¬0>0 by decide,if_false,if_neg edge] using h).cell (hash_name _ _ _ H)
 |succ k=>
   have C:=chain_cell p r o j i k ho (by omega) (by omega) (by omega)
   exact (show Informed hist (term (outputFrom p (chainTag r o j i k))) by
      simpa only [chainNode,Nat.succ_pos,if_true,Nat.add_sub_cancel] using h).cell (hash_name _ _ _ C)

theorem true_merge (hist:List Receipt)(p:Site)(r:Fin 12)(o j i:Nat)(ho:o<256)(hj:j<rowDepth r)
 (hi:i<2^j)(x:Informed hist (term (mergeNode p r o j i).x))(y:Informed hist (term (mergeNode p r o j i).y)):
 (if j=0 then Cell.root p r o else Cell.cut p r o (col (j-1)) i 0).allowed hist:=by
 have D:=depth_le_four r
 have ir:i<8:=hi.trans_le (Nat.pow_le_pow_right (by decide:0<2) (show j≤3 by omega))
 have k:=cap_small p r j (by omega)
 have u:=chain_cell p r o j (2*i) (cap p r j-1) ho (by omega) (by omega) (by omega)
 have v:=chain_cell p r o j (2*i+1) (cap p r j-1) ho (by omega) (by omega) (by omega)
 have L:=x.cell (hash_name _ _ _ u)
 have R:=y.cell (hash_name _ _ _ v)
 have jj:(col j).val=j:=Nat.mod_eq_of_lt (by omega)
 have small:(col j).val<depth r:=by rw [jj];exact hj
 have parent:=merge_sources small L R
 by_cases zero:j=0
 · subst j
   have z:i=0:=by change i<1 at hi;omega
   subst i;exact Or.inr (merge_root parent)
 · rw [if_neg zero]
   have old:(col (j-1)).val=j-1:=Nat.mod_eq_of_lt (by omega)
   exact merge_child (by rw [jj,old];omega) small parent

end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy Disclosure
open F5Caps2833.Address (flat)
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

private theorem last_block (r:Fin 12)(x:Fin 16):block r (col (depth r-1)) x=x.val:=
 (show ∀(r:Fin 12)(x:Fin 16),block r (col (depth r-1)) x=x.val by decide +kernel) r x

theorem true_leaf (hist:List Receipt)(p:Site)(r:Fin 12)(o i:Nat)(ho:o<256)(hi:i<2^rowDepth r)
 (x:Informed hist (term (leafNode p r o i).x))(y:Informed hist (term (leafNode p r o i).y)):
 available hist p r o (col (depth r-1)) i 0:=by
 have D:=depth_le_four r
 have ls:(col (depth r-1)).val<depth r:=(show ∀r:Fin 12,(col (depth r-1)).val<depth r by decide +kernel) r
 have idp:(col (depth r)).val=depth r:=Nat.mod_eq_of_lt (by change rowDepth r<5;omega)
 have l16:i<16:=hi.trans_le (Nat.pow_le_pow_right (by decide) D)
 by_cases guard:guarded r=true
 · have k:=cap_small p r (rowDepth r) D
   have lt:cap p r (rowDepth r)-1<16:=by omega
   have g:=guard_cell p r o i (cap p r (rowDepth r)-1) ho l16 lt
   have got:= (show Informed hist (term (outputFrom p (guardTag r o i (cap p r (rowDepth r)-1)))) by simpa only [leafNode,guard,if_true] using x).cell (hash_name _ _ _ g)
   obtain ⟨d,hd,hp,ow,ed⟩:=guard_source idp got
   have eq:path d r (col (depth r-1))=slot p r o (col (depth r-1)) i:=by simp [path,slot,hp,ow,last_block,ed]
   change Available hist ForestReceipt.caps (slot p r o _ i) 0
   rw [←eq];exact .start (.pathStart d hd r _ ls)
 · have ord:ordinary r:=by simpa [ordinary,guarded,not_or] using guard
   let nxt:=row (r.val+1)
   have nv:nxt.val=r.val+1:=Nat.mod_eq_of_lt (by have:=r.isLt;have:=ord.2;omega)
   have small:o%16*16+i<256:=by have:=Nat.mod_lt o (by decide:0<16);omega
   have g:=merge_cell p nxt (o%16*16+i) 0 0 small (by decide) (by decide)
   rw [if_pos rfl] at g
   have H:Informed hist (term (outputFrom p (mergeTag nxt (o%16*16+i) 0 0))):=by
     rw [nv];simpa only [leafNode,if_neg ord.2] using y
   have root:=H.cell (hash_name _ _ _ g)
   change nxt.val=0 ∨ RootKnown hist p (11-nxt.val) (o%16*16+i) at root
   rw [nv] at root
   have sub:=root.resolve_left (by omega)
   exact startFromChildren ord ls (fun z hz=>by rw [last_block] at hz;change RootKnown hist p (11-(r.val+1)) (o%16*16+z.val);rw [hz];exact sub)

end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy Disclosure
open F5Caps2833.Address (flat)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

/-- An accepted physical hash call at a public forest site is one of precisely
the five address families, with all coordinates inside the original dimensions. -/
inductive Geometry : Node→Prop
| guard (p:Site)(r:Fin 12)(o i k:Nat)(live:LegalGuard p r o i)(hk:k<cap p r (rowDepth r)):Geometry (ForestRecipe.guardNode p r o i k)
| leaf (p:Site)(r:Fin 12)(o i:Nat)(ho:o<nOwners (canonical p) r)(hi:i<2^rowDepth r):Geometry (leafNode p r o i)
| chain (p:Site)(r:Fin 12)(o c i k:Nat)(ho:o<nOwners (canonical p) r)(hc:c<rowDepth r)(hi:i<2^(c+1))(hk:k<cap p r c):Geometry (chainNode p r o c i k)
| merge (p:Site)(r:Fin 12)(o c i:Nat)(ho:o<nOwners (canonical p) r)(hc:c<rowDepth r)(hi:i<2^c):Geometry (mergeNode p r o c i)
| outer (p:Site)(l i:Nat):Geometry (outerNode p l i)

theorem geometry {a:PublicPlant.Address}{n:Node}(selected:candidate a=some n):Geometry n:=by
 cases hp:positionOf a.2.toNat with
 |none=>simp [candidate,hp] at selected
 |some p=>
  simp only [candidate,hp,Bind.bind,Option.bind] at selected
  split at selected
  next outer=>
   split at selected <;>simp_all
   subst n;exact .outer ..
  next other=>
   split at selected
   next hr=>
    by_cases good:a.1.toNat/4096%256<nOwners (canonical p) ⟨_,hr⟩
    · simp only [guard,good,if_true,pure,Bind.bind,Option.bind] at selected
      split at selected
      all_goals first|contradiction|skip
      all_goals split at selected <;>simp_all
      all_goals subst n
      all_goals first
        | exact .guard _ _ _ _ _ ⟨by tauto,good,by tauto⟩ (by tauto)
        | exact .leaf _ _ _ _ good (by tauto)
        | exact .chain _ _ _ _ _ _ good (by tauto) (by tauto) (by tauto)
        | exact .merge _ _ _ _ _ good (by tauto) (by tauto)
    · simp [guard,good] at selected
   next=>contradiction

theorem node_permitted (priv:PrivateCode)(hist:List Receipt)(n:Node)(g:Geometry n)
 (x:Informed hist (term n.x))(y:Informed hist (term n.y)):
 Permitted hist (.inr (headerSite n.tag (flat n.p))):=by
 intro w named
 cases named with | publicWord eq=>
 cases g with
 | guard p r o i k l hk=>
   have K:=hk.trans_le (cap_small p r (rowDepth r) (depth_le_four r))
   have O:=l.2.1.trans_le (owner_le_256 p r)
   have I:=l.2.2.trans_le (Nat.pow_le_pow_right (by decide:0<2) (depth_le_four r))
   have out:=guard_cell p r o i k O I K
   cases Option.some.inj (out.symm.trans eq)
   exact true_guard priv hist p r o i k l K x
 | leaf p r o i ho hi=>
   have O:=ho.trans_le (owner_le_256 p r)
   have I:=hi.trans_le (Nat.pow_le_pow_right (by decide:0<2) (depth_le_four r))
   cases Option.some.inj ((leaf_cell p r o i O I).symm.trans eq)
   exact true_leaf hist p r o i O hi x y
 | chain p r o c i k ho hc hi hk=>
   have D:=depth_le_four r
   have C:c<4:=by omega
   have I:=hi.trans_le (Nat.pow_le_pow_right (by decide:0<2) (show c+1≤4 by omega))
   have K:=hk.trans_le (cap_small p r c (by omega))
   have O:=ho.trans_le (owner_le_256 p r)
   cases Option.some.inj ((chain_cell p r o c i k O C (by omega) (by omega)).symm.trans eq)
   exact true_chain hist p r o c i k O hc hi (by omega) x
 | merge p r o c i ho hc hi=>
   have D:=depth_le_four r
   have C:c<4:=by omega
   have I:=hi.trans_le (Nat.pow_le_pow_right (by decide:0<2) (show c≤3 by omega))
   have O:=ho.trans_le (owner_le_256 p r)
   have e:=(merge_cell p r o c i O C (by omega)).symm.trans eq
   have m:=true_merge hist p r o c i O hc hi x y
   split at e <;>rename_i same
   · cases Option.some.inj e;simpa only [if_pos same] using m
   · cases Option.some.inj e;simpa only [if_neg same] using m
 | outer p l i=>
   exact outside_public (Or.inr (top_tag p l i true)) eq hist

end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy Disclosure ForestReceipt
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def cutCell (d:Decoded)(r:Fin 12)(j:Fin 5):Cell:=
 .cut (receipt d).pos r (ownerNat (receipt d) r.val) j (chosen (receipt d) r j) (ChainDisclosure.phase d r j)

theorem cut_name (priv:PrivateCode){raw:BitVec 256}{d:Decoded}(hit:decode raw=some d)(r:Fin 12)(j:Fin 5)
 (act:ChainDisclosure.active r j):names (openingTerm d (cutIndex r j)) (cutCell d r j):=by
 have route':d.route=(canonical d.position).route:=decoded_route _ _ hit
 have owner:=owner_path d (decoded_limits _ _ hit).1 (decoded_limits _ _ hit).2.1 r
 have o:ownerAt d r<nOwners (canonical d.position) r:=by simpa only [nOwners,route'] using owner
 have l: d.leaves r<2^rowDepth r:=(decoded_limits _ _ hit).2.1 r
 have capEq (c:Nat):cap d.position r c=((rowCaps d.route r)[c]?).getD 0:=by unfold cap;rw [route']
 have eq:col j.val=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
 unfold openingTerm;rw [(cutIndex_opening d r j act).2];unfold cutCell
 simp only [exact_owner hit]
 by_cases endcol:j.val=depth r
 · have guardedR:guarded r=true:=(show ∀(r:Fin 12)(j:Fin 5),ChainDisclosure.active r j→j.val=depth r→guarded r=true by unfold ChainDisclosure.active;decide +kernel) r j act endcol
   have q:=guarded_word priv d.position r (ownerAt d r) (d.leaves r)
      (cap d.position r (rowDepth r)-d.digits r (rowDepth r)) ⟨guardedR,o,l⟩
      ((Nat.sub_le ..).trans (cap_small d.position r (rowDepth r) (depth_le_four r)))
   have J:col (depth r)=j:=by rw [←endcol];exact eq
   rw [if_pos endcol,Disclosure.chosen,if_pos endcol,exact_edge hit]
   change names (term (guardInput d r)) (.cut d.position r (ownerAt d r) j (d.leaves r) (ChainDisclosure.phase d r j))
   unfold guardInput;dsimp only
   have E:j.val=rowDepth r:=endcol
   simpa only [J,ChainDisclosure.phase,E,capEq] using q
 · have less:j.val<rowDepth r:=(show ∀(r:Fin 12)(j:Fin 5),ChainDisclosure.active r j→j.val≠depth r→j.val<rowDepth r by unfold ChainDisclosure.active;decide +kernel) r j act endcol
   let n:=rowDepth r-(j.val+1)
   have hn:n<rowDepth r:=by dsimp[n];omega
   have k:rowDepth r-(n+1)=j.val:=by dsimp [n];omega
   have idx:((d.leaves r>>>n)^^^1)<16:=lt_of_lt_of_le (side_bound r _ _ l hn)
      (Nat.pow_le_pow_right (by decide:0<2) (show rowDepth r-n≤4 by have:=depth_le_four r;omega))
   have h:=sibling_word d.position r (ownerAt d r) n _ (cap d.position r j.val-d.digits r j.val)
     (o.trans_le (owner_le_256 ..)) hn idx ((Nat.sub_le _ _).trans (cap_small _ _ _ (by have:=j.isLt;omega)))
   rw [if_neg endcol,ForestReceipt.sibling_cut hit r j less]
   change names (term (siblingInput d r n)) (.cut d.position r (ownerAt d r) j ((d.leaves r>>>n)^^^1) _)
   unfold siblingInput;dsimp only;rw [k]
   simpa only [k,eq,capEq,ChainDisclosure.phase] using h

theorem at_signed (hist:List Receipt){d:Decoded}{raw:BitVec 256}(hit:decode raw=some d)(mem:receipt d∈hist)
 (r:Fin 12)(j:Fin 5):(cutCell d r j).allowed hist:=by
 change Available hist caps (cut (receipt d) r j) (ChainDisclosure.phase d r j)
 have H:=signed_start hist (receipt d) mem r j
 rwa [decoded_cap hit] at H

private theorem covers_index (i:Fin 49):∃r:Fin 12,∃j:Fin 5,ChainDisclosure.active r j ∧ cutIndex r j=i.val:=by
 exact (show ∀i:Fin 49,∃r:Fin 12,∃j:Fin 5,decide (j.val<rowDepth r.val+(if r.val=5∨r.val=11 then 1 else 0))=true ∧ cutIndex r j=i.val by decide +kernel) i
   |> fun ⟨r,j,h,e⟩=>⟨r,j,(show j.val<rowDepth r.val+(if r.val=5∨r.val=11 then 1 else 0) from of_decide_eq_true h),e⟩

theorem inner_given (priv:PrivateCode){d:Decoded}{raw:BitVec 256}(hit:decode raw=some d)(hist:List Receipt)(mem:receipt d∈hist)
 (i:Fin 49){v:Vertex}{c:Cell}(found:vertex (openingTerm d i.val)=some v)(named:Names v c):c.allowed hist:=by
 obtain ⟨r,j,act,e⟩:=covers_index i
 obtain ⟨v',eq,n⟩:=cut_name priv hit r j act
 rw [e,found] at eq
 cases Option.some.inj eq;rw [←Names.unique priv n named]
 exact at_signed hist hit mem r j

end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy Disclosure ForestReceipt
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

theorem outside_ok (priv:PrivateCode){hist:List Receipt}{v:Vertex}(out:Outside v):Permitted hist v:=by
 intro c named;cases named with
 | publicWord eq=>exact outside_public out eq hist
 | guardSeed l k=>exact False.elim (priv.2.2 _ _ _ _ _ l k out)

private theorem outer_opening {raw:BitVec 256}{d:Decoded}(hit:decode raw=some d)(i:Fin (52+d.route.toNat))
 (isOuter:49 ≤ i.val){v:Vertex}(named:vertex (openingTerm d i.val)=some v):Outside v:=by
 let k:=i.val-49
 have hk:k<4:=by have:=i.isLt;cases e:d.route <;>simp [e,k] at * <;>omega
 let o:Fin 16:=⟨d.owner,(decoded_fields hit).1⟩
 have bound:((d.owner>>>k)^^^1)<16:=
  (show ∀z:Fin 16,∀n:Fin 4,((z.val>>>n.val)^^^1)<16 by decide +kernel) o ⟨k,hk⟩
 simp only [openingTerm,openingInput,if_neg (show ¬i.val<49 by omega)] at named
 change vertex (term (topInput d.position (3+d.route.toNat-k) ((d.owner>>>k)^^^1)))=some v at named
 unfold topInput at named;split at named
 · obtain rfl:=Option.some.inj named;exact Or.inr (root_tag d.position _ bound)
 · obtain rfl:=Option.some.inj named;exact Or.inr (top_tag d.position (3+d.route.toNat-k) _ true)

theorem permitted (priv:PrivateCode){hist:List Receipt}{v:Vertex}(P:Permit hist v):Permitted hist v:=by
 rcases P with outside|⟨d,raw,i,hit,mem,eq⟩
 · exact outside_ok priv outside
 · by_cases lo:i.val<49
   · exact fun a h=>inner_given priv hit hist mem ⟨i.val,lo⟩ eq h
   · exact outside_ok priv (outer_opening hit i (by omega) eq)

theorem claim_member {a:Arg}{v:Vertex}{n:Nat}{xs:Items} (site:vertex a=some v)(given:a.claim n=some xs):
 ∃z,(v,z)∈xs:=by
 cases a with
 | zero=>contradiction
 | step atSite | tree atSite=>
   cases Option.some.inj site;cases Option.some.inj given;exact ⟨_,List.mem_singleton_self _⟩
 | seed k=>
   cases Option.some.inj site
   by_cases hh:n<Logical.ChainSize
   · simp only [Arg.claim,dif_pos hh,Option.some.injEq] at given
     subst xs;exact ⟨_,List.mem_singleton_self _⟩
   · simp only [Arg.claim,dif_neg hh] at given;contradiction

theorem visible_cut (priv:PrivateCode){t:Table Vertex}{seen:Record Vertex}{hist:List Receipt}{vraw:BitVec 256}
 {d:Decoded}(hit:decode vraw=some d)(r:Fin 12)(j:Fin 5)(act:ChainDisclosure.active r j)(v:Nat)
 (admit:∀k,seen k≠none→ Permitted hist k)(showing:Evident t seen (openingTerm d (cutIndex r j)) v):
 Available hist caps (cut (receipt d) r j) (ChainDisclosure.phase d r j):=by
 obtain ⟨k,V,coord⟩:=cut_name priv hit r j act
 have mem:seen k≠none:=by
   obtain ⟨_,xs,claim,live⟩:=showing
   obtain ⟨z,hz⟩:=claim_member V claim
   obtain ⟨v',h,_⟩:=live (k,z) hz;rw [h];exact Option.some_ne_none _
 exact admit k mem _ coord

end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf PublicPlant Blind PacketWords PublicPlant.ForestRecipe
set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section

private theorem claimed_inputs {args : List Arg} {ws : List Nat} {xs : Items}
    (given : claims args ws = some xs) :
    ∀ a ∈ args, ∀ v, vertex a = some v → ∃ z, (v,z) ∈ xs := by
  induction args generalizing ws xs with
  | nil => simp
  | cons a rest ih =>
    cases ws with
    | nil => simp [claims] at given
    | cons val tail =>
      cases head : a.claim val with
      | none => simp [claims,head] at given
      | some left =>
        cases restEq : claims rest tail with
        | none => simp [claims,head,restEq] at given
        | some right =>
          simp only [claims,head,restEq,Bind.bind,Option.bind,pure,Option.some.injEq] at given
          subst xs
          intro v hv u hu
          rcases List.mem_cons.mp hv with rfl | hv
          · obtain ⟨z,hz⟩ := claim_member hu head
            exact ⟨z,List.mem_append_left _ hz⟩
          · obtain ⟨z,hz⟩ := ih restEq _ hv _ hu
            exact ⟨z,List.mem_append_right _ hz⟩

private theorem read_inputs {A : Type} (atSite : Vertex) (fn : A → Query) (ws : A → List Nat)
    (args : List Arg) (q : Query) (f : Frame Vertex)
    (fd : PublicPlant.read atSite fn ws args q = some f) :
    ∀ a ∈ args, ∀ v, vertex a = some v → ∃ z, (v,z) ∈ f.inputs := by
  cases unpacked : unpack fn q with
  | none => simp [PublicPlant.read,unpacked] at fd
  | some x =>
    cases gotten : claims args (ws x) with
    | none => simp [PublicPlant.read,unpacked,gotten] at fd
    | some xs =>
      simp only [PublicPlant.read,unpacked,gotten,Bind.bind,Option.bind,pure,Option.some.injEq] at fd
      subst f
      exact claimed_inputs gotten

/-- Each named operand behind an accepted public forest frame occurs among its physical input claims. -/
theorem decoded_parents {q : Query} {f : Frame Vertex} (fd : decodePublic q = some f)
    (forest : forestKind ((address q).1.toNat % 256) = true) :
    ∃ n, checkedNode rank (address q) = some n ∧
      ∀ e ∈ [n.x,n.y], ∀ v, vertex (term e) = some v → ∃ z, (v,z) ∈ f.inputs := by
  cases sel : checkedNode rank (address q) with
  | none => simp [decodePublic,forest,forestDecode,sel] at fd
  | some n =>
    have got : forestRead (address q) n q = some f := by
      simpa only [decodePublic,forest,if_true,forestDecode,sel,Option.bind_some] using fd
    have H := read_inputs _ _ _ _ _ _ got
    obtain ⟨_,x,y⟩ := checked rank (address q) n sel
    rw [arg_at _ n.x x, arg_at _ n.y y] at H
    refine ⟨n,rfl,?_⟩
    intro e he v named
    rcases List.mem_cons.mp he with rfl | hy
    · exact H _ (List.mem_cons_self ..) _ named
    · obtain rfl := List.mem_singleton.mp hy
      exact H _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ named

#print axioms decoded_parents
end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end
