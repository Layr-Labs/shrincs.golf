import ShrincsGolfCandidate.Caps2833.Forest.PublicCausalEdge
import ShrincsGolfCandidate.Caps2833.Forest.CutRead
import ShrincsGolfCandidate.Caps2833.Forest.PublicGuardArg
import ShrincsGolfCandidate.Caps2833.Forest.PublicCutSeed
import ShrincsGolfCandidate.Caps2833.Signer.ForestEval
import ShrincsGolfCandidate.Caps2833.Forest.Decode

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

abbrev trace {A:Type} (h:Hash) (q:OracleComp HashSpec A) :=ChainDisclosure.log h q
abbrev query (q:Query):OracleComp HashSpec (BitVec 256):=HashSpec.query q
abbrev memoFor {A:Type} (h:Hash) (s:Cache Vertex) (prog:OracleComp HashSpec A):Prop:=∀q∈trace h prog,s.memo q=some (h q)

theorem trace_req {A:Type} (h:Hash) (q:Query) (f:BitVec 256→OracleComp HashSpec A) :
    trace h (query q >>= f)=q::trace h (f (h q)):=rfl

theorem trace_bind {A B:Type} (h:Hash) (p:OracleComp HashSpec A) (f:A→OracleComp HashSpec B) :
    trace h (p >>= f)=trace h p++trace h (f (evalWithAnswerFn h p)):=ChainDisclosure.log_bind h p f

def pairAt {A:Type} (i:Nat) (x y:A):A×A:=if i%2=0 then (x,y) else (y,x)

theorem pairProp {A:Type} (P:Nat→A→Prop) (i:Nat) (x y:A)
    (children:P (2*(i/2)) (pairAt i x y).1 ∧ P (2*(i/2)+1) (pairAt i x y).2):P i x ∧ P (i^^^1) y:=by
  rw [sibling_parity];by_cases even:i%2=0
  · simp only [pairAt,even,if_true] at children ⊢
    simpa only [show 2*(i/2)=i by omega] using children
  · simp only [pairAt,if_neg even] at children ⊢
    exact ⟨(show 2*(i/2)+1=i by omega) ▸ children.2,(show 2*(i/2)=i-1 by omega) ▸ children.1⟩

theorem parent_index (owner j:Nat):owner >>> (j+1)=(owner>>>j)/2:=by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_succ]

#print axioms pairProp
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

abbrev walkQ (p:Position) (tag stride k x:Nat):Query:=nodeQuery (flat p) (tag+k*2^stride) x 0 false
abbrev walkM (p:Position) (tag stride k x n:Nat):OracleComp HashSpec Nat:=chainM query (flat p) tag stride k x n

def EdgeBack (h:Hash) (t:Table Vertex) (cache:Cache Vertex) (p:Position) (tag stride:Nat) (start:Input) (k:Nat):Prop:=
    ∀ x,x<Logical.ChainSize→cache.memo (walkQ p tag stride k x)=some (h (walkQ p tag stride k x)) →
      project false (h (walkQ p tag stride k x))=project false (publicAt t (headerSite (tag+k*2^stride) (flat p))) →
        Evident t cache.seen (term (chainInput p tag stride start k)) x

theorem chain_back (h:Hash) (t:Table Vertex) (cache:Cache Vertex) (p:Position) (tag stride:Nat) (start:Input)
    (k x n:Nat) (small:x<Logical.ChainSize) (back:∀j,k≤j→j<k+n→ EdgeBack h t cache p tag stride start j)
    (seen:memoFor h cache (walkM p tag stride k x n))
    (endSeen:Evident t cache.seen (term (chainInput p tag stride start (k+n))) (chainM (m:=Id) h (flat p) tag stride k x n)) :
    Evident t cache.seen (term (chainInput p tag stride start k)) x:=by
  induction n generalizing k x with
  | zero=>exact endSeen
  | succ n ih=>
    let q:=walkQ p tag stride k x
    let y:=project false (h q)
    have eq:walkM p tag stride k x (n+1)=(do let raw←query q;walkM p tag stride (k+1) (project false raw) n):=rfl
    have memTail:memoFor h cache (walkM p tag stride (k+1) y n):=by intro u hu;apply seen;rw [eq,trace_req];exact List.mem_cons_of_mem _ hu
    have later:k+1+n=k+(n+1):=by omega
    have en:Evident t cache.seen (term (chainInput p tag stride start (k+1+n))) (chainM (m:=Id) h (flat p) tag stride (k+1) y n):=later ▸ endSeen
    have before:=ih (k+1) y (Logical.project_lt 113 _) (fun j low high=>back j (by omega) (by omega)) memTail en
    have output:project false (h q)=project false (publicAt t (headerSite (tag+k*2^stride) (flat p))):=before.1.symm
    apply back k le_rfl (by omega) x small _ output
    apply seen;rw [eq,trace_req];exact List.mem_cons_self

abbrev chainStart (p:Position) (r:Fin 12) (o c i:Nat) := outputFrom p (if c+1=rowDepth r then leafTag r o i else mergeTag r o (c+1) i)

theorem chainNode_x (p:Position) (r:Fin 12) (o c i k:Nat):
    (chainNode p r o c i k).x=chainInput p (chainTag r.val o c i 0) 28 (chainStart p r o c i) k:=by
  cases k with
  | zero=>by_cases leaf:c+1=rowDepth r <;>simp [chainNode,chainInput,chainStart,leaf]
  | succ k=>simp [chainNode,chainInput,chainTag]

theorem chainTerm_fit (p:Position) (r:Fin 12) (o c i k x:Nat):Fits (term (chainInput p (chainTag r o c i 0) 28 (chainStart p r o c i) k)) x:=by
  cases k <;>trivial

#print axioms chain_back
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

theorem forest_inner {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (a:Address) (n:Node) (chosen:candidate a=some n) (live:admissible rank a n) (tag:forestKind (a.1.toNat%256)=true)
    (inner:a.1.toNat%256≠20) (mode:n.top=false) (x y:Nat) (fx:x<Logical.ChainSize) (fy:y<Logical.ChainSize)
    (l:Fits (term n.x) x) (r:Fits (term n.y) y)
    (memo: s.memo (nodeQuery (flat n.p) n.tag x y false)=some (originHash E t b (nodeQuery (flat n.p) n.tag x y false)))
    (eq:project false (originHash E t b (nodeQuery (flat n.p) n.tag x y false))=project false (publicAt t a)):
    Evident t s.seen (term n.x) x ∧ Evident t s.seen (term n.y) y:=by
  rcases n with ⟨header,pos,flag,lhs,rhs⟩
  change flag=false at mode
  subst flag
  have lim:Logical.ChainSize≤2^129:=by decide
  apply node_edge ctx a _ chosen live tag x y (fx.trans_le lim) (fy.trans_le lim) l r memo
  dsimp only
  rw [decide_eq_false inner]
  exact eq

theorem origin_tag (p:Position) (tag kind:Nat) (hk:tag<2^64) (value:tag%256=kind):
    (headerSite tag (flat p)).1.toNat%256=kind:=by
  change (tag%2^64)%256=kind
  rwa [Nat.mod_eq_of_lt hk]

theorem term_zero_fit:Fits (term .zero) 0:=rfl

#print axioms forest_inner
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

theorem chain_live (p:Position) (r:Fin 12) (o c i k:Nat) (ho:o<nOwners (canonical p) r)
    (hc:c<rowDepth r) (hi:i<2^(c+1)) (hk:k<cap p r c):
    let a:=headerSite (chainTag r o c i k) (flat p)
    let n:=chainNode p r o c i k
    (candidate a=some n) ∧ admissible rank a n ∧ forestKind (a.1.toNat%256)=true ∧ a.1.toNat%256≠20:=by
  dsimp only
  have oo:o<256:=ho.trans_le (owner_le_256 p r)
  have cc:c<4:=hc.trans_le (depth_le_four r)
  have ii:i<32:=hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega:c+1≤5))
  have kk:k<32:=by have z:=cap_small p r c (by omega);omega
  have ar:=chain_parts r o c i k r.isLt oo cc ii kk
  have tag:=origin_tag p _ _ ar.1 ar.2.1
  exact ⟨select_chain p r o c i k ho hc hi hk kk,chain_order p r o c i k oo hc hi kk,
    (by rw [tag];decide),(by rw [tag];decide)⟩

theorem chain_raw {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (p:Position) (r:Fin 12) (o c i k x:Nat) (ho:o<nOwners (canonical p) r) (hc:c<rowDepth r) (hi:i<2^(c+1))
    (hk:k<cap p r c) (fit:x<Logical.ChainSize)
    (memo:s.memo (nodeQuery (flat p) (chainTag r o c i k) x 0 false)=some (originHash E t b (nodeQuery (flat p) (chainTag r o c i k) x 0 false)))
    (eq:project false (originHash E t b (nodeQuery (flat p) (chainTag r o c i k) x 0 false))=project false (publicAt t (headerSite (chainTag r o c i k) (flat p)))):
    Evident t s.seen (term (chainNode p r o c i k).x) x:=by
  obtain ⟨sel,live,tag,kind⟩:=chain_live p r o c i k ho hc hi hk
  let n:=chainNode p r o c i k
  have left:Fits (term n.x) x:=by rw [show n.x=_ from chainNode_x p r o c i k];exact chainTerm_fit ..
  exact (forest_inner ctx _ n sel live tag kind rfl x 0 fit (by decide : 0<Logical.ChainSize) left term_zero_fit memo eq).1
#print axioms chain_live
#print axioms chain_raw
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

abbrev hashAt (p:Position) (tag:Nat) (x y:Nat):Query:=nodeQuery (flat p) tag x y false
abbrev projected (t:Table Vertex) (p:Position) (tag:Nat):Nat:=project false (publicAt t (headerSite tag (flat p)))

theorem merge_back {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (p:Position) (r:Fin 12) (o c i x y:Nat) (ho:o<nOwners (canonical p) r) (hc:c<rowDepth r)
    (hi:i<2^c) (sx:x<Logical.ChainSize) (sy:y<Logical.ChainSize)
    (memo:s.memo (hashAt p (mergeTag r o c i) x y)=some (originHash E t b (hashAt p (mergeTag r o c i) x y)))
    (eq:project false (originHash E t b (hashAt p (mergeTag r o c i) x y))=projected t p (mergeTag r o c i)):
    Evident t s.seen (term (outputFrom p (chainTag r o c (2*i) (cap p r c-1)))) x ∧
    Evident t s.seen (term (outputFrom p (chainTag r o c (2*i+1) (cap p r c-1)))) y:=by
  let n:=mergeNode p r o c i
  let a:=headerSite (mergeTag r o c i) (flat p)
  have oo:o<256:=ho.trans_le (owner_le_256 p r)
  have cc:c<4:=hc.trans_le (depth_le_four r)
  have ii:i<16:=hi.trans_le (Nat.pow_le_pow_right (by decide) cc.le)
  have ar:=merge_parts r o c i r.isLt oo cc ii
  have tag:a.1.toNat%256=16:=origin_tag p _ _ ar.1 ar.2.1
  exact forest_inner ctx a n (select_merge p r o c i ho hc hi) (merge_order p r o c i oo cc hi)
    (by rw [tag];decide) (by rw [tag];decide) rfl x y sx sy trivial trivial memo eq

theorem leaf_back {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (p:Position) (r:Fin 12) (o i x y:Nat) (ho:o<nOwners (canonical p) r) (hi:i<2^rowDepth r)
    (sx:x<Logical.ChainSize) (sy:y<Logical.ChainSize) (no:guarded r=false→x=0) (last:r.val=11→y=0)
    (memo:s.memo (hashAt p (leafTag r o i) x y)=some (originHash E t b (hashAt p (leafTag r o i) x y)))
    (eq:project false (originHash E t b (hashAt p (leafTag r o i) x y))=projected t p (leafTag r o i)):
    Evident t s.seen (term (leafNode p r o i).x) x ∧ Evident t s.seen (term (leafNode p r o i).y) y:=by
  let n:=leafNode p r o i
  let a:=headerSite (leafTag r o i) (flat p)
  have oo:o<256:=ho.trans_le (owner_le_256 p r)
  have ii:i<16:=hi.trans_le (Nat.pow_le_pow_right (by decide) (depth_le_four r))
  have ar:=leaf_parts r o i r.isLt oo ii
  have tag:a.1.toNat%256=8:=origin_tag p _ _ ar.1 ar.2.1
  have left:Fits (term n.x) x:=by
    cases e:guarded r <;>simp only [n,leafNode,e,if_true,if_false,Bool.false_eq_true] <;>first | exact no e | trivial
  have right:Fits (term n.y) y:=by
    by_cases e:r.val=11 <;>simp only [n,leafNode,e,if_true,if_false] <;>first | exact last e | trivial
  exact forest_inner ctx a n (select_leaf p r o i ho hi) (leaf_order p r o i oo ii)
    (by rw [tag];decide) (by rw [tag];decide) rfl x y sx sy left right memo eq
#print axioms merge_back
#print axioms leaf_back
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

abbrev guardStart (p:Position) (r:Fin 12) (o i:Nat):Input:=.guard p r (o*2^rowDepth r+i)
theorem guardNode_x (p:Position) (r:Fin 12) (o i k:Nat):
    (guardNode p r o i k).x=chainInput p (guardTag r o i 0) 24 (guardStart p r o i) k:=by
  cases k with
  | zero=>rfl
  | succ k=>simp [guardNode,chainInput,guardTag]

theorem guardTerm_fit (p:Position) (r:Fin 12) (o i k x:Nat) (on:guarded r=true)
    (ho:o<nOwners (canonical p) r) (hi:i<2^rowDepth r) (small:x<Logical.ChainSize):
    Fits (term (guardNode p r o i k).x) x:=by
  rw [guardNode_x]
  cases k with
  | zero=>
    change Fits (term (.guard p r (o*2^rowDepth r+i))) x
    obtain ⟨a,yes⟩:=guard_arg p r o i on ho hi
    rw [yes];exact small
  | succ k=>trivial

theorem guard_back {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (p:Position) (r:Fin 12) (o i k:Nat) (ho:o<nOwners (canonical p) r) (on:guarded r=true) (hi:i<2^rowDepth r)
    (hk:k<cap p r (rowDepth r)):EdgeBack (originHash E t b) t s p (guardTag r o i 0) 24 (guardStart p r o i) k:=by
  intro x fit memo eq
  let n:=guardNode p r o i k
  let a:=headerSite (guardTag r o i k) (flat p)
  have oo:o<256:=ho.trans_le (owner_le_256 p r)
  have ii:i<16:=hi.trans_le (Nat.pow_le_pow_right (by decide) (depth_le_four r))
  have kk:k<16:=hk.trans_le (cap_small p r (rowDepth r) (depth_le_four r))
  have ar:=guard_parts r o i k r.isLt oo ii kk
  have tag:a.1.toNat%256=4:=origin_tag p _ _ ar.1 ar.2.1
  have add:guardTag r o i 0+k*2^24=guardTag r o i k:=by simp [guardTag]
  unfold walkQ at memo eq
  rw [add] at memo eq
  have step:=forest_inner ctx a n (select_guard p r o i k ho on hi hk kk) (guard_order p r o i k oo ii kk)
    (by rw [tag];decide) (by rw [tag];decide) rfl x 0 fit (by decide : 0<Logical.ChainSize)
    (guardTerm_fit p r o i k x on ho hi fit) term_zero_fit memo eq
  have hx:=step.1
  change Evident t s.seen (term (guardNode p r o i k).x) x at hx
  rwa [guardNode_x] at hx
#print axioms guard_back
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

abbrev outAsk (d:Decoded) (l i:Nat) (v w:Nat) (mode:Bool):Query:=
  nodeQuery (flat d.position) (outerTag l (i/2)) (pairAt i v w).1 (pairAt i v w).2 mode

theorem both_outer {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (d:Decoded) (l i:Nat) (level:l<3+(canonical d.position).route.toNat) (bound:i<2^(l+1)) (v w:Nat)
    (fv:v<outerWidth d.position l) (fw:w<outerWidth d.position l) (m:Bool) (mode:m=decide (¬l+1=3+(canonical d.position).route.toNat))
    (memo:s.memo (outAsk d l i v w m)=some (originHash E t b (outAsk d l i v w m)))
    (eq:project true (originHash E t b (outAsk d l i v w m))=project true (publicAt t (headerSite (outerTag l (i/2)) (flat d.position)))):
    Evident t s.seen (term (topInput d.position (l+1) i)) v ∧ Evident t s.seen (term (topInput d.position (l+1) (i^^^1))) w:=by
  apply pairProp (fun idx z=>Evident t s.seen (term (topInput d.position (l+1) idx)) z) i v w
  subst m
  have hi:i/2<2^l:=by rw [Nat.pow_succ] at bound;omega
  have hxy:(pairAt i v w).1<outerWidth d.position l ∧ (pairAt i v w).2<outerWidth d.position l:=by unfold pairAt;split <;>simp_all
  exact outer_edge ctx d.position l (i/2) level hi _ _ hxy.1 hxy.2 memo eq

def currentWidth (j:Nat):Nat:=if j=0 then 2^129 else 2^128

def outerHit (t:Table Vertex) (d:Decoded) (x:BitVec 256):Prop:=x=publicAt t (headerSite (outerTag 0 0) (flat d.position))

abbrev outerM (d:Decoded) (op:Nat→Nat) (j limit cur n:Nat):OracleComp HashSpec (BitVec 256):=finishM query d op j limit cur n

theorem outer_path {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (d:Decoded) (H:Nat) (height:H=3+(canonical d.position).route.toNat) (op:Nat→Nat) (j n:Nat) (span:j+(n+1)=H)
    (inside:d.owner>>>j<2^(n+1)) (cur:Nat) (small:cur<currentWidth j)
    (fit:∀k,j≤k→k<H→ op (49+k)<currentWidth k) (memo:memoFor (originHash E t b) s (outerM d op j H cur (n+1)))
    (auth:outerHit t d (finishM (m:=Id) (originHash E t b) d op j H cur (n+1))) :
    Evident t s.seen (term (topInput d.position (n+1) (d.owner>>>j))) cur ∧
      ∀k,j≤k→k<H→Evident t s.seen (term (topInput d.position (H-k) ((d.owner>>>k)^^^1))) (op (49+k)):=by
  let h:=originHash E t b
  induction n generalizing j cur with
  | zero=>
    have level:H-1-j=0:=by omega
    have room:j<H:=by omega
    let i:=d.owner>>>j
    have idx:i/2=0:=by change i<2 at inside;exact Nat.div_eq_of_lt inside
    have mode:decide (0<j)=decide (¬0+1=3+(canonical d.position).route.toNat):=by rw [←height];apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega
    have widths:currentWidth j=outerWidth d.position 0:=by unfold currentWidth outerWidth;rw [←height];split <;> split <;>omega
    let q:=outAsk d 0 i cur (op (49+j)) (decide (0<j))
    have head:q∈trace h (outerM d op j H cur 1):=by unfold outerM;rw [finishM,level];exact List.mem_cons_self
    have v:h q=publicAt t (headerSite (outerTag 0 0) (flat d.position)):=by unfold outerHit at auth;rw [finishM,level] at auth;exact auth
    have good:=both_outer ctx d 0 i (by omega) inside cur _ (widths ▸ small) (widths ▸ fit j le_rfl room) _ mode (memo q head) (by change project true (h q)=_;rw [v,idx])
    refine ⟨good.1,?_⟩
    intro k lower upper
    have eq:k=j:=by omega
    subst k
    simpa only [show H-j=1 by omega] using good.2
  | succ n ih=>
    let i:=d.owner>>>j
    let q:=outAsk d (n+1) i cur (op (49+j)) (decide (0<j))
    have level:H-1-j=n+1:=by omega
    have mode:decide (0<j)=decide (¬n+1+1=3+(canonical d.position).route.toNat):=by rw [←height];apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega
    have widths:currentWidth j=outerWidth d.position (n+1):=by unfold currentWidth outerWidth;rw [←height];split <;>split <;>omega
    have eq:outerM d op j H cur (n+1+1)=(do let a←query q;outerM d op (j+1) H (project true a) (n+1)):=by unfold outerM;rw [finishM,level];simp only [Nat.succ_ne_zero,if_false];try rfl
    have mem:memoFor h s (outerM d op (j+1) H (project true (h q)) (n+1)):=by
      intro p hp;apply memo;rw [eq,trace_req];exact List.mem_cons_of_mem _ hp
    have out:outerHit t d (finishM (m:=Id) h d op (j+1) H (project true (h q)) (n+1)):=by
      rw [finishM,level] at auth;simp only [Nat.succ_ne_zero,if_false] at auth;exact auth
    have hidx:d.owner>>>(j+1)<2^(n+1):=by rw [parent_index];rw [Nat.pow_succ] at inside;omega
    have low:project true (h q)<currentWidth (j+1):=(Logical.project_lt 112 _).trans_le (by simp [currentWidth])
    obtain ⟨child,tail⟩:=ih (j+1) (by omega) hidx _ low (fun k a b=>fit k (by omega) b) mem out
    have wanted:n+1≠3+(canonical d.position).route.toNat:=by omega
    have real:project true (h q)=project true (publicAt t (headerSite (outerTag (n+1) (i/2)) (flat d.position))):=by
      have z:=child.1
      rw [parent_index] at z
      simp only [topInput,if_neg wanted,term,outputFrom,if_true,Arg.read] at z
      exact z.symm
    have memq:q∈trace h (outerM d op j H cur (n+1+1)):=by rw [eq,trace_req];exact List.mem_cons_self
    have good:=both_outer ctx d (n+1) i (by omega) inside cur _ (widths ▸ small) (widths ▸ fit j le_rfl (by omega)) _ mode (memo q memq) real
    refine ⟨good.1,?_⟩;intro k lower upper;by_cases same:k=j
    · subst k;simpa only [show H-j=n+1+1 by omega] using good.2
    · exact tail k (by omega) upper
#print axioms outer_path
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
noncomputable section

def RowBack : Prop:=∀{E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex}, OriginsAt E t b s →
    ∀(d:Decoded) (raw:BitVec 256), decode raw=some d → ∀(r:Fin 12) (op:Nat→Nat) (cur:Nat),
      (∀i,i<49→ op i<Logical.ChainSize) → cur<Logical.ChainSize → (r.val=11→cur=0) →
      memoFor (originHash E t b) s (rowM query d op cur r) →
      evalWithAnswerFn (originHash E t b) (rowM query d op cur r)=
        project false (publicAt t (headerSite (mergeTag r (ownerAt d r) 0 0) (flat d.position))) →
      Evident t s.seen (term (leafNode d.position r (ownerAt d r) (d.leaves r)).y) cur ∧
        ∀ c:Fin 5, ChainDisclosure.active r c →
          Evident t s.seen (openingTerm d (cutIndex r c)) (op (cutIndex r c))
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

theorem internal_back {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (p:Position) (r:Fin 12) (o c i k:Nat) (ho:o<nOwners (canonical p) r) (hc:c<rowDepth r) (hi:i<2^(c+1)) (hk:k<cap p r c):
    EdgeBack (originHash E t b) t s p (chainTag r o c i 0) 28 (chainStart p r o c i) k:=by
  intro x fit memo eq
  have add:chainTag r o c i 0+k*2^28=chainTag r o c i k:=by simp [chainTag]
  unfold walkQ at memo eq
  rw [add] at memo eq
  have hx:=chain_raw ctx p r o c i k x ho hc hi hk fit memo eq
  rwa [chainNode_x] at hx
#print axioms internal_back
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

/-- The first n rows in verifier execution order, beginning at row eleven. -/
def verifierRows (d:Decoded)(op:Nat→Nat)(n:Nat):OracleComp HashSpec Nat:=
  (stageRows n).foldlM (rowM query d op) 0

theorem verifierRows_step (d:Decoded)(op:Nat→Nat)(n:Nat):
    verifierRows d op (n+1)=verifierRows d op n >>= fun cur=>rowM query d op cur (stageRow n):=by
  simp only [verifierRows,stageRows_step,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure]

theorem verifierRows_value (h:Hash)(d:Decoded)(op:Nat→Nat)(n:Nat):
    evalWithAnswerFn h (verifierRows d op n)=stageWalk h d op n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [verifierRows_step,evalWithAnswerFn_bind,ih,stageWalk_step];exact Evaluation.eval_row ..

private theorem row_value_fit (h:Hash)(d:Decoded)(op:Nat→Nat)(cur:Nat)(r:Fin 12):
    Id.run (rowM (m:=Id) h d op cur r)<Logical.ChainSize:=by
  cases g:guarded r <;>simp only [rowM,g,Bool.false_eq_true,if_false,if_true]
  all_goals
    apply fold_id_invariant (fun v=>v<Logical.ChainSize)
    · exact Logical.project_lt 113 _
    · intro v j _;exact Logical.project_lt 113 _

theorem stage_value_fit (h:Hash)(d:Decoded)(op:Nat→Nat)(n:Nat):Id.run (stageWalk h d op n)<Logical.ChainSize:=by
  cases n with
  | zero=>exact (by decide : 0<Logical.ChainSize)
  | succ n=>rw [stageWalk_step];apply row_value_fit

def rowRoot (t:Table Vertex)(d:Decoded)(r:Fin 12):Nat:=
  project false (publicAt t (headerSite (mergeTag r (ownerAt d r) 0 0) (flat d.position)))

private theorem previous_root (t:Table Vertex)(d:Decoded)(n:Nat)(upper:n+2≤12):
    (term (leafNode d.position (stageRow (n+1)) (ownerAt d (stageRow (n+1))) (d.leaves (stageRow (n+1)))).y).read t=
    rowRoot t d (stageRow n):=by
  let r:=stageRow (n+1)
  have succRow:(stageRow n).val=r.val+1:=by change 11-n=11-(n+1)+1;omega
  have n11:r.val≠11:=by change 11-(n+1)≠11;omega
  have modr:(⟨r.val%12,Nat.mod_lt _ (by decide)⟩:Fin 12)=r:=Fin.ext (Nat.mod_eq_of_lt r.isLt)
  change (term (if r.val=11 then .zero else outputFrom d.position (mergeTag (r.val+1) (ownerAt d r%16*16+d.leaves r) 0 0))).read t=_
  rw [if_neg n11]
  simp only [rowRoot,succRow,ownerAt,modr,Nat.mul_comm 16,term,outputFrom,Bool.false_eq_true,if_false,Arg.read];rfl

theorem verifierRows_back (one:RowBack){E:Finset Query}{t:Table Vertex}{b:Words E}{s:Cache Vertex}
    (ctx:OriginsAt E t b s)(d:Decoded)(raw:BitVec 256)(hit:decode raw=some d)(op:Nat→Nat)
    (small:∀ i : Nat, i < 49 → op i < Logical.ChainSize)(n:Nat)(bound:n+1≤12)
    (seen:memoFor (originHash E t b) s (verifierRows d op (n+1)))
    (auth:stageWalk (originHash E t b) d op (n+1)=rowRoot t d (stageRow n)):
    ∀k,k≤n→∀c:Fin 5,ChainDisclosure.active (stageRow k) c→
    Evident t s.seen (openingTerm d (cutIndex (stageRow k) c)) (op (cutIndex (stageRow k) c)):=by
  let h:=originHash E t b
  induction n with
  | zero|succ n ih=>
    rw [verifierRows_step] at seen
    have pieces (xs : OracleComp HashSpec Nat)(f:Nat→OracleComp HashSpec Nat)(logs:memoFor h s (xs>>=f)):
      memoFor h s xs ∧ memoFor h s (f (evalWithAnswerFn h xs)):=by
      constructor
      · intro q hq;apply logs;rw [trace_bind];exact List.mem_append_left _ hq
      · intro q hq;apply logs;rw [trace_bind];exact List.mem_append_right _ hq
    have parts:=pieces _ _ seen
    rw [verifierRows_value] at parts
    rw [stageWalk_step] at auth
    have last:∀j:Nat,(stageRow j).val=11→stageWalk h d op j=0:=by
      intro j eq;have:j=0:=by change 11-j=11 at eq;omega
      subst j;rfl
    have row:=one ctx d raw hit _ op _ small (stage_value_fit h d op _) (last _) parts.2
      ((Evaluation.eval_row h d op _ _).trans auth)
    intro k hk c active
    first
    | have eq:k=0:=by omega
      subst k;exact row.2 c active
    | by_cases eq:k=n+1
      · subst k;exact row.2 c active
      · have lower:=row.1.1.symm
        rw [previous_root t d n bound] at lower
        exact ih (by omega) parts.1 lower k (by omega) c active

#print axioms verifierRows_back
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833 F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem wire_widths (r:Bool)(m:Wire.Material)(valid:Wire.Valid r m)(i:Fin (52+r.toNat)):
    Logical.forestNodes r m i < (if i.val<50 then Logical.ChainSize else Logical.MerkleSize):=by
  have bound:Logical.fi i.val<172:=by
    have := i.isLt
    have w:r.toNat≤1:=by cases r <;>decide
    unfold Logical.fi;split <;>omega
  have size:=valid.1 ⟨Logical.fi i.val,bound⟩
  simp only [Logical.forestNodes,Wire.atN,dif_pos bound]
  by_cases h:i.val<50
  · simpa only [Logical.fi,if_pos h,Wire.nodeFactor,if_pos (show i.val<136 by omega),show Wire.radix*(2*Wire.nodeBase)=Logical.ChainSize by decide] using size
  · have j:¬136+(i.val-50)<136:=by omega
    simpa only [Logical.fi,if_neg h,Wire.nodeFactor,if_neg j,show Wire.radix*(1*Wire.nodeBase)=Logical.MerkleSize by decide] using size

theorem verified_details (h:Hash)(raw:Wire.Raw)(msg:Message)(v:Verified)
    (accepted:verifyForest h raw msg=some v):
    decode (h (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg))=some v.decoded ∧
    Wire.decode v.decoded.route raw=some v.material ∧
    verify h v.decoded (Logical.forestNodes v.decoded.route v.material)=v.claim:=by
  have eq {A B:Type} (x:A)(f:A→Option B):(some x >>=f)=f x:=rfl
  simp only [verifyForest,Wire.saltOf,eq] at accepted
  cases hd:decode (h (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg)) with
  | none=>rw [hd] at accepted;contradiction
  | some d=>
    rw [hd,eq] at accepted
    cases hm:Wire.decode d.route raw with
    | none=>rw [hm] at accepted;contradiction
    | some m=>
      rw [hm,eq] at accepted
      change some _=some v at accepted
      cases accepted
      exact ⟨rfl,hm,rfl⟩

theorem verify_read_subset (h:Hash)(raw:Wire.Raw)(msg:Message)(d:Decoded)(m:Wire.Material)
    (decoded:decode (h (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg))=some d)
    (parsed:Wire.decode d.route raw=some m):
    trace h (verifyM d (Logical.forestNodes d.route m)) ⊆ trace h (verifyForestM raw msg):=by
  intro u hu
  unfold verifyForestM
  rw [trace_bind]
  apply List.mem_append_right
  have ans:evalWithAnswerFn h (HashSpec.query (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg))=
      h (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg):=rfl
  simp only [ans,decoded,parsed,trace_bind]
  exact List.mem_append_left _ hu

#print axioms verified_details
#print axioms verify_read_subset
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833 F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem covers (i:Fin 49):∃r:Fin 12,∃c:Fin 5,ChainDisclosure.active r c ∧ cutIndex r c=i.val:=by
  have all:∀i:Fin 49,∃r:Fin 12,∃c:Fin 5,ChainDisclosure.active r c ∧ cutIndex r c=i.val:=by
    unfold ChainDisclosure.active;decide +kernel
  exact all i

private theorem parts (d:Decoded)(op:Fin (52+d.route.toNat)→Nat):
    verifyM d op=(verifierRows d (openAt op) 12 >>= fun x=>outerM d (openAt op) 0 (3+d.route.toNat) x (3+d.route.toNat)):=by
  simp only [verifyM,verifyWith,verifierRows,stageRows_full]

theorem verify_slots (one:RowBack){E:Finset Query}{t:Table Vertex}{b:Words E}{s:Cache Vertex}
    (ctx:OriginsAt E t b s)(d:Decoded)(raw:BitVec 256)(hit:decode raw=some d)(op:Fin (52+d.route.toNat)→Nat)
    (small:∀i:Nat, i < 49 → openAt op i < Logical.ChainSize)
    (fit:∀k:Nat, k < 3+d.route.toNat → openAt op (49+k) < currentWidth k)
    (seen:memoFor (originHash E t b) s (verifyM d op))(auth:outerHit t d (verify (originHash E t b) d op)):
    ∀i:Fin (52+d.route.toNat), Evident t s.seen (openingTerm d i.val) (op i):=by
  let h:=originHash E t b
  let o:=openAt op
  let H:=3+d.route.toNat
  let root:=stageWalk h d o 12
  have rt:d.route=(canonical d.position).route:=decoded_route raw d hit
  have height:H=3+(canonical d.position).route.toNat:=by unfold H;rw [rt]
  have range:= (decoded_limits _ _ hit).1
  have ms:memoFor h s (verifierRows d o 12) ∧ memoFor h s (outerM d o 0 H root H):=by
    constructor
    · intro q hq;apply seen;rw [parts,trace_bind];exact List.mem_append_left _ hq
    · intro q hq;apply seen;rw [parts,trace_bind,verifierRows_value];exact List.mem_append_right _ hq
  have adj:H-1+1=H:=by dsimp [H];omega
  have result:verify h d op=finishM (m:=Id) h d o 0 H root H:=by
    unfold verify verifyWith root stageWalk;rw [stageRows_full];rfl
  have outer:=outer_path ctx d H height o 0 (H-1) (by omega) (by simpa only [adj, Nat.shiftRight_zero] using range) root
    ((stage_value_fit h d o 12).trans_le (by decide : Logical.ChainSize≤currentWidth 0)) (fun k _ hk=>fit k hk)
    (adj ▸ ms.2) (by rw [adj,←result];exact auth)
  have last : stageWalk h d o 12=rowRoot t d (stageRow 11):=by
    have eq:=outer.1.1.symm
    rw [adj] at eq
    simp only [topInput,if_pos height,Nat.shiftRight_zero] at eq
    change root=project false (publicAt t (headerSite (mergeTag 0 d.owner 0 0) (flat d.position))) at eq ⊢
    exact eq
  have cuts:=verifierRows_back one ctx d raw hit o small 11 (by decide) ms.1 last
  intro i
  have atI:o i.val=op i:=by simp [o,openAt,i.isLt]
  rw [←atI]
  by_cases inner:i.val<49
  · obtain ⟨r,c,live,idx⟩:=covers ⟨i.val,inner⟩
    have row:stageRow (11-r.val)=r:=Fin.ext (by change 11-(11-r.val)=r.val;have:=r.isLt;omega)
    have take:=cuts (11-r.val) (by omega)
    rw [row] at take
    simpa only [idx] using take c live
  · let k:=i.val-49
    have hi:=i.isLt
    have hk:k<H:=by dsimp [k,H];omega
    have atK:49+k=i.val:=by dsimp [k];omega
    have tmp:=outer.2 k (Nat.zero_le _) hk
    simpa only [openingTerm,openingInput,if_neg inner,H,k,atK] using tmp

#print axioms verify_slots
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833 F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem wire_inner_fit (r:Bool)(m:Wire.Material)(valid:Wire.Valid r m):
    ∀i:Nat, i<49 → openAt (Logical.forestNodes r m) i<Logical.ChainSize:=by
  intro i hi
  have lim:i<52+r.toNat:=by omega
  simpa only [openAt,dif_pos lim,if_pos (show i<50 by omega)] using wire_widths r m valid ⟨i,lim⟩

private theorem outer_limit (k:Nat):
    (if 49+k<50 then Logical.ChainSize else Logical.MerkleSize) ≤ currentWidth k:=by
  by_cases zero:k=0
  · subst k;exact (by decide : Logical.ChainSize≤2^129)
  · rw [if_neg (show ¬49+k<50 by omega),currentWidth,if_neg zero]
    exact (by decide : Logical.MerkleSize≤2^128)

theorem wire_outer_fit (r:Bool)(m:Wire.Material)(valid:Wire.Valid r m):
    ∀k:Nat, k<3+r.toNat → openAt (Logical.forestNodes r m) (49+k)<currentWidth k:=by
  intro k hk
  have lim:49+k<52+r.toNat:=by omega
  rw [openAt,dif_pos lim]
  exact (wire_widths r m valid ⟨49+k,lim⟩).trans_le (outer_limit k)

theorem verify_material_slots (one:RowBack){E:Finset Query}{t:Table Vertex}{b:Words E}{s:Cache Vertex}
    (ctx:OriginsAt E t b s)(d:Decoded)(m:Wire.Material)(x:BitVec 256)(hd:decode x=some d)(valid:Wire.Valid d.route m)
    (memo:memoFor (originHash E t b) s (verifyM d (Logical.forestNodes d.route m)))
    (auth:outerHit t d (verify (originHash E t b) d (Logical.forestNodes d.route m))):
    ∀i:Fin (52+d.route.toNat), Evident t s.seen (openingTerm d i.val) (Logical.forestNodes d.route m i):=by
  exact verify_slots one ctx d x hd (Logical.forestNodes d.route m) (wire_inner_fit d.route m valid) (wire_outer_fit d.route m valid) memo auth

#print axioms verify_material_slots
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833 F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem public_verified (one:RowBack){E:Finset Query}{t:Table Vertex}{b:Words E}{s:Cache Vertex}
    (ctx:OriginsAt E t b s)(raw:Wire.Raw)(msg:Message)(v:Verified)
    (accepted:verifyForest (originHash E t b) raw msg=some v)
    (memo:memoFor (originHash E t b) s (verifyForestM raw msg))(auth:outerHit t v.decoded v.claim):
    ∀i:Fin (52+v.decoded.route.toNat), Evident t s.seen (openingTerm v.decoded i.val) (Logical.forestNodes v.decoded.route v.material i):=by
  let h:=originHash E t b
  let d:=v.decoded
  let m:=v.material
  let q:=hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg
  obtain ⟨hd,hm,claim⟩:=verified_details h raw msg v accepted
  have acceptedRoot:outerHit t d (verify h d (Logical.forestNodes d.route m)):=by
    change outerHit t v.decoded (verify h v.decoded (Logical.forestNodes v.decoded.route v.material))
    rw [claim];exact auth
  have queries:=verify_read_subset h raw msg d m hd hm
  exact verify_material_slots one ctx d m (h q) hd (Wire.valid_decode hm) (fun u hu=>memo u (queries hu)) acceptedRoot

#print axioms public_verified
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

theorem mem_bind {A B:Type} (h:Hash) (cache:Cache Vertex) (prog:OracleComp HashSpec A) (f:A→OracleComp HashSpec B)
    (all:memoFor h cache (prog >>= f)):
    memoFor h cache prog ∧ memoFor h cache (f (evalWithAnswerFn h prog)):=by
  constructor
  · intro q hq;apply all;rw [trace_bind];exact List.mem_append_left _ hq
  · intro q hq;apply all;rw [trace_bind];exact List.mem_append_right _ hq

theorem mem_query {A:Type} (h:Hash) (cache:Cache Vertex) (q:Query) (f:BitVec 256→OracleComp HashSpec A)
    (all:memoFor h cache (query q >>= f)): cache.memo q=some (h q) ∧ memoFor h cache (f (h q)):=by
  constructor
  · apply all;rw [trace_req];exact List.mem_cons_self
  · intro w hw;apply all;rw [trace_req];exact List.mem_cons_of_mem _ hw

theorem walk_eval (h:Hash) (p:Position) (tag st k x n:Nat):
    evalWithAnswerFn h (walkM p tag st k x n)=chainM (m:=Id) h (flat p) tag st k x n:=Forest.Evaluation.eval_chain .. 

theorem walk_small (h:Hash) (p:Position) (tag st k x n:Nat) (fit:x<Logical.ChainSize):
    evalWithAnswerFn h (walkM p tag st k x n)<Logical.ChainSize:=by
  rw [walk_eval]
  induction n generalizing k x with
  | zero=>exact fit
  | succ n ih=>apply ih;exact Logical.project_lt 113 _

theorem chain_ending (p:Position) (tag stride:Nat) (start:Input) (k:Nat) (nonzero:0<k):
    chainInput p tag stride start k=outputFrom p (tag+(k-1)*2^stride):=by cases k with
  | zero=>omega
  | succ k=>rfl

theorem guard_delay (p:Position) (r:Fin 12) (o i k:Nat): guardTag r o i 0+k*2^24=guardTag r o i k:=by simp [guardTag]
theorem chain_delay (p:Position) (r:Fin 12) (o c i k:Nat): chainTag r o c i 0+k*2^28=chainTag r o c i k:=by simp [chainTag]

#print axioms walk_small
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

theorem level_start (p:Position) (r:Fin 12) (o j i:Nat) (hj:j<rowDepth r):
    chainStart p r o (rowDepth r-(j+1)) i=treeInput p r o j i:=by
  unfold chainStart treeInput
  by_cases z:j=0
  · subst j;simp [show rowDepth r-(0+1)+1=rowDepth r by omega]
  · have ne:rowDepth r-(j+1)+1≠rowDepth r:=by omega
    rw [if_neg ne,if_neg z,show rowDepth r-(j+1)+1=rowDepth r-j by omega]

theorem level_pos (p:Position) (r:Fin 12) (c:Nat) (hc:c<rowDepth r):0<cap p r c:=by
  have shape:∀rt:Bool,∀r:Fin 12,∀c:Fin 4,c.val<rowDepth r→0<((rowCaps rt r)[c.val]?).getD 0:=by decide +kernel
  exact shape _ r ⟨c,hc.trans_le (depth_le_four r)⟩ hc

theorem digit_bound {raw:BitVec 256} {d:Decoded} (hit:decode raw=some d) (r:Fin 12) (c:Nat)
    (hc:c<rowDepth r+(guarded r).toNat):d.digits r c≤cap d.position r c:=by
  have shape:∀rt:Bool,∀r:Fin 12,(rowCaps rt r).length=rowDepth r+(guarded r).toNat:=by decide +kernel
  have h:=(decoded_digits raw d hit r).1 c (by rwa [shape])
  have rt:d.route=(canonical d.position).route:=decoded_route raw d hit
  simpa only [cap,rt] using h

theorem row_fits {raw:BitVec 256} {d:Decoded} (hit:decode raw=some d) (r:Fin 12):
   ownerAt d r<nOwners (canonical d.position) r:=by
  have limits:=decoded_limits _ _ hit
  have a:=owner_path d limits.1 limits.2.1 r
  have rt:d.route=(canonical d.position).route:=decoded_route raw d hit
  simpa only [nOwners,rt] using a

theorem idx_fits (r:Fin 12) (leaf j:Nat) (lt:leaf<2^rowDepth r) (lev:j<rowDepth r):
    leaf>>>j<2^(rowDepth r-j):=by
  have eq:rowDepth r=(rowDepth r-j)+j:=by omega
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity)]
  simpa only [←Nat.pow_add,←eq] using lt

theorem level_slot (r:Fin 12) (c:Nat) (hc:c<rowDepth r):offset r+(guarded r).toNat+c<49:=by
  have shape:∀r:Fin 12,∀c:Fin 4,c.val<rowDepth r→ offset r+(guarded r).toNat+c.val<49:=by decide +kernel
  exact shape r ⟨c,hc.trans_le (depth_le_four r)⟩ hc
#print axioms digit_bound
#print axioms idx_fits
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end
