import ShrincsGolfCandidate.Caps2833.Security.NarrowSites
import ShrincsGolfCandidate.Caps2833.Security.PhysicalRead
import ShrincsGolfCandidate.Caps2833.Security.ForestChain

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

def Fits (a:Arg) (v:Nat):Prop:=match a with
 | .zero=>v=0
 | .seed _=>v<Logical.ChainSize
 | _=>True

def Evident (t:Table Vertex) (seen:Record Vertex) (a:Arg) (v:Nat):Prop:=
    a.read t=v ∧ ∃xs,a.claim v=some xs ∧ ∀p∈xs,Visible seen p

theorem claim_total (a:Arg) (v:Nat) (fit:Fits a v):∃xs,a.claim v=some xs:=by
  cases a with
  | zero=>exact ⟨[],if_pos fit⟩
  | seed i=>exact ⟨_,dif_pos fit⟩
  | step _=>exact ⟨_,rfl⟩
  | tree _=>exact ⟨_,rfl⟩

theorem injectWire (n:Node):Function.Injective (forestWire n):=by
  intro x y eq
  have p:=ForestGraph.inputs n.top x.1.isLt x.2.isLt y.1.isLt y.2.isLt eq
  exact Prod.ext (Fin.ext p.1) (Fin.ext p.2)

def originHash (E:Finset Query) (t:Table Vertex) (b:Words E):Hash:=schemeHash E (familyAt t) (publicAt t) b
structure OriginsAt (E:Finset Query) (t:Table Vertex) (b:Words E) (s:Cache Vertex):Prop where
  all:structuredQueries⊆E
  traced:Origins t decodePublic Fence.kind (paddedHash (extend E ∅ b)) s

theorem checked_edge {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (a:Address) (n:Node) (selected:checkedNode rank a=some n) (kind:forestKind (a.1.toNat%256)=true)
    (x:Payload n.top) (left:Fits (forestArg a n.x) x.1.val) (right:Fits (forestArg a n.y) x.2.val)
    (memo:s.memo (forestWire n x)=some (originHash E t b (forestWire n x)))
    (hit:let m:=if a.1.toNat%256=20 then true else false
         project m (originHash E t b (forestWire n x))=project m (publicAt t a)) :
    s.seen (.inr a)=some (t (.inr a)) ∧ Evident t s.seen (forestArg a n.x) x.1.val ∧ Evident t s.seen (forestArg a n.y) x.2.val:=by
  let q:=forestWire n x
  have addr:address q=a:=(forest_address ..).trans (checked rank a n selected).1
  obtain ⟨ls,lc⟩:=claim_total _ _ left
  obtain ⟨rs,rc⟩:=claim_total _ _ right
  let f:Frame Vertex:=⟨.inr a,ls++rs⟩
  have unpacked:unpack (forestWire n) q=some x:=unpack_ok (injectWire n) x
  have decoded:decodePublic q=some f:=by
    simp only [decodePublic,addr,kind,if_true,forestDecode,selected,Option.bind_some,forestRead,read,
      unpacked,forestWords,claims,lc,rc,List.append_nil,Bind.bind,Option.bind,pure]
    rfl
  have test:((Fence.kind q).label (t f.site)).Hit (paddedHash (originHash E t b) q):=by
    unfold Fence.kind;rw [addr,if_pos kind];dsimp only at hit
    split
    next e=>rw [if_pos e] at hit;exact hit
    next e=>rw [if_neg e] at hit;exact hit
  obtain ⟨wire,seen,vis⟩:=observed_edge E ctx.all t b Fence.kind s ctx.traced q f decoded memo test
  obtain ⟨fr,df,matchFr⟩:=(decoded_public t q).mpr wire
  have feq:fr=f:=Option.some.inj (df.symm.trans decoded)
  subst fr
  have done (a':Arg) (v:Nat) (vs:Items) (c:a'.claim v=some vs) (sub:vs⊆f.inputs):Evident t s.seen a' v:=
    ⟨(claim_iff t a' v).mp ⟨vs,c,fun p pIn=>matchFr p (sub pIn)⟩,vs,c,fun p hp=>vis p (sub hp)⟩
  exact ⟨seen,done _ _ _ lc (fun _ h=>List.mem_append_left _ h),done _ _ _ rc (fun _ h=>List.mem_append_right _ h)⟩
#print axioms checked_edge
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
