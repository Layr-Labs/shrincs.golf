import ShrincsGolfCandidate.Caps2833.Security.KeyArmed
import ShrincsGolfCandidate.Caps2833.Logical.Honest
import ShrincsGolfCandidate.Caps2833.Security.ForestFixed
import ShrincsGolfCandidate.Caps2833.Signer.ForestDomain

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.AuditTags
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def Public (q:Query):Prop:=Logical.tag q%4=0 ∨ Logical.tag q=3

def Safe {A:Type} (p:OracleComp HashSpec A):Prop:=OracleComp.construct (fun _=>True) (fun q _ next=>Public q ∧ ∀v,next v) p

theorem bind {A B:Type} {p:OracleComp HashSpec A} {f:A→OracleComp HashSpec B} (pp:Safe p) (ff:∀a,Safe (f a)):Safe (p >>=f):=by
 induction p using OracleComp.inductionOn with
 | pure x=>rw [pure_bind];exact ff x
 | query_bind q tail ih=>rw [bind_assoc];exact ⟨pp.1,fun v=>ih _ (pp.2 v)⟩

theorem reads {A:Type} (h:Hash) (p:OracleComp HashSpec A) (safe:Safe p) (q:Query) (mem:q∈SecretRead.reads h p):
 Public q:=by
 induction p using OracleComp.inductionOn with
 | pure x=>contradiction
 | query_bind r tail ih=>change q∈r::_ at mem;rcases List.mem_cons.mp mem with e|rest
                         · exact e.symm ▸ safe.1
                         · exact ih _ (safe.2 _) rest

theorem excluded (q:Query) (pub:Public q): Salt.queryTag q≠2 ∧ Salt.queryTag q≠45 ∧ Salt.queryTag q≠46:=by
 change Logical.tag q≠2 ∧ Logical.tag q≠45 ∧ Logical.tag q≠46
 rcases pub with h|h <;>omega

theorem chain (l lf tree c j x:Nat):Public (chainQuery l lf tree c j x):=Or.inl (by rw [(ordinary_tags l lf tree c j x 0 []).1])
theorem leaf (l lf tree:Nat) (nodes:List Nat):Public (leafQuery l lf tree nodes):=Or.inl (by rw [(ordinary_tags l lf tree 0 0 0 0 nodes).2.1])
theorem merge (l level j tree x y:Nat):Public (mergeQuery l level j tree x y):=Or.inl (by rw [(ordinary_tags l 0 tree j level x y []).2.2])
theorem digest (l lf tree c:Nat) (child:Dig):Public (digestQuery l lf tree c child):=by
 left;unfold Logical.tag digestQuery; simp only [BitVec.toNat_ofNat];omega

open private frameTag from ShrincsGolfCandidate.Caps2833.Signer.ForestDomain in
theorem node (pos header a b:Nat) (top:Bool) (mul:header%4=0):Public (Forest.nodeQuery pos header a b top):=by
 left;cases top <;>simp [Logical.tag,Forest.nodeQuery,frameTag] <;>omega

open private frameTag from ShrincsGolfCandidate.Caps2833.Signer.ForestDomain in
theorem message (s:Nat) (m:Message):Public (Forest.hmsgQuery s m):=by
 right;unfold Logical.tag Forest.hmsgQuery;rw [frameTag];omega

theorem ask (q:Query) (pub:Public q):Safe (Signer.ask q):=⟨pub,fun _=>trivial⟩

#print axioms reads
#print axioms excluded
end
end ShrincsGolfCandidate.Caps2833.Security.AuditTags
