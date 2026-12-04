import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerPublicRef
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerBackward
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame
set_option maxHeartbeats 750000
set_option maxRecDepth 8200
variable {I : Type}
private theorem residual_seen (q : Query) (target : Option Site) (s : State Site) (out : BitVec 256 × State Site)
    (mem : out∈support (readResidual q target s)) : out.2.seen=s.seen := by
  cases target <;> simp only [readResidual,mem_support_bind_iff,mem_support_pure_iff] at mem <;>
    obtain ⟨_,_,rfl⟩:=mem <;> rfl

theorem retained (hi : HighTable Site) (q : Query) (s : State Site)
    (out : BitVec 256 × State Site) (mem : out∈support (request monitorFrame hi q s))
    (d : Site) (was : s.seen d≠none) : out.2.seen d≠none := by
  cases cached:s.cache q with
  | some y =>
    simp only [request,cached,mem_support_pure_iff] at mem
    subst out;exact was
  | none =>
    cases frame:monitorFrame q with
    | none =>
      have record:=residual_seen q none s out (by simpa only [request,cached,frame] using mem)
      rwa [record]
    | some f =>
      cases check:inspect s.seen f.inputs with
      | known =>
        simp only [request,cached,frame,check,mem_support_bind_iff,mem_support_pure_iff] at mem
        obtain ⟨y,_,rfl⟩:=mem
        change Function.update s.seen f.site (some y) d≠none
        by_cases e:d=f.site
        · simp [e]
        · simpa [Function.update_of_ne e] using was
      | different =>
        have record:=residual_seen q (some f.site) s out (by simpa only [request,cached,frame,check] using mem)
        rwa [record]
      | guess d' x =>
        simp only [request,cached,frame,check,mem_support_bind_iff] at mem
        obtain ⟨_,_,mem⟩:=mem
        rwa [residual_seen q (some f.site) s out mem]

theorem request_synchronized (hi : HighTable Site) (q : Query) (s : State Site)
    (hist : I→SampleTape.Fields) (sync : Synchronized hist s.seen)
    (out : BitVec 256 × State Site) (mem : out∈support (request monitorFrame hi q s)) :
    Synchronized hist out.2.seen := by
  classical
  have old : Within (Visible hist) s := by
    intro d hd;by_contra nh;exact hd ((sync d).2 nh)
  have within:=within hi q s hist old out mem
  intro d
  constructor
  · intro gone allowed
    have prev : s.seen d≠none := fun e=>((sync d).1 e) allowed
    exact retained hi q s out mem d prev gone
  · intro na
    by_contra neg
    exact na (within d neg)

end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.request_synchronized
