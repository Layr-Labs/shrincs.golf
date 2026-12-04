import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperInvoice

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000

private theorem residual_seen (q : Query) (target : Option Site) (s : State Site) (out : BitVec 256 × State Site)
    (mem : out∈support (readResidual q target s)) : out.2.seen=s.seen := by
  cases target <;> simp only [readResidual,mem_support_bind_iff,mem_support_pure_iff] at mem <;>
    obtain ⟨_,_,rfl⟩:=mem <;> rfl

theorem retained (hi : HighTable Site) (q : Query) (s : State Site)
    (out : BitVec 256 × State Site) (mem : out∈support (request registered hi q s))
    (d : Site) (was : s.seen d≠none) : out.2.seen d≠none := by
  cases cached:s.cache q with
  | some y =>
    simp only [request,cached,mem_support_pure_iff] at mem
    subst out;exact was
  | none =>
    cases frame:registered q with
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
    (hist : List Issued) (sync : Synchronized s.seen hist)
    (out : BitVec 256 × State Site) (mem : out∈support (request registered hi q s)) :
    Synchronized out.2.seen hist := by
  classical
  have old : Within (Visible hist) s := by
    intro d hd;by_contra nh;exact hd ((sync d).2 nh)
  have within:=request_within_closure hi q s hist old out mem
  intro d
  constructor
  · intro gone allowed
    have prev : s.seen d≠none := fun e=>((sync d).1 e) allowed
    exact retained hi q s out mem d prev gone
  · intro na
    by_contra neg
    exact na (within d neg)

noncomputable def snapshot (g : V3.BlindCore.Table Site) (hist : List Issued) : V3.BlindCore.Record Site := by
  classical
  exact fun d=>if Visible hist d then some (g d) else none

theorem snapshot_synchronized (g : V3.BlindCore.Table Site) (hist : List Issued) :
    Synchronized (snapshot g hist) hist := by
  classical
  intro d
  by_cases e : Visible hist d <;> simp [snapshot,e]

private theorem scope_grows (hist : List Issued) (r : Issued) (s : Site) :
    Visible hist s → Visible (r::hist) s := by
  cases s with
  | seed | link =>
    rintro ⟨j,k,x,mem,rest⟩
    exact ⟨j,k,x,List.mem_cons_of_mem _ mem,rest⟩
  | leaf | branch =>
    rintro (top|⟨x,mem,rest⟩)
    · exact Or.inl top
    · exact Or.inr ⟨x,List.mem_cons_of_mem _ mem,rest⟩

theorem previous_snapshot (g : V3.BlindCore.Table Site) (hist : List Issued) (r : Issued) (d : Site)
    (prior : Visible hist d) : snapshot g (r::hist) d=snapshot g hist d := by
  classical
  simp [snapshot,prior,scope_grows hist r d prior]

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.request_synchronized
