import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointClip
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointOutputRate
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity
open scoped ENNReal
open private bindingProbe bindingProbe_weight_wide bindingProbe_weight_pair from ShrincsGolfCandidate.Sparse2928.Proof.SparseBlindGame
open private scale_unit from ShrincsGolfCandidate.V3.BlindCore
set_option maxHeartbeats 330000
set_option maxRecDepth 7800

theorem clip_residual (h : Hash) (q : Query) (d : Option Site) (s : State Site) :
    clip h (readResidual q d s)=pure (h q,{s with cache:=s.cache.cacheQuery q (h q)}) := by
  have bare : clip h (raw (D:=Site) q)=pure (h q):=clip_query h (.inl (.inl (.inr q)))
  have tested (t : Target Site) : clip h (test q t)=pure (h q):=clip_query h (.inr (q,t))
  cases d <;> simp only [readResidual,clip_bind,bare,tested,pure_bind,clip_pure]

theorem clip_disclose (h : Hash) (s : Site) : clip h (disclose s)=disclose s := by
  exact clip_query h (.inl (.inr (.inl s)))

theorem clip_probe (h : Hash) (v : Test Site) : clip h (probe v)=probe v := by
  exact clip_query h (.inl (.inr (.inr v)))

theorem price_input (g : Table Site) (hi : HighTable Site) (normal : Hash) (q : Query) (s : State Site)
    (hist : Histories) (synced : Synchronized (asPast hist.1) hist.2 s.seen) (valid : Sound g s.seen)
    (z : (BitVec 256×State Site)×Nat)
    (ran : z∈support (billed g (clip normal (request JointSecurity.registered hi q s)))) :
    invoice z ≤ inputFee q ∧ Synchronized (asPast hist.1) hist.2 z.1.2.seen ∧ Sound g z.1.2.seen := by
  have trivial (out : (BitVec 256×State Site)×Nat) (clear : out.2=0) (eq : out.1.2.seen=s.seen) :
      invoice out ≤ inputFee q ∧ Synchronized (asPast hist.1) hist.2 out.1.2.seen ∧ Sound g out.1.2.seen := by
    refine ⟨?_,eq.symm ▸ synced,eq.symm ▸ valid⟩
    simp only [invoice,clear,Nat.cast_zero,zero_mul,zero_le]
  cases hc:s.cache q with
  | some y=>
    simp only [request,hc,clip_pure,billed_pure,mem_support_pure_iff] at ran
    rw [ran];exact trivial _ rfl rfl
  | none=>
    cases f:JointSecurity.registered q with
    | none=>
      simp only [request,hc,f,clip_residual,billed_pure,mem_support_pure_iff] at ran
      rw [ran];exact trivial _ rfl rfl
    | some frame=>
      cases i:inspect s.seen frame.inputs with
      | different=>
        simp only [request,hc,f,i,clip_residual,billed_pure,mem_support_pure_iff] at ran
        rw [ran];exact trivial _ rfl rfl
      | known=>
        simp only [request,hc,f,i,clip_bind,clip_disclose,clip_pure,disclose,billed,
          construct_query_bind,construct_pure,mem_support_pure_iff] at ran
        subst z
        let t : State Site:={s with seen:=Function.update s.seen frame.site (some (g frame.site))}
        have orig : ((hi frame.site++g frame.site),t)∈support (request JointSecurity.registered hi q s):=by
          simp only [request,hc,f,i,disclose,mem_support_bind_iff,mem_support_pure_iff]
          exact ⟨g frame.site,by simp,rfl⟩
        refine ⟨?_,request_synchronized hi q s _ _ synced _ orig,?_⟩
        · simp only [invoice,Nat.cast_zero,zero_mul,zero_le]
        · intro d v eq
          by_cases e:d=frame.site
          · subst d;exact (Option.some.inj (eq.symm.trans (Function.update_self ..)))
          · exact valid d v ((Function.update_of_ne e ..).symm.trans eq)
      | guess d x=>
        have hg (p : OracleComp (Blind Site) (BitVec 256×State Site)) (v : Test Site) :
            billed g (probe v >>= fun _=>p)=(fun y=>(y.1,y.2+v.weight)) <$> billed g p:=rfl
        simp only [request,hc,f,i,clip_bind,clip_probe,clip_residual,hg,billed_pure,map_pure,
          mem_support_pure_iff,Nat.zero_add] at ran
        subst z
        refine ⟨?_,synced,valid⟩
        have ready:=single_ready (asPast hist.1) hist.2 s.seen synced q frame f d x i
        cases hw:wideOutput q
        · simp only [hw,Bool.false_eq_true,if_false] at ready
          simp only [invoice,hw,bindingProbe_weight_pair _ _ _ _ ready,inputFee,f,Option.isSome_some,if_true,
            Bool.false_eq_true,if_false,Nat.cast_one,one_mul,le_refl]
        · simp only [hw,if_true] at ready
          obtain ⟨v,rfl⟩:=ready
          simp only [invoice,hw,bindingProbe_weight_wide,inputFee,f,Option.isSome_some,if_true]
          exact le_of_eq (scale_unit 127 129 (by decide))

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.price_input
