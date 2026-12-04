import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointBindingFlags
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointBindingProjection
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointOutputRate
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open scoped ENNReal
set_option maxHeartbeats 390000
set_option maxRecDepth 7000
attribute [local irreducible] jointGame live eraseTape SparseAdvance.sample

abbrev RoleValue := (Option (Option (Forgery Images.sizes) × Bool) × Running) × SparseAdvance.State

noncomputable def baseGame (hi : SparseBlindGame.HighTable Site) (a : Adversary Images.sizes) (Q : Nat) :
    OracleComp (Blind Site) RoleValue := eraseTape (jointGame a hi Q) SparseAdvance.initial

noncomputable def inRun (g : Table Site) (hi : SparseBlindGame.HighTable Site) (h : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :=
  (simulateQ (BlindCore.monitor g) (clip h (baseGame hi a Q))).run ((fun _=>none),false)

theorem forget_book {α : Type} (g : Table Site) (h : Hash) (p : OracleComp (Blind Site) α) (s : Monitor) :
    (fun z: (α×List Targeted)×Monitor=>(z.1.1,z.2)) <$> summary g h p s=
      (simulateQ (BlindCore.monitor g) (clip h p)).run s := by
  have law:=(book_forget p).symm
  conv_rhs => rw [law]
  simp only [summary,clip,simulateQ_map,StateT.run_map]

private theorem clip_support {α : Type} (h : Hash) (p : OracleComp (Blind Site) α) (z : α)
    (yes : z∈support (clip h p)) : z∈support p := by
  induction p using OracleComp.inductionOn with
  | pure x=>exact yes
  | query_bind q k ih=>
    rw [clip_bind,mem_support_bind_iff] at yes
    obtain ⟨v,_,rest⟩:=yes
    rw [mem_support_bind_iff]
    exact ⟨v,by simp,ih v rest⟩

theorem pairs_supported {α : Type} (g : Table Site) (h : Hash) (p : OracleComp (Blind Site) α) (s : Monitor)
    (out : (α×List Targeted)×Monitor) (ran : out∈support (summary g h p s)) :
    out.1∈support (book p) := by
  have found : out.1∈support (Prod.fst <$> summary g h p s):=by rw [support_map];exact ⟨out,ran,rfl⟩
  rw [summary,BlindCore.monitor_projection] at found
  exact clip_support h (book p) out.1 (BlindCore.answer_support g _ found)

def TargetScope (p : OracleComp (Blind Site) RoleValue) : Prop :=
  ∀z∈support (book p),∀t∈z.2,t.1∈z.1.1.2.credit.calls ∧
    ∃f,JointSecurity.registered t.1=some f ∧ t.2=Sum.inl (f.site,SparseBlindGame.wideOutput t.1)

private theorem recorded_output (g : Table Site) (h : Hash) (p : OracleComp (Blind Site) RoleValue)
    (scope : TargetScope p) (out : (RoleValue×List Targeted)×Monitor) (ran : out∈support (summary g h p ((fun _=>none),false)))
    (flag : matched g h out.1.2=true) : ∃q∈out.1.1.1.2.credit.calls,OutputThreat g h q := by
  obtain ⟨t,mem,hit⟩:=List.any_eq_true.mp flag
  obtain ⟨paid,f,reg,target⟩:=scope out.1 (pairs_supported g h p ((fun _=>none),false) out ran) t mem
  refine ⟨t.1,paid,f,reg,?_⟩
  have caught:=of_decide_eq_true hit
  rw [target] at caught
  exact caught

private theorem flag_law (g : Table Site) (hi : SparseBlindGame.HighTable Site) (h : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    𝒮[bindingView <$> live g hi h a Q]=
      𝒮[restore g h false <$> summary g h (baseGame hi a Q) ((fun _=>none),false)] := by
  exact (marginal_binding g hi h a Q).trans (congrArg evalSPMF (full_flags g h (baseGame hi a Q) (fun _=>none) false false))

private theorem same_event {α β γ : Type} (left : ProbComp α) (right : ProbComp β) (f : α→γ) (k : β→γ)
    (same : 𝒮[f <$> left]=𝒮[k <$> right]) (ev : γ→Prop) : Pr[ev ∘ f | left]=Pr[ev ∘ k | right] := by
  rw [←probEvent_map,←probEvent_evalSPMF,same,probEvent_evalSPMF,probEvent_map]

theorem flag_compare (g : Table Site) (hi : SparseBlindGame.HighTable Site) (h : Hash)
    (a : Adversary Images.sizes) (Q : Nat) (scope : TargetScope (baseGame hi a Q)) :
    Pr[fun z=>z.1.value.2.2=true | live g hi h a Q]≤
      Pr[fun z=>z.2.2=true | inRun g hi h a Q]+
      Pr[fun z=>∃q∈liveCredit z,OutputThreat g h q | live g hi h a Q] := by
  let run:=live g hi h a Q
  let p:=baseGame hi a Q
  let obs:=summary g h p ((fun _=>none),false)
  have joined:=flag_law g hi h a Q
  have forget:=forget_book g h p ((fun _=>none),false)
  let yes (z : RoleValue×Monitor):=z.2.2=true
  let output (z : RoleValue×Monitor):=∃q∈z.1.1.2.credit.calls,OutputThreat g h q
  have flag:=same_event run obs bindingView (restore g h false) joined yes
  have co:=same_event run obs bindingView (restore g h false) joined output
  have guess : Pr[fun z=>z.2.2=true | inRun g hi h a Q]=Pr[fun z=>z.2.2=true | obs] := by
    change Pr[yes | (simulateQ (BlindCore.monitor g) (clip h p)).run ((fun _=>none),false)]=_
    rw [←forget,probEvent_map]
    rfl
  change Pr[yes ∘ bindingView | run]≤_+Pr[output ∘ bindingView | run]
  rw [flag,co,guess]
  refine (probEvent_mono (q:=fun z=>z.2.2=true ∨ output (restore g h false z)) (fun z hz hit=>?_)).trans (probEvent_or_le _ _ _)
  have hbit : (z.2.2||false||matched g h z.1.2)=true:=hit
  rcases Bool.or_eq_true_iff.mp hbit with guessed|resid
  · left;simpa using guessed
  · right;exact recorded_output g h p scope z hz resid

theorem input_mean (g : Table Site) (hi : SparseBlindGame.HighTable Site) (h : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    expectedValue (inRun g hi h a Q) (fun z=>(z.1.1.2.credit.calls.map inputFee).sum)=
      expectedValue (live g hi h a Q) (fun z=>((liveCredit z).map inputFee).sum) := by
  let p:=baseGame hi a Q
  let f (z : RoleValue×Monitor):=(z.1.1.2.credit.calls.map inputFee).sum
  have inter:=expectedValue_congr (evalSPMF_ext_iff.mp (flag_law g hi h a Q)) f
  rw [expectedValue_map,expectedValue_map] at inter
  have forget:=forget_book g h p ((fun _=>none),false)
  change expectedValue ((simulateQ (BlindCore.monitor g) (clip h p)).run ((fun _=>none),false)) f=_
  rw [←forget,expectedValue_map]
  exact inter.symm

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.flag_compare
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.input_mean
