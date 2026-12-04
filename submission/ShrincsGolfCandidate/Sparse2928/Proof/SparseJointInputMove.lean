import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInputAccounting
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignInvoice
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity
open scoped ENNReal
set_option maxHeartbeats 390000
set_option maxRecDepth 8200

private theorem free {α : Type} (g : Table Site) (s : Running) (old : Informed g s) (v : Option α) (d : SparseAdvance.State) :
    GoodStep g s (((v,s),d),0) :=
  ⟨fun _=>old,by simp only [invoice,Nat.cast_zero,zero_mul,add_zero,le_refl]⟩

theorem input_move (g : Table Site) (hi : HighTable Site) (h : Hash) (q : Play.Domain) (s : Running)
    (d : SparseAdvance.State) (old : Informed g s) (z : _)
    (ran : z∈support (priced g h (move hi q s) d)) : GoodStep g s z := by
  rcases q with (⟨coin|addr⟩|msg)
  · simp only [move,priced_bind,priced_tape,priced_pure,map_pure,bind_map_left,mem_support_bind_iff,mem_support_pure_iff] at ran
    obtain ⟨x,_,rfl⟩:=ran;exact free g s old _ _
  · by_cases empty:s.credit.left=0
    · simp only [move,empty,if_true,priced_pure,mem_support_pure_iff] at ran
      rw [ran];exact free g s old _ _
    · by_cases tag:_root_.Sparse2928.tag addr=3
      · simp only [move,empty,if_false,tag,if_true,priced_bind,priced_tape,priced_pure,map_pure,
          bind_map_left,mem_support_bind_iff,mem_support_pure_iff] at ran
        obtain ⟨x,_,rfl⟩:=ran
        refine ⟨fun _=>⟨old.synchronized,old.genuine⟩,?_⟩
        simp only [invoice,Nat.cast_zero,zero_mul,add_zero,spend_total]
        exact le_add_self
      · simp only [move,empty,if_false,tag,priced_bind,priced_blind,priced_pure,map_pure,
          bind_map_left,mem_support_bind_iff,mem_support_pure_iff] at ran
        obtain ⟨x,hx,rfl⟩:=ran
        obtain ⟨fee,sync,sound⟩:=price_input g hi h addr s.shadow s.hist old.synchronized old.genuine x hx
        refine ⟨fun _=>⟨sync,sound⟩,?_⟩
        change totalFee s.credit+(((0+x.2:Nat):ENNReal)*unitRisk) ≤ inputFee addr+totalFee s.credit
        rw [Nat.zero_add,add_comm]
        exact add_le_add_left fee _
  · by_cases full:LIFETIME≤s.log.length
    · simp only [move,full,if_true,priced_pure,mem_support_pure_iff] at ran
      rw [ran];exact free g s old _ _
    · simp only [move,full,if_false,priced_bind,priced_tape,bind_map_left,mem_support_bind_iff,support_map] at ran
      obtain ⟨⟨row,next⟩,_,v,vr,rfl⟩:=ran
      simp only [mem_support_bind_iff,support_map] at vr
      obtain ⟨⟨⟨⟨ans,c⟩,fin⟩,n⟩,head,w,tail,rfl⟩:=vr
      obtain ⟨zero,_,_,⟨pre,suffixEq⟩,ok⟩:=sign_invoice g h s.hist s.shadow.seen row old.genuine old.synchronized
        s.credit next _ head
      change c.calls=pre++s.credit.calls at suffixEq
      change n=0 at zero
      have funds : totalFee s.credit≤totalFee c := by
        simp only [totalFee,suffixEq,List.map_append,List.sum_append]
        exact le_add_self
      cases ans with
      | none=>
        simp only [priced_pure,mem_support_pure_iff] at tail;subst_vars
        exact ⟨by simp,by simpa only [invoice,Nat.zero_add,Nat.cast_zero,zero_mul,add_zero] using funds⟩
      | some body=>
        obtain ⟨sig,hist,seen⟩:=body
        have good:=ok sig hist seen rfl
        simp only [priced_pure,mem_support_pure_iff] at tail;subst_vars
        exact ⟨fun _=>⟨good.2,good.1⟩,by simpa only [invoice,Nat.zero_add,Nat.cast_zero,zero_mul,add_zero] using funds⟩
end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.input_move
