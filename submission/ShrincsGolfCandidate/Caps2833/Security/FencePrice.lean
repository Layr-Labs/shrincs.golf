import ShrincsGolfCandidate.Caps2833.Security.FenceBudget

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Fence
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

open private expectedValue_const from ShrincsGolfCandidate.Caps2833.Security.Ledger in
theorem binding_flag [Fintype Vertex] [DecidableEq Vertex] [SampleableType (Table Vertex)]
 (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat):
 Pr[fun r=>r.2.2=true | ($ᵗ Table Vertex) >>=fun t=>
     (simulateQ (monitor t) (program z plan Q)).run (fun _=>none,false)] ≤
 (Q:ENNReal)*ENNReal.ofReal ((F5Caps2833.Fees.merkle+F5Caps2833.Fees.merkle^2:ℚ):ℝ):=by
   let p:=program z plan Q
   let draw:=($ᵗ Table Vertex) >>=fun t=>billed t p
   apply (from_empty p).trans
   have le:expectedValue draw Blind.invoice≤expectedValue draw (fun _=>(maxWeight*Q:Nat)*baseUnit):=by
     apply expectedValue_mono_of_support
     intro o yes
     simp only [draw,mem_support_bind_iff] at yes
     obtain ⟨t,_,got⟩:=yes
     exact mul_le_mul' (by exact_mod_cast billed_program t z plan Q o got) le_rfl
   refine le.trans ?_
   rw [expectedValue_const,Nat.cast_mul,mul_comm (maxWeight:ENNReal),mul_assoc]
   exact mul_le_mul' le_rfl (within_price maxWeight le_rfl)

#print axioms binding_flag
end
end ShrincsGolfCandidate.Caps2833.Security.Fence
