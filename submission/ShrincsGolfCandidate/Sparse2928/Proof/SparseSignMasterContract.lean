import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignMasterLayout
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestCarryCore
namespace ShrincsGolfCandidate.Sparse2928.SignMaster
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign PublicVerify
open SignController (cost)
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

def Bottom:Prop:=∀ (h:Hash)(off:Nat)(s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(co:DigestGate.Coordinates),
  SignForestEnter.Entry s sk r f co→SignController.Static s sk r f→(∀ j:Fin 4,s.getWord32 (SignWotsCall.addr j)=0)→
  let forest:=forestSign sk (SampleTape.expand co)
  ∃t k c,Trace Images.signImage (fun _=>h) off s k c (cost true h forest) (cost false h forest) t ∧
    k≤25900000000 ∧ c≤25900000000 ∧ SignController.Header t co.1 0 ∧
    SignController.Partial t sk r f (first h sk (SampleTape.expand co)) 60

def Front:Prop:=∀(h:Hash)(off:Nat)(sk:SecretKey)(m:Message),
  let r:=nonce h sk m
  let res:=SignDigestSearch.scan (fun _=>h) m r (off+1) 0 (2^25)
  ∃ k c s,Trace Images.signImage (fun _=>h) off (SignFront.loaded sk m) k c (1+res.2) (1+res.2) s ∧
    k≤28000+690*res.2 ∧ c≤28000+690*res.2 ∧ res.2≤2^25 ∧ SignForestEnter.CarryPost s sk r res.1

theorem budget_none {i x:Nat}(lim:i≤2^25)(first:x≤28000+690*i):x+1<CYCLE_LIMIT:=by unfold CYCLE_LIMIT;omega
theorem budget_steps {i x y z:Nat}(lim:i≤2^25)(first:x≤28000+690*i)(forest:y≤25900000000)(last:z≤19564947695):z+(y+x)+1<CYCLE_LIMIT:=by unfold CYCLE_LIMIT;omega
theorem budget_cycles {i x y z:Nat}(lim:i≤2^25)(first:x≤28000+690*i)(forest:y≤25900000000)(last:z≤19564947695):x+y+z+1<CYCLE_LIMIT:=by unfold CYCLE_LIMIT;omega

theorem forest_cost (h:Hash)(sk:SecretKey)(fields:SampleTape.Fields)(b:Bool):cost b h (forestSign sk fields)=818431:=
  SignCost.exact_cost h (SignCost.forest_exact b sk fields)
theorem native_forest_ledger : 64*(195+16*(6+2))+9*256*(195+16*(6+2))+256*(105+8*(11+2))+63=818431:=by decide +kernel

end ShrincsGolfCandidate.Sparse2928.SignMaster
