import ShrincsGolfCandidate.ShrincsSecuritySignMachine
import ShrincsGolfCandidate.ShrincsSecuritySignReference
namespace ShrincsGolfCandidate.ShrincsSecuritySignCosts
open ShrincsGolf
open ShrincsSecurityFixedCosts (calls)
theorem cost (h : Hash) (sk : SecretKey) (msg : Message) : calls h (ShrincsSecurityGame.candidate .sign (sk,msg)) ≤ calls h (ShrincsSecurityGame.machinePrograms ShrincsMachine.submission .sign (sk,msg)) :=
  (ShrincsSecuritySignReference.reference h sk msg).trans (ShrincsSecuritySignMachine.machine h sk msg)
end ShrincsGolfCandidate.ShrincsSecuritySignCosts
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignCosts.cost
