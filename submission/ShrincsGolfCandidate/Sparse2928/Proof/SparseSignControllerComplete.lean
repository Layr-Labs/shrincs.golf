import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerFold
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerWire
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign PublicVerify
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

def Halt (t:MachineState):Option Wire.Signature→Prop
  | none=>Failed t
  | some sig=>SignWireReturn.GoodEnd t sig

noncomputable def program (sk:SecretKey)(pos:Position)(r:BitVec 128)(f:Nat)(a:Acc):M (Option Wire.Signature):=do
  let result←rest sk pos (List.finRange 4) (some a)
  return result.map (fun acc=>Wire.encodeNodes (decoded r f acc))

theorem complete (h:Hash)(base:Nat)(sk:SecretKey)(pos:Position)(r:BitVec 128)(f:Nat)(s:MachineState)(a:Acc)
    (pc:Header s pos 0)(pa:Partial s sk r f a 60)(zero:∀j,a.counters j=0)(cap:f<2^25):
    let p:=program sk pos r f a
    ∃t k c,Trace Images.signImage (fun _=>h) base s k c (cost true h p) (cost false h p) t ∧
      k≤19564947695 ∧ c≤19564947695 ∧ Halt t (run h p):=by
  intro p
  have lim(j:Fin 4):a.counters j<SignWotsCall.cap j:=by rw [zero];clear * - j;revert j;decide +kernel
  obtain ⟨t,k,c,lower,kb,cb,out⟩:=four h sk r f pos base s a pc pa (fun j _=>zero j) lim
  let body:=rest sk pos (List.finRange 4) (some a)
  change Final t sk r f (run h body) at out
  have top:bound [0,1,2,3]=19564903180:=by decide +kernel
  rw [top] at kb cb
  have bc(b:Bool):cost b h p=cost b h body:=by
    unfold p program;rw [bindCost];rfl
  have eq:run h p=(run h body).map (fun acc=>Wire.encodeNodes (decoded r f acc)):=by
    simp [p,program,run,evalWithAnswerFn_bind,body]
  rw [eq,bc,bc]
  cases found:run h body with
  | none=>
    rw [found] at out;exact ⟨t,k,c,lower,by omega,by omega,out⟩
  | some v=>
    rw [found] at out
    obtain ⟨pc',sp,mem,hi⟩:=out
    obtain ⟨u,k',c',tail,kb',cb',halt⟩:=write t sk r f v pc' sp cap hi mem
    exact ⟨u,_,_,(lower.trans (Trace.ofSteps tail)).costs rfl rfl (Nat.add_zero _) (Nat.add_zero _),by omega,by omega,halt⟩
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.complete
