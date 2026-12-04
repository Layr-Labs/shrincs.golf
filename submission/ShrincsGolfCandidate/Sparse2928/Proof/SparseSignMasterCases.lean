import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignMasterContract
namespace ShrincsGolfCandidate.Sparse2928.SignMaster
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign PublicVerify
open SignController (cost)
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

theorem physicalCases (bottom:Bottom)(h:Hash)(off:Nat)(sk:SecretKey)(m:Message)(r:BitVec 128)(res:Option (Nat×DigestGate.Coordinates)×Nat)
    (k c:Nat)(s:MachineState)(trace:Trace Images.signImage (fun _=>h) off (SignFront.loaded sk m) k c (1+res.2) (1+res.2) s)
    (kb:k≤28000+690*res.2)(cb:c≤28000+690*res.2)(lim:res.2≤2^25)(post:SignForestEnter.CarryPost s sk r res.1)
    (val:run h (scan r m)=SignDigestSearch.publicResult res.1)
    (costs':∀b,cost b h (sign sk m)=1+res.2+cost b h (finish sk r (SignDigestSearch.publicResult res.1)))
    (value':run h (sign sk m)=(run h (finish sk r (SignDigestSearch.publicResult res.1))).map Wire.encodeNodes):
    ∃t k c,Trace Images.signImage (fun _=>h) off (SignFront.loaded sk m) k c
      (cost true h (sign sk m)) (cost false h (sign sk m)) t ∧ k+1<CYCLE_LIMIT ∧ c+1<CYCLE_LIMIT ∧
      SignController.Halt t (run h (sign sk m)):=by
  cases hit:res.1 with
  | none=>
    rw [hit] at post
    have no:SignController.Failed s:=post
    have z(b:Bool):cost b h (sign sk m)=1+res.2:=by rw [costs',hit];rfl
    have v:run h (sign sk m)=none:=by rw [value',hit];rfl
    rw [z,z,v];exact ⟨s,k,c,trace,budget_none lim kb,budget_none lim cb,no⟩
  | some pair=>
    obtain ⟨n,co⟩:=pair;rw [hit] at post
    obtain ⟨ent,carry,zeros⟩:=post
    let fields:=SampleTape.expand co
    have got:run h (scan r m)=some (n,fields):=by rw [val,hit];rfl
    have nc:n<2^25:=by
      have f:=PublicSign.found h _ _ _ _ _ _ got;exact f.2.1
    obtain ⟨u,kf,cf,lower,fk,fc,head,pa⟩:=bottom h (off+(1+res.2)) s sk r n co ent carry zeros
    let forest:=forestSign sk fields
    let a:=first h sk fields
    let upper:=SignController.program sk fields.1 r n a
    obtain ⟨t,ku,cu,top,uk,uc,endstate⟩:=SignController.complete h _ sk fields.1 r n u a head pa (fun _=>rfl) nc
    have v:run h (sign sk m)=run h upper:=by rw [value',hit];exact positiveValue h sk r n fields
    have z(b:Bool):cost b h (sign sk m)=(1+res.2+cost b h forest)+cost b h upper:=by
      rw [costs',hit];change 1+res.2+cost b h (finish sk r (some (n,fields)))=_;rw [positiveCost];exact (Nat.add_assoc _ _ _).symm
    have whole:Trace Images.signImage (fun _=>h) off (SignFront.loaded sk m) (ku+(kf+k)) (c+cf+cu)
        ((1+res.2+cost true h forest)+cost true h upper) ((1+res.2+cost false h forest)+cost false h upper) t:=(trace.trans lower).trans top
    rw [v,z,z]
    exact ⟨t,_,_,whole,budget_steps lim kb fk uk,budget_cycles lim cb fc uc,endstate⟩

end ShrincsGolfCandidate.Sparse2928.SignMaster
#print axioms ShrincsGolfCandidate.Sparse2928.SignMaster.physicalCases
