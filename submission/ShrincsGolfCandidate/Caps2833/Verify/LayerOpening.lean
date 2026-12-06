import ShrincsGolfCandidate.Caps2833.Verify.LayerMeaning
import ShrincsGolfCandidate.Caps2833.Verify.LeafEffect
import ShrincsGolfCandidate.Caps2833.Verify.Counts
import ShrincsGolfCandidate.Caps2833.Verify.CarryDigest
import ShrincsGolfCandidate.Caps2833.Verify.DigitStable

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem limits (p:Position) (l:Fin 4):
    695+leafBudget p l≤HtAllowance.layer (route p) l:=by
  dsimp only [leafBudget,HtAllowance.layer]
  omega

theorem opening (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (raw:Wire.Raw)
    (child:Dig) (env:LayerState.At s p l pk m child) (decoded:Wire.decode (route p) raw=some m):
    SimRun verifyImage s (HtOracle.opening p l child (layerNodes (route p) m l)) (HtAllowance.layer (route p) l)
       (HtFold.Post (Next p l pk m) (HtAllowance.layer (route p) l)):=by
  obtain ⟨step,pc,before⟩:=beginLayer s p l pk m child env
  have query:=hash (digesting s) p l pk m child before pc (Wire.valid_decode decoded)
  have joined:=query.bind (m₂:=483+leafBudget p l) (ideal₂:=fun ans=>parsed p l m (project 112 ans))
    (P₂:=fun _ _ _=>HtFold.Post (Next p l pk m) (492+leafBudget p l))
    (by intro t ans fee post _
        exact parseRun t p l pk m raw _ post.1 post.2.1 post.2.2.1 decoded)
  have cap:=limits p l
  rw [opening_eq]
  apply (SimRun.steps_then step joined).conseq (by omega)
  rintro t result paid ⟨sub,⟨_,_,a,b,first,_,last,_,rfl⟩,_,rfl⟩ _
  refine ⟨last.1,?_⟩
  have fc:=first.2.2.2
  have sc:=last.2
  change 29+(a.cycles+b.cycles)≤_
  omega
#print axioms opening
end ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.WholeHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 750000

private theorem price (r:Bool):
    66+(HtAllowance.layer r 0+(HtAllowance.layer r 1+(HtAllowance.layer r 2+HtAllowance.layer r 3)))+47≤394849:=by
  have h:=HtAllowance.all r
  change 300+(HtAllowance.layer r 0+(HtAllowance.layer r 1+(HtAllowance.layer r 2+(HtAllowance.layer r 3+0))))=_ at h
  split at h <;>omega

theorem physical : Caller.HtCall 394849 394849:=by
  intro s pk v raw env
  let p:=v.decoded.position
  let r:=route p
  let m:=v.material
  let h:=htNodes r m
  have eq:v.decoded.route=r:=env.valid.1
  have dec:Wire.decode r raw=some m:=eq ▸ env.valid.2
  obtain ⟨steps,first⟩:=HtStart.entrance s pk v raw env
  let opened (l:Fin 4) (t:MachineState) (x:Dig):=LayerState.At t p l pk m x
  let endAt (u:MachineState) (x:Dig):=HtReturn.Result pk u (some x)
  let B:=HtAllowance.layer r
  have run0:=LayerCursor.opening _ p 0 pk m raw v.claim first dec
  have combined:=HtFold.four p v.claim h (HtStart.start s)
    (opened 1) (opened 2) (opened 3) endAt (B 0) (B 0) (B 1) (B 1) (B 2) (B 2) (B 3) (B 3) run0
    (fun t x live=>LayerCursor.opening t p 1 pk m raw x live dec)
    (fun t x live=>LayerCursor.opening t p 2 pk m raw x live dec)
    (fun t x live=>LayerCursor.opening t p 3 pk m raw x live dec)
  let count:=B 0+(B 1+(B 2+B 3))
  have ht:SimRun verifyImage s (HtOracle.verify p v.claim (htNodes v.decoded.route v.material)) (66+count)
     (fun t result fee=>HtReturn.Result pk t result ∧ fee.cycles≤66+count):=by
    rw [eq]
    apply (SimRun.steps_then steps combined).conseq le_rfl
    rintro t out fee ⟨sub,⟨post,cost⟩,_,rfl⟩ _
    refine ⟨?_,Nat.add_le_add_left cost 66⟩
    cases out <;>exact post
  have target:66+count+47≤394849:=price r
  apply (HtReturn.after_ht s pk v _ _ ht).conseq (by omega)
  rintro t x fee ⟨pc,flag,paid⟩ _
  exact ⟨pc,flag,le_trans paid target⟩
#print axioms physical
end ShrincsGolfCandidate.Caps2833.Verify.WholeHt
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestEndpoint
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec F5Caps2833
open ShrincsGolfCandidate.F5_2871.Spec ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem calls {sf cf:Nat} (forest:Forest.ForestVerifyCallExact sf cf)
    (steps:sf+394857≤CYCLE_LIMIT) (cycles:cf≤171743):Endpoint.Calls:=
  ⟨sf,cf,394849,394849,forest,WholeHt.physical,by omega,by omega⟩

theorem execution {sf cf:Nat} (forest:Forest.ForestVerifyCallExact sf cf) (steps:sf+394857≤CYCLE_LIMIT) (cycles:cf≤171743) (msg:Message) (pk:PublicKey) (raw:Wire.Raw) :
   ExecSim (fun e ok blocks _=>e.exit=(if ok then .success else .failure) ∧ e.cycles≤566600 ∧ e.compressions=blocks)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify (msg,pk,raw)))
    (OracleProgram.program pk msg raw) :=Endpoint.execution (calls forest steps cycles) msg pk raw

theorem output {sf cf:Nat} (forest:Forest.ForestVerifyCallExact sf cf) (steps:sf+394857≤CYCLE_LIMIT) (cycles:cf≤171743) (msg:Message) (pk:PublicKey) (raw:Wire.Raw) (h:Hash) :
    (evalWithAnswerFn h (submission.run .verify (msg,pk,raw))).output=
      (if Logical.verify h pk msg raw then some () else none) :=Endpoint.output (calls forest steps cycles) msg pk raw h

theorem counts {sf cf:Nat} (forest:Forest.ForestVerifyCallExact sf cf) (steps:sf+394857≤CYCLE_LIMIT) (cycles:cf≤171743) (msg:Message) (pk:PublicKey) (raw:Wire.Raw) (h:Hash) :
    (evalWithAnswerFn h (submission.run .verify (msg,pk,raw))).compressions≤2323 ∧
    (evalWithAnswerFn h (submission.run .verify (msg,pk,raw))).cycles≤566600 ∧
    hashCalls h (submission.run .verify (msg,pk,raw))=hashCalls h (OracleProgram.program pk msg raw) :=Endpoint.counts (calls forest steps cycles) msg pk raw h

theorem queries {sf cf:Nat} (forest:Forest.ForestVerifyCallExact sf cf) (steps:sf+394857≤CYCLE_LIMIT) (cycles:cf≤171743) (msg:Message) (pk:PublicKey) (raw:Wire.Raw) :
    AllQueriesBounded (submission.run .verify (msg,pk,raw)) :=Endpoint.queries (calls forest steps cycles) msg pk raw

#print axioms execution
#print axioms output
#print axioms counts
#print axioms queries
end ShrincsGolfCandidate.Caps2833.Verify.ForestEndpoint
end
