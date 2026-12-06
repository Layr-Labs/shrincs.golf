import ShrincsGolfCandidate.Caps2833.Verify.Initial
import ShrincsGolfCandidate.Caps2833.Verify.DigitStore
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterSlots
import ShrincsGolfCandidate.Caps2833.Verify.HtOracle
import ShrincsGolfCandidate.Caps2833.Verify.ChainLoop
import ShrincsGolfCandidate.Caps2833.Forest.VerifyABI
import ShrincsGolfCandidate.Caps2833.Verify.CarryControl
import ShrincsGolfCandidate.Caps2833.Verify.LayerProduct
import ShrincsGolfCandidate.Caps2833.Verify.OracleWholeCost

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigitStable
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
/-- Each complete digit writes only the leaf's packed message and temporary hash lanes. -/
def outside (a:Word) : Prop:=a.toNat<14679088 ∨14679568≤a.toNat
def frame (s t:MachineState):=∀a,outside a→t.getMem a=s.getMem a

theorem chain (a:Word) (ok:outside a) : Chain.Outside a:=by
  change a.toNat<14679472 ∨14679568≤a.toNat
  unfold outside at ok;omega

theorem stored (s:MachineState) (j:Fin 23) (v bits:Nat)
    (memory:∀a,(DigitStore.saved s).getMem a=
      if a=DigitStore.maskAddr then .ofNat 64 (bits+(v/2^128)*2^j.val)
      else if a=DigitStore.slot j 2 then .ofNat 64 (v/2^64)
      else if a=DigitStore.slot j 1 then .ofNat 64 v else s.getMem a) :
    frame s (DigitStore.saved s):=by
  intro a free
  have inside:∀(i:Fin 23),¬outside (DigitStore.slot i 1) ∧ ¬outside (DigitStore.slot i 2):=by unfold outside;decide +kernel
  have no (p:Word) (blocked:¬outside p):a≠p:=fun e=>blocked (e ▸ free)
  rw [memory,if_neg (no _ (by unfold outside;decide +kernel)),if_neg (no _ (inside j).2),if_neg (no _ (inside j).1)]

theorem saved_regs (s:MachineState) :
    RegsPreserved [.x5,.x10,.x11,.x12,.x24,.x30] s (DigitStore.saved s) :=by
  have head (v:MachineState):RegsPreserved [.x5,.x10,.x11,.x12,.x24,.x30] v (b1b94 v) :=by
    intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  have tail (v:MachineState):RegsPreserved [.x5,.x10,.x11,.x12,.x24,.x30] v (b1bc4 v) :=by
    intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  exact fun k hk=>((tail (b1b94 s)) k hk).trans ((head s) k hk)

theorem rom {s t:MachineState} (f:frame s t) (ro:Initial.ReadOnly s):Initial.ReadOnly t:=
  ro.preserve (fun a bound=>f a (Or.inr (by omega)))

theorem material {s t:MachineState} (f:frame s t) (r:Bool) (m:Wire.Material)
    (old:Wire.RV.outputAt s r m):Wire.RV.outputAt t r m:=
  MaterialFrame.material (fun a h=>f a (.inl (by omega))) r m old

theorem byte {s t:MachineState} (f:frame s t) (i:Fin 23):
    t.getByte (0xdfff01#64+.ofNat 64 i.val)=s.getByte (0xdfff01#64+.ofNat 64 i.val):=by
  unfold MachineState.getByte
  rw [f]
  right
  have hi:=i.isLt
  rw [alignToDword_toNat,BitVec.toNat_add,show (0xdfff01#64).toNat=14679809 from rfl,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem saved {entry s t:MachineState} (f:frame s t) (old:LeafHash.Saved entry s):LeafHash.Saved entry t:=by
  intro r o ho
  have range:512≤o ∧ o≤600:=by cases r <;>simp [LeafHash.slot] at ho <;>omega
  rw [f];exact old r o ho
  right
  simp only [LeafHash.sp,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

#print axioms stored
#print axioms saved
end ShrincsGolfCandidate.Caps2833.Verify.DigitStable
end

section

namespace ShrincsGolfCandidate.Caps2833.Verify.ForestStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem read_only {s : MachineState} (rom:Initial.ReadOnly s) : Wire.RV.constantsAt verifyImage s := by
  intro i hi
  change i<verifyData.length at hi
  rw [verifyData_length] at hi
  change s.getByte (.ofNat 64 (dataBase verifyImage)+BitVec.ofNat 64 i)=verifyData.getD i 0
  rw [verify_dataBase]
  exact rom i hi

theorem boot_args (msg : Message) (pk : PublicKey) (raw : Wire.Raw) :
    let s:=initialState submission .verify (msg,pk,raw)
    Wire.RV.constantsAt verifyImage (Entry.boot s) ∧ Wire.RV.wireAt (Entry.boot s) raw ∧
    Forest.Physical.MsgAt (Entry.boot s) msg := by
  let s:=initialState submission .verify (msg,pk,raw)
  obtain ⟨_,_,rom,wire,_,_,m0,m1,m2,m3⟩:=Initial.state msg pk raw
  refine ⟨read_only (rom.preserve (fun a _=> Entry.boot_memory s a)),?_,?_⟩
  · change readBuffer (Entry.boot s) 80 2833=raw
    change readBuffer s 80 2833=raw
    exact wire
  · have widen (v : Word) : BitVec.ofNat 64 v.toNat=v:=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt v.isLt]
    intro j
    rw [Entry.boot_memory]
    unfold Forest.word64
    rw [widen]
    fin_cases j <;>first | exact m0 | exact m1 | exact m2 | exact m3

theorem from_entry (msg : Message) (pk : PublicKey) (raw : Wire.Raw) (m c : Nat)
    (forest:Forest.ForestVerifyCall m c) :
    let s:=initialState submission .verify (msg,pk,raw)
    SimRun verifyImage s (Forest.verifyForestM raw msg) (3+m) (fun u result cost=>
      ∃ sub, Forest.verifyForestPost (Entry.boot s) c u result sub ∧ sub.steps≤m ∧
        cost=(ExecCost.mk 3 3 0 0).add sub) := by
  let s:=initialState submission .verify (msg,pk,raw)
  obtain ⟨rom,wire,message⟩:=boot_args msg pk raw
  obtain ⟨p,ra,sp⟩:=Entry.boot_state s
  exact SimRun.steps_then (Entry.boot_steps s (Initial.state msg pk raw).1)
    (forest (Entry.boot s) raw msg p ra sp rom wire message)

#print axioms from_entry
end ShrincsGolfCandidate.Caps2833.Verify.ForestStart
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def finish (pk : PublicKey) : Option Forest.Verified → OracleComp HashSpec Bool
 | none=>pure false
 | some v=>do
   let some root ← HtOracle.verify v.decoded.position v.claim (htNodes v.decoded.route v.material) | return false
   return BitVec.ofNat 128 (project 112 root) == pk

theorem program_eq (pk : PublicKey) (msg : Message) (raw : Wire.Raw) :
    OracleProgram.program pk msg raw = (Forest.verifyForestM raw msg >>= finish pk) := by
  unfold OracleProgram.program
  apply congrArg (fun k => Forest.verifyForestM raw msg >>= k)
  funext x
  cases x <;> rfl

def ExitAt (limit : Nat) (s : MachineState) (pass : Bool) (cost : ExecCost) : Prop :=
  s.pc=0x1018#64 ∧ (s.getReg .x10=0 ↔ pass=true) ∧ cost.cycles≤limit

structure LayerArgs (s : MachineState) (pk : PublicKey) (v : Forest.Verified) (raw : Wire.Raw) : Prop where
  entry:s.pc=0x1464#64
  ra:s.getReg .x1=0x1018#64
  stack:s.getReg .x2=0xe00000#64
  pk0:s.getMem 32#64=pk.extractLsb' 0 64
  pk1:s.getMem 40#64=pk.extractLsb' 64 64
  rom:Wire.RV.constantsAt verifyImage s
  position:s.getMem 0x1100=.ofNat 64 (Address.flat v.decoded.position)
  root:∀ i : Fin 4,s.getMem (.ofNat 64 (0x1080+8*i.val))=v.claim.extractLsb' (64*i.val) 64
  material:Wire.RV.outputAt s v.decoded.route v.material
  valid:Forest.ValidOutput raw v

def HtCall (fuel limit : Nat) : Prop := ∀ s pk v raw, LayerArgs s pk v raw →
  SimRun verifyImage s (finish pk (some v)) fuel (ExitAt limit)


end ShrincsGolfCandidate.Caps2833.Verify.Caller
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem tail (entry s : MachineState) (pk : PublicKey) (raw : Wire.Raw) (out : Option Forest.Verified)
    (steps limit forestLimit : Nat) (fee : ExecCost) (ht:HtCall steps limit)
    (post:Forest.verifyForestPostExact entry raw forestLimit s out fee)
    (pk0:entry.getMem 32#64=pk.extractLsb' 0 64) (pk1:entry.getMem 40#64=pk.extractLsb' 64 64) :
    SimRun verifyImage s (finish pk out) (3+steps) (ExitAt (3+limit)) := by
  obtain ⟨⟨pc,_,sp,pk0',pk1',rom,_,_,_,obs⟩,valid⟩:=post
  cases out with
  | none=>
    obtain ⟨bad,_⟩:=obs
    have step:=Entry.branch_steps s pc
    apply (SimRun.of_steps_val false step).conseq (by omega)
    rintro u b c ⟨rfl,rfl,rfl⟩ _
    refine ⟨Entry.branch_nonzero s bad,?_,by change 1≤3+limit;omega⟩
    rw [Entry.branch_regs]
    exact ⟨fun h=>False.elim (bad h),fun h=>Bool.noConfusion h⟩
  | some v=>
    obtain ⟨pass,pos,root,nodes,_⟩:=obs
    obtain ⟨hop,start,ra,mem,regs⟩:=Entry.forest_pass s pc pass
    let u:=Entry.callHt (Entry.branch s)
    have args:LayerArgs u pk v raw:=⟨start,ra,(regs _ (by decide)).trans sp,(mem _).trans (pk0'.trans pk0),
      (mem _).trans (pk1'.trans pk1),rom,pos,root,nodes,valid v rfl⟩
    apply (SimRun.steps_then hop (ht u pk v raw args)).conseq le_rfl
    rintro u b c ⟨sub,⟨atHalt,answer,cycles⟩,_,rfl⟩ _
    exact ⟨atHalt,answer,Nat.add_le_add_left cycles _⟩


end ShrincsGolfCandidate.Caps2833.Verify.Caller
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem attach (s:MachineState) (p:s.pc=0x1000#64) (pk:PublicKey) (msg:Message) (raw:Wire.Raw)
    (sf cf sh ch:Nat)
    (f:SimRun verifyImage (Entry.boot s) (Forest.verifyForestM raw msg) sf
      (Forest.verifyForestPostExact (Entry.boot s) raw cf))
    (ht:HtCall sh ch)
    (pk0:(Entry.boot s).getMem 32#64=pk.extractLsb' 0 64)
    (pk1:(Entry.boot s).getMem 40#64=pk.extractLsb' 64 64) :
    SimRun verifyImage s (OracleProgram.program pk msg raw) (3+(sf+(3+sh))) (ExitAt (3+(cf+(3+ch)))) := by
  have run:=f.bind (m₂:=3+sh) (ideal₂:=finish pk) (P₂:=fun _ _ _=>ExitAt (3+ch))
    (fun t o c post _=>tail (Entry.boot s) t pk raw o sh ch cf c ht post pk0 pk1)
  rw [program_eq]
  apply (SimRun.steps_then (Entry.boot_steps s p) run).conseq le_rfl
  rintro t result cost ⟨sub,⟨u,v,fc,hc,which,_,⟨atHalt,ok,lim⟩,_,rfl⟩,_,rfl⟩ _
  refine ⟨atHalt,ok,?_⟩
  have fp:fc.cycles≤cf:=which.1.2.2.2.2.2.2.2.1
  change 3+(fc.cycles+hc.cycles)≤3+(cf+(3+ch))
  omega

end ShrincsGolfCandidate.Caps2833.Verify.Caller
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem from_entry (msg : Message) (pk : PublicKey) (raw : Wire.Raw) (sf cf sh ch : Nat)
    (forest:Forest.ForestVerifyCallExact sf cf) (ht:HtCall sh ch) :
    let s:=initialState submission .verify (msg,pk,raw)
    SimRun verifyImage s (OracleProgram.program pk msg raw) (3+(sf+(3+sh))) (ExitAt (3+(cf+(3+ch)))) := by
  let s:=initialState submission .verify (msg,pk,raw)
  obtain ⟨s0,_,_,_,pk0,pk1,_⟩:=Initial.state msg pk raw
  obtain ⟨rom,wire,message⟩:=ForestStart.boot_args msg pk raw
  obtain ⟨p,ra,sp⟩:=Entry.boot_state s
  have f:=forest (Entry.boot s) raw msg p ra sp rom wire message
  exact attach s s0 pk msg raw sf cf sh ch f ht ((Entry.boot_memory s _).trans pk0) ((Entry.boot_memory s _).trans pk1)

end ShrincsGolfCandidate.Caps2833.Verify.Caller
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Endpoint
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec F5Caps2833
open ShrincsGolfCandidate.F5_2871.Spec ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Calls : Prop where
  witnesses : ∃ sf cf sh ch : Nat, Forest.ForestVerifyCallExact sf cf ∧ Caller.HtCall sh ch ∧
    sf+sh+8≤CYCLE_LIMIT ∧ cf+ch+8≤566600


end ShrincsGolfCandidate.Caps2833.Verify.Endpoint
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Endpoint
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec F5Caps2833
open ShrincsGolfCandidate.F5_2871.Spec ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem execution (calls:Calls) (msg:Message) (pk:PublicKey) (raw:Wire.Raw) :
   ExecSim (fun e ok blocks _=>e.exit=(if ok then .success else .failure) ∧ e.cycles≤566600 ∧ e.compressions=blocks)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify (msg,pk,raw)))
    (OracleProgram.program pk msg raw) := by
   obtain ⟨sf,cf,sh,ch,forest,ht,fuel,cycles⟩:=calls.witnesses
   have toExit:=Caller.from_entry msg pk raw sf cf sh ch forest ht
   have past:=toExit.then_steps (f:=Entry.halt) (fun u _ _ h _=>Entry.halt_steps u h.1)
   apply past.halt (by omega)
   rintro t ok cost ⟨u,sub,⟨pc,answer,lim⟩,_,rfl,rfl⟩ _
   refine ⟨Entry.exit_fetch (Entry.halt u) rfl,rfl,?_,?_,rfl⟩
   · change (if u.getReg .x10=0 then Exit.success else .failure)=_
     cases ok <;>simp_all
   · change sub.cycles+1+1≤566600;omega

theorem output (calls:Calls) (msg:Message) (pk:PublicKey) (raw:Wire.Raw) (h:Hash) :
    (evalWithAnswerFn h (submission.run .verify (msg,pk,raw))).output=
      (if Logical.verify h pk msg raw then some () else none) := by
    have result:=(execution calls msg pk raw).eval h
    have program:=eval_run_output submission .verify (msg,pk,raw) h
    rw [show submission.image .verify=verifyImage from rfl] at program
    rw [program]
    dsimp only
    rw [result.1,OracleProgram.verify_eval]
    cases Logical.verify h pk msg raw <;>rfl

theorem counts (calls:Calls) (msg:Message) (pk:PublicKey) (raw:Wire.Raw) (h:Hash) :
    (evalWithAnswerFn h (submission.run .verify (msg,pk,raw))).compressions≤2323 ∧
    (evalWithAnswerFn h (submission.run .verify (msg,pk,raw))).cycles≤566600 ∧
    hashCalls h (submission.run .verify (msg,pk,raw))=hashCalls h (OracleProgram.program pk msg raw) := by
    have run:=execution calls msg pk raw
    have cost:=run.eval h
    have cb:=eval_run_compressions submission .verify (msg,pk,raw) h
    have ct:=eval_run_cycles submission .verify (msg,pk,raw) h
    have cq:=hashCalls_run submission .verify (msg,pk,raw) h
    rw [show submission.image .verify=verifyImage from rfl] at cb ct cq
    exact ⟨le_of_eq_of_le (cb.trans cost.2.2) (OracleProgram.blocks h pk msg raw),
      le_of_eq_of_le ct cost.2.1,cq.trans (run.hashCalls_eq h)⟩

theorem queries (calls:Calls) (msg:Message) (pk:PublicKey) (raw:Wire.Raw) :
    AllQueriesBounded (submission.run .verify (msg,pk,raw)) := by
    apply allQueriesBounded_run
    rw [show submission.image .verify=verifyImage from rfl]
    apply (execution calls msg pk raw).allQueriesBounded
    unfold OracleProgram.program
    apply allQueriesBounded_bind (QuerySizes.forest msg raw)
    intro outcome
    cases outcome with
    | none=>exact trivial
    | some v=>
      apply allQueriesBounded_bind (QuerySizes.ht _ _ _)
      intro root;cases root <;>exact trivial

#check output
#check counts
#check queries
end ShrincsGolfCandidate.Caps2833.Verify.Endpoint
end
