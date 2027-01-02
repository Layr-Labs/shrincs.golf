-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolf.Statements
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FrozenTrust
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
section
namespace A156.Yukon
open A156.Flow A156.Trace A156.Paid A156.Port
open ShrincsGolf OracleComp
variable {A B : Type}
def plan (p : OracleComp HashSpec A) : Job A :=
 OracleComp.construct (fun a=>Plan.done a) (fun q _ k=>Plan.ask q k) p
theorem pure_plan (x : A) : plan (pure x) = .done x:=rfl
theorem step_plan (q : Query) (k : BitVec 256→ OracleComp HashSpec A) :
  plan ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
  .ask q (fun a=>plan (k a)):=rfl
theorem plan_bind (p : OracleComp HashSpec A) (k : A→ OracleComp HashSpec B) :
  plan (p >>= k)=link (plan p) (fun a=>plan (k a)):=by
 induction p using OracleComp.inductionOn with
 | pure a=>rw [pure_bind,pure_plan,link]
 | query_bind q f ih =>
  rw [bind_assoc,step_plan,step_plan,link]
  exact congrArg (Plan.ask q) (funext ih)
theorem result (h : Hash) (p : OracleComp HashSpec A) :
  (play h (plan p)).2=evalWithAnswerFn h p:=by
 induction p using OracleComp.inductionOn with
 | pure a=>rfl
 | query_bind q k ih =>
  rw [step_plan,play,evalWithAnswerFn_bind]
  exact ih (h q)
def oracle : Job A→ OracleComp HashSpec A
 | .done a=>pure a
 | .ask q k=>(liftM (HashSpec.query q) : OracleComp HashSpec _) >>= fun a=>oracle (k a)
theorem plan_oracle (p : Job A) : plan (oracle p)=p:=by
 induction p with
 | done a=>rfl
 | ask q k ih =>
  rw [oracle,step_plan]
  exact congrArg (Plan.ask q) (funext ih)
theorem plan_map (p : OracleComp HashSpec A) (f : A→ B) :
  plan (f <$> p)=link (plan p) (fun a => .done (f a)):=by
 rw [map_eq_bind_pure_comp,plan_bind]
 rfl
def log (h : Hash) (p : OracleComp HashSpec A) : Log:=(play h (plan p)).1
theorem log_pure (h : Hash) (v : A) : log h (pure v)=[]:=rfl
theorem log_query (h : Hash) (q : Query) (k : BitVec 256→ OracleComp HashSpec A) :
  log h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
  (q,h q) :: log h (k (h q)):=rfl
theorem log_bind (h : Hash) (p : OracleComp HashSpec A) (k : A→ OracleComp HashSpec B) :
  log h (p >>= k)=log h p ++ log h (k (evalWithAnswerFn h p)):=by
 simp only [log,plan_bind,play_link,result]
theorem log_map (h : Hash) (p : OracleComp HashSpec A) (f : A→ B) :
  log h (f <$> p)=log h p:=by
 simp only [log,plan_map,play_link,play,List.append_nil]
end A156.Yukon
end
section
namespace A156.Yukon
open A156.Flow A156.Trace A156.Paid A156.Port
open ShrincsGolf OracleComp
open RiscvZkvm.Rv64
def Measured (h : Hash) (p : OracleComp HashSpec Riscv.Execution) : Prop :=
 let v:=evalWithAnswerFn h p
 v.compressions=blocks (log h p)∧130 * v.compressions ≤ v.cycles
theorem stopped (h : Hash) (e : Riscv.Exit) (s : MachineState) (c : Nat) :
  Measured h (pure ⟨e,s,c,0⟩):=by
 simp [Measured,log_pure,blocks]
theorem ordinary (h : Hash) (p : OracleComp HashSpec Riscv.Execution) (cost : Nat)
  (ok : Measured h p) : Measured h (p >>= fun v=>pure (v.charge cost 0)):=by
 simp only [Measured,log_bind,log_pure,List.append_nil,evalWithAnswerFn_bind,
  evalWithAnswerFn_pure,Riscv.Execution.charge,Nat.zero_add]
 exact ⟨ok.1,Nat.le_trans ok.2 (Nat.le_add_left _ _)⟩
theorem paid_hash (h : Hash) (q : Query)
   (p : BitVec 256→ OracleComp HashSpec Riscv.Execution) (ok : Measured h (p (h q))) :
   Measured h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= fun a =>
     p a >>= fun v=>pure (v.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks)):=by
 have run {A : Type} (k : BitVec 256→ OracleComp HashSpec A) :
     evalWithAnswerFn h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
       evalWithAnswerFn h (k (h q)):=by rw [evalWithAnswerFn_bind]; rfl
 unfold Measured
 rw [run,log_query,log_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
 simp only [Riscv.Execution.charge,log_pure,List.append_nil]
 constructor
 · rw [ok.1]
   simp only [Query.blocks,blocks,List.map_cons,List.sum_cons]
 · rw [Nat.mul_add]
   exact Nat.add_le_add_left ok.2 _
theorem interpreter (h : Hash) (image : Riscv.Image) (steps : Nat) (s : MachineState) :
   Measured h (Riscv.execute image steps s):=by
 induction steps generalizing s with
 | zero=>rw [Riscv.execute]; apply stopped
 | succ n ih =>
   rw [Riscv.execute]
   split
   · apply stopped
   · split
     · exact paid_hash h (Riscv.hashInput s)
         (fun a=>Riscv.execute image n (Riscv.writeHash s a)) (ih _)
     · split <;> apply stopped
   · split
     · apply stopped
     · exact ordinary h _ _ (ih _)
theorem run_priced (sub : Submission) (h : Hash) (p : Program) (x : Input sub.sizes p) :
  let r:=evalWithAnswerFn h (sub.run p x)
  r.compressions=blocks (log h (sub.run p x))∧130 * r.compressions ≤ r.cycles:=by
 have proof:=interpreter h (sub.image p) CYCLE_LIMIT (initialState sub p x)
 simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
  log_bind,log_pure,List.append_nil]
 exact proof
end A156.Yukon
end
section
namespace A156.Yukon
open A156.Flow A156.Trace A156.Paid A156.Port
open ShrincsGolf OracleComp
abbrev exactSizes : Sizes:=⟨2745⟩
structure Implementation where
 layout : Layout
 image : Program→ Riscv.Image
def submitted (i : Implementation) : Submission:=⟨exactSizes,i.layout,i.image⟩
def tag : Request→ Program
 | .keygen _ => .keygen
 | .sign .. => .sign
 | .verify .. => .verify
def argument : (r : Request)→ Input exactSizes (tag r)
 | .keygen sk=>sk
 | .sign sk m=>(sk,m)
 | .verify m pk sig=>(m,pk,sig)
def returned : (r : Request)→ ShrincsGolf.Output exactSizes (tag r)→ Port.Output r
 | .keygen _,x=>x
 | .sign ..,x=>x
 | .verify ..,x=>x
attribute [local irreducible] bytes
def machineRun (i : Implementation) (r : Request) :
  OracleComp HashSpec (RunResult (ShrincsGolf.Output exactSizes (tag r))) :=
 (submitted i).run (tag r) (argument r)
def view (r : Request) (x : RunResult (ShrincsGolf.Output exactSizes (tag r))) :
  Port.Result (Port.Output r) :=
 ⟨x.output.map (returned r),x.cycles,x.compressions⟩
def implementation (i : Implementation) : Port.Execution :=
 fun r=>plan (view r <$> machineRun i r)
theorem run_log (i : Implementation) (h : Hash) (r : Request) :
  reads (implementation i) h r=log h (machineRun i r) :=
 log_map h (machineRun i r) (view r)
theorem run_result (i : Implementation) (h : Hash) (r : Request) :
  outcome (implementation i) h r=view r (evalWithAnswerFn h (machineRun i r)):=by
 rw [Port.outcome,implementation,result,evalWithAnswerFn_map]
def Matches (i : Implementation) : Prop :=
 ∀ (h : Hash) (r : Request),
  (log h (machineRun i r),(evalWithAnswerFn h (machineRun i r)).output.map (returned r)) =
   play h (reference r)
theorem to_refines {i : Implementation} (agree : Matches i) :
    Refines (implementation i):=by
  constructor
  · intro h r
    rw [run_log,run_result]
    exact agree h r
  · intro h r
    rw [run_log,run_result]
    exact (run_priced (submitted i) h (tag r) (argument r)).1
  · intro h r
    rw [run_result]
    exact (run_priced (submitted i) h (tag r) (argument r)).2
end A156.Yukon
end
section
namespace A156.Yukon
open A156.Flow A156.Trace A156.Paid A156.Port
open ShrincsGolf OracleComp
def check (i : Implementation) (h : Hash) (m : ShrincsGolf.Message) (pk : Key) (s : Signature) :=
 evalWithAnswerFn h (machineRun i (.verify m pk s))
def nonHash (r : RunResult Unit):=r.cycles - ORACLE_QUERY_RISCV_CYCLES * r.compressions
def Fits (i : Implementation) (c : Nat) : Prop :=
 ∀ (h : Hash) (m : ShrincsGolf.Message) (pk : Key) (s : Signature),
  let n:=blocks (play h (reference (.verify m pk s))).1
  nonHash (check i h m pk s) + 130 * n ≤ c
variable {i : Implementation}
theorem verify_charges (ok : Matches i) (h : Hash) (m : ShrincsGolf.Message) (pk : Key) (s : Signature) :
  (log h (machineRun i (.verify m pk s))).length ≤ 2251 ∧
  (check i h m pk s).compressions ≤ 2251:=by
 have cap:=verify_ceiling h pk m s
 have logEq:=log_eq (to_refines ok) h (.verify m pk s)
 rw [run_log] at logEq
 have comp:=compressed (to_refines ok) h (.verify m pk s)
 rw [run_result] at comp
 rw [logEq]
 exact ⟨cap.1,comp.trans_le cap.2⟩
theorem compression_limit (ok : Matches i) :
  (submitted i).VerificationCompressionLimit:=by
 intro h x
 have le:=(verify_charges ok h x.1 x.2.1 x.2.2).2
 change 5024 * (check i h x.1 x.2.1 x.2.2).compressions ≤ 4121 * 2745
 omega
end A156.Yukon
end
section
namespace A156.Yukon
open A156.Flow A156.Trace A156.Paid A156.Port
open ShrincsGolf OracleComp
abbrev Msg:=ShrincsGolf.Message
def asBill (v : HonestResult) : Bill :=
 ⟨v.success,v.compressions .keygen,v.compressions .sign,v.compressions .verify⟩
theorem resume {A : Type} (i : Implementation) (h : Hash)
    (r : Request) (k : Visible r→ Session A) :
    (play h (simulate (implementation i) (.invoke r k))).2 =
      let v:=evalWithAnswerFn h (machineRun i r)
      (play h (simulate (implementation i) (k (v.output.map (returned r),v.compressions)))).2:=by
  rw [simulate,play_link]
  simp only [observe,play_link,play]
  have eq:=run_result i h r
  unfold Port.outcome at eq
  rw [eq]
  rfl
theorem finish_session {A : Type} (i : Implementation) (h : Hash) (a : A) :
    (play h (simulate (implementation i) (.finish a))).2=a:=rfl
theorem start (i : Implementation) (h : Hash) (sk : SecretKey) (m : Msg) :
  bill (implementation i) h sk m =
  let v:=evalWithAnswerFn h ((submitted i).run .keygen sk)
  (play h (simulate (implementation i) (Port.keyed sk m v.compressions v.output))).2:=by
 rw [bill,Port.honest,resume]
 have f : returned (.keygen sk)=id:=rfl
 erw [f,Option.map_id]
 rfl
theorem after_key (i : Implementation) (h : Hash) (sk : SecretKey) (m : Msg) (n : Nat) (pk : Key) :
  (play h (simulate (implementation i) (Port.keyed sk m n (some pk)))).2 =
  let v:=evalWithAnswerFn h ((submitted i).run .sign (sk,m))
  (play h (simulate (implementation i) (Port.signed m pk n v.compressions v.output))).2:=by
 rw [Port.keyed,resume]
 have f : returned (.sign sk m)=id:=rfl
 erw [f,Option.map_id]
 rfl
theorem after_sign (i : Implementation) (h : Hash) (m : Msg) (pk : Key) (n c : Nat) (s : Signature) :
  (play h (simulate (implementation i) (Port.signed m pk n c (some s)))).2 =
  let v:=evalWithAnswerFn h ((submitted i).run .verify (m,pk,s))
  Bill.mk v.output.isSome n c v.compressions:=by
 rw [Port.signed,resume]
 dsimp only
 erw [finish_session,Option.isSome_map]
 rfl
theorem actual_bill (i : Implementation) (h : Hash) (sk : SecretKey) (m : Msg) :
  asBill (evalWithAnswerFn h ((submitted i).honest sk m)) =
   bill (implementation i) h sk m:=by
 unfold Submission.honest
 rw [evalWithAnswerFn_bind,start]
 dsimp only
 generalize evalWithAnswerFn h ((submitted i).run .keygen sk)=g
 cases gen : g.output with
 | none=>simp [Port.keyed,finish_session,asBill]
 | some pk =>
  erw [after_key]
  simp only [evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h ((submitted i).run .sign (sk,m))=s
  cases sig : s.output with
  | none=>simp [Port.signed,finish_session,asBill]
  | some v =>
   erw [after_sign]
   simp [asBill]
end A156.Yukon
end
section
namespace A156.Yukon
open A156.Flow A156.Trace A156.Paid A156.Port
open ShrincsGolf OracleComp
open A156.Frozen
attribute [local irreducible] Wire.pack play verify verifier generate signFull
def loop (sub : Submission) (sk : SecretKey) (ms : List Msg) (b : Bool) : OracleComp HashSpec Bool :=
 forIn ms b fun m acc=>do
  let v ← sub.honest sk m
  pure (ForInStep.yield (acc && v.success))
theorem all_loop (sub : Submission) (sk : SecretKey) (h : Hash) (ms : List Msg) (b : Bool) :
  evalWithAnswerFn h (loop sub sk ms b)=true ↔
   b=true ∧ ∀ m ∈ ms,(evalWithAnswerFn h (sub.honest sk m)).success=true:=by
 induction ms generalizing b with
 | nil=>simp [loop]
 | cons m ms ih =>
  have step : evalWithAnswerFn h (loop sub sk (m::ms) b) =
    evalWithAnswerFn h (loop sub sk ms (b && (evalWithAnswerFn h (sub.honest sk m)).success)):=by
   unfold loop
   rw [List.forIn_cons]
   simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  rw [step,ih,Bool.and_eq_true,and_assoc]
  simp
theorem every (sub : Submission) (sk : SecretKey) (h : Hash) :
  evalWithAnswerFn h (sub.everyMessageSucceeds sk)=true ↔
   ∀ m,(evalWithAnswerFn h (sub.honest sk m)).success=true:=by
 simpa only [Submission.everyMessageSucceeds,bind_pure,loop,Finset.mem_toList,Finset.mem_univ,
  forall_const,true_and] using all_loop sub sk h Finset.univ.toList true
theorem all_transport {i : Implementation} (ok : Matches i) (sk : SecretKey) (h : Hash) :
    evalWithAnswerFn h ((submitted i).everyMessageSucceeds sk)=true ↔
      Shared.works Wire.pack sk verifier h:=by
  rw [every,← every_message (to_refines ok)]
  apply forall_congr'
  intro m
  rw [← actual_bill]
  rfl
theorem real_failure {i : Implementation} (ok : Matches i) (sk : SecretKey) (h : Hash) :
    evalWithAnswerFn h ((submitted i).everyMessageSucceeds sk)=false ↔
      Run.Missing (Shared.control Wire.pack) sk h:=by
  rw [← Shared.frozen_failure,← all_transport ok]
  simp
theorem real_cost {i : Implementation} (ok : Matches i) (sk : SecretKey) (h : Hash) (m : Msg) :
    let r:=evalWithAnswerFn h ((submitted i).honest sk m)
    r.success=(play h (signFull Wire.pack sk m)).2.isSome ∧
    r.compressions .keygen=blocks (play h (generate sk)).1 ∧
    r.compressions .sign=blocks (play h (signFull Wire.pack sk m)).1 ∧
    r.compressions .verify =
      if (play h (signFull Wire.pack sk m)).2.isSome then 2251 else 0:=by
  have t:=bill_exact (to_refines ok) h sk m
  dsimp only at t
  rw [← actual_bill] at t
  exact t
theorem on_supported_tables {i : Implementation} (ok : Matches i) (sk : SecretKey)
    (xs : List Window.World) :
    Frequency.mass xs (fun h=>evalWithAnswerFn h ((submitted i).everyMessageSucceeds sk)=false) =
      Frequency.mass xs (fun h => ¬ Shared.works Wire.pack sk verifier h):=by
  apply Frequency.mass_congr
  intro h
  rw [real_failure ok,Shared.frozen_failure]
end A156.Yukon
end

