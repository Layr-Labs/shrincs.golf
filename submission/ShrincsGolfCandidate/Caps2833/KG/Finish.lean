import ShrincsGolfCandidate.Caps2833.KG.CohortHeaderCode
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafSpills
import ShrincsGolfCandidate.Caps2833.KG.Call
import ShrincsGolfCandidate.Caps2833.TreeBounded
import ShrincsGolfCandidate.Caps2833.TreeCharges
import ShrincsGolfCandidate.Caps2833.Signer.ActiveSites

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.Finish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block Verify.Projection
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def sp : Word := 0xdfffd0#64
def proj (s : MachineState) := b1068 (b1038 s)
def stored (s : MachineState) := b1074 (proj s)
def exitState (s : MachineState) := b100c (b1084 (stored s))

private theorem stores (s : MachineState) (stack : s.getReg .x2=sp) (raw : BitVec 256)
  (m0 : s.getMem (sp+8)=wordAt raw 0) (m1 : s.getMem (sp+16)=wordAt raw 1)
  (m2 : s.getMem (sp+24)=wordAt raw 2) (m3 : s.getMem (sp+32)=wordAt raw 3) :
  (exitState s).getMem 32=wordAt raw 0 ∧ (exitState s).getMem 40=Signer.Digest.packedHi raw := by
  have p := show (proj s).getReg .x12 = rv64_remu
      (rv64_remu (s.getMem (s.getReg .x2+32)) 36079#64 * 22193#64 +
       rv64_remu (s.getMem (s.getReg .x2+24)) 36079#64) 36079#64 from rfl
  have h : (exitState s).getMem 40 = (((proj s).getReg .x12 <<< 48) |||
        ((s.getMem (s.getReg .x2+16) <<< 16) >>> 16)) := by rfl
  refine ⟨?_,?_⟩
  · change s.getMem (s.getReg .x2+8)=_;rw [stack,m0]
  · rw [h,p,stack,m3,m2,m1,BitVec.add_comm];rfl

private theorem read_key (s : MachineState) (raw : BitVec 256)
  (low : s.getMem 32=wordAt raw 0) (high : s.getMem 40=Signer.Digest.packedHi raw) :
  readOutput submission.sizes submission.layout .keygen s = BitVec.ofNat 128 (Logical.project 112 raw) := by
  change readBuffer s (32#64).toNat (8*2) = _
  rw [readBuffer_eq_packWords s (32#64) 2 (by decide) (by decide)]
  unfold ShrincsGolfCandidate.F5_2871.Requests.packWords
  rw [←Signer.Digest.packed_value raw]
  apply congrArg (BitVec.ofNat 128)
  have lo : s.getMem 32#64=wordAt raw 0 :=low
  have hi : s.getMem 40#64=Signer.Digest.packedHi raw :=high
  simp [Fin.sum_univ_succ,lo,hi,Nat.mul_comm]

theorem exit (s : MachineState) (raw : BitVec 256) (pc : s.pc=0x1038#64) (stack : s.getReg .x2=sp)
  (ra : s.getMem (sp+40)=0x100c#64)
  (m0 : s.getMem (sp+8)=wordAt raw 0) (m1 : s.getMem (sp+16)=wordAt raw 1)
  (m2 : s.getMem (sp+24)=wordAt raw 2) (m3 : s.getMem (sp+32)=wordAt raw 3) :
  ∃ t,Steps keygenImage s 24 36 t ∧ fetch keygenImage t=some (.base .ECALL) ∧
  t.getReg .x5=1 ∧ t.getReg .x10=0 ∧
  readOutput submission.sizes submission.layout .keygen t=BitVec.ofNat 128 (Logical.project 112 raw) := by
  have a:=b1038_steps s pc (by simp [Result.obligs,Oblig.all,b1038Sym.res,Oblig.holds,Addr.eval,E.eval,stack,sp] <;> decide)
  have b:=b1068_steps (b1038 s) rfl (by trivial)
  have c:=b1074_steps (proj s) rfl (by simp [Result.obligs,Oblig.all,b1074Sym.res,Oblig.holds,Addr.eval,E.eval] <;> decide)
  have hs : (stored s).getReg .x2=sp := (show (stored s).getReg .x2=s.getReg .x2 from rfl).trans stack
  have d:=b1084_steps (stored s) rfl (by simp [Result.obligs,Oblig.all,b1084Sym.res,Oblig.holds,Addr.eval,E.eval,hs,sp] <;> decide)
  have saved : (stored s).getMem (sp+(40#64))=0x100c#64 := ra
  have pc' : (b1084 (stored s)).pc=0x100c#64 := by
    change ((stored s).getMem ((stored s).getReg .x2+40#64) &&& 0xfffffffffffffffe#64)=_
    rw [hs,saved];rfl
  have e:=b100c_steps (b1084 (stored s)) pc' (by trivial)
  have out := stores s stack raw m0 m1 m2 m3
  exact ⟨exitState s,(((a.trans b).trans c).trans d).trans e,b1010_fetch _ rfl,rfl,rfl,read_key _ _ out.1 out.2⟩

#print axioms exit
end ShrincsGolfCandidate.Caps2833.KG.Finish
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.KG.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871
open Signer Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

structure Returned (s : MachineState) (raw : BitVec 256) : Prop where
  pc : s.pc=0x1038#64
  stack : s.getReg .x2=Finish.sp
  returnPC : s.getMem (Finish.sp+40)=0x100c#64
  d0 : s.getMem (Finish.sp+8)=wordAt raw 0
  d1 : s.getMem (Finish.sp+16)=wordAt raw 1
  d2 : s.getMem (Finish.sp+24)=wordAt raw 2
  d3 : s.getMem (Finish.sp+32)=wordAt raw 3

def PhysicalTree (sk : SecretKey) : Prop :=
  ∃ fuel,fuel+37≤CYCLE_LIMIT ∧
    SimRun keygenImage (Call.entered sk) (treeProgram sk false 3 0 none) fuel
      (fun t x c=>Returned t x.root ∧ c.cycles+50<CYCLE_LIMIT)

def Output (e : Execution) (x : TreeResult) (n _calls : Nat) : Prop :=
  e.exit=.success ∧ readOutput submission.sizes submission.layout .keygen e.state=BitVec.ofNat 128 (Logical.project 112 x.root) ∧
  e.compressions=n ∧ e.cycles<CYCLE_LIMIT

theorem execution (sk : SecretKey) (physical : PhysicalTree sk) :
   ExecSim Output (Riscv.execute keygenImage CYCLE_LIMIT (KeygenState.start sk)) (treeProgram sk false 3 0 none) := by
   obtain ⟨fuel,room,run⟩:=physical
   have body:=SimRun.steps_then (Call.entry sk).1 run
   have done : SimRun keygenImage (KeygenState.start sk) (treeProgram sk false 3 0 none) (12+fuel+24)
     (fun t x c=>fetch keygenImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=0 ∧
       readOutput submission.sizes submission.layout .keygen t=BitVec.ofNat 128 (Logical.project 112 x.root) ∧ c.cycles+1<CYCLE_LIMIT) := by
     apply body.then_steps_var (M:=24)
     rintro s x c ⟨c',⟨out,cost⟩,_,rfl⟩ _
     obtain ⟨t,run,halt,success,rc,read⟩:=Finish.exit s x.root out.pc out.stack out.returnPC out.d0 out.d1 out.d2 out.d3
     refine ⟨24,36,t,le_rfl,run,halt,success,rc,read,?_⟩
     simp only [ExecCost.add];omega
   apply done.halt (by omega)
   rintro t x c ⟨fetch,halt,rc,read,cost⟩ _
   exact ⟨fetch,halt,by simp [Output,rc,read,cost] <;> rfl⟩

private theorem eval_run_output (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).output =
      let e := evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
      if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem output (sk : SecretKey) (physical : PhysicalTree sk) (h : Hash) :
  (evalWithAnswerFn h (submission.run .keygen sk)).output=some (Logical.keygen h sk) := by
  obtain ⟨exit,read,_,_⟩:=(execution sk physical).eval h
  have eq:=eval_run_output submission .keygen sk h
  change _ = (if (evalWithAnswerFn h (Riscv.execute keygenImage CYCLE_LIMIT (KeygenState.start sk))).exit = .success
      then some (readOutput submission.sizes submission.layout .keygen (evalWithAnswerFn h (Riscv.execute keygenImage CYCLE_LIMIT (KeygenState.start sk))).state) else none) at eq
  rw [eq,if_pos exit,read,Signer.keygen_eval] <;> rfl

theorem blocks (sk : SecretKey) (physical : PhysicalTree sk) (h : Hash) :
  (evalWithAnswerFn h (submission.run .keygen sk)).compressions=395087 := by
  have e:=(execution sk physical).eval h
  unfold Submission.run;simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  exact e.2.2.1.trans (TreeCharges.keygen_cost h sk).2

theorem calls (sk : SecretKey) (physical : PhysicalTree sk) (h : Hash) :
  Spec.hashCalls h (submission.run .keygen sk)=393497 := by
  unfold Submission.run;rw [hashCalls_bind];simp only [hashCalls_pure,Nat.add_zero]
  exact ((execution sk physical).hashCalls_eq h).trans (TreeCharges.keygen_cost h sk).1

theorem bounded (sk : SecretKey) (physical : PhysicalTree sk) : Spec.AllQueriesBounded (submission.run .keygen sk) := by
  unfold Submission.run;apply Spec.allQueriesBounded_bind _ (fun _=>Spec.allQueriesBounded_pure _)
  exact (execution sk physical).allQueriesBounded (TreeBounded.tree ..)

#print axioms execution
end ShrincsGolfCandidate.Caps2833.KG.Terminal
end
end
