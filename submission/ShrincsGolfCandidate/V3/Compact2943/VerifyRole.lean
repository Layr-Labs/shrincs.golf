import ShrincsGolfCandidate.V3.Compact2943.VerifyPrefixModel
import ShrincsGolfCandidate.V3.Compact2943.VerifyTight
import ShrincsGolfCandidate.V3.Compact2943.VerifyTransfer
import ShrincsGolfCandidate.V3.Compact2943.Tape
import ShrincsGolfCandidate.V3.Compact2943.Ideal

namespace ShrincsGolfCandidate.V3.Compact2943.VerifyRole
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon VerifyRun
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def model (answer : RvCommon.Tape) (m : Message) (pk : PublicKey) (s : Wire.Short) : VerifyModel :=
  let (raw,n) := VerifyPrefix.recoverOn answer 0 m s
  match raw with
  | none => ⟨false,n,n⟩
  | some w =>
    let v := verifyOn (fun j => answer (n+j)) m pk (Spec.decodeSig w)
    ⟨v.accepted,n+v.calls,n+v.comps⟩

structure Ended (t : MachineState) (ok : Bool) : Prop where
  halt : fetch VerifyImage.image t = some (.base .ECALL)
  service : t.getReg .x5=1
  code : t.getReg .x10= if ok then 0 else 1

theorem path (pre : VerifyPrefix.Contract) (ans : RvCommon.Tape) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    let v := model ans m pk s
    ∃ k c t, k≤151100 ∧ c+1≤544400 ∧ v.comps≤2413 ∧
      Trace VerifyImage.image ans 0 (initialState VerifyImage.submission .verify (m,pk,s)) k c v.comps v.calls t ∧
      Ended t v.accepted := by
  obtain ⟨a,d,u,ha,hd,hu,first,post⟩ := pre ans 0 m pk s
  generalize he : VerifyPrefix.recoverOn ans 0 m s = z at hu first post
  rcases z with ⟨r,n⟩
  simp only [model,he]
  cases r with
  | none =>
    obtain ⟨h1,h2,h3⟩ := post
    exact ⟨a,d,u,by omega,by omega,by exact le_trans hu (by decide),first,h1,h2,h3⟩
  | some w =>
    have eq : u=VerifyFirst.afterLui (VerifyInput.loaded m pk w) := post
    subst u
    obtain ⟨k,c,t,hk,hc,old,closed⟩ := VerifyTight.verify_fromLui (fun j => ans (n+j)) m pk w
    have gp : VerifyTransfer.Good (VerifyFirst.afterLui (VerifyInput.loaded m pk w)) := by
      refine ⟨by change (0x1004 : Word) ≠ 0x1000; decide, ?_, ?_⟩
      · unfold VerifyTransfer.goodLink VerifyFirst.afterLui
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          VerifyInput.loaded_reg m pk w .x1 (by decide)]
        decide
      · unfold VerifyTransfer.goodLink VerifyFirst.afterLui
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          VerifyInput.loaded_reg m pk w .x4 (by decide)]
        decide
    obtain ⟨new,good⟩ := VerifyTransfer.trace old gp
    have after := Tape.shift ans n new
    simp only [Nat.add_zero] at after
    change n≤7 at hu
    have limit := VerifyTight.comps (fun j => ans (n+j)) m pk (Spec.decodeSig w)
    refine ⟨k+a,d+c,t,by omega,by omega,(show n+(verifyOn (fun j => ans (n+j)) m pk (Spec.decodeSig w)).comps≤2413 by omega),first.trans ?_,?_⟩
    · simpa only [Nat.zero_add] using after
    · exact ⟨VerifyTransfer.fetch_tail good.1 closed.ecall,closed.service,closed.code⟩

theorem bounded (pre : VerifyPrefix.Contract) (input : Input VerifyImage.submission.sizes .verify) :
    Spec.AllQueriesBounded (VerifyImage.submission.run .verify input) := by
  rcases input with ⟨m,pk,s⟩
  apply Spec.allQueriesBounded_bind
  · apply allQueriesBounded_of_tapes _ 0
    intro ans
    obtain ⟨k,c,t,hk,_,_,p,e⟩ := path pre ans m pk s
    let fuel := CYCLE_LIMIT-k-1
    have tot : fuel+1+k=CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT;omega
    have tail := execute_halt fuel e.halt e.service
    have last : boundedOn (execute VerifyImage.image (fuel+1) t) ans
        (0+(model ans m pk s).calls) = true := by rw [tail];rfl
    exact tot ▸ p.boundedOn (fuel+1) last
  · intro _;exact Spec.allQueriesBounded_pure _

theorem evaluated (pre : VerifyPrefix.Contract) (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    let v := model (fun _ => h) m pk s
    let r := VerifyImage.submission.run .verify (m,pk,s)
    (evalWithAnswerFn h r).output = (if v.accepted then some () else none) ∧
    (evalWithAnswerFn h r).cycles ≤ 544400 ∧ (evalWithAnswerFn h r).compressions ≤ 2413 ∧
    Spec.hashCalls h r = v.calls := by
  intro v r
  obtain ⟨k,c,t,hk,hc,hb,p,endState⟩ := path pre (fun _ => h) m pk s
  let fuel := CYCLE_LIMIT-k-1
  have tot : fuel+1+k=CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT;omega
  have e := p.evaluate (fuel+1)
  rw [tot,execute_halt fuel endState.halt endState.service] at e
  change evalWithAnswerFn h (execute (VerifyImage.submission.image .verify) CYCLE_LIMIT
      (initialState VerifyImage.submission .verify (m,pk,s))) = _ ∧
    Spec.hashCalls h (execute (VerifyImage.submission.image .verify) CYCLE_LIMIT
      (initialState VerifyImage.submission .verify (m,pk,s))) = _ at e
  unfold r Submission.run
  simp only [evalWithAnswerFn_bind,Spec.hashCalls_bind,e.1,e.2,evalWithAnswerFn_pure,Spec.hashCalls_pure,Nat.add_zero]
  change (if (if t.getReg .x10=0 then Riscv.Exit.success else .failure)=.success then some () else none) =
      (if v.accepted then some () else none) ∧ _ ∧ _ ∧ _
  constructor
  · rw [endState.code]
    change (if (if (if v.accepted then (0 : Word) else 1)=0 then Riscv.Exit.success else .failure)=.success then some () else none) = _
    cases v.accepted <;> rfl
  · exact ⟨hc,hb,rfl⟩


theorem model_const (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    let v := model (fun _ => h) m pk s
    (if v.accepted then some () else none) = evalWithAnswerFn h (Ideal.programs .verify (m,pk,s)) ∧
    v.calls = Table.calls h (Ideal.programs .verify (m,pk,s)) := by
  intro v
  obtain ⟨out,cost⟩ := VerifyPrefix.constant h 0 m s
  rw [Ideal.verify,Ideal.verify_calls,← out,← cost]
  generalize eq : VerifyPrefix.recoverOn (fun _ => h) 0 m s = x
  rcases x with ⟨r,n⟩
  cases r with
  | none => simp [v,model,eq]
  | some w =>
    have correct := (VerifyRun.verifyOn_const h m pk (Spec.decodeSig w)).1
    have hc := VerifyTight.baselineCalls h m pk w
    simp only [v,model,eq,Option.bind_some,Option.elim_some]
    rw [VerifyRun.output_eq,correct,hc]
    exact ⟨rfl,rfl⟩

theorem output (pre : VerifyPrefix.Contract) (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    (evalWithAnswerFn h (VerifyImage.submission.run .verify (m,pk,s))).output =
      evalWithAnswerFn h (Ideal.programs .verify (m,pk,s)) :=
  (evaluated pre h m pk s).1.trans (model_const h m pk s).1

theorem calls (pre : VerifyPrefix.Contract) (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    Table.calls h (Ideal.programs .verify (m,pk,s)) ≤
      Table.calls h (VerifyImage.submission.run .verify (m,pk,s)) :=
  le_of_eq (((model_const h m pk s).2.symm).trans (evaluated pre h m pk s).2.2.2.symm)

end ShrincsGolfCandidate.V3.Compact2943.VerifyRole
