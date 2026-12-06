import ShrincsGolfCandidate.Caps2833.Security.ByteBinding
import ShrincsGolfCandidate.F5_2871.SecTransfer

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Security.GameLog
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev sizes : Sizes := ⟨2833⟩
abbrev Bills := ∀ p : Program, Input sizes p→Nat
def entries (h:Hash) (bill:Bills) : Entries sizes
 | .keygen,sk=>(some (Logical.keygen h sk),bill .keygen sk)
 | .sign,(sk,m)=>(Logical.sign h sk m,bill .sign (sk,m))
 | .verify,(m,pk,b)=>(if Logical.verify h pk m b then some () else none,bill .verify (m,pk,b))

def honestLog (h:Hash) (sk:SecretKey) (log:SigningLog sizes) : Prop :=
  ∀e∈log,e.2=Logical.sign h sk e.1

open private specHandlers from ShrincsGolfCandidate.F5_2871.SecTransfer in
abbrev handlers (h:Hash) (bill:Bills) (sk:SecretKey) :=
  specHandlers h (entries h bill) sk

private theorem logging {ι : Type} {spec : OracleSpec ι} {m : Type→Type}
    [Monad m] [LawfulMonad m] (so:QueryImpl spec m) (q:spec.Domain) :
    (QueryImpl.withLogging so q).run=(fun a=>(a,[⟨q,a⟩])) <$> so q := by
   have liftRun (x:m (spec.Range q)) :
       (liftM x:WriterT (QueryLog spec) m _).run=(fun a=>(a,[])) <$> x:=rfl
   rw [QueryImpl.withLogging_apply,WriterT.run_bind,liftRun]
   simp only [WriterT.run_bind,WriterT.run_tell,WriterT.run_pure,map_eq_pure_bind,bind_assoc,pure_bind]
   rfl

theorem handler_log (h:Hash) (bill:Bills) (sk:SecretKey) (q:(World+SigningSpec sizes).Domain)
    (u:Nat) (z : ((World+SigningSpec sizes).Range q × SigningLog sizes)×Nat)
    (run:z∈support (((handlers h bill sk q).run).run u)) : honestLog h sk z.1.2 := by
   cases q with
   | inl w=>
      change z∈support (((fun a=>(a,([]:SigningLog sizes))) <$>
        fixedRun h (liftM (World.query w) : OracleComp World (World.Range w))).run u) at run
      rw [StateT.run_map,support_map] at run
      obtain ⟨⟨a,n⟩,_,rfl⟩:=run
      simp [honestLog]
   | inr m=>
      change z∈support (((QueryImpl.withLogging (spec:=SigningSpec sizes)
        (fun m=>entry (entries h bill) .sign (sk,m)) m).run).run u) at run
      rw [logging,StateT.run_map,entry_run,map_pure,mem_support_pure_iff] at run
      subst z
      simp [honestLog,entries]

theorem all_signatures {A:Type} (h:Hash) (bill:Bills) (sk:SecretKey)
    (p:OracleComp (World+SigningSpec sizes) A) (u:Nat) (z:(A×SigningLog sizes)×Nat)
    (run:z∈support (((simulateQ (handlers h bill sk) p).run).run u)) :
    honestLog h sk z.1.2 := by
   induction p using OracleComp.inductionOn generalizing u z with
   | pure x=>
      simp only [simulateQ_pure,WriterT.run_pure,StateT.run_pure,mem_support_pure_iff] at run
      subst z;simp [honestLog]
   | query_bind q k ih=>
      simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind,StateT.run_bind,mem_support_bind_iff] at run
      obtain ⟨⟨⟨a,l⟩,n⟩,head,tail⟩:=run
      rw [StateT.run_map,support_map] at tail
      obtain ⟨⟨⟨b,t⟩,n'⟩,rest,eq⟩:=tail
      subst z
      have ha:=handler_log h bill sk q u _ head
      have hb:=ih a n _ rest
      intro e mem
      exact (List.mem_append.mp mem).elim (fun m=>ha e m) (fun m=>hb e m)

#print axioms all_signatures
end
end ShrincsGolfCandidate.Caps2833.Security.GameLog
