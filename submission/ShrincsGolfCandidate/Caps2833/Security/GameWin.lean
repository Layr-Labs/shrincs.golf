import ShrincsGolfCandidate.Caps2833.Security.GameLog

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.GameLog
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer F5Caps2833
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
noncomputable section

/-- All receipts come from the same physically keyed signer and the same public hash.
The submitted pair is fresh even when the message was previously requested.
The public key checked at the end is the one generated before interaction. -/
theorem winning_trace (h:Hash) (bill:Bills) (a:Adversary sizes) (sk:SecretKey) (u q:Nat)
    (run:(true,q)∈support ((specGameWithKey h (entries h bill) a sk).run u)) :
    ∃ (f:Forgery sizes) (log:SigningLog sizes) (d:Forest.Decoded) (m:Wire.Material) (root:BitVec 256),
       honestLog h sk log ∧ log.WithinLifetime ∧ ¬log.Contains f.message f.signature ∧
       Forest.decode (h (Forest.hmsgQuery m.salt f.message))=some d ∧
       Wire.decode d.route f.signature=some m ∧
       Logical.htVerify h d.position (Forest.verify h d (Logical.forestNodes d.route m))
         (Logical.htNodes d.route m)=some root ∧
       BitVec.ofNat 128 (Logical.project 112 root)=Logical.keygen h sk := by
   let pk:=Logical.keygen h sk
   let e:=entries h bill
   simp only [specGameWithKey,StateT.run_bind,entry_run,entries,pure_bind] at run
   rw [mem_support_bind_iff] at run
   obtain ⟨⟨⟨fin,log⟩,n⟩,trace,tail⟩:=run
   have hl:=all_signatures h bill sk (a (Logical.keygen h sk)) _ _ trace
   cases fin with
   | none=>simp at tail
   | some f=>
      simp only [StateT.run_bind,entry_run,entries,e,pure_bind,StateT.run_pure,mem_support_pure_iff] at tail
      have flag:=congrArg Prod.fst tail
      change true=(decide log.WithinLifetime && ((if Logical.verify h pk f.message f.signature then some () else none).isSome &&
          decide (¬log.Contains f.message f.signature))) at flag
      cases ok : Logical.verify h pk f.message f.signature <;> simp [ok] at flag
      obtain ⟨d,m,r,hd,hm,ht,hk⟩:=ByteBinding.accepted ok
      exact ⟨f,log,d,m,r,hl,flag.1,(by simpa [SigningLog.Contains] using flag.2),hd,hm,ht,hk⟩

#print axioms winning_trace
end
end ShrincsGolfCandidate.Caps2833.Security.GameLog
