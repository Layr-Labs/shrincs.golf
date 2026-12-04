import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointIdealBase
namespace ShrincsGolfCandidate.Sparse2928.JointIdeal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.Spec JointSecurity PublicSign PublicVerify
open V3.SecTransfer (calls)
open scoped ENNReal
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option exponentiation.threshold 520
attribute [local irreducible] PublicSign.sign PublicVerify.verify PublicKeygen.keygen
open private specHandlers from ShrincsGolfCandidate.V3.SecTransfer
noncomputable def genericPost {sz : Sizes} (e : SecTransfer.Entries sz) (pk : PublicKey)
    (x : Option (Forgery sz)) (u : Nat) (log : SigningLog sz) : ProbComp (Bool×Nat) :=
  match x with
  | none=> pure (false,0)
  | some f=>let z:=e .verify (f.message,pk,f.signature)
            pure (winningScore (decide log.WithinLifetime && (z.1.isSome && decide (¬log.Contains f.message f.signature)),u+z.2))

theorem genericScore {sz : Sizes} (h : Hash) (e : SecTransfer.Entries sz) (a : Adversary sz) (sk : SecretKey)
    (pk : PublicKey) (n : Nat) (key : e .keygen sk=(some pk,n)) :
    winningScore <$> (SecTransfer.specGameWithKey h e a sk).run 0 =
      ((simulateQ (specHandlers h e sk) (a pk)).run.run n >>= fun z=>genericPost e pk z.1.1 z.2 z.1.2) := by
  have k0 : (SecTransfer.entry e .keygen sk).run 0 = (pure (some pk,n) : ProbComp (Option PublicKey×Nat)) := by
    erw [SecTransfer.entry_run,key,Nat.zero_add]
    rfl
  simp only [SecTransfer.specGameWithKey,StateT.run_bind,map_bind]
  erw [k0,pure_bind]
  simp only [StateT.run_bind,map_bind]
  apply bind_congr
  rintro ⟨⟨none|f,log⟩,u⟩
  · simp only [StateT.run_pure,map_pure,genericPost,winningScore,Bool.false_eq_true,if_false]
  · simp only [StateT.run_bind,StateT.run_pure,map_bind]
    erw [SecTransfer.entry_run,pure_bind,map_pure]
    rfl
theorem publicScore (h : Hash) (sk : SecretKey) (a : V3Adversary) :
    winningScore <$> (SecTransfer.specGameWithKey h (JointSecurity.entries h) a sk).run 0 =
      ((simulateQ (specHandlers h (JointSecurity.entries h) sk) (a (run h (PublicKeygen.keygen sk)))).run.run 364031 >>= fun z=>
        verifyScore h (run h (PublicKeygen.keygen sk)) z.1.1 z.2 z.1.2) := by
  let pk:=run h (PublicKeygen.keygen sk)
  have e:=genericScore h (JointSecurity.entries h) a sk pk 364031 rfl
  refine e.trans ?_
  apply bind_congr
  rintro ⟨⟨none|f,log⟩,u⟩ <;> rfl
end ShrincsGolfCandidate.Sparse2928.JointIdeal
#print axioms ShrincsGolfCandidate.Sparse2928.JointIdeal.genericScore
#print axioms ShrincsGolfCandidate.Sparse2928.JointIdeal.publicScore
