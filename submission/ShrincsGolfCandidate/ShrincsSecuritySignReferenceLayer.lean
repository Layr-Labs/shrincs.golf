import ShrincsGolfCandidate.ShrincsSecuritySignDigits
import ShrincsGolfCandidate.ShrincsSecurityKeygenCosts

/-! Fixed-answer reference signature and recovery call budgets retain the 35 exact WOTS message digits. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayer
open ShrincsGolf SLHDSA OracleComp
open ShrincsSecuritySignWotsCosts (sum)
open ShrincsSecuritySignLayerCosts (digits)
open ShrincsSecuritySignDigits (final full_sum complement)
open ShrincsFullOracle (publicProgram wotsSignature xmssSignature publicProgram_calls leafCalls)
open ShrincsSecurityFixedCosts (calls calls_bind)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

abbrev core := ShrincsSha2.primitives.core
abbrev typed {α : Type} (h : Hash) (p : ShrincsCompactOracle.Program α) := calls h (ShrincsRawOracle.lower p)

theorem bind_typed {α β : Type} (h : Hash) (p : ShrincsCompactOracle.Program α) (k : α → ShrincsCompactOracle.Program β) :
    typed h (p >>= k) = typed h p + typed h (k (simulateQ (ShrincsRawOracle.answers h) p)) := by
  unfold typed ShrincsRawOracle.lower
  rw [simulateQ_bind,calls_bind]
  have he : evalWithAnswerFn h (simulateQ ShrincsRawOracle.handler p) = simulateQ (ShrincsRawOracle.answers h) p := ShrincsRawOracle.interpret_lower h p
  rw [he]

theorem pure_typed {α : Type} (h : Hash) (v : α) : typed h (pure v) = 0 := rfl

theorem bound_typed {α : Type} (h : Hash) (p : ShrincsCompactOracle.Program α) (b : Nat) (hb : IsTotalQueryBound p b) : typed h p ≤ b :=
  ShrincsSecurityKeygenCosts.calls_bound h _ _ (ShrincsRawOracle.lower_calls p hb)

private theorem ofFn_bound {ι α : Type} {spec : OracleSpec ι} {k : Nat} (f : Fin k → OracleComp spec α) (b : Fin k → Nat) (hf : ∀ i,IsTotalQueryBound (f i) (b i)) : IsTotalQueryBound (Vector.ofFnM f) (∑ i, b i) := by
  induction k with
  | zero => rw [Vector.ofFnM_zero]; trivial
  | succ k ih =>
    rw [Vector.ofFnM_succ,Fin.sum_univ_castSucc]
    apply isTotalQueryBound_bind (ih (fun i => f i.castSucc) (fun i => b i.castSucc) (fun i => hf i.castSucc))
    intro xs
    simpa using isTotalQueryBound_bind (n₂ := 0) (hf (Fin.last k)) (fun a => show IsTotalQueryBound (pure (xs.push a) : OracleComp spec _) 0 from trivial)

theorem wots_bound (m sk pk : ShrincsSha2.Node) (adrs : Adrs) :
    IsTotalQueryBound (wotsSignature core m sk pk adrs) (sum (fun i => 1+digits m i) 35 0) := by
  rw [full_sum,wotsSignature]
  apply ofFn_bound
  intro i
  exact isTotalQueryBound_bind (ShrincsFullOracle.prf_calls core pk sk _) (fun start =>
    publicProgram_calls core _ (chainM_isTotalQueryBound core pk _ start 0 _))

theorem signature_bound (m sk pk : ShrincsSha2.Node) (adrs : Adrs) (index : Nat) : IsTotalQueryBound (xmssSignature core m sk pk adrs index) (final m) := by
  have hp := PerfectMerkleTree.isTotalQueryBound_intrinsicAuthPathM (ShrincsFullOracle.xmssLeaf core sk pk adrs)
    (ShrincsFullOracle.xmssNode core pk adrs) (leafCalls ShrincsSha2.params) 1 index ShrincsSha2.params.hp
    (fun i => ShrincsFullOracle.wotsPk_calls core sk pk _) (fun z i x y => ShrincsFullOracle.h_calls core pk _ x y)
  change IsTotalQueryBound _ 287173 at hp
  exact isTotalQueryBound_bind hp (fun path => by
    simpa using isTotalQueryBound_bind (n₂ := 0) (wots_bound m sk pk _) (fun sig => show IsTotalQueryBound (pure (XmssSigCore.mk sig path) : ShrincsCompactOracle.Program _) 0 from trivial))

theorem recover_bound (m pk : ShrincsSha2.Node) (adrs : Adrs) (index : Nat) (sig : XmssSig ShrincsSha2.params core) :
    IsTotalQueryBound (publicProgram core (xmssPkFromSigM core index sig m pk adrs)) (sum (fun i => 15-digits m i) 35 0+10) := by
  rw [full_sum]
  have hb := publicProgram_calls core _ (xmssPkFromSigM_isTotalQueryBound core index sig m pk adrs)
  change IsTotalQueryBound _ ((∑ i : Fin 35, (15-digits m i))+1+9) at hb
  rwa [Nat.add_assoc] at hb

end ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayer
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayer.signature_bound
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayer.recover_bound
