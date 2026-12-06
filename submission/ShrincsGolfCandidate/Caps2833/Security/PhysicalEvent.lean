import ShrincsGolfCandidate.Caps2833.Security.SaltKey
import ShrincsGolfCandidate.Caps2833.Security.PhysicalLabels

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.LabelSession
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer GameLog
open F5Caps2833.OracleSites F5Caps2833.PublicOracle
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def win (Q:Nat) (z:Bool×Nat) := decide (z.1=true ∧ z.2≤Q)

private theorem expectation_equiv {X Y:Type} [Fintype X] [Fintype Y] [SampleableType X] [SampleableType Y]
    (e:X≃Y) (f:Y→ENNReal) :
    expectedValue ($ᵗ X:ProbComp X) (fun x=>f (e x))=expectedValue ($ᵗ Y:ProbComp Y) f := by
   simp only [expectedValue,tsum_fintype,probOutput_uniformSample,Fintype.card_congr e]
   apply Fintype.sum_equiv e
   intro x;rfl

def tableEquiv (D:Finset Query):(D→BitVec 256)≃(D→Digest) :=
  Equiv.piCongrRight (fun _=>⟨BitVec.toFin,BitVec.ofFin,fun _=>rfl,fun _=>rfl⟩)

theorem table_agree (D:Finset Query) (g:D→BitVec 256) :
    F5_2871.SecTransfer.extend D ∅ g=PacketHybrid.extend D (tableEquiv D g) := by
   funext q;unfold F5_2871.SecTransfer.extend PacketHybrid.extend
   by_cases e:q∈D <;> simp only [e,dif_pos,dif_neg,QueryCache.empty_apply,Option.getD_none] <;>rfl

open private tableDraw tableSampler from ShrincsGolfCandidate.F5_2871.SecTransfer in
private def sampled (D:Finset Query) (g:Hash→ProbComp (Bool×Nat)) : ProbComp (Bool×Nat) :=
   tableDraw D >>= fun t=>g (F5_2871.SecTransfer.extend D ∅ t)

open private tableDraw tableSampler from ShrincsGolfCandidate.F5_2871.SecTransfer in
theorem sampled_exact (v:Verifier) (verifies:∀h m p s,evalWithAnswerFn h (v m p s)=Logical.verify h p m s)
    (a:Adversary sizes) (Q:Nat) (D:Finset Query) (inc:∀k x,JointCells.loc k x∈D) :
    Pr[fun z=>z.1=true ∧ z.2≤Q | sampled D (fun h=>(specGame h (GameLog.entries h (policy h v)) a).run 0)] =
      CoinFamily.tableEvent D inc (response v a) (win Q) := by
   let f (t:D→Digest) (sk:SecretKey) :=
     Pr[fun y=>win Q y=true | simulateQ (fixed (PacketHybrid.extend D t))
       (response v a (JointCells.readSeeds D inc (Salt.halves sk) t) (JointCells.readFamily D inc (Salt.halves sk) t))]
   have eq (g:D→BitVec 256) (sk:SecretKey) :
       Pr[fun z=>z.1=true ∧ z.2≤Q | (specGameWithKey (F5_2871.SecTransfer.extend D ∅ g)
        (GameLog.entries (F5_2871.SecTransfer.extend D ∅ g) (policy (F5_2871.SecTransfer.extend D ∅ g) v)) a sk).run 0]=
       f (tableEquiv D g) sk := by
     simp only [f,finite_real D inc sk _ v a verifies,win,decide_eq_true_eq,table_agree]
   unfold sampled
   simp only [probEvent_bind_eq_expectedValue,specGame_run_key,eq]
   exact (expectation_equiv (tableEquiv D) (fun t=>expectedValue ($ᵗ SecretKey) (f t))).trans
      (CoinFamily.flip ($ᵗ (D→Digest)) ($ᵗ SecretKey) f)

private theorem installed {sub:Submission} (a:Adversary sub.sizes) (e:Hash→F5_2871.SecTransfer.Entries sub.sizes)
    (D:Finset Query) (covers:footprint (count (sub.game a) 0)⊆D) :
    idealExperiment sub e a D=sampled D (fun h=>(specGame h (e h) a).run 0) := by
   unfold idealExperiment
   rw [Finset.union_eq_right.mpr covers]
   rfl

theorem physical_table (v:Verifier) (verifies:∀h m p s,evalWithAnswerFn h (v m p s)=Logical.verify h p m s)
    (refines:∀h,EntryRefines h submission (GameLog.entries h (policy h v)))
    (a:Adversary sizes) (Q:Nat) (D:Finset Query)
    (covers:footprint (count (submission.game a) 0)⊆D) (inc:∀k x,JointCells.loc k x∈D) :
    Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
      CoinFamily.tableEvent D inc (response v a) (win Q) := by
   have h:=idealExperiment_dom submission (fun h=>GameLog.entries h (policy h v)) refines a D Q
   rw [installed (sub:=submission) a _ D covers] at h
   exact h.trans (sampled_exact v verifies a Q D inc).le

theorem physical_hybrid (v:Verifier) (verifies:∀h m p s,evalWithAnswerFn h (v m p s)=Logical.verify h p m s)
    (refines:∀h,EntryRefines h submission (GameLog.entries h (policy h v)))
    (a:Adversary sizes) (Q:Nat) (D:Finset Query)
    (covers:footprint (count (submission.game a) 0)⊆D) (inc:∀k x,JointCells.loc k x∈D) :
     Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
       expectedValue (CoinFamily.draw (response v a)) (fun g=>CoinFamily.liftRate
        (CoinFamily.ideal D g (win Q)+F5Caps2833.PublicOracle.invoice)) :=
  (physical_table v verifies refines a Q D covers inc).trans (CoinFamily.adaptive_event _ _ _ _)

#print axioms physical_hybrid
end
end ShrincsGolfCandidate.Caps2833.Security.LabelSession
