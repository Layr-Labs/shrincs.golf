import ShrincsGolfCandidate.V3.Compact2941.Recovery
import ShrincsGolfCandidate.V3.Compact2941.LongCost
import ShrincsGolfCandidate.V3.Compact2941.SignRefinement
import ShrincsGolfCandidate.V3.Compact2941.VerifyRun
import ShrincsGolfCandidate.V3.KeygenRefinement
import ShrincsGolfCandidate.V3.SignRefinement
import ShrincsGolfCandidate.V3.SecFinish

namespace ShrincsGolfCandidate.V3.Compact2941.PhysicalSecurity
open ShrincsGolf OracleComp OracleSpec Spec Wire Table
open scoped ENNReal
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

abbrev base := LongImages.submission
abbrev sub := SaltImages.submission
def expand (m : Message) (b : Selective2940.Public) := Recovery.expand m (Selective2940.widen b)
def ideal : Programs sub.sizes :=
  Projection.projected (machinePrograms base) Selective2940.reduceWire expand

private theorem signingEntries (h : Hash) : PrefixEntries h (machinePrograms sub) ideal := by
  intro p alive input
  cases p with
  | keygen => exact refl_dom h _
  | verify => exact False.elim (alive rfl)
  | sign =>
    obtain ⟨sk,m⟩ := input
    apply raw_dom
    · simp only [ideal,Projection.eval_sign,machinePrograms,evalWithAnswerFn_map]
      rw [SignRefinement.sign_output,_root_.ShrincsGolfCandidate.V3.SignRefinement.sign_output]
      cases v3SignStructF h sk m <;> rfl
    · simp only [ideal,Projection.calls_sign,machinePrograms,Table.calls_map]
      exact (SignRefinement.sign_calls_eq h sk m).le

private theorem ideal_verify (h : Hash) (m : Message) (pk : PublicKey) (w : Selective2940.Public) :
    evalWithAnswerFn h (ideal .verify (m,pk,w)) =
      (evalWithAnswerFn h (expand m w)).bind
        (fun v => (evalWithAnswerFn h (base.run .verify (m,pk,v))).output) := by
  simp only [ideal,Projection.projected,evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (expand m w) <;> simp [machinePrograms,evalWithAnswerFn_map]

private theorem ideal_calls (h : Hash) (m : Message) (pk : PublicKey) (w : Selective2940.Public) :
    Table.calls h (ideal .verify (m,pk,w)) = Table.calls h (expand m w) +
      ((evalWithAnswerFn h (expand m w)).elim 0
        (fun v => Spec.hashCalls h (base.run .verify (m,pk,v)))) := by
  simp only [ideal,Projection.projected,Table.calls_bind]
  cases evalWithAnswerFn h (expand m w) <;>
    simp only [machinePrograms,Table.calls_pure,Table.calls_map] <;> rfl

private theorem final (entry : VerifierPrelude.Engine) (h : Hash) (input : Input sub.sizes .verify) :
    Once h 65536 (liftM (machinePrograms sub .verify input)) (liftM (ideal .verify input)) := by
  obtain ⟨m,pk,w⟩ := input
  apply raw_once
  · rw [machinePrograms,evalWithAnswerFn_map,(VerifyRun.summary entry h m pk w).1,ideal_verify,expand,Recovery.expand_eq]
    by_cases ok : usable (compactView (Selective2940.widen w))
    · simp only [ShortModel.accepts,if_pos ok,Option.bind_some]
      rw [VerifyRefinement.verify_output,decodeSig_encodeSig,v3VerifyRecF_eq h m pk _ (ShortModel.headroom (Selective2940.widen w) ok)]
    · simp [ShortModel.accepts,ok]
  · have e : Table.calls h (expand m w)≤7000 := Recovery.expandCap h m (Selective2940.widen w)
    rw [ideal_calls]
    cases evalWithAnswerFn h (expand m w) with
    | none => change _+0≤_+65536;omega
    | some v =>
      change _+Spec.hashCalls h (base.run .verify (m,pk,v))≤_+65536
      have b : Spec.hashCalls h (base.run .verify (m,pk,v))≤2343 := LongCost.verify_calls_upper h m pk v
      exact (Nat.add_le_add e b).trans (by omega)

private theorem longOut : Security.V3OutputRefines :=
  ⟨KeygenRefinement.keygen_output,_root_.ShrincsGolfCandidate.V3.SignRefinement.sign_output,
    VerifyRefinement.verify_output⟩
private theorem longCalls : Security.V3CallsLowerBound :=
  ⟨KeygenRefinement.keygen_calls,_root_.ShrincsGolfCandidate.V3.SignRefinement.sign_calls,
    VerifyRefinement.verify_calls⟩

theorem secure (entry : VerifierPrelude.Engine) : sub.Security := by
  intro a Q hQ
  rw [← machine_experiment sub]
  refine (compare_once 65536 (machinePrograms sub) ideal signingEntries (final entry) a Q).trans ?_
  have inv : Projection.RightInv (L:=base.sizes) (S:=sub.sizes) Selective2940.reduceWire expand := by
    intro h m b v ok
    have old := Recovery.expand_right h m (Selective2940.widen b) v ok
    simp only [Selective2940.reduceWire,old,Option.map_some,Selective2940.compact_widen]
  have cmp := Projection.adaptive_transfer (machinePrograms base) Selective2940.reduceWire expand inv a (Q+65536)
  apply cmp.trans
  rw [machine_experiment]
  exact SecFinish.v3_security_reserved longOut longCalls _ Q hQ

end ShrincsGolfCandidate.V3.Compact2941.PhysicalSecurity
