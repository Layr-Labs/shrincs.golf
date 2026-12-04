import ShrincsGolfCandidate.V3.Compact2942.Ideal

namespace ShrincsGolfCandidate.V3.Compact2942.Master
open ShrincsGolf OracleComp OracleSpec Spec
open _root_.ShrincsGolfCandidate.V3.Compact2942.Ideal
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

theorem keyRun (sk : SecretKey) : sub.run .keygen sk = base.run .keygen sk := rfl

theorem signRun (sk : SecretKey) (msg : Message) :
    sub.run .sign (sk, msg) = SignImage.submission.run .sign (sk, msg) := rfl

structure Properties : Prop where
  bounded : ∀ p (i : Input sub.sizes p), AllQueriesBounded (sub.run p i)
  output : ∀ h p (i : Input sub.sizes p), (evalWithAnswerFn h (sub.run p i)).output =
    evalWithAnswerFn h (Ideal.programs p i)
  calls : ∀ h p (i : Input sub.sizes p), Table.calls h (Ideal.programs p i) ≤ Table.calls h (sub.run p i)
  signCost : ∀ h sk m, (evalWithAnswerFn h (sub.run .sign (sk, m))).compressions ≤ signCompBoundF h sk m
  verifyCost : ∀ h (i : Input sub.sizes .verify), (evalWithAnswerFn h (sub.run .verify i)).compressions ≤ 2413
  verifyCycles : sub.VerificationCycles 560400
  termination : sub.Termination

structure Original : Prop where
  key : ∀ h sk, (evalWithAnswerFn h (base.run .keygen sk)).output = some (v3KeygenF h sk)
  keyCost : ∀ h sk, (evalWithAnswerFn h (base.run .keygen sk)).compressions ≤ KEYGEN_COMPS
  sign : ∀ h sk m, (evalWithAnswerFn h (base.run .sign (sk, m))).output =
    (v3SignStructF h sk m).map encodeSig

private theorem honest_success (a : Submission) (h : Hash) (sk : SecretKey) (m : Message)
    (pk : PublicKey) (s : Bytes a.sizes.signature)
    (kg : (evalWithAnswerFn h (a.run .keygen sk)).output = some pk)
    (sg : (evalWithAnswerFn h (a.run .sign (sk, m))).output = some s)
    (vf : (evalWithAnswerFn h (a.run .verify (m, pk, s))).output = some ()) :
    (evalWithAnswerFn h (a.honest sk m)).success = true := by
  simp only [Submission.honest, evalWithAnswerFn_bind, kg, sg, vf, evalWithAnswerFn_pure, Option.isSome_some]

private theorem map_bind_some {α β γ : Type} (f : α → β) (g : β → Option γ)
    {x : Option α} {a : α} {c : γ} (hx : x = some a) (hg : g (f a) = some c) :
    (x.map f).bind g = some c := by rw [hx]; exact hg

private theorem signed (orig : Original) (p : Properties) {h sk m sig s}
    (hs : v3SignStructF h sk m = some sig) (pack : Wire.pack (encodeSig sig) = some s) :
    (evalWithAnswerFn h (sub.run .sign (sk, m))).output = some s :=
  (p.output h .sign (sk, m)).trans ((Ideal.sign h m sk).trans
    ((congrArg (fun x : Option Wire.Long => x.bind Wire.pack) (orig.sign h sk m)).trans
      (map_bind_some encodeSig Wire.pack hs pack)))

theorem honest (orig : Original) (p : Properties) {h sk m sig}
    (hs : v3SignStructF h sk m = some sig) (fit : CompactLifetime.Fits sig) :
    (evalWithAnswerFn h (sub.honest sk m)).success = true := by
  obtain ⟨s, pack, rest⟩ := Recover.honest h sk m sig hs fit
  apply honest_success sub h sk m (v3KeygenF h sk) s
  · rw [keyRun]; exact orig.key h sk
  · exact signed orig p hs pack
  · rw [p.output, Ideal.verify, rest]; simp

theorem make (orig : Original) (p : Properties) (admit : sub.Admission) :
    Certificate sub 560400 where
  admission := admit
  completeness := CompactLifetime.completeness sub p.bounded (fun _ _ _ _ hs fit => honest orig p hs fit)
  compressionBudgets := Budgets.compact_compressionBudgets sub
    (fun h sk => by rw [keyRun]; exact orig.key h sk)
    (fun h sk => by rw [keyRun]; exact orig.keyCost h sk) p.signCost p.bounded
  verificationCycles := p.verifyCycles
  verificationCycleLimit := by decide
  verificationCompressionLimit := by
    intro h i
    have bound := p.verifyCost h i
    change 5024 * _ ≤ 4121 * 2942
    omega
  security := Table.security_of_ideal Ideal.secure p.output p.calls
  termination := p.termination

end ShrincsGolfCandidate.V3.Compact2942.Master
