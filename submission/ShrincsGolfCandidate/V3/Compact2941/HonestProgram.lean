import ShrincsGolf

namespace ShrincsGolfCandidate.V3.Compact2941.Honest
open ShrincsGolf
set_option maxHeartbeats 900000
set_option maxRecDepth 65000
theorem honestSuccess (a : Submission) (h : Hash) (sk : SecretKey) (m : Message)
    (pk : PublicKey) (s : Bytes a.sizes.signature)
    (kg : (evalWithAnswerFn h (a.run .keygen sk)).output=some pk)
    (sg : (evalWithAnswerFn h (a.run .sign (sk,m))).output=some s)
    (vf : (evalWithAnswerFn h (a.run .verify (m,pk,s))).output=some ()) :
    (evalWithAnswerFn h (a.honest sk m)).success=true := by
  simp only [Submission.honest,evalWithAnswerFn_bind,kg,sg,vf,evalWithAnswerFn_pure,Option.isSome_some] <;> rfl

theorem signed {α β γ : Type} (x : Option α) (pack : α → Option β) (f : β → γ)
    (a : α) (b : β) (hx : x=some a) (hp : pack a=some b) :
    x.bind (fun v => (pack v).map f)=some (f b) := by
  rw [hx]
  change (pack a).map f=some (f b)
  rw [hp] <;> rfl


end ShrincsGolfCandidate.V3.Compact2941.Honest
