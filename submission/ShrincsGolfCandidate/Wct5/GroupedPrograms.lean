import ShrincsGolfCandidate.Wct5.GroupedScheme
import ShrincsGolfCandidate.Wct5.Security.GroupedTransfer

namespace ShrincsGolfCandidate.Wct5.GroupedIdeal
set_option backward.isDefEq.respectTransparency false
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Scheme GroupedScheme GroupedWire Security.FiniteTable

def sizes : Sizes := ⟨3435⟩

/-- Signing omits two low bits of the WCT counter and one low bit from each HT counter. Verification recovers the first passing
    counter in each public group, checks the Merkle root and returns its acceptance. -/
def programs : Programs sizes :=
  GroupedTransfer.grouped idealProgram (fun w => some (pack w)) expand

@[simp] theorem keygen_eq (sk : SecretKey) : programs .keygen sk = keygenIdeal sk := rfl

theorem sign_eq (sk : SecretKey) (msg : Message) : programs .sign (sk,msg) =
    (fun (v : Option Long) => v.bind fun l => some (pack l)) <$> signIdeal (sk,msg) := rfl

theorem verify_eq (msg : Message) (pk : PublicKey) (s : Short) : programs .verify (msg,pk,s) =
    (fun (v : Option Long) => v.map (fun _ => ())) <$> expand msg pk s := rfl

@[simp] theorem eval_sign (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (programs .sign (sk,msg)) =
      (evalWithAnswerFn h (signIdeal (sk,msg))).map pack := by
  rw [sign_eq,map_eq_pure_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  cases evalWithAnswerFn h (signIdeal (sk,msg)) <;> rfl

@[simp] theorem eval_verify (h : Hash) (msg : Message) (pk : PublicKey) (s : Short) :
    evalWithAnswerFn h (programs .verify (msg,pk,s)) =
      (evalWithAnswerFn h (expand msg pk s)).map (fun _ => ()) := by
  rw [verify_eq,map_eq_pure_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]

@[simp] theorem calls_sign (h : Hash) (sk : SecretKey) (msg : Message) :
    calls h (programs .sign (sk,msg)) = calls h (signIdeal (sk,msg)) :=
  calls_map h _ _

@[simp] theorem calls_verify (h : Hash) (msg : Message) (pk : PublicKey) (s : Short) :
    calls h (programs .verify (msg,pk,s)) = calls h (expand msg pk s) := calls_map h _ _

end ShrincsGolfCandidate.Wct5.GroupedIdeal
