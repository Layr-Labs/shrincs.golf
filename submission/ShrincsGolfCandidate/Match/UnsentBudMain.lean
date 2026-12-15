import ShrincsGolfCandidate.Match.UnsentBud60Main

/-! # Budget exports. ProgU is defined in UnsentProgCost. -/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign V)

/-- **Signing budget with the program's searches.** -/
theorem V_signS {S : SearchFn} {U : WordFn} (hL : LinkS S) (hS : Like S) (hU : ProgU U) (sk : SecretKey) (msg : Message) : V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16 :=
  BudU60.V_signS60 hL hS hU sk msg
/-- **Keygen budget with the program's search.** -/
theorem V_keygenS {S : SearchFn} (hS : Like S) (sk : SecretKey) : V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 := BudU60.V_keygenS60 hS sk

/-- **Signing budget of the scheme.** -/
theorem V_sign (sk : SecretKey) (msg : Message) : V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16 := BudU60.V_sign60 sk msg
/-- **Keygen budget of the scheme.** -/
theorem V_keygen (sk : SecretKey) : V Match2769.zKey (keygenIdeal sk) ∅ ≤ 2 ^ 16 := BudU60.V_keygen60 sk

end ShrincsGolfCandidate.S2769.BudU
