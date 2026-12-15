import ShrincsGolfCandidate.S2795.BudVSign
import ShrincsGolfCandidate.S2795.Infra
import ShrincsGolfCandidate.S2795.Counts

namespace ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Scheme

noncomputable def signsAll (sk : SecretKey) : OracleComp HashSpec Bool :=
  (Finset.univ : Finset Message).toList.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> signIdeal sk msg) true

end ShrincsGolfCandidate.S2795.Budgets
