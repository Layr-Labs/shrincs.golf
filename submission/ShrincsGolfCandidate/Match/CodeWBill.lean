import ShrincsGolfCandidate.Match.CodeWCovClose
import ShrincsGolfCandidate.Match.CodeWTables
/-! # The bill with the weighted tables (`CodeWBill.lean`)

The only file of the bound that imports the tables. -/
namespace ShrincsGolfCandidate.KeyW.Security
theorem tableFacts : TableFacts :=
  let t := CodeW.tableFacts
  ⟨t.mean, t.far, t.split16, t.split32, t.split64⟩
end ShrincsGolfCandidate.KeyW.Security
