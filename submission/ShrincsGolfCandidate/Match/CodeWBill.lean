import ShrincsGolfCandidate.Match.CodeWCovClose
import ShrincsGolfCandidate.Match.CodeWTables
/-! # The bill with the weighted tables (`CodeWBill.lean`)

The only file of the bound that imports the tables. -/
namespace ShrincsGolfCandidate.KeyW.Security
theorem tableFacts : TableFacts :=
  let t := CodeW.tableFacts
  ⟨t.mean, t.far, t.pair16, t.pair32, t.pair64, t.path16, t.path32, t.path64⟩
end ShrincsGolfCandidate.KeyW.Security
