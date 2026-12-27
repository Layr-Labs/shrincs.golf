import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.PairedShared
import ShrincsGolfCandidate.Match.PairedLoad09
import ShrincsGolfCandidate.Match.PairedLoad12
import ShrincsGolfCandidate.Match.PairedLoad14
import ShrincsGolfCandidate.Match.PairedLoad16
import ShrincsGolfCandidate.Match.PairedLoad17
set_option debug.skipKernelTC true
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
proof_archive 2723 "vVbNbhs3EL77Kea4C68FO3Xa1I5S2LWLBEUbwE0vCYwFtUuJa5Ncidy1JAcBcigC9dYW6Bv00DfovY+iJ+kMyf2RIBXopRIgccnhDOf7vhluJXhpuAJ7X0xTU87h/Q2cwfqn32H96Tf6/wDva7iDhZ/9cAD4iQQ+fV0+cMNzuAG3Hm9NRXeHJzFtG+IWzReV834MAqLREswc3n3PqsEjN2Wqanl7DnzBsgraSckhjQ90qbNSTeuKjXAi52OoiomoIPoRZnABl/AWCn+y2EeqmJRLiMiNrUdw8tSPWZ6TeRzDuNagYPiib0mrCk78osVFl+W4NBmHyLCKW+jH6+3Zcm69i/vGBUAxdimN+Axnj6ESXOMfl5a7eUwd5yOuK7N0/v/N90EVyEI0UgIJItoi8cgBAkeMhOdwcXgJ69WfII8iHMY4Y4kg3AjNliGe42wIoyWe1BZqCqVGPN6hSeKgSfnsFpcMHxeag60VTviolOICUgJxe3rpp79KyelUFlUgH3gDSS/UZVnKAdM5eahMzZOAFD77oeR0CGC43e3dc5aXIF7uOswViKv2NBuRFVepYXrCnXPcLa58AJRlMU41n9y2z92h/Fyp+ITh6O+/wIxlxwnpEo12StPx4jT8+lu3NgRKmBaQkTNP189/wOdIkteeKdUbp/m+t2FQ/0aEQKFgDxzeHlPE1UciOHFCwAKgQrbdMNqrD1wNqo32al/u0Ph/Vzl5iTcUiD5wtXTKFBIE/mYtBW4jYdtoV3ibZP3pF1cMKJi2JlqbLLlhebEYuFxa+pwq4fn5C6eHTe23qCcO57YOktBOmiEWZfDnUL+mLL4ptOVkFZSVUuVGhJQkDa5Xv+KZ1qsVuFUkI4H/BWTPb3Ty1DMdH3hIrcBujBOH3QrygRLB5uwU7irjOlhfJ/3aClkJuavoLHEXTo1yJCao4e8vPnnuA+Ih25UBGgsbN2p8bQaFltvrMo7jxN0VCPVWq8pKPTFUn6HfC9U2AkeZUE+ItE2Hqo+NOvTIDR1KqsOFJLNUajMeigPZJy6JelXq0mXtE4s7YIR90vXHvZA4O7TwVyKimOK380cGHhPTj7LViui6jTK6lSWz9js2RYDvnMxqbNNTyLEnN+3pAUc35dw27QfhyznqmRTc70QxZLDt4wEh6tm3HWq37Y4bp93c49Dxd2EmXmuPhFnOsyLnl4WU6OjRv4e80vhqMKiK7J5X1sWIrnU+GBdc5vDZs1Oo4+2ZJarG4x9CzZm8D3qZ+XAaS5DBCIR2wIcbLe5dadj7ewkwWf1Qj6oS28X+luNG4c5ohrtynVO0pp7nbfFH+GaFeTL5xZcQoeIUz9+wQiKis+a8mKrhFUOX+enpXqM2/d6FOmEoHRNA0P4cCyRNLEDQ77JDgD7UYPI2/8YVFk57BxLr5CDSR4ujZUzvTFYwfDVMM8GRrLznvl8n3fi2u2H/AQ=="
end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Packed
open Finset Terms Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
proof_archive 8057 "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"
end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Packed
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Fixed
open Flow Proposal.Packed Finset Terms High.Up
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048
proof_archive 11990 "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"
end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Fixed
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Factor
open Flow Proposal.Packed Proposal.Fixed Finset Terms High.Up
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048
proof_archive 658 "bZLdSsMwHMXv+xTnMrkpbo7RFSa0VNiViCC0ikjaJFrM0toP7O59BV/QJzExlnWrVwn8fznnJCe60kW1r/uO5UqAC4laMS1AcgyowRHi+/OLItx6sKNCLFfIQa4192UpFMdivQKRoitex0U2le7u2AfIDet8xrnb7HuFAANFTfH4RI32BaWengWQZdN2IPd4R4QYDyjPQvStE2z73AjGFLLXyLC9MlNAVk0hjtYxMgccRmAqYYkMC0fsjgQwJibnfpGD0yk8c42QOmw4xWbggIMD1Tk4idAIxuPSMub1yGn6dEyfzAVmbgl2Dm7/gyeOt6x4E9xvC6YEh61icjXz4rYUhfY3jf0uweXSXCVCQk2lR72/6WKzWQemgNjYe7biUnMxGGHy3LEXczC0zrZfDN4P"
open Lean in
proof_archive 749 "bVJdT8IwFH3nVxwfICvqHGVqQoDEGB9MiDG+GhYa10HdZ0qn49972w2chr20uTvn3Nt7TiwTZKqQL3UutcjgNZjhRRhGx1NTacwWeI59XReIywGgEjSYg9/ewexkAS1NrQvk6Zv4JtpKGTQEy6RBXhuIjw+r0P8d0O+k1FBQBd5nPFy3yi3pYOE0xHK5hDflQRCMFWMYgkd3kzB0OJrhgIsFAjeCK7Xk1JEPiKKIjusJY35WbnkPUVvEwamnvbIRW0etqdEk6L57hktMeqhKaNO+5qGqOLw8fSyLvcFmo4pYNjJmtvb7UlL9V6lZv6nU+Xk5Qvv7nUrMSibkhOv7R+e4mcuUHRVPmz4nJmKazSJsTyJ0rlFlEFMA9rtSm1eh9B/7V4r4dCfZzlHdmTOExyOKwGnDdlG4xpQfrXfA1jIC3ZzgY7pNOV06oLDA1m3dlb4c1zb3tSi2EjxkflJmMU2XUAw/YbCgcBjM53O4RVijPE+0obE9x5+UmdFohJxOG7h3ffW1HvwA"
open Lean Elab Command in
elab "shortLines " r:ident u:num : command => do
  letI : P512G.Rl Nat := ⟨Lean.mkConst ``Nat, lineNumeral⟩
  Split.proofTable r.getId ((second (u.getNat == 16)).map fun row => row.flatMap shortPair)
set_option maxHeartbeats 96000000 in
shortLines narrowR 16
set_option maxHeartbeats 96000000 in
shortLines narrowW 32
proof_archive 8398 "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"
end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Factor
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Band
open Pair54.Row.Live.ScoredOpening.Collect.Terms
open ShrincsGolfCandidate.CodeW.Paired.Line
theorem total_tight (k U q a u y e : ℕ) (v : Flow.Rows) (j : ℕ) :
    total k U q a u y e v j = Proposal.condensed (Proposal.tight U q) (Proposal.classes q a) j U q
      u y (WinH.numer k) (WinH.denom k) e v :=
  Proposal.tight_row _ _ _ _ _ _ _ _ _ _
open Lean Elab Command in
elab "markerTight " endName:ident R:ident u:ident "[" fields:num,* "]" : command => do
  let values := fields.getElems
  let label (j : Nat) := mkIdent (Name.mkSimple s!"{endName.getId}_step{j}")
  let cov := mkCIdent ``Proposal.Covered
  let tt := mkCIdent ``total_tight
  elabCommand (← `(theorem $(label 0):ident : $cov $R $u 0 0 := Proposal.begin_row $R $u))
  let mut total := 0
  for i in [:values.size] do
    let x := values[i]!
    total := total + x.getNat
    let j := Syntax.mkNumLit (toString (i+1))
    let k := Syntax.mkNumLit (toString total)
    if x.getNat == 0 then
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.skip_row $(label i)))
    else
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.next_row $x $(label i) (by delta $R:ident; rw [$tt:ident]; decide +kernel)))
  let n := Syntax.mkNumLit (toString values.size)
  let t := Syntax.mkNumLit (toString total)
  elabCommand (← `(theorem $endName:ident : $cov $R $u $n $t := $(label values.size)))
open Lean Elab Command in
@[command_elab «commandMarkerTight___[_,,]»]
def packedMarker : CommandElab := fun stx => do
  let `(markerTight $endName:ident $R:ident $u:ident [ $fields:num,* ]) := stx
    | throwUnsupportedSyntax
  let values := fields.getElems
  let label (j : Nat) := mkIdent (Name.mkSimple s!"{endName.getId}_step{j}")
  let cov := mkCIdent ``Proposal.Covered
  let tt := mkCIdent ``total_tight
  let packed := mkCIdent ``Proposal.Packed.priceAt_eq
  elabCommand (← `(theorem $(label 0):ident : $cov $R $u 0 0 := Proposal.begin_row $R $u))
  let mut total := 0
  for i in [:values.size] do
    let x := values[i]!
    total := total + x.getNat
    let j := Syntax.mkNumLit (toString (i+1))
    let k := Syntax.mkNumLit (toString total)
    if x.getNat == 0 then
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.skip_row $(label i)))
    else
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.next_row $x $(label i) (by delta $R:ident; rw [$tt:ident,$packed:ident] <;> decide +kernel)))
  let n := Syntax.mkNumLit (toString values.size)
  let t := Syntax.mkNumLit (toString total)
  elabCommand (← `(theorem $endName:ident : $cov $R $u $n $t := $(label values.size)))
open Lean Elab Command in
@[command_elab «commandMarkerTight___[_,,]»]
def fixedMarker : CommandElab := fun stx => do
  let `(markerTight $endName:ident $R:ident $u:ident [ $fields:num,* ]) := stx
    | throwUnsupportedSyntax
  let values := fields.getElems
  let label (j : Nat) := mkIdent (Name.mkSimple s!"{endName.getId}_step{j}")
  let cov := mkCIdent ``Proposal.Covered
  let tt := mkCIdent ``total_tight
  let packed := mkCIdent ``Proposal.Packed.priceAt_eq
  let fixed := mkCIdent ``Proposal.Fixed.price_eq
  elabCommand (← `(theorem $(label 0):ident : $cov $R $u 0 0 := Proposal.begin_row $R $u))
  let mut total := 0
  for i in [:values.size] do
    let x := values[i]!
    total := total + x.getNat
    let j := Syntax.mkNumLit (toString (i+1))
    let k := Syntax.mkNumLit (toString total)
    if x.getNat == 0 then
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.skip_row $(label i)))
    else
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.next_row $x $(label i) (by
          delta $R:ident
          rw [$tt:ident,$packed:ident,$fixed:ident] <;> decide +kernel)))
  let n := Syntax.mkNumLit (toString values.size)
  let t := Syntax.mkNumLit (toString total)
  elabCommand (← `(theorem $endName:ident : $cov $R $u $n $t := $(label values.size)))
open Lean Elab Command in
@[command_elab «commandMarkerTight___[_,,]»]
def factorMarker : CommandElab := fun stx => do
  let `(markerTight $endName:ident $R:ident $u:ident [ $fields:num,* ]) := stx
    | throwUnsupportedSyntax
  let values := fields.getElems
  let label (j : Nat) := mkIdent (Name.mkSimple s!"{endName.getId}_step{j}")
  let cov := mkCIdent ``Proposal.Covered
  let tt := mkCIdent ``total_tight
  let packed := mkCIdent ``Proposal.Packed.priceAt_eq
  let fixed := mkCIdent ``Proposal.Fixed.price_eq
  let factored := mkCIdent ``Proposal.Factor.fee_eq
  elabCommand (← `(theorem $(label 0):ident : $cov $R $u 0 0 := Proposal.begin_row $R $u))
  let mut total := 0
  for i in [:values.size] do
    let x := values[i]!
    total := total + x.getNat
    let j := Syntax.mkNumLit (toString (i+1))
    let k := Syntax.mkNumLit (toString total)
    if x.getNat == 0 then
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.skip_row $(label i)))
    else
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.next_row $x $(label i) (by
          delta $R:ident
          rw [$tt:ident,$packed:ident,$fixed:ident,$factored:ident] <;> decide +kernel)))
  let n := Syntax.mkNumLit (toString values.size)
  let t := Syntax.mkNumLit (toString total)
  elabCommand (← `(theorem $endName:ident : $cov $R $u $n $t := $(label values.size)))
end ShrincsGolfCandidate.J9.Stride91.Price.Batch
-- 2026-12-18, Kasimir. Grouped opening inequalities for load 11.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry11
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
namespace R16
noncomputable def fees := total 0 16 11 1 Q11K1.money16 Q11K2.money16 255 Q11K2.v6
noncomputable def unit := 8*unit24 16 11
markerTight account fees unit [0,0,3397312607624,22450668253360,84367952971398,169522552419504,157751501996764,48677045730622,0,0,0,0,3419024802963,4493019601659]
theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 11 16 Q11K1.money16 Q11K2.money16 :=
  reaches16 11 1 _ _ 255 Q11K2.test Q11K2.v6 (by decide) (by decide)
    (rules2 valid) Q11K2.row6.symm account (by decide +kernel)
end R16
namespace R32
noncomputable def fees := total 1 32 11 1 Q11K1.money32 Q11K2.money32 260 Q11K2.v6
noncomputable def unit := unit24 32 11
markerTight account fees unit [0,0,0,0,7267316008636,15320393513755,14955288546848,4702694515116,0,0,0,0,0,0]
theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 11 32 Q11K1.money32 Q11K2.money32 :=
  reaches32 11 1 _ _ 260 Q11K2.test Q11K2.v6 (by decide) (by decide)
    (rules2 valid) Q11K2.row6.symm account (by decide +kernel)
end R32
theorem first_11 (valid : Valid allTables) :
    EarlyAt 0 11 16 Q11K1.money16 Q11K2.money16 ∧
    EarlyAt 1 11 32 Q11K1.money32 Q11K2.money32 ∧
    EarlyAt 2 11 64 Q11K1.money64 Q11K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=11) (d:=WinH.denom 2) Q11K1.money64 Q11K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩
end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry11
-- 2026-12-18, Kasimir. Grouped opening inequalities for load 12.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry12
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
namespace R16
noncomputable def fees := total 0 16 12 1 Q12K1.money16 Q12K2.money16 269 Q12K2.v6
noncomputable def unit := 8*unit24 16 12
markerTight account fees unit [0,0,1931110441243,16835831968339,89524942528630,282821658501884,493727789260096,411328120687582,118480703193096,2721713353483,0,0,0,4757440197258,13518117530237,14936743473829]
theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 12 16 Q12K1.money16 Q12K2.money16 :=
  reaches16 12 1 _ _ 269 Q12K2.test Q12K2.v6 (by decide) (by decide)
    (rules2 valid) Q12K2.row6.symm account (by decide +kernel)
end R16
namespace R32
noncomputable def fees := total 1 32 12 2 Q12K1.money32 Q12K2.money32 274 Q12K2.v6
noncomputable def unit := unit24 32 12
markerTight account fees unit [0,0,0,7363375600889,24086536082060,43963707851561,38235164528784,11164162856900,0,0,0,0,0,0]
theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 12 32 Q12K1.money32 Q12K2.money32 :=
  reaches32 12 2 _ _ 274 Q12K2.test Q12K2.v6 (by decide) (by decide)
    (rules2 valid) Q12K2.row6.symm account (by decide +kernel)
end R32
theorem first_12 (valid : Valid allTables) :
    EarlyAt 0 12 16 Q12K1.money16 Q12K2.money16 ∧
    EarlyAt 1 12 32 Q12K1.money32 Q12K2.money32 ∧
    EarlyAt 2 12 64 Q12K1.money64 Q12K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=12) (d:=WinH.denom 2) Q12K1.money64 Q12K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩
end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry12
-- 2026-12-18, Kasimir. Grouped opening inequalities for load 13.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry13
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
namespace R16
noncomputable def fees := total 0 16 13 2 Q13K1.money16 Q13K2.money16 282 Q13K2.v6
noncomputable def unit := 8*unit24 16 13
markerTight account fees unit [0,0,10105362974041,70735861077484,315147600894714,860304620677636,1330614055897010,1006335831537544,272726059645870,6855515136606,0,0,4384960921484,19817654320151,47199227777717,45067727812034]
theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 13 16 Q13K1.money16 Q13K2.money16 :=
  reaches16 13 2 _ _ 282 Q13K2.test Q13K2.v6 (by decide) (by decide)
    (rules2 valid) Q13K2.row6.symm account (by decide +kernel)
end R16
namespace R32
noncomputable def fees := total 1 32 13 2 Q13K1.money32 Q13K2.money32 289 Q13K2.v6
noncomputable def unit := unit24 32 13
markerTight account fees unit [0,0,0,5646371730019,25712462949609,72531413775748,116941487937555,91947259530187,25155005674553,0,0,0,0,0,4610242812989,4791315774406]
theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 13 32 Q13K1.money32 Q13K2.money32 :=
  reaches32 13 2 _ _ 289 Q13K2.test Q13K2.v6 (by decide) (by decide)
    (rules2 valid) Q13K2.row6.symm account (by decide +kernel)
end R32
theorem first_13 (valid : Valid allTables) :
    EarlyAt 0 13 16 Q13K1.money16 Q13K2.money16 ∧
    EarlyAt 1 13 32 Q13K1.money32 Q13K2.money32 ∧
    EarlyAt 2 13 64 Q13K1.money64 Q13K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=13) (d:=WinH.denom 2) Q13K1.money64 Q13K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩
end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry13
-- 2026-12-18, Kasimir. Grouped opening inequalities for load 14.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry14
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
namespace R16
noncomputable def fees := total 0 16 14 3 Q14K1.money16 Q14K2.money16 295 Q14K2.v6
noncomputable def unit := 8*unit24 16 14
markerTight account fees unit [0,5093918209247,44654233340612,261363046942601,1003142570369746,2414236536423990,3357794054267388,2330481772095201,597958543520368,16225418991422,0,3052130215758,19213208389381,72628227596282,149058066546141,125467915515111]
theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 14 16 Q14K1.money16 Q14K2.money16 :=
  reaches16 14 3 _ _ 295 Q14K2.test Q14K2.v6 (by decide) (by decide)
    (rules2 valid) Q14K2.row6.symm account (by decide +kernel)
end R16
namespace R32
noncomputable def fees := total 1 32 14 3 Q14K1.money32 Q14K2.money32 303 Q14K2.v6
noncomputable def unit := unit24 32 14
markerTight account fees unit [0,0,0,20738752095685,81263742214893,201734700591166,291716194719467,209751730195633,54151012565585,0,0,0,0,6651841915968,14409397208040,13159772327336]
theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 14 32 Q14K1.money32 Q14K2.money32 :=
  reaches32 14 3 _ _ 303 Q14K2.test Q14K2.v6 (by decide) (by decide)
    (rules2 valid) Q14K2.row6.symm account (by decide +kernel)
end R32
theorem first_14 (valid : Valid allTables) :
    EarlyAt 0 14 16 Q14K1.money16 Q14K2.money16 ∧
    EarlyAt 1 14 32 Q14K1.money32 Q14K2.money32 ∧
    EarlyAt 2 14 64 Q14K1.money64 Q14K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=14) (d:=WinH.denom 2) Q14K1.money64 Q14K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩
end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry14
-- 2026-12-18, Kasimir. Grouped opening inequalities for load 15.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry15
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
namespace R16
noncomputable def fees := total 0 16 15 3 Q15K1.money16 Q15K2.money16 309 Q15K2.v6
noncomputable def unit := 8*unit24 16 15
markerTight account fees unit [0,0,23622168720323,172933674142670,870374691560135,2936894653727981,6327183710367631,8006014750635446,5143808147982983,1255921910374718,36378228410392,0,0,14037487306071,73811084110532,239974099873633,433068648044929,326256596426052]
theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 15 16 Q15K1.money16 Q15K2.money16 :=
  reaches16 15 3 _ _ 309 Q15K2.test Q15K2.v6 (by decide) (by decide)
    (rules2 valid) Q15K2.row6.symm account (by decide +kernel)
end R16
namespace R32
noncomputable def fees := total 1 32 15 3 Q15K1.money32 Q15K2.money32 317 Q15K2.v6
noncomputable def unit := unit24 32 15
markerTight account fees unit [0,0,0,13503890792520,68704817760404,236438711067056,524590209907088,688547428566400,456925569400469,111960143464653,0,0,0,0,0,21820811971789,41486209488835,33814770886326]
theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 15 32 Q15K1.money32 Q15K2.money32 :=
  reaches32 15 3 _ _ 317 Q15K2.test Q15K2.v6 (by decide) (by decide)
    (rules2 valid) Q15K2.row6.symm account (by decide +kernel)
end R32
theorem first_15 (valid : Valid allTables) :
    EarlyAt 0 15 16 Q15K1.money16 Q15K2.money16 ∧
    EarlyAt 1 15 32 Q15K1.money32 Q15K2.money32 ∧
    EarlyAt 2 15 64 Q15K1.money64 Q15K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=15) (d:=WinH.denom 2) Q15K1.money64 Q15K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩
end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry15
-- 2026-12-18, Kasimir. Grouped opening inequalities for load 16.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry16
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
namespace R16
noncomputable def fees := total 0 16 16 4 Q16K1.money16 Q16K2.money16 322 Q16K2.v6
noncomputable def unit := 8*unit24 16 16
markerTight account fees unit [0,10830003738848,95709805222062,601809245432919,2658351906231920,8009010411324986,15631978154960108,18164411225111741,10880742441485549,2538755712469063,77769789310689,0,8312642418752,56431677733484,254895369167136,727436184483086,1172226555301782,799846171964685]
theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 16 16 Q16K1.money16 Q16K2.money16 :=
  reaches16 16 4 _ _ 322 Q16K2.test Q16K2.v6 (by decide) (by decide)
    (rules2 valid) Q16K2.row6.symm account (by decide +kernel)
end R16
namespace R32
noncomputable def fees := total 1 32 16 4 Q16K1.money32 Q16K2.money32 331 Q16K2.v6
noncomputable def unit := unit24 32 16
markerTight account fees unit [0,0,0,46811853953056,208910695205608,641325858190335,1287309715242853,1548523082294460,955579795131184,223286600834123,0,0,0,0,22321465252300,65735545385116,111411716379989,82040715733160]
theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 16 32 Q16K1.money32 Q16K2.money32 :=
  reaches32 16 4 _ _ 331 Q16K2.test Q16K2.v6 (by decide) (by decide)
    (rules2 valid) Q16K2.row6.symm account (by decide +kernel)
end R32
theorem first_16 (valid : Valid allTables) :
    EarlyAt 0 16 16 Q16K1.money16 Q16K2.money16 ∧
    EarlyAt 1 16 32 Q16K1.money32 Q16K2.money32 ∧
    EarlyAt 2 16 64 Q16K1.money64 Q16K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=16) (d:=WinH.denom 2) Q16K1.money64 Q16K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩
end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry16
-- 2026-12-18, Kasimir. Grouped opening inequalities for load 17.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry17
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
namespace R16
noncomputable def fees := total 0 16 17 4 Q17K1.money16 Q17K2.money16 335 Q17K2.v6
noncomputable def unit := 8*unit24 16 17
markerTight account fees unit [0,0,45818423558884,347523770125855,1915791849903219,7544036538581141,20542086911823024,36676897136031347,39440805944532595,22157922811051496,4958118484934417,159374140626188,0,0,34902334750890,203377799471426,805468797130787,2049375541405414,2984825628494549,1862388523530526]
theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 17 16 Q17K1.money16 Q17K2.money16 :=
  reaches16 17 4 _ _ 335 Q17K2.test Q17K2.v6 (by decide) (by decide)
    (rules2 valid) Q17K2.row6.symm account (by decide +kernel)
end R16
namespace R32
noncomputable def fees := total 1 32 17 5 Q17K1.money32 Q17K2.money32 346 Q17K2.v6
noncomputable def unit := unit24 32 17
markerTight account fees unit [0,0,26866234095972,148542701423049,590653796400958,1637454697162301,3002905166864133,3336885179404924,1926881663120559,431074283423081,0,0,0,17430024865879,70230150155873,184217184769219,281766597708611,189303717007952]
theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 17 32 Q17K1.money32 Q17K2.money32 :=
  reaches32 17 5 _ _ 346 Q17K2.test Q17K2.v6 (by decide) (by decide)
    (rules2 valid) Q17K2.row6.symm account (by decide +kernel)
end R32
theorem first_17 (valid : Valid allTables) :
    EarlyAt 0 17 16 Q17K1.money16 Q17K2.money16 ∧
    EarlyAt 1 17 32 Q17K1.money32 Q17K2.money32 ∧
    EarlyAt 2 17 64 Q17K1.money64 Q17K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=17) (d:=WinH.denom 2) Q17K1.money64 Q17K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩
end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry17
