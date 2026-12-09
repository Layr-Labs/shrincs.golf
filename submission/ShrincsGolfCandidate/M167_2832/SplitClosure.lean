import ShrincsGolfCandidate.M167_2832.SplitSem
import ShrincsGolfCandidate.M167_2832.MergeSummary

/-!
# Heavy-path split: values of the two tables (`SplitClosure.lean`)
-/

namespace ShrincsGolfCandidate.M167_2832.SplitClosure

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.MergeSummary (pairTblJ)

/-- Own diagonal of the pair DP, rounded down, scale `2 ^ 256`. -/
def diagOwn : Nat → Nat
  | 1 => 0
  | 2 => 931638468967986
  | 3 => 17655879348716445
  | 4 => 181899575570861484
  | 5 => 1332991472861034401
  | 6 => 7743865812763691657
  | 7 => 37834652807534583969
  | 8 => 161357858880484003723
  | 9 => 616231673108370224514
  | 10 => 2146786669730592824239
  | 11 => 6918129941515776330626
  | 12 => 20847658294439532079496
  | 13 => 59257807229071096816534
  | 14 => 159990959120617282777448
  | 15 => 412679178864490566160837
  | 16 => 1021852955902899162819371
  | 17 => 2438869743147806887891267
  | 18 => 5630129607932831973089096
  | 19 => 12608751979432067143312811
  | 20 => 27464469852310622909228205
  | _ => 0

/-- Mean split cost of one load, scale `2 ^ 160`. -/
def costTbl : Nat → Nat
  | 1 => 1
  | 2 => 60467271
  | 3 => 978190836
  | 4 => 8628985047
  | 5 => 54777423953
  | 6 => 279044854611
  | 7 => 1208238199944
  | 8 => 4606434436474
  | 9 => 15835818907500
  | 10 => 49933911965379
  | 11 => 146285217510607
  | 12 => 402144062854810
  | 13 => 1045652579919696
  | 14 => 2588345996423212
  | 15 => 6132049341879553
  | 16 => 13966309802988233
  | 17 => 30697249389508850
  | 18 => 65323826314869298
  | 19 => 134964244954486230
  | 20 => 271396084377881906
  | _ => 2 ^ 160

/-- The two tables bound the off-diagonal second moment and the mean split cost. -/
def SplitTables : Prop := ∀ q, 1 ≤ q → q ≤ 20 →
  offF (Fin q) ≤ ((pairTblJ q - diagOwn q : Nat) : ℚ) / 2 ^ 256 ∧ meanCost (Fin q) ≤ (costTbl q : ℚ) / 2 ^ 160

end ShrincsGolfCandidate.M167_2832.SplitClosure
