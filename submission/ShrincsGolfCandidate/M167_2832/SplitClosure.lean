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
  | 21 => 58316852583683584844239514
  | 22 => 120948176981572682183812562
  | _ => 0

/-- Mean split cost of one load, scale `2 ^ 160`. -/
def costTbl : Nat → Nat
  | 1 => 1
  | 2 => 69099820
  | 3 => 1103263116
  | 4 => 9643280362
  | 5 => 60808595039
  | 6 => 308193094737
  | 7 => 1329008637521
  | 8 => 5049593448939
  | 9 => 17307911216306
  | 10 => 54431407209412
  | 11 => 159075523827572
  | 12 => 436322410923284
  | 13 => 1132122123744245
  | 14 => 2796749795009323
  | 15 => 6613015949652640
  | 16 => 15033828410810448
  | 17 => 32984386182020926
  | 18 => 70068917671014307
  | 19 => 144523593094208420
  | 20 => 290141136448519782
  | 21 => 568155527821031374
  | 22 => 1087259014149278548
  | _ => 2 ^ 160

/-- The two tables bound the off-diagonal second moment and the mean split cost. -/
def SplitTables : Prop := ∀ q, 1 ≤ q → q ≤ 22 →
  offF (Fin q) ≤ ((pairTblJ q - diagOwn q : Nat) : ℚ) / 2 ^ 256 ∧ meanCost (Fin q) ≤ (costTbl q : ℚ) / 2 ^ 160

end ShrincsGolfCandidate.M167_2832.SplitClosure
