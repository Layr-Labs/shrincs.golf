import ShrincsGolfCandidate.Caps2833.Occupancy.RGWeight16A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RGWeight16A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RGWeight16A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RGWeight16A0
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
namespace F5Caps2833.Occupancy.NumericWeights.W16
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def packed:Nat→Nat
| 0=>w0
| 1=>w1
| 2=>w2
| 3=>w3
| 4=>w4
| 5=>w5
| 6=>w6
| 7=>w7
| 8=>w8
| 9=>w9
| 10=>w10
| 11=>w11
| 12=>w12
| 13=>w13
| 14=>w14
| 15=>w15
| 16=>w16
| 17=>w17
| 18=>w18
| 19=>w19
| 20=>w20
| 21=>w21
| 22=>w22
| 23=>w23
| 24=>w24
| 25=>w25
| 26=>w26
| 27=>w27
| 28=>w28
| 29=>w29
| 30=>w30
| 31=>w31
| 32=>w32
| 33=>w33
| 34=>w34
| 35=>w35
| 36=>w36
| 37=>w37
| 38=>w38
| 39=>w39
| 40=>w40
| 41=>w41
| 42=>w42
| 43=>w43
| 44=>w44
| 45=>w45
| 46=>w46
| 47=>w47
| 48=>w48
| 49=>w49
| 50=>w50
| 51=>w51
| 52=>w52
| 53=>w53
| 54=>w54
| 55=>w55
| 56=>w56
| 57=>w57
| 58=>w58
| 59=>w59
| 60=>w60
| 61=>w61
| 62=>w62
| 63=>w63
| _=>0
def get (n k:Nat):Nat:=word (packed n) k
private theorem cert (n:Nat) (hn:n≤63):WeightOK 16 n (packed n)=true:=by
 interval_cases n
 · exact c0
 · exact c1
 · exact c2
 · exact c3
 · exact c4
 · exact c5
 · exact c6
 · exact c7
 · exact c8
 · exact c9
 · exact c10
 · exact c11
 · exact c12
 · exact c13
 · exact c14
 · exact c15
 · exact c16
 · exact c17
 · exact c18
 · exact c19
 · exact c20
 · exact c21
 · exact c22
 · exact c23
 · exact c24
 · exact c25
 · exact c26
 · exact c27
 · exact c28
 · exact c29
 · exact c30
 · exact c31
 · exact c32
 · exact c33
 · exact c34
 · exact c35
 · exact c36
 · exact c37
 · exact c38
 · exact c39
 · exact c40
 · exact c41
 · exact c42
 · exact c43
 · exact c44
 · exact c45
 · exact c46
 · exact c47
 · exact c48
 · exact c49
 · exact c50
 · exact c51
 · exact c52
 · exact c53
 · exact c54
 · exact c55
 · exact c56
 · exact c57
 · exact c58
 · exact c59
 · exact c60
 · exact c61
 · exact c62
 · exact c63
theorem sound (n k:Nat) (hn:n≤63):get n k=bin 16 n k:=(weight_value (cert n hn) k).symm
#print axioms sound
end F5Caps2833.Occupancy.NumericWeights.W16
