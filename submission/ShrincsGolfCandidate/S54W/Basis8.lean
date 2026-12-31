import ShrincsGolfCandidate.S2795.PairKRb
import ShrincsGolfCandidate.S54W.Link7
import ShrincsGolfCandidate.S54W.Last
set_option debug.skipKernelTC true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
open Pair54.Last Pair54.Clip
def powerAt (k j : Nat) (xs : List Nat) :=
  let p := if k == 1 then pos1 else pos2
  let n := if k == 1 then neg1 else neg2
  let a := polyValue j p
  let b := polyValue j n
  decide (b ≤ a) && up ((a-b)*2^96) (1020^(j+k)) == xs.getD j 0
def coeff1 : List Nat := [0,178499435729945797115789139,6890087178191955246374596046,16696598920063399043460467434,25232670601605716167846139579,32294766968979888361254524489,38086713457732797314633661023,42839220783506054004288832806,46756627994714034031952284700,50008424788207531427471130994,52730693740960438455904223242,55030685066084765975634152180,56992112920283995293927111619,58680101698310422296978170980,60145372282690602940850389367,61427597455612929529958429975,62558007474757099171880703646,63561376995418133342026304738,64457526061578163642455195453,65262450072671703176996977351,65989170962272286437839947991,66648380591478594291381648303,67248929712542718397808701353,67798202059424249628632577755,68302402697331819473939560330,68766782042899402001000644577,69195811311501125693878383567,69593321027215895843632231732,69962611231435561099443604807]
def coeff2 : List Nat := [0,428240967069434305467513,917864877350822751178103393,4537790957962206768648138391,9561187904702254548576645414,14962657241244585027991484506,20189131586711689129984797520,24997019526395389762494251516,29310573330418663743923266231,33135839781799181469657421105,36513891803648923187657435568,39497102641666120415976587605,42137952182584446165070132383,44484318535715728939850026841,46577967259229512548277529958,48454518237044594544942395714,50144021668653487400685275312,51671722917942876060896084568,53058825572807828611130496813,54323176111390986220321498258,55479847891799937762710133905,56541626352552039099789131227,57519406704326765879636667352,58422517854685161013910138592,59258985751585271927845635228,60035747654202275691767395991,60758826915605903087065863482,61433476061926914237012211152,62064294406403140890638139283]
def ValidPowers : Prop :=
  powerAt 1 0 coeff1 = true ∧
  powerAt 1 1 coeff1 = true ∧
  powerAt 1 2 coeff1 = true ∧
  powerAt 1 3 coeff1 = true ∧
  powerAt 1 4 coeff1 = true ∧
  powerAt 1 5 coeff1 = true ∧
  powerAt 1 6 coeff1 = true ∧
  powerAt 1 7 coeff1 = true ∧
  powerAt 1 8 coeff1 = true ∧
  powerAt 1 9 coeff1 = true ∧
  powerAt 1 10 coeff1 = true ∧
  powerAt 1 11 coeff1 = true ∧
  powerAt 1 12 coeff1 = true ∧
  powerAt 1 13 coeff1 = true ∧
  powerAt 1 14 coeff1 = true ∧
  powerAt 1 15 coeff1 = true ∧
  powerAt 1 16 coeff1 = true ∧
  powerAt 1 17 coeff1 = true ∧
  powerAt 1 18 coeff1 = true ∧
  powerAt 1 19 coeff1 = true ∧
  powerAt 1 20 coeff1 = true ∧
  powerAt 1 21 coeff1 = true ∧
  powerAt 1 22 coeff1 = true ∧
  powerAt 1 23 coeff1 = true ∧
  powerAt 1 24 coeff1 = true ∧
  powerAt 1 25 coeff1 = true ∧
  powerAt 1 26 coeff1 = true ∧
  powerAt 1 27 coeff1 = true ∧
  powerAt 1 28 coeff1 = true ∧
  powerAt 2 0 coeff2 = true ∧
  powerAt 2 1 coeff2 = true ∧
  powerAt 2 2 coeff2 = true ∧
  powerAt 2 3 coeff2 = true ∧
  powerAt 2 4 coeff2 = true ∧
  powerAt 2 5 coeff2 = true ∧
  powerAt 2 6 coeff2 = true ∧
  powerAt 2 7 coeff2 = true ∧
  powerAt 2 8 coeff2 = true ∧
  powerAt 2 9 coeff2 = true ∧
  powerAt 2 10 coeff2 = true ∧
  powerAt 2 11 coeff2 = true ∧
  powerAt 2 12 coeff2 = true ∧
  powerAt 2 13 coeff2 = true ∧
  powerAt 2 14 coeff2 = true ∧
  powerAt 2 15 coeff2 = true ∧
  powerAt 2 16 coeff2 = true ∧
  powerAt 2 17 coeff2 = true ∧
  powerAt 2 18 coeff2 = true ∧
  powerAt 2 19 coeff2 = true ∧
  powerAt 2 20 coeff2 = true ∧
  powerAt 2 21 coeff2 = true ∧
  powerAt 2 22 coeff2 = true ∧
  powerAt 2 23 coeff2 = true ∧
  powerAt 2 24 coeff2 = true ∧
  powerAt 2 25 coeff2 = true ∧
  powerAt 2 26 coeff2 = true ∧
  powerAt 2 27 coeff2 = true ∧
  powerAt 2 28 coeff2 = true
def powerCut (k j e : Nat) :=
  up ((if k == 1 then coeff1 else coeff2).getD j 0 * 2^e) (2^96)
def termCut (q : Nat) (s : P512S.St) :=
  let row := fun (k e : Nat) => (List.range (min q 8 + 1)).map fun a =>
    (List.range (q-a+1)).map fun b =>
      List.replicate (q-a-b+1) (powerCut k (if a < 8 then a else a+b) e)
  let g := (List.range (q+1)).map fun a => powerCut 1 a s.h1
  let tri := fun (e : Nat) => (List.range (q+1)).map fun a =>
    (List.range (q-a+1)).map fun b => up (g.getD a 0 * g.getD b 0) (2^e)
  s.W == row 1 s.eW && s.V == row 2 s.eV && s.Y == row 1 s.eY &&
  s.n1.g == g && s.n1.E == tri 0 && s.eE ≤ 2*s.h1 && s.E == tri (2*s.h1-s.eE)
noncomputable def source5 (i q : Nat) := (if i == 2 then src2 else if i == 1 then src1 else src0).getD (q-1) ⟨0,0,0,0,0,0,[],[],[],[]⟩
noncomputable def src2New : List Source := src2.set 15 { source5 2 16 with raw := 595975781404853811709890116410468838891339939170269749 }
noncomputable def src1New : List Source := src1.set 15 { source5 1 16 with raw := 1020914001855337145891170368968946035601978233889310886 }
noncomputable def src0New : List Source := src0.set 15 { source5 0 16 with raw := 7669386081891575533560328922998216456662644210584351230 }
noncomputable def source7 (i q : Nat) := (if i == 2 then src2New else if i == 1 then src1New else src0New).getD (q-1) ⟨0,0,0,0,0,0,[],[],[],[]⟩
def Unchanged7 : Prop :=
  source7 0 1 = source5 0 1 ∧
  source7 0 2 = source5 0 2 ∧
  source7 0 3 = source5 0 3 ∧
  source7 0 4 = source5 0 4 ∧
  source7 0 5 = source5 0 5 ∧
  source7 0 6 = source5 0 6 ∧
  source7 0 7 = source5 0 7 ∧
  source7 0 8 = source5 0 8 ∧
  source7 0 9 = source5 0 9 ∧
  source7 0 10 = source5 0 10 ∧
  source7 0 11 = source5 0 11 ∧
  source7 0 12 = source5 0 12 ∧
  source7 0 13 = source5 0 13 ∧
  source7 0 14 = source5 0 14 ∧
  source7 0 15 = source5 0 15 ∧
  source7 0 17 = source5 0 17 ∧
  source7 0 18 = source5 0 18 ∧
  source7 0 19 = source5 0 19 ∧
  source7 0 20 = source5 0 20 ∧
  source7 0 21 = source5 0 21 ∧
  source7 0 22 = source5 0 22 ∧
  source7 0 23 = source5 0 23 ∧
  source7 0 24 = source5 0 24 ∧
  source7 0 25 = source5 0 25 ∧
  source7 0 26 = source5 0 26 ∧
  source7 0 27 = source5 0 27 ∧
  source7 0 28 = source5 0 28 ∧
  source7 1 1 = source5 1 1 ∧
  source7 1 2 = source5 1 2 ∧
  source7 1 3 = source5 1 3 ∧
  source7 1 4 = source5 1 4 ∧
  source7 1 5 = source5 1 5 ∧
  source7 1 6 = source5 1 6 ∧
  source7 1 7 = source5 1 7 ∧
  source7 1 8 = source5 1 8 ∧
  source7 1 9 = source5 1 9 ∧
  source7 1 10 = source5 1 10 ∧
  source7 1 11 = source5 1 11 ∧
  source7 1 12 = source5 1 12 ∧
  source7 1 13 = source5 1 13 ∧
  source7 1 14 = source5 1 14 ∧
  source7 1 15 = source5 1 15 ∧
  source7 1 17 = source5 1 17 ∧
  source7 1 18 = source5 1 18 ∧
  source7 1 19 = source5 1 19 ∧
  source7 1 20 = source5 1 20 ∧
  source7 1 21 = source5 1 21 ∧
  source7 1 22 = source5 1 22 ∧
  source7 1 23 = source5 1 23 ∧
  source7 1 24 = source5 1 24 ∧
  source7 1 25 = source5 1 25 ∧
  source7 1 26 = source5 1 26 ∧
  source7 1 27 = source5 1 27 ∧
  source7 1 28 = source5 1 28 ∧
  source7 2 1 = source5 2 1 ∧
  source7 2 2 = source5 2 2 ∧
  source7 2 3 = source5 2 3 ∧
  source7 2 4 = source5 2 4 ∧
  source7 2 5 = source5 2 5 ∧
  source7 2 6 = source5 2 6 ∧
  source7 2 7 = source5 2 7 ∧
  source7 2 8 = source5 2 8 ∧
  source7 2 9 = source5 2 9 ∧
  source7 2 10 = source5 2 10 ∧
  source7 2 11 = source5 2 11 ∧
  source7 2 12 = source5 2 12 ∧
  source7 2 13 = source5 2 13 ∧
  source7 2 14 = source5 2 14 ∧
  source7 2 15 = source5 2 15 ∧
  source7 2 17 = source5 2 17 ∧
  source7 2 18 = source5 2 18 ∧
  source7 2 19 = source5 2 19 ∧
  source7 2 20 = source5 2 20 ∧
  source7 2 21 = source5 2 21 ∧
  source7 2 22 = source5 2 22 ∧
  source7 2 23 = source5 2 23 ∧
  source7 2 24 = source5 2 24 ∧
  source7 2 25 = source5 2 25 ∧
  source7 2 26 = source5 2 26 ∧
  source7 2 27 = source5 2 27 ∧
  source7 2 28 = source5 2 28
end Pair54.Window
