import ShrincsGolfCandidate.Match.PairedBudget
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Total the chosen integer prices over all eight windows.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
open KeyW Input
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan (readBoth)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def upperRows : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 6500732990467, 40374643226929, 17674721243107, 64036129727156, 213577614454300, 663603362974748, 1932807616828912, 5317605422012202, 13931744855026818, 34963855519418264, 84593784939765739, 197566332382712361, 448805080840915266, 992421487098655398, 2144727817245715795, 4524887151493812305, 9372981697200149890, 19085611286318505602, 38189702676063928926, 75345191778776677720, 146387790335227200308, 280972207841111308612, 533401991343697838511, 1015700808991084710392],
   [0, 0, 0, 0, 0, 1195532228406, 7017659134074, 3423612521980, 11664725709822, 36887612234793, 109328350314404, 305313201389042, 809035042411637, 2049193137271188, 4991768763978500, 11751607218432057, 26839071642912375, 59649486143404296, 129271286735106122, 274341002770353941, 569919007349236542, 1162634095871640140, 2334687739670912714, 4607410606728806319, 8996341576446811008, 17261812628180426947, 32722648079166474186, 61341399573947676070, 113800916800303781204],
   [0, 0, 0, 0, 0, 518019611415, 2617078829841, 3169204679238, 10766806592408, 33792869768314, 99349886042799, 275157209926406, 722818778792796, 1814856214350139, 4384338413782964, 10242638331535264, 23227268007609231, 51296936668145474, 110625643559864968, 233649296303589688, 483937528186304941, 985460420027246405, 1976314536279632016, 3905400115447345056, 7632633433153106500, 14714761615361986447, 28067095273240535889, 53018451561554243510, 99265209833118478394]]

def upperPrice : Charges.Raw := fun k q => (upperRows.getD k []).getD q 0

def rates : Prices :=
  ⟨upperPrice, fun _ _ => 0, fun k q => if 6 ≤ q ∧ q ≤ 10 then 0 else (getBill k q).last, fun _ _ => 0⟩

theorem totalH :
    subtotal readBoth (cap rates) WinH.numer WinH.denom inputH ≤ WinH.x := by
  decide +kernel

theorem totalI :
    subtotal readBoth (cap rates) WinI.numer WinI.denom inputI ≤ WinI.x := by
  decide +kernel

theorem totalJ :
    subtotal readBoth (cap rates) WinJ.numer WinJ.denom inputJ ≤ WinJ.x := by
  decide +kernel

theorem totalK :
    subtotal readBoth (cap rates) WinK.numer WinK.denom inputK ≤ WinK.x := by
  decide +kernel

theorem totalL :
    subtotal readBoth (cap rates) WinL.numer WinL.denom inputL ≤ WinL.x := by
  decide +kernel

theorem totalM :
    subtotal readBoth (cap rates) WinM.numer WinM.denom inputM ≤ WinM.x := by
  decide +kernel

theorem totalN :
    subtotal readBoth (cap rates) WinN.numer WinN.denom inputN ≤ WinN.x := by
  decide +kernel

theorem totalO :
    subtotal readBoth (cap rates) WinO.numer WinO.denom inputO ≤ WinO.x := by
  decide +kernel

theorem total : Totaled readBoth (cap rates) :=
  ⟨totalH,totalI,totalJ,totalK,totalL,totalM,totalN,totalO⟩

theorem signed (m : Measured readBoth) (w : Proved rates) (tail : EndPrices) :
    SignedCoverage := covered m w total tail

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
