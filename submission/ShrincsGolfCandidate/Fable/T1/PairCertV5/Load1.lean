import ShrincsGolfCandidate.Fable.T1.BgsRhoTables

/-! Kernel certificates for the V5 pair recurrence at load 1. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.Load1

open PairDP.V5 BgsRhoTables
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private def values1 : Values :=
  ⟨#[0, 90145258407060424978754507120854457423888083171292321349108047544320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step1 :
    layer v5LocalTables 1 8 initial = values1 := by
  decide +kernel

private def values2 : Values :=
  ⟨#[0, 70178953215198458440951402497940040247936995962418259558400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step2 :
    layer v5LocalTables 1 7 values1 = values2 := by
  decide +kernel

private def values3 : Values :=
  ⟨#[0, 54634992027437216654378894557697768694959640871510, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step3 :
    layer v5LocalTables 1 6 values2 = values3 := by
  decide +kernel

private def values4 : Values :=
  ⟨#[0, 42533868305001719458745752424844246432024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step4 :
    layer v5LocalTables 1 5 values3 = values4 := by
  decide +kernel

private def values5 : Values :=
  ⟨#[0, 33113026759090594434740303101755, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step5 :
    layer v5LocalTables 1 4 values4 = values5 := by
  decide +kernel

private def values6 : Values :=
  ⟨#[0, 25778810741728642082017, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step6 :
    layer v5LocalTables 1 3 values5 = values6 := by
  decide +kernel

private def values7 : Values :=
  ⟨#[0, 20069052826028, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step7 :
    layer v5LocalTables 1 2 values6 = values7 := by
  decide +kernel

private def values8 : Values :=
  ⟨#[0, 15624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step8 :
    layer v5LocalTables 1 1 values7 = values8 := by
  decide +kernel

private def values9 : Values :=
  ⟨#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (Array.replicate 11 #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0]])⟩

private theorem step9 :
    layer v5LocalTables 1 0 values8 = values9 := by
  decide +kernel

private theorem final_value : fromInitialOwners 1 values9 = 1 := by
  decide +kernel

theorem pairNum_eq : pairNum v5LocalTables 1 = 1 := by
  have hLayers : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  simpa only [pairNum, hLayers, List.foldr_cons, List.foldr_nil, step1, step2, step3, step4, step5, step6, step7, step8, step9] using final_value

end ShrincsGolfCandidate.Fable.T1.PairCertV5.Load1
