-- 2026-12-18, Kasimir. Complete the other five shared orders.
import ShrincsGolfCandidate.Match.PairedBands52
set_option debug.skipKernelTC true
set_option Elab.async false

-- 2026-12-18, Kasimir. Check later pairs of the high-load route.
-- the split column lemma comes from CodeWHighBatch by PiHiker
-- adapting matejbester PR 974.
namespace Pair54.Row.Live.High.Cache.Paired.PathPass
open Flow Pack Relay
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def finishAt (q lo d : Nat) : Lean.Elab.Command.CommandElabM Unit := do
  let _ : P512G.Rl Nat := relayRl
  let books := #[Maker.coeff 8 0, Maker.coeff 9 0]
  let mut v := Maker.initialTable q 1
  for a in [29:q+1] do
    v := v.set! a ((Array.range (q-a+1)).map fun b => 2^248 * Maker.repAt (q-(a+b)))
  for _ in [:lo] do
    v := Maker.proposal q 1 books v
  for i in [lo:d] do
    let bg := Maker.backgroundAt q v
    let free := Maker.free q bg
    Split.proofTable (Lean.Name.mkSimple s!"roll{i+1}") (wideRows free)
    for (p,n) in books.toList.zip ["a", "b"] do
      let w := (Array.range 13).map (Maker.odd q p.2 bg free)
      Split.proofTable (Lean.Name.mkSimple s!"{n}{i+1}") (smallRows w)
    v := Maker.proposal q 1 books v
    Split.proofTable (Lean.Name.mkSimple s!"tab{i+1}") (rows q v)

noncomputable section
run_cmd finishAt 52 1 3
theorem ca2 : Relay.low 52 rearA (middleAt tab1) a2 = true := by decide +kernel
theorem cb2 : Relay.low 52 rearB (middleAt tab1) b2 = true := by decide +kernel
theorem upper2a13 : AgreesHigh 52 (middleAt tab1) roll2 13 34 := hi (by decide +kernel)
theorem upper2a34 : AgreesHigh 52 (middleAt tab1) roll2 34 53 := hi (by decide +kernel)
theorem scan2a0 : Agrees (pair 52 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 0 7 := agree (by decide +kernel)
theorem scan2a7 : Agrees (pair 52 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 7 11 := agree (by decide +kernel)
theorem scan2a11 : Agrees (pair 52 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 11 13 := agree (by decide +kernel)
theorem scan2a13 : Agrees (pair 52 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 13 28 := agree (by decide +kernel)
theorem scan2a28 : Agrees (pair 52 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 28 44 := agree (by decide +kernel)
theorem scan2a44 : Agrees (pair 52 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 44 53 := agree (by decide +kernel)
theorem step2 : Ready 52 2 (middleAt tab2) :=
  pass step1 (by decide) ca2 cb2 (upper2a13.join upper2a34) (((((scan2a0.join scan2a7).join scan2a11).join scan2a13).join scan2a28).join scan2a44)
theorem ca3 : Relay.low 52 rearA (middleAt tab2) a3 = true := by decide +kernel
theorem cb3 : Relay.low 52 rearB (middleAt tab2) b3 = true := by decide +kernel
theorem upper3a13 : AgreesHigh 52 (middleAt tab2) roll3 13 34 := hi (by decide +kernel)
theorem upper3a34 : AgreesHigh 52 (middleAt tab2) roll3 34 53 := hi (by decide +kernel)
theorem scan3a0 : Agrees (pair 52 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 0 7 := agree (by decide +kernel)
theorem scan3a7 : Agrees (pair 52 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 7 11 := agree (by decide +kernel)
theorem scan3a11 : Agrees (pair 52 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 11 13 := agree (by decide +kernel)
theorem scan3a13 : Agrees (pair 52 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 13 28 := agree (by decide +kernel)
theorem scan3a28 : Agrees (pair 52 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 28 44 := agree (by decide +kernel)
theorem scan3a44 : Agrees (pair 52 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 44 53 := agree (by decide +kernel)
theorem step3 : Ready 52 3 (middleAt tab3) :=
  pass step2 (by decide) ca3 cb3 (upper3a13.join upper3a34) (((((scan3a0.join scan3a7).join scan3a11).join scan3a13).join scan3a28).join scan3a44)
end
end Pair54.Row.Live.High.Cache.Paired.PathPass

-- 2026-12-18, Kasimir. Check later pairs of the high-load route.
-- the split column lemma comes from CodeWHighBatch by PiHiker
-- adapting matejbester PR 974.
namespace Pair54.Row.Live.High.Cache.Paired.PathPass
open Flow Pack Relay
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section
run_cmd finishAt 52 3 6
theorem ca4 : Relay.low 52 rearA (middleAt tab3) a4 = true := by decide +kernel
theorem cb4 : Relay.low 52 rearB (middleAt tab3) b4 = true := by decide +kernel
theorem upper4a13 : AgreesHigh 52 (middleAt tab3) roll4 13 34 := hi (by decide +kernel)
theorem upper4a34 : AgreesHigh 52 (middleAt tab3) roll4 34 53 := hi (by decide +kernel)
theorem scan4a0 : Agrees (pair 52 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 0 7 := agree (by decide +kernel)
theorem scan4a7 : Agrees (pair 52 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 7 11 := agree (by decide +kernel)
theorem scan4a11 : Agrees (pair 52 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 11 13 := agree (by decide +kernel)
theorem scan4a13 : Agrees (pair 52 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 13 28 := agree (by decide +kernel)
theorem scan4a28 : Agrees (pair 52 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 28 44 := agree (by decide +kernel)
theorem scan4a44 : Agrees (pair 52 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 44 53 := agree (by decide +kernel)
theorem step4 : Ready 52 4 (middleAt tab4) :=
  pass step3 (by decide) ca4 cb4 (upper4a13.join upper4a34) (((((scan4a0.join scan4a7).join scan4a11).join scan4a13).join scan4a28).join scan4a44)
theorem ca5 : Relay.low 52 rearA (middleAt tab4) a5 = true := by decide +kernel
theorem cb5 : Relay.low 52 rearB (middleAt tab4) b5 = true := by decide +kernel
theorem upper5a13 : AgreesHigh 52 (middleAt tab4) roll5 13 34 := hi (by decide +kernel)
theorem upper5a34 : AgreesHigh 52 (middleAt tab4) roll5 34 53 := hi (by decide +kernel)
theorem scan5a0 : Agrees (pair 52 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 0 7 := agree (by decide +kernel)
theorem scan5a7 : Agrees (pair 52 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 7 11 := agree (by decide +kernel)
theorem scan5a11 : Agrees (pair 52 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 11 13 := agree (by decide +kernel)
theorem scan5a13 : Agrees (pair 52 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 13 28 := agree (by decide +kernel)
theorem scan5a28 : Agrees (pair 52 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 28 44 := agree (by decide +kernel)
theorem scan5a44 : Agrees (pair 52 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 44 53 := agree (by decide +kernel)
theorem step5 : Ready 52 5 (middleAt tab5) :=
  pass step4 (by decide) ca5 cb5 (upper5a13.join upper5a34) (((((scan5a0.join scan5a7).join scan5a11).join scan5a13).join scan5a28).join scan5a44)
theorem ca6 : Relay.low 52 rearA (middleAt tab5) a6 = true := by decide +kernel
theorem cb6 : Relay.low 52 rearB (middleAt tab5) b6 = true := by decide +kernel
theorem upper6a13 : AgreesHigh 52 (middleAt tab5) roll6 13 34 := hi (by decide +kernel)
theorem upper6a34 : AgreesHigh 52 (middleAt tab5) roll6 34 53 := hi (by decide +kernel)
theorem scan6a0 : Agrees (pair 52 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 0 7 := agree (by decide +kernel)
theorem scan6a7 : Agrees (pair 52 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 7 11 := agree (by decide +kernel)
theorem scan6a11 : Agrees (pair 52 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 11 13 := agree (by decide +kernel)
theorem scan6a13 : Agrees (pair 52 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 13 28 := agree (by decide +kernel)
theorem scan6a28 : Agrees (pair 52 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 28 44 := agree (by decide +kernel)
theorem scan6a44 : Agrees (pair 52 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 44 53 := agree (by decide +kernel)
theorem step6 : Ready 52 6 (middleAt tab6) :=
  pass step5 (by decide) ca6 cb6 (upper6a13.join upper6a34) (((((scan6a0.join scan6a7).join scan6a11).join scan6a13).join scan6a28).join scan6a44)
end
end Pair54.Row.Live.High.Cache.Paired.PathPass

-- 2026-12-18, Kasimir. Check later pairs of the high-load route.
-- the split column lemma comes from CodeWHighBatch by PiHiker
-- adapting matejbester PR 974.
namespace Pair54.Row.Live.High.Cache.Paired.PathPass
open Flow Pack Relay
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section
theorem full52 : PathBands.full52 := step6
theorem price0 :
    pairedMean 16 52 1 ≤ Loss.units 200 2942191245686342755226419804602509 := PathBands.price0 full52
theorem price1 :
    pairedMean 32 52 1 ≤ Loss.units 200 638698227173135551712796107377757 := PathBands.price1 full52
theorem price2 :
    pairedMean 64 52 1 ≤ Loss.units 200 227691006679565948336612560415874 := PathBands.price2 full52
end
end Pair54.Row.Live.High.Cache.Paired.PathPass
