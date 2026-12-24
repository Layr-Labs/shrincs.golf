-- 2026-12-18, Kasimir. Group upper route charges by load.
import ShrincsGolfCandidate.Match.PairedGroupX
import ShrincsGolfCandidate.Match.PairedCarry52
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Apply the staged transition to the common paired layout.
-- Uses the factored head comparisons from CodeWHighBatch by PiHiker via matejbester PR 974.
namespace Pair54.Row.Live.High.Cache.Paired.Direct.Q43
open Flow Pack
open ShrincsGolfCandidate.J9.Stride91.Price.Batch (upper)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

section
open PathPass Relay
run_cmd relayAt 43 6
theorem init0 : sameAt 43 (Pack.layers 43 1 0) tab0 = true := by decide +kernel
theorem init : Ready 43 0 (saved 43 tab0) := by
  rw [← start_saved init0]
  exact readSteps (.inl rfl) (by decide)
theorem ca1 : Relay.low 43 rearA (saved 43 tab0) a1 = true := by decide +kernel
theorem cb1 : Relay.low 43 rearB (saved 43 tab0) b1 = true := by decide +kernel
theorem upper1a13 : AgreesHigh 43 (saved 43 tab0) roll1 13 24 := hi (by decide +kernel)
theorem upper1a24 : AgreesHigh 43 (saved 43 tab0) roll1 24 34 := hi (by decide +kernel)
theorem upper1a34 : AgreesHigh 43 (saved 43 tab0) roll1 34 41 := hi (by decide +kernel)
theorem upper1a41 : AgreesHigh 43 (saved 43 tab0) roll1 41 44 := hi (by decide +kernel)
theorem scan1a0 : Agrees (pair 43 (saved 43 tab0) a1 b1 roll1) (middleAt tab1) 0 5 := agree (by decide +kernel)
theorem scan1a5 : Agrees (pair 43 (saved 43 tab0) a1 b1 roll1) (middleAt tab1) 5 8 := agree (by decide +kernel)
theorem scan1a8 : Agrees (pair 43 (saved 43 tab0) a1 b1 roll1) (middleAt tab1) 8 11 := agree (by decide +kernel)
theorem scan1a11 : Agrees (pair 43 (saved 43 tab0) a1 b1 roll1) (middleAt tab1) 11 13 := agree (by decide +kernel)
theorem scan1a13 : Agrees (pair 43 (saved 43 tab0) a1 b1 roll1) (middleAt tab1) 13 22 := agree (by decide +kernel)
theorem scan1a22 : Agrees (pair 43 (saved 43 tab0) a1 b1 roll1) (middleAt tab1) 22 32 := agree (by decide +kernel)
theorem scan1a32 : Agrees (pair 43 (saved 43 tab0) a1 b1 roll1) (middleAt tab1) 32 39 := agree (by decide +kernel)
theorem scan1a39 : Agrees (pair 43 (saved 43 tab0) a1 b1 roll1) (middleAt tab1) 39 44 := agree (by decide +kernel)
theorem step1 : Ready 43 1 (middleAt tab1) :=
  PathPass.pass init (by decide) ca1 cb1 (((upper1a13.join upper1a24).join upper1a34).join upper1a41) (((((((scan1a0.join scan1a5).join scan1a8).join scan1a11).join scan1a13).join scan1a22).join scan1a32).join scan1a39)
theorem ca2 : Relay.low 43 rearA (middleAt tab1) a2 = true := by decide +kernel
theorem cb2 : Relay.low 43 rearB (middleAt tab1) b2 = true := by decide +kernel
theorem upper2a13 : AgreesHigh 43 (middleAt tab1) roll2 13 24 := hi (by decide +kernel)
theorem upper2a24 : AgreesHigh 43 (middleAt tab1) roll2 24 34 := hi (by decide +kernel)
theorem upper2a34 : AgreesHigh 43 (middleAt tab1) roll2 34 41 := hi (by decide +kernel)
theorem upper2a41 : AgreesHigh 43 (middleAt tab1) roll2 41 44 := hi (by decide +kernel)
theorem scan2a0 : Agrees (pair 43 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 0 5 := agree (by decide +kernel)
theorem scan2a5 : Agrees (pair 43 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 5 8 := agree (by decide +kernel)
theorem scan2a8 : Agrees (pair 43 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 8 11 := agree (by decide +kernel)
theorem scan2a11 : Agrees (pair 43 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 11 13 := agree (by decide +kernel)
theorem scan2a13 : Agrees (pair 43 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 13 22 := agree (by decide +kernel)
theorem scan2a22 : Agrees (pair 43 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 22 32 := agree (by decide +kernel)
theorem scan2a32 : Agrees (pair 43 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 32 39 := agree (by decide +kernel)
theorem scan2a39 : Agrees (pair 43 (middleAt tab1) a2 b2 roll2) (middleAt tab2) 39 44 := agree (by decide +kernel)
theorem step2 : Ready 43 2 (middleAt tab2) :=
  PathPass.pass step1 (by decide) ca2 cb2 (((upper2a13.join upper2a24).join upper2a34).join upper2a41) (((((((scan2a0.join scan2a5).join scan2a8).join scan2a11).join scan2a13).join scan2a22).join scan2a32).join scan2a39)
theorem ca3 : Relay.low 43 rearA (middleAt tab2) a3 = true := by decide +kernel
theorem cb3 : Relay.low 43 rearB (middleAt tab2) b3 = true := by decide +kernel
theorem upper3a13 : AgreesHigh 43 (middleAt tab2) roll3 13 24 := hi (by decide +kernel)
theorem upper3a24 : AgreesHigh 43 (middleAt tab2) roll3 24 34 := hi (by decide +kernel)
theorem upper3a34 : AgreesHigh 43 (middleAt tab2) roll3 34 41 := hi (by decide +kernel)
theorem upper3a41 : AgreesHigh 43 (middleAt tab2) roll3 41 44 := hi (by decide +kernel)
theorem scan3a0 : Agrees (pair 43 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 0 5 := agree (by decide +kernel)
theorem scan3a5 : Agrees (pair 43 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 5 8 := agree (by decide +kernel)
theorem scan3a8 : Agrees (pair 43 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 8 11 := agree (by decide +kernel)
theorem scan3a11 : Agrees (pair 43 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 11 13 := agree (by decide +kernel)
theorem scan3a13 : Agrees (pair 43 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 13 22 := agree (by decide +kernel)
theorem scan3a22 : Agrees (pair 43 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 22 32 := agree (by decide +kernel)
theorem scan3a32 : Agrees (pair 43 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 32 39 := agree (by decide +kernel)
theorem scan3a39 : Agrees (pair 43 (middleAt tab2) a3 b3 roll3) (middleAt tab3) 39 44 := agree (by decide +kernel)
theorem step3 : Ready 43 3 (middleAt tab3) :=
  PathPass.pass step2 (by decide) ca3 cb3 (((upper3a13.join upper3a24).join upper3a34).join upper3a41) (((((((scan3a0.join scan3a5).join scan3a8).join scan3a11).join scan3a13).join scan3a22).join scan3a32).join scan3a39)
theorem ca4 : Relay.low 43 rearA (middleAt tab3) a4 = true := by decide +kernel
theorem cb4 : Relay.low 43 rearB (middleAt tab3) b4 = true := by decide +kernel
theorem upper4a13 : AgreesHigh 43 (middleAt tab3) roll4 13 24 := hi (by decide +kernel)
theorem upper4a24 : AgreesHigh 43 (middleAt tab3) roll4 24 34 := hi (by decide +kernel)
theorem upper4a34 : AgreesHigh 43 (middleAt tab3) roll4 34 41 := hi (by decide +kernel)
theorem upper4a41 : AgreesHigh 43 (middleAt tab3) roll4 41 44 := hi (by decide +kernel)
theorem scan4a0 : Agrees (pair 43 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 0 5 := agree (by decide +kernel)
theorem scan4a5 : Agrees (pair 43 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 5 8 := agree (by decide +kernel)
theorem scan4a8 : Agrees (pair 43 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 8 11 := agree (by decide +kernel)
theorem scan4a11 : Agrees (pair 43 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 11 13 := agree (by decide +kernel)
theorem scan4a13 : Agrees (pair 43 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 13 22 := agree (by decide +kernel)
theorem scan4a22 : Agrees (pair 43 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 22 32 := agree (by decide +kernel)
theorem scan4a32 : Agrees (pair 43 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 32 39 := agree (by decide +kernel)
theorem scan4a39 : Agrees (pair 43 (middleAt tab3) a4 b4 roll4) (middleAt tab4) 39 44 := agree (by decide +kernel)
theorem step4 : Ready 43 4 (middleAt tab4) :=
  PathPass.pass step3 (by decide) ca4 cb4 (((upper4a13.join upper4a24).join upper4a34).join upper4a41) (((((((scan4a0.join scan4a5).join scan4a8).join scan4a11).join scan4a13).join scan4a22).join scan4a32).join scan4a39)
theorem ca5 : Relay.low 43 rearA (middleAt tab4) a5 = true := by decide +kernel
theorem cb5 : Relay.low 43 rearB (middleAt tab4) b5 = true := by decide +kernel
theorem upper5a13 : AgreesHigh 43 (middleAt tab4) roll5 13 24 := hi (by decide +kernel)
theorem upper5a24 : AgreesHigh 43 (middleAt tab4) roll5 24 34 := hi (by decide +kernel)
theorem upper5a34 : AgreesHigh 43 (middleAt tab4) roll5 34 41 := hi (by decide +kernel)
theorem upper5a41 : AgreesHigh 43 (middleAt tab4) roll5 41 44 := hi (by decide +kernel)
theorem scan5a0 : Agrees (pair 43 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 0 5 := agree (by decide +kernel)
theorem scan5a5 : Agrees (pair 43 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 5 8 := agree (by decide +kernel)
theorem scan5a8 : Agrees (pair 43 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 8 11 := agree (by decide +kernel)
theorem scan5a11 : Agrees (pair 43 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 11 13 := agree (by decide +kernel)
theorem scan5a13 : Agrees (pair 43 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 13 22 := agree (by decide +kernel)
theorem scan5a22 : Agrees (pair 43 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 22 32 := agree (by decide +kernel)
theorem scan5a32 : Agrees (pair 43 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 32 39 := agree (by decide +kernel)
theorem scan5a39 : Agrees (pair 43 (middleAt tab4) a5 b5 roll5) (middleAt tab5) 39 44 := agree (by decide +kernel)
theorem step5 : Ready 43 5 (middleAt tab5) :=
  PathPass.pass step4 (by decide) ca5 cb5 (((upper5a13.join upper5a24).join upper5a34).join upper5a41) (((((((scan5a0.join scan5a5).join scan5a8).join scan5a11).join scan5a13).join scan5a22).join scan5a32).join scan5a39)
theorem ca6 : Relay.low 43 rearA (middleAt tab5) a6 = true := by decide +kernel
theorem cb6 : Relay.low 43 rearB (middleAt tab5) b6 = true := by decide +kernel
theorem upper6a13 : AgreesHigh 43 (middleAt tab5) roll6 13 24 := hi (by decide +kernel)
theorem upper6a24 : AgreesHigh 43 (middleAt tab5) roll6 24 34 := hi (by decide +kernel)
theorem upper6a34 : AgreesHigh 43 (middleAt tab5) roll6 34 41 := hi (by decide +kernel)
theorem upper6a41 : AgreesHigh 43 (middleAt tab5) roll6 41 44 := hi (by decide +kernel)
theorem scan6a0 : Agrees (pair 43 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 0 5 := agree (by decide +kernel)
theorem scan6a5 : Agrees (pair 43 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 5 8 := agree (by decide +kernel)
theorem scan6a8 : Agrees (pair 43 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 8 11 := agree (by decide +kernel)
theorem scan6a11 : Agrees (pair 43 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 11 13 := agree (by decide +kernel)
theorem scan6a13 : Agrees (pair 43 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 13 22 := agree (by decide +kernel)
theorem scan6a22 : Agrees (pair 43 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 22 32 := agree (by decide +kernel)
theorem scan6a32 : Agrees (pair 43 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 32 39 := agree (by decide +kernel)
theorem scan6a39 : Agrees (pair 43 (middleAt tab5) a6 b6 roll6) (middleAt tab6) 39 44 := agree (by decide +kernel)
theorem step6 : Ready 43 6 (middleAt tab6) :=
  PathPass.pass step5 (by decide) ca6 cb6 (((upper6a13.join upper6a24).join upper6a34).join upper6a41) (((((((scan6a0.join scan6a5).join scan6a8).join scan6a11).join scan6a13).join scan6a22).join scan6a32).join scan6a39)
end
section
open PathBands
run_cmd whole 43
theorem good : FitsAt 43 (lim 12) (middleAt middle52) (scalar 43 1 6) := step6
theorem n1a0 : Agrees (Pack.step 43 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 0 19 := agree (by decide +kernel)
theorem n1a19 : Agrees (Pack.step 43 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 19 29 := agree (by decide +kernel)
theorem n1a29 : Agrees (Pack.step 43 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 29 36 := agree (by decide +kernel)
theorem n1a36 : Agrees (Pack.step 43 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 36 42 := agree (by decide +kernel)
theorem n1a42 : Agrees (Pack.step 43 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 42 44 := agree (by decide +kernel)
theorem n1all : Agrees (Pack.step 43 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 0 44 := ((((n1a0.join n1a19).join n1a29).join n1a36).join n1a42)
theorem s1all : Agrees (Pack.step 43 1 (grid 16 1 true) (middleAt middle52)) (broadAt sh) 0 44 :=
  reuse n1all (agree (by decide +kernel)) (agree (by decide +kernel))
theorem w1all : Agrees (Pack.step 43 1 (grid 32 1 false) (middleAt middle52)) (broadAt wh) 0 44 :=
  reuse n1all (agree (by decide +kernel)) (agree (by decide +kernel))
theorem n0a0 : Agrees (Pack.step 43 0 start1 (broadAt nh)) (rootAt nr) 0 19 := agree (by decide +kernel)
theorem n0a19 : Agrees (Pack.step 43 0 start1 (broadAt nh)) (rootAt nr) 19 29 := agree (by decide +kernel)
theorem n0a29 : Agrees (Pack.step 43 0 start1 (broadAt nh)) (rootAt nr) 29 36 := agree (by decide +kernel)
theorem n0a36 : Agrees (Pack.step 43 0 start1 (broadAt nh)) (rootAt nr) 36 42 := agree (by decide +kernel)
theorem n0a42 : Agrees (Pack.step 43 0 start1 (broadAt nh)) (rootAt nr) 42 44 := agree (by decide +kernel)
theorem n0all : Agrees (Pack.step 43 0 start1 (broadAt nh)) (rootAt nr) 0 44 := ((((n0a0.join n0a19).join n0a29).join n0a36).join n0a42)
theorem s0a0 : Agrees (Pack.step 43 0 start1 (broadAt sh)) (rootAt sr) 0 19 := agree (by decide +kernel)
theorem s0a19 : Agrees (Pack.step 43 0 start1 (broadAt sh)) (rootAt sr) 19 29 := agree (by decide +kernel)
theorem s0a29 : Agrees (Pack.step 43 0 start1 (broadAt sh)) (rootAt sr) 29 36 := agree (by decide +kernel)
theorem s0a36 : Agrees (Pack.step 43 0 start1 (broadAt sh)) (rootAt sr) 36 42 := agree (by decide +kernel)
theorem s0a42 : Agrees (Pack.step 43 0 start1 (broadAt sh)) (rootAt sr) 42 44 := agree (by decide +kernel)
theorem s0all : Agrees (Pack.step 43 0 start1 (broadAt sh)) (rootAt sr) 0 44 := ((((s0a0.join s0a19).join s0a29).join s0a36).join s0a42)
theorem w0a0 : Agrees (Pack.step 43 0 start1 (broadAt wh)) (rootAt wr) 0 19 := agree (by decide +kernel)
theorem w0a19 : Agrees (Pack.step 43 0 start1 (broadAt wh)) (rootAt wr) 19 29 := agree (by decide +kernel)
theorem w0a29 : Agrees (Pack.step 43 0 start1 (broadAt wh)) (rootAt wr) 29 36 := agree (by decide +kernel)
theorem w0a36 : Agrees (Pack.step 43 0 start1 (broadAt wh)) (rootAt wr) 36 42 := agree (by decide +kernel)
theorem w0a42 : Agrees (Pack.step 43 0 start1 (broadAt wh)) (rootAt wr) 42 44 := agree (by decide +kernel)
theorem w0all : Agrees (Pack.step 43 0 start1 (broadAt wh)) (rootAt wr) 0 44 := ((((w0a0.join w0a19).join w0a29).join w0a36).join w0a42)
theorem c0n : launch 43 (weights 16) (rootAt nr) ≤ upper 0 43 * 2^48 := by decide +kernel
theorem c0s : launch 43 (weights 16) (rootAt sr) ≤ upper 0 43 * 2^48 := by decide +kernel
theorem c1w : launch 43 (weights 32) (rootAt wr) ≤ upper 1 43 * 2^48 := by decide +kernel
theorem c2w : launch 43 (weights 64) (rootAt wr) ≤ upper 2 43 * 2^48 := by decide +kernel
theorem cert : Cap 43 := by
  intro i hi
  interval_cases i
  · refine upper_from_prices (U := 16) (by simp [Lane.Route]) ?_ ?_
    · exact (checkpoint good true (U := 16) s1all s0all).le.trans c0s
    · exact (checkpoint good false (U := 16) n1all n0all).le.trans c0n
  · refine upper_from_prices (U := 32) (by simp [Lane.Route]) ?_ ?_
    · exact (checkpoint good true (U := 32) w1all w0all).le.trans c1w
    · exact (checkpoint good false (U := 32) w1all w0all).le.trans c1w
  · refine upper_from_prices (U := 64) (by simp [Lane.Route]) ?_ ?_
    · exact (checkpoint good true (U := 64) w1all w0all).le.trans c2w
    · exact (checkpoint good false (U := 64) w1all w0all).le.trans c2w
end
end Pair54.Row.Live.High.Cache.Paired.Direct.Q43
