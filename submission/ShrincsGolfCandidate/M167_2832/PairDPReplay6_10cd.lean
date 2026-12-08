import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_10cd
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_c : Bool :=
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 19 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF (symmV1 19 ck19_9.v1Up) 7)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact 19 ck19_9.v2Up) 7) 6 1 == (ck19_10.v2Up.drop 6).take 1

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 19 (buildE1Layers (unpackCkpt 19 ck19_9).v1 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) 6 1 = (ck19_10.v2Up.drop 6).take 1 := by
  have h := check_c_ok; unfold check_c at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (symmV1 19 ck19_9.v1Up) 7 19 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact_compat 19 ck19_9.v2Up) 7 19 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

def check_d : Bool :=
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 19 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF (symmV1 19 ck19_9.v1Up) 5)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact 19 ck19_9.v2Up) 5) 7 3 == ck19_10.v2Up.drop 7

theorem check_d_ok : check_d = true := by decide +kernel

theorem part_v2_d : stepV2SliceOpt 19 (buildE1Layers (unpackCkpt 19 ck19_9).v1 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) 7 3 = ck19_10.v2Up.drop 7 := by
  have h := check_d_ok; unfold check_d at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (symmV1 19 ck19_9.v1Up) 5 19 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact_compat 19 ck19_9.v2Up) 5 19 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_10cd
