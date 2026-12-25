import ShrincsGolfCandidate.Match.Machine.FastReplayPackedChecksA
import ShrincsGolfCandidate.Match.Machine.FastReplayPackedChecksB

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private theorem fastJoin001_003 : fastReplayN 1000 fastSnap001 = some fastSnap003 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap001) (y := fastSnap002) (z := fastSnap003) checkfastSnap002 checkfastSnap003

private theorem fastJoin000_003 : fastReplayN 1500 (VF_PC_vf_boot, fastReplayInit) = some fastSnap003 :=
  fastReplayAppend (n := 500) (m := 1000)
    (x := (VF_PC_vf_boot, fastReplayInit)) (y := fastSnap001) (z := fastSnap003) checkfastSnap001 fastJoin001_003

private theorem fastJoin003_005 : fastReplayN 1000 fastSnap003 = some fastSnap005 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap003) (y := fastSnap004) (z := fastSnap005) checkfastSnap004 checkfastSnap005

private theorem fastJoin005_007 : fastReplayN 1000 fastSnap005 = some fastSnap007 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap005) (y := fastSnap006) (z := fastSnap007) checkfastSnap006 checkfastSnap007

private theorem fastJoin003_007 : fastReplayN 2000 fastSnap003 = some fastSnap007 :=
  fastReplayAppend (n := 1000) (m := 1000)
    (x := fastSnap003) (y := fastSnap005) (z := fastSnap007) fastJoin003_005 fastJoin005_007

private theorem fastJoin000_007 : fastReplayN 3500 (VF_PC_vf_boot, fastReplayInit) = some fastSnap007 :=
  fastReplayAppend (n := 1500) (m := 2000)
    (x := (VF_PC_vf_boot, fastReplayInit)) (y := fastSnap003) (z := fastSnap007) fastJoin000_003 fastJoin003_007

private theorem fastJoin008_010 : fastReplayN 1000 fastSnap008 = some fastSnap010 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap008) (y := fastSnap009) (z := fastSnap010) checkfastSnap009 checkfastSnap010

private theorem fastJoin007_010 : fastReplayN 1500 fastSnap007 = some fastSnap010 :=
  fastReplayAppend (n := 500) (m := 1000)
    (x := fastSnap007) (y := fastSnap008) (z := fastSnap010) checkfastSnap008 fastJoin008_010

private theorem fastJoin010_012 : fastReplayN 1000 fastSnap010 = some fastSnap012 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap010) (y := fastSnap011) (z := fastSnap012) checkfastSnap011 checkfastSnap012

private theorem fastJoin012_014 : fastReplayN 1000 fastSnap012 = some fastSnap014 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap012) (y := fastSnap013) (z := fastSnap014) checkfastSnap013 checkfastSnap014

private theorem fastJoin010_014 : fastReplayN 2000 fastSnap010 = some fastSnap014 :=
  fastReplayAppend (n := 1000) (m := 1000)
    (x := fastSnap010) (y := fastSnap012) (z := fastSnap014) fastJoin010_012 fastJoin012_014

private theorem fastJoin007_014 : fastReplayN 3500 fastSnap007 = some fastSnap014 :=
  fastReplayAppend (n := 1500) (m := 2000)
    (x := fastSnap007) (y := fastSnap010) (z := fastSnap014) fastJoin007_010 fastJoin010_014

private theorem fastJoin000_014 : fastReplayN 7000 (VF_PC_vf_boot, fastReplayInit) = some fastSnap014 :=
  fastReplayAppend (n := 3500) (m := 3500)
    (x := (VF_PC_vf_boot, fastReplayInit)) (y := fastSnap007) (z := fastSnap014) fastJoin000_007 fastJoin007_014

private theorem fastJoin015_017 : fastReplayN 1000 fastSnap015 = some fastSnap017 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap015) (y := fastSnap016) (z := fastSnap017) checkfastSnap016 checkfastSnap017

private theorem fastJoin014_017 : fastReplayN 1500 fastSnap014 = some fastSnap017 :=
  fastReplayAppend (n := 500) (m := 1000)
    (x := fastSnap014) (y := fastSnap015) (z := fastSnap017) checkfastSnap015 fastJoin015_017

private theorem fastJoin017_019 : fastReplayN 1000 fastSnap017 = some fastSnap019 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap017) (y := fastSnap018) (z := fastSnap019) checkfastSnap018 checkfastSnap019

private theorem fastJoin019_021 : fastReplayN 1000 fastSnap019 = some fastSnap021 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap019) (y := fastSnap020) (z := fastSnap021) checkfastSnap020 checkfastSnap021

private theorem fastJoin017_021 : fastReplayN 2000 fastSnap017 = some fastSnap021 :=
  fastReplayAppend (n := 1000) (m := 1000)
    (x := fastSnap017) (y := fastSnap019) (z := fastSnap021) fastJoin017_019 fastJoin019_021

private theorem fastJoin014_021 : fastReplayN 3500 fastSnap014 = some fastSnap021 :=
  fastReplayAppend (n := 1500) (m := 2000)
    (x := fastSnap014) (y := fastSnap017) (z := fastSnap021) fastJoin014_017 fastJoin017_021

private theorem fastJoin021_023 : fastReplayN 1000 fastSnap021 = some fastSnap023 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap021) (y := fastSnap022) (z := fastSnap023) checkfastSnap022 checkfastSnap023

private theorem fastJoin023_025 : fastReplayN 1000 fastSnap023 = some fastSnap025 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap023) (y := fastSnap024) (z := fastSnap025) checkfastSnap024 checkfastSnap025

private theorem fastJoin021_025 : fastReplayN 2000 fastSnap021 = some fastSnap025 :=
  fastReplayAppend (n := 1000) (m := 1000)
    (x := fastSnap021) (y := fastSnap023) (z := fastSnap025) fastJoin021_023 fastJoin023_025

private theorem fastJoin025_027 : fastReplayN 1000 fastSnap025 = some fastSnap027 :=
  fastReplayAppend (n := 500) (m := 500)
    (x := fastSnap025) (y := fastSnap026) (z := fastSnap027) checkfastSnap026 checkfastSnap027

private theorem fastJoin027_029 : fastReplayN 650 fastSnap027 = some fastSnap029 :=
  fastReplayAppend (n := 500) (m := 150)
    (x := fastSnap027) (y := fastSnap028) (z := fastSnap029) checkfastSnap028 checkfastSnap029

private theorem fastJoin025_029 : fastReplayN 1650 fastSnap025 = some fastSnap029 :=
  fastReplayAppend (n := 1000) (m := 650)
    (x := fastSnap025) (y := fastSnap027) (z := fastSnap029) fastJoin025_027 fastJoin027_029

private theorem fastJoin021_029 : fastReplayN 3650 fastSnap021 = some fastSnap029 :=
  fastReplayAppend (n := 2000) (m := 1650)
    (x := fastSnap021) (y := fastSnap025) (z := fastSnap029) fastJoin021_025 fastJoin025_029

private theorem fastJoin014_029 : fastReplayN 7150 fastSnap014 = some fastSnap029 :=
  fastReplayAppend (n := 3500) (m := 3650)
    (x := fastSnap014) (y := fastSnap021) (z := fastSnap029) fastJoin014_021 fastJoin021_029

private theorem fastJoin000_029 : fastReplayN 14150 (VF_PC_vf_boot, fastReplayInit) = some fastSnap029 :=
  fastReplayAppend (n := 7000) (m := 7150)
    (x := (VF_PC_vf_boot, fastReplayInit)) (y := fastSnap014) (z := fastSnap029) fastJoin000_014 fastJoin014_029

def fastReplayEnd : FastReplayState := fastSnap029

theorem fastReplayExact : fastReplayResult = some fastReplayEnd :=
  fastJoin000_029

end ShrincsGolfCandidate.S2769.Machine
