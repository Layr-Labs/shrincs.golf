-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.RankReads

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 40000

specialize_rom "A156.VerifyWalk.Ranks.Feed A156.VerifyWalk.Ranks.real_feed A156.VerifyWalk.Ranks.Feed.data A156.VerifyWalk.Ranks.last_read A156.VerifyWalk.Ranks.triple_read"
specialize_rom "A156.VerifyWalk.Ranks.Feed.gBound A156.VerifyWalk.Ranks.Feed.gReg A156.VerifyWalk.Ranks.u11_nat A156.VerifyWalk.Ranks.u12_nat A156.VerifyWalk.Ranks.u32_nat"
specialize_rom "A156.VerifyWalk.Ranks.u33_nat A156.VerifyWalk.Ranks.u102_nat A156.VerifyWalk.Ranks.u103_nat A156.VerifyWalk.Ranks.u104_nat A156.VerifyWalk.Ranks.u105_nat"
specialize_rom "A156.VerifyWalk.Ranks.u106_nat A156.VerifyWalk.Ranks.u107_nat A156.VerifyWalk.Ranks.u108_nat A156.VerifyWalk.Ranks.u109_nat A156.VerifyWalk.Ranks.u115_nat"
specialize_rom "A156.VerifyWalk.Ranks.u116_nat A156.VerifyWalk.Ranks.u117_nat A156.VerifyWalk.Ranks.u118_nat A156.VerifyWalk.Ranks.u119_nat A156.VerifyWalk.Ranks.u120_nat"
specialize_rom "A156.VerifyWalk.Ranks.u121_nat A156.VerifyWalk.Ranks.u122_nat A156.VerifyWalk.Ranks.u128_nat A156.VerifyWalk.Ranks.u129_nat A156.VerifyWalk.Ranks.u130_nat"
specialize_rom "A156.VerifyWalk.Ranks.Feed.hBound A156.VerifyWalk.Ranks.Feed.hReg A156.VerifyWalk.Ranks.u136_nat A156.VerifyWalk.Ranks.u137_nat A156.VerifyWalk.Ranks.u138_nat"
specialize_rom "A156.VerifyWalk.Ranks.u139_nat A156.VerifyWalk.Ranks.u140_nat A156.VerifyWalk.Ranks.u141_nat A156.VerifyWalk.Ranks.u142_nat A156.VerifyWalk.Ranks.u143_nat"
specialize_rom "A156.VerifyWalk.Ranks.u144_nat A156.VerifyWalk.Ranks.u145_nat A156.VerifyWalk.Ranks.u146_nat A156.VerifyWalk.Ranks.u147_nat A156.VerifyWalk.Ranks.u148_nat"
specialize_rom "A156.VerifyWalk.Ranks.u149_nat A156.VerifyWalk.Ranks.u150_nat A156.VerifyWalk.Ranks.u151_nat A156.VerifyWalk.Ranks.u152_nat A156.VerifyWalk.Ranks.u158_nat"
specialize_rom "A156.VerifyWalk.Ranks.u159_nat A156.VerifyWalk.Ranks.u160_nat A156.VerifyWalk.Ranks.u161_nat A156.VerifyWalk.Ranks.u162_nat A156.VerifyWalk.Ranks.u163_nat"
specialize_rom "A156.VerifyWalk.Ranks.u164_nat A156.VerifyWalk.Ranks.u170_nat A156.VerifyWalk.Ranks.u171_nat A156.VerifyWalk.Ranks.u172_nat A156.VerifyWalk.Ranks.u173_nat"
specialize_rom "A156.VerifyWalk.Ranks.u174_nat A156.VerifyWalk.Ranks.u175_nat A156.VerifyWalk.Ranks.u176_nat A156.VerifyWalk.Ranks.u177_nat A156.VerifyWalk.Ranks.u178_nat"
specialize_rom "A156.VerifyWalk.Ranks.u179_nat A156.VerifyWalk.Ranks.u185_nat A156.VerifyWalk.Ranks.u186_nat A156.VerifyWalk.Ranks.u187_nat A156.VerifyWalk.Ranks.u188_nat"
specialize_rom "A156.VerifyWalk.Ranks.u194_nat A156.VerifyWalk.Ranks.u195_nat A156.VerifyWalk.Ranks.Feed.aBound A156.VerifyWalk.Ranks.Feed.fBound A156.VerifyWalk.Ranks.Feed.wBound"
specialize_rom "A156.VerifyWalk.Ranks.Feed.fReg A156.VerifyWalk.Ranks.u7_nat A156.VerifyWalk.Ranks.u8_nat A156.VerifyWalk.Ranks.u9_nat A156.VerifyWalk.Ranks.u10_nat"
specialize_rom "A156.VerifyWalk.Ranks.u18_nat A156.VerifyWalk.Ranks.u19_nat A156.VerifyWalk.Ranks.u20_nat A156.VerifyWalk.Ranks.u21_nat A156.VerifyWalk.Ranks.u22_nat"
specialize_rom "A156.VerifyWalk.Ranks.u13_nat A156.VerifyWalk.Ranks.u14_nat A156.VerifyWalk.Ranks.u15_nat A156.VerifyWalk.Ranks.u16_nat A156.VerifyWalk.Ranks.u17_nat"
specialize_rom "A156.VerifyWalk.Ranks.u23_nat A156.VerifyWalk.Ranks.u24_nat A156.VerifyWalk.Ranks.u25_nat A156.VerifyWalk.Ranks.Feed.joined A156.VerifyWalk.Ranks.Feed.wReg"
specialize_rom "A156.VerifyWalk.Ranks.u0_nat A156.VerifyWalk.Ranks.u1_nat A156.VerifyWalk.Ranks.u2_nat A156.VerifyWalk.Ranks.u3_nat A156.VerifyWalk.Ranks.u4_nat"
specialize_rom "A156.VerifyWalk.Ranks.u5_nat A156.VerifyWalk.Ranks.u6_nat A156.VerifyWalk.Ranks.u26_nat A156.VerifyWalk.Ranks.u27_nat A156.VerifyWalk.Ranks.Feed.aReg"
specialize_rom "A156.VerifyWalk.Ranks.u28_nat A156.VerifyWalk.Ranks.u29_nat A156.VerifyWalk.Ranks.u30_nat A156.VerifyWalk.Ranks.u31_nat A156.VerifyWalk.Ranks.u43_nat"
specialize_rom "A156.VerifyWalk.Ranks.u44_nat A156.VerifyWalk.Ranks.u45_nat A156.VerifyWalk.Ranks.u46_nat A156.VerifyWalk.Ranks.u47_nat A156.VerifyWalk.Ranks.u48_nat"
specialize_rom "A156.VerifyWalk.Ranks.u49_nat A156.VerifyWalk.Ranks.u50_nat A156.VerifyWalk.Ranks.u56_nat A156.VerifyWalk.Ranks.u57_nat A156.VerifyWalk.Ranks.u58_nat"
specialize_rom "A156.VerifyWalk.Ranks.u64_nat A156.VerifyWalk.Ranks.u65_nat A156.VerifyWalk.Ranks.u66_nat A156.VerifyWalk.Ranks.u67_nat A156.VerifyWalk.Ranks.u68_nat"
specialize_rom "A156.VerifyWalk.Ranks.u69_nat A156.VerifyWalk.Ranks.u75_nat A156.VerifyWalk.Ranks.u76_nat A156.VerifyWalk.Ranks.u77_nat A156.VerifyWalk.Ranks.u78_nat"
specialize_rom "A156.VerifyWalk.Ranks.u79_nat A156.VerifyWalk.Ranks.u80_nat A156.VerifyWalk.Ranks.u81_nat A156.VerifyWalk.Ranks.u82_nat A156.VerifyWalk.Ranks.u83_nat"
specialize_rom "A156.VerifyWalk.Ranks.u89_nat A156.VerifyWalk.Ranks.u90_nat A156.VerifyWalk.Ranks.u91_nat A156.VerifyWalk.Ranks.u92_nat A156.VerifyWalk.Ranks.u93_nat"
specialize_rom "A156.VerifyWalk.Ranks.u94_nat A156.VerifyWalk.Ranks.u95_nat A156.VerifyWalk.Ranks.u96_nat A156.VerifyWalk.Ranks.select_rows A156.VerifyWalk.Ranks.actual_contract"
