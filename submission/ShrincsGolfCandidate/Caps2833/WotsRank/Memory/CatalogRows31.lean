import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R093
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows00
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows01
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows26
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows27
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows28
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows29
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows30

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c93_0_6 : NatSpan (Cell row093 281432 4) 0 6 := by decide +kernel
private theorem c93_6_7 : NatSpan (Cell row093 281432 4) 6 7 := by decide +kernel
private theorem c93_0_13 : NatSpan (Cell row093 281432 4) 0 13 := @natSpan_join (Cell row093 281432 4) 0 6 7 c93_0_6 c93_6_7
private theorem c93_13_6 : NatSpan (Cell row093 281432 4) 13 6 := by decide +kernel
private theorem c93_19_7 : NatSpan (Cell row093 281432 4) 19 7 := by decide +kernel
private theorem c93_13_13 : NatSpan (Cell row093 281432 4) 13 13 := @natSpan_join (Cell row093 281432 4) 13 6 7 c93_13_6 c93_19_7
private theorem c93_0_26 : NatSpan (Cell row093 281432 4) 0 26 := @natSpan_join (Cell row093 281432 4) 0 13 13 c93_0_13 c93_13_13
private theorem c93_26_6 : NatSpan (Cell row093 281432 4) 26 6 := by decide +kernel
private theorem c93_32_7 : NatSpan (Cell row093 281432 4) 32 7 := by decide +kernel
private theorem c93_26_13 : NatSpan (Cell row093 281432 4) 26 13 := @natSpan_join (Cell row093 281432 4) 26 6 7 c93_26_6 c93_32_7
private theorem c93_39_6 : NatSpan (Cell row093 281432 4) 39 6 := by decide +kernel
private theorem c93_45_7 : NatSpan (Cell row093 281432 4) 45 7 := by decide +kernel
private theorem c93_39_13 : NatSpan (Cell row093 281432 4) 39 13 := @natSpan_join (Cell row093 281432 4) 39 6 7 c93_39_6 c93_45_7
private theorem c93_26_26 : NatSpan (Cell row093 281432 4) 26 26 := @natSpan_join (Cell row093 281432 4) 26 13 13 c93_26_13 c93_39_13
private theorem c93_0_52 : NatSpan (Cell row093 281432 4) 0 52 := @natSpan_join (Cell row093 281432 4) 0 26 26 c93_0_26 c93_26_26
private theorem c93_52_6 : NatSpan (Cell row093 281432 4) 52 6 := by decide +kernel
private theorem c93_58_7 : NatSpan (Cell row093 281432 4) 58 7 := by decide +kernel
private theorem c93_52_13 : NatSpan (Cell row093 281432 4) 52 13 := @natSpan_join (Cell row093 281432 4) 52 6 7 c93_52_6 c93_58_7
private theorem c93_65_6 : NatSpan (Cell row093 281432 4) 65 6 := by decide +kernel
private theorem c93_71_7 : NatSpan (Cell row093 281432 4) 71 7 := by decide +kernel
private theorem c93_65_13 : NatSpan (Cell row093 281432 4) 65 13 := @natSpan_join (Cell row093 281432 4) 65 6 7 c93_65_6 c93_71_7
private theorem c93_52_26 : NatSpan (Cell row093 281432 4) 52 26 := @natSpan_join (Cell row093 281432 4) 52 13 13 c93_52_13 c93_65_13
private theorem c93_78_6 : NatSpan (Cell row093 281432 4) 78 6 := by decide +kernel
private theorem c93_84_7 : NatSpan (Cell row093 281432 4) 84 7 := by decide +kernel
private theorem c93_78_13 : NatSpan (Cell row093 281432 4) 78 13 := @natSpan_join (Cell row093 281432 4) 78 6 7 c93_78_6 c93_84_7
private theorem c93_91_6 : NatSpan (Cell row093 281432 4) 91 6 := by decide +kernel
private theorem c93_97_7 : NatSpan (Cell row093 281432 4) 97 7 := by decide +kernel
private theorem c93_91_13 : NatSpan (Cell row093 281432 4) 91 13 := @natSpan_join (Cell row093 281432 4) 91 6 7 c93_91_6 c93_97_7
private theorem c93_78_26 : NatSpan (Cell row093 281432 4) 78 26 := @natSpan_join (Cell row093 281432 4) 78 13 13 c93_78_13 c93_91_13
private theorem c93_52_52 : NatSpan (Cell row093 281432 4) 52 52 := @natSpan_join (Cell row093 281432 4) 52 26 26 c93_52_26 c93_78_26
private theorem c93_0_104 : NatSpan (Cell row093 281432 4) 0 104 := @natSpan_join (Cell row093 281432 4) 0 52 52 c93_0_52 c93_52_52
private theorem c93_104_6 : NatSpan (Cell row093 281432 4) 104 6 := by decide +kernel
private theorem c93_110_7 : NatSpan (Cell row093 281432 4) 110 7 := by decide +kernel
private theorem c93_104_13 : NatSpan (Cell row093 281432 4) 104 13 := @natSpan_join (Cell row093 281432 4) 104 6 7 c93_104_6 c93_110_7
private theorem c93_117_6 : NatSpan (Cell row093 281432 4) 117 6 := by decide +kernel
private theorem c93_123_7 : NatSpan (Cell row093 281432 4) 123 7 := by decide +kernel
private theorem c93_117_13 : NatSpan (Cell row093 281432 4) 117 13 := @natSpan_join (Cell row093 281432 4) 117 6 7 c93_117_6 c93_123_7
private theorem c93_104_26 : NatSpan (Cell row093 281432 4) 104 26 := @natSpan_join (Cell row093 281432 4) 104 13 13 c93_104_13 c93_117_13
private theorem c93_130_6 : NatSpan (Cell row093 281432 4) 130 6 := by decide +kernel
private theorem c93_136_7 : NatSpan (Cell row093 281432 4) 136 7 := by decide +kernel
private theorem c93_130_13 : NatSpan (Cell row093 281432 4) 130 13 := @natSpan_join (Cell row093 281432 4) 130 6 7 c93_130_6 c93_136_7
private theorem c93_143_6 : NatSpan (Cell row093 281432 4) 143 6 := by decide +kernel
private theorem c93_149_7 : NatSpan (Cell row093 281432 4) 149 7 := by decide +kernel
private theorem c93_143_13 : NatSpan (Cell row093 281432 4) 143 13 := @natSpan_join (Cell row093 281432 4) 143 6 7 c93_143_6 c93_149_7
private theorem c93_130_26 : NatSpan (Cell row093 281432 4) 130 26 := @natSpan_join (Cell row093 281432 4) 130 13 13 c93_130_13 c93_143_13
private theorem c93_104_52 : NatSpan (Cell row093 281432 4) 104 52 := @natSpan_join (Cell row093 281432 4) 104 26 26 c93_104_26 c93_130_26
private theorem c93_156_6 : NatSpan (Cell row093 281432 4) 156 6 := by decide +kernel
private theorem c93_162_7 : NatSpan (Cell row093 281432 4) 162 7 := by decide +kernel
private theorem c93_156_13 : NatSpan (Cell row093 281432 4) 156 13 := @natSpan_join (Cell row093 281432 4) 156 6 7 c93_156_6 c93_162_7
private theorem c93_169_6 : NatSpan (Cell row093 281432 4) 169 6 := by decide +kernel
private theorem c93_175_7 : NatSpan (Cell row093 281432 4) 175 7 := by decide +kernel
private theorem c93_169_13 : NatSpan (Cell row093 281432 4) 169 13 := @natSpan_join (Cell row093 281432 4) 169 6 7 c93_169_6 c93_175_7
private theorem c93_156_26 : NatSpan (Cell row093 281432 4) 156 26 := @natSpan_join (Cell row093 281432 4) 156 13 13 c93_156_13 c93_169_13
private theorem c93_182_6 : NatSpan (Cell row093 281432 4) 182 6 := by decide +kernel
private theorem c93_188_7 : NatSpan (Cell row093 281432 4) 188 7 := by decide +kernel
private theorem c93_182_13 : NatSpan (Cell row093 281432 4) 182 13 := @natSpan_join (Cell row093 281432 4) 182 6 7 c93_182_6 c93_188_7
private theorem c93_195_7 : NatSpan (Cell row093 281432 4) 195 7 := by decide +kernel
private theorem c93_202_7 : NatSpan (Cell row093 281432 4) 202 7 := by decide +kernel
private theorem c93_195_14 : NatSpan (Cell row093 281432 4) 195 14 := @natSpan_join (Cell row093 281432 4) 195 7 7 c93_195_7 c93_202_7
private theorem c93_182_27 : NatSpan (Cell row093 281432 4) 182 27 := @natSpan_join (Cell row093 281432 4) 182 13 14 c93_182_13 c93_195_14
private theorem c93_156_53 : NatSpan (Cell row093 281432 4) 156 53 := @natSpan_join (Cell row093 281432 4) 156 26 27 c93_156_26 c93_182_27
private theorem c93_104_105 : NatSpan (Cell row093 281432 4) 104 105 := @natSpan_join (Cell row093 281432 4) 104 52 53 c93_104_52 c93_156_53
private theorem c93_0_209 : NatSpan (Cell row093 281432 4) 0 209 := @natSpan_join (Cell row093 281432 4) 0 104 105 c93_0_104 c93_104_105
private theorem c93_209_6 : NatSpan (Cell row093 281432 4) 209 6 := by decide +kernel
private theorem c93_215_7 : NatSpan (Cell row093 281432 4) 215 7 := by decide +kernel
private theorem c93_209_13 : NatSpan (Cell row093 281432 4) 209 13 := @natSpan_join (Cell row093 281432 4) 209 6 7 c93_209_6 c93_215_7
private theorem c93_222_6 : NatSpan (Cell row093 281432 4) 222 6 := by decide +kernel
private theorem c93_228_7 : NatSpan (Cell row093 281432 4) 228 7 := by decide +kernel
private theorem c93_222_13 : NatSpan (Cell row093 281432 4) 222 13 := @natSpan_join (Cell row093 281432 4) 222 6 7 c93_222_6 c93_228_7
private theorem c93_209_26 : NatSpan (Cell row093 281432 4) 209 26 := @natSpan_join (Cell row093 281432 4) 209 13 13 c93_209_13 c93_222_13
private theorem c93_235_6 : NatSpan (Cell row093 281432 4) 235 6 := by decide +kernel
private theorem c93_241_7 : NatSpan (Cell row093 281432 4) 241 7 := by decide +kernel
private theorem c93_235_13 : NatSpan (Cell row093 281432 4) 235 13 := @natSpan_join (Cell row093 281432 4) 235 6 7 c93_235_6 c93_241_7
private theorem c93_248_6 : NatSpan (Cell row093 281432 4) 248 6 := by decide +kernel
private theorem c93_254_7 : NatSpan (Cell row093 281432 4) 254 7 := by decide +kernel
private theorem c93_248_13 : NatSpan (Cell row093 281432 4) 248 13 := @natSpan_join (Cell row093 281432 4) 248 6 7 c93_248_6 c93_254_7
private theorem c93_235_26 : NatSpan (Cell row093 281432 4) 235 26 := @natSpan_join (Cell row093 281432 4) 235 13 13 c93_235_13 c93_248_13
private theorem c93_209_52 : NatSpan (Cell row093 281432 4) 209 52 := @natSpan_join (Cell row093 281432 4) 209 26 26 c93_209_26 c93_235_26
private theorem c93_261_6 : NatSpan (Cell row093 281432 4) 261 6 := by decide +kernel
private theorem c93_267_7 : NatSpan (Cell row093 281432 4) 267 7 := by decide +kernel
private theorem c93_261_13 : NatSpan (Cell row093 281432 4) 261 13 := @natSpan_join (Cell row093 281432 4) 261 6 7 c93_261_6 c93_267_7
private theorem c93_274_6 : NatSpan (Cell row093 281432 4) 274 6 := by decide +kernel
private theorem c93_280_7 : NatSpan (Cell row093 281432 4) 280 7 := by decide +kernel
private theorem c93_274_13 : NatSpan (Cell row093 281432 4) 274 13 := @natSpan_join (Cell row093 281432 4) 274 6 7 c93_274_6 c93_280_7
private theorem c93_261_26 : NatSpan (Cell row093 281432 4) 261 26 := @natSpan_join (Cell row093 281432 4) 261 13 13 c93_261_13 c93_274_13
private theorem c93_287_6 : NatSpan (Cell row093 281432 4) 287 6 := by decide +kernel
private theorem c93_293_7 : NatSpan (Cell row093 281432 4) 293 7 := by decide +kernel
private theorem c93_287_13 : NatSpan (Cell row093 281432 4) 287 13 := @natSpan_join (Cell row093 281432 4) 287 6 7 c93_287_6 c93_293_7
private theorem c93_300_6 : NatSpan (Cell row093 281432 4) 300 6 := by decide +kernel
private theorem c93_306_7 : NatSpan (Cell row093 281432 4) 306 7 := by decide +kernel
private theorem c93_300_13 : NatSpan (Cell row093 281432 4) 300 13 := @natSpan_join (Cell row093 281432 4) 300 6 7 c93_300_6 c93_306_7
private theorem c93_287_26 : NatSpan (Cell row093 281432 4) 287 26 := @natSpan_join (Cell row093 281432 4) 287 13 13 c93_287_13 c93_300_13
private theorem c93_261_52 : NatSpan (Cell row093 281432 4) 261 52 := @natSpan_join (Cell row093 281432 4) 261 26 26 c93_261_26 c93_287_26
private theorem c93_209_104 : NatSpan (Cell row093 281432 4) 209 104 := @natSpan_join (Cell row093 281432 4) 209 52 52 c93_209_52 c93_261_52
private theorem c93_313_6 : NatSpan (Cell row093 281432 4) 313 6 := by decide +kernel
private theorem c93_319_7 : NatSpan (Cell row093 281432 4) 319 7 := by decide +kernel
private theorem c93_313_13 : NatSpan (Cell row093 281432 4) 313 13 := @natSpan_join (Cell row093 281432 4) 313 6 7 c93_313_6 c93_319_7
private theorem c93_326_6 : NatSpan (Cell row093 281432 4) 326 6 := by decide +kernel
private theorem c93_332_7 : NatSpan (Cell row093 281432 4) 332 7 := by decide +kernel
private theorem c93_326_13 : NatSpan (Cell row093 281432 4) 326 13 := @natSpan_join (Cell row093 281432 4) 326 6 7 c93_326_6 c93_332_7
private theorem c93_313_26 : NatSpan (Cell row093 281432 4) 313 26 := @natSpan_join (Cell row093 281432 4) 313 13 13 c93_313_13 c93_326_13
private theorem c93_339_6 : NatSpan (Cell row093 281432 4) 339 6 := by decide +kernel
private theorem c93_345_7 : NatSpan (Cell row093 281432 4) 345 7 := by decide +kernel
private theorem c93_339_13 : NatSpan (Cell row093 281432 4) 339 13 := @natSpan_join (Cell row093 281432 4) 339 6 7 c93_339_6 c93_345_7
private theorem c93_352_6 : NatSpan (Cell row093 281432 4) 352 6 := by decide +kernel
private theorem c93_358_7 : NatSpan (Cell row093 281432 4) 358 7 := by decide +kernel
private theorem c93_352_13 : NatSpan (Cell row093 281432 4) 352 13 := @natSpan_join (Cell row093 281432 4) 352 6 7 c93_352_6 c93_358_7
private theorem c93_339_26 : NatSpan (Cell row093 281432 4) 339 26 := @natSpan_join (Cell row093 281432 4) 339 13 13 c93_339_13 c93_352_13
private theorem c93_313_52 : NatSpan (Cell row093 281432 4) 313 52 := @natSpan_join (Cell row093 281432 4) 313 26 26 c93_313_26 c93_339_26
private theorem c93_365_6 : NatSpan (Cell row093 281432 4) 365 6 := by decide +kernel
private theorem c93_371_7 : NatSpan (Cell row093 281432 4) 371 7 := by decide +kernel
private theorem c93_365_13 : NatSpan (Cell row093 281432 4) 365 13 := @natSpan_join (Cell row093 281432 4) 365 6 7 c93_365_6 c93_371_7
private theorem c93_378_6 : NatSpan (Cell row093 281432 4) 378 6 := by decide +kernel
private theorem c93_384_7 : NatSpan (Cell row093 281432 4) 384 7 := by decide +kernel
private theorem c93_378_13 : NatSpan (Cell row093 281432 4) 378 13 := @natSpan_join (Cell row093 281432 4) 378 6 7 c93_378_6 c93_384_7
private theorem c93_365_26 : NatSpan (Cell row093 281432 4) 365 26 := @natSpan_join (Cell row093 281432 4) 365 13 13 c93_365_13 c93_378_13
private theorem c93_391_6 : NatSpan (Cell row093 281432 4) 391 6 := by decide +kernel
private theorem c93_397_7 : NatSpan (Cell row093 281432 4) 397 7 := by decide +kernel
private theorem c93_391_13 : NatSpan (Cell row093 281432 4) 391 13 := @natSpan_join (Cell row093 281432 4) 391 6 7 c93_391_6 c93_397_7
private theorem c93_404_7 : NatSpan (Cell row093 281432 4) 404 7 := by decide +kernel
private theorem c93_411_7 : NatSpan (Cell row093 281432 4) 411 7 := by decide +kernel
private theorem c93_404_14 : NatSpan (Cell row093 281432 4) 404 14 := @natSpan_join (Cell row093 281432 4) 404 7 7 c93_404_7 c93_411_7
private theorem c93_391_27 : NatSpan (Cell row093 281432 4) 391 27 := @natSpan_join (Cell row093 281432 4) 391 13 14 c93_391_13 c93_404_14
private theorem c93_365_53 : NatSpan (Cell row093 281432 4) 365 53 := @natSpan_join (Cell row093 281432 4) 365 26 27 c93_365_26 c93_391_27
private theorem c93_313_105 : NatSpan (Cell row093 281432 4) 313 105 := @natSpan_join (Cell row093 281432 4) 313 52 53 c93_313_52 c93_365_53
private theorem c93_209_209 : NatSpan (Cell row093 281432 4) 209 209 := @natSpan_join (Cell row093 281432 4) 209 104 105 c93_209_104 c93_313_105
private theorem c93_0_418 : NatSpan (Cell row093 281432 4) 0 418 := @natSpan_join (Cell row093 281432 4) 0 209 209 c93_0_209 c93_209_209
theorem romRow093 : ∀ j : Fin 418, Cell row093 281432 4 j.val := natSpan_zero c93_0_418
private theorem c94_0_6 : NatSpan (Cell row094 288120 4) 0 6 := by decide +kernel
private theorem c94_6_7 : NatSpan (Cell row094 288120 4) 6 7 := by decide +kernel
private theorem c94_0_13 : NatSpan (Cell row094 288120 4) 0 13 := @natSpan_join (Cell row094 288120 4) 0 6 7 c94_0_6 c94_6_7
private theorem c94_13_7 : NatSpan (Cell row094 288120 4) 13 7 := by decide +kernel
private theorem c94_20_7 : NatSpan (Cell row094 288120 4) 20 7 := by decide +kernel
private theorem c94_13_14 : NatSpan (Cell row094 288120 4) 13 14 := @natSpan_join (Cell row094 288120 4) 13 7 7 c94_13_7 c94_20_7
private theorem c94_0_27 : NatSpan (Cell row094 288120 4) 0 27 := @natSpan_join (Cell row094 288120 4) 0 13 14 c94_0_13 c94_13_14
private theorem c94_27_6 : NatSpan (Cell row094 288120 4) 27 6 := by decide +kernel
private theorem c94_33_7 : NatSpan (Cell row094 288120 4) 33 7 := by decide +kernel
private theorem c94_27_13 : NatSpan (Cell row094 288120 4) 27 13 := @natSpan_join (Cell row094 288120 4) 27 6 7 c94_27_6 c94_33_7
private theorem c94_40_7 : NatSpan (Cell row094 288120 4) 40 7 := by decide +kernel
private theorem c94_47_7 : NatSpan (Cell row094 288120 4) 47 7 := by decide +kernel
private theorem c94_40_14 : NatSpan (Cell row094 288120 4) 40 14 := @natSpan_join (Cell row094 288120 4) 40 7 7 c94_40_7 c94_47_7
private theorem c94_27_27 : NatSpan (Cell row094 288120 4) 27 27 := @natSpan_join (Cell row094 288120 4) 27 13 14 c94_27_13 c94_40_14
private theorem c94_0_54 : NatSpan (Cell row094 288120 4) 0 54 := @natSpan_join (Cell row094 288120 4) 0 27 27 c94_0_27 c94_27_27
private theorem c94_54_6 : NatSpan (Cell row094 288120 4) 54 6 := by decide +kernel
private theorem c94_60_7 : NatSpan (Cell row094 288120 4) 60 7 := by decide +kernel
private theorem c94_54_13 : NatSpan (Cell row094 288120 4) 54 13 := @natSpan_join (Cell row094 288120 4) 54 6 7 c94_54_6 c94_60_7
private theorem c94_67_7 : NatSpan (Cell row094 288120 4) 67 7 := by decide +kernel
private theorem c94_74_7 : NatSpan (Cell row094 288120 4) 74 7 := by decide +kernel
private theorem c94_67_14 : NatSpan (Cell row094 288120 4) 67 14 := @natSpan_join (Cell row094 288120 4) 67 7 7 c94_67_7 c94_74_7
private theorem c94_54_27 : NatSpan (Cell row094 288120 4) 54 27 := @natSpan_join (Cell row094 288120 4) 54 13 14 c94_54_13 c94_67_14
private theorem c94_81_7 : NatSpan (Cell row094 288120 4) 81 7 := by decide +kernel
private theorem c94_88_7 : NatSpan (Cell row094 288120 4) 88 7 := by decide +kernel
private theorem c94_81_14 : NatSpan (Cell row094 288120 4) 81 14 := @natSpan_join (Cell row094 288120 4) 81 7 7 c94_81_7 c94_88_7
private theorem c94_95_7 : NatSpan (Cell row094 288120 4) 95 7 := by decide +kernel
private theorem c94_102_7 : NatSpan (Cell row094 288120 4) 102 7 := by decide +kernel
private theorem c94_95_14 : NatSpan (Cell row094 288120 4) 95 14 := @natSpan_join (Cell row094 288120 4) 95 7 7 c94_95_7 c94_102_7
private theorem c94_81_28 : NatSpan (Cell row094 288120 4) 81 28 := @natSpan_join (Cell row094 288120 4) 81 14 14 c94_81_14 c94_95_14
private theorem c94_54_55 : NatSpan (Cell row094 288120 4) 54 55 := @natSpan_join (Cell row094 288120 4) 54 27 28 c94_54_27 c94_81_28
private theorem c94_0_109 : NatSpan (Cell row094 288120 4) 0 109 := @natSpan_join (Cell row094 288120 4) 0 54 55 c94_0_54 c94_54_55
private theorem c94_109_6 : NatSpan (Cell row094 288120 4) 109 6 := by decide +kernel
private theorem c94_115_7 : NatSpan (Cell row094 288120 4) 115 7 := by decide +kernel
private theorem c94_109_13 : NatSpan (Cell row094 288120 4) 109 13 := @natSpan_join (Cell row094 288120 4) 109 6 7 c94_109_6 c94_115_7
private theorem c94_122_7 : NatSpan (Cell row094 288120 4) 122 7 := by decide +kernel
private theorem c94_129_7 : NatSpan (Cell row094 288120 4) 129 7 := by decide +kernel
private theorem c94_122_14 : NatSpan (Cell row094 288120 4) 122 14 := @natSpan_join (Cell row094 288120 4) 122 7 7 c94_122_7 c94_129_7
private theorem c94_109_27 : NatSpan (Cell row094 288120 4) 109 27 := @natSpan_join (Cell row094 288120 4) 109 13 14 c94_109_13 c94_122_14
private theorem c94_136_7 : NatSpan (Cell row094 288120 4) 136 7 := by decide +kernel
private theorem c94_143_7 : NatSpan (Cell row094 288120 4) 143 7 := by decide +kernel
private theorem c94_136_14 : NatSpan (Cell row094 288120 4) 136 14 := @natSpan_join (Cell row094 288120 4) 136 7 7 c94_136_7 c94_143_7
private theorem c94_150_7 : NatSpan (Cell row094 288120 4) 150 7 := by decide +kernel
private theorem c94_157_7 : NatSpan (Cell row094 288120 4) 157 7 := by decide +kernel
private theorem c94_150_14 : NatSpan (Cell row094 288120 4) 150 14 := @natSpan_join (Cell row094 288120 4) 150 7 7 c94_150_7 c94_157_7
private theorem c94_136_28 : NatSpan (Cell row094 288120 4) 136 28 := @natSpan_join (Cell row094 288120 4) 136 14 14 c94_136_14 c94_150_14
private theorem c94_109_55 : NatSpan (Cell row094 288120 4) 109 55 := @natSpan_join (Cell row094 288120 4) 109 27 28 c94_109_27 c94_136_28
private theorem c94_164_6 : NatSpan (Cell row094 288120 4) 164 6 := by decide +kernel
private theorem c94_170_7 : NatSpan (Cell row094 288120 4) 170 7 := by decide +kernel
private theorem c94_164_13 : NatSpan (Cell row094 288120 4) 164 13 := @natSpan_join (Cell row094 288120 4) 164 6 7 c94_164_6 c94_170_7
private theorem c94_177_7 : NatSpan (Cell row094 288120 4) 177 7 := by decide +kernel
private theorem c94_184_7 : NatSpan (Cell row094 288120 4) 184 7 := by decide +kernel
private theorem c94_177_14 : NatSpan (Cell row094 288120 4) 177 14 := @natSpan_join (Cell row094 288120 4) 177 7 7 c94_177_7 c94_184_7
private theorem c94_164_27 : NatSpan (Cell row094 288120 4) 164 27 := @natSpan_join (Cell row094 288120 4) 164 13 14 c94_164_13 c94_177_14
private theorem c94_191_7 : NatSpan (Cell row094 288120 4) 191 7 := by decide +kernel
private theorem c94_198_7 : NatSpan (Cell row094 288120 4) 198 7 := by decide +kernel
private theorem c94_191_14 : NatSpan (Cell row094 288120 4) 191 14 := @natSpan_join (Cell row094 288120 4) 191 7 7 c94_191_7 c94_198_7
private theorem c94_205_7 : NatSpan (Cell row094 288120 4) 205 7 := by decide +kernel
private theorem c94_212_7 : NatSpan (Cell row094 288120 4) 212 7 := by decide +kernel
private theorem c94_205_14 : NatSpan (Cell row094 288120 4) 205 14 := @natSpan_join (Cell row094 288120 4) 205 7 7 c94_205_7 c94_212_7
private theorem c94_191_28 : NatSpan (Cell row094 288120 4) 191 28 := @natSpan_join (Cell row094 288120 4) 191 14 14 c94_191_14 c94_205_14
private theorem c94_164_55 : NatSpan (Cell row094 288120 4) 164 55 := @natSpan_join (Cell row094 288120 4) 164 27 28 c94_164_27 c94_191_28
private theorem c94_109_110 : NatSpan (Cell row094 288120 4) 109 110 := @natSpan_join (Cell row094 288120 4) 109 55 55 c94_109_55 c94_164_55
private theorem c94_0_219 : NatSpan (Cell row094 288120 4) 0 219 := @natSpan_join (Cell row094 288120 4) 0 109 110 c94_0_109 c94_109_110
private theorem c94_219_6 : NatSpan (Cell row094 288120 4) 219 6 := by decide +kernel
private theorem c94_225_7 : NatSpan (Cell row094 288120 4) 225 7 := by decide +kernel
private theorem c94_219_13 : NatSpan (Cell row094 288120 4) 219 13 := @natSpan_join (Cell row094 288120 4) 219 6 7 c94_219_6 c94_225_7
private theorem c94_232_7 : NatSpan (Cell row094 288120 4) 232 7 := by decide +kernel
private theorem c94_239_7 : NatSpan (Cell row094 288120 4) 239 7 := by decide +kernel
private theorem c94_232_14 : NatSpan (Cell row094 288120 4) 232 14 := @natSpan_join (Cell row094 288120 4) 232 7 7 c94_232_7 c94_239_7
private theorem c94_219_27 : NatSpan (Cell row094 288120 4) 219 27 := @natSpan_join (Cell row094 288120 4) 219 13 14 c94_219_13 c94_232_14
private theorem c94_246_7 : NatSpan (Cell row094 288120 4) 246 7 := by decide +kernel
private theorem c94_253_7 : NatSpan (Cell row094 288120 4) 253 7 := by decide +kernel
private theorem c94_246_14 : NatSpan (Cell row094 288120 4) 246 14 := @natSpan_join (Cell row094 288120 4) 246 7 7 c94_246_7 c94_253_7
private theorem c94_260_7 : NatSpan (Cell row094 288120 4) 260 7 := by decide +kernel
private theorem c94_267_7 : NatSpan (Cell row094 288120 4) 267 7 := by decide +kernel
private theorem c94_260_14 : NatSpan (Cell row094 288120 4) 260 14 := @natSpan_join (Cell row094 288120 4) 260 7 7 c94_260_7 c94_267_7
private theorem c94_246_28 : NatSpan (Cell row094 288120 4) 246 28 := @natSpan_join (Cell row094 288120 4) 246 14 14 c94_246_14 c94_260_14
private theorem c94_219_55 : NatSpan (Cell row094 288120 4) 219 55 := @natSpan_join (Cell row094 288120 4) 219 27 28 c94_219_27 c94_246_28
private theorem c94_274_6 : NatSpan (Cell row094 288120 4) 274 6 := by decide +kernel
private theorem c94_280_7 : NatSpan (Cell row094 288120 4) 280 7 := by decide +kernel
private theorem c94_274_13 : NatSpan (Cell row094 288120 4) 274 13 := @natSpan_join (Cell row094 288120 4) 274 6 7 c94_274_6 c94_280_7
private theorem c94_287_7 : NatSpan (Cell row094 288120 4) 287 7 := by decide +kernel
private theorem c94_294_7 : NatSpan (Cell row094 288120 4) 294 7 := by decide +kernel
private theorem c94_287_14 : NatSpan (Cell row094 288120 4) 287 14 := @natSpan_join (Cell row094 288120 4) 287 7 7 c94_287_7 c94_294_7
private theorem c94_274_27 : NatSpan (Cell row094 288120 4) 274 27 := @natSpan_join (Cell row094 288120 4) 274 13 14 c94_274_13 c94_287_14
private theorem c94_301_7 : NatSpan (Cell row094 288120 4) 301 7 := by decide +kernel
private theorem c94_308_7 : NatSpan (Cell row094 288120 4) 308 7 := by decide +kernel
private theorem c94_301_14 : NatSpan (Cell row094 288120 4) 301 14 := @natSpan_join (Cell row094 288120 4) 301 7 7 c94_301_7 c94_308_7
private theorem c94_315_7 : NatSpan (Cell row094 288120 4) 315 7 := by decide +kernel
private theorem c94_322_7 : NatSpan (Cell row094 288120 4) 322 7 := by decide +kernel
private theorem c94_315_14 : NatSpan (Cell row094 288120 4) 315 14 := @natSpan_join (Cell row094 288120 4) 315 7 7 c94_315_7 c94_322_7
private theorem c94_301_28 : NatSpan (Cell row094 288120 4) 301 28 := @natSpan_join (Cell row094 288120 4) 301 14 14 c94_301_14 c94_315_14
private theorem c94_274_55 : NatSpan (Cell row094 288120 4) 274 55 := @natSpan_join (Cell row094 288120 4) 274 27 28 c94_274_27 c94_301_28
private theorem c94_219_110 : NatSpan (Cell row094 288120 4) 219 110 := @natSpan_join (Cell row094 288120 4) 219 55 55 c94_219_55 c94_274_55
private theorem c94_329_6 : NatSpan (Cell row094 288120 4) 329 6 := by decide +kernel
private theorem c94_335_7 : NatSpan (Cell row094 288120 4) 335 7 := by decide +kernel
private theorem c94_329_13 : NatSpan (Cell row094 288120 4) 329 13 := @natSpan_join (Cell row094 288120 4) 329 6 7 c94_329_6 c94_335_7
private theorem c94_342_7 : NatSpan (Cell row094 288120 4) 342 7 := by decide +kernel
private theorem c94_349_7 : NatSpan (Cell row094 288120 4) 349 7 := by decide +kernel
private theorem c94_342_14 : NatSpan (Cell row094 288120 4) 342 14 := @natSpan_join (Cell row094 288120 4) 342 7 7 c94_342_7 c94_349_7
private theorem c94_329_27 : NatSpan (Cell row094 288120 4) 329 27 := @natSpan_join (Cell row094 288120 4) 329 13 14 c94_329_13 c94_342_14
private theorem c94_356_7 : NatSpan (Cell row094 288120 4) 356 7 := by decide +kernel
private theorem c94_363_7 : NatSpan (Cell row094 288120 4) 363 7 := by decide +kernel
private theorem c94_356_14 : NatSpan (Cell row094 288120 4) 356 14 := @natSpan_join (Cell row094 288120 4) 356 7 7 c94_356_7 c94_363_7
private theorem c94_370_7 : NatSpan (Cell row094 288120 4) 370 7 := by decide +kernel
private theorem c94_377_7 : NatSpan (Cell row094 288120 4) 377 7 := by decide +kernel
private theorem c94_370_14 : NatSpan (Cell row094 288120 4) 370 14 := @natSpan_join (Cell row094 288120 4) 370 7 7 c94_370_7 c94_377_7
private theorem c94_356_28 : NatSpan (Cell row094 288120 4) 356 28 := @natSpan_join (Cell row094 288120 4) 356 14 14 c94_356_14 c94_370_14
private theorem c94_329_55 : NatSpan (Cell row094 288120 4) 329 55 := @natSpan_join (Cell row094 288120 4) 329 27 28 c94_329_27 c94_356_28
private theorem c94_384_6 : NatSpan (Cell row094 288120 4) 384 6 := by decide +kernel
private theorem c94_390_7 : NatSpan (Cell row094 288120 4) 390 7 := by decide +kernel
private theorem c94_384_13 : NatSpan (Cell row094 288120 4) 384 13 := @natSpan_join (Cell row094 288120 4) 384 6 7 c94_384_6 c94_390_7
private theorem c94_397_7 : NatSpan (Cell row094 288120 4) 397 7 := by decide +kernel
private theorem c94_404_7 : NatSpan (Cell row094 288120 4) 404 7 := by decide +kernel
private theorem c94_397_14 : NatSpan (Cell row094 288120 4) 397 14 := @natSpan_join (Cell row094 288120 4) 397 7 7 c94_397_7 c94_404_7
private theorem c94_384_27 : NatSpan (Cell row094 288120 4) 384 27 := @natSpan_join (Cell row094 288120 4) 384 13 14 c94_384_13 c94_397_14
private theorem c94_411_7 : NatSpan (Cell row094 288120 4) 411 7 := by decide +kernel
private theorem c94_418_7 : NatSpan (Cell row094 288120 4) 418 7 := by decide +kernel
private theorem c94_411_14 : NatSpan (Cell row094 288120 4) 411 14 := @natSpan_join (Cell row094 288120 4) 411 7 7 c94_411_7 c94_418_7
private theorem c94_425_7 : NatSpan (Cell row094 288120 4) 425 7 := by decide +kernel
private theorem c94_432_7 : NatSpan (Cell row094 288120 4) 432 7 := by decide +kernel
private theorem c94_425_14 : NatSpan (Cell row094 288120 4) 425 14 := @natSpan_join (Cell row094 288120 4) 425 7 7 c94_425_7 c94_432_7
private theorem c94_411_28 : NatSpan (Cell row094 288120 4) 411 28 := @natSpan_join (Cell row094 288120 4) 411 14 14 c94_411_14 c94_425_14
private theorem c94_384_55 : NatSpan (Cell row094 288120 4) 384 55 := @natSpan_join (Cell row094 288120 4) 384 27 28 c94_384_27 c94_411_28
private theorem c94_329_110 : NatSpan (Cell row094 288120 4) 329 110 := @natSpan_join (Cell row094 288120 4) 329 55 55 c94_329_55 c94_384_55
private theorem c94_219_220 : NatSpan (Cell row094 288120 4) 219 220 := @natSpan_join (Cell row094 288120 4) 219 110 110 c94_219_110 c94_329_110
private theorem c94_0_439 : NatSpan (Cell row094 288120 4) 0 439 := @natSpan_join (Cell row094 288120 4) 0 219 220 c94_0_219 c94_219_220
theorem romRow094 : ∀ j : Fin 439, Cell row094 288120 4 j.val := natSpan_zero c94_0_439
private theorem c95_0_8 : NatSpan (Cell row095 295144 2) 0 8 := by decide +kernel
private theorem c95_8_4 : NatSpan (Cell row095 295144 2) 8 4 := by decide +kernel
private theorem c95_12_5 : NatSpan (Cell row095 295144 2) 12 5 := by decide +kernel
private theorem c95_8_9 : NatSpan (Cell row095 295144 2) 8 9 := @natSpan_join (Cell row095 295144 2) 8 4 5 c95_8_4 c95_12_5
private theorem c95_0_17 : NatSpan (Cell row095 295144 2) 0 17 := @natSpan_join (Cell row095 295144 2) 0 8 9 c95_0_8 c95_8_9
private theorem c95_17_4 : NatSpan (Cell row095 295144 2) 17 4 := by decide +kernel
private theorem c95_21_5 : NatSpan (Cell row095 295144 2) 21 5 := by decide +kernel
private theorem c95_17_9 : NatSpan (Cell row095 295144 2) 17 9 := @natSpan_join (Cell row095 295144 2) 17 4 5 c95_17_4 c95_21_5
private theorem c95_26_4 : NatSpan (Cell row095 295144 2) 26 4 := by decide +kernel
private theorem c95_30_5 : NatSpan (Cell row095 295144 2) 30 5 := by decide +kernel
private theorem c95_26_9 : NatSpan (Cell row095 295144 2) 26 9 := @natSpan_join (Cell row095 295144 2) 26 4 5 c95_26_4 c95_30_5
private theorem c95_17_18 : NatSpan (Cell row095 295144 2) 17 18 := @natSpan_join (Cell row095 295144 2) 17 9 9 c95_17_9 c95_26_9
private theorem c95_0_35 : NatSpan (Cell row095 295144 2) 0 35 := @natSpan_join (Cell row095 295144 2) 0 17 18 c95_0_17 c95_17_18
private theorem c95_35_4 : NatSpan (Cell row095 295144 2) 35 4 := by decide +kernel
private theorem c95_39_5 : NatSpan (Cell row095 295144 2) 39 5 := by decide +kernel
private theorem c95_35_9 : NatSpan (Cell row095 295144 2) 35 9 := @natSpan_join (Cell row095 295144 2) 35 4 5 c95_35_4 c95_39_5
private theorem c95_44_4 : NatSpan (Cell row095 295144 2) 44 4 := by decide +kernel
private theorem c95_48_5 : NatSpan (Cell row095 295144 2) 48 5 := by decide +kernel
private theorem c95_44_9 : NatSpan (Cell row095 295144 2) 44 9 := @natSpan_join (Cell row095 295144 2) 44 4 5 c95_44_4 c95_48_5
private theorem c95_35_18 : NatSpan (Cell row095 295144 2) 35 18 := @natSpan_join (Cell row095 295144 2) 35 9 9 c95_35_9 c95_44_9
private theorem c95_53_4 : NatSpan (Cell row095 295144 2) 53 4 := by decide +kernel
private theorem c95_57_5 : NatSpan (Cell row095 295144 2) 57 5 := by decide +kernel
private theorem c95_53_9 : NatSpan (Cell row095 295144 2) 53 9 := @natSpan_join (Cell row095 295144 2) 53 4 5 c95_53_4 c95_57_5
private theorem c95_62_4 : NatSpan (Cell row095 295144 2) 62 4 := by decide +kernel
private theorem c95_66_5 : NatSpan (Cell row095 295144 2) 66 5 := by decide +kernel
private theorem c95_62_9 : NatSpan (Cell row095 295144 2) 62 9 := @natSpan_join (Cell row095 295144 2) 62 4 5 c95_62_4 c95_66_5
private theorem c95_53_18 : NatSpan (Cell row095 295144 2) 53 18 := @natSpan_join (Cell row095 295144 2) 53 9 9 c95_53_9 c95_62_9
private theorem c95_35_36 : NatSpan (Cell row095 295144 2) 35 36 := @natSpan_join (Cell row095 295144 2) 35 18 18 c95_35_18 c95_53_18
private theorem c95_0_71 : NatSpan (Cell row095 295144 2) 0 71 := @natSpan_join (Cell row095 295144 2) 0 35 36 c95_0_35 c95_35_36
private theorem c95_71_4 : NatSpan (Cell row095 295144 2) 71 4 := by decide +kernel
private theorem c95_75_5 : NatSpan (Cell row095 295144 2) 75 5 := by decide +kernel
private theorem c95_71_9 : NatSpan (Cell row095 295144 2) 71 9 := @natSpan_join (Cell row095 295144 2) 71 4 5 c95_71_4 c95_75_5
private theorem c95_80_4 : NatSpan (Cell row095 295144 2) 80 4 := by decide +kernel
private theorem c95_84_5 : NatSpan (Cell row095 295144 2) 84 5 := by decide +kernel
private theorem c95_80_9 : NatSpan (Cell row095 295144 2) 80 9 := @natSpan_join (Cell row095 295144 2) 80 4 5 c95_80_4 c95_84_5
private theorem c95_71_18 : NatSpan (Cell row095 295144 2) 71 18 := @natSpan_join (Cell row095 295144 2) 71 9 9 c95_71_9 c95_80_9
private theorem c95_89_4 : NatSpan (Cell row095 295144 2) 89 4 := by decide +kernel
private theorem c95_93_5 : NatSpan (Cell row095 295144 2) 93 5 := by decide +kernel
private theorem c95_89_9 : NatSpan (Cell row095 295144 2) 89 9 := @natSpan_join (Cell row095 295144 2) 89 4 5 c95_89_4 c95_93_5
private theorem c95_98_4 : NatSpan (Cell row095 295144 2) 98 4 := by decide +kernel
private theorem c95_102_5 : NatSpan (Cell row095 295144 2) 102 5 := by decide +kernel
private theorem c95_98_9 : NatSpan (Cell row095 295144 2) 98 9 := @natSpan_join (Cell row095 295144 2) 98 4 5 c95_98_4 c95_102_5
private theorem c95_89_18 : NatSpan (Cell row095 295144 2) 89 18 := @natSpan_join (Cell row095 295144 2) 89 9 9 c95_89_9 c95_98_9
private theorem c95_71_36 : NatSpan (Cell row095 295144 2) 71 36 := @natSpan_join (Cell row095 295144 2) 71 18 18 c95_71_18 c95_89_18
private theorem c95_107_4 : NatSpan (Cell row095 295144 2) 107 4 := by decide +kernel
private theorem c95_111_5 : NatSpan (Cell row095 295144 2) 111 5 := by decide +kernel
private theorem c95_107_9 : NatSpan (Cell row095 295144 2) 107 9 := @natSpan_join (Cell row095 295144 2) 107 4 5 c95_107_4 c95_111_5
private theorem c95_116_4 : NatSpan (Cell row095 295144 2) 116 4 := by decide +kernel
private theorem c95_120_5 : NatSpan (Cell row095 295144 2) 120 5 := by decide +kernel
private theorem c95_116_9 : NatSpan (Cell row095 295144 2) 116 9 := @natSpan_join (Cell row095 295144 2) 116 4 5 c95_116_4 c95_120_5
private theorem c95_107_18 : NatSpan (Cell row095 295144 2) 107 18 := @natSpan_join (Cell row095 295144 2) 107 9 9 c95_107_9 c95_116_9
private theorem c95_125_4 : NatSpan (Cell row095 295144 2) 125 4 := by decide +kernel
private theorem c95_129_5 : NatSpan (Cell row095 295144 2) 129 5 := by decide +kernel
private theorem c95_125_9 : NatSpan (Cell row095 295144 2) 125 9 := @natSpan_join (Cell row095 295144 2) 125 4 5 c95_125_4 c95_129_5
private theorem c95_134_4 : NatSpan (Cell row095 295144 2) 134 4 := by decide +kernel
private theorem c95_138_5 : NatSpan (Cell row095 295144 2) 138 5 := by decide +kernel
private theorem c95_134_9 : NatSpan (Cell row095 295144 2) 134 9 := @natSpan_join (Cell row095 295144 2) 134 4 5 c95_134_4 c95_138_5
private theorem c95_125_18 : NatSpan (Cell row095 295144 2) 125 18 := @natSpan_join (Cell row095 295144 2) 125 9 9 c95_125_9 c95_134_9
private theorem c95_107_36 : NatSpan (Cell row095 295144 2) 107 36 := @natSpan_join (Cell row095 295144 2) 107 18 18 c95_107_18 c95_125_18
private theorem c95_71_72 : NatSpan (Cell row095 295144 2) 71 72 := @natSpan_join (Cell row095 295144 2) 71 36 36 c95_71_36 c95_107_36
private theorem c95_0_143 : NatSpan (Cell row095 295144 2) 0 143 := @natSpan_join (Cell row095 295144 2) 0 71 72 c95_0_71 c95_71_72
private theorem c95_143_4 : NatSpan (Cell row095 295144 2) 143 4 := by decide +kernel
private theorem c95_147_5 : NatSpan (Cell row095 295144 2) 147 5 := by decide +kernel
private theorem c95_143_9 : NatSpan (Cell row095 295144 2) 143 9 := @natSpan_join (Cell row095 295144 2) 143 4 5 c95_143_4 c95_147_5
private theorem c95_152_4 : NatSpan (Cell row095 295144 2) 152 4 := by decide +kernel
private theorem c95_156_5 : NatSpan (Cell row095 295144 2) 156 5 := by decide +kernel
private theorem c95_152_9 : NatSpan (Cell row095 295144 2) 152 9 := @natSpan_join (Cell row095 295144 2) 152 4 5 c95_152_4 c95_156_5
private theorem c95_143_18 : NatSpan (Cell row095 295144 2) 143 18 := @natSpan_join (Cell row095 295144 2) 143 9 9 c95_143_9 c95_152_9
private theorem c95_161_4 : NatSpan (Cell row095 295144 2) 161 4 := by decide +kernel
private theorem c95_165_5 : NatSpan (Cell row095 295144 2) 165 5 := by decide +kernel
private theorem c95_161_9 : NatSpan (Cell row095 295144 2) 161 9 := @natSpan_join (Cell row095 295144 2) 161 4 5 c95_161_4 c95_165_5
private theorem c95_170_4 : NatSpan (Cell row095 295144 2) 170 4 := by decide +kernel
private theorem c95_174_5 : NatSpan (Cell row095 295144 2) 174 5 := by decide +kernel
private theorem c95_170_9 : NatSpan (Cell row095 295144 2) 170 9 := @natSpan_join (Cell row095 295144 2) 170 4 5 c95_170_4 c95_174_5
private theorem c95_161_18 : NatSpan (Cell row095 295144 2) 161 18 := @natSpan_join (Cell row095 295144 2) 161 9 9 c95_161_9 c95_170_9
private theorem c95_143_36 : NatSpan (Cell row095 295144 2) 143 36 := @natSpan_join (Cell row095 295144 2) 143 18 18 c95_143_18 c95_161_18
private theorem c95_179_4 : NatSpan (Cell row095 295144 2) 179 4 := by decide +kernel
private theorem c95_183_5 : NatSpan (Cell row095 295144 2) 183 5 := by decide +kernel
private theorem c95_179_9 : NatSpan (Cell row095 295144 2) 179 9 := @natSpan_join (Cell row095 295144 2) 179 4 5 c95_179_4 c95_183_5
private theorem c95_188_4 : NatSpan (Cell row095 295144 2) 188 4 := by decide +kernel
private theorem c95_192_5 : NatSpan (Cell row095 295144 2) 192 5 := by decide +kernel
private theorem c95_188_9 : NatSpan (Cell row095 295144 2) 188 9 := @natSpan_join (Cell row095 295144 2) 188 4 5 c95_188_4 c95_192_5
private theorem c95_179_18 : NatSpan (Cell row095 295144 2) 179 18 := @natSpan_join (Cell row095 295144 2) 179 9 9 c95_179_9 c95_188_9
private theorem c95_197_4 : NatSpan (Cell row095 295144 2) 197 4 := by decide +kernel
private theorem c95_201_5 : NatSpan (Cell row095 295144 2) 201 5 := by decide +kernel
private theorem c95_197_9 : NatSpan (Cell row095 295144 2) 197 9 := @natSpan_join (Cell row095 295144 2) 197 4 5 c95_197_4 c95_201_5
private theorem c95_206_4 : NatSpan (Cell row095 295144 2) 206 4 := by decide +kernel
private theorem c95_210_5 : NatSpan (Cell row095 295144 2) 210 5 := by decide +kernel
private theorem c95_206_9 : NatSpan (Cell row095 295144 2) 206 9 := @natSpan_join (Cell row095 295144 2) 206 4 5 c95_206_4 c95_210_5
private theorem c95_197_18 : NatSpan (Cell row095 295144 2) 197 18 := @natSpan_join (Cell row095 295144 2) 197 9 9 c95_197_9 c95_206_9
private theorem c95_179_36 : NatSpan (Cell row095 295144 2) 179 36 := @natSpan_join (Cell row095 295144 2) 179 18 18 c95_179_18 c95_197_18
private theorem c95_143_72 : NatSpan (Cell row095 295144 2) 143 72 := @natSpan_join (Cell row095 295144 2) 143 36 36 c95_143_36 c95_179_36
private theorem c95_215_4 : NatSpan (Cell row095 295144 2) 215 4 := by decide +kernel
private theorem c95_219_5 : NatSpan (Cell row095 295144 2) 219 5 := by decide +kernel
private theorem c95_215_9 : NatSpan (Cell row095 295144 2) 215 9 := @natSpan_join (Cell row095 295144 2) 215 4 5 c95_215_4 c95_219_5
private theorem c95_224_4 : NatSpan (Cell row095 295144 2) 224 4 := by decide +kernel
private theorem c95_228_5 : NatSpan (Cell row095 295144 2) 228 5 := by decide +kernel
private theorem c95_224_9 : NatSpan (Cell row095 295144 2) 224 9 := @natSpan_join (Cell row095 295144 2) 224 4 5 c95_224_4 c95_228_5
private theorem c95_215_18 : NatSpan (Cell row095 295144 2) 215 18 := @natSpan_join (Cell row095 295144 2) 215 9 9 c95_215_9 c95_224_9
private theorem c95_233_4 : NatSpan (Cell row095 295144 2) 233 4 := by decide +kernel
private theorem c95_237_5 : NatSpan (Cell row095 295144 2) 237 5 := by decide +kernel
private theorem c95_233_9 : NatSpan (Cell row095 295144 2) 233 9 := @natSpan_join (Cell row095 295144 2) 233 4 5 c95_233_4 c95_237_5
private theorem c95_242_4 : NatSpan (Cell row095 295144 2) 242 4 := by decide +kernel
private theorem c95_246_5 : NatSpan (Cell row095 295144 2) 246 5 := by decide +kernel
private theorem c95_242_9 : NatSpan (Cell row095 295144 2) 242 9 := @natSpan_join (Cell row095 295144 2) 242 4 5 c95_242_4 c95_246_5
private theorem c95_233_18 : NatSpan (Cell row095 295144 2) 233 18 := @natSpan_join (Cell row095 295144 2) 233 9 9 c95_233_9 c95_242_9
private theorem c95_215_36 : NatSpan (Cell row095 295144 2) 215 36 := @natSpan_join (Cell row095 295144 2) 215 18 18 c95_215_18 c95_233_18
private theorem c95_251_4 : NatSpan (Cell row095 295144 2) 251 4 := by decide +kernel
private theorem c95_255_5 : NatSpan (Cell row095 295144 2) 255 5 := by decide +kernel
private theorem c95_251_9 : NatSpan (Cell row095 295144 2) 251 9 := @natSpan_join (Cell row095 295144 2) 251 4 5 c95_251_4 c95_255_5
private theorem c95_260_4 : NatSpan (Cell row095 295144 2) 260 4 := by decide +kernel
private theorem c95_264_5 : NatSpan (Cell row095 295144 2) 264 5 := by decide +kernel
private theorem c95_260_9 : NatSpan (Cell row095 295144 2) 260 9 := @natSpan_join (Cell row095 295144 2) 260 4 5 c95_260_4 c95_264_5
private theorem c95_251_18 : NatSpan (Cell row095 295144 2) 251 18 := @natSpan_join (Cell row095 295144 2) 251 9 9 c95_251_9 c95_260_9
private theorem c95_269_4 : NatSpan (Cell row095 295144 2) 269 4 := by decide +kernel
private theorem c95_273_5 : NatSpan (Cell row095 295144 2) 273 5 := by decide +kernel
private theorem c95_269_9 : NatSpan (Cell row095 295144 2) 269 9 := @natSpan_join (Cell row095 295144 2) 269 4 5 c95_269_4 c95_273_5
private theorem c95_278_4 : NatSpan (Cell row095 295144 2) 278 4 := by decide +kernel
private theorem c95_282_5 : NatSpan (Cell row095 295144 2) 282 5 := by decide +kernel
private theorem c95_278_9 : NatSpan (Cell row095 295144 2) 278 9 := @natSpan_join (Cell row095 295144 2) 278 4 5 c95_278_4 c95_282_5
private theorem c95_269_18 : NatSpan (Cell row095 295144 2) 269 18 := @natSpan_join (Cell row095 295144 2) 269 9 9 c95_269_9 c95_278_9
private theorem c95_251_36 : NatSpan (Cell row095 295144 2) 251 36 := @natSpan_join (Cell row095 295144 2) 251 18 18 c95_251_18 c95_269_18
private theorem c95_215_72 : NatSpan (Cell row095 295144 2) 215 72 := @natSpan_join (Cell row095 295144 2) 215 36 36 c95_215_36 c95_251_36
private theorem c95_143_144 : NatSpan (Cell row095 295144 2) 143 144 := @natSpan_join (Cell row095 295144 2) 143 72 72 c95_143_72 c95_215_72
private theorem c95_0_287 : NatSpan (Cell row095 295144 2) 0 287 := @natSpan_join (Cell row095 295144 2) 0 143 144 c95_0_143 c95_143_144
theorem romRow095 : ∀ j : Fin 287, Cell row095 295144 2 j.val := natSpan_zero c95_0_287
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace L5
def caps : List Nat := [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 41, 41, 41, 41, 41]
theorem header (b : Bool) : LayerHeader b 5 22 515 3353904537035030488315156156277422 187332337916091627924843047108875405810 := by cases b <;> decide +kernel

def d0 : Desc := ⟨94,288120,4,row094⟩
theorem d0_header (s : Bool) : Header s d0 ∧ Linked s 5 0 42 d0 := by cases s <;> decide +kernel
theorem d0_safe : SafeDesc d0 := by decide +kernel
theorem d0_cells (b : Bool) : Cells b d0 := by
  cases b
  · exact romRow094
  · exact signCells_of_verify d0 d0_safe romRow094
theorem d0_spec : d0.t.Spec (caps.drop 1) := row094_spec

def d1 : Desc := ⟨93,281432,4,row093⟩
theorem d1_header (s : Bool) : Header s d1 ∧ Linked s 5 1 42 d1 := by cases s <;> decide +kernel
theorem d1_safe : SafeDesc d1 := by decide +kernel
theorem d1_cells (b : Bool) : Cells b d1 := by
  cases b
  · exact romRow093
  · exact signCells_of_verify d1 d1_safe romRow093
theorem d1_spec : d1.t.Spec (caps.drop 2) := row093_spec

def d2 : Desc := ⟨92,275080,4,row092⟩
theorem d2_header (s : Bool) : Header s d2 ∧ Linked s 5 2 42 d2 := by cases s <;> decide +kernel
theorem d2_safe : SafeDesc d2 := by decide +kernel
theorem d2_cells (b : Bool) : Cells b d2 := by
  cases b
  · exact romRow092
  · exact signCells_of_verify d2 d2_safe romRow092
theorem d2_spec : d2.t.Spec (caps.drop 3) := row092_spec

def d3 : Desc := ⟨91,269064,4,row091⟩
theorem d3_header (s : Bool) : Header s d3 ∧ Linked s 5 3 42 d3 := by cases s <;> decide +kernel
theorem d3_safe : SafeDesc d3 := by decide +kernel
theorem d3_cells (b : Bool) : Cells b d3 := by
  cases b
  · exact romRow091
  · exact signCells_of_verify d3 d3_safe romRow091
theorem d3_spec : d3.t.Spec (caps.drop 4) := row091_spec

def d4 : Desc := ⟨90,264804,3,row090⟩
theorem d4_header (s : Bool) : Header s d4 ∧ Linked s 5 4 42 d4 := by cases s <;> decide +kernel
theorem d4_safe : SafeDesc d4 := by decide +kernel
theorem d4_cells (b : Bool) : Cells b d4 := by
  cases b
  · exact romRow090
  · exact signCells_of_verify d4 d4_safe romRow090
theorem d4_spec : d4.t.Spec (caps.drop 5) := row090_spec

def d5 : Desc := ⟨89,260796,3,row089⟩
theorem d5_header (s : Bool) : Header s d5 ∧ Linked s 5 5 42 d5 := by cases s <;> decide +kernel
theorem d5_safe : SafeDesc d5 := by decide +kernel
theorem d5_cells (b : Bool) : Cells b d5 := by
  cases b
  · exact romRow089
  · exact signCells_of_verify d5 d5_safe romRow089
theorem d5_spec : d5.t.Spec (caps.drop 6) := row089_spec

def d6 : Desc := ⟨88,257040,3,row088⟩
theorem d6_header (s : Bool) : Header s d6 ∧ Linked s 5 6 42 d6 := by cases s <;> decide +kernel
theorem d6_safe : SafeDesc d6 := by decide +kernel
theorem d6_cells (b : Bool) : Cells b d6 := by
  cases b
  · exact romRow088
  · exact signCells_of_verify d6 d6_safe romRow088
theorem d6_spec : d6.t.Spec (caps.drop 7) := row088_spec

def d7 : Desc := ⟨87,253536,3,row087⟩
theorem d7_header (s : Bool) : Header s d7 ∧ Linked s 5 7 42 d7 := by cases s <;> decide +kernel
theorem d7_safe : SafeDesc d7 := by decide +kernel
theorem d7_cells (b : Bool) : Cells b d7 := by
  cases b
  · exact romRow087
  · exact signCells_of_verify d7 d7_safe romRow087
theorem d7_spec : d7.t.Spec (caps.drop 8) := row087_spec

def d8 : Desc := ⟨86,250284,3,row086⟩
theorem d8_header (s : Bool) : Header s d8 ∧ Linked s 5 8 42 d8 := by cases s <;> decide +kernel
theorem d8_safe : SafeDesc d8 := by decide +kernel
theorem d8_cells (b : Bool) : Cells b d8 := by
  cases b
  · exact romRow086
  · exact signCells_of_verify d8 d8_safe romRow086
theorem d8_spec : d8.t.Spec (caps.drop 9) := row086_spec

def d9 : Desc := ⟨85,247284,3,row085⟩
theorem d9_header (s : Bool) : Header s d9 ∧ Linked s 5 9 42 d9 := by cases s <;> decide +kernel
theorem d9_safe : SafeDesc d9 := by decide +kernel
theorem d9_cells (b : Bool) : Cells b d9 := by
  cases b
  · exact romRow085
  · exact signCells_of_verify d9 d9_safe romRow085
theorem d9_spec : d9.t.Spec (caps.drop 10) := row085_spec

def d10 : Desc := ⟨84,245452,2,row084⟩
theorem d10_header (s : Bool) : Header s d10 ∧ Linked s 5 10 42 d10 := by cases s <;> decide +kernel
theorem d10_safe : SafeDesc d10 := by decide +kernel
theorem d10_cells (b : Bool) : Cells b d10 := by
  cases b
  · exact romRow084
  · exact signCells_of_verify d10 d10_safe romRow084
theorem d10_spec : d10.t.Spec (caps.drop 11) := row084_spec

def d11 : Desc := ⟨83,243788,2,row083⟩
theorem d11_header (s : Bool) : Header s d11 ∧ Linked s 5 11 42 d11 := by cases s <;> decide +kernel
theorem d11_safe : SafeDesc d11 := by decide +kernel
theorem d11_cells (b : Bool) : Cells b d11 := by
  cases b
  · exact romRow083
  · exact signCells_of_verify d11 d11_safe romRow083
theorem d11_spec : d11.t.Spec (caps.drop 12) := row083_spec

def d12 : Desc := ⟨82,242292,2,row082⟩
theorem d12_header (s : Bool) : Header s d12 ∧ Linked s 5 12 42 d12 := by cases s <;> decide +kernel
theorem d12_safe : SafeDesc d12 := by decide +kernel
theorem d12_cells (b : Bool) : Cells b d12 := by
  cases b
  · exact romRow082
  · exact signCells_of_verify d12 d12_safe romRow082
theorem d12_spec : d12.t.Spec (caps.drop 13) := row082_spec

def d13 : Desc := ⟨81,240964,2,row081⟩
theorem d13_header (s : Bool) : Header s d13 ∧ Linked s 5 13 42 d13 := by cases s <;> decide +kernel
theorem d13_safe : SafeDesc d13 := by decide +kernel
theorem d13_cells (b : Bool) : Cells b d13 := by
  cases b
  · exact romRow081
  · exact signCells_of_verify d13 d13_safe romRow081
theorem d13_spec : d13.t.Spec (caps.drop 14) := row081_spec

def d14 : Desc := ⟨80,239804,2,row080⟩
theorem d14_header (s : Bool) : Header s d14 ∧ Linked s 5 14 42 d14 := by cases s <;> decide +kernel
theorem d14_safe : SafeDesc d14 := by decide +kernel
theorem d14_cells (b : Bool) : Cells b d14 := by
  cases b
  · exact romRow080
  · exact signCells_of_verify d14 d14_safe romRow080
theorem d14_spec : d14.t.Spec (caps.drop 15) := row080_spec

def d15 : Desc := ⟨79,238812,2,row079⟩
theorem d15_header (s : Bool) : Header s d15 ∧ Linked s 5 15 42 d15 := by cases s <;> decide +kernel
theorem d15_safe : SafeDesc d15 := by decide +kernel
theorem d15_cells (b : Bool) : Cells b d15 := by
  cases b
  · exact romRow079
  · exact signCells_of_verify d15 d15_safe romRow079
theorem d15_spec : d15.t.Spec (caps.drop 16) := row079_spec

def d16 : Desc := ⟨5,836,1,row005⟩
theorem d16_header (s : Bool) : Header s d16 ∧ Linked s 5 16 42 d16 := by cases s <;> decide +kernel
theorem d16_safe : SafeDesc d16 := by decide +kernel
theorem d16_cells (b : Bool) : Cells b d16 := by
  cases b
  · exact romRow005
  · exact signCells_of_verify d16 d16_safe romRow005
theorem d16_spec : d16.t.Spec (caps.drop 17) := row005_spec

def d17 : Desc := ⟨4,504,1,row004⟩
theorem d17_header (s : Bool) : Header s d17 ∧ Linked s 5 17 41 d17 := by cases s <;> decide +kernel
theorem d17_safe : SafeDesc d17 := by decide +kernel
theorem d17_cells (b : Bool) : Cells b d17 := by
  cases b
  · exact romRow004
  · exact signCells_of_verify d17 d17_safe romRow004
theorem d17_spec : d17.t.Spec (caps.drop 18) := row004_spec

def d18 : Desc := ⟨3,256,1,row003⟩
theorem d18_header (s : Bool) : Header s d18 ∧ Linked s 5 18 41 d18 := by cases s <;> decide +kernel
theorem d18_safe : SafeDesc d18 := by decide +kernel
theorem d18_cells (b : Bool) : Cells b d18 := by
  cases b
  · exact romRow003
  · exact signCells_of_verify d18 d18_safe romRow003
theorem d18_spec : d18.t.Spec (caps.drop 19) := row003_spec

def d19 : Desc := ⟨2,88,1,row002⟩
theorem d19_header (s : Bool) : Header s d19 ∧ Linked s 5 19 41 d19 := by cases s <;> decide +kernel
theorem d19_safe : SafeDesc d19 := by decide +kernel
theorem d19_cells (b : Bool) : Cells b d19 := by
  cases b
  · exact romRow002
  · exact signCells_of_verify d19 d19_safe romRow002
theorem d19_spec : d19.t.Spec (caps.drop 20) := row002_spec

def d20 : Desc := ⟨1,4,1,row001⟩
theorem d20_header (s : Bool) : Header s d20 ∧ Linked s 5 20 41 d20 := by cases s <;> decide +kernel
theorem d20_safe : SafeDesc d20 := by decide +kernel
theorem d20_cells (b : Bool) : Cells b d20 := by
  cases b
  · exact romRow001
  · exact signCells_of_verify d20 d20_safe romRow001
theorem d20_spec : d20.t.Spec (caps.drop 21) := row001_spec

def d21 : Desc := ⟨0,0,1,row000⟩
theorem d21_header (s : Bool) : Header s d21 ∧ Linked s 5 21 41 d21 := by cases s <;> decide +kernel
theorem d21_safe : SafeDesc d21 := by decide +kernel
theorem d21_cells (b : Bool) : Cells b d21 := by
  cases b
  · exact romRow000
  · exact signCells_of_verify d21 d21_safe romRow000
theorem d21_spec : d21.t.Spec (caps.drop 22) := row000_spec
end L5
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end
