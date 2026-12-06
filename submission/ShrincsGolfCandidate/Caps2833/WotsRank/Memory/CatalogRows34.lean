import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R102
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows00
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows07
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows08
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows09
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows10
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows31
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows32
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows33

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c102_0_7 : NatSpan (Cell row102 326584 4) 0 7 := by decide +kernel
private theorem c102_7_7 : NatSpan (Cell row102 326584 4) 7 7 := by decide +kernel
private theorem c102_0_14 : NatSpan (Cell row102 326584 4) 0 14 := @natSpan_join (Cell row102 326584 4) 0 7 7 c102_0_7 c102_7_7
private theorem c102_14_7 : NatSpan (Cell row102 326584 4) 14 7 := by decide +kernel
private theorem c102_21_8 : NatSpan (Cell row102 326584 4) 21 8 := by decide +kernel
private theorem c102_14_15 : NatSpan (Cell row102 326584 4) 14 15 := @natSpan_join (Cell row102 326584 4) 14 7 8 c102_14_7 c102_21_8
private theorem c102_0_29 : NatSpan (Cell row102 326584 4) 0 29 := @natSpan_join (Cell row102 326584 4) 0 14 15 c102_0_14 c102_14_15
private theorem c102_29_7 : NatSpan (Cell row102 326584 4) 29 7 := by decide +kernel
private theorem c102_36_8 : NatSpan (Cell row102 326584 4) 36 8 := by decide +kernel
private theorem c102_29_15 : NatSpan (Cell row102 326584 4) 29 15 := @natSpan_join (Cell row102 326584 4) 29 7 8 c102_29_7 c102_36_8
private theorem c102_44_7 : NatSpan (Cell row102 326584 4) 44 7 := by decide +kernel
private theorem c102_51_8 : NatSpan (Cell row102 326584 4) 51 8 := by decide +kernel
private theorem c102_44_15 : NatSpan (Cell row102 326584 4) 44 15 := @natSpan_join (Cell row102 326584 4) 44 7 8 c102_44_7 c102_51_8
private theorem c102_29_30 : NatSpan (Cell row102 326584 4) 29 30 := @natSpan_join (Cell row102 326584 4) 29 15 15 c102_29_15 c102_44_15
private theorem c102_0_59 : NatSpan (Cell row102 326584 4) 0 59 := @natSpan_join (Cell row102 326584 4) 0 29 30 c102_0_29 c102_29_30
private theorem c102_59_7 : NatSpan (Cell row102 326584 4) 59 7 := by decide +kernel
private theorem c102_66_7 : NatSpan (Cell row102 326584 4) 66 7 := by decide +kernel
private theorem c102_59_14 : NatSpan (Cell row102 326584 4) 59 14 := @natSpan_join (Cell row102 326584 4) 59 7 7 c102_59_7 c102_66_7
private theorem c102_73_7 : NatSpan (Cell row102 326584 4) 73 7 := by decide +kernel
private theorem c102_80_8 : NatSpan (Cell row102 326584 4) 80 8 := by decide +kernel
private theorem c102_73_15 : NatSpan (Cell row102 326584 4) 73 15 := @natSpan_join (Cell row102 326584 4) 73 7 8 c102_73_7 c102_80_8
private theorem c102_59_29 : NatSpan (Cell row102 326584 4) 59 29 := @natSpan_join (Cell row102 326584 4) 59 14 15 c102_59_14 c102_73_15
private theorem c102_88_7 : NatSpan (Cell row102 326584 4) 88 7 := by decide +kernel
private theorem c102_95_8 : NatSpan (Cell row102 326584 4) 95 8 := by decide +kernel
private theorem c102_88_15 : NatSpan (Cell row102 326584 4) 88 15 := @natSpan_join (Cell row102 326584 4) 88 7 8 c102_88_7 c102_95_8
private theorem c102_103_7 : NatSpan (Cell row102 326584 4) 103 7 := by decide +kernel
private theorem c102_110_8 : NatSpan (Cell row102 326584 4) 110 8 := by decide +kernel
private theorem c102_103_15 : NatSpan (Cell row102 326584 4) 103 15 := @natSpan_join (Cell row102 326584 4) 103 7 8 c102_103_7 c102_110_8
private theorem c102_88_30 : NatSpan (Cell row102 326584 4) 88 30 := @natSpan_join (Cell row102 326584 4) 88 15 15 c102_88_15 c102_103_15
private theorem c102_59_59 : NatSpan (Cell row102 326584 4) 59 59 := @natSpan_join (Cell row102 326584 4) 59 29 30 c102_59_29 c102_88_30
private theorem c102_0_118 : NatSpan (Cell row102 326584 4) 0 118 := @natSpan_join (Cell row102 326584 4) 0 59 59 c102_0_59 c102_59_59
private theorem c102_118_7 : NatSpan (Cell row102 326584 4) 118 7 := by decide +kernel
private theorem c102_125_7 : NatSpan (Cell row102 326584 4) 125 7 := by decide +kernel
private theorem c102_118_14 : NatSpan (Cell row102 326584 4) 118 14 := @natSpan_join (Cell row102 326584 4) 118 7 7 c102_118_7 c102_125_7
private theorem c102_132_7 : NatSpan (Cell row102 326584 4) 132 7 := by decide +kernel
private theorem c102_139_8 : NatSpan (Cell row102 326584 4) 139 8 := by decide +kernel
private theorem c102_132_15 : NatSpan (Cell row102 326584 4) 132 15 := @natSpan_join (Cell row102 326584 4) 132 7 8 c102_132_7 c102_139_8
private theorem c102_118_29 : NatSpan (Cell row102 326584 4) 118 29 := @natSpan_join (Cell row102 326584 4) 118 14 15 c102_118_14 c102_132_15
private theorem c102_147_7 : NatSpan (Cell row102 326584 4) 147 7 := by decide +kernel
private theorem c102_154_8 : NatSpan (Cell row102 326584 4) 154 8 := by decide +kernel
private theorem c102_147_15 : NatSpan (Cell row102 326584 4) 147 15 := @natSpan_join (Cell row102 326584 4) 147 7 8 c102_147_7 c102_154_8
private theorem c102_162_7 : NatSpan (Cell row102 326584 4) 162 7 := by decide +kernel
private theorem c102_169_8 : NatSpan (Cell row102 326584 4) 169 8 := by decide +kernel
private theorem c102_162_15 : NatSpan (Cell row102 326584 4) 162 15 := @natSpan_join (Cell row102 326584 4) 162 7 8 c102_162_7 c102_169_8
private theorem c102_147_30 : NatSpan (Cell row102 326584 4) 147 30 := @natSpan_join (Cell row102 326584 4) 147 15 15 c102_147_15 c102_162_15
private theorem c102_118_59 : NatSpan (Cell row102 326584 4) 118 59 := @natSpan_join (Cell row102 326584 4) 118 29 30 c102_118_29 c102_147_30
private theorem c102_177_7 : NatSpan (Cell row102 326584 4) 177 7 := by decide +kernel
private theorem c102_184_7 : NatSpan (Cell row102 326584 4) 184 7 := by decide +kernel
private theorem c102_177_14 : NatSpan (Cell row102 326584 4) 177 14 := @natSpan_join (Cell row102 326584 4) 177 7 7 c102_177_7 c102_184_7
private theorem c102_191_7 : NatSpan (Cell row102 326584 4) 191 7 := by decide +kernel
private theorem c102_198_8 : NatSpan (Cell row102 326584 4) 198 8 := by decide +kernel
private theorem c102_191_15 : NatSpan (Cell row102 326584 4) 191 15 := @natSpan_join (Cell row102 326584 4) 191 7 8 c102_191_7 c102_198_8
private theorem c102_177_29 : NatSpan (Cell row102 326584 4) 177 29 := @natSpan_join (Cell row102 326584 4) 177 14 15 c102_177_14 c102_191_15
private theorem c102_206_7 : NatSpan (Cell row102 326584 4) 206 7 := by decide +kernel
private theorem c102_213_8 : NatSpan (Cell row102 326584 4) 213 8 := by decide +kernel
private theorem c102_206_15 : NatSpan (Cell row102 326584 4) 206 15 := @natSpan_join (Cell row102 326584 4) 206 7 8 c102_206_7 c102_213_8
private theorem c102_221_7 : NatSpan (Cell row102 326584 4) 221 7 := by decide +kernel
private theorem c102_228_8 : NatSpan (Cell row102 326584 4) 228 8 := by decide +kernel
private theorem c102_221_15 : NatSpan (Cell row102 326584 4) 221 15 := @natSpan_join (Cell row102 326584 4) 221 7 8 c102_221_7 c102_228_8
private theorem c102_206_30 : NatSpan (Cell row102 326584 4) 206 30 := @natSpan_join (Cell row102 326584 4) 206 15 15 c102_206_15 c102_221_15
private theorem c102_177_59 : NatSpan (Cell row102 326584 4) 177 59 := @natSpan_join (Cell row102 326584 4) 177 29 30 c102_177_29 c102_206_30
private theorem c102_118_118 : NatSpan (Cell row102 326584 4) 118 118 := @natSpan_join (Cell row102 326584 4) 118 59 59 c102_118_59 c102_177_59
private theorem c102_0_236 : NatSpan (Cell row102 326584 4) 0 236 := @natSpan_join (Cell row102 326584 4) 0 118 118 c102_0_118 c102_118_118
private theorem c102_236_7 : NatSpan (Cell row102 326584 4) 236 7 := by decide +kernel
private theorem c102_243_7 : NatSpan (Cell row102 326584 4) 243 7 := by decide +kernel
private theorem c102_236_14 : NatSpan (Cell row102 326584 4) 236 14 := @natSpan_join (Cell row102 326584 4) 236 7 7 c102_236_7 c102_243_7
private theorem c102_250_7 : NatSpan (Cell row102 326584 4) 250 7 := by decide +kernel
private theorem c102_257_8 : NatSpan (Cell row102 326584 4) 257 8 := by decide +kernel
private theorem c102_250_15 : NatSpan (Cell row102 326584 4) 250 15 := @natSpan_join (Cell row102 326584 4) 250 7 8 c102_250_7 c102_257_8
private theorem c102_236_29 : NatSpan (Cell row102 326584 4) 236 29 := @natSpan_join (Cell row102 326584 4) 236 14 15 c102_236_14 c102_250_15
private theorem c102_265_7 : NatSpan (Cell row102 326584 4) 265 7 := by decide +kernel
private theorem c102_272_8 : NatSpan (Cell row102 326584 4) 272 8 := by decide +kernel
private theorem c102_265_15 : NatSpan (Cell row102 326584 4) 265 15 := @natSpan_join (Cell row102 326584 4) 265 7 8 c102_265_7 c102_272_8
private theorem c102_280_7 : NatSpan (Cell row102 326584 4) 280 7 := by decide +kernel
private theorem c102_287_8 : NatSpan (Cell row102 326584 4) 287 8 := by decide +kernel
private theorem c102_280_15 : NatSpan (Cell row102 326584 4) 280 15 := @natSpan_join (Cell row102 326584 4) 280 7 8 c102_280_7 c102_287_8
private theorem c102_265_30 : NatSpan (Cell row102 326584 4) 265 30 := @natSpan_join (Cell row102 326584 4) 265 15 15 c102_265_15 c102_280_15
private theorem c102_236_59 : NatSpan (Cell row102 326584 4) 236 59 := @natSpan_join (Cell row102 326584 4) 236 29 30 c102_236_29 c102_265_30
private theorem c102_295_7 : NatSpan (Cell row102 326584 4) 295 7 := by decide +kernel
private theorem c102_302_7 : NatSpan (Cell row102 326584 4) 302 7 := by decide +kernel
private theorem c102_295_14 : NatSpan (Cell row102 326584 4) 295 14 := @natSpan_join (Cell row102 326584 4) 295 7 7 c102_295_7 c102_302_7
private theorem c102_309_7 : NatSpan (Cell row102 326584 4) 309 7 := by decide +kernel
private theorem c102_316_8 : NatSpan (Cell row102 326584 4) 316 8 := by decide +kernel
private theorem c102_309_15 : NatSpan (Cell row102 326584 4) 309 15 := @natSpan_join (Cell row102 326584 4) 309 7 8 c102_309_7 c102_316_8
private theorem c102_295_29 : NatSpan (Cell row102 326584 4) 295 29 := @natSpan_join (Cell row102 326584 4) 295 14 15 c102_295_14 c102_309_15
private theorem c102_324_7 : NatSpan (Cell row102 326584 4) 324 7 := by decide +kernel
private theorem c102_331_8 : NatSpan (Cell row102 326584 4) 331 8 := by decide +kernel
private theorem c102_324_15 : NatSpan (Cell row102 326584 4) 324 15 := @natSpan_join (Cell row102 326584 4) 324 7 8 c102_324_7 c102_331_8
private theorem c102_339_7 : NatSpan (Cell row102 326584 4) 339 7 := by decide +kernel
private theorem c102_346_8 : NatSpan (Cell row102 326584 4) 346 8 := by decide +kernel
private theorem c102_339_15 : NatSpan (Cell row102 326584 4) 339 15 := @natSpan_join (Cell row102 326584 4) 339 7 8 c102_339_7 c102_346_8
private theorem c102_324_30 : NatSpan (Cell row102 326584 4) 324 30 := @natSpan_join (Cell row102 326584 4) 324 15 15 c102_324_15 c102_339_15
private theorem c102_295_59 : NatSpan (Cell row102 326584 4) 295 59 := @natSpan_join (Cell row102 326584 4) 295 29 30 c102_295_29 c102_324_30
private theorem c102_236_118 : NatSpan (Cell row102 326584 4) 236 118 := @natSpan_join (Cell row102 326584 4) 236 59 59 c102_236_59 c102_295_59
private theorem c102_354_7 : NatSpan (Cell row102 326584 4) 354 7 := by decide +kernel
private theorem c102_361_7 : NatSpan (Cell row102 326584 4) 361 7 := by decide +kernel
private theorem c102_354_14 : NatSpan (Cell row102 326584 4) 354 14 := @natSpan_join (Cell row102 326584 4) 354 7 7 c102_354_7 c102_361_7
private theorem c102_368_7 : NatSpan (Cell row102 326584 4) 368 7 := by decide +kernel
private theorem c102_375_8 : NatSpan (Cell row102 326584 4) 375 8 := by decide +kernel
private theorem c102_368_15 : NatSpan (Cell row102 326584 4) 368 15 := @natSpan_join (Cell row102 326584 4) 368 7 8 c102_368_7 c102_375_8
private theorem c102_354_29 : NatSpan (Cell row102 326584 4) 354 29 := @natSpan_join (Cell row102 326584 4) 354 14 15 c102_354_14 c102_368_15
private theorem c102_383_7 : NatSpan (Cell row102 326584 4) 383 7 := by decide +kernel
private theorem c102_390_8 : NatSpan (Cell row102 326584 4) 390 8 := by decide +kernel
private theorem c102_383_15 : NatSpan (Cell row102 326584 4) 383 15 := @natSpan_join (Cell row102 326584 4) 383 7 8 c102_383_7 c102_390_8
private theorem c102_398_7 : NatSpan (Cell row102 326584 4) 398 7 := by decide +kernel
private theorem c102_405_8 : NatSpan (Cell row102 326584 4) 405 8 := by decide +kernel
private theorem c102_398_15 : NatSpan (Cell row102 326584 4) 398 15 := @natSpan_join (Cell row102 326584 4) 398 7 8 c102_398_7 c102_405_8
private theorem c102_383_30 : NatSpan (Cell row102 326584 4) 383 30 := @natSpan_join (Cell row102 326584 4) 383 15 15 c102_383_15 c102_398_15
private theorem c102_354_59 : NatSpan (Cell row102 326584 4) 354 59 := @natSpan_join (Cell row102 326584 4) 354 29 30 c102_354_29 c102_383_30
private theorem c102_413_7 : NatSpan (Cell row102 326584 4) 413 7 := by decide +kernel
private theorem c102_420_8 : NatSpan (Cell row102 326584 4) 420 8 := by decide +kernel
private theorem c102_413_15 : NatSpan (Cell row102 326584 4) 413 15 := @natSpan_join (Cell row102 326584 4) 413 7 8 c102_413_7 c102_420_8
private theorem c102_428_7 : NatSpan (Cell row102 326584 4) 428 7 := by decide +kernel
private theorem c102_435_8 : NatSpan (Cell row102 326584 4) 435 8 := by decide +kernel
private theorem c102_428_15 : NatSpan (Cell row102 326584 4) 428 15 := @natSpan_join (Cell row102 326584 4) 428 7 8 c102_428_7 c102_435_8
private theorem c102_413_30 : NatSpan (Cell row102 326584 4) 413 30 := @natSpan_join (Cell row102 326584 4) 413 15 15 c102_413_15 c102_428_15
private theorem c102_443_7 : NatSpan (Cell row102 326584 4) 443 7 := by decide +kernel
private theorem c102_450_8 : NatSpan (Cell row102 326584 4) 450 8 := by decide +kernel
private theorem c102_443_15 : NatSpan (Cell row102 326584 4) 443 15 := @natSpan_join (Cell row102 326584 4) 443 7 8 c102_443_7 c102_450_8
private theorem c102_458_7 : NatSpan (Cell row102 326584 4) 458 7 := by decide +kernel
private theorem c102_465_8 : NatSpan (Cell row102 326584 4) 465 8 := by decide +kernel
private theorem c102_458_15 : NatSpan (Cell row102 326584 4) 458 15 := @natSpan_join (Cell row102 326584 4) 458 7 8 c102_458_7 c102_465_8
private theorem c102_443_30 : NatSpan (Cell row102 326584 4) 443 30 := @natSpan_join (Cell row102 326584 4) 443 15 15 c102_443_15 c102_458_15
private theorem c102_413_60 : NatSpan (Cell row102 326584 4) 413 60 := @natSpan_join (Cell row102 326584 4) 413 30 30 c102_413_30 c102_443_30
private theorem c102_354_119 : NatSpan (Cell row102 326584 4) 354 119 := @natSpan_join (Cell row102 326584 4) 354 59 60 c102_354_59 c102_413_60
private theorem c102_236_237 : NatSpan (Cell row102 326584 4) 236 237 := @natSpan_join (Cell row102 326584 4) 236 118 119 c102_236_118 c102_354_119
private theorem c102_0_473 : NatSpan (Cell row102 326584 4) 0 473 := @natSpan_join (Cell row102 326584 4) 0 236 237 c102_0_236 c102_236_237
theorem romRow102 : ∀ j : Fin 473, Cell row102 326584 4 j.val := natSpan_zero c102_0_473
private theorem c103_0_7 : NatSpan (Cell row103 334152 4) 0 7 := by decide +kernel
private theorem c103_7_8 : NatSpan (Cell row103 334152 4) 7 8 := by decide +kernel
private theorem c103_0_15 : NatSpan (Cell row103 334152 4) 0 15 := @natSpan_join (Cell row103 334152 4) 0 7 8 c103_0_7 c103_7_8
private theorem c103_15_8 : NatSpan (Cell row103 334152 4) 15 8 := by decide +kernel
private theorem c103_23_8 : NatSpan (Cell row103 334152 4) 23 8 := by decide +kernel
private theorem c103_15_16 : NatSpan (Cell row103 334152 4) 15 16 := @natSpan_join (Cell row103 334152 4) 15 8 8 c103_15_8 c103_23_8
private theorem c103_0_31 : NatSpan (Cell row103 334152 4) 0 31 := @natSpan_join (Cell row103 334152 4) 0 15 16 c103_0_15 c103_15_16
private theorem c103_31_7 : NatSpan (Cell row103 334152 4) 31 7 := by decide +kernel
private theorem c103_38_8 : NatSpan (Cell row103 334152 4) 38 8 := by decide +kernel
private theorem c103_31_15 : NatSpan (Cell row103 334152 4) 31 15 := @natSpan_join (Cell row103 334152 4) 31 7 8 c103_31_7 c103_38_8
private theorem c103_46_8 : NatSpan (Cell row103 334152 4) 46 8 := by decide +kernel
private theorem c103_54_8 : NatSpan (Cell row103 334152 4) 54 8 := by decide +kernel
private theorem c103_46_16 : NatSpan (Cell row103 334152 4) 46 16 := @natSpan_join (Cell row103 334152 4) 46 8 8 c103_46_8 c103_54_8
private theorem c103_31_31 : NatSpan (Cell row103 334152 4) 31 31 := @natSpan_join (Cell row103 334152 4) 31 15 16 c103_31_15 c103_46_16
private theorem c103_0_62 : NatSpan (Cell row103 334152 4) 0 62 := @natSpan_join (Cell row103 334152 4) 0 31 31 c103_0_31 c103_31_31
private theorem c103_62_7 : NatSpan (Cell row103 334152 4) 62 7 := by decide +kernel
private theorem c103_69_8 : NatSpan (Cell row103 334152 4) 69 8 := by decide +kernel
private theorem c103_62_15 : NatSpan (Cell row103 334152 4) 62 15 := @natSpan_join (Cell row103 334152 4) 62 7 8 c103_62_7 c103_69_8
private theorem c103_77_8 : NatSpan (Cell row103 334152 4) 77 8 := by decide +kernel
private theorem c103_85_8 : NatSpan (Cell row103 334152 4) 85 8 := by decide +kernel
private theorem c103_77_16 : NatSpan (Cell row103 334152 4) 77 16 := @natSpan_join (Cell row103 334152 4) 77 8 8 c103_77_8 c103_85_8
private theorem c103_62_31 : NatSpan (Cell row103 334152 4) 62 31 := @natSpan_join (Cell row103 334152 4) 62 15 16 c103_62_15 c103_77_16
private theorem c103_93_7 : NatSpan (Cell row103 334152 4) 93 7 := by decide +kernel
private theorem c103_100_8 : NatSpan (Cell row103 334152 4) 100 8 := by decide +kernel
private theorem c103_93_15 : NatSpan (Cell row103 334152 4) 93 15 := @natSpan_join (Cell row103 334152 4) 93 7 8 c103_93_7 c103_100_8
private theorem c103_108_8 : NatSpan (Cell row103 334152 4) 108 8 := by decide +kernel
private theorem c103_116_8 : NatSpan (Cell row103 334152 4) 116 8 := by decide +kernel
private theorem c103_108_16 : NatSpan (Cell row103 334152 4) 108 16 := @natSpan_join (Cell row103 334152 4) 108 8 8 c103_108_8 c103_116_8
private theorem c103_93_31 : NatSpan (Cell row103 334152 4) 93 31 := @natSpan_join (Cell row103 334152 4) 93 15 16 c103_93_15 c103_108_16
private theorem c103_62_62 : NatSpan (Cell row103 334152 4) 62 62 := @natSpan_join (Cell row103 334152 4) 62 31 31 c103_62_31 c103_93_31
private theorem c103_0_124 : NatSpan (Cell row103 334152 4) 0 124 := @natSpan_join (Cell row103 334152 4) 0 62 62 c103_0_62 c103_62_62
private theorem c103_124_7 : NatSpan (Cell row103 334152 4) 124 7 := by decide +kernel
private theorem c103_131_8 : NatSpan (Cell row103 334152 4) 131 8 := by decide +kernel
private theorem c103_124_15 : NatSpan (Cell row103 334152 4) 124 15 := @natSpan_join (Cell row103 334152 4) 124 7 8 c103_124_7 c103_131_8
private theorem c103_139_8 : NatSpan (Cell row103 334152 4) 139 8 := by decide +kernel
private theorem c103_147_8 : NatSpan (Cell row103 334152 4) 147 8 := by decide +kernel
private theorem c103_139_16 : NatSpan (Cell row103 334152 4) 139 16 := @natSpan_join (Cell row103 334152 4) 139 8 8 c103_139_8 c103_147_8
private theorem c103_124_31 : NatSpan (Cell row103 334152 4) 124 31 := @natSpan_join (Cell row103 334152 4) 124 15 16 c103_124_15 c103_139_16
private theorem c103_155_7 : NatSpan (Cell row103 334152 4) 155 7 := by decide +kernel
private theorem c103_162_8 : NatSpan (Cell row103 334152 4) 162 8 := by decide +kernel
private theorem c103_155_15 : NatSpan (Cell row103 334152 4) 155 15 := @natSpan_join (Cell row103 334152 4) 155 7 8 c103_155_7 c103_162_8
private theorem c103_170_8 : NatSpan (Cell row103 334152 4) 170 8 := by decide +kernel
private theorem c103_178_8 : NatSpan (Cell row103 334152 4) 178 8 := by decide +kernel
private theorem c103_170_16 : NatSpan (Cell row103 334152 4) 170 16 := @natSpan_join (Cell row103 334152 4) 170 8 8 c103_170_8 c103_178_8
private theorem c103_155_31 : NatSpan (Cell row103 334152 4) 155 31 := @natSpan_join (Cell row103 334152 4) 155 15 16 c103_155_15 c103_170_16
private theorem c103_124_62 : NatSpan (Cell row103 334152 4) 124 62 := @natSpan_join (Cell row103 334152 4) 124 31 31 c103_124_31 c103_155_31
private theorem c103_186_7 : NatSpan (Cell row103 334152 4) 186 7 := by decide +kernel
private theorem c103_193_8 : NatSpan (Cell row103 334152 4) 193 8 := by decide +kernel
private theorem c103_186_15 : NatSpan (Cell row103 334152 4) 186 15 := @natSpan_join (Cell row103 334152 4) 186 7 8 c103_186_7 c103_193_8
private theorem c103_201_8 : NatSpan (Cell row103 334152 4) 201 8 := by decide +kernel
private theorem c103_209_8 : NatSpan (Cell row103 334152 4) 209 8 := by decide +kernel
private theorem c103_201_16 : NatSpan (Cell row103 334152 4) 201 16 := @natSpan_join (Cell row103 334152 4) 201 8 8 c103_201_8 c103_209_8
private theorem c103_186_31 : NatSpan (Cell row103 334152 4) 186 31 := @natSpan_join (Cell row103 334152 4) 186 15 16 c103_186_15 c103_201_16
private theorem c103_217_8 : NatSpan (Cell row103 334152 4) 217 8 := by decide +kernel
private theorem c103_225_8 : NatSpan (Cell row103 334152 4) 225 8 := by decide +kernel
private theorem c103_217_16 : NatSpan (Cell row103 334152 4) 217 16 := @natSpan_join (Cell row103 334152 4) 217 8 8 c103_217_8 c103_225_8
private theorem c103_233_8 : NatSpan (Cell row103 334152 4) 233 8 := by decide +kernel
private theorem c103_241_8 : NatSpan (Cell row103 334152 4) 241 8 := by decide +kernel
private theorem c103_233_16 : NatSpan (Cell row103 334152 4) 233 16 := @natSpan_join (Cell row103 334152 4) 233 8 8 c103_233_8 c103_241_8
private theorem c103_217_32 : NatSpan (Cell row103 334152 4) 217 32 := @natSpan_join (Cell row103 334152 4) 217 16 16 c103_217_16 c103_233_16
private theorem c103_186_63 : NatSpan (Cell row103 334152 4) 186 63 := @natSpan_join (Cell row103 334152 4) 186 31 32 c103_186_31 c103_217_32
private theorem c103_124_125 : NatSpan (Cell row103 334152 4) 124 125 := @natSpan_join (Cell row103 334152 4) 124 62 63 c103_124_62 c103_186_63
private theorem c103_0_249 : NatSpan (Cell row103 334152 4) 0 249 := @natSpan_join (Cell row103 334152 4) 0 124 125 c103_0_124 c103_124_125
private theorem c103_249_7 : NatSpan (Cell row103 334152 4) 249 7 := by decide +kernel
private theorem c103_256_8 : NatSpan (Cell row103 334152 4) 256 8 := by decide +kernel
private theorem c103_249_15 : NatSpan (Cell row103 334152 4) 249 15 := @natSpan_join (Cell row103 334152 4) 249 7 8 c103_249_7 c103_256_8
private theorem c103_264_8 : NatSpan (Cell row103 334152 4) 264 8 := by decide +kernel
private theorem c103_272_8 : NatSpan (Cell row103 334152 4) 272 8 := by decide +kernel
private theorem c103_264_16 : NatSpan (Cell row103 334152 4) 264 16 := @natSpan_join (Cell row103 334152 4) 264 8 8 c103_264_8 c103_272_8
private theorem c103_249_31 : NatSpan (Cell row103 334152 4) 249 31 := @natSpan_join (Cell row103 334152 4) 249 15 16 c103_249_15 c103_264_16
private theorem c103_280_7 : NatSpan (Cell row103 334152 4) 280 7 := by decide +kernel
private theorem c103_287_8 : NatSpan (Cell row103 334152 4) 287 8 := by decide +kernel
private theorem c103_280_15 : NatSpan (Cell row103 334152 4) 280 15 := @natSpan_join (Cell row103 334152 4) 280 7 8 c103_280_7 c103_287_8
private theorem c103_295_8 : NatSpan (Cell row103 334152 4) 295 8 := by decide +kernel
private theorem c103_303_8 : NatSpan (Cell row103 334152 4) 303 8 := by decide +kernel
private theorem c103_295_16 : NatSpan (Cell row103 334152 4) 295 16 := @natSpan_join (Cell row103 334152 4) 295 8 8 c103_295_8 c103_303_8
private theorem c103_280_31 : NatSpan (Cell row103 334152 4) 280 31 := @natSpan_join (Cell row103 334152 4) 280 15 16 c103_280_15 c103_295_16
private theorem c103_249_62 : NatSpan (Cell row103 334152 4) 249 62 := @natSpan_join (Cell row103 334152 4) 249 31 31 c103_249_31 c103_280_31
private theorem c103_311_7 : NatSpan (Cell row103 334152 4) 311 7 := by decide +kernel
private theorem c103_318_8 : NatSpan (Cell row103 334152 4) 318 8 := by decide +kernel
private theorem c103_311_15 : NatSpan (Cell row103 334152 4) 311 15 := @natSpan_join (Cell row103 334152 4) 311 7 8 c103_311_7 c103_318_8
private theorem c103_326_8 : NatSpan (Cell row103 334152 4) 326 8 := by decide +kernel
private theorem c103_334_8 : NatSpan (Cell row103 334152 4) 334 8 := by decide +kernel
private theorem c103_326_16 : NatSpan (Cell row103 334152 4) 326 16 := @natSpan_join (Cell row103 334152 4) 326 8 8 c103_326_8 c103_334_8
private theorem c103_311_31 : NatSpan (Cell row103 334152 4) 311 31 := @natSpan_join (Cell row103 334152 4) 311 15 16 c103_311_15 c103_326_16
private theorem c103_342_8 : NatSpan (Cell row103 334152 4) 342 8 := by decide +kernel
private theorem c103_350_8 : NatSpan (Cell row103 334152 4) 350 8 := by decide +kernel
private theorem c103_342_16 : NatSpan (Cell row103 334152 4) 342 16 := @natSpan_join (Cell row103 334152 4) 342 8 8 c103_342_8 c103_350_8
private theorem c103_358_8 : NatSpan (Cell row103 334152 4) 358 8 := by decide +kernel
private theorem c103_366_8 : NatSpan (Cell row103 334152 4) 366 8 := by decide +kernel
private theorem c103_358_16 : NatSpan (Cell row103 334152 4) 358 16 := @natSpan_join (Cell row103 334152 4) 358 8 8 c103_358_8 c103_366_8
private theorem c103_342_32 : NatSpan (Cell row103 334152 4) 342 32 := @natSpan_join (Cell row103 334152 4) 342 16 16 c103_342_16 c103_358_16
private theorem c103_311_63 : NatSpan (Cell row103 334152 4) 311 63 := @natSpan_join (Cell row103 334152 4) 311 31 32 c103_311_31 c103_342_32
private theorem c103_249_125 : NatSpan (Cell row103 334152 4) 249 125 := @natSpan_join (Cell row103 334152 4) 249 62 63 c103_249_62 c103_311_63
private theorem c103_374_7 : NatSpan (Cell row103 334152 4) 374 7 := by decide +kernel
private theorem c103_381_8 : NatSpan (Cell row103 334152 4) 381 8 := by decide +kernel
private theorem c103_374_15 : NatSpan (Cell row103 334152 4) 374 15 := @natSpan_join (Cell row103 334152 4) 374 7 8 c103_374_7 c103_381_8
private theorem c103_389_8 : NatSpan (Cell row103 334152 4) 389 8 := by decide +kernel
private theorem c103_397_8 : NatSpan (Cell row103 334152 4) 397 8 := by decide +kernel
private theorem c103_389_16 : NatSpan (Cell row103 334152 4) 389 16 := @natSpan_join (Cell row103 334152 4) 389 8 8 c103_389_8 c103_397_8
private theorem c103_374_31 : NatSpan (Cell row103 334152 4) 374 31 := @natSpan_join (Cell row103 334152 4) 374 15 16 c103_374_15 c103_389_16
private theorem c103_405_7 : NatSpan (Cell row103 334152 4) 405 7 := by decide +kernel
private theorem c103_412_8 : NatSpan (Cell row103 334152 4) 412 8 := by decide +kernel
private theorem c103_405_15 : NatSpan (Cell row103 334152 4) 405 15 := @natSpan_join (Cell row103 334152 4) 405 7 8 c103_405_7 c103_412_8
private theorem c103_420_8 : NatSpan (Cell row103 334152 4) 420 8 := by decide +kernel
private theorem c103_428_8 : NatSpan (Cell row103 334152 4) 428 8 := by decide +kernel
private theorem c103_420_16 : NatSpan (Cell row103 334152 4) 420 16 := @natSpan_join (Cell row103 334152 4) 420 8 8 c103_420_8 c103_428_8
private theorem c103_405_31 : NatSpan (Cell row103 334152 4) 405 31 := @natSpan_join (Cell row103 334152 4) 405 15 16 c103_405_15 c103_420_16
private theorem c103_374_62 : NatSpan (Cell row103 334152 4) 374 62 := @natSpan_join (Cell row103 334152 4) 374 31 31 c103_374_31 c103_405_31
private theorem c103_436_7 : NatSpan (Cell row103 334152 4) 436 7 := by decide +kernel
private theorem c103_443_8 : NatSpan (Cell row103 334152 4) 443 8 := by decide +kernel
private theorem c103_436_15 : NatSpan (Cell row103 334152 4) 436 15 := @natSpan_join (Cell row103 334152 4) 436 7 8 c103_436_7 c103_443_8
private theorem c103_451_8 : NatSpan (Cell row103 334152 4) 451 8 := by decide +kernel
private theorem c103_459_8 : NatSpan (Cell row103 334152 4) 459 8 := by decide +kernel
private theorem c103_451_16 : NatSpan (Cell row103 334152 4) 451 16 := @natSpan_join (Cell row103 334152 4) 451 8 8 c103_451_8 c103_459_8
private theorem c103_436_31 : NatSpan (Cell row103 334152 4) 436 31 := @natSpan_join (Cell row103 334152 4) 436 15 16 c103_436_15 c103_451_16
private theorem c103_467_8 : NatSpan (Cell row103 334152 4) 467 8 := by decide +kernel
private theorem c103_475_8 : NatSpan (Cell row103 334152 4) 475 8 := by decide +kernel
private theorem c103_467_16 : NatSpan (Cell row103 334152 4) 467 16 := @natSpan_join (Cell row103 334152 4) 467 8 8 c103_467_8 c103_475_8
private theorem c103_483_8 : NatSpan (Cell row103 334152 4) 483 8 := by decide +kernel
private theorem c103_491_8 : NatSpan (Cell row103 334152 4) 491 8 := by decide +kernel
private theorem c103_483_16 : NatSpan (Cell row103 334152 4) 483 16 := @natSpan_join (Cell row103 334152 4) 483 8 8 c103_483_8 c103_491_8
private theorem c103_467_32 : NatSpan (Cell row103 334152 4) 467 32 := @natSpan_join (Cell row103 334152 4) 467 16 16 c103_467_16 c103_483_16
private theorem c103_436_63 : NatSpan (Cell row103 334152 4) 436 63 := @natSpan_join (Cell row103 334152 4) 436 31 32 c103_436_31 c103_467_32
private theorem c103_374_125 : NatSpan (Cell row103 334152 4) 374 125 := @natSpan_join (Cell row103 334152 4) 374 62 63 c103_374_62 c103_436_63
private theorem c103_249_250 : NatSpan (Cell row103 334152 4) 249 250 := @natSpan_join (Cell row103 334152 4) 249 125 125 c103_249_125 c103_374_125
private theorem c103_0_499 : NatSpan (Cell row103 334152 4) 0 499 := @natSpan_join (Cell row103 334152 4) 0 249 250 c103_0_249 c103_249_250
theorem romRow103 : ∀ j : Fin 499, Cell row103 334152 4 j.val := natSpan_zero c103_0_499
private theorem c104_0_8 : NatSpan (Cell row104 342136 4) 0 8 := by decide +kernel
private theorem c104_8_8 : NatSpan (Cell row104 342136 4) 8 8 := by decide +kernel
private theorem c104_0_16 : NatSpan (Cell row104 342136 4) 0 16 := @natSpan_join (Cell row104 342136 4) 0 8 8 c104_0_8 c104_8_8
private theorem c104_16_8 : NatSpan (Cell row104 342136 4) 16 8 := by decide +kernel
private theorem c104_24_8 : NatSpan (Cell row104 342136 4) 24 8 := by decide +kernel
private theorem c104_16_16 : NatSpan (Cell row104 342136 4) 16 16 := @natSpan_join (Cell row104 342136 4) 16 8 8 c104_16_8 c104_24_8
private theorem c104_0_32 : NatSpan (Cell row104 342136 4) 0 32 := @natSpan_join (Cell row104 342136 4) 0 16 16 c104_0_16 c104_16_16
private theorem c104_32_8 : NatSpan (Cell row104 342136 4) 32 8 := by decide +kernel
private theorem c104_40_8 : NatSpan (Cell row104 342136 4) 40 8 := by decide +kernel
private theorem c104_32_16 : NatSpan (Cell row104 342136 4) 32 16 := @natSpan_join (Cell row104 342136 4) 32 8 8 c104_32_8 c104_40_8
private theorem c104_48_8 : NatSpan (Cell row104 342136 4) 48 8 := by decide +kernel
private theorem c104_56_4 : NatSpan (Cell row104 342136 4) 56 4 := by decide +kernel
private theorem c104_60_5 : NatSpan (Cell row104 342136 4) 60 5 := by decide +kernel
private theorem c104_56_9 : NatSpan (Cell row104 342136 4) 56 9 := @natSpan_join (Cell row104 342136 4) 56 4 5 c104_56_4 c104_60_5
private theorem c104_48_17 : NatSpan (Cell row104 342136 4) 48 17 := @natSpan_join (Cell row104 342136 4) 48 8 9 c104_48_8 c104_56_9
private theorem c104_32_33 : NatSpan (Cell row104 342136 4) 32 33 := @natSpan_join (Cell row104 342136 4) 32 16 17 c104_32_16 c104_48_17
private theorem c104_0_65 : NatSpan (Cell row104 342136 4) 0 65 := @natSpan_join (Cell row104 342136 4) 0 32 33 c104_0_32 c104_32_33
private theorem c104_65_8 : NatSpan (Cell row104 342136 4) 65 8 := by decide +kernel
private theorem c104_73_8 : NatSpan (Cell row104 342136 4) 73 8 := by decide +kernel
private theorem c104_65_16 : NatSpan (Cell row104 342136 4) 65 16 := @natSpan_join (Cell row104 342136 4) 65 8 8 c104_65_8 c104_73_8
private theorem c104_81_8 : NatSpan (Cell row104 342136 4) 81 8 := by decide +kernel
private theorem c104_89_4 : NatSpan (Cell row104 342136 4) 89 4 := by decide +kernel
private theorem c104_93_5 : NatSpan (Cell row104 342136 4) 93 5 := by decide +kernel
private theorem c104_89_9 : NatSpan (Cell row104 342136 4) 89 9 := @natSpan_join (Cell row104 342136 4) 89 4 5 c104_89_4 c104_93_5
private theorem c104_81_17 : NatSpan (Cell row104 342136 4) 81 17 := @natSpan_join (Cell row104 342136 4) 81 8 9 c104_81_8 c104_89_9
private theorem c104_65_33 : NatSpan (Cell row104 342136 4) 65 33 := @natSpan_join (Cell row104 342136 4) 65 16 17 c104_65_16 c104_81_17
private theorem c104_98_8 : NatSpan (Cell row104 342136 4) 98 8 := by decide +kernel
private theorem c104_106_8 : NatSpan (Cell row104 342136 4) 106 8 := by decide +kernel
private theorem c104_98_16 : NatSpan (Cell row104 342136 4) 98 16 := @natSpan_join (Cell row104 342136 4) 98 8 8 c104_98_8 c104_106_8
private theorem c104_114_8 : NatSpan (Cell row104 342136 4) 114 8 := by decide +kernel
private theorem c104_122_4 : NatSpan (Cell row104 342136 4) 122 4 := by decide +kernel
private theorem c104_126_5 : NatSpan (Cell row104 342136 4) 126 5 := by decide +kernel
private theorem c104_122_9 : NatSpan (Cell row104 342136 4) 122 9 := @natSpan_join (Cell row104 342136 4) 122 4 5 c104_122_4 c104_126_5
private theorem c104_114_17 : NatSpan (Cell row104 342136 4) 114 17 := @natSpan_join (Cell row104 342136 4) 114 8 9 c104_114_8 c104_122_9
private theorem c104_98_33 : NatSpan (Cell row104 342136 4) 98 33 := @natSpan_join (Cell row104 342136 4) 98 16 17 c104_98_16 c104_114_17
private theorem c104_65_66 : NatSpan (Cell row104 342136 4) 65 66 := @natSpan_join (Cell row104 342136 4) 65 33 33 c104_65_33 c104_98_33
private theorem c104_0_131 : NatSpan (Cell row104 342136 4) 0 131 := @natSpan_join (Cell row104 342136 4) 0 65 66 c104_0_65 c104_65_66
private theorem c104_131_8 : NatSpan (Cell row104 342136 4) 131 8 := by decide +kernel
private theorem c104_139_8 : NatSpan (Cell row104 342136 4) 139 8 := by decide +kernel
private theorem c104_131_16 : NatSpan (Cell row104 342136 4) 131 16 := @natSpan_join (Cell row104 342136 4) 131 8 8 c104_131_8 c104_139_8
private theorem c104_147_8 : NatSpan (Cell row104 342136 4) 147 8 := by decide +kernel
private theorem c104_155_4 : NatSpan (Cell row104 342136 4) 155 4 := by decide +kernel
private theorem c104_159_5 : NatSpan (Cell row104 342136 4) 159 5 := by decide +kernel
private theorem c104_155_9 : NatSpan (Cell row104 342136 4) 155 9 := @natSpan_join (Cell row104 342136 4) 155 4 5 c104_155_4 c104_159_5
private theorem c104_147_17 : NatSpan (Cell row104 342136 4) 147 17 := @natSpan_join (Cell row104 342136 4) 147 8 9 c104_147_8 c104_155_9
private theorem c104_131_33 : NatSpan (Cell row104 342136 4) 131 33 := @natSpan_join (Cell row104 342136 4) 131 16 17 c104_131_16 c104_147_17
private theorem c104_164_8 : NatSpan (Cell row104 342136 4) 164 8 := by decide +kernel
private theorem c104_172_8 : NatSpan (Cell row104 342136 4) 172 8 := by decide +kernel
private theorem c104_164_16 : NatSpan (Cell row104 342136 4) 164 16 := @natSpan_join (Cell row104 342136 4) 164 8 8 c104_164_8 c104_172_8
private theorem c104_180_8 : NatSpan (Cell row104 342136 4) 180 8 := by decide +kernel
private theorem c104_188_4 : NatSpan (Cell row104 342136 4) 188 4 := by decide +kernel
private theorem c104_192_5 : NatSpan (Cell row104 342136 4) 192 5 := by decide +kernel
private theorem c104_188_9 : NatSpan (Cell row104 342136 4) 188 9 := @natSpan_join (Cell row104 342136 4) 188 4 5 c104_188_4 c104_192_5
private theorem c104_180_17 : NatSpan (Cell row104 342136 4) 180 17 := @natSpan_join (Cell row104 342136 4) 180 8 9 c104_180_8 c104_188_9
private theorem c104_164_33 : NatSpan (Cell row104 342136 4) 164 33 := @natSpan_join (Cell row104 342136 4) 164 16 17 c104_164_16 c104_180_17
private theorem c104_131_66 : NatSpan (Cell row104 342136 4) 131 66 := @natSpan_join (Cell row104 342136 4) 131 33 33 c104_131_33 c104_164_33
private theorem c104_197_8 : NatSpan (Cell row104 342136 4) 197 8 := by decide +kernel
private theorem c104_205_8 : NatSpan (Cell row104 342136 4) 205 8 := by decide +kernel
private theorem c104_197_16 : NatSpan (Cell row104 342136 4) 197 16 := @natSpan_join (Cell row104 342136 4) 197 8 8 c104_197_8 c104_205_8
private theorem c104_213_8 : NatSpan (Cell row104 342136 4) 213 8 := by decide +kernel
private theorem c104_221_4 : NatSpan (Cell row104 342136 4) 221 4 := by decide +kernel
private theorem c104_225_5 : NatSpan (Cell row104 342136 4) 225 5 := by decide +kernel
private theorem c104_221_9 : NatSpan (Cell row104 342136 4) 221 9 := @natSpan_join (Cell row104 342136 4) 221 4 5 c104_221_4 c104_225_5
private theorem c104_213_17 : NatSpan (Cell row104 342136 4) 213 17 := @natSpan_join (Cell row104 342136 4) 213 8 9 c104_213_8 c104_221_9
private theorem c104_197_33 : NatSpan (Cell row104 342136 4) 197 33 := @natSpan_join (Cell row104 342136 4) 197 16 17 c104_197_16 c104_213_17
private theorem c104_230_8 : NatSpan (Cell row104 342136 4) 230 8 := by decide +kernel
private theorem c104_238_8 : NatSpan (Cell row104 342136 4) 238 8 := by decide +kernel
private theorem c104_230_16 : NatSpan (Cell row104 342136 4) 230 16 := @natSpan_join (Cell row104 342136 4) 230 8 8 c104_230_8 c104_238_8
private theorem c104_246_8 : NatSpan (Cell row104 342136 4) 246 8 := by decide +kernel
private theorem c104_254_4 : NatSpan (Cell row104 342136 4) 254 4 := by decide +kernel
private theorem c104_258_5 : NatSpan (Cell row104 342136 4) 258 5 := by decide +kernel
private theorem c104_254_9 : NatSpan (Cell row104 342136 4) 254 9 := @natSpan_join (Cell row104 342136 4) 254 4 5 c104_254_4 c104_258_5
private theorem c104_246_17 : NatSpan (Cell row104 342136 4) 246 17 := @natSpan_join (Cell row104 342136 4) 246 8 9 c104_246_8 c104_254_9
private theorem c104_230_33 : NatSpan (Cell row104 342136 4) 230 33 := @natSpan_join (Cell row104 342136 4) 230 16 17 c104_230_16 c104_246_17
private theorem c104_197_66 : NatSpan (Cell row104 342136 4) 197 66 := @natSpan_join (Cell row104 342136 4) 197 33 33 c104_197_33 c104_230_33
private theorem c104_131_132 : NatSpan (Cell row104 342136 4) 131 132 := @natSpan_join (Cell row104 342136 4) 131 66 66 c104_131_66 c104_197_66
private theorem c104_0_263 : NatSpan (Cell row104 342136 4) 0 263 := @natSpan_join (Cell row104 342136 4) 0 131 132 c104_0_131 c104_131_132
private theorem c104_263_8 : NatSpan (Cell row104 342136 4) 263 8 := by decide +kernel
private theorem c104_271_8 : NatSpan (Cell row104 342136 4) 271 8 := by decide +kernel
private theorem c104_263_16 : NatSpan (Cell row104 342136 4) 263 16 := @natSpan_join (Cell row104 342136 4) 263 8 8 c104_263_8 c104_271_8
private theorem c104_279_8 : NatSpan (Cell row104 342136 4) 279 8 := by decide +kernel
private theorem c104_287_8 : NatSpan (Cell row104 342136 4) 287 8 := by decide +kernel
private theorem c104_279_16 : NatSpan (Cell row104 342136 4) 279 16 := @natSpan_join (Cell row104 342136 4) 279 8 8 c104_279_8 c104_287_8
private theorem c104_263_32 : NatSpan (Cell row104 342136 4) 263 32 := @natSpan_join (Cell row104 342136 4) 263 16 16 c104_263_16 c104_279_16
private theorem c104_295_8 : NatSpan (Cell row104 342136 4) 295 8 := by decide +kernel
private theorem c104_303_8 : NatSpan (Cell row104 342136 4) 303 8 := by decide +kernel
private theorem c104_295_16 : NatSpan (Cell row104 342136 4) 295 16 := @natSpan_join (Cell row104 342136 4) 295 8 8 c104_295_8 c104_303_8
private theorem c104_311_8 : NatSpan (Cell row104 342136 4) 311 8 := by decide +kernel
private theorem c104_319_4 : NatSpan (Cell row104 342136 4) 319 4 := by decide +kernel
private theorem c104_323_5 : NatSpan (Cell row104 342136 4) 323 5 := by decide +kernel
private theorem c104_319_9 : NatSpan (Cell row104 342136 4) 319 9 := @natSpan_join (Cell row104 342136 4) 319 4 5 c104_319_4 c104_323_5
private theorem c104_311_17 : NatSpan (Cell row104 342136 4) 311 17 := @natSpan_join (Cell row104 342136 4) 311 8 9 c104_311_8 c104_319_9
private theorem c104_295_33 : NatSpan (Cell row104 342136 4) 295 33 := @natSpan_join (Cell row104 342136 4) 295 16 17 c104_295_16 c104_311_17
private theorem c104_263_65 : NatSpan (Cell row104 342136 4) 263 65 := @natSpan_join (Cell row104 342136 4) 263 32 33 c104_263_32 c104_295_33
private theorem c104_328_8 : NatSpan (Cell row104 342136 4) 328 8 := by decide +kernel
private theorem c104_336_8 : NatSpan (Cell row104 342136 4) 336 8 := by decide +kernel
private theorem c104_328_16 : NatSpan (Cell row104 342136 4) 328 16 := @natSpan_join (Cell row104 342136 4) 328 8 8 c104_328_8 c104_336_8
private theorem c104_344_8 : NatSpan (Cell row104 342136 4) 344 8 := by decide +kernel
private theorem c104_352_4 : NatSpan (Cell row104 342136 4) 352 4 := by decide +kernel
private theorem c104_356_5 : NatSpan (Cell row104 342136 4) 356 5 := by decide +kernel
private theorem c104_352_9 : NatSpan (Cell row104 342136 4) 352 9 := @natSpan_join (Cell row104 342136 4) 352 4 5 c104_352_4 c104_356_5
private theorem c104_344_17 : NatSpan (Cell row104 342136 4) 344 17 := @natSpan_join (Cell row104 342136 4) 344 8 9 c104_344_8 c104_352_9
private theorem c104_328_33 : NatSpan (Cell row104 342136 4) 328 33 := @natSpan_join (Cell row104 342136 4) 328 16 17 c104_328_16 c104_344_17
private theorem c104_361_8 : NatSpan (Cell row104 342136 4) 361 8 := by decide +kernel
private theorem c104_369_8 : NatSpan (Cell row104 342136 4) 369 8 := by decide +kernel
private theorem c104_361_16 : NatSpan (Cell row104 342136 4) 361 16 := @natSpan_join (Cell row104 342136 4) 361 8 8 c104_361_8 c104_369_8
private theorem c104_377_8 : NatSpan (Cell row104 342136 4) 377 8 := by decide +kernel
private theorem c104_385_4 : NatSpan (Cell row104 342136 4) 385 4 := by decide +kernel
private theorem c104_389_5 : NatSpan (Cell row104 342136 4) 389 5 := by decide +kernel
private theorem c104_385_9 : NatSpan (Cell row104 342136 4) 385 9 := @natSpan_join (Cell row104 342136 4) 385 4 5 c104_385_4 c104_389_5
private theorem c104_377_17 : NatSpan (Cell row104 342136 4) 377 17 := @natSpan_join (Cell row104 342136 4) 377 8 9 c104_377_8 c104_385_9
private theorem c104_361_33 : NatSpan (Cell row104 342136 4) 361 33 := @natSpan_join (Cell row104 342136 4) 361 16 17 c104_361_16 c104_377_17
private theorem c104_328_66 : NatSpan (Cell row104 342136 4) 328 66 := @natSpan_join (Cell row104 342136 4) 328 33 33 c104_328_33 c104_361_33
private theorem c104_263_131 : NatSpan (Cell row104 342136 4) 263 131 := @natSpan_join (Cell row104 342136 4) 263 65 66 c104_263_65 c104_328_66
private theorem c104_394_8 : NatSpan (Cell row104 342136 4) 394 8 := by decide +kernel
private theorem c104_402_8 : NatSpan (Cell row104 342136 4) 402 8 := by decide +kernel
private theorem c104_394_16 : NatSpan (Cell row104 342136 4) 394 16 := @natSpan_join (Cell row104 342136 4) 394 8 8 c104_394_8 c104_402_8
private theorem c104_410_8 : NatSpan (Cell row104 342136 4) 410 8 := by decide +kernel
private theorem c104_418_4 : NatSpan (Cell row104 342136 4) 418 4 := by decide +kernel
private theorem c104_422_5 : NatSpan (Cell row104 342136 4) 422 5 := by decide +kernel
private theorem c104_418_9 : NatSpan (Cell row104 342136 4) 418 9 := @natSpan_join (Cell row104 342136 4) 418 4 5 c104_418_4 c104_422_5
private theorem c104_410_17 : NatSpan (Cell row104 342136 4) 410 17 := @natSpan_join (Cell row104 342136 4) 410 8 9 c104_410_8 c104_418_9
private theorem c104_394_33 : NatSpan (Cell row104 342136 4) 394 33 := @natSpan_join (Cell row104 342136 4) 394 16 17 c104_394_16 c104_410_17
private theorem c104_427_8 : NatSpan (Cell row104 342136 4) 427 8 := by decide +kernel
private theorem c104_435_8 : NatSpan (Cell row104 342136 4) 435 8 := by decide +kernel
private theorem c104_427_16 : NatSpan (Cell row104 342136 4) 427 16 := @natSpan_join (Cell row104 342136 4) 427 8 8 c104_427_8 c104_435_8
private theorem c104_443_8 : NatSpan (Cell row104 342136 4) 443 8 := by decide +kernel
private theorem c104_451_4 : NatSpan (Cell row104 342136 4) 451 4 := by decide +kernel
private theorem c104_455_5 : NatSpan (Cell row104 342136 4) 455 5 := by decide +kernel
private theorem c104_451_9 : NatSpan (Cell row104 342136 4) 451 9 := @natSpan_join (Cell row104 342136 4) 451 4 5 c104_451_4 c104_455_5
private theorem c104_443_17 : NatSpan (Cell row104 342136 4) 443 17 := @natSpan_join (Cell row104 342136 4) 443 8 9 c104_443_8 c104_451_9
private theorem c104_427_33 : NatSpan (Cell row104 342136 4) 427 33 := @natSpan_join (Cell row104 342136 4) 427 16 17 c104_427_16 c104_443_17
private theorem c104_394_66 : NatSpan (Cell row104 342136 4) 394 66 := @natSpan_join (Cell row104 342136 4) 394 33 33 c104_394_33 c104_427_33
private theorem c104_460_8 : NatSpan (Cell row104 342136 4) 460 8 := by decide +kernel
private theorem c104_468_8 : NatSpan (Cell row104 342136 4) 468 8 := by decide +kernel
private theorem c104_460_16 : NatSpan (Cell row104 342136 4) 460 16 := @natSpan_join (Cell row104 342136 4) 460 8 8 c104_460_8 c104_468_8
private theorem c104_476_8 : NatSpan (Cell row104 342136 4) 476 8 := by decide +kernel
private theorem c104_484_4 : NatSpan (Cell row104 342136 4) 484 4 := by decide +kernel
private theorem c104_488_5 : NatSpan (Cell row104 342136 4) 488 5 := by decide +kernel
private theorem c104_484_9 : NatSpan (Cell row104 342136 4) 484 9 := @natSpan_join (Cell row104 342136 4) 484 4 5 c104_484_4 c104_488_5
private theorem c104_476_17 : NatSpan (Cell row104 342136 4) 476 17 := @natSpan_join (Cell row104 342136 4) 476 8 9 c104_476_8 c104_484_9
private theorem c104_460_33 : NatSpan (Cell row104 342136 4) 460 33 := @natSpan_join (Cell row104 342136 4) 460 16 17 c104_460_16 c104_476_17
private theorem c104_493_8 : NatSpan (Cell row104 342136 4) 493 8 := by decide +kernel
private theorem c104_501_8 : NatSpan (Cell row104 342136 4) 501 8 := by decide +kernel
private theorem c104_493_16 : NatSpan (Cell row104 342136 4) 493 16 := @natSpan_join (Cell row104 342136 4) 493 8 8 c104_493_8 c104_501_8
private theorem c104_509_8 : NatSpan (Cell row104 342136 4) 509 8 := by decide +kernel
private theorem c104_517_4 : NatSpan (Cell row104 342136 4) 517 4 := by decide +kernel
private theorem c104_521_5 : NatSpan (Cell row104 342136 4) 521 5 := by decide +kernel
private theorem c104_517_9 : NatSpan (Cell row104 342136 4) 517 9 := @natSpan_join (Cell row104 342136 4) 517 4 5 c104_517_4 c104_521_5
private theorem c104_509_17 : NatSpan (Cell row104 342136 4) 509 17 := @natSpan_join (Cell row104 342136 4) 509 8 9 c104_509_8 c104_517_9
private theorem c104_493_33 : NatSpan (Cell row104 342136 4) 493 33 := @natSpan_join (Cell row104 342136 4) 493 16 17 c104_493_16 c104_509_17
private theorem c104_460_66 : NatSpan (Cell row104 342136 4) 460 66 := @natSpan_join (Cell row104 342136 4) 460 33 33 c104_460_33 c104_493_33
private theorem c104_394_132 : NatSpan (Cell row104 342136 4) 394 132 := @natSpan_join (Cell row104 342136 4) 394 66 66 c104_394_66 c104_460_66
private theorem c104_263_263 : NatSpan (Cell row104 342136 4) 263 263 := @natSpan_join (Cell row104 342136 4) 263 131 132 c104_263_131 c104_394_132
private theorem c104_0_526 : NatSpan (Cell row104 342136 4) 0 526 := @natSpan_join (Cell row104 342136 4) 0 263 263 c104_0_263 c104_263_263
theorem romRow104 : ∀ j : Fin 526, Cell row104 342136 4 j.val := natSpan_zero c104_0_526
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace L6
def caps : List Nat := [53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52]
theorem header (b : Bool) : LayerHeader b 6 21 653 4064421039921872526461796897406893 187329165729999104744624219001483698370 := by cases b <;> decide +kernel

def d0 : Desc := ⟨104,342136,4,row104⟩
theorem d0_header (s : Bool) : Header s d0 ∧ Linked s 6 0 53 d0 := by cases s <;> decide +kernel
theorem d0_safe : SafeDesc d0 := by decide +kernel
theorem d0_cells (b : Bool) : Cells b d0 := by
  cases b
  · exact romRow104
  · exact signCells_of_verify d0 d0_safe romRow104
theorem d0_spec : d0.t.Spec (caps.drop 1) := row104_spec

def d1 : Desc := ⟨103,334152,4,row103⟩
theorem d1_header (s : Bool) : Header s d1 ∧ Linked s 6 1 53 d1 := by cases s <;> decide +kernel
theorem d1_safe : SafeDesc d1 := by decide +kernel
theorem d1_cells (b : Bool) : Cells b d1 := by
  cases b
  · exact romRow103
  · exact signCells_of_verify d1 d1_safe romRow103
theorem d1_spec : d1.t.Spec (caps.drop 2) := row103_spec

def d2 : Desc := ⟨102,326584,4,row102⟩
theorem d2_header (s : Bool) : Header s d2 ∧ Linked s 6 2 53 d2 := by cases s <;> decide +kernel
theorem d2_safe : SafeDesc d2 := by decide +kernel
theorem d2_cells (b : Bool) : Cells b d2 := by
  cases b
  · exact romRow102
  · exact signCells_of_verify d2 d2_safe romRow102
theorem d2_spec : d2.t.Spec (caps.drop 3) := row102_spec

def d3 : Desc := ⟨101,319448,4,row101⟩
theorem d3_header (s : Bool) : Header s d3 ∧ Linked s 6 3 53 d3 := by cases s <;> decide +kernel
theorem d3_safe : SafeDesc d3 := by decide +kernel
theorem d3_cells (b : Bool) : Cells b d3 := by
  cases b
  · exact romRow101
  · exact signCells_of_verify d3 d3_safe romRow101
theorem d3_spec : d3.t.Spec (caps.drop 4) := row101_spec

def d4 : Desc := ⟨100,314408,3,row100⟩
theorem d4_header (s : Bool) : Header s d4 ∧ Linked s 6 4 53 d4 := by cases s <;> decide +kernel
theorem d4_safe : SafeDesc d4 := by decide +kernel
theorem d4_cells (b : Bool) : Cells b d4 := by
  cases b
  · exact romRow100
  · exact signCells_of_verify d4 d4_safe romRow100
theorem d4_spec : d4.t.Spec (caps.drop 5) := row100_spec

def d5 : Desc := ⟨99,309692,3,row099⟩
theorem d5_header (s : Bool) : Header s d5 ∧ Linked s 6 5 53 d5 := by cases s <;> decide +kernel
theorem d5_safe : SafeDesc d5 := by decide +kernel
theorem d5_cells (b : Bool) : Cells b d5 := by
  cases b
  · exact romRow099
  · exact signCells_of_verify d5 d5_safe romRow099
theorem d5_spec : d5.t.Spec (caps.drop 6) := row099_spec

def d6 : Desc := ⟨98,305288,3,row098⟩
theorem d6_header (s : Bool) : Header s d6 ∧ Linked s 6 6 53 d6 := by cases s <;> decide +kernel
theorem d6_safe : SafeDesc d6 := by decide +kernel
theorem d6_cells (b : Bool) : Cells b d6 := by
  cases b
  · exact romRow098
  · exact signCells_of_verify d6 d6_safe romRow098
theorem d6_spec : d6.t.Spec (caps.drop 7) := row098_spec

def d7 : Desc := ⟨97,301208,3,row097⟩
theorem d7_header (s : Bool) : Header s d7 ∧ Linked s 6 7 53 d7 := by cases s <;> decide +kernel
theorem d7_safe : SafeDesc d7 := by decide +kernel
theorem d7_cells (b : Bool) : Cells b d7 := by
  cases b
  · exact romRow097
  · exact signCells_of_verify d7 d7_safe romRow097
theorem d7_spec : d7.t.Spec (caps.drop 8) := row097_spec

def d8 : Desc := ⟨96,297440,3,row096⟩
theorem d8_header (s : Bool) : Header s d8 ∧ Linked s 6 8 53 d8 := by cases s <;> decide +kernel
theorem d8_safe : SafeDesc d8 := by decide +kernel
theorem d8_cells (b : Bool) : Cells b d8 := by
  cases b
  · exact romRow096
  · exact signCells_of_verify d8 d8_safe romRow096
theorem d8_spec : d8.t.Spec (caps.drop 9) := row096_spec

def d9 : Desc := ⟨95,295144,2,row095⟩
theorem d9_header (s : Bool) : Header s d9 ∧ Linked s 6 9 53 d9 := by cases s <;> decide +kernel
theorem d9_safe : SafeDesc d9 := by decide +kernel
theorem d9_cells (b : Bool) : Cells b d9 := by
  cases b
  · exact romRow095
  · exact signCells_of_verify d9 d9_safe romRow095
theorem d9_spec : d9.t.Spec (caps.drop 10) := row095_spec

def d10 : Desc := ⟨31,65256,2,row031⟩
theorem d10_header (s : Bool) : Header s d10 ∧ Linked s 6 10 53 d10 := by cases s <;> decide +kernel
theorem d10_safe : SafeDesc d10 := by decide +kernel
theorem d10_cells (b : Bool) : Cells b d10 := by
  cases b
  · exact romRow031
  · exact signCells_of_verify d10 d10_safe romRow031
theorem d10_spec : d10.t.Spec (caps.drop 11) := row031_spec

def d11 : Desc := ⟨30,63376,2,row030⟩
theorem d11_header (s : Bool) : Header s d11 ∧ Linked s 6 11 52 d11 := by cases s <;> decide +kernel
theorem d11_safe : SafeDesc d11 := by decide +kernel
theorem d11_cells (b : Bool) : Cells b d11 := by
  cases b
  · exact romRow030
  · exact signCells_of_verify d11 d11_safe romRow030
theorem d11_spec : d11.t.Spec (caps.drop 12) := row030_spec

def d12 : Desc := ⟨29,61704,2,row029⟩
theorem d12_header (s : Bool) : Header s d12 ∧ Linked s 6 12 52 d12 := by cases s <;> decide +kernel
theorem d12_safe : SafeDesc d12 := by decide +kernel
theorem d12_cells (b : Bool) : Cells b d12 := by
  cases b
  · exact romRow029
  · exact signCells_of_verify d12 d12_safe romRow029
theorem d12_spec : d12.t.Spec (caps.drop 13) := row029_spec

def d13 : Desc := ⟨28,60240,2,row028⟩
theorem d13_header (s : Bool) : Header s d13 ∧ Linked s 6 13 52 d13 := by cases s <;> decide +kernel
theorem d13_safe : SafeDesc d13 := by decide +kernel
theorem d13_cells (b : Bool) : Cells b d13 := by
  cases b
  · exact romRow028
  · exact signCells_of_verify d13 d13_safe romRow028
theorem d13_spec : d13.t.Spec (caps.drop 14) := row028_spec

def d14 : Desc := ⟨27,58984,2,row027⟩
theorem d14_header (s : Bool) : Header s d14 ∧ Linked s 6 14 52 d14 := by cases s <;> decide +kernel
theorem d14_safe : SafeDesc d14 := by decide +kernel
theorem d14_cells (b : Bool) : Cells b d14 := by
  cases b
  · exact romRow027
  · exact signCells_of_verify d14 d14_safe romRow027
theorem d14_spec : d14.t.Spec (caps.drop 15) := row027_spec

def d15 : Desc := ⟨26,58460,1,row026⟩
theorem d15_header (s : Bool) : Header s d15 ∧ Linked s 6 15 52 d15 := by cases s <;> decide +kernel
theorem d15_safe : SafeDesc d15 := by decide +kernel
theorem d15_cells (b : Bool) : Cells b d15 := by
  cases b
  · exact romRow026
  · exact signCells_of_verify d15 d15_safe romRow026
theorem d15_spec : d15.t.Spec (caps.drop 16) := row026_spec

def d16 : Desc := ⟨25,58040,1,row025⟩
theorem d16_header (s : Bool) : Header s d16 ∧ Linked s 6 16 52 d16 := by cases s <;> decide +kernel
theorem d16_safe : SafeDesc d16 := by decide +kernel
theorem d16_cells (b : Bool) : Cells b d16 := by
  cases b
  · exact romRow025
  · exact signCells_of_verify d16 d16_safe romRow025
theorem d16_spec : d16.t.Spec (caps.drop 17) := row025_spec

def d17 : Desc := ⟨24,57724,1,row024⟩
theorem d17_header (s : Bool) : Header s d17 ∧ Linked s 6 17 52 d17 := by cases s <;> decide +kernel
theorem d17_safe : SafeDesc d17 := by decide +kernel
theorem d17_cells (b : Bool) : Cells b d17 := by
  cases b
  · exact romRow024
  · exact signCells_of_verify d17 d17_safe romRow024
theorem d17_spec : d17.t.Spec (caps.drop 18) := row024_spec

def d18 : Desc := ⟨23,57512,1,row023⟩
theorem d18_header (s : Bool) : Header s d18 ∧ Linked s 6 18 52 d18 := by cases s <;> decide +kernel
theorem d18_safe : SafeDesc d18 := by decide +kernel
theorem d18_cells (b : Bool) : Cells b d18 := by
  cases b
  · exact romRow023
  · exact signCells_of_verify d18 d18_safe romRow023
theorem d18_spec : d18.t.Spec (caps.drop 19) := row023_spec

def d19 : Desc := ⟨22,57404,1,row022⟩
theorem d19_header (s : Bool) : Header s d19 ∧ Linked s 6 19 52 d19 := by cases s <;> decide +kernel
theorem d19_safe : SafeDesc d19 := by decide +kernel
theorem d19_cells (b : Bool) : Cells b d19 := by
  cases b
  · exact romRow022
  · exact signCells_of_verify d19 d19_safe romRow022
theorem d19_spec : d19.t.Spec (caps.drop 20) := row022_spec

def d20 : Desc := ⟨0,0,1,row000⟩
theorem d20_header (s : Bool) : Header s d20 ∧ Linked s 6 20 52 d20 := by cases s <;> decide +kernel
theorem d20_safe : SafeDesc d20 := by decide +kernel
theorem d20_cells (b : Bool) : Cells b d20 := by
  cases b
  · exact romRow000
  · exact signCells_of_verify d20 d20_safe romRow000
theorem d20_spec : d20.t.Spec (caps.drop 21) := row000_spec
end L6
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end
