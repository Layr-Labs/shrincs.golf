import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R039
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows00
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows07
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows08
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows09
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows10
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows11
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows12

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c39_0_7 : NatSpan (Cell row039 98628 4) 0 7 := by decide +kernel
private theorem c39_7_7 : NatSpan (Cell row039 98628 4) 7 7 := by decide +kernel
private theorem c39_0_14 : NatSpan (Cell row039 98628 4) 0 14 := @natSpan_join (Cell row039 98628 4) 0 7 7 c39_0_7 c39_7_7
private theorem c39_14_7 : NatSpan (Cell row039 98628 4) 14 7 := by decide +kernel
private theorem c39_21_8 : NatSpan (Cell row039 98628 4) 21 8 := by decide +kernel
private theorem c39_14_15 : NatSpan (Cell row039 98628 4) 14 15 := @natSpan_join (Cell row039 98628 4) 14 7 8 c39_14_7 c39_21_8
private theorem c39_0_29 : NatSpan (Cell row039 98628 4) 0 29 := @natSpan_join (Cell row039 98628 4) 0 14 15 c39_0_14 c39_14_15
private theorem c39_29_7 : NatSpan (Cell row039 98628 4) 29 7 := by decide +kernel
private theorem c39_36_7 : NatSpan (Cell row039 98628 4) 36 7 := by decide +kernel
private theorem c39_29_14 : NatSpan (Cell row039 98628 4) 29 14 := @natSpan_join (Cell row039 98628 4) 29 7 7 c39_29_7 c39_36_7
private theorem c39_43_7 : NatSpan (Cell row039 98628 4) 43 7 := by decide +kernel
private theorem c39_50_8 : NatSpan (Cell row039 98628 4) 50 8 := by decide +kernel
private theorem c39_43_15 : NatSpan (Cell row039 98628 4) 43 15 := @natSpan_join (Cell row039 98628 4) 43 7 8 c39_43_7 c39_50_8
private theorem c39_29_29 : NatSpan (Cell row039 98628 4) 29 29 := @natSpan_join (Cell row039 98628 4) 29 14 15 c39_29_14 c39_43_15
private theorem c39_0_58 : NatSpan (Cell row039 98628 4) 0 58 := @natSpan_join (Cell row039 98628 4) 0 29 29 c39_0_29 c39_29_29
private theorem c39_58_7 : NatSpan (Cell row039 98628 4) 58 7 := by decide +kernel
private theorem c39_65_7 : NatSpan (Cell row039 98628 4) 65 7 := by decide +kernel
private theorem c39_58_14 : NatSpan (Cell row039 98628 4) 58 14 := @natSpan_join (Cell row039 98628 4) 58 7 7 c39_58_7 c39_65_7
private theorem c39_72_7 : NatSpan (Cell row039 98628 4) 72 7 := by decide +kernel
private theorem c39_79_8 : NatSpan (Cell row039 98628 4) 79 8 := by decide +kernel
private theorem c39_72_15 : NatSpan (Cell row039 98628 4) 72 15 := @natSpan_join (Cell row039 98628 4) 72 7 8 c39_72_7 c39_79_8
private theorem c39_58_29 : NatSpan (Cell row039 98628 4) 58 29 := @natSpan_join (Cell row039 98628 4) 58 14 15 c39_58_14 c39_72_15
private theorem c39_87_7 : NatSpan (Cell row039 98628 4) 87 7 := by decide +kernel
private theorem c39_94_8 : NatSpan (Cell row039 98628 4) 94 8 := by decide +kernel
private theorem c39_87_15 : NatSpan (Cell row039 98628 4) 87 15 := @natSpan_join (Cell row039 98628 4) 87 7 8 c39_87_7 c39_94_8
private theorem c39_102_7 : NatSpan (Cell row039 98628 4) 102 7 := by decide +kernel
private theorem c39_109_8 : NatSpan (Cell row039 98628 4) 109 8 := by decide +kernel
private theorem c39_102_15 : NatSpan (Cell row039 98628 4) 102 15 := @natSpan_join (Cell row039 98628 4) 102 7 8 c39_102_7 c39_109_8
private theorem c39_87_30 : NatSpan (Cell row039 98628 4) 87 30 := @natSpan_join (Cell row039 98628 4) 87 15 15 c39_87_15 c39_102_15
private theorem c39_58_59 : NatSpan (Cell row039 98628 4) 58 59 := @natSpan_join (Cell row039 98628 4) 58 29 30 c39_58_29 c39_87_30
private theorem c39_0_117 : NatSpan (Cell row039 98628 4) 0 117 := @natSpan_join (Cell row039 98628 4) 0 58 59 c39_0_58 c39_58_59
private theorem c39_117_7 : NatSpan (Cell row039 98628 4) 117 7 := by decide +kernel
private theorem c39_124_7 : NatSpan (Cell row039 98628 4) 124 7 := by decide +kernel
private theorem c39_117_14 : NatSpan (Cell row039 98628 4) 117 14 := @natSpan_join (Cell row039 98628 4) 117 7 7 c39_117_7 c39_124_7
private theorem c39_131_7 : NatSpan (Cell row039 98628 4) 131 7 := by decide +kernel
private theorem c39_138_8 : NatSpan (Cell row039 98628 4) 138 8 := by decide +kernel
private theorem c39_131_15 : NatSpan (Cell row039 98628 4) 131 15 := @natSpan_join (Cell row039 98628 4) 131 7 8 c39_131_7 c39_138_8
private theorem c39_117_29 : NatSpan (Cell row039 98628 4) 117 29 := @natSpan_join (Cell row039 98628 4) 117 14 15 c39_117_14 c39_131_15
private theorem c39_146_7 : NatSpan (Cell row039 98628 4) 146 7 := by decide +kernel
private theorem c39_153_7 : NatSpan (Cell row039 98628 4) 153 7 := by decide +kernel
private theorem c39_146_14 : NatSpan (Cell row039 98628 4) 146 14 := @natSpan_join (Cell row039 98628 4) 146 7 7 c39_146_7 c39_153_7
private theorem c39_160_7 : NatSpan (Cell row039 98628 4) 160 7 := by decide +kernel
private theorem c39_167_8 : NatSpan (Cell row039 98628 4) 167 8 := by decide +kernel
private theorem c39_160_15 : NatSpan (Cell row039 98628 4) 160 15 := @natSpan_join (Cell row039 98628 4) 160 7 8 c39_160_7 c39_167_8
private theorem c39_146_29 : NatSpan (Cell row039 98628 4) 146 29 := @natSpan_join (Cell row039 98628 4) 146 14 15 c39_146_14 c39_160_15
private theorem c39_117_58 : NatSpan (Cell row039 98628 4) 117 58 := @natSpan_join (Cell row039 98628 4) 117 29 29 c39_117_29 c39_146_29
private theorem c39_175_7 : NatSpan (Cell row039 98628 4) 175 7 := by decide +kernel
private theorem c39_182_7 : NatSpan (Cell row039 98628 4) 182 7 := by decide +kernel
private theorem c39_175_14 : NatSpan (Cell row039 98628 4) 175 14 := @natSpan_join (Cell row039 98628 4) 175 7 7 c39_175_7 c39_182_7
private theorem c39_189_7 : NatSpan (Cell row039 98628 4) 189 7 := by decide +kernel
private theorem c39_196_8 : NatSpan (Cell row039 98628 4) 196 8 := by decide +kernel
private theorem c39_189_15 : NatSpan (Cell row039 98628 4) 189 15 := @natSpan_join (Cell row039 98628 4) 189 7 8 c39_189_7 c39_196_8
private theorem c39_175_29 : NatSpan (Cell row039 98628 4) 175 29 := @natSpan_join (Cell row039 98628 4) 175 14 15 c39_175_14 c39_189_15
private theorem c39_204_7 : NatSpan (Cell row039 98628 4) 204 7 := by decide +kernel
private theorem c39_211_8 : NatSpan (Cell row039 98628 4) 211 8 := by decide +kernel
private theorem c39_204_15 : NatSpan (Cell row039 98628 4) 204 15 := @natSpan_join (Cell row039 98628 4) 204 7 8 c39_204_7 c39_211_8
private theorem c39_219_7 : NatSpan (Cell row039 98628 4) 219 7 := by decide +kernel
private theorem c39_226_8 : NatSpan (Cell row039 98628 4) 226 8 := by decide +kernel
private theorem c39_219_15 : NatSpan (Cell row039 98628 4) 219 15 := @natSpan_join (Cell row039 98628 4) 219 7 8 c39_219_7 c39_226_8
private theorem c39_204_30 : NatSpan (Cell row039 98628 4) 204 30 := @natSpan_join (Cell row039 98628 4) 204 15 15 c39_204_15 c39_219_15
private theorem c39_175_59 : NatSpan (Cell row039 98628 4) 175 59 := @natSpan_join (Cell row039 98628 4) 175 29 30 c39_175_29 c39_204_30
private theorem c39_117_117 : NatSpan (Cell row039 98628 4) 117 117 := @natSpan_join (Cell row039 98628 4) 117 58 59 c39_117_58 c39_175_59
private theorem c39_0_234 : NatSpan (Cell row039 98628 4) 0 234 := @natSpan_join (Cell row039 98628 4) 0 117 117 c39_0_117 c39_117_117
private theorem c39_234_7 : NatSpan (Cell row039 98628 4) 234 7 := by decide +kernel
private theorem c39_241_7 : NatSpan (Cell row039 98628 4) 241 7 := by decide +kernel
private theorem c39_234_14 : NatSpan (Cell row039 98628 4) 234 14 := @natSpan_join (Cell row039 98628 4) 234 7 7 c39_234_7 c39_241_7
private theorem c39_248_7 : NatSpan (Cell row039 98628 4) 248 7 := by decide +kernel
private theorem c39_255_8 : NatSpan (Cell row039 98628 4) 255 8 := by decide +kernel
private theorem c39_248_15 : NatSpan (Cell row039 98628 4) 248 15 := @natSpan_join (Cell row039 98628 4) 248 7 8 c39_248_7 c39_255_8
private theorem c39_234_29 : NatSpan (Cell row039 98628 4) 234 29 := @natSpan_join (Cell row039 98628 4) 234 14 15 c39_234_14 c39_248_15
private theorem c39_263_7 : NatSpan (Cell row039 98628 4) 263 7 := by decide +kernel
private theorem c39_270_7 : NatSpan (Cell row039 98628 4) 270 7 := by decide +kernel
private theorem c39_263_14 : NatSpan (Cell row039 98628 4) 263 14 := @natSpan_join (Cell row039 98628 4) 263 7 7 c39_263_7 c39_270_7
private theorem c39_277_7 : NatSpan (Cell row039 98628 4) 277 7 := by decide +kernel
private theorem c39_284_8 : NatSpan (Cell row039 98628 4) 284 8 := by decide +kernel
private theorem c39_277_15 : NatSpan (Cell row039 98628 4) 277 15 := @natSpan_join (Cell row039 98628 4) 277 7 8 c39_277_7 c39_284_8
private theorem c39_263_29 : NatSpan (Cell row039 98628 4) 263 29 := @natSpan_join (Cell row039 98628 4) 263 14 15 c39_263_14 c39_277_15
private theorem c39_234_58 : NatSpan (Cell row039 98628 4) 234 58 := @natSpan_join (Cell row039 98628 4) 234 29 29 c39_234_29 c39_263_29
private theorem c39_292_7 : NatSpan (Cell row039 98628 4) 292 7 := by decide +kernel
private theorem c39_299_7 : NatSpan (Cell row039 98628 4) 299 7 := by decide +kernel
private theorem c39_292_14 : NatSpan (Cell row039 98628 4) 292 14 := @natSpan_join (Cell row039 98628 4) 292 7 7 c39_292_7 c39_299_7
private theorem c39_306_7 : NatSpan (Cell row039 98628 4) 306 7 := by decide +kernel
private theorem c39_313_8 : NatSpan (Cell row039 98628 4) 313 8 := by decide +kernel
private theorem c39_306_15 : NatSpan (Cell row039 98628 4) 306 15 := @natSpan_join (Cell row039 98628 4) 306 7 8 c39_306_7 c39_313_8
private theorem c39_292_29 : NatSpan (Cell row039 98628 4) 292 29 := @natSpan_join (Cell row039 98628 4) 292 14 15 c39_292_14 c39_306_15
private theorem c39_321_7 : NatSpan (Cell row039 98628 4) 321 7 := by decide +kernel
private theorem c39_328_8 : NatSpan (Cell row039 98628 4) 328 8 := by decide +kernel
private theorem c39_321_15 : NatSpan (Cell row039 98628 4) 321 15 := @natSpan_join (Cell row039 98628 4) 321 7 8 c39_321_7 c39_328_8
private theorem c39_336_7 : NatSpan (Cell row039 98628 4) 336 7 := by decide +kernel
private theorem c39_343_8 : NatSpan (Cell row039 98628 4) 343 8 := by decide +kernel
private theorem c39_336_15 : NatSpan (Cell row039 98628 4) 336 15 := @natSpan_join (Cell row039 98628 4) 336 7 8 c39_336_7 c39_343_8
private theorem c39_321_30 : NatSpan (Cell row039 98628 4) 321 30 := @natSpan_join (Cell row039 98628 4) 321 15 15 c39_321_15 c39_336_15
private theorem c39_292_59 : NatSpan (Cell row039 98628 4) 292 59 := @natSpan_join (Cell row039 98628 4) 292 29 30 c39_292_29 c39_321_30
private theorem c39_234_117 : NatSpan (Cell row039 98628 4) 234 117 := @natSpan_join (Cell row039 98628 4) 234 58 59 c39_234_58 c39_292_59
private theorem c39_351_7 : NatSpan (Cell row039 98628 4) 351 7 := by decide +kernel
private theorem c39_358_7 : NatSpan (Cell row039 98628 4) 358 7 := by decide +kernel
private theorem c39_351_14 : NatSpan (Cell row039 98628 4) 351 14 := @natSpan_join (Cell row039 98628 4) 351 7 7 c39_351_7 c39_358_7
private theorem c39_365_7 : NatSpan (Cell row039 98628 4) 365 7 := by decide +kernel
private theorem c39_372_8 : NatSpan (Cell row039 98628 4) 372 8 := by decide +kernel
private theorem c39_365_15 : NatSpan (Cell row039 98628 4) 365 15 := @natSpan_join (Cell row039 98628 4) 365 7 8 c39_365_7 c39_372_8
private theorem c39_351_29 : NatSpan (Cell row039 98628 4) 351 29 := @natSpan_join (Cell row039 98628 4) 351 14 15 c39_351_14 c39_365_15
private theorem c39_380_7 : NatSpan (Cell row039 98628 4) 380 7 := by decide +kernel
private theorem c39_387_8 : NatSpan (Cell row039 98628 4) 387 8 := by decide +kernel
private theorem c39_380_15 : NatSpan (Cell row039 98628 4) 380 15 := @natSpan_join (Cell row039 98628 4) 380 7 8 c39_380_7 c39_387_8
private theorem c39_395_7 : NatSpan (Cell row039 98628 4) 395 7 := by decide +kernel
private theorem c39_402_8 : NatSpan (Cell row039 98628 4) 402 8 := by decide +kernel
private theorem c39_395_15 : NatSpan (Cell row039 98628 4) 395 15 := @natSpan_join (Cell row039 98628 4) 395 7 8 c39_395_7 c39_402_8
private theorem c39_380_30 : NatSpan (Cell row039 98628 4) 380 30 := @natSpan_join (Cell row039 98628 4) 380 15 15 c39_380_15 c39_395_15
private theorem c39_351_59 : NatSpan (Cell row039 98628 4) 351 59 := @natSpan_join (Cell row039 98628 4) 351 29 30 c39_351_29 c39_380_30
private theorem c39_410_7 : NatSpan (Cell row039 98628 4) 410 7 := by decide +kernel
private theorem c39_417_7 : NatSpan (Cell row039 98628 4) 417 7 := by decide +kernel
private theorem c39_410_14 : NatSpan (Cell row039 98628 4) 410 14 := @natSpan_join (Cell row039 98628 4) 410 7 7 c39_410_7 c39_417_7
private theorem c39_424_7 : NatSpan (Cell row039 98628 4) 424 7 := by decide +kernel
private theorem c39_431_8 : NatSpan (Cell row039 98628 4) 431 8 := by decide +kernel
private theorem c39_424_15 : NatSpan (Cell row039 98628 4) 424 15 := @natSpan_join (Cell row039 98628 4) 424 7 8 c39_424_7 c39_431_8
private theorem c39_410_29 : NatSpan (Cell row039 98628 4) 410 29 := @natSpan_join (Cell row039 98628 4) 410 14 15 c39_410_14 c39_424_15
private theorem c39_439_7 : NatSpan (Cell row039 98628 4) 439 7 := by decide +kernel
private theorem c39_446_8 : NatSpan (Cell row039 98628 4) 446 8 := by decide +kernel
private theorem c39_439_15 : NatSpan (Cell row039 98628 4) 439 15 := @natSpan_join (Cell row039 98628 4) 439 7 8 c39_439_7 c39_446_8
private theorem c39_454_7 : NatSpan (Cell row039 98628 4) 454 7 := by decide +kernel
private theorem c39_461_8 : NatSpan (Cell row039 98628 4) 461 8 := by decide +kernel
private theorem c39_454_15 : NatSpan (Cell row039 98628 4) 454 15 := @natSpan_join (Cell row039 98628 4) 454 7 8 c39_454_7 c39_461_8
private theorem c39_439_30 : NatSpan (Cell row039 98628 4) 439 30 := @natSpan_join (Cell row039 98628 4) 439 15 15 c39_439_15 c39_454_15
private theorem c39_410_59 : NatSpan (Cell row039 98628 4) 410 59 := @natSpan_join (Cell row039 98628 4) 410 29 30 c39_410_29 c39_439_30
private theorem c39_351_118 : NatSpan (Cell row039 98628 4) 351 118 := @natSpan_join (Cell row039 98628 4) 351 59 59 c39_351_59 c39_410_59
private theorem c39_234_235 : NatSpan (Cell row039 98628 4) 234 235 := @natSpan_join (Cell row039 98628 4) 234 117 118 c39_234_117 c39_351_118
private theorem c39_0_469 : NatSpan (Cell row039 98628 4) 0 469 := @natSpan_join (Cell row039 98628 4) 0 234 235 c39_0_234 c39_234_235
theorem romRow039 : ∀ j : Fin 469, Cell row039 98628 4 j.val := natSpan_zero c39_0_469
private theorem c40_0_7 : NatSpan (Cell row040 106132 4) 0 7 := by decide +kernel
private theorem c40_7_8 : NatSpan (Cell row040 106132 4) 7 8 := by decide +kernel
private theorem c40_0_15 : NatSpan (Cell row040 106132 4) 0 15 := @natSpan_join (Cell row040 106132 4) 0 7 8 c40_0_7 c40_7_8
private theorem c40_15_7 : NatSpan (Cell row040 106132 4) 15 7 := by decide +kernel
private theorem c40_22_8 : NatSpan (Cell row040 106132 4) 22 8 := by decide +kernel
private theorem c40_15_15 : NatSpan (Cell row040 106132 4) 15 15 := @natSpan_join (Cell row040 106132 4) 15 7 8 c40_15_7 c40_22_8
private theorem c40_0_30 : NatSpan (Cell row040 106132 4) 0 30 := @natSpan_join (Cell row040 106132 4) 0 15 15 c40_0_15 c40_15_15
private theorem c40_30_7 : NatSpan (Cell row040 106132 4) 30 7 := by decide +kernel
private theorem c40_37_8 : NatSpan (Cell row040 106132 4) 37 8 := by decide +kernel
private theorem c40_30_15 : NatSpan (Cell row040 106132 4) 30 15 := @natSpan_join (Cell row040 106132 4) 30 7 8 c40_30_7 c40_37_8
private theorem c40_45_8 : NatSpan (Cell row040 106132 4) 45 8 := by decide +kernel
private theorem c40_53_8 : NatSpan (Cell row040 106132 4) 53 8 := by decide +kernel
private theorem c40_45_16 : NatSpan (Cell row040 106132 4) 45 16 := @natSpan_join (Cell row040 106132 4) 45 8 8 c40_45_8 c40_53_8
private theorem c40_30_31 : NatSpan (Cell row040 106132 4) 30 31 := @natSpan_join (Cell row040 106132 4) 30 15 16 c40_30_15 c40_45_16
private theorem c40_0_61 : NatSpan (Cell row040 106132 4) 0 61 := @natSpan_join (Cell row040 106132 4) 0 30 31 c40_0_30 c40_30_31
private theorem c40_61_7 : NatSpan (Cell row040 106132 4) 61 7 := by decide +kernel
private theorem c40_68_8 : NatSpan (Cell row040 106132 4) 68 8 := by decide +kernel
private theorem c40_61_15 : NatSpan (Cell row040 106132 4) 61 15 := @natSpan_join (Cell row040 106132 4) 61 7 8 c40_61_7 c40_68_8
private theorem c40_76_8 : NatSpan (Cell row040 106132 4) 76 8 := by decide +kernel
private theorem c40_84_8 : NatSpan (Cell row040 106132 4) 84 8 := by decide +kernel
private theorem c40_76_16 : NatSpan (Cell row040 106132 4) 76 16 := @natSpan_join (Cell row040 106132 4) 76 8 8 c40_76_8 c40_84_8
private theorem c40_61_31 : NatSpan (Cell row040 106132 4) 61 31 := @natSpan_join (Cell row040 106132 4) 61 15 16 c40_61_15 c40_76_16
private theorem c40_92_7 : NatSpan (Cell row040 106132 4) 92 7 := by decide +kernel
private theorem c40_99_8 : NatSpan (Cell row040 106132 4) 99 8 := by decide +kernel
private theorem c40_92_15 : NatSpan (Cell row040 106132 4) 92 15 := @natSpan_join (Cell row040 106132 4) 92 7 8 c40_92_7 c40_99_8
private theorem c40_107_8 : NatSpan (Cell row040 106132 4) 107 8 := by decide +kernel
private theorem c40_115_8 : NatSpan (Cell row040 106132 4) 115 8 := by decide +kernel
private theorem c40_107_16 : NatSpan (Cell row040 106132 4) 107 16 := @natSpan_join (Cell row040 106132 4) 107 8 8 c40_107_8 c40_115_8
private theorem c40_92_31 : NatSpan (Cell row040 106132 4) 92 31 := @natSpan_join (Cell row040 106132 4) 92 15 16 c40_92_15 c40_107_16
private theorem c40_61_62 : NatSpan (Cell row040 106132 4) 61 62 := @natSpan_join (Cell row040 106132 4) 61 31 31 c40_61_31 c40_92_31
private theorem c40_0_123 : NatSpan (Cell row040 106132 4) 0 123 := @natSpan_join (Cell row040 106132 4) 0 61 62 c40_0_61 c40_61_62
private theorem c40_123_7 : NatSpan (Cell row040 106132 4) 123 7 := by decide +kernel
private theorem c40_130_8 : NatSpan (Cell row040 106132 4) 130 8 := by decide +kernel
private theorem c40_123_15 : NatSpan (Cell row040 106132 4) 123 15 := @natSpan_join (Cell row040 106132 4) 123 7 8 c40_123_7 c40_130_8
private theorem c40_138_8 : NatSpan (Cell row040 106132 4) 138 8 := by decide +kernel
private theorem c40_146_8 : NatSpan (Cell row040 106132 4) 146 8 := by decide +kernel
private theorem c40_138_16 : NatSpan (Cell row040 106132 4) 138 16 := @natSpan_join (Cell row040 106132 4) 138 8 8 c40_138_8 c40_146_8
private theorem c40_123_31 : NatSpan (Cell row040 106132 4) 123 31 := @natSpan_join (Cell row040 106132 4) 123 15 16 c40_123_15 c40_138_16
private theorem c40_154_7 : NatSpan (Cell row040 106132 4) 154 7 := by decide +kernel
private theorem c40_161_8 : NatSpan (Cell row040 106132 4) 161 8 := by decide +kernel
private theorem c40_154_15 : NatSpan (Cell row040 106132 4) 154 15 := @natSpan_join (Cell row040 106132 4) 154 7 8 c40_154_7 c40_161_8
private theorem c40_169_8 : NatSpan (Cell row040 106132 4) 169 8 := by decide +kernel
private theorem c40_177_8 : NatSpan (Cell row040 106132 4) 177 8 := by decide +kernel
private theorem c40_169_16 : NatSpan (Cell row040 106132 4) 169 16 := @natSpan_join (Cell row040 106132 4) 169 8 8 c40_169_8 c40_177_8
private theorem c40_154_31 : NatSpan (Cell row040 106132 4) 154 31 := @natSpan_join (Cell row040 106132 4) 154 15 16 c40_154_15 c40_169_16
private theorem c40_123_62 : NatSpan (Cell row040 106132 4) 123 62 := @natSpan_join (Cell row040 106132 4) 123 31 31 c40_123_31 c40_154_31
private theorem c40_185_7 : NatSpan (Cell row040 106132 4) 185 7 := by decide +kernel
private theorem c40_192_8 : NatSpan (Cell row040 106132 4) 192 8 := by decide +kernel
private theorem c40_185_15 : NatSpan (Cell row040 106132 4) 185 15 := @natSpan_join (Cell row040 106132 4) 185 7 8 c40_185_7 c40_192_8
private theorem c40_200_8 : NatSpan (Cell row040 106132 4) 200 8 := by decide +kernel
private theorem c40_208_8 : NatSpan (Cell row040 106132 4) 208 8 := by decide +kernel
private theorem c40_200_16 : NatSpan (Cell row040 106132 4) 200 16 := @natSpan_join (Cell row040 106132 4) 200 8 8 c40_200_8 c40_208_8
private theorem c40_185_31 : NatSpan (Cell row040 106132 4) 185 31 := @natSpan_join (Cell row040 106132 4) 185 15 16 c40_185_15 c40_200_16
private theorem c40_216_7 : NatSpan (Cell row040 106132 4) 216 7 := by decide +kernel
private theorem c40_223_8 : NatSpan (Cell row040 106132 4) 223 8 := by decide +kernel
private theorem c40_216_15 : NatSpan (Cell row040 106132 4) 216 15 := @natSpan_join (Cell row040 106132 4) 216 7 8 c40_216_7 c40_223_8
private theorem c40_231_8 : NatSpan (Cell row040 106132 4) 231 8 := by decide +kernel
private theorem c40_239_8 : NatSpan (Cell row040 106132 4) 239 8 := by decide +kernel
private theorem c40_231_16 : NatSpan (Cell row040 106132 4) 231 16 := @natSpan_join (Cell row040 106132 4) 231 8 8 c40_231_8 c40_239_8
private theorem c40_216_31 : NatSpan (Cell row040 106132 4) 216 31 := @natSpan_join (Cell row040 106132 4) 216 15 16 c40_216_15 c40_231_16
private theorem c40_185_62 : NatSpan (Cell row040 106132 4) 185 62 := @natSpan_join (Cell row040 106132 4) 185 31 31 c40_185_31 c40_216_31
private theorem c40_123_124 : NatSpan (Cell row040 106132 4) 123 124 := @natSpan_join (Cell row040 106132 4) 123 62 62 c40_123_62 c40_185_62
private theorem c40_0_247 : NatSpan (Cell row040 106132 4) 0 247 := @natSpan_join (Cell row040 106132 4) 0 123 124 c40_0_123 c40_123_124
private theorem c40_247_7 : NatSpan (Cell row040 106132 4) 247 7 := by decide +kernel
private theorem c40_254_8 : NatSpan (Cell row040 106132 4) 254 8 := by decide +kernel
private theorem c40_247_15 : NatSpan (Cell row040 106132 4) 247 15 := @natSpan_join (Cell row040 106132 4) 247 7 8 c40_247_7 c40_254_8
private theorem c40_262_8 : NatSpan (Cell row040 106132 4) 262 8 := by decide +kernel
private theorem c40_270_8 : NatSpan (Cell row040 106132 4) 270 8 := by decide +kernel
private theorem c40_262_16 : NatSpan (Cell row040 106132 4) 262 16 := @natSpan_join (Cell row040 106132 4) 262 8 8 c40_262_8 c40_270_8
private theorem c40_247_31 : NatSpan (Cell row040 106132 4) 247 31 := @natSpan_join (Cell row040 106132 4) 247 15 16 c40_247_15 c40_262_16
private theorem c40_278_7 : NatSpan (Cell row040 106132 4) 278 7 := by decide +kernel
private theorem c40_285_8 : NatSpan (Cell row040 106132 4) 285 8 := by decide +kernel
private theorem c40_278_15 : NatSpan (Cell row040 106132 4) 278 15 := @natSpan_join (Cell row040 106132 4) 278 7 8 c40_278_7 c40_285_8
private theorem c40_293_8 : NatSpan (Cell row040 106132 4) 293 8 := by decide +kernel
private theorem c40_301_8 : NatSpan (Cell row040 106132 4) 301 8 := by decide +kernel
private theorem c40_293_16 : NatSpan (Cell row040 106132 4) 293 16 := @natSpan_join (Cell row040 106132 4) 293 8 8 c40_293_8 c40_301_8
private theorem c40_278_31 : NatSpan (Cell row040 106132 4) 278 31 := @natSpan_join (Cell row040 106132 4) 278 15 16 c40_278_15 c40_293_16
private theorem c40_247_62 : NatSpan (Cell row040 106132 4) 247 62 := @natSpan_join (Cell row040 106132 4) 247 31 31 c40_247_31 c40_278_31
private theorem c40_309_7 : NatSpan (Cell row040 106132 4) 309 7 := by decide +kernel
private theorem c40_316_8 : NatSpan (Cell row040 106132 4) 316 8 := by decide +kernel
private theorem c40_309_15 : NatSpan (Cell row040 106132 4) 309 15 := @natSpan_join (Cell row040 106132 4) 309 7 8 c40_309_7 c40_316_8
private theorem c40_324_8 : NatSpan (Cell row040 106132 4) 324 8 := by decide +kernel
private theorem c40_332_8 : NatSpan (Cell row040 106132 4) 332 8 := by decide +kernel
private theorem c40_324_16 : NatSpan (Cell row040 106132 4) 324 16 := @natSpan_join (Cell row040 106132 4) 324 8 8 c40_324_8 c40_332_8
private theorem c40_309_31 : NatSpan (Cell row040 106132 4) 309 31 := @natSpan_join (Cell row040 106132 4) 309 15 16 c40_309_15 c40_324_16
private theorem c40_340_7 : NatSpan (Cell row040 106132 4) 340 7 := by decide +kernel
private theorem c40_347_8 : NatSpan (Cell row040 106132 4) 347 8 := by decide +kernel
private theorem c40_340_15 : NatSpan (Cell row040 106132 4) 340 15 := @natSpan_join (Cell row040 106132 4) 340 7 8 c40_340_7 c40_347_8
private theorem c40_355_8 : NatSpan (Cell row040 106132 4) 355 8 := by decide +kernel
private theorem c40_363_8 : NatSpan (Cell row040 106132 4) 363 8 := by decide +kernel
private theorem c40_355_16 : NatSpan (Cell row040 106132 4) 355 16 := @natSpan_join (Cell row040 106132 4) 355 8 8 c40_355_8 c40_363_8
private theorem c40_340_31 : NatSpan (Cell row040 106132 4) 340 31 := @natSpan_join (Cell row040 106132 4) 340 15 16 c40_340_15 c40_355_16
private theorem c40_309_62 : NatSpan (Cell row040 106132 4) 309 62 := @natSpan_join (Cell row040 106132 4) 309 31 31 c40_309_31 c40_340_31
private theorem c40_247_124 : NatSpan (Cell row040 106132 4) 247 124 := @natSpan_join (Cell row040 106132 4) 247 62 62 c40_247_62 c40_309_62
private theorem c40_371_7 : NatSpan (Cell row040 106132 4) 371 7 := by decide +kernel
private theorem c40_378_8 : NatSpan (Cell row040 106132 4) 378 8 := by decide +kernel
private theorem c40_371_15 : NatSpan (Cell row040 106132 4) 371 15 := @natSpan_join (Cell row040 106132 4) 371 7 8 c40_371_7 c40_378_8
private theorem c40_386_8 : NatSpan (Cell row040 106132 4) 386 8 := by decide +kernel
private theorem c40_394_8 : NatSpan (Cell row040 106132 4) 394 8 := by decide +kernel
private theorem c40_386_16 : NatSpan (Cell row040 106132 4) 386 16 := @natSpan_join (Cell row040 106132 4) 386 8 8 c40_386_8 c40_394_8
private theorem c40_371_31 : NatSpan (Cell row040 106132 4) 371 31 := @natSpan_join (Cell row040 106132 4) 371 15 16 c40_371_15 c40_386_16
private theorem c40_402_7 : NatSpan (Cell row040 106132 4) 402 7 := by decide +kernel
private theorem c40_409_8 : NatSpan (Cell row040 106132 4) 409 8 := by decide +kernel
private theorem c40_402_15 : NatSpan (Cell row040 106132 4) 402 15 := @natSpan_join (Cell row040 106132 4) 402 7 8 c40_402_7 c40_409_8
private theorem c40_417_8 : NatSpan (Cell row040 106132 4) 417 8 := by decide +kernel
private theorem c40_425_8 : NatSpan (Cell row040 106132 4) 425 8 := by decide +kernel
private theorem c40_417_16 : NatSpan (Cell row040 106132 4) 417 16 := @natSpan_join (Cell row040 106132 4) 417 8 8 c40_417_8 c40_425_8
private theorem c40_402_31 : NatSpan (Cell row040 106132 4) 402 31 := @natSpan_join (Cell row040 106132 4) 402 15 16 c40_402_15 c40_417_16
private theorem c40_371_62 : NatSpan (Cell row040 106132 4) 371 62 := @natSpan_join (Cell row040 106132 4) 371 31 31 c40_371_31 c40_402_31
private theorem c40_433_7 : NatSpan (Cell row040 106132 4) 433 7 := by decide +kernel
private theorem c40_440_8 : NatSpan (Cell row040 106132 4) 440 8 := by decide +kernel
private theorem c40_433_15 : NatSpan (Cell row040 106132 4) 433 15 := @natSpan_join (Cell row040 106132 4) 433 7 8 c40_433_7 c40_440_8
private theorem c40_448_8 : NatSpan (Cell row040 106132 4) 448 8 := by decide +kernel
private theorem c40_456_8 : NatSpan (Cell row040 106132 4) 456 8 := by decide +kernel
private theorem c40_448_16 : NatSpan (Cell row040 106132 4) 448 16 := @natSpan_join (Cell row040 106132 4) 448 8 8 c40_448_8 c40_456_8
private theorem c40_433_31 : NatSpan (Cell row040 106132 4) 433 31 := @natSpan_join (Cell row040 106132 4) 433 15 16 c40_433_15 c40_448_16
private theorem c40_464_7 : NatSpan (Cell row040 106132 4) 464 7 := by decide +kernel
private theorem c40_471_8 : NatSpan (Cell row040 106132 4) 471 8 := by decide +kernel
private theorem c40_464_15 : NatSpan (Cell row040 106132 4) 464 15 := @natSpan_join (Cell row040 106132 4) 464 7 8 c40_464_7 c40_471_8
private theorem c40_479_8 : NatSpan (Cell row040 106132 4) 479 8 := by decide +kernel
private theorem c40_487_8 : NatSpan (Cell row040 106132 4) 487 8 := by decide +kernel
private theorem c40_479_16 : NatSpan (Cell row040 106132 4) 479 16 := @natSpan_join (Cell row040 106132 4) 479 8 8 c40_479_8 c40_487_8
private theorem c40_464_31 : NatSpan (Cell row040 106132 4) 464 31 := @natSpan_join (Cell row040 106132 4) 464 15 16 c40_464_15 c40_479_16
private theorem c40_433_62 : NatSpan (Cell row040 106132 4) 433 62 := @natSpan_join (Cell row040 106132 4) 433 31 31 c40_433_31 c40_464_31
private theorem c40_371_124 : NatSpan (Cell row040 106132 4) 371 124 := @natSpan_join (Cell row040 106132 4) 371 62 62 c40_371_62 c40_433_62
private theorem c40_247_248 : NatSpan (Cell row040 106132 4) 247 248 := @natSpan_join (Cell row040 106132 4) 247 124 124 c40_247_124 c40_371_124
private theorem c40_0_495 : NatSpan (Cell row040 106132 4) 0 495 := @natSpan_join (Cell row040 106132 4) 0 247 248 c40_0_247 c40_247_248
theorem romRow040 : ∀ j : Fin 495, Cell row040 106132 4 j.val := natSpan_zero c40_0_495
private theorem c41_0_8 : NatSpan (Cell row041 114052 4) 0 8 := by decide +kernel
private theorem c41_8_8 : NatSpan (Cell row041 114052 4) 8 8 := by decide +kernel
private theorem c41_0_16 : NatSpan (Cell row041 114052 4) 0 16 := @natSpan_join (Cell row041 114052 4) 0 8 8 c41_0_8 c41_8_8
private theorem c41_16_8 : NatSpan (Cell row041 114052 4) 16 8 := by decide +kernel
private theorem c41_24_8 : NatSpan (Cell row041 114052 4) 24 8 := by decide +kernel
private theorem c41_16_16 : NatSpan (Cell row041 114052 4) 16 16 := @natSpan_join (Cell row041 114052 4) 16 8 8 c41_16_8 c41_24_8
private theorem c41_0_32 : NatSpan (Cell row041 114052 4) 0 32 := @natSpan_join (Cell row041 114052 4) 0 16 16 c41_0_16 c41_16_16
private theorem c41_32_8 : NatSpan (Cell row041 114052 4) 32 8 := by decide +kernel
private theorem c41_40_8 : NatSpan (Cell row041 114052 4) 40 8 := by decide +kernel
private theorem c41_32_16 : NatSpan (Cell row041 114052 4) 32 16 := @natSpan_join (Cell row041 114052 4) 32 8 8 c41_32_8 c41_40_8
private theorem c41_48_8 : NatSpan (Cell row041 114052 4) 48 8 := by decide +kernel
private theorem c41_56_4 : NatSpan (Cell row041 114052 4) 56 4 := by decide +kernel
private theorem c41_60_5 : NatSpan (Cell row041 114052 4) 60 5 := by decide +kernel
private theorem c41_56_9 : NatSpan (Cell row041 114052 4) 56 9 := @natSpan_join (Cell row041 114052 4) 56 4 5 c41_56_4 c41_60_5
private theorem c41_48_17 : NatSpan (Cell row041 114052 4) 48 17 := @natSpan_join (Cell row041 114052 4) 48 8 9 c41_48_8 c41_56_9
private theorem c41_32_33 : NatSpan (Cell row041 114052 4) 32 33 := @natSpan_join (Cell row041 114052 4) 32 16 17 c41_32_16 c41_48_17
private theorem c41_0_65 : NatSpan (Cell row041 114052 4) 0 65 := @natSpan_join (Cell row041 114052 4) 0 32 33 c41_0_32 c41_32_33
private theorem c41_65_8 : NatSpan (Cell row041 114052 4) 65 8 := by decide +kernel
private theorem c41_73_8 : NatSpan (Cell row041 114052 4) 73 8 := by decide +kernel
private theorem c41_65_16 : NatSpan (Cell row041 114052 4) 65 16 := @natSpan_join (Cell row041 114052 4) 65 8 8 c41_65_8 c41_73_8
private theorem c41_81_8 : NatSpan (Cell row041 114052 4) 81 8 := by decide +kernel
private theorem c41_89_8 : NatSpan (Cell row041 114052 4) 89 8 := by decide +kernel
private theorem c41_81_16 : NatSpan (Cell row041 114052 4) 81 16 := @natSpan_join (Cell row041 114052 4) 81 8 8 c41_81_8 c41_89_8
private theorem c41_65_32 : NatSpan (Cell row041 114052 4) 65 32 := @natSpan_join (Cell row041 114052 4) 65 16 16 c41_65_16 c41_81_16
private theorem c41_97_8 : NatSpan (Cell row041 114052 4) 97 8 := by decide +kernel
private theorem c41_105_8 : NatSpan (Cell row041 114052 4) 105 8 := by decide +kernel
private theorem c41_97_16 : NatSpan (Cell row041 114052 4) 97 16 := @natSpan_join (Cell row041 114052 4) 97 8 8 c41_97_8 c41_105_8
private theorem c41_113_8 : NatSpan (Cell row041 114052 4) 113 8 := by decide +kernel
private theorem c41_121_4 : NatSpan (Cell row041 114052 4) 121 4 := by decide +kernel
private theorem c41_125_5 : NatSpan (Cell row041 114052 4) 125 5 := by decide +kernel
private theorem c41_121_9 : NatSpan (Cell row041 114052 4) 121 9 := @natSpan_join (Cell row041 114052 4) 121 4 5 c41_121_4 c41_125_5
private theorem c41_113_17 : NatSpan (Cell row041 114052 4) 113 17 := @natSpan_join (Cell row041 114052 4) 113 8 9 c41_113_8 c41_121_9
private theorem c41_97_33 : NatSpan (Cell row041 114052 4) 97 33 := @natSpan_join (Cell row041 114052 4) 97 16 17 c41_97_16 c41_113_17
private theorem c41_65_65 : NatSpan (Cell row041 114052 4) 65 65 := @natSpan_join (Cell row041 114052 4) 65 32 33 c41_65_32 c41_97_33
private theorem c41_0_130 : NatSpan (Cell row041 114052 4) 0 130 := @natSpan_join (Cell row041 114052 4) 0 65 65 c41_0_65 c41_65_65
private theorem c41_130_8 : NatSpan (Cell row041 114052 4) 130 8 := by decide +kernel
private theorem c41_138_8 : NatSpan (Cell row041 114052 4) 138 8 := by decide +kernel
private theorem c41_130_16 : NatSpan (Cell row041 114052 4) 130 16 := @natSpan_join (Cell row041 114052 4) 130 8 8 c41_130_8 c41_138_8
private theorem c41_146_8 : NatSpan (Cell row041 114052 4) 146 8 := by decide +kernel
private theorem c41_154_8 : NatSpan (Cell row041 114052 4) 154 8 := by decide +kernel
private theorem c41_146_16 : NatSpan (Cell row041 114052 4) 146 16 := @natSpan_join (Cell row041 114052 4) 146 8 8 c41_146_8 c41_154_8
private theorem c41_130_32 : NatSpan (Cell row041 114052 4) 130 32 := @natSpan_join (Cell row041 114052 4) 130 16 16 c41_130_16 c41_146_16
private theorem c41_162_8 : NatSpan (Cell row041 114052 4) 162 8 := by decide +kernel
private theorem c41_170_8 : NatSpan (Cell row041 114052 4) 170 8 := by decide +kernel
private theorem c41_162_16 : NatSpan (Cell row041 114052 4) 162 16 := @natSpan_join (Cell row041 114052 4) 162 8 8 c41_162_8 c41_170_8
private theorem c41_178_8 : NatSpan (Cell row041 114052 4) 178 8 := by decide +kernel
private theorem c41_186_4 : NatSpan (Cell row041 114052 4) 186 4 := by decide +kernel
private theorem c41_190_5 : NatSpan (Cell row041 114052 4) 190 5 := by decide +kernel
private theorem c41_186_9 : NatSpan (Cell row041 114052 4) 186 9 := @natSpan_join (Cell row041 114052 4) 186 4 5 c41_186_4 c41_190_5
private theorem c41_178_17 : NatSpan (Cell row041 114052 4) 178 17 := @natSpan_join (Cell row041 114052 4) 178 8 9 c41_178_8 c41_186_9
private theorem c41_162_33 : NatSpan (Cell row041 114052 4) 162 33 := @natSpan_join (Cell row041 114052 4) 162 16 17 c41_162_16 c41_178_17
private theorem c41_130_65 : NatSpan (Cell row041 114052 4) 130 65 := @natSpan_join (Cell row041 114052 4) 130 32 33 c41_130_32 c41_162_33
private theorem c41_195_8 : NatSpan (Cell row041 114052 4) 195 8 := by decide +kernel
private theorem c41_203_8 : NatSpan (Cell row041 114052 4) 203 8 := by decide +kernel
private theorem c41_195_16 : NatSpan (Cell row041 114052 4) 195 16 := @natSpan_join (Cell row041 114052 4) 195 8 8 c41_195_8 c41_203_8
private theorem c41_211_8 : NatSpan (Cell row041 114052 4) 211 8 := by decide +kernel
private theorem c41_219_8 : NatSpan (Cell row041 114052 4) 219 8 := by decide +kernel
private theorem c41_211_16 : NatSpan (Cell row041 114052 4) 211 16 := @natSpan_join (Cell row041 114052 4) 211 8 8 c41_211_8 c41_219_8
private theorem c41_195_32 : NatSpan (Cell row041 114052 4) 195 32 := @natSpan_join (Cell row041 114052 4) 195 16 16 c41_195_16 c41_211_16
private theorem c41_227_8 : NatSpan (Cell row041 114052 4) 227 8 := by decide +kernel
private theorem c41_235_8 : NatSpan (Cell row041 114052 4) 235 8 := by decide +kernel
private theorem c41_227_16 : NatSpan (Cell row041 114052 4) 227 16 := @natSpan_join (Cell row041 114052 4) 227 8 8 c41_227_8 c41_235_8
private theorem c41_243_8 : NatSpan (Cell row041 114052 4) 243 8 := by decide +kernel
private theorem c41_251_4 : NatSpan (Cell row041 114052 4) 251 4 := by decide +kernel
private theorem c41_255_5 : NatSpan (Cell row041 114052 4) 255 5 := by decide +kernel
private theorem c41_251_9 : NatSpan (Cell row041 114052 4) 251 9 := @natSpan_join (Cell row041 114052 4) 251 4 5 c41_251_4 c41_255_5
private theorem c41_243_17 : NatSpan (Cell row041 114052 4) 243 17 := @natSpan_join (Cell row041 114052 4) 243 8 9 c41_243_8 c41_251_9
private theorem c41_227_33 : NatSpan (Cell row041 114052 4) 227 33 := @natSpan_join (Cell row041 114052 4) 227 16 17 c41_227_16 c41_243_17
private theorem c41_195_65 : NatSpan (Cell row041 114052 4) 195 65 := @natSpan_join (Cell row041 114052 4) 195 32 33 c41_195_32 c41_227_33
private theorem c41_130_130 : NatSpan (Cell row041 114052 4) 130 130 := @natSpan_join (Cell row041 114052 4) 130 65 65 c41_130_65 c41_195_65
private theorem c41_0_260 : NatSpan (Cell row041 114052 4) 0 260 := @natSpan_join (Cell row041 114052 4) 0 130 130 c41_0_130 c41_130_130
private theorem c41_260_8 : NatSpan (Cell row041 114052 4) 260 8 := by decide +kernel
private theorem c41_268_8 : NatSpan (Cell row041 114052 4) 268 8 := by decide +kernel
private theorem c41_260_16 : NatSpan (Cell row041 114052 4) 260 16 := @natSpan_join (Cell row041 114052 4) 260 8 8 c41_260_8 c41_268_8
private theorem c41_276_8 : NatSpan (Cell row041 114052 4) 276 8 := by decide +kernel
private theorem c41_284_8 : NatSpan (Cell row041 114052 4) 284 8 := by decide +kernel
private theorem c41_276_16 : NatSpan (Cell row041 114052 4) 276 16 := @natSpan_join (Cell row041 114052 4) 276 8 8 c41_276_8 c41_284_8
private theorem c41_260_32 : NatSpan (Cell row041 114052 4) 260 32 := @natSpan_join (Cell row041 114052 4) 260 16 16 c41_260_16 c41_276_16
private theorem c41_292_8 : NatSpan (Cell row041 114052 4) 292 8 := by decide +kernel
private theorem c41_300_8 : NatSpan (Cell row041 114052 4) 300 8 := by decide +kernel
private theorem c41_292_16 : NatSpan (Cell row041 114052 4) 292 16 := @natSpan_join (Cell row041 114052 4) 292 8 8 c41_292_8 c41_300_8
private theorem c41_308_8 : NatSpan (Cell row041 114052 4) 308 8 := by decide +kernel
private theorem c41_316_4 : NatSpan (Cell row041 114052 4) 316 4 := by decide +kernel
private theorem c41_320_5 : NatSpan (Cell row041 114052 4) 320 5 := by decide +kernel
private theorem c41_316_9 : NatSpan (Cell row041 114052 4) 316 9 := @natSpan_join (Cell row041 114052 4) 316 4 5 c41_316_4 c41_320_5
private theorem c41_308_17 : NatSpan (Cell row041 114052 4) 308 17 := @natSpan_join (Cell row041 114052 4) 308 8 9 c41_308_8 c41_316_9
private theorem c41_292_33 : NatSpan (Cell row041 114052 4) 292 33 := @natSpan_join (Cell row041 114052 4) 292 16 17 c41_292_16 c41_308_17
private theorem c41_260_65 : NatSpan (Cell row041 114052 4) 260 65 := @natSpan_join (Cell row041 114052 4) 260 32 33 c41_260_32 c41_292_33
private theorem c41_325_8 : NatSpan (Cell row041 114052 4) 325 8 := by decide +kernel
private theorem c41_333_8 : NatSpan (Cell row041 114052 4) 333 8 := by decide +kernel
private theorem c41_325_16 : NatSpan (Cell row041 114052 4) 325 16 := @natSpan_join (Cell row041 114052 4) 325 8 8 c41_325_8 c41_333_8
private theorem c41_341_8 : NatSpan (Cell row041 114052 4) 341 8 := by decide +kernel
private theorem c41_349_8 : NatSpan (Cell row041 114052 4) 349 8 := by decide +kernel
private theorem c41_341_16 : NatSpan (Cell row041 114052 4) 341 16 := @natSpan_join (Cell row041 114052 4) 341 8 8 c41_341_8 c41_349_8
private theorem c41_325_32 : NatSpan (Cell row041 114052 4) 325 32 := @natSpan_join (Cell row041 114052 4) 325 16 16 c41_325_16 c41_341_16
private theorem c41_357_8 : NatSpan (Cell row041 114052 4) 357 8 := by decide +kernel
private theorem c41_365_8 : NatSpan (Cell row041 114052 4) 365 8 := by decide +kernel
private theorem c41_357_16 : NatSpan (Cell row041 114052 4) 357 16 := @natSpan_join (Cell row041 114052 4) 357 8 8 c41_357_8 c41_365_8
private theorem c41_373_8 : NatSpan (Cell row041 114052 4) 373 8 := by decide +kernel
private theorem c41_381_4 : NatSpan (Cell row041 114052 4) 381 4 := by decide +kernel
private theorem c41_385_5 : NatSpan (Cell row041 114052 4) 385 5 := by decide +kernel
private theorem c41_381_9 : NatSpan (Cell row041 114052 4) 381 9 := @natSpan_join (Cell row041 114052 4) 381 4 5 c41_381_4 c41_385_5
private theorem c41_373_17 : NatSpan (Cell row041 114052 4) 373 17 := @natSpan_join (Cell row041 114052 4) 373 8 9 c41_373_8 c41_381_9
private theorem c41_357_33 : NatSpan (Cell row041 114052 4) 357 33 := @natSpan_join (Cell row041 114052 4) 357 16 17 c41_357_16 c41_373_17
private theorem c41_325_65 : NatSpan (Cell row041 114052 4) 325 65 := @natSpan_join (Cell row041 114052 4) 325 32 33 c41_325_32 c41_357_33
private theorem c41_260_130 : NatSpan (Cell row041 114052 4) 260 130 := @natSpan_join (Cell row041 114052 4) 260 65 65 c41_260_65 c41_325_65
private theorem c41_390_8 : NatSpan (Cell row041 114052 4) 390 8 := by decide +kernel
private theorem c41_398_8 : NatSpan (Cell row041 114052 4) 398 8 := by decide +kernel
private theorem c41_390_16 : NatSpan (Cell row041 114052 4) 390 16 := @natSpan_join (Cell row041 114052 4) 390 8 8 c41_390_8 c41_398_8
private theorem c41_406_8 : NatSpan (Cell row041 114052 4) 406 8 := by decide +kernel
private theorem c41_414_8 : NatSpan (Cell row041 114052 4) 414 8 := by decide +kernel
private theorem c41_406_16 : NatSpan (Cell row041 114052 4) 406 16 := @natSpan_join (Cell row041 114052 4) 406 8 8 c41_406_8 c41_414_8
private theorem c41_390_32 : NatSpan (Cell row041 114052 4) 390 32 := @natSpan_join (Cell row041 114052 4) 390 16 16 c41_390_16 c41_406_16
private theorem c41_422_8 : NatSpan (Cell row041 114052 4) 422 8 := by decide +kernel
private theorem c41_430_8 : NatSpan (Cell row041 114052 4) 430 8 := by decide +kernel
private theorem c41_422_16 : NatSpan (Cell row041 114052 4) 422 16 := @natSpan_join (Cell row041 114052 4) 422 8 8 c41_422_8 c41_430_8
private theorem c41_438_8 : NatSpan (Cell row041 114052 4) 438 8 := by decide +kernel
private theorem c41_446_4 : NatSpan (Cell row041 114052 4) 446 4 := by decide +kernel
private theorem c41_450_5 : NatSpan (Cell row041 114052 4) 450 5 := by decide +kernel
private theorem c41_446_9 : NatSpan (Cell row041 114052 4) 446 9 := @natSpan_join (Cell row041 114052 4) 446 4 5 c41_446_4 c41_450_5
private theorem c41_438_17 : NatSpan (Cell row041 114052 4) 438 17 := @natSpan_join (Cell row041 114052 4) 438 8 9 c41_438_8 c41_446_9
private theorem c41_422_33 : NatSpan (Cell row041 114052 4) 422 33 := @natSpan_join (Cell row041 114052 4) 422 16 17 c41_422_16 c41_438_17
private theorem c41_390_65 : NatSpan (Cell row041 114052 4) 390 65 := @natSpan_join (Cell row041 114052 4) 390 32 33 c41_390_32 c41_422_33
private theorem c41_455_8 : NatSpan (Cell row041 114052 4) 455 8 := by decide +kernel
private theorem c41_463_8 : NatSpan (Cell row041 114052 4) 463 8 := by decide +kernel
private theorem c41_455_16 : NatSpan (Cell row041 114052 4) 455 16 := @natSpan_join (Cell row041 114052 4) 455 8 8 c41_455_8 c41_463_8
private theorem c41_471_8 : NatSpan (Cell row041 114052 4) 471 8 := by decide +kernel
private theorem c41_479_4 : NatSpan (Cell row041 114052 4) 479 4 := by decide +kernel
private theorem c41_483_5 : NatSpan (Cell row041 114052 4) 483 5 := by decide +kernel
private theorem c41_479_9 : NatSpan (Cell row041 114052 4) 479 9 := @natSpan_join (Cell row041 114052 4) 479 4 5 c41_479_4 c41_483_5
private theorem c41_471_17 : NatSpan (Cell row041 114052 4) 471 17 := @natSpan_join (Cell row041 114052 4) 471 8 9 c41_471_8 c41_479_9
private theorem c41_455_33 : NatSpan (Cell row041 114052 4) 455 33 := @natSpan_join (Cell row041 114052 4) 455 16 17 c41_455_16 c41_471_17
private theorem c41_488_8 : NatSpan (Cell row041 114052 4) 488 8 := by decide +kernel
private theorem c41_496_8 : NatSpan (Cell row041 114052 4) 496 8 := by decide +kernel
private theorem c41_488_16 : NatSpan (Cell row041 114052 4) 488 16 := @natSpan_join (Cell row041 114052 4) 488 8 8 c41_488_8 c41_496_8
private theorem c41_504_8 : NatSpan (Cell row041 114052 4) 504 8 := by decide +kernel
private theorem c41_512_4 : NatSpan (Cell row041 114052 4) 512 4 := by decide +kernel
private theorem c41_516_5 : NatSpan (Cell row041 114052 4) 516 5 := by decide +kernel
private theorem c41_512_9 : NatSpan (Cell row041 114052 4) 512 9 := @natSpan_join (Cell row041 114052 4) 512 4 5 c41_512_4 c41_516_5
private theorem c41_504_17 : NatSpan (Cell row041 114052 4) 504 17 := @natSpan_join (Cell row041 114052 4) 504 8 9 c41_504_8 c41_512_9
private theorem c41_488_33 : NatSpan (Cell row041 114052 4) 488 33 := @natSpan_join (Cell row041 114052 4) 488 16 17 c41_488_16 c41_504_17
private theorem c41_455_66 : NatSpan (Cell row041 114052 4) 455 66 := @natSpan_join (Cell row041 114052 4) 455 33 33 c41_455_33 c41_488_33
private theorem c41_390_131 : NatSpan (Cell row041 114052 4) 390 131 := @natSpan_join (Cell row041 114052 4) 390 65 66 c41_390_65 c41_455_66
private theorem c41_260_261 : NatSpan (Cell row041 114052 4) 260 261 := @natSpan_join (Cell row041 114052 4) 260 130 131 c41_260_130 c41_390_131
private theorem c41_0_521 : NatSpan (Cell row041 114052 4) 0 521 := @natSpan_join (Cell row041 114052 4) 0 260 261 c41_0_260 c41_260_261
theorem romRow041 : ∀ j : Fin 521, Cell row041 114052 4 j.val := natSpan_zero c41_0_521
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace L2
def caps : List Nat := [53, 53, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52]
theorem header (b : Bool) : LayerHeader b 2 21 636 4324107740631707942401869142561158 187328995539646851480733774994034486876 := by cases b <;> decide +kernel

def d0 : Desc := ⟨41,114052,4,row041⟩
theorem d0_header (s : Bool) : Header s d0 ∧ Linked s 2 0 53 d0 := by cases s <;> decide +kernel
theorem d0_safe : SafeDesc d0 := by decide +kernel
theorem d0_cells (b : Bool) : Cells b d0 := by
  cases b
  · exact romRow041
  · exact signCells_of_verify d0 d0_safe romRow041
theorem d0_spec : d0.t.Spec (caps.drop 1) := row041_spec

def d1 : Desc := ⟨40,106132,4,row040⟩
theorem d1_header (s : Bool) : Header s d1 ∧ Linked s 2 1 53 d1 := by cases s <;> decide +kernel
theorem d1_safe : SafeDesc d1 := by decide +kernel
theorem d1_cells (b : Bool) : Cells b d1 := by
  cases b
  · exact romRow040
  · exact signCells_of_verify d1 d1_safe romRow040
theorem d1_spec : d1.t.Spec (caps.drop 2) := row040_spec

def d2 : Desc := ⟨39,98628,4,row039⟩
theorem d2_header (s : Bool) : Header s d2 ∧ Linked s 2 2 52 d2 := by cases s <;> decide +kernel
theorem d2_safe : SafeDesc d2 := by decide +kernel
theorem d2_cells (b : Bool) : Cells b d2 := by
  cases b
  · exact romRow039
  · exact signCells_of_verify d2 d2_safe romRow039
theorem d2_spec : d2.t.Spec (caps.drop 3) := row039_spec

def d3 : Desc := ⟨38,91540,4,row038⟩
theorem d3_header (s : Bool) : Header s d3 ∧ Linked s 2 3 52 d3 := by cases s <;> decide +kernel
theorem d3_safe : SafeDesc d3 := by decide +kernel
theorem d3_cells (b : Bool) : Cells b d3 := by
  cases b
  · exact romRow038
  · exact signCells_of_verify d3 d3_safe romRow038
theorem d3_spec : d3.t.Spec (caps.drop 4) := row038_spec

def d4 : Desc := ⟨37,86536,3,row037⟩
theorem d4_header (s : Bool) : Header s d4 ∧ Linked s 2 4 52 d4 := by cases s <;> decide +kernel
theorem d4_safe : SafeDesc d4 := by decide +kernel
theorem d4_cells (b : Bool) : Cells b d4 := by
  cases b
  · exact romRow037
  · exact signCells_of_verify d4 d4_safe romRow037
theorem d4_spec : d4.t.Spec (caps.drop 5) := row037_spec

def d5 : Desc := ⟨36,81844,3,row036⟩
theorem d5_header (s : Bool) : Header s d5 ∧ Linked s 2 5 52 d5 := by cases s <;> decide +kernel
theorem d5_safe : SafeDesc d5 := by decide +kernel
theorem d5_cells (b : Bool) : Cells b d5 := by
  cases b
  · exact romRow036
  · exact signCells_of_verify d5 d5_safe romRow036
theorem d5_spec : d5.t.Spec (caps.drop 6) := row036_spec

def d6 : Desc := ⟨35,77464,3,row035⟩
theorem d6_header (s : Bool) : Header s d6 ∧ Linked s 2 6 52 d6 := by cases s <;> decide +kernel
theorem d6_safe : SafeDesc d6 := by decide +kernel
theorem d6_cells (b : Bool) : Cells b d6 := by
  cases b
  · exact romRow035
  · exact signCells_of_verify d6 d6_safe romRow035
theorem d6_spec : d6.t.Spec (caps.drop 7) := row035_spec

def d7 : Desc := ⟨34,73396,3,row034⟩
theorem d7_header (s : Bool) : Header s d7 ∧ Linked s 2 7 52 d7 := by cases s <;> decide +kernel
theorem d7_safe : SafeDesc d7 := by decide +kernel
theorem d7_cells (b : Bool) : Cells b d7 := by
  cases b
  · exact romRow034
  · exact signCells_of_verify d7 d7_safe romRow034
theorem d7_spec : d7.t.Spec (caps.drop 8) := row034_spec

def d8 : Desc := ⟨33,69640,3,row033⟩
theorem d8_header (s : Bool) : Header s d8 ∧ Linked s 2 8 52 d8 := by cases s <;> decide +kernel
theorem d8_safe : SafeDesc d8 := by decide +kernel
theorem d8_cells (b : Bool) : Cells b d8 := by
  cases b
  · exact romRow033
  · exact signCells_of_verify d8 d8_safe romRow033
theorem d8_spec : d8.t.Spec (caps.drop 9) := row033_spec

def d9 : Desc := ⟨32,67344,2,row032⟩
theorem d9_header (s : Bool) : Header s d9 ∧ Linked s 2 9 52 d9 := by cases s <;> decide +kernel
theorem d9_safe : SafeDesc d9 := by decide +kernel
theorem d9_cells (b : Bool) : Cells b d9 := by
  cases b
  · exact romRow032
  · exact signCells_of_verify d9 d9_safe romRow032
theorem d9_spec : d9.t.Spec (caps.drop 10) := row032_spec

def d10 : Desc := ⟨31,65256,2,row031⟩
theorem d10_header (s : Bool) : Header s d10 ∧ Linked s 2 10 52 d10 := by cases s <;> decide +kernel
theorem d10_safe : SafeDesc d10 := by decide +kernel
theorem d10_cells (b : Bool) : Cells b d10 := by
  cases b
  · exact romRow031
  · exact signCells_of_verify d10 d10_safe romRow031
theorem d10_spec : d10.t.Spec (caps.drop 11) := row031_spec

def d11 : Desc := ⟨30,63376,2,row030⟩
theorem d11_header (s : Bool) : Header s d11 ∧ Linked s 2 11 52 d11 := by cases s <;> decide +kernel
theorem d11_safe : SafeDesc d11 := by decide +kernel
theorem d11_cells (b : Bool) : Cells b d11 := by
  cases b
  · exact romRow030
  · exact signCells_of_verify d11 d11_safe romRow030
theorem d11_spec : d11.t.Spec (caps.drop 12) := row030_spec

def d12 : Desc := ⟨29,61704,2,row029⟩
theorem d12_header (s : Bool) : Header s d12 ∧ Linked s 2 12 52 d12 := by cases s <;> decide +kernel
theorem d12_safe : SafeDesc d12 := by decide +kernel
theorem d12_cells (b : Bool) : Cells b d12 := by
  cases b
  · exact romRow029
  · exact signCells_of_verify d12 d12_safe romRow029
theorem d12_spec : d12.t.Spec (caps.drop 13) := row029_spec

def d13 : Desc := ⟨28,60240,2,row028⟩
theorem d13_header (s : Bool) : Header s d13 ∧ Linked s 2 13 52 d13 := by cases s <;> decide +kernel
theorem d13_safe : SafeDesc d13 := by decide +kernel
theorem d13_cells (b : Bool) : Cells b d13 := by
  cases b
  · exact romRow028
  · exact signCells_of_verify d13 d13_safe romRow028
theorem d13_spec : d13.t.Spec (caps.drop 14) := row028_spec

def d14 : Desc := ⟨27,58984,2,row027⟩
theorem d14_header (s : Bool) : Header s d14 ∧ Linked s 2 14 52 d14 := by cases s <;> decide +kernel
theorem d14_safe : SafeDesc d14 := by decide +kernel
theorem d14_cells (b : Bool) : Cells b d14 := by
  cases b
  · exact romRow027
  · exact signCells_of_verify d14 d14_safe romRow027
theorem d14_spec : d14.t.Spec (caps.drop 15) := row027_spec

def d15 : Desc := ⟨26,58460,1,row026⟩
theorem d15_header (s : Bool) : Header s d15 ∧ Linked s 2 15 52 d15 := by cases s <;> decide +kernel
theorem d15_safe : SafeDesc d15 := by decide +kernel
theorem d15_cells (b : Bool) : Cells b d15 := by
  cases b
  · exact romRow026
  · exact signCells_of_verify d15 d15_safe romRow026
theorem d15_spec : d15.t.Spec (caps.drop 16) := row026_spec

def d16 : Desc := ⟨25,58040,1,row025⟩
theorem d16_header (s : Bool) : Header s d16 ∧ Linked s 2 16 52 d16 := by cases s <;> decide +kernel
theorem d16_safe : SafeDesc d16 := by decide +kernel
theorem d16_cells (b : Bool) : Cells b d16 := by
  cases b
  · exact romRow025
  · exact signCells_of_verify d16 d16_safe romRow025
theorem d16_spec : d16.t.Spec (caps.drop 17) := row025_spec

def d17 : Desc := ⟨24,57724,1,row024⟩
theorem d17_header (s : Bool) : Header s d17 ∧ Linked s 2 17 52 d17 := by cases s <;> decide +kernel
theorem d17_safe : SafeDesc d17 := by decide +kernel
theorem d17_cells (b : Bool) : Cells b d17 := by
  cases b
  · exact romRow024
  · exact signCells_of_verify d17 d17_safe romRow024
theorem d17_spec : d17.t.Spec (caps.drop 18) := row024_spec

def d18 : Desc := ⟨23,57512,1,row023⟩
theorem d18_header (s : Bool) : Header s d18 ∧ Linked s 2 18 52 d18 := by cases s <;> decide +kernel
theorem d18_safe : SafeDesc d18 := by decide +kernel
theorem d18_cells (b : Bool) : Cells b d18 := by
  cases b
  · exact romRow023
  · exact signCells_of_verify d18 d18_safe romRow023
theorem d18_spec : d18.t.Spec (caps.drop 19) := row023_spec

def d19 : Desc := ⟨22,57404,1,row022⟩
theorem d19_header (s : Bool) : Header s d19 ∧ Linked s 2 19 52 d19 := by cases s <;> decide +kernel
theorem d19_safe : SafeDesc d19 := by decide +kernel
theorem d19_cells (b : Bool) : Cells b d19 := by
  cases b
  · exact romRow022
  · exact signCells_of_verify d19 d19_safe romRow022
theorem d19_spec : d19.t.Spec (caps.drop 20) := row022_spec

def d20 : Desc := ⟨0,0,1,row000⟩
theorem d20_header (s : Bool) : Header s d20 ∧ Linked s 2 20 52 d20 := by cases s <;> decide +kernel
theorem d20_safe : SafeDesc d20 := by decide +kernel
theorem d20_cells (b : Bool) : Cells b d20 := by
  cases b
  · exact romRow000
  · exact signCells_of_verify d20 d20_safe romRow000
theorem d20_spec : d20.t.Spec (caps.drop 21) := row000_spec
end L2
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end
