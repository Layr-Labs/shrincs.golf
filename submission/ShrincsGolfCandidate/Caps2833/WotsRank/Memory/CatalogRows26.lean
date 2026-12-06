import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R078
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows00
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows19
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows20
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows21
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows22
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows23
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows24
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows25

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c78_0_6 : NatSpan (Cell row078 232588 4) 0 6 := by decide +kernel
private theorem c78_6_6 : NatSpan (Cell row078 232588 4) 6 6 := by decide +kernel
private theorem c78_0_12 : NatSpan (Cell row078 232588 4) 0 12 := @natSpan_join (Cell row078 232588 4) 0 6 6 c78_0_6 c78_6_6
private theorem c78_12_6 : NatSpan (Cell row078 232588 4) 12 6 := by decide +kernel
private theorem c78_18_6 : NatSpan (Cell row078 232588 4) 18 6 := by decide +kernel
private theorem c78_12_12 : NatSpan (Cell row078 232588 4) 12 12 := @natSpan_join (Cell row078 232588 4) 12 6 6 c78_12_6 c78_18_6
private theorem c78_0_24 : NatSpan (Cell row078 232588 4) 0 24 := @natSpan_join (Cell row078 232588 4) 0 12 12 c78_0_12 c78_12_12
private theorem c78_24_6 : NatSpan (Cell row078 232588 4) 24 6 := by decide +kernel
private theorem c78_30_6 : NatSpan (Cell row078 232588 4) 30 6 := by decide +kernel
private theorem c78_24_12 : NatSpan (Cell row078 232588 4) 24 12 := @natSpan_join (Cell row078 232588 4) 24 6 6 c78_24_6 c78_30_6
private theorem c78_36_6 : NatSpan (Cell row078 232588 4) 36 6 := by decide +kernel
private theorem c78_42_6 : NatSpan (Cell row078 232588 4) 42 6 := by decide +kernel
private theorem c78_36_12 : NatSpan (Cell row078 232588 4) 36 12 := @natSpan_join (Cell row078 232588 4) 36 6 6 c78_36_6 c78_42_6
private theorem c78_24_24 : NatSpan (Cell row078 232588 4) 24 24 := @natSpan_join (Cell row078 232588 4) 24 12 12 c78_24_12 c78_36_12
private theorem c78_0_48 : NatSpan (Cell row078 232588 4) 0 48 := @natSpan_join (Cell row078 232588 4) 0 24 24 c78_0_24 c78_24_24
private theorem c78_48_6 : NatSpan (Cell row078 232588 4) 48 6 := by decide +kernel
private theorem c78_54_6 : NatSpan (Cell row078 232588 4) 54 6 := by decide +kernel
private theorem c78_48_12 : NatSpan (Cell row078 232588 4) 48 12 := @natSpan_join (Cell row078 232588 4) 48 6 6 c78_48_6 c78_54_6
private theorem c78_60_6 : NatSpan (Cell row078 232588 4) 60 6 := by decide +kernel
private theorem c78_66_6 : NatSpan (Cell row078 232588 4) 66 6 := by decide +kernel
private theorem c78_60_12 : NatSpan (Cell row078 232588 4) 60 12 := @natSpan_join (Cell row078 232588 4) 60 6 6 c78_60_6 c78_66_6
private theorem c78_48_24 : NatSpan (Cell row078 232588 4) 48 24 := @natSpan_join (Cell row078 232588 4) 48 12 12 c78_48_12 c78_60_12
private theorem c78_72_6 : NatSpan (Cell row078 232588 4) 72 6 := by decide +kernel
private theorem c78_78_6 : NatSpan (Cell row078 232588 4) 78 6 := by decide +kernel
private theorem c78_72_12 : NatSpan (Cell row078 232588 4) 72 12 := @natSpan_join (Cell row078 232588 4) 72 6 6 c78_72_6 c78_78_6
private theorem c78_84_6 : NatSpan (Cell row078 232588 4) 84 6 := by decide +kernel
private theorem c78_90_7 : NatSpan (Cell row078 232588 4) 90 7 := by decide +kernel
private theorem c78_84_13 : NatSpan (Cell row078 232588 4) 84 13 := @natSpan_join (Cell row078 232588 4) 84 6 7 c78_84_6 c78_90_7
private theorem c78_72_25 : NatSpan (Cell row078 232588 4) 72 25 := @natSpan_join (Cell row078 232588 4) 72 12 13 c78_72_12 c78_84_13
private theorem c78_48_49 : NatSpan (Cell row078 232588 4) 48 49 := @natSpan_join (Cell row078 232588 4) 48 24 25 c78_48_24 c78_72_25
private theorem c78_0_97 : NatSpan (Cell row078 232588 4) 0 97 := @natSpan_join (Cell row078 232588 4) 0 48 49 c78_0_48 c78_48_49
private theorem c78_97_6 : NatSpan (Cell row078 232588 4) 97 6 := by decide +kernel
private theorem c78_103_6 : NatSpan (Cell row078 232588 4) 103 6 := by decide +kernel
private theorem c78_97_12 : NatSpan (Cell row078 232588 4) 97 12 := @natSpan_join (Cell row078 232588 4) 97 6 6 c78_97_6 c78_103_6
private theorem c78_109_6 : NatSpan (Cell row078 232588 4) 109 6 := by decide +kernel
private theorem c78_115_6 : NatSpan (Cell row078 232588 4) 115 6 := by decide +kernel
private theorem c78_109_12 : NatSpan (Cell row078 232588 4) 109 12 := @natSpan_join (Cell row078 232588 4) 109 6 6 c78_109_6 c78_115_6
private theorem c78_97_24 : NatSpan (Cell row078 232588 4) 97 24 := @natSpan_join (Cell row078 232588 4) 97 12 12 c78_97_12 c78_109_12
private theorem c78_121_6 : NatSpan (Cell row078 232588 4) 121 6 := by decide +kernel
private theorem c78_127_6 : NatSpan (Cell row078 232588 4) 127 6 := by decide +kernel
private theorem c78_121_12 : NatSpan (Cell row078 232588 4) 121 12 := @natSpan_join (Cell row078 232588 4) 121 6 6 c78_121_6 c78_127_6
private theorem c78_133_6 : NatSpan (Cell row078 232588 4) 133 6 := by decide +kernel
private theorem c78_139_6 : NatSpan (Cell row078 232588 4) 139 6 := by decide +kernel
private theorem c78_133_12 : NatSpan (Cell row078 232588 4) 133 12 := @natSpan_join (Cell row078 232588 4) 133 6 6 c78_133_6 c78_139_6
private theorem c78_121_24 : NatSpan (Cell row078 232588 4) 121 24 := @natSpan_join (Cell row078 232588 4) 121 12 12 c78_121_12 c78_133_12
private theorem c78_97_48 : NatSpan (Cell row078 232588 4) 97 48 := @natSpan_join (Cell row078 232588 4) 97 24 24 c78_97_24 c78_121_24
private theorem c78_145_6 : NatSpan (Cell row078 232588 4) 145 6 := by decide +kernel
private theorem c78_151_6 : NatSpan (Cell row078 232588 4) 151 6 := by decide +kernel
private theorem c78_145_12 : NatSpan (Cell row078 232588 4) 145 12 := @natSpan_join (Cell row078 232588 4) 145 6 6 c78_145_6 c78_151_6
private theorem c78_157_6 : NatSpan (Cell row078 232588 4) 157 6 := by decide +kernel
private theorem c78_163_6 : NatSpan (Cell row078 232588 4) 163 6 := by decide +kernel
private theorem c78_157_12 : NatSpan (Cell row078 232588 4) 157 12 := @natSpan_join (Cell row078 232588 4) 157 6 6 c78_157_6 c78_163_6
private theorem c78_145_24 : NatSpan (Cell row078 232588 4) 145 24 := @natSpan_join (Cell row078 232588 4) 145 12 12 c78_145_12 c78_157_12
private theorem c78_169_6 : NatSpan (Cell row078 232588 4) 169 6 := by decide +kernel
private theorem c78_175_6 : NatSpan (Cell row078 232588 4) 175 6 := by decide +kernel
private theorem c78_169_12 : NatSpan (Cell row078 232588 4) 169 12 := @natSpan_join (Cell row078 232588 4) 169 6 6 c78_169_6 c78_175_6
private theorem c78_181_6 : NatSpan (Cell row078 232588 4) 181 6 := by decide +kernel
private theorem c78_187_7 : NatSpan (Cell row078 232588 4) 187 7 := by decide +kernel
private theorem c78_181_13 : NatSpan (Cell row078 232588 4) 181 13 := @natSpan_join (Cell row078 232588 4) 181 6 7 c78_181_6 c78_187_7
private theorem c78_169_25 : NatSpan (Cell row078 232588 4) 169 25 := @natSpan_join (Cell row078 232588 4) 169 12 13 c78_169_12 c78_181_13
private theorem c78_145_49 : NatSpan (Cell row078 232588 4) 145 49 := @natSpan_join (Cell row078 232588 4) 145 24 25 c78_145_24 c78_169_25
private theorem c78_97_97 : NatSpan (Cell row078 232588 4) 97 97 := @natSpan_join (Cell row078 232588 4) 97 48 49 c78_97_48 c78_145_49
private theorem c78_0_194 : NatSpan (Cell row078 232588 4) 0 194 := @natSpan_join (Cell row078 232588 4) 0 97 97 c78_0_97 c78_97_97
private theorem c78_194_6 : NatSpan (Cell row078 232588 4) 194 6 := by decide +kernel
private theorem c78_200_6 : NatSpan (Cell row078 232588 4) 200 6 := by decide +kernel
private theorem c78_194_12 : NatSpan (Cell row078 232588 4) 194 12 := @natSpan_join (Cell row078 232588 4) 194 6 6 c78_194_6 c78_200_6
private theorem c78_206_6 : NatSpan (Cell row078 232588 4) 206 6 := by decide +kernel
private theorem c78_212_6 : NatSpan (Cell row078 232588 4) 212 6 := by decide +kernel
private theorem c78_206_12 : NatSpan (Cell row078 232588 4) 206 12 := @natSpan_join (Cell row078 232588 4) 206 6 6 c78_206_6 c78_212_6
private theorem c78_194_24 : NatSpan (Cell row078 232588 4) 194 24 := @natSpan_join (Cell row078 232588 4) 194 12 12 c78_194_12 c78_206_12
private theorem c78_218_6 : NatSpan (Cell row078 232588 4) 218 6 := by decide +kernel
private theorem c78_224_6 : NatSpan (Cell row078 232588 4) 224 6 := by decide +kernel
private theorem c78_218_12 : NatSpan (Cell row078 232588 4) 218 12 := @natSpan_join (Cell row078 232588 4) 218 6 6 c78_218_6 c78_224_6
private theorem c78_230_6 : NatSpan (Cell row078 232588 4) 230 6 := by decide +kernel
private theorem c78_236_6 : NatSpan (Cell row078 232588 4) 236 6 := by decide +kernel
private theorem c78_230_12 : NatSpan (Cell row078 232588 4) 230 12 := @natSpan_join (Cell row078 232588 4) 230 6 6 c78_230_6 c78_236_6
private theorem c78_218_24 : NatSpan (Cell row078 232588 4) 218 24 := @natSpan_join (Cell row078 232588 4) 218 12 12 c78_218_12 c78_230_12
private theorem c78_194_48 : NatSpan (Cell row078 232588 4) 194 48 := @natSpan_join (Cell row078 232588 4) 194 24 24 c78_194_24 c78_218_24
private theorem c78_242_6 : NatSpan (Cell row078 232588 4) 242 6 := by decide +kernel
private theorem c78_248_6 : NatSpan (Cell row078 232588 4) 248 6 := by decide +kernel
private theorem c78_242_12 : NatSpan (Cell row078 232588 4) 242 12 := @natSpan_join (Cell row078 232588 4) 242 6 6 c78_242_6 c78_248_6
private theorem c78_254_6 : NatSpan (Cell row078 232588 4) 254 6 := by decide +kernel
private theorem c78_260_6 : NatSpan (Cell row078 232588 4) 260 6 := by decide +kernel
private theorem c78_254_12 : NatSpan (Cell row078 232588 4) 254 12 := @natSpan_join (Cell row078 232588 4) 254 6 6 c78_254_6 c78_260_6
private theorem c78_242_24 : NatSpan (Cell row078 232588 4) 242 24 := @natSpan_join (Cell row078 232588 4) 242 12 12 c78_242_12 c78_254_12
private theorem c78_266_6 : NatSpan (Cell row078 232588 4) 266 6 := by decide +kernel
private theorem c78_272_6 : NatSpan (Cell row078 232588 4) 272 6 := by decide +kernel
private theorem c78_266_12 : NatSpan (Cell row078 232588 4) 266 12 := @natSpan_join (Cell row078 232588 4) 266 6 6 c78_266_6 c78_272_6
private theorem c78_278_6 : NatSpan (Cell row078 232588 4) 278 6 := by decide +kernel
private theorem c78_284_7 : NatSpan (Cell row078 232588 4) 284 7 := by decide +kernel
private theorem c78_278_13 : NatSpan (Cell row078 232588 4) 278 13 := @natSpan_join (Cell row078 232588 4) 278 6 7 c78_278_6 c78_284_7
private theorem c78_266_25 : NatSpan (Cell row078 232588 4) 266 25 := @natSpan_join (Cell row078 232588 4) 266 12 13 c78_266_12 c78_278_13
private theorem c78_242_49 : NatSpan (Cell row078 232588 4) 242 49 := @natSpan_join (Cell row078 232588 4) 242 24 25 c78_242_24 c78_266_25
private theorem c78_194_97 : NatSpan (Cell row078 232588 4) 194 97 := @natSpan_join (Cell row078 232588 4) 194 48 49 c78_194_48 c78_242_49
private theorem c78_291_6 : NatSpan (Cell row078 232588 4) 291 6 := by decide +kernel
private theorem c78_297_6 : NatSpan (Cell row078 232588 4) 297 6 := by decide +kernel
private theorem c78_291_12 : NatSpan (Cell row078 232588 4) 291 12 := @natSpan_join (Cell row078 232588 4) 291 6 6 c78_291_6 c78_297_6
private theorem c78_303_6 : NatSpan (Cell row078 232588 4) 303 6 := by decide +kernel
private theorem c78_309_6 : NatSpan (Cell row078 232588 4) 309 6 := by decide +kernel
private theorem c78_303_12 : NatSpan (Cell row078 232588 4) 303 12 := @natSpan_join (Cell row078 232588 4) 303 6 6 c78_303_6 c78_309_6
private theorem c78_291_24 : NatSpan (Cell row078 232588 4) 291 24 := @natSpan_join (Cell row078 232588 4) 291 12 12 c78_291_12 c78_303_12
private theorem c78_315_6 : NatSpan (Cell row078 232588 4) 315 6 := by decide +kernel
private theorem c78_321_6 : NatSpan (Cell row078 232588 4) 321 6 := by decide +kernel
private theorem c78_315_12 : NatSpan (Cell row078 232588 4) 315 12 := @natSpan_join (Cell row078 232588 4) 315 6 6 c78_315_6 c78_321_6
private theorem c78_327_6 : NatSpan (Cell row078 232588 4) 327 6 := by decide +kernel
private theorem c78_333_7 : NatSpan (Cell row078 232588 4) 333 7 := by decide +kernel
private theorem c78_327_13 : NatSpan (Cell row078 232588 4) 327 13 := @natSpan_join (Cell row078 232588 4) 327 6 7 c78_327_6 c78_333_7
private theorem c78_315_25 : NatSpan (Cell row078 232588 4) 315 25 := @natSpan_join (Cell row078 232588 4) 315 12 13 c78_315_12 c78_327_13
private theorem c78_291_49 : NatSpan (Cell row078 232588 4) 291 49 := @natSpan_join (Cell row078 232588 4) 291 24 25 c78_291_24 c78_315_25
private theorem c78_340_6 : NatSpan (Cell row078 232588 4) 340 6 := by decide +kernel
private theorem c78_346_6 : NatSpan (Cell row078 232588 4) 346 6 := by decide +kernel
private theorem c78_340_12 : NatSpan (Cell row078 232588 4) 340 12 := @natSpan_join (Cell row078 232588 4) 340 6 6 c78_340_6 c78_346_6
private theorem c78_352_6 : NatSpan (Cell row078 232588 4) 352 6 := by decide +kernel
private theorem c78_358_6 : NatSpan (Cell row078 232588 4) 358 6 := by decide +kernel
private theorem c78_352_12 : NatSpan (Cell row078 232588 4) 352 12 := @natSpan_join (Cell row078 232588 4) 352 6 6 c78_352_6 c78_358_6
private theorem c78_340_24 : NatSpan (Cell row078 232588 4) 340 24 := @natSpan_join (Cell row078 232588 4) 340 12 12 c78_340_12 c78_352_12
private theorem c78_364_6 : NatSpan (Cell row078 232588 4) 364 6 := by decide +kernel
private theorem c78_370_6 : NatSpan (Cell row078 232588 4) 370 6 := by decide +kernel
private theorem c78_364_12 : NatSpan (Cell row078 232588 4) 364 12 := @natSpan_join (Cell row078 232588 4) 364 6 6 c78_364_6 c78_370_6
private theorem c78_376_6 : NatSpan (Cell row078 232588 4) 376 6 := by decide +kernel
private theorem c78_382_7 : NatSpan (Cell row078 232588 4) 382 7 := by decide +kernel
private theorem c78_376_13 : NatSpan (Cell row078 232588 4) 376 13 := @natSpan_join (Cell row078 232588 4) 376 6 7 c78_376_6 c78_382_7
private theorem c78_364_25 : NatSpan (Cell row078 232588 4) 364 25 := @natSpan_join (Cell row078 232588 4) 364 12 13 c78_364_12 c78_376_13
private theorem c78_340_49 : NatSpan (Cell row078 232588 4) 340 49 := @natSpan_join (Cell row078 232588 4) 340 24 25 c78_340_24 c78_364_25
private theorem c78_291_98 : NatSpan (Cell row078 232588 4) 291 98 := @natSpan_join (Cell row078 232588 4) 291 49 49 c78_291_49 c78_340_49
private theorem c78_194_195 : NatSpan (Cell row078 232588 4) 194 195 := @natSpan_join (Cell row078 232588 4) 194 97 98 c78_194_97 c78_291_98
private theorem c78_0_389 : NatSpan (Cell row078 232588 4) 0 389 := @natSpan_join (Cell row078 232588 4) 0 194 195 c78_0_194 c78_194_195
theorem romRow078 : ∀ j : Fin 389, Cell row078 232588 4 j.val := natSpan_zero c78_0_389
private theorem c79_0_7 : NatSpan (Cell row079 238812 2) 0 7 := by decide +kernel
private theorem c79_7_8 : NatSpan (Cell row079 238812 2) 7 8 := by decide +kernel
private theorem c79_0_15 : NatSpan (Cell row079 238812 2) 0 15 := @natSpan_join (Cell row079 238812 2) 0 7 8 c79_0_7 c79_7_8
private theorem c79_15_8 : NatSpan (Cell row079 238812 2) 15 8 := by decide +kernel
private theorem c79_23_8 : NatSpan (Cell row079 238812 2) 23 8 := by decide +kernel
private theorem c79_15_16 : NatSpan (Cell row079 238812 2) 15 16 := @natSpan_join (Cell row079 238812 2) 15 8 8 c79_15_8 c79_23_8
private theorem c79_0_31 : NatSpan (Cell row079 238812 2) 0 31 := @natSpan_join (Cell row079 238812 2) 0 15 16 c79_0_15 c79_15_16
private theorem c79_31_7 : NatSpan (Cell row079 238812 2) 31 7 := by decide +kernel
private theorem c79_38_8 : NatSpan (Cell row079 238812 2) 38 8 := by decide +kernel
private theorem c79_31_15 : NatSpan (Cell row079 238812 2) 31 15 := @natSpan_join (Cell row079 238812 2) 31 7 8 c79_31_7 c79_38_8
private theorem c79_46_8 : NatSpan (Cell row079 238812 2) 46 8 := by decide +kernel
private theorem c79_54_8 : NatSpan (Cell row079 238812 2) 54 8 := by decide +kernel
private theorem c79_46_16 : NatSpan (Cell row079 238812 2) 46 16 := @natSpan_join (Cell row079 238812 2) 46 8 8 c79_46_8 c79_54_8
private theorem c79_31_31 : NatSpan (Cell row079 238812 2) 31 31 := @natSpan_join (Cell row079 238812 2) 31 15 16 c79_31_15 c79_46_16
private theorem c79_0_62 : NatSpan (Cell row079 238812 2) 0 62 := @natSpan_join (Cell row079 238812 2) 0 31 31 c79_0_31 c79_31_31
private theorem c79_62_7 : NatSpan (Cell row079 238812 2) 62 7 := by decide +kernel
private theorem c79_69_8 : NatSpan (Cell row079 238812 2) 69 8 := by decide +kernel
private theorem c79_62_15 : NatSpan (Cell row079 238812 2) 62 15 := @natSpan_join (Cell row079 238812 2) 62 7 8 c79_62_7 c79_69_8
private theorem c79_77_8 : NatSpan (Cell row079 238812 2) 77 8 := by decide +kernel
private theorem c79_85_8 : NatSpan (Cell row079 238812 2) 85 8 := by decide +kernel
private theorem c79_77_16 : NatSpan (Cell row079 238812 2) 77 16 := @natSpan_join (Cell row079 238812 2) 77 8 8 c79_77_8 c79_85_8
private theorem c79_62_31 : NatSpan (Cell row079 238812 2) 62 31 := @natSpan_join (Cell row079 238812 2) 62 15 16 c79_62_15 c79_77_16
private theorem c79_93_7 : NatSpan (Cell row079 238812 2) 93 7 := by decide +kernel
private theorem c79_100_8 : NatSpan (Cell row079 238812 2) 100 8 := by decide +kernel
private theorem c79_93_15 : NatSpan (Cell row079 238812 2) 93 15 := @natSpan_join (Cell row079 238812 2) 93 7 8 c79_93_7 c79_100_8
private theorem c79_108_8 : NatSpan (Cell row079 238812 2) 108 8 := by decide +kernel
private theorem c79_116_8 : NatSpan (Cell row079 238812 2) 116 8 := by decide +kernel
private theorem c79_108_16 : NatSpan (Cell row079 238812 2) 108 16 := @natSpan_join (Cell row079 238812 2) 108 8 8 c79_108_8 c79_116_8
private theorem c79_93_31 : NatSpan (Cell row079 238812 2) 93 31 := @natSpan_join (Cell row079 238812 2) 93 15 16 c79_93_15 c79_108_16
private theorem c79_62_62 : NatSpan (Cell row079 238812 2) 62 62 := @natSpan_join (Cell row079 238812 2) 62 31 31 c79_62_31 c79_93_31
private theorem c79_0_124 : NatSpan (Cell row079 238812 2) 0 124 := @natSpan_join (Cell row079 238812 2) 0 62 62 c79_0_62 c79_62_62
theorem romRow079 : ∀ j : Fin 124, Cell row079 238812 2 j.val := natSpan_zero c79_0_124
private theorem c80_0_4 : NatSpan (Cell row080 239804 2) 0 4 := by decide +kernel
private theorem c80_4_5 : NatSpan (Cell row080 239804 2) 4 5 := by decide +kernel
private theorem c80_0_9 : NatSpan (Cell row080 239804 2) 0 9 := @natSpan_join (Cell row080 239804 2) 0 4 5 c80_0_4 c80_4_5
private theorem c80_9_4 : NatSpan (Cell row080 239804 2) 9 4 := by decide +kernel
private theorem c80_13_5 : NatSpan (Cell row080 239804 2) 13 5 := by decide +kernel
private theorem c80_9_9 : NatSpan (Cell row080 239804 2) 9 9 := @natSpan_join (Cell row080 239804 2) 9 4 5 c80_9_4 c80_13_5
private theorem c80_0_18 : NatSpan (Cell row080 239804 2) 0 18 := @natSpan_join (Cell row080 239804 2) 0 9 9 c80_0_9 c80_9_9
private theorem c80_18_4 : NatSpan (Cell row080 239804 2) 18 4 := by decide +kernel
private theorem c80_22_5 : NatSpan (Cell row080 239804 2) 22 5 := by decide +kernel
private theorem c80_18_9 : NatSpan (Cell row080 239804 2) 18 9 := @natSpan_join (Cell row080 239804 2) 18 4 5 c80_18_4 c80_22_5
private theorem c80_27_4 : NatSpan (Cell row080 239804 2) 27 4 := by decide +kernel
private theorem c80_31_5 : NatSpan (Cell row080 239804 2) 31 5 := by decide +kernel
private theorem c80_27_9 : NatSpan (Cell row080 239804 2) 27 9 := @natSpan_join (Cell row080 239804 2) 27 4 5 c80_27_4 c80_31_5
private theorem c80_18_18 : NatSpan (Cell row080 239804 2) 18 18 := @natSpan_join (Cell row080 239804 2) 18 9 9 c80_18_9 c80_27_9
private theorem c80_0_36 : NatSpan (Cell row080 239804 2) 0 36 := @natSpan_join (Cell row080 239804 2) 0 18 18 c80_0_18 c80_18_18
private theorem c80_36_4 : NatSpan (Cell row080 239804 2) 36 4 := by decide +kernel
private theorem c80_40_5 : NatSpan (Cell row080 239804 2) 40 5 := by decide +kernel
private theorem c80_36_9 : NatSpan (Cell row080 239804 2) 36 9 := @natSpan_join (Cell row080 239804 2) 36 4 5 c80_36_4 c80_40_5
private theorem c80_45_4 : NatSpan (Cell row080 239804 2) 45 4 := by decide +kernel
private theorem c80_49_5 : NatSpan (Cell row080 239804 2) 49 5 := by decide +kernel
private theorem c80_45_9 : NatSpan (Cell row080 239804 2) 45 9 := @natSpan_join (Cell row080 239804 2) 45 4 5 c80_45_4 c80_49_5
private theorem c80_36_18 : NatSpan (Cell row080 239804 2) 36 18 := @natSpan_join (Cell row080 239804 2) 36 9 9 c80_36_9 c80_45_9
private theorem c80_54_4 : NatSpan (Cell row080 239804 2) 54 4 := by decide +kernel
private theorem c80_58_5 : NatSpan (Cell row080 239804 2) 58 5 := by decide +kernel
private theorem c80_54_9 : NatSpan (Cell row080 239804 2) 54 9 := @natSpan_join (Cell row080 239804 2) 54 4 5 c80_54_4 c80_58_5
private theorem c80_63_4 : NatSpan (Cell row080 239804 2) 63 4 := by decide +kernel
private theorem c80_67_5 : NatSpan (Cell row080 239804 2) 67 5 := by decide +kernel
private theorem c80_63_9 : NatSpan (Cell row080 239804 2) 63 9 := @natSpan_join (Cell row080 239804 2) 63 4 5 c80_63_4 c80_67_5
private theorem c80_54_18 : NatSpan (Cell row080 239804 2) 54 18 := @natSpan_join (Cell row080 239804 2) 54 9 9 c80_54_9 c80_63_9
private theorem c80_36_36 : NatSpan (Cell row080 239804 2) 36 36 := @natSpan_join (Cell row080 239804 2) 36 18 18 c80_36_18 c80_54_18
private theorem c80_0_72 : NatSpan (Cell row080 239804 2) 0 72 := @natSpan_join (Cell row080 239804 2) 0 36 36 c80_0_36 c80_36_36
private theorem c80_72_4 : NatSpan (Cell row080 239804 2) 72 4 := by decide +kernel
private theorem c80_76_5 : NatSpan (Cell row080 239804 2) 76 5 := by decide +kernel
private theorem c80_72_9 : NatSpan (Cell row080 239804 2) 72 9 := @natSpan_join (Cell row080 239804 2) 72 4 5 c80_72_4 c80_76_5
private theorem c80_81_4 : NatSpan (Cell row080 239804 2) 81 4 := by decide +kernel
private theorem c80_85_5 : NatSpan (Cell row080 239804 2) 85 5 := by decide +kernel
private theorem c80_81_9 : NatSpan (Cell row080 239804 2) 81 9 := @natSpan_join (Cell row080 239804 2) 81 4 5 c80_81_4 c80_85_5
private theorem c80_72_18 : NatSpan (Cell row080 239804 2) 72 18 := @natSpan_join (Cell row080 239804 2) 72 9 9 c80_72_9 c80_81_9
private theorem c80_90_4 : NatSpan (Cell row080 239804 2) 90 4 := by decide +kernel
private theorem c80_94_5 : NatSpan (Cell row080 239804 2) 94 5 := by decide +kernel
private theorem c80_90_9 : NatSpan (Cell row080 239804 2) 90 9 := @natSpan_join (Cell row080 239804 2) 90 4 5 c80_90_4 c80_94_5
private theorem c80_99_4 : NatSpan (Cell row080 239804 2) 99 4 := by decide +kernel
private theorem c80_103_5 : NatSpan (Cell row080 239804 2) 103 5 := by decide +kernel
private theorem c80_99_9 : NatSpan (Cell row080 239804 2) 99 9 := @natSpan_join (Cell row080 239804 2) 99 4 5 c80_99_4 c80_103_5
private theorem c80_90_18 : NatSpan (Cell row080 239804 2) 90 18 := @natSpan_join (Cell row080 239804 2) 90 9 9 c80_90_9 c80_99_9
private theorem c80_72_36 : NatSpan (Cell row080 239804 2) 72 36 := @natSpan_join (Cell row080 239804 2) 72 18 18 c80_72_18 c80_90_18
private theorem c80_108_4 : NatSpan (Cell row080 239804 2) 108 4 := by decide +kernel
private theorem c80_112_5 : NatSpan (Cell row080 239804 2) 112 5 := by decide +kernel
private theorem c80_108_9 : NatSpan (Cell row080 239804 2) 108 9 := @natSpan_join (Cell row080 239804 2) 108 4 5 c80_108_4 c80_112_5
private theorem c80_117_4 : NatSpan (Cell row080 239804 2) 117 4 := by decide +kernel
private theorem c80_121_5 : NatSpan (Cell row080 239804 2) 121 5 := by decide +kernel
private theorem c80_117_9 : NatSpan (Cell row080 239804 2) 117 9 := @natSpan_join (Cell row080 239804 2) 117 4 5 c80_117_4 c80_121_5
private theorem c80_108_18 : NatSpan (Cell row080 239804 2) 108 18 := @natSpan_join (Cell row080 239804 2) 108 9 9 c80_108_9 c80_117_9
private theorem c80_126_4 : NatSpan (Cell row080 239804 2) 126 4 := by decide +kernel
private theorem c80_130_5 : NatSpan (Cell row080 239804 2) 130 5 := by decide +kernel
private theorem c80_126_9 : NatSpan (Cell row080 239804 2) 126 9 := @natSpan_join (Cell row080 239804 2) 126 4 5 c80_126_4 c80_130_5
private theorem c80_135_5 : NatSpan (Cell row080 239804 2) 135 5 := by decide +kernel
private theorem c80_140_5 : NatSpan (Cell row080 239804 2) 140 5 := by decide +kernel
private theorem c80_135_10 : NatSpan (Cell row080 239804 2) 135 10 := @natSpan_join (Cell row080 239804 2) 135 5 5 c80_135_5 c80_140_5
private theorem c80_126_19 : NatSpan (Cell row080 239804 2) 126 19 := @natSpan_join (Cell row080 239804 2) 126 9 10 c80_126_9 c80_135_10
private theorem c80_108_37 : NatSpan (Cell row080 239804 2) 108 37 := @natSpan_join (Cell row080 239804 2) 108 18 19 c80_108_18 c80_126_19
private theorem c80_72_73 : NatSpan (Cell row080 239804 2) 72 73 := @natSpan_join (Cell row080 239804 2) 72 36 37 c80_72_36 c80_108_37
private theorem c80_0_145 : NatSpan (Cell row080 239804 2) 0 145 := @natSpan_join (Cell row080 239804 2) 0 72 73 c80_0_72 c80_72_73
theorem romRow080 : ∀ j : Fin 145, Cell row080 239804 2 j.val := natSpan_zero c80_0_145
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace L4
def caps : List Nat := [36, 36, 36, 36, 36, 36, 36, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
theorem header (b : Bool) : LayerHeader b 4 23 454 3814411267210776329190458860606108 187329551743988436302872625103226569988 := by cases b <;> decide +kernel

def d0 : Desc := ⟨78,232588,4,row078⟩
theorem d0_header (s : Bool) : Header s d0 ∧ Linked s 4 0 36 d0 := by cases s <;> decide +kernel
theorem d0_safe : SafeDesc d0 := by decide +kernel
theorem d0_cells (b : Bool) : Cells b d0 := by
  cases b
  · exact romRow078
  · exact signCells_of_verify d0 d0_safe romRow078
theorem d0_spec : d0.t.Spec (caps.drop 1) := row078_spec

def d1 : Desc := ⟨77,226652,4,row077⟩
theorem d1_header (s : Bool) : Header s d1 ∧ Linked s 4 1 36 d1 := by cases s <;> decide +kernel
theorem d1_safe : SafeDesc d1 := by decide +kernel
theorem d1_cells (b : Bool) : Cells b d1 := by
  cases b
  · exact romRow077
  · exact signCells_of_verify d1 d1_safe romRow077
theorem d1_spec : d1.t.Spec (caps.drop 2) := row077_spec

def d2 : Desc := ⟨76,221004,4,row076⟩
theorem d2_header (s : Bool) : Header s d2 ∧ Linked s 4 2 36 d2 := by cases s <;> decide +kernel
theorem d2_safe : SafeDesc d2 := by decide +kernel
theorem d2_cells (b : Bool) : Cells b d2 := by
  cases b
  · exact romRow076
  · exact signCells_of_verify d2 d2_safe romRow076
theorem d2_spec : d2.t.Spec (caps.drop 3) := row076_spec

def d3 : Desc := ⟨75,215644,4,row075⟩
theorem d3_header (s : Bool) : Header s d3 ∧ Linked s 4 3 36 d3 := by cases s <;> decide +kernel
theorem d3_safe : SafeDesc d3 := by decide +kernel
theorem d3_cells (b : Bool) : Cells b d3 := by
  cases b
  · exact romRow075
  · exact signCells_of_verify d3 d3_safe romRow075
theorem d3_spec : d3.t.Spec (caps.drop 4) := row075_spec

def d4 : Desc := ⟨74,211840,3,row074⟩
theorem d4_header (s : Bool) : Header s d4 ∧ Linked s 4 4 36 d4 := by cases s <;> decide +kernel
theorem d4_safe : SafeDesc d4 := by decide +kernel
theorem d4_cells (b : Bool) : Cells b d4 := by
  cases b
  · exact romRow074
  · exact signCells_of_verify d4 d4_safe romRow074
theorem d4_spec : d4.t.Spec (caps.drop 5) := row074_spec

def d5 : Desc := ⟨73,208252,3,row073⟩
theorem d5_header (s : Bool) : Header s d5 ∧ Linked s 4 5 36 d5 := by cases s <;> decide +kernel
theorem d5_safe : SafeDesc d5 := by decide +kernel
theorem d5_cells (b : Bool) : Cells b d5 := by
  cases b
  · exact romRow073
  · exact signCells_of_verify d5 d5_safe romRow073
theorem d5_spec : d5.t.Spec (caps.drop 6) := row073_spec

def d6 : Desc := ⟨72,204880,3,row072⟩
theorem d6_header (s : Bool) : Header s d6 ∧ Linked s 4 6 36 d6 := by cases s <;> decide +kernel
theorem d6_safe : SafeDesc d6 := by decide +kernel
theorem d6_cells (b : Bool) : Cells b d6 := by
  cases b
  · exact romRow072
  · exact signCells_of_verify d6 d6_safe romRow072
theorem d6_spec : d6.t.Spec (caps.drop 7) := row072_spec

def d7 : Desc := ⟨71,201724,3,row071⟩
theorem d7_header (s : Bool) : Header s d7 ∧ Linked s 4 7 35 d7 := by cases s <;> decide +kernel
theorem d7_safe : SafeDesc d7 := by decide +kernel
theorem d7_cells (b : Bool) : Cells b d7 := by
  cases b
  · exact romRow071
  · exact signCells_of_verify d7 d7_safe romRow071
theorem d7_spec : d7.t.Spec (caps.drop 8) := row071_spec

def d8 : Desc := ⟨70,198772,3,row070⟩
theorem d8_header (s : Bool) : Header s d8 ∧ Linked s 4 8 35 d8 := by cases s <;> decide +kernel
theorem d8_safe : SafeDesc d8 := by decide +kernel
theorem d8_cells (b : Bool) : Cells b d8 := by
  cases b
  · exact romRow070
  · exact signCells_of_verify d8 d8_safe romRow070
theorem d8_spec : d8.t.Spec (caps.drop 9) := row070_spec

def d9 : Desc := ⟨69,196036,3,row069⟩
theorem d9_header (s : Bool) : Header s d9 ∧ Linked s 4 9 35 d9 := by cases s <;> decide +kernel
theorem d9_safe : SafeDesc d9 := by decide +kernel
theorem d9_cells (b : Bool) : Cells b d9 := by
  cases b
  · exact romRow069
  · exact signCells_of_verify d9 d9_safe romRow069
theorem d9_spec : d9.t.Spec (caps.drop 10) := row069_spec

def d10 : Desc := ⟨68,194348,2,row068⟩
theorem d10_header (s : Bool) : Header s d10 ∧ Linked s 4 10 35 d10 := by cases s <;> decide +kernel
theorem d10_safe : SafeDesc d10 := by decide +kernel
theorem d10_cells (b : Bool) : Cells b d10 := by
  cases b
  · exact romRow068
  · exact signCells_of_verify d10 d10_safe romRow068
theorem d10_spec : d10.t.Spec (caps.drop 11) := row068_spec

def d11 : Desc := ⟨67,192804,2,row067⟩
theorem d11_header (s : Bool) : Header s d11 ∧ Linked s 4 11 35 d11 := by cases s <;> decide +kernel
theorem d11_safe : SafeDesc d11 := by decide +kernel
theorem d11_cells (b : Bool) : Cells b d11 := by
  cases b
  · exact romRow067
  · exact signCells_of_verify d11 d11_safe romRow067
theorem d11_spec : d11.t.Spec (caps.drop 12) := row067_spec

def d12 : Desc := ⟨66,191396,2,row066⟩
theorem d12_header (s : Bool) : Header s d12 ∧ Linked s 4 12 35 d12 := by cases s <;> decide +kernel
theorem d12_safe : SafeDesc d12 := by decide +kernel
theorem d12_cells (b : Bool) : Cells b d12 := by
  cases b
  · exact romRow066
  · exact signCells_of_verify d12 d12_safe romRow066
theorem d12_spec : d12.t.Spec (caps.drop 13) := row066_spec

def d13 : Desc := ⟨65,190132,2,row065⟩
theorem d13_header (s : Bool) : Header s d13 ∧ Linked s 4 13 35 d13 := by cases s <;> decide +kernel
theorem d13_safe : SafeDesc d13 := by decide +kernel
theorem d13_cells (b : Bool) : Cells b d13 := by
  cases b
  · exact romRow065
  · exact signCells_of_verify d13 d13_safe romRow065
theorem d13_spec : d13.t.Spec (caps.drop 14) := row065_spec

def d14 : Desc := ⟨64,189004,2,row064⟩
theorem d14_header (s : Bool) : Header s d14 ∧ Linked s 4 14 35 d14 := by cases s <;> decide +kernel
theorem d14_safe : SafeDesc d14 := by decide +kernel
theorem d14_cells (b : Bool) : Cells b d14 := by
  cases b
  · exact romRow064
  · exact signCells_of_verify d14 d14_safe romRow064
theorem d14_spec : d14.t.Spec (caps.drop 15) := row064_spec

def d15 : Desc := ⟨63,188020,2,row063⟩
theorem d15_header (s : Bool) : Header s d15 ∧ Linked s 4 15 35 d15 := by cases s <;> decide +kernel
theorem d15_safe : SafeDesc d15 := by decide +kernel
theorem d15_cells (b : Bool) : Cells b d15 := by
  cases b
  · exact romRow063
  · exact signCells_of_verify d15 d15_safe romRow063
theorem d15_spec : d15.t.Spec (caps.drop 16) := row063_spec

def d16 : Desc := ⟨62,187596,1,row062⟩
theorem d16_header (s : Bool) : Header s d16 ∧ Linked s 4 16 35 d16 := by cases s <;> decide +kernel
theorem d16_safe : SafeDesc d16 := by decide +kernel
theorem d16_cells (b : Bool) : Cells b d16 := by
  cases b
  · exact romRow062
  · exact signCells_of_verify d16 d16_safe romRow062
theorem d16_spec : d16.t.Spec (caps.drop 17) := row062_spec

def d17 : Desc := ⟨61,187244,1,row061⟩
theorem d17_header (s : Bool) : Header s d17 ∧ Linked s 4 17 35 d17 := by cases s <;> decide +kernel
theorem d17_safe : SafeDesc d17 := by decide +kernel
theorem d17_cells (b : Bool) : Cells b d17 := by
  cases b
  · exact romRow061
  · exact signCells_of_verify d17 d17_safe romRow061
theorem d17_spec : d17.t.Spec (caps.drop 18) := row061_spec

def d18 : Desc := ⟨60,186960,1,row060⟩
theorem d18_header (s : Bool) : Header s d18 ∧ Linked s 4 18 35 d18 := by cases s <;> decide +kernel
theorem d18_safe : SafeDesc d18 := by decide +kernel
theorem d18_cells (b : Bool) : Cells b d18 := by
  cases b
  · exact romRow060
  · exact signCells_of_verify d18 d18_safe romRow060
theorem d18_spec : d18.t.Spec (caps.drop 19) := row060_spec

def d19 : Desc := ⟨59,186748,1,row059⟩
theorem d19_header (s : Bool) : Header s d19 ∧ Linked s 4 19 35 d19 := by cases s <;> decide +kernel
theorem d19_safe : SafeDesc d19 := by decide +kernel
theorem d19_cells (b : Bool) : Cells b d19 := by
  cases b
  · exact romRow059
  · exact signCells_of_verify d19 d19_safe romRow059
theorem d19_spec : d19.t.Spec (caps.drop 20) := row059_spec

def d20 : Desc := ⟨58,186604,1,row058⟩
theorem d20_header (s : Bool) : Header s d20 ∧ Linked s 4 20 35 d20 := by cases s <;> decide +kernel
theorem d20_safe : SafeDesc d20 := by decide +kernel
theorem d20_cells (b : Bool) : Cells b d20 := by
  cases b
  · exact romRow058
  · exact signCells_of_verify d20 d20_safe romRow058
theorem d20_spec : d20.t.Spec (caps.drop 21) := row058_spec

def d21 : Desc := ⟨57,186532,1,row057⟩
theorem d21_header (s : Bool) : Header s d21 ∧ Linked s 4 21 35 d21 := by cases s <;> decide +kernel
theorem d21_safe : SafeDesc d21 := by decide +kernel
theorem d21_cells (b : Bool) : Cells b d21 := by
  cases b
  · exact romRow057
  · exact signCells_of_verify d21 d21_safe romRow057
theorem d21_spec : d21.t.Spec (caps.drop 22) := row057_spec

def d22 : Desc := ⟨0,0,1,row000⟩
theorem d22_header (s : Bool) : Header s d22 ∧ Linked s 4 22 35 d22 := by cases s <;> decide +kernel
theorem d22_safe : SafeDesc d22 := by decide +kernel
theorem d22_cells (b : Bool) : Cells b d22 := by
  cases b
  · exact romRow000
  · exact signCells_of_verify d22 d22_safe romRow000
theorem d22_spec : d22.t.Spec (caps.drop 23) := row000_spec
end L4
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end
