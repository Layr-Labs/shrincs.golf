import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R054
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows00
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows07
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows08
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows14
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows15
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows16
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows17

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c54_0_7 : NatSpan (Cell row054 162452 4) 0 7 := by decide +kernel
private theorem c54_7_7 : NatSpan (Cell row054 162452 4) 7 7 := by decide +kernel
private theorem c54_0_14 : NatSpan (Cell row054 162452 4) 0 14 := @natSpan_join (Cell row054 162452 4) 0 7 7 c54_0_7 c54_7_7
private theorem c54_14_7 : NatSpan (Cell row054 162452 4) 14 7 := by decide +kernel
private theorem c54_21_8 : NatSpan (Cell row054 162452 4) 21 8 := by decide +kernel
private theorem c54_14_15 : NatSpan (Cell row054 162452 4) 14 15 := @natSpan_join (Cell row054 162452 4) 14 7 8 c54_14_7 c54_21_8
private theorem c54_0_29 : NatSpan (Cell row054 162452 4) 0 29 := @natSpan_join (Cell row054 162452 4) 0 14 15 c54_0_14 c54_14_15
private theorem c54_29_7 : NatSpan (Cell row054 162452 4) 29 7 := by decide +kernel
private theorem c54_36_8 : NatSpan (Cell row054 162452 4) 36 8 := by decide +kernel
private theorem c54_29_15 : NatSpan (Cell row054 162452 4) 29 15 := @natSpan_join (Cell row054 162452 4) 29 7 8 c54_29_7 c54_36_8
private theorem c54_44_7 : NatSpan (Cell row054 162452 4) 44 7 := by decide +kernel
private theorem c54_51_8 : NatSpan (Cell row054 162452 4) 51 8 := by decide +kernel
private theorem c54_44_15 : NatSpan (Cell row054 162452 4) 44 15 := @natSpan_join (Cell row054 162452 4) 44 7 8 c54_44_7 c54_51_8
private theorem c54_29_30 : NatSpan (Cell row054 162452 4) 29 30 := @natSpan_join (Cell row054 162452 4) 29 15 15 c54_29_15 c54_44_15
private theorem c54_0_59 : NatSpan (Cell row054 162452 4) 0 59 := @natSpan_join (Cell row054 162452 4) 0 29 30 c54_0_29 c54_29_30
private theorem c54_59_7 : NatSpan (Cell row054 162452 4) 59 7 := by decide +kernel
private theorem c54_66_7 : NatSpan (Cell row054 162452 4) 66 7 := by decide +kernel
private theorem c54_59_14 : NatSpan (Cell row054 162452 4) 59 14 := @natSpan_join (Cell row054 162452 4) 59 7 7 c54_59_7 c54_66_7
private theorem c54_73_7 : NatSpan (Cell row054 162452 4) 73 7 := by decide +kernel
private theorem c54_80_8 : NatSpan (Cell row054 162452 4) 80 8 := by decide +kernel
private theorem c54_73_15 : NatSpan (Cell row054 162452 4) 73 15 := @natSpan_join (Cell row054 162452 4) 73 7 8 c54_73_7 c54_80_8
private theorem c54_59_29 : NatSpan (Cell row054 162452 4) 59 29 := @natSpan_join (Cell row054 162452 4) 59 14 15 c54_59_14 c54_73_15
private theorem c54_88_7 : NatSpan (Cell row054 162452 4) 88 7 := by decide +kernel
private theorem c54_95_8 : NatSpan (Cell row054 162452 4) 95 8 := by decide +kernel
private theorem c54_88_15 : NatSpan (Cell row054 162452 4) 88 15 := @natSpan_join (Cell row054 162452 4) 88 7 8 c54_88_7 c54_95_8
private theorem c54_103_7 : NatSpan (Cell row054 162452 4) 103 7 := by decide +kernel
private theorem c54_110_8 : NatSpan (Cell row054 162452 4) 110 8 := by decide +kernel
private theorem c54_103_15 : NatSpan (Cell row054 162452 4) 103 15 := @natSpan_join (Cell row054 162452 4) 103 7 8 c54_103_7 c54_110_8
private theorem c54_88_30 : NatSpan (Cell row054 162452 4) 88 30 := @natSpan_join (Cell row054 162452 4) 88 15 15 c54_88_15 c54_103_15
private theorem c54_59_59 : NatSpan (Cell row054 162452 4) 59 59 := @natSpan_join (Cell row054 162452 4) 59 29 30 c54_59_29 c54_88_30
private theorem c54_0_118 : NatSpan (Cell row054 162452 4) 0 118 := @natSpan_join (Cell row054 162452 4) 0 59 59 c54_0_59 c54_59_59
private theorem c54_118_7 : NatSpan (Cell row054 162452 4) 118 7 := by decide +kernel
private theorem c54_125_7 : NatSpan (Cell row054 162452 4) 125 7 := by decide +kernel
private theorem c54_118_14 : NatSpan (Cell row054 162452 4) 118 14 := @natSpan_join (Cell row054 162452 4) 118 7 7 c54_118_7 c54_125_7
private theorem c54_132_7 : NatSpan (Cell row054 162452 4) 132 7 := by decide +kernel
private theorem c54_139_8 : NatSpan (Cell row054 162452 4) 139 8 := by decide +kernel
private theorem c54_132_15 : NatSpan (Cell row054 162452 4) 132 15 := @natSpan_join (Cell row054 162452 4) 132 7 8 c54_132_7 c54_139_8
private theorem c54_118_29 : NatSpan (Cell row054 162452 4) 118 29 := @natSpan_join (Cell row054 162452 4) 118 14 15 c54_118_14 c54_132_15
private theorem c54_147_7 : NatSpan (Cell row054 162452 4) 147 7 := by decide +kernel
private theorem c54_154_8 : NatSpan (Cell row054 162452 4) 154 8 := by decide +kernel
private theorem c54_147_15 : NatSpan (Cell row054 162452 4) 147 15 := @natSpan_join (Cell row054 162452 4) 147 7 8 c54_147_7 c54_154_8
private theorem c54_162_7 : NatSpan (Cell row054 162452 4) 162 7 := by decide +kernel
private theorem c54_169_8 : NatSpan (Cell row054 162452 4) 169 8 := by decide +kernel
private theorem c54_162_15 : NatSpan (Cell row054 162452 4) 162 15 := @natSpan_join (Cell row054 162452 4) 162 7 8 c54_162_7 c54_169_8
private theorem c54_147_30 : NatSpan (Cell row054 162452 4) 147 30 := @natSpan_join (Cell row054 162452 4) 147 15 15 c54_147_15 c54_162_15
private theorem c54_118_59 : NatSpan (Cell row054 162452 4) 118 59 := @natSpan_join (Cell row054 162452 4) 118 29 30 c54_118_29 c54_147_30
private theorem c54_177_7 : NatSpan (Cell row054 162452 4) 177 7 := by decide +kernel
private theorem c54_184_8 : NatSpan (Cell row054 162452 4) 184 8 := by decide +kernel
private theorem c54_177_15 : NatSpan (Cell row054 162452 4) 177 15 := @natSpan_join (Cell row054 162452 4) 177 7 8 c54_177_7 c54_184_8
private theorem c54_192_7 : NatSpan (Cell row054 162452 4) 192 7 := by decide +kernel
private theorem c54_199_8 : NatSpan (Cell row054 162452 4) 199 8 := by decide +kernel
private theorem c54_192_15 : NatSpan (Cell row054 162452 4) 192 15 := @natSpan_join (Cell row054 162452 4) 192 7 8 c54_192_7 c54_199_8
private theorem c54_177_30 : NatSpan (Cell row054 162452 4) 177 30 := @natSpan_join (Cell row054 162452 4) 177 15 15 c54_177_15 c54_192_15
private theorem c54_207_7 : NatSpan (Cell row054 162452 4) 207 7 := by decide +kernel
private theorem c54_214_8 : NatSpan (Cell row054 162452 4) 214 8 := by decide +kernel
private theorem c54_207_15 : NatSpan (Cell row054 162452 4) 207 15 := @natSpan_join (Cell row054 162452 4) 207 7 8 c54_207_7 c54_214_8
private theorem c54_222_7 : NatSpan (Cell row054 162452 4) 222 7 := by decide +kernel
private theorem c54_229_8 : NatSpan (Cell row054 162452 4) 229 8 := by decide +kernel
private theorem c54_222_15 : NatSpan (Cell row054 162452 4) 222 15 := @natSpan_join (Cell row054 162452 4) 222 7 8 c54_222_7 c54_229_8
private theorem c54_207_30 : NatSpan (Cell row054 162452 4) 207 30 := @natSpan_join (Cell row054 162452 4) 207 15 15 c54_207_15 c54_222_15
private theorem c54_177_60 : NatSpan (Cell row054 162452 4) 177 60 := @natSpan_join (Cell row054 162452 4) 177 30 30 c54_177_30 c54_207_30
private theorem c54_118_119 : NatSpan (Cell row054 162452 4) 118 119 := @natSpan_join (Cell row054 162452 4) 118 59 60 c54_118_59 c54_177_60
private theorem c54_0_237 : NatSpan (Cell row054 162452 4) 0 237 := @natSpan_join (Cell row054 162452 4) 0 118 119 c54_0_118 c54_118_119
private theorem c54_237_7 : NatSpan (Cell row054 162452 4) 237 7 := by decide +kernel
private theorem c54_244_7 : NatSpan (Cell row054 162452 4) 244 7 := by decide +kernel
private theorem c54_237_14 : NatSpan (Cell row054 162452 4) 237 14 := @natSpan_join (Cell row054 162452 4) 237 7 7 c54_237_7 c54_244_7
private theorem c54_251_7 : NatSpan (Cell row054 162452 4) 251 7 := by decide +kernel
private theorem c54_258_8 : NatSpan (Cell row054 162452 4) 258 8 := by decide +kernel
private theorem c54_251_15 : NatSpan (Cell row054 162452 4) 251 15 := @natSpan_join (Cell row054 162452 4) 251 7 8 c54_251_7 c54_258_8
private theorem c54_237_29 : NatSpan (Cell row054 162452 4) 237 29 := @natSpan_join (Cell row054 162452 4) 237 14 15 c54_237_14 c54_251_15
private theorem c54_266_7 : NatSpan (Cell row054 162452 4) 266 7 := by decide +kernel
private theorem c54_273_8 : NatSpan (Cell row054 162452 4) 273 8 := by decide +kernel
private theorem c54_266_15 : NatSpan (Cell row054 162452 4) 266 15 := @natSpan_join (Cell row054 162452 4) 266 7 8 c54_266_7 c54_273_8
private theorem c54_281_7 : NatSpan (Cell row054 162452 4) 281 7 := by decide +kernel
private theorem c54_288_8 : NatSpan (Cell row054 162452 4) 288 8 := by decide +kernel
private theorem c54_281_15 : NatSpan (Cell row054 162452 4) 281 15 := @natSpan_join (Cell row054 162452 4) 281 7 8 c54_281_7 c54_288_8
private theorem c54_266_30 : NatSpan (Cell row054 162452 4) 266 30 := @natSpan_join (Cell row054 162452 4) 266 15 15 c54_266_15 c54_281_15
private theorem c54_237_59 : NatSpan (Cell row054 162452 4) 237 59 := @natSpan_join (Cell row054 162452 4) 237 29 30 c54_237_29 c54_266_30
private theorem c54_296_7 : NatSpan (Cell row054 162452 4) 296 7 := by decide +kernel
private theorem c54_303_8 : NatSpan (Cell row054 162452 4) 303 8 := by decide +kernel
private theorem c54_296_15 : NatSpan (Cell row054 162452 4) 296 15 := @natSpan_join (Cell row054 162452 4) 296 7 8 c54_296_7 c54_303_8
private theorem c54_311_7 : NatSpan (Cell row054 162452 4) 311 7 := by decide +kernel
private theorem c54_318_8 : NatSpan (Cell row054 162452 4) 318 8 := by decide +kernel
private theorem c54_311_15 : NatSpan (Cell row054 162452 4) 311 15 := @natSpan_join (Cell row054 162452 4) 311 7 8 c54_311_7 c54_318_8
private theorem c54_296_30 : NatSpan (Cell row054 162452 4) 296 30 := @natSpan_join (Cell row054 162452 4) 296 15 15 c54_296_15 c54_311_15
private theorem c54_326_7 : NatSpan (Cell row054 162452 4) 326 7 := by decide +kernel
private theorem c54_333_8 : NatSpan (Cell row054 162452 4) 333 8 := by decide +kernel
private theorem c54_326_15 : NatSpan (Cell row054 162452 4) 326 15 := @natSpan_join (Cell row054 162452 4) 326 7 8 c54_326_7 c54_333_8
private theorem c54_341_7 : NatSpan (Cell row054 162452 4) 341 7 := by decide +kernel
private theorem c54_348_8 : NatSpan (Cell row054 162452 4) 348 8 := by decide +kernel
private theorem c54_341_15 : NatSpan (Cell row054 162452 4) 341 15 := @natSpan_join (Cell row054 162452 4) 341 7 8 c54_341_7 c54_348_8
private theorem c54_326_30 : NatSpan (Cell row054 162452 4) 326 30 := @natSpan_join (Cell row054 162452 4) 326 15 15 c54_326_15 c54_341_15
private theorem c54_296_60 : NatSpan (Cell row054 162452 4) 296 60 := @natSpan_join (Cell row054 162452 4) 296 30 30 c54_296_30 c54_326_30
private theorem c54_237_119 : NatSpan (Cell row054 162452 4) 237 119 := @natSpan_join (Cell row054 162452 4) 237 59 60 c54_237_59 c54_296_60
private theorem c54_356_7 : NatSpan (Cell row054 162452 4) 356 7 := by decide +kernel
private theorem c54_363_7 : NatSpan (Cell row054 162452 4) 363 7 := by decide +kernel
private theorem c54_356_14 : NatSpan (Cell row054 162452 4) 356 14 := @natSpan_join (Cell row054 162452 4) 356 7 7 c54_356_7 c54_363_7
private theorem c54_370_7 : NatSpan (Cell row054 162452 4) 370 7 := by decide +kernel
private theorem c54_377_8 : NatSpan (Cell row054 162452 4) 377 8 := by decide +kernel
private theorem c54_370_15 : NatSpan (Cell row054 162452 4) 370 15 := @natSpan_join (Cell row054 162452 4) 370 7 8 c54_370_7 c54_377_8
private theorem c54_356_29 : NatSpan (Cell row054 162452 4) 356 29 := @natSpan_join (Cell row054 162452 4) 356 14 15 c54_356_14 c54_370_15
private theorem c54_385_7 : NatSpan (Cell row054 162452 4) 385 7 := by decide +kernel
private theorem c54_392_8 : NatSpan (Cell row054 162452 4) 392 8 := by decide +kernel
private theorem c54_385_15 : NatSpan (Cell row054 162452 4) 385 15 := @natSpan_join (Cell row054 162452 4) 385 7 8 c54_385_7 c54_392_8
private theorem c54_400_7 : NatSpan (Cell row054 162452 4) 400 7 := by decide +kernel
private theorem c54_407_8 : NatSpan (Cell row054 162452 4) 407 8 := by decide +kernel
private theorem c54_400_15 : NatSpan (Cell row054 162452 4) 400 15 := @natSpan_join (Cell row054 162452 4) 400 7 8 c54_400_7 c54_407_8
private theorem c54_385_30 : NatSpan (Cell row054 162452 4) 385 30 := @natSpan_join (Cell row054 162452 4) 385 15 15 c54_385_15 c54_400_15
private theorem c54_356_59 : NatSpan (Cell row054 162452 4) 356 59 := @natSpan_join (Cell row054 162452 4) 356 29 30 c54_356_29 c54_385_30
private theorem c54_415_7 : NatSpan (Cell row054 162452 4) 415 7 := by decide +kernel
private theorem c54_422_8 : NatSpan (Cell row054 162452 4) 422 8 := by decide +kernel
private theorem c54_415_15 : NatSpan (Cell row054 162452 4) 415 15 := @natSpan_join (Cell row054 162452 4) 415 7 8 c54_415_7 c54_422_8
private theorem c54_430_7 : NatSpan (Cell row054 162452 4) 430 7 := by decide +kernel
private theorem c54_437_8 : NatSpan (Cell row054 162452 4) 437 8 := by decide +kernel
private theorem c54_430_15 : NatSpan (Cell row054 162452 4) 430 15 := @natSpan_join (Cell row054 162452 4) 430 7 8 c54_430_7 c54_437_8
private theorem c54_415_30 : NatSpan (Cell row054 162452 4) 415 30 := @natSpan_join (Cell row054 162452 4) 415 15 15 c54_415_15 c54_430_15
private theorem c54_445_7 : NatSpan (Cell row054 162452 4) 445 7 := by decide +kernel
private theorem c54_452_8 : NatSpan (Cell row054 162452 4) 452 8 := by decide +kernel
private theorem c54_445_15 : NatSpan (Cell row054 162452 4) 445 15 := @natSpan_join (Cell row054 162452 4) 445 7 8 c54_445_7 c54_452_8
private theorem c54_460_7 : NatSpan (Cell row054 162452 4) 460 7 := by decide +kernel
private theorem c54_467_8 : NatSpan (Cell row054 162452 4) 467 8 := by decide +kernel
private theorem c54_460_15 : NatSpan (Cell row054 162452 4) 460 15 := @natSpan_join (Cell row054 162452 4) 460 7 8 c54_460_7 c54_467_8
private theorem c54_445_30 : NatSpan (Cell row054 162452 4) 445 30 := @natSpan_join (Cell row054 162452 4) 445 15 15 c54_445_15 c54_460_15
private theorem c54_415_60 : NatSpan (Cell row054 162452 4) 415 60 := @natSpan_join (Cell row054 162452 4) 415 30 30 c54_415_30 c54_445_30
private theorem c54_356_119 : NatSpan (Cell row054 162452 4) 356 119 := @natSpan_join (Cell row054 162452 4) 356 59 60 c54_356_59 c54_415_60
private theorem c54_237_238 : NatSpan (Cell row054 162452 4) 237 238 := @natSpan_join (Cell row054 162452 4) 237 119 119 c54_237_119 c54_356_119
private theorem c54_0_475 : NatSpan (Cell row054 162452 4) 0 475 := @natSpan_join (Cell row054 162452 4) 0 237 238 c54_0_237 c54_237_238
theorem romRow054 : ∀ j : Fin 475, Cell row054 162452 4 j.val := natSpan_zero c54_0_475
private theorem c55_0_7 : NatSpan (Cell row055 170052 4) 0 7 := by decide +kernel
private theorem c55_7_8 : NatSpan (Cell row055 170052 4) 7 8 := by decide +kernel
private theorem c55_0_15 : NatSpan (Cell row055 170052 4) 0 15 := @natSpan_join (Cell row055 170052 4) 0 7 8 c55_0_7 c55_7_8
private theorem c55_15_8 : NatSpan (Cell row055 170052 4) 15 8 := by decide +kernel
private theorem c55_23_8 : NatSpan (Cell row055 170052 4) 23 8 := by decide +kernel
private theorem c55_15_16 : NatSpan (Cell row055 170052 4) 15 16 := @natSpan_join (Cell row055 170052 4) 15 8 8 c55_15_8 c55_23_8
private theorem c55_0_31 : NatSpan (Cell row055 170052 4) 0 31 := @natSpan_join (Cell row055 170052 4) 0 15 16 c55_0_15 c55_15_16
private theorem c55_31_7 : NatSpan (Cell row055 170052 4) 31 7 := by decide +kernel
private theorem c55_38_8 : NatSpan (Cell row055 170052 4) 38 8 := by decide +kernel
private theorem c55_31_15 : NatSpan (Cell row055 170052 4) 31 15 := @natSpan_join (Cell row055 170052 4) 31 7 8 c55_31_7 c55_38_8
private theorem c55_46_8 : NatSpan (Cell row055 170052 4) 46 8 := by decide +kernel
private theorem c55_54_8 : NatSpan (Cell row055 170052 4) 54 8 := by decide +kernel
private theorem c55_46_16 : NatSpan (Cell row055 170052 4) 46 16 := @natSpan_join (Cell row055 170052 4) 46 8 8 c55_46_8 c55_54_8
private theorem c55_31_31 : NatSpan (Cell row055 170052 4) 31 31 := @natSpan_join (Cell row055 170052 4) 31 15 16 c55_31_15 c55_46_16
private theorem c55_0_62 : NatSpan (Cell row055 170052 4) 0 62 := @natSpan_join (Cell row055 170052 4) 0 31 31 c55_0_31 c55_31_31
private theorem c55_62_7 : NatSpan (Cell row055 170052 4) 62 7 := by decide +kernel
private theorem c55_69_8 : NatSpan (Cell row055 170052 4) 69 8 := by decide +kernel
private theorem c55_62_15 : NatSpan (Cell row055 170052 4) 62 15 := @natSpan_join (Cell row055 170052 4) 62 7 8 c55_62_7 c55_69_8
private theorem c55_77_8 : NatSpan (Cell row055 170052 4) 77 8 := by decide +kernel
private theorem c55_85_8 : NatSpan (Cell row055 170052 4) 85 8 := by decide +kernel
private theorem c55_77_16 : NatSpan (Cell row055 170052 4) 77 16 := @natSpan_join (Cell row055 170052 4) 77 8 8 c55_77_8 c55_85_8
private theorem c55_62_31 : NatSpan (Cell row055 170052 4) 62 31 := @natSpan_join (Cell row055 170052 4) 62 15 16 c55_62_15 c55_77_16
private theorem c55_93_8 : NatSpan (Cell row055 170052 4) 93 8 := by decide +kernel
private theorem c55_101_8 : NatSpan (Cell row055 170052 4) 101 8 := by decide +kernel
private theorem c55_93_16 : NatSpan (Cell row055 170052 4) 93 16 := @natSpan_join (Cell row055 170052 4) 93 8 8 c55_93_8 c55_101_8
private theorem c55_109_8 : NatSpan (Cell row055 170052 4) 109 8 := by decide +kernel
private theorem c55_117_8 : NatSpan (Cell row055 170052 4) 117 8 := by decide +kernel
private theorem c55_109_16 : NatSpan (Cell row055 170052 4) 109 16 := @natSpan_join (Cell row055 170052 4) 109 8 8 c55_109_8 c55_117_8
private theorem c55_93_32 : NatSpan (Cell row055 170052 4) 93 32 := @natSpan_join (Cell row055 170052 4) 93 16 16 c55_93_16 c55_109_16
private theorem c55_62_63 : NatSpan (Cell row055 170052 4) 62 63 := @natSpan_join (Cell row055 170052 4) 62 31 32 c55_62_31 c55_93_32
private theorem c55_0_125 : NatSpan (Cell row055 170052 4) 0 125 := @natSpan_join (Cell row055 170052 4) 0 62 63 c55_0_62 c55_62_63
private theorem c55_125_7 : NatSpan (Cell row055 170052 4) 125 7 := by decide +kernel
private theorem c55_132_8 : NatSpan (Cell row055 170052 4) 132 8 := by decide +kernel
private theorem c55_125_15 : NatSpan (Cell row055 170052 4) 125 15 := @natSpan_join (Cell row055 170052 4) 125 7 8 c55_125_7 c55_132_8
private theorem c55_140_8 : NatSpan (Cell row055 170052 4) 140 8 := by decide +kernel
private theorem c55_148_8 : NatSpan (Cell row055 170052 4) 148 8 := by decide +kernel
private theorem c55_140_16 : NatSpan (Cell row055 170052 4) 140 16 := @natSpan_join (Cell row055 170052 4) 140 8 8 c55_140_8 c55_148_8
private theorem c55_125_31 : NatSpan (Cell row055 170052 4) 125 31 := @natSpan_join (Cell row055 170052 4) 125 15 16 c55_125_15 c55_140_16
private theorem c55_156_8 : NatSpan (Cell row055 170052 4) 156 8 := by decide +kernel
private theorem c55_164_8 : NatSpan (Cell row055 170052 4) 164 8 := by decide +kernel
private theorem c55_156_16 : NatSpan (Cell row055 170052 4) 156 16 := @natSpan_join (Cell row055 170052 4) 156 8 8 c55_156_8 c55_164_8
private theorem c55_172_8 : NatSpan (Cell row055 170052 4) 172 8 := by decide +kernel
private theorem c55_180_8 : NatSpan (Cell row055 170052 4) 180 8 := by decide +kernel
private theorem c55_172_16 : NatSpan (Cell row055 170052 4) 172 16 := @natSpan_join (Cell row055 170052 4) 172 8 8 c55_172_8 c55_180_8
private theorem c55_156_32 : NatSpan (Cell row055 170052 4) 156 32 := @natSpan_join (Cell row055 170052 4) 156 16 16 c55_156_16 c55_172_16
private theorem c55_125_63 : NatSpan (Cell row055 170052 4) 125 63 := @natSpan_join (Cell row055 170052 4) 125 31 32 c55_125_31 c55_156_32
private theorem c55_188_7 : NatSpan (Cell row055 170052 4) 188 7 := by decide +kernel
private theorem c55_195_8 : NatSpan (Cell row055 170052 4) 195 8 := by decide +kernel
private theorem c55_188_15 : NatSpan (Cell row055 170052 4) 188 15 := @natSpan_join (Cell row055 170052 4) 188 7 8 c55_188_7 c55_195_8
private theorem c55_203_8 : NatSpan (Cell row055 170052 4) 203 8 := by decide +kernel
private theorem c55_211_8 : NatSpan (Cell row055 170052 4) 211 8 := by decide +kernel
private theorem c55_203_16 : NatSpan (Cell row055 170052 4) 203 16 := @natSpan_join (Cell row055 170052 4) 203 8 8 c55_203_8 c55_211_8
private theorem c55_188_31 : NatSpan (Cell row055 170052 4) 188 31 := @natSpan_join (Cell row055 170052 4) 188 15 16 c55_188_15 c55_203_16
private theorem c55_219_8 : NatSpan (Cell row055 170052 4) 219 8 := by decide +kernel
private theorem c55_227_8 : NatSpan (Cell row055 170052 4) 227 8 := by decide +kernel
private theorem c55_219_16 : NatSpan (Cell row055 170052 4) 219 16 := @natSpan_join (Cell row055 170052 4) 219 8 8 c55_219_8 c55_227_8
private theorem c55_235_8 : NatSpan (Cell row055 170052 4) 235 8 := by decide +kernel
private theorem c55_243_8 : NatSpan (Cell row055 170052 4) 243 8 := by decide +kernel
private theorem c55_235_16 : NatSpan (Cell row055 170052 4) 235 16 := @natSpan_join (Cell row055 170052 4) 235 8 8 c55_235_8 c55_243_8
private theorem c55_219_32 : NatSpan (Cell row055 170052 4) 219 32 := @natSpan_join (Cell row055 170052 4) 219 16 16 c55_219_16 c55_235_16
private theorem c55_188_63 : NatSpan (Cell row055 170052 4) 188 63 := @natSpan_join (Cell row055 170052 4) 188 31 32 c55_188_31 c55_219_32
private theorem c55_125_126 : NatSpan (Cell row055 170052 4) 125 126 := @natSpan_join (Cell row055 170052 4) 125 63 63 c55_125_63 c55_188_63
private theorem c55_0_251 : NatSpan (Cell row055 170052 4) 0 251 := @natSpan_join (Cell row055 170052 4) 0 125 126 c55_0_125 c55_125_126
private theorem c55_251_7 : NatSpan (Cell row055 170052 4) 251 7 := by decide +kernel
private theorem c55_258_8 : NatSpan (Cell row055 170052 4) 258 8 := by decide +kernel
private theorem c55_251_15 : NatSpan (Cell row055 170052 4) 251 15 := @natSpan_join (Cell row055 170052 4) 251 7 8 c55_251_7 c55_258_8
private theorem c55_266_8 : NatSpan (Cell row055 170052 4) 266 8 := by decide +kernel
private theorem c55_274_8 : NatSpan (Cell row055 170052 4) 274 8 := by decide +kernel
private theorem c55_266_16 : NatSpan (Cell row055 170052 4) 266 16 := @natSpan_join (Cell row055 170052 4) 266 8 8 c55_266_8 c55_274_8
private theorem c55_251_31 : NatSpan (Cell row055 170052 4) 251 31 := @natSpan_join (Cell row055 170052 4) 251 15 16 c55_251_15 c55_266_16
private theorem c55_282_7 : NatSpan (Cell row055 170052 4) 282 7 := by decide +kernel
private theorem c55_289_8 : NatSpan (Cell row055 170052 4) 289 8 := by decide +kernel
private theorem c55_282_15 : NatSpan (Cell row055 170052 4) 282 15 := @natSpan_join (Cell row055 170052 4) 282 7 8 c55_282_7 c55_289_8
private theorem c55_297_8 : NatSpan (Cell row055 170052 4) 297 8 := by decide +kernel
private theorem c55_305_8 : NatSpan (Cell row055 170052 4) 305 8 := by decide +kernel
private theorem c55_297_16 : NatSpan (Cell row055 170052 4) 297 16 := @natSpan_join (Cell row055 170052 4) 297 8 8 c55_297_8 c55_305_8
private theorem c55_282_31 : NatSpan (Cell row055 170052 4) 282 31 := @natSpan_join (Cell row055 170052 4) 282 15 16 c55_282_15 c55_297_16
private theorem c55_251_62 : NatSpan (Cell row055 170052 4) 251 62 := @natSpan_join (Cell row055 170052 4) 251 31 31 c55_251_31 c55_282_31
private theorem c55_313_7 : NatSpan (Cell row055 170052 4) 313 7 := by decide +kernel
private theorem c55_320_8 : NatSpan (Cell row055 170052 4) 320 8 := by decide +kernel
private theorem c55_313_15 : NatSpan (Cell row055 170052 4) 313 15 := @natSpan_join (Cell row055 170052 4) 313 7 8 c55_313_7 c55_320_8
private theorem c55_328_8 : NatSpan (Cell row055 170052 4) 328 8 := by decide +kernel
private theorem c55_336_8 : NatSpan (Cell row055 170052 4) 336 8 := by decide +kernel
private theorem c55_328_16 : NatSpan (Cell row055 170052 4) 328 16 := @natSpan_join (Cell row055 170052 4) 328 8 8 c55_328_8 c55_336_8
private theorem c55_313_31 : NatSpan (Cell row055 170052 4) 313 31 := @natSpan_join (Cell row055 170052 4) 313 15 16 c55_313_15 c55_328_16
private theorem c55_344_8 : NatSpan (Cell row055 170052 4) 344 8 := by decide +kernel
private theorem c55_352_8 : NatSpan (Cell row055 170052 4) 352 8 := by decide +kernel
private theorem c55_344_16 : NatSpan (Cell row055 170052 4) 344 16 := @natSpan_join (Cell row055 170052 4) 344 8 8 c55_344_8 c55_352_8
private theorem c55_360_8 : NatSpan (Cell row055 170052 4) 360 8 := by decide +kernel
private theorem c55_368_8 : NatSpan (Cell row055 170052 4) 368 8 := by decide +kernel
private theorem c55_360_16 : NatSpan (Cell row055 170052 4) 360 16 := @natSpan_join (Cell row055 170052 4) 360 8 8 c55_360_8 c55_368_8
private theorem c55_344_32 : NatSpan (Cell row055 170052 4) 344 32 := @natSpan_join (Cell row055 170052 4) 344 16 16 c55_344_16 c55_360_16
private theorem c55_313_63 : NatSpan (Cell row055 170052 4) 313 63 := @natSpan_join (Cell row055 170052 4) 313 31 32 c55_313_31 c55_344_32
private theorem c55_251_125 : NatSpan (Cell row055 170052 4) 251 125 := @natSpan_join (Cell row055 170052 4) 251 62 63 c55_251_62 c55_313_63
private theorem c55_376_7 : NatSpan (Cell row055 170052 4) 376 7 := by decide +kernel
private theorem c55_383_8 : NatSpan (Cell row055 170052 4) 383 8 := by decide +kernel
private theorem c55_376_15 : NatSpan (Cell row055 170052 4) 376 15 := @natSpan_join (Cell row055 170052 4) 376 7 8 c55_376_7 c55_383_8
private theorem c55_391_8 : NatSpan (Cell row055 170052 4) 391 8 := by decide +kernel
private theorem c55_399_8 : NatSpan (Cell row055 170052 4) 399 8 := by decide +kernel
private theorem c55_391_16 : NatSpan (Cell row055 170052 4) 391 16 := @natSpan_join (Cell row055 170052 4) 391 8 8 c55_391_8 c55_399_8
private theorem c55_376_31 : NatSpan (Cell row055 170052 4) 376 31 := @natSpan_join (Cell row055 170052 4) 376 15 16 c55_376_15 c55_391_16
private theorem c55_407_8 : NatSpan (Cell row055 170052 4) 407 8 := by decide +kernel
private theorem c55_415_8 : NatSpan (Cell row055 170052 4) 415 8 := by decide +kernel
private theorem c55_407_16 : NatSpan (Cell row055 170052 4) 407 16 := @natSpan_join (Cell row055 170052 4) 407 8 8 c55_407_8 c55_415_8
private theorem c55_423_8 : NatSpan (Cell row055 170052 4) 423 8 := by decide +kernel
private theorem c55_431_8 : NatSpan (Cell row055 170052 4) 431 8 := by decide +kernel
private theorem c55_423_16 : NatSpan (Cell row055 170052 4) 423 16 := @natSpan_join (Cell row055 170052 4) 423 8 8 c55_423_8 c55_431_8
private theorem c55_407_32 : NatSpan (Cell row055 170052 4) 407 32 := @natSpan_join (Cell row055 170052 4) 407 16 16 c55_407_16 c55_423_16
private theorem c55_376_63 : NatSpan (Cell row055 170052 4) 376 63 := @natSpan_join (Cell row055 170052 4) 376 31 32 c55_376_31 c55_407_32
private theorem c55_439_7 : NatSpan (Cell row055 170052 4) 439 7 := by decide +kernel
private theorem c55_446_8 : NatSpan (Cell row055 170052 4) 446 8 := by decide +kernel
private theorem c55_439_15 : NatSpan (Cell row055 170052 4) 439 15 := @natSpan_join (Cell row055 170052 4) 439 7 8 c55_439_7 c55_446_8
private theorem c55_454_8 : NatSpan (Cell row055 170052 4) 454 8 := by decide +kernel
private theorem c55_462_8 : NatSpan (Cell row055 170052 4) 462 8 := by decide +kernel
private theorem c55_454_16 : NatSpan (Cell row055 170052 4) 454 16 := @natSpan_join (Cell row055 170052 4) 454 8 8 c55_454_8 c55_462_8
private theorem c55_439_31 : NatSpan (Cell row055 170052 4) 439 31 := @natSpan_join (Cell row055 170052 4) 439 15 16 c55_439_15 c55_454_16
private theorem c55_470_8 : NatSpan (Cell row055 170052 4) 470 8 := by decide +kernel
private theorem c55_478_8 : NatSpan (Cell row055 170052 4) 478 8 := by decide +kernel
private theorem c55_470_16 : NatSpan (Cell row055 170052 4) 470 16 := @natSpan_join (Cell row055 170052 4) 470 8 8 c55_470_8 c55_478_8
private theorem c55_486_8 : NatSpan (Cell row055 170052 4) 486 8 := by decide +kernel
private theorem c55_494_8 : NatSpan (Cell row055 170052 4) 494 8 := by decide +kernel
private theorem c55_486_16 : NatSpan (Cell row055 170052 4) 486 16 := @natSpan_join (Cell row055 170052 4) 486 8 8 c55_486_8 c55_494_8
private theorem c55_470_32 : NatSpan (Cell row055 170052 4) 470 32 := @natSpan_join (Cell row055 170052 4) 470 16 16 c55_470_16 c55_486_16
private theorem c55_439_63 : NatSpan (Cell row055 170052 4) 439 63 := @natSpan_join (Cell row055 170052 4) 439 31 32 c55_439_31 c55_470_32
private theorem c55_376_126 : NatSpan (Cell row055 170052 4) 376 126 := @natSpan_join (Cell row055 170052 4) 376 63 63 c55_376_63 c55_439_63
private theorem c55_251_251 : NatSpan (Cell row055 170052 4) 251 251 := @natSpan_join (Cell row055 170052 4) 251 125 126 c55_251_125 c55_376_126
private theorem c55_0_502 : NatSpan (Cell row055 170052 4) 0 502 := @natSpan_join (Cell row055 170052 4) 0 251 251 c55_0_251 c55_251_251
theorem romRow055 : ∀ j : Fin 502, Cell row055 170052 4 j.val := natSpan_zero c55_0_502
private theorem c56_0_8 : NatSpan (Cell row056 178084 4) 0 8 := by decide +kernel
private theorem c56_8_8 : NatSpan (Cell row056 178084 4) 8 8 := by decide +kernel
private theorem c56_0_16 : NatSpan (Cell row056 178084 4) 0 16 := @natSpan_join (Cell row056 178084 4) 0 8 8 c56_0_8 c56_8_8
private theorem c56_16_8 : NatSpan (Cell row056 178084 4) 16 8 := by decide +kernel
private theorem c56_24_4 : NatSpan (Cell row056 178084 4) 24 4 := by decide +kernel
private theorem c56_28_5 : NatSpan (Cell row056 178084 4) 28 5 := by decide +kernel
private theorem c56_24_9 : NatSpan (Cell row056 178084 4) 24 9 := @natSpan_join (Cell row056 178084 4) 24 4 5 c56_24_4 c56_28_5
private theorem c56_16_17 : NatSpan (Cell row056 178084 4) 16 17 := @natSpan_join (Cell row056 178084 4) 16 8 9 c56_16_8 c56_24_9
private theorem c56_0_33 : NatSpan (Cell row056 178084 4) 0 33 := @natSpan_join (Cell row056 178084 4) 0 16 17 c56_0_16 c56_16_17
private theorem c56_33_8 : NatSpan (Cell row056 178084 4) 33 8 := by decide +kernel
private theorem c56_41_8 : NatSpan (Cell row056 178084 4) 41 8 := by decide +kernel
private theorem c56_33_16 : NatSpan (Cell row056 178084 4) 33 16 := @natSpan_join (Cell row056 178084 4) 33 8 8 c56_33_8 c56_41_8
private theorem c56_49_8 : NatSpan (Cell row056 178084 4) 49 8 := by decide +kernel
private theorem c56_57_4 : NatSpan (Cell row056 178084 4) 57 4 := by decide +kernel
private theorem c56_61_5 : NatSpan (Cell row056 178084 4) 61 5 := by decide +kernel
private theorem c56_57_9 : NatSpan (Cell row056 178084 4) 57 9 := @natSpan_join (Cell row056 178084 4) 57 4 5 c56_57_4 c56_61_5
private theorem c56_49_17 : NatSpan (Cell row056 178084 4) 49 17 := @natSpan_join (Cell row056 178084 4) 49 8 9 c56_49_8 c56_57_9
private theorem c56_33_33 : NatSpan (Cell row056 178084 4) 33 33 := @natSpan_join (Cell row056 178084 4) 33 16 17 c56_33_16 c56_49_17
private theorem c56_0_66 : NatSpan (Cell row056 178084 4) 0 66 := @natSpan_join (Cell row056 178084 4) 0 33 33 c56_0_33 c56_33_33
private theorem c56_66_8 : NatSpan (Cell row056 178084 4) 66 8 := by decide +kernel
private theorem c56_74_8 : NatSpan (Cell row056 178084 4) 74 8 := by decide +kernel
private theorem c56_66_16 : NatSpan (Cell row056 178084 4) 66 16 := @natSpan_join (Cell row056 178084 4) 66 8 8 c56_66_8 c56_74_8
private theorem c56_82_8 : NatSpan (Cell row056 178084 4) 82 8 := by decide +kernel
private theorem c56_90_4 : NatSpan (Cell row056 178084 4) 90 4 := by decide +kernel
private theorem c56_94_5 : NatSpan (Cell row056 178084 4) 94 5 := by decide +kernel
private theorem c56_90_9 : NatSpan (Cell row056 178084 4) 90 9 := @natSpan_join (Cell row056 178084 4) 90 4 5 c56_90_4 c56_94_5
private theorem c56_82_17 : NatSpan (Cell row056 178084 4) 82 17 := @natSpan_join (Cell row056 178084 4) 82 8 9 c56_82_8 c56_90_9
private theorem c56_66_33 : NatSpan (Cell row056 178084 4) 66 33 := @natSpan_join (Cell row056 178084 4) 66 16 17 c56_66_16 c56_82_17
private theorem c56_99_8 : NatSpan (Cell row056 178084 4) 99 8 := by decide +kernel
private theorem c56_107_8 : NatSpan (Cell row056 178084 4) 107 8 := by decide +kernel
private theorem c56_99_16 : NatSpan (Cell row056 178084 4) 99 16 := @natSpan_join (Cell row056 178084 4) 99 8 8 c56_99_8 c56_107_8
private theorem c56_115_8 : NatSpan (Cell row056 178084 4) 115 8 := by decide +kernel
private theorem c56_123_4 : NatSpan (Cell row056 178084 4) 123 4 := by decide +kernel
private theorem c56_127_5 : NatSpan (Cell row056 178084 4) 127 5 := by decide +kernel
private theorem c56_123_9 : NatSpan (Cell row056 178084 4) 123 9 := @natSpan_join (Cell row056 178084 4) 123 4 5 c56_123_4 c56_127_5
private theorem c56_115_17 : NatSpan (Cell row056 178084 4) 115 17 := @natSpan_join (Cell row056 178084 4) 115 8 9 c56_115_8 c56_123_9
private theorem c56_99_33 : NatSpan (Cell row056 178084 4) 99 33 := @natSpan_join (Cell row056 178084 4) 99 16 17 c56_99_16 c56_115_17
private theorem c56_66_66 : NatSpan (Cell row056 178084 4) 66 66 := @natSpan_join (Cell row056 178084 4) 66 33 33 c56_66_33 c56_99_33
private theorem c56_0_132 : NatSpan (Cell row056 178084 4) 0 132 := @natSpan_join (Cell row056 178084 4) 0 66 66 c56_0_66 c56_66_66
private theorem c56_132_8 : NatSpan (Cell row056 178084 4) 132 8 := by decide +kernel
private theorem c56_140_8 : NatSpan (Cell row056 178084 4) 140 8 := by decide +kernel
private theorem c56_132_16 : NatSpan (Cell row056 178084 4) 132 16 := @natSpan_join (Cell row056 178084 4) 132 8 8 c56_132_8 c56_140_8
private theorem c56_148_8 : NatSpan (Cell row056 178084 4) 148 8 := by decide +kernel
private theorem c56_156_4 : NatSpan (Cell row056 178084 4) 156 4 := by decide +kernel
private theorem c56_160_5 : NatSpan (Cell row056 178084 4) 160 5 := by decide +kernel
private theorem c56_156_9 : NatSpan (Cell row056 178084 4) 156 9 := @natSpan_join (Cell row056 178084 4) 156 4 5 c56_156_4 c56_160_5
private theorem c56_148_17 : NatSpan (Cell row056 178084 4) 148 17 := @natSpan_join (Cell row056 178084 4) 148 8 9 c56_148_8 c56_156_9
private theorem c56_132_33 : NatSpan (Cell row056 178084 4) 132 33 := @natSpan_join (Cell row056 178084 4) 132 16 17 c56_132_16 c56_148_17
private theorem c56_165_8 : NatSpan (Cell row056 178084 4) 165 8 := by decide +kernel
private theorem c56_173_8 : NatSpan (Cell row056 178084 4) 173 8 := by decide +kernel
private theorem c56_165_16 : NatSpan (Cell row056 178084 4) 165 16 := @natSpan_join (Cell row056 178084 4) 165 8 8 c56_165_8 c56_173_8
private theorem c56_181_8 : NatSpan (Cell row056 178084 4) 181 8 := by decide +kernel
private theorem c56_189_4 : NatSpan (Cell row056 178084 4) 189 4 := by decide +kernel
private theorem c56_193_5 : NatSpan (Cell row056 178084 4) 193 5 := by decide +kernel
private theorem c56_189_9 : NatSpan (Cell row056 178084 4) 189 9 := @natSpan_join (Cell row056 178084 4) 189 4 5 c56_189_4 c56_193_5
private theorem c56_181_17 : NatSpan (Cell row056 178084 4) 181 17 := @natSpan_join (Cell row056 178084 4) 181 8 9 c56_181_8 c56_189_9
private theorem c56_165_33 : NatSpan (Cell row056 178084 4) 165 33 := @natSpan_join (Cell row056 178084 4) 165 16 17 c56_165_16 c56_181_17
private theorem c56_132_66 : NatSpan (Cell row056 178084 4) 132 66 := @natSpan_join (Cell row056 178084 4) 132 33 33 c56_132_33 c56_165_33
private theorem c56_198_8 : NatSpan (Cell row056 178084 4) 198 8 := by decide +kernel
private theorem c56_206_8 : NatSpan (Cell row056 178084 4) 206 8 := by decide +kernel
private theorem c56_198_16 : NatSpan (Cell row056 178084 4) 198 16 := @natSpan_join (Cell row056 178084 4) 198 8 8 c56_198_8 c56_206_8
private theorem c56_214_8 : NatSpan (Cell row056 178084 4) 214 8 := by decide +kernel
private theorem c56_222_4 : NatSpan (Cell row056 178084 4) 222 4 := by decide +kernel
private theorem c56_226_5 : NatSpan (Cell row056 178084 4) 226 5 := by decide +kernel
private theorem c56_222_9 : NatSpan (Cell row056 178084 4) 222 9 := @natSpan_join (Cell row056 178084 4) 222 4 5 c56_222_4 c56_226_5
private theorem c56_214_17 : NatSpan (Cell row056 178084 4) 214 17 := @natSpan_join (Cell row056 178084 4) 214 8 9 c56_214_8 c56_222_9
private theorem c56_198_33 : NatSpan (Cell row056 178084 4) 198 33 := @natSpan_join (Cell row056 178084 4) 198 16 17 c56_198_16 c56_214_17
private theorem c56_231_8 : NatSpan (Cell row056 178084 4) 231 8 := by decide +kernel
private theorem c56_239_8 : NatSpan (Cell row056 178084 4) 239 8 := by decide +kernel
private theorem c56_231_16 : NatSpan (Cell row056 178084 4) 231 16 := @natSpan_join (Cell row056 178084 4) 231 8 8 c56_231_8 c56_239_8
private theorem c56_247_8 : NatSpan (Cell row056 178084 4) 247 8 := by decide +kernel
private theorem c56_255_4 : NatSpan (Cell row056 178084 4) 255 4 := by decide +kernel
private theorem c56_259_5 : NatSpan (Cell row056 178084 4) 259 5 := by decide +kernel
private theorem c56_255_9 : NatSpan (Cell row056 178084 4) 255 9 := @natSpan_join (Cell row056 178084 4) 255 4 5 c56_255_4 c56_259_5
private theorem c56_247_17 : NatSpan (Cell row056 178084 4) 247 17 := @natSpan_join (Cell row056 178084 4) 247 8 9 c56_247_8 c56_255_9
private theorem c56_231_33 : NatSpan (Cell row056 178084 4) 231 33 := @natSpan_join (Cell row056 178084 4) 231 16 17 c56_231_16 c56_247_17
private theorem c56_198_66 : NatSpan (Cell row056 178084 4) 198 66 := @natSpan_join (Cell row056 178084 4) 198 33 33 c56_198_33 c56_231_33
private theorem c56_132_132 : NatSpan (Cell row056 178084 4) 132 132 := @natSpan_join (Cell row056 178084 4) 132 66 66 c56_132_66 c56_198_66
private theorem c56_0_264 : NatSpan (Cell row056 178084 4) 0 264 := @natSpan_join (Cell row056 178084 4) 0 132 132 c56_0_132 c56_132_132
private theorem c56_264_8 : NatSpan (Cell row056 178084 4) 264 8 := by decide +kernel
private theorem c56_272_8 : NatSpan (Cell row056 178084 4) 272 8 := by decide +kernel
private theorem c56_264_16 : NatSpan (Cell row056 178084 4) 264 16 := @natSpan_join (Cell row056 178084 4) 264 8 8 c56_264_8 c56_272_8
private theorem c56_280_8 : NatSpan (Cell row056 178084 4) 280 8 := by decide +kernel
private theorem c56_288_4 : NatSpan (Cell row056 178084 4) 288 4 := by decide +kernel
private theorem c56_292_5 : NatSpan (Cell row056 178084 4) 292 5 := by decide +kernel
private theorem c56_288_9 : NatSpan (Cell row056 178084 4) 288 9 := @natSpan_join (Cell row056 178084 4) 288 4 5 c56_288_4 c56_292_5
private theorem c56_280_17 : NatSpan (Cell row056 178084 4) 280 17 := @natSpan_join (Cell row056 178084 4) 280 8 9 c56_280_8 c56_288_9
private theorem c56_264_33 : NatSpan (Cell row056 178084 4) 264 33 := @natSpan_join (Cell row056 178084 4) 264 16 17 c56_264_16 c56_280_17
private theorem c56_297_8 : NatSpan (Cell row056 178084 4) 297 8 := by decide +kernel
private theorem c56_305_8 : NatSpan (Cell row056 178084 4) 305 8 := by decide +kernel
private theorem c56_297_16 : NatSpan (Cell row056 178084 4) 297 16 := @natSpan_join (Cell row056 178084 4) 297 8 8 c56_297_8 c56_305_8
private theorem c56_313_8 : NatSpan (Cell row056 178084 4) 313 8 := by decide +kernel
private theorem c56_321_4 : NatSpan (Cell row056 178084 4) 321 4 := by decide +kernel
private theorem c56_325_5 : NatSpan (Cell row056 178084 4) 325 5 := by decide +kernel
private theorem c56_321_9 : NatSpan (Cell row056 178084 4) 321 9 := @natSpan_join (Cell row056 178084 4) 321 4 5 c56_321_4 c56_325_5
private theorem c56_313_17 : NatSpan (Cell row056 178084 4) 313 17 := @natSpan_join (Cell row056 178084 4) 313 8 9 c56_313_8 c56_321_9
private theorem c56_297_33 : NatSpan (Cell row056 178084 4) 297 33 := @natSpan_join (Cell row056 178084 4) 297 16 17 c56_297_16 c56_313_17
private theorem c56_264_66 : NatSpan (Cell row056 178084 4) 264 66 := @natSpan_join (Cell row056 178084 4) 264 33 33 c56_264_33 c56_297_33
private theorem c56_330_8 : NatSpan (Cell row056 178084 4) 330 8 := by decide +kernel
private theorem c56_338_8 : NatSpan (Cell row056 178084 4) 338 8 := by decide +kernel
private theorem c56_330_16 : NatSpan (Cell row056 178084 4) 330 16 := @natSpan_join (Cell row056 178084 4) 330 8 8 c56_330_8 c56_338_8
private theorem c56_346_8 : NatSpan (Cell row056 178084 4) 346 8 := by decide +kernel
private theorem c56_354_4 : NatSpan (Cell row056 178084 4) 354 4 := by decide +kernel
private theorem c56_358_5 : NatSpan (Cell row056 178084 4) 358 5 := by decide +kernel
private theorem c56_354_9 : NatSpan (Cell row056 178084 4) 354 9 := @natSpan_join (Cell row056 178084 4) 354 4 5 c56_354_4 c56_358_5
private theorem c56_346_17 : NatSpan (Cell row056 178084 4) 346 17 := @natSpan_join (Cell row056 178084 4) 346 8 9 c56_346_8 c56_354_9
private theorem c56_330_33 : NatSpan (Cell row056 178084 4) 330 33 := @natSpan_join (Cell row056 178084 4) 330 16 17 c56_330_16 c56_346_17
private theorem c56_363_8 : NatSpan (Cell row056 178084 4) 363 8 := by decide +kernel
private theorem c56_371_8 : NatSpan (Cell row056 178084 4) 371 8 := by decide +kernel
private theorem c56_363_16 : NatSpan (Cell row056 178084 4) 363 16 := @natSpan_join (Cell row056 178084 4) 363 8 8 c56_363_8 c56_371_8
private theorem c56_379_8 : NatSpan (Cell row056 178084 4) 379 8 := by decide +kernel
private theorem c56_387_4 : NatSpan (Cell row056 178084 4) 387 4 := by decide +kernel
private theorem c56_391_5 : NatSpan (Cell row056 178084 4) 391 5 := by decide +kernel
private theorem c56_387_9 : NatSpan (Cell row056 178084 4) 387 9 := @natSpan_join (Cell row056 178084 4) 387 4 5 c56_387_4 c56_391_5
private theorem c56_379_17 : NatSpan (Cell row056 178084 4) 379 17 := @natSpan_join (Cell row056 178084 4) 379 8 9 c56_379_8 c56_387_9
private theorem c56_363_33 : NatSpan (Cell row056 178084 4) 363 33 := @natSpan_join (Cell row056 178084 4) 363 16 17 c56_363_16 c56_379_17
private theorem c56_330_66 : NatSpan (Cell row056 178084 4) 330 66 := @natSpan_join (Cell row056 178084 4) 330 33 33 c56_330_33 c56_363_33
private theorem c56_264_132 : NatSpan (Cell row056 178084 4) 264 132 := @natSpan_join (Cell row056 178084 4) 264 66 66 c56_264_66 c56_330_66
private theorem c56_396_8 : NatSpan (Cell row056 178084 4) 396 8 := by decide +kernel
private theorem c56_404_8 : NatSpan (Cell row056 178084 4) 404 8 := by decide +kernel
private theorem c56_396_16 : NatSpan (Cell row056 178084 4) 396 16 := @natSpan_join (Cell row056 178084 4) 396 8 8 c56_396_8 c56_404_8
private theorem c56_412_8 : NatSpan (Cell row056 178084 4) 412 8 := by decide +kernel
private theorem c56_420_4 : NatSpan (Cell row056 178084 4) 420 4 := by decide +kernel
private theorem c56_424_5 : NatSpan (Cell row056 178084 4) 424 5 := by decide +kernel
private theorem c56_420_9 : NatSpan (Cell row056 178084 4) 420 9 := @natSpan_join (Cell row056 178084 4) 420 4 5 c56_420_4 c56_424_5
private theorem c56_412_17 : NatSpan (Cell row056 178084 4) 412 17 := @natSpan_join (Cell row056 178084 4) 412 8 9 c56_412_8 c56_420_9
private theorem c56_396_33 : NatSpan (Cell row056 178084 4) 396 33 := @natSpan_join (Cell row056 178084 4) 396 16 17 c56_396_16 c56_412_17
private theorem c56_429_8 : NatSpan (Cell row056 178084 4) 429 8 := by decide +kernel
private theorem c56_437_8 : NatSpan (Cell row056 178084 4) 437 8 := by decide +kernel
private theorem c56_429_16 : NatSpan (Cell row056 178084 4) 429 16 := @natSpan_join (Cell row056 178084 4) 429 8 8 c56_429_8 c56_437_8
private theorem c56_445_8 : NatSpan (Cell row056 178084 4) 445 8 := by decide +kernel
private theorem c56_453_4 : NatSpan (Cell row056 178084 4) 453 4 := by decide +kernel
private theorem c56_457_5 : NatSpan (Cell row056 178084 4) 457 5 := by decide +kernel
private theorem c56_453_9 : NatSpan (Cell row056 178084 4) 453 9 := @natSpan_join (Cell row056 178084 4) 453 4 5 c56_453_4 c56_457_5
private theorem c56_445_17 : NatSpan (Cell row056 178084 4) 445 17 := @natSpan_join (Cell row056 178084 4) 445 8 9 c56_445_8 c56_453_9
private theorem c56_429_33 : NatSpan (Cell row056 178084 4) 429 33 := @natSpan_join (Cell row056 178084 4) 429 16 17 c56_429_16 c56_445_17
private theorem c56_396_66 : NatSpan (Cell row056 178084 4) 396 66 := @natSpan_join (Cell row056 178084 4) 396 33 33 c56_396_33 c56_429_33
private theorem c56_462_8 : NatSpan (Cell row056 178084 4) 462 8 := by decide +kernel
private theorem c56_470_8 : NatSpan (Cell row056 178084 4) 470 8 := by decide +kernel
private theorem c56_462_16 : NatSpan (Cell row056 178084 4) 462 16 := @natSpan_join (Cell row056 178084 4) 462 8 8 c56_462_8 c56_470_8
private theorem c56_478_8 : NatSpan (Cell row056 178084 4) 478 8 := by decide +kernel
private theorem c56_486_4 : NatSpan (Cell row056 178084 4) 486 4 := by decide +kernel
private theorem c56_490_5 : NatSpan (Cell row056 178084 4) 490 5 := by decide +kernel
private theorem c56_486_9 : NatSpan (Cell row056 178084 4) 486 9 := @natSpan_join (Cell row056 178084 4) 486 4 5 c56_486_4 c56_490_5
private theorem c56_478_17 : NatSpan (Cell row056 178084 4) 478 17 := @natSpan_join (Cell row056 178084 4) 478 8 9 c56_478_8 c56_486_9
private theorem c56_462_33 : NatSpan (Cell row056 178084 4) 462 33 := @natSpan_join (Cell row056 178084 4) 462 16 17 c56_462_16 c56_478_17
private theorem c56_495_8 : NatSpan (Cell row056 178084 4) 495 8 := by decide +kernel
private theorem c56_503_8 : NatSpan (Cell row056 178084 4) 503 8 := by decide +kernel
private theorem c56_495_16 : NatSpan (Cell row056 178084 4) 495 16 := @natSpan_join (Cell row056 178084 4) 495 8 8 c56_495_8 c56_503_8
private theorem c56_511_8 : NatSpan (Cell row056 178084 4) 511 8 := by decide +kernel
private theorem c56_519_4 : NatSpan (Cell row056 178084 4) 519 4 := by decide +kernel
private theorem c56_523_5 : NatSpan (Cell row056 178084 4) 523 5 := by decide +kernel
private theorem c56_519_9 : NatSpan (Cell row056 178084 4) 519 9 := @natSpan_join (Cell row056 178084 4) 519 4 5 c56_519_4 c56_523_5
private theorem c56_511_17 : NatSpan (Cell row056 178084 4) 511 17 := @natSpan_join (Cell row056 178084 4) 511 8 9 c56_511_8 c56_519_9
private theorem c56_495_33 : NatSpan (Cell row056 178084 4) 495 33 := @natSpan_join (Cell row056 178084 4) 495 16 17 c56_495_16 c56_511_17
private theorem c56_462_66 : NatSpan (Cell row056 178084 4) 462 66 := @natSpan_join (Cell row056 178084 4) 462 33 33 c56_462_33 c56_495_33
private theorem c56_396_132 : NatSpan (Cell row056 178084 4) 396 132 := @natSpan_join (Cell row056 178084 4) 396 66 66 c56_396_66 c56_462_66
private theorem c56_264_264 : NatSpan (Cell row056 178084 4) 264 264 := @natSpan_join (Cell row056 178084 4) 264 132 132 c56_264_132 c56_396_132
private theorem c56_0_528 : NatSpan (Cell row056 178084 4) 0 528 := @natSpan_join (Cell row056 178084 4) 0 264 264 c56_0_264 c56_264_264
theorem romRow056 : ∀ j : Fin 528, Cell row056 178084 4 j.val := natSpan_zero c56_0_528
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace L3
def caps : List Nat := [53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 52, 52, 52, 52, 52]
theorem header (b : Bool) : LayerHeader b 3 21 653 4708368718770033967667469472429254 187331866213703341471585607899542728898 := by cases b <;> decide +kernel

def d0 : Desc := ⟨56,178084,4,row056⟩
theorem d0_header (s : Bool) : Header s d0 ∧ Linked s 3 0 53 d0 := by cases s <;> decide +kernel
theorem d0_safe : SafeDesc d0 := by decide +kernel
theorem d0_cells (b : Bool) : Cells b d0 := by
  cases b
  · exact romRow056
  · exact signCells_of_verify d0 d0_safe romRow056
theorem d0_spec : d0.t.Spec (caps.drop 1) := row056_spec

def d1 : Desc := ⟨55,170052,4,row055⟩
theorem d1_header (s : Bool) : Header s d1 ∧ Linked s 3 1 53 d1 := by cases s <;> decide +kernel
theorem d1_safe : SafeDesc d1 := by decide +kernel
theorem d1_cells (b : Bool) : Cells b d1 := by
  cases b
  · exact romRow055
  · exact signCells_of_verify d1 d1_safe romRow055
theorem d1_spec : d1.t.Spec (caps.drop 2) := row055_spec

def d2 : Desc := ⟨54,162452,4,row054⟩
theorem d2_header (s : Bool) : Header s d2 ∧ Linked s 3 2 53 d2 := by cases s <;> decide +kernel
theorem d2_safe : SafeDesc d2 := by decide +kernel
theorem d2_cells (b : Bool) : Cells b d2 := by
  cases b
  · exact romRow054
  · exact signCells_of_verify d2 d2_safe romRow054
theorem d2_spec : d2.t.Spec (caps.drop 3) := row054_spec

def d3 : Desc := ⟨53,155268,4,row053⟩
theorem d3_header (s : Bool) : Header s d3 ∧ Linked s 3 3 53 d3 := by cases s <;> decide +kernel
theorem d3_safe : SafeDesc d3 := by decide +kernel
theorem d3_cells (b : Bool) : Cells b d3 := by
  cases b
  · exact romRow053
  · exact signCells_of_verify d3 d3_safe romRow053
theorem d3_spec : d3.t.Spec (caps.drop 4) := row053_spec

def d4 : Desc := ⟨52,150204,3,row052⟩
theorem d4_header (s : Bool) : Header s d4 ∧ Linked s 3 4 53 d4 := by cases s <;> decide +kernel
theorem d4_safe : SafeDesc d4 := by decide +kernel
theorem d4_cells (b : Bool) : Cells b d4 := by
  cases b
  · exact romRow052
  · exact signCells_of_verify d4 d4_safe romRow052
theorem d4_spec : d4.t.Spec (caps.drop 5) := row052_spec

def d5 : Desc := ⟨51,145452,3,row051⟩
theorem d5_header (s : Bool) : Header s d5 ∧ Linked s 3 5 53 d5 := by cases s <;> decide +kernel
theorem d5_safe : SafeDesc d5 := by decide +kernel
theorem d5_cells (b : Bool) : Cells b d5 := by
  cases b
  · exact romRow051
  · exact signCells_of_verify d5 d5_safe romRow051
theorem d5_spec : d5.t.Spec (caps.drop 6) := row051_spec

def d6 : Desc := ⟨50,141024,3,row050⟩
theorem d6_header (s : Bool) : Header s d6 ∧ Linked s 3 6 53 d6 := by cases s <;> decide +kernel
theorem d6_safe : SafeDesc d6 := by decide +kernel
theorem d6_cells (b : Bool) : Cells b d6 := by
  cases b
  · exact romRow050
  · exact signCells_of_verify d6 d6_safe romRow050
theorem d6_spec : d6.t.Spec (caps.drop 7) := row050_spec

def d7 : Desc := ⟨49,136908,3,row049⟩
theorem d7_header (s : Bool) : Header s d7 ∧ Linked s 3 7 53 d7 := by cases s <;> decide +kernel
theorem d7_safe : SafeDesc d7 := by decide +kernel
theorem d7_cells (b : Bool) : Cells b d7 := by
  cases b
  · exact romRow049
  · exact signCells_of_verify d7 d7_safe romRow049
theorem d7_spec : d7.t.Spec (caps.drop 8) := row049_spec

def d8 : Desc := ⟨48,133116,3,row048⟩
theorem d8_header (s : Bool) : Header s d8 ∧ Linked s 3 8 53 d8 := by cases s <;> decide +kernel
theorem d8_safe : SafeDesc d8 := by decide +kernel
theorem d8_cells (b : Bool) : Cells b d8 := by
  cases b
  · exact romRow048
  · exact signCells_of_verify d8 d8_safe romRow048
theorem d8_spec : d8.t.Spec (caps.drop 9) := row048_spec

def d9 : Desc := ⟨47,130796,2,row047⟩
theorem d9_header (s : Bool) : Header s d9 ∧ Linked s 3 9 53 d9 := by cases s <;> decide +kernel
theorem d9_safe : SafeDesc d9 := by decide +kernel
theorem d9_cells (b : Bool) : Cells b d9 := by
  cases b
  · exact romRow047
  · exact signCells_of_verify d9 d9_safe romRow047
theorem d9_spec : d9.t.Spec (caps.drop 10) := row047_spec

def d10 : Desc := ⟨46,128692,2,row046⟩
theorem d10_header (s : Bool) : Header s d10 ∧ Linked s 3 10 53 d10 := by cases s <;> decide +kernel
theorem d10_safe : SafeDesc d10 := by decide +kernel
theorem d10_cells (b : Bool) : Cells b d10 := by
  cases b
  · exact romRow046
  · exact signCells_of_verify d10 d10_safe romRow046
theorem d10_spec : d10.t.Spec (caps.drop 11) := row046_spec

def d11 : Desc := ⟨45,126796,2,row045⟩
theorem d11_header (s : Bool) : Header s d11 ∧ Linked s 3 11 53 d11 := by cases s <;> decide +kernel
theorem d11_safe : SafeDesc d11 := by decide +kernel
theorem d11_cells (b : Bool) : Cells b d11 := by
  cases b
  · exact romRow045
  · exact signCells_of_verify d11 d11_safe romRow045
theorem d11_spec : d11.t.Spec (caps.drop 12) := row045_spec

def d12 : Desc := ⟨44,125116,2,row044⟩
theorem d12_header (s : Bool) : Header s d12 ∧ Linked s 3 12 53 d12 := by cases s <;> decide +kernel
theorem d12_safe : SafeDesc d12 := by decide +kernel
theorem d12_cells (b : Bool) : Cells b d12 := by
  cases b
  · exact romRow044
  · exact signCells_of_verify d12 d12_safe romRow044
theorem d12_spec : d12.t.Spec (caps.drop 13) := row044_spec

def d13 : Desc := ⟨43,123644,2,row043⟩
theorem d13_header (s : Bool) : Header s d13 ∧ Linked s 3 13 53 d13 := by cases s <;> decide +kernel
theorem d13_safe : SafeDesc d13 := by decide +kernel
theorem d13_cells (b : Bool) : Cells b d13 := by
  cases b
  · exact romRow043
  · exact signCells_of_verify d13 d13_safe romRow043
theorem d13_spec : d13.t.Spec (caps.drop 14) := row043_spec

def d14 : Desc := ⟨42,122388,2,row042⟩
theorem d14_header (s : Bool) : Header s d14 ∧ Linked s 3 14 53 d14 := by cases s <;> decide +kernel
theorem d14_safe : SafeDesc d14 := by decide +kernel
theorem d14_cells (b : Bool) : Cells b d14 := by
  cases b
  · exact romRow042
  · exact signCells_of_verify d14 d14_safe romRow042
theorem d14_spec : d14.t.Spec (caps.drop 15) := row042_spec

def d15 : Desc := ⟨26,58460,1,row026⟩
theorem d15_header (s : Bool) : Header s d15 ∧ Linked s 3 15 53 d15 := by cases s <;> decide +kernel
theorem d15_safe : SafeDesc d15 := by decide +kernel
theorem d15_cells (b : Bool) : Cells b d15 := by
  cases b
  · exact romRow026
  · exact signCells_of_verify d15 d15_safe romRow026
theorem d15_spec : d15.t.Spec (caps.drop 16) := row026_spec

def d16 : Desc := ⟨25,58040,1,row025⟩
theorem d16_header (s : Bool) : Header s d16 ∧ Linked s 3 16 52 d16 := by cases s <;> decide +kernel
theorem d16_safe : SafeDesc d16 := by decide +kernel
theorem d16_cells (b : Bool) : Cells b d16 := by
  cases b
  · exact romRow025
  · exact signCells_of_verify d16 d16_safe romRow025
theorem d16_spec : d16.t.Spec (caps.drop 17) := row025_spec

def d17 : Desc := ⟨24,57724,1,row024⟩
theorem d17_header (s : Bool) : Header s d17 ∧ Linked s 3 17 52 d17 := by cases s <;> decide +kernel
theorem d17_safe : SafeDesc d17 := by decide +kernel
theorem d17_cells (b : Bool) : Cells b d17 := by
  cases b
  · exact romRow024
  · exact signCells_of_verify d17 d17_safe romRow024
theorem d17_spec : d17.t.Spec (caps.drop 18) := row024_spec

def d18 : Desc := ⟨23,57512,1,row023⟩
theorem d18_header (s : Bool) : Header s d18 ∧ Linked s 3 18 52 d18 := by cases s <;> decide +kernel
theorem d18_safe : SafeDesc d18 := by decide +kernel
theorem d18_cells (b : Bool) : Cells b d18 := by
  cases b
  · exact romRow023
  · exact signCells_of_verify d18 d18_safe romRow023
theorem d18_spec : d18.t.Spec (caps.drop 19) := row023_spec

def d19 : Desc := ⟨22,57404,1,row022⟩
theorem d19_header (s : Bool) : Header s d19 ∧ Linked s 3 19 52 d19 := by cases s <;> decide +kernel
theorem d19_safe : SafeDesc d19 := by decide +kernel
theorem d19_cells (b : Bool) : Cells b d19 := by
  cases b
  · exact romRow022
  · exact signCells_of_verify d19 d19_safe romRow022
theorem d19_spec : d19.t.Spec (caps.drop 20) := row022_spec

def d20 : Desc := ⟨0,0,1,row000⟩
theorem d20_header (s : Bool) : Header s d20 ∧ Linked s 3 20 52 d20 := by cases s <;> decide +kernel
theorem d20_safe : SafeDesc d20 := by decide +kernel
theorem d20_cells (b : Bool) : Cells b d20 := by
  cases b
  · exact romRow000
  · exact signCells_of_verify d20 d20_safe romRow000
theorem d20_spec : d20.t.Spec (caps.drop 21) := row000_spec
end L3
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end
