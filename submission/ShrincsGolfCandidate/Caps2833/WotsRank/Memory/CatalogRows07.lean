import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R021
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows00
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows01
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows02
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows03
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows04
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows05
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows06

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c21_0_6 : NatSpan (Cell row021 50396 4) 0 6 := by decide +kernel
private theorem c21_6_7 : NatSpan (Cell row021 50396 4) 6 7 := by decide +kernel
private theorem c21_0_13 : NatSpan (Cell row021 50396 4) 0 13 := @natSpan_join (Cell row021 50396 4) 0 6 7 c21_0_6 c21_6_7
private theorem c21_13_7 : NatSpan (Cell row021 50396 4) 13 7 := by decide +kernel
private theorem c21_20_7 : NatSpan (Cell row021 50396 4) 20 7 := by decide +kernel
private theorem c21_13_14 : NatSpan (Cell row021 50396 4) 13 14 := @natSpan_join (Cell row021 50396 4) 13 7 7 c21_13_7 c21_20_7
private theorem c21_0_27 : NatSpan (Cell row021 50396 4) 0 27 := @natSpan_join (Cell row021 50396 4) 0 13 14 c21_0_13 c21_13_14
private theorem c21_27_6 : NatSpan (Cell row021 50396 4) 27 6 := by decide +kernel
private theorem c21_33_7 : NatSpan (Cell row021 50396 4) 33 7 := by decide +kernel
private theorem c21_27_13 : NatSpan (Cell row021 50396 4) 27 13 := @natSpan_join (Cell row021 50396 4) 27 6 7 c21_27_6 c21_33_7
private theorem c21_40_7 : NatSpan (Cell row021 50396 4) 40 7 := by decide +kernel
private theorem c21_47_7 : NatSpan (Cell row021 50396 4) 47 7 := by decide +kernel
private theorem c21_40_14 : NatSpan (Cell row021 50396 4) 40 14 := @natSpan_join (Cell row021 50396 4) 40 7 7 c21_40_7 c21_47_7
private theorem c21_27_27 : NatSpan (Cell row021 50396 4) 27 27 := @natSpan_join (Cell row021 50396 4) 27 13 14 c21_27_13 c21_40_14
private theorem c21_0_54 : NatSpan (Cell row021 50396 4) 0 54 := @natSpan_join (Cell row021 50396 4) 0 27 27 c21_0_27 c21_27_27
private theorem c21_54_6 : NatSpan (Cell row021 50396 4) 54 6 := by decide +kernel
private theorem c21_60_7 : NatSpan (Cell row021 50396 4) 60 7 := by decide +kernel
private theorem c21_54_13 : NatSpan (Cell row021 50396 4) 54 13 := @natSpan_join (Cell row021 50396 4) 54 6 7 c21_54_6 c21_60_7
private theorem c21_67_7 : NatSpan (Cell row021 50396 4) 67 7 := by decide +kernel
private theorem c21_74_7 : NatSpan (Cell row021 50396 4) 74 7 := by decide +kernel
private theorem c21_67_14 : NatSpan (Cell row021 50396 4) 67 14 := @natSpan_join (Cell row021 50396 4) 67 7 7 c21_67_7 c21_74_7
private theorem c21_54_27 : NatSpan (Cell row021 50396 4) 54 27 := @natSpan_join (Cell row021 50396 4) 54 13 14 c21_54_13 c21_67_14
private theorem c21_81_7 : NatSpan (Cell row021 50396 4) 81 7 := by decide +kernel
private theorem c21_88_7 : NatSpan (Cell row021 50396 4) 88 7 := by decide +kernel
private theorem c21_81_14 : NatSpan (Cell row021 50396 4) 81 14 := @natSpan_join (Cell row021 50396 4) 81 7 7 c21_81_7 c21_88_7
private theorem c21_95_7 : NatSpan (Cell row021 50396 4) 95 7 := by decide +kernel
private theorem c21_102_7 : NatSpan (Cell row021 50396 4) 102 7 := by decide +kernel
private theorem c21_95_14 : NatSpan (Cell row021 50396 4) 95 14 := @natSpan_join (Cell row021 50396 4) 95 7 7 c21_95_7 c21_102_7
private theorem c21_81_28 : NatSpan (Cell row021 50396 4) 81 28 := @natSpan_join (Cell row021 50396 4) 81 14 14 c21_81_14 c21_95_14
private theorem c21_54_55 : NatSpan (Cell row021 50396 4) 54 55 := @natSpan_join (Cell row021 50396 4) 54 27 28 c21_54_27 c21_81_28
private theorem c21_0_109 : NatSpan (Cell row021 50396 4) 0 109 := @natSpan_join (Cell row021 50396 4) 0 54 55 c21_0_54 c21_54_55
private theorem c21_109_6 : NatSpan (Cell row021 50396 4) 109 6 := by decide +kernel
private theorem c21_115_7 : NatSpan (Cell row021 50396 4) 115 7 := by decide +kernel
private theorem c21_109_13 : NatSpan (Cell row021 50396 4) 109 13 := @natSpan_join (Cell row021 50396 4) 109 6 7 c21_109_6 c21_115_7
private theorem c21_122_7 : NatSpan (Cell row021 50396 4) 122 7 := by decide +kernel
private theorem c21_129_7 : NatSpan (Cell row021 50396 4) 129 7 := by decide +kernel
private theorem c21_122_14 : NatSpan (Cell row021 50396 4) 122 14 := @natSpan_join (Cell row021 50396 4) 122 7 7 c21_122_7 c21_129_7
private theorem c21_109_27 : NatSpan (Cell row021 50396 4) 109 27 := @natSpan_join (Cell row021 50396 4) 109 13 14 c21_109_13 c21_122_14
private theorem c21_136_7 : NatSpan (Cell row021 50396 4) 136 7 := by decide +kernel
private theorem c21_143_7 : NatSpan (Cell row021 50396 4) 143 7 := by decide +kernel
private theorem c21_136_14 : NatSpan (Cell row021 50396 4) 136 14 := @natSpan_join (Cell row021 50396 4) 136 7 7 c21_136_7 c21_143_7
private theorem c21_150_7 : NatSpan (Cell row021 50396 4) 150 7 := by decide +kernel
private theorem c21_157_7 : NatSpan (Cell row021 50396 4) 157 7 := by decide +kernel
private theorem c21_150_14 : NatSpan (Cell row021 50396 4) 150 14 := @natSpan_join (Cell row021 50396 4) 150 7 7 c21_150_7 c21_157_7
private theorem c21_136_28 : NatSpan (Cell row021 50396 4) 136 28 := @natSpan_join (Cell row021 50396 4) 136 14 14 c21_136_14 c21_150_14
private theorem c21_109_55 : NatSpan (Cell row021 50396 4) 109 55 := @natSpan_join (Cell row021 50396 4) 109 27 28 c21_109_27 c21_136_28
private theorem c21_164_6 : NatSpan (Cell row021 50396 4) 164 6 := by decide +kernel
private theorem c21_170_7 : NatSpan (Cell row021 50396 4) 170 7 := by decide +kernel
private theorem c21_164_13 : NatSpan (Cell row021 50396 4) 164 13 := @natSpan_join (Cell row021 50396 4) 164 6 7 c21_164_6 c21_170_7
private theorem c21_177_7 : NatSpan (Cell row021 50396 4) 177 7 := by decide +kernel
private theorem c21_184_7 : NatSpan (Cell row021 50396 4) 184 7 := by decide +kernel
private theorem c21_177_14 : NatSpan (Cell row021 50396 4) 177 14 := @natSpan_join (Cell row021 50396 4) 177 7 7 c21_177_7 c21_184_7
private theorem c21_164_27 : NatSpan (Cell row021 50396 4) 164 27 := @natSpan_join (Cell row021 50396 4) 164 13 14 c21_164_13 c21_177_14
private theorem c21_191_7 : NatSpan (Cell row021 50396 4) 191 7 := by decide +kernel
private theorem c21_198_7 : NatSpan (Cell row021 50396 4) 198 7 := by decide +kernel
private theorem c21_191_14 : NatSpan (Cell row021 50396 4) 191 14 := @natSpan_join (Cell row021 50396 4) 191 7 7 c21_191_7 c21_198_7
private theorem c21_205_7 : NatSpan (Cell row021 50396 4) 205 7 := by decide +kernel
private theorem c21_212_7 : NatSpan (Cell row021 50396 4) 212 7 := by decide +kernel
private theorem c21_205_14 : NatSpan (Cell row021 50396 4) 205 14 := @natSpan_join (Cell row021 50396 4) 205 7 7 c21_205_7 c21_212_7
private theorem c21_191_28 : NatSpan (Cell row021 50396 4) 191 28 := @natSpan_join (Cell row021 50396 4) 191 14 14 c21_191_14 c21_205_14
private theorem c21_164_55 : NatSpan (Cell row021 50396 4) 164 55 := @natSpan_join (Cell row021 50396 4) 164 27 28 c21_164_27 c21_191_28
private theorem c21_109_110 : NatSpan (Cell row021 50396 4) 109 110 := @natSpan_join (Cell row021 50396 4) 109 55 55 c21_109_55 c21_164_55
private theorem c21_0_219 : NatSpan (Cell row021 50396 4) 0 219 := @natSpan_join (Cell row021 50396 4) 0 109 110 c21_0_109 c21_109_110
private theorem c21_219_6 : NatSpan (Cell row021 50396 4) 219 6 := by decide +kernel
private theorem c21_225_7 : NatSpan (Cell row021 50396 4) 225 7 := by decide +kernel
private theorem c21_219_13 : NatSpan (Cell row021 50396 4) 219 13 := @natSpan_join (Cell row021 50396 4) 219 6 7 c21_219_6 c21_225_7
private theorem c21_232_7 : NatSpan (Cell row021 50396 4) 232 7 := by decide +kernel
private theorem c21_239_7 : NatSpan (Cell row021 50396 4) 239 7 := by decide +kernel
private theorem c21_232_14 : NatSpan (Cell row021 50396 4) 232 14 := @natSpan_join (Cell row021 50396 4) 232 7 7 c21_232_7 c21_239_7
private theorem c21_219_27 : NatSpan (Cell row021 50396 4) 219 27 := @natSpan_join (Cell row021 50396 4) 219 13 14 c21_219_13 c21_232_14
private theorem c21_246_6 : NatSpan (Cell row021 50396 4) 246 6 := by decide +kernel
private theorem c21_252_7 : NatSpan (Cell row021 50396 4) 252 7 := by decide +kernel
private theorem c21_246_13 : NatSpan (Cell row021 50396 4) 246 13 := @natSpan_join (Cell row021 50396 4) 246 6 7 c21_246_6 c21_252_7
private theorem c21_259_7 : NatSpan (Cell row021 50396 4) 259 7 := by decide +kernel
private theorem c21_266_7 : NatSpan (Cell row021 50396 4) 266 7 := by decide +kernel
private theorem c21_259_14 : NatSpan (Cell row021 50396 4) 259 14 := @natSpan_join (Cell row021 50396 4) 259 7 7 c21_259_7 c21_266_7
private theorem c21_246_27 : NatSpan (Cell row021 50396 4) 246 27 := @natSpan_join (Cell row021 50396 4) 246 13 14 c21_246_13 c21_259_14
private theorem c21_219_54 : NatSpan (Cell row021 50396 4) 219 54 := @natSpan_join (Cell row021 50396 4) 219 27 27 c21_219_27 c21_246_27
private theorem c21_273_6 : NatSpan (Cell row021 50396 4) 273 6 := by decide +kernel
private theorem c21_279_7 : NatSpan (Cell row021 50396 4) 279 7 := by decide +kernel
private theorem c21_273_13 : NatSpan (Cell row021 50396 4) 273 13 := @natSpan_join (Cell row021 50396 4) 273 6 7 c21_273_6 c21_279_7
private theorem c21_286_7 : NatSpan (Cell row021 50396 4) 286 7 := by decide +kernel
private theorem c21_293_7 : NatSpan (Cell row021 50396 4) 293 7 := by decide +kernel
private theorem c21_286_14 : NatSpan (Cell row021 50396 4) 286 14 := @natSpan_join (Cell row021 50396 4) 286 7 7 c21_286_7 c21_293_7
private theorem c21_273_27 : NatSpan (Cell row021 50396 4) 273 27 := @natSpan_join (Cell row021 50396 4) 273 13 14 c21_273_13 c21_286_14
private theorem c21_300_7 : NatSpan (Cell row021 50396 4) 300 7 := by decide +kernel
private theorem c21_307_7 : NatSpan (Cell row021 50396 4) 307 7 := by decide +kernel
private theorem c21_300_14 : NatSpan (Cell row021 50396 4) 300 14 := @natSpan_join (Cell row021 50396 4) 300 7 7 c21_300_7 c21_307_7
private theorem c21_314_7 : NatSpan (Cell row021 50396 4) 314 7 := by decide +kernel
private theorem c21_321_7 : NatSpan (Cell row021 50396 4) 321 7 := by decide +kernel
private theorem c21_314_14 : NatSpan (Cell row021 50396 4) 314 14 := @natSpan_join (Cell row021 50396 4) 314 7 7 c21_314_7 c21_321_7
private theorem c21_300_28 : NatSpan (Cell row021 50396 4) 300 28 := @natSpan_join (Cell row021 50396 4) 300 14 14 c21_300_14 c21_314_14
private theorem c21_273_55 : NatSpan (Cell row021 50396 4) 273 55 := @natSpan_join (Cell row021 50396 4) 273 27 28 c21_273_27 c21_300_28
private theorem c21_219_109 : NatSpan (Cell row021 50396 4) 219 109 := @natSpan_join (Cell row021 50396 4) 219 54 55 c21_219_54 c21_273_55
private theorem c21_328_6 : NatSpan (Cell row021 50396 4) 328 6 := by decide +kernel
private theorem c21_334_7 : NatSpan (Cell row021 50396 4) 334 7 := by decide +kernel
private theorem c21_328_13 : NatSpan (Cell row021 50396 4) 328 13 := @natSpan_join (Cell row021 50396 4) 328 6 7 c21_328_6 c21_334_7
private theorem c21_341_7 : NatSpan (Cell row021 50396 4) 341 7 := by decide +kernel
private theorem c21_348_7 : NatSpan (Cell row021 50396 4) 348 7 := by decide +kernel
private theorem c21_341_14 : NatSpan (Cell row021 50396 4) 341 14 := @natSpan_join (Cell row021 50396 4) 341 7 7 c21_341_7 c21_348_7
private theorem c21_328_27 : NatSpan (Cell row021 50396 4) 328 27 := @natSpan_join (Cell row021 50396 4) 328 13 14 c21_328_13 c21_341_14
private theorem c21_355_7 : NatSpan (Cell row021 50396 4) 355 7 := by decide +kernel
private theorem c21_362_7 : NatSpan (Cell row021 50396 4) 362 7 := by decide +kernel
private theorem c21_355_14 : NatSpan (Cell row021 50396 4) 355 14 := @natSpan_join (Cell row021 50396 4) 355 7 7 c21_355_7 c21_362_7
private theorem c21_369_7 : NatSpan (Cell row021 50396 4) 369 7 := by decide +kernel
private theorem c21_376_7 : NatSpan (Cell row021 50396 4) 376 7 := by decide +kernel
private theorem c21_369_14 : NatSpan (Cell row021 50396 4) 369 14 := @natSpan_join (Cell row021 50396 4) 369 7 7 c21_369_7 c21_376_7
private theorem c21_355_28 : NatSpan (Cell row021 50396 4) 355 28 := @natSpan_join (Cell row021 50396 4) 355 14 14 c21_355_14 c21_369_14
private theorem c21_328_55 : NatSpan (Cell row021 50396 4) 328 55 := @natSpan_join (Cell row021 50396 4) 328 27 28 c21_328_27 c21_355_28
private theorem c21_383_6 : NatSpan (Cell row021 50396 4) 383 6 := by decide +kernel
private theorem c21_389_7 : NatSpan (Cell row021 50396 4) 389 7 := by decide +kernel
private theorem c21_383_13 : NatSpan (Cell row021 50396 4) 383 13 := @natSpan_join (Cell row021 50396 4) 383 6 7 c21_383_6 c21_389_7
private theorem c21_396_7 : NatSpan (Cell row021 50396 4) 396 7 := by decide +kernel
private theorem c21_403_7 : NatSpan (Cell row021 50396 4) 403 7 := by decide +kernel
private theorem c21_396_14 : NatSpan (Cell row021 50396 4) 396 14 := @natSpan_join (Cell row021 50396 4) 396 7 7 c21_396_7 c21_403_7
private theorem c21_383_27 : NatSpan (Cell row021 50396 4) 383 27 := @natSpan_join (Cell row021 50396 4) 383 13 14 c21_383_13 c21_396_14
private theorem c21_410_7 : NatSpan (Cell row021 50396 4) 410 7 := by decide +kernel
private theorem c21_417_7 : NatSpan (Cell row021 50396 4) 417 7 := by decide +kernel
private theorem c21_410_14 : NatSpan (Cell row021 50396 4) 410 14 := @natSpan_join (Cell row021 50396 4) 410 7 7 c21_410_7 c21_417_7
private theorem c21_424_7 : NatSpan (Cell row021 50396 4) 424 7 := by decide +kernel
private theorem c21_431_7 : NatSpan (Cell row021 50396 4) 431 7 := by decide +kernel
private theorem c21_424_14 : NatSpan (Cell row021 50396 4) 424 14 := @natSpan_join (Cell row021 50396 4) 424 7 7 c21_424_7 c21_431_7
private theorem c21_410_28 : NatSpan (Cell row021 50396 4) 410 28 := @natSpan_join (Cell row021 50396 4) 410 14 14 c21_410_14 c21_424_14
private theorem c21_383_55 : NatSpan (Cell row021 50396 4) 383 55 := @natSpan_join (Cell row021 50396 4) 383 27 28 c21_383_27 c21_410_28
private theorem c21_328_110 : NatSpan (Cell row021 50396 4) 328 110 := @natSpan_join (Cell row021 50396 4) 328 55 55 c21_328_55 c21_383_55
private theorem c21_219_219 : NatSpan (Cell row021 50396 4) 219 219 := @natSpan_join (Cell row021 50396 4) 219 109 110 c21_219_109 c21_328_110
private theorem c21_0_438 : NatSpan (Cell row021 50396 4) 0 438 := @natSpan_join (Cell row021 50396 4) 0 219 219 c21_0_219 c21_219_219
theorem romRow021 : ∀ j : Fin 438, Cell row021 50396 4 j.val := natSpan_zero c21_0_438
private theorem c22_0_6 : NatSpan (Cell row022 57404 1) 0 6 := by decide +kernel
private theorem c22_6_7 : NatSpan (Cell row022 57404 1) 6 7 := by decide +kernel
private theorem c22_0_13 : NatSpan (Cell row022 57404 1) 0 13 := @natSpan_join (Cell row022 57404 1) 0 6 7 c22_0_6 c22_6_7
private theorem c22_13_7 : NatSpan (Cell row022 57404 1) 13 7 := by decide +kernel
private theorem c22_20_7 : NatSpan (Cell row022 57404 1) 20 7 := by decide +kernel
private theorem c22_13_14 : NatSpan (Cell row022 57404 1) 13 14 := @natSpan_join (Cell row022 57404 1) 13 7 7 c22_13_7 c22_20_7
private theorem c22_0_27 : NatSpan (Cell row022 57404 1) 0 27 := @natSpan_join (Cell row022 57404 1) 0 13 14 c22_0_13 c22_13_14
theorem romRow022 : ∀ j : Fin 27, Cell row022 57404 1 j.val := natSpan_zero c22_0_27
private theorem c23_0_6 : NatSpan (Cell row023 57512 1) 0 6 := by decide +kernel
private theorem c23_6_7 : NatSpan (Cell row023 57512 1) 6 7 := by decide +kernel
private theorem c23_0_13 : NatSpan (Cell row023 57512 1) 0 13 := @natSpan_join (Cell row023 57512 1) 0 6 7 c23_0_6 c23_6_7
private theorem c23_13_6 : NatSpan (Cell row023 57512 1) 13 6 := by decide +kernel
private theorem c23_19_7 : NatSpan (Cell row023 57512 1) 19 7 := by decide +kernel
private theorem c23_13_13 : NatSpan (Cell row023 57512 1) 13 13 := @natSpan_join (Cell row023 57512 1) 13 6 7 c23_13_6 c23_19_7
private theorem c23_0_26 : NatSpan (Cell row023 57512 1) 0 26 := @natSpan_join (Cell row023 57512 1) 0 13 13 c23_0_13 c23_13_13
private theorem c23_26_6 : NatSpan (Cell row023 57512 1) 26 6 := by decide +kernel
private theorem c23_32_7 : NatSpan (Cell row023 57512 1) 32 7 := by decide +kernel
private theorem c23_26_13 : NatSpan (Cell row023 57512 1) 26 13 := @natSpan_join (Cell row023 57512 1) 26 6 7 c23_26_6 c23_32_7
private theorem c23_39_7 : NatSpan (Cell row023 57512 1) 39 7 := by decide +kernel
private theorem c23_46_7 : NatSpan (Cell row023 57512 1) 46 7 := by decide +kernel
private theorem c23_39_14 : NatSpan (Cell row023 57512 1) 39 14 := @natSpan_join (Cell row023 57512 1) 39 7 7 c23_39_7 c23_46_7
private theorem c23_26_27 : NatSpan (Cell row023 57512 1) 26 27 := @natSpan_join (Cell row023 57512 1) 26 13 14 c23_26_13 c23_39_14
private theorem c23_0_53 : NatSpan (Cell row023 57512 1) 0 53 := @natSpan_join (Cell row023 57512 1) 0 26 27 c23_0_26 c23_26_27
theorem romRow023 : ∀ j : Fin 53, Cell row023 57512 1 j.val := natSpan_zero c23_0_53
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace L0
def caps : List Nat := [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 41, 41, 41, 41, 41, 41, 41, 41]
theorem header (b : Bool) : LayerHeader b 0 22 506 3504347682330904390901184007561194 187331914054363156024404593492198747658 := by cases b <;> decide +kernel

def d0 : Desc := ⟨21,50396,4,row021⟩
theorem d0_header (s : Bool) : Header s d0 ∧ Linked s 0 0 42 d0 := by cases s <;> decide +kernel
theorem d0_safe : SafeDesc d0 := by decide +kernel
theorem d0_cells (b : Bool) : Cells b d0 := by
  cases b
  · exact romRow021
  · exact signCells_of_verify d0 d0_safe romRow021
theorem d0_spec : d0.t.Spec (caps.drop 1) := row021_spec

def d1 : Desc := ⟨20,43724,4,row020⟩
theorem d1_header (s : Bool) : Header s d1 ∧ Linked s 0 1 42 d1 := by cases s <;> decide +kernel
theorem d1_safe : SafeDesc d1 := by decide +kernel
theorem d1_cells (b : Bool) : Cells b d1 := by
  cases b
  · exact romRow020
  · exact signCells_of_verify d1 d1_safe romRow020
theorem d1_spec : d1.t.Spec (caps.drop 2) := row020_spec

def d2 : Desc := ⟨19,37388,4,row019⟩
theorem d2_header (s : Bool) : Header s d2 ∧ Linked s 0 2 42 d2 := by cases s <;> decide +kernel
theorem d2_safe : SafeDesc d2 := by decide +kernel
theorem d2_cells (b : Bool) : Cells b d2 := by
  cases b
  · exact romRow019
  · exact signCells_of_verify d2 d2_safe romRow019
theorem d2_spec : d2.t.Spec (caps.drop 3) := row019_spec

def d3 : Desc := ⟨18,31388,4,row018⟩
theorem d3_header (s : Bool) : Header s d3 ∧ Linked s 0 3 42 d3 := by cases s <;> decide +kernel
theorem d3_safe : SafeDesc d3 := by decide +kernel
theorem d3_cells (b : Bool) : Cells b d3 := by
  cases b
  · exact romRow018
  · exact signCells_of_verify d3 d3_safe romRow018
theorem d3_spec : d3.t.Spec (caps.drop 4) := row018_spec

def d4 : Desc := ⟨17,27140,3,row017⟩
theorem d4_header (s : Bool) : Header s d4 ∧ Linked s 0 4 42 d4 := by cases s <;> decide +kernel
theorem d4_safe : SafeDesc d4 := by decide +kernel
theorem d4_cells (b : Bool) : Cells b d4 := by
  cases b
  · exact romRow017
  · exact signCells_of_verify d4 d4_safe romRow017
theorem d4_spec : d4.t.Spec (caps.drop 5) := row017_spec

def d5 : Desc := ⟨16,23144,3,row016⟩
theorem d5_header (s : Bool) : Header s d5 ∧ Linked s 0 5 42 d5 := by cases s <;> decide +kernel
theorem d5_safe : SafeDesc d5 := by decide +kernel
theorem d5_cells (b : Bool) : Cells b d5 := by
  cases b
  · exact romRow016
  · exact signCells_of_verify d5 d5_safe romRow016
theorem d5_spec : d5.t.Spec (caps.drop 6) := row016_spec

def d6 : Desc := ⟨15,19400,3,row015⟩
theorem d6_header (s : Bool) : Header s d6 ∧ Linked s 0 6 42 d6 := by cases s <;> decide +kernel
theorem d6_safe : SafeDesc d6 := by decide +kernel
theorem d6_cells (b : Bool) : Cells b d6 := by
  cases b
  · exact romRow015
  · exact signCells_of_verify d6 d6_safe romRow015
theorem d6_spec : d6.t.Spec (caps.drop 7) := row015_spec

def d7 : Desc := ⟨14,15908,3,row014⟩
theorem d7_header (s : Bool) : Header s d7 ∧ Linked s 0 7 42 d7 := by cases s <;> decide +kernel
theorem d7_safe : SafeDesc d7 := by decide +kernel
theorem d7_cells (b : Bool) : Cells b d7 := by
  cases b
  · exact romRow014
  · exact signCells_of_verify d7 d7_safe romRow014
theorem d7_spec : d7.t.Spec (caps.drop 8) := row014_spec

def d8 : Desc := ⟨13,12668,3,row013⟩
theorem d8_header (s : Bool) : Header s d8 ∧ Linked s 0 8 42 d8 := by cases s <;> decide +kernel
theorem d8_safe : SafeDesc d8 := by decide +kernel
theorem d8_cells (b : Bool) : Cells b d8 := by
  cases b
  · exact romRow013
  · exact signCells_of_verify d8 d8_safe romRow013
theorem d8_spec : d8.t.Spec (caps.drop 9) := row013_spec

def d9 : Desc := ⟨12,9680,3,row012⟩
theorem d9_header (s : Bool) : Header s d9 ∧ Linked s 0 9 42 d9 := by cases s <;> decide +kernel
theorem d9_safe : SafeDesc d9 := by decide +kernel
theorem d9_cells (b : Bool) : Cells b d9 := by
  cases b
  · exact romRow012
  · exact signCells_of_verify d9 d9_safe romRow012
theorem d9_spec : d9.t.Spec (caps.drop 10) := row012_spec

def d10 : Desc := ⟨11,7856,2,row011⟩
theorem d10_header (s : Bool) : Header s d10 ∧ Linked s 0 10 42 d10 := by cases s <;> decide +kernel
theorem d10_safe : SafeDesc d10 := by decide +kernel
theorem d10_cells (b : Bool) : Cells b d10 := by
  cases b
  · exact romRow011
  · exact signCells_of_verify d10 d10_safe romRow011
theorem d10_spec : d10.t.Spec (caps.drop 11) := row011_spec

def d11 : Desc := ⟨10,6200,2,row010⟩
theorem d11_header (s : Bool) : Header s d11 ∧ Linked s 0 11 42 d11 := by cases s <;> decide +kernel
theorem d11_safe : SafeDesc d11 := by decide +kernel
theorem d11_cells (b : Bool) : Cells b d11 := by
  cases b
  · exact romRow010
  · exact signCells_of_verify d11 d11_safe romRow010
theorem d11_spec : d11.t.Spec (caps.drop 12) := row010_spec

def d12 : Desc := ⟨9,4712,2,row009⟩
theorem d12_header (s : Bool) : Header s d12 ∧ Linked s 0 12 42 d12 := by cases s <;> decide +kernel
theorem d12_safe : SafeDesc d12 := by decide +kernel
theorem d12_cells (b : Bool) : Cells b d12 := by
  cases b
  · exact romRow009
  · exact signCells_of_verify d12 d12_safe romRow009
theorem d12_spec : d12.t.Spec (caps.drop 13) := row009_spec

def d13 : Desc := ⟨8,3392,2,row008⟩
theorem d13_header (s : Bool) : Header s d13 ∧ Linked s 0 13 42 d13 := by cases s <;> decide +kernel
theorem d13_safe : SafeDesc d13 := by decide +kernel
theorem d13_cells (b : Bool) : Cells b d13 := by
  cases b
  · exact romRow008
  · exact signCells_of_verify d13 d13_safe romRow008
theorem d13_spec : d13.t.Spec (caps.drop 14) := row008_spec

def d14 : Desc := ⟨7,2240,2,row007⟩
theorem d14_header (s : Bool) : Header s d14 ∧ Linked s 0 14 41 d14 := by cases s <;> decide +kernel
theorem d14_safe : SafeDesc d14 := by decide +kernel
theorem d14_cells (b : Bool) : Cells b d14 := by
  cases b
  · exact romRow007
  · exact signCells_of_verify d14 d14_safe romRow007
theorem d14_spec : d14.t.Spec (caps.drop 15) := row007_spec

def d15 : Desc := ⟨6,1248,2,row006⟩
theorem d15_header (s : Bool) : Header s d15 ∧ Linked s 0 15 41 d15 := by cases s <;> decide +kernel
theorem d15_safe : SafeDesc d15 := by decide +kernel
theorem d15_cells (b : Bool) : Cells b d15 := by
  cases b
  · exact romRow006
  · exact signCells_of_verify d15 d15_safe romRow006
theorem d15_spec : d15.t.Spec (caps.drop 16) := row006_spec

def d16 : Desc := ⟨5,836,1,row005⟩
theorem d16_header (s : Bool) : Header s d16 ∧ Linked s 0 16 41 d16 := by cases s <;> decide +kernel
theorem d16_safe : SafeDesc d16 := by decide +kernel
theorem d16_cells (b : Bool) : Cells b d16 := by
  cases b
  · exact romRow005
  · exact signCells_of_verify d16 d16_safe romRow005
theorem d16_spec : d16.t.Spec (caps.drop 17) := row005_spec

def d17 : Desc := ⟨4,504,1,row004⟩
theorem d17_header (s : Bool) : Header s d17 ∧ Linked s 0 17 41 d17 := by cases s <;> decide +kernel
theorem d17_safe : SafeDesc d17 := by decide +kernel
theorem d17_cells (b : Bool) : Cells b d17 := by
  cases b
  · exact romRow004
  · exact signCells_of_verify d17 d17_safe romRow004
theorem d17_spec : d17.t.Spec (caps.drop 18) := row004_spec

def d18 : Desc := ⟨3,256,1,row003⟩
theorem d18_header (s : Bool) : Header s d18 ∧ Linked s 0 18 41 d18 := by cases s <;> decide +kernel
theorem d18_safe : SafeDesc d18 := by decide +kernel
theorem d18_cells (b : Bool) : Cells b d18 := by
  cases b
  · exact romRow003
  · exact signCells_of_verify d18 d18_safe romRow003
theorem d18_spec : d18.t.Spec (caps.drop 19) := row003_spec

def d19 : Desc := ⟨2,88,1,row002⟩
theorem d19_header (s : Bool) : Header s d19 ∧ Linked s 0 19 41 d19 := by cases s <;> decide +kernel
theorem d19_safe : SafeDesc d19 := by decide +kernel
theorem d19_cells (b : Bool) : Cells b d19 := by
  cases b
  · exact romRow002
  · exact signCells_of_verify d19 d19_safe romRow002
theorem d19_spec : d19.t.Spec (caps.drop 20) := row002_spec

def d20 : Desc := ⟨1,4,1,row001⟩
theorem d20_header (s : Bool) : Header s d20 ∧ Linked s 0 20 41 d20 := by cases s <;> decide +kernel
theorem d20_safe : SafeDesc d20 := by decide +kernel
theorem d20_cells (b : Bool) : Cells b d20 := by
  cases b
  · exact romRow001
  · exact signCells_of_verify d20 d20_safe romRow001
theorem d20_spec : d20.t.Spec (caps.drop 21) := row001_spec

def d21 : Desc := ⟨0,0,1,row000⟩
theorem d21_header (s : Bool) : Header s d21 ∧ Linked s 0 21 41 d21 := by cases s <;> decide +kernel
theorem d21_safe : SafeDesc d21 := by decide +kernel
theorem d21_cells (b : Bool) : Cells b d21 := by
  cases b
  · exact romRow000
  · exact signCells_of_verify d21 d21_safe romRow000
theorem d21_spec : d21.t.Spec (caps.drop 22) := row000_spec
end L0
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end
