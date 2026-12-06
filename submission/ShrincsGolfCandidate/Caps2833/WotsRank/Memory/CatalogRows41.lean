import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R123
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows00
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows35
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows36
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows37
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows38
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows39
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows40

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c123_0_4 : NatSpan (Cell row123 414900 4) 0 4 := by decide +kernel
private theorem c123_4_5 : NatSpan (Cell row123 414900 4) 4 5 := by decide +kernel
private theorem c123_0_9 : NatSpan (Cell row123 414900 4) 0 9 := @natSpan_join (Cell row123 414900 4) 0 4 5 c123_0_4 c123_4_5
private theorem c123_9_5 : NatSpan (Cell row123 414900 4) 9 5 := by decide +kernel
private theorem c123_14_5 : NatSpan (Cell row123 414900 4) 14 5 := by decide +kernel
private theorem c123_9_10 : NatSpan (Cell row123 414900 4) 9 10 := @natSpan_join (Cell row123 414900 4) 9 5 5 c123_9_5 c123_14_5
private theorem c123_0_19 : NatSpan (Cell row123 414900 4) 0 19 := @natSpan_join (Cell row123 414900 4) 0 9 10 c123_0_9 c123_9_10
private theorem c123_19_4 : NatSpan (Cell row123 414900 4) 19 4 := by decide +kernel
private theorem c123_23_5 : NatSpan (Cell row123 414900 4) 23 5 := by decide +kernel
private theorem c123_19_9 : NatSpan (Cell row123 414900 4) 19 9 := @natSpan_join (Cell row123 414900 4) 19 4 5 c123_19_4 c123_23_5
private theorem c123_28_5 : NatSpan (Cell row123 414900 4) 28 5 := by decide +kernel
private theorem c123_33_5 : NatSpan (Cell row123 414900 4) 33 5 := by decide +kernel
private theorem c123_28_10 : NatSpan (Cell row123 414900 4) 28 10 := @natSpan_join (Cell row123 414900 4) 28 5 5 c123_28_5 c123_33_5
private theorem c123_19_19 : NatSpan (Cell row123 414900 4) 19 19 := @natSpan_join (Cell row123 414900 4) 19 9 10 c123_19_9 c123_28_10
private theorem c123_0_38 : NatSpan (Cell row123 414900 4) 0 38 := @natSpan_join (Cell row123 414900 4) 0 19 19 c123_0_19 c123_19_19
private theorem c123_38_4 : NatSpan (Cell row123 414900 4) 38 4 := by decide +kernel
private theorem c123_42_5 : NatSpan (Cell row123 414900 4) 42 5 := by decide +kernel
private theorem c123_38_9 : NatSpan (Cell row123 414900 4) 38 9 := @natSpan_join (Cell row123 414900 4) 38 4 5 c123_38_4 c123_42_5
private theorem c123_47_5 : NatSpan (Cell row123 414900 4) 47 5 := by decide +kernel
private theorem c123_52_5 : NatSpan (Cell row123 414900 4) 52 5 := by decide +kernel
private theorem c123_47_10 : NatSpan (Cell row123 414900 4) 47 10 := @natSpan_join (Cell row123 414900 4) 47 5 5 c123_47_5 c123_52_5
private theorem c123_38_19 : NatSpan (Cell row123 414900 4) 38 19 := @natSpan_join (Cell row123 414900 4) 38 9 10 c123_38_9 c123_47_10
private theorem c123_57_5 : NatSpan (Cell row123 414900 4) 57 5 := by decide +kernel
private theorem c123_62_5 : NatSpan (Cell row123 414900 4) 62 5 := by decide +kernel
private theorem c123_57_10 : NatSpan (Cell row123 414900 4) 57 10 := @natSpan_join (Cell row123 414900 4) 57 5 5 c123_57_5 c123_62_5
private theorem c123_67_5 : NatSpan (Cell row123 414900 4) 67 5 := by decide +kernel
private theorem c123_72_5 : NatSpan (Cell row123 414900 4) 72 5 := by decide +kernel
private theorem c123_67_10 : NatSpan (Cell row123 414900 4) 67 10 := @natSpan_join (Cell row123 414900 4) 67 5 5 c123_67_5 c123_72_5
private theorem c123_57_20 : NatSpan (Cell row123 414900 4) 57 20 := @natSpan_join (Cell row123 414900 4) 57 10 10 c123_57_10 c123_67_10
private theorem c123_38_39 : NatSpan (Cell row123 414900 4) 38 39 := @natSpan_join (Cell row123 414900 4) 38 19 20 c123_38_19 c123_57_20
private theorem c123_0_77 : NatSpan (Cell row123 414900 4) 0 77 := @natSpan_join (Cell row123 414900 4) 0 38 39 c123_0_38 c123_38_39
private theorem c123_77_4 : NatSpan (Cell row123 414900 4) 77 4 := by decide +kernel
private theorem c123_81_5 : NatSpan (Cell row123 414900 4) 81 5 := by decide +kernel
private theorem c123_77_9 : NatSpan (Cell row123 414900 4) 77 9 := @natSpan_join (Cell row123 414900 4) 77 4 5 c123_77_4 c123_81_5
private theorem c123_86_5 : NatSpan (Cell row123 414900 4) 86 5 := by decide +kernel
private theorem c123_91_5 : NatSpan (Cell row123 414900 4) 91 5 := by decide +kernel
private theorem c123_86_10 : NatSpan (Cell row123 414900 4) 86 10 := @natSpan_join (Cell row123 414900 4) 86 5 5 c123_86_5 c123_91_5
private theorem c123_77_19 : NatSpan (Cell row123 414900 4) 77 19 := @natSpan_join (Cell row123 414900 4) 77 9 10 c123_77_9 c123_86_10
private theorem c123_96_4 : NatSpan (Cell row123 414900 4) 96 4 := by decide +kernel
private theorem c123_100_5 : NatSpan (Cell row123 414900 4) 100 5 := by decide +kernel
private theorem c123_96_9 : NatSpan (Cell row123 414900 4) 96 9 := @natSpan_join (Cell row123 414900 4) 96 4 5 c123_96_4 c123_100_5
private theorem c123_105_5 : NatSpan (Cell row123 414900 4) 105 5 := by decide +kernel
private theorem c123_110_5 : NatSpan (Cell row123 414900 4) 110 5 := by decide +kernel
private theorem c123_105_10 : NatSpan (Cell row123 414900 4) 105 10 := @natSpan_join (Cell row123 414900 4) 105 5 5 c123_105_5 c123_110_5
private theorem c123_96_19 : NatSpan (Cell row123 414900 4) 96 19 := @natSpan_join (Cell row123 414900 4) 96 9 10 c123_96_9 c123_105_10
private theorem c123_77_38 : NatSpan (Cell row123 414900 4) 77 38 := @natSpan_join (Cell row123 414900 4) 77 19 19 c123_77_19 c123_96_19
private theorem c123_115_4 : NatSpan (Cell row123 414900 4) 115 4 := by decide +kernel
private theorem c123_119_5 : NatSpan (Cell row123 414900 4) 119 5 := by decide +kernel
private theorem c123_115_9 : NatSpan (Cell row123 414900 4) 115 9 := @natSpan_join (Cell row123 414900 4) 115 4 5 c123_115_4 c123_119_5
private theorem c123_124_5 : NatSpan (Cell row123 414900 4) 124 5 := by decide +kernel
private theorem c123_129_5 : NatSpan (Cell row123 414900 4) 129 5 := by decide +kernel
private theorem c123_124_10 : NatSpan (Cell row123 414900 4) 124 10 := @natSpan_join (Cell row123 414900 4) 124 5 5 c123_124_5 c123_129_5
private theorem c123_115_19 : NatSpan (Cell row123 414900 4) 115 19 := @natSpan_join (Cell row123 414900 4) 115 9 10 c123_115_9 c123_124_10
private theorem c123_134_5 : NatSpan (Cell row123 414900 4) 134 5 := by decide +kernel
private theorem c123_139_5 : NatSpan (Cell row123 414900 4) 139 5 := by decide +kernel
private theorem c123_134_10 : NatSpan (Cell row123 414900 4) 134 10 := @natSpan_join (Cell row123 414900 4) 134 5 5 c123_134_5 c123_139_5
private theorem c123_144_5 : NatSpan (Cell row123 414900 4) 144 5 := by decide +kernel
private theorem c123_149_5 : NatSpan (Cell row123 414900 4) 149 5 := by decide +kernel
private theorem c123_144_10 : NatSpan (Cell row123 414900 4) 144 10 := @natSpan_join (Cell row123 414900 4) 144 5 5 c123_144_5 c123_149_5
private theorem c123_134_20 : NatSpan (Cell row123 414900 4) 134 20 := @natSpan_join (Cell row123 414900 4) 134 10 10 c123_134_10 c123_144_10
private theorem c123_115_39 : NatSpan (Cell row123 414900 4) 115 39 := @natSpan_join (Cell row123 414900 4) 115 19 20 c123_115_19 c123_134_20
private theorem c123_77_77 : NatSpan (Cell row123 414900 4) 77 77 := @natSpan_join (Cell row123 414900 4) 77 38 39 c123_77_38 c123_115_39
private theorem c123_0_154 : NatSpan (Cell row123 414900 4) 0 154 := @natSpan_join (Cell row123 414900 4) 0 77 77 c123_0_77 c123_77_77
private theorem c123_154_4 : NatSpan (Cell row123 414900 4) 154 4 := by decide +kernel
private theorem c123_158_5 : NatSpan (Cell row123 414900 4) 158 5 := by decide +kernel
private theorem c123_154_9 : NatSpan (Cell row123 414900 4) 154 9 := @natSpan_join (Cell row123 414900 4) 154 4 5 c123_154_4 c123_158_5
private theorem c123_163_5 : NatSpan (Cell row123 414900 4) 163 5 := by decide +kernel
private theorem c123_168_5 : NatSpan (Cell row123 414900 4) 168 5 := by decide +kernel
private theorem c123_163_10 : NatSpan (Cell row123 414900 4) 163 10 := @natSpan_join (Cell row123 414900 4) 163 5 5 c123_163_5 c123_168_5
private theorem c123_154_19 : NatSpan (Cell row123 414900 4) 154 19 := @natSpan_join (Cell row123 414900 4) 154 9 10 c123_154_9 c123_163_10
private theorem c123_173_4 : NatSpan (Cell row123 414900 4) 173 4 := by decide +kernel
private theorem c123_177_5 : NatSpan (Cell row123 414900 4) 177 5 := by decide +kernel
private theorem c123_173_9 : NatSpan (Cell row123 414900 4) 173 9 := @natSpan_join (Cell row123 414900 4) 173 4 5 c123_173_4 c123_177_5
private theorem c123_182_5 : NatSpan (Cell row123 414900 4) 182 5 := by decide +kernel
private theorem c123_187_5 : NatSpan (Cell row123 414900 4) 187 5 := by decide +kernel
private theorem c123_182_10 : NatSpan (Cell row123 414900 4) 182 10 := @natSpan_join (Cell row123 414900 4) 182 5 5 c123_182_5 c123_187_5
private theorem c123_173_19 : NatSpan (Cell row123 414900 4) 173 19 := @natSpan_join (Cell row123 414900 4) 173 9 10 c123_173_9 c123_182_10
private theorem c123_154_38 : NatSpan (Cell row123 414900 4) 154 38 := @natSpan_join (Cell row123 414900 4) 154 19 19 c123_154_19 c123_173_19
private theorem c123_192_4 : NatSpan (Cell row123 414900 4) 192 4 := by decide +kernel
private theorem c123_196_5 : NatSpan (Cell row123 414900 4) 196 5 := by decide +kernel
private theorem c123_192_9 : NatSpan (Cell row123 414900 4) 192 9 := @natSpan_join (Cell row123 414900 4) 192 4 5 c123_192_4 c123_196_5
private theorem c123_201_5 : NatSpan (Cell row123 414900 4) 201 5 := by decide +kernel
private theorem c123_206_5 : NatSpan (Cell row123 414900 4) 206 5 := by decide +kernel
private theorem c123_201_10 : NatSpan (Cell row123 414900 4) 201 10 := @natSpan_join (Cell row123 414900 4) 201 5 5 c123_201_5 c123_206_5
private theorem c123_192_19 : NatSpan (Cell row123 414900 4) 192 19 := @natSpan_join (Cell row123 414900 4) 192 9 10 c123_192_9 c123_201_10
private theorem c123_211_5 : NatSpan (Cell row123 414900 4) 211 5 := by decide +kernel
private theorem c123_216_5 : NatSpan (Cell row123 414900 4) 216 5 := by decide +kernel
private theorem c123_211_10 : NatSpan (Cell row123 414900 4) 211 10 := @natSpan_join (Cell row123 414900 4) 211 5 5 c123_211_5 c123_216_5
private theorem c123_221_5 : NatSpan (Cell row123 414900 4) 221 5 := by decide +kernel
private theorem c123_226_5 : NatSpan (Cell row123 414900 4) 226 5 := by decide +kernel
private theorem c123_221_10 : NatSpan (Cell row123 414900 4) 221 10 := @natSpan_join (Cell row123 414900 4) 221 5 5 c123_221_5 c123_226_5
private theorem c123_211_20 : NatSpan (Cell row123 414900 4) 211 20 := @natSpan_join (Cell row123 414900 4) 211 10 10 c123_211_10 c123_221_10
private theorem c123_192_39 : NatSpan (Cell row123 414900 4) 192 39 := @natSpan_join (Cell row123 414900 4) 192 19 20 c123_192_19 c123_211_20
private theorem c123_154_77 : NatSpan (Cell row123 414900 4) 154 77 := @natSpan_join (Cell row123 414900 4) 154 38 39 c123_154_38 c123_192_39
private theorem c123_231_4 : NatSpan (Cell row123 414900 4) 231 4 := by decide +kernel
private theorem c123_235_5 : NatSpan (Cell row123 414900 4) 235 5 := by decide +kernel
private theorem c123_231_9 : NatSpan (Cell row123 414900 4) 231 9 := @natSpan_join (Cell row123 414900 4) 231 4 5 c123_231_4 c123_235_5
private theorem c123_240_5 : NatSpan (Cell row123 414900 4) 240 5 := by decide +kernel
private theorem c123_245_5 : NatSpan (Cell row123 414900 4) 245 5 := by decide +kernel
private theorem c123_240_10 : NatSpan (Cell row123 414900 4) 240 10 := @natSpan_join (Cell row123 414900 4) 240 5 5 c123_240_5 c123_245_5
private theorem c123_231_19 : NatSpan (Cell row123 414900 4) 231 19 := @natSpan_join (Cell row123 414900 4) 231 9 10 c123_231_9 c123_240_10
private theorem c123_250_5 : NatSpan (Cell row123 414900 4) 250 5 := by decide +kernel
private theorem c123_255_5 : NatSpan (Cell row123 414900 4) 255 5 := by decide +kernel
private theorem c123_250_10 : NatSpan (Cell row123 414900 4) 250 10 := @natSpan_join (Cell row123 414900 4) 250 5 5 c123_250_5 c123_255_5
private theorem c123_260_5 : NatSpan (Cell row123 414900 4) 260 5 := by decide +kernel
private theorem c123_265_5 : NatSpan (Cell row123 414900 4) 265 5 := by decide +kernel
private theorem c123_260_10 : NatSpan (Cell row123 414900 4) 260 10 := @natSpan_join (Cell row123 414900 4) 260 5 5 c123_260_5 c123_265_5
private theorem c123_250_20 : NatSpan (Cell row123 414900 4) 250 20 := @natSpan_join (Cell row123 414900 4) 250 10 10 c123_250_10 c123_260_10
private theorem c123_231_39 : NatSpan (Cell row123 414900 4) 231 39 := @natSpan_join (Cell row123 414900 4) 231 19 20 c123_231_19 c123_250_20
private theorem c123_270_4 : NatSpan (Cell row123 414900 4) 270 4 := by decide +kernel
private theorem c123_274_5 : NatSpan (Cell row123 414900 4) 274 5 := by decide +kernel
private theorem c123_270_9 : NatSpan (Cell row123 414900 4) 270 9 := @natSpan_join (Cell row123 414900 4) 270 4 5 c123_270_4 c123_274_5
private theorem c123_279_5 : NatSpan (Cell row123 414900 4) 279 5 := by decide +kernel
private theorem c123_284_5 : NatSpan (Cell row123 414900 4) 284 5 := by decide +kernel
private theorem c123_279_10 : NatSpan (Cell row123 414900 4) 279 10 := @natSpan_join (Cell row123 414900 4) 279 5 5 c123_279_5 c123_284_5
private theorem c123_270_19 : NatSpan (Cell row123 414900 4) 270 19 := @natSpan_join (Cell row123 414900 4) 270 9 10 c123_270_9 c123_279_10
private theorem c123_289_5 : NatSpan (Cell row123 414900 4) 289 5 := by decide +kernel
private theorem c123_294_5 : NatSpan (Cell row123 414900 4) 294 5 := by decide +kernel
private theorem c123_289_10 : NatSpan (Cell row123 414900 4) 289 10 := @natSpan_join (Cell row123 414900 4) 289 5 5 c123_289_5 c123_294_5
private theorem c123_299_5 : NatSpan (Cell row123 414900 4) 299 5 := by decide +kernel
private theorem c123_304_5 : NatSpan (Cell row123 414900 4) 304 5 := by decide +kernel
private theorem c123_299_10 : NatSpan (Cell row123 414900 4) 299 10 := @natSpan_join (Cell row123 414900 4) 299 5 5 c123_299_5 c123_304_5
private theorem c123_289_20 : NatSpan (Cell row123 414900 4) 289 20 := @natSpan_join (Cell row123 414900 4) 289 10 10 c123_289_10 c123_299_10
private theorem c123_270_39 : NatSpan (Cell row123 414900 4) 270 39 := @natSpan_join (Cell row123 414900 4) 270 19 20 c123_270_19 c123_289_20
private theorem c123_231_78 : NatSpan (Cell row123 414900 4) 231 78 := @natSpan_join (Cell row123 414900 4) 231 39 39 c123_231_39 c123_270_39
private theorem c123_154_155 : NatSpan (Cell row123 414900 4) 154 155 := @natSpan_join (Cell row123 414900 4) 154 77 78 c123_154_77 c123_231_78
private theorem c123_0_309 : NatSpan (Cell row123 414900 4) 0 309 := @natSpan_join (Cell row123 414900 4) 0 154 155 c123_0_154 c123_154_155
private theorem c123_309_4 : NatSpan (Cell row123 414900 4) 309 4 := by decide +kernel
private theorem c123_313_5 : NatSpan (Cell row123 414900 4) 313 5 := by decide +kernel
private theorem c123_309_9 : NatSpan (Cell row123 414900 4) 309 9 := @natSpan_join (Cell row123 414900 4) 309 4 5 c123_309_4 c123_313_5
private theorem c123_318_5 : NatSpan (Cell row123 414900 4) 318 5 := by decide +kernel
private theorem c123_323_5 : NatSpan (Cell row123 414900 4) 323 5 := by decide +kernel
private theorem c123_318_10 : NatSpan (Cell row123 414900 4) 318 10 := @natSpan_join (Cell row123 414900 4) 318 5 5 c123_318_5 c123_323_5
private theorem c123_309_19 : NatSpan (Cell row123 414900 4) 309 19 := @natSpan_join (Cell row123 414900 4) 309 9 10 c123_309_9 c123_318_10
private theorem c123_328_4 : NatSpan (Cell row123 414900 4) 328 4 := by decide +kernel
private theorem c123_332_5 : NatSpan (Cell row123 414900 4) 332 5 := by decide +kernel
private theorem c123_328_9 : NatSpan (Cell row123 414900 4) 328 9 := @natSpan_join (Cell row123 414900 4) 328 4 5 c123_328_4 c123_332_5
private theorem c123_337_5 : NatSpan (Cell row123 414900 4) 337 5 := by decide +kernel
private theorem c123_342_5 : NatSpan (Cell row123 414900 4) 342 5 := by decide +kernel
private theorem c123_337_10 : NatSpan (Cell row123 414900 4) 337 10 := @natSpan_join (Cell row123 414900 4) 337 5 5 c123_337_5 c123_342_5
private theorem c123_328_19 : NatSpan (Cell row123 414900 4) 328 19 := @natSpan_join (Cell row123 414900 4) 328 9 10 c123_328_9 c123_337_10
private theorem c123_309_38 : NatSpan (Cell row123 414900 4) 309 38 := @natSpan_join (Cell row123 414900 4) 309 19 19 c123_309_19 c123_328_19
private theorem c123_347_4 : NatSpan (Cell row123 414900 4) 347 4 := by decide +kernel
private theorem c123_351_5 : NatSpan (Cell row123 414900 4) 351 5 := by decide +kernel
private theorem c123_347_9 : NatSpan (Cell row123 414900 4) 347 9 := @natSpan_join (Cell row123 414900 4) 347 4 5 c123_347_4 c123_351_5
private theorem c123_356_5 : NatSpan (Cell row123 414900 4) 356 5 := by decide +kernel
private theorem c123_361_5 : NatSpan (Cell row123 414900 4) 361 5 := by decide +kernel
private theorem c123_356_10 : NatSpan (Cell row123 414900 4) 356 10 := @natSpan_join (Cell row123 414900 4) 356 5 5 c123_356_5 c123_361_5
private theorem c123_347_19 : NatSpan (Cell row123 414900 4) 347 19 := @natSpan_join (Cell row123 414900 4) 347 9 10 c123_347_9 c123_356_10
private theorem c123_366_5 : NatSpan (Cell row123 414900 4) 366 5 := by decide +kernel
private theorem c123_371_5 : NatSpan (Cell row123 414900 4) 371 5 := by decide +kernel
private theorem c123_366_10 : NatSpan (Cell row123 414900 4) 366 10 := @natSpan_join (Cell row123 414900 4) 366 5 5 c123_366_5 c123_371_5
private theorem c123_376_5 : NatSpan (Cell row123 414900 4) 376 5 := by decide +kernel
private theorem c123_381_5 : NatSpan (Cell row123 414900 4) 381 5 := by decide +kernel
private theorem c123_376_10 : NatSpan (Cell row123 414900 4) 376 10 := @natSpan_join (Cell row123 414900 4) 376 5 5 c123_376_5 c123_381_5
private theorem c123_366_20 : NatSpan (Cell row123 414900 4) 366 20 := @natSpan_join (Cell row123 414900 4) 366 10 10 c123_366_10 c123_376_10
private theorem c123_347_39 : NatSpan (Cell row123 414900 4) 347 39 := @natSpan_join (Cell row123 414900 4) 347 19 20 c123_347_19 c123_366_20
private theorem c123_309_77 : NatSpan (Cell row123 414900 4) 309 77 := @natSpan_join (Cell row123 414900 4) 309 38 39 c123_309_38 c123_347_39
private theorem c123_386_4 : NatSpan (Cell row123 414900 4) 386 4 := by decide +kernel
private theorem c123_390_5 : NatSpan (Cell row123 414900 4) 390 5 := by decide +kernel
private theorem c123_386_9 : NatSpan (Cell row123 414900 4) 386 9 := @natSpan_join (Cell row123 414900 4) 386 4 5 c123_386_4 c123_390_5
private theorem c123_395_5 : NatSpan (Cell row123 414900 4) 395 5 := by decide +kernel
private theorem c123_400_5 : NatSpan (Cell row123 414900 4) 400 5 := by decide +kernel
private theorem c123_395_10 : NatSpan (Cell row123 414900 4) 395 10 := @natSpan_join (Cell row123 414900 4) 395 5 5 c123_395_5 c123_400_5
private theorem c123_386_19 : NatSpan (Cell row123 414900 4) 386 19 := @natSpan_join (Cell row123 414900 4) 386 9 10 c123_386_9 c123_395_10
private theorem c123_405_4 : NatSpan (Cell row123 414900 4) 405 4 := by decide +kernel
private theorem c123_409_5 : NatSpan (Cell row123 414900 4) 409 5 := by decide +kernel
private theorem c123_405_9 : NatSpan (Cell row123 414900 4) 405 9 := @natSpan_join (Cell row123 414900 4) 405 4 5 c123_405_4 c123_409_5
private theorem c123_414_5 : NatSpan (Cell row123 414900 4) 414 5 := by decide +kernel
private theorem c123_419_5 : NatSpan (Cell row123 414900 4) 419 5 := by decide +kernel
private theorem c123_414_10 : NatSpan (Cell row123 414900 4) 414 10 := @natSpan_join (Cell row123 414900 4) 414 5 5 c123_414_5 c123_419_5
private theorem c123_405_19 : NatSpan (Cell row123 414900 4) 405 19 := @natSpan_join (Cell row123 414900 4) 405 9 10 c123_405_9 c123_414_10
private theorem c123_386_38 : NatSpan (Cell row123 414900 4) 386 38 := @natSpan_join (Cell row123 414900 4) 386 19 19 c123_386_19 c123_405_19
private theorem c123_424_4 : NatSpan (Cell row123 414900 4) 424 4 := by decide +kernel
private theorem c123_428_5 : NatSpan (Cell row123 414900 4) 428 5 := by decide +kernel
private theorem c123_424_9 : NatSpan (Cell row123 414900 4) 424 9 := @natSpan_join (Cell row123 414900 4) 424 4 5 c123_424_4 c123_428_5
private theorem c123_433_5 : NatSpan (Cell row123 414900 4) 433 5 := by decide +kernel
private theorem c123_438_5 : NatSpan (Cell row123 414900 4) 438 5 := by decide +kernel
private theorem c123_433_10 : NatSpan (Cell row123 414900 4) 433 10 := @natSpan_join (Cell row123 414900 4) 433 5 5 c123_433_5 c123_438_5
private theorem c123_424_19 : NatSpan (Cell row123 414900 4) 424 19 := @natSpan_join (Cell row123 414900 4) 424 9 10 c123_424_9 c123_433_10
private theorem c123_443_5 : NatSpan (Cell row123 414900 4) 443 5 := by decide +kernel
private theorem c123_448_5 : NatSpan (Cell row123 414900 4) 448 5 := by decide +kernel
private theorem c123_443_10 : NatSpan (Cell row123 414900 4) 443 10 := @natSpan_join (Cell row123 414900 4) 443 5 5 c123_443_5 c123_448_5
private theorem c123_453_5 : NatSpan (Cell row123 414900 4) 453 5 := by decide +kernel
private theorem c123_458_5 : NatSpan (Cell row123 414900 4) 458 5 := by decide +kernel
private theorem c123_453_10 : NatSpan (Cell row123 414900 4) 453 10 := @natSpan_join (Cell row123 414900 4) 453 5 5 c123_453_5 c123_458_5
private theorem c123_443_20 : NatSpan (Cell row123 414900 4) 443 20 := @natSpan_join (Cell row123 414900 4) 443 10 10 c123_443_10 c123_453_10
private theorem c123_424_39 : NatSpan (Cell row123 414900 4) 424 39 := @natSpan_join (Cell row123 414900 4) 424 19 20 c123_424_19 c123_443_20
private theorem c123_386_77 : NatSpan (Cell row123 414900 4) 386 77 := @natSpan_join (Cell row123 414900 4) 386 38 39 c123_386_38 c123_424_39
private theorem c123_309_154 : NatSpan (Cell row123 414900 4) 309 154 := @natSpan_join (Cell row123 414900 4) 309 77 77 c123_309_77 c123_386_77
private theorem c123_463_4 : NatSpan (Cell row123 414900 4) 463 4 := by decide +kernel
private theorem c123_467_5 : NatSpan (Cell row123 414900 4) 467 5 := by decide +kernel
private theorem c123_463_9 : NatSpan (Cell row123 414900 4) 463 9 := @natSpan_join (Cell row123 414900 4) 463 4 5 c123_463_4 c123_467_5
private theorem c123_472_5 : NatSpan (Cell row123 414900 4) 472 5 := by decide +kernel
private theorem c123_477_5 : NatSpan (Cell row123 414900 4) 477 5 := by decide +kernel
private theorem c123_472_10 : NatSpan (Cell row123 414900 4) 472 10 := @natSpan_join (Cell row123 414900 4) 472 5 5 c123_472_5 c123_477_5
private theorem c123_463_19 : NatSpan (Cell row123 414900 4) 463 19 := @natSpan_join (Cell row123 414900 4) 463 9 10 c123_463_9 c123_472_10
private theorem c123_482_4 : NatSpan (Cell row123 414900 4) 482 4 := by decide +kernel
private theorem c123_486_5 : NatSpan (Cell row123 414900 4) 486 5 := by decide +kernel
private theorem c123_482_9 : NatSpan (Cell row123 414900 4) 482 9 := @natSpan_join (Cell row123 414900 4) 482 4 5 c123_482_4 c123_486_5
private theorem c123_491_5 : NatSpan (Cell row123 414900 4) 491 5 := by decide +kernel
private theorem c123_496_5 : NatSpan (Cell row123 414900 4) 496 5 := by decide +kernel
private theorem c123_491_10 : NatSpan (Cell row123 414900 4) 491 10 := @natSpan_join (Cell row123 414900 4) 491 5 5 c123_491_5 c123_496_5
private theorem c123_482_19 : NatSpan (Cell row123 414900 4) 482 19 := @natSpan_join (Cell row123 414900 4) 482 9 10 c123_482_9 c123_491_10
private theorem c123_463_38 : NatSpan (Cell row123 414900 4) 463 38 := @natSpan_join (Cell row123 414900 4) 463 19 19 c123_463_19 c123_482_19
private theorem c123_501_4 : NatSpan (Cell row123 414900 4) 501 4 := by decide +kernel
private theorem c123_505_5 : NatSpan (Cell row123 414900 4) 505 5 := by decide +kernel
private theorem c123_501_9 : NatSpan (Cell row123 414900 4) 501 9 := @natSpan_join (Cell row123 414900 4) 501 4 5 c123_501_4 c123_505_5
private theorem c123_510_5 : NatSpan (Cell row123 414900 4) 510 5 := by decide +kernel
private theorem c123_515_5 : NatSpan (Cell row123 414900 4) 515 5 := by decide +kernel
private theorem c123_510_10 : NatSpan (Cell row123 414900 4) 510 10 := @natSpan_join (Cell row123 414900 4) 510 5 5 c123_510_5 c123_515_5
private theorem c123_501_19 : NatSpan (Cell row123 414900 4) 501 19 := @natSpan_join (Cell row123 414900 4) 501 9 10 c123_501_9 c123_510_10
private theorem c123_520_5 : NatSpan (Cell row123 414900 4) 520 5 := by decide +kernel
private theorem c123_525_5 : NatSpan (Cell row123 414900 4) 525 5 := by decide +kernel
private theorem c123_520_10 : NatSpan (Cell row123 414900 4) 520 10 := @natSpan_join (Cell row123 414900 4) 520 5 5 c123_520_5 c123_525_5
private theorem c123_530_5 : NatSpan (Cell row123 414900 4) 530 5 := by decide +kernel
private theorem c123_535_5 : NatSpan (Cell row123 414900 4) 535 5 := by decide +kernel
private theorem c123_530_10 : NatSpan (Cell row123 414900 4) 530 10 := @natSpan_join (Cell row123 414900 4) 530 5 5 c123_530_5 c123_535_5
private theorem c123_520_20 : NatSpan (Cell row123 414900 4) 520 20 := @natSpan_join (Cell row123 414900 4) 520 10 10 c123_520_10 c123_530_10
private theorem c123_501_39 : NatSpan (Cell row123 414900 4) 501 39 := @natSpan_join (Cell row123 414900 4) 501 19 20 c123_501_19 c123_520_20
private theorem c123_463_77 : NatSpan (Cell row123 414900 4) 463 77 := @natSpan_join (Cell row123 414900 4) 463 38 39 c123_463_38 c123_501_39
private theorem c123_540_4 : NatSpan (Cell row123 414900 4) 540 4 := by decide +kernel
private theorem c123_544_5 : NatSpan (Cell row123 414900 4) 544 5 := by decide +kernel
private theorem c123_540_9 : NatSpan (Cell row123 414900 4) 540 9 := @natSpan_join (Cell row123 414900 4) 540 4 5 c123_540_4 c123_544_5
private theorem c123_549_5 : NatSpan (Cell row123 414900 4) 549 5 := by decide +kernel
private theorem c123_554_5 : NatSpan (Cell row123 414900 4) 554 5 := by decide +kernel
private theorem c123_549_10 : NatSpan (Cell row123 414900 4) 549 10 := @natSpan_join (Cell row123 414900 4) 549 5 5 c123_549_5 c123_554_5
private theorem c123_540_19 : NatSpan (Cell row123 414900 4) 540 19 := @natSpan_join (Cell row123 414900 4) 540 9 10 c123_540_9 c123_549_10
private theorem c123_559_5 : NatSpan (Cell row123 414900 4) 559 5 := by decide +kernel
private theorem c123_564_5 : NatSpan (Cell row123 414900 4) 564 5 := by decide +kernel
private theorem c123_559_10 : NatSpan (Cell row123 414900 4) 559 10 := @natSpan_join (Cell row123 414900 4) 559 5 5 c123_559_5 c123_564_5
private theorem c123_569_5 : NatSpan (Cell row123 414900 4) 569 5 := by decide +kernel
private theorem c123_574_5 : NatSpan (Cell row123 414900 4) 574 5 := by decide +kernel
private theorem c123_569_10 : NatSpan (Cell row123 414900 4) 569 10 := @natSpan_join (Cell row123 414900 4) 569 5 5 c123_569_5 c123_574_5
private theorem c123_559_20 : NatSpan (Cell row123 414900 4) 559 20 := @natSpan_join (Cell row123 414900 4) 559 10 10 c123_559_10 c123_569_10
private theorem c123_540_39 : NatSpan (Cell row123 414900 4) 540 39 := @natSpan_join (Cell row123 414900 4) 540 19 20 c123_540_19 c123_559_20
private theorem c123_579_4 : NatSpan (Cell row123 414900 4) 579 4 := by decide +kernel
private theorem c123_583_5 : NatSpan (Cell row123 414900 4) 583 5 := by decide +kernel
private theorem c123_579_9 : NatSpan (Cell row123 414900 4) 579 9 := @natSpan_join (Cell row123 414900 4) 579 4 5 c123_579_4 c123_583_5
private theorem c123_588_5 : NatSpan (Cell row123 414900 4) 588 5 := by decide +kernel
private theorem c123_593_5 : NatSpan (Cell row123 414900 4) 593 5 := by decide +kernel
private theorem c123_588_10 : NatSpan (Cell row123 414900 4) 588 10 := @natSpan_join (Cell row123 414900 4) 588 5 5 c123_588_5 c123_593_5
private theorem c123_579_19 : NatSpan (Cell row123 414900 4) 579 19 := @natSpan_join (Cell row123 414900 4) 579 9 10 c123_579_9 c123_588_10
private theorem c123_598_5 : NatSpan (Cell row123 414900 4) 598 5 := by decide +kernel
private theorem c123_603_5 : NatSpan (Cell row123 414900 4) 603 5 := by decide +kernel
private theorem c123_598_10 : NatSpan (Cell row123 414900 4) 598 10 := @natSpan_join (Cell row123 414900 4) 598 5 5 c123_598_5 c123_603_5
private theorem c123_608_5 : NatSpan (Cell row123 414900 4) 608 5 := by decide +kernel
private theorem c123_613_5 : NatSpan (Cell row123 414900 4) 613 5 := by decide +kernel
private theorem c123_608_10 : NatSpan (Cell row123 414900 4) 608 10 := @natSpan_join (Cell row123 414900 4) 608 5 5 c123_608_5 c123_613_5
private theorem c123_598_20 : NatSpan (Cell row123 414900 4) 598 20 := @natSpan_join (Cell row123 414900 4) 598 10 10 c123_598_10 c123_608_10
private theorem c123_579_39 : NatSpan (Cell row123 414900 4) 579 39 := @natSpan_join (Cell row123 414900 4) 579 19 20 c123_579_19 c123_598_20
private theorem c123_540_78 : NatSpan (Cell row123 414900 4) 540 78 := @natSpan_join (Cell row123 414900 4) 540 39 39 c123_540_39 c123_579_39
private theorem c123_463_155 : NatSpan (Cell row123 414900 4) 463 155 := @natSpan_join (Cell row123 414900 4) 463 77 78 c123_463_77 c123_540_78
private theorem c123_309_309 : NatSpan (Cell row123 414900 4) 309 309 := @natSpan_join (Cell row123 414900 4) 309 154 155 c123_309_154 c123_463_155
private theorem c123_0_618 : NatSpan (Cell row123 414900 4) 0 618 := @natSpan_join (Cell row123 414900 4) 0 309 309 c123_0_309 c123_309_309
theorem romRow123 : ∀ j : Fin 618, Cell row123 414900 4 j.val := natSpan_zero c123_0_618
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace L7
def caps : List Nat := [65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65]
theorem header (b : Bool) : LayerHeader b 7 20 780 3646688659466712044662154897644370 187330396436804997734294897091991286900 := by cases b <;> decide +kernel

def d0 : Desc := ⟨123,414900,4,row123⟩
theorem d0_header (s : Bool) : Header s d0 ∧ Linked s 7 0 65 d0 := by cases s <;> decide +kernel
theorem d0_safe : SafeDesc d0 := by decide +kernel
theorem d0_cells (b : Bool) : Cells b d0 := by
  cases b
  · exact romRow123
  · exact signCells_of_verify d0 d0_safe romRow123
theorem d0_spec : d0.t.Spec (caps.drop 1) := row123_spec

def d1 : Desc := ⟨122,405524,4,row122⟩
theorem d1_header (s : Bool) : Header s d1 ∧ Linked s 7 1 65 d1 := by cases s <;> decide +kernel
theorem d1_safe : SafeDesc d1 := by decide +kernel
theorem d1_cells (b : Bool) : Cells b d1 := by
  cases b
  · exact romRow122
  · exact signCells_of_verify d1 d1_safe romRow122
theorem d1_spec : d1.t.Spec (caps.drop 2) := row122_spec

def d2 : Desc := ⟨121,396676,4,row121⟩
theorem d2_header (s : Bool) : Header s d2 ∧ Linked s 7 2 65 d2 := by cases s <;> decide +kernel
theorem d2_safe : SafeDesc d2 := by decide +kernel
theorem d2_cells (b : Bool) : Cells b d2 := by
  cases b
  · exact romRow121
  · exact signCells_of_verify d2 d2_safe romRow121
theorem d2_spec : d2.t.Spec (caps.drop 3) := row121_spec

def d3 : Desc := ⟨120,388340,4,row120⟩
theorem d3_header (s : Bool) : Header s d3 ∧ Linked s 7 3 65 d3 := by cases s <;> decide +kernel
theorem d3_safe : SafeDesc d3 := by decide +kernel
theorem d3_cells (b : Bool) : Cells b d3 := by
  cases b
  · exact romRow120
  · exact signCells_of_verify d3 d3_safe romRow120
theorem d3_spec : d3.t.Spec (caps.drop 4) := row120_spec

def d4 : Desc := ⟨119,382484,3,row119⟩
theorem d4_header (s : Bool) : Header s d4 ∧ Linked s 7 4 65 d4 := by cases s <;> decide +kernel
theorem d4_safe : SafeDesc d4 := by decide +kernel
theorem d4_cells (b : Bool) : Cells b d4 := by
  cases b
  · exact romRow119
  · exact signCells_of_verify d4 d4_safe romRow119
theorem d4_spec : d4.t.Spec (caps.drop 5) := row119_spec

def d5 : Desc := ⟨118,377012,3,row118⟩
theorem d5_header (s : Bool) : Header s d5 ∧ Linked s 7 5 65 d5 := by cases s <;> decide +kernel
theorem d5_safe : SafeDesc d5 := by decide +kernel
theorem d5_cells (b : Bool) : Cells b d5 := by
  cases b
  · exact romRow118
  · exact signCells_of_verify d5 d5_safe romRow118
theorem d5_spec : d5.t.Spec (caps.drop 6) := row118_spec

def d6 : Desc := ⟨117,371936,3,row117⟩
theorem d6_header (s : Bool) : Header s d6 ∧ Linked s 7 6 65 d6 := by cases s <;> decide +kernel
theorem d6_safe : SafeDesc d6 := by decide +kernel
theorem d6_cells (b : Bool) : Cells b d6 := by
  cases b
  · exact romRow117
  · exact signCells_of_verify d6 d6_safe romRow117
theorem d6_spec : d6.t.Spec (caps.drop 7) := row117_spec

def d7 : Desc := ⟨116,367244,3,row116⟩
theorem d7_header (s : Bool) : Header s d7 ∧ Linked s 7 7 65 d7 := by cases s <;> decide +kernel
theorem d7_safe : SafeDesc d7 := by decide +kernel
theorem d7_cells (b : Bool) : Cells b d7 := by
  cases b
  · exact romRow116
  · exact signCells_of_verify d7 d7_safe romRow116
theorem d7_spec : d7.t.Spec (caps.drop 8) := row116_spec

def d8 : Desc := ⟨115,362948,3,row115⟩
theorem d8_header (s : Bool) : Header s d8 ∧ Linked s 7 8 65 d8 := by cases s <;> decide +kernel
theorem d8_safe : SafeDesc d8 := by decide +kernel
theorem d8_cells (b : Bool) : Cells b d8 := by
  cases b
  · exact romRow115
  · exact signCells_of_verify d8 d8_safe romRow115
theorem d8_spec : d8.t.Spec (caps.drop 9) := row115_spec

def d9 : Desc := ⟨114,360340,2,row114⟩
theorem d9_header (s : Bool) : Header s d9 ∧ Linked s 7 9 65 d9 := by cases s <;> decide +kernel
theorem d9_safe : SafeDesc d9 := by decide +kernel
theorem d9_cells (b : Bool) : Cells b d9 := by
  cases b
  · exact romRow114
  · exact signCells_of_verify d9 d9_safe romRow114
theorem d9_spec : d9.t.Spec (caps.drop 10) := row114_spec

def d10 : Desc := ⟨113,357996,2,row113⟩
theorem d10_header (s : Bool) : Header s d10 ∧ Linked s 7 10 65 d10 := by cases s <;> decide +kernel
theorem d10_safe : SafeDesc d10 := by decide +kernel
theorem d10_cells (b : Bool) : Cells b d10 := by
  cases b
  · exact romRow113
  · exact signCells_of_verify d10 d10_safe romRow113
theorem d10_spec : d10.t.Spec (caps.drop 11) := row113_spec

def d11 : Desc := ⟨112,355908,2,row112⟩
theorem d11_header (s : Bool) : Header s d11 ∧ Linked s 7 11 65 d11 := by cases s <;> decide +kernel
theorem d11_safe : SafeDesc d11 := by decide +kernel
theorem d11_cells (b : Bool) : Cells b d11 := by
  cases b
  · exact romRow112
  · exact signCells_of_verify d11 d11_safe romRow112
theorem d11_spec : d11.t.Spec (caps.drop 12) := row112_spec

def d12 : Desc := ⟨111,354084,2,row111⟩
theorem d12_header (s : Bool) : Header s d12 ∧ Linked s 7 12 65 d12 := by cases s <;> decide +kernel
theorem d12_safe : SafeDesc d12 := by decide +kernel
theorem d12_cells (b : Bool) : Cells b d12 := by
  cases b
  · exact romRow111
  · exact signCells_of_verify d12 d12_safe romRow111
theorem d12_spec : d12.t.Spec (caps.drop 13) := row111_spec

def d13 : Desc := ⟨110,352516,2,row110⟩
theorem d13_header (s : Bool) : Header s d13 ∧ Linked s 7 13 65 d13 := by cases s <;> decide +kernel
theorem d13_safe : SafeDesc d13 := by decide +kernel
theorem d13_cells (b : Bool) : Cells b d13 := by
  cases b
  · exact romRow110
  · exact signCells_of_verify d13 d13_safe romRow110
theorem d13_spec : d13.t.Spec (caps.drop 14) := row110_spec

def d14 : Desc := ⟨109,351864,1,row109⟩
theorem d14_header (s : Bool) : Header s d14 ∧ Linked s 7 14 65 d14 := by cases s <;> decide +kernel
theorem d14_safe : SafeDesc d14 := by decide +kernel
theorem d14_cells (b : Bool) : Cells b d14 := by
  cases b
  · exact romRow109
  · exact signCells_of_verify d14 d14_safe romRow109
theorem d14_spec : d14.t.Spec (caps.drop 15) := row109_spec

def d15 : Desc := ⟨108,351340,1,row108⟩
theorem d15_header (s : Bool) : Header s d15 ∧ Linked s 7 15 65 d15 := by cases s <;> decide +kernel
theorem d15_safe : SafeDesc d15 := by decide +kernel
theorem d15_cells (b : Bool) : Cells b d15 := by
  cases b
  · exact romRow108
  · exact signCells_of_verify d15 d15_safe romRow108
theorem d15_spec : d15.t.Spec (caps.drop 16) := row108_spec

def d16 : Desc := ⟨107,350948,1,row107⟩
theorem d16_header (s : Bool) : Header s d16 ∧ Linked s 7 16 65 d16 := by cases s <;> decide +kernel
theorem d16_safe : SafeDesc d16 := by decide +kernel
theorem d16_cells (b : Bool) : Cells b d16 := by
  cases b
  · exact romRow107
  · exact signCells_of_verify d16 d16_safe romRow107
theorem d16_spec : d16.t.Spec (caps.drop 17) := row107_spec

def d17 : Desc := ⟨106,350684,1,row106⟩
theorem d17_header (s : Bool) : Header s d17 ∧ Linked s 7 17 65 d17 := by cases s <;> decide +kernel
theorem d17_safe : SafeDesc d17 := by decide +kernel
theorem d17_cells (b : Bool) : Cells b d17 := by
  cases b
  · exact romRow106
  · exact signCells_of_verify d17 d17_safe romRow106
theorem d17_spec : d17.t.Spec (caps.drop 18) := row106_spec

def d18 : Desc := ⟨105,350552,1,row105⟩
theorem d18_header (s : Bool) : Header s d18 ∧ Linked s 7 18 65 d18 := by cases s <;> decide +kernel
theorem d18_safe : SafeDesc d18 := by decide +kernel
theorem d18_cells (b : Bool) : Cells b d18 := by
  cases b
  · exact romRow105
  · exact signCells_of_verify d18 d18_safe romRow105
theorem d18_spec : d18.t.Spec (caps.drop 19) := row105_spec

def d19 : Desc := ⟨0,0,1,row000⟩
theorem d19_header (s : Bool) : Header s d19 ∧ Linked s 7 19 65 d19 := by cases s <;> decide +kernel
theorem d19_safe : SafeDesc d19 := by decide +kernel
theorem d19_cells (b : Bool) : Cells b d19 := by
  cases b
  · exact romRow000
  · exact signCells_of_verify d19 d19_safe romRow000
theorem d19_spec : d19.t.Spec (caps.drop 20) := row000_spec
end L7
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end
