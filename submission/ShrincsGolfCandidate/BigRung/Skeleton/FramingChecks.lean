/-
PLANNING SKELETON (ARCH stream). Never submitted. No `sorry` in this file.

Checks of the three oracle inputs that the skeleton defines (`Spec.randQuery`, `mdigQuery`, `odigQuery`)
against the byte offsets of `big/SPEC.md` section 3 and against `SecurityPlan.classOf`, by `decide`.
`Bytes n` is one little-endian bit vector: the field at byte offset `o` of width `b` bytes is
`extractLsb' (8 o) (8 b)`. The SPEC stream extends this file to the other eleven classes, then to whole
signatures (`Spec.Vectors`).
-/
import ShrincsGolfCandidate.BigRung.Skeleton.SecurityPlan

namespace ShrincsGolfCandidate.BigRung.Skeleton.FramingChecks

open ShrincsGolf

set_option exponentiation.threshold 1024

/-! ### Classes: tag in byte 0, block count -/

example : classOf (randQuery 0x0102 0x0304) = some .rand := by decide
example : classOf (mdigQuery 7 3 9) = some .mdig := by decide
example : classOf (odigQuery 2 5 1 0) = some .odig := by decide

/-! ### MDIG: counter in bytes 1-7, `R` in bytes 8-23, message in bytes 24-55, bytes 56-63 zero -/

example : (mdigQuery 0xABCDEF 0 0).2.extractLsb' 8 56 = 0xABCDEF := by decide
example : (mdigQuery 0 0x1122 0).2.extractLsb' 64 128 = 0x1122 := by decide
example : (mdigQuery 0 0 0x77).2.extractLsb' 192 256 = 0x77 := by decide
example : (mdigQuery 0xFFFFFFFFFFFFFF (-1) (-1)).2.extractLsb' 448 64 = 0 := by decide

/-! ### ODIG: layer in byte 1, height byte 2 zero, key index in bytes 3-7, counter in bytes 8-15, signed
value in bytes 16-31, bytes 32-63 zero -/

example : (odigQuery 3 0 0 0).2.extractLsb' 8 8 = 3 := by decide
example : (odigQuery 3 (-1) (-1) (-1)).2.extractLsb' 16 8 = 0 := by decide
example : (odigQuery 0 0x123456789A 0 0).2.extractLsb' 24 40 = 0x123456789A := by decide
example : (odigQuery 0 0 0x55 0).2.extractLsb' 64 64 = 0x55 := by decide
example : (odigQuery 0 0 0 0x99).2.extractLsb' 128 128 = 0x99 := by decide
example : (odigQuery 3 (-1) (-1) (-1)).2.extractLsb' 256 256 = 0 := by decide

/-! ### RAND: tag word in bytes 0-7, key in bytes 8-39, message in bytes 40-71, bytes 72-127 zero -/

example : (randQuery 0 0).2.extractLsb' 0 64 = 13 := by decide
example : (randQuery 0xAA 0).2.extractLsb' 64 256 = 0xAA := by decide
example : (randQuery 0 0xBB).2.extractLsb' 320 256 = 0xBB := by decide
example : (randQuery (-1) (-1)).2.extractLsb' 576 448 = 0 := by decide

end ShrincsGolfCandidate.BigRung.Skeleton.FramingChecks
