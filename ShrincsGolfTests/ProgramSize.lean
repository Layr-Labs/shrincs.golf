import ShrincsGolf

/-! Regression for the measured property used by Challenge.algorithm_bytes.
Imported by `ShrincsGolfTests`, so `lake build ShrincsGolfTests` checks it. -/
namespace ProgramSizeTest
open ShrincsGolf

def fixture : Submission where
  sizes := { signature := 8 }
  layout := { message := 0, secretKey := 32, publicKey := 64, signature := 96 }
  image
    | .keygen => { code := [0, 0], data := [1, 2, 3] }
    | .sign => { code := [0, 0, 0], data := [1, 2] }
    | .verify => { code := [0], data := [1, 2] }

-- Count every image's instructions and data, including repeated data.
example :
    (fixture.image .keygen).byteSize + (fixture.image .sign).byteSize +
    (fixture.image .verify).byteSize = 31 := by decide

-- Omitting embedded data would incorrectly claim 24 bytes.
example :
    (fixture.image .keygen).byteSize + (fixture.image .sign).byteSize +
    (fixture.image .verify).byteSize ≠ 24 := by decide
end ProgramSizeTest
