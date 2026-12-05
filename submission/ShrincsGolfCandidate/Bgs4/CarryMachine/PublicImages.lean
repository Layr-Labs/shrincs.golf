import ShrincsGolfCandidate.Bgs4.CarryMachine.Images
import ShrincsGolfCandidate.Bgs4.CarryPublicScheme
import ShrincsGolfCandidate.CompactKeygenBgs4.Compact

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.PublicImages
open ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.Bgs4

def submission : Submission where
  sizes := CarryPublicWire.carrySizes
  layout := bgs4Layout
  image p := match p with
    | .keygen => CompactKeygenBgs4.Compact.keygenImage
    | .sign => CarryMachine.Images.signImage
    | .verify => CarryMachine.Images.verifyImage

set_option maxRecDepth 16000 in
theorem admission : submission.Admission := by decide +kernel

set_option maxRecDepth 16000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
      (submission.image .verify).byteSize = 20328 := by decide +kernel

theorem initial_sign (sk : SecretKey) (msg : Message) :
    initialState submission .sign (sk,msg) = initialState CarryMachine.Images.submission .sign (sk,msg) := rfl

theorem initial_keygen (sk : SecretKey) :
    initialState submission .keygen sk = initialState CompactKeygenBgs4.Compact.submission .keygen sk := rfl

end ShrincsGolfCandidate.Bgs4.CarryMachine.PublicImages
