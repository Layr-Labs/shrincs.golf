import ShrincsGolfCandidate.Bgs4.Machine.WidthHookMirror
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftMirror
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base WidthLift

instance signMirrorPhysical : Mirror signMirror where
  im := WidthImages.signImage
  steps := ordinary_sign
instance verifyMirrorPhysical : Mirror verifyMirror where
  im := WidthImages.verifyImage
  steps := ordinary_verify

end ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
