-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.SignImage
import ShrincsGolfCandidate.CamusA156.Compact.MatchSource
import ShrincsGolfCandidate.CamusA156.Compact.Certified

set_option autoImplicit false
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv A156.Sign A156.Shrink A156.Shrink.Witness
open A156.Assembly
def signer := Depot.image bundle
theorem sign_size : signer.byteSize = 66828 := Depot.image_size width
theorem sign_sim : Simulation signer Depot.extra := Depot.simulation ready identical width decoded
theorem sign_transfer : Transfer Close.image signer := ofSimulation sign_sim Depot.extra_le
theorem sign_cert (spec : A156.Bounded.Reduced) : Certificate (candidate signer) 530708 :=
  installSmall (im:=signer) (by rw [sign_size];decide) sign_transfer spec
end A156.Compact
