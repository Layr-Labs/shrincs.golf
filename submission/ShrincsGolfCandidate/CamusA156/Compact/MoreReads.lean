-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Leaf

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156 A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal A156.VerifyWalk.Owner A156.VerifyWalk.Merkle
open A156.LinkedDecode A156.CodecMachine A156.Clock.Local.Layer
open Rebuilt.VerifyWalk
attribute [local irreducible] verifyImage
variable {s t : MachineState} {v : Codec.CodecValue}

namespace Rebuilt.VerifyWalk.Paths
theorem weights_extract {s : MachineState}
    (data : Rebuilt.Clock.Local.Layer.StaticData s) : Weights s := by
  intro i hi
  have adr : alignToDword (powAddr i)=word (0xfce680 + 8*(71+i/4)):=by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,pow_nat _ hi,word_num (by omega)]
    omega
  have off : byteOffset (powAddr i) / 2=i%4:=by
    rw [byteOffset_eq,pow_nat _ hi]; omega
  rw [MachineState.getHalfword,adr,off,Rebuilt.Clock.Local.Layer.original data _ (by omega) (by left; omega)]
  exact table_exact ⟨i,hi⟩
end Rebuilt.VerifyWalk.Paths
