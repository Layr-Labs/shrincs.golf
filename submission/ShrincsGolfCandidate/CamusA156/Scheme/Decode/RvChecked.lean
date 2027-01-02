-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Verify
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvReturn
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace Alternative2739.A156.LinkedDecode.Emit
theorem data_link :
  bytesToWordLE ((verifyImage.data.drop (8 * 21)).take 8)=0x5859fc55069988e6#64 ∧
  bytesToWordLE ((verifyImage.data.drop (8 * 3)).take 8)=252497605879411199#64 ∧
  bytesToWordLE ((verifyImage.data.drop (8 * 9)).take 8)=1301534050924800#64:=by decide +kernel
theorem verifyImage_fullSlice : (verifyImage.code.drop 2385).take 370=fullSlice:=by
 decide +kernel
attribute [local irreducible] verifyImage
theorem codeAt_fullSlice : CodeAt verifyImage 0x3544#64 fullSlice:=by
 refine ⟨by decide,by decide,by rw [fullSlice_length]; decide,?_⟩
 change fullSlice <+: verifyImage.code.drop 2385
 rw [← verifyImage_fullSlice]
 exact List.take_prefix 370 (verifyImage.code.drop 2385)
instance : HasFull verifyImage:=⟨codeAt_fullSlice⟩
end Alternative2739.A156.LinkedDecode.Emit
