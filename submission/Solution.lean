import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.R50Vm

/-!
R50 composition: exact VM2 keygen and the explicitly selected R50 fold_ok8
signer/verifier on the public #809 source. Original guest keygenImage and
submission69 are retained for the simulation proof. The wrapper below changes
only the public submission's keygen selection.

Source credits: altantosun's 2758-byte construction, GumbiiDigital's #809 shared
fold, yukonautominer's #804 image lineage, and abhay's public #811 guest safety
proof API (Apache-2.0). R50 contributes the 508-byte material keygen reduction,
the separate 8-byte fold_ok reduction, and this exact executable composition.
This source draft still requires its own complete build and certificate audit.
-/

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Machine

def images : Program → Riscv.Image :=
  YukonR50.VmImageLink.replaceKeygen images69

def submission : ShrincsGolf.Submission := Top.sub69 layout69 images

theorem signature_bytes : submission.sizes.signature = 2758 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 19300 := by
  rw [show submission.image .keygen = ShrincsGolfCandidate.R50.SemanticVm.vmImage from rfl,
      show submission.image .sign = signImage from rfl,
      show submission.image .verify = verifyImage from rfl,
      ShrincsGolfCandidate.R50.SemanticVm.image_bytes, sign_byteSize, verify_byteSize]

private theorem admission : submission.Admission := by decide +kernel

theorem certificate : ShrincsGolf.Certificate submission 551600 :=
  SearchP.certificateP admission
    (fun
      | .keygen => YukonR50.VmKeygen.keygen_ok images69
      | .sign => sign_all
          (htTree_spec treeAt_SG treeP_SG treeX_SG Sr.TopE.ms_spec_sign)
          Sr.TopE.ms_spec_sign
          (HtS.TR.tree_round (htTreeU_spec Sr.UO.msU))
      | .verify => verify_ok rfl)
    (verify_cycles rfl) (by decide)

end ShrincsGolf.Challenge
