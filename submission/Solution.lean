/-
A23411. Integration for the 2753-byte track, 2436 + 14438 + 6537 bytes.
Base zachfeemster-create A23475, PR 1197, 581dedde22c667632c61068316765ef6e066f7eb.
Reused the original logical programs, proof obligations, layout and key generator.
Physical signer and relocation proof from ocknamo-bit, PR 1199,
eaf3d00455679874153cf088c22616e12e3859f7, with the 1190-byte disk from
h0ng95, PR 1194, d7feb3ded25b6d4cd6515156cc9578f5f4afe164.
Physical verifier from ercw, PR 1198, a252721c5fdefe2be26a63fa883734f3ff8259b1,
including zachfeemster-create's descriptor paths and stride work.
Shared base from proofofhardness-a11y, PR 1193, 9b3b4adf9604fecedc9563a075b0fb69ca233d31.
Earlier contributors include hashsmasher420, jackylee0424, GumbiiDigital and stutxo.
Changes here combine those code and data layouts and adapt their size and
loading proofs. No new signature scheme or verification bound is claimed.
Source and license at https://github.com/Layr-Labs/shrincs.golf
-/
import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.J9Sec
namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.S2769
def submission:ShrincsGolf.Submission :=
  Machine.Survive.VfReloc.compactSubmission
theorem signature_bytes:submission.sizes.signature = 2753 := rfl
theorem layout_offsets:submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 23411 := by
  have h : submission.image = Machine.Survive.VfReloc.compactImages := rfl
  rw [h]
  exact Machine.Survive.VfReloc.algorithm_bytes
theorem certificate:ShrincsGolf.Certificate submission 550600 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9
end ShrincsGolf.Challenge
