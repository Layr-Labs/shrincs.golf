import ShrincsGolfCandidate.Bgs4.Params

/-!
# Transmitted signature size (`2,895 B`, digest carry)

The programs keep working on the `2,899 B` wire of `SchemeCodec` (`Bytes S_BYTES`). With the digest carry the
signer clears the eight carried bits of the level-0 authentication node of each hypertree layer; on the wire
these are the whole bytes `2340`, `2476`, `2612`, `2763` (`Codebook.carryOff_wire`). The transmitted signature
drops them (`PublicWire`).

These definitions live in their own module so that `Params.lean` (imported by every other module) is untouched;
the names are the ones `Params.lean` uses in the c312a783 lineage, so they can be moved there verbatim.
-/

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf

/-- Transmitted signature bytes: the internal `2,899 B` wire without its four carried bytes. -/
def PUB_BYTES : Nat := 2895

def pubSizes : Sizes := ⟨PUB_BYTES⟩

/-- Claimed verification-cycle bound on the transmitted format: `200` cycles per transmitted byte. -/
def C_LIMIT_PUB : Nat := 579000

/-- `2,356` verification compressions stay under the transmitted-size cap `⌊4121 · 2895 / 5024⌋ = 2374`. -/
theorem verify_blocks_le_pub :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * PUB_BYTES := by decide

theorem verify_cycles_limit_pub : C_LIMIT_PUB ≤ PUB_BYTES * VERIFICATION_CYCLES_PER_BYTE := by decide

end ShrincsGolfCandidate.Bgs4
