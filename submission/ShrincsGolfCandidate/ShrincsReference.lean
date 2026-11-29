import ShrincsGolfCandidate.LegacyGolf

/-!
# Stateless SHRINCS reference target

Candidate 1 in Table 6 of the BlockstreamResearch SPHINCS-Parameters report:
https://blockstreamresearch.github.io/SPHINCS-Parameters/site/report.pdf
Cost formulas:
https://github.com/BlockstreamResearch/SPHINCS-Parameters/blob/60c410f2ffe1acb2da5e8c52d3c6115e7c9a450b/site/stateless.html

This module checks the report's compression-cost arithmetic and WOTS+ functional
correctness. `ShrincsSha2.lean` supplies the executable SHA2 reference, including
FORS, the full hypertree, serialization, and end-to-end correctness.
Neither module exports a competition Certificate.
`ShrincsRawOracle` supplies a separate contest-oracle instantiation, with functional
correctness and input-block bounds proved in its companion modules. The report's
cached-SHA2 arithmetic below is distinct from those raw-query bounds. Security and
RISC-V refinement remain unproved.
-/

namespace ShrincsGolfCandidate.ShrincsReference

abbrev Digest := BitVec 128

/-- These reference tuples all use 16-byte digests and base-16 WOTS+. -/
structure Parameters where
  height : Nat
  layers : Nat
  forsTrees : Nat
  forsHeight : Nat
  deriving DecidableEq, Repr

def baseline : Parameters := ⟨63, 7, 14, 12⟩
def candidate1 : Parameters := ⟨45, 5, 10, 13⟩
def candidate2 : Parameters := ⟨45, 5, 8, 16⟩

def digestBytes : Nat := 16
def wotsBase : Nat := 16
def messageChains : Nat := 32
def checksumChains : Nat := 3
def wotsChains : Nat := messageChains + checksumChains

/-- Cached-public-seed SHA-256 convention: compressed address + values + padding. -/
def tweakCompressions (values : Nat) : Nat :=
  (176 + 128 * values + 65 + 511) / 512

def Parameters.signatureBytes (p : Parameters) : Nat :=
  digestBytes * (1 + p.forsTrees * (p.forsHeight + 1) + p.height + p.layers * wotsChains)

def Parameters.keygenCompressions (p : Parameters) : Nat :=
  let leaves := 2 ^ (p.height / p.layers)
  leaves * (wotsChains * wotsBase + tweakCompressions wotsChains) + (leaves - 1)

def Parameters.signingCompressions (p : Parameters) : Nat :=
  p.forsTrees * 2 ^ p.forsHeight * 3 - p.forsTrees + tweakCompressions p.forsTrees +
    4 + p.layers * p.keygenCompressions

/-- Three base-16 digits suffice for the maximum WOTS checksum, 480. -/
def checksumDigitSum (checksum : Nat) : Nat :=
  checksum % 16 + checksum / 16 % 16 + checksum / 256 % 16

set_option maxRecDepth 10000 in
/-- Message-chain verification work is the checksum. Checksum chains contribute
45 minus its digit sum. This exhaustively checks every possible checksum. -/
theorem wotsVerificationBound (checksum : Fin 481) :
    checksum.val + (45 - checksumDigitSum checksum.val) ≤ 510 := by
  revert checksum
  decide

def Parameters.verificationCompressions (p : Parameters) : Nat :=
  2 + p.forsTrees * (p.forsHeight + 1) + tweakCompressions p.forsTrees +
    p.layers * (510 + tweakCompressions wotsChains) + p.height

/-- Report size and keygen/sign arithmetic only. The current verification
constraint measures total RISC-V cycles, not cached-SHA2 compressions. -/
def Parameters.ReportSizeAndSigningFit (p : Parameters) : Prop :=
  p.layers > 0 ∧ p.height % p.layers = 0 ∧
  p.signatureBytes ≤ LegacyGolf.MAX_SIGNATURE_BYTES ∧
  p.keygenCompressions ≤ LegacyGolf.BUDGET_KEYGEN ∧
  p.signingCompressions ≤ LegacyGolf.BUDGET_SIGN

theorem baseline_costs :
    baseline.signatureBytes = 7856 ∧
    baseline.keygenCompressions = 292351 ∧
    baseline.signingCompressions = 2218483 ∧
    baseline.verificationCompressions = 3891 := by decide

theorem candidate1_costs :
    candidate1.signatureBytes = 5776 ∧
    candidate1.keygenCompressions = 292351 ∧
    candidate1.signingCompressions = 1707512 ∧
    candidate1.verificationCompressions = 2790 := by decide

theorem candidate1_reportSizeAndSigningFit : candidate1.ReportSizeAndSigningFit := by
  unfold Parameters.ReportSizeAndSigningFit
  decide

theorem candidate2_costs :
    candidate2.signatureBytes = 5712 ∧
    candidate2.signingCompressions = 3034618 := by decide

theorem candidate2_reportSizeAndSigningFit : candidate2.ReportSizeAndSigningFit := by
  unfold Parameters.ReportSizeAndSigningFit
  decide

/-! ## WOTS+ functional core

The hash argument includes the chain position. Its concrete address encoding,
random-oracle implementation, security proof, and RISC-V refinement are separate
obligations. The following holds for every hash function and every digit vector.
-/

abbrev ChainHash := Nat → Digest → Digest

def chain (hash : ChainHash) (start : Nat) : Nat → Digest → Digest
  | 0, value => value
  | count + 1, value => chain hash (start + 1) count (hash start value)

theorem chain_append (hash : ChainHash) (first second start : Nat) (value : Digest) :
    chain hash start (first + second) value =
      chain hash (start + first) second (chain hash start first value) := by
  induction first generalizing start value with
  | zero => simp [chain]
  | succ first ih =>
    simpa [Nat.succ_add, chain, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (start + 1) (hash start value)

abbrev Digits := Fin 35 → Fin 16
abbrev ChainValues := Fin 35 → Digest
abbrev WotsHash := Fin 35 → ChainHash

/-- Message digits, most significant nibble first, as in base_2b in FIPS 205. -/
def messageDigit (message : Digest) (i : Fin 32) : Fin 16 :=
  ⟨message.toNat / 16 ^ (31 - i.val) % 16, Nat.mod_lt _ (by decide)⟩

def checksum (message : Digest) : Nat :=
  ∑ i : Fin 32, (15 - (messageDigit message i).val)

theorem checksum_le (message : Digest) : checksum message ≤ 480 := by
  unfold checksum
  calc
    _ ≤ ∑ _i : Fin 32, (15 : Nat) :=
      Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
    _ = 480 := by decide

/-- The three checksum nibbles are also most significant first. FIPS 205's
left shift before byte conversion yields these same three digits. -/
def encode (message : Digest) : Digits := fun i =>
  if h : i.val < 32 then messageDigit message ⟨i.val, h⟩
  else ⟨checksum message / 16 ^ (34 - i.val) % 16, Nat.mod_lt _ (by decide)⟩

def wotsSign (hash : WotsHash) (secret : ChainValues) (digits : Digits) : ChainValues :=
  fun i => chain (hash i) 0 (digits i).val (secret i)

def wotsRecover (hash : WotsHash) (signature : ChainValues) (digits : Digits) : ChainValues :=
  fun i => chain (hash i) (digits i).val (15 - (digits i).val) (signature i)

def wotsPublic (hash : WotsHash) (secret : ChainValues) : ChainValues :=
  fun i => chain (hash i) 0 15 (secret i)

theorem wots_correct (hash : WotsHash) (secret : ChainValues) (digits : Digits) :
    wotsRecover hash (wotsSign hash secret digits) digits = wotsPublic hash secret := by
  funext i
  have bound : (digits i).val ≤ 15 := Nat.le_of_lt_succ (digits i).isLt
  have composed := chain_append (hash i) (digits i).val (15 - (digits i).val) 0 (secret i)
  simpa [wotsRecover, wotsSign, wotsPublic, Nat.add_sub_of_le bound] using composed.symm

set_option maxHeartbeats 2000000 in
/-- This bound is for the actual encoded message and checksum chain digits. -/
theorem encoded_verification_steps (message : Digest) :
    (∑ i : Fin 35, (15 - (encode message i).val)) ≤ 510 := by
  have split :
      (∑ i : Fin 35, (15 - (encode message i).val)) =
        checksum message + (45 - checksumDigitSum (checksum message)) := by
    rw [Fin.sum_univ_add (a := 32) (b := 3)]
    have first : (∑ i : Fin 32, (15 - (encode message (Fin.castAdd 3 i)).val)) =
        checksum message := by
      apply Finset.sum_congr rfl
      intro i _
      simp [encode, i.isLt]
    rw [first]
    refine congrArg (fun n : Nat => checksum message + n) ?_
    simp [Fin.sum_univ_succ, encode, checksumDigitSum]
    omega
  rw [split]
  exact wotsVerificationBound ⟨checksum message, Nat.lt_succ_of_le (checksum_le message)⟩

-- Encoding checks cover nibble order and the checksum's implicit left padding.
example : checksum 0 = 480 ∧
    (encode 0 32).val = 1 ∧ (encode 0 33).val = 14 ∧ (encode 0 34).val = 0 := by
  decide

example : checksum (BitVec.allOnes 128) = 0 ∧
    (encode (BitVec.allOnes 128) 0).val = 15 ∧
    (encode (BitVec.allOnes 128) 32).val = 0 := by
  decide

example :
    (encode 0x0123456789abcdef0123456789abcdef 0).val = 0 ∧
    (encode 0x0123456789abcdef0123456789abcdef 1).val = 1 ∧
    (encode 0x0123456789abcdef0123456789abcdef 31).val = 15 ∧
    checksum 0x0123456789abcdef0123456789abcdef = 240 := by
  decide

/-!
## Competition integration status

Completed functional groundwork:

* `ShrincsCompact` maps the 32-byte secret to SK.seed || SK.prf and stores the
  16-byte public root, with a shared public seed. Signing reconstructs the root.
* `ShrincsRawOracle` lowers every primitive, including secret PRFs and PRF_msg,
  to framed contest-oracle requests.
* `ShrincsRawOracleCorrectness` proves honest correctness for every raw hash
  function. `ShrincsRawProgramBounds` proves keygen/sign/verify input-block
  ceilings of 292351/2086954/3041 over every possible oracle response.
* `ShrincsRawEncoding` proves injectivity of complete typed requests on their
  representable domain, including primitive separation, compact/full addresses
  and node-list boundaries. `ShrincsQueryDomain` proves that every query of
  keygen/sign/verify lies in that domain for every typed-oracle response.
* `ShrincsAddressDomain` proves that the public component address constructors
  are canonical and fit both encodings, with request injectivity on this domain.
  `ShrincsPublicQueries` proves every public tweak in keygen/sign/verify has
  such an origin, over all responses and arbitrary fixed-width signatures.
  Thus the checked public-address projection does not lose identity, and every
  public tweak uses the compact raw format, including on rejecting paths.
* `ShrincsMachine` supplies three compiled RV64IM images, with kernel proofs of
  admission (image sizes and buffer layout) and instruction decoding.
  `ShrincsMachineSource` embeds the C source, pinned build, diagnostic runner
  and reproduction driver. `ShrincsMachineTests` executes trusted interpreter
  checkpoints and complete verification examples.
* `ShrincsCertification` proves the bridges from universal execution facts to
  completeness over all messages and the exact exponential-moment obligations,
  including unreached and failing programs. Its certificate assembly theorem
  explicitly requires output refinement, machine block bounds, universal
  verification cycles, security and termination; these hypotheses remain open.
* `ShrincsRawSecurity` proves that adaptive fresh queries hit a preselected
  128-bit target with probability at most Q / 2^128 under an actual-run call
  budget, with free private coins, cache reuse and full 256-bit answers.
  Removing the monitor preserves the original random-oracle answers and cache.
* `ShrincsWotsSecurity` proves deterministic WOTS+ forgery extraction, including
  changed signatures on previously signed messages, and instantiates it with
  the actual raw primitives. Its chain lemma identifies computed preimage and
  collision values. The pinned `WotsInjectivity` proof supplies the message
  encoding fact; raw request injectivity connects public collisions to distinct
  raw queries. These witnesses still need a query-trace reduction and a
  probability bound; their existence is not an unforgeability theorem.

Check the new security lemmas with the documented staging project:
`lake --dir .cache/reference-build build ShrincsGolfCandidate.ShrincsRawSecurity ShrincsGolfCandidate.ShrincsWotsSecurity`.

The reference, tests and contract-dependent bounds now use the three-program
contract from PRs #9, #10 and #11. Verification takes the signature directly;
the functional candidate has no expansion, witness or cache interface. The
verification arithmetic separately identifies the HASH charge and total-cycle
ceiling. `ShrincsContract` uses the exact `LegacyGolf.Program`, `Input` and `Output`
types, maps verification to acceptance/rejection, and preserves honest
correctness and block bounds. PR #5 is stacked on PR #11 while those contract
changes are reviewed.

Remaining work:

1. Prove the security reduction for the actual raw instantiation and shared
   public seed. Request-encoding injectivity, secret-PRF address representability
   and structured public-address separation are now proved; they do not bound
   forgery probability. Connect the WOTS+ witnesses and Merkle/FORS extraction
   to the actual shared-oracle transcript, including preimage targets that must
   be hidden or fixed before the relevant query. Prove the adaptive FORS
   target-subset bound for up to 2^40 signing requests and combine all events
   into the target strong-unforgeability bound Q / 2^127. This is the main
   unresolved proof risk; the fresh-target lemma alone does not cover it.
2. Prove refinement, memory-access validity and termination of the implemented
   RISC-V images on all inputs. Image-size/layout admission is already proved.
   Prove that their machine compression counters satisfy the functional block
   ceilings; `ShrincsCertification.candidate_budgets` then supplies the target
   compression-moment obligations, and output refinement supplies completeness.
   Prove total verification cycles, including ordinary instructions and failed
   runs, are at most C with C <= 200 * 5776 = 1155200. A hash-block bound alone
   is not this machine-cycle proof.
3. Apply the conditional certificate assembly theorem to the completed proofs,
   replace Solution.lean/claim.json with Candidate 1,
   and obtain acceptance from the supported Linux verifier.

The currently bundled candidate has a separate legacy security proof and a
different construction. None of its security or machine-code proof obligations
is discharged by this module.
-/

end ShrincsGolfCandidate.ShrincsReference

#print axioms ShrincsGolfCandidate.ShrincsReference.candidate1_reportSizeAndSigningFit
#print axioms ShrincsGolfCandidate.ShrincsReference.wotsVerificationBound
#print axioms ShrincsGolfCandidate.ShrincsReference.wots_correct
#print axioms ShrincsGolfCandidate.ShrincsReference.encoded_verification_steps
