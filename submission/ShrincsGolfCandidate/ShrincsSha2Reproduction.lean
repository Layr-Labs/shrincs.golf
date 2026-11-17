/-!
# Reproducing the Candidate 1 SHA2 reference checks

This file contains documentation only. The independent generator is embedded here
because the submission source policy admits only Lean modules. It uses Python's
hashlib/hmac and byte-oriented algorithms, independently of the Lean source.
It is a regression oracle, not production cryptography or an acceptance verifier.

From the repository root, after installing the pinned Lean/Lake dependencies:

```sh
python3 - <<'PY_SETUP'
from pathlib import Path
import shutil
root = Path.cwd().resolve()
stage = root / '.cache' / 'reference-build'
stage.mkdir(parents=True, exist_ok=True)
for name in ['lakefile.lean', 'lake-manifest.json', 'lean-toolchain', 'ShrincsGolf.lean']:
    shutil.copyfile(root / name, stage / name)
with (stage / 'lakefile.lean').open('a') as config:
    config.write('\nlean_exe shrincsReferenceTests where\n'
                 '  root := `ShrincsGolfCandidate.ShrincsSha2Tests\n'
                 '\nlean_exe shrincsFullOracleTests where\n'
                 '  root := `ShrincsGolfCandidate.ShrincsFullOracleTests\n'
                 '\nlean_exe shrincsRawOracleTests where\n'
                 '  root := `ShrincsGolfCandidate.ShrincsRawOracleTests\n')
for name, target in [('.lake', root / '.lake'), ('ShrincsGolf', root / 'ShrincsGolf'),
                     ('ShrincsGolfCandidate', root / 'submission' / 'ShrincsGolfCandidate')]:
    link = stage / name
    if not link.exists():
        link.symlink_to(target, target_is_directory=True)
source = (root / 'submission/ShrincsGolfCandidate/ShrincsSha2Reproduction.lean').read_text()
begin = '# BEGIN INDEPENDENT GENERATOR' + '\n'
end = '# END INDEPENDENT GENERATOR'
code = source.split(begin, 1)[1].split(end, 1)[0]
(stage / 'reference.py').write_text(code)
PY_SETUP
python3 .cache/reference-build/reference.py .cache/reference-build/fixture
python3 - <<'PY_COMPACT'
from pathlib import Path
import runpy
generator = runpy.run_path('.cache/reference-build/reference.py')
generator['main'].__globals__['OPT_RAND'] = bytes(16)
generator['main'](Path('.cache/reference-build/fixture-zero-randomizer'))
PY_COMPACT
lake --dir .cache/reference-build build ShrincsGolfCandidate.ShrincsSha2Tests
lake --dir .cache/reference-build build shrincsReferenceTests
.lake/build/bin/shrincsReferenceTests --full
lake --dir .cache/reference-build build shrincsFullOracleTests
.lake/build/bin/shrincsFullOracleTests
lake --dir .cache/reference-build build shrincsRawOracleTests
.lake/build/bin/shrincsRawOracleTests
```

The full test recomputes key generation and signing, compares every output byte
with the embedded independent vector, and checks verification and malformed or
modified input rejection. Runtime tests are not used inside any proof term.
For a shorter verification-only run without native compilation, use:
`lake --dir .cache/reference-build env lean --run submission/ShrincsGolfCandidate/ShrincsSha2Tests.lean`.
Native compilation is recommended for full key generation and signing.

The same executable also checks `ShrincsCompact`: the 32-byte secret splits into
SK.seed and SK.prf, the stored public key is the 16-byte root, and the public seed
is a shared protocol parameter. Deterministic signing uses a zero opt_rand and
recomputes the root. Its independent fixture has signature SHA-256
`98b2b19d8309fd88862574666147224b0e221004b315ead4a8d31111902acd69`.
The full run compares every byte of both signature variants. Kernel proofs cover
lossless little-endian conversion, compact honest verification, and injectivity of
the separate raw-oracle request framing below 2^32 payload bytes.

The bundled `Solution.lean` and `claim.json` still describe a different legacy
candidate. Running `python3 verifier/check_submission.py submission` rejects that
old claim under the current S/C/layout schema. It is not a Candidate 1 acceptance
check; replacing the claim requires the remaining RISC-V and security proofs.

## Machine implementation

`ShrincsMachineSource.lean` gives a separate reproducible RV64IM build and
machine-test driver. The three images in `ShrincsMachine.lean` are 1,620, 6,112
and 3,492 bytes; Lean proves image admission and instruction decoding.
`ShrincsMachineTests.lean` runs the trusted interpreter. The driver checks the
independent fixture, exact hash charges, three deterministic oracles, 33 altered
inputs, and interpreter agreement. See that module for its toolchain and commands.

`ShrincsCertification.lean` supplies the completeness and compression-moment
bridges and conditional certificate assembly. Its required machine-refinement,
block-count, cycle, security and termination hypotheses have not been proved.
The images and successful diagnostics do not supply a competition certificate.

## Compiled HASH slice proof

```sh
lake --dir .cache/reference-build build ShrincsGolfCandidate.ShrincsHashSliceExecution
```

`ShrincsRv` connects symbolic ordinary steps to the current contest interpreter,
including memory checks and the 300-cycle HASH-block charge. `ShrincsRvPath`
follows fixed-size loops only when their branch targets are known; its soundness
theorem requires all generated memory obligations. `ShrincsRvTactic` produces
execution witnesses whose equalities are checked by kernel reflexivity.

`ShrincsHashSlice` proves the actual keygen image's inlined raw helper for a
16-byte value and SP `0x10000`: PCs `0x14f0` through `0x1594`, with HASH at
`0x1574` and continuation at `0x1598`. All 42 prepared payload bytes, the domain
byte and the complete 256-bit oracle answer remain symbolic. The request is
exactly the domain byte, little-endian length 42, payload and zero padding.
The image copies all 32 answer bytes into the output buffer.

`ShrincsHashSliceExecution.execute_from_state` proves exact equality of oracle
computations for arbitrary continuation fuel under the stated PC, SP and length
preconditions. `execute_prefix` reaches the continuation after 588 instructions,
with exactly 887 cycles and one compression. The prefix is `unfinished` because
the caller continues; it does not execute HALT. `result_buffer`, `result_pc`
and `result_sp` specify its output and continuation state.

This closes one compiled slice, not all helper instances. Call-site reachability,
other payload sizes and stack positions, parent `tweak` encoding/packing, whole
program refinement, security and final certificate obligations remain open.

## Security proof foundations

After the staging setup above, check the security modules with:

```sh
lake --dir .cache/reference-build build ShrincsGolfCandidate.ShrincsSecurityGame \
  ShrincsGolfCandidate.ShrincsRawSecurity ShrincsGolfCandidate.ShrincsWotsSecurity \
  ShrincsGolfCandidate.ShrincsSecretSampling ShrincsGolfCandidate.ShrincsForsOccupancy \
  ShrincsGolfCandidate.ShrincsOracleEvent \
  ShrincsGolfCandidate.ShrincsSecurityCutoff \
  ShrincsGolfCandidate.ShrincsRandomizerRawBridge \
  ShrincsGolfCandidate.ShrincsCertification
```

`ShrincsTranscript` records the shared raw-oracle transcript, proves erasure,
and proves that its tally equals the contract's actual counter. Fresh and
cached hash queries both cost one; private coins cost zero.
`ShrincsSecurityGame` defines the functional game with the contract's signing
log, lifetime and strong freshness. Its machine specialization equals
`Submission.securityExperiment`, including the actual-run budget event.
The transcript is internal proof instrumentation, not an adversary input.

The machine security transfer requires both functional security and
`OracleRefines`, equality of the programs' entire oracle computations.
Neither premise has been proved for Candidate 1. This stronger refinement
also implies the existing deterministic `OutputRefines`; output equality
alone does not supply the security transfer.

### Occupancy arithmetic and adaptive search

`ShrincsForsOccupancy.average_binomial` identifies its Bernoulli recurrence with
the complete binomial sum, including every tail term. `average_falling` proves
all factorial moments from that recurrence. The tenth-moment identity and
`(n)_j ≤ n^j` then give, for `n ≤ 2^40` and `R ~ Bin(n, 2^-45)`:

```
E[(1 - (1 - 1/8192)^R)^10]
  ≤ E[R^10] / 2^130
  ≤ (955682169273761 / 1125899906842624) / 2^130
  < 1 / 2^130.
```

These are exact rational inequalities checked by Lean, without floating-point
summation, a Poisson approximation or a dropped tail. The recurrence is still a
model: `candidate_binomial_bound` is not a theorem about the signing game.
The parameter model used for comparison is pinned at:
https://github.com/BlockstreamResearch/SPHINCS-Parameters/blob/fbab964ce23968cf14341ea5f1295cfaf50f1f30/docs/model.md
Its preimage/FORS maximum motivates query-class accounting, but does not prove
that accounting for this raw-oracle construction.

`ShrincsOracleEvent.fresh_event_budget` handles an arbitrary fixed Boolean rule
on a raw request and its complete 256-bit answer. A uniform density bound `ε`
at each fresh request gives `Pr[hit ∧ actual calls ≤ Q] ≤ Q * ε`, with adaptive
queries, free coins and charged cache hits. `monitored_erases` preserves the
ordinary shared oracle. `sampled_rule_budget` extends this to a history sampled
before the search, even when the searcher sees that entire history: the bound
uses its expected density. These theorems require the rule/history to be fixed
before the search; they do not permit replacing an interleaved signing history
by independent samples without a coupling proof.

`ShrincsSecretSampling.uniform_halves` proves the joint distribution of the two
128-bit secret halves. `keygen_join` and `keygen_ignores_randomizer` prove that
the complete raw key-generation computation depends only on `SK.seed`. They
preserve the queries as well as the result. This does not prove that `SK.seed`
stays hidden given the public root, or that `SK.prf` stays hidden after signing.

### Actual-run cutoff and the randomizer cache comparison

`ShrincsQueryCutoff.cut` stops a proof computation before a query would exceed
its remaining budget. `cut_bound` supplies a structural bound for any original
adaptive computation; `cut_cost` bounds every measured execution, including
aborted ones. `cut_event` preserves precisely the original event within budget,
with arbitrary observations of its answer, cost and final handler state.
Zero-cost queries remain unrestricted. The cutoff does not supply a default
answer after exhaustion.

`ShrincsSecurityCutoff.machine_game` specializes this equality directly to
`Submission.securityExperiment`, without a machine-refinement assumption:

```
Pr[cutoff game returns some true]
  = Pr[original game wins and actual hash calls <= Q].
```

The functional-game specialization is checked too. Both use the contract's
shared cache and `hashCost`: honest work, adversarial work and repeated hash
calls are charged; private coins are free. This equality is needed before
using a structural query bound in an identical-until-bad argument. Restricting
only the final call count after two executions have diverged would not justify
the same bound.

`ShrincsRandomizerEncoding` defines the exact Candidate 1 PRF-message frame,
using the 128-bit randomizer key, zero optional randomizer and 32-byte message.
Its request is injective in the key/message pair. The proof-only decoder
accepts exactly these frames, and a raw request fixed independently of a fresh
uniform key guesses that key with probability at most `2^-128`.
Canonical cache keys coincide exactly when their raw requests coincide.

`ShrincsRandomizerCoupling` compares a separate-cache ideal interface with a
merged interface that identifies public raw requests with matching internal
PRF-message requests. The ideal answer handler ignores the key; its private
flag records a matching public request. Flag erasure preserves the full
output/cache computation. `bad_probability_eq` and `distance_le_key_guess`
prove identical-until-bad comparison, retaining all 256 answer bits and
deterministic repeated-request behavior.

`ShrincsRandomizerRawBridge.empty_cache_simulation` identifies that merged
interface with the actual `HashSpec.randomOracle` from an empty cache, for
every adaptive interface program. `simulation` also handles existing caches
that satisfy the stated relation. `related_update` proves that fresh replies
preserve the relation; cached replies and free coins are covered by the same
simulation.

These results do not yet give a numerical adaptive exposure bound for the
signing game. The actual signer must be expressed through the interface with
a continuation independent of `SK.prf`, and the ideal flag probability must
be bounded after sampling that hidden key and applying the query cutoff.
`SK.seed` exposure and the other forgery events remain separate obligations.

### Remaining security-feasibility obligations

The occupancy calculation leaves room in the requested `Q / 2^127` bound, but
G1 remains open. In particular, the following scheme-specific arguments are
not supplied by these modules:

- Couple the actual shared-oracle game to independent secret/randomizer draws,
  with explicit seed-guess and prior-message-hash-query events. Repeated
  messages reuse the deterministic randomizer and are not fresh samples.
- Prove that digest parsing gives a uniform 45-bit instance index and ten
  independent 13-bit leaf indices, and justify the independent signing tape
  used by the occupancy calculation in the adaptive game.
- Extract a covered event from every fresh accepted full signature, including
  same-message forgeries, altered authentication paths and earlier queries at
  addresses whose honest targets have not yet been revealed.
- Bound those events with shared actual-call accounting. Independent
  `Q / 2^128` bounds cannot be added for each primitive: two such terms already
  consume the entire budget before any positive FORS contribution.

No exposure assumption, history-independence assumption or cryptographic
security premise is exported as an axiom. The full functional security theorem,
its machine transfer and the final certificate remain unproved.

## Scope and accounting

- The reference target is Table 6 Candidate 1, (h,d,k,a,w)=(45,5,10,13,16).
  It uses SLH-DSA-style WOTS+/FORS, not the experimental C++ WOTS+C/PORS+FP scheme.
- The message interface is the FIPS internal interface, without an external
  context/prehash prefix. The test message is 32 bytes.
- SHA2 public keys contain two 16-byte values: public seed and tree root.
  Expanded secret keys contain four: SK.seed, SK.prf, PK.seed and PK.root.
- The Python generator reuses a cached SHA256 state after the 64-byte public-seed
  prefix. Its counter excludes initializing that state. The Lean reference hashes
  the complete prefix and does not claim the same operation count.
- For this fixture the generator reports keygen=292351, sign=1707516 and
  verify=1502 cached compression blocks. Signing builds the complete final tree.
  The report formula gives sign=1707512 because its message-hash overhead is four
  blocks, whereas this exact 32-byte-message HMAC/H_msg sequence uses eight.
  The report's 2790 worst-case verification formula likewise uses two H_msg blocks;
  this concrete H_msg sequence uses four. Neither formula is a RISC-V bound.
- The contest has a different oracle and fixed 32-byte secret/16-byte public-key
  interface. The functional compact adapter still needs a security argument for
  the shared public seed. `ShrincsOracleWire` proves a request encoding; it does
  not lower the full scheme to oracle queries. That lowering must also count PRF
  and PRF_msg, which the upstream public-hash interface treats as pure functions.
  `ShrincsFullOracle` now makes these operations explicit in a typed oracle model,
  with a proof that deterministic interpretation preserves the reference outputs.
  `ShrincsRawOracle` supplies executable raw-query lowering with semantic and
  call-bound transfer proofs. Its block-bound transfer theorem requires typed
  bounds weighted by the actual encoded request lengths. `ShrincsRawProgramBounds`
  now supplies complete weighted functional bounds. `ShrincsRawOracleCorrectness`
  proves honest correctness for every induced raw handler. The security argument,
  RISC-V refinement and universal machine resource proofs remain before
  `Solution.lean` and `claim.json` can be replaced. The integration target is the
  three-program contract from PRs #9-#11, including strong unforgeability
  for up to 2^40 signing requests. The functional reference and tests use that
  interface, and PR #5 is stacked on PR #11 while the contract is reviewed.
- The pinned upstream `HashSig/SLHDSA/Security.lean` packages primitive families;
  its documentation explicitly says an aggregate EUF-CMA proof requires additional
  games, reductions and query bounds. The correctness proof does not fill that gap.

## Full primitive-oracle checks

`ShrincsFullOracle` represents secret PRF, message PRF, public tweakable hashes and
message digest operations as queries. Its interpretation theorems prove exact
parity with the functional reference and honest correctness for arbitrary
primitive bundles. These statements do not assert unforgeability.

`ShrincsFullOracleBounds` proves bounds for every oracle response: keygen 287743,
FORS signing 245610 and complete signing 1687093 typed primitive calls. Calls are
not compression blocks: a T_35 call is more expensive than a unary hash. The native
executable independently checks the actual program against the Python signature
vector and profiles all operations. On the fixed randomized fixture it observes:

| Program | Secret PRF calls | Message PRF calls | Public T_l calls | H_msg calls | Cached-SHA2 blocks |
|---|---:|---:|---:|---:|---:|
| Keygen | 17920 | 0 | 269823 | 0 | 292351 |
| Sign | 171520 | 1 | 1512681 | 1 | 1707242 |
| Verify | 0 | 0 | 1451 | 1 | 1502 |

`ShrincsCompactOracle` connects the 32-byte-secret/16-byte-root interface to these
programs. Its signing bound is 1974836 typed calls, including root reconstruction.
Verification consumes the signature directly. Kernel interpretation proofs preserve the compact
reference outputs and honest verification. The native test also compares the
counted deterministic signature with the independent compact fixture and checks
that signing charges 189440 secret PRFs, including root reconstruction. It does
not rely on a supplied cache.

The Python generator builds full trees during signing. The Lean reference computes
sibling subtrees and omits the unused final hypertree recovery. On this fixture
that saves 274 cached-SHA2 blocks. Reproduce the independent counter comparison
after extracting `reference.py` and generating the fixtures above:

```python
from pathlib import Path
import runpy
r = runpy.run_path('.cache/reference-build/reference.py')
class Profile(r['Reference']):
    def __init__(self, seed):
        super().__init__(seed)
        self.secret_calls = 0
        self.last_layer_blocks = 0
    def thash(self, layer, tree, kind, keypair, word2, word3, data):
        before = self.compressions
        value = super().thash(layer, tree, kind, keypair, word2, word3, data)
        self.secret_calls += int(kind in (5, 6))
        if layer == 4:
            self.last_layer_blocks += self.compressions - before
        return value
pk = Path('.cache/reference-build/fixture/public-key.bin').read_bytes()
x = Profile(pk[:16])
sig = x.sign(r['SK_SEED'], r['SK_PRF'], pk[16:], r['MESSAGE'], r['OPT_RAND'])
y = Profile(pk[:16])
assert y.verify(sig, pk[16:], r['MESSAGE'])
assert x.secret_calls == 171520
assert y.last_layer_blocks == 274
assert x.compressions - y.last_layer_blocks == 1707242
```

These cached-SHA2 diagnostics exclude initialization of the cached public prefix;
they are not the competition's raw HASH accounting, RISC-V measurements or an
acceptance result.

## Contest raw-query instantiation

`ShrincsRawOracle` lowers each primitive to one real `ShrincsGolf.HashSpec` request.
The payload has the domain/length/padding format proved in `ShrincsOracleWire`.
Public hashes and secret PRFs include the public seed and address. Compact
addresses use a checked 10-byte encoding; failed round trips use a separate domain
with the original 22 bytes. The codec is proved lossless on every 22-byte input,
and the exact compact bit ranges are proved. Unary hashes/secret PRFs cost one
input block and T_35 costs ten even in fallback mode. T_10 costs three blocks
with a compact address and four with the full-width fallback. A compact binary
hash costs one block; a full-width fallback binary hash costs two.

This instantiation is distinct from the FIPS SHA2 reference: node outputs take
the first 16 bytes of the raw oracle answer and H_msg takes the first 24. The raw
message PRF is a domain-separated request containing SK.prf, opt_rand and the
message. It is not HMAC. No security reduction for this instantiation is claimed.

`ShrincsRawEncoding` proves that equal raw requests imply equal typed requests
when structured secret-PRF addresses fit their initial 22-byte serialization.
The proof covers cross-family domains, both address formats, all node arities
and arbitrary message lengths. The actual query block count disambiguates the
32-bit length header even beyond its range. It also proves a layer-overflow
counterexample showing why the structural address premise is necessary.

`ShrincsQueryDomain` discharges that premise for every query of the compact
keygen/sign/verify programs, over all typed-oracle responses. The proof covers
every leaf traversed while constructing Merkle roots and authentication paths,
and all five signing layers.

`ShrincsAddressDomain` proves canonicality and compact-format bounds for the
public component address constructors, and request injectivity through both
the checked SHA2 projection and raw framing. Its noncanonical-address
counterexample shows that the earlier zero fallback can alias a genuine address
even when all numeric fields fit. `ShrincsPublicQueries` follows all three
programs, proving every public tweak has a canonical, compact origin for every
oracle response, including arbitrary rejecting signatures. This covers WOTS
steps/compressions, FORS leaves/nodes/root compressions and XMSS nodes.
All four modules are imported by `ShrincsContract`, so the standard raw-reference
build checks them. They establish no forgery probability bound; the random-oracle
security reduction remains outstanding.

`ShrincsRawOracleFixture.lean` embeds a separate Python generator and a complete
deterministic fixture using SHA256 over the framed query bytes as the test oracle.
The Lean executable compares all signature bytes and raw counters with that
independent implementation, checks compact-field overflow fallback, and rejects
altered messages, roots and authentication paths. On this fixture:

| Program | Raw calls | Raw input blocks |
|---|---:|---:|
| Keygen | 287743 | 292351 |
| Compact signing, including root reconstruction | 1971931 | 1999574 |
| Verification | 1497 | 1545 |

The signature SHA256 is
`c844dc121814ac45a2cf8a52c0f0e404c949d0f7d1a798c7705014840f0cce92`.
The independent full-tree signing counter includes a final recovery that the Lean
program omits; that recovery costs 289 blocks on this fixture. All addresses in
these runs use the compact form. These counters sum the raw query INPUT blocks,
not SHA256's internal implementation rounds. They are not all-input compression
certificates or RISC-V measurements, and the full competition verifier has not
accepted this reference.

## Proved functional input-block ceilings

`ShrincsRawOracleBounds`, `ShrincsRawSigningBounds` and `ShrincsRawProgramBounds`
prove structural bounds over every possible query response. They use the exact
framed request lengths and cover every public seed and secret. Signing covers
every 32-byte message and includes public-root reconstruction. Verification
covers every 5,776-byte signature, including rejecting executions.

| Program | Proved input-block upper bound | Current budget parameter |
|---|---:|---:|
| Keygen | 292351 | 292351 blocks (moment bound) |
| Compact signing, including root reconstruction | 2086954 | 2218483 blocks (moment bound) |
| Verification | 3041 | 11552000 total cycles |

The current contract has three programs, keygen/sign compression-moment bounds,
and a total verification-cycle bound covering every input, including rejection.
The uniform functional keygen/sign bounds can support the moment obligations once
transferred through machine refinement. For a 5776-byte signature the total-cycle
cap is 2000 * 5776 = 11552000. HASH costs 300 cycles per input block, so the proved
3041-block bound accounts for at most 912300 HASH cycles. The accompanying Lean
arithmetic checks that this component is below the cap. Ordinary instructions
must still be counted and bounded; these arithmetic facts do not prove the total
verification-cycle obligation.

Key generation proves that every internal top-tree address uses the compact
format and passes the reference's checked SHA2 address conversion. Each WOTS
leaf costs at most 570 blocks; 512 leaves and 511 internal nodes fit the limit.
Signing and verification conservatively charge every binary hash two blocks,
including hashes that actually use one, and charge T_10 up to four blocks.
The bounds therefore require no compact-address assumption for those programs.
The new public-address proofs establish that their public tweaks actually use
the compact branch, but the existing conservative block ceilings are retained.

The native test target imports the complete bound module, so its build also
checks these proofs. Their axioms are limited to `propext`, `Classical.choice`
and `Quot.sound`. These functional bounds still need transfer through RISC-V
refinement before they can fill fields of a competition certificate. They do
not establish machine-cycle limits, machine completeness, or the security reduction.

## Universal raw-oracle correctness

`ShrincsFullOracleCorrectness` proves honest completeness for any fixed total
answer function over all secret and public primitive requests. Secret answers
need not equal the pure PRFs stored in the historical core. The proof packages
the actual answers as primitives, proves that public recovery does not inspect
secret-PRF implementations, and connects XMSS consistency through the typed
hypertree positions to the root computed by key generation.

`ShrincsRawOracle.honest_correct`, in `ShrincsRawOracleCorrectness`, transfers this
result to the actual raw programs. For every `ShrincsGolf.Hash`, shared public seed,
32-byte secret and 32-byte message, key generation followed by compact signing
and direct signature verification returns `true`. Root reconstruction during signing, the lossless
5,776-byte signature codec and the packed 16-byte public root are included.
No SHA256 fixture values or cryptographic assumptions are needed.

`ShrincsContract` exposes the raw programs using the current `ShrincsGolf.Program`,
`Input` and `Output` types. Verification returns `some ()` for acceptance and
`none` for rejection. Its three-program honest-flow theorem and uniform block
bounds include this result conversion, with no invented machine-cycle counter.
The raw native tests exercise this adapter for key generation, signing,
verification and all three tampering cases.

The native test target imports the adapter, correctness and bound modules. The kernel
checks the universal correctness theorem using only `propext`, `Classical.choice`
and `Quot.sound`. This closes functional completeness for the raw implementation;
machine completeness still requires RISC-V refinement. It does not establish
the target contract's strong-unforgeability guarantee.

## Independent generator

```python
# BEGIN INDEPENDENT GENERATOR
"""Independent byte-oriented FIPS-205 internal SHA2 reference, Candidate 1.
Teaching/reproduction code only. Fixed public test seeds; not production key handling.
Parameters and algorithms: FIPS 205 Algorithms 5--20, n=16,h=45,d=5,a=13,k=10,w=16.
"""
import hashlib, hmac, json, struct, sys, time
from pathlib import Path
N, HEIGHT, D, HP, A, K, W, LEN = 16, 45, 5, 9, 13, 10, 16, 35
SK_SEED, SK_PRF, PK_SEED = bytes(range(16)), bytes(range(16, 32)), bytes(range(32, 48))
OPT_RAND, MESSAGE = bytes(range(48, 64)), bytes(range(64, 96))

class Reference:
    def __init__(self, pk_seed):
        self.prefix = hashlib.sha256(pk_seed + bytes(48))
        self.pk_seed = pk_seed
        self.compressions = 0  # fixed cached-prefix initialization excluded

    def thash(self, layer, tree, kind, keypair, word2, word3, data):
        address = struct.pack('>BQBIII', layer, tree, kind, keypair, word2, word3)
        assert len(address) == 22
        digest = self.prefix.copy()
        digest.update(address + data)
        self.compressions += (len(address) + len(data) + 9 + 63) // 64
        return digest.digest()[:N]

    def wots(self, layer, tree, keypair, sk_seed, message=None):
        digits = self.digits(message) if message is not None else None
        endpoints, signature = [], []
        for i in range(LEN):
            value = self.thash(layer, tree, 5, keypair, i, 0, sk_seed)
            for j in range(W):
                if digits is not None and j == digits[i]: signature.append(value)
                if j < W - 1: value = self.thash(layer, tree, 0, keypair, i, j, value)
            endpoints.append(value)
        return self.thash(layer, tree, 1, keypair, 0, 0, b''.join(endpoints)), b''.join(signature)

    @staticmethod
    def digits(message):
        digits = [x for byte in message for x in (byte >> 4, byte & 15)]
        checksum = sum(15 - x for x in digits)
        return digits + [checksum >> 8, checksum >> 4 & 15, checksum & 15]

    def reduce_tree(self, leaves, selected, hash_parent, index_base=0):
        path, level = [], 0
        while len(leaves) > 1:
            if selected is not None: path.append(leaves[selected ^ 1]); selected //= 2
            level += 1
            leaves = [hash_parent(level, (index_base >> level) + i // 2, leaves[i] + leaves[i+1]) for i in range(0,len(leaves),2)]
        return leaves[0], b''.join(path)

    def xmss(self, layer, tree, selected, message, sk_seed):
        leaves, signature = [], b''
        for i in range(1 << HP):
            leaf, sig = self.wots(layer, tree, i, sk_seed, message if i == selected else None)
            leaves.append(leaf)
            if i == selected: signature = sig
        root, path = self.reduce_tree(leaves, selected,
            lambda h, i, pair: self.thash(layer,tree,2,0,h,i,pair))
        return root, signature + path

    def digest(self, randomness, root, message):
        inner = hashlib.sha256(randomness + self.pk_seed + root + message).digest()
        raw = hashlib.sha256(randomness + self.pk_seed + inner + bytes(4)).digest()[:24]
        self.compressions += (48 + len(message) + 9 + 63)//64 + 2
        md, tree, leaf = raw[:17], int.from_bytes(raw[17:22],'big') & ((1<<36)-1), int.from_bytes(raw[22:24],'big') & 511
        md_int = int.from_bytes(md,'big')
        indices = [(md_int >> (136-A*(i+1))) & ((1<<A)-1) for i in range(K)]
        return indices,tree,leaf

    def sign(self, sk_seed, sk_prf, root, message, optrand):
        randomness = hmac.digest(sk_prf,optrand+message,'sha256')[:N]
        self.compressions += (64 + 16 + len(message) + 9 + 63)//64 + 2
        indices,tree,leaf = self.digest(randomness,root,message)
        signature, roots = [randomness], []
        for i,index in enumerate(indices):
            leaves, chosen_secret = [], None
            for j in range(1<<A):
                global_index=i*(1<<A)+j
                secret=self.thash(0,tree,6,leaf,0,global_index,sk_seed)
                if j==index:chosen_secret=secret
                leaves.append(self.thash(0,tree,3,leaf,0,global_index,secret))
            froot,path=self.reduce_tree(leaves,index,
                lambda h,j,pair:self.thash(0,tree,3,leaf,h,j,pair),i*(1<<A))
            signature.append(chosen_secret+path);roots.append(froot)
        value=self.thash(0,tree,4,leaf,0,0,b''.join(roots))
        for layer in range(D):
            value,part=self.xmss(layer,tree,leaf,value,sk_seed)
            signature.append(part)
            leaf,tree=tree & 511,tree >> HP
        assert value==root
        result=b''.join(signature)
        assert len(result)==5776
        return result

    def climb(self, value, auth, index, layer, tree, kind, keypair):
        for height in range(1,len(auth)//N+1):
            sibling=auth[N*(height-1):N*height]
            pair=sibling+value if index & 1 else value+sibling
            index//=2
            value=self.thash(layer,tree,kind,keypair,height,index,pair)
        return value

    def verify(self, signature, root, message):
        if len(signature)!=5776:return False
        indices,tree,leaf=self.digest(signature[:N],root,message)
        offset=N;roots=[]
        for i,index in enumerate(indices):
            index += i*(1<<A)
            value=self.thash(0,tree,3,leaf,0,index,signature[offset:offset+N]);offset+=N
            value=self.climb(value,signature[offset:offset+A*N],index,0,tree,3,leaf);offset+=A*N
            roots.append(value)
        value=self.thash(0,tree,4,leaf,0,0,b''.join(roots))
        for layer in range(D):
            endpoints=[]
            for i,digit in enumerate(self.digits(value)):
                chain=signature[offset:offset+N];offset+=N
                for j in range(digit,15):chain=self.thash(layer,tree,0,leaf,i,j,chain)
                endpoints.append(chain)
            value=self.thash(layer,tree,1,leaf,0,0,b''.join(endpoints))
            value=self.climb(value,signature[offset:offset+HP*N],leaf,layer,tree,2,0);offset+=HP*N
            leaf,tree=tree&511,tree>>HP
        assert offset==len(signature)
        return value==root

def main(out):
    out.mkdir(parents=True,exist_ok=True);start=time.monotonic()
    r=Reference(PK_SEED);root,_=r.xmss(D-1,0,None,None,SK_SEED);kg=r.compressions
    r.compressions=0;signature=r.sign(SK_SEED,SK_PRF,root,MESSAGE,OPT_RAND);sign=r.compressions
    r.compressions=0;assert r.verify(signature,root,MESSAGE);verify=r.compressions
    mutations=[]
    for i in [0,16,32,2256,2816,5760,5775]:
        bad=bytearray(signature);bad[i]^=1
        assert not r.verify(bytes(bad),root,MESSAGE);mutations.append(i)
    assert not r.verify(signature,root,bytes([MESSAGE[0]^1])+MESSAGE[1:])
    assert not r.verify(signature,bytes([root[0]^1])+root[1:],MESSAGE)
    assert not r.verify(signature[:-1],root,MESSAGE)
    for name,data in [('signature.bin',signature),('public-key.bin',PK_SEED+root),('message.bin',MESSAGE),('sk-seed.bin',SK_SEED),('sk-prf.bin',SK_PRF),('opt-rand.bin',OPT_RAND)]:
        (out/name).write_bytes(data)
    result={'parameter_tuple':[45,5,10,13,16],'signature_bytes':len(signature),'public_key':(PK_SEED+root).hex(),'signature_sha256':hashlib.sha256(signature).hexdigest(),'keygen_cached_compressions':kg,'signing_cached_compressions':sign,'verification_cached_compressions':verify,'rejected_signature_mutations':mutations,'seconds':time.monotonic()-start,'accounting':'SHA-256 blocks; excludes the one-time public-prefix initialization. Full-tree signing computes the top root too. This is not the contest oracle/RISC-V counter.'}
    (out/'fixture.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__': main(Path(sys.argv[1]))
# END INDEPENDENT GENERATOR
```
-/
