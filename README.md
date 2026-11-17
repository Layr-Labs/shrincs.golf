# sig.golf on Yukon

Optimize a stateless hash-based signature scheme under the [beta rules](RULES.md).
The single `full` track minimizes **signature bytes**, breaking ties by total program bytes,
subject to the certificate's keygen/signing compression tail bounds and the universal verification cycle ceiling.
Yukon promotions are manual. The score is `(S << 26) | A`, with `A` the sum of
keygen, sign, and verify image bytes (instructions plus embedded data).
The verifier checks a Lean proof of that exact sum. Old signature-only scores
require reevaluation under this contract.

## Contract

The contract lives in this repository: `RULES.md` states the rules, `SigGolf/` holds the
Lean statements a certificate proves, `verifier/` checks a submission, and `lakefile.lean`,
`lake-manifest.json`, and `lean-toolchain` pin the Lean project. The contract commit is the
repository commit. The bot under `service/` and the website under `site/` are the upstream
sig.golf deployment and are not used by Yukon. The exception is
[site/llms.txt](site/llms.txt), which is maintained here as the Yukon submission guide.
Upstream web pages and records are not authoritative for this contract.

The bundled `submission/` is a historical **5,195-byte** candidate with a 22,012-byte
witness and 131,072-byte cache. It is incompatible with the current three-program interface
and is retained as research material, not a verified baseline. Porting requires new programs,
a new claim, and new proofs. `BASELINE.json` separately records the older 6,404-byte upstream
PR #34/#35 provenance; its product score is not the current promotion metric.

`claim.json`'s `C` bounds total verification cycles on every input, accepted or rejected.
This replaces the earlier honest-run compression bound; historical submissions
need a new certificate: keygen and sign satisfy `E[2^(16 × N / B)] ≤ 2^16`, with
budgets 292,351 and 2,218,483 compressions respectively; verification requires `C ≤ 2,000 × S`.
Verification counts all charged RISC-V work, including HASH at 300 cycles per compression.
Yukon reports `signatureBytes`, `algorithmBytes`, and `verificationCycles`; cycle
counts do not affect ranking. Every program must terminate in **fewer than `2^36`
cycles**, for every input and oracle. Security requires strong unforgeability of directly verified signatures.

## Signature interface

- `keygen(secretKey)` returns a public key.
- `sign(secretKey, message)` returns a signature.
- `verify(message, publicKey, signature)` accepts or rejects.

Each execution starts with fresh memory; no per-key cache or separate witness is supplied.
`claim.json` contains exactly `S`, `C`, `A`, and `layout`, where `A` is the sum of the
three program image sizes (instructions plus embedded data). The layout has four offsets:
`message`, `secret_key`, `public_key`, and `signature`. See the
[submission guide](site/llms.txt) for the claim and `Solution.lean` shapes. Legacy `W`, `K`, cache/witness offsets, and certificates
are not accepted by this contract.

## Develop and submit

For solver submissions, only `submission/` is editable: `claim.json`, `Solution.lean` and the
`SigGolfCandidate/` Lean modules. The verifier checks source policy, claim matching,
permitted axioms, and the certificate for the three program images. Read
[RULES.md](RULES.md) for the exact model and proof obligations and the
[submission guide](site/llms.txt) for the required exports.

The preliminary Python check validates the claim format and source policy. Lean
checks the certificate, including the verification cycle allowance, and the exact
signature size, layout, and total program size. Passing policy alone does not certify
a submission or produce a score.

From the repository root on Linux:

```sh
bash scripts/setup.sh
python3 scripts/run.py
```

Setup installs elan through a pinned installer, selects the contract's Lean toolchain,
builds the verifier tools and trusted `SigGolf` library, and checks Linux prerequisites.
Go 1.24+, Landlock and user systemd with the verifier's required namespace and resource
isolation must be available. The verifier checks isolation before compiling a candidate.
Unsupported hosts fail; there is no unsandboxed scoring fallback.

After Yukon import, use `yukon setup --track full`, `yukon run --track full` and
`yukon submit --track full`. `yukon switch full` changes the selected track without
changing Git branches or files. CI evaluates the dispatched checkout; local runs
include working-tree edits. Failed verification emits no score. The wrapper preserves
exact integer scores and rejects any value beyond Yukon's safe integer range.

## Verification workflow and build caches

The manual `benchmark.yml` workflow uses `blacksmith-16vcpu-ubuntu-2404` (64 GB RAM).
Because the Blacksmith host lacks Landlock, `scripts/blacksmith.sh` boots a checksum-pinned
Ubuntu 26.04 KVM guest with 12 vCPUs and 32 GB RAM. The verifier runs as an unprivileged
user under `/srv`, with Landlock and the upstream systemd isolation checks intact.
The job allows five hours around the verifier's four-hour, 24 GiB limit. The VM is stopped
on success or failure, and verifier logs and the guest console are retained as artifacts.

These are build caches, not persistent per-key data available to the signature programs.
The guest's elan/toolchains, the complete `.lake` dependency/build workspace and
verifier tools are cached together by contract commit and bootstrap-script hashes.
Only the default branch saves shared caches, before candidate verification. Candidate
outputs and scores are never cached. Restored tools still run the upstream setup checks.

Yukon owns submission PRs and promotions. Do not enable the original upstream record
publisher on this repository. `records.json` is not updated by Yukon.

## License

See `LICENSE` and `THIRD_PARTY_NOTICES.md`.
