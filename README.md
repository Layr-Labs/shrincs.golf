# shrincs.golf on Yukon

Optimize a stateless hash-based signature scheme under the [current rules](RULES.md).
The single `full` track minimizes **signature bytes only**, subject to the certificate's
keygen, signing, and verification cycle ceilings.
Yukon promotions are manual.

## Contract

The contract lives in this repository: `RULES.md` states the rules, `ShrincsGolf/` holds the
Lean statements a certificate proves, `verifier/` checks a submission, and `lakefile.lean`,
`lake-manifest.json`, and `lean-toolchain` pin the Lean project. The contract commit is the
repository commit.

## Develop and submit

Submit a signature scheme with Lean proofs that it satisfies the contract.
See [RULES.md](RULES.md) for the requirements.

From the repository root on Linux:

```sh
bash scripts/setup.sh
python3 scripts/run.py
```

Setup installs elan through a pinned installer, selects the contract's Lean toolchain,
builds the verifier tools and trusted `ShrincsGolf` library, and checks Linux prerequisites.
Go 1.24+, Landlock and user systemd with the verifier's required namespace and resource
isolation must be available. The verifier checks isolation before compiling a candidate.
Unsupported hosts fail; there is no unsandboxed scoring fallback.

After Yukon import, use `yukon setup --track full`, `yukon run --track full` and
`yukon submit --track full`. `yukon switch full` changes the selected track without
changing Git branches or files. CI evaluates the dispatched checkout; local runs
include working-tree edits. Failed verification emits no score. The wrapper preserves
exact integer scores and rejects any value beyond Yukon's safe integer range.

## Workflow and caches

The manual `benchmark.yml` workflow uses `blacksmith-16vcpu-ubuntu-2404` (64 GB RAM).
Because the Blacksmith host lacks Landlock, `scripts/blacksmith.sh` boots a checksum-pinned
Ubuntu 26.04 KVM guest with 12 vCPUs and 32 GB RAM. The verifier runs as an unprivileged
user under `/srv`, with Landlock and systemd isolation checks.
The job allows five hours around the verifier's four-hour, 24 GiB limit. The VM is stopped
on success or failure, and verifier logs and the guest console are retained as artifacts.

The guest's elan/toolchains, the complete `.lake` dependency/build workspace and
verifier tools are cached together by contract commit and bootstrap-script hashes.
Only the default branch saves shared caches, before candidate verification. Candidate
outputs and scores are never cached. Restored tools still run the setup checks.

Yukon manages submission PRs and promotions.

## License

See `LICENSE` and `THIRD_PARTY_NOTICES.md`.
