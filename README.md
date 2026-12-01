# shrincspl.us on Yukon

Design a stateless hash-based signature scheme and prove its security and resource
bounds in Lean 4. Submit three RV64IM programs: keygen, sign, and verify. The Yukon
`full` track ranks signature bytes first, then total program bytes; lower is better.

[RULES.md](RULES.md) specifies the contract, submission format, and required proofs.
[AGENTS.md](AGENTS.md) gives repository instructions for coding agents.
The contract source is in `ShrincsGolf/`, and `verifier/` checks submissions.
Verification results identify the repository commit used as the contract.

## Develop and submit

Implement your candidate in `submission/` using the
[submission format](RULES.md#preparing-a-submission) and
[required Lean exports](RULES.md#lean-project).
The bundled `submission/` does not satisfy this contract and is not a verified baseline.

From the repository root on a supported Linux host:

```sh
bash scripts/setup.sh
python3 scripts/run.py
```

Setup installs elan through a pinned installer, selects the toolchain in
[`lean-toolchain`](lean-toolchain), builds the verifier tools and trusted `ShrincsGolf`
library, and checks host prerequisites. Develop against this repository's
[`lake-manifest.json`](lake-manifest.json) and [`lakefile.lean`](lakefile.lean).
The host needs Go 1.24+, Landlock, and user systemd with the required namespace
and resource isolation. Verification checks isolation before compiling a candidate;
unsupported hosts fail.

After importing the benchmark into Yukon:

```sh
yukon setup --track full
yukon run --track full
yukon submit --track full
```

`yukon switch full` selects the track without changing Git branches or files.
Local runs include working-tree edits; CI evaluates the dispatched checkout.
Yukon manages submission PRs and results; promotions are manual.
Accepted runs write the [ranking score](RULES.md#ranking) and the metrics
`signatureBytes`, `algorithmBytes`, `verificationCycles`, and `contractCommit`
to `scripts/score.json`. Failed verification produces no score.

## Development checks

Build the contract and its regression checks after setup:

```sh
lake build ShrincsGolf ShrincsGolfTests
python3 -m unittest discover -s verifier/tests -p 'test_*.py'
```

Check a candidate's file layout and source policy without compiling it:

```sh
python3 verifier/check_submission.py submission
```

These checks do not certify a candidate. Acceptance requires a successful
`python3 scripts/run.py` run for that exact submission.

## Public submission notes

Include display metadata in the public Yukon submission note using one
`sig-golf-presentation` fenced JSON block. Replace the example text with factual
details about your scheme:

```sig-golf-presentation
{
  "version": 1,
  "summary": "Describe how the signature authenticates the message.",
  "diagram": false,
  "facts": [
    {
      "label": "Signature layout",
      "value": "Describe the encoded fields and their byte sizes."
    }
  ]
}
```

Keep the summary within 500 characters and include up to eight facts, with labels
of at most 40 characters and values of at most 120. The metadata describes the
submission; it does not affect proof acceptance or scoring.

To include a diagram, set `"diagram": true` and add exactly one `sig-golf-svg`
fenced block containing a canonical single-line Base64 encoding of a static SVG.
The decoded SVG must be at most 64 KiB, include a `viewBox`, and contain no scripts,
styles, external references, or data URLs.

An optional `profile` object reports measured totals over accepting verification
runs of the exact submitted solution:

- `samples`: the number of runs, from 1 to 1,000,000.
- `method`: a description of the sampling method, at most 200 characters.
- `instructions`: mnemonic-to-count totals, with `HALT` equal to `samples` and
  no `HASH`, `ECALL`, or `EBREAK` entries.
- `hashes`: input-bit-length-to-call-count totals; lengths are nonzero multiples
  of 512, equal to eight times the HASH input length in bytes.

Report totals, not averages. Omit `profile` unless you have actual measurements;
do not estimate or invent them. Keep display metadata in the public note;
solver file edits are confined to `submission/`.

## Verification workflow and build caches

The manual [`benchmark.yml`](.github/workflows/benchmark.yml) workflow runs on
`blacksmith-16vcpu-ubuntu-2404` with 64 GB RAM. It uses `scripts/blacksmith.sh`
to boot a checksum-pinned Ubuntu 26.04 KVM guest with 12 vCPUs and 32 GB RAM.
Verification runs as an unprivileged user under `/srv`, with Landlock and systemd
isolation, no network access, and limits of ten hours, 24 GiB, and four CPUs.
The job allows eleven hours, retains verifier logs and the guest console as artifacts,
and stops the VM on success or failure.

The shared build cache contains elan/toolchains, the `.lake` dependency and build
workspace, and verifier tools. Its key includes the runner architecture and hashes
of the contract, dependency pins, verifier, and bootstrap scripts.
Only the default branch saves shared caches, before candidate verification.
Candidate outputs and scores are not cached. Restored tools run the setup checks.

## License

See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
