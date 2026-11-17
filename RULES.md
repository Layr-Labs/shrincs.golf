# sig.golf · rules

Design a **stateless hash-based signature scheme** minimizing `S`: signature bytes, breaking ties by total program bytes, subject to the certificate's keygen/signing compression tail bounds and the universal verification cycle ceiling. Verification work does not break ties.

## Submission

1. Three RISC-V program images: [keygen](#keygen), [sign](#sign), and [verify](#verify), including embedded data.
2. Nonnegative integers `S`, `C`, and `A`: signature bytes, a bound on total verification cycles, and total bytes across the three program images.
3. [Four byte offsets](#inputs-and-outputs) specifying where RISC-V inputs and outputs reside in memory.
4. Lean 4 proofs of the [required statements](#required-lean-statements), plus the [claim-matching exports](#lean-project) for the exact images, sizes, layout, and bound.

## Parameters

| Constant          |                 Value |
| ----------------- | --------------------: |
| `BUDGET_KEYGEN`   |  292,351 compressions |
| `BUDGET_SIGN`     | 2,218,483 compressions |
| `VERIFICATION_CYCLES_PER_BYTE` | 2,000 cycles / signature byte |
| `FAILURE`         |                2^-128 |
| `LIFETIME`        | 2^40 signing requests |
| `SECURITY_BITS`   |                   127 |
| `COMPRESSION_TAIL_PARAMETER` | 16 |
| `CYCLE_LIMIT`     |           2^36 cycles |
| `MAX_PROGRAM_BYTES` |            2^20 bytes |

Every object has a fixed size in bytes:

| Object     |                           Bytes |
| ---------- | ------------------------------: |
| Message    |                              32 |
| Secret key |                              32 |
| Public key |                              16 |
| Signature  |           `S` (maximum 16 KiB) |

## Programs

### keygen

Derives the public key from the secret key.

- **Inputs:** secret key.
- **Outputs:** public key or failure.
- **Context:** signer.

### sign

Produces a compact signature for a given message.

- **Inputs:** secret key, message.
- **Outputs:** signature or failure.
- **Context:** signer.

### verify

Checks whether the signature authenticates the message under the public key.

- **Inputs:** message, public key, signature.
- **Outputs:** accept or reject.
- **Context:** verifier.

## Model and costs

### Random oracle

All programs and the [security game](#security)'s adversary share one random oracle H, mapping each input of 64·k bytes (k ≥ 1) to an independent uniform 32-byte answer. Security is proved in Lean in this model and counts calls to H.

### RISC-V programs

Each program is an [RV64IM](#risc-v-interface) program with one extra instruction, `HASH(input, n, output)`, issued as a [system call](#system-calls). It reads n bytes starting at address `input`, queries H on them, and writes the 32-byte answer at address `output`. The input and output addresses must both be multiples of 8, and n must be a nonzero multiple of 64. Hashing n bytes costs `n / 64` compressions.

| Operation                                                                                                       | Cost                                                   |
| --------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------ |
| Ordinary instruction                                                                                            | 1 cycle                                                |
| Multiplication or division: `MUL`, `MULH`, `MULHSU`, `MULHU`, `DIV`, `DIVU`, `REM`, `REMU`, and their `W` forms | 4 cycles                                               |
| HASH                                                                                                            | 300 cycles per compression (no extra instruction charge) |
| HALT                                                                                                            | 1 cycle                                                |

These costs all count toward verification's cycle ceiling. Keygen/signing budgets count only
compressions; cycles do not affect the score. The strict per-program termination limit below
still applies.

## Required Lean statements

### Honest experiment

For any `secretKey`, `message` and oracle H, consider the following experiment:

1. `keygen(secretKey)` returns the `public key`.
2. `sign(secretKey, message)` returns the `signature`.
3. `verify(message, public key, signature)` returns the verdict.

Stop at the first failure. We say the `experiment succeeds` when all stages succeed and verification accepts.

`N_P` counts program P's compressions; it is zero if P is never reached. `BUDGET_P` denotes P's named budget.

1. **Completeness** ([Lean statement](SigGolf/Statements.lean)): for every secret key, `Pr_H[experiment succeeds for every message] >= 1 - FAILURE`.
2. **Compression budgets** ([Lean statement](SigGolf/Statements.lean)): for every secret key and P in {`keygen`, `sign`}, `E_{H,M}[2^(λ_P × N_P / BUDGET_P)] ≤ 2^λ_P`. Keygen and signing use `λ_P = COMPRESSION_TAIL_PARAMETER = 16`.

`Pr_H` is over H; `E_{H,M}` is over an independently sampled random oracle H and uniform 32-byte message M.

By Markov's inequality, for `t ≥ 1`, `Pr[N_P ≥ t × BUDGET_P] ≤ 2^(-λ_P × (t - 1))`.
In particular, keygen/signing reach twice their budget with probability at most `2^-16`.
These are honest-run bounds over a uniform message and random oracle, not bounds for
adaptively chosen messages. Failed stages retain their work; unreached
stages cost zero. There is no hard keygen/signing compression ceiling. Retry cutoffs must
still satisfy completeness and the universal termination limit.

3. **Verification cycles** ([Lean statement](SigGolf/Statements.lean)): for every oracle H and every message, public key and `S`-byte signature, a direct [`verify`](#verify) run costs at most [`C`](#submission) total cycles. This includes HASH, ordinary instructions and work before rejection or failure. It does not require an honest key, signature or successful run.

### Security

Consider the following experiment for a classical probabilistic adversary `Adv` with unrestricted computation and an integer hash-call budget `Q >= 1`:

1. Sample H and a uniform secret key independently. Initialize an empty transcript T and count all calls to H throughout the experiment.
2. Run `keygen(secretKey)`. Failure ends the experiment without a win; otherwise give `Adv` the public key.
3. `Adv` may then adaptively query two oracles:
   - **`random_oracle(input_A)`:** for an `input_A` of 64·k bytes, return H(input_A).
   - **`signing_oracle(message_A)`:** run `sign(secretKey, message_A)` using the original secret key. Return the signature or failure. Add each returned `(message_A, signature)` to T. Allow at most `LIFETIME` requests.
4. **Signature strong unforgeability:** `Adv` submits `(message_A, signature_A)`. `Adv` wins if `verify(message_A, public key, signature_A)` accepts, `(message_A, signature_A)` is not in T, and the total hash-call count is at most Q. A new signature on a previously signed message counts as a forgery.

The total hash-call count includes key generation, signing, `Adv`’s queries, and final verification.
Failed signing requests count toward `LIFETIME` but add no returned signature to T.

**Security** ([Lean statement](SigGolf/Statements.lean)): for every Adv and `Q >= 1`, `Pr[Adv wins] <= Q / 2^SECURITY_BITS`, over the secret key, H, and `Adv`’s private randomness.

### Verification cycle ceiling

The certificate additionally requires `C ≤ S × VERIFICATION_CYCLES_PER_BYTE = 2,000 × S`.
This is one allowance for all charged verification work, including hashing; there is no
separate verification compression ceiling. The density uses declared signature bytes `S`,
with no rounding or division. A zero-byte signature therefore requires `C = 0`.
The allowance is defined in `SigGolf/Parameters.lean` and enforced by the Lean
certificate. The preliminary Python policy check does not enforce this inequality.

The keygen and signing values use the [SLH-DSA-128s reference formulas](https://github.com/BlockstreamResearch/SPHINCS-Parameters/blob/60c410f2ffe1acb2da5e8c52d3c6115e7c9a450b/site/stateless.html), with the public-seed midstate cached: `512 × (35 × 16 + 10) + 511 = 292,351` for keygen; `14 × 4096 × 3 − 14 + 4 + 4 + 7 × 292,351 = 2,218,483` for signing (reported as 2.22M).
The 2,000-cycle allowance follows the verification limit proposed in
[issue #8](https://github.com/Layr-Labs/shrincs.golf/issues/8), motivated by an approximate
BIP 340 reference of two compressions per byte at 1,000 cycles each. The actual HASH charge
in this model remains 300 cycles per compression; 2,000 is the total per-byte allowance,
not a change to HASH metering.

### Termination

**Termination** ([Lean statement](SigGolf/Statements.lean)): every program terminates with a result or failure in fewer than `CYCLE_LIMIT` cycles, for every input and oracle.

## Ranking

Lower scores win: `score = (S << 26) | A`. Signature size takes priority; equal-size
signatures are ranked by the sum `A` of the keygen, sign, and verify image sizes.
Each image counts `4 × instruction count + embedded-data bytes`, including data
repeated across images. Source files, proofs and runtime memory do not count.

Each image is below `2^20` bytes, so `A < 3 × 2^20 < 2^26`; the fields cannot
overlap. With `S ≤ 2^14`, the score is below `2^41`, safely within the exact JSON
integer range. Equal `S` and `A` remain tied; verification cycles do not break ties.
The verifier requires a kernel-checked `algorithm_bytes` theorem matching claim `A`
to these exact images, in addition to the correctness certificate. Old signature-only
scores are not comparable with packed scores; rerun submissions under this contract.

## RISC-V interface

Use [RV64I](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv64.html) and the [M extension](https://docs.riscv.org/reference/isa/v20260120/unpriv/m-st-ext.html).

Each program satisfies **`4 × instruction count + embedded-data bytes < MAX_PROGRAM_BYTES`**.

### Code and memory

Code occupies a separate, immutable instruction address space. Instruction i is at `0x1000 + 4 × i`.

Memory occupies `0x000000`–`0xFFFFFF` (16 MiB).

Load D embedded bytes at `data_base = 16 × floor((0x1000000 - D) / 16)`. Initially, `sp = data_base` and `PC = 0x1000`; all other registers are zero.

### Inputs and outputs

Each submission specifies four byte offsets, shared by all three programs: δ<sub>message</sub>, δ<sub>secret key</sub>, δ<sub>public key</sub>, and δ<sub>signature</sub>. Each gives the memory address where that object is written or read. The buffers have the sizes in [Parameters](#parameters), start at 8-byte-aligned addresses, and end at or below `data_base` for every program. Nonempty buffers do not overlap; a zero-length signature buffer may share an address.

There is no persistent per-key cache or separate expansion stage. Before each execution, memory is zero except for embedded data and the inputs listed under [Programs](#programs); unused object buffers remain zero.

Example: before [`sign`](#sign), write the secret key and message at their offsets. On success, read the signature at δ<sub>signature</sub>.

HALT ends execution with exit code `a0`: `0` means success and any other value failure. For [`verify`](#verify), these mean acceptance and rejection, respectively.

### System calls

ECALL selects one of two services through `t0`:

| `t0` | Service | Arguments                                                                 |
| ---: | ------- | ------------------------------------------------------------------------- |
|    0 | HASH    | `a0 = input address`, `a1 = input length in bytes`, `a2 = output address` |
|    1 | HALT    | `a0 = exit code` (0 = success)                                            |

HASH writes H's 32-byte answer at the output address. Any other `t0` fails.

### Further Details

- **Proof checking:** the certificate must pass Lean’s kernel against the organizer’s definitions. Its transitive axiom dependencies may contain only `propext`, `Classical.choice`, and `Quot.sound`.
- **Instructions:** encodings are 32 bits. Fetching outside the code or at a non-4-byte-aligned address fails. `FENCE` has no effect; `EBREAK` fails.
- **Registers:** `x0`–`x31` are 64 bits. `x0` always reads zero and ignores writes. Aliases are `sp = x2`, `t0 = x5`, and `a0`–`a2 = x10`–`x12`. PC is separate.
- **Memory access:** addresses count bytes; multi-byte integers are little-endian. Accesses of 1, 2, 4, or 8 bytes require alignment to their size. Misaligned accesses fail.
- **Bounds:** every memory access and buffer must fit completely in memory. For unsigned byte address p and length n, require `p + n <= 0x1000000`. Instruction arithmetic and effective-address calculation follow RV64IM.
- **HASH arguments:** addresses and byte length n are unsigned 64-bit values. The input and output addresses must both be 8-byte aligned, and n must be a nonzero multiple of 64. The input’s n bytes and the output’s 32 bytes must fit entirely in memory.
- **HASH execution:** read the n input bytes in increasing address order; they are H’s input. Read all input before writing the answer, so buffers may overlap. Preserve registers and advance PC by 4.
- **Faults:** an encoding outside RV64IM (such as compressed, A, F, D, CSR, or `FENCE.I`), invalid HASH arguments, or any other fault ends the run as a failure; for `verify`, a rejection.

## Lean project

[`SigGolf.Certificate submission C`](SigGolf/Statements.lean) in [SigGolf/Statements.lean](SigGolf/Statements.lean) is the competition claim for the exact three program images and declared sizes. Besides the statements above, it contains [`Admission`](SigGolf/Statements.lean): the size maxima, the program size limit, and the buffer layout rules. [SigGolf/Security.lean](SigGolf/Security.lean) defines the attacker and the strong-unforgeability experiment; [SigGolf/Riscv.lean](SigGolf/Riscv.lean) defines execution and costs. In Lean, the adversary is an `OracleComp` over coins, H, and the signing oracle: a computation that makes finitely many queries and then submits a forgery or gives up. A strategy that could run for ever is represented by its truncations, which give up where they are cut. Giving up never wins, and such a strategy's win probability is the limit of its truncations', so the bound over all adversaries bounds every adaptive strategy.

The verifier's [challenge template](verifier/Challenge.lean.in) and
[comparator configuration](verifier/comparator.json) also require these exports
in the `SigGolf.Challenge` namespace:

| Export | Requirement |
| --- | --- |
| `submission` | The exact program images, signature size, and memory layout |
| `signature_bytes` | The signature size equals claim `S` |
| `layout_offsets` | The memory layout equals the four claimed offsets |
| `algorithm_bytes` | The three image byte sizes sum to claim `A` |
| `certificate` | `SigGolf.Certificate submission C` for the claimed cycle bound |

`algorithm_bytes` is a separate claim-matching theorem, not an additional field of
`SigGolf.Certificate`. All exports are checked against the trusted challenge, with
the permitted axioms listed above.

Build the statements and regression checks with `lake build SigGolf SigGolfTests`.
Dependencies are pinned in `lake-manifest.json`. These files define the requirements;
they do not certify a particular signature scheme. Submit this benchmark through
Yukon as described in [README.md](README.md#develop-and-submit). The upstream
sig.golf submission repository, website and records use a different contract.

## Known limitations

- **Quantum security:** the security game only considers classical adversaries. NIST level 1 requires ≈ 64 bits of security against quantum adversaries.
- **Single-user security:** the security game targets a single key, but a real attacker can target many users at once. The standard defense starts every hash with a per-key public parameter, so work against one user is useless against others. Drake's trick makes this cheap: a 16-byte parameter in the public key, padded with 48 zero bytes, fills the first 64-byte block of every hash, so its hash state is computed once and reused. Multi-user security then costs one compression and 16 bytes of public key.
- **MPC for threshold signing:** the keygen and signing budgets let reasonably weak devices, such as hardware wallets, sign. Threshold signing runs keygen and sign inside multi-party computation (MPC), where hashing secret data costs far more. MPC precomputation followed by grinding on public values at signing can help (see [RivaLabs](https://github.com/RivaLabs-Core)).
- **Trading lifetime for faster keygen and signing:** [hypertree pruning](https://conduition.io/cryptography/hypertree-pruning/) replaces most hypertree leaves with cheap placeholder hashes and grinds the randomizer until each message lands on a kept leaf, which speeds up keygen and signing without changing verification but lowers the safe number of signatures.
- **Choice of hash function:** the oracle H takes inputs made of 64-byte blocks, returns 32-byte answers, and costs one compression per block. This cost model is accurate for BLAKE2s, for BLAKE3 on inputs up to 1 KiB, and for the SHA-256 compression function, but less precise for standard SHA-256, whose padding adds a block to every input, and for SHA-3, which absorbs 136 bytes per permutation.
- **Choice of ISA and metering:** RV64IM, the [cost of each instruction](#risc-v-programs), and details such as [where HASH reads its inputs](#system-calls) are one choice among many, and may not match a particular execution platform.
- **Delegating hashes of public values:** the budgets charge every hash executed by the signer, including hashes of public values. Hashes of public values, typically for grinding, could be offloaded to a powerful host, possibly with a SNARK proving correctness.
- **127 bits of security:** schemes built on 128-bit hash digests, such as SLH-DSA's 128-bit parameter sets, reach 127 bits of security rather than 128: an adversary can try to guess second preimages, and this bound is tight. [This note](https://github.com/leanEthereum/leanVM/releases/download/doc-latest/SPHINCS.pdf) gives a security proof and a matching attack.
