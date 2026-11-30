# sig.golf · rules

Design a **stateless hash-based signature scheme** minimizing `S`: signature bytes, breaking ties by total program bytes, subject to the certificate's keygen/signing compression tail bounds and universal verification cycle and compression ceilings. Verification work does not break ties.

The Lean definitions in `ShrincsGolf/` and the trusted exports in
`verifier/Challenge.lean.in` define the checked obligations. For setup and Yukon
commands, see [README.md](README.md#develop-and-submit).

## Submission

1. Three RISC-V program images: [keygen](#keygen), [sign](#sign), and [verify](#verify), including embedded data.
2. Nonnegative integers `S`, `C`, and `A`: signature bytes, a bound on total verification cycles, and total bytes across the three program images.
3. [Four byte offsets](#inputs-and-outputs) specifying where RISC-V inputs and outputs reside in memory.
4. Lean 4 proofs of the [required statements](#required-lean-statements), plus the [claim-matching exports](#lean-project) for the exact images, sizes, layout, and bound.

## Parameters

| Constant          |                 Value |
| ----------------- | --------------------: |
| `BUDGET_KEYGEN`   |  395,263 compressions |
| `BUDGET_SIGN`     | 3,744,996 compressions |
| `VERIFICATION_CYCLES_PER_BYTE` | 200 cycles / signature byte |
| `VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR` | 4,121 |
| `VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR` | 5,024 |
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

H is the cryptographic primitive assumed by the model; the adversary's other
computation is unrestricted. Programs have no separate source of randomness:
execution is deterministic for fixed inputs and oracle.

### RISC-V programs

Each program is an [RV64IM](#risc-v-interface) program with one extra instruction, `HASH(input, n, output)`, issued as a [system call](#system-calls). It reads n bytes starting at address `input`, queries H on them, and writes the 32-byte answer at address `output`. The input and output addresses must both be multiples of 8, and n must be a nonzero multiple of 64. Hashing n bytes costs `n / 64` compressions.

| Operation                                                                                                       | Cost                                                   |
| --------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------ |
| Ordinary instruction                                                                                            | 1 cycle                                                |
| Multiplication or division: `MUL`, `MULH`, `MULHSU`, `MULHU`, `DIV`, `DIVU`, `REM`, `REMU`, and their `W` forms | 4 cycles                                               |
| HASH                                                                                                            | 130 cycles per compression (no extra instruction charge) |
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

1. **Completeness** ([Lean statement](ShrincsGolf/Statements.lean)): for every secret key, `Pr_H[experiment succeeds for every message] >= 1 - FAILURE`.
2. **Compression budgets** ([Lean statement](ShrincsGolf/Statements.lean)): for every secret key and P in {`keygen`, `sign`}, `E_{H,M}[2^(λ_P × N_P / BUDGET_P)] ≤ 2^λ_P`. Keygen and signing use `λ_P = COMPRESSION_TAIL_PARAMETER = 16`.

`Pr_H` is over H; `E_{H,M}` is over an independently sampled random oracle H and uniform 32-byte message M.

By Markov's inequality, for `t ≥ 1`, `Pr[N_P ≥ t × BUDGET_P] ≤ 2^(-λ_P × (t - 1))`.
In particular, keygen/signing reach twice their budget with probability at most `2^-16`.
These are honest-run bounds over a uniform message and random oracle, not bounds for
adaptively chosen messages. Failed stages retain their work; unreached
stages cost zero. There is no hard keygen/signing compression ceiling. Retry cutoffs must
still satisfy completeness and the universal termination limit.

3. **Verification cycles** ([Lean statement](ShrincsGolf/Statements.lean)): for every oracle H and every message, public key and `S`-byte signature, a direct [`verify`](#verify) run costs at most [`C`](#submission) total cycles. This includes HASH, ordinary instructions and work before rejection or failure. It does not require an honest key, signature or successful run.
4. **Verification compressions** ([Lean statement](ShrincsGolf/Statements.lean)): for every oracle H and every message, public key and `S`-byte signature, the compression count `N_verify` of a direct [`verify`](#verify) run satisfies `5,024 × N_verify ≤ 4,121 × S`. This includes work before rejection or failure and does not require an honest key, signature or successful run.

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

**Security** ([Lean statement](ShrincsGolf/Statements.lean)): for every Adv and `Q >= 1`, `Pr[Adv wins] <= Q / 2^SECURITY_BITS`, over the secret key, H, and `Adv`’s private randomness.

### Verification ceilings

The certificate requires both limits:

- `C ≤ S × VERIFICATION_CYCLES_PER_BYTE = 200 × S`, for all charged verification
  work, including hashing.
- `5,024 × N_verify ≤ 4,121 × S`, for every direct verification run. The exact
  compression allowance is `4,121 / 5,024` per signature byte (approximately 0.82);
  it is a worst-case bound, not an average-case budget.

Both use declared signature bytes `S`, with no rounding or division in the checked
inequalities. A zero-byte signature therefore requires `C = 0` and zero verification
compressions. The constants are defined in `ShrincsGolf/Parameters.lean`; the Lean
certificate enforces both limits. Preliminary Python policy checks do not enforce them.

### Termination

**Termination** ([Lean statement](ShrincsGolf/Statements.lean)): every program terminates with a result or failure in fewer than `CYCLE_LIMIT` cycles, for every input and oracle.

## Ranking

Lower scores win: `score = (S << 26) | A`. Signature size takes priority; equal-size
signatures are ranked by the sum `A` of the keygen, sign, and verify image sizes.
Each image counts `4 × instruction count + embedded-data bytes`, including data
repeated across images. Source files, proofs and runtime memory do not count.

Each image is below `2^20` bytes, so `A < 3 × 2^20 < 2^22`; 22 bits suffice.
The established 26-bit field is retained to preserve the score encoding, and the
fields cannot overlap. With `S ≤ 2^14`, the score is below `2^41`, safely within
the exact JSON integer range. Equal `S` and `A` remain tied; verification cycles
do not break ties.
The verifier requires a kernel-checked `algorithm_bytes` theorem matching claim `A`
to these exact images, in addition to the correctness certificate.

## RISC-V interface

Use [RV64I](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv64.html) and the [M extension](https://docs.riscv.org/reference/isa/v20260120/unpriv/m-st-ext.html).

Each program satisfies **`4 × instruction count + embedded-data bytes < MAX_PROGRAM_BYTES`**.

### Code and memory

Code occupies a separate, immutable instruction address space. Instruction i is at `0x1000 + 4 × i`.

Memory occupies `0x000000`–`0xFFFFFF` (16 MiB).

Load D embedded bytes at `data_base = 16 × floor((0x1000000 - D) / 16)`. Initially, `sp = data_base` and `PC = 0x1000`; all other registers are zero.

### Inputs and outputs

Each submission specifies four byte offsets, shared by all three programs: δ<sub>message</sub>, δ<sub>secret key</sub>, δ<sub>public key</sub>, and δ<sub>signature</sub>. Each gives the memory address where that object is written or read. The buffers have the sizes in [Parameters](#parameters), start at 8-byte-aligned addresses, and end at or below `data_base` for every program. Nonempty buffers do not overlap; a zero-length signature buffer may share an address.

Before each execution, memory is zero except for embedded data and the inputs listed under [Programs](#programs); unused object buffers remain zero.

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
- **Failure costs:** an invalid fetch or undecodable instruction fails at 0 additional cycles. A failing decoded instruction, invalid HASH arguments, an unknown syscall, or HALT with a nonzero exit code costs 1 cycle and makes no oracle call. Work performed before failure remains charged.

## Preparing a submission

Solver submissions may edit only the following files:

```text
submission/claim.json           required, at most 512 bytes
submission/Solution.lean        required
submission/ShrincsGolfCandidate/…   optional helper modules, .lean only
```

`claim.json` contains exactly `S`, `C`, `A`, and `layout`. The first three values
and all four layout offsets are nonnegative integers. Offsets must satisfy the
[buffer layout requirements](#inputs-and-outputs). The following values are
illustrative and must match the submitted scheme:

```json
{"S": 7856, "C": 1571200, "A": 12000,
 "layout": {"message": 0, "secret_key": 32, "public_key": 64, "signature": 96}}
```

The preliminary [source-policy check](verifier/check_submission.py) enforces:

- At most 1,000 entries, including directories, 8 MiB per file, and 32 MiB total.
- Regular files and directories only; no symlinks or special files. Helper modules
  may be nested within `ShrincsGolfCandidate/`.
- ASCII module identifiers and ordinary `import` headers; no `prelude` or
  alternate `module` headers.
- Imports from the submitted helper modules, `ShrincsGolf` and its six contract modules,
  or `Mathlib`, `ToMathlib`, `VCVio`, `RiscvZkvm`, `Batteries`, `Lean`, `Init`, and `Std`.

Policy checks validate claim syntax, size ranges, memory bounds, and buffer
alignment and overlap. The Lean proofs establish the exact images, layout,
signature and program sizes, and all certificate requirements, including
`C ≤ 200 × S` and the universal verification compression limit. Passing policy
alone does not certify a submission or produce a score.

## Lean project

[`ShrincsGolf.Certificate submission C`](ShrincsGolf/Statements.lean) in [ShrincsGolf/Statements.lean](ShrincsGolf/Statements.lean) is the competition claim for the exact three program images and declared sizes. Besides the statements above, it contains [`Admission`](ShrincsGolf/Statements.lean): the size maxima, the program size limit, and the buffer layout rules. [ShrincsGolf/Security.lean](ShrincsGolf/Security.lean) defines the attacker and the strong-unforgeability experiment; [ShrincsGolf/Riscv.lean](ShrincsGolf/Riscv.lean) defines execution and costs. In Lean, the adversary is an `OracleComp` over coins, H, and the signing oracle: a computation that makes finitely many queries and then submits a forgery or gives up. A strategy that could run for ever is represented by its truncations, which give up where they are cut. Giving up never wins, and such a strategy's win probability is the limit of its truncations', so the bound over all adversaries bounds every adaptive strategy.

The verifier's [challenge template](verifier/Challenge.lean.in) and
[comparator configuration](verifier/comparator.json) also require these exports
in the `ShrincsGolf.Challenge` namespace:

| Export | Requirement |
| --- | --- |
| `submission` | The exact program images, signature size, and memory layout |
| `signature_bytes` | The signature size equals claim `S` |
| `layout_offsets` | The memory layout equals the four claimed offsets |
| `algorithm_bytes` | The three image byte sizes sum to claim `A` |
| `certificate` | `ShrincsGolf.Certificate submission C` for the claimed cycle bound |

`algorithm_bytes` is a separate claim-matching theorem, not an additional field of
`ShrincsGolf.Certificate`. All exports are checked against the trusted challenge, with
the permitted axioms listed above.

Define these exports in `submission/Solution.lean`. This skeleton uses the
illustrative claim above; supply `sizes`, `layout`, `images`, and the proofs for
your scheme:

```lean
import ShrincsGolf
-- import ShrincsGolfCandidate.YourModules as needed

namespace ShrincsGolf.Challenge

noncomputable def submission : ShrincsGolf.Submission := ⟨sizes, layout, images⟩

theorem signature_bytes : submission.sizes.signature = 7856 := by decide
theorem layout_offsets : submission.layout =
  { message := 0, secretKey := 32, publicKey := 64, signature := 96 } := by decide
theorem algorithm_bytes :
  (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
  (submission.image .verify).byteSize = 12000 := by decide
theorem certificate : ShrincsGolf.Certificate submission 1571200 := …

end ShrincsGolf.Challenge
```

Images are `ShrincsGolf.Riscv.Image` values containing a list of 32-bit instruction
words and a list of data bytes. They may be literals or generated in Lean; the
proofs must cover the exact resulting terms. `Admission` is decidable;
`by decide +kernel` can avoid elaborator recursion limits on large images.

The verifier generates its own `ShrincsGolf.Challenge` from the trusted template.
Do not import that module into the solution. The template's `sorry` placeholders
specify proof obligations; the submitted exports may not depend on `sorry` or
`native_decide`.

In an isolated environment, the verifier builds and exports the organizer's
challenge, then builds and exports the solution, compares its required statements
and definition against the challenge, and replays the proofs through Lean's kernel.
Use the toolchain in this repository's [`lean-toolchain`](lean-toolchain) and the
dependencies pinned in this repository's [`lake-manifest.json`](lake-manifest.json).
See [README.md](README.md#verification-workflow-and-build-caches) for the execution
environment and resource limits.

## Design guidance

The following considerations help satisfy the requirements above:

- Reject alternate encodings or changes to unused signature bits that would turn
  a returned signature into a different accepting signature. Strong unforgeability
  applies even when the message has already been signed.
- Include all rejection and failure paths in both verification resource proofs.
  Retry cutoffs in keygen or signing must satisfy termination and the completeness
  requirement for every message under the same oracle.
- Plan the security reduction around the 16-byte public key and `Q / 2^127`
  bound. Use explicit domain separation and account for multiple targets in the
  reduction; H provides no implicit domain separation.
- Distinguish hash calls from compressions: one HASH invocation counts once in
  the security experiment but consumes one compression per 64 input bytes.
- Derive any signing randomizer deterministically, for example from a
  domain-separated hash of the secret key and message.

## Scope

- **Security model:** the certificate proves classical, single-user strong unforgeability
  in the shared random-oracle model, with the bound stated in [Security](#security).
  It does not prove quantum or multi-user security, or security for a concrete hash implementation.
- **Signing lifetime:** the security guarantee covers at most `2^40` signing requests
  under one key, including failed requests.
- **Execution costs:** the budgets use the [specified RV64IM and HASH charges](#risc-v-programs).
  These are model costs, not measurements of physical hardware or a threshold-signing protocol.
