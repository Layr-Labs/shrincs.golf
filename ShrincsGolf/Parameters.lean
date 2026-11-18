import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Fintype.Basic

/-! # Parameters

The competition's constants, its byte types, the three programs, and what a submission declares:
its object sizes and one memory layout. Read this file first; `Oracle`, `Riscv`, `Programs`,
`Security`, and `Statements` build on it in that order. -/

namespace ShrincsGolf

/-! ### Honest budgets, in 64-byte hash compressions -/

/-- SLH-DSA with `(h, d, k, a, w) = (40, 5, 9, 16, 64)`, using the
SPHINCS-Parameters cost model at `fbab964`: key generation. -/
def BUDGET_KEYGEN : Nat := 395263
/-- Signing under the same SLH-DSA reference parameters and cost model. -/
def BUDGET_SIGN : Nat := 3744996

/-- Tail parameter λ in `E[2^(λ * N / B)] ≤ 2^λ` for keygen and signing. -/
def COMPRESSION_TAIL_PARAMETER : Nat := 16

/-- Total verification cycles per signature byte, including HASH and ordinary instructions. -/
def VERIFICATION_CYCLES_PER_BYTE : Nat := 200

/-- The reference's average verification compressions, used as a universal ceiling per
`VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR` signature bytes. -/
def VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR : Nat := 4121
/-- The reference signature bytes: the exact compression allowance is `4121 / 5024`,
approximately `0.82` per byte. Bounds use cross-multiplication, without rounding. -/
def VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR : Nat := 5024

/-! ### Security -/

/-- Signing requests the adversary may make. -/
def LIFETIME : Nat := 2 ^ 40

/-- When the whole experiment makes at most `Q` hash calls, honest ones included, a forgery has
probability at most `Q / 2 ^ SECURITY_BITS`. -/
def SECURITY_BITS : Nat := 127

/-- Allowed probability, over the oracle, that some honest message fails. -/
noncomputable def FAILURE : ENNReal := 1 / 2 ^ 128

/-! ### Machine and object limits -/

/-- RISC-V cycles charged per 64-byte oracle compression block, calibrated to SHA-NI. -/
def ORACLE_QUERY_RISCV_CYCLES : Nat := 130

/-- Every program halts below this many cycles. Execution is also cut off after this many
instructions, which loses nothing since each instruction costs at least one cycle. -/
def CYCLE_LIMIT : Nat := 2 ^ 36

/-- Data memory, 16 MiB. -/
def MEMORY_BYTES : Nat := 2 ^ 24

/-- Bound on `4 × instructions + embedded data bytes` per program. -/
def MAX_PROGRAM_BYTES : Nat := 2 ^ 20

def MAX_SIGNATURE_BYTES : Nat := 2 ^ 14

/-! ### Objects -/

abbrev Byte := BitVec 8

/-- `n` bytes as one little-endian bit vector. -/
abbrev Bytes (n : Nat) := BitVec (8 * n)
abbrev SecretKey := Bytes 32
abbrev Message := Bytes 32
abbrev PublicKey := Bytes 16

inductive Program where
  | keygen | sign | verify
  deriving DecidableEq

instance : Fintype Program :=
  ⟨{.keygen, .sign, .verify}, fun program => by cases program <;> simp⟩

def Program.budget : Program → Option Nat
  | .keygen => some BUDGET_KEYGEN
  | .sign => some BUDGET_SIGN
  | .verify => none

/-- Selects λ in `E[2^(λ * N / B)] ≤ 2^λ` for keygen/signing.
Verification has no moment budget, so its value is unused. -/
def Program.tailParameter : Program → Nat
  | .keygen | .sign => COMPRESSION_TAIL_PARAMETER
  | .verify => 1

/-- The signature size `S`, in bytes. -/
structure Sizes where
  signature : Nat
  deriving DecidableEq

/-- One set of byte offsets shared by all three programs. -/
structure Layout where
  message : Nat
  secretKey : Nat
  publicKey : Nat
  signature : Nat
  deriving DecidableEq

abbrev Sizes.Valid (sizes : Sizes) : Prop :=
  sizes.signature ≤ MAX_SIGNATURE_BYTES

end ShrincsGolf
