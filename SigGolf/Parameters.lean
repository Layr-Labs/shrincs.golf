import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Fintype.Basic

/-! # Parameters

The competition's constants, its byte types, the four programs, and what a submission declares:
its object sizes and one memory layout. Read this file first; `Oracle`, `Riscv`, `Programs`,
`Security`, and `Statements` build on it in that order. -/

namespace SigGolf

/-! ### Honest budgets, in 64-byte hash compressions -/

/-- SLH-DSA-128s reference: top-tree generation, with the public-seed midstate cached. -/
def BUDGET_KEYGEN : Nat := 292351
/-- SLH-DSA-128s reference: FORS, message hashes, and seven tree layers (rounded as 2.22M). -/
def BUDGET_SIGN : Nat := 2218483
def BUDGET_EXPAND : Nat := 2 ^ 20

/-- Tail parameter λ in `E[2^(λ * N / B)] ≤ 2^λ` for keygen and signing. -/
def COMPRESSION_TAIL_PARAMETER : Nat := 16

/-- BIP 340 verification cost expressed in compressions per signature byte. -/
def VERIFICATION_COMPRESSIONS_PER_BYTE : Nat := 2

/-! ### Security -/

/-- Signing requests the adversary may make. -/
def LIFETIME : Nat := 2 ^ 40

/-- When the whole experiment makes at most `Q` hash calls, honest ones included, a forgery has
probability at most `Q / 2 ^ SECURITY_BITS`. -/
def SECURITY_BITS : Nat := 127

/-- Allowed probability, over the oracle, that some honest message fails. -/
noncomputable def FAILURE : ENNReal := 1 / 2 ^ 128

/-! ### Machine and object limits -/

/-- RISC-V cycles charged per 64-byte oracle compression block. -/
def ORACLE_QUERY_RISCV_CYCLES : Nat := 300

/-- Every program halts below this many cycles. Execution is also cut off after this many
instructions, which loses nothing since each instruction costs at least one cycle. -/
def CYCLE_LIMIT : Nat := 2 ^ 36

/-- Data memory, 16 MiB. -/
def MEMORY_BYTES : Nat := 2 ^ 24

/-- Bound on `4 × instructions + embedded data bytes` per program. -/
def MAX_PROGRAM_BYTES : Nat := 2 ^ 20

def MAX_CACHE_BYTES : Nat := 2 ^ 17

def MAX_WITNESS_BYTES : Nat := 2 ^ 17

def MAX_SIGNATURE_BYTES : Nat := 2 ^ 14

/-! ### Objects -/

abbrev Byte := BitVec 8

/-- `n` bytes as one little-endian bit vector. -/
abbrev Bytes (n : Nat) := BitVec (8 * n)
abbrev SecretKey := Bytes 32
abbrev Message := Bytes 32
abbrev PublicKey := Bytes 16

inductive Program where
  | keygen | sign | expand | verify
  deriving DecidableEq

instance : Fintype Program :=
  ⟨{.keygen, .sign, .expand, .verify}, fun program => by cases program <;> simp⟩

def Program.budget : Program → Option Nat
  | .keygen => some BUDGET_KEYGEN
  | .sign => some BUDGET_SIGN
  | .expand => some BUDGET_EXPAND
  | .verify => none

/-- Selects λ in `E[2^(λ * N / B)] ≤ 2^λ`: 16 for keygen/signing and 1 for
expansion. Verification has no moment budget, so its value is unused. -/
def Program.tailParameter : Program → Nat
  | .keygen | .sign => COMPRESSION_TAIL_PARAMETER
  | .expand | .verify => 1

/-- The README's `S`, `W`, and `K`, in bytes. -/
structure Sizes where
  signature : Nat
  witness : Nat
  cache : Nat
  deriving DecidableEq

/-- One set of byte offsets shared by all four programs. -/
structure Layout where
  message : Nat
  secretKey : Nat
  publicKey : Nat
  cache : Nat
  signature : Nat
  witness : Nat
  deriving DecidableEq

abbrev Sizes.Valid (sizes : Sizes) : Prop :=
  sizes.signature ≤ MAX_SIGNATURE_BYTES ∧ sizes.witness ≤ MAX_WITNESS_BYTES ∧
    sizes.cache ≤ MAX_CACHE_BYTES

/-- `⌈bytes / 256⌉`: verification pays one cycle per started 256-byte block of witness. -/
def witnessCharge (bytes : Nat) : Nat := (bytes + 255) / 256

end SigGolf
