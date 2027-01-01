-- SPDX-License-Identifier: Apache-2.0
import Lean

open Lean Elab Term

namespace A156.ClipClosed.Refunds.Duplex.Counters

/-- Emit a `Nat` as a balanced `Nat.shiftLeft`/`Nat.add` tree with leaves `≤ chunkBits` bits,
avoiding `O(bits²)` decimal serialization in `lean4export` while preserving exact definitional
equality and `O(1)` kernel WHNF caching. -/
private partial def mkChunkedNat (chunkBits : Nat) (v : Nat) : Expr :=
  let bits := if v == 0 then 0 else v.log2 + 1
  if bits ≤ chunkBits then
    mkRawNatLit v
  else
    let half := ((bits / 2 + chunkBits - 1) / chunkBits) * chunkBits
    let half := if half ≥ bits then chunkBits else half
    let hi := v >>> half
    let lo := v - (hi <<< half)
    let shifted := mkApp2 (mkConst ``Nat.shiftLeft) (mkChunkedNat chunkBits hi) (mkRawNatLit half)
    if lo == 0 then shifted
    else mkApp2 (mkConst ``Nat.add) shifted (mkChunkedNat chunkBits lo)

/-- Intermediates are emitted as chunked numerals to keep repeated reductions small and
`lean4export` serialization linear-time. The resulting data has no authority. Each caller
must prove a separate equality or certify the bound it uses by a kernel-checked declaration. -/
elab "snapshotNat% " t:term : term => do
  let a ← elabTermAndSynthesize t (some (mkConst ``Nat))
  let e ← instantiateMVars a
  if e.hasMVar || e.hasFVar then throwError "expected closed input"
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  match r with
  | .lit (.natVal v) => return mkChunkedNat 4096 v
  | _ => throwError "cannot compute checkpoint"

end A156.ClipClosed.Refunds.Duplex.Counters
