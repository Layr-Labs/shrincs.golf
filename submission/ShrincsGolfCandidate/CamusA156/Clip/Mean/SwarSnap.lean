-- SPDX-License-Identifier: Apache-2.0
import Lean.Elab.SyntheticMVars
import Lean.Elab.Syntax

open Lean Elab Term

namespace A156.ClipClosed.Swar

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

/-- Intermediates are emitted as chunked `Nat` numerals via `Kernel.whnf` so downstream
kernel reductions read `O(1)` cached numerals while `lean4export` stays linear-time.
The literal carries no authority; every caller proves equality by kernel check. -/
elab "snapNat% " t:term : term => do
  let a ← elabTermAndSynthesize t (some (mkConst ``Nat))
  let e ← instantiateMVars a
  if e.hasMVar || e.hasFVar then throwError "snapNat%: expected closed term"
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  match r with
  | .lit (.natVal v) => return mkChunkedNat 4096 v
  | _ => throwError "snapNat%: term did not reduce to a Nat literal"

end A156.ClipClosed.Swar
