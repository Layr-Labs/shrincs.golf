import ShrincsGolfCandidate.ShrincsMachine
import ShrincsGolfCandidate.ShrincsRawOracleFixture

/-!
# Trusted-interpreter checkpoints for the compiled Candidate 1 images

Run this module as an executable with `keygen|sign|verify`, a step count, and
`zero|ones|sha256`. It runs the actual `ShrincsGolf.Riscv.execute` definition with
fresh contract initial states. These are bounded execution checks, not proofs
of refinement or universal cycle bounds.
-/

namespace ShrincsGolfCandidate.ShrincsMachineTests

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 RiscvZkvm.Interpreter

private def nibble (c : Char) : Nat :=
  if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def hexBytes (text : String) : List SLHDSA.Byte :=
  let chars := text.toList.toArray
  (List.range (chars.size / 2)).map fun i =>
    UInt8.ofNat (16 * nibble chars[2 * i]! + nibble chars[2 * i + 1]!)

private def fromBytes (n : Nat) (bs : List SLHDSA.Byte) : Bytes n :=
  BitVec.ofNat (8 * n) <|
    (bs.zipIdx).foldl (fun acc (b, i) => acc + b.toNat * 2 ^ (8 * i)) 0

def secret : SecretKey := fromBytes 32 ((List.range 32).map UInt8.ofNat)
def message : Message := fromBytes 32 ((List.range 32).map fun i => UInt8.ofNat (64 + i))
def root : PublicKey := fromBytes 16 (hexBytes ShrincsRawOracleFixture.rootHex)
def signature : Bytes 5776 := fromBytes 5776 (hexBytes ShrincsRawOracleFixture.signatureHex)

def sha256Oracle : Hash := fun q =>
  let digest := SLHDSA.Concrete.Sha2.sha256 ⟨(ShrincsBytes.unpack q.2).toArray⟩
  ShrincsBytes.pack (Vector.ofFn fun i : Fin 32 => digest[i.val]!)

def input : (p : Program) → Input ShrincsContract.sizes p
  | .keygen => secret
  | .sign => (secret, message)
  | .verify => (message, root, signature)

def checkpoint (program : Program) (steps : Nat) (hash : Hash) : Lean.Json :=
  let state := initialState ShrincsMachine.submission program (input program)
  let result := evalWithAnswerFn hash (execute (ShrincsMachine.submission.image program) steps state)
  let regs := (List.range 32).map fun i =>
    (result.state.getReg (regOfBits (BitVec.ofNat 5 i))).toNat
  Lean.Json.mkObj [
    ("cycles", Lean.toJson result.cycles),
    ("compressions", Lean.toJson result.compressions),
    ("pc", Lean.toJson result.state.pc.toNat),
    ("registers", Lean.toJson regs),
    ("success", Lean.toJson (result.exit == .success))]

end ShrincsGolfCandidate.ShrincsMachineTests

def main (args : List String) : IO Unit := do
  let program ← match args[0]? with
    | some "keygen" => pure ShrincsGolf.Program.keygen
    | some "sign" => pure ShrincsGolf.Program.sign
    | some "verify" => pure ShrincsGolf.Program.verify
    | _ => throw (IO.userError "expected keygen, sign, or verify")
  let steps ← match args[1]?.bind String.toNat? with
    | some n => pure n
    | _ => throw (IO.userError "expected a natural-number step limit")
  let hash : ShrincsGolf.Hash ← match args[2]? with
    | some "zero" => pure (fun _ => 0)
    | some "ones" => pure (fun _ => BitVec.allOnes 256)
    | some "sha256" => pure ShrincsGolfCandidate.ShrincsMachineTests.sha256Oracle
    | _ => throw (IO.userError "expected zero, ones, or sha256")
  IO.println (ShrincsGolfCandidate.ShrincsMachineTests.checkpoint program steps hash).compress
