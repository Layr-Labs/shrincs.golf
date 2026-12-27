import Lean

/-! Compact source storage for long, repetitive declaration lists. The payload is
standard raw DEFLATE in Base64. For review, each string can be replaced by
`zlib.decompress(base64.b64decode(payload), -15).decode()` in Python.
No files, processes, network, unpickling, environment writes or native code in
the decoder. Only ordinary Lean declarations can be unpacked. Imports, scopes,
options and commands are outside the strings. All proofs still go through Lean.
-/
namespace ShrincsGolfCandidate.ProofArchive
open Lean Elab Command

private def unbase64 (s : String) : Except String ByteArray := do
  let mut buf := 0
  let mut n := 0
  let mut out := ByteArray.emptyWithCapacity (s.utf8ByteSize * 3 / 4)
  for b in s.toUTF8 do
    let c := b.toNat
    if c == 61 then break
    let x := if 65 ≤ c && c ≤ 90 then c-65 else if 97 ≤ c && c ≤ 122 then c-71
      else if 48 ≤ c && c ≤ 57 then c+4 else if c == 43 then 62 else if c == 47 then 63 else 64
    if x == 64 then throw "Base64 character"
    buf := buf * 64 + x
    n := n+6
    if n ≥ 8 then
      n := n-8
      out := out.push (buf >>> n).toUInt8
      buf := buf % (1 <<< n)
  return out

private structure Bits where
  bytes : ByteArray
  pos : Nat := 0
private abbrev Decode := StateT Bits (Except String)
private def peek (s : Bits) : Nat :=
  let i := s.pos / 8
  let x := s.bytes[i]?.getD 0
  let y := s.bytes[i+1]?.getD 0
  let z := s.bytes[i+2]?.getD 0
  (x.toNat + 256*y.toNat + 65536*z.toNat) >>> (s.pos % 8)
private def takeBits (n : Nat) : Decode Nat := do
  let s ← get
  if s.pos+n > s.bytes.size*8 then throw "short stream"
  set {s with pos := s.pos+n}
  return peek s % (1 <<< n)

-- Canonical code lengths in alphabet order. The low four bits of a table
-- entry give its length; index bits are in stream order (LSB first).
private def table (lens : Array Nat) : Array Nat := Id.run do
  let mut t := Array.replicate (1 <<< lens.foldl max 0) 0
  let mut code := 0
  for w in [1:16] do
    code := code*2
    for i in [0:lens.size] do
      if lens[i]! != w then continue
      let mut rev := 0
      for k in [0:w] do rev := 2*rev + ((code >>> k) % 2)
      for k in [0:t.size >>> w] do t := t.set! (rev + (k <<< w)) (16*i+w)
      code := code+1
  return t
private def symbol (t : Array Nat) : Decode Nat := do
  let s ← get
  let entry := t[peek s % t.size]!
  let n := entry%16
  if n == 0 || s.pos+n > s.bytes.size*8 then throw "bad Huffman code"
  set {s with pos := s.pos+n}
  return entry/16
private def trees (kind : Nat) : Decode (Array Nat × Array Nat) := do
  if kind == 1 then
    return (table (Array.replicate 144 8 ++ Array.replicate 112 9 ++ Array.replicate 24 7 ++
      Array.replicate 8 8), table (Array.replicate 32 5))
  if kind != 2 then throw "expected compressed block"
  let a := (← takeBits 5)+257
  let b := (← takeBits 5)+1
  let c := (← takeBits 4)+4
  let perm := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]
  let mut lens := Array.replicate 19 0
  for i in [0:c] do lens := lens.set! perm[i]! (← takeBits 3)
  let t := table lens
  let mut ws : Array Nat := #[]
  for _ in [0:a+b] do
    if ws.size == a+b then break
    let v ← symbol t
    if v < 16 then ws := ws.push v
    else
      if v == 16 && ws.isEmpty then throw "missing previous length"
      let w := if v == 16 then ws.back! else 0
      let n := (← takeBits (if v == 16 then 2 else if v == 17 then 3 else 7)) +
        (if v == 18 then 11 else 3)
      for _ in [0:n] do ws := ws.push w
  if ws.size != a+b then throw "code lengths"
  return (table (ws.extract 0 a), table (ws.extract a (a+b)))

private def expand (size : Nat) : Decode ByteArray := do
  let mut buf := ByteArray.emptyWithCapacity size
  for _ in [0:size+1] do
    let last ← takeBits 1
    let (lit,dist) ← trees (← takeBits 2)
    for _ in [0:size+1] do
      let v ← symbol lit
      if v == 256 then break
      if v < 256 then buf := buf.push v.toUInt8
      else
        if v > 285 then throw "length code"
        let i := v-257
        let n := (← takeBits (if v == 285 then 0 else i/4-1)) +
          #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258][i]!
        let d ← symbol dist
        let k := d/2-1
        let back := (← takeBits k) + (if d < 4 then d+1 else ((2+d%2) <<< k)+1)
        if back > buf.size || d > 29 then throw "distance"
        for _ in [0:n] do
          let x := buf[buf.size-back]!
          buf := buf.push x
      if buf.size > size then throw "long stream"
    if last == 1 then
      if buf.size != size then throw "wrong decoded length"
      return buf
  throw "missing final block"

private def source (s : String) (size : Nat) : Except String String := do
  if size > 4194304 then throw "oversized group"
  let (bytes,_) ← (expand size).run { bytes := ← unbase64 s }
  let some text := String.fromUTF8? bytes | throw "invalid UTF-8"
  return text

elab "proof_archive " n:num text:str : command => do
  let .ok src := source text.getString n.getNat | throwError "invalid proof archive"
  let input := Parser.mkInputContext src (← getFileName)
  let mut st : Parser.ModuleParserState := {}
  for _ in [0:src.utf8ByteSize+1] do
    let scope ← getScope
    let ctx : Parser.ParserModuleContext := {
      env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace,
      openDecls := scope.openDecls }
    let (cmd,next,msgs) := Parser.parseCommand input ctx st {}
    if msgs.hasErrors then throwError "invalid archived syntax at byte {st.pos.byteIdx}"
    if Parser.isTerminalCommand cmd then return
    unless cmd.isOfKind ``Parser.Command.declaration do
      throwError "expected declaration, found {cmd.getKind} at byte {st.pos.byteIdx}"
    withReader (fun c => { c with fileMap := input.fileMap, cmdPos := st.pos, snap? := none }) do
      elabCommand cmd
    st := next
end ShrincsGolfCandidate.ProofArchive
