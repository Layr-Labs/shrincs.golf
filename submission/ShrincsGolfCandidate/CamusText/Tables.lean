-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusText.Inflate
/-!
Shared encoding for lists of hexadecimal witnesses. The entire grammar is
a nonempty comma-separated list of lowercase hexadecimal numerals in the
canonical multiline format. Only numLit nodes may be produced for elements.
-/
namespace CamusText
open Lean

def checkTable (raw : String) : Except String (Array String) := do
  if !raw.startsWith "[\n  " || !raw.endsWith "]" then throw "bad numeric list"
  let inner := ((raw.drop 4).dropEnd 1).toString
  let mut entries := #[]
  for elt in inner.splitOn ",\n  " do
    let b := elt.toUTF8
    if b.size < 3 || b[0]! != 48 || b[1]! != 120 then throw "expected 0x"
    for k in [2:b.size] do
      let x := b[k]!
      if !((48 ≤ x && x ≤ 57) || (97 ≤ x && x ≤ 102)) then
        throw "non-hexadecimal input in table"
    entries := entries.push elt
  return entries

def numbers (n : Nat) (s : String) : Except String (Array String) := do
  checkTable (← Deflate.decode s n)

syntax:max "camusNats% " num str : term

macro_rules
  | `(camusNats% $n:num $v:str) => do
      match numbers n.getNat v.getString with
      | .error msg => Macro.throwError msg
      | .ok vals =>
        let terms : Array (TSyntax `term) := vals.map fun s => ⟨Syntax.mkNumLit s⟩
        `([$terms,*])

end CamusText
