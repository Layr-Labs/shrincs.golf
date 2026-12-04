/-
SPEC-B: signing (`big/SPEC.md` 8), in the call order of the reference and of the sign image:
RAND; the message-digest search (counters `0, 1, ...` below `2^b_D`, first admissible digest); the forest
of the selected instance (trees in order, then FROOT); then for each layer bottom-up its layer-digest
search (counters below `2^b_i`, first accepted answer) and its tree with the selected key recording.
A search that reaches its cutoff ends the run with `none` and no further call.
-/
import ShrincsGolfCandidate.BigRung.Spec.Keygen

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

/-- A retry search: tries `ctr, ctr + 1, ...` (`fuel` of them), input `inp ctr`; the first accepted
answer stops it with its counter. -/
def search {α : Type} (inp : ℕ → Query) (acc : BitVec 256 → Option α) :
    (ctr fuel : ℕ) → Prog (Option (ℕ × α))
  | _, 0 => pure none
  | ctr, fuel + 1 => do
      let a ← ask (inp ctr)
      match acc a with
      | some x => pure (some (ctr, x))
      | none => search inp acc (ctr + 1) fuel

/-- The input of try `ctr` of the message-digest search. -/
def digestInput (r : BitVec 128) (msg : Message) (ctr : ℕ) : Query :=
  mdigQuery (BitVec.ofNat 56 ctr) r msg

/-- The input of try `ctr` of the layer-digest search of key `q` of layer `i` with message `M`. -/
def layerInput (i q : ℕ) (M : BitVec 128) (ctr : ℕ) : Query :=
  odigQueryN i (BitVec.ofNat 40 q) (BitVec.ofNat 64 ctr) M

/-- Layers `i, i+1, ...` (`fuel` of them) of a signature for instance `idx`, `M` the message of layer `i`:
per layer the counter, the one-time signature and the path; `none` if a search fails. -/
def layersSign (G : Gen) (sk : SecretKey) (idx : ℕ) :
    (i : ℕ) → (M : BitVec 128) → (fuel : ℕ) →
      Prog (Option (List (ℕ × List (BitVec 129) × List (BitVec 128))))
  | _, _, 0 => pure (some [])
  | i, M, fuel + 1 => do
      let L := G.layer i
      let q := idx / 2 ^ G.off i
      match ← search (layerInput i q M) (decodeDigits L) 0 (2 ^ L.ctrBits) with
      | none => pure none
      | some (ctr, x) =>
          let r ← otsTree L sk i (q / 2 ^ L.h) (q % 2 ^ L.h) (some x)
          match ← layersSign G sk idx (i + 1) r.1 fuel with
          | none => pure none
          | some rest => pure (some ((ctr, r.2.1, r.2.2) :: rest))

/-- `sign(sk, msg)`; `none` when a search reaches its cutoff. -/
def sign (G : Gen) (sk : SecretKey) (msg : Message) : Prog (Option (Bytes G.S)) := do
  let a ← ask (randQuery sk msg)
  let R := T128 a
  match ← search (digestInput R msg) G.parseDigest 0 (2 ^ G.dctrBits) with
  | none => pure none
  | some (dctr, f) =>
      let words := f.ranks.map G.unrankCodeword
      let fo ← forest G sk f.idx f.cs (some words)
      match ← layersSign G sk f.idx 0 fo.1 G.d with
      | none => pure none
      | some ls =>
          pure (some (encodeSig G
            { R := R, dctr := dctr, ctrs := ls.map Prod.fst, fparts := fo.2,
              lparts := ls.map Prod.snd }))

end ShrincsGolfCandidate.BigRung.Spec
