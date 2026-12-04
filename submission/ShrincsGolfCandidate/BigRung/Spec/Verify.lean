/-
SPEC-B: verification (`big/SPEC.md` 10), with its structural rejections in order: the padding test (no
call); the digest (one call; rejected unless admissible); the forest trees and FROOT; per layer the layer
digest (rejected unless `DECODE_i` accepts, before any chain step of the layer), the chains, OPK, the
path; finally the comparison with `pk`.
-/
import ShrincsGolfCandidate.BigRung.Spec.Sign

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

/-- Verifier: layers `i, i+1, ...` (`fuel` of them) from the message `M` of layer `i`; `none` on a
rejected layer digest, else the last root. -/
def verifyLayers (G : Gen) (idx : ℕ) (p : SigParts) :
    (i : ℕ) → (M : BitVec 128) → (fuel : ℕ) → Prog (Option (BitVec 128))
  | _, M, 0 => pure (some M)
  | i, M, fuel + 1 => do
      let L := G.layer i
      let q := idx / 2 ^ G.off i
      let a ← ask (layerInput i q M (p.ctrs.getD i 0))
      match decodeDigits L a with
      | none => pure none
      | some x =>
          let part := p.lparts.getD i ([], [])
          let ends ← (List.range L.l).mapM fun c =>
            walk (wordAH 2 i 0 q) c (L.radix c - 1 - x.getD c 0) (part.1.getD c 0) (x.getD c 0)
          let b ← ask (packQuery (wordAH 3 i 0 q) ends)
          let node ← climb (onodeWord i) q part.2 0 (T128 b) L.h
          verifyLayers G idx p (i + 1) node fuel

/-- `verify(msg, pk, sig)`. -/
def verify (G : Gen) (msg : Message) (pk : BitVec 128) (sig : Bytes G.S) : Prog Bool :=
  match decodeSig G sig with
  | none => pure false
  | some p => do
      let d ← ask (digestInput p.R msg p.dctr)
      match G.parseDigest d with
      | none => pure false
      | some f => do
          let roots ← (List.range G.kt).mapM fun t =>
            verifyTree G f.idx t (f.cs.getD t 0) (G.unrankCodeword (f.ranks.getD t 0))
              (p.fparts.getD t ([], []))
          let a ← ask (rootsQuery (wordAF 12 0 0 f.idx) roots)
          match ← verifyLayers G f.idx p 0 (T128 a) G.d with
          | none => pure false
          | some top => pure (top == pk)

end ShrincsGolfCandidate.BigRung.Spec
