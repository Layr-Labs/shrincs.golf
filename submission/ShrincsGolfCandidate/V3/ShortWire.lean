import ShrincsGolfCandidate.V3.ShortWireBase
import ShrincsGolfCandidate.V3.SignPayload
import ShrincsGolfCandidate.V3.LongPrefix

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Digits Requests CounterWire

set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] CounterWire.unpack CounterWire.readShort Spec.encodeSigLong

theorem encodeSig_congr (s t : Sig) (r : s.rand = t.rand) (u : s.uPath = t.uPath)
    (b6 : s.bgs6 = t.bgs6) (b7 : s.bgs7 = t.bgs7)
    (f : s.ctrFts.toNat / kFts = t.ctrFts.toNat / kFts)
    (ht : ∀ l, (s.ht l).wots = (t.ht l).wots ∧ (s.ht l).auth = (t.ht l).auth ∧
      (s.ht l).ctr.toNat / kHt l = (t.ht l).ctr.toNat / kHt l) : encodeSig s = encodeSig t := by
  have ww (l) := (ht l).1
  have aa (l) := (ht l).2.1
  have cc (l) := (ht l).2.2
  have node (i : Fin 182) : sigNode s i = sigNode t i := by
    simp only [sigNode, r, u, b6, b7, ww, aa]
  have low : (encodeSigLong s).extractLsb' 0 23296 = (encodeSigLong t).extractLsb' 0 23296 := by
    rw [prefixWords, prefixWords]
    apply congrArg (packWords 364)
    funext k
    simp only [sigWord, k.isLt, ↓reduceDIte, node]
  have payload : SignWire.sigPayload s = SignWire.sigPayload t := by
    simp only [SignWire.sigPayload, low, sigWotsTop, sigFtsTop, ww, b6, b7]
  have rawEq : compress (SignWire.sigRaw s) = compress (SignWire.sigRaw t) := by
    have c0 : (s.ht 0).ctr.toNat / 7 = (t.ht 0).ctr.toNat / 7 := cc 0
    have c1 : (s.ht 1).ctr.toNat / 7 = (t.ht 1).ctr.toNat / 7 := cc 1
    have c2 : (s.ht 2).ctr.toNat / 7 = (t.ht 2).ctr.toNat / 7 := cc 2
    have c3 : (s.ht 3).ctr.toNat / 7 = (t.ht 3).ctr.toNat / 7 := cc 3
    change s.ctrFts.toNat / 7 = t.ctrFts.toNat / 7 at f
    let make (d z a b e : Nat) : Groups :=
      ⟨BitVec.ofNat 15 d, BitVec.ofNat 15 z, BitVec.ofNat 15 a, BitVec.ofNat 15 b, BitVec.ofNat 15 e,
       BitVec.ofNat 25 (mixedRank (d/32768) (z/32768) (a/32768) (b/32768) (e/32768))⟩
    change make (s.ctrFts.toNat/7) ((s.ht 0).ctr.toNat/7) ((s.ht 1).ctr.toNat/7)
      ((s.ht 2).ctr.toNat/7) ((s.ht 3).ctr.toNat/7) =
      make (t.ctrFts.toNat/7) ((t.ht 0).ctr.toNat/7) ((t.ht 1).ctr.toNat/7)
        ((t.ht 2).ctr.toNat/7) ((t.ht 3).ctr.toNat/7)
    rw [f,c0,c1,c2,c3]
  rw [SignWire.encoded, SignWire.encoded, payload, rawEq]

end ShrincsGolfCandidate.V3.Spec
