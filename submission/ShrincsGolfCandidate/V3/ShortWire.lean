import ShrincsGolfCandidate.V3.ShortWireBase

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Digits Requests CounterWire

theorem encodeSig_congr (s t : Sig) (r : s.rand = t.rand) (u : s.uPath = t.uPath)
    (b6 : s.bgs6 = t.bgs6) (b7 : s.bgs7 = t.bgs7)
    (f : s.ctrFts.toNat / kFts = t.ctrFts.toNat / kFts)
    (ht : ∀ l, (s.ht l).wots = (t.ht l).wots ∧ (s.ht l).auth = (t.ht l).auth ∧
      (s.ht l).hi = (t.ht l).hi ∧ (s.ht l).ctr.toNat / kHt l = (t.ht l).ctr.toNat / kHt l) :
    encodeSig s = encodeSig t := by
  have ww (l) := (ht l).1
  have aa (l) := (ht l).2.1
  have hh (l) := (ht l).2.2.1
  have cc (l) := (ht l).2.2.2
  have node (i : Fin 182) : sigNode s i = sigNode t i := by
    simp only [sigNode, r, u, b6, b7, ww, aa]
  have word (k : Fin 364) : sigWord s k = sigWord t k := by
    simp only [sigWord, node]
  have payload : sigPayload s = sigPayload t := by
    have hword : sigWord s = sigWord t := funext word
    simp only [sigPayload, sigWotsTop, sigFtsTop, hword, b6, b7, hh]
  have rawEq : compress (sigRaw s) = compress (sigRaw t) := by
    have c0 : (s.ht 0).ctr.toNat / 6 = (t.ht 0).ctr.toNat / 6 := cc 0
    have c1 : (s.ht 1).ctr.toNat / 9 = (t.ht 1).ctr.toNat / 9 := cc 1
    have c2 : (s.ht 2).ctr.toNat / 7 = (t.ht 2).ctr.toNat / 7 := cc 2
    have c3 : (s.ht 3).ctr.toNat / 9 = (t.ht 3).ctr.toNat / 9 := cc 3
    change s.ctrFts.toNat / 10 = t.ctrFts.toNat / 10 at f
    unfold compress sigRaw
    simp only [BitVec.toNat_cast, f, c0, c1, c2, c3]
  rw [encodeSig_eq, encodeSig_eq, payload, rawEq]

end ShrincsGolfCandidate.V3.Spec
