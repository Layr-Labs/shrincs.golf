import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.WireViews

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Digits Requests CounterWire

def counterBits : Fin 5 → Nat := ![26, 25, 25, 25, 25]

theorem counter_fits (s : Sig) (i : Fin 5) : counterAt s i < 2 ^ counterBits i := by
  fin_cases i
  · exact s.ctrFts.isLt
  · exact (s.ht 0).ctr.isLt
  · exact (s.ht 1).ctr.isLt
  · exact (s.ht 2).ctr.isLt
  · exact (s.ht 3).ctr.isLt

theorem decoded_headroom (w : Short) (hw : validShort w) (i : Fin 5) :
    counterAt (decodeSig w) i + groupSize i ≤ 2 ^ counterBits i := by
  have pos : 0 < groupSize i := by fin_cases i <;> decide
  let last : Fin 5 → Nat := fun k => groupSize k - 1
  have hi := counter_fits (restore w last) i
  rw [restore_ctr w hw last i (by dsimp [last]; omega)] at hi
  change counterAt (restore w (fun _ => 0)) i + groupSize i ≤ _
  rw [restore_ctr w hw (fun _ => 0) i pos]
  dsimp [last] at hi
  omega

structure SameBody (s t : Sig) : Prop where
  rand : s.rand = t.rand
  uPath : s.uPath = t.uPath
  bgs6 : s.bgs6 = t.bgs6
  bgs7 : s.bgs7 = t.bgs7
  wots : ∀ l, (s.ht l).wots = (t.ht l).wots
  auth : ∀ l, (s.ht l).auth = (t.ht l).auth
  hi : ∀ l, (s.ht l).hi = (t.ht l).hi

theorem restore_sameBody (w : Short) (j k : Fin 5 → Nat) : SameBody (restore w j) (restore w k) := by
  unfold restore decodeSigLong CounterWire.unpack
  simp only [CounterWire.read_writeLong]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem restore_fields (w : Short) (j : Fin 5 → Nat) : SameBody (restore w j) (decodeSig w) :=
  restore_sameBody w j _

end ShrincsGolfCandidate.V3.Spec
