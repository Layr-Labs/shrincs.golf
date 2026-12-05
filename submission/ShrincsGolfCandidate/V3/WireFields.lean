import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.WireViews

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Digits Requests CounterWire

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
attribute [local irreducible] CounterWire.unpack CounterWire.readShort CounterWire.writeLong
set_option linter.unusedSimpArgs false

def counterBits : Fin 5 → Nat := ![25, 23, 23, 23, 22]

theorem counter_fits (s : Sig) (i : Fin 5) : counterAt s i < 2 ^ counterBits i := by
  fin_cases i
  · exact s.ctrFts.isLt
  · exact (s.ht 0).ctr.isLt
  · exact (s.ht 1).ctr.isLt
  · exact (s.ht 2).ctr.isLt
  · exact (s.ht 3).ctr.isLt

theorem decoded_headroom (w : Short) (i : Fin 5) :
    counterAt (decodeSig w) i + groupSize i ≤ 2 ^ counterBits i := by
  have pos : 0 < groupSize i := by fin_cases i <;> decide
  let last : Fin 5 → Nat := fun k => groupSize k - 1
  have hi := counter_fits (restore w last) i
  rw [restore_ctr w last i (by dsimp [last]; omega)] at hi
  change counterAt (restore w (fun _ => 0)) i + groupSize i ≤ _
  rw [restore_ctr w (fun _ => 0) i pos]
  dsimp [last] at hi
  omega

structure SameBody (s t : Sig) : Prop where
  rand : s.rand = t.rand
  uPath : s.uPath = t.uPath
  bgs6 : s.bgs6 = t.bgs6
  bgs7 : s.bgs7 = t.bgs7
  wots : ∀ l, (s.ht l).wots = (t.ht l).wots
  auth : ∀ l, (s.ht l).auth = (t.ht l).auth

private theorem eq_node (w : Short) (j k : Fin 5 → Nat) (off : Nat) (fit : off + 16 ≤ 2912) :
    nodeOfBytes (unpack w j) off = nodeOfBytes (unpack w k) off := by
  apply Prod.ext
  · exact (unpack_low w j _ 64 (by omega)).trans (unpack_low w k _ 64 (by omega)).symm
  · exact (unpack_low w j _ 64 (by omega)).trans (unpack_low w k _ 64 (by omega)).symm

private theorem eq_node129 (w : Short) (j k : Fin 5 → Nat) (off : Nat) (fit : off + 16 ≤ 2912)
    {a b : BitVec 1} (top : a = b) : node129OfBytes (unpack w j) off a = node129OfBytes (unpack w k) off b :=
  Prod.ext ((unpack_low w j (8*off) 64 (by omega)).trans (unpack_low w k (8*off) 64 (by omega)).symm)
    (Prod.ext ((unpack_low w j (8*(off+8)) 64 (by omega)).trans
      (unpack_low w k (8*(off+8)) 64 (by omega)).symm) top)

theorem restore_sameBody (w : Short) (j k : Fin 5 → Nat) : SameBody (restore w j) (restore w k) := by
  have f (r : Fin 5 → Nat) :
      ((unpack w r).extractLsb' 23488 64).extractLsb' 0 55 = w.extractLsb' 23488 55 :=
    (extract_inside _ 23488 64 0 55 (by decide)).trans (unpack_bgs w r)
  have fts := (f j).trans (f k).symm
  have ots0 (r : Fin 5 → Nat) (off n : Nat) (fit : off + n ≤ 41) :
      ((unpack w r).extractLsb' 23296 64).extractLsb' off n = (w.extractLsb' 23296 41).extractLsb' off n := by
    rw [← unpack_w02 w r, extract_inside _ _ _ _ _ (by omega), extract_inside _ _ _ _ _ fit]
  have ots1 (r : Fin 5 → Nat) (off n : Nat) (fit : off + n ≤ 44) :
      ((unpack w r).extractLsb' 23360 64).extractLsb' off n = (w.extractLsb' 23360 44).extractLsb' off n := by
    rw [← unpack_w13 w r, extract_inside _ _ _ _ _ (by omega), extract_inside _ _ _ _ _ fit]
  refine ⟨eq_node w j k 0 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    exact eq_node w j k _ (by have := i.isLt; omega)
  · funext r
    have hr := r.isLt
    apply congrArg₂ BgsRound6Sig.mk
    · exact eq_node129 w j k _ (by omega) (congrArg (fun x : BitVec 55 => x.extractLsb' (7*r.val) 1) fts)
    · funext i
      exact eq_node129 w j k _ (by have := i.isLt; omega)
        (congrArg (fun x : BitVec 55 => x.extractLsb' (7*r.val + 1 + i.val) 1) fts)
  · apply congrArg₂ BgsRound5Sig.mk
    · exact eq_node129 w j k _ (by decide) (congrArg (fun x : BitVec 55 => x.extractLsb' 49 1) fts)
    · funext i
      exact eq_node129 w j k _ (by have := i.isLt; omega)
        (congrArg (fun x : BitVec 55 => x.extractLsb' (50+i.val) 1) fts)
  · intro l
    funext c
    have limit : htSigOff l + 16 * htL l ≤ 2912 := by fin_cases l <;> decide
    apply eq_node129 w j k _ (by have := c.isLt; omega)
    fin_cases l
    · exact congrArg (fun x : BitVec 21 => x.extractLsb' c.val 1)
        ((ots0 j 0 21 (by decide)).trans (ots0 k 0 21 (by decide)).symm)
    · exact congrArg (fun x : BitVec 22 => x.extractLsb' c.val 1)
        ((ots1 j 0 22 (by decide)).trans (ots1 k 0 22 (by decide)).symm)
    · exact congrArg (fun x : BitVec 20 => x.extractLsb' c.val 1)
        ((ots0 j 21 20 (by decide)).trans (ots0 k 21 20 (by decide)).symm)
    · exact congrArg (fun x : BitVec 22 => x.extractLsb' c.val 1)
        ((ots1 j 22 22 (by decide)).trans (ots1 k 22 22 (by decide)).symm)
  · intro l
    funext i
    have limit : htSigOff l + 16 * htL l + 16 * htH l ≤ 2912 := by fin_cases l <;> decide
    exact eq_node w j k _ (by have := i.isLt; omega)

theorem restore_fields (w : Short) (j : Fin 5 → Nat) : SameBody (restore w j) (decodeSig w) :=
  restore_sameBody w j _

end ShrincsGolfCandidate.V3.Spec
