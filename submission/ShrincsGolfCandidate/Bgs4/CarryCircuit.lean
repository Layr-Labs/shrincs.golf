import ShrincsGolfCandidate.Bgs4.HMsgCarry
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899

/-! The two fixed, reduced top nodes used by the strict H_MSG family. -/
namespace ShrincsGolfCandidate.Bgs4.CarryCircuit

open ShrincsGolf ShrincsGolfCandidate.Bgs4 Codebook
open Security.Circuit Security.WaveD.WotsPatch2899

/-- Height eight is stored at the circuit's zero-indexed hash height seven. -/
def topHalfSite (b : Bool) : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨if b then 1 else 0, by cases b <;> decide⟩

/-- Reduction precedes extraction.  Raw answer bit 120 is not reduced node bit 120. -/
def topPair (v : CircuitVals) : HMsgCarry.TopPair :=
  fun b => merkleNodeOf (v.av (topHalfSite b))

@[simp] theorem topPair_eq_labelNode (v : CircuitVals) (b : Bool) :
    topPair v b = labelNode v (.inr (topHalfSite b)) := rfl

theorem topHalfSite_disclosed (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (b : Bool) :
    Disclosed2899 sd sw (.inr (topHalfSite b)) :=
  Or.inl (Or.inr ⟨rfl, rfl⟩)

theorem topHalfSite_ne_root (b : Bool) : topHalfSite b ≠ topRootSite := by
  cases b <;> decide

theorem parents_topRoot :
    parents topRootSite = [.inr (topHalfSite false), .inr (topHalfSite true)] := rfl

theorem topPair_congr {v w : CircuitVals}
    (h : ∀ b, v.av (topHalfSite b) = w.av (topHalfSite b)) : topPair v = topPair w := by
  funext b
  unfold topPair
  rw [h b]

/-- This is the exact extra environment agreement needed by the carry-aware
search congruence and by the strict decoder family. -/
theorem strict_congr {v w : CircuitVals}
    (h : ∀ b, v.av (topHalfSite b) = w.av (topHalfSite b)) (a : BitVec 256) :
    HMsgCarry.strict (topPair v) a = HMsgCarry.strict (topPair w) a := by
  rw [topPair_congr h]

end ShrincsGolfCandidate.Bgs4.CarryCircuit
