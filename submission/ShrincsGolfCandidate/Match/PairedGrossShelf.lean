import ShrincsGolfCandidate.Match.PairedBand01
import ShrincsGolfCandidate.Match.PairedBand02
import ShrincsGolfCandidate.Match.PairedBand04
import ShrincsGolfCandidate.Match.PairedBand10
import ShrincsGolfCandidate.Match.PairedBand11
import ShrincsGolfCandidate.Match.PairedBand12
import ShrincsGolfCandidate.Match.PairedBand14
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Assemble the fourteen checked active tables behind one typed interface.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 350000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

noncomputable def shelf : (r : Bool) → Library r
  | false => ⟨book010,book020,book040,book100,book110,book120,book140⟩
  | true => ⟨book011,book021,book041,book101,book111,book121,book141⟩

theorem shelf_same (r : Bool) (s t : Fin 2) (x : ℕ)
    (p : Live.Pop) (ha : 0 < p 0) (hn : p 0+p 1 ≤ 6)
    {d : ℕ} {g : Price2} {u : Coins} (h : ∀ a c, g a c ≤ Fixed.val d (u a c)) :
    exactApart 0 r s t x x p p g ≤ Fixed.val d (billSame (shelf r) s t x (p 0) (p 1) u) :=
  same_le _ _ _ _ _ ha hn h

theorem shelf_two (r : Bool) (s t : Fin 2) (x y : ℕ)
    (p q : Live.Pop) {z : ℕ} (hz : p 1 = q 0 + z)
    (ha : 0 < p 0) (hc : 0 < q 0) (hn : p 0+p 1 ≤ 4)
    {d : ℕ} {g f : Price2} {u v : Coins}
    (h : ∀ a c, g a c ≤ Fixed.val d (u a c))
    (k : ∀ a c, f a c ≤ Fixed.val d (v a c)) :
    tableValue r s t x y (jointLine 1 (p 0) (q 0) (p 1)) 0 f +
    exactApart 1 r s t x y p q g ≤ Fixed.val d (billTwo (shelf r) s t x y (p 0) (q 0) z u v) :=
  two_le _ _ _ _ _ _ _ hz ha hc hn h k

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
