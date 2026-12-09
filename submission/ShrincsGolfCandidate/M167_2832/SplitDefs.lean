import ShrincsGolfCandidate.M167_2832.PairDPBridge

/-!
# Heavy-path split: paths, light paths and the split cost (`SplitDefs.lean`)

A target is a path (start and eleven leaves, 48 bits) plus its words. Given the signatures `h`, the chance `XF` that a
target on path `l` is covered is the product of the covered fractions `frc` of rounds 0 to 10 (`preF`) and of round 11
(`lastF`). A path is light if `KAP * preF * tvL2 ≤ tvL1` at its round-11 owner load. Light paths enter the variance,
heavy ones are charged at their mean: `costF` is `KAP * XF ^ 2` on a light path and `XF` on a heavy one.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitDefs

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT tvL1_256 tvL2_256)

/-- Price of the squared coverage of a light path, relative to the coverage of a heavy one. -/
abbrev KAP : Nat := 2 ^ 24

section
attribute [local instance] Classical.propDecidable

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Covered fraction of the target words at leaf `l` in one guardless round. -/
noncomputable def frc (is0 : Bool) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    (p : I → Owner) (t : Owner) (l : Nibble) (r : I → Nibble) (wi : I → Rk) : ℚ :=
  umean Rk fun w => if covGL (hmOf is0) p t l r (word w) (fun i => word (wi i)) then (1 : ℚ) else 0

/-- Covered fraction of round 11 (leaf and word). -/
noncomputable def frcL (p : I → Owner) (t : Owner) (h : I → Fin 4 × BgsRankL) : ℚ :=
  umean (Fin 4 × BgsRankL) fun x =>
    if covL p t x.1 (fun i => (h i).1) (rkWordL x.2) (fun i => rkWordL (h i).2) then (1 : ℚ) else 0

/-- Leaves of `k` middle rounds. -/
abbrev PathK : Nat → Type
  | 0 => Unit
  | k + 1 => Nibble × PathK k

noncomputable instance instFintypePathK : ∀ k, Fintype (PathK k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd _ _ inferInstance (instFintypePathK k)

/-- Product of the covered fractions of the `k` middle rounds before round 11. -/
noncomputable def pre : (k : Nat) → (I → Owner) → Owner → PathK k → (I → SufTape k) → ℚ
  | 0, _, _, _, _ => 1
  | k + 1, p, t, l, h => frc false rkWordM p t l.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
      pre k (fun i => (p i).shift (h i).1.1) (t.shift l.1) l.2 (fun i => (h i).2)

/-- Covered fraction of round 11 at the end of the path. -/
noncomputable def last : (k : Nat) → (I → Owner) → Owner → PathK k → (I → SufTape k) → ℚ
  | 0, p, t, _, h => frcL p t h
  | k + 1, p, t, l, h => last k (fun i => (p i).shift (h i).1.1) (t.shift l.1) l.2 (fun i => (h i).2)

/-- Number of signatures with the target's round-11 owner. -/
noncomputable def load11 : (k : Nat) → (I → Owner) → Owner → PathK k → (I → SufTape k) → Nat
  | 0, p, t, _, _ => (sameOwner p t).card
  | k + 1, p, t, l, h => load11 k (fun i => (p i).shift (h i).1.1) (t.shift l.1) l.2 (fun i => (h i).2)

/-- A path with product `y` of rounds 0 to 10 and round-11 owner load `m` is light. -/
def Lite (y : ℚ) (m : Nat) : Prop := (KAP : ℚ) * y * (tvL2_256 m : ℚ) ≤ (tvL1_256 m : ℚ)

/-- Cost of the rest of a path when the rounds before it contributed the factor `y`. -/
noncomputable def cost (k : Nat) (p : I → Owner) (t : Owner) (l : PathK k) (h : I → SufTape k) (y : ℚ) : ℚ :=
  pre k p t l h * last k p t l h *
    if Lite (y * pre k p t l h) (load11 k p t l h) then (KAP : ℚ) * (y * pre k p t l h) * last k p t l h else 1

/-! ### Full paths -/

abbrev FPath : Type := Nibble × Nibble × PathK 10

/-- Path of a tape. -/
def sufPath : (k : Nat) → SufTape k → PathK k
  | 0, _ => ()
  | k + 1, x => (x.1.1, sufPath k x.2)

def fullPath (x : FullTape) : FPath := (x.1, x.2.1.1, sufPath 10 x.2.2)

noncomputable def preF (l : FPath) (h : I → FullTape) : ℚ :=
  frc true rkWord0 (fun i => Owner.initial (h i).1) (Owner.initial l.1) l.2.1 (fun i => (h i).2.1.1)
      (fun i => (h i).2.1.2) *
    pre 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1) ((Owner.initial l.1).shift l.2.1) l.2.2
      (fun i => (h i).2.2)

noncomputable def lastF (l : FPath) (h : I → FullTape) : ℚ :=
  last 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1) ((Owner.initial l.1).shift l.2.1) l.2.2
    (fun i => (h i).2.2)

noncomputable def loadF (l : FPath) (h : I → FullTape) : Nat :=
  load11 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1) ((Owner.initial l.1).shift l.2.1) l.2.2
    (fun i => (h i).2.2)

noncomputable def XF (l : FPath) (h : I → FullTape) : ℚ := preF l h * lastF l h

def LiteF (l : FPath) (h : I → FullTape) : Prop := Lite (preF l h) (loadF l h)

noncomputable def costF (l : FPath) (h : I → FullTape) : ℚ :=
  XF l h * if LiteF l h then (KAP : ℚ) * XF l h else 1

/-- Second moment without the pairs of targets on the same path. -/
noncomputable def offF (I : Type) [Fintype I] [DecidableEq I] : ℚ :=
  umean (I → FullTape) fun h => umean FPath fun l1 => umean FPath fun l2 =>
    if l1 = l2 then 0 else XF l1 h * XF l2 h

/-- Mean cost of a path. -/
noncomputable def meanCost (I : Type) [Fintype I] [DecidableEq I] : ℚ :=
  umean (I → FullTape) fun h => umean FPath fun l => costF l h

/-- The path of target `t` is light for the signatures `H`. -/
def isLight {q : Nat} (H : Fin q → BgsChoice) (t : BgsChoice) : Prop :=
  LiteF (fullPath (bgsFullEquiv t)) fun i => bgsFullEquiv (H i)

end
end ShrincsGolfCandidate.M167_2832.SplitDefs
