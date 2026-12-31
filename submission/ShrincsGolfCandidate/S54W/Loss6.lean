import ShrincsGolfCandidate.Match.CodeWSplitDef
set_option debug.skipKernelTC true
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Pair54.Loss
open ShrincsGolfCandidate.CodeW
noncomputable section
def weight (t x : ℚ) : ℚ := if x ≤ t then 1 else t/x
def gap (t x y : ℚ) := x*y - min x t * min y t
variable {U q : Nat} [NeZero U]
abbrev Draw (q : Nat) := Fin q → Choice
abbrev Cost (U q : Nat) := Draw q → Pth U → Pth U → ℚ
def off (f : Cost U q) : ℚ :=
  umean (Draw q) fun H => umean (Pth U) fun p =>
    ∑ r : Pth U, if r = p then 0 else f H p r
def X (H : Draw q) (p : Pth U) := pathCov U (Set.range H) p
def owner2 (p : Pth U) := child 1 (child 0 p.1.val (p.2 0).val) (p.2 1).val
def fork (t : ℚ) : Cost U q := fun H p r =>
  if p.2 13 = r.2 13 then 0 else gap t (X H p) (X H r)
def early (t : ℚ) : Cost U q := fun H p r =>
  if p.2 13 = r.2 13 ∧ owner2 p = owner2 r then gap t (X H p) (X H r) else 0
def late (t : ℚ) : Cost U q := fun H p r =>
  if p.2 13 = r.2 13 ∧ owner2 p ≠ owner2 r then gap t (X H p) (X H r) else 0
def clipped (t : ℚ) : Cost U q := fun H p r => min (X H p) t * min (X H r) t
end
end Pair54.Loss
