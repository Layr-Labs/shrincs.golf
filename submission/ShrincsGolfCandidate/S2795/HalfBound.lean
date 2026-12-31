import ShrincsGolfCandidate.S2795.HalfCover
import ShrincsGolfCandidate.S2795.Sheet
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Half
open OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Fire
open scoped BigOperators ENNReal
set_option exponentiation.threshold 1000
def hist (t : List GoodDigest) (p : HTPos) : Set Choice := {c | ⟨p, c⟩ ∈ t}
noncomputable def oq (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)
def pr (n M k : Nat) : ℚ := (n * 36 : Nat) / (M * k : ℚ)
section
variable {S : Finset HTPos} {D : ProbComp GoodDigest} {M : Nat}
def twoB (n M : Nat) : ℚ := (32 : Nat) * ((32 : Nat) * ((560 : Nat) * ((560 : Nat) * pr n M 512 ^ 26)))
def oneB (n M : Nat) : ℚ := (128 : Nat) * ((8 : Nat) * ((560 : Nat) * (pr n M 1024 ^ 7 * pr n M 512 ^ 13)))
def f4B (n M : Nat) : ℚ := (12 : Nat) * ((635376 : Nat) * ((4 : Nat) * ((4960 : Nat) * ((175616 : Nat) * pr n M 512 ^ 32))))
end
def indB (N N2 n M : Nat) : ℚ := N * f4B n M + (N * twoB n M + N2 * oneB n M)
section
variable {S : Finset HTPos} {D : ProbComp GoodDigest} {M N N2 : Nat} {A A2 : Finset HTPos}
end
def sf (a b : Nat) : Finset (Fin (a + b)) := Finset.univ.filter fun i => a ≤ i.val
def P64 : Finset HTPos := ((sf 0 512) ×ˢ (sf 896 64) ×ˢ (sf 0 512) ×ˢ (sf 334 89)).map
  (⟨fun x => ⟨⟨x.1.val, x.1.2⟩, ⟨x.2.1.val, x.2.1.2⟩, ⟨x.2.2.1.val, x.2.2.1.2⟩, ⟨x.2.2.2.val, x.2.2.2.2⟩⟩, fun x y h => by
    simp only [HTPos.mk.injEq] at h
    exact Prod.ext (Fin.ext (congrArg Fin.val h.1)) (Prod.ext (Fin.ext (congrArg Fin.val h.2.1)) (Prod.ext (Fin.ext (congrArg Fin.val h.2.2.1)) (Fin.ext (congrArg Fin.val h.2.2.2))))⟩ : Fin (0 + 512) × Fin (896 + 64) × Fin (0 + 512) × Fin (334 + 89) ↪ HTPos)
end ShrincsGolfCandidate.S2795.Half
