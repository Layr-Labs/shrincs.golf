import ShrincsGolfCandidate.S2795.HalfHit
import ShrincsGolfCandidate.S2795.FireF4
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Half
open ShrincsGolfCandidate.S2795.Fire
open Finset
open scoped Classical
def HS (U : Nat) (S : Set Choice) (T : Finset (Nat × Nat)) : Prop := ∀ s ∈ T, ∃ c ∈ S, ev U s c
def Ex (U : Nat) (T : Finset (Nat × Nat)) : Prop := (∀ s ∈ T, okS U s) ∧ ∀ s ∈ T, ∀ s' ∈ T, ∀ c, ev U s c → ev U s' c → s = s'
def tw (a n : Nat) (X : Finset Nat) : Finset (Nat × Nat) := (range n \ X).image fun y => (0, (a + y + 512) % 1024)
def bl (m : Nat) (Q : Finset Nat) : Finset (Nat × Nat) := Q.image fun z => (2, 16 * m + z)
def one (h x : Nat) (Q : Finset Nat) : Finset (Nat × Nat) := tw (8 * h) 8 {x} ∪ bl ((8 * h + x) % 32) Q
def Two (U : Nat) (S : Set Choice) : Prop := ∃ m ∈ range 32, ∃ m' ∈ range 32, m ≠ m' ∧ ∃ Q ∈ powersetCard 13 (range 16), ∃ Q' ∈ powersetCard 13 (range 16),
  HS U S (bl m Q ∪ bl m' Q')
def One (U : Nat) (S : Set Choice) : Prop := ∃ h ∈ range 128, ∃ x ∈ range 8, ∃ Q ∈ powersetCard 13 (range 16), HS U S (one h x Q)
noncomputable def nd (r : Nat) (A G : Finset Nat) (f : (g : Nat) → g ∈ G → Finset Nat) : Finset (Nat × Nat) :=
  need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅)
end ShrincsGolfCandidate.S2795.Half
