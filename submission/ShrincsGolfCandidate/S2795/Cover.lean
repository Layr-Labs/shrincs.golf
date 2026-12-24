-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.Shape
import ShrincsGolfCandidate.S2795.Umean
import Mathlib.Data.Set.Basic
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795
def agr (L j a b : Nat) : Prop := a / 2 ^ (L - j) = b / 2 ^ (L - j)
instance (L j a b : Nat) : Decidable (agr L j a b) := inferInstanceAs (Decidable (_ = _))
def meets (r d : Nat) (t h : Choice) : Prop :=
  agr (roundL r) d (t.leaf r) (h.leaf r) ∧ (¬ agr (roundL r) (d + 1) (t.leaf r) (h.leaf r) ∨ t.digit r d ≤ h.digit r d)
def opened (U : Nat) (S : Set Choice) (r o : Nat) : Prop := ∃ h ∈ S, owner U h r = o
def knownRev (U : Nat) (S : Set Choice) : Nat → Nat → Prop
  | 0, o => opened U S 14 o
  | k + 1, o => opened U S (13 - k) o ∨ ∀ x < 2 ^ roundL (13 - k), knownRev U S k (child (13 - k) o x)
def known (U : Nat) (S : Set Choice) (r o : Nat) : Prop := knownRev U S (14 - r) o
def coveredAt (U : Nat) (S : Set Choice) (K : Nat → Nat → Prop) (t : Choice) (r : Nat) : Prop :=
  ∀ d < roundL r, (∃ h ∈ S, owner U h r = owner U t r ∧ meets r d t h) ∨
    ∀ x < 2 ^ roundL r, agr (roundL r) d (t.leaf r) x → ¬ agr (roundL r) (d + 1) (t.leaf r) x → K (r + 1) (child r (owner U t r) x)
def leafSent (t h : Choice) : Prop := t.digit 14 2 = 0 ∧ agr 2 1 (t.leaf 14) (h.leaf 14) ∧ h.digit 14 1 = cap 14 1
def coveredLast (U : Nat) (S : Set Choice) (t : Choice) : Prop :=
  ∀ d < 3, ∃ h ∈ S, owner U h 14 = owner U t 14 ∧ (meets 14 d t h ∨ d = 2 ∧ leafSent t h)
def covered (U : Nat) (S : Set Choice) (t : Choice) : Prop :=
  (∀ r < 14, coveredAt U S (known U S) t r) ∧ coveredLast U S t
def coveredD (U : Nat) (S : Set Choice) (t : Choice) : Prop :=
  (∀ r < 14, coveredAt U S (opened U S) t r ∧ (opened U S r (owner U t r) ∨ opened U S (r + 1) (owner U t (r + 1)))) ∧
    coveredLast U S t
theorem knownRev_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) : ∀ k o, knownRev U S k o → knownRev U T k o
  | 0, _, ⟨c, hc, e⟩ => ⟨c, h hc, e⟩
  | _ + 1, _, .inl ⟨c, hc, e⟩ => .inl ⟨c, h hc, e⟩
  | k + 1, _, .inr a => .inr fun x hx => knownRev_mono h k _ (a x hx)
theorem covered_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) {t : Choice} (c : covered U S t) : covered U T t := by
  refine ⟨fun r hr d hd => ?_, fun d hd => ?_⟩
  · rcases c.1 r hr d hd with ⟨i, hi, e⟩ | a
    · exact .inl ⟨i, h hi, e⟩
    · exact .inr fun x hx h1 h2 => knownRev_mono h _ _ (a x hx h1 h2)
  · obtain ⟨i, hi, e⟩ := c.2 d hd
    exact ⟨i, h hi, e⟩
theorem opened_known {U : Nat} {S : Set Choice} {r o : Nat} (hr : r ≤ 14) (h : opened U S r o) : known U S r o := by
  unfold known
  rcases Nat.eq_or_lt_of_le hr with rfl | hr
  · exact h
  · rw [show 14 - r = (13 - r) + 1 by omega]
    exact .inl (by rwa [show 13 - (13 - r) = r by omega])
theorem covered_of_direct {U : Nat} {S : Set Choice} {t : Choice} (c : coveredD U S t) : covered U S t :=
  ⟨fun r hr d hd => (((c.1 r hr).1 d hd)).imp id fun a x hx h1 h2 => opened_known (by omega) (a x hx h1 h2), c.2⟩
theorem not_covered_empty {U : Nat} {t : Choice} : ¬ covered U ∅ t := fun c => by
  obtain ⟨_, h, _⟩ := c.2 0 (by decide); exact h
def halfKnown (U : Nat) (S : Set Choice) (o b : Nat) : Prop :=
  ∀ x < 8, known U {h ∈ S | owner U h 0 ≠ o} 1 (child 0 o (8 * b + x))
def someHalf (U : Nat) (S : Set Choice) : Prop := ∃ o < U, ∃ b < 2, halfKnown U S o b
def someRoot (U : Nat) (S : Set Choice) : Prop := ∃ o < U, ∀ b < 2, halfKnown U S o b
abbrev Pth (U : Nat) : Type := Fin U × ((r : Fin 14) → Fin (2 ^ roundL r))
def ofPath {U : Nat} [NeZero U] (p : Pth U) (l : Fin 4) (w : (r : Fin 15) → Fin (roundN r)) : Choice where
  u := Fin.ofNat 64 p.1.val
  lf r := if h : r.val < 14 then p.2 ⟨r.val, h⟩ else Fin.ofNat _ l.val
  wd := w
section
attribute [local instance 10] Classical.propDecidable
noncomputable def pathCov (U : Nat) [NeZero U] (S : Set Choice) (p : Pth U) : ℚ :=
  umean (Fin 4 × ((r : Fin 15) → Fin (roundN r))) fun x => if coveredD U S (ofPath p x.1 x.2) then 1 else 0
noncomputable def avgSig (q : Nat) (f : Set Choice → ℚ) : ℚ := umean (Fin q → Choice) fun H => f (Set.range H)
noncomputable def covDir (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if coveredD U S t then 1 else 0
noncomputable def covTrue (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if covered U S t then 1 else 0
def MeanLe (U q : Nat) (m : ℚ) : Prop := avgSig q (covDir U) ≤ m
def PairLe (U q : Nat) [NeZero U] (b : ℚ) : Prop :=
  avgSig q (fun S => umean (Pth U) fun p => ∑ p' : Pth U, if p' = p then 0 else pathCov U S p * pathCov U S p') ≤ b
def PathLe (U q : Nat) [NeZero U] (a b : ℚ) : Prop :=
  ∃ heavy : (Fin q → Choice) → Pth U → Prop,
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => if heavy H p then pathCov U (Set.range H) p else 0) ≤ a ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => if heavy H p then 0 else pathCov U (Set.range H) p ^ 2) ≤ b
end
end ShrincsGolfCandidate.S2795
