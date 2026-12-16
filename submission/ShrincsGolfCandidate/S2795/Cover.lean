-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.Shape
import ShrincsGolfCandidate.S2795.Umean
import Mathlib.Data.Set.Basic

/-!
# When do signatures cover a digest? (`Cover.lean`)

`S` is the set of few-time choices that were signed at one position. `covered` is the true condition (what the reduction gives),
`coveredD` the direct one (what the mean, path and pair tables count); the firewall bounds the difference.
-/

namespace ShrincsGolfCandidate.S2795

/-- `a` and `b` have the same ancestor at depth `j` of a tree of depth `L`. -/
def agr (L j a b : Nat) : Prop := a / 2 ^ (L - j) = b / 2 ^ (L - j)
instance (L j a b : Nat) : Decidable (agr L j a b) := inferInstanceAs (Decidable (_ = _))

/-- Signature `h`, in the same owner as target `t`, discloses what `t` needs at level `d` of round `r`: the sibling node itself
(its leaf lies below that node), or a chain value at or before the one `t` needs. At `r = 14`, `d = 2` this is the guard. -/
def meets (r d : Nat) (t h : Choice) : Prop :=
  agr (roundL r) d (t.leaf r) (h.leaf r) ∧ (¬ agr (roundL r) (d + 1) (t.leaf r) (h.leaf r) ∨ t.digit r d ≤ h.digit r d)

/-- Some signature used owner `o` in round `r`. -/
def opened (U : Nat) (S : Set Choice) (r o : Nat) : Prop := ∃ h ∈ S, owner U h r = o

/-- The whole owner is known `k` rounds before the last: opened, or all its children are known. -/
def knownRev (U : Nat) (S : Set Choice) : Nat → Nat → Prop
  | 0, o => opened U S 14 o
  | k + 1, o => opened U S (13 - k) o ∨ ∀ x < 2 ^ roundL (13 - k), knownRev U S k (child (13 - k) o x)

def known (U : Nat) (S : Set Choice) (r o : Nat) : Prop := knownRev U S (14 - r) o

/-- Rounds 0 to 13: at every level a signature of the same owner helps, or all children `K` below the sibling node are known. -/
def coveredAt (U : Nat) (S : Set Choice) (K : Nat → Nat → Prop) (t : Choice) (r : Nat) : Prop :=
  ∀ d < roundL r, (∃ h ∈ S, owner U h r = owner U t r ∧ meets r d t h) ∨
    ∀ x < 2 ^ roundL r, agr (roundL r) d (t.leaf r) x → ¬ agr (roundL r) (d + 1) (t.leaf r) x → K (r + 1) (child r (owner U t r) x)

/-- A target with guard digit 0 needs only the leaf node, and a signature at the sibling leaf with a full level-1 digit sends it. -/
def leafSent (t h : Choice) : Prop := t.digit 14 2 = 0 ∧ agr 2 1 (t.leaf 14) (h.leaf 14) ∧ h.digit 14 1 = cap 14 1

/-- Last round: two edges and the guard. -/
def coveredLast (U : Nat) (S : Set Choice) (t : Choice) : Prop :=
  ∀ d < 3, ∃ h ∈ S, owner U h 14 = owner U t 14 ∧ (meets 14 d t h ∨ d = 2 ∧ leafSent t h)

/-- **True coverage.** -/
def covered (U : Nat) (S : Set Choice) (t : Choice) : Prop :=
  (∀ r < 14, coveredAt U S (known U S) t r) ∧ coveredLast U S t

/-- **Direct coverage**: children count only if a signature opened them, and the target's own owner or its child is opened. -/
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

/-- Half `b` (8 of the 16 children) of round-0 owner `o` is known from signatures of other round-0 owners. -/
def halfKnown (U : Nat) (S : Set Choice) (o b : Nat) : Prop :=
  ∀ x < 8, known U {h ∈ S | owner U h 0 ≠ o} 1 (child 0 o (8 * b + x))

/-- Some half, or both halves, of a round-0 owner are known without a signature of that owner. Both only grow with `S`. -/
def someHalf (U : Nat) (S : Set Choice) : Prop := ∃ o < U, ∃ b < 2, halfKnown U S o b
def someRoot (U : Nat) (S : Set Choice) : Prop := ∃ o < U, ∀ b < 2, halfKnown U S o b

/-! ### Owner paths and table targets

A path fixes the round-0 owner and the leaves of rounds 0 to 13; `pathCov` averages over the words and the last leaf. -/

abbrev Pth (U : Nat) : Type := Fin U × ((r : Fin 14) → Fin (2 ^ roundL r))

/-- The choice with path `p`, last leaf `l` and words `w`. -/
def ofPath {U : Nat} [NeZero U] (p : Pth U) (l : Fin 4) (w : (r : Fin 15) → Fin (roundN r)) : Choice where
  u := Fin.ofNat 64 p.1.val
  lf r := if h : r.val < 14 then p.2 ⟨r.val, h⟩ else Fin.ofNat _ l.val
  wd := w

section
attribute [local instance 10] Classical.propDecidable

/-- Share of the targets on path `p` that `S` covers directly. -/
noncomputable def pathCov (U : Nat) [NeZero U] (S : Set Choice) (p : Pth U) : ℚ :=
  umean (Fin 4 × ((r : Fin 15) → Fin (roundN r))) fun x => if coveredD U S (ofPath p x.1 x.2) then 1 else 0

/-- Mean over `q` signatures at one position. -/
noncomputable def avgSig (q : Nat) (f : Set Choice → ℚ) : ℚ := umean (Fin q → Choice) fun H => f (Set.range H)

/-- Direct and true coverage of a random target. -/
noncomputable def covDir (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if coveredD U S t then 1 else 0
noncomputable def covTrue (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if covered U S t then 1 else 0

/-- **Mean table**: `avg covDir ≤ m`. -/
def MeanLe (U q : Nat) (m : ℚ) : Prop := avgSig q (covDir U) ≤ m

/-- **Pair table**: off-diagonal pairs of paths, mean over the first path and sum over the second. -/
def PairLe (U q : Nat) [NeZero U] (b : ℚ) : Prop :=
  avgSig q (fun S => umean (Pth U) fun p => ∑ p' : Pth U, if p' = p then 0 else pathCov U S p * pathCov U S p') ≤ b

/-- **Path table**: for some rule that calls a path heavy, first moment `a` of the heavy and second moment `b` of the light paths. -/
def PathLe (U q : Nat) [NeZero U] (a b : ℚ) : Prop :=
  ∃ heavy : (Fin q → Choice) → Pth U → Prop,
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => if heavy H p then pathCov U (Set.range H) p else 0) ≤ a ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => if heavy H p then 0 else pathCov U (Set.range H) p ^ 2) ≤ b
end

end ShrincsGolfCandidate.S2795
