import ShrincsGolfCandidate.Match.RedBillLaw1
import ShrincsGolfCandidate.S2795.RedBillMass
import ShrincsGolfCandidate.M167_2832.RepeatCore

/-!
# Doubled leaves: the repeat potential, definitions (`RedRepDef.lean`)

Port of the definitions of `S2795/RedBillRep.lean` onto the plant of the Match reduction. A doubled leaf (`MidN`) is hashed twice: a
first call at the site (`frame`) answers the fold answer `mid`, a second call (`leafFrame`) on that answer gives the leaf. A hit of the
leaf is not an event of one call; it is paid through a potential (`M167_2832/RepeatCore.lean`, one per doubled leaf, `n = 1`).
With every layer single, `MidN` is empty and the potential is `0`.
-/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr)
open ShrincsGolfCandidate.M167_2832
open scoped ENNReal

/-- First call at a doubled leaf: the leaf and the answer. -/
noncomputable def repFirstStep (ch : Check) : Option (MidN × BitVec 256) :=
  match frame ch.2.2.1 with
  | some (s, _) => (MidN.ofSite s).map fun m => (m, ch.2.2.2)
  | none => none

/-- Second call at a doubled leaf: the leaf, the input and the answer. -/
noncomputable def repMidStep (ch : Check) : Option (MidN × BitVec 256 × BitVec 256) :=
  (leafFrame ch.2.2.1).map fun p => (p.1, p.2, ch.2.2.2)

noncomputable def repFirstOf (checks : List Check) : List (MidN × BitVec 256) := checks.filterMap repFirstStep
noncomputable def repMidOf (checks : List Check) : List (MidN × BitVec 256 × BitVec 256) := checks.filterMap repMidStep

open Classical in
/-- Cached second call of `m` on `x`; the oldest record counts. -/
noncomputable def repLookup : List (MidN × BitVec 256 × BitVec 256) → MidN → BitVec 256 → Option (BitVec 256)
  | [], _, _ => none
  | e :: rm, m, x => (repLookup rm m x).or (if e.1 = m ∧ e.2.1 = x then some e.2.2 else none)

open Classical in
/-- The second calls of `m` in the form of `RepeatCore` (one middle call); the honest call is always present. -/
noncomputable def midOf (w : Plant) (rm : List (MidN × BitVec 256 × BitVec 256)) (m : MidN) : RepeatCore.Mid (BitVec 256) := fun r x =>
  if r = 0 then (if x = w.mid m then some (w.av m.site) else repLookup rm m x) else none

/-- Point mass of a doubled leaf over two: the charge of one call. -/
noncomputable def nRep : ℝ≥0∞ := fr 1 MERKLE_RADIX + fr 1 (2 ^ 184)

/-- Payment of one call at a doubled leaf. -/
noncomputable def mRep : ℝ≥0∞ := nRep + fr 1 (2 ^ 184)

open Classical in
/-- `RepeatCore` parameters of `m`: one middle call, target all answers with the leaf value of `m`, honest input `mid`. -/
noncomputable def repParams (w : Plant) (m : MidN) : RepeatCore.Params (BitVec 256) :=
  RepeatCore.params256 1 (Finset.univ.filter fun z => siteRed m.site z = siteRed m.site (w.av m.site)) (fun _ => w.mid m) nRep

open Classical in
/-- Answers of the first calls at `m`. -/
noncomputable def firstSet (m : MidN) (checks : List Check) : Finset (BitVec 256) :=
  ((repFirstOf checks).filterMap fun p => if p.1 = m then some p.2 else none).toFinset

/-- Potential of the doubled leaves. -/
noncomputable def repPot (w : Plant) (checks : List Check) : ℝ≥0∞ :=
  ∑' m : MidN, (repParams w m).Phi (firstSet m checks) (midOf w (repMidOf checks) m)

/-- A first call at a doubled leaf, then the honest fold answer or a recorded second call that hits the leaf. -/
def RepHit (w : Plant) (checks : List Check) : Prop :=
  ∃ m, ∃ ch ∈ checks, repFirstStep ch = some (m, ch.2.2.2) ∧
    (ch.2.2.2 = w.mid m ∨ ∃ ch' ∈ checks, leafFrame ch'.2.2.1 = some (m, ch.2.2.2) ∧ siteRed m.site ch'.2.2.2 = labelNode w.vals (.inr m.site))

theorem RepHit.mono {w : Plant} {l l' : List Check} (hc : ∀ ch ∈ l, ch ∈ l') (h : RepHit w l) : RepHit w l' := by
  obtain ⟨m, ch, hch, h1, h2⟩ := h
  exact ⟨m, ch, hc ch hch, h1, h2.imp_right fun ⟨ch', h', e⟩ => ⟨ch', hc ch' h', e⟩⟩

/-- What a first call at `s` pays to the potential. -/
noncomputable def siteRep : Site → ℝ≥0∞
  | .htLeaf l .. => if DBL l.val then mRep else 0
  | _ => 0

/-- What a call pays to the potential. -/
noncomputable def repCost (q : Query) : ℝ≥0∞ :=
  match frame q with
  | some (s, _) => siteRep s
  | none => match leafFrame q with
    | some _ => mRep
    | none => 0

end ShrincsGolfCandidate.S2769.Red
