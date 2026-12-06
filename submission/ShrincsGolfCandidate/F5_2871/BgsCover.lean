import ShrincsGolfCandidate.F5_2871.OccComplete
import ShrincsGolfCandidate.F5_2871.OccComplete
import ShrincsGolfCandidate.F5_2871.Rates

set_option Elab.async false

/-! Historical #437 BGS exposure predicates, list monotonicity and probability instances.
The S2833 forgery price uses its own Occupancy.RPaidCoverage certificate. -/

namespace ShrincsGolfCandidate.F5_2871.BgsCover

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open OccOwner BgsCode OccNumeric OccLocal OccFirewall OccComplete Rates
open scoped ENNReal BigOperators
open Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-! ### List-history BGS coverage predicate (restricted to `d.pos = t.pos`) -/

def KnownRevList (hist : List HMsgDecoded) (pos : Position) : Nat → Owner → Prop
  | 0, ow => ∃ d ∈ hist, d.pos = pos ∧ bgsOwner d ⟨11, by decide⟩ = ow
  | k + 1, ow =>
    if k + 1 = 6 then
      ∃ d ∈ hist, d.pos = pos ∧ bgsOwner d ⟨5, by decide⟩ = ow
    else if hlt : k + 1 ≤ 11 then
      (∃ d ∈ hist, d.pos = pos ∧ bgsOwner d ⟨11 - (k + 1), by unfold BGS_ROUNDS; omega⟩ = ow) ∨
      (∀ y : Nibble, KnownRevList hist pos k (ow.shift y))
    else False

def KnownList (hist : List HMsgDecoded) (pos : Position) (r : Fin BGS_ROUNDS) (ow : Owner) : Prop :=
  KnownRevList hist pos (11 - r.val) ow

def coveredGuardedGList (hist : List HMsgDecoded) (t : HMsgDecoded) : Prop :=
  ∀ j : Coordinate shapeG,
    ∃ d ∈ hist, d.pos = t.pos ∧
      bgsOwner d ⟨5, by decide⟩ = bgsOwner t ⟨5, by decide⟩ ∧
      priorMeets (shape := shapeG)
        ⟨⟨0, by decide⟩, bgsOwner t ⟨5, by decide⟩, t.edges11 ⟨5, by decide⟩, rgWordEquiv t.rkG5⟩
        ⟨⟨0, by decide⟩, bgsOwner d ⟨5, by decide⟩, d.edges11 ⟨5, by decide⟩, rgWordEquiv d.rkG5⟩ j

def coveredGuardedLList (hist : List HMsgDecoded) (t : HMsgDecoded) : Prop :=
  ∀ j : Coordinate shapeL,
    ∃ d ∈ hist, d.pos = t.pos ∧
      bgsOwner d ⟨11, by decide⟩ = bgsOwner t ⟨11, by decide⟩ ∧
      priorMeets (shape := shapeL)
        ⟨⟨0, by decide⟩, bgsOwner t ⟨11, by decide⟩, t.edge11, rlWordEquiv t.rkL⟩
        ⟨⟨0, by decide⟩, bgsOwner d ⟨11, by decide⟩, d.edge11, rlWordEquiv d.rkL⟩ j

def coveredGLPhysList (hist : List HMsgDecoded) (t : HMsgDecoded) : Prop :=
  ∀ (r : Fin 11) (hr5 : r.val ≠ 5) (d : Fin 4),
    (∃ h ∈ hist, h.pos = t.pos ∧
      bgsOwner h ⟨r.val, by unfold BGS_ROUNDS; omega⟩ = bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩ ∧
      priorMeetsGL (t.edges11 r) (bgsWordGL t r hr5) (h.edges11 r) (bgsWordGL h r hr5) d) ∨
    (∀ x : Nibble, inSibBlock d (t.edges11 r) x →
      KnownList hist t.pos ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
        ((bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩).shift x))

def bgsCoveredList (hist : List HMsgDecoded) (t : HMsgDecoded) : Prop :=
  coveredGuardedGList hist t ∧ coveredGuardedLList hist t ∧ coveredGLPhysList hist t

/-! ### Subset monotonicity -/

theorem knownRevList_mono {a b : List HMsgDecoded} (sub : a ⊆ b) {pos : Position} :
    ∀ k ow, KnownRevList a pos k ow → KnownRevList b pos k ow
  | 0, _, ⟨d, hd, hpos, ho⟩ => ⟨d, sub hd, hpos, ho⟩
  | k + 1, ow, h => by
    unfold KnownRevList at h ⊢
    split_ifs at h ⊢
    · obtain ⟨d, hd, hpos, ho⟩ := h; exact ⟨d, sub hd, hpos, ho⟩
    · rcases h with ⟨d, hd, hpos, ho⟩ | hall
      · exact Or.inl ⟨d, sub hd, hpos, ho⟩
      · exact Or.inr fun y => knownRevList_mono sub k _ (hall y)

theorem knownList_mono {a b : List HMsgDecoded} (sub : a ⊆ b) {pos : Position}
    {r : Fin BGS_ROUNDS} {ow : Owner} (h : KnownList a pos r ow) : KnownList b pos r ow :=
  knownRevList_mono sub _ ow h

theorem bgsCoveredList_mono {a b : List HMsgDecoded} (sub : a ⊆ b) {t : HMsgDecoded}
    (h : bgsCoveredList a t) : bgsCoveredList b t := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; obtain ⟨d, hd, hrest⟩ := h.1 j; exact ⟨d, sub hd, hrest⟩
  · intro j; obtain ⟨d, hd, hrest⟩ := h.2.1 j; exact ⟨d, sub hd, hrest⟩
  · intro r hr5 d
    rcases h.2.2 r hr5 d with ⟨x, hx, hrest⟩ | hall
    · exact Or.inl ⟨x, sub hx, hrest⟩
    · exact Or.inr fun y hy => knownList_mono sub (hall y hy)

noncomputable instance : Inhabited HMsgDecoded :=
  ⟨mkDecFromPay ⟨0, by decide⟩
    (((⟨0, by decide⟩, (0, r0WordEquiv ⟨0, by decide⟩),
       (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩),
       (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩)),
      (0, rgWordEquiv ⟨0, by decide⟩)),
     ((0, rglWordEquiv ⟨0, by decide⟩),
      ((0, rglWordEquiv ⟨0, by decide⟩),
       ((0, rglWordEquiv ⟨0, by decide⟩),
        ((0, rglWordEquiv ⟨0, by decide⟩),
         ((0, rglWordEquiv ⟨0, by decide⟩), (0, rlWordEquiv ⟨0, by decide⟩)))))))⟩

noncomputable instance : SampleableType HMsgDecoded :=
  SampleableType.ofFintype HMsgDecoded

end ShrincsGolfCandidate.F5_2871.BgsCover
