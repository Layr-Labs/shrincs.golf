/-
COVER stream, item K1: the extraction's abstract coverage (`Sec.Extract.Scheme.Covered`: forward derivability of
every selected child's codeword from the codewords that RETURNED signatures revealed for that child in that
instance) is the skeleton's `Covered` on digests (`Sec.Cover.Covered`, verbatim `Skeleton.Covered`).

The abstract scheme is taken with digests `BitVec 256`, the frozen child, `kt = FOREST_TREES`, `a = FOREST_HEIGHT`,
and one hypothesis on its parser: `FrozenSelect S` (its `select` is SPEC-A's: `none` off the admissible set,
otherwise index, child indices, `Spec.unrankCodeword` of the ranks). The history is the list of the accepted
digests of the returned pairs.

* `covered_bridge`: `(∃ sel, S.select d = some sel ∧ S.Covered returned sel) ↔ Covered hist d`;
* `freshCovered_bridge`: the event (B4b) of an MDIG call is "fresh input and `Covered hist (S.mdig ctr R m)`",
  i.e. exactly the event whose probability `price hist` is (`2^-128 price hist` for a uniform digest).
-/
import ShrincsGolfCandidate.BigRung.Sec.Cover.Price
import ShrincsGolfCandidate.BigRung.Sec.Extract.Scheme

namespace ShrincsGolfCandidate.BigRung.Sec.Cover

open ShrincsGolfCandidate.BigRung.Spec hiding unrankCodeword Selection
open ShrincsGolfCandidate.BigRung.Sec.Extract (Shape Scheme)

variable {Sh : Shape}

/-- The selection of an admissible digest in the extraction's record form. -/
def selOfDigest (hkt : Sh.kt = FOREST_TREES) (d : BitVec 256) (h : Admissible d) :
    Extract.Selection Sh child :=
  ⟨(digestIndex d).toNat, fun t => digestChild d (Fin.cast hkt t),
    fun t => Spec.unrankCodeword ⟨digestRank d (Fin.cast hkt t), h.2 _⟩⟩

variable {V N Msg Rand DCtr LCtr Ans : Type}

/-- The abstract scheme parses digests as SPEC 6 does (SPEC-A's fields and `UNRANK_CODEWORD`). -/
def FrozenSelect (hkt : Sh.kt = FOREST_TREES)
    (S : Scheme Sh child V N (BitVec 256) Msg Rand DCtr LCtr Ans) : Prop :=
  ∀ d, S.select d = if h : Admissible d then some (selOfDigest hkt d h) else none

theorem gc_inj {t t' : Fin Sh.kt} {c c' : ℕ} (hc : c < 2 ^ Sh.a) (hc' : c' < 2 ^ Sh.a)
    (h : Sh.gc t c = Sh.gc t' c') : t = t' ∧ c = c' := by
  have ht : t = t' := Fin.ext (by rw [← Sh.gc_div t hc, ← Sh.gc_div t' hc', h])
  subst ht
  exact ⟨rfl, by unfold Shape.gc at h; omega⟩

section

variable {hkt : Sh.kt = FOREST_TREES} {S : Scheme Sh child V N (BitVec 256) Msg Rand DCtr LCtr Ans}

theorem select_some_iff (hS : FrozenSelect hkt S) (d : BitVec 256) (sel : Extract.Selection Sh child) :
    S.select d = some sel ↔ ∃ h : Admissible d, selOfDigest hkt d h = sel := by
  rw [hS d]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem digestChild_lt_a (ha : Sh.a = FOREST_HEIGHT) (d : BitVec 256) (t : Fin FOREST_TREES) :
    digestChild d t < 2 ^ Sh.a := by
  rw [ha]; exact digestChild_lt d t

/-- The codewords returned signatures signed with the child that `d` selects in tree `t` are the history's. -/
theorem fsigned_eq (ha : Sh.a = FOREST_HEIGHT) (hS : FrozenSelect hkt S)
    (returned : Set (Msg × Extract.Sig Sh child V N Rand DCtr LCtr)) (hist : List (BitVec 256))
    (hhist : ∀ e, e ∈ hist ↔ ∃ p ∈ returned, S.mdig p.2.dctr p.2.R p.1 = e)
    (hadm : ∀ e ∈ hist, Admissible e) (d : BitVec 256) (t : Fin Sh.kt) :
    S.fsigned returned (digestIndex d).toNat (Sh.gc t (digestChild d (Fin.cast hkt t)))
      = signedSet hist d (Fin.cast hkt t) := by
  ext u
  simp only [Scheme.fsigned, Scheme.selOf, signedSet, sameChild, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, sel, hsel, hidx, t2, hgc, hw⟩
    obtain ⟨he, rfl⟩ := (select_some_iff hS _ _).mp hsel
    obtain ⟨rfl, hc⟩ := gc_inj (digestChild_lt_a ha _ _) (digestChild_lt_a ha _ _) hgc
    refine ⟨_, ⟨(hhist _).mpr ⟨p, hp, rfl⟩, BitVec.eq_of_toNat_eq hidx, hc⟩, ?_⟩
    rw [digestCodeword_adm he, ← hw]
    rfl
  · rintro ⟨e, ⟨hmem, hidx, hc⟩, hw⟩
    obtain ⟨p, hp, rfl⟩ := (hhist _).mp hmem
    have he := hadm _ hmem
    refine ⟨p, hp, selOfDigest hkt _ he, (select_some_iff hS _ _).mpr ⟨he, rfl⟩, by
      simp only [selOfDigest]; rw [hidx], t, by simp only [selOfDigest]; rw [hc], ?_⟩
    rw [digestCodeword_adm he] at hw
    exact Option.some_inj.mp hw

theorem derivableFrom_iff {A : Set (Cover.Codeword child)} {c : Cover.Codeword child} :
    Extract.ChildClosure.DerivableFrom A c ↔ Mix.DerivableFrom A c := by
  refine forall_congr' fun g => ?_
  cases c.1 g with
  | inl a => exact Iff.rfl
  | inr b => exact Iff.rfl

/-- **K1.** On the accepted digests of the returned pairs (all admissible), the extraction's coverage of the
selection of `d` is the skeleton's `Covered hist d`. -/
theorem covered_bridge (ha : Sh.a = FOREST_HEIGHT) (hS : FrozenSelect hkt S)
    (returned : Set (Msg × Extract.Sig Sh child V N Rand DCtr LCtr)) (hist : List (BitVec 256))
    (hhist : ∀ e, e ∈ hist ↔ ∃ p ∈ returned, S.mdig p.2.dctr p.2.R p.1 = e)
    (hadm : ∀ e ∈ hist, Admissible e) (d : BitVec 256) :
    (∃ sel, S.select d = some sel ∧ S.Covered returned sel) ↔ Covered hist d := by
  rw [covered_iff hadm]
  constructor
  · rintro ⟨sel, hsel, hcov⟩
    obtain ⟨hd, rfl⟩ := (select_some_iff hS _ _).mp hsel
    refine ⟨hd, fun t => ?_⟩
    have h := hcov (Fin.cast hkt.symm t)
    rw [show Sh.gc (Fin.cast hkt.symm t) ((selOfDigest hkt d hd).child (Fin.cast hkt.symm t))
        = Sh.gc (Fin.cast hkt.symm t) (digestChild d (Fin.cast hkt (Fin.cast hkt.symm t))) from rfl,
      show (selOfDigest hkt d hd).idx = (digestIndex d).toNat from rfl,
      fsigned_eq ha hS returned hist hhist hadm, derivableFrom_iff] at h
    exact h
  · rintro ⟨hd, h⟩
    refine ⟨selOfDigest hkt d hd, (select_some_iff hS _ _).mpr ⟨hd, rfl⟩, fun t => ?_⟩
    show Extract.ChildClosure.DerivableFrom
      (S.fsigned returned (digestIndex d).toNat (Sh.gc t (digestChild d (Fin.cast hkt t)))) _
    rw [fsigned_eq ha hS returned hist hhist hadm, derivableFrom_iff]
    exact h (Fin.cast hkt t)

/-- The accepted digests of honest returned signatures are admissible. -/
theorem admissible_of_honest (hS : FrozenSelect hkt S)
    {returned : Set (Msg × Extract.Sig Sh child V N Rand DCtr LCtr)} {hist : List (BitVec 256)}
    (hhist : ∀ e, e ∈ hist ↔ ∃ p ∈ returned, S.mdig p.2.dctr p.2.R p.1 = e)
    (hhon : ∀ p ∈ returned, S.IsHonest p.1 p.2) : ∀ e ∈ hist, Admissible e := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := (hhist e).mp he
  obtain ⟨sel, hsel, -⟩ := hhon p hp
  exact ((select_some_iff hS _ _).mp hsel).1

/-- **K1, event form.** The extraction's (B4b) event of an MDIG call is: fresh input, and the answer is covered
by the history in the skeleton's sense. -/
theorem freshCovered_bridge (ha : Sh.a = FOREST_HEIGHT) (hS : FrozenSelect hkt S)
    (returned : Set (Msg × Extract.Sig Sh child V N Rand DCtr LCtr)) (hist : List (BitVec 256))
    (hhist : ∀ e, e ∈ hist ↔ ∃ p ∈ returned, S.mdig p.2.dctr p.2.R p.1 = e)
    (hhon : ∀ p ∈ returned, S.IsHonest p.1 p.2) (ctr : DCtr) (R : Rand) (m : Msg) :
    S.FreshCovered returned (.mdig ctr R m) ↔
      (∀ p ∈ returned, (p.2.dctr, p.2.R, p.1) ≠ (ctr, R, m)) ∧ Covered hist (S.mdig ctr R m) := by
  simp only [Scheme.FreshCovered]
  rw [covered_bridge ha hS returned hist hhist (admissible_of_honest hS hhist hhon)]

end

end ShrincsGolfCandidate.BigRung.Sec.Cover

#print axioms ShrincsGolfCandidate.BigRung.Sec.Cover.covered_bridge
#print axioms ShrincsGolfCandidate.BigRung.Sec.Cover.freshCovered_bridge
