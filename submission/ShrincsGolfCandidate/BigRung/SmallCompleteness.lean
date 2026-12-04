import ShrincsGolfCandidate.BigRung.SmallCuts
import ShrincsGolfCandidate.BigRung.Skeleton.Integration

namespace ShrincsGolfCandidate.BigRung.SmallCompleteness
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Skeleton Grind

def Succeeds (H : Hash) (sk : SecretKey) (s : SearchId) :=
  ∃ c, c < SmallCuts.cutoff s ∧ Accepts s (H (searchInput H sk s c))

theorem cutoff_le (s : SearchId) : SmallCuts.cutoff s ≤ Skeleton.cutoff s := by
  cases s with
  | inl m => change 17801216 ≤ 2^25; decide
  | inr key =>
    obtain ⟨i,k⟩ := key
    have b : ∀ (j : Fin 4), SmallCuts.capacity j.succ ≤ 2^23 := by decide +kernel
    exact b i

theorem original {H : Hash} {sk : SecretKey} {s : SearchId} (h : Succeeds H sk s) :
    SearchSucceeds H sk s := by
  obtain ⟨c,hc,ha⟩ := h
  exact ⟨c,hc.trans_le (cutoff_le s),ha⟩

theorem counter_lt {H : Hash} {sk : SecretKey} {s : SearchId} {c : Nat}
    (h : Succeeds H sk s) (hc : acceptedCounter H sk s = some c) : c < SmallCuts.cutoff s := by
  classical
  have old := original h
  rw [acceptedCounter,dif_pos old,Option.some.injEq] at hc
  obtain ⟨v,hv,ha⟩ := h
  have ok : TryAccepted H sk s v := ⟨hv.trans_le (cutoff_le s),ha⟩
  exact hc ▸ (Nat.find_min' old ok).trans_lt hv

variable {D : Finset Query}

noncomputable def limitedInputs (facts : SearchFacts) (hD : oneBlockQueries ⊆ D) (sk : SecretKey)
    (s : SearchId) : AdaptiveInputs (R := BitVec 256) (searchDomain D s) (SmallCuts.cutoff s) where
  inputs g i := ⟨searchInput (tableHash D g) sk s i.val, hD (searchInput_mem _ sk s i.val)⟩
  injective g i j hij := by
    apply Fin.ext
    exact facts.counter_injective _ sk s i.val j.val (i.isLt.trans_le (cutoff_le s)) (j.isLt.trans_le (cutoff_le s)) (congrArg Subtype.val hij)
  mem g i := mem_searchDomain.mpr (searchInput_inDomain _ sk s i.val)
  outside g g' h := by
    funext i
    apply Subtype.ext
    exact congrFun (searchInput_outside facts sk s h) i.val

/-- "The search succeeds under the table's hash function" is "the kill test's search does not fail". -/
theorem succeeds_iff (facts : SearchFacts) (hD : oneBlockQueries ⊆ D) (sk : SecretKey)
    (s : SearchId) (g : Table D) :
    Succeeds (tableHash D g) sk s ↔
      ¬ SearchFails ((limitedInputs facts hD sk s).inputs g) (Accepts s) g := by
  have hval (ctr : ℕ) : tableHash D g (searchInput (tableHash D g) sk s ctr) =
      g ⟨searchInput (tableHash D g) sk s ctr, hD (searchInput_mem _ sk s ctr)⟩ := by
    unfold tableHash
    rw [dif_pos (hD (searchInput_mem _ sk s ctr))]
  unfold Succeeds SearchFails
  constructor
  · rintro ⟨ctr, hlt, hacc⟩ hall
    refine hall ⟨ctr, hlt⟩ ?_
    change Accepts s (g ⟨_, _⟩)
    rw [← hval]
    exact hacc
  · intro hnot
    by_contra hno
    apply hnot
    intro i hacc
    apply hno
    refine ⟨i.val, i.isLt, ?_⟩
    rw [hval]
    exact hacc

/-- **Completeness, table form, from KT-1.** -/
theorem failure (sk : SecretKey) (D : Finset Query) (hD : oneBlockQueries ⊆ D) :
    Pr[fun g => ∃ s, ¬ Succeeds (tableHash D g) sk s | sampleTable D] ≤ FAILURE := by
  classical
  let facts := Prob.searchFacts_of layerMessageLocal rateFacts
  have hmono : Pr[fun g => ∃ s, ¬ Succeeds (tableHash D g) sk s | sampleTable D] ≤
      Pr[fun g : Table D => ∃ s, SearchFails ((limitedInputs facts hD sk s).inputs g) (Accepts s) g |
        ($ᵗ (Table D) : ProbComp (Table D))] := by
    apply probEvent_mono
    rintro g - ⟨s, hs⟩
    exact ⟨s, by_contra fun hn => hs ((succeeds_iff facts hD sk s g).mpr hn)⟩
  refine hmono.trans ?_
  refine (Grind.probEvent_table_exists_le
    (fun s (g : Table D) => SearchFails ((limitedInputs facts hD sk s).inputs g) (Accepts s) g)).trans ?_
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) SmallCuts.completeness_numeric
  rw [Grind.probEvent_table_adaptiveSearchFails (limitedInputs facts hD sk s) (Accepts s)]
  exact pow_le_pow_left' (by convert facts.rate s) _

end ShrincsGolfCandidate.BigRung.SmallCompleteness
