import ShrincsGolfCandidate.M167_2832.OccLocal
import ShrincsGolfCandidate.M167_2832.BgsCode

/-!
# Weighted Codeword Law: `enumCW0` / `enumCWM` Index Form of the Row Weights (`BgsWOrder.lean`)

Leaf module (weighted codeword law; row-free). The interface form the weighted local-table certificate uses (`hW`):
the weight of a codeword is the canonical list entry (`OccLocalWCut0.wt0` / `OccLocalWCutM.wtM`) at the
codeword's position in `OccLocal.enumCW0` / `enumCWM`. Derived from `BgsCode`'s order lemma
(`unrankRec_enum_shape0` / `_shapeM`: `enumCW4` order = lexicographic rank order).
-/

namespace ShrincsGolfCandidate.M167_2832.BgsWOrder

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode

theorem enumCW0_eq : OccLocal.enumCW0 = enumCW4L (cap0 0) (cap0 1) (cap0 2) (cap0 3) BGS_E0 := rfl

theorem enumCWM_eq : OccLocal.enumCWM = enumCW4L (capM 0) (capM 1) (capM 2) (capM 3) BGS_EM := rfl

theorem enumCWL_eq : OccLocal.enumCWL = enumCW3L (capL 0) (capL 1) (capL 2) BGS_EL := rfl

private theorem idxOf_map_range {n : Nat} (f : Nat → List Nat)
    (hinj : ∀ a, a < n → ∀ b, b < n → f a = f b → a = b) {j : Nat} (hj : j < n) :
    ((List.range n).map f).idxOf (f j) = j := by
  have hmem : f j ∈ (List.range n).map f := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hlt : ((List.range n).map f).idxOf (f j) < ((List.range n).map f).length :=
    List.idxOf_lt_length_iff.mpr hmem
  have hget := List.getElem_idxOf hlt
  have hlen : ((List.range n).map f).length = n := by simp
  have hk : ((List.range n).map f).idxOf (f j) < n := lt_of_lt_of_eq hlt hlen
  simp only [List.getElem_map, List.getElem_range] at hget
  exact hinj _ hk _ hj hget

private theorem rank_unrank (sh : BgsShape) {a : Nat} (ha : a < sw sh 0 sh.E) :
    rankRec sh 0 sh.E (unrankRec sh 0 sh.E a) = a := by
  have h := cwRank_unrankCW sh ⟨a, ha⟩
  unfold cwRank at h
  rw [cwDigits_unrankCW] at h
  exact h

private theorem unrankRec_inj (sh : BgsShape) {n : Nat} (hn : n = sw sh 0 sh.E) :
    ∀ a, a < n → ∀ b, b < n → unrankRec sh 0 sh.E a = unrankRec sh 0 sh.E b → a = b := by
  intro a ha b hb hab
  have h1 := rank_unrank sh (a := a) (by omega)
  have h2 := rank_unrank sh (a := b) (by omega)
  rw [hab] at h1
  omega

/-- **Index form, round 0**: `bgsW0 w = wt0[enumCW0.idxOf (digits w)]`. -/
theorem bgsW0_eq_idxOf (w : ValidCW shape0) :
    bgsW0 w = OccLocalWCut0.wt0.getD (OccLocal.enumCW0.idxOf (cwDigits w)) 0 := by
  obtain ⟨j, rfl⟩ := (unrankCWEquiv shape0).surjective w
  rw [unrankCWEquiv_apply, cwDigits_unrankCW, enumCW0_eq, ← unrankRec_enum_shape0]
  have hj : j.val < BGS_CW0 := lt_of_lt_of_eq j.isLt sw_shape0
  rw [show unrankRec shape0 0 shape0.E j.val = unrankRec shape0 0 BGS_E0 j.val from rfl,
    idxOf_map_range (unrankRec shape0 0 BGS_E0)
      (unrankRec_inj shape0 (n := BGS_CW0) sw_shape0.symm) hj]
  exact wLex_bgsW0 j

/-- **Index form, middle rounds**: `bgsWM w = wtM[enumCWM.idxOf (digits w)]`. -/
theorem bgsWM_eq_idxOf (w : ValidCW shapeM) :
    bgsWM w = OccLocalWCutM.wtM.getD (OccLocal.enumCWM.idxOf (cwDigits w)) 0 := by
  obtain ⟨j, rfl⟩ := (unrankCWEquiv shapeM).surjective w
  rw [unrankCWEquiv_apply, cwDigits_unrankCW, enumCWM_eq, ← unrankRec_enum_shapeM]
  have hj : j.val < BGS_CWM := lt_of_lt_of_eq j.isLt sw_shapeM
  rw [show unrankRec shapeM 0 shapeM.E j.val = unrankRec shapeM 0 BGS_EM j.val from rfl,
    idxOf_map_range (unrankRec shapeM 0 BGS_EM)
      (unrankRec_inj shapeM (n := BGS_CWM) sw_shapeM.symm) hj]
  exact wLex_bgsWM j

/-- **Index form, round 11**: `bgsWL w = wtL[enumCWL.idxOf (digits w)]`. -/
theorem bgsWL_eq_idxOf (w : ValidCW shapeL) :
    bgsWL w = OccLocalWCutL.wtL.getD (OccLocal.enumCWL.idxOf (cwDigits w)) 0 := by
  obtain ⟨j, rfl⟩ := (unrankCWEquiv shapeL).surjective w
  rw [unrankCWEquiv_apply, cwDigits_unrankCW, enumCWL_eq, ← unrankRec_enum_shapeL]
  have hj : j.val < BGS_CWL := lt_of_lt_of_eq j.isLt sw_shapeL
  rw [show unrankRec shapeL 0 shapeL.E j.val = unrankRec shapeL 0 BGS_EL j.val from rfl,
    idxOf_map_range (unrankRec shapeL 0 BGS_EL)
      (unrankRec_inj shapeL (n := BGS_CWL) sw_shapeL.symm) hj]
  exact wLex_bgsWL j

/-- Digit list of a 4-digit codeword, explicit form (`OccLocal.sum_validCW0_eq_enum`'s list). -/
theorem cwDigits_four {sh : BgsShape} (hm : sh.m = 4) (w : ValidCW sh) :
    cwDigits w = [(w.val ⟨0, by omega⟩).val, (w.val ⟨1, by omega⟩).val, (w.val ⟨2, by omega⟩).val,
      (w.val ⟨3, by omega⟩).val] := by
  obtain ⟨m, caps, E, N⟩ := sh
  simp only at hm
  subst hm
  rfl

/-- Digit list of a 3-digit codeword, explicit form (`OccLocal.sum_validCWL_eq_enum`'s list). -/
theorem cwDigits_three {sh : BgsShape} (hm : sh.m = 3) (w : ValidCW sh) :
    cwDigits w = [(w.val ⟨0, by omega⟩).val, (w.val ⟨1, by omega⟩).val, (w.val ⟨2, by omega⟩).val] := by
  obtain ⟨m, caps, E, N⟩ := sh
  simp only at hm
  subst hm
  rfl

/-- `hW` in the certificate's literal form (round 0). -/
theorem bgsW0_hW (w : ValidCW shape0) :
    bgsW0 w = OccLocalWCut0.wt0.getD (OccLocal.enumCW0.idxOf
      [(w.val ⟨0, by decide⟩).val, (w.val ⟨1, by decide⟩).val, (w.val ⟨2, by decide⟩).val,
        (w.val ⟨3, by decide⟩).val]) 0 := by
  rw [bgsW0_eq_idxOf, cwDigits_four rfl w]

/-- `hW` in the certificate's literal form (middle rounds). -/
theorem bgsWM_hW (w : ValidCW shapeM) :
    bgsWM w = OccLocalWCutM.wtM.getD (OccLocal.enumCWM.idxOf
      [(w.val ⟨0, by decide⟩).val, (w.val ⟨1, by decide⟩).val, (w.val ⟨2, by decide⟩).val,
        (w.val ⟨3, by decide⟩).val]) 0 := by
  rw [bgsWM_eq_idxOf, cwDigits_four rfl w]

/-- `hW` in the certificate's literal form (round 11). -/
theorem bgsWL_hW (w : ValidCW shapeL) :
    bgsWL w = OccLocalWCutL.wtL.getD (OccLocal.enumCWL.idxOf
      [(w.val ⟨0, by decide⟩).val, (w.val ⟨1, by decide⟩).val, (w.val ⟨2, by decide⟩).val]) 0 := by
  rw [bgsWL_eq_idxOf, cwDigits_three rfl w]

end ShrincsGolfCandidate.M167_2832.BgsWOrder
