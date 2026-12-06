import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R021
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R039
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R054
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R078
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R093
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R102
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R123

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank

theorem layerCount0 : ways [42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41,41,41,41] 506 = 3504347682330904390901184007561194 :=
  (count_from_first row021 42 506 [42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41,41,41,41] row021_spec).trans (by decide +kernel)
theorem layerDigits0 (rank : Nat) (inside : rank < 3504347682330904390901184007561194) :
    let ds := unrank 7 [42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41,41,41,41] 506 rank
    valid [42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41,41,41,41] ds ∧ ds.length = 22 ∧ ds.sum = 506 :=
  unrank_valid 7 [42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41,41,41,41] 506 rank (by simp <;> omega) (by rw [layerCount0]; exact inside)
#print axioms layerDigits0

theorem layerCount1 : ways [42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41,41,41,41] 506 = 3504347682330904390901184007561194 :=
  (count_from_first row021 42 506 [42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41,41,41,41] row021_spec).trans (by decide +kernel)
theorem layerDigits1 (rank : Nat) (inside : rank < 3504347682330904390901184007561194) :
    let ds := unrank 7 [42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41,41,41,41] 506 rank
    valid [42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41,41,41,41] ds ∧ ds.length = 22 ∧ ds.sum = 506 :=
  unrank_valid 7 [42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41,41,41,41] 506 rank (by simp <;> omega) (by rw [layerCount1]; exact inside)
#print axioms layerDigits1

theorem layerCount2 : ways [53,53,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52] 636 = 4324107740631707942401869142561158 :=
  (count_from_first row041 53 636 [53,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52] row041_spec).trans (by decide +kernel)
theorem layerDigits2 (rank : Nat) (inside : rank < 4324107740631707942401869142561158) :
    let ds := unrank 7 [53,53,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52] 636 rank
    valid [53,53,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52] ds ∧ ds.length = 21 ∧ ds.sum = 636 :=
  unrank_valid 7 [53,53,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52] 636 rank (by simp <;> omega) (by rw [layerCount2]; exact inside)
#print axioms layerDigits2

theorem layerCount3 : ways [53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,52,52,52,52,52] 653 = 4708368718770033967667469472429254 :=
  (count_from_first row056 53 653 [53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,52,52,52,52,52] row056_spec).trans (by decide +kernel)
theorem layerDigits3 (rank : Nat) (inside : rank < 4708368718770033967667469472429254) :
    let ds := unrank 7 [53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,52,52,52,52,52] 653 rank
    valid [53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,52,52,52,52,52] ds ∧ ds.length = 21 ∧ ds.sum = 653 :=
  unrank_valid 7 [53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,52,52,52,52,52] 653 rank (by simp <;> omega) (by rw [layerCount3]; exact inside)
#print axioms layerDigits3

theorem layerCount4 : ways [36,36,36,36,36,36,36,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35] 454 = 3814411267210776329190458860606108 :=
  (count_from_first row078 36 454 [36,36,36,36,36,36,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35] row078_spec).trans (by decide +kernel)
theorem layerDigits4 (rank : Nat) (inside : rank < 3814411267210776329190458860606108) :
    let ds := unrank 7 [36,36,36,36,36,36,36,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35] 454 rank
    valid [36,36,36,36,36,36,36,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35] ds ∧ ds.length = 23 ∧ ds.sum = 454 :=
  unrank_valid 7 [36,36,36,36,36,36,36,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35] 454 rank (by simp <;> omega) (by rw [layerCount4]; exact inside)
#print axioms layerDigits4

theorem layerCount5 : ways [42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41] 515 = 3353904537035030488315156156277422 :=
  (count_from_first row094 42 515 [42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41] row094_spec).trans (by decide +kernel)
theorem layerDigits5 (rank : Nat) (inside : rank < 3353904537035030488315156156277422) :
    let ds := unrank 7 [42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41] 515 rank
    valid [42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41] ds ∧ ds.length = 22 ∧ ds.sum = 515 :=
  unrank_valid 7 [42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,41,41,41,41,41] 515 rank (by simp <;> omega) (by rw [layerCount5]; exact inside)
#print axioms layerDigits5

theorem layerCount6 : ways [53,53,53,53,53,53,53,53,53,53,53,52,52,52,52,52,52,52,52,52,52] 653 = 4064421039921872526461796897406893 :=
  (count_from_first row104 53 653 [53,53,53,53,53,53,53,53,53,53,52,52,52,52,52,52,52,52,52,52] row104_spec).trans (by decide +kernel)
theorem layerDigits6 (rank : Nat) (inside : rank < 4064421039921872526461796897406893) :
    let ds := unrank 7 [53,53,53,53,53,53,53,53,53,53,53,52,52,52,52,52,52,52,52,52,52] 653 rank
    valid [53,53,53,53,53,53,53,53,53,53,53,52,52,52,52,52,52,52,52,52,52] ds ∧ ds.length = 21 ∧ ds.sum = 653 :=
  unrank_valid 7 [53,53,53,53,53,53,53,53,53,53,53,52,52,52,52,52,52,52,52,52,52] 653 rank (by simp <;> omega) (by rw [layerCount6]; exact inside)
#print axioms layerDigits6

theorem layerCount7 : ways [65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65] 780 = 3646688659466712044662154897644370 :=
  (count_from_first row123 65 780 [65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65] row123_spec).trans (by decide +kernel)
theorem layerDigits7 (rank : Nat) (inside : rank < 3646688659466712044662154897644370) :
    let ds := unrank 7 [65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65] 780 rank
    valid [65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65] ds ∧ ds.length = 20 ∧ ds.sum = 780 :=
  unrank_valid 7 [65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65] 780 rank (by simp <;> omega) (by rw [layerCount7]; exact inside)
#print axioms layerDigits7
end ShrincsGolfCandidate.Caps2833.WotsRank
