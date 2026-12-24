-- Modified 2026-12-18 by Kasimir for paired selections and their joint order bits.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import Mathlib.Init
import ShrincsGolfCandidate.Match.CodeWJ9Fresh
import Mathlib.Data.Finset.Sort
import ShrincsGolfCandidate.Match.CodeWSheet
import Mathlib.Tactic.FinCases
set_option debug.skipKernelTC true

/-! # Firewall: number tables (`CodeWFireTab.lean`, copy of `S2795/FireTab.lean`, generated)

`rowT` at load `q`: base over `2^10` and factor over `2^60` of the bounds `price n <= a * rho^n`, for the four kinds of product.
The paired recurrence uses the window-specific charges. -/

-- 2026-12-18, Kasimir. Counting paired middle ranks together with the
-- selector of each touched pair. The fixed-word argument follows the
-- card_same2 accounting in CodeWFireNum from Sikloon-btc PR 1008.


namespace ShrincsGolfCandidate.CodeW.Paired
open ShrincsGolfCandidate.S2769.PairedVerify (midRank edgeRank weight pickMid books)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def firstRank (e k : ℕ) :=
  (books.table e).idxOf ((books.table e).getD k [])

def HasFour (e : ℕ) : Prop :=
  ∀ k < 256, ∀ i < 4, firstRank e k + i < 256 ∧
    (books.table e).getD (firstRank e k + i) [] = (books.table e).getD k []

theorem four8 : HasFour 8 := by unfold HasFour; decide +kernel
theorem four9 : HasFour 9 := by unfold HasFour; decide +kernel

theorem has_four (e : ℕ) : HasFour e := by
  by_cases h : e = 8
  · subst e; exact four8
  simpa only [HasFour,firstRank,books,h,if_false,show (9:ℕ) ≠ 8 by decide] using four9

def ord (r : Nat) := 15 + (r-2)/2

theorem count_mid {r : Nat} (h : 2 ≤ r) (g : r < 14) : count r = 256 := by
  simp [count,not_lt.mpr h,g]

theorem order_lt {r : Nat} (g : r < 14) : ord r < 21 := by unfold ord; omega

theorem weight_eq (a b : Selection) (r : Nat) (h : 2 ≤ r) (g : r < 14)
    (e : a.wd ⟨ord r,order_lt g⟩ = b.wd ⟨ord r,order_lt g⟩) : weight a r = weight b r := by
  unfold weight
  have t : (pickMid a r).1 = (pickMid b r).1 := by
    interval_cases r <;> exact Fin.ext (congrArg Fin.val e)
  rw [t]

theorem rank_eq (a : Selection) {r : Nat} (h : 2 ≤ r) (g : r < 14) :
    (a.wd ⟨r,by omega⟩).val = (midRank a r).val := by
  simp [Selection.wd,not_lt.mpr h,g]

def oldOrder (r : Nat) (f : Selection) := (pickMid f r).1
def lost (m : Nat) (f : Selection) : Fin 64 × Fin 64 × Fin 2 × Fin 2 :=
  (⟨(midRank f m).val / 4,by have := (midRank f m).isLt; omega⟩,
   ⟨(midRank f (m+1)).val / 4,by have := (midRank f (m+1)).isLt; omega⟩,
   oldOrder m f, oldOrder (m+1) f)

variable (m : Nat) (hm : 2 ≤ m) (hm' : m ≤ 12)
def adjustRank (t f : Selection) (r : Nat) :=
  firstRank (weight t r) (midRank t r).val + (midRank f r).val % 4
theorem adjust_lt (t f : Selection) (r : Nat) : adjustRank t f r < 256 :=
  (has_four (weight t r) _ (midRank t r).isLt _ (Nat.mod_lt (midRank f r).val (by decide : 0 < 4))).1

def edit (m : Nat) (t f : Selection) : Tape := fun r =>
  if h : (r.val = m ∨ r.val = m + 1) ∧ 2 ≤ r.val ∧ r.val < 14 then
    ⟨adjustRank t f r,lt_of_lt_of_eq (adjust_lt ..) (count_mid h.2.1 h.2.2).symm⟩
  else if r.val = ord m ∨ r.val = ord (m+1) then t.wd r else f.wd r

include hm hm' in
theorem edited (t f : Selection) (u l) (r : Nat) (h : r = m ∨ r = m+1) :
    fixed 0 0 (fresh u l (edit m t f)) r = fixed 0 0 t r := by
  have hr : 2 ≤ r ∧ r < 14 := by omega
  have ho : ord r = ord m ∨ ord r = ord (m+1) := by rcases h with rfl|rfl <;> simp
  have e : weight (fresh u l (edit m t f)) r = weight t r := by
    apply weight_eq _ _ _ hr.1 hr.2
    rw [fresh_w]
    have hn : ¬ ((ord r = m ∨ ord r = m+1) ∧ 2 ≤ ord r ∧ ord r < 14) := by unfold ord; omega
    simp only [edit,dif_neg hn,if_pos ho]
  unfold fixed
  rw [if_pos hr, if_pos hr, e, ← rank_eq _ hr.1 hr.2, fresh_w]
  simp only [edit,dif_pos (And.intro h hr)]
  exact (has_four _ _ (midRank t r).isLt _ (Nat.mod_lt (midRank f r).val (by decide : 0 < 4))).2

include hm hm' in
theorem recoverEdit (t f g : Selection) (a : edit m t f = edit m t g) (b : lost m f = lost m g) :
    f.wd = g.wd := by
  funext r
  by_cases h : r.val = m ∨ r.val = m + 1
  · have hr : 2 ≤ r.val ∧ r.val < 14 := by omega
    have d : (midRank f r).val / 4 = (midRank g r).val / 4 := by
      rcases h with h|h
      · rw [h]; exact congrArg (fun x => x.1.val) b
      · rw [h]; exact congrArg (fun x => x.2.1.val) b
    have c := congrArg Fin.val (congrFun a r)
    simp only [edit,dif_pos (And.intro h hr),adjustRank] at c
    apply Fin.ext
    rw [rank_eq _ hr.1 hr.2,rank_eq _ hr.1 hr.2]
    omega
  by_cases w : r.val = ord m ∨ r.val = ord (m+1)
  · have e : ∀ i, 2 ≤ i → i < 14 → r.val = ord i → oldOrder i f = oldOrder i g → f.wd r = g.wd r := by
      rintro i hi h' hw ho
      obtain rfl : r = ⟨ord i,order_lt h'⟩ := Fin.ext hw
      interval_cases i <;> exact Fin.ext (congrArg Fin.val ho)
    rcases w with w|w
    · exact e m hm (by omega) w (congrArg (fun x => x.2.2.1) b)
    · exact e (m+1) (by omega) (by omega) w (congrArg (fun x => x.2.2.2) b)
  simpa only [edit,h,false_and,dif_neg (by simp : ¬ False),if_neg w] using congrFun a r

end ShrincsGolfCandidate.CodeW.Paired

namespace ShrincsGolfCandidate.CodeW.Fire

def rowT : List (List Nat) := [[1026, 0, 1026, 0, 1026, 0, 1026, 0, 0],
  [4050, 9109503246276322, 4050, 4554751623138161, 4050, 4554751623138161, 4050, 4554751623138161, 0],
  [4050, 9109503246276322, 4050, 4554751623138161, 4050, 4554751623138161, 4050, 4554751623138161, 0],
  [4050, 9109503246276322, 4050, 4554751623138161, 4050, 4554751623138161, 4050, 4554751623138161, 0],
  [4050, 9109503246276322, 4050, 4554751623138161, 4050, 4554751623138161, 4050, 4554751623138161, 0],
  [4050, 9109503246276322, 4050, 4554751623138161, 4050, 4554751623138161, 4050, 4554751623138161, 36355864156],
  [4050, 9109503246276322, 4050, 4554751623138161, 4050, 4554751623138161, 4050, 4554751623138161, 55153192438],
  [4050, 9109503246276322, 4050, 4554751623138161, 4050, 4554751623138161, 4050, 4554751623138161, 55153192438],
  [4050, 9109503246276322, 2050, 8998411743272953, 2050, 8998411743272953, 4050, 4554751623138161, 55153192438],
  [4050, 9109503246276322, 2050, 8998411743272953, 2050, 8998411743272953, 4050, 4554751623138161, 55153192438],
  [4050, 9109503246276322, 2050, 8998411743272953, 2050, 8998411743272953, 4050, 4554751623138161, 55153192438],
  [4050, 9109503246276322, 2050, 8998411743272953, 2050, 8998411743272953, 4050, 4554751623138161, 55153192438],
  [3300, 11179844893157305, 2050, 8998411743272953, 2050, 8998411743272953, 4050, 4554751623138161, 55153192438],
  [2050, 17996823486545905, 2050, 8998411743272953, 2050, 8998411743272953, 3600, 5124095576030432, 111811324090],
  [2050, 17996823486545905, 2050, 8998411743272953, 2050, 8998411743272953, 2750, 6707906935894383, 733398368121],
  [2050, 17996823486545905, 2050, 8998411743272953, 2050, 8998411743272953, 2350, 7849678329238108, 2560911597027],
  [2050, 17996823486545905, 1550, 15724841566267289, 1550, 15724841566267289, 2050, 8998411743272953, 8582922879409],
  [2050, 17996823486545905, 1540, 15929723335704656, 1540, 15929723335704656, 2050, 8998411743272953, 8582922879409],
  [2050, 17996823486545905, 1540, 15929723335704656, 1540, 15929723335704656, 2050, 8998411743272953, 8582922879409],
  [2050, 17996823486545905, 1540, 15929723335704656, 1540, 15929723335704656, 2050, 8998411743272953, 8582922879409],
  [2050, 17996823486545905, 1540, 15929723335704656, 1540, 15929723335704656, 2050, 8998411743272953, 8582922879409],
  [2050, 17996823486545905, 1530, 16201924275675827, 1530, 16201924275675827, 2050, 8998411743272953, 8582922879409],
  [2050, 17996823486545905, 1530, 16201924275675827, 1530, 16201924275675827, 2050, 8998411743272953, 8582922879409],
  [2050, 17996823486545905, 1530, 16201924275675827, 1530, 16201924275675827, 2050, 8998411743272953, 8582922879409],
  [1540, 31859446671409312, 1370, 22567278526714225, 1370, 22567278526714225, 1880, 10688923682366785, 20378462728152],
  [1540, 31859446671409312, 1370, 22567278526714225, 1370, 22567278526714225, 1830, 11280997301489194, 27373436100464],
  [1540, 31859446671409312, 1370, 22567278526714225, 1370, 22567278526714225, 1740, 12478178049596104, 48093179165915],
  [1540, 31859446671409312, 1370, 22567278526714225, 1370, 22567278526714225, 1600, 14757395258967642, 136857314446015],
  [1540, 31859446671409312, 1370, 22567278526714225, 1370, 22567278526714225, 1580, 15133364790481158, 162485291404997],
  [1540, 31859446671409312, 1360, 23159221170524859, 1360, 23159221170524859, 1540, 15929723335704656, 232660779747438],
  [1540, 31859446671409312, 1360, 23159221170524859, 1360, 23159221170524859, 1540, 15929723335704656, 232660779747438],
  [1540, 31859446671409312, 1360, 23159221170524859, 1360, 23159221170524859, 1540, 15929723335704656, 232660779747438],
  [1530, 32403848551351654, 1280, 29514790517935283, 1290, 28610190038527130, 1540, 15929723335704656, 232660779747438],
  [1530, 32403848551351654, 1280, 29514790517935283, 1280, 29526319732981352, 1530, 16201924275675827, 255878045305593],
  [1530, 32403848551351654, 1280, 29514790517935283, 1280, 29526319732981352, 1530, 16201924275675827, 255878045305593],
  [1530, 32403848551351654, 1280, 29514790517935283, 1280, 29526319732981352, 1530, 16201924275675827, 255878045305593],
  [1390, 43214200779412270, 1280, 29514790517935283, 1280, 29526319732981352, 1490, 17542120311256976, 380724180457498],
  [1370, 45134557053428449, 1280, 29514790517935283, 1280, 29526319732981352, 1470, 18267910964756812, 472448402503659],
  [1370, 45134557053428449, 1280, 29514790517935283, 1280, 29526319732981352, 1420, 20266364871959161, 839648503485938],
  [1370, 45134557053428449, 1280, 29514790517935283, 1280, 29526319732981352, 1410, 20700629504952411, 952104141829892],
  [1370, 45134557053428449, 1270, 30695234007756960, 1240, 34605947193145229, 1380, 22080231950076787, 1412054185707181],
  [1370, 45134557053428449, 1230, 36021682683979495, 1230, 36056825789037036, 1370, 22567278526714225, 1621299423076875],
  [1370, 45134557053428449, 1230, 36021682683979495, 1230, 36056825789037036, 1370, 22567278526714225, 1621299423076875],
  [1360, 46318442341049717, 1230, 36021682683979495, 1230, 36056825789037036, 1370, 22567278526714225, 1621299423076875],
  [1360, 46318442341049717, 1230, 36021682683979495, 1230, 36056825789037036, 1370, 22567278526714225, 1621299423076875],
  [1360, 46318442341049717, 1230, 36021682683979495, 1230, 36056825789037036, 1360, 23159221170524859, 1870744727908752],
  [1360, 46318442341049717, 1230, 36021682683979495, 1230, 36056825789037036, 1360, 23159221170524859, 1870744727908752],
  [1360, 46318442341049717, 1230, 36021682683979495, 1230, 36056825789037036, 1360, 23159221170524859, 1870744727908752],
  [1300, 55479963946825628, 1200, 41733353093933479, 1210, 39783770261002632, 1350, 23853082472527137, 2168289803309017],
  [1280, 59029581035870566, 1200, 41733353093933479, 1210, 39783770261002632, 1330, 25320543289596427, 2953299594672303],
  [1280, 59029581035870566, 1200, 41733353093933479, 1210, 39783770261002632, 1320, 26096595795280215, 3474075045474295],
  [1280, 59029581035870566, 1200, 41733353093933479, 1210, 39783770261002632, 1300, 27739981973412814, 4892421507287340],
  [1280, 59029581035870566, 1190, 44054347441032253, 1210, 39783770261002632, 1290, 28610190038527130, 5859027277836917],
  [1280, 59029581035870566, 1190, 44054347441032253, 1210, 39783770261002632, 1280, 29526319732981352, 7062188341605259],
  [1280, 59029581035870566, 1190, 44054347441032253, 1210, 39783770261002632, 1280, 29526319732981352, 7062188341605259],
  [1280, 59029581035870566, 1190, 44054347441032253, 1210, 39783770261002632, 1280, 29526319732981352, 7062188341605259],
  [1280, 59029581035870566, 1190, 44054347441032253, 1210, 39783770261002632, 1280, 29526319732981352, 7062188341605259],
  [1280, 59029581035870566, 1170, 49616087180812346, 1210, 39783770261002632, 1280, 29526319732981352, 7062188341605259],
  [1280, 59029581035870566, 1170, 49616087180812346, 1210, 39783770261002632, 1280, 29526319732981352, 7062188341605259],
  [1280, 59029581035870566, 1170, 49616087180812346, 1210, 39783770261002632, 1280, 29526319732981352, 7062188341605259],
  [1230, 72043365367958990, 1170, 49616087180812346, 1210, 39783770261002632, 1270, 30707224333541240, 8592024621577532],
  [1230, 72043365367958990, 1170, 49616087180812346, 1210, 39783770261002632, 1260, 31945261014132759, 10534365283010367],
  [1230, 72043365367958990, 1170, 49616087180812346, 1210, 39783770261002632, 1250, 33243680636769234, 13029064541122259],
  [1230, 72043365367958990, 1170, 49616087180812346, 1210, 39783770261002632, 1240, 34605947193145229, 16270711855754081],
  [1230, 72043365367958990, 1170, 49616087180812346, 1210, 39783770261002632, 1240, 34605947193145229, 16270711855754081],
  [1230, 72043365367958990, 1160, 53142929618109809, 1210, 39783770261002632, 1230, 36056825789037036, 20532991136806050],
  [1230, 72043365367958990, 1150, 57053372583843075, 1210, 39783770261002632, 1230, 36056825789037036, 20532991136806050],
  [1230, 72043365367958990, 1150, 57053372583843075, 1210, 39783770261002632, 1230, 36056825789037036, 20532991136806050],
  [1230, 72043365367958990, 1150, 57053372583843075, 1210, 39783770261002632, 1230, 36056825789037036, 20532991136806050],
  [1230, 72043365367958990, 1150, 57053372583843075, 1210, 39783770261002632, 1230, 36056825789037036, 20532991136806050],
  [1230, 72043365367958990, 1150, 57053372583843075, 1210, 39783770261002632, 1230, 36056825789037036, 20532991136806050],
  [1220, 75586070408078740, 1150, 57053372583843075, 1210, 39783770261002632, 1230, 36056825789037036, 20532991136806050],
  [1200, 83466706187866957, 1140, 61718906520509503, 1210, 39783770261002632, 1220, 37866849725922260, 26224982418042920],
  [1200, 83466706187866957, 1140, 61718906520509503, 1210, 39783770261002632, 1220, 37866849725922260, 26224982418042920],
  [1200, 83466706187866957, 1140, 61718906520509503, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1200, 83466706187866957, 1140, 61718906520509503, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1200, 83466706187866957, 1140, 61718906520509503, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1200, 83466706187866957, 1140, 61718906520509503, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1190, 88108694882064505, 1140, 61718906520509503, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1190, 88108694882064505, 1130, 67272086425771560, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1190, 88108694882064505, 1130, 67272086425771560, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1190, 88108694882064505, 1130, 67272086425771560, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1190, 88108694882064505, 1130, 67272086425771560, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1190, 88108694882064505, 1130, 67272086425771560, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1180, 93470259166995573, 1130, 67272086425771560, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1130, 67272086425771560, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1120, 73945836242776567, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1120, 73945836242776567, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1120, 73945836242776567, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1120, 73945836242776567, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1120, 73945836242776567, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1120, 73945836242776567, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1120, 73945836242776567, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1120, 73945836242776567, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1110, 82134335172274209, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1170, 99232174361624691, 1110, 82134335172274209, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1160, 106285859236219618, 1110, 82134335172274209, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1160, 106285859236219618, 1110, 82134335172274209, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1160, 106285859236219618, 1110, 82134335172274209, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1150, 114106745167686150, 1110, 82134335172274209, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1150, 114106745167686150, 1110, 82134335172274209, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1150, 114106745167686150, 1110, 82134335172274209, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1150, 114106745167686150, 1110, 82134335172274209, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012],
  [1150, 114106745167686150, 1110, 82134335172274209, 1210, 39783770261002632, 1210, 39783770261002632, 33948788240410012]]
end ShrincsGolfCandidate.CodeW.Fire

/-! # Firewall: the steps of round 1 (`CodeWFireR1s.lean`, copy of `S2795/FireR1s.lean`) -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW.Paired (Selection fields leaf_def digit_fix fresh fresh_eq fresh_l fresh_w fresh_u)
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Aim}

theorem blk_small {d x k : Nat} (hd : k ≤ d) (h : blk 4 d x) : x < 2 ^ (4 - k) :=
  lt_of_lt_of_le (blk_lt h) (Nat.pow_le_pow_right (by decide) (by omega))

theorem child3' {r o x : Nat} (h : 2 ≤ r) (h' : r < 14) (hx : x < 2 ^ roundL r) : child r o x = 8 * (o % 64) + x ∧ x < 8 := by
  rw [roundL_mid h h'] at hx
  unfold child; rw [roundL_mid h h']; omega

theorem step1 {q B : Nat} (hj : 1 ≤ j) (ht : Zt t) (hB : B % 8 ≠ 0 ∧ B < 16) {b1 : ℚ} {b2 : Fin 8 → ℚ}
    (hb1 : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 64 8 (n y) ≤ b1)
    (hb2 : ∀ y0, ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price (decide (y ≠ y0)) true 64 8 (n y) ≤ b2 y0) :
    pb (fun H : Fin q → Selection => St (2 ^ j) t (16 + B) 2 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t (16 + B + 1) 2 0 H) +
      f4b q + b1 * 512 * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t (16 + B + 1) 2 0 H) +
      (∑ y0, b2 y0) * (512 * 16 * 128) * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 32 2 1 H) := by
  let Bad (H : Fin q → Selection) : Prop := St (2 ^ j) t (16 + B) 2 0 H ∧ ¬ F4 (2 ^ j) (Set.range H) ∧
    ¬ View.opened (2 ^ j) (Set.range H) 2 B ∧ View.known (2 ^ j) (Set.range H) 2 B
  let P (H : Fin q → Selection) : Prop := Bad H ∧ ∀ y < 8, ¬ full (2 ^ j) (Set.range H) 4 (8 * (B % 8) + y)
  let Q (y0 : Fin 8) (H : Fin q → Selection) : Prop := Bad H ∧ full (2 ^ j) (Set.range H) 4 (8 * (B % 8) + y0.val)
  let HS (r x : Nat) : Prop := r = 1 ∧ x = B
  let P' (H : Fin q → Selection) : Prop := Cv (2 ^ j) t (pr (16 + B)) (ao 2 0) no2 HS H
  let Q' (H : Fin q → Selection) : Prop := Cv (2 ^ j) t (pr (16 + B)) (ao 2 0) (fun r _ => r = 1) no2 H
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have h0 : 0 ≤ b1 := (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (hb1 (fun _ => 0) (by simp))
  have h0' : ∀ y, 0 ≤ b2 y := fun y => (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (hb2 y (fun _ => 0) (by simp))
  -- a direct child
  have dir : ∀ H : Fin q → Selection, Bad H → ∀ y < 8, View.opened (2 ^ j) (Set.range H) 3 (8 * B + y) →
      ∃ i, (H i).leaf 2 = y ∧ View.owner (2 ^ j) (H i) 2 % 64 = B ∧ View.owner (2 ^ j) (H i) 2 ≠ B := fun H hH y hy h => by
    obtain ⟨i, hi⟩ := op_iff.mp h
    have := dig3 (2 ^ j) (H i) (r := 2) (by omega) (by omega)
    simp only [Nat.reduceAdd] at this
    exact ⟨i, by omega, by omega, fun h => hH.2.2.1 (op_iff.mpr ⟨i, h⟩)⟩
  have kids : ∀ H : Fin q → Selection, Bad H → ∀ y < 8, View.known (2 ^ j) (Set.range H) 3 (8 * B + y) ∧
      (View.opened (2 ^ j) (Set.range H) 3 (8 * B + y) ∨ full (2 ^ j) (Set.range H) 4 (8 * (B % 8) + y)) := fun H hH y hy => by
    have h := full_of (by omega) (by omega) hH.2.2.2 hH.2.2.1
    rw [Nat.mod_eq_of_lt (by omega)] at h
    refine ⟨h y hy, ?_⟩
    by_cases ho : View.opened (2 ^ j) (Set.range H) 3 (8 * B + y)
    · exact .inl ho
    · have := full_of (r := 3) (by omega) (by omega) (h y hy) ho
      rw [show (8 * B + y) % 64 = 8 * (B % 8) + y by omega] at this
      exact .inr this
  have read2 : ∀ e < 512, View.owner (2 ^ j) (mk 2 e) 2 = e := fun e he => (mk_two he hU).2.2
  have hsib : ∀ r < 14, ∀ d < roundL r, ¬ ao 2 0 r d → ∀ x < 2 ^ roundL r, blk (roundL r) d x → r = 0 → 0 < x ∧ x < 4 := fun r hr d hd ha x hx hbk h => by
    subst h
    have h1 := not_blk_zero hbk
    rw [roundL_lo (by omega)] at hbk
    have : 2 ≤ d := by by_contra h3; exact ha (.inl ⟨rfl, by omega⟩)
    exact ⟨by omega, blk_small this hbk⟩
  have h1 : pb P ≤ b1 * pb P' := by
    refine pb_of_cnt (classes_le 2 64 8 (by decide) (by decide) (fun y : Fin 8 => y.val) Fin.val_injective (fun c => c.leaf 2)
      (fun _ => true) (fun _ => false) (fun _ c => View.owner (2 ^ j) c 2 % 64 = B ∧ View.owner (2 ^ j) c 2 ≠ B)
      (fun _ _ => False) P P' b1 ?_ ?_ ?_ (fun _ _ _ _ _ h => h.elim) ?_ hb1)
    · rintro H ⟨hH, hn⟩ y
      exact .inl ⟨rfl, dir H hH y.val y.2 ((kids H hH y.val y.2).2.resolve_right (hn _ y.2))⟩
    · intro y c e _; exact leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => View.owner (2 ^ j) c 2) heq
      simp only [owner_act _ _ 2 (by omega), read2 e (by omega), read2 e' (by omega)] at this
      exact xor_mod64 he he' h.1 h'.1 this
    · rintro H ⟨hH, hn⟩ e he
      refine Cv.keep (Rel := RelA B) 2 hH.1 (fun i => ?_) ?_ ?_
      · rcases he i with h | ⟨y, -, ⟨h, h'⟩ | ⟨h, -⟩⟩
        · rw [h, mk_zero]; exact Kp.refl _ _ _
        · exact kpA hj ht hB h' h.1 h.2
        · exact h.elim
      · intro r hr hr' o hR ho hk x hx
        obtain ⟨hc, hx8⟩ := child3' (o := o) hr hr' hx
        obtain ⟨-, r2, r3, -⟩ := hR
        rw [hc]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h4 => ?_⟩
        · omega
        · omega
        · have := r2 (by omega); omega
        · obtain rfl : r = 3 := by omega
          have := r3 rfl
          have hf := full_of (by omega) (by omega) hk ho
          refine hn (o % 8) (by omega) ?_
          rwa [show 8 * (B % 8) + o % 8 = o % 64 by omega]
      · intro r hr d hd _ ha x hx hbk
        have h16 := L16 r
        have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
        by_cases hBx : r = 1 ∧ x = B
        · exact .inl hBx
        refine .inr ⟨⟨fun h => hsib r hr d hd ha x hx hbk (by omega), fun h => by omega, fun h => ?_, fun h => ?_⟩, ?_⟩
        · have := h8 (by omega); omega
        · have := h8 (by omega); omega
        · by_cases h : r = 0
          · exact .inl ⟨by omega, by omega⟩
          · exact .inr (by omega)
  have h2 : pb P' ≤ (512 : Nat) * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t (16 + B + 1) 2 0 H) := by
    refine fresh_le (K := 512) _ (card_owner2 hj B (by omega)) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun r _ _ _ _ x hx h => ?_) (fun r d h => .inl h) (fun _ _ _ _ h => h.elim) (fun r _ x _ h => by rw [h.1, h.2]; exact hf)
    by_cases hp : pr (16 + B) r x
    · exact .inl hp
    · refine .inr ?_
      have : 16 * r + x = 16 + B := by
        by_contra h5; exact hp ⟨by have := h.1; omega, h.2⟩
      have := L16 r
      exact ⟨by omega, by omega⟩
  have g1 : ∀ y0, pb (Q y0) ≤ b2 y0 * pb Q' := fun y0 => by
    refine pb_of_cnt (classes_le 2 64 8 (by decide) (by decide) (fun y : Fin 8 => y.val) Fin.val_injective (fun c => c.leaf 2)
      (fun y => decide (y ≠ y0)) (fun _ => true) (fun _ c => View.owner (2 ^ j) c 2 % 64 = B ∧ View.owner (2 ^ j) c 2 ≠ B)
      (fun _ c => View.owner (2 ^ j) c 2 % 8 = B % 8) (Q y0) Q' (b2 y0) ?_ ?_ ?_ ?_ ?_ (hb2 y0))
    · rintro H ⟨hH, hn⟩ y
      have ind : full (2 ^ j) (Set.range H) 4 (8 * (B % 8) + y.val) →
          5 ≤ (univ.filter fun i => (H i).leaf 2 = y.val ∧ View.owner (2 ^ j) (H i) 2 % 8 = B % 8).card := fun h => by
        refine (five_sig (r := 3) (by omega) (by omega) (five_open (by omega) (by omega) h fun _ => not_f4 hH.2.1 (by omega) (by omega))).trans
          (card_le_card fun i hi => ?_)
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        have := dig3 (2 ^ j) (H i) (r := 2) (by omega) (by omega)
        simp only [Nat.reduceAdd] at this
        have := y.2
        omega
      by_cases hy : y = y0
      · subst hy; exact .inr ⟨rfl, by convert ind hn⟩
      · rcases (kids H hH y.val y.2).2 with h | h
        · exact .inl ⟨by simpa using hy, dir H hH y.val y.2 h⟩
        · exact .inr ⟨rfl, by convert ind h⟩
    · intro y c e _; exact leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => View.owner (2 ^ j) c 2) heq
      simp only [owner_act _ _ 2 (by omega), read2 e (by omega), read2 e' (by omega)] at this
      exact xor_mod64 he he' h.1 h'.1 this
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => View.owner (2 ^ j) c 2) heq
      simp only [owner_act _ _ 2 (by omega), read2 e (by omega), read2 e' (by omega)] at this
      exact xor_mod8 he he' h h' this
    · rintro H ⟨hH, -⟩ e he
      refine Cv.keep (Rel := RelB) 3 hH.1 (fun i => ?_) ?_ ?_
      · rcases he i with h | ⟨y, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩
        · rw [h, mk_zero]; exact Kp.refl _ _ _
        · exact (kpA hj ht hB h' h.1 h.2).mono (fun _ _ h => h.elim) fun r o h => h.toA hB.1
        · exact kpI hj hB.1 h' h
      · intro r hr hr' o hR _ _ x hx
        obtain ⟨hc, hx8⟩ := child3' (o := o) (by omega) hr' hx
        obtain ⟨-, -, r3, -⟩ := hR
        rw [hc]
        exact ⟨fun h => by omega, by omega, fun h => by omega, fun h => by have := r3 (by omega); omega⟩
      · intro r hr d hd hl ha x hx hbk
        have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
        have h16 := L16 r
        refine .inr ⟨⟨fun h => hsib r hr d hd ha x hx hbk (by omega), by omega, fun h => h8 (by omega), fun h => by have := h8 (by omega); omega⟩, ?_⟩
        by_cases h : r = 0
        · exact .inl ⟨by omega, by omega⟩
        · exact .inr (by omega)
  have g2 : pb Q' ≤ (512 * 16 * 128 : Nat) * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 32 2 1 H) := by
    refine fresh_le (K := 512 * 16 * 128) _ (Fixed.card_same j t.sz t.book t) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun r _ d _ hl x hx h => .inl ⟨?_, h.2⟩) (fun r d h => ?_) (fun r _ d hd h => ?_) (fun _ _ _ _ h => h.elim)
    · have := h.1; have := L16 r; omega
    · rcases h with h | h
      · exact .inl (.inl h)
      · exact .inr h.1
    · subst h; exact ⟨hf.1, Fixed.same_test ht hf hd⟩
  have tot : pb Bad ≤ pb P + ∑ y0, pb (Q y0) := by
    refine (pb_or (P1 := P) (P2 := fun H => ∃ y0 ∈ (univ : Finset (Fin 8)), Q y0 H) fun H hH => ?_).trans (by
      have := pb_union (univ : Finset (Fin 8)) (P := fun H => ∃ y0 ∈ (univ : Finset (Fin 8)), Q y0 H) Q fun H h => h
      linarith)
    by_cases h : ∀ y < 8, ¬ full (2 ^ j) (Set.range H) 4 (8 * (B % 8) + y)
    · exact .inl ⟨hH, h⟩
    · push Not at h; obtain ⟨y, hy, h⟩ := h
      exact .inr ⟨⟨y, hy⟩, mem_univ _, hH, h⟩
  have big : ∑ y0, pb (Q y0) ≤ (∑ y0, b2 y0) * pb Q' := by rw [sum_mul]; exact sum_le_sum fun y _ => g1 y
  have hs0 : 0 ≤ ∑ y0, b2 y0 := sum_nonneg fun y _ => h0' y
  calc _ ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t (16 + B + 1) 2 0 H ∨ F4 (2 ^ j) (Set.range H)) + pb Bad := pb_or fun H hH => by
        by_cases hF : F4 (2 ^ j) (Set.range H)
        · exact .inl (.inr hF)
        by_cases ho : View.known (2 ^ j) (Set.range H) 2 B ∧ ¬ View.opened (2 ^ j) (Set.range H) 2 B
        · exact .inr ⟨hH, hF, ho.2, ho.1⟩
        · exact .inl (.inl (St.next (m := 1) hH rfl (by omega) (by omega) fun hk => by by_contra h; exact ho ⟨hk, h⟩))
    _ ≤ _ := by
        have a := pb_or (q := q) (P := fun H : Fin q → Selection => St (2 ^ j) t (16 + B + 1) 2 0 H ∨ F4 (2 ^ j) (Set.range H)) (fun H h => h)
        have c := f4_le j q
        have d := mul_le_mul_of_nonneg_left h2 h0
        have e := mul_le_mul_of_nonneg_left g2 hs0
        push_cast at d e
        linarith

/-- Leaf 8 of round 1 is never processed; nothing to do for it. -/
theorem skip8 {c e0 e1 : Nat} {H : ι → Selection} (hc : c = 24) (h : St (2 ^ j) t c e0 e1 H) : St (2 ^ j) t (c + 1) e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨h1, fun x hx hb => .inr ?_⟩)
    have h3 := (h2 x hx hb).resolve_left id
    have := L16 r
    have e : pr c r x ↔ pr (c + 1) r x := by unfold pr; omega
    by_cases hp : pr c r x
    · rw [if_pos hp] at h3; rw [if_pos (e.mp hp)]; exact h3
    · rw [if_neg hp] at h3; rw [if_neg fun x => hp (e.mpr x)]; exact h3

/-- A level that the target's owner meets can be marked so. -/
theorem St.mark {U c e0 e1 e0' e1' : Nat} {H : ι → Selection} (h : St U t c e0 e1 H)
    (hm : ∀ r < 14, ∀ d < roundL r, ao e0' e1' r d → ao e0 e1 r d ∨ Amet U t H r d) : St U t c e0' e1' H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · by_cases ha : ao e0' e1' r d
    · exact .inr (.inl ((hm r hr d hd ha).resolve_left h1))
    · exact .inr (.inr ⟨ha, h2⟩)

def RelE (r o : Nat) : Prop := (r = 1 → 0 < o ∧ o < 16) ∧ (r = 2 → o < 8) ∧ (r = 3 → o < 8) ∧ (r = 4 → o < 64)

theorem kpE1 {v e : Nat} (hj : 1 ≤ j) (hv : 8 < v ∧ v < 16) (he : e < 512) {c : Selection} (h1 : View.owner (2 ^ j) c 2 = v) (h2 : View.owner (2 ^ j) c 1 ≠ 0) :
    Kp (2 ^ j) t (fun r d => r = 1 ∧ d = 0) RelE c (act (mk 2 e) c) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  obtain ⟨b1, b2, b3⟩ := mk2_late (U := 2 ^ j) (e := e) (by omega) hU
  have s0 := dig4 (2 ^ j) c (r := 0) (by omega)
  have s1 := dig4 (2 ^ j) c (r := 1) (by omega)
  have s2 := dig3 (2 ^ j) c (r := 2) (by omega) (by omega)
  have s3 := dig3 (2 ^ j) c (r := 3) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  have l1 := owner_lt (2 ^ j) c (r := 1) (by omega)
  have o5 : ∀ r, 5 ≤ r → r ≤ 14 → View.owner (2 ^ j) (act (mk 2 e) c) r = View.owner (2 ^ j) c r := fun r h h' => owner_same (by omega) (b3 r h h')
  have lf : ∀ r, 2 ≤ r → r ≤ 14 → (act (mk 2 e) c).leaf r = c.leaf r := fun r h h' => leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd _ h0 hme => ?_, fun h0 => by rw [o5 14 (by omega) le_rfl, h0], lf 14 (by omega) le_rfl, rfl⟩
  · obtain ⟨r1, r2, r3, r4⟩ := hR
    by_cases hx : 5 ≤ r
    · rw [o5 r hx hr', ho]
    · exfalso
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · have := r1 rfl; omega
      · have := r2 rfl; omega
      · have := r3 rfl; omega
      · have := r4 rfl; omega
  · by_cases hx : 5 ≤ r
    · rw [o5 r hx (by omega)]; exact ⟨h0, (fixed_congr (lf r (by omega) (by omega)) rfl d).mpr hme⟩
    · exfalso
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The target's owner of round 1 with a leaf in the other half. -/
def half1 (j : Nat) (f : Selection) : Prop := View.owner (2 ^ j) f 1 = 0 ∧ 8 ≤ f.leaf 1

theorem card_half1 (hj : 1 ≤ j) : Fintype.card Selection ≤ 1024 * gc (half1 j) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have x8 : ∀ x : Fin 16, 8 ≤ (if 8 ≤ x.val then 0 else 8) ^^^ x.val := by decide +kernel
  have e8 : ∀ f : Selection, (if 8 ≤ f.leaf 1 then 0 else 8) < 512 := fun f => by split_ifs <;> omega
  refine card_fresh (D := Fin 512 × Bool) 1024 (by simp) (half1 j)
    (fun f => act (mk 2 (if 8 ≤ f.leaf 1 then 0 else 8)) (act (mk 1 (View.owner (2 ^ j) f 1)) f))
    (fun f => (⟨View.owner (2 ^ j) f 1, owner_lt _ f (by omega)⟩, decide (8 ≤ f.leaf 1))) (fun f => ⟨?_, ?_⟩) (fun f f' h h' => ?_)
  · rw [owner_act _ _ 1 (by omega), zero1, (mk_two (e8 f) hU).2.1]
    split_ifs <;> rfl
  · have hl : f.leaf 1 < 16 := (dig4 (2 ^ j) f (r := 1) (by omega)).2.2
    rw [leaf_act, leaf_act, mk_leaf0 1 _ 1 (by omega) (by omega), Nat.zero_xor, show ∀ e, (mk 2 e).leaf 1 = e % 16 % 16 from fun e => mk_leaf 2 e 1 (by omega)]
    have := x8 ⟨f.leaf 1, hl⟩
    simp only at this
    split_ifs at this ⊢ <;> exact this
  · have h1 : View.owner (2 ^ j) f 1 = View.owner (2 ^ j) f' 1 := congrArg (fun x => x.1.val) h
    have h2 : (8 ≤ f.leaf 1) = (8 ≤ f'.leaf 1) := propext (decide_eq_decide.mp (congrArg (fun x => x.2) h))
    simp only [h1, h2] at h'
    exact act_inj _ (act_inj _ h')

theorem amet_half {H : ι → Selection} (ht : Zt t) {i : ι} (h1 : View.owner (2 ^ j) (H i) 1 = 0) (h2 : 8 ≤ (H i).leaf 1) : Amet (2 ^ j) t H 1 0 :=
  ⟨i, h1, (meets_top _ (ht.leaf 1) 0 h2).mpr rfl⟩

theorem stepE1 {q : Nat} (hj : 1 ≤ j) (ht : Zt t) :
    pb (fun H : Fin q → Selection => St (2 ^ j) t 32 2 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t 32 2 1 H) +
      q.descFactorial 7 / 512 ^ 7 * 1024 * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 32 2 1 H) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  let P (H : Fin q → Selection) : Prop := St (2 ^ j) t 32 2 0 H ∧ ¬ Amet (2 ^ j) t H 1 0
  let P' (H : Fin q → Selection) : Prop := Cv (2 ^ j) t (pr 32) (ao 2 0) (fun r d => r = 1 ∧ d = 0) no2 H
  have h1 : pb P ≤ (q.descFactorial 7 / 512 ^ 7 : ℚ) * pb P' := by
    have := slots_le (q := q) (k := 7) (fun _ => 512) (fun _ => mk 2) (fun y c => View.owner (2 ^ j) c 2 = 9 + y.val ∧ View.owner (2 ^ j) c 1 ≠ 0) P P' ?_ ?_ ?_ ?_
    · refine pb_of_cnt ?_
      rw [prod_const, card_univ, Fintype.card_fin] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact_mod_cast this
    · rintro H ⟨hH, hn⟩ y
      rcases hH.1 1 (by omega) 0 (by rw [roundL_lo (by omega)]; omega) with h | h | ⟨-, h⟩
      · exact h.elim
      · exact absurd h hn
      · have hy := y.2
        have h3 := (h (9 + y.val) (by rw [roundL_lo (by omega)]; omega) (by
          rw [roundL_lo (by omega)]; unfold blk agr; simp only [Nat.zero_div, Nat.sub_zero, Nat.zero_add, Nat.reduceSub, Nat.reducePow]; omega)).resolve_left id
        rw [if_pos ⟨by omega, by omega⟩] at h3
        obtain ⟨i, hi⟩ := op_iff.mp h3
        refine ⟨i, hi, fun h0 => hn (amet_half ht h0 ?_)⟩
        have := dig4 (2 ^ j) (H i) (r := 1) (by omega)
        simp only [Nat.reduceAdd] at this hi
        omega
    · intro y y' c h h'; exact Fin.ext (by have := h.1; have := h'.1; omega)
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => View.owner (2 ^ j) c 2) heq
      simp only [owner_act _ _ 2 (by omega), (mk_two he hU).2.2, (mk_two he' hU).2.2, h.1, h'.1] at this
      exact xor_cancel this
    · rintro H ⟨hH, -⟩ G hG
      refine Cv.keep (Rel := RelE) 3 hH (fun i => ?_) ?_ ?_
      · rcases hG i with h | ⟨y, e, h, he, h'⟩
        · rw [h]; exact Kp.refl _ _ _
        · rw [h']; exact kpE1 hj (by have := y.2; omega) he h.1 h.2
      · intro r hr hr' o hR _ _ x hx
        obtain ⟨hc, hx8⟩ := child3' (o := o) (by omega) hr' hx
        obtain ⟨-, -, r3, -⟩ := hR
        rw [hc]
        exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by have := r3 (by omega); omega⟩
      · intro r hr d hd hl ha x hx hbk
        have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
        have h16 := L16 r
        have hx0 := not_blk_zero hbk
        have h1 : r = 1 → x < 8 := fun h => by
          subst h; rw [roundL_lo (by omega)] at hbk
          exact blk_small (k := 1) (by by_contra h3; exact hl ⟨rfl, by omega⟩) hbk
        refine .inr ⟨⟨fun h => by omega, fun h => h1 (by omega), fun h => h8 (by omega), fun h => by have := h8 (by omega); omega⟩, ?_⟩
        by_cases h : r < 2
        · exact .inl ⟨by omega, fun h2 => by have := h1 h2.1; omega⟩
        · exact .inr (by omega)
  have h2 : pb P' ≤ (1024 : Nat) * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 32 2 1 H) := by
    refine fresh_le (K := 1024) _ (card_half1 hj) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun _ _ _ _ _ _ _ h => .inl h) (fun r d h => ?_) (fun r _ d _ h => ?_) (fun _ _ _ _ h => h.elim)
    · rcases h with h | h
      · exact .inl (.inl h)
      · exact .inr ⟨h.1, by omega⟩
    · rw [h.1, h.2]; exact ⟨hf.1, (meets_top _ (ht.leaf 1) 0 hf.2).mpr rfl⟩
  have h3 : pb (fun H : Fin q → Selection => St (2 ^ j) t 32 2 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t 32 2 1 H) + pb P := pb_or fun H hH => by
    by_cases h : Amet (2 ^ j) t H 1 0
    · refine .inl (St.mark hH fun r _ d _ ha => ?_)
      rcases ha with ha | ⟨rfl, ha⟩
      · exact .inl (.inl ha)
      · obtain rfl : d = 0 := by omega
        exact .inr h
    · exact .inr ⟨hH, h⟩
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ q.descFactorial 7 / 512 ^ 7)
  push_cast at h4
  linarith

end ShrincsGolfCandidate.CodeW.Fire

/-! # Firewall: round 0 (`CodeWFireR0.lean`, copy of `S2795/FireR0.lean`)

A sibling of round 0 has 16 children. At most three of them can rely on a full group, so 12 signatures with harmless owners remain.
With 64 round-0 owners the twin owner can open children of the target's owner; the two large levels are handled first. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW.Paired (Selection fields leaf_def digit_fix fresh fresh_eq fresh_l fresh_w fresh_u)
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Aim}

/-! ### The two large levels, from the twin owner -/

def RelT (b r o : Nat) : Prop := (r = 1 → o < 16 ∧ ¬ (b ≤ o ∧ o < 2 * b)) ∧ (r = 2 → o < 16) ∧ (r = 3 → o < 128)

theorem mk1_late {U e : Nat} (he : e < 1024) (hU : e / 16 < U) (r : Nat) (h : 4 ≤ r) (h' : r ≤ 14) : View.owner U (mk 1 e) r = 0 := by
  have := (mk_one he hU).2.2.2.2 (r - 4) (by omega)
  rwa [show 4 + (r - 4) = r by omega] at this

theorem kpT {b d y e : Nat} (hb : b = 8 ∧ d = 0 ∨ b = 4 ∧ d = 1) (hy : y < b) (he : e < 1024) (h0 : y % 4 = 0 → e % 16 = 0) {c : Selection}
    (h1 : View.owner (2 ^ 6) c 1 = b + y) (h2 : View.owner (2 ^ 6) c 0 = 32) :
    Kp (2 ^ 6) t (fun r d' => r = 0 ∧ d' = d) (RelT b) c (act (mk 1 e) c) := by
  obtain ⟨a0, a1, a2, a3, -⟩ := mk_one (U := 2 ^ 6) (e := e) he (by omega)
  have s1 := dig4 (2 ^ 6) c (r := 1) (by omega)
  have s2 := dig3 (2 ^ 6) c (r := 2) (by omega) (by omega)
  simp only [Nat.reduceAdd] at s1 s2
  have o4 : ∀ r, 4 ≤ r → r ≤ 14 → View.owner (2 ^ 6) (act (mk 1 e) c) r = View.owner (2 ^ 6) c r := fun r h h' => owner_same (by omega) (mk1_late he (by omega) r h h')
  have o3 : y % 4 = 0 → View.owner (2 ^ 6) (act (mk 1 e) c) 3 = View.owner (2 ^ 6) c 3 := fun h => owner_same (by omega) (by have := h0 h; omega)
  have lf : ∀ r, 1 ≤ r → r ≤ 14 → (act (mk 1 e) c).leaf r = c.leaf r := fun r h h' => leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d' hd _ h3 hme => ?_, fun h0 => by rw [o4 14 (by omega) le_rfl, h0], lf 14 (by omega) le_rfl, rfl⟩
  · obtain ⟨r1, r2, r3⟩ := hR
    by_cases hx : 4 ≤ r
    · rw [o4 r hx hr', ho]
    · have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · have := r1 rfl; omega
      · have := r2 rfl; omega
      · by_cases hy0 : y % 4 = 0
        · rw [o3 hy0, ho]
        · have := r3 rfl; omega
  · have : r = 0 ∨ 1 ≤ r := by omega
    rcases this with rfl | hr1
    · omega
    refine ⟨?_, (fixed_congr (lf r (by omega) (by omega)) rfl d').mpr hme⟩
    by_cases hx : 4 ≤ r
    · rw [o4 r hx (by omega), h3]
    · have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · omega
      · omega
      · by_cases hy0 : y % 4 = 0
        · rw [o3 hy0, h3]
        · omega

theorem meets_blk {r d : Nat} {f : Selection} (ht : Zt t) (h : blk (roundL r) d (f.leaf r)) : Fixed.test t.sz t.book r d t f := by
  unfold Fixed.test; rw [ht.leaf]; exact ⟨h.1, .inl h.2⟩

theorem blk_of {b d x : Nat} (hb : b = 8 ∧ d = 0 ∨ b = 4 ∧ d = 1) (h : b ≤ x) (h' : x < 2 * b) : blk 4 d x := by
  unfold blk agr
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Nat.zero_div, Nat.sub_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] <;> omega
theorem of_blk {b d x : Nat} (hb : b = 8 ∧ d = 0 ∨ b = 4 ∧ d = 1) (h : blk 4 d x) : b ≤ x ∧ x < 2 * b := by
  have h1 := blk_lt h; have h2 := blk_ge h
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Nat.sub_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at h1 h2 <;> omega

/-- The target's owner of round 0 with a leaf in the given block. -/
def half0 (b : Nat) (f : Selection) : Prop := View.owner (2 ^ 6) f 0 = 0 ∧ b ≤ f.leaf 0 ∧ f.leaf 0 < 2 * b

theorem card_half0 {b : Nat} (hb : b = 8 ∨ b = 4) : Fintype.card Selection ≤ 64 * (16 / b) * gc (half0 b) := by
  have hl : ∀ f : Selection, f.leaf 0 < 16 := fun f => (dig4 1 f (r := 0) (by omega)).2.2
  have hl' : ∀ f : Selection, f.leaf 0 = (f.lf 0).val := fun f => rfl
  let g (f : Selection) : Selection := fresh 0 (Function.update f.lf 0 ⟨f.leaf 0 % b + b, show _ < 16 by rcases hb with rfl | rfl <;> omega⟩) f.wd
  have hg : ∀ f, (g f).leaf 0 = f.leaf 0 % b + b := fun f => by
    rw [hl']; simp only [g, fresh_l, Function.update_self]
  refine card_fresh (D := Fin 64 × Fin (16 / b)) (64 * (16 / b)) (by simp) (half0 b) g
    (fun f => (f.u, ⟨f.leaf 0 / b, by have := hl f; rcases hb with rfl | rfl <;> omega⟩)) (fun f => ⟨rfl, ?_⟩) (fun f f' h h' => ?_)
  · rw [hg]; rcases hb with rfl | rfl <;> omega
  · have h1 : f.u = f'.u := congrArg (fun x => x.1) h
    have h2 : f.leaf 0 / b = f'.leaf 0 / b := congrArg (fun x => x.2.val) h
    have h3 : f.leaf 0 % b + b = f'.leaf 0 % b + b := by rw [← hg, ← hg, h']
    have h4 : f.lf 0 = f'.lf 0 := Fin.ext (by rw [← hl', ← hl']; rcases hb with rfl | rfl <;> omega)
    have h5 := congrArg Selection.lf h'
    have h6 : (g f).wd = (g f').wd := congrArg Selection.wd h'
    simp only [g,fresh_w] at h6
    have h7 : f.lf = f'.lf := funext fun r => by
      by_cases hr : r = 0
      · subst hr; exact h4
      · have := congrFun h5 r
        simp only [g, fresh_l, Function.update_of_ne hr] at this; exact this
    exact fields h1 h7 h6

/-- Price of one large level of round 0: only with 64 owners. -/
def priceT (j q b : Nat) : ℚ := if j = 6 then q.descFactorial b / (64 ^ (b / 4) * 1024 ^ (b - b / 4)) * (64 * (16 / b : Nat)) else 0

theorem stepT {q b d : Nat} (hj : j ≤ 6) (ht : Zt t) (hb : b = 8 ∧ d = 0 ∨ b = 4 ∧ d = 1) :
    pb (fun H : Fin q → Selection => St (2 ^ j) t 16 d 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t 16 (d + 1) 0 H) +
      priceT j q b * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 16 (d + 1) 0 H) := by
  have opn : ∀ H : Fin q → Selection, St (2 ^ j) t 16 d 0 H → ¬ Amet (2 ^ j) t H 0 d → ∀ y < b, ∃ i, View.owner (2 ^ j) (H i) 1 = b + y ∧ View.owner (2 ^ j) (H i) 0 ≠ 0 := by
    intro H hH hn y hy
    have hL := roundL_lo (r := 0) (by omega)
    rcases hH.1 0 (by omega) d (by rw [hL]; omega) with h | h | ⟨-, h⟩
    · exact h.elim
    · exact absurd h hn
    · have h3 := (h (b + y) (by rw [hL]; omega) (by rw [hL]; exact blk_of hb (by omega) (by omega))).resolve_left id
      rw [if_pos ⟨by omega, by omega⟩] at h3
      obtain ⟨i, hi⟩ := op_iff.mp h3
      refine ⟨i, hi, fun h0 => hn ⟨i, h0, meets_blk ht ?_⟩⟩
      have := dig4 (2 ^ j) (H i) (r := 0) (by omega)
      simp only [Nat.zero_add] at this hi
      rw [hL]; exact blk_of hb (by omega) (by omega)
  have mark : ∀ H : Fin q → Selection, St (2 ^ j) t 16 d 0 H → Amet (2 ^ j) t H 0 d → St (2 ^ j) t 16 (d + 1) 0 H := fun H hH h =>
    St.mark hH fun r _ d' _ ha => by
      rcases ha with ⟨rfl, ha⟩ | ha
      · by_cases h3 : d' = d
        · subst h3; exact .inr h
        · exact .inl (.inl ⟨rfl, by omega⟩)
      · omega
  have low : ∀ (H : Fin q → Selection) i y, y < b → View.owner (2 ^ j) (H i) 1 = b + y → View.owner (2 ^ j) (H i) 0 ≠ 0 → j = 6 ∧ View.owner (2 ^ j) (H i) 0 = 32 := by
    intro H i y hy h h'
    have := dig4 (2 ^ j) (H i) (r := 0) (by omega)
    simp only [Nat.zero_add] at this
    have hlt : View.owner (2 ^ j) (H i) 0 < 2 ^ j := Nat.mod_lt _ (by positivity)
    by_cases h6 : j = 6
    · subst h6; exact ⟨rfl, by omega⟩
    · have : 2 ^ j ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  by_cases h6 : j = 6
  swap
  · rw [priceT, if_neg h6, zero_mul, add_zero]
    refine pb_mono fun H hH => ?_
    by_contra h
    obtain ⟨i, h1, h2⟩ := opn H hH (fun ha => h (mark H hH ha)) 0 (by omega)
    exact h6 (low H i 0 (by omega) h1 h2).1
  subst h6
  rw [priceT, if_pos rfl]
  let P (H : Fin q → Selection) : Prop := St (2 ^ 6) t 16 d 0 H ∧ ¬ Amet (2 ^ 6) t H 0 d
  let P' (H : Fin q → Selection) : Prop := Cv (2 ^ 6) t (pr 16) (ao d 0) (fun r d' => r = 0 ∧ d' = d) no2 H
  have h1 : pb P ≤ (q.descFactorial b / (64 ^ (b / 4) * 1024 ^ (b - b / 4)) : ℚ) * pb P' := by
    have := slots_le (q := q) (k := b) (fun y => if y.val % 4 = 0 then 64 else 1024) (fun y e => mk 1 (if y.val % 4 = 0 then 16 * e else e))
      (fun y c => View.owner (2 ^ 6) c 1 = b + y.val ∧ View.owner (2 ^ 6) c 0 = 32) P P' ?_ ?_ ?_ ?_
    · refine pb_of_cnt ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) this
      congr 1
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Fin.prod_univ_succ] <;> norm_num
    · rintro H ⟨hH, hn⟩ y
      obtain ⟨i, h1, h2⟩ := opn H hH hn y.val y.2
      exact ⟨i, h1, (low H i y.val y.2 h1 h2).2⟩
    · intro y y' c h h'; exact Fin.ext (by have := h.1; have := h'.1; omega)
    · intro y c c' e e' h h' he he' heq
      have h0 := congrArg (fun c => View.owner (2 ^ 6) c 0) heq
      have h1 := congrArg (fun c => View.owner (2 ^ 6) c 1) heq
      simp only [owner_act _ _ 0 (by omega), owner_act _ _ 1 (by omega), h.1, h.2, h'.1, h'.2] at h0 h1
      have a := xor_cancel h0; have b := xor_cancel h1
      split_ifs at he he' a b
      · rw [(mk_one (by omega) (by omega)).1, (mk_one (by omega) (by omega)).1] at a; omega
      · rw [(mk_one (by omega) (by omega)).1, (mk_one (by omega) (by omega)).1] at a
        rw [(mk_one (by omega) (by omega)).2.1, (mk_one (by omega) (by omega)).2.1] at b; omega
    · rintro H ⟨hH, -⟩ G hG
      refine Cv.keep (Rel := RelT b) 2 hH (fun i => ?_) ?_ ?_
      · rcases hG i with h | ⟨y, e, h, he, h'⟩
        · rw [h]; exact Kp.refl _ _ _
        · rw [h']
          by_cases hy : y.val % 4 = 0
          · rw [if_pos hy] at he ⊢
            exact kpT hb y.2 (by omega) (fun _ => by omega) h.1 h.2
          · rw [if_neg hy] at he ⊢
            exact kpT hb y.2 he (fun h => absurd h hy) h.1 h.2
      · intro r hr hr' o hR _ _ x hx
        obtain ⟨hc, hx8⟩ := child3' (o := o) (by omega) hr' hx
        obtain ⟨-, r2, -⟩ := hR
        rw [hc]
        exact ⟨fun h => by omega, fun h => by omega, fun h => by have := r2 (by omega); omega⟩
      · intro r hr d' hd hl ha x hx hbk
        have h16 := L16 r
        refine .inr ⟨⟨fun h => ⟨by omega, fun hx2 => ?_⟩, fun h => by omega, fun h => by omega⟩, ?_⟩
        · obtain rfl : r = 0 := by omega
          rw [roundL_lo (by omega)] at hbk hd
          have e1 := blk_lt hbk; have e2 := blk_ge hbk
          refine hl ⟨rfl, ?_⟩
          interval_cases d' <;> simp only [Nat.sub_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at e1 e2 <;> omega
        · by_cases h : r < 1
          · exact .inl ⟨by omega, by omega⟩
          · exact .inr (by omega)
  have h2 : pb P' ≤ (64 * (16 / b) : Nat) * pb (fun H : Fin (q + 1) → Selection => St (2 ^ 6) t 16 (d + 1) 0 H) := by
    refine fresh_le _ (card_half0 (by omega)) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun _ _ _ _ _ _ _ h => .inl h) (fun r d' h => ?_) (fun r _ d' _ h => ?_) (fun _ _ _ _ h => h.elim)
    · rcases h with ⟨h, h3⟩ | h
      · by_cases h4 : d' = d
        · exact .inr ⟨h, h4⟩
        · exact .inl (.inl ⟨h, by omega⟩)
      · omega
    · rw [h.1, h.2]; exact ⟨hf.1, meets_blk ht (by rw [roundL_lo (by omega)]; exact blk_of hb hf.2.1 hf.2.2)⟩
  have h3 : pb (fun H : Fin q → Selection => St (2 ^ 6) t 16 d 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ 6) t 16 (d + 1) 0 H) + pb P := pb_or fun H hH => by
    by_cases h : Amet (2 ^ 6) t H 0 d
    · exact .inl (mark H hH h)
    · exact .inr ⟨hH, h⟩
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ q.descFactorial b / (64 ^ (b / 4) * 1024 ^ (b - b / 4)))
  rw [Nat.cast_mul, Nat.cast_ofNat] at h4
  rw [mul_assoc]
  exact h3.trans (add_le_add le_rfl (h1.trans h4))

/-! ### Siblings of round 0 -/

def Rel0 (B : Nat) (Y : Finset Nat) (r o : Nat) : Prop :=
  (r = 1 → o < 16 ∧ o ≠ B) ∧ (r = 2 → o < 256 ∧ o / 16 ≠ B) ∧ (r = 3 → ∀ y ∈ Y, o / 8 ≠ 16 * (B % 4) + y)

theorem kp0 {B y e : Nat} {Y : Finset Nat} (hj : 1 ≤ j) (hB : 0 < B ∧ B < 16) (hy : y ∈ Y) (hy' : 0 < y ∧ y < 16) (he : e < 32) {c : Selection}
    (h1 : View.owner (2 ^ j) c 2 = 16 * B + y) (h2 : View.owner (2 ^ j) c 1 ≠ B) : Kp (2 ^ j) t no2 (Rel0 B Y) c (act (mk 1 e) c) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have s0 := dig4 (2 ^ j) c (r := 0) (by omega)
  have s1 := dig4 (2 ^ j) c (r := 1) (by omega)
  have s2 := dig3 (2 ^ j) c (r := 2) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2
  have o4 : ∀ r, 4 ≤ r → r ≤ 14 → View.owner (2 ^ j) (act (mk 1 e) c) r = View.owner (2 ^ j) c r := fun r h h' =>
    owner_same (by omega) (mk1_late (by omega) (by omega) r h h')
  have lf : ∀ r, 1 ≤ r → r ≤ 14 → (act (mk 1 e) c).leaf r = c.leaf r := fun r h h' => leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d' hd _ h3 hme => ?_, fun h0 => by rw [o4 14 (by omega) le_rfl, h0], lf 14 (by omega) le_rfl, rfl⟩
  · obtain ⟨r1, r2, r3⟩ := hR
    by_cases hx : 4 ≤ r
    · rw [o4 r hx hr', ho]
    · exfalso
      have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · have := r1 rfl; omega
      · have := r2 rfl; omega
      · have := r3 rfl y hy; omega
  · by_cases hx : 4 ≤ r
    · rw [o4 r hx (by omega)]; exact ⟨h3, (fixed_congr (lf r (by omega) (by omega)) rfl d').mpr hme⟩
    · exfalso
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega

/-- Owner `x < 16` in round 1. -/
theorem card_owner1 (j x : Nat) (hx : x < 16) : Fintype.card Selection ≤ 512 * gc fun f => View.owner (2 ^ j) f 1 = x := by
  have lt : ∀ f : Selection, View.owner (2 ^ j) f 1 ^^^ x < 512 := fun f => Nat.xor_lt_two_pow (n := 9) (owner_lt _ f (by omega)) (by omega)
  have lt' : ∀ f : Selection, (View.owner (2 ^ j) f 1 ^^^ x) / 16 < 2 ^ j := fun f => by
    have : (View.owner (2 ^ j) f 1 ^^^ x) / 2 ^ 4 = View.owner (2 ^ j) f 1 / 2 ^ 4 ^^^ x / 2 ^ 4 := Nat.xor_div_two_pow
    rw [Nat.div_eq_of_lt (show x < 2 ^ 4 from hx), Nat.xor_zero] at this
    rw [show 16 = 2 ^ 4 from rfl, this]; exact o1_lt j f
  refine card_fresh (D := Fin 512) 512 (Fintype.card_fin _) (fun f => View.owner (2 ^ j) f 1 = x) (fun f => act (mk 1 (View.owner (2 ^ j) f 1 ^^^ x)) f)
    (fun f => ⟨View.owner (2 ^ j) f 1, owner_lt _ f (by omega)⟩) (fun f => ?_) (fun f f' h h' => ?_)
  · rw [owner_act _ _ 1 (by omega), (mk_one (by have := lt f; omega) (lt' f)).2.1, Nat.mod_eq_of_lt (lt f), Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [Fin.mk.injEq] at h; rw [h] at h'; exact act_inj _ h'

theorem step0 {q B : Nat} (hj : 1 ≤ j) (hB : 0 < B ∧ B < 16) {b : ℚ}
    (hb : ∀ n : Fin 12 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 32 8 (n y) ≤ b) :
    pb (fun H : Fin q → Selection => St (2 ^ j) t B 0 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t (B + 1) 0 0 H) +
      f4b q + 455 * b * 512 * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t (B + 1) 0 0 H) := by
  let Bad (H : Fin q → Selection) : Prop := St (2 ^ j) t B 0 0 H ∧ ¬ F4 (2 ^ j) (Set.range H) ∧
    ¬ View.opened (2 ^ j) (Set.range H) 1 B ∧ View.known (2 ^ j) (Set.range H) 1 B
  let P (Y : Finset Nat) (H : Fin q → Selection) : Prop := Bad H ∧ ∀ y ∈ Y, ¬ full (2 ^ j) (Set.range H) 3 (16 * (B % 4) + y)
  let HS (r x : Nat) : Prop := r = 0 ∧ x = B
  let P' (H : Fin q → Selection) : Prop := Cv (2 ^ j) t (pr B) (ao 0 0) no2 HS H
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have h0 : 0 ≤ b := (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (hb (fun _ => 0) (by simp))
  have pick : ∀ H, Bad H → ∃ Y ∈ powersetCard 12 (Icc 1 15), P Y H := fun H hH => by
    let J := (Icc 1 15).filter fun y => full (2 ^ j) (Set.range H) 3 (16 * (B % 4) + y)
    have hJ : J.card ≤ 3 := full_lt (g := 0) (g' := 0) (not_f4 hH.2.1 (r := 3) (by omega) (by omega)) J (fun y => 16 * (B % 4) + y)
      (fun x _ y _ h => by simp only at h; omega) fun y hy => by
        have := mem_Icc.mp (mem_filter.mp hy).1
        exact ⟨by omega, (mem_filter.mp hy).2⟩
    have h1 := card_filter_add_card_filter_not (s := Icc 1 15) (fun y => full (2 ^ j) (Set.range H) 3 (16 * (B % 4) + y))
    rw [Nat.card_Icc] at h1
    obtain ⟨Y, hY, hc⟩ := exists_subset_card_eq (show 12 ≤ ((Icc 1 15).filter fun y => ¬ full (2 ^ j) (Set.range H) 3 (16 * (B % 4) + y)).card by
      have : ((Icc 1 15).filter fun y => full (2 ^ j) (Set.range H) 3 (16 * (B % 4) + y)).card ≤ 3 := hJ
      omega)
    exact ⟨Y, mem_powersetCard.mpr ⟨fun y hy => (mem_filter.mp (hY hy)).1, hc⟩, hH, fun y hy => (mem_filter.mp (hY hy)).2⟩
  have h1 : ∀ Y ∈ powersetCard 12 (Icc 1 15), pb (P Y) ≤ b * pb P' := fun Y hY => by
    obtain ⟨hY1, hY2⟩ := mem_powersetCard.mp hY
    let lab := Y.orderEmbOfFin hY2
    have hlab : ∀ y, lab y ∈ Y ∧ 0 < lab y ∧ lab y < 16 := fun y => by
      have h : lab y ∈ Y := Y.orderEmbOfFin_mem hY2 y
      have := mem_Icc.mp (hY1 h)
      exact ⟨h, by omega, by omega⟩
    refine pb_of_cnt (classes_le 1 32 8 (by decide) (by decide) lab lab.injective (fun c => c.leaf 1)
      (fun _ => true) (fun _ => false) (fun y c => View.owner (2 ^ j) c 2 = 16 * B + lab y ∧ View.owner (2 ^ j) c 1 ≠ B)
      (fun _ _ => False) (P Y) P' b ?_ ?_ ?_ (fun _ _ _ _ _ h => h.elim) ?_ hb)
    · rintro H ⟨hH, hn⟩ y
      obtain ⟨hy, hy1, hy2⟩ := hlab y
      have h := ((known_iff _ (by omega) _).mp hH.2.2.2).resolve_left hH.2.2.1 (lab y) (by rw [roundL_lo (by omega)]; exact hy2)
      rw [show child 1 B (lab y) = 16 * B + lab y by unfold child; rw [roundL_lo (by omega)]; omega] at h
      have ho : View.opened (2 ^ j) (Set.range H) 2 (16 * B + lab y) := by
        by_contra ho
        have := full_of (by omega) (by omega) h ho
        rw [show (16 * B + lab y) % 64 = 16 * (B % 4) + lab y by omega] at this
        exact hn _ hy this
      obtain ⟨i, hi⟩ := op_iff.mp ho
      have := dig4 (2 ^ j) (H i) (r := 1) (by omega)
      simp only [Nat.reduceAdd] at this
      exact .inl ⟨rfl, i, by omega, hi, fun h => hH.2.2.1 (op_iff.mpr ⟨i, h⟩)⟩
    · intro y c e _; exact leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => View.owner (2 ^ j) c 2) heq
      simp only [owner_act _ _ 2 (by omega), h.1, h'.1] at this
      have := xor_cancel this
      rw [(mk_one (by omega) (by omega)).2.2.1, (mk_one (by omega) (by omega)).2.2.1] at this
      omega
    · rintro H ⟨hH, hn⟩ e he
      refine Cv.keep (Rel := Rel0 B Y) 1 hH.1 (fun i => ?_) ?_ ?_
      · rcases he i with h | ⟨y, -, ⟨h, h'⟩ | ⟨h, -⟩⟩
        · rw [h, mk_zero]; exact Kp.refl _ _ _
        · exact kp0 hj hB (hlab y).1 (hlab y).2 h' h.1 h.2
        · exact h.elim
      · intro r hr hr' o hR ho hk x hx
        obtain ⟨r1, r2, -⟩ := hR
        rcases Nat.eq_or_lt_of_le hr with rfl | hr2
        · rw [roundL_lo (by omega)] at hx
          have := r1 rfl
          rw [show child 1 o x = 16 * o + x by unfold child; rw [roundL_lo (by omega)]; omega]
          exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
        · obtain ⟨hc, hx8⟩ := child3' (o := o) hr2 hr' hx
          rw [hc]
          refine ⟨fun h => by omega, fun h => by omega, fun h y hy h4 => hn y hy ?_⟩
          obtain rfl : r = 2 := by omega
          have := full_of (by omega) (by omega) hk ho
          rwa [← h4, show (8 * (o % 64) + x) / 8 = o % 64 by omega]
      · intro r hr d hd _ ha x hx hbk
        have h16 := L16 r
        by_cases hBx : r = 0 ∧ x = B
        · exact .inl hBx
        refine .inr ⟨⟨fun h => by omega, fun h => by omega, fun h y hy => ?_⟩, .inr (by omega)⟩
        have := mem_Icc.mp (hY1 hy)
        have h8 : x < 8 := by rwa [roundL_mid (by omega) hr] at hx
        omega
  have h2 : pb P' ≤ (512 : Nat) * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t (B + 1) 0 0 H) := by
    refine fresh_le (K := 512) _ (card_owner1 j B (by omega)) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun r _ _ _ _ x hx h => ?_) (fun r d h => .inl h) (fun _ _ _ _ h => h.elim) (fun r _ x _ h => by rw [h.1, h.2]; exact hf)
    by_cases hp : pr B r x
    · exact .inl hp
    · refine .inr ?_
      have : 16 * r + x = B := by
        by_contra h5; exact hp ⟨by have := h.1; omega, h.2⟩
      exact ⟨by omega, by omega⟩
  have tot : pb Bad ≤ 455 * (b * pb P') := by
    refine (pb_union _ P pick).trans ((sum_le_sum h1).trans (le_of_eq ?_))
    rw [sum_const, card_powersetCard, Nat.card_Icc, nsmul_eq_mul, show Nat.choose (15 + 1 - 1) 12 = 455 by decide +kernel]; norm_num
  calc _ ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t (B + 1) 0 0 H ∨ F4 (2 ^ j) (Set.range H)) + pb Bad := pb_or fun H hH => by
        by_cases hF : F4 (2 ^ j) (Set.range H)
        · exact .inl (.inr hF)
        by_cases ho : View.known (2 ^ j) (Set.range H) 1 B ∧ ¬ View.opened (2 ^ j) (Set.range H) 1 B
        · exact .inr ⟨hH, hF, ho.2, ho.1⟩
        · exact .inl (.inl (St.next (m := 0) (B := B) hH (by omega) (by omega) (by omega) fun hk => by by_contra h; exact ho ⟨hk, h⟩))
    _ ≤ _ := by
        have a := pb_or (q := q) (P := fun H : Fin q → Selection => St (2 ^ j) t (B + 1) 0 0 H ∨ F4 (2 ^ j) (Set.range H)) (fun H h => h)
        have c := f4_le j q
        have d := mul_le_mul_of_nonneg_left h2 h0
        push_cast at d
        linarith

end ShrincsGolfCandidate.CodeW.Fire

/-! # Firewall: the target's own owners (`CodeWFireD.lean`, copy of `S2795/FireD.lean`)

After the siblings, direct coverage also asks that in every round the target's owner or the next one is opened. If both are unopened,
7 siblings in each of the two rounds are opened: shift these 14 signatures and add one that agrees with the target in both rounds. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW.Paired (Selection fields leaf_def digit_fix fresh fresh_eq fresh_l fresh_w fresh_u)
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Aim}

def RelD (M r o : Nat) : Prop := o < 8 ∧ (r = 1 → o < 4) ∧ r ≠ M + 1

theorem kpD {M x e : Nat} (ht : Zt t) (hM : 2 ≤ M) (hM' : M ≤ 13) (hx : 0 < x ∧ x < 8) (he : e < 512) {c : Selection}
    (h1 : View.owner (2 ^ j) c (M + 1) = x) (h2 : View.owner (2 ^ j) c M ≠ 0) : Kp (2 ^ j) t (fun r _ => r = M) (RelD M) c (act (mk (M + 1) e) c) := by
  obtain ⟨a0, a1, a2, a3⟩ := mk_gen (U := 2 ^ j) (R := M + 1) (e := e) he (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := mk_late (U := 2 ^ j) (R := M + 1) (e := e) (by omega) a3
  have s0 := dig3 (2 ^ j) c (r := M) (by omega) (by omega)
  have s1 : M + 1 < 14 → View.owner (2 ^ j) c (M + 2) / 8 = View.owner (2 ^ j) c (M + 1) % 64 ∧ _ := fun h => dig3 (2 ^ j) c (r := M + 1) (by omega) h
  have s2 : M + 2 < 14 → View.owner (2 ^ j) c (M + 3) / 8 = View.owner (2 ^ j) c (M + 2) % 64 ∧ _ := fun h => dig3 (2 ^ j) c (r := M + 2) (by omega) h
  have ow : ∀ r ≤ 14, r + 2 ≤ M ∨ M + 4 ≤ r → View.owner (2 ^ j) (act (mk (M + 1) e) c) r = View.owner (2 ^ j) c r := fun r hr h => by
    refine owner_same (by omega) ?_
    rcases h with h | h
    · exact a0 r (by omega)
    · have := b3 (r - (M + 4)) (by omega)
      rwa [show M + 1 + 3 + (r - (M + 4)) = r by omega] at this
  have lf : ∀ r ≤ 14, r + 3 ≤ M ∨ M + 1 ≤ r → (act (mk (M + 1) e) c).leaf r = c.leaf r := fun r hr h => leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
  -- the View.owner one round earlier
  have prev : View.owner (2 ^ j) c (M - 1) < 16 → (M = 2 ∧ View.owner (2 ^ j) c 1 % 4 = 0 ∧ View.owner (2 ^ j) c 1 ≠ 0) ∨ (3 ≤ M ∧ View.owner (2 ^ j) c (M - 1) = 8) := fun h => by
    rcases Nat.eq_or_lt_of_le hM with rfl | h3
    · have := dig4 (2 ^ j) c (r := 1) (by omega)
      simp only [Nat.reduceAdd, Nat.reduceSub] at this h s0 h1
      exact .inl ⟨rfl, by omega, by omega⟩
    · have := dig3 (2 ^ j) c (r := M - 1) (by omega) (by omega)
      rw [show M - 1 + 1 = M by omega] at this
      exact .inr ⟨h3, by omega⟩
  -- no relevant View.owner in the rounds that move
  have mid : ∀ r, 1 ≤ r → r ≤ 14 → M < r + 2 → r < M + 4 → RelD M r (View.owner (2 ^ j) c r) → False := fun r hr hr' h3 h4 hR => by
    obtain ⟨r1, r2, r3⟩ := hR
    have : r = M - 1 ∨ r = M ∨ r = M + 2 ∨ r = M + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rcases prev (by omega) with ⟨rfl, h5, h6⟩ | ⟨h5, h6⟩
      · have := r2 rfl; simp only [Nat.reduceSub] at this; omega
      · omega
    · omega
    · have := s1 (by omega); omega
    · have := s1 (by omega); have := s2 (by omega); omega
  have zero : ∀ r, 1 ≤ r → r ≤ 14 → M < r + 2 → r < M + 4 → View.owner (2 ^ j) c r ≠ 0 := fun r hr hr' h3 h4 h => by
    by_cases h5 : r = M + 1
    · subst h5; omega
    · exact mid r hr hr' h3 h4 ⟨by omega, fun _ => by omega, h5⟩
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd hl h0 hme => ?_, fun h0 => ?_, lf 14 le_rfl (by omega), rfl⟩
  · by_cases h : r + 2 ≤ M ∨ M + 4 ≤ r
    · rw [ow r hr' h, ho]
    · subst ho; exact (mid r hr hr' (by omega) (by omega) hR).elim
  · by_cases h : r + 2 ≤ M ∨ M + 4 ≤ r
    swap
    · exact (zero r (by omega) (by omega) (by omega) (by omega) h0).elim
    refine ⟨by rw [ow r (by omega) h, h0], ?_⟩
    by_cases h' : r + 3 ≤ M ∨ M + 1 ≤ r
    · exact (fixed_congr (lf r (by omega) h') rfl d).mpr hme
    obtain rfl : M = r + 2 := by omega
    -- round `M - 2`: the leaf stays in its block
    have hlt := leaf_lt c r
    have h16 := L16 r
    have hnext : View.owner (2 ^ j) c (r + 1) = c.leaf r := by rw [owner_succ _ _ (by omega), h0, child0 _ _ hlt]
    have e1 := fun e => mk_leaf (r + 2 + 1) e r (by omega)
    simp only [show ¬ r + 1 = r + 2 + 1 by omega, show ¬ r + 2 = r + 2 + 1 by omega, if_false, if_true, roundL_mid (r := r + 2) (by omega) (by omega)] at e1
    rcases prev (by rw [show r + 2 - 1 = r + 1 by omega, hnext]; omega) with ⟨h5, h6, h7⟩ | ⟨h5, h6⟩
    · obtain rfl : r = 0 := by omega
      simp only [Nat.zero_add] at hnext e1 h6 h7 ⊢
      rw [hnext] at h6 h7
      rw [roundL_lo (r := 0) (by omega), roundL_lo (r := 1) (by omega)] at e1
      rw [roundL_lo (by omega)] at hd hlt
      have e2 : (act (mk 3 e) c).leaf 0 = e / 128 ^^^ c.leaf 0 := by
        rw [leaf_act, e1, show 2 ^ (4 + 3) = 128 from rfl, show 2 ^ 4 = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
      have k := agr_shift (c.leaf 0) hlt h6 h7 (e / 128) (by omega)
      unfold Fixed.test at hme ⊢
      rw [roundL_lo (by omega), ht.leaf, fixed_act] at *
      rw [e2, k d (by omega), k (d + 1) (by omega)]
      exact hme
    · rw [show r + 2 - 1 = r + 1 by omega, hnext] at h6
      obtain rfl : r = 1 := by
        by_contra h8
        rw [roundL_mid (by omega) (by omega)] at hlt; omega
      simp only [Nat.reduceAdd] at e1 ⊢
      rw [roundL_lo (r := 1) (by omega), roundL_mid (r := 2) (by omega) (by omega)] at e1
      have e2 : (act (mk 4 e) c).leaf 1 = e / 64 ^^^ 8 := by
        rw [leaf_act, e1, h6, show 2 ^ (3 + 3) = 64 from rfl, show 2 ^ 4 = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
      have x8 : ∀ y : Fin 8, 8 ≤ y.val ^^^ 8 := by decide +kernel
      exact (meets_top _ (ht.leaf 1) d (by rw [e2]; exact x8 ⟨e / 64, by omega⟩)).mpr ((meets_top _ (ht.leaf 1) d (by omega)).mp hme)
  · by_cases h : 14 + 2 ≤ M ∨ M + 4 ≤ 14
    · rw [ow 14 le_rfl h, h0]
    · exact (zero 14 (by omega) le_rfl (by omega) (by omega) h0).elim

/-- All siblings processed, and the clause on own owners for rounds 2 to `k - 1`. -/
def SD (U : Nat) (t : Aim) (k : Nat) (H : ι → Selection) : Prop := St U t 208 2 1 H ∧
  ∀ r, 2 ≤ r → r < k → View.opened U (Set.range H) r 0 ∨ View.opened U (Set.range H) (r + 1) 0

/-- The digits of round `r` agree. Several ranks of a middle round stand for one word. -/
def sameW (t f : Selection) (r : Nat) : Prop := Paired.fixed 0 0 f r = Paired.fixed 0 0 t r

theorem meets_sameW {r d : Nat} {f : Selection} (ht : Zt t) (hl : f.leaf r = 0) (hw : sameW t f r) (hr : r ≠ 1) : Fixed.test t.sz t.book r d t f := by
  refine ⟨by rw [ht.leaf, hl]; rfl, .inr (le_of_eq ?_)⟩
  have e (c : Selection) : Fixed.digit t.sz t.book c r d = c.digit r d := by
    rw [digit_fix]
    simp only [Fixed.digit, Paired.fixed, wordsAt,if_neg hr]
  unfold sameW at hw
  rw [e,e,digit_fix,digit_fix,hw]

/-- Agreement with the target in rounds `m` and `m + 1`: same word, not same rank. -/
def same2 (j m : Nat) (t f : Selection) : Prop := View.owner (2 ^ j) f m = 0 ∧ f.leaf m = 0 ∧ f.leaf (m + 1) = 0 ∧ sameW t f m ∧ sameW t f (m + 1)

theorem owner_congr {U : Nat} {c c' : Selection} (hu : c.u = c'.u) : ∀ m ≤ 15, (∀ r < m, c.leaf r = c'.leaf r) → View.owner U c m = View.owner U c' m
  | 0, _, _ => by rw [owner_zero, owner_zero, hu]
  | m + 1, hm, h => by rw [owner_succ _ _ hm, owner_succ _ _ hm, owner_congr hu m (by omega) fun r hr => h r (by omega), h m (by omega)]

theorem card_same2 (hj : 1 ≤ j) (m : Nat) (t : Selection) (hm : 2 ≤ m) (hm' : m ≤ 12) :
    Fintype.card Selection ≤ 512 * (8 * 8 * (128 * 128)) * gc (same2 j m t) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have hmk : ∀ e < 512, View.owner (2 ^ j) (mk m e) m = e := fun e he => by
    rcases Nat.eq_or_lt_of_le hm with rfl | h3
    · exact (mk_two he hU).2.2
    · exact (mk_gen he h3 (by omega)).2.2.2
  let c (f : Selection) : Selection := act (mk m (View.owner (2 ^ j) f m)) f
  let g (f : Selection) : Selection := fresh (c f).u
    (fun r => if r.val = m ∨ r.val = m + 1 then 0 else (c f).lf r)
    (Paired.edit m t f)
  have gs : ∀ f r, r = m ∨ r = m + 1 → sameW t (g f) r := fun f r h =>
    Paired.edited m hm hm' t f _ _ r h
  have gl : ∀ f r, (g f).leaf r = if r = m ∨ r = m + 1 then 0 else (c f).leaf r := fun f r => by
    rw [leaf_def,leaf_def]
    by_cases hr : r < 15
    · simp only [dif_pos hr,g,fresh_l]; split_ifs <;> rfl
    · simp only [dif_neg hr,ite_self]
  refine card_fresh (D := Fin 512 × (Fin 8 × Fin 8) × (Fin 64 × Fin 64 × Fin 2 × Fin 2)) _ (by simp [Fintype.card_prod, Fintype.card_fin]) (same2 j m t) g
    (fun f => (⟨View.owner (2 ^ j) f m, owner_lt _ f (by omega)⟩, (⟨f.leaf m, (dig3 (2 ^ j) f hm (by omega)).2.2⟩, ⟨f.leaf (m + 1), (dig3 (2 ^ j) f (r := m + 1) (by omega) (by omega)).2.2⟩),
      Paired.lost m f))
    (fun f => ⟨?_, ?_, ?_, gs f m (.inl rfl), gs f (m + 1) (.inr rfl)⟩) (fun f f' h h' => ?_)
  · rw [owner_congr (c := g f) (c' := c f) rfl m (by omega) fun r hr => (gl f r).trans (if_neg (by omega))]
    simp only [c]
    rw [owner_act _ _ m (by omega), hmk _ (owner_lt _ f (by omega)), Nat.xor_self]
  · rw [gl, if_pos (.inl rfl)]
  · rw [gl, if_pos (.inr rfl)]
  · have k1 : View.owner (2 ^ j) f m = View.owner (2 ^ j) f' m := congrArg (fun x => x.1.val) h
    have k2 : f.leaf m = f'.leaf m := congrArg (fun x => x.2.1.1.val) h
    have k3 : f.leaf (m + 1) = f'.leaf (m + 1) := congrArg (fun x => x.2.1.2.val) h
    have lv : ∀ (f : Selection) (r : Fin 15), f.leaf r.val = (f.lf r).val := fun f r => by rw [leaf_def,dif_pos r.2]
    have key : c f = c f' := by
      simp only [g, fresh_eq] at h'
      have e1 : (c f).u = (c f').u := h'.1
      have e2 : (c f).lf = (c f').lf := funext fun r => by
        by_cases hr : r.val = m ∨ r.val = m + 1
        · have : f.lf r = f'.lf r := Fin.ext (by rw [← lv, ← lv]; rcases hr with hr | hr <;> rw [hr] <;> assumption)
          simp only [c,act_l,this,k1]
        · have e := congrFun h'.2.1 r
          simp only [if_neg hr] at e
          exact e
      exact fields e1 e2 (by simp only [c,act_w,Paired.recoverEdit m hm hm' t f f' h'.2.2 (congrArg (fun x => x.2.2) h)])
    simp only [c, k1] at key
    exact act_inj _ key

theorem blk_ex {L x : Nat} (hx : x < 2 ^ L) (h0 : x ≠ 0) : ∃ d < L, blk L d x := by
  by_contra h
  push Not at h
  have : ∀ d ≤ L, agr L d 0 x := fun d => by
    induction d with
    | zero => intro _; show 0 / _ = x / _; rw [Nat.zero_div, Nat.sub_zero, Nat.div_eq_of_lt hx]
    | succ d ih => intro hd; by_contra h1; exact h d (by omega) ⟨ih (by omega), h1⟩
  have h1 : 0 / 2 ^ (L - L) = x / 2 ^ (L - L) := this L le_rfl
  rw [Nat.sub_self] at h1; simp at h1; exact h0 h1.symm

theorem stepD {q m : Nat} (hj : 1 ≤ j) (ht : Zt t) (hm : 2 ≤ m) (hm' : m ≤ 12) :
    pb (fun H : Fin q → Selection => SD (2 ^ j) t m H) ≤ pb (fun H : Fin q → Selection => SD (2 ^ j) t (m + 1) H) +
      q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (128 * 128))) * pb (fun H : Fin (q + 1) → Selection => SD (2 ^ j) t (m + 1) H) := by
  let P (H : Fin q → Selection) : Prop := SD (2 ^ j) t m H ∧ ¬ View.opened (2 ^ j) (Set.range H) m 0 ∧ ¬ View.opened (2 ^ j) (Set.range H) (m + 1) 0
  let P' (H : Fin q → Selection) : Prop := Cv (2 ^ j) t (pr 208) (ao 2 1) (fun r _ => r = m ∨ r = m + 1) no2 H ∧
    ∀ r, 2 ≤ r → r < m → View.opened (2 ^ j) (Set.range H) r 0 ∨ View.opened (2 ^ j) (Set.range H) (r + 1) 0
  -- round of slot `y`: 7 slots for the siblings of round `m`, 7 for round `m + 1`
  let M (y : Fin 14) : Nat := if y.val < 7 then m else m + 1
  let v (y : Fin 14) : Nat := if y.val < 7 then y.val + 1 else y.val - 6
  have hv : ∀ y, 0 < v y ∧ v y < 8 := fun y => by have := y.2; simp only [v]; split_ifs <;> omega
  have hMr : ∀ y, 2 ≤ M y ∧ M y ≤ 13 := fun y => by simp only [M]; split_ifs <;> omega
  have hMv : ∀ y y', M y = M y' → v y = v y' → y = y' := fun y y' h h' => by
    have := y.2; have := y'.2
    simp only [M, v] at h h'
    refine Fin.ext ?_
    split_ifs at h h' <;> omega
  have hM2 : ∀ y, M y = m ∨ M y = m + 1 := fun y => by simp only [M]; split_ifs <;> simp
  have sib : ∀ H, P H → ∀ r, r = m ∨ r = m + 1 → ∀ x, 0 < x ∧ x < 8 → ∃ i, View.owner (2 ^ j) (H i) (r + 1) = x ∧ View.owner (2 ^ j) (H i) r ≠ 0 := by
    intro H ⟨hH, h1, h2⟩ r hr x hx
    have hn : ∀ i, View.owner (2 ^ j) (H i) r ≠ 0 := fun i hi => by
      rcases hr with rfl | rfl
      · exact h1 (op_iff.mpr ⟨i, hi⟩)
      · exact h2 (op_iff.mpr ⟨i, hi⟩)
    have hL := roundL_mid (r := r) (by omega) (by omega)
    have hx' : x < 2 ^ roundL r := by rw [hL]; exact hx.2
    obtain ⟨d, hd, hb⟩ := blk_ex hx' (by omega)
    rcases hH.1.1 r (by omega) d hd with h | ⟨i, hi, -⟩ | ⟨-, h⟩
    · exact h.elim
    · exact absurd hi (hn i)
    · have h3 := (h x hx' hb).resolve_left id
      have h4 : View.opened (2 ^ j) (Set.range H) (r + 1) x := by
        split_ifs at h3 with hp
        · exact h3
        · have : r + 1 = 14 := by
            by_contra h5; exact hp ⟨by omega, by omega⟩
          rw [this] at h3 ⊢; exact h3
      obtain ⟨i, hi⟩ := op_iff.mp h4
      exact ⟨i, hi, hn i⟩
  have h1 : pb P ≤ (q.descFactorial 14 / 512 ^ 14 : ℚ) * pb P' := by
    have := slots_le (q := q) (k := 14) (fun _ => 512) (fun y => mk (M y + 1)) (fun y c => View.owner (2 ^ j) c (M y + 1) = v y ∧ View.owner (2 ^ j) c (M y) ≠ 0) P P' ?_ ?_ ?_ ?_
    · refine pb_of_cnt ?_
      rw [prod_const, card_univ, Fintype.card_fin] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact_mod_cast this
    · intro H hH y; exact sib H hH (M y) (hM2 y) (v y) (hv y)
    · intro y y' c h h'
      have key : ∀ y y', View.owner (2 ^ j) c (M y + 1) = v y → View.owner (2 ^ j) c (M y' + 1) = v y' → M y = m → M y' = m + 1 → False := fun y y' h h' e e' => by
        have := (dig3 (2 ^ j) c (r := m + 1) (by omega) (by omega)).1
        rw [e] at h; rw [e'] at h'
        have := hv y; have := hv y'; omega
      rcases hM2 y with e | e <;> rcases hM2 y' with e' | e'
      · exact hMv y y' (by omega) (by rw [← h.1, ← h'.1, e, e'])
      · exact (key y y' h.1 h'.1 e e').elim
      · exact (key y' y h'.1 h.1 e' e).elim
      · exact hMv y y' (by omega) (by rw [← h.1, ← h'.1, e, e'])
    · intro y c c' e e' h h' he he' heq
      have := hMr y
      exact read_off (by omega) (by omega) he he' h.1 h'.1 heq
    · rintro H ⟨⟨hH, hc⟩, h1, h2⟩ G hG
      let Rel (r o : Nat) : Prop := RelD m r o ∧ RelD (m + 1) r o
      have hk : ∀ i, Kp (2 ^ j) t (fun r _ => r = m ∨ r = m + 1) Rel (H i) (G i) := fun i => by
        rcases hG i with h | ⟨y, e, h, he, h'⟩
        · rw [h]; exact Kp.refl _ _ _
        · rw [h']
          have := kpD ht (hMr y).1 (hMr y).2 (hv y) he h.1 h.2
          refine this.mono (fun r d h => ?_) fun r o h => ?_
          · have := hM2 y; omega
          · rcases hM2 y with e | e <;> rw [e]
            · exact h.1
            · exact h.2
      refine ⟨Cv.keep (Rel := Rel) 14 hH hk (fun r hr hr' => by omega) ?_, fun r hr hr' => ?_⟩
      · intro r hr d hd hl ha x hx hbk
        have h16 := L16 r
        have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
        have r1 : r = 1 → x < 8 := fun h => by
          subst h; rw [roundL_lo (by omega)] at hbk
          exact blk_small (k := 1) (by by_contra h3; exact ha (.inr ⟨rfl, by omega⟩)) hbk
        have r0 : r = 0 → x < 4 := fun h => by
          subst h; rw [roundL_lo (by omega)] at hbk
          exact blk_small (k := 2) (by by_contra h3; exact ha (.inl ⟨rfl, by omega⟩)) hbk
        have x8 : x < 8 := by
          by_cases h : 2 ≤ r
          · exact h8 h
          · by_cases h' : r = 0
            · have := r0 h'; omega
            · exact r1 (by omega)
        refine .inr ⟨⟨⟨x8, fun h => r0 (by omega), by omega⟩, ⟨x8, fun h => r0 (by omega), by omega⟩⟩, ?_⟩
        by_cases h : r = 13
        · exact .inr (by omega)
        · exact .inl ⟨by omega, fun h => by omega⟩
      · have mv : ∀ r, 2 ≤ r → r ≤ m → View.opened (2 ^ j) (Set.range H) r 0 → View.opened (2 ^ j) (Set.range G) r 0 := fun r a b h => by
          obtain ⟨i, hi⟩ := op_iff.mp h
          exact op_iff.mpr ⟨i, (hk i).rel r 0 (by omega) (by omega) ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩ hi⟩
        exact (hc r hr hr').imp (mv r hr (by omega)) (mv (r + 1) (by omega) (by omega))
  have h2 : pb P' ≤ (512 * (8 * 8 * (128 * 128)) : Nat) * pb (fun H : Fin (q + 1) → Selection => SD (2 ^ j) t (m + 1) H) := by
    refine fresh_le _ (card_same2 hj m t hm hm') _ _ fun H f hH hf => ⟨?_, fun r hr hr' => ?_⟩
    · refine Cv.fill hH.1 (fun _ _ _ _ _ _ _ h => .inl h) (fun r d h => .inl h) (fun r hr d _ h => ?_) (fun _ _ _ _ h => h.elim)
      rcases h with rfl | rfl
      · exact ⟨hf.1, meets_sameW ht hf.2.1 hf.2.2.2.1 (by omega)⟩
      · refine ⟨?_, meets_sameW ht hf.2.2.1 hf.2.2.2.2 (by omega)⟩
        rw [owner_succ _ _ (by omega), hf.1, hf.2.1, child0 _ _ (by positivity)]
    · by_cases h : r = m
      · subst h; exact .inl (op_iff.mpr ⟨0, by simpa using hf.1⟩)
      · have mv : ∀ r, View.opened (2 ^ j) (Set.range H) r 0 → View.opened (2 ^ j) (Set.range (Fin.cons f H : Fin (q + 1) → Selection)) r 0 := fun r h => by
          obtain ⟨i, hi⟩ := op_iff.mp h
          exact op_iff.mpr ⟨i.succ, by simpa using hi⟩
        exact (hH.2 r hr (by omega)).imp (mv r) (mv (r + 1))
  have h3 : pb (fun H : Fin q → Selection => SD (2 ^ j) t m H) ≤ pb (fun H : Fin q → Selection => SD (2 ^ j) t (m + 1) H) + pb P := pb_or fun H hH => by
    by_cases h : View.opened (2 ^ j) (Set.range H) m 0 ∨ View.opened (2 ^ j) (Set.range H) (m + 1) 0
    · refine .inl ⟨hH.1, fun r hr hr' => ?_⟩
      by_cases h' : r = m
      · rw [h']; exact h
      · exact hH.2 r hr (by omega)
    · push Not at h; exact .inr ⟨hH, h⟩
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ q.descFactorial 14 / 512 ^ 14)
  push_cast at h4
  linarith

def level (U : Nat) (t : Aim) (S : Set Selection) (K : Nat → Nat → Prop) (r : Nat) : Prop :=
  ∀ d < roundL r, (∃ h ∈ S, View.owner U h r = View.owner U t r ∧ Fixed.test t.sz t.book r d t h) ∨
    ∀ x < 2 ^ roundL r, agr (roundL r) d (t.val.leaf r) x → ¬agr (roundL r) (d+1) (t.val.leaf r) x →
      K (r+1) (child r (View.owner U t r) x)

def fullAt (U : Nat) (t : Aim) (S : Set Selection) :=
  (∀ r < 14, level U t S (View.known U S) r) ∧ View.coveredLast U S t

def directAt (U : Nat) (t : Aim) (S : Set Selection) :=
  (∀ r < 14, level U t S (View.opened U S) r ∧
    (View.opened U S r (View.owner U t r) ∨ View.opened U S (r+1) (View.owner U t (r+1)))) ∧ View.coveredLast U S t

/-! ### Both ends of the chain -/

theorem St.of_covered {U : Nat} (ht : Zt t) {H : ι → Selection} (h : fullAt U t (Set.range H)) : St U t 0 0 0 H := by
  refine ⟨fun r hr d hd => .inr ?_, fun d hd => ?_⟩
  · rcases h.1 r hr d hd with ⟨_, ⟨i, rfl⟩, h1, h2⟩ | h1
    · exact .inl ⟨i, by rw [h1, ht.owner _ _ (by omega)], h2⟩
    · refine .inr ⟨fun h => by unfold ao at h; omega, fun x hx hb => .inr ?_⟩
      rw [if_neg fun h => by have := h.1; omega]
      rw [ht.leaf, ht.owner _ _ (by omega)] at h1
      have := h1 x hx hb.1 hb.2
      rwa [child0 _ _ hx] at this
  · obtain ⟨_, ⟨i, rfl⟩, h1, h2⟩ := h.2 d hd
    exact ⟨i, by rw [h1, ht.owner _ _ (by omega)], h2⟩

theorem SD.direct {U : Nat} (ht : Zt t) {H : ι → Selection} (h : SD U t 13 H) : directAt U t (Set.range H) := by
  have o1 : View.opened U (Set.range H) 1 0 := by
    rcases h.1.1 1 (by omega) 0 (by rw [roundL_lo (by omega)]; omega) with h1 | ⟨i, h1, -⟩ | ⟨h1, -⟩
    · exact h1.elim
    · exact op_iff.mpr ⟨i, h1⟩
    · exact absurd (.inr ⟨rfl, by omega⟩) h1
  refine ⟨fun r hr => ⟨fun d hd => ?_, ?_⟩, fun d hd => ?_⟩
  · rcases h.1.1 r hr d hd with h1 | ⟨i, h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.elim
    · exact .inl ⟨_, ⟨i, rfl⟩, by rw [h1, ht.owner _ _ (by omega)], h2⟩
    · refine .inr fun x hx a b => ?_
      rw [ht.leaf] at a b
      rw [ht.owner _ _ (by omega), child0 _ _ hx]
      have h3 := (h2 x hx ⟨a, b⟩).resolve_left id
      split_ifs at h3 with hp
      · exact h3
      · have h16 := L16 r
        have : r = 13 ∨ (r = 1 ∧ x = 8) := by
          by_contra h5; push Not at h5; exact hp ⟨by omega, fun h => h5.2 h.1 h.2⟩
        rcases this with rfl | ⟨rfl, rfl⟩
        · exact h3
        · exfalso
          rw [roundL_lo (by omega)] at a b
          have h6 := blk_lt (⟨a, b⟩ : blk 4 d 8)
          refine h1 (.inr ⟨rfl, ?_⟩)
          by_contra h7
          have : 2 ^ (4 - d) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
  · rw [ht.owner _ _ (by omega), ht.owner _ _ (by omega)]
    by_cases h0 : r = 0
    · subst h0; exact .inr o1
    by_cases h1 : r = 1
    · subst h1; exact .inl o1
    by_cases h13 : r = 13
    · subst h13
      obtain ⟨i, hi, -⟩ := h.1.2 0 (by omega)
      exact .inr (op_iff.mpr ⟨i, hi⟩)
    · exact h.2 r (by omega) (by omega)
  · obtain ⟨i, h1, h2⟩ := h.1.2 d hd
    exact ⟨_, ⟨i, rfl⟩, by rw [h1, ht.owner _ _ (by omega)], h2⟩

end ShrincsGolfCandidate.CodeW.Fire

/-! # Firewall: the whole chain (`CodeWFireChain.lean`, copy of `S2795/FireChain.lean`)

The shifts in this section isolate the two step inequalities used in the paired recurrence. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW.Paired (Selection fields leaf_def digit_fix fresh fresh_eq fresh_l fresh_w fresh_u)
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Selection}

/-! ### Translation -/

theorem at_act (s : Selection) {S : Set Selection} {K K' : Nat → Nat → Prop} {r : Nat} (hr : r < 14) (hK : ∀ o, K (r + 1) o → K' (r + 1) (View.owner (2 ^ j) s (r + 1) ^^^ o))
    (h : View.coveredAt (2 ^ j) S K t r) : View.coveredAt (2 ^ j) (act s '' S) K' (act s t) r := by
  intro d hd
  rcases h d hd with ⟨c, hc, h1, h2⟩ | h
  · exact .inl ⟨act s c, ⟨c, hc, rfl⟩, by rw [owner_act _ _ _ (by omega), owner_act _ _ _ (by omega), h1], (meets_act s t c r d).mpr h2⟩
  · refine .inr fun x hx a b => ?_
    rw [owner_act _ _ _ (by omega), child_act s (by omega) _ x hx]
    rw [leaf_act, ← xor_self_cancel (s.leaf r) x, agr_xor] at a b
    exact hK _ (h _ (Nat.xor_lt_two_pow (leaf_lt s r) hx) a b)

theorem covered_act (s : Selection) {S : Set Selection} (h : View.covered (2 ^ j) S t) : View.covered (2 ^ j) (act s '' S) (act s t) :=
  ⟨fun r hr => at_act s hr (fun _ => known_act s (by omega)) (h.1 r hr), last_act s h.2⟩

theorem coveredD_act (s : Selection) {S : Set Selection} (h : View.coveredD (2 ^ j) S t) : View.coveredD (2 ^ j) (act s '' S) (act s t) :=
  ⟨fun r hr => ⟨at_act s hr (fun _ => opened_act s (by omega)) (h.1 r hr).1, by
    rw [owner_act _ _ _ (by omega), owner_act _ _ _ (by omega)]; exact (h.1 r hr).2.imp (opened_act s (by omega)) (opened_act s (by omega))⟩, last_act s h.2⟩

theorem zt_self (t : Selection) : Zt (act t t) := ⟨Fin.ext (Nat.xor_self _), fun r => by rw [act_l]; exact Fin.ext (Nat.xor_self _)⟩

theorem pb_shift {q : Nat} (s : Selection) (P : (Fin q → Selection) → Prop) : pb (fun H => P fun i => act s (H i)) ≤ pb P := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold cnt
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun H i => act s (H i)) (fun H hH => ?_) fun H _ H' _ h => ?_)
  · exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hH)).2⟩)
  · exact funext fun i => act_inj s (congrFun h i)

theorem range_act {q : Nat} (s : Selection) (H : Fin q → Selection) : (Set.range fun i => act s (H i)) = act s '' Set.range H := by
  rw [← Set.range_comp]; rfl

variable {t : Aim}

/-! ### Adding up the steps -/

/-- A sibling number that no level asks for. -/
theorem St.skip {U c e0 e1 : Nat} {H : ι → Selection} (hc : c % 16 = 0 ∨ (32 ≤ c ∧ 8 ≤ c % 16)) (h : St U t c e0 e1 H) : St U t (c + 1) e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨h1, fun x hx hb => .inr ?_⟩)
    have h3 := (h2 x hx hb).resolve_left id
    have := L16 r
    have h0 := not_blk_zero hb
    have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
    have e : pr c r x ↔ pr (c + 1) r x := by unfold pr; omega
    by_cases hp : pr c r x
    · rw [if_pos hp] at h3; rw [if_pos (e.mp hp)]; exact h3
    · rw [if_neg hp] at h3; rw [if_neg fun x => hp (e.mpr x)]; exact h3

theorem add_up {A : Nat → ℚ} {c : ℚ} : ∀ n, (∀ i < n, A i ≤ A (i + 1) + c) → A 0 ≤ A n + n * c
  | 0, _ => by simp
  | n + 1, h => by
      have h1 := add_up n fun i hi => h i (by omega)
      have h2 := h n (by omega)
      push_cast; linarith

/-- Bounds on the products of prices at load `q`. -/
structure Pr (q : Nat) (b0 b1 b2 b : ℚ) : Prop where
  h0 : ∀ n : Fin 12 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 32 8 (n y) ≤ b0
  h1 : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 64 8 (n y) ≤ b1
  h2 : ∀ y0, ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price (decide (y ≠ y0)) true 64 8 (n y) ≤ b2
  h : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true true 64 8 (n y) ≤ b

def c0 (j q : Nat) (b0 b1 : ℚ) : ℚ := 15 * (455 * b0 * 512) + priceT j q 8 + priceT j q 4 + 14 * (b1 * 512) + q.descFactorial 7 / 512 ^ 7 * 1024
def cB (b2 : ℚ) : ℚ := 14 * (8 * b2 * (512 * 16 * 128))
def c2 (q : Nat) (b : ℚ) : ℚ := 77 * (b * 512) + 11 * (q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (128 * 128))))

theorem priceT_nonneg (j q b : Nat) : 0 ≤ priceT j q b := by unfold priceT; split_ifs <;> positivity

theorem Pr.pos {q : Nat} {b0 b1 b2 b : ℚ} (P : Pr q b0 b1 b2 b) : 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b :=
  ⟨(prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h0 (fun _ => 0) (by simp)), (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h1 (fun _ => 0) (by simp)),
    (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h2 0 (fun _ => 0) (by simp)), (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h (fun _ => 0) (by simp))⟩

theorem c0_nonneg {q : Nat} {b0 b1 b2 b : ℚ} (P : Pr q b0 b1 b2 b) (j : Nat) : 0 ≤ c0 j q b0 b1 := by
  have := P.pos.1; have := P.pos.2.1; have := priceT_nonneg j q 8; have := priceT_nonneg j q 4
  unfold c0; positivity
theorem cB_nonneg {q : Nat} {b0 b1 b2 b : ℚ} (P : Pr q b0 b1 b2 b) : 0 ≤ cB b2 := by
  have := P.pos.2.2.1; unfold cB; positivity
theorem c2_nonneg {q : Nat} {b0 b1 b2 b : ℚ} (P : Pr q b0 b1 b2 b) : 0 ≤ c2 q b := by
  have := P.pos.2.2.2; unfold c2; positivity

/-- **Rounds 0 and 1.** -/
theorem early_le {q : Nat} {b0 b1 b2 b : ℚ} (hj : 1 ≤ j) (hj' : j ≤ 6) (ht : Zt t) (P : Pr q b0 b1 b2 b) :
    pb (fun H : Fin q → Selection => St (2 ^ j) t 0 0 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t 32 2 1 H) +
      c0 j q b0 b1 * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 0 0 0 H) + cB b2 * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 32 2 1 H) + 29 * f4b q := by
  obtain ⟨p0, p1, p2, -⟩ := P.pos
  set A := pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 0 0 0 H) with hA
  set B := pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 32 2 1 H) with hB
  have le : ∀ c e0 e1, pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t c e0 e1 H) ≤ A := fun c e0 e1 => pb_mono fun H h => St.prev (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h
  have s0 : pb (fun H : Fin q → Selection => St (2 ^ j) t 0 0 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t 1 0 0 H) := pb_mono fun H h => h.skip (by omega)
  have s1 := add_up (A := fun i => pb (fun H : Fin q → Selection => St (2 ^ j) t (1 + i) 0 0 H)) (c := f4b q + 455 * b0 * 512 * A) 15 fun i hi => by
    have := step0 (t := t) (q := q) (B := 1 + i) hj (by omega) P.h0
    have h := mul_le_mul_of_nonneg_left (le (1 + i + 1) 0 0) (by positivity : 0 ≤ 455 * b0 * 512)
    simp only [← Nat.add_assoc]; linarith
  have s2 := stepT (q := q) (b := 8) (d := 0) hj' ht (.inl ⟨rfl, rfl⟩)
  have s3 := stepT (q := q) (b := 4) (d := 1) hj' ht (.inr ⟨rfl, rfl⟩)
  have s2' := mul_le_mul_of_nonneg_left (le 16 1 0) (priceT_nonneg j q 8)
  have s3' := mul_le_mul_of_nonneg_left (le 16 2 0) (priceT_nonneg j q 4)
  have s4 : pb (fun H : Fin q → Selection => St (2 ^ j) t 16 2 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t 17 2 0 H) := pb_mono fun H h => h.skip (by omega)
  have st : ∀ k, (k = 1 ∨ k = 9) → ∀ i < 7, pb (fun H : Fin q → Selection => St (2 ^ j) t (16 + k + i) 2 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t (16 + k + (i + 1)) 2 0 H) +
      (f4b q + b1 * 512 * A + 8 * b2 * (512 * 16 * 128) * B) := fun k hk i hi => by
    have := step1 (q := q) (B := k + i) hj ht (by omega) P.h1 (b2 := fun _ => b2) P.h2
    have h := mul_le_mul_of_nonneg_left (le (16 + (k + i) + 1) 2 0) (by positivity : 0 ≤ b1 * 512)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
    simp only [← Nat.add_assoc] at this h ⊢; linarith
  have s5 := add_up (A := fun i => pb (fun H : Fin q → Selection => St (2 ^ j) t (16 + 1 + i) 2 0 H)) 7 (st 1 (.inl rfl))
  have s6 : pb (fun H : Fin q → Selection => St (2 ^ j) t 24 2 0 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t 25 2 0 H) := pb_mono fun H h => skip8 rfl h
  have s7 := add_up (A := fun i => pb (fun H : Fin q → Selection => St (2 ^ j) t (16 + 9 + i) 2 0 H)) 7 (st 9 (.inr rfl))
  have s8 := stepE1 (q := q) hj ht
  have s8' := mul_le_mul_of_nonneg_left (le 32 2 1) (by positivity : (0 : ℚ) ≤ q.descFactorial 7 / 512 ^ 7 * 1024)
  simp only [Nat.reduceAdd, Nat.add_zero, Nat.cast_ofNat] at s1 s2 s3 s5 s7
  unfold c0 cB
  linarith

/-- **Rounds 2 to 13.** -/
theorem late_le {q : Nat} {b0 b1 b2 b : ℚ} (hj : 1 ≤ j) (ht : Zt t) (P : Pr q b0 b1 b2 b) :
    pb (fun H : Fin q → Selection => St (2 ^ j) t 32 2 1 H) ≤ pb (fun H : Fin q → Selection => SD (2 ^ j) t 13 H) +
      c2 q b * pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 32 2 1 H) + 77 * f4b q := by
  have p := P.pos.2.2.2
  set B := pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t 32 2 1 H) with hB
  have le : ∀ c, 32 ≤ c → pb (fun H : Fin (q + 1) → Selection => St (2 ^ j) t c 2 1 H) ≤ B := fun c hc => pb_mono fun H h => St.prev hc le_rfl le_rfl h
  have s1 := add_up (A := fun i => pb (fun H : Fin q → Selection => St (2 ^ j) t (16 * (2 + i)) 2 1 H)) (c := 7 * (f4b q + b * 512 * B)) 11 fun i hi => by
    have a : pb (fun H : Fin q → Selection => St (2 ^ j) t (16 * (2 + i)) 2 1 H) ≤ pb (fun H : Fin q → Selection => St (2 ^ j) t (16 * (2 + i) + 1) 2 1 H) :=
      pb_mono fun H h => h.skip (by omega)
    have m := add_up (A := fun k => pb (fun H : Fin q → Selection => St (2 ^ j) t (16 * (2 + i) + 1 + k) 2 1 H)) (c := f4b q + b * 512 * B) 7 fun k hk => by
      have := stepY (j := j) (q := q) (m := 2 + i) (B := 1 + k) ht (by omega) (by omega) (by omega) P.h
      have h := mul_le_mul_of_nonneg_left (le (16 * (2 + i) + (1 + k) + 1) (by omega)) (by positivity : 0 ≤ b * 512)
      simp only [← Nat.add_assoc] at this h ⊢; linarith
    have z := add_up (A := fun k => pb (fun H : Fin q → Selection => St (2 ^ j) t (16 * (2 + i) + 8 + k) 2 1 H)) (c := 0) 8 fun k hk => by
      rw [add_zero]; exact pb_mono fun H h => St.skip (c := 16 * (2 + i) + 8 + k) (by omega) h
    simp only [Nat.add_zero, Nat.cast_ofNat] at m z
    rw [show 16 * (2 + i) + 1 + 7 = 16 * (2 + i) + 8 by omega] at m
    rw [show 16 * (2 + i) + 8 + 8 = 16 * (2 + (i + 1)) by omega] at z
    linarith
  have s2 : pb (fun H : Fin q → Selection => St (2 ^ j) t 208 2 1 H) ≤ pb (fun H : Fin q → Selection => SD (2 ^ j) t 2 H) := pb_mono fun H h => ⟨h, fun r a b => by omega⟩
  have s3 := add_up (A := fun i => pb (fun H : Fin q → Selection => SD (2 ^ j) t (2 + i) H)) (c := q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (128 * 128))) * B) 11 fun i hi => by
    have := stepD (q := q) (m := 2 + i) hj ht (by omega) (by omega)
    have h : pb (fun H : Fin (q + 1) → Selection => SD (2 ^ j) t (2 + i + 1) H) ≤ B := (pb_mono fun H h => h.1).trans (le 208 (by omega))
    have h := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℚ) ≤ q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (128 * 128))))
    simp only [← Nat.add_assoc]; linarith
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.add_zero, Nat.cast_ofNat] at s1 s3
  unfold c2
  linarith

/-! ### Means over targets -/

/-- Share of targets covered, but not directly. -/
noncomputable def gap (U : Nat) (S : Set Selection) : ℚ := umean Selection fun t => if View.covered U S t ∧ ¬ View.coveredD U S t then 1 else 0

theorem pb_eq {q : Nat} (P : (Fin q → Selection) → Prop) : pb P = umean (Fin q → Selection) fun H => if P H then 1 else 0 := by
  unfold pb cnt umean
  rw [sum_boole, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem umean_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℚ) : (umean A fun a => umean B (f a)) = umean B fun b => umean A fun a => f a b := by
  unfold umean
  rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]

end ShrincsGolfCandidate.CodeW.Fire

/-! # Firewall: numbers (`CodeWFireNum.lean`, copy of `S2795/FireNum.lean`)

Only the four product bounds are needed by the joint recurrence. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW.Paired (Selection fields leaf_def digit_fix fresh fresh_eq fresh_l fresh_w fresh_u)
open Finset

set_option exponentiation.threshold 100000
set_option maxRecDepth 100000

def rt (q i : Nat) : Nat := Sheet.at2 rowT q i
def rho (r : Nat) : ℚ := (r : ℚ) / 1024
def alp (a : Nat) : ℚ := (a : ℚ) / 2 ^ 60

def b0 (q : Nat) : ℚ := alp (rt q 1) ^ 12 * rho (rt q 0) ^ q
def b1 (q : Nat) : ℚ := alp (rt q 3) ^ 8 * rho (rt q 2) ^ q
def b (q : Nat) : ℚ := alp (rt q 5) ^ 8 * rho (rt q 4) ^ q
def b2 (q : Nat) : ℚ := alp (rt q 8) * alp (rt q 7) ^ 7 * rho (rt q 6) ^ q

/-- `x / y ≤ a * rho^n` in natural numbers. -/
def tanN (x y a r n : Nat) : Bool := Nat.ble (x * (2 ^ 60 * 1024 ^ n)) (a * r ^ n * y)
def c5 (n : Nat) : Nat := n.descFactorial 5 / 120
def okP (q : Nat) : Bool := (Nat.ble 1024 (rt q 0) && Nat.ble 1024 (rt q 2) && Nat.ble 1024 (rt q 4) && Nat.ble 1024 (rt q 6)) && (List.range (q + 1)).all fun n =>
  tanN n 32 (rt q 1) (rt q 0) n && tanN n 64 (rt q 3) (rt q 2) n && tanN (n * 32768 + 64 * c5 n) 2097152 (rt q 5) (rt q 4) n &&
    tanN (n * 32768 + 64 * c5 n) 2097152 (rt q 7) (rt q 6) n && tanN (c5 n) 32768 (rt q 8) (rt q 6) n

theorem okP_all : (List.range 104).all okP = true := by decide +kernel

theorem tanN_le {x y a r n : Nat} (hy : 0 < y) (h : tanN x y a r n = true) : (x : ℚ) / y ≤ alp a * rho r ^ n := by
  have h1 : ((x * (2 ^ 60 * 1024 ^ n) : Nat) : ℚ) ≤ (a * r ^ n * y : Nat) := by exact_mod_cast Nat.le_of_ble_eq_true h
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  unfold alp rho
  rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hy' (by positivity)]
  push_cast at h1; exact h1

theorem c5_eq (n : Nat) : n.choose 5 = c5 n := Nat.choose_eq_descFactorial_div_factorial n 5
theorem price_tt (n : Nat) : price true true 64 8 n = ((n * 32768 + 64 * c5 n : Nat) : ℚ) / (2097152 : Nat) := by
  unfold price; rw [c5_eq]; push_cast; simp only [if_true]; ring
theorem price_ft (n : Nat) : price false true 64 8 n = (c5 n : ℚ) / (32768 : Nat) := by
  unfold price; rw [c5_eq]; simp; norm_num
theorem price_tf (d n : Nat) : price true false d 8 n = (n : ℚ) / d := by unfold price; simp

theorem prOk {q : Nat} (hq : q < 104) : Pr q (b0 q) (b1 q) (b2 q) (b q) := by
  have h := List.all_eq_true.mp okP_all q (List.mem_range.mpr hq)
  unfold okP at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨r0, r1⟩, r2⟩, r3⟩, h⟩ := h
  have rr : ∀ r, Nat.ble 1024 r = true → 1 ≤ rho r := fun r h => by
    unfold rho; rw [le_div_iff₀ (by norm_num), one_mul]; exact_mod_cast Nat.le_of_ble_eq_true h
  have al : ∀ a, 0 ≤ alp a := fun a => by unfold alp; positivity
  have pn := price_nonneg
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun y0 n hn => ?_, fun n hn => ?_⟩
  · refine (tan_le (fun _ => price true false 32 8) (fun _ => alp (rt q 1)) (rho (rt q 0)) (rr _ r0) (fun _ => al _) (fun _ => pn _ _ _ _) (fun _ m hm => ?_) n hn).trans (le_of_eq ?_)
    · rw [price_tf]; exact tanN_le (by decide) (h m (by omega)).1.1.1.1
    · rw [prod_const, card_univ, Fintype.card_fin]; rfl
  · refine (tan_le (fun _ => price true false 64 8) (fun _ => alp (rt q 3)) (rho (rt q 2)) (rr _ r1) (fun _ => al _) (fun _ => pn _ _ _ _) (fun _ m hm => ?_) n hn).trans (le_of_eq ?_)
    · rw [price_tf]; exact tanN_le (by decide) (h m (by omega)).1.1.1.2
    · rw [prod_const, card_univ, Fintype.card_fin]; rfl
  · refine (tan_le (fun y => price (decide (y ≠ y0)) true 64 8) (fun y => if y = y0 then alp (rt q 8) else alp (rt q 7)) (rho (rt q 6)) (rr _ r3)
      (fun y => by split_ifs <;> exact al _) (fun _ => pn _ _ _ _) (fun y m hm => ?_) n hn).trans (le_of_eq ?_)
    · by_cases hy : y = y0
      · rw [if_pos hy, decide_eq_false (not_not.mpr hy), price_ft]; exact tanN_le (by decide) (h m (by omega)).2
      · rw [if_neg hy, decide_eq_true hy, price_tt]; exact tanN_le (by decide) (h m (by omega)).1.2
    · unfold b2; congr 1
      rw [← mul_prod_erase univ _ (mem_univ y0), if_pos rfl, prod_congr rfl fun y hy => if_neg (ne_of_mem_erase hy), prod_const, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
  · refine (tan_le (fun _ => price true true 64 8) (fun _ => alp (rt q 5)) (rho (rt q 4)) (rr _ r2) (fun _ => al _) (fun _ => pn _ _ _ _) (fun _ m hm => ?_) n hn).trans (le_of_eq ?_)
    · rw [price_tt]; exact tanN_le (by decide) (h m (by omega)).1.1.2
    · rw [prod_const, card_univ, Fintype.card_fin]; rfl

end ShrincsGolfCandidate.CodeW.Fire
