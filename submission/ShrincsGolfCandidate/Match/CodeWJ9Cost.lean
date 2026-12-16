-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWJ9Load

/-! Window prices against a proposed high-load envelope. The cap at 128
also serves loads 65 through 127. The proofs below use integer ceilings
for the binomial mass before summing each route. -/
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace ShrincsGolfCandidate.J9.Stride91.Price.Grid
open Input
open KeyW KeyW.Cen
open Match2769 (Y acc c)
noncomputable section

def highRows : List (List ℕ) := [[1543490365185086141099023439421, 2252408923472479743270917865199, 3260107990974024639647321182563, 4682077063921521915641761781236, 6674718053528411444880388137991, 9448616139660598868635827354638, 13285748008588306953019359126076, 18561694680448800682463373163398, 25774190025138164552119098610290, 35579659402942406270908872877116, 48839797828123643377287368303367, 66680718086267938925107094677547, 90567783434994156900793972319404, 122399947068390557939924586855334, 164628275212075606055046535283396, 220404360503427227187227392180281, 678261554620404595693446640695650, 1961460830457561836817613203068339, 20445150057197404279508114853255852, 132610070791860623497610614362343892, 7849212019350215962332143954487356598896],
  [339033865945692224253374091387, 493538426529398679172546901602, 712777261537808883219488113232, 1021679439832224336658519362344, 1453993870620559095938783799321, 2055154298530927083692421270119, 2885998076439392231694101817524, 4027571900871867974797113249639, 5587315999092662002684358021676, 7706989890388704523241377652008, 10572790588990093637680988111166, 14428221284640422023457567126331, 19590399062685033070964925208361, 26470648770228205507669745182182, 35600422210849782643980465725813, 47663813962831493437271834493992, 146854915930478833986739903760253, 425798818115423701141864071585171, 4333312175084310644716922869613916, 28610684324171398197124956791373328, 1970742785673420589388581731997155770628],
  [112061190423923161463311084697, 163633970061644303759418312896, 237062244180655562190559110050, 340873520446871278642645351229, 486657824902782754524370686351, 690079591538519931864969468568, 972196962918893895431530891840, 1361174305677059352021574056510, 1894495728489322558036774660305, 2621814538885003137612359679745, 3608607000432068984670728317379, 4940839783848566032755977520238, 6730910733055388010992943003297, 9125183882876408601693253105730, 12313514319244141151768278647856, 16541249134988283313487610409897, 51653221256383682418453415924077, 151794004453043965557741706943916, 1566828678800789549271528709246124, 10623398244380120944262750876198520, 888156922759955976837936670527762442584]]

def upper (k q : ℕ) := Sheet.at2 highRows k
  (if q ≤ 44 then q-29 else if q ≤ 48 then 16 else if q ≤ 52 then 17
    else if q ≤ 56 then 18 else if q ≤ 64 then 19 else 20)

def num := CodeW.meanNum upper
def fees (k q : ℕ) := Pair54.Loss.units 200 (num k q)

def ceil (d : Input) (y k j : ℕ) :=
  Sheet.cdv ((d.len * Sheet.slot k)^j * d.high k y) (j.factorial * Y y ^ j)

def wt (d : Input) (y k j : ℕ) := max (ceil d 0 k j) (ceil d y k j)

def sum (d : Input) (y K : ℕ) (n : ℕ → ℕ → ℕ) (den : ℕ → ℕ) (k : ℕ) : ℚ :=
  slk y * Sheet.sm K (fun i => wt d y k (i+1) * n k (i+1)) / ((2^160 * den k : ℕ) : ℚ)

def avg (d : Input) (y K : ℕ) (n : ℕ → ℕ → ℕ) (den : ℕ → ℕ) : ℚ :=
  Sheet.s3 fun k => Sheet.sh y k * sum d y K n den k

def diagB (d : Input) (y K : ℕ) (n : ℕ → ℕ → ℕ) (den : ℕ → ℕ) : ℚ :=
  Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Y y * sum d y K n den k)

def low (d : Input) := avg d 1 28 num (fun _ => 2^200)
def high (d : Input) :=
  avg d 1 128 (fun k j => if 28 < j then num k j else 0) (fun _ => 2^200) + d.tail 1
def heavy (d : Input) := avg d 1 28 (Sheet.at2 Sheet.Hc) (fun _ => 2^140)
def variance (d : Input) := diagB d 1 28
  (fun k j => Sheet.at2 Sheet.Lc k j * 2^155 + Sheet.at2 Sheet.Pu k j)
  (fun k => 2^320 * (Sheet.own k * 2^44))
def mean (d : Input) (y : ℕ) := avg d y 128 num (fun _ => 2^200) + d.fire / acc
def secondPrice (d : Input) (y : ℕ) :=
  diagB d y 128 (fun k j => num k j * Sheet.fr j) (fun _ => 2^245) + d.cross +
    (1+1/10^6) * mean d y ^ 2 + (d.tail y + d.tail y)
def shift (d : Input) (u : ℕ) := u / (10^10 * 2^127 : ℚ) - c + acc * (low d - heavy d)

def closes (d : Input) (u : ℕ) : Prop :=
  let a := low d
  let h := heavy d
  let s := shift d u
  let r := 4 * (c - acc * (a-h) + s)
  c + (acc^2 * (variance d + a^2 / 10^6) + s^2) / r + acc*h + acc*high d + d.fire ≤ c + d.w.excess

instance (d : Input) (u : ℕ) : Decidable (closes d u) := by unfold closes; dsimp only; infer_instance

theorem ceil_le (d : Input) {y : ℕ} (hy : y < 3) (k j : ℕ) :
    d.endpoint y k j ≤ (ceil d y k j : ℚ) / 2^160 := by
  have yp := (Y_facts _ hy).1
  let a := (d.len * Sheet.slot k)^j * d.high k y
  let b := j.factorial * Y y ^ j
  have bp : 0 < b := Nat.mul_pos (Nat.factorial_pos _) (pow_pos yp _)
  have hc : (a : ℚ) / b ≤ (Sheet.cdv a b : ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact cdv_le bp
  change (a : ℚ) / ((b * 2^160 : ℕ) : ℚ) ≤ _
  rw [Nat.cast_mul b,Nat.cast_pow 2,Nat.cast_ofNat,← div_div]
  exact div_le_div_of_nonneg_right hc (by positivity)

theorem weight_le (d : Input) {y : ℕ} (hy : y < 3) (k j : ℕ) :
    d.rate y k j ≤ slk y * ((wt d y k j : ℚ) / 2^160) := by
  unfold rate wt
  rw [Nat.cast_max, ← max_div_div_right (by positivity)]
  exact mul_le_mul_of_nonneg_left (max_le_max (ceil_le d (by decide : 0 < 3) k j) (ceil_le d hy k j))
    (zero_le_one.trans (slk_one y))

variable {y K : ℕ} {B : Rates} {n : ℕ → ℕ → ℕ} {den : ℕ → ℕ}

theorem sum_le (d : Input) (hy : y < 3)
    (e : ∀ k j, 1 ≤ j → B k j = (n k j : ℚ) / den k) (k : ℕ) :
    d.ticket y k K (B k) ≤ sum d y K n den k := by
  unfold ticket sum
  rw [sm_eq,Nat.cast_sum,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [e _ _ (by omega)]
  refine (mul_le_mul_of_nonneg_right (weight_le d hy k (i+1)) (by positivity : 0 ≤ (n k (i+1) : ℚ) / den k)).trans_eq ?_
  rw [mul_assoc,div_mul_div_comm,← mul_div_assoc]
  push_cast
  rfl

theorem first_le (d : Input) (hy : y < 3)
    (e : ∀ k j, 1 ≤ j → B k j = (n k j : ℚ) / den k) :
    d.first y K B ≤ avg d y K n den := by
  unfold first avg
  rw [← s3_eq,← s3_eq]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le d hy e k) (sh_nonneg _ _)

theorem diag_le (d : Input) (hy : y < 3)
    (e : ∀ k j, 1 ≤ j → B k j = (n k j : ℚ) / den k) :
    d.diag y K B ≤ diagB d y K n den := by
  unfold diag diagB
  rw [← s3_eq,← s3_eq]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_le d hy e k) (by positivity)) (sh_nonneg _ _)

theorem fees_eq (k j : ℕ) : fees k j = (num k j : ℚ) / ((2^200 : ℕ) : ℚ) := by
  unfold fees Pair54.Loss.units; push_cast; rfl

theorem mean_le (d : Input) (hy : y < 3) : d.bulk y fees ≤ mean d y := by
  refine add_le_add (first_le d hy ?_) le_rfl
  intro k j hj
  rw [fromLoad,if_pos (show 0 < j from hj),fees_eq]

theorem second_le (d : Input) (hy : y < 3) : d.secondCost y fees ≤ secondPrice d y := by
  have hn : 0 ≤ d.bulk y fees := by
    apply add_nonneg _ (div_nonneg (by unfold Input.fire; positivity) acc_pos.le)
    unfold first
    rw [← s3_eq]
    refine Finset.sum_nonneg fun k _ => mul_nonneg (sh_nonneg _ _) (ticket_nn fun i _ => ?_)
    rw [fromLoad, if_pos (by omega), fees_eq]
    positivity
  refine add_le_add (add_le_add (add_le_add (diag_le d hy ?_) le_rfl)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (mean_le d hy) _) (by norm_num))) le_rfl
  intro k j _
  unfold sqRate Input.slope
  rw [fees_eq,div_mul_div_comm]
  push_cast
  norm_num

theorem variance_le (d : Input) : d.diag 1 28 lightRate ≤ variance d := by
  refine diag_le d (by decide) ?_
  intro k j _
  unfold lightRate
  push_cast
  conv_rhs => rw [← div_div]
  congr 1
  ring

theorem max_of (d : Input) (u : ℕ)
    (ha : heavy d ≤ low d) (hb : acc * low d < c) (hs : 0 ≤ shift d u)
    (ht : 2*shift d u + acc*heavy d ≤ 4 * (c - acc * (low d-heavy d) + shift d u))
    (h : closes d u) :
    ∃ a h v b s, d.MaxCost fees a h v b s := by
  refine ⟨low d,heavy d,variance d,high d,shift d u,?_,?_,variance_le d,?_,ha,hb,hs,ht,h⟩
  · exact first_le d (by decide) fun k j _ => fees_eq k j
  · refine first_le d (by decide) ?_
    intro k j _
    unfold heavyRate
    push_cast
    rfl
  · refine add_le_add (first_le d (by decide) ?_) le_rfl
    intro k j _
    unfold fromLoad
    split_ifs
    · exact fees_eq k j
    · simp

def Pays (d : Input) := ∃ a h v b s, d.MaxCost fees a h v b s

theorem maxG : Pays inputG :=
  max_of inputG 4280700004 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem maxH : Pays inputH :=
  max_of inputH 4263617445 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem maxI : Pays inputI :=
  max_of inputI 4223234401 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem maxJ : Pays inputJ :=
  max_of inputJ 4131684711 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem maxK : Pays inputK :=
  max_of inputK 3942284941 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem maxL : Pays inputL :=
  max_of inputL 3641327595 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem maxM : Pays inputM :=
  max_of inputM 3255222873 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem maxN : Pays inputN :=
  max_of inputN 2974491473 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem maxO : Pays inputO :=
  max_of inputO 2903251765 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem momentH : inputH.secondCost 1 fees ≤ J7.m2Cap92 inputH.w.cap :=
  (second_le inputH (by decide)).trans (by decide +kernel)

theorem momentI : inputI.secondCost 1 fees ≤ J7.m2Cap92 inputI.w.cap :=
  (second_le inputI (by decide)).trans (by decide +kernel)

theorem momentJ : inputJ.secondCost 1 fees ≤ J7.m2Cap92 inputJ.w.cap :=
  (second_le inputJ (by decide)).trans (by decide +kernel)

theorem momentK : inputK.secondCost 1 fees ≤ J7.m2Cap92 inputK.w.cap :=
  (second_le inputK (by decide)).trans (by decide +kernel)

theorem momentL : inputL.secondCost 1 fees ≤ J7.m2Cap92 inputL.w.cap :=
  (second_le inputL (by decide)).trans (by decide +kernel)

theorem momentM : inputM.secondCost 1 fees ≤ J7.m2Cap92 inputM.w.cap :=
  (second_le inputM (by decide)).trans (by decide +kernel)

theorem momentN : inputN.secondCost 1 fees ≤ J7.m2Cap92 inputN.w.cap :=
  (second_le inputN (by decide)).trans (by decide +kernel)

theorem momentO : inputO.secondCost 1 fees ≤ J7.m2Cap92 inputO.w.cap :=
  (second_le inputO (by decide)).trans (by decide +kernel)


theorem weak_max : c + acc * (inputO.bulk 2 fees + inputO.tail 2) ≤ 3 * c := by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mean_le inputO (by decide : 2 < 3)) le_rfl) acc_pos.le)) ?_
  decide +kernel

theorem weak_moment : inputO.secondCost 2 fees ≤ 5 * J7.m2Cap92 rowG.cap :=
  (second_le inputO (by decide)).trans (by decide +kernel)

theorem costs : Costs fees := by
  refine ⟨?_,?_,weak_max,weak_moment⟩
  · intro d hd
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [maxG,maxH,maxI,maxJ,maxK,maxL,maxM,maxN,maxO]
  · intro d hd h
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((by decide : ¬ rowH.cap ≤ rowG.cap) h).elim
    exacts [momentH,momentI,momentJ,momentK,momentL,momentM,momentN,momentO]

theorem coverage (ht : CodeW.TableFacts upper) (g : Routes.GapGrid) : Coverage :=
  coverage_of_table ht (fun _ _ _ _ _ => le_rfl) g costs

theorem coverage_of_marginals (live : Pair54.Local11.LiveMarginals)
    (highMeans : CodeW.HighMeans upper) (g : Routes.GapGrid) : Coverage :=
  coverage (CodeW.tableFacts live highMeans) g

end
end ShrincsGolfCandidate.J9.Stride91.Price.Grid
