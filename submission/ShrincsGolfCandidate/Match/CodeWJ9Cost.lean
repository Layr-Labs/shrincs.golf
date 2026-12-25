-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWJ9Load
set_option debug.skipKernelTC true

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

end
end ShrincsGolfCandidate.J9.Stride91.Price.Grid

-- 2026-12-18, Kasimir. Apply the actual paired load cap to each tape.
-- The covariance transport is adapted from WinClose in Sikloon-btc PR 1008,
-- including PiHiker's 2026-12-16 changes to matejbester PR 974.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Input S2769 KeyW KeyW.Cen Routes Routes.Joint
open S54 (ReferenceKey)
open CodeW.Paired (Selection)
open CodeW (umean umean_nonneg umean_mono umean_mul_right umean_congr)
open CodeW.View.Route (covDir)
open CodeW.Security (ofQ)
open CodeW.PathClip (charge charge_eq centred)
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000

variable {d : Input} {S : Finset HTPos} {P : J4.Params} {B V : Rates} {e : ℚ}

def factor (e : ℚ) (k : ℕ) := e / (Sheet.slot k / (Sheet.Y 1 : ℚ))

theorem factor_nn (he : 0 ≤ e) (k : ℕ) : 0 ≤ factor e k := by unfold factor; positivity

theorem same (e : ℚ) {k : ℕ} (hk : k < 3) : Sheet.slot k / (Sheet.Y 1 : ℚ) * factor e k = e := by
  have a : 0 < Sheet.slot k := (slot_facts k hk).1
  have b : 0 < Sheet.Y 1 := (Y_facts _ (by decide : 1 < 3)).1
  exact mul_div_cancel₀ _ (by positivity)

def cut (e : ℚ) (k : ℕ) := factor e k / 2

def rest (k : ℕ) := remainder (Sheet.own k)

def low (e : ℚ) (k : ℕ) (l : List Selection) :=
  if l.length ≤ 28 then min (cut e k) (covDir (Sheet.own k) (lst l)) else 0
def high (e : ℚ) (k : ℕ) (l : List Selection) :=
  if l.length ≤ 28 then covDir (Sheet.own k) (lst l) - low e k l else 0

def PriceLe (e : ℚ) (V : Rates) : Prop :=
  ∀ k < 3, ∀ i < 28, CodeW.View.avgSig (i+1)
    (fun S => charge (cut e k) (covDir (Sheet.own k) S)) ≤ V k (i+1)

structure Slice (e : ℚ) (B V : Rates) (L H : CostFn) : Prop where
  joint : Local 28 (fun k l => L k l + H k l) B
  high_nn : ∀ k < 3, ∀ l, 0 ≤ H k l
  light : Local 28 (fun k l => L k l ^ 2 + factor e k * H k l) V
  nn : ∀ k < 3, ∀ l, 0 ≤ L k l
  eq : ∀ k < 3, ∀ l, l.length ≤ 28 → covDir (Sheet.own k) (lst l) = L k l + H k l
  cut : ∀ k < 3, ∀ l, 28 < l.length → L k l = 0
  pos : 0 ≤ e

theorem pieces (he : 0 ≤ e) (p : PriceLe e V)
    (m : ∀ k < 3, ∀ i < 28, CodeW.View.avgSig (i+1) (covDir (Sheet.own k)) ≤ B k (i+1)) :
    Slice e B V (low e) (high e) := by
  have nn (k : ℕ) : 0 ≤ cut e k := div_nonneg (factor_nn he _) (by norm_num)
  have hn (k : ℕ) (l : List Selection) : 0 ≤ low e k l ∧ 0 ≤ high e k l := by
    unfold high low
    split
    · exact ⟨le_min (nn k) (Routes.direct_nn _ _), sub_nonneg.mpr (min_le_right _ _)⟩
    · exact ⟨le_rfl, le_rfl⟩
  have hz (k : ℕ) : low e k [] = 0 ∧ high e k [] = 0 := by
    simp [low, high, (parts_nil _).1, min_eq_right (nn k)]
  have split_at (k : ℕ) (l : List Selection) (h : l.length ≤ 28) :
      covDir (Sheet.own k) (lst l) = low e k l + high e k l := by
    rw [high,if_pos h]; ring
  refine ⟨?_,fun k _ l => (hn k l).2,?_,fun k _ l => (hn k l).1,fun k _ => split_at k,
    fun k _ l hl => if_neg (by omega),he⟩
  · refine ⟨fun k _ l => add_nonneg (hn k l).1 (hn k l).2,fun k _ => ?_,
      fun k _ l hl => ?_,fun k hk i hi => ?_⟩
    · rw [(hz k).1,(hz k).2,add_zero]
    · simp [low, high, not_le.mpr hl]
    · refine le_trans (le_of_eq (umean_congr fun T => ?_)) (m k hk i hi)
      rw [← split_at _ _ (by rw [List.length_ofFn]; omega),lst_ofFn]
  · refine ⟨fun k _ l => add_nonneg (sq_nonneg _) (mul_nonneg (factor_nn he k) (hn k l).2),
      fun k _ => ?_,fun k _ l hl => ?_,fun k hk i hi => ?_⟩
    · simp [(hz k).1,(hz k).2]
    · simp [low, high, not_le.mpr hl]
    · refine le_trans (le_of_eq (umean_congr fun T => ?_)) (p k hk i hi)
      change _ = charge _ (covDir _ (Set.range T))
      rw [charge_eq,show 2 * cut e k = factor e k by unfold cut; ring]
      simp only [low, high, List.length_ofFn, if_pos (show i + 1 ≤ 28 by omega),lst_ofFn]

variable {L H : CostFn}

theorem Slice.mean (h : Slice e B V L H) (hc : d.Checked) (hP : ReferenceKey S P) (hS : Sheet.Zm ≤ wgt S) :
    expectedValue (tape P d.w.cap) (sumCost S L) + expectedValue (tape P d.w.cap) (sumCost S H) ≤
      ofQ (d.first 1 28 B) := by
  rw [← expectedValue_add]
  refine le_trans ?_ (h.joint.ev hc hP (by decide : 1 < 3) hS (by decide))
  refine expectedValue_mono _ fun t => ?_
  unfold sumCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [qadd (h.nn _ (sh_lt p) _) (h.high_nn _ (sh_lt p) _),mul_add]

theorem Slice.charged (h : Slice e B V L H) (hc : d.Checked) (hP : ReferenceKey S P)
    (hS : Sheet.Zm ≤ wgt S) :
    (∑ p, rr S p ^ 2 * expectedValue (tape P d.w.cap)
      (fun t => ofQ (L p.sh (chs p t)) ^ 2)) +
      ofQ (e) * expectedValue (tape P d.w.cap) (sumCost S H) ≤
      ofQ (d.diag 1 28 (V)) := by
  let r (k : ℕ) : ℚ := Sheet.slot k / (Sheet.Y 1 : ℚ)
  have hr (k) : 0 ≤ r k := by unfold r; positivity
  have hy : 1 < 3 := by decide
  let cost : CostFn := fun k l => r k * (L k l ^ 2 + factor e k * H k l)
  have law : Local 28 cost (fun k q => r k * V k q) := by
    refine ⟨fun k hk l => mul_nonneg (hr k) (h.light.nn k hk l),
      fun k hk => ?_,fun k hk l hl => ?_,fun k hk i hi => ?_⟩
    · unfold cost
      rw [h.light.nil k hk,mul_zero]
    · unfold cost
      rw [h.light.cut k hk l hl,mul_zero]
    · unfold cost
      rw [CodeW.umean_mul_left]
      exact mul_le_mul_of_nonneg_left (h.light.bound k hk i hi) (hr k)
  have eq : d.first 1 28 (fun k q => r k * V k q) = d.diag 1 28 (V) := by
    unfold first diag ticket
    congr 1
    funext k
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ (r k) _
  refine le_trans ?_ ((law.ev hc hP hy hS (by decide)).trans_eq (congrArg ofQ eq))
  unfold sumCost
  rw [ev_sum,Finset.mul_sum,← Finset.sum_add_distrib,ev_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [sq,mul_assoc,ev_mul,mul_left_comm (ofQ (e)),← mul_add,ev_mul]
  refine mul_le_mul' le_rfl ((add_le_add (mul_le_mul' (rr_le hy hS p) le_rfl) le_rfl).trans ?_)
  rw [← ev_mul,← ev_mul,← expectedValue_add]
  refine expectedValue_mono _ fun t => ?_
  have hk := sh_lt p
  have hf := factor_nn h.pos p.sh
  have hh := h.high_nn p.sh hk (chs p t)
  change ofQ (r p.sh) * _ + _ ≤ ofQ (r p.sh * _)
  rw [qmul (hr _),qadd (sq_nonneg _) (mul_nonneg hf hh),mul_add,
    qpow (h.nn _ hk _) 2,qmul hf,← mul_assoc,← qmul (hr _) (factor e p.sh)]
  exact le_of_eq (by rw [show r p.sh * factor e p.sh = e from same e hk])

theorem Slice.variance (h : Slice e B V L H) (hc : d.Checked) (hP : ReferenceKey S P)
    (hS : Sheet.Zm ≤ wgt S) {a v : ℚ} (ha : d.first 1 28 B ≤ a) (hv : d.diag 1 28 (V) ≤ v) :
    expectedValue (tape P d.w.cap) (fun t => sumCost S L t ^ 2) +
      ofQ (e) * expectedValue (tape P d.w.cap) (sumCost S H) ≤
      expectedValue (tape P d.w.cap) (sumCost S L) ^ 2 + ofQ (v + a ^ 2 / 10 ^ 6) := by
  have hy : 1 < 3 := by decide
  have m1 := le_self_add.trans ((h.mean hc hP hS).trans (qmono ha))
  have m2 := (h.charged hc hP hS).trans (qmono hv)
  have a0 := (h.joint.first_nn _ _).trans ha
  have v0 := (h.light.diag_nn _ _).trans hv
  have l := law hP ((Y_facts 1 hy).1.trans_le hS)
  refine (add_le_add (l.second gam_one (others hc hy hS) d.len 28 (fun p l => ofQ (L p.sh l))
    fun p l hl => by rw [h.cut _ (sh_lt p) l hl,qzero]) le_rfl).trans ?_
  have hk : gam ^ (2 * 28) ≤ 1 + ofQ (1 / 10 ^ 6) := by
    unfold gam
    rw [qpow (by norm_num),← qone,← qadd (by norm_num) (by norm_num)]
    exact qmono (by decide +kernel)
  rw [add_right_comm]
  refine (add_le_add m2 (mul_le_mul' hk le_rfl)).trans ?_
  rw [add_mul,one_mul,qadd v0 (by positivity),add_left_comm]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  rw [show a ^ 2 / 10 ^ 6 = 1 / 10 ^ 6 * a ^ 2 by ring,qmul (by norm_num),← qpow a0]
  exact mul_le_mul' le_rfl (pow_le_pow_left' m1 2)

theorem split (p : Slice e B V L H) (S : Finset HTPos) (t : List PairedVerify.Item) :
    Routes.direct S t + Routes.indirect S t ≤
      sumCost S L t + (sumCost S H t + (sumCost S rest t + overflow S t)) := by
  unfold Routes.direct Routes.indirect Routes.mass sumCost overflow
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← mul_add,← mul_add,← mul_add,← mul_add,← own_sh]
  exact mul_le_mul' le_rfl (remainder_split _ _ (p.nn _ (sh_lt u) _)
    (p.high_nn _ (sh_lt u) _) (p.eq _ (sh_lt u) _))

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch

-- 2026-12-18, Kasimir. Apply the paired centred estimate to one complete load window.
-- Load and covariance assembly from WinClose in Sikloon-btc PR 1008.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Input S2769 KeyW KeyW.Cen Routes Routes.Joint
open S54 (ReferenceKey)
open CodeW.Security (ofQ)
open CodeW.PathClip (centred)
open Match2769 (c)
open KeyW.Sheet (acc)
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000

variable {d : Input} {w : Window} {B V R : Rates} {L H : CostFn}
variable {e a x b r : ℚ}

theorem paid (hc : d.Checked) (hw : w.cap = d.w.cap)
    (p : Slice e B V L H) (tail : Local 128 rest R)
    (ma : d.first 1 28 B ≤ a) (vx : d.diag 1 28 V ≤ x)
    (tr : d.first 1 128 R + d.tail 1 ≤ r)
    (small : acc*a < c) (hb : 0 ≤ b) (he : 4*(c-acc*a+b) ≤ acc*e)
    (hv : acc^2*(x+a^2/10^6) ≤ 4*b*(c-acc*a+b))
    (ok : b+acc*r ≤ w.excess) : w.Strong := by
  intro S P hP hS
  have hy : 1 < 3 := by decide
  have a0 := (p.joint.first_nn _ _).trans ma
  have t0 : 0 ≤ d.tail 1 := by unfold Input.tail; positivity
  have r0 := (add_nonneg (tail.first_nn _ _) t0).trans tr
  have x0 := (p.light.diag_nn _ _).trans vx
  have v0 : 0 ≤ x+a^2/10^6 := by positivity
  have hi : expectedValue (Routes.tape P d.w.cap) (fun t => sumCost S rest t + overflow S t) ≤
      ofQ r := by
    refine le_trans ?_ (qmono tr)
    rw [expectedValue_add,qadd (tail.first_nn _ _) t0]
    exact add_le_add (tail.ev hc hP hy hS le_rfl) (d.ev_overflow hP hy hS)
  have pl : ofQ e * expectedValue (Routes.tape P d.w.cap) (sumCost S H) ≤
      ofQ (x+a^2/10^6) := by
    exact le_add_self.trans ((p.charged hc hP hS).trans
      (qmono (vx.trans (le_add_of_nonneg_right (by positivity)))))
  have main := centred (Routes.tape P d.w.cap)
    (c := (c : ℝ)) (a := (acc : ℝ)) (m := (a : ℝ))
    (v := ((x+a^2/10^6 : ℚ) : ℝ)) (e := (e : ℝ)) (r := (r : ℝ)) (b := (b : ℝ))
    (by exact_mod_cast acc_pos) (by exact_mod_cast small) (by exact_mod_cast a0)
    (by exact_mod_cast r0) (by exact_mod_cast hb) (by exact_mod_cast v0)
    (by exact_mod_cast he) (by exact_mod_cast hv)
    _ _ _ _ (split p S) ((p.mean hc hP hS).trans (qmono ma))
    (p.variance hc hP hS ma vx) pl hi
  have charge : (c : ℝ) + (b : ℝ) + (acc : ℝ)*(r : ℝ) ≤ ((c+w.excess : ℚ) : ℝ) := by
    rw [add_assoc]
    exact_mod_cast (show c + (b + acc*r) ≤ c + w.excess from add_le_add le_rfl ok)
  rw [hw]
  refine le_trans ?_ (main.trans (ENNReal.ofReal_le_ofReal charge))
  exact expectedValue_mono _ fun t => max_le_max le_rfl
    (Routes.charge_le hP ((by decide : 0 < Match2769.Zm).trans_le hS) t)

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch
