-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Parts8
import ShrincsGolfCandidate.S54W.Classes8
import ShrincsGolfCandidate.S54W.R9WindowTwentyOne

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
def fullSize (w : Table) :=
  w.length == 3 && w.all (fun r => r.length == 28)
theorem dataSize : (dataNew.length == 3 && dataNew.all (fun t =>
    t.length == 28 && t.all (fun r => r.length == 3))) = true := by decide +kernel
theorem sizeO : fullSize weightsO = true := by decide +kernel
theorem sizeN : fullSize weightsN = true := by decide +kernel
theorem sizeM : fullSize weightsM = true := by decide +kernel
theorem sizeL : fullSize weightsL = true := by decide +kernel
theorem sizeK : fullSize weightsK = true := by decide +kernel
theorem sizeJ : fullSize weightsJ = true := by decide +kernel
theorem sizeI : fullSize weightsI = true := by decide +kernel
theorem sizeH : fullSize weightsH = true := by decide +kernel
theorem sizeG : fullSize weightsG = true := by decide +kernel
def Weighted8 : Prop :=
  fullSize weightsO = true ∧
  weighted dataNew weightsO (scaled scaleONew rONew) (scaled scaleONew dONew) (scaled scaleONew hONew) (scaled scaleONew lONew) (scaled scaleONew pONew) ∧
  fullSize weightsN = true ∧
  weighted dataNew weightsN (scaled scaleNNew rNNew) (scaled scaleNNew dNNew) (scaled scaleNNew hNNew) (scaled scaleNNew lNNew) (scaled scaleNNew pNNew) ∧
  fullSize weightsM = true ∧
  weighted dataNew weightsM (scaled scaleMNew rMNew) (scaled scaleMNew dMNew) (scaled scaleMNew hMNew) (scaled scaleMNew lMNew) (scaled scaleMNew pMNew) ∧
  fullSize weightsL = true ∧
  weighted dataNew weightsL (scaled scaleLNew rLNew) (scaled scaleLNew dLNew) (scaled scaleLNew hLNew) (scaled scaleLNew lLNew) (scaled scaleLNew pLNew) ∧
  fullSize weightsK = true ∧
  weighted dataNew weightsK (scaled scaleKNew rKNew) (scaled scaleKNew dKNew) (scaled scaleKNew hKNew) (scaled scaleKNew lKNew) (scaled scaleKNew pKNew) ∧
  fullSize weightsJ = true ∧
  weighted dataNew weightsJ (scaled scaleJNew rJNew) (scaled scaleJNew dJNew) (scaled scaleJNew hJNew) (scaled scaleJNew lJNew) (scaled scaleJNew pJNew) ∧
  fullSize weightsI = true ∧
  weighted dataNew weightsI (scaled scaleI rI) (scaled scaleI dI) (scaled scaleI hI) (scaled scaleI lI) (scaled scaleI pINew) ∧
  fullSize weightsH = true ∧
  weighted dataNew weightsH (scaled scaleH rH) (scaled scaleH dH) (scaled scaleH hH) (scaled scaleH lH) (scaled scaleH pHNew) ∧
  fullSize weightsG = true ∧
  weighted dataNew weightsG (scaled scaleG rG) (scaled scaleG dG) (scaled scaleG hG) (scaled scaleG lG) (scaled scaleG pGNew)
theorem hWeighted8 : Weighted8 :=
  ⟨sizeO, weighted_of_parts (by decide +kernel) (by decide +kernel) sumsONew, sizeN, weighted_of_parts (by decide +kernel) (by decide +kernel) sumsNNew, sizeM, weighted_of_parts (by decide +kernel) (by decide +kernel) sumsMNew, sizeL, weighted_of_parts (by decide +kernel) (by decide +kernel) sumsLNew, sizeK, weighted_of_parts (by decide +kernel) (by decide +kernel) sumsKNew, sizeJ, weighted_of_parts (by decide +kernel) (by decide +kernel) sumsJNew, sizeI, weighted_of_parts (by decide +kernel) (by decide +kernel) sumsINew, sizeH, weighted_of_parts (by decide +kernel) (by decide +kernel) sumsHNew, sizeG, weighted_of_parts (by decide +kernel) (by decide +kernel) sumsGNew⟩
theorem checked21 : Weighted8 ∧ TwentyOneEvidence ∧
  Prices7 ∧ AllBills7 ∧ Unchanged7 := ⟨hWeighted8,windowTwentyOne⟩
end Pair54.Window

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512
namespace Pair54.Window
open ShrincsGolfCandidate.CodeW Clip Loss
noncomputable section

def retained (a b : Nat) (s : Source) : Tot :=
  s.bins.foldr (step a b) ⟨true,0,0,0⟩
def omitted (a b : Nat) (s : Source) :=
  s.sec - (retained a b s).v * 2^36

theorem clip_round {a b h l : Nat} {s : Source} {heavy light : ℚ}
    (check : clip a b s.sec s.mean h l s.bins = true)
    (hmean : heavy ≤ units 200 s.mean)
    (hh : heavy ≤ units 196 (retained a b s).h +
      units 232 (omitted a b s) * b / (4*a))
    (hl : light ≤ units 196 (retained a b s).l + units 232 (omitted a b s)) :
    heavy ≤ units 140 h ∧ light ≤ units 165 l := by
  let z := retained a b s
  let g := omitted a b s
  simp only [clip, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at check
  obtain ⟨⟨⟨⟨⟨_,ha⟩,_⟩,_⟩,eh⟩,el⟩ := check
  change min (up (z.h * 2^36 * (4*a) + g*b) (4*a*2^92)) (up s.mean (2^60)) = h at eh
  change up (z.l * 2^36 + g) (2^67) = l at el
  have A : (0 : ℚ) < a := by exact_mod_cast ha
  rw [← eh, ← el]
  unfold units
  rw [Nat.cast_min]
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    refine le_min ?_ ?_
    · refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (up_bounds (z.h * 2^36 * (4*a) + g*b) (4*a*2^92)
        (by positivity)).1
      unfold units
      change ((z.h : ℚ) / 2^196 + (g : ℚ) / 2^232 * b / (4*a)) * 2^140 = _
      push_cast
      field_simp
      ring
    · refine (mul_le_mul_of_nonneg_right hmean (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (up_bounds s.mean (2^60) (by decide)).1
      unfold units
      push_cast
      ring
  · apply (le_div_iff₀ (by positivity)).2
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (up_bounds (z.l * 2^36 + g) (2^67) (by decide)).1
    unfold units
    change ((z.l : ℚ) / 2^196 + (g : ℚ) / 2^232) * 2^165 = _
    push_cast
    ring

theorem linked_at {a b i h l p : Nat} {s : Source} {ss : List Source} {vs : Table}
    (hk : linked a b ss vs) (hs : ss[i]? = some s) (hv : vs[i]? = some [h,l,p]) :
    clip a b s.sec s.mean h l s.bins = true ∧
    pair a b s.raw s.f s.x s.y p s.fork s.next2 s.next3 = true := by
  induction i generalizing ss vs with
  | zero =>
    cases ss with
    | nil => simp at hs
    | cons t ts =>
      cases vs with
      | nil => simp at hv
      | cons v ws =>
        simp at hs hv
        subst t v
        rw [linked] at hk
        exact hk.1
  | succ i ih =>
    unfold linked at hk
    split at hk
    · simp at hs
    · exact ih hk.2 (by simpa using hs) (by simpa using hv)
    · contradiction

def heavyAt (U q a b : Nat) [NeZero U] :=
  umean (Draw q) fun H => umean (Pth U) fun p => X H p - min (X H p) ((a : ℚ)/b)
def lightAt (U q a b : Nat) [NeZero U] :=
  umean (Draw q) fun H => umean (Pth U) fun p => min (X H p) ((a : ℚ)/b) ^ 2

def Facts (U q a b : Nat) [NeZero U] (s : Source) : Prop :=
  heavyAt U q a b ≤ units 200 s.mean ∧
  heavyAt U q a b ≤ units 196 (retained a b s).h + units 232 (omitted a b s) * b / (4*a) ∧
  lightAt U q a b ≤ units 196 (retained a b s).l + units 232 (omitted a b s) ∧
  PairLe U q (units 320 s.raw) ∧
  Counts s.fork (forkShare : Cost U q) ∧
  Counts s.next2 (earlyShare : Cost U q) ∧
  Counts s.next3 (lateShare : Cost U q)

def RouteBound (U a b : Nat) [NeZero U] (ss : List Source) (vs : Table) : Prop :=
  ∀ (i : Nat) (s : Source) (h l p : Nat), ss[i]? = some s → vs[i]? = some [h,l,p] →
    Facts U (i+1) a b s → SplitLe U (i+1) (units 140 h) (units 165 l) (units 320 p)

theorem route_bound {U a b : Nat} [NeZero U] {ss : List Source} {vs : Table}
    (hk : linked a b ss vs) : RouteBound U a b ss vs := by
  intro i s h l p hs hv facts
  obtain ⟨hc, hp⟩ := linked_at hk hs hv
  obtain ⟨hm, hh, hl, hr, hf, he, ht⟩ := facts
  obtain ⟨mh, ml⟩ := clip_round (s := s) hc hm hh hl
  exact split_counted hp mh ml hr hf he ht

def Routes8 : Prop :=
  RouteBound 64 3110333757880712215973914390876313878528 85189402003117299541399733506074419403076171875 src2New (dataNew.getD 2 []) ∧
  RouteBound 32 3110333757880712215973914390876313878528 141982336671862165902332889176790699005126953125 src1New (dataNew.getD 1 []) ∧
  RouteBound 16 3110333757880712215973914390876313878528 236637227786436943170554815294651165008544921875 src0New (dataNew.getD 0 [])
theorem routes8 : Routes8 :=
  ⟨route_bound link2New, route_bound link1New, route_bound link0New⟩

theorem linked21 : Routes8 ∧ Weighted8 ∧ TwentyOneEvidence ∧ Prices7 ∧ AllBills7 ∧ Unchanged7 :=
  ⟨routes8, checked21⟩
end
end Pair54.Window
