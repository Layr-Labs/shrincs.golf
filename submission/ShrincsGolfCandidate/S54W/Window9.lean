-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Parts8
import ShrincsGolfCandidate.S54W.Bills8
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512
namespace Pair54.Window
noncomputable section

def diagonal9 (x : List Table) (w : Table) :=
  sumRoutes fun i => jump i * charge x w i 1 165

-- In the same scaled units as scalar, undo the three separate diagonal ceilings.
theorem diagonal_le {x : List Table} {w : Table} {r d h l p : ℚ}
    (hr : 0 < r) (hd : 0 < d) (hw : weighted x w r d h l p) :
    r^2 * diagonal9 x w ≤ 4*d*(r*l) := by
  obtain ⟨k,hk,_,hl,_⟩ := hw
  have item (i : Nat) :
      r^2 * (jump i * charge x w i 1 165) ≤
        4*d*(r*(k i * charge x w i 1 165 / 256)) := by
    obtain ⟨n,eq,e,_⟩ := hk i
    simp only [Nat.cast_one, div_one] at eq
    rw [eq]
    rw [Nat.cast_one, mul_one, div_le_iff₀ hd] at e
    have hc : 0 ≤ charge x w i 1 165 := by unfold charge; positivity
    linarith only [mul_le_mul_of_nonneg_right e (mul_nonneg hr.le hc)]
  rw [hl]
  unfold diagonal9 sumRoutes
  linarith only [item 0,item 1,item 2]

-- The rational value inequality before rounding, in J9 form.
def value9 (x : List Table) (w : Table) (r d c a b weak z limit : ℚ) : Prop :=
  let h := sumRoutes fun i => charge x w i 0 140
  let p := sumRoutes fun i => jump i * charge x w i 2 320
  let s := r*(a-h) - c + d
  0 < r ∧ 0 < d ∧ r*a < c ∧ h ≤ a ∧ 0 ≤ s ∧ 2*s+r*h ≤ 4*d ∧
  r*weak+r*z ≤ 2*c ∧
  c + (r^2*(diagonal9 x w + p + a^2/10^6) + s^2)/(4*(c-r*(a-h)+s)) +
    r*h+r*(b+z) ≤ c+limit

theorem rounds_ge {n : Nat} {x y : ℚ} (hn : 0 < n) (hy : rounds n x y) : x ≤ y := by
  obtain ⟨_,rfl,h,_⟩ := hy
  exact (le_div_iff₀ (by exact_mod_cast hn : (0 : ℚ) < n)).mpr h

theorem value_of_price {x : List Table} {w : Table} {r d c a b weak z limit h l p : ℚ}
    (hr : 0 < r) (hw : weighted x w r d h l p)
    (hs : scalar r d c a b weak z limit h l p) :
    value9 x w r d c a b weak z limit := by
  obtain ⟨f,e,hf,hd,hra,hha,hs0,hs2,hwk,he,hel⟩ := hs
  have hdg := diagonal_le hr hd hw
  have hz := rounds_ge (by decide) hf
  have budget := (rounds_ge (by decide) he).trans hel
  obtain ⟨_,_,hh,_,hp⟩ := hw
  unfold value9
  dsimp only
  rw [← hh, ← hp, show r*(a-h)-c+d = r*(a-h)+d-c by ring]
  refine ⟨hr,hd,hra,hha,hs0,hs2,by linarith only [hz,hwk],?_⟩
  rw [show c-r*(a-h)+(r*(a-h)+d-c) = d by ring]
  have sub : (r^2*(diagonal9 x w+p+a^2/10^6)+(r*(a-h)+d-c)^2)/(4*d) ≤
      r*l + (r^2*p+(r*a)^2/10^6+(r*(a-h)+d-c)^2)/(4*d) := by
    rw [add_div' _ (r*l) _ (show (4:ℚ)*d ≠ 0 by positivity)]
    exact div_le_div_of_nonneg_right (by linarith only [hdg]) (by positivity)
  linarith only [sub,hz,budget]

theorem value_checked {s r d c a b weak z limit h l p : Nat} {x : List Table} {w : Table}
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < d)
    (hw : parts s r d x w h l p = true)
    (hb : bill s r d c a b weak z limit h l p = true) :
    value9 x w (scaled s r) (scaled s d) (scaled s c) (scaled s a) (scaled s b)
      (scaled s weak) (scaled s z) (scaled s limit) :=
  value_of_price (by unfold scaled; positivity) (weighted_of_parts hs hd hw) (scalar_of_bill hb)

def Values9 : Prop :=
  value9 dataNew weightsG (scaled scaleG rG) (scaled scaleG dG) (scaled scaleG cG) (scaled scaleG aG) (scaled scaleG bG) (scaled scaleG wG) (scaled scaleG fG) (scaled scaleG tG) ∧
  value9 dataNew weightsH (scaled scaleH rH) (scaled scaleH dH) (scaled scaleH cH) (scaled scaleH aH) (scaled scaleH bH) (scaled scaleH wH) (scaled scaleH fH) (scaled scaleH tH) ∧
  value9 dataNew weightsI (scaled scaleI rI) (scaled scaleI dI) (scaled scaleI cI) (scaled scaleI aI) (scaled scaleI bI) (scaled scaleI wI) (scaled scaleI fI) (scaled scaleI tI) ∧
  value9 dataNew weightsJ (scaled scaleJNew rJNew) (scaled scaleJNew dJNew) (scaled scaleJNew cJNew) (scaled scaleJNew aJNew) (scaled scaleJNew bJNew) (scaled scaleJNew wJNew) (scaled scaleJNew fJNew) (scaled scaleJNew tJNew) ∧
  value9 dataNew weightsK (scaled scaleKNew rKNew) (scaled scaleKNew dKNew) (scaled scaleKNew cKNew) (scaled scaleKNew aKNew) (scaled scaleKNew bKNew) (scaled scaleKNew wKNew) (scaled scaleKNew fKNew) (scaled scaleKNew tKNew) ∧
  value9 dataNew weightsL (scaled scaleLNew rLNew) (scaled scaleLNew dLNew) (scaled scaleLNew cLNew) (scaled scaleLNew aLNew) (scaled scaleLNew bLNew) (scaled scaleLNew wLNew) (scaled scaleLNew fLNew) (scaled scaleLNew tLNew) ∧
  value9 dataNew weightsM (scaled scaleMNew rMNew) (scaled scaleMNew dMNew) (scaled scaleMNew cMNew) (scaled scaleMNew aMNew) (scaled scaleMNew bMNew) (scaled scaleMNew wMNew) (scaled scaleMNew fMNew) (scaled scaleMNew tMNew) ∧
  value9 dataNew weightsN (scaled scaleNNew rNNew) (scaled scaleNNew dNNew) (scaled scaleNNew cNNew) (scaled scaleNNew aNNew) (scaled scaleNNew bNNew) (scaled scaleNNew wNNew) (scaled scaleNNew fNNew) (scaled scaleNNew tNNew) ∧
  value9 dataNew weightsO (scaled scaleONew rONew) (scaled scaleONew dONew) (scaled scaleONew cONew) (scaled scaleONew aONew) (scaled scaleONew bONew) (scaled scaleONew wONew) (scaled scaleONew fONew) (scaled scaleONew tONew)
theorem values9 : Values9 :=
  ⟨value_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) sumsGNew billGNew,
  value_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) sumsHNew billHNew,
  value_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) sumsINew billINew,
  value_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) sumsJNew billJNew,
  value_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) sumsKNew billKNew,
  value_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) sumsLNew billLNew,
  value_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) sumsMNew billMNew,
  value_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) sumsNNew billNNew,
  value_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) sumsONew billONew⟩
end
end Pair54.Window
