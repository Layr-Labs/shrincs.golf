import ShrincsGolfCandidate.S2795.PairR0Chain
import ShrincsGolfCandidate.S2795.PairLaws
set_option debug.skipKernelTC true
/-! The values `midV cL`, `midX cL` of `pair_load` are the values that `Mid2` bounds. -/
namespace P512L
open P512S
variable {I : Type} [Fintype I] [DecidableEq I]
theorem mid_valP : ∀ k, valP (I := I) lastP lastO k = (midV cL k, midX cL k)
  | 0 => rfl
  | k + 1 => by rw [valP, mid_valP k]; rfl
/-- **The interface at round 2**: `Mid2` for the values of `pair_load` with the real last round. -/
theorem mid2_iff {q : ℕ} {S : St} (h : Mid2 q S) (hI : Fintype.card I = q) : InvP q PD0.KT S (I := I) (midV cL 12) (midX cL 12) := by
  have := h I hI
  rwa [mid_valP] at this
/-- **What round 1 assumes** (`In2` of `r1_val`), from the integers at round 2: `W`, `X` are the stored tables raised until they are closed under one more `h`. -/
theorem in2_of {q : ℕ} {κ : ℚ} (hI : Fintype.card I = q) {S : St} {Φ : (I → Owner) → Owner → Owner → ℚ} {Ψ : (I → Owner) → Owner → ℚ} (h : InvP q PD0.KT S Φ Ψ) {W X : Tab} {u : Fam → ℚ}
    (w : ∀ a b h, a + b + h ≤ q → tabQ S.W S.eW a b h ≤ W a b h) (x : ∀ a b h, a + b + h ≤ q → tabQ S.X S.eG a b h ≤ X a b h)
    (yW : YOk q W) (yX : YOk q X) (cW : HClo q κ W) (cX : HClo q κ X) (e : 0 < S.f1.e0 ∧ 0 < S.f2.e0 ∧ 0 < S.n1.e0 ∧ 0 < S.n2.e0)
    (hu : ∀ f ∈ [famQ S.f1 S.g1, famQ S.f2 S.g2], f.u ≤ u f ∧ f.v ≤ κ * u f) :
    In2 q κ (k1Q PD0.KT) W X [famQ S.f1 S.g1, famQ S.f2 S.g2] u [famQ S.n1 S.h1, famQ S.n2 S.h2] Φ where
  k0 := fun a b x => k1N_nn _ a b x
  hf := by simpa using ⟨famN_ok q _ e.1, famN_ok q _ e.2.1⟩
  hg := by simpa using ⟨famN_ok q _ e.2.2.1, famN_ok q _ e.2.2.2⟩
  hu := hu
  yW := yW
  yX := yX
  cW := cW
  cX := cX
  d := d0_up hI (fun a b h => tabN_nn _ _ a b h) (fun a b h => tabN_nn _ _ a b h) w x h.dM
  m := h.m1
end P512L
