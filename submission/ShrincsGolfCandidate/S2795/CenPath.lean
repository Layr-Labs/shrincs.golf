import ShrincsGolfCandidate.S2795.Cover
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Cen
open scoped BigOperators
attribute [local instance 10] Classical.propDecidable
abbrev Wds : Type := (r : Fin 15) → Fin (roundN r)
noncomputable def pathEquiv (U m : Nat) (h : m * U = 64) : Fin m × (Pth U × (Fin 4 × Wds)) ≃ Choice :=
  Equiv.ofBijective (fun x => (⟨Fin.cast h (finProdFinEquiv (x.1, x.2.1.1)),
      fun r => if hr : r.val < 14 then x.2.1.2 ⟨r.val, hr⟩ else Fin.ofNat _ x.2.2.1.val, x.2.2.2⟩ : Choice)) (by
    constructor
    · rintro ⟨a, ⟨b, c⟩, d, e⟩ ⟨a', ⟨b', c'⟩, d', e'⟩ hh
      simp only [Choice.mk.injEq] at hh
      obtain ⟨h1, h2, h3⟩ := hh
      have h1' := finProdFinEquiv.injective (Fin.cast_injective h h1)
      simp only [Prod.mk.injEq] at h1'
      have hc : c = c' := funext fun i => by
        have := congrFun h2 ⟨i.val, by omega⟩
        simpa using this
      have hd : d = d' := by
        have := congrArg Fin.val (congrFun h2 ⟨14, by decide⟩)
        have h4 : 2 ^ roundL 14 = 4 := by decide
        simp only [lt_irrefl, dite_false, Fin.ofNat, h4] at this
        exact Fin.ext (by omega)
      rw [h1'.1, h1'.2, hc, hd, h3]
    · rintro ⟨u, lf, wd⟩
      refine ⟨((finProdFinEquiv.symm (Fin.cast h.symm u)).1, ((finProdFinEquiv.symm (Fin.cast h.symm u)).2, fun i => lf ⟨i.val, by omega⟩),
        Fin.cast (show 2 ^ roundL (14 : Fin 15).val = 4 by decide) (lf (14 : Fin 15)), wd), ?_⟩
      simp only [Choice.mk.injEq, and_true]
      constructor
      · rw [Prod.mk.eta, Equiv.apply_symm_apply]; rfl
      · funext r
        by_cases hr : r.val < 14
        · rw [dif_pos hr]
        · rw [dif_neg hr]
          have : r = (14 : Fin 15) := Fin.ext (by have := r.isLt; change r.val = 14; omega)
          subst this
          exact Fin.ext (Nat.mod_eq_of_lt (lf _).isLt))
end ShrincsGolfCandidate.S2795.Cen
