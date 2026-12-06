import ShrincsGolfCandidate.Caps2833.Semantics.ShaTape
import ShrincsGolf.Oracle

set_option Elab.async false

section
namespace F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators Classical

theorem finite_game {I : Type} [Fintype I] [DecidableEq I] {L R g K E : Nat}
    (hn : 0 < K*R^g+E) (ht : 0 < Fintype.card (I → World L R g K E))
    (zero : Targets L R g)
    (test : (I → Full L R g K E) → (I → Targets L R g) → Bool) :
    (∑ w : I → World L R g K E, if test (fun i => (w i).1) (fun i => draw zero (w i).1)
       then (1:ℚ) else 0) / Fintype.card (I → World L R g K E) ≤
    (∑ w : I → World L R g K E, if test (fun i => (w i).1) (fun i => assigned (w i))
       then (1:ℚ) else 0) / Fintype.card (I → World L R g K E) +
       (Fintype.card I : ℚ)*E/(K*R^g+E : ℕ) := by
  classical
  let T := Fintype.card (I → World L R g K E)
  let N := K*R^g+E
  have tpos : (0:ℚ) < T := by exact_mod_cast ht
  have npos : (0:ℚ) < N := by exact_mod_cast hn
  have one (i : I) : (∑ w : I → World L R g K E, if observed (w i).1 then (0:ℚ) else 1) ≤ T*E/(N:ℚ) := by
    have hc : ((Fintype.card {w : I → World L R g K E // ¬observed (w i).1} : ℚ) * N) = T*E := by
      exact_mod_cast (marginal_cross (L:=L) (R:=R) (g:=g) (K:=K) (E:=E) i)
    apply (le_div_iff₀ npos).mpr
    convert hc.le using 2
    rw [Fintype.card_subtype]
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl;intro w _
    by_cases h : observed (w i).1 <;> simp [h]
  have h := adaptive_event (fun _ : I → World L R g K E => (1:ℚ)) (fun _ => by norm_num)
      id zero (fun _ => test) (T*E/(N:ℚ)) one
  apply (div_le_iff₀ tpos).mpr
  change _ ≤ (_/(T:ℚ) + (Fintype.card I:ℚ)*E/(N:ℚ)) * T
  have resize (a b : ℚ) : (a/T+b*E/(N:ℚ))*T = a+b*(T*E/(N:ℚ)) := by
    field_simp [tpos.ne',npos.ne']
  rw [resize]; exact h

#print axioms finite_game
end F5Caps2837.PrivateGroup
end

section

namespace F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical

/-- Decompose every returned oracle value into the addresses used by private SHA groups and the rest.
The query type need not be finite: the benchmark permits arbitrary positive block lengths. -/
noncomputable def splitOracle {A Q V : Type} (e : A ↪ Q) :
    (Q → V) ≃ (A → V) × ({q : Q // q ∉ Set.range e} → V) where
  toFun H := (fun a => H (e a),fun q => H q.val)
  invFun v q := if h : q ∈ Set.range e then v.1 (Classical.choose h) else v.2 ⟨q,h⟩
  left_inv H := by
    funext q;by_cases h : q ∈ Set.range e
    · simp [h,Classical.choose_spec h]
    · simp [h]
  right_inv v := by
    rcases v with ⟨a,b⟩
    apply Prod.ext
    · funext i;have h : e i ∈ Set.range e := ⟨_,rfl⟩
      simp only [h,dif_pos]
      exact congrArg a (e.injective (Classical.choose_spec h))
    · funext q; simp [q.property]

abbrev PrivateTape (I : Type) := I × Fin 258
abbrev Other (I : Type) (e : PrivateTape I ↪ ShrincsGolf.Query) :=
  {q : ShrincsGolf.Query // q ∉ Set.range e}

noncomputable def separate {I J Q V P : Type} (e : (I×J) ↪ Q) (view : (J → V) ≃ P) :
    (Q → V) ≃ (I → P) × ({q : Q // q ∉ Set.range e} → V) where
  toFun h := (fun i => view (fun j => h (e (i,j))), (splitOracle e h).2)
  invFun v := (splitOracle e).symm (fun ij => view.symm (v.1 ij.1) ij.2,v.2)
  left_inv h := by
    change (splitOracle e).symm (_, _) = h
    apply (splitOracle e).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext ij
      exact congrFun (view.symm_apply_apply (fun j => h (e (ij.1,j)))) ij.2
    · rfl
  right_inv v := by
    rcases v with ⟨table,rest⟩
    apply Prod.ext
    · funext i
      apply view.symm.injective
      rw [Equiv.symm_apply_apply]
      funext j
      have h := congrArg (fun z => z.1 (i,j)) ((splitOracle e).apply_symm_apply
         (fun ij => view.symm (table ij.1) ij.2,rest))
      exact h
    · change ((splitOracle e) ((splitOracle e).symm (fun ij => view.symm (table ij.1) ij.2,rest))).2 = rest
      exact congrArg (fun z : ((I×J) → V) × ({q : Q // q ∉ Set.range e} → V) => z.2) ((splitOracle e).apply_symm_apply (fun ij => view.symm (table ij.1) ij.2,rest))

noncomputable abbrev fullOracle {I : Type} (e : PrivateTape I ↪ ShrincsGolf.Query) :
    (ShrincsGolf.Query → Fin (2^256)) ≃ (I → Planes) × (Other I e → Fin (2^256)) :=
  separate e rawTape

theorem replay_raw {I : Type} (e : PrivateTape I ↪ ShrincsGolf.Query)
    (H : ShrincsGolf.Query → Fin (2^256)) (q : ShrincsGolf.Query) :
  ((fullOracle e).symm (fullOracle e H)) q = H q :=
  congrFun ((fullOracle e).symm_apply_apply H) q

#print axioms fullOracle
#print axioms replay_raw
end F5Caps2837.PrivateGroup
end
