import ShrincsGolfCandidate.Bgs4.Ext2899.DetachedGameR97
import ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97
def MState.isU {G D : Type} : MState G D → Bool
  | .untouched => true
  | _ => false
def MState.isDone {G D : Type} : MState G D → Bool
  | .earlyHit _ _ _ => true
  | .signedFresh _ _ => true
  | .signedEarly _ _ _ => true
  | _ => false
open OracleComp OracleSpec OracleComp.EvalDist in
noncomputable def Prm.accProb {G D : Type} (P : Prm G D) : ENNReal := Pr[= true | P.acc]
end ShrincsGolfCandidate.Bgs4.Ext2899.R97
namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97.DetFM
open ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom
  (GTree Kc qb hitL accA fA sigOut hitN Smp Ans)
set_option linter.unusedSectionVars false
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
def signAll : List Msg → GTree Msg G (Ans 1)
  | [] => .leaf
  | m :: l => .sign m (fun _ => signAll l)
def toG (all : List Msg) : Adv G Msg D → Nat → Nat → (G × Msg → Option D) → List D →
    GTree Msg G (Ans 1)
  | .done, _, _, _, _ => signAll all
  | .hq r m k, rem, srem, mem, ρ =>
      match rem with
      | 0 => signAll all
      | rem' + 1 => .query m r (fun ω =>
          if ω.1 then
            match mem (r, m) with
            | some g => toG all (k (some g)) rem' srem mem ρ
            | none =>
              match ρ with
              | g :: ρ' => toG all (k (some g)) rem' srem (Function.update mem (r, m) (some g)) ρ'
              | [] => signAll all
          else toG all (k none) rem' srem mem ρ)
  | .sign m k, rem, srem, mem, ρ =>
      match rem, srem with
      | rem' + 1, srem' + 1 => .sign m (fun o =>
          match o with
          | none => toG all (k none) rem' srem' mem ρ
          | some (x, _) =>
            match mem (x, m) with
            | some g => toG all (k (some (x, g))) rem' srem' mem ρ
            | none =>
              match ρ with
              | g :: ρ' =>
                  toG all (k (some (x, g))) rem' srem' (Function.update mem (x, m) (some g)) ρ'
              | [] => signAll all)
      | _, _ => signAll all
  | .other k, rem, srem, mem, ρ =>
      match rem with
      | 0 => signAll all
      | rem' + 1 => toG all k rem' srem mem ρ
theorem toG_hq (all : List Msg) (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : Nat)
    (mem : G × Msg → Option D) (ρ : List D) :
    toG all (.hq r m k) (rem + 1) srem mem ρ = .query m r (fun ω =>
      if ω.1 then
        match mem (r, m) with
        | some g => toG all (k (some g)) rem srem mem ρ
        | none =>
          match ρ with
          | g :: ρ' => toG all (k (some g)) rem srem (Function.update mem (r, m) (some g)) ρ'
          | [] => signAll all
      else toG all (k none) rem srem mem ρ) := by
  cases ρ <;> simp only [toG]
def doneSet [Fintype Msg] (c : Core G Msg D) : Finset Msg :=
  Finset.univ.filter fun m => (c.mst m).isDone = true
def memOf (c : Core G Msg D) : G × Msg → Option D :=
  fun z => if (c.mst z.2).hon = some z.1 then (c.mst z.2).dig else (c.cache z).join
section Kc
variable [AddCommGroup G]
def honOf (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (m : Msg) : Option G :=
  fA accA d T (ξ m).1 (ξ m).2
abbrev KC (d : G) (T : ℕ) (t : GTree Msg G (Ans 1)) (S : Msg → Finset G) (Dn : Finset Msg)
    (ξ : Msg → Smp G (Ans 1)) : ℕ :=
  Kc accA d T (hitL (Finset.univ : Finset (Fin 1))) t S Dn ξ
theorem KC_query (d : G) (T : ℕ) (m : Msg) (x : G) (k : Ans 1 → GTree Msg G (Ans 1))
    (S : Msg → Finset G) (Dn : Finset Msg) (ξ : Msg → Smp G (Ans 1)) :
    KC d T (.query m x k) S Dn ξ = KC d T (k ((ξ m).1 x)) (Function.update S m (insert x (S m))) Dn ξ :=
  rfl
theorem KC_sign (d : G) (T : ℕ) (m : Msg) (k : Option (G × Ans 1) → GTree Msg G (Ans 1))
    (S : Msg → Finset G) (Dn : Finset Msg) (ξ : Msg → Smp G (Ans 1)) :
    KC d T (.sign m k) S Dn ξ =
      hitN (hitL (Finset.univ : Finset (Fin 1))) S Dn m (sigOut accA d T (ξ m)) +
        KC d T (k (sigOut accA d T (ξ m))) S (insert m Dn) ξ :=
  rfl
theorem sigOut_eq (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (m : Msg) :
    sigOut accA d T (ξ m) = (honOf d T ξ m).map (fun r => (r, (ξ m).1 r)) := rfl
def hitS (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (S : Msg → Finset G) (Dn : Finset Msg)
    (m : Msg) : Prop :=
  m ∉ Dn ∧ ∃ r, honOf d T ξ m = some r ∧ r ∈ S m
open Classical in
theorem hitN_eq (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (S : Msg → Finset G) (Dn : Finset Msg)
    (m : Msg) :
    hitN (hitL (Finset.univ : Finset (Fin 1))) S Dn m (sigOut accA d T (ξ m)) =
      if hitS d T ξ S Dn m then 1 else 0 := by
  rw [sigOut_eq]
  unfold hitN hitS
  by_cases hm : m ∈ Dn
  · simp [hm]
  · cases h : honOf d T ξ m with
    | none => simp [hm, hitL]
    | some r => simp [hm, hitL, Fin.fin_one_eq_zero]
theorem hitN_congr (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) {S S' : Msg → Finset G}
    {Dn Dn' : Finset Msg} {m : Msg} (h : hitS d T ξ S Dn m ↔ hitS d T ξ S' Dn' m) :
    hitN (hitL (Finset.univ : Finset (Fin 1))) S Dn m (sigOut accA d T (ξ m)) =
      hitN (hitL (Finset.univ : Finset (Fin 1))) S' Dn' m (sigOut accA d T (ξ m)) := by
  classical
  rw [hitN_eq, hitN_eq]
  by_cases h1 : hitS d T ξ S Dn m
  · rw [if_pos h1, if_pos (h.mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.mpr h2))]
theorem hitS_query (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (S : Msg → Finset G) (Dn : Finset Msg)
    (m : Msg) (x : G) (m' : Msg) :
    hitS d T ξ (Function.update S m (insert x (S m))) Dn m' ↔
      hitS d T ξ S Dn m' ∨ (m' = m ∧ m ∉ Dn ∧ honOf d T ξ m = some x) := by
  unfold hitS
  by_cases hm : m' = m
  · subst hm
    simp only [Function.update_self, Finset.mem_insert, true_and]
    constructor
    · rintro ⟨hD, r, hr, hrx | hrS⟩
      · subst hrx; exact Or.inr ⟨hD, hr⟩
      · exact Or.inl ⟨hD, r, hr, hrS⟩
    · rintro (⟨hD, r, hr, hrS⟩ | ⟨hD, hr⟩)
      · exact ⟨hD, r, hr, Or.inr hrS⟩
      · exact ⟨hD, x, hr, Or.inl rfl⟩
  · simp only [Function.update_of_ne hm, hm, false_and, or_false]
theorem hitS_insert (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (S : Msg → Finset G) (Dn : Finset Msg)
    (m m' : Msg) : hitS d T ξ S (insert m Dn) m' ↔ m' ≠ m ∧ hitS d T ξ S Dn m' := by
  unfold hitS
  simp only [Finset.mem_insert, not_or]
  tauto
theorem Kc_congr (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) :
    ∀ (t : GTree Msg G (Ans 1)) (S S' : Msg → Finset G) (Dn Dn' : Finset Msg),
      (∀ m, (m ∈ Dn ∨ honOf d T ξ m = none) ↔ (m ∈ Dn' ∨ honOf d T ξ m = none)) →
      (∀ m, hitS d T ξ S Dn m ↔ hitS d T ξ S' Dn' m) →
      KC d T t S Dn ξ = KC d T t S' Dn' ξ := by
  intro t
  induction t with
  | leaf => intro _ _ _ _ _ _; rfl
  | query m x k ih =>
    intro S S' Dn Dn' h1 h2
    rw [KC_query, KC_query]
    apply ih _ _ _ _ _ h1
    intro m'
    rw [hitS_query, hitS_query]
    have hD : honOf d T ξ m = some x → (m ∉ Dn ↔ m ∉ Dn') := by
      intro hx
      have := h1 m
      rw [hx] at this
      simp only [reduceCtorEq, or_false] at this
      exact not_congr this
    constructor
    · rintro (h | ⟨rfl, hDn, hx⟩)
      · exact Or.inl ((h2 m').mp h)
      · exact Or.inr ⟨rfl, (hD hx).mp hDn, hx⟩
    · rintro (h | ⟨rfl, hDn, hx⟩)
      · exact Or.inl ((h2 m').mpr h)
      · exact Or.inr ⟨rfl, (hD hx).mpr hDn, hx⟩
  | sign m k ih =>
    intro S S' Dn Dn' h1 h2
    rw [KC_sign, KC_sign, hitN_congr d T ξ (h2 m)]
    congr 1
    apply ih _ _ _ _ _ _ _
    · intro m'
      simp only [Finset.mem_insert]
      have := h1 m'
      tauto
    · intro m'
      rw [hitS_insert, hitS_insert, h2 m']
def SA : GTree Msg G (Ans 1) → Finset Msg → Prop
  | .leaf, Dn => ∀ m, m ∈ Dn
  | .query _ _ k, Dn => ∀ ω, SA (k ω) Dn
  | .sign m k, Dn => ∀ o, SA (k o) (insert m Dn)
theorem KC_ins_irrel (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (t : GTree Msg G (Ans 1))
    (S : Msg → Finset G) (Dn : Finset Msg) (m : Msg) (r : G)
    (h : honOf d T ξ m ≠ some r ∨ m ∈ Dn) :
    KC d T t (Function.update S m (insert r (S m))) Dn ξ = KC d T t S Dn ξ := by
  apply Kc_congr d T ξ t _ _ _ _ (fun _ => Iff.rfl)
  intro m'
  rw [hitS_query]
  constructor
  · rintro (h1 | ⟨rfl, hD, hx⟩)
    · exact h1
    · rcases h with h | h
      · exact absurd hx h
      · exact absurd h hD
  · exact Or.inl
theorem KC_toG_hq_mem (d : G) (T : ℕ) (all : List Msg) (r : G) (m : Msg) (k : Option D → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) (S : Msg → Finset G) (Dn : Finset Msg)
    (ξ : Msg → Smp G (Ans 1)) (g : D) (hω : ((ξ m).1 r).1 = true) (hmem : mem (r, m) = some g) :
    KC d T (toG all (.hq r m k) (rem + 1) srem mem ρ) S Dn ξ =
      KC d T (toG all (k (some g)) rem srem mem ρ) (Function.update S m (insert r (S m))) Dn ξ := by
  rw [toG_hq, KC_query]
  simp only [hω, hmem, ↓reduceIte]
theorem KC_toG_hq_pop (d : G) (T : ℕ) (all : List Msg) (r : G) (m : Msg) (k : Option D → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (g : D) (ρ : List D) (S : Msg → Finset G)
    (Dn : Finset Msg) (ξ : Msg → Smp G (Ans 1)) (hω : ((ξ m).1 r).1 = true) (hmem : mem (r, m) = none) :
    KC d T (toG all (.hq r m k) (rem + 1) srem mem (g :: ρ)) S Dn ξ =
      KC d T (toG all (k (some g)) rem srem (Function.update mem (r, m) (some g)) ρ)
        (Function.update S m (insert r (S m))) Dn ξ := by
  rw [toG_hq, KC_query]
  simp only [hω, hmem, ↓reduceIte]
theorem KC_toG_hq_rej (d : G) (T : ℕ) (all : List Msg) (r : G) (m : Msg) (k : Option D → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) (S : Msg → Finset G) (Dn : Finset Msg)
    (ξ : Msg → Smp G (Ans 1)) (hω : ((ξ m).1 r).1 = false) :
    KC d T (toG all (.hq r m k) (rem + 1) srem mem ρ) S Dn ξ =
      KC d T (toG all (k none) rem srem mem ρ) (Function.update S m (insert r (S m))) Dn ξ := by
  rw [toG_hq, KC_query]
  simp only [hω, Bool.false_eq_true, ↓reduceIte]
end Kc
section Qb
variable [Fintype G]
end Qb
end ShrincsGolfCandidate.Bgs4.Ext2899.R97.DetFM
