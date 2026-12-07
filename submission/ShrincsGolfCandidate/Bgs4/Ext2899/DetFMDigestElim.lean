import ShrincsGolfCandidate.Bgs4.Ext2899.DetachedGameR97
import ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom

/-!
# EXT-14 · Digest elimination: the per-stream `GTree` of an R97 adversary (`DetFMDigestElim.lean`)

EXT-10 §3.4, steps 1 and 3. In the detached game `R97.detGame` every digest the adversary sees is a
fresh `dist` draw: a fresh accepted `H_msg` answer (`hqFresh`), an early hit (`popOr dist []`) and a
fresh signature (`popOr dist []`). Pre-sample all of them as one iid stream `ρ` (consumed in order of
first reveal). For a **fixed** `ρ` the adversary no longer branches on digests: it is a decision tree
over acceptance bits and signer outputs only, i.e. an EXT-2 `GTree` over `Ans 1 = Bool × Fin 1`.

`toG all adv rem srem mem ρ` is that tree. It tracks only what the adversary has seen:
* `mem (r, m) = some g` iff the digest `g` of `(r, m)` was already revealed;
* `.hq r m k ↦ .query m r`: on an accepted answer the adversary gets the stored digest, or the next
  stream entry (stored); on a rejected answer it gets `none`;
* `.sign m k ↦ .sign m`: `none` stays `none`; `(x, ·)` gets the stored digest of `(x, m)` or the next
  stream entry;
* `.other k ↦ k` (it costs budget but reveals nothing);
* whenever the R97 run stops (`done`, or a budget is exhausted) the tree **signs every message**
  (`signAll all`). Signing is free in `qb`, and it makes EXT-2's sign-time hit count `Kc` equal to
  R97's query-time early-hit count (`Kc_hit`).

The `Kc` lemmas proved here are the pathwise half of the bridge:
* `Kc_congr`: `Kc` depends on `(S, D)` only through, per message, "dead" (`m ∈ D` or no honest point)
  and "hit" (`m ∉ D` and the honest point is in `S m`);
* `Kc_hit`: on a tree that signs every message on every path, an already-queried honest point of an
  unsigned message is worth exactly `1` and the message can be moved to the signed set;
* `Kc_signAll_empty`: signing everything with nothing queried yields `0`;
* `qb_toG`: `qb (toG … rem …) ≤ rem`, so `n = 1` and `qb t ≤ Q` in EXT-2's theorem.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97

/-- Untouched message state. -/
def MState.isU {G D : Type} : MState G D → Bool
  | .untouched => true
  | _ => false

/-- The message already had its early hit, or was signed. -/
def MState.isDone {G D : Type} : MState G D → Bool
  | .earlyHit _ _ _ => true
  | .signedFresh _ _ => true
  | .signedEarly _ _ _ => true
  | _ => false

open OracleComp OracleSpec OracleComp.EvalDist in
/-- The acceptance probability `p = Pr[acc = true]` of one `H_msg` answer. -/
noncomputable def Prm.accProb {G D : Type} (P : Prm G D) : ENNReal := Pr[= true | P.acc]

end ShrincsGolfCandidate.Bgs4.Ext2899.R97

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97.DetFM

open ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom
  (GTree Kc qb hitL accA fA sigOut hitN Smp Ans)

set_option linter.unusedSectionVars false

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 1. The projection -/

/-- Sign the messages of `l` in order, then stop. -/
def signAll : List Msg → GTree Msg G (Ans 1)
  | [] => .leaf
  | m :: l => .sign m (fun _ => signAll l)

/-- **Digest elimination + projection.** The `GTree` that an R97 adversary becomes once the fresh
    digests are fixed to the stream `ρ` (consumed in order of first reveal). `mem` is the digest memory
    of the adversary's view; `all` lists every message (signed at every stop). -/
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

theorem toG_sign (all : List Msg) (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : Nat)
    (mem : G × Msg → Option D) (ρ : List D) :
    toG all (.sign m k) (rem + 1) (srem + 1) mem ρ = .sign m (fun o =>
      match o with
      | none => toG all (k none) rem srem mem ρ
      | some (x, _) =>
        match mem (x, m) with
        | some g => toG all (k (some (x, g))) rem srem mem ρ
        | none =>
          match ρ with
          | g :: ρ' => toG all (k (some (x, g))) rem srem (Function.update mem (x, m) (some g)) ρ'
          | [] => signAll all) := by
  simp only [toG]

theorem toG_other (all : List Msg) (k : Adv G Msg D) (rem srem : Nat) (mem : G × Msg → Option D)
    (ρ : List D) : toG all (.other k) (rem + 1) srem mem ρ = toG all k rem srem mem ρ := rfl

theorem toG_done (all : List Msg) (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) :
    toG all (.done : Adv G Msg D) rem srem mem ρ = signAll all := rfl

theorem toG_hq_zero (all : List Msg) (r : G) (m : Msg) (k : Option D → Adv G Msg D) (srem : Nat)
    (mem : G × Msg → Option D) (ρ : List D) : toG all (.hq r m k) 0 srem mem ρ = signAll all := rfl

theorem toG_other_zero (all : List Msg) (k : Adv G Msg D) (srem : Nat) (mem : G × Msg → Option D)
    (ρ : List D) : toG all (.other k) 0 srem mem ρ = signAll all := rfl

theorem toG_sign_zero (all : List Msg) (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : Nat)
    (mem : G × Msg → Option D) (ρ : List D) (h : rem = 0 ∨ srem = 0) :
    toG all (.sign m k) rem srem mem ρ = signAll all := by
  rcases h with rfl | rfl
  · rfl
  · cases rem <;> rfl

/-! ### 2. Views of an R97 core read by the projection -/

/-- Messages that are early-hit or signed (EXT-2's "already counted / closed" set). -/
def doneSet [Fintype Msg] (c : Core G Msg D) : Finset Msg :=
  Finset.univ.filter fun m => (c.mst m).isDone = true

/-- The digest memory of the adversary's view of a core: the honest digest once revealed,
    otherwise the cached fresh digest. -/
def memOf (c : Core G Msg D) : G × Msg → Option D :=
  fun z => if (c.mst z.2).hon = some z.1 then (c.mst z.2).dig else (c.cache z).join

/-! ### 3. Pathwise facts about `Kc` -/

section Kc

variable [AddCommGroup G]

/-- The honest (signer) point of message `m` in the eager sample `ξ`. -/
def honOf (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (m : Msg) : Option G :=
  fA accA d T (ξ m).1 (ξ m).2

/-- EXT-2's early-hit count with `n = 1`, `L = univ`. -/
abbrev KC (d : G) (T : ℕ) (t : GTree Msg G (Ans 1)) (S : Msg → Finset G) (Dn : Finset Msg)
    (ξ : Msg → Smp G (Ans 1)) : ℕ :=
  Kc accA d T (hitL (Finset.univ : Finset (Fin 1))) t S Dn ξ

theorem KC_leaf (d : G) (T : ℕ) (S : Msg → Finset G) (Dn : Finset Msg) (ξ : Msg → Smp G (Ans 1)) :
    KC d T .leaf S Dn ξ = 0 := rfl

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

/-- "Hit": unsigned, and the honest point is already queried. -/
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

theorem hitN_empty (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (Dn : Finset Msg) (m : Msg) :
    hitN (hitL (Finset.univ : Finset (Fin 1))) (fun _ => (∅ : Finset G)) Dn m (sigOut accA d T (ξ m)) = 0 := by
  classical
  rw [hitN_eq, if_neg]
  rintro ⟨_, r, _, hr⟩
  exact Finset.notMem_empty r hr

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

/-- **`Kc` depends on `(S, D)` only through the per-message dead/hit status.** -/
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

/-- Every path of `t`, started with signed set `Dn`, signs every message before it stops. -/
def SA : GTree Msg G (Ans 1) → Finset Msg → Prop
  | .leaf, Dn => ∀ m, m ∈ Dn
  | .query _ _ k, Dn => ∀ ω, SA (k ω) Dn
  | .sign m k, Dn => ∀ o, SA (k o) (insert m Dn)

/-- **Hit lemma.** If every path signs every message, an unsigned message whose honest point is
    already queried contributes exactly one hit, and can be moved to the signed set. -/
theorem Kc_hit (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (m : Msg) (x : G)
    (hx : honOf d T ξ m = some x) :
    ∀ (t : GTree Msg G (Ans 1)) (S S' : Msg → Finset G) (Dn : Finset Msg),
      SA t Dn → m ∉ Dn → x ∈ S m → (∀ m', m' ≠ m → S' m' = S m') →
      KC d T t S Dn ξ = 1 + KC d T t S' (insert m Dn) ξ := by
  intro t
  induction t with
  | leaf =>
    intro S S' Dn hSA hm _ _
    exact absurd (hSA m) hm
  | query m' y k ih =>
    intro S S' Dn hSA hm hxS hS'
    rw [KC_query, KC_query]
    apply ih _ _ _ _ (hSA _) hm
    · by_cases h : m = m'
      · subst h; rw [Function.update_self]; exact Finset.mem_insert_of_mem hxS
      · rw [Function.update_of_ne h]; exact hxS
    · intro m'' hm''
      by_cases h : m'' = m'
      · subst h; rw [Function.update_self, Function.update_self, hS' m'' hm'']
      · rw [Function.update_of_ne h, Function.update_of_ne h, hS' m'' hm'']
  | sign m' k ih =>
    intro S S' Dn hSA hm hxS hS'
    classical
    rw [KC_sign, KC_sign]
    by_cases h : m' = m
    · subst h
      rw [hitN_eq, hitN_eq, if_pos ⟨hm, x, hx, hxS⟩, if_neg (fun h' => h'.1 (Finset.mem_insert_self _ _)),
        Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      have hc := Kc_congr d T ξ (k (sigOut accA d T (ξ m'))) S S' (insert m' Dn) (insert m' Dn)
        (fun _ => Iff.rfl) (by
          intro m''
          rw [hitS_insert, hitS_insert]
          constructor
          · rintro ⟨hne, hh⟩; refine ⟨hne, ?_⟩; unfold hitS at hh ⊢; rw [hS' m'' hne]; exact hh
          · rintro ⟨hne, hh⟩; refine ⟨hne, ?_⟩; unfold hitS at hh ⊢; rw [← hS' m'' hne]; exact hh)
      rw [hc]; ring
    · have hN : hitN (hitL (Finset.univ : Finset (Fin 1))) S Dn m' (sigOut accA d T (ξ m')) =
          hitN (hitL (Finset.univ : Finset (Fin 1))) S' (insert m Dn) m' (sigOut accA d T (ξ m')) := by
        apply hitN_congr
        rw [hitS_insert]
        unfold hitS
        rw [hS' m' h]
        tauto
      rw [hN, ih _ _ _ _ (hSA _) (by simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm h, hm⟩) hxS hS',
        Finset.insert_comm]
      ring

/-- Signing everything with nothing queried produces no hit. -/
theorem Kc_signAll_empty (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) :
    ∀ (l : List Msg) (Dn : Finset Msg), KC d T (signAll l) (fun _ => ∅) Dn ξ = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons m l ih =>
    intro Dn
    show KC d T (.sign m (fun _ => signAll l)) (fun _ => ∅) Dn ξ = 0
    rw [KC_sign, hitN_empty, ih]

theorem SA_signAll : ∀ (l : List Msg) (Dn : Finset Msg), (∀ m, m ∈ Dn ∨ m ∈ l) →
    SA (G := G) (signAll l) Dn := by
  intro l
  induction l with
  | nil => intro Dn h m; simpa using h m
  | cons m l ih =>
    intro Dn h o
    apply ih
    intro m'
    rcases h m' with h1 | h1
    · exact Or.inl (Finset.mem_insert_of_mem h1)
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr h1

theorem SA_toG (all : List Msg) (hall : ∀ m, m ∈ all) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) (Dn : Finset Msg),
      SA (toG all adv rem srem mem ρ) Dn := by
  have hsa : ∀ Dn, SA (G := G) (signAll all) Dn := fun Dn => SA_signAll all Dn (fun m => Or.inr (hall m))
  intro adv
  induction adv with
  | done => intro _ _ _ _ Dn; exact hsa Dn
  | hq r m k ih =>
    intro rem srem mem ρ Dn
    cases rem with
    | zero => exact hsa Dn
    | succ rem =>
      rw [toG_hq]
      intro ω
      dsimp only
      split
      · split
        · exact ih _ _ _ _ _ _
        · split
          · exact ih _ _ _ _ _ _
          · exact hsa Dn
      · exact ih _ _ _ _ _ _
  | sign m k ih =>
    intro rem srem mem ρ Dn
    cases rem with
    | zero => exact hsa Dn
    | succ rem =>
      cases srem with
      | zero => exact hsa Dn
      | succ srem =>
        rw [toG_sign]
        intro o
        dsimp only
        split
        · exact ih _ _ _ _ _ _
        · split
          · exact ih _ _ _ _ _ _
          · split
            · exact ih _ _ _ _ _ _
            · exact hsa _
  | other k ih =>
    intro rem srem mem ρ Dn
    cases rem with
    | zero => exact hsa Dn
    | succ rem => exact ih _ _ _ _ _

/-! ### 4. One projected step, read on an eager sample -/

/-- Inserting a queried point that is not the honest point (or of a closed message) is invisible. -/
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

/-- Closing a message without an honest point is invisible. -/
theorem KC_ins_dead (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (t : GTree Msg G (Ans 1))
    (S : Msg → Finset G) (Dn : Finset Msg) (m : Msg) (h : honOf d T ξ m = none) :
    KC d T t S (insert m Dn) ξ = KC d T t S Dn ξ := by
  apply Kc_congr d T ξ t _ _ _ _
  · intro m'
    simp only [Finset.mem_insert]
    by_cases hm : m' = m
    · subst hm; simp [h]
    · simp [hm]
  · intro m'
    rw [hitS_insert]
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      rintro rfl
      obtain ⟨_, r, hr, _⟩ := h'
      rw [h] at hr; cases hr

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

theorem KC_toG_sign_none (d : G) (T : ℕ) (all : List Msg) (m : Msg) (k : Option (G × D) → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) (Dn : Finset Msg)
    (ξ : Msg → Smp G (Ans 1)) (hx : honOf d T ξ m = none) :
    KC d T (toG all (.sign m k) (rem + 1) (srem + 1) mem ρ) (fun _ => ∅) Dn ξ =
      KC d T (toG all (k none) rem srem mem ρ) (fun _ => ∅) (insert m Dn) ξ := by
  rw [toG_sign, KC_sign, hitN_empty, zero_add, sigOut_eq, hx]
  rfl

theorem KC_toG_sign_mem (d : G) (T : ℕ) (all : List Msg) (m : Msg) (k : Option (G × D) → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) (Dn : Finset Msg)
    (ξ : Msg → Smp G (Ans 1)) (x : G) (g : D) (hx : honOf d T ξ m = some x) (hmem : mem (x, m) = some g) :
    KC d T (toG all (.sign m k) (rem + 1) (srem + 1) mem ρ) (fun _ => ∅) Dn ξ =
      KC d T (toG all (k (some (x, g))) rem srem mem ρ) (fun _ => ∅) (insert m Dn) ξ := by
  rw [toG_sign, KC_sign, hitN_empty, zero_add, sigOut_eq, hx]
  simp only [Option.map_some, hmem]

theorem KC_toG_sign_pop (d : G) (T : ℕ) (all : List Msg) (m : Msg) (k : Option (G × D) → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (g : D) (ρ : List D) (Dn : Finset Msg)
    (ξ : Msg → Smp G (Ans 1)) (x : G) (hx : honOf d T ξ m = some x) (hmem : mem (x, m) = none) :
    KC d T (toG all (.sign m k) (rem + 1) (srem + 1) mem (g :: ρ)) (fun _ => ∅) Dn ξ =
      KC d T (toG all (k (some (x, g))) rem srem (Function.update mem (x, m) (some g)) ρ) (fun _ => ∅)
        (insert m Dn) ξ := by
  rw [toG_sign, KC_sign, hitN_empty, zero_add, sigOut_eq, hx]
  simp only [Option.map_some, hmem]

end Kc

section Qb

variable [Fintype G]

theorem qb_signAll : ∀ l : List Msg, qb (signAll (G := G) l) = 0 := by
  intro l
  induction l with
  | nil => rfl
  | cons m l ih =>
    show (Finset.univ.sup fun _ => qb (signAll (G := G) l)) = 0
    rw [ih]
    exact Nat.le_zero.mp (Finset.sup_le fun _ _ => le_rfl)

/-- The projected tree makes at most `rem` `H_msg` queries on every path. -/
theorem qb_toG (all : List Msg) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D),
      qb (toG all adv rem srem mem ρ) ≤ rem := by
  intro adv
  induction adv with
  | done => intro rem _ _ _; rw [toG, qb_signAll]; exact Nat.zero_le _
  | hq r m k ih =>
    intro rem srem mem ρ
    cases rem with
    | zero => show qb (signAll (G := G) all) ≤ 0; rw [qb_signAll]
    | succ rem =>
      rw [toG_hq]
      simp only [qb]
      rw [Nat.add_comm]
      apply Nat.add_le_add_right
      apply Finset.sup_le
      intro ω _
      split
      · split
        · exact ih _ _ _ _ _
        · split
          · exact ih _ _ _ _ _
          · rw [qb_signAll]; exact Nat.zero_le _
      · exact ih _ _ _ _ _
  | sign m k ih =>
    intro rem srem mem ρ
    cases rem with
    | zero => show qb (signAll (G := G) all) ≤ 0; rw [qb_signAll]
    | succ rem =>
      cases srem with
      | zero => show qb (signAll (G := G) all) ≤ rem + 1; rw [qb_signAll]; exact Nat.zero_le _
      | succ srem =>
        rw [toG_sign]
        simp only [qb]
        apply Finset.sup_le
        intro o _
        refine le_trans ?_ (Nat.le_succ rem)
        split
        · exact ih _ _ _ _ _
        · split
          · exact ih _ _ _ _ _
          · split
            · exact ih _ _ _ _ _
            · rw [qb_signAll]; exact Nat.zero_le _
  | other k ih =>
    intro rem srem mem ρ
    cases rem with
    | zero => show qb (signAll (G := G) all) ≤ 0; rw [qb_signAll]
    | succ rem => exact le_trans (ih _ _ _ _) (Nat.le_succ rem)

end Qb

end ShrincsGolfCandidate.Bgs4.Ext2899.R97.DetFM
