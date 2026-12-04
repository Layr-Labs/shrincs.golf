/-
EXT stream (extraction / classification). Gap (iii) of `big/PROOF-PLAN.md` 5.3, combinatorial half:
the forward closure of the slot values that the signatures of one HG-WOTS child reveal is exactly the
predicate `Cover.Derivable` whose law the cover certificate (`BigRung/Cover`) computes.

The node graph of one child with parameters `(k, s, w, d_g, j, w2, d_h)`:
* `Slot.chain g i p`: position `p` of chain `i` of group `g` (position `w - 1` is the chain end);
* `Slot.group g p`: position `p` of the group chain of group `g` (position `0` is the group compression of
  the `s` chain ends of the group, position `w2 - 1` the group-chain end);
* the child public key is the compression of the `k` group-chain ends (it is not a slot: it is a 128-bit
  value, never carried by a child signature; `pk_computable_iff` below).

`Slot`, `carried`, `Closure`, `Stepped` and the statements `closure_eq_derivable`,
`not_derivable_gives_step` are verbatim those of `Skeleton/Coverage.lean` (namespace `ChildClosure`); this
module proves them and adds:
* `closure_iff_exposed`: the closure of the slots revealed by a set `A` of signed codewords, in closed form
  (`Exposed`, with natural-number positions `ExposedChain`, `ExposedGroup` for the hash-level modules);
* `carried_subset_closure_iff`, `not_derivableFrom_gives_step`: the two statements for a history given as a
  set of codewords (`DerivableFrom`, the predicate `Mix.DerivableFrom` of the mixture bound);
* all-or-nothing of the compression inputs (`big/SECURITY.md` section 3): the `s` chain ends of a group are
  all in the closure (the group was revealed at least once) or all outside; the `k` group-chain ends are
  all in the closure (the child signed at least once) or all outside.

The three subtleties of `notes/KILLTEST-COVER.md` section 9 show up as follows. Empty maximum: the closure
of the empty set is empty (`0 < s` is needed: with `s = 0` the group compression has no input and every
group chain would be free). "Revealed at least once" exposes the whole group chain: rule `Closure.start`.
A group hidden every time exposes only its largest group-chain distance: rule `Closure.gstep` from the
carried group-chain slots.

No `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound` (printed at the end).
-/
import Mathlib.Data.Set.List
import ShrincsGolfCandidate.BigRung.Cover.Defs

namespace ShrincsGolfCandidate.BigRung.Sec.Extract

namespace ChildClosure

variable (P : Cover.Params)

/-- A slot of a child: position `p` of chain `i` of group `g`, or position `p` of the group chain of `g`.
These are the 129-bit values a child signature can carry. Position `w - 1` (`w2 - 1`) is the chain end. -/
inductive Slot where
  | chain (g : Fin P.k) (i : Fin P.s) (p : Fin P.w)
  | group (g : Fin P.k) (p : Fin P.w2)

variable {P}

/-- The slots that the signature of a codeword carries: for a revealed group, position `w - 1 - a_i` of
each chain; for a hidden group, position `w2 - 1 - b` of the group chain. -/
def carried (c : Cover.Codeword P) : Set (Slot P)
  | .chain g i p => ∃ a, c.1 g = .inl a ∧ (p : ℕ) + (a.1 i : ℕ) = P.w - 1
  | .group g p => ∃ b : Fin P.w2, c.1 g = .inr b ∧ (p : ℕ) + (b : ℕ) = P.w2 - 1

/-- Forward closure: what the honest calls compute from a set of slot values. A chain step (FSTEP), the
group compression once every chain end of the group is known (FGRP), a group-chain step (FGSTEP).
Nothing leads into a chain from above, and nothing leads from one child to another. -/
inductive Closure (S : Set (Slot P)) : Slot P → Prop
  | base {y : Slot P} : y ∈ S → Closure S y
  | step {g : Fin P.k} {i : Fin P.s} {p q : Fin P.w} :
      Closure S (.chain g i p) → (p : ℕ) + 1 = (q : ℕ) → Closure S (.chain g i q)
  | start {g : Fin P.k} {q : Fin P.w2} (ends : Fin P.s → Fin P.w) :
      (∀ i, (ends i : ℕ) + 1 = P.w) → (∀ i, Closure S (.chain g i (ends i))) →
      (q : ℕ) = 0 → Closure S (.group g q)
  | gstep {g : Fin P.k} {p q : Fin P.w2} :
      Closure S (.group g p) → (p : ℕ) + 1 = (q : ℕ) → Closure S (.group g q)

/-- The verifier makes a chain-step call whose input is this slot value: the slot is not a chain end. -/
def Stepped : Slot P → Prop
  | .chain _ _ p => (p : ℕ) + 1 < P.w
  | .group _ p => (p : ℕ) + 1 < P.w2

/-! ### Basic facts -/

theorem mem_carried_chain (c : Cover.Codeword P) (g : Fin P.k) (i : Fin P.s) (p : Fin P.w) :
    Slot.chain g i p ∈ carried c ↔ ∃ a, c.1 g = .inl a ∧ (p : ℕ) + (a.1 i : ℕ) = P.w - 1 := Iff.rfl

theorem mem_carried_group (c : Cover.Codeword P) (g : Fin P.k) (p : Fin P.w2) :
    Slot.group g p ∈ carried c ↔ ∃ b : Fin P.w2, c.1 g = .inr b ∧ (p : ℕ) + (b : ℕ) = P.w2 - 1 := Iff.rfl

/-- The closure is monotone in the set of known slots. -/
theorem Closure.mono {S T : Set (Slot P)} (hST : S ⊆ T) {y : Slot P} (h : Closure S y) : Closure T y := by
  induction h with
  | base hy => exact .base (hST hy)
  | step _ hpq ih => exact .step ih hpq
  | start ends hends _ hq ih => exact .start ends hends ih hq
  | gstep _ hpq ih => exact .gstep ih hpq

/-- Closing twice adds nothing. -/
theorem Closure.idem {S : Set (Slot P)} {y : Slot P} (h : Closure {z | Closure S z} y) : Closure S y := by
  induction h with
  | base hy => exact hy
  | step _ hpq ih => exact .step ih hpq
  | start ends hends _ hq ih => exact .start ends hends ih hq
  | gstep _ hpq ih => exact .gstep ih hpq

/-- Forward along a chain: a known position makes every later position of the same chain known. -/
theorem Closure.chain_mono {S : Set (Slot P)} {g : Fin P.k} {i : Fin P.s} {p q : Fin P.w}
    (h : Closure S (.chain g i p)) (hpq : (p : ℕ) ≤ (q : ℕ)) : Closure S (.chain g i q) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpq
  induction d generalizing q with
  | zero =>
    have hq : p = q := Fin.ext (by omega)
    exact hq ▸ h
  | succ d ih =>
    have hq' : (q : ℕ) - 1 < P.w := by have := q.isLt; omega
    have hprev : Closure S (.chain g i ⟨(q : ℕ) - 1, hq'⟩) :=
      ih (q := ⟨(q : ℕ) - 1, hq'⟩) (by show (p : ℕ) ≤ (q : ℕ) - 1; omega)
        (by show (q : ℕ) - 1 = (p : ℕ) + d; omega)
    exact .step hprev (by show (q : ℕ) - 1 + 1 = (q : ℕ); omega)

/-- Forward along a group chain. -/
theorem Closure.group_mono {S : Set (Slot P)} {g : Fin P.k} {p q : Fin P.w2}
    (h : Closure S (.group g p)) (hpq : (p : ℕ) ≤ (q : ℕ)) : Closure S (.group g q) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpq
  induction d generalizing q with
  | zero =>
    have hq : p = q := Fin.ext (by omega)
    exact hq ▸ h
  | succ d ih =>
    have hq' : (q : ℕ) - 1 < P.w2 := by have := q.isLt; omega
    have hprev : Closure S (.group g ⟨(q : ℕ) - 1, hq'⟩) :=
      ih (q := ⟨(q : ℕ) - 1, hq'⟩) (by show (p : ℕ) ≤ (q : ℕ) - 1; omega)
        (by show (q : ℕ) - 1 = (p : ℕ) + d; omega)
    exact .gstep hprev (by show (q : ℕ) - 1 + 1 = (q : ℕ); omega)

/-! ### The closure of what a set of signatures reveals, in closed form -/

/-- The slots revealed by the signatures of a set `A` of codewords of this child. -/
def revealed (A : Set (Cover.Codeword P)) : Set (Slot P) := {y | ∃ u ∈ A, y ∈ carried u}

theorem revealed_mono {A B : Set (Cover.Codeword P)} (hAB : A ⊆ B) : revealed A ⊆ revealed B :=
  fun _ ⟨u, hu, hy⟩ => ⟨u, hAB hu, hy⟩

/-- The slots revealed by a list of signatures (the form of `Skeleton/Coverage.lean`). -/
theorem iUnion_carried_eq_revealed {x : ℕ} (h : Fin x → Cover.Codeword P) :
    (⋃ t, carried (h t)) = revealed (Set.range h) := by
  ext y
  simp only [Set.mem_iUnion, revealed, Set.mem_ofPred_eq, Set.exists_range_iff]

/-- Position `p` (a natural number) of chain `i` of group `g` is at or above a node of that chain carried
by some signature of `A`: some signature reveals `g` with a distance `a_i ≥ w - 1 - p`. -/
def ExposedChain (A : Set (Cover.Codeword P)) (g : Fin P.k) (i : Fin P.s) (p : ℕ) : Prop :=
  ∃ u ∈ A, ∃ a, u.1 g = .inl a ∧ P.w - 1 ≤ p + (a.1 i : ℕ)

/-- Position `p` of the group chain of `g` is known: some signature of `A` reveals `g` (then the whole
group chain is known), or some signature hides `g` with a distance `b ≥ w2 - 1 - p`. -/
def ExposedGroup (A : Set (Cover.Codeword P)) (g : Fin P.k) (p : ℕ) : Prop :=
  (∃ u ∈ A, (u.1 g).isLeft) ∨ ∃ u ∈ A, ∃ b : Fin P.w2, u.1 g = .inr b ∧ P.w2 - 1 ≤ p + (b : ℕ)

/-- The forward closure of `revealed A`, slot by slot (`closure_iff_exposed`). -/
def Exposed (A : Set (Cover.Codeword P)) : Slot P → Prop
  | .chain g i p => ExposedChain A g i p
  | .group g p => ExposedGroup A g p

theorem ExposedChain.mono {A B : Set (Cover.Codeword P)} (hAB : A ⊆ B) {g : Fin P.k} {i : Fin P.s}
    {p q : ℕ} (hpq : p ≤ q) (h : ExposedChain A g i p) : ExposedChain B g i q := by
  obtain ⟨u, hu, a, ha, hle⟩ := h
  exact ⟨u, hAB hu, a, ha, by omega⟩

theorem ExposedGroup.mono {A B : Set (Cover.Codeword P)} (hAB : A ⊆ B) {g : Fin P.k} {p q : ℕ}
    (hpq : p ≤ q) (h : ExposedGroup A g p) : ExposedGroup B g q := by
  rcases h with ⟨u, hu, hl⟩ | ⟨u, hu, b, hb, hle⟩
  · exact Or.inl ⟨u, hAB hu, hl⟩
  · exact Or.inr ⟨u, hAB hu, b, hb, by omega⟩

/-- Nothing below the lowest carried node of a chain is in the closure, and a chain of a group that no
signature revealed is entirely outside; a group chain is entirely inside as soon as one signature
revealed the group. -/
theorem Closure.exposed (hs : 0 < P.s) {A : Set (Cover.Codeword P)} {y : Slot P}
    (h : Closure (revealed A) y) : Exposed A y := by
  induction h with
  | @base y hy =>
    obtain ⟨u, hu, hyu⟩ := hy
    cases y with
    | chain g i p =>
      obtain ⟨a, ha, hp⟩ := hyu
      exact ⟨u, hu, a, ha, by omega⟩
    | group g p =>
      obtain ⟨b, hb, hp⟩ := hyu
      exact Or.inr ⟨u, hu, b, hb, by omega⟩
  | @step g i p q _ hpq ih =>
    obtain ⟨u, hu, a, ha, hle⟩ := ih
    exact ⟨u, hu, a, ha, by omega⟩
  | @start g q ends hends _ hq ih =>
    obtain ⟨u, hu, a, ha, -⟩ := ih ⟨0, hs⟩
    exact Or.inl ⟨u, hu, by rw [ha]; rfl⟩
  | @gstep g p q _ hpq ih =>
    rcases ih with hl | ⟨u, hu, b, hb, hle⟩
    · exact Or.inl hl
    · exact Or.inr ⟨u, hu, b, hb, by omega⟩

theorem ExposedChain.closure {A : Set (Cover.Codeword P)} {g : Fin P.k} {i : Fin P.s} {p : Fin P.w}
    (h : ExposedChain A g i p) : Closure (revealed A) (.chain g i p) := by
  obtain ⟨u, hu, a, ha, hle⟩ := h
  have hw : (a.1 i : ℕ) < P.w := (a.1 i).isLt
  have hp0 : P.w - 1 - (a.1 i : ℕ) < P.w := by omega
  refine Closure.chain_mono (p := ⟨P.w - 1 - (a.1 i : ℕ), hp0⟩) (.base ⟨u, hu, a, ha, ?_⟩) ?_
  · show P.w - 1 - (a.1 i : ℕ) + (a.1 i : ℕ) = P.w - 1
    omega
  · show P.w - 1 - (a.1 i : ℕ) ≤ (p : ℕ)
    omega

theorem ExposedGroup.closure {A : Set (Cover.Codeword P)} {g : Fin P.k} {p : Fin P.w2}
    (h : ExposedGroup A g p) : Closure (revealed A) (.group g p) := by
  have hw2 : 0 < P.w2 := Fin.pos p
  rcases h with ⟨u, hu, hl⟩ | ⟨u, hu, b, hb, hle⟩
  · obtain ⟨a, ha⟩ : ∃ a, u.1 g = .inl a := by
      cases hug : u.1 g with
      | inl a => exact ⟨a, rfl⟩
      | inr b => rw [hug] at hl; exact absurd hl (by simp)
    have hend : ∀ i : Fin P.s, P.w - 1 < P.w := fun i => by have := (a.1 i).isLt; omega
    have hchain : ∀ i, Closure (revealed A) (.chain g i ⟨P.w - 1, hend i⟩) := fun i =>
      ExposedChain.closure (p := ⟨P.w - 1, hend i⟩) ⟨u, hu, a, ha, Nat.le_add_right _ _⟩
    refine Closure.group_mono (p := ⟨0, hw2⟩)
      (.start (fun i => ⟨P.w - 1, hend i⟩) (fun i => ?_) hchain rfl) (Nat.zero_le _)
    show P.w - 1 + 1 = P.w
    have := hend i
    omega
  · have hb2 : (b : ℕ) < P.w2 := b.isLt
    have hp0 : P.w2 - 1 - (b : ℕ) < P.w2 := by omega
    refine Closure.group_mono (p := ⟨P.w2 - 1 - (b : ℕ), hp0⟩) (.base ⟨u, hu, b, hb, ?_⟩) ?_
    · show P.w2 - 1 - (b : ℕ) + (b : ℕ) = P.w2 - 1
      omega
    · show P.w2 - 1 - (b : ℕ) ≤ (p : ℕ)
      omega

theorem Exposed.closure {A : Set (Cover.Codeword P)} {y : Slot P} (h : Exposed A y) :
    Closure (revealed A) y := by
  cases y with
  | chain g i p => exact ExposedChain.closure h
  | group g p => exact ExposedGroup.closure h

/-- **The forward closure in closed form.** A chain slot of group `g` is in the closure of what the
signatures of `A` reveal iff some signature reveals `g` with a node at or below it on that chain; a
group-chain slot iff some signature reveals `g`, or hides `g` with a node at or below it. -/
theorem closure_iff_exposed (hs : 0 < P.s) (A : Set (Cover.Codeword P)) (y : Slot P) :
    Closure (revealed A) y ↔ Exposed A y :=
  ⟨Closure.exposed hs, Exposed.closure⟩

theorem closure_chain_iff (hs : 0 < P.s) (A : Set (Cover.Codeword P)) (g : Fin P.k) (i : Fin P.s)
    (p : Fin P.w) : Closure (revealed A) (.chain g i p) ↔ ExposedChain A g i p :=
  closure_iff_exposed hs A (.chain g i p)

theorem closure_group_iff (hs : 0 < P.s) (A : Set (Cover.Codeword P)) (g : Fin P.k) (p : Fin P.w2) :
    Closure (revealed A) (.group g p) ↔ ExposedGroup A g p :=
  closure_iff_exposed hs A (.group g p)

/-! ### Derivability from a set of codewords -/

/-- `Cover.GroupDer` with "some signature of the list" replaced by "some codeword of the set `A`"
(the same predicate as `Mix.GroupDerFrom` of the mixture bound, restated here so that this module
depends on `Cover.Defs` only). -/
def GroupDerFrom (A : Set (Cover.Codeword P)) (g : Fin P.k) : Cover.GroupWord P → Prop
  | .inl a' => (∃ u ∈ A, (u.1 g).isLeft) ∧
      ∀ i, ∃ u ∈ A, ∃ a, u.1 g = .inl a ∧ (a'.1 i : ℕ) ≤ (a.1 i : ℕ)
  | .inr b' => (∃ u ∈ A, (u.1 g).isLeft) ∨ ∃ u ∈ A, ∃ b, u.1 g = .inr b ∧ (b' : ℕ) ≤ (b : ℕ)

/-- The target `c'` is derivable (forward hashing only) from the set `A` of codewords signed with the
same child. -/
def DerivableFrom (A : Set (Cover.Codeword P)) (c' : Cover.Codeword P) : Prop :=
  ∀ g, GroupDerFrom A g (c'.1 g)

/-- On the set of values of a list of signatures this is the predicate of the cover certificate. -/
theorem derivableFrom_range {x : ℕ} (h : Fin x → Cover.Codeword P) (c' : Cover.Codeword P) :
    DerivableFrom (Set.range h) c' ↔ Cover.Derivable h c' := by
  rw [Cover.derivable_iff]
  refine forall_congr' fun g => ?_
  cases c'.1 g with
  | inl a' => simp only [GroupDerFrom, Cover.GroupDer, Set.exists_range_iff]
  | inr b' => simp only [GroupDerFrom, Cover.GroupDer, Set.exists_range_iff]

/-- The same for a history given as a list: derivable from the set of its entries iff derivable, in the
sense of the cover certificate, from the list itself (repetitions and order do not matter). -/
theorem derivableFrom_list (l : List (Cover.Codeword P)) (c' : Cover.Codeword P) :
    DerivableFrom {u | u ∈ l} c' ↔ Cover.Derivable (fun i : Fin l.length => l.get i) c' := by
  rw [← derivableFrom_range, Set.range_list_get]

/-- **Nothing is derivable from nothing** (the empty-maximum convention of `notes/KILLTEST-COVER.md`):
a derivable codeword of a child with at least one group has a signed codeword behind it. -/
theorem DerivableFrom.nonempty (hk : 0 < P.k) {A : Set (Cover.Codeword P)} {c' : Cover.Codeword P}
    (h : DerivableFrom A c') : ∃ u, u ∈ A := by
  have hg := h ⟨0, hk⟩
  cases hc : c'.1 ⟨0, hk⟩ with
  | inl a' =>
    rw [hc] at hg
    obtain ⟨u, hu, -⟩ := hg.1
    exact ⟨u, hu⟩
  | inr b' =>
    rw [hc] at hg
    rcases hg with ⟨u, hu, -⟩ | ⟨u, hu, -⟩ <;> exact ⟨u, hu⟩

theorem not_derivableFrom_empty (hk : 0 < P.k) (c' : Cover.Codeword P) :
    ¬ DerivableFrom (∅ : Set (Cover.Codeword P)) c' := fun h => by
  obtain ⟨u, hu⟩ := h.nonempty hk
  exact hu

/-- No codeword is `Cover.Derivable` from the empty list. -/
theorem not_derivable_nil (hk : 0 < P.k) (h : Fin 0 → Cover.Codeword P) (c' : Cover.Codeword P) :
    ¬ Cover.Derivable h c' := fun hd => by
  obtain ⟨u, ⟨t, -⟩⟩ := ((derivableFrom_range h c').2 hd).nonempty hk
  exact t.elim0

theorem DerivableFrom.mono {A B : Set (Cover.Codeword P)} (hAB : A ⊆ B) {c' : Cover.Codeword P}
    (h : DerivableFrom A c') : DerivableFrom B c' := by
  intro g
  have hg := h g
  cases hc : c'.1 g with
  | inl a' =>
    rw [hc] at hg
    exact ⟨hg.1.imp fun u hu => ⟨hAB hu.1, hu.2⟩, fun i => (hg.2 i).imp fun u hu => ⟨hAB hu.1, hu.2⟩⟩
  | inr b' =>
    rw [hc] at hg
    exact hg.imp (Exists.imp fun u hu => ⟨hAB hu.1, hu.2⟩) (Exists.imp fun u hu => ⟨hAB hu.1, hu.2⟩)

/-- **Forward closure = derivability**, for a history given as a set of signed codewords: every slot of
the target signature lies in the forward closure of the slots the signatures of `A` carry iff the target
is derivable from `A`. -/
theorem carried_subset_closure_iff (hs : 0 < P.s) (A : Set (Cover.Codeword P))
    (target : Cover.Codeword P) :
    (∀ y, y ∈ carried target → Closure (revealed A) y) ↔ DerivableFrom A target := by
  constructor
  · intro hall g
    cases htg : target.1 g with
    | inl a' =>
      have hslot : ∀ i : Fin P.s, ∃ u ∈ A, ∃ a, u.1 g = .inl a ∧ (a'.1 i : ℕ) ≤ (a.1 i : ℕ) := by
        intro i
        have hw : (a'.1 i : ℕ) < P.w := (a'.1 i).isLt
        have hp0 : P.w - 1 - (a'.1 i : ℕ) < P.w := by omega
        have hmem : Slot.chain g i ⟨P.w - 1 - (a'.1 i : ℕ), hp0⟩ ∈ carried target :=
          ⟨a', htg, by show P.w - 1 - (a'.1 i : ℕ) + (a'.1 i : ℕ) = P.w - 1; omega⟩
        obtain ⟨u, hu, a, ha, hle⟩ := (closure_chain_iff hs A g i _).1 (hall _ hmem)
        refine ⟨u, hu, a, ha, ?_⟩
        have hle' : P.w - 1 ≤ P.w - 1 - (a'.1 i : ℕ) + (a.1 i : ℕ) := hle
        omega
      refine ⟨?_, hslot⟩
      obtain ⟨u, hu, a, ha, -⟩ := hslot ⟨0, hs⟩
      exact ⟨u, hu, by rw [ha]; rfl⟩
    | inr b' =>
      have hb2 : (b' : ℕ) < P.w2 := b'.isLt
      have hp0 : P.w2 - 1 - (b' : ℕ) < P.w2 := by omega
      have hmem : Slot.group g ⟨P.w2 - 1 - (b' : ℕ), hp0⟩ ∈ carried target :=
        ⟨b', htg, by show P.w2 - 1 - (b' : ℕ) + (b' : ℕ) = P.w2 - 1; omega⟩
      rcases (closure_group_iff hs A g _).1 (hall _ hmem) with hl | ⟨u, hu, b, hb, hle⟩
      · exact Or.inl hl
      · refine Or.inr ⟨u, hu, b, hb, ?_⟩
        have hle' : P.w2 - 1 ≤ P.w2 - 1 - (b' : ℕ) + (b : ℕ) := hle
        omega
  · intro hder y hy
    cases y with
    | chain g i p =>
      obtain ⟨a', htg, hp⟩ := hy
      have hg := hder g
      rw [htg] at hg
      obtain ⟨u, hu, a, ha, hle⟩ := hg.2 i
      exact ExposedChain.closure ⟨u, hu, a, ha, by omega⟩
    | group g p =>
      obtain ⟨b', htg, hp⟩ := hy
      have hg := hder g
      rw [htg] at hg
      rcases hg with hl | ⟨u, hu, b, hb, hle⟩
      · exact ExposedGroup.closure (Or.inl hl)
      · exact ExposedGroup.closure (Or.inr ⟨u, hu, b, hb, by omega⟩)

/-- **Forward closure = derivability** (`Skeleton/Coverage.lean`, `ChildClosure.closure_eq_derivable`,
verbatim). The slots of the target signature all lie in the forward closure of the slots of the earlier
signatures of the same child iff the target is `Cover.Derivable`. -/
theorem closure_eq_derivable (hs : 0 < P.s) {x : ℕ} (h : Fin x → Cover.Codeword P)
    (target : Cover.Codeword P) :
    (∀ y, y ∈ carried target → Closure (⋃ t, carried (h t)) y) ↔ Cover.Derivable h target := by
  rw [iUnion_carried_eq_revealed, carried_subset_closure_iff hs, derivableFrom_range]

/-! ### A non-derivable target carries a hidden slot that the verifier steps on -/

/-- Every codeword reveals a group when `j < k`. -/
theorem exists_revealed_group (hj : P.j < P.k) (c : Cover.Codeword P) : ∃ g a, c.1 g = .inl a := by
  by_contra hno
  have hall : ∀ g, (c.1 g).isRight = true := by
    intro g
    cases hg : c.1 g with
    | inl a => exact absurd ⟨g, a, hg⟩ hno
    | inr b => rfl
  have hcard := c.2.1
  rw [Finset.filter_true_of_mem fun g _ => hall g, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- A group that the target reveals and no signature of `A` revealed: one of its chains has a positive
distance (`d_g > 0`), and the carried node of that chain is hidden and stepped on. -/
theorem stepped_of_unrevealed (hs : 0 < P.s) (hd : 0 < P.dg) (A : Set (Cover.Codeword P))
    (target : Cover.Codeword P) (g : Fin P.k) (a' : Cover.ChainTuple P) (htg : target.1 g = .inl a')
    (hnever : ¬ ∃ u ∈ A, (u.1 g).isLeft) :
    ∃ y, y ∈ carried target ∧ Stepped y ∧ ¬ Closure (revealed A) y := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < (a'.1 i : ℕ) := by
    by_contra hno
    have hzero : ∑ i, (a'.1 i : ℕ) = 0 :=
      Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_not_pos fun hpos => hno ⟨i, hpos⟩
    have := a'.2
    omega
  have hw : (a'.1 i : ℕ) < P.w := (a'.1 i).isLt
  have hp0 : P.w - 1 - (a'.1 i : ℕ) < P.w := by omega
  refine ⟨.chain g i ⟨P.w - 1 - (a'.1 i : ℕ), hp0⟩, ⟨a', htg, ?_⟩, ?_, ?_⟩
  · show P.w - 1 - (a'.1 i : ℕ) + (a'.1 i : ℕ) = P.w - 1
    omega
  · show P.w - 1 - (a'.1 i : ℕ) + 1 < P.w
    omega
  · intro hcl
    obtain ⟨u, hu, a, ha, -⟩ := (closure_chain_iff hs A g i _).1 hcl
    exact hnever ⟨u, hu, by rw [ha]; rfl⟩

/-- **What the extraction uses**, for a history given as a set: a target that is not derivable carries a
slot outside the forward closure that is not a chain end. The three cases of `big/SECURITY.md` section 4
step 3: (a) the target reveals a group that no signature revealed; (b) it reveals a group on a chain below
every earlier node; (c) it hides a never-revealed group at a distance above every earlier one (then that
distance is at least 1 if the child signed before; if it never signed, (a) applies to a revealed group,
which exists because `j < k`). -/
theorem not_derivableFrom_gives_step (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg)
    (A : Set (Cover.Codeword P)) (target : Cover.Codeword P) (hnot : ¬ DerivableFrom A target) :
    ∃ y, y ∈ carried target ∧ Stepped y ∧ ¬ Closure (revealed A) y := by
  rw [DerivableFrom, not_forall] at hnot
  obtain ⟨g, hg⟩ := hnot
  cases htg : target.1 g with
  | inl a' =>
    rw [htg] at hg
    by_cases hrev : ∃ u ∈ A, (u.1 g).isLeft
    · -- (b): revealed before, but some chain is below every earlier node
      have hchain : ¬ ∀ i, ∃ u ∈ A, ∃ a, u.1 g = .inl a ∧ (a'.1 i : ℕ) ≤ (a.1 i : ℕ) :=
        fun hall => hg ⟨hrev, hall⟩
      rw [not_forall] at hchain
      obtain ⟨i, hi⟩ := hchain
      have hlt : ∀ u ∈ A, ∀ a, u.1 g = .inl a → (a.1 i : ℕ) < (a'.1 i : ℕ) := by
        intro u hu a ha
        by_contra hle
        exact hi ⟨u, hu, a, ha, not_lt.mp hle⟩
      have hpos : 0 < (a'.1 i : ℕ) := by
        obtain ⟨u, hu, hl⟩ := hrev
        cases hug : u.1 g with
        | inl a => have := hlt u hu a hug; omega
        | inr b => rw [hug] at hl; exact absurd hl (by simp)
      have hw : (a'.1 i : ℕ) < P.w := (a'.1 i).isLt
      have hp0 : P.w - 1 - (a'.1 i : ℕ) < P.w := by omega
      refine ⟨.chain g i ⟨P.w - 1 - (a'.1 i : ℕ), hp0⟩, ⟨a', htg, ?_⟩, ?_, ?_⟩
      · show P.w - 1 - (a'.1 i : ℕ) + (a'.1 i : ℕ) = P.w - 1
        omega
      · show P.w - 1 - (a'.1 i : ℕ) + 1 < P.w
        omega
      · intro hcl
        obtain ⟨u, hu, a, ha, hle⟩ := (closure_chain_iff hs A g i _).1 hcl
        have hle' : P.w - 1 ≤ P.w - 1 - (a'.1 i : ℕ) + (a.1 i : ℕ) := hle
        have := hlt u hu a ha
        omega
    · -- (a): never revealed
      exact stepped_of_unrevealed hs hd A target g a' htg hrev
  | inr b' =>
    rw [htg] at hg
    have hnever : ¬ ∃ u ∈ A, (u.1 g).isLeft := fun h => hg (Or.inl h)
    have hlt : ∀ u ∈ A, ∀ b : Fin P.w2, u.1 g = .inr b → (b : ℕ) < (b' : ℕ) := by
      intro u hu b hb
      by_contra hle
      exact hg (Or.inr ⟨u, hu, b, hb, not_lt.mp hle⟩)
    by_cases hA : ∃ u, u ∈ A
    · -- (c): hidden every time, the target is above every earlier distance, which is at least 0
      obtain ⟨u, hu⟩ := hA
      have hpos : 0 < (b' : ℕ) := by
        cases hug : u.1 g with
        | inl a => exact absurd ⟨u, hu, by rw [hug]; rfl⟩ hnever
        | inr b => have := hlt u hu b hug; omega
      have hb2 : (b' : ℕ) < P.w2 := b'.isLt
      have hp0 : P.w2 - 1 - (b' : ℕ) < P.w2 := by omega
      refine ⟨.group g ⟨P.w2 - 1 - (b' : ℕ), hp0⟩, ⟨b', htg, ?_⟩, ?_, ?_⟩
      · show P.w2 - 1 - (b' : ℕ) + (b' : ℕ) = P.w2 - 1
        omega
      · show P.w2 - 1 - (b' : ℕ) + 1 < P.w2
        omega
      · intro hcl
        rcases (closure_group_iff hs A g _).1 hcl with hl | ⟨u', hu', b, hb, hle⟩
        · exact hnever hl
        · have hle' : P.w2 - 1 ≤ P.w2 - 1 - (b' : ℕ) + (b : ℕ) := hle
          have := hlt u' hu' b hb
          omega
    · -- the child never signed: a revealed group of the target, case (a)
      obtain ⟨g₀, a₀, hg₀⟩ := exists_revealed_group hj target
      exact stepped_of_unrevealed hs hd A target g₀ a₀ hg₀ fun ⟨u, hu, _⟩ => hA ⟨u, hu⟩

/-- **What the extraction uses** (`Skeleton/Coverage.lean`, `ChildClosure.not_derivable_gives_step`,
verbatim). If the target is not derivable, its signature carries a slot value outside the forward
closure on which the verifier makes a chain-step call: event (B2). -/
theorem not_derivable_gives_step (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) {x : ℕ}
    (h : Fin x → Cover.Codeword P) (target : Cover.Codeword P) (hnot : ¬ Cover.Derivable h target) :
    ∃ y, y ∈ carried target ∧ Stepped y ∧ ¬ Closure (⋃ t, carried (h t)) y := by
  rw [iUnion_carried_eq_revealed]
  exact not_derivableFrom_gives_step hs hj hd (Set.range h) target
    fun hder => hnot ((derivableFrom_range h target).1 hder)

/-! ### All-or-nothing of the compression inputs (`big/SECURITY.md` section 3) -/

/-- A chain end of group `g` is in the closure iff some signature revealed `g`. -/
theorem exposedChain_end_iff (A : Set (Cover.Codeword P)) (g : Fin P.k) (i : Fin P.s) {p : ℕ}
    (hp : P.w - 1 ≤ p) : ExposedChain A g i p ↔ ∃ u ∈ A, (u.1 g).isLeft := by
  constructor
  · rintro ⟨u, hu, a, ha, -⟩
    exact ⟨u, hu, by rw [ha]; rfl⟩
  · rintro ⟨u, hu, hl⟩
    cases hug : u.1 g with
    | inl a => exact ⟨u, hu, a, hug, by omega⟩
    | inr b => rw [hug] at hl; exact absurd hl (by simp)

/-- A group-chain end is in the closure iff the child signed at least once. -/
theorem exposedGroup_end_iff (A : Set (Cover.Codeword P)) (g : Fin P.k) {p : ℕ} (hp : P.w2 - 1 ≤ p) :
    ExposedGroup A g p ↔ ∃ u, u ∈ A := by
  constructor
  · rintro (⟨u, hu, -⟩ | ⟨u, hu, -⟩) <;> exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    cases hug : u.1 g with
    | inl a => exact Or.inl ⟨u, hu, by rw [hug]; rfl⟩
    | inr b => exact Or.inr ⟨u, hu, b, hug, by omega⟩

/-- **FGRP inputs are all-or-nothing**: the `s` chain ends of a group are all in the forward closure
(some signature revealed the group) or all outside it. A group compression never mixes known ends with a
hidden one. -/
theorem chainEnds_all_or_none (hs : 0 < P.s) (A : Set (Cover.Codeword P)) (g : Fin P.k)
    (ends : Fin P.s → Fin P.w) (hends : ∀ i, (ends i : ℕ) + 1 = P.w) :
    ((∃ u ∈ A, (u.1 g).isLeft) ∧ ∀ i, Closure (revealed A) (.chain g i (ends i))) ∨
      ((¬ ∃ u ∈ A, (u.1 g).isLeft) ∧ ∀ i, ¬ Closure (revealed A) (.chain g i (ends i))) := by
  have key : ∀ i, Closure (revealed A) (.chain g i (ends i)) ↔ ∃ u ∈ A, (u.1 g).isLeft := fun i =>
    (closure_chain_iff hs A g i (ends i)).trans
      (exposedChain_end_iff A g i (by have := hends i; omega))
  by_cases hrev : ∃ u ∈ A, (u.1 g).isLeft
  · exact Or.inl ⟨hrev, fun i => (key i).2 hrev⟩
  · exact Or.inr ⟨hrev, fun i hcl => hrev ((key i).1 hcl)⟩

/-- **FPK inputs are all-or-nothing**: the `k` group-chain ends of a child are all in the forward closure
(the child signed at least once) or all outside it. -/
theorem groupEnds_all_or_none (hs : 0 < P.s) (A : Set (Cover.Codeword P))
    (ends : Fin P.k → Fin P.w2) (hends : ∀ g, (ends g : ℕ) + 1 = P.w2) :
    ((∃ u, u ∈ A) ∧ ∀ g, Closure (revealed A) (.group g (ends g))) ∨
      ((¬ ∃ u, u ∈ A) ∧ ∀ g, ¬ Closure (revealed A) (.group g (ends g))) := by
  have key : ∀ g, Closure (revealed A) (.group g (ends g)) ↔ ∃ u, u ∈ A := fun g =>
    (closure_group_iff hs A g (ends g)).trans
      (exposedGroup_end_iff A g (by have := hends g; omega))
  by_cases hA : ∃ u, u ∈ A
  · exact Or.inl ⟨hA, fun g => (key g).2 hA⟩
  · exact Or.inr ⟨hA, fun g hcl => hA ((key g).1 hcl)⟩

/-- The pair form used by the rate of a tuple site (`big/PROOF-PLAN.md` 4.7, `tuple_hidden_pair`): if one
chain end of a group is hidden and `s ≥ 2`, two different chain ends are hidden, so a hit on the honest
input of the group compression is a guess of at least two independent 129-bit values. -/
theorem chainEnds_hidden_pair (hs : 2 ≤ P.s) (A : Set (Cover.Codeword P)) (g : Fin P.k)
    (ends : Fin P.s → Fin P.w) (hends : ∀ i, (ends i : ℕ) + 1 = P.w)
    (hone : ∃ i, ¬ Closure (revealed A) (.chain g i (ends i))) :
    ∃ i i', i ≠ i' ∧ ¬ Closure (revealed A) (.chain g i (ends i)) ∧
      ¬ Closure (revealed A) (.chain g i' (ends i')) := by
  rcases chainEnds_all_or_none (by omega) A g ends hends with ⟨-, hall⟩ | ⟨-, hnone⟩
  · obtain ⟨i, hi⟩ := hone
    exact absurd (hall i) hi
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], hnone _, hnone _⟩

/-- The same for the child public-key compression when `k ≥ 2`. -/
theorem groupEnds_hidden_pair (hs : 0 < P.s) (hk : 2 ≤ P.k) (A : Set (Cover.Codeword P))
    (ends : Fin P.k → Fin P.w2) (hends : ∀ g, (ends g : ℕ) + 1 = P.w2)
    (hone : ∃ g, ¬ Closure (revealed A) (.group g (ends g))) :
    ∃ g g', g ≠ g' ∧ ¬ Closure (revealed A) (.group g (ends g)) ∧
      ¬ Closure (revealed A) (.group g' (ends g')) := by
  rcases groupEnds_all_or_none hs A ends hends with ⟨-, hall⟩ | ⟨-, hnone⟩
  · obtain ⟨g, hg⟩ := hone
    exact absurd (hall g) hg
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], hnone _, hnone _⟩

end ChildClosure

end ShrincsGolfCandidate.BigRung.Sec.Extract

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildClosure.closure_iff_exposed
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildClosure.closure_eq_derivable
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildClosure.not_derivable_gives_step
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildClosure.chainEnds_all_or_none
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildClosure.groupEnds_all_or_none
