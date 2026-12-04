/-
K3 kill test (cover certificate), definitions.

Formalisation of `notes/HGT.md`, section 1: an HG-WOTS child with parameters `(k, s, w, d_g, j, w2, d_h)`,
its codewords, what a list of codewords exposes, the derivability predicate (forward hashing only), and
`cover(x)` as an exact rational.

Nothing in this file is computed; the statements proved about these definitions are in `Reduce.lean`
(closed form, "Lemma 1") and in the per-child files (explicit bounds).
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Rat.Star
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.NatCard

namespace ShrincsGolfCandidate.BigRung.Cover

open Finset

/-- Parameters `(k, s, w, d_g, j, w2, d_h)` of an HG-WOTS child. -/
structure Params where
  /-- number of groups -/
  k : ℕ
  /-- chains per group -/
  s : ℕ
  /-- nodes per chain: chain distances lie in `[0, w - 1]` -/
  w : ℕ
  /-- sum of the `s` chain distances of a revealed group -/
  dg : ℕ
  /-- number of hidden groups in a codeword -/
  j : ℕ
  /-- nodes per group chain: group-chain distances lie in `[0, w2 - 1]` -/
  w2 : ℕ
  /-- sum of the group-chain distances of the `j` hidden groups of a codeword -/
  dh : ℕ

variable (P : Params)

/-- Chain distances of one revealed group: `a ∈ [0, w-1]^s` with `∑ᵢ aᵢ = d_g`. -/
abbrev ChainTuple : Type := {a : Fin P.s → Fin P.w // ∑ i, (a i : ℕ) = P.dg}

/-- What a codeword says about one group: revealed, with its chain distances `a_g` (`Sum.inl`), or hidden,
with its group-chain distance `b_g` (`Sum.inr`). -/
abbrev GroupWord : Type := ChainTuple P ⊕ Fin P.w2

variable {P}

/-- The group-chain distance `b_g` of a hidden group (`0` for a revealed group). -/
def GroupWord.hdist : GroupWord P → ℕ
  | .inl _ => 0
  | .inr b => b

variable (P)

/-- `c = (J, a, b)` is a codeword: `J = {g | c g hidden}` has exactly `j` elements and `∑_{g ∈ J} b_g = d_h`
(the chain distances of every revealed group sum to `d_g` by the type `ChainTuple`). -/
def IsCodeword (c : Fin P.k → GroupWord P) : Prop :=
  #{g | (c g).isRight} = P.j ∧ ∑ g, (c g).hdist = P.dh

/-- The codeword set `C` of the child. -/
abbrev Codeword : Type := {c : Fin P.k → GroupWord P // IsCodeword P c}

variable {P} {x : ℕ}

/-- Largest distance that one signature exposes on chain `i` of a group: `a_i` if the group is revealed,
nothing (`⊥`) if it is hidden. -/
def GroupWord.chainExp (y : GroupWord P) (i : Fin P.s) : WithBot ℕ :=
  match y with
  | .inl a => ((a.1 i : ℕ) : WithBot ℕ)
  | .inr _ => ⊥

/-- Largest group-chain distance that one signature exposes directly for a group: `b` if the group is hidden,
nothing (`⊥`) if it is revealed (a revealed group exposes its whole group chain through the chain ends; this is
accounted for in `GroupExposure.chains`). -/
def GroupWord.groupExp (y : GroupWord P) : WithBot ℕ :=
  match y with
  | .inl _ => ⊥
  | .inr b => ((b : ℕ) : WithBot ℕ)

/-- What a list of signatures exposes of one group (`notes/HGT.md`, "Exposure"). -/
inductive GroupExposure (P : Params) where
  /-- The group was revealed at least once: the per-chain maxima `m_{g,i}`, and the whole group chain
  (its start is computable from the chain ends). -/
  | chains (m : Fin P.s → WithBot ℕ)
  /-- The group was hidden in every signature: only the maximum group-chain distance `M_g`
  (`⊥` when there is no signature at all). -/
  | groupChain (M : WithBot ℕ)

/-- Group `g` is revealed by at least one of the signatures `h`. -/
def RevealedOnce (h : Fin x → Codeword P) (g : Fin P.k) : Prop := ∃ t, ((h t).1 g).isLeft

instance (h : Fin x → Codeword P) (g : Fin P.k) : Decidable (RevealedOnce h g) := by
  unfold RevealedOnce; infer_instance

/-- The exposure of group `g` after the signatures `h 0, ..., h (x-1)` on one child. -/
def exposure (h : Fin x → Codeword P) (g : Fin P.k) : GroupExposure P :=
  if RevealedOnce h g then
    .chains fun i => univ.sup fun t => ((h t).1 g).chainExp i
  else
    .groupChain (univ.sup fun t => ((h t).1 g).groupExp)

/-- The exposure of a group lets a forward-hashing forger produce what the target codeword needs for that group:
(i) a group that the target reveals must have been revealed at least once, with `a'_{g,i} ≤ m_{g,i}` on every chain;
(ii) a group that the target hides must have been revealed at least once (whole group chain known), or
`b'_g ≤ M_g`. -/
def GroupExposure.Derives : GroupExposure P → GroupWord P → Prop
  | .chains m, .inl a' => ∀ i, ((a'.1 i : ℕ) : WithBot ℕ) ≤ m i
  | .chains _, .inr _ => True
  | .groupChain _, .inl _ => False
  | .groupChain M, .inr b' => ((b' : ℕ) : WithBot ℕ) ≤ M

/-- The target codeword `c'` is derivable from the signatures `h` (forward hashing only). -/
def Derivable (h : Fin x → Codeword P) (c' : Codeword P) : Prop :=
  ∀ g, (exposure h g).Derives (c'.1 g)

variable (P)

/-- Number of pairs (list of `x` codewords, target codeword) with the target derivable from the list. -/
noncomputable def coverCount (x : ℕ) : ℕ :=
  Nat.card {p : (Fin x → Codeword P) × Codeword P // Derivable p.1 p.2}

/-- `cover(x)`: the probability that a uniform codeword is derivable from `x` independent uniform codewords. -/
noncomputable def cover (x : ℕ) : ℚ :=
  (coverCount P x : ℚ) / (Nat.card (Codeword P) : ℚ) ^ (x + 1)

/-! ### Working form of the predicate -/

variable {P}

/-- Derivability for one group, as a statement about the column of that group in the list of signatures. -/
def GroupDer (col : Fin x → GroupWord P) : GroupWord P → Prop
  | .inl a' => (∃ t, (col t).isLeft) ∧ ∀ i, ∃ t, ∃ a, col t = .inl a ∧ (a'.1 i : ℕ) ≤ (a.1 i : ℕ)
  | .inr b' => (∃ t, (col t).isLeft) ∨ ∃ t, ∃ b, col t = .inr b ∧ (b' : ℕ) ≤ (b : ℕ)

theorem GroupWord.le_chainExp_iff (y : GroupWord P) (i : Fin P.s) (n : ℕ) :
    (n : WithBot ℕ) ≤ y.chainExp i ↔ ∃ a, y = .inl a ∧ n ≤ (a.1 i : ℕ) := by
  cases y with
  | inl a => simp [GroupWord.chainExp]
  | inr b => simp [GroupWord.chainExp]

theorem GroupWord.le_groupExp_iff (y : GroupWord P) (n : ℕ) :
    (n : WithBot ℕ) ≤ y.groupExp ↔ ∃ b, y = .inr b ∧ n ≤ (b : ℕ) := by
  cases y with
  | inl a => simp [GroupWord.groupExp]
  | inr b => simp [GroupWord.groupExp]

theorem derives_exposure_iff (h : Fin x → Codeword P) (g : Fin P.k) (y : GroupWord P) :
    (exposure h g).Derives y ↔ GroupDer (fun t => (h t).1 g) y := by
  unfold exposure
  by_cases hr : RevealedOnce h g
  · rw [if_pos hr]
    cases y with
    | inl a' =>
      simp only [GroupExposure.Derives, GroupDer]
      constructor
      · intro hd
        refine ⟨hr, fun i => ?_⟩
        have := hd i
        rw [Finset.le_sup_iff (WithBot.bot_lt_coe _)] at this
        obtain ⟨t, -, ht⟩ := this
        exact ⟨t, (GroupWord.le_chainExp_iff _ _ _).1 ht⟩
      · rintro ⟨-, hd⟩ i
        obtain ⟨t, ht⟩ := hd i
        rw [Finset.le_sup_iff (WithBot.bot_lt_coe _)]
        exact ⟨t, mem_univ _, (GroupWord.le_chainExp_iff _ _ _).2 ht⟩
    | inr b' =>
      simp only [GroupExposure.Derives, GroupDer, true_iff]
      exact Or.inl hr
  · rw [if_neg hr]
    cases y with
    | inl a' =>
      simp only [GroupExposure.Derives, GroupDer, false_iff]
      exact fun hd => hr hd.1
    | inr b' =>
      simp only [GroupExposure.Derives, GroupDer]
      rw [Finset.le_sup_iff (WithBot.bot_lt_coe _)]
      constructor
      · rintro ⟨t, -, ht⟩
        exact Or.inr ⟨t, (GroupWord.le_groupExp_iff _ _).1 ht⟩
      · rintro (hd | ⟨t, ht⟩)
        · exact absurd hd hr
        · exact ⟨t, mem_univ _, (GroupWord.le_groupExp_iff _ _).2 ht⟩

/-- Derivability, group by group, in terms of the columns of the list of signatures. -/
theorem derivable_iff (h : Fin x → Codeword P) (c' : Codeword P) :
    Derivable h c' ↔ ∀ g, GroupDer (fun t => (h t).1 g) (c'.1 g) :=
  forall_congr' fun g => derives_exposure_iff h g (c'.1 g)

/-! ### Trivial bounds -/

theorem coverCount_le (P : Params) (x : ℕ) : coverCount P x ≤ Nat.card (Codeword P) ^ (x + 1) := by
  unfold coverCount
  refine (Finite.card_subtype_le _).trans (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_succ]

theorem cover_nonneg (P : Params) (x : ℕ) : 0 ≤ cover P x := by
  unfold cover
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- `cover(x) ≤ 1` for every `x` (used beyond the certified range). -/
theorem cover_le_one (P : Params) (x : ℕ) : cover P x ≤ 1 := by
  unfold cover
  refine div_le_one_of_le₀ ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  exact_mod_cast coverCount_le P x

end ShrincsGolfCandidate.BigRung.Cover
