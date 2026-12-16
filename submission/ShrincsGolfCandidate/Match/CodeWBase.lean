-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! # Few-time layer with weighted middle words (`CodeWBase.lean`): Code9Shape, Umean, Cover, MeanChain, MeanRound, merged by a script -/
section

/-!
# Few-time layer with the middle code `(8,8,6)/9`: rounds, codes, owners (`CodeWShape.lean`, copy of `S2795/Shape.lean`)

Heavy tables import this file and `Cover.lean` only. Nothing here may mention positions, load, hashing or the wire format.

15 rounds. Round `r` has owner trees of depth `roundL r`; a word gives one digit per tree level (the last round has a third
digit, the guard on the leaf). `U` is the number of round-0 owners: 16, 32 or 64, depending on the hypertree route.
-/

namespace ShrincsGolfCandidate.CodeW

abbrev ROUNDS : Nat := 15

/-- Depth of the owner trees of round `r`: 16, 16, 8 (12 times), 4 leaves. -/
def roundL (r : Nat) : Nat := if r < 2 then 4 else if r < 14 then 3 else 2

/-- Digit caps from the root down; the last round ends with the guard. -/
def caps (r : Nat) : List Nat :=
  if r = 0 then [4, 6, 8, 8] else if r = 1 then [6, 6, 7, 5] else if r < 14 then [8, 8, 6] else [9, 12, 17]

def cap (r d : Nat) : Nat := (caps r).getD d 0

/-- Digit sum. -/
def roundE (r : Nat) : Nat := if r = 0 then 8 else if r < 2 then 9 else if r < 14 then 9 else 17

/-- Number of words: the first two ranks occupy nine bits each. -/
def roundN (r : Nat) : Nat := if r < 2 then 512 else 255

/-- Words with the given caps and digit sum, in lexicographic order. -/
def cwList : List Nat → Nat → List (List Nat)
  | [], E => if E = 0 then [[]] else []
  | c :: cs, E => (List.range (min c E + 1)).flatMap fun d => (cwList cs (E - d)).map (d :: ·)

/-- Word multiplicities in lexicographic order for rounds 0, 1, 2..13, and 14. -/
def wt0 : List Nat := [24,10,6,3,3,3,5,10,20,10,5,3,2,3,4,5,9,7,5,4,4,3,5,6,5,4,4,4,4,4,5,4,4,4,5,5,5,4,5,6,5,7,9,5,4,3,3,4,6,8,6,3,2,2,2,1,4,4,2,1,1,1,3,3,1,1,1,3,2,1,1,2,2,2,3,5,4,4,4,5,4,4,5,4,4,3,2,1,2,2,3,1,1,1,2,2,1,0,2,2,1,2,3,3,4,1,3,4,4,3,3,2,2,1,2,3,2,1,1,2,3,2,2,3,3,4,0,3,3,3,1,2,3,3,3,3,3,3,3,4,4]
def wt1 : List Nat := [3,3,4,5,2,2,3,3,5,2,2,2,3,4,5,3,2,2,2,3,5,4,3,2,3,3,4,4,3,3,3,4,4,4,4,5,3,3,3,4,5,3,3,3,3,3,5,4,3,2,2,3,4,4,3,2,2,3,3,4,3,2,2,3,4,3,3,3,4,4,4,3,3,3,3,4,5,4,3,2,2,3,4,4,3,2,2,2,3,3,2,2,2,3,3,2,2,3,3,3,3,3,3,3,3,3,3,3,4,4,3,2,2,2,3,3,2,2,2,3,3,2,2,2,3,2,2,3,2,3,4,3,3,3,3,3,3,3,3,2,2,3,2,2,2,2,2,2,2,2,3,3,3,3,3,2,3,3,3,2,3,3,2,2,2,2,3,3,3,2,3,3,2,3,2,2]
def wtM : List Nat := [4,4,4,5,6,8,7,5,5,5,6,7,9,7,6,5,5,5,5,7,7,6,5,4,4,5,5,6,5,4,4,4,5,5,5,5,4,5,5,5,5,5,6,6,6,7,7]
def wt14 : List Nat := [4,3,3,3,2,2,2,2,2,2,2,2,1,4,3,3,3,3,2,2,2,2,2,2,2,2,3,3,3,3,3,2,2,2,2,2,2,2,2,3,3,3,3,3,2,2,2,2,2,2,2,2,3,3,3,2,2,2,2,2,2,2,2,3,2,2,2,2,2,2,2,2,2,2,2,2,3,1,2,2,2,2,2,2,2,2,2,2,2,3,1,1,2,2,2,2,2,2,2,2,2,1,1,1,2,2,2,2,2,2,2,0,1,1,1,2,2,2,2,2]

def wt1Syn : List Nat := [3,3,4,5,2,2,3,4,5,3,2,2,3,4,6,3,3,2,3,3,5,4,3,3,3,3,4,4,3,3,4,4,5,4,4,5,3,3,4,4,6,3,3,3,3,4,5,4,3,2,2,3,4,4,3,2,2,3,3,4,3,2,3,3,4,3,3,3,4,4,4,4,3,3,3,4,5,4,3,3,3,3,3,4,3,2,2,2,3,3,2,2,2,3,3,2,2,2,3,3,3,3,3,4,3,3,3,3,4,4,3,3,3,2,3,3,3,2,2,2,3,2,2,2,3,2,2,3,2,3,4,3,3,3,3,3,3,3,3,3,3,3,3,2,2,3,3,2,3,2,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,2]
def wt1Wide : List Nat := [4,3,4,2,3,4,2,2,3,5,2,2,3,5,3,3,4,5,4,4,4,5,5,5,5,4,5,3,3,5,3,3,4,5,3,3,3,4,4,3,3,4,4,4,3,4,4,4,4,5,5,4,4,5,4,3,4,5,4,3,3,4,4,3,3,4,5,3,3,3,4,3,3,4,3,4,3,4,4,5,4,3,3,4,4,3,3,3,4,3,3,3,4,3,3,3,3,3,3,3,4,4,4,3,3,3,4,3,3,3,4,3,3,3,3,3,4,3,3,4,4,3,3,3,4,3,3,3,2,3,4,3,3,3,4,3,3,3,3,3,4,3,3,3,3,3]

def roundWt (r : Nat) : List Nat :=
  if r = 0 then wt0 else if r = 1 then wt1 else if r < 14 then wtM else wt14

/-- Ranks of round `r`: each word stands `wt` times in a row. -/
def words (r : Nat) : List (List Nat) :=
  ((cwList (caps r) (roundE r)).zip (roundWt r)).flatMap fun p => List.replicate p.2 p.1

/-- Word number `k` of round `r`. -/
def digitsOf (r k : Nat) : List Nat := (words r).getD k []

/-- The default book for round 1 is the raw U16 book. Both wide octets
use a common book. Only the U16 book depends on the lane. -/
def lane1 (ow : Nat) := ow / 32 % 8
def capsAt (U ow r : Nat) : List Nat :=
  if r = 1 then
    if U = 16 then (if lane1 ow < 3 then [5,6,7,5] else caps 1) else [7,7,6,3]
  else caps r
def capAt (U ow r d : Nat) := (capsAt U ow r).getD d 0
def wordsSyn := ((cwList [5,6,7,5] 9).zip wt1Syn).flatMap fun p => List.replicate p.2 p.1
def wordsWide := ((cwList [7,7,6,3] 9).zip wt1Wide).flatMap fun p => List.replicate p.2 p.1
def wordsAt (U ow r : Nat) :=
  if r = 1 then
    if U = 16 then (if lane1 ow < 3 then wordsSyn else words 1) else wordsWide
  else words r
def digitsAt (U ow r k : Nat) := (wordsAt U ow r).getD k []

def BookOK (cs : List Nat) (e n : Nat) (ws : List (List Nat)) : Prop :=
  ws.length = n ∧ ∀ w ∈ ws, w.length = cs.length ∧ w.sum = e ∧
    ∀ d < w.length, w.getD d 0 ≤ cs.getD d 0
instance (cs : List Nat) (e n : Nat) (ws : List (List Nat)) : Decidable (BookOK cs e n ws) := by
  unfold BookOK; infer_instance

private theorem book0 : BookOK (caps 0) 8 512 (words 0) := by decide +kernel
private theorem book1 : BookOK (caps 1) 9 512 (words 1) := by decide +kernel
private theorem bookSyn : BookOK [5,6,7,5] 9 512 wordsSyn := by decide +kernel
private theorem bookWide : BookOK [7,7,6,3] 9 512 wordsWide := by decide +kernel
private theorem bookMid : BookOK (caps 2) 9 255 (words 2) := by decide +kernel
private theorem book14 : BookOK (caps 14) 17 255 (words 14) := by decide +kernel

theorem words_ok (r : Nat) (hr : r < 15) : BookOK (caps r) (roundE r) (roundN r) (words r) := by
  interval_cases r
  · exact book0
  · exact book1
  rotate_left 12
  · exact book14
  all_goals exact bookMid

theorem wordsAt_ok (U ow r : Nat) (hr : r < 15) :
    BookOK (capsAt U ow r) (roundE r) (roundN r) (wordsAt U ow r) := by
  by_cases h : r = 1
  · subst r
    simp only [capsAt, wordsAt, if_true]
    split_ifs
    · exact bookSyn
    · exact book1
    · exact bookWide
  · simp only [capsAt, wordsAt, if_neg h]; exact words_ok r hr

theorem words_length : ∀ r < 15, (words r).length = roundN r := fun r hr => (words_ok r hr).1
theorem words_spec : ∀ r < 15, ∀ w ∈ words r, w.length = (caps r).length ∧ w.sum = roundE r ∧
    ∀ d < w.length, w.getD d 0 ≤ cap r d := fun r hr => (words_ok r hr).2

/-- Number of owners in round `r`. -/
def nOwners (U r : Nat) : Nat := if r = 0 then U else if r = 1 then min (16 * U) 512 else 512

/-- Round-`(r+1)` owner below leaf `x` of owner `o`. -/
def child (r o x : Nat) : Nat := (o * 2 ^ roundL r + x) % 512

instance (r : Nat) : NeZero (roundN r) := ⟨by unfold roundN; split <;> decide⟩

/-- What a digest chooses in the few-time layer. A route with `U < 64` owners ignores the top bits of `u`. -/
structure Choice where
  u : Fin 64
  lf : (r : Fin 15) → Fin (2 ^ roundL r)
  wd : (r : Fin 15) → Fin (roundN r)
  deriving DecidableEq

def choiceEquiv : Choice ≃ Fin 64 × ((r : Fin 15) → Fin (2 ^ roundL r)) × ((r : Fin 15) → Fin (roundN r)) where
  toFun c := (c.u, c.lf, c.wd)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Choice := Fintype.ofEquiv _ choiceEquiv.symm
instance : Inhabited Choice := ⟨⟨0, fun _ => 0, fun _ => 0⟩⟩

theorem card_choice : Fintype.card Choice = 2 ^ 70 * 255 ^ 13 := by
  rw [Fintype.card_congr choiceEquiv]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty]
  decide +kernel

/-- Owner of round `r` on the path of `c`. -/
def owner (U : Nat) (c : Choice) : Nat → Nat
  | 0 => c.u.val % U
  | r + 1 => if h : r < 15 then child r (owner U c r) (c.lf ⟨r, h⟩).val else 0

def Choice.leaf (c : Choice) (r : Nat) : Nat := if h : r < 15 then (c.lf ⟨r, h⟩).val else 0
def Choice.digits (c : Choice) (r : Nat) : List Nat := if h : r < 15 then digitsOf r (c.wd ⟨r, h⟩).val else []
def Choice.digitsAt (c : Choice) (U r : Nat) : List Nat :=
  if h : r < 15 then CodeW.digitsAt U (owner U c r) r (c.wd ⟨r,h⟩).val else []
def Choice.digitAt (c : Choice) (U r d : Nat) := (c.digitsAt U r).getD d 0
def Choice.digit (c : Choice) (r d : Nat) : Nat := (c.digits r).getD d 0

end ShrincsGolfCandidate.CodeW

end

section

/-! # Mean of a rational function on a finite type (`CodeWUmean.lean`, copy of `S2795/Umean.lean`), from `OccFirewall.lean` of the 2,803 entry -/

namespace ShrincsGolfCandidate.CodeW

open scoped BigOperators

noncomputable def umean (A : Type*) [Fintype A] (f : A → ℚ) : ℚ :=
  (∑ a : A, f a) / (Fintype.card A : ℚ)

theorem umean_const (A : Type*) [Fintype A] [Nonempty A] (c : ℚ) :
    umean A (fun _ => c) = c := by
  unfold umean
  have hc : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hc]

theorem umean_mono {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a ≤ g a) :
    umean A f ≤ umean A g := by
  unfold umean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem umean_nonneg {A : Type*} [Fintype A] {f : A → ℚ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ umean A f := by
  unfold umean
  exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem umean_congr {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a = g a) :
    umean A f = umean A g := by
  unfold umean; congr 1; exact Finset.sum_congr rfl fun a _ => h a

theorem umean_add {A : Type*} [Fintype A] (f g : A → ℚ) :
    umean A (fun a => f a + g a) = umean A f + umean A g := by
  unfold umean; rw [Finset.sum_add_distrib, add_div]

theorem umean_mul_left {A : Type*} [Fintype A] (c : ℚ) (f : A → ℚ) :
    umean A (fun a => c * f a) = c * umean A f := by
  unfold umean; rw [← Finset.mul_sum, mul_div_assoc]

theorem umean_mul_right {A : Type*} [Fintype A] (f : A → ℚ) (c : ℚ) :
    umean A (fun a => f a * c) = umean A f * c := by
  unfold umean; rw [← Finset.sum_mul, div_mul_eq_mul_div]

theorem umean_sum {A J : Type*} [Fintype A] (s : Finset J) (f : J → A → ℚ) :
    umean A (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, umean A (f j) := by
  unfold umean; rw [Finset.sum_comm, Finset.sum_div]

theorem umean_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    umean (A × B) f = umean A (fun a => umean B (fun b => f (a, b))) := by
  unfold umean
  simp only [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (Fintype.card B : ℚ)]
  rw [Fintype.sum_prod_type]

theorem umean_prod_mul {A B : Type*} [Fintype A] [Fintype B] (f : A → ℚ) (g : B → ℚ) :
    umean (A × B) (fun p => f p.1 * g p.2) = umean A f * umean B g := by
  rw [umean_prod]
  simp_rw [umean_mul_left, umean_mul_right]

theorem umean_prod_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℚ) :
    umean (A × B) (fun p => f p.1) = umean A f := by
  rw [umean_prod]
  exact umean_congr fun a => umean_const B (f a)

theorem umean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
    umean A (fun a => f (e a)) = umean B f := by
  unfold umean
  rw [Fintype.card_congr e, Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)]

theorem umean_le_one_of_ind {A : Type*} [Fintype A] [Nonempty A] (P : A → Prop) [DecidablePred P] :
    umean A (fun a => if P a then (1 : ℚ) else 0) ≤ 1 := by
  calc umean A (fun a => if P a then (1 : ℚ) else 0)
      ≤ umean A (fun _ => (1 : ℚ)) := umean_mono fun a => by split_ifs <;> norm_num
    _ = 1 := umean_const A 1

end ShrincsGolfCandidate.CodeW

end

section

/-!
# When do signatures cover a digest? (`CodeWCover.lean`, copy of `S2795/Cover.lean`)

`S` is the set of few-time choices that were signed at one position. `covered` is the true condition (what the reduction gives),
`coveredD` the direct one (what the mean, path and pair tables count); the firewall bounds the difference.
-/

namespace ShrincsGolfCandidate.CodeW

/-- `a` and `b` have the same ancestor at depth `j` of a tree of depth `L`. -/
def agr (L j a b : Nat) : Prop := a / 2 ^ (L - j) = b / 2 ^ (L - j)
instance (L j a b : Nat) : Decidable (agr L j a b) := inferInstanceAs (Decidable (_ = _))

/-- Signature `h`, in the same owner as target `t`, discloses what `t` needs at level `d` of round `r`: the sibling node itself
(its leaf lies below that node), or a chain value at or before the one `t` needs. At `r = 14`, `d = 2` this is the guard. -/
def meets (r d : Nat) (t h : Choice) : Prop :=
  agr (roundL r) d (t.leaf r) (h.leaf r) ∧ (¬ agr (roundL r) (d + 1) (t.leaf r) (h.leaf r) ∨ t.digit r d ≤ h.digit r d)

/-- Some signature used owner `o` in round `r`. -/
def opened (U : Nat) (S : Set Choice) (r o : Nat) : Prop := ∃ h ∈ S, owner U h r = o

/-- The whole owner is known `k` rounds before the last: opened, or all its children are known. -/
def knownRev (U : Nat) (S : Set Choice) : Nat → Nat → Prop
  | 0, o => opened U S 14 o
  | k + 1, o => opened U S (13 - k) o ∨ ∀ x < 2 ^ roundL (13 - k), knownRev U S k (child (13 - k) o x)

def known (U : Nat) (S : Set Choice) (r o : Nat) : Prop := knownRev U S (14 - r) o

/-- Rounds 0 to 13: at every level a signature of the same owner helps, or all children `K` below the sibling node are known. -/
def coveredAt (U : Nat) (S : Set Choice) (K : Nat → Nat → Prop) (t : Choice) (r : Nat) : Prop :=
  ∀ d < roundL r, (∃ h ∈ S, owner U h r = owner U t r ∧ meets r d t h) ∨
    ∀ x < 2 ^ roundL r, agr (roundL r) d (t.leaf r) x → ¬ agr (roundL r) (d + 1) (t.leaf r) x → K (r + 1) (child r (owner U t r) x)

/-- A target with guard digit 0 needs only the leaf node, and a signature at the sibling leaf with a full level-1 digit sends it. -/
def leafSent (t h : Choice) : Prop := t.digit 14 2 = 0 ∧ agr 2 1 (t.leaf 14) (h.leaf 14) ∧ h.digit 14 1 = cap 14 1

/-- Last round: two edges and the guard. -/
def coveredLast (U : Nat) (S : Set Choice) (t : Choice) : Prop :=
  ∀ d < 3, ∃ h ∈ S, owner U h 14 = owner U t 14 ∧ (meets 14 d t h ∨ d = 2 ∧ leafSent t h)

/-- **True coverage.** -/
def covered (U : Nat) (S : Set Choice) (t : Choice) : Prop :=
  (∀ r < 14, coveredAt U S (known U S) t r) ∧ coveredLast U S t

/-- **Direct coverage**: children count only if a signature opened them, and the target's own owner or its child is opened. -/
def coveredD (U : Nat) (S : Set Choice) (t : Choice) : Prop :=
  (∀ r < 14, coveredAt U S (opened U S) t r ∧ (opened U S r (owner U t r) ∨ opened U S (r + 1) (owner U t (r + 1)))) ∧
    coveredLast U S t

theorem knownRev_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) : ∀ k o, knownRev U S k o → knownRev U T k o
  | 0, _, ⟨c, hc, e⟩ => ⟨c, h hc, e⟩
  | _ + 1, _, .inl ⟨c, hc, e⟩ => .inl ⟨c, h hc, e⟩
  | k + 1, _, .inr a => .inr fun x hx => knownRev_mono h k _ (a x hx)

theorem covered_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) {t : Choice} (c : covered U S t) : covered U T t := by
  refine ⟨fun r hr d hd => ?_, fun d hd => ?_⟩
  · rcases c.1 r hr d hd with ⟨i, hi, e⟩ | a
    · exact .inl ⟨i, h hi, e⟩
    · exact .inr fun x hx h1 h2 => knownRev_mono h _ _ (a x hx h1 h2)
  · obtain ⟨i, hi, e⟩ := c.2 d hd
    exact ⟨i, h hi, e⟩

theorem opened_known {U : Nat} {S : Set Choice} {r o : Nat} (hr : r ≤ 14) (h : opened U S r o) : known U S r o := by
  unfold known
  rcases Nat.eq_or_lt_of_le hr with rfl | hr
  · exact h
  · rw [show 14 - r = (13 - r) + 1 by omega]
    exact .inl (by rwa [show 13 - (13 - r) = r by omega])

theorem covered_of_direct {U : Nat} {S : Set Choice} {t : Choice} (c : coveredD U S t) : covered U S t :=
  ⟨fun r hr d hd => (((c.1 r hr).1 d hd)).imp id fun a x hx h1 h2 => opened_known (by omega) (a x hx h1 h2), c.2⟩

theorem not_covered_empty {U : Nat} {t : Choice} : ¬ covered U ∅ t := fun c => by
  obtain ⟨_, h, _⟩ := c.2 0 (by decide); exact h

/-- Half `b` (8 of the 16 children) of round-0 owner `o` is known from signatures of other round-0 owners. -/
def halfKnown (U : Nat) (S : Set Choice) (o b : Nat) : Prop :=
  ∀ x < 8, known U {h ∈ S | owner U h 0 ≠ o} 1 (child 0 o (8 * b + x))

/-- Some half, or both halves, of a round-0 owner are known without a signature of that owner. Both only grow with `S`. -/
def someHalf (U : Nat) (S : Set Choice) : Prop := ∃ o < U, ∃ b < 2, halfKnown U S o b
def someRoot (U : Nat) (S : Set Choice) : Prop := ∃ o < U, ∀ b < 2, halfKnown U S o b

/-! ### Owner paths and table targets

A path fixes the round-0 owner and the leaves of rounds 0 to 13; `pathCov` averages over the words and the last leaf. -/

abbrev Pth (U : Nat) : Type := Fin U × ((r : Fin 14) → Fin (2 ^ roundL r))

/-- The choice with path `p`, last leaf `l` and words `w`. -/
def ofPath {U : Nat} [NeZero U] (p : Pth U) (l : Fin 4) (w : (r : Fin 15) → Fin (roundN r)) : Choice where
  u := Fin.ofNat 64 p.1.val
  lf r := if h : r.val < 14 then p.2 ⟨r.val, h⟩ else Fin.ofNat _ l.val
  wd := w

section
attribute [local instance 10] Classical.propDecidable

/-- Share of the targets on path `p` that `S` covers directly. -/
noncomputable def pathCov (U : Nat) [NeZero U] (S : Set Choice) (p : Pth U) : ℚ :=
  umean (Fin 4 × ((r : Fin 15) → Fin (roundN r))) fun x => if coveredD U S (ofPath p x.1 x.2) then 1 else 0

/-- Mean over `q` signatures at one position. -/
noncomputable def avgSig (q : Nat) (f : Set Choice → ℚ) : ℚ := umean (Fin q → Choice) fun H => f (Set.range H)

/-- Direct and true coverage of a random target. -/
noncomputable def covDir (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if coveredD U S t then 1 else 0
noncomputable def covTrue (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if covered U S t then 1 else 0

/-- **Mean table**: `avg covDir ≤ m`. -/
def MeanLe (U q : Nat) (m : ℚ) : Prop := avgSig q (covDir U) ≤ m

/-- **Pair table**: off-diagonal pairs of paths, mean over the first path and sum over the second. -/
def PairLe (U q : Nat) [NeZero U] (b : ℚ) : Prop :=
  avgSig q (fun S => umean (Pth U) fun p => ∑ p' : Pth U, if p' = p then 0 else pathCov U S p * pathCov U S p') ≤ b

/-- **Path table**: for some rule that calls a path heavy, first moment `a` of the heavy and second moment `b` of the light paths. -/
def PathLe (U q : Nat) [NeZero U] (a b : ℚ) : Prop :=
  ∃ heavy : (Fin q → Choice) → Pth U → Prop,
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => if heavy H p then pathCov U (Set.range H) p else 0) ≤ a ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => if heavy H p then 0 else pathCov U (Set.range H) p ^ 2) ≤ b

/-! Coverage for the 91-bit row. Round 1 uses the book of the actual
owner in each comparison. The unqualified mean-chain API above is the
single-book reference used while the coverage tables migrate. -/
namespace Route

def meets (U r d : Nat) (t h : Choice) : Prop :=
  agr (roundL r) d (t.leaf r) (h.leaf r) ∧ (¬ agr (roundL r) (d + 1) (t.leaf r) (h.leaf r) ∨ t.digitAt U r d ≤ h.digitAt U r d)

def coveredAt (U : Nat) (S : Set Choice) (K : Nat → Nat → Prop) (t : Choice) (r : Nat) : Prop :=
  ∀ d < roundL r, (∃ h ∈ S, owner U h r = owner U t r ∧ meets U r d t h) ∨
    ∀ x < 2 ^ roundL r, agr (roundL r) d (t.leaf r) x → ¬ agr (roundL r) (d + 1) (t.leaf r) x → K (r + 1) (child r (owner U t r) x)

def covered (U : Nat) (S : Set Choice) (t : Choice) : Prop :=
  (∀ r < 14, coveredAt U S (known U S) t r) ∧ coveredLast U S t

/-- **Direct coverage**: children count only if a signature opened them, and the target's own owner or its child is opened. -/
def coveredD (U : Nat) (S : Set Choice) (t : Choice) : Prop :=
  (∀ r < 14, coveredAt U S (opened U S) t r ∧ (opened U S r (owner U t r) ∨ opened U S (r + 1) (owner U t (r + 1)))) ∧
    coveredLast U S t

theorem covered_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) {t : Choice} (c : covered U S t) : covered U T t := by
  refine ⟨fun r hr d hd => ?_, fun d hd => ?_⟩
  · rcases c.1 r hr d hd with ⟨i, hi, e⟩ | a
    · exact .inl ⟨i, h hi, e⟩
    · exact .inr fun x hx h1 h2 => knownRev_mono h _ _ (a x hx h1 h2)
  · obtain ⟨i, hi, e⟩ := c.2 d hd
    exact ⟨i, h hi, e⟩

theorem covered_of_direct {U : Nat} {S : Set Choice} {t : Choice} (c : coveredD U S t) : covered U S t :=
  ⟨fun r hr d hd => (((c.1 r hr).1 d hd)).imp id fun a x hx h1 h2 => opened_known (by omega) (a x hx h1 h2), c.2⟩

theorem not_covered_empty {U : Nat} {t : Choice} : ¬ covered U ∅ t := fun c => by
  obtain ⟨_, h, _⟩ := c.2 0 (by decide); exact h

noncomputable def pathCov (U : Nat) [NeZero U] (S : Set Choice) (p : Pth U) : ℚ :=
  umean (Fin 4 × ((r : Fin 15) → Fin (roundN r))) fun x => if coveredD U S (ofPath p x.1 x.2) then 1 else 0

noncomputable def covDir (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if coveredD U S t then 1 else 0
noncomputable def covTrue (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if covered U S t then 1 else 0

def MeanLe (U q : Nat) (m : ℚ) : Prop := avgSig q (covDir U) ≤ m
def PairLe (U q : Nat) [NeZero U] (b : ℚ) : Prop :=
  avgSig q (fun S => umean (Pth U) fun p => ∑ p' : Pth U, if p' = p then 0 else pathCov U S p * pathCov U S p') ≤ b
def PathLe (U q : Nat) [NeZero U] (a b : ℚ) : Prop :=
  ∃ heavy : (Fin q → Choice) → Pth U → Prop,
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => if heavy H p then pathCov U (Set.range H) p else 0) ≤ a ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => if heavy H p then 0 else pathCov U (Set.range H) p ^ 2) ≤ b

end Route

theorem covered_route (U : Nat) (S : Set Choice) (t : Choice)
    (h : ∀ r < 14, ∀ d < roundL r,
      (∃ c ∈ S, owner U c r = owner U t r ∧
        agr (roundL r) d (t.leaf r) (c.leaf r) ∧
        (¬ agr (roundL r) (d+1) (t.leaf r) (c.leaf r) ∨ t.digitAt U r d ≤ c.digitAt U r d)) ∨
      ∀ x < 2 ^ roundL r, agr (roundL r) d (t.leaf r) x →
        ¬ agr (roundL r) (d+1) (t.leaf r) x → known U S (r+1) (child r (owner U t r) x))
    (hl : coveredLast U S t) : Route.covered U S t := ⟨h, hl⟩
end

end ShrincsGolfCandidate.CodeW

end

section

/-!
# Direct coverage as a chain of 15 rounds (`CodeWMeanChain.lean`, copy of `S2795/MeanChain.lean`)

Relative to one target, a signature is in one of four classes in each round: same owner (0), same group (1: it opens children of the
target's owner), same low bits (2: it can join the group in the next round), other (3). The next class depends on the class and
the two leaves only (`cls_succ`), and round `r` of `coveredD` on the classes, leaves and words of round `r` only (`Cov`).
`mean_le_chain` bounds the mean of `covDir` by the value `Fg` of this chain, and `Fg_le` bounds `Fg` round by round.
-/

namespace ShrincsGolfCandidate.CodeW.Mean

open Finset

/-! ### Chains -/

section
attribute [local instance 10] Classical.propDecidable

variable {T : Type}

/-- One round: covered, then the value `F` of the next state. -/
noncomputable def Stp {A : Type} [Fintype A] (C : T → A → Prop) (nx : T → A → T) (F : T → ℚ) (τ : T) : ℚ :=
  umean A fun d => if C τ d then F (nx τ d) else 0

/-- Probability that all `n` rounds are covered. -/
noncomputable def Fg : (n : ℕ) → (A : Fin n → Type) → [∀ i, Fintype (A i)] → (∀ i, T → A i → Prop) → (∀ i, T → A i → T) → T → ℚ
  | 0, _, _, _, _ => fun _ => 1
  | n + 1, A, _, C, nx => Stp (C 0) (nx 0) (Fg n (fun i => A i.succ) (fun i => C i.succ) fun i => nx i.succ)

theorem chain_le : ∀ (n : ℕ) (A : Fin n → Type) [∀ i, Fintype (A i)] (C : ∀ i, T → A i → Prop) (nx : ∀ i, T → A i → T) (τ : T)
    (ev : (∀ i, A i) → Prop) (_ : ∀ ρ, ev ρ → ∃ st : Fin (n + 1) → T, st 0 = τ ∧
      ∀ i : Fin n, C i (st i.castSucc) (ρ i) ∧ st i.succ = nx i (st i.castSucc) (ρ i)),
    umean (∀ i, A i) (fun ρ => if ev ρ then 1 else 0) ≤ Fg n A C nx τ
  | 0, A, _, C, nx, τ, ev, _ => umean_le_one_of_ind ev
  | n + 1, A, _, C, nx, τ, ev, h => by
    rw [← umean_equiv (Fin.consEquiv A), umean_prod]
    refine umean_mono fun d => ?_
    by_cases hC : C 0 τ d
    · rw [if_pos hC]
      refine chain_le n _ _ _ (nx 0 τ d) _ fun ρ hρ => ?_
      obtain ⟨st, h0, hs⟩ := h _ hρ
      refine ⟨fun i => st i.succ, ?_, fun i => ?_⟩
      · have := (hs 0).2; rw [Fin.castSucc_zero, h0] at this; exact this
      · exact hs i.succ
    · rw [if_neg hC]
      have : ∀ ρ : ∀ i : Fin n, A i.succ, (if ev (Fin.consEquiv A (d, ρ)) then (1 : ℚ) else 0) = 0 := fun ρ => if_neg fun hρ => hC (by
        obtain ⟨st, h0, hs⟩ := h _ hρ
        have := (hs 0).1; rw [Fin.castSucc_zero, h0] at this; exact this)
      rw [umean_congr this]; unfold umean; simp

/-- Good value functions: between 0 and 1, and antitone in the classes. -/
structure Good [Preorder T] (F : T → ℚ) : Prop where
  nn : ∀ τ, 0 ≤ F τ
  one : ∀ τ, F τ ≤ 1
  anti : ∀ τ τ', τ ≤ τ' → F τ' ≤ F τ

theorem Good.stp [Preorder T] {A : Type} [Fintype A] [Nonempty A] {C : T → A → Prop} {nx : T → A → T} {F : T → ℚ} (hF : Good F)
    (hC : ∀ τ τ' d, τ ≤ τ' → C τ' d → C τ d) (hn : ∀ τ τ' d, τ ≤ τ' → nx τ d ≤ nx τ' d) : Good (Stp C nx F) where
  nn τ := umean_nonneg fun d => by split_ifs; exacts [hF.nn _, le_rfl]
  one τ := (umean_mono fun d => by split_ifs; exacts [hF.one _, zero_le_one]).trans_eq (umean_const A 1)
  anti τ τ' h := umean_mono fun d => by
    by_cases h' : C τ' d
    · rw [if_pos h', if_pos (hC _ _ d h h')]; exact hF.anti _ _ (hn _ _ d h)
    · rw [if_neg h']; split_ifs; exacts [hF.nn _, le_rfl]

/-- Bound the chain round by round. -/
theorem Fg_le [Preorder T] : ∀ (n : ℕ) (A : Fin n → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (C : ∀ i, T → A i → Prop)
    (nx : ∀ i, T → A i → T) (_ : ∀ i τ τ' d, τ ≤ τ' → C i τ' d → C i τ d) (_ : ∀ i τ τ' d, τ ≤ τ' → nx i τ d ≤ nx i τ' d)
    (V : Fin (n + 1) → T → ℚ) (_ : ∀ τ, 1 ≤ V (Fin.last n) τ)
    (_ : ∀ (i : Fin n) (F : T → ℚ), Good F → (∀ τ, F τ ≤ V i.succ τ) → ∀ τ, Stp (C i) (nx i) F τ ≤ V i.castSucc τ),
    Good (Fg n A C nx) ∧ ∀ τ, Fg n A C nx τ ≤ V 0 τ
  | 0, _, _, _, _, _, _, _, _, hl, _ => ⟨⟨fun _ => zero_le_one, fun _ => le_rfl, fun _ _ _ => le_rfl⟩, hl⟩
  | n + 1, A, _, _, C, nx, hC, hn, V, hl, hs => by
    obtain ⟨g, b⟩ := Fg_le n (fun i => A i.succ) (fun i => C i.succ) (fun i => nx i.succ) (fun i => hC i.succ) (fun i => hn i.succ)
      (fun i => V i.succ) hl fun i => hs i.succ
    exact ⟨g.stp (hC 0) (hn 0), hs 0 _ g b⟩

/-! ### Classes -/

/-- Group and low-bit moduli of round `r`. -/
def mg (r : ℕ) : ℕ := if r < 2 then 32 else 64
def ml (r : ℕ) : ℕ := if r = 0 then 2 else if r = 1 then 4 else 8

def clsN (r a b : ℕ) : Fin 4 := if a = b then 0 else if a % mg r = b % mg r then 1 else if a % ml r = b % ml r then 2 else 3
/-- Class of signature `h` for target `t` in round `r`. -/
def cls (U r : ℕ) (t h : Choice) : Fin 4 := clsN r (owner U h r) (owner U t r)
/-- Next class of a signature at leaf `x`, target leaf `l`. -/
def nt (r : ℕ) (κ : Fin 4) (l x : ℕ) : Fin 4 := if x = l then ![0, 0, 1, 2] κ else if x % ml (r + 1) = l % ml (r + 1) then 2 else 3

theorem nt_mono (r : ℕ) {κ κ' : Fin 4} (h : κ ≤ κ') (l x : ℕ) : nt r κ l x ≤ nt r κ' l x := by
  unfold nt; split_ifs
  · revert h; revert κ κ'; decide
  · exact le_rfl
  · exact le_rfl

theorem owner_lt {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (c : Choice) :
    owner U c 0 < U ∧ owner U c 1 < 16 * U ∧ ∀ r, owner U c r < 512 := by
  have h0 : owner U c 0 < U := Nat.mod_lt _ (by omega)
  refine ⟨h0, ?_, ?_⟩
  · have := (c.lf ⟨0, by decide⟩).isLt
    simp only [owner, child, roundL] at *; norm_num at *; omega
  · rintro (_ | r)
    · omega
    · unfold owner child; split_ifs <;> omega

theorem leaf_lt (c : Choice) (r : ℕ) : c.leaf r < 2 ^ roundL r := by
  unfold Choice.leaf; split_ifs with h
  · exact (c.lf ⟨r, h⟩).isLt
  · positivity

theorem owner_succ (U : ℕ) (c : Choice) {r : ℕ} (hr : r < 15) : owner U c (r + 1) = (owner U c r * 2 ^ roundL r + c.leaf r) % 512 := by
  simp only [owner, Choice.leaf, dif_pos hr, child]

theorem cls_succ {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (t h : Choice) {r : ℕ} (hr : r < 14) :
    cls U (r + 1) t h = nt r (cls U r t h) (t.leaf r) (h.leaf r) := by
  obtain ⟨a0, a1, a2⟩ := owner_lt hU t
  obtain ⟨b0, b1, b2⟩ := owner_lt hU h
  have l1 := leaf_lt t r
  have l2 := leaf_lt h r
  have a3 := a2 r
  have b3 := b2 r
  unfold cls nt
  rw [owner_succ U t (by omega), owner_succ U h (by omega)]
  rcases Nat.lt_or_ge r 2 with h2 | h2
  · interval_cases r
    · simp only [roundL] at l1 l2 ⊢
      norm_num at l1 l2 ⊢
      generalize owner U t 0 = a at *; generalize owner U h 0 = b at *
      simp only [clsN, mg, ml]; norm_num
      split_ifs <;> first | rfl | omega
    · simp only [roundL] at l1 l2 ⊢
      norm_num at l1 l2 ⊢
      generalize owner U t 1 = a at *; generalize owner U h 1 = b at *
      simp only [clsN, mg, ml]; norm_num
      split_ifs <;> first | rfl | omega
  · have e : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos hr]
    rw [e] at l1 l2 ⊢
    have m1 : mg r = 64 := if_neg (by omega)
    have m2 : mg (r + 1) = 64 := if_neg (by omega)
    have m3 : ml r = 8 := by unfold ml; rw [if_neg (by omega), if_neg (by omega)]
    have m4 : ml (r + 1) = 8 := by unfold ml; rw [if_neg (by omega), if_neg (by omega)]
    norm_num at l1 l2 ⊢
    generalize owner U t r = a at *; generalize owner U h r = b at *
    simp only [clsN, m1, m2, m3, m4]
    split_ifs <;> first | rfl | omega
end
end ShrincsGolfCandidate.CodeW.Mean

end

section

/-!
# From `covDir` to the chain (`CodeWMeanRound.lean`, copy of `S2795/MeanRound.lean`)

`Cov r κ d`: round `r` covers the target, given the classes `κ` and the leaves and words `d` of that round. `mean_le_chain` is the link between
`coveredD` and the recursions: the mean over signatures and target is at most the mean over first owners of the chain value.
-/

namespace ShrincsGolfCandidate.CodeW.Mean

open Finset

variable {I : Type}

/-- Leaves and words of one round: target, signatures. -/
abbrev Rd (I : Type) (r : ℕ) : Type := (Fin (2 ^ roundL r) × Fin (roundN r)) × (I → Fin (2 ^ roundL r) × Fin (roundN r))

instance (I : Type) (r : ℕ) : Nonempty (Rd I r) := ⟨⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩

/-- Digit `d` of word `k` of round `r`. -/
def dgt (r k d : ℕ) : ℕ := (digitsOf r k).getD d 0

/-- `meets` for leaves `l`, `x` and words `w`, `v` of round `r`. -/
def mt (r j l w x v : ℕ) : Prop := agr (roundL r) j l x ∧ (¬ agr (roundL r) (j + 1) l x ∨ dgt r w j ≤ dgt r v j)
instance (r j l w x v : ℕ) : Decidable (mt r j l w x v) := inferInstanceAs (Decidable (_ ∧ _))
/-- The same with `leafSent` (last round). -/
def mtL (r j l w x v : ℕ) : Prop := mt r j l w x v ∨ j = 2 ∧ dgt r w 2 = 0 ∧ agr 2 1 l x ∧ dgt r v 1 = cap 14 1
instance (r j l w x v : ℕ) : Decidable (mtL r j l w x v) := inferInstanceAs (Decidable (_ ∨ _))

/-- Rounds 0 to 13. -/
def CovM (r : ℕ) (κ : I → Fin 4) (d : Rd I r) : Prop :=
  (∀ j < roundL r, (∃ i, κ i = 0 ∧ mt r j d.1.1 d.1.2 (d.2 i).1 (d.2 i).2) ∨
    ∀ y < 2 ^ roundL r, agr (roundL r) j d.1.1 y → ¬ agr (roundL r) (j + 1) d.1.1 y → ∃ i, κ i ≤ 1 ∧ (d.2 i).1.val = y) ∧
  ((∃ i, κ i = 0) ∨ ∃ i, κ i ≤ 1 ∧ (d.2 i).1.val = d.1.1.val)

/-- Last round. -/
def CovL (r : ℕ) (κ : I → Fin 4) (d : Rd I r) : Prop := ∀ j < 3, ∃ i, κ i = 0 ∧ mtL r j d.1.1 d.1.2 (d.2 i).1 (d.2 i).2

def Cov (r : Fin 15) (κ : I → Fin 4) (d : Rd I r) : Prop := (r.val < 14 → CovM r κ d) ∧ (r.val = 14 → CovL r κ d)

def Nx (r : Fin 15) (κ : I → Fin 4) (d : Rd I r) (i : I) : Fin 4 := nt r (κ i) d.1.1 (d.2 i).1

theorem Nx_mono (r : Fin 15) (κ κ' : I → Fin 4) (d : Rd I r) (h : κ ≤ κ') : Nx r κ d ≤ Nx r κ' d := fun i => nt_mono r (h i) _ _

theorem le0 {a b : Fin 4} (h : a ≤ b) (hb : b = 0) : a = 0 := by subst hb; exact Fin.le_zero_iff.mp h

theorem Cov_mono (r : Fin 15) (κ κ' : I → Fin 4) (d : Rd I r) (h : κ ≤ κ') (c : Cov r κ' d) : Cov r κ d := by
  refine ⟨fun hr => ⟨fun j hj => ?_, ?_⟩, ?_⟩
  · rcases (c.1 hr).1 j hj with ⟨i, hi, e⟩ | a
    · exact .inl ⟨i, le0 (h i) hi, e⟩
    · exact .inr fun y hy h1 h2 => by obtain ⟨i, hi, e⟩ := a y hy h1 h2; exact ⟨i, (h i).trans hi, e⟩
  · rcases (c.1 hr).2 with ⟨i, hi⟩ | ⟨i, hi, e⟩
    · exact .inl ⟨i, le0 (h i) hi⟩
    · exact .inr ⟨i, (h i).trans hi, e⟩
  · intro hr j hj
    obtain ⟨i, hi, e⟩ := c.2 hr j hj
    exact ⟨i, le0 (h i) hi, e⟩

/-- A signature opens child `y` of the target's owner: same group, leaf `y`. -/
theorem open_child {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (t h : Choice) {r y : ℕ} (hr : r < 14) (hy : y < 2 ^ roundL r)
    (e : owner U h (r + 1) = child r (owner U t r) y) : cls U r t h ≤ 1 ∧ h.leaf r = y := by
  have a3 := (owner_lt hU t).2.2 r
  have b3 := (owner_lt hU h).2.2 r
  have l2 := leaf_lt h r
  rw [owner_succ U h (by omega), child] at e
  have key : owner U h r % mg r = owner U t r % mg r ∧ h.leaf r = y := by
    rcases Nat.lt_or_ge r 2 with h2 | h2
    · have e1 : roundL r = 4 := if_pos h2
      have e2 : mg r = 32 := if_pos h2
      rw [e1] at e l2 hy; rw [e2]; norm_num at e l2 hy; omega
    · have e1 : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos hr]
      have e2 : mg r = 64 := if_neg (by omega)
      rw [e1] at e l2 hy; rw [e2]; norm_num at e l2 hy; omega
  refine ⟨?_, key.2⟩
  unfold cls clsN
  split_ifs
  · decide
  · exact le_rfl
  · exact absurd key.1 ‹_›
  · exact absurd key.1 ‹_›

theorem cls_zero {U r : ℕ} {t h : Choice} : cls U r t h = 0 ↔ owner U h r = owner U t r := by
  unfold cls clsN; split_ifs with h1 h2 h3 <;> simp [h1]

theorem leaf_eq (c : Choice) (r : Fin 15) : c.leaf r = (c.lf r).val := dif_pos r.isLt
theorem digit_eq (c : Choice) (r : Fin 15) (d : ℕ) : c.digit r d = dgt r (c.wd r) d := by
  unfold Choice.digit Choice.digits dgt; rw [dif_pos r.isLt]

/-- What round `r` sees of target `t` and signatures `H`. -/
def obs (t : Choice) (H : I → Choice) (r : Fin 15) : Rd I r := ((t.lf r, t.wd r), fun i => ((H i).lf r, (H i).wd r))

theorem cov_obs {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (t : Choice) (H : I → Choice) (c : coveredD U (Set.range H) t) (r : Fin 15) :
    Cov r (fun i => cls U r t (H i)) (obs t H r) := by
  have lt := leaf_eq t r
  refine ⟨fun hr => ⟨fun j hj => ?_, ?_⟩, ?_⟩
  · rcases (c.1 r hr).1 j hj with ⟨_, ⟨i, rfl⟩, e, m⟩ | a
    · refine .inl ⟨i, cls_zero.mpr e, ?_⟩
      unfold meets at m
      rw [leaf_eq, leaf_eq, digit_eq, digit_eq] at m
      exact m
    · refine .inr fun y hy h1 h2 => ?_
      obtain ⟨_, ⟨i, rfl⟩, e⟩ := a y hy (lt ▸ h1) (lt ▸ h2)
      obtain ⟨p, e⟩ := open_child hU t (H i) hr hy e
      exact ⟨i, p, (leaf_eq (H i) r).symm.trans e⟩
  · rcases (c.1 r hr).2 with ⟨_, ⟨i, rfl⟩, e⟩ | ⟨_, ⟨i, rfl⟩, e⟩
    · exact .inl ⟨i, cls_zero.mpr e⟩
    · have e' : owner U t (r + 1) = child r (owner U t r) (t.leaf r) := by rw [owner_succ U t (by omega)]; rfl
      obtain ⟨p, e⟩ := open_child hU t (H i) hr (leaf_lt t r) (e.trans e')
      exact .inr ⟨i, p, (leaf_eq (H i) r).symm.trans (e.trans lt)⟩
  · intro hr j hj
    obtain rfl : r = 14 := Fin.ext hr
    obtain ⟨_, ⟨i, rfl⟩, e, m⟩ := c.2 j hj
    refine ⟨i, cls_zero.mpr e, ?_⟩
    have l1 := leaf_eq t 14
    have l2 := leaf_eq (H i) 14
    have d1 := digit_eq t 14
    have d2 := digit_eq (H i) 14
    change t.leaf 14 = _ at l1; change (H i).leaf 14 = _ at l2
    change ∀ d, t.digit 14 d = _ at d1; change ∀ d, (H i).digit 14 d = _ at d2
    unfold meets leafSent at m
    rw [l1, l2, d1, d1, d2, d2] at m
    exact m

theorem Nx_obs {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (t : Choice) (H : I → Choice) (r : Fin 15) (hr : r.val < 14) :
    (fun i => cls U (r + 1) t (H i)) = Nx r (fun i => cls U r t (H i)) (obs t H r) := by
  funext i
  rw [cls_succ hU t (H i) hr, leaf_eq, leaf_eq]; rfl

section
attribute [local instance 10] Classical.propDecidable

/-- Value of the whole chain from the classes of round 0. -/
noncomputable def Val (I : Type) [Fintype I] [DecidableEq I] : (I → Fin 4) → ℚ := Fg 15 (fun r => Rd I r) (fun r => Cov r) fun r => Nx r

/-- Signatures and target, sorted by rounds. -/
def sortE (I : Type) : (I → Choice) × Choice ≃ ((I → Fin 64) × Fin 64) × ((r : Fin 15) → Rd I r) where
  toFun p := ((fun i => (p.1 i).u, p.2.u), obs p.2 p.1)
  invFun p := (fun i => ⟨p.1.1 i, fun r => ((p.2 r).2 i).1, fun r => ((p.2 r).2 i).2⟩, ⟨p.1.2, fun r => (p.2 r).1.1, fun r => (p.2 r).1.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Link to the recursions.** -/
theorem mean_le_chain {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (q : ℕ) :
    avgSig q (covDir U) ≤ umean ((Fin q → Fin 64) × Fin 64) fun u => Val (Fin q) fun i => clsN 0 ((u.1 i).val % U) (u.2.val % U) := by
  unfold avgSig covDir
  rw [← umean_prod fun p : (Fin q → Choice) × Choice => if coveredD U (Set.range p.1) p.2 then (1 : ℚ) else 0,
    ← umean_equiv (sortE (Fin q)).symm, umean_prod]
  refine umean_mono fun u => chain_le 15 _ _ _ _ _ fun ρ hρ => ?_
  set p := (sortE (Fin q)).symm (u, ρ) with hp
  have e : sortE (Fin q) p = (u, ρ) := Equiv.apply_symm_apply _ _
  have e1 : ((fun i => (p.1 i).u, p.2.u) : (Fin q → Fin 64) × Fin 64) = u := congrArg Prod.fst e
  have e2 : obs p.2 p.1 = ρ := congrArg Prod.snd e
  refine ⟨fun r => if r.val < 15 then fun i => cls U r p.2 (p.1 i) else Nx 14 (fun i => cls U 14 p.2 (p.1 i)) (obs p.2 p.1 14), ?_,
    fun r => ?_⟩
  · rw [← e1]; rfl
  · rw [← e2]
    have h1 : (r.castSucc : Fin 16).val < 15 := r.isLt
    simp only [if_pos h1]
    refine ⟨cov_obs hU p.2 p.1 hρ r, ?_⟩
    rcases Nat.lt_or_ge r.val 14 with hr | hr
    · rw [if_pos (by rw [Fin.val_succ]; omega)]
      exact Nx_obs hU p.2 p.1 r hr
    · obtain rfl : r = 14 := Fin.ext (by have := r.isLt; change r.val = 14; omega)
      rfl
end
end ShrincsGolfCandidate.CodeW.Mean

end
