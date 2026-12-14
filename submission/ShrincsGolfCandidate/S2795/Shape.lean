-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Few-time layer of S = 2,795: rounds, codes, owners (`Shape.lean`)

Heavy tables import this file and `Cover.lean` only. Nothing here may mention positions, load, hashing or the wire format.

15 rounds. Round `r` has owner trees of depth `roundL r`; a word gives one digit per tree level (the last round has a third
digit, the guard on the leaf). `U` is the number of round-0 owners: 16, 32 or 64, depending on the hypertree route.
-/

namespace ShrincsGolfCandidate.S2795

abbrev ROUNDS : Nat := 15

/-- Depth of the owner trees of round `r`: 16, 16, 8 (12 times), 4 leaves. -/
def roundL (r : Nat) : Nat := if r < 2 then 4 else if r < 14 then 3 else 2

/-- Digit caps from the root down; the last round ends with the guard. -/
def caps (r : Nat) : List Nat :=
  if r = 0 then [4, 6, 8, 8] else if r = 1 then [6, 7, 7, 4] else if r < 14 then [8, 8, 6] else [9, 14, 19]

def cap (r d : Nat) : Nat := (caps r).getD d 0

/-- Digit sum. -/
def roundE (r : Nat) : Nat := if r < 2 then 9 else if r < 14 then 9 else 20

/-- Number of words. -/
def roundN (r : Nat) : Nat := if r = 0 then 173 else if r = 1 then 167 else if r < 14 then 47 else 143

/-- Words with the given caps and digit sum, in lexicographic order. -/
def cwList : List Nat → Nat → List (List Nat)
  | [], E => if E = 0 then [[]] else []
  | c :: cs, E => (List.range (min c E + 1)).flatMap fun d => (cwList cs (E - d)).map (d :: ·)

def words (r : Nat) : List (List Nat) := cwList (caps r) (roundE r)

/-- Word number `k` of round `r`. -/
def digitsOf (r k : Nat) : List Nat := (words r).getD k []

theorem words_length : ∀ r < 15, (words r).length = roundN r := by decide +kernel

/-- Different choices of the first digit produce disjoint lists. Within
each list, prefixing the same digit preserves the inductive invariant. -/
private theorem cwNodup (cs : List Nat) (n : Nat) : (cwList cs n).Nodup := by
  induction cs generalizing n with
  | nil => simp only [cwList]; split <;> simp
  | cons c cs ih =>
    rw [cwList, List.nodup_flatMap]
    constructor
    · intro d _
      exact (ih (n - d)).map (fun _ _ h => (List.cons.inj h).2)
    · apply List.nodup_range.imp
      intro a b hab xs ha hb
      obtain ⟨ys, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨zs, _, eq⟩ := List.mem_map.mp hb
      exact hab (List.cons.inj eq).1.symm

private theorem cwValid {cs : List Nat} {n : Nat} {xs : List Nat} (h : xs ∈ cwList cs n) :
    xs.length = cs.length ∧ xs.sum = n ∧
      ∀ d < xs.length, xs.getD d 0 ≤ cs.getD d 0 := by
  induction cs generalizing n xs with
  | nil =>
    cases n with
    | zero =>
      simp [cwList] at h
      subst xs
      simp
    | succ n => simp [cwList] at h
  | cons c cs ih =>
    rw [cwList] at h
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hx
    have bound := List.mem_range.mp ha
    obtain ⟨len, sum, cap'⟩ := ih hy
    refine ⟨by simp [len], by rw [List.sum_cons, sum]; omega, ?_⟩
    intro d hd
    cases d with
    | zero =>
      change a ≤ c
      omega
    | succ d =>
      rw [List.getD_cons_succ, List.getD_cons_succ]
      exact cap' d (by simpa using hd)

theorem words_nodup : ∀ r < 15, (words r).Nodup := fun r _ => cwNodup _ _
theorem words_spec : ∀ r < 15, ∀ w ∈ words r, w.length = (caps r).length ∧ w.sum = roundE r ∧
    ∀ d < w.length, w.getD d 0 ≤ cap r d := by
  intro r _ w h
  exact cwValid (cs := caps r) (n := roundE r) h

/-- Number of owners in round `r`. -/
def nOwners (U r : Nat) : Nat := if r = 0 then U else if r = 1 then min (16 * U) 512 else 512

/-- Round-`(r+1)` owner below leaf `x` of owner `o`. -/
def child (r o x : Nat) : Nat := (o * 2 ^ roundL r + x) % 512

instance (r : Nat) : NeZero (roundN r) := ⟨by unfold roundN; split_ifs <;> decide⟩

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

theorem card_choice : Fintype.card Choice = 2 ^ 52 * 173 * 167 * 47 ^ 12 * 143 := by
  rw [Fintype.card_congr choiceEquiv]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty]
  decide +kernel

/-- Owner of round `r` on the path of `c`. -/
def owner (U : Nat) (c : Choice) : Nat → Nat
  | 0 => c.u.val % U
  | r + 1 => if h : r < 15 then child r (owner U c r) (c.lf ⟨r, h⟩).val else 0

def Choice.leaf (c : Choice) (r : Nat) : Nat := if h : r < 15 then (c.lf ⟨r, h⟩).val else 0
def Choice.digits (c : Choice) (r : Nat) : List Nat := if h : r < 15 then digitsOf r (c.wd ⟨r, h⟩).val else []
def Choice.digit (c : Choice) (r d : Nat) : Nat := (c.digits r).getD d 0

end ShrincsGolfCandidate.S2795
