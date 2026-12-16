-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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

-- Only four different pairs of caps and sums occur.
theorem words_length : ∀ r < 15, (words r).length = roundN r := by
  intro r _
  unfold words roundN caps roundE
  split_ifs <;> first | omega | rfl

-- Each branch has a distinct first digit. The tails enumerate the
-- remaining sum without duplicates by induction on the cap list.
private theorem cw_nodup (cs : List Nat) (e : Nat) : (cwList cs e).Nodup := by
  induction cs generalizing e with
  | nil => rw [cwList]; split <;> simp
  | cons c cs ih =>
    rw [cwList, List.nodup_flatMap]
    refine ⟨fun d _ => (ih (e - d)).map (fun _ _ h => (List.cons.inj h).2),
      List.nodup_range.imp ?_⟩
    intro a b hab w ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, h⟩ := List.mem_map.mp hb
    exact hab (List.cons.inj h).1.symm

theorem words_nodup : ∀ r < 15, (words r).Nodup := fun _ _ => cw_nodup _ _

private theorem cw_spec (cs : List Nat) (e : Nat) (w : List Nat) (h : w ∈ cwList cs e) :
    w.length = cs.length ∧ w.sum = e ∧ ∀ d < w.length, w.getD d 0 ≤ cs.getD d 0 := by
  induction cs generalizing w e with
  | nil =>
    rw [cwList] at h
    split at h
    · simp_all
    · simp at h
  | cons c cs ih =>
    rw [cwList, List.mem_flatMap] at h
    obtain ⟨x, hx, hw⟩ := h
    obtain ⟨xs, hs, rfl⟩ := List.mem_map.mp hw
    have hxe := Nat.le_of_lt_succ (List.mem_range.mp hx)
    obtain ⟨hl, he, hd⟩ := ih (e - x) xs hs
    refine ⟨congrArg Nat.succ hl, ?_, ?_⟩
    · rw [List.sum_cons, he, Nat.add_sub_of_le (le_trans hxe (min_le_right _ _))]
    · intro d h
      cases d with
      | zero => exact le_trans hxe (min_le_left _ _)
      | succ d => exact hd d (Nat.lt_of_succ_lt_succ h)

theorem words_spec : ∀ r < 15, ∀ w ∈ words r, w.length = (caps r).length ∧ w.sum = roundE r ∧
    ∀ d < w.length, w.getD d 0 ≤ cap r d := fun _ _ _ h => cw_spec _ _ _ h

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
