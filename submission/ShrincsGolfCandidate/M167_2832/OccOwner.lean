import ShrincsGolfCandidate.M167_2832.FtsShape
import ShrincsGolfCandidate.M167_2832.FtsChoice
import ShrincsGolfCandidate.M167_2832.BgsCode
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# `M167_2832` Sparse De Bruijn Owner, Local Coverage Predicates, and Sibling Blocks (`OccOwner.lean`)

Provides:
- `Nibble := Fin 16`, `Owner` (`older, recent : Nibble`), `Owner.initial`, `Owner.shift`, `Owner.addr`,
  `sameRecent`, `sameOwner`, `hitSet`, and `owner_transition`.
- `bgsOwner (b : BgsChoice) (r : Fin 12) : Owner` matching `bgsOwnerOf b.uInit b.leaves0 r.val`.
- Guardless `L = 4` sibling-block geometry (`inSibBlock`, `inSameSubtree`, `inSibBlock_exists_of_ne`,
  `priorMeetsGL`) for rounds `r = 0..10`.
- Mode 3 `L = 2` guarded + `lgt` (`gtRouteB`) local coverage predicate `priorMeetsLGT` for round `r = 11`.
-/

namespace ShrincsGolfCandidate.M167_2832.OccOwner

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open scoped BigOperators

set_option linter.unusedSectionVars false

abbrev Nibble := Fin 16
abbrev Rounds := Fin BGS_ROUNDS

structure Owner where
  older : Nibble
  recent : Nibble
  deriving DecidableEq, Fintype

namespace Owner

def initial (b : Nibble) : Owner := ⟨⟨0, by decide⟩, b⟩
def shift (u : Owner) (edge : Nibble) : Owner := ⟨u.recent, edge⟩
def addr (u : Owner) : Nat := u.older.val * 16 + u.recent.val

theorem initial_addr (b : Nibble) : (initial b).addr = b.val := by
  simp [initial, addr]

theorem addr_lt (u : Owner) : u.addr < 256 := by
  have := u.older.isLt; have := u.recent.isLt; simp only [addr]; omega

theorem addr_injective : Function.Injective addr := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  dsimp [addr] at h
  have := b.isLt; have := d.isLt
  congr 1 <;> apply Fin.ext <;> omega

theorem shift_addr (u : Owner) (edge : Nibble) :
    (u.shift edge).addr = (u.addr % 16) * 16 + edge.val := by
  have h := u.recent.isLt
  simp [addr, shift, Nat.mod_eq_of_lt h]

@[simp] theorem shift_eq {u w : Owner} {x y : Nibble} :
    u.shift x = w.shift y ↔ u.recent = w.recent ∧ x = y := by
  simp [shift]

end Owner

section OwnerSets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sameRecent (prior : ι → Owner) (target : Owner) : Finset ι :=
  Finset.univ.filter fun i => (prior i).recent = target.recent

def sameOwner (prior : ι → Owner) (target : Owner) : Finset ι :=
  Finset.univ.filter fun i => prior i = target

def hitSet (route : ι → Nibble) (edge : Nibble) : Finset ι :=
  Finset.univ.filter fun i => route i = edge

theorem sameOwner_subset (p : ι → Owner) (t : Owner) : sameOwner p t ⊆ sameRecent p t := by
  intro i hi
  simp only [sameOwner, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp [sameRecent, hi]

@[simp] theorem recent_shift (p : ι → Owner) (t : Owner) (r : ι → Nibble) (e : Nibble) :
    sameRecent (fun i => (p i).shift (r i)) (t.shift e) = hitSet r e := rfl

@[simp] theorem owner_shift (p : ι → Owner) (t : Owner) (r : ι → Nibble) (e : Nibble) :
    sameOwner (fun i => (p i).shift (r i)) (t.shift e) = sameRecent p t ∩ hitSet r e := by
  ext; simp [sameOwner, sameRecent, hitSet]

theorem hit_partition (M Z X : Finset ι) (hm : M ⊆ Z) :
    (Z ∩ X).card = (M ∩ X).card + ((Z \ M) ∩ X).card ∧
    X.card = (M ∩ X).card + ((Z \ M) ∩ X).card + ((Finset.univ \ Z) ∩ X).card := by
  classical
  have a : Disjoint (M ∩ X) ((Z \ M) ∩ X) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  have b : Disjoint (Z ∩ X) ((Finset.univ \ Z) ∩ X) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  have ab : (M ∩ X) ∪ ((Z \ M) ∩ X) = Z ∩ X := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    have : i ∈ M → i ∈ Z := fun h => hm h
    tauto
  have bc : (Z ∩ X) ∪ ((Finset.univ \ Z) ∩ X) = X := by ext; simp; tauto
  have ha := Finset.card_union_of_disjoint a
  have hb := Finset.card_union_of_disjoint b
  rw [ab] at ha; rw [bc, ha] at hb
  exact ⟨ha, hb⟩

theorem owner_transition (p : ι → Owner) (t : Owner) (r : ι → Nibble) (e : Nibble) :
    let M := sameOwner p t
    let Z := sameRecent p t
    let X := hitSet r e
    let v := (M ∩ X).card
    let a := ((Z \ M) ∩ X).card
    let b := ((Finset.univ \ Z) ∩ X).card
    let p' := fun i => (p i).shift (r i)
    (sameRecent p' (t.shift e)).card = v + a + b ∧ (sameOwner p' (t.shift e)).card = v + a := by
  dsimp only
  rw [recent_shift, owner_shift]
  exact (hit_partition _ _ _ (sameOwner_subset p t)).symm

end OwnerSets

/-! ### BGS-CC Owner Chain on `BgsChoice` -/

/-- Sparse De Bruijn owner of `b : BgsChoice` at round `r : Fin 12`. -/
def bgsOwner (b : BgsChoice) (r : Rounds) : Owner :=
  if h0 : r.val = 0 then Owner.initial b.uInit
  else if h1 : r.val = 1 then ⟨b.uInit, b.leaves0 ⟨0, by decide⟩⟩
  else ⟨b.leaves0 ⟨r.val - 2, by have := r.isLt; unfold BGS_ROUNDS at this; omega⟩,
        b.leaves0 ⟨r.val - 1, by have := r.isLt; unfold BGS_ROUNDS at this; omega⟩⟩

theorem bgsOwner_zero (b : BgsChoice) : bgsOwner b ⟨0, by decide⟩ = Owner.initial b.uInit := rfl

theorem bgsOwner_one (b : BgsChoice) :
    bgsOwner b ⟨1, by decide⟩ = ⟨b.uInit, b.leaves0 ⟨0, by decide⟩⟩ := rfl

theorem bgsOwner_succ (b : BgsChoice) (r : Fin 11) :
    bgsOwner b ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ =
      (bgsOwner b ⟨r.val, by unfold BGS_ROUNDS; omega⟩).shift (b.leaves0 r) := by
  rcases r with ⟨rv, hrv⟩
  cases rv with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      simp only [bgsOwner, Owner.shift]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      rfl

theorem bgsOwner_recent (b : BgsChoice) (r : Fin 11) :
    (bgsOwner b ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).recent = b.leaves0 r := by
  rw [bgsOwner_succ b r]; rfl

theorem bgsOwner_succ_eq_shift (b : BgsChoice) (k : Fin 10) (ow : Owner) (y : Nibble) :
    bgsOwner b ⟨k.val + 2, by unfold BGS_ROUNDS; omega⟩ = ow.shift y ↔
      b.leaves0 ⟨k.val, by omega⟩ = ow.recent ∧ b.leaves0 ⟨k.val + 1, by omega⟩ = y := by
  have h1 := bgsOwner_succ b ⟨k.val + 1, by omega⟩
  have h2 := bgsOwner_recent b ⟨k.val, by omega⟩
  rw [h1, Owner.shift_eq, h2]

theorem bgsOwner_addr_eq (b : BgsChoice) (r : Rounds) :
    (bgsOwner b r).addr = bgsOwnerOf b.uInit b.leaves0 r.val := by
  rcases r with ⟨rv, hrv⟩
  unfold BGS_ROUNDS at hrv
  cases rv with
  | zero =>
    have h0 : (⟨0, hrv⟩ : Rounds) = ⟨0, by decide⟩ := rfl
    rw [h0, bgsOwner_zero, Owner.initial_addr, bgsOwnerOf_zero]
  | succ k =>
    cases k with
    | zero =>
      have h1 : (⟨1, hrv⟩ : Rounds) = ⟨1, by decide⟩ := rfl
      rw [h1, bgsOwner_one, Owner.addr, bgsOwnerOf_one]
    | succ m =>
      have hm : m < 10 := by omega
      have h2 : bgsOwner b ⟨m + 2, hrv⟩ =
          ⟨b.leaves0 ⟨m, by omega⟩, b.leaves0 ⟨m + 1, by omega⟩⟩ := by
        simp only [bgsOwner]
        rw [dif_neg (by omega), dif_neg (by omega)]
        rfl
      rw [h2, Owner.addr, bgsOwnerOf_succ_succ b.uInit b.leaves0 hm]

/-! ### Guardless `L = 4` Sibling-Block Geometry & Local Predicates -/

/-- Sibling-block membership for a guardless `L = 4` round at depth `d : Fin 4`:
    `x ∈ S_d(l)` iff `x / 2^(3 - d) = (l / 2^(3 - d)) ^^^ 1`. -/
def inSibBlock (d : Fin 4) (l x : Fin 16) : Prop :=
  x.val / 2 ^ (3 - d.val) = (l.val / 2 ^ (3 - d.val)) ^^^ 1

instance (d : Fin 4) (l x : Fin 16) : Decidable (inSibBlock d l x) := by
  unfold inSibBlock; infer_instance

/-- Same-subtree membership at depth `d : Fin 4` (`x / 2^(3 - d) = l / 2^(3 - d)`). -/
def inSameSubtree (d : Fin 4) (l x : Fin 16) : Prop :=
  x.val / 2 ^ (3 - d.val) = l.val / 2 ^ (3 - d.val)

instance (d : Fin 4) (l x : Fin 16) : Decidable (inSameSubtree d l x) := by
  unfold inSameSubtree; infer_instance

/-- Every `x ≠ l` in `Fin 16` lies in `inSibBlock d l` for some depth `d : Fin 4`. -/
theorem inSibBlock_exists_of_ne : ∀ (l x : Fin 16), x ≠ l → ∃ d : Fin 4, inSibBlock d l x := by
  decide

/-- No `x` equals `l` while lying in `inSibBlock d l`. -/
theorem ne_of_inSibBlock : ∀ (d : Fin 4) (l x : Fin 16), inSibBlock d l x → x ≠ l := by
  decide

/-- The 4 sibling blocks `S_0(l), S_1(l), S_2(l), S_3(l)` are pairwise disjoint. -/
theorem inSibBlock_disjoint :
    ∀ (d₁ d₂ : Fin 4) (l x : Fin 16), inSibBlock d₁ l x → inSibBlock d₂ l x → d₁ = d₂ := by
  decide

/-- Guardless `L = 4` same-owner local satisfaction at depth `d : Fin 4`. -/
def priorMeetsGL (l_t : Fin 16) (w_t : Fin 4 → Nat) (l_i : Fin 16) (w_i : Fin 4 → Nat) (d : Fin 4) : Prop :=
  inSibBlock d l_t l_i ∨ (inSameSubtree d l_t l_i ∧ w_t d ≤ w_i d)

instance (l_t : Fin 16) (w_t : Fin 4 → Nat) (l_i : Fin 16) (w_i : Fin 4 → Nat) (d : Fin 4) :
    Decidable (priorMeetsGL l_t w_t l_i w_i d) := by
  unfold priorMeetsGL; infer_instance

/-! ### Round-11 Mode 3 `L = 2` Guarded + `lgt` (`gtRouteB`) Local Predicate -/

/-- Exact Mode 3 `L = 2` guarded + `lgt` (`gtRouteB`) local satisfaction at coordinate `j : Fin 3`:
    - `j = 0` (depth 0, half-tree): sibling half (`l_i / 2 = (l_t / 2) ^^^ 1`) or same half with `w_t 0 ≤ w_i 0`.
    - `j = 1` (depth 1, leaf-pair): sibling leaf (`l_i = l_t ^^^ 1`) or same leaf with `w_t 1 ≤ w_i 1`.
    - `j = 2` (depth 2, leaf guard + `lgt` `gtRouteB`):
      same leaf with `w_t 2 ≤ w_i 2`, **OR** `w_t 2 = 0 ∧ l_i = l_t ^^^ 1 ∧ w_i 1 = 12` (`capL 1`). -/
def priorMeetsLGT (l_t : Fin 4) (w_t : Fin 3 → Nat) (l_i : Fin 4) (w_i : Fin 3 → Nat) (j : Fin 3) : Prop :=
  if j.val = 0 then
    l_i.val / 2 = (l_t.val / 2) ^^^ 1 ∨ (l_i.val / 2 = l_t.val / 2 ∧ w_t 0 ≤ w_i 0)
  else if j.val = 1 then
    l_i.val = l_t.val ^^^ 1 ∨ (l_i.val = l_t.val ∧ w_t 1 ≤ w_i 1)
  else
    (l_i.val = l_t.val ∧ w_t 2 ≤ w_i 2) ∨ (w_t 2 = 0 ∧ l_i.val = l_t.val ^^^ 1 ∧ w_i 1 = capL 1)

instance (l_t : Fin 4) (w_t : Fin 3 → Nat) (l_i : Fin 4) (w_i : Fin 3 → Nat) (j : Fin 3) :
    Decidable (priorMeetsLGT l_t w_t l_i w_i j) := by
  unfold priorMeetsLGT; infer_instance

/-! ### Codeword Digit Accessors on `BgsChoice` -/

def bgsWord0 (b : BgsChoice) : Fin 4 → Nat := r0Digit b.rk0

def bgsWordM (b : BgsChoice) (k : Fin 10) : Fin 4 → Nat := rMDigit (b.rkM k)

def bgsWordL (b : BgsChoice) : Fin 3 → Nat := rLDigit b.rk11

def bgsWordGL (b : BgsChoice) (r : Fin 11) : Fin 4 → Nat :=
  if h : r.val = 0 then bgsWord0 b else bgsWordM b ⟨r.val - 1, by omega⟩

end ShrincsGolfCandidate.M167_2832.OccOwner
