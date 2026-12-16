-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Lane8
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
namespace Pair54.Row
open ShrincsGolfCandidate.CodeW Finset

def expand (c : List Nat) (e : Nat) (w : List Nat) :=
  ((cwList c e).zip w).flatMap fun p => List.replicate p.2 p.1
def first := expand [4,6,8,8] 8 [24,10,6,3,3,3,5,10,20,10,5,3,2,3,4,5,9,7,5,4,4,3,5,6,5,4,4,4,4,4,5,4,4,4,5,5,5,4,5,6,5,7,9,5,4,3,3,4,6,8,6,3,2,2,2,1,4,4,2,1,1,1,3,3,1,1,1,3,2,1,1,2,2,2,3,5,4,4,4,5,4,4,5,4,4,3,2,1,2,2,3,1,1,1,2,2,1,0,2,2,1,2,3,3,4,1,3,4,4,3,3,2,2,1,2,3,2,1,1,2,3,2,2,3,3,4,0,3,3,3,1,2,3,3,3,3,3,3,3,4,4]
theorem first_size : first.length = 512 := by decide +kernel
def raw := expand [6,6,7,5] 9 [3,3,4,5,2,2,3,3,5,2,2,2,3,4,5,3,2,2,2,3,5,4,3,2,3,3,4,4,3,3,3,4,4,4,4,5,3,3,3,4,5,3,3,3,3,3,5,4,3,2,2,3,4,4,3,2,2,3,3,4,3,2,2,3,4,3,3,3,4,4,4,3,3,3,3,4,5,4,3,2,2,3,4,4,3,2,2,2,3,3,2,2,2,3,3,2,2,3,3,3,3,3,3,3,3,3,3,3,4,4,3,2,2,2,3,3,2,2,2,3,3,2,2,2,3,2,2,3,2,3,4,3,3,3,3,3,3,3,3,2,2,3,2,2,2,2,2,2,2,2,3,3,3,3,3,2,3,3,3,2,3,3,2,2,2,2,3,3,3,2,3,3,2,3,2,2]
theorem raw_size : raw.length = 512 := by decide +kernel
def synth := expand [5,6,7,5] 9 [3,3,4,5,2,2,3,4,5,3,2,2,3,4,6,3,3,2,3,3,5,4,3,3,3,3,4,4,3,3,4,4,5,4,4,5,3,3,4,4,6,3,3,3,3,4,5,4,3,2,2,3,4,4,3,2,2,3,3,4,3,2,3,3,4,3,3,3,4,4,4,4,3,3,3,4,5,4,3,3,3,3,3,4,3,2,2,2,3,3,2,2,2,3,3,2,2,2,3,3,3,3,3,4,3,3,3,3,4,4,3,3,3,2,3,3,3,2,2,2,3,2,2,2,3,2,2,3,2,3,4,3,3,3,3,3,3,3,3,3,3,3,3,2,2,3,3,2,3,2,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,2]
theorem synth_size : synth.length = 512 := by decide +kernel
def wide := expand [7,7,6,3] 9 [4,3,4,2,3,4,2,2,3,5,2,2,3,5,3,3,4,5,4,4,4,5,5,5,5,4,5,3,3,5,3,3,4,5,3,3,3,4,4,3,3,4,4,4,3,4,4,4,4,5,5,4,4,5,4,3,4,5,4,3,3,4,4,3,3,4,5,3,3,3,4,3,3,4,3,4,3,4,4,5,4,3,3,4,4,3,3,3,4,3,3,3,4,3,3,3,3,3,3,3,4,4,4,3,3,3,4,3,3,3,4,3,3,3,3,3,4,3,3,4,4,3,3,3,4,3,3,3,2,3,4,3,3,3,4,3,3,3,3,3,4,3,3,3,3,3]
theorem wide_size : wide.length = 512 := by decide +kernel
def last := expand [9,12,17] 17 [4,3,3,3,2,2,2,2,2,2,2,2,1,4,3,3,3,3,2,2,2,2,2,2,2,2,3,3,3,3,3,2,2,2,2,2,2,2,2,3,3,3,3,3,2,2,2,2,2,2,2,2,3,3,3,2,2,2,2,2,2,2,2,3,2,2,2,2,2,2,2,2,2,2,2,2,3,1,2,2,2,2,2,2,2,2,2,2,2,3,1,1,2,2,2,2,2,2,2,2,2,1,1,1,2,2,2,2,2,2,2,0,1,1,1,2,2,2,2,2]
theorem last_size : last.length = 255 := by decide +kernel


def book (U : Nat) (syn : Bool) (r : Nat) :=
  if r = 0 then first else if r = 1 then
    (if U = 16 then (if syn then synth else raw) else wide)
  else if r < 14 then words r else last

theorem book_size (U : Nat) (s : Bool) (r : Fin 15) :
    (book U s r.val).length = if r.val < 2 then 512 else 255 := by
  unfold book
  have hw : (words r.val).length = if r.val < 2 then 512 else 255 := words_length r r.isLt
  split_ifs <;> simp only [first_size, raw_size, synth_size, wide_size, last_size, hw] <;> first | omega | split <;> omega

-- A slot consists of a terminal leaf (a singleton before 14) and a rank.
abbrev Slot (r : Fin 15) :=
  Fin (if r.val < 14 then 1 else 4) × Fin (if r.val < 2 then 512 else 255)
abbrev Tape := (r : Fin 15) → Slot r
abbrev Visitors (U q : Nat) := Fin q → Pth U
abbrev Ranks (q : Nat) := (r : Fin 15) → Fin q → Slot r
abbrev Draw (U q : Nat) := Visitors U q × Ranks q

theorem tape_size : Fintype.card Tape = 4 * 512^2 * 255^13 := by
  simp only [Tape, Slot, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
    Fin.prod_univ_succ, Finset.univ_eq_empty, prod_empty]
  decide +kernel

variable {U q : Nat}
def lf (p : Pth U) (r : Nat) :=
  if h : r < 14 then (p.2 ⟨r,h⟩).val else 0
def own (p : Pth U) : Nat → Nat
  | 0 => p.1.val
  | r+1 => child r (own p r) (lf p r)
def lane (p : Pth U) := decide (p.1.val / 2 % 8 < 3)
theorem lane_eq (p : Pth U) (x : Nat) :
    ShrincsGolfCandidate.S2769.smExtra 1 (own p 1) x = lane p :=
  Lane.extra _ _ _ (p.2 0).isLt

def digit (U : Nat) (s : Bool) (r : Fin 15) (a : Slot r) (d : Nat) :=
  ((book U s r.val).getD a.2.val []).getD d 0
def leaf (p : Pth U) (r : Fin 15) (a : Slot r) :=
  if r.val < 14 then lf p r.val else a.1.val

-- Only a visitor of the target owner can use its word. Such a visitor
-- uses the target's book, including the round-1 lane.
def help (s : Bool) (p h : Pth U) (r : Fin 15) (a b : Slot r) (d : Nat) :=
  let L := roundL r.val
  let x := leaf p r a
  let y := leaf h r b
  (agr L d x y ∧ (¬agr L (d+1) x y ∨ digit U s r a d ≤ digit U s r b d)) ∨
    (r.val = 14 ∧ d = 2 ∧ digit U s r a 2 = 0 ∧ agr 2 1 x y ∧ digit U s r b 1 = 12)

def hit (v : Visitors U q) (p : Pth U) (r x : Nat) :=
  ∃ i, own (v i) (r+1) = child r (own p r) x

def direct (s : Bool) (v : Visitors U q) (p : Pth U) (r : Fin 15)
    (b : Fin q → Slot r) (a : Slot r) : Prop :=
  (r.val < 14 → (∃ i, own (v i) r.val = own p r.val) ∨ hit v p r.val (lf p r.val)) ∧
  ∀ d < (if r.val < 14 then roundL r.val else 3),
    (∃ i, own (v i) r.val = own p r.val ∧ help s p (v i) r a (b i) d) ∨
    (r.val < 14 ∧ ∀ x < 2^roundL r.val,
      agr (roundL r.val) d (lf p r.val) x → ¬agr (roundL r.val) (d+1) (lf p r.val) x →
      hit v p r.val x)

noncomputable section
attribute [local instance 10] Classical.propDecidable
def frac (s : Bool) (v : Visitors U q) (p : Pth U) (r : Fin 15) (b : Fin q → Slot r) :=
  umean (Slot r) fun a => if direct s v p r b a then (1 : ℚ) else 0
def cov (s : Bool) (H : Draw U q) (p : Pth U) :=
  umean Tape fun a => if ∀ r, direct s H.1 p r (H.2 r) (a r) then (1 : ℚ) else 0
def X (H : Draw U q) (p : Pth U) := cov (lane p) H p

theorem nn (H : Draw U q) (p : Pth U) : 0 ≤ X H p :=
  umean_nonneg fun _ => by split <;> norm_num

theorem pi_mean {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
    [∀ i, Fintype (A i)] (f : ∀ i, A i → ℚ) :
    umean (∀ i, A i) (fun x => ∏ i, f i (x i)) = ∏ i, umean (A i) (f i) := by
  unfold umean
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_pi]
  push_cast
  rfl

theorem factor (s : Bool) (H : Draw U q) (p : Pth U) :
    cov s H p = ∏ r, frac s H.1 p r (H.2 r) := by
  unfold frac
  rw [← pi_mean (A := Slot) (fun r a => if direct s H.1 p r (H.2 r) a then (1 : ℚ) else 0)]
  apply umean_congr
  intro a
  rw [prod_ite_zero, prod_const_one]
  simp
end
end Pair54.Row
