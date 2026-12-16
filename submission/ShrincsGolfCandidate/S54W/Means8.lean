-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Owners7
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace P512K.Mean8
open P512G

theorem append {α : Type} (f : α → α → Bool) (x y u v : List α)
    (hx : eqL f x y = true) (hu : eqL f u v = true) :
    eqL f (x ++ u) (y ++ v) = true := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact hu
    | cons => exact absurd hx Bool.false_ne_true
  | cons a xs ih =>
    cases y with
    | nil => exact absurd hx Bool.false_ne_true
    | cons b ys =>
      change cond (f a b) (eqL f xs ys) false = true at hx
      change cond (f a b) (eqL f (xs ++ u) (ys ++ v)) false = true
      cases h : f a b with
      | false => rw [h] at hx; exact absurd hx Bool.false_ne_true
      | true => rw [h] at hx; exact ih ys hx

theorem join (n : Nat) (x y : P512K.T3)
    (hx : eq3 (x.take n) (y.take n) = true)
    (hy : eq3 (x.drop n) (y.drop n) = true) : eq3 x y = true := by
  have h := append (eqL (eqL Nat.beq)) _ _ _ _ hx hy
  rw [List.take_append_drop, List.take_append_drop] at h
  exact h

def segment (i : Nat) (x : P512K.T3) : P512K.T3 :=
  match i with
  | 0 => x.take 3
  | 1 => (x.drop 3).take 4
  | 2 => ((x.drop 3).drop 4).take 5
  | 3 => (((x.drop 3).drop 4).drop 5).take 6
  | _ => (((x.drop 3).drop 4).drop 5).drop 6

def piece (i w A G M q : Nat) (T b : P512K.T3) :=
  eq3 (segment i (bT w A G M q T)) (segment i b)

theorem rejoin (w A G M q : Nat) (T b : P512K.T3)
    (h0 : piece 0 w A G M q T b = true) (h1 : piece 1 w A G M q T b = true)
    (h2 : piece 2 w A G M q T b = true) (h3 : piece 3 w A G M q T b = true)
    (h4 : piece 4 w A G M q T b = true) (hb : bd3 (2 ^ 74) b = true) :
    stB w A G M q T b = true := by
  have h := join 3 (bT w A G M q T) b h0
    (join 4 _ _ h1 (join 5 _ _ h2 (join 6 _ _ h3 h4)))
  unfold stB
  rw [h]
  exact hb
end P512K.Mean8
