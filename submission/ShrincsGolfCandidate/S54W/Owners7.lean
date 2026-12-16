-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Q28
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace P512K.Owner7
open P512G P512S PD0
def check (owners : List Nat) (q : ℕ) (S : St) (J b D D8 : P512K.T3) (U : List P512K.T3) : Bool := fN (eDq S) fun eD => fN S.eV fun eV => fLL (rb q b) fun X => al (fun a => al (fun a' => al (fun c => ev (get [] (get [] D a) (a' +. c)) fun p => ev (get [] (get [] D a') (a +. c)) fun r => ev (get [] (get [] D8 a) (a' +. c)) fun p' => ev (get [] (get [] D8 a') (a +. c)) fun r' =>
  ev (get [] (get [] (get [] U a) a') c) fun u => fN (get 0 (get [] (get [] J a) a') c) fun jr => al (fun H => Nat.ble (dt 144 (a +. a' +. c) jr (get 0 (get [] X (a +. a' +. c)) H) +. hm (get 0 p 0) (get 0 r 0) (get 0 p H) (get 0 r H) eD eV +. hm (get 0 p' 0) (get 0 r' 0) (get 0 p' H) (get 0 r' H) eD eV) (get 0 u H) &.
    Nat.ble (get 0 u (Nat.succ H) *. 1024) (1229 *. get 0 u H)) (List.range (Nat.succ (q -. a -. a' -. c)))) (List.range (Nat.succ (q -. a -. a')))) (List.range (Nat.succ (mn (q -. a) 8)))) owners

theorem append_true (f : Nat → Bool) (xs ys : List Nat) (hx : al f xs = true)
    (hy : al f ys = true) : al f (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    change cond (f a) (al f xs) false = true at hx
    change cond (f a) (al f (xs ++ ys)) false = true
    cases ha : f a with
    | false => rw [ha] at hx; exact absurd hx Bool.false_ne_true
    | true => rw [ha] at hx; exact ih hx

theorem rejoin (q : Nat) (S : St) (J b D D8 : P512K.T3) (U : List P512K.T3)
    (cover : List.range (Nat.succ (mn q 8)) = [0,1] ++ ([2,3,4] ++ [5,6,7,8]))
    (a : check [0,1] q S J b D D8 U = true)
    (c : check [2,3,4] q S J b D D8 U = true)
    (d : check [5,6,7,8] q S J b D D8 U = true) :
    stU q S J b D D8 U = true := by
  unfold check at a c d
  unfold stU
  rw [fN_eq, fN_eq, fLL_eq] at a c d ⊢
  rw [cover]
  exact append_true _ _ _ a (append_true _ _ _ c d)
end P512K.Owner7
