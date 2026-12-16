-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairD0Prog
/-! Timing prototype of step M2 (same group, other owner) with its fit `V2 ≤ E a a' * e2 ^ c * e1 ^ H`. No soundness proof yet. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace PD0
open ShrincsGolfCandidate.M167_2832.SplitFast ShrincsGolfCandidate.M167_2832.SplitRun P512
/-- `acc`-free list of `U x * U u / 2 ^ 50 + 1` for `x ≤ u`, `x + u ≤ s`, in the order of the literals. -/
noncomputable def prs (U : List ℕ) : List (List ℕ) := U.rec (fun _ => []) (fun a t ih (_ : ℕ) => mp (fun b => Nat.mul a b) (a :: t) :: ih 0) 0
noncomputable def dt2 (S : List (List ℕ)) (Us : List ℕ) : ℕ := List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
  (fun r _ ih U => List.rec (motive := fun _ => ℕ) 0 (fun a t _ => Nat.add (Nat.mul (dt r U) a) (ih t)) U) S Us
/-- Slotwise `A ≤ B` for `n` slots. -/
noncomputable def sleq (n : ℕ) : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
  (fun _ ih A B => cond (Nat.ble (Nat.mod A (Nat.pow 2 192)) (Nat.mod B (Nat.pow 2 192)))
    (fn (Nat.div A (Nat.pow 2 192)) fun A => fn (Nat.div B (Nat.pow 2 192)) fun B => ih A B) false) n
noncomputable def ubar (sh : ℕ) (wh : List ℕ) (s : ℕ) (L : List (List ℕ)) : List ℕ := mp (fun l => Nat.succ (Nat.div (dt wh l) sh)) (tk (Nat.succ s) L)
/-- `SQ[s][x]` runs over `u ≥ x`; `TJ[s][x]`; `R[s]` packs `E a a' * e2 ^ c`; `pe[H] = e1 ^ H`. Slots of 192 bits over the pairs `a ≤ a' ≤ 8`. -/
noncomputable def m2R (q : ℕ) (bins : List (List ℕ)) (TJ : List (List ℕ)) (SQ : List (List (List ℕ))) (R pe : List ℕ) (np : List ℕ) (sT : ℕ) (Y V : List (List (List ℕ))) : Bool :=
  fn2 (wHs q 65536) fun wH => fn3 (mp (lay q bins Y) (List.range (Nat.succ q))) fun LY => fn3 (mp (lay q bins V) (List.range (Nat.succ q))) fun LV =>
  allL (fun s => fn (Nat.pow 2 (Nat.add 40 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
    allL (fun h => fn1 (ubar sh (nth [] wH h) s (ext q (Nat.sub (Nat.sub q s) h) (nth [] LY (Nat.sub (Nat.sub q s) h)))) fun U =>
      fn1 (ubar sh (nth [] wH h) s (ext q (Nat.sub (Nat.sub q s) h) (nth [] LV (Nat.sub (Nat.sub q s) h)))) fun VV =>
      fn (Nat.add (Nat.mul sT (dt (nth [] TJ s) VV)) (dt2 (nth [] SQ s) U)) fun A => fn (Nat.mul (nth 0 R s) (nth 0 pe h)) fun B => sleq (nth 0 np s) A B)
      (List.range (Nat.succ (Nat.sub q s)))) (List.range (Nat.succ q))
end PD0
