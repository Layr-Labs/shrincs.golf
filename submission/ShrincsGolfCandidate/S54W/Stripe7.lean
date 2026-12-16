-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Fold7
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe
open Flow Fold
-- j=0 occupies the low block. Each block contains n radix-384 scores.
def column (n l : Nat) (v : Rows) (i e : Nat) :=
  (List.range (l+1-i)).foldr (fun j t =>
    Nat.add (atH v i j e) (Nat.shiftLeft t (384*n))) 0
def roll (n l : Nat) (v : Rows) (i e h : Nat) :=
  Nat.rec (motive := fun _ => Nat) (column n l v i e)
    (fun _ z => down (mask (n*(l+1-i)))
       (Nat.add (Nat.mul 7 z) (Nat.shiftRight z (384*n))) 3) h
def sweep (n l : Nat) (v : Rows) (h o i : Nat) :=
  down (mask n) ((outs o).zipIdx.foldr (fun p t =>
    Nat.add (Nat.mul p.1 (force p.2 fun e =>
      Nat.land (roll n l v i e h) (mask n))) t) 0) (3*o)
def step (q l n : Nat) (law v : Rows) : Rows :=
  cells q l fun a b h =>
    force h fun h => force (q-a-b-h) fun o =>
    applyLaw (mask n) (law.getD (ix a b) []) (fun i => force i (sweep n l v h o))
end Pair54.Stripe
