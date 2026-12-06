import ShrincsGolfCandidate.Caps2833.WireRecoverNode

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 24000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit Simplex.decode4

theorem pack_congr (rad a b : Nat→Nat) (n : Nat) (eq : ∀ i<n,a i=b i) :
    pack rad a n=pack rad b n := by
  induction n generalizing rad a b with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,eq 0 (by omega),ih (fun i=>rad (i+1)) (fun i=>a (i+1)) (fun i=>b (i+1)) (fun i hi=>eq _ (by omega))]

theorem pack_recover (rad a : Nat→Nat) (n v : Nat) (hv : v<volume rad n)
    (h : ∀ i<n,a i=digit rad v i) : pack rad a n=v :=
  (pack_congr rad a (digit rad v) n h).trans (pack_digits _ _ _ hv)

theorem block_recover (r : Bool) (p : Nat→Nat) (hp : smalls p) (g : Nat) (hg : g<4)
    (ok : p (5+g)<radix^36) :
    block (assemble r p) g=p (5+g) := by
  apply pack_recover
  · simpa only [volume_const] using ok
  · intro j hj
    rw [high_out _ _ hp _ (by omega),getHigh,if_pos (by omega : 36*g+j<144)]
    rw [show (36*g+j)/36=g by omega,show (36*g+j)%36=j by omega]


end F5Caps2833.Wire
