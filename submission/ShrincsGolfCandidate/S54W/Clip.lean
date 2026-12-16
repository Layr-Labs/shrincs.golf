-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Init
set_option Elab.async false
namespace Pair54.Clip
def up (x y : Nat) := (x+y-1)/y
def err : Nat := (16+14*28)+14*13^2*24*2^20
structure Tot where
  ok : Bool
  h : Nat
  l : Nat
  v : Nat
def step (a b : Nat) (r : Nat) (z : Tot) : Tot :=
  let p := r % 2^200 + err
  let m := (r >>> 200) % 2^200
  let v := (r >>> 400) % 2^200
  let root := r >>> 600
  let u := v + err
  let s := m + err
  let ok := m*m ≤ p*u && root*root ≥ p*(b*b*u+a*a*p-2*a*b*m)
  ⟨ok && z.ok,
   min (min (up (b*u) (4*a)) s) (up (b*s+root-a*p) (2*b)) + z.h,
   min (min u (up (p*a*a) (b*b))) (up (s*a) b) + z.l, v+z.v⟩
def clip (a b second232 mean200 H L : Nat) (rows : List Nat) : Bool :=
  let z := rows.foldr (step a b) ⟨true,0,0,0⟩
  let g := second232 - z.v * 2^36
  z.ok && a > 0 && b > 0 && z.v * 2^36 ≤ second232 &&
  min (up (z.h * 2^36 * (4*a) + g*b) (4*a*2^92)) (up mean200 (2^60)) == H &&
  up (z.l * 2^36 + g) (2^67) == L
def loss (a b : Nat) (pairs : List Nat) :=
  pairs.foldr (fun r t => ((r % 2^264)*(b*b) - (r >>> 264)*(a*a)) + t) 0 * 2^64 / (b*b)
def pair (a b raw f x y bound : Nat) (u v w : List Nat) : Bool :=
  b > 0 && loss a b u == f && loss a b v == x && loss a b w == y && bound+f+x+y == raw
end Pair54.Clip
