-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Flow
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Header
open Flow
-- Y counts low-only visitors. X counts new group members. Total degree at most q.
def bit (q : Nat) := 800*(q+1)
def expand (w n v : Nat) :=
  (List.range (n+1)).foldr (fun j t => ((v >>> (w*j)) % 2^w) + (t <<< 800)) 0
-- Homogeneous evaluation of P(Z) at (A,B). At depth 2 the low-only
-- signatures choose among 14+Y+X and outsiders among 14+2Y.
-- Passing to depth 3 changes the two linear forms to 7+X and 7+Y.
def transport (q m n p : Nat) (last : Bool) :=
  let u := if last then 7 else 14
  let v := if last then 1 else 2
  let B := u + (v <<< 800)
  (List.range (n+1)).foldr (fun h z =>
    let c := (p >>> (800*h)) % 2^800
    let f := Nat.add (Nat.mul u z) (Nat.shiftLeft z (bit q))
    Nat.land m (Nat.add (Nat.mul c (B^(n-h))) (if last then f else Nat.add f (Nat.shiftLeft z 800)))) 0
-- Each G row holds the two marked groups, indexed by total size s.
def background (q y u v d : Nat) (gs : List Nat) :=
  y^d * (gs.foldr (fun t z =>
    force (t%32) fun s => if s+d > q then z else
      choose q s * choose (q-s) d * expand 320 s (t >>> 5) *
        (v + (u <<< 800))^(q-s-d) + z) 0)
def blend (q cap : Nat) (env gs : Rows) (tag : Nat) : Nat :=
  force (tag%16) fun g => force ((tag >>> 4)%16) fun d =>
    let p := env.foldr (fun r t =>
      let w := if r.getD 4 0 == 0 then gs else gs.drop 16
      r.getD 3 0 * background q (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) d
        (w.getD (tag >>> 8) []) + t) 0
    transport q (2^(bit q*cap)-1) (q-g) p false
def layer (q cap : Nat) (env gs : Rows) (tags : List Nat) (arms : Rows) :=
  let mixed := tags.map (blend q cap env gs)
  arms.map fun row => row.foldr (fun t z =>
    Nat.add (Nat.mul (mixed.getD (t%256) 0) (expand 192 10 (t >>> 8))) z) 0
def further (q : Nat) (v : List Nat) (tag : Nat) :=
  let n := tag%16
  let b := (tag >>> 4)%16
  let p := (v.getD (tag >>> 8) 0 >>> (bit q*b)) % 2^(bit q)
  transport q (2^(bit q*5)-1) (q-n) p true
def lastStep (q : Nat) (v tags : List Nat) (coeff : Rows) :=
  let ft := tags.map (further q v)
  coeff.map fun row => row.foldr (fun t z =>
    Nat.add (Nat.mul (ft.getD (t%256) 0) (t >>> 8)) z) 0
def finish (q l : Nat) (v : List Nat) : Rows :=
  v.zipIdx.map fun p => [(p.1 % 2^(bit q*(l-p.2)))]
def get (q : Nat) (v : Rows) (a b h : Nat) :=
  (((v.getD (a-1) []).getD 0 0) >>> (bit q*b+800*h)) % 2^800
end Pair54.Header
