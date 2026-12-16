-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairD0Sound
import ShrincsGolfCandidate.S2795.PairProgB
/-!
# Kernel program for one middle round of step M (`MProg.lean`)

Tables `V[c][b][h]` with owner load `c ≤ 8` as in `PD.lean`. Local literals: `TS[s][x][z - x]` (two different leaves, both orders of the hits added)
and `K2[s][x]` (same leaf), slots of 256 bits, highest owner load first, scale `2 ^ 40`. Contraction of the merge terms: slots of 448 bits over the hits
`z` of the second target.
-/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PD0
open ShrincsGolfCandidate.M167_2832.SplitFast ShrincsGolfCandidate.M167_2832.SplitRun P512

/-- Division rounded up. -/
noncomputable def cdiv (a b : ℕ) : ℕ := Nat.div (Nat.add a (Nat.sub b 1)) b
/-- All entries are below `L`. -/
noncomputable def below (L : ℕ) (l : List ℕ) : Bool := allL (fun a => Nat.ble (Nat.succ a) L) l

/-! ### Merge terms -/
/-- `KS[s][c][x]`: one-target law times `e0 ^ (s - x)`, scale `2 ^ 50`. -/
noncomputable def ktS (q : ℕ) (P1 : List (List ℕ)) (f : FamL) : List (List (List ℕ)) :=
  (fun p => mp (fun s => mp (fun c => mp (fun x =>
      cdiv (Nat.mul (Nat.mod (Nat.div (nth 0 (nth [] P1 s) x) (Nat.pow (Nat.pow 2 384) (Nat.sub (cond (Nat.ble s 7) s 8) c))) (Nat.pow 2 128)) (nth 0 p (Nat.sub s x)))
        (Nat.pow 2 38)) (List.range (Nat.succ s)))
    (List.range (cond (Nat.ble s 7) (Nat.succ s) 9))) (List.range (Nat.succ q))) (pws f.e0 (Nat.succ q) (Nat.pow 2 24))
/-- Row of real owner load `z`, group load `z + k`. -/
noncomputable def rowK (KS : List (List (List ℕ))) (z k : ℕ) : List ℕ := nth [] (nth [] KS (Nat.add z k)) (cond (Nat.ble z 7) z 8)
/-- `acc + p * r`, entry by entry (`r` is at most as long as `acc`). -/
noncomputable def axp (p : ℕ) (r : List ℕ) : List ℕ → (List ℕ → ℕ) → ℕ := List.rec (motive := fun _ => List ℕ → (List ℕ → ℕ) → ℕ) (fun acc k => k acc)
  (fun a _ ih acc k => fn (Nat.add (nth 0 acc 0) (Nat.mul a p)) fun b => ih (tl acc) fun t => k (b :: t)) r
/-- Weight of owner load `z`. -/
noncomputable def sltW (z : ℕ) : ℕ := Nat.add (Nat.pow (Nat.pow 2 448) (Nat.succ z)) 1
/-- `PK[b]`: slot `z + 1` holds owner load `z < n`. Slot 0 holds the sum of all: without it the lowest 64 bits, which are the kernel's hash, are often 0. -/
noncomputable def pkK (sw : ℕ → ℕ) (KS : List (List (List ℕ))) (m b n : ℕ) : (List ℕ → ℕ) → ℕ := Nat.rec (motive := fun _ => (List ℕ → ℕ) → ℕ)
  (fun k => k (mp (fun _ => 0) (List.range m)))
  (fun z ih k => ih fun acc => fn (sw z) fun p => axp p (rowK KS z b) acc k) n
/-- `w[n][k] ≥ 2 ^ 30 * C(n,k) * (6 u) ^ (n - k)`. -/
noncomputable def wTs (q : ℕ) (f : FamL) : List (List ℕ) := (fun P => mp (fun h => mp (fun j => Nat.mul (Nat.choose h j) (nth 0 P (Nat.sub h j)))
  (List.range (Nat.succ h))) (List.range (Nat.succ q))) (pws (Nat.succ (Nat.div (Nat.mul 6 (Nat.add (Nat.mul 7 f.e0) f.e1)) 8)) (Nat.succ q) (Nat.pow 2 30))
noncomputable def chT (q : ℕ) : List (List ℕ) := mp (fun h => mp (fun j => Nat.choose h j) (List.range (Nat.succ h))) (List.range (Nat.succ q))
/-- `E` made symmetric. -/
noncomputable def syE (q : ℕ) (E : List (List ℕ)) : List (List ℕ) := mp (fun x => mp (fun y => mx2 (nth 0 (nth [] E x) y) (nth 0 (nth [] E y) x))
  (List.range (Nat.succ (Nat.sub q x)))) (List.range (Nat.succ q))
/-- **Contraction**: `ET[h][x][z - x]` for `x ≤ z`, `x + z + h ≤ q`. -/
noncomputable def ctr (q d : ℕ) (ch P1 : List (List ℕ)) (f : FamL) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  fn3 (ktS q P1 f) fun KS => cond (allL (allL (below (Nat.pow 2 60))) KS) (
  fn2 (wTs q f) fun w => cond (allL (below (Nat.pow 2 120)) w) (
  fn2 (syE q f.E) fun E => cond (allL (below (Nat.pow 2 112)) E) (
  mapF (fun b k => pkK sltW KS (Nat.succ q) b (Nat.succ q) k) (List.range (Nat.succ q)) fun PK =>
  fn2 (mp (fun a => mp (fun l => dt (nth [] E a) l) (tk (Nat.succ (Nat.sub q a)) PK)) (List.range (Nat.succ q))) fun LT =>
  fn2 (mp (fun n => mp (fun l => dt (nth [] w n) l) (tk (Nat.succ (Nat.sub q n)) LT)) (List.range (Nat.succ q))) fun M =>
  mapF (fun h k => fn (Nat.pow 2 (Nat.add (Nat.add 130 d) (Nat.mul 3 h))) fun sh => mapF (fun x k =>
      fn (dt (nth [] ch h) (mp (fun j => dt (rowK KS x j) (nth [] M (Nat.sub h j))) (List.range (Nat.succ h)))) fun N =>
      fn1 (mp (fun i => Nat.succ (Nat.div (Nat.mod (Nat.div N (Nat.pow (Nat.pow 2 448) (Nat.succ (Nat.add x i)))) (Nat.pow 2 448)) sh))
        (List.range (Nat.succ (Nat.sub (Nat.sub (Nat.sub q h) x) x)))) k)
    (List.range (Nat.succ (Nat.div (Nat.sub q h) 2))) k) (List.range (Nat.succ q)) fun ET =>
  cond (allL (allL (below (Nat.pow 2 66))) ET) (k ET) 0) 0) 0) 0

/-! ### Different leaves -/
/-- Sum over both hit numbers. -/
noncomputable def ddt (A : List (List ℕ)) : List (List ℕ) → ℕ := List.rec (motive := fun _ => List (List ℕ) → ℕ) (fun _ => 0)
  (fun a _ ih B => List.rec (motive := fun _ => ℕ) 0 (fun b t _ => Nat.add (dt a b) (ih t)) B) A
noncomputable def kU (f : FamL) : ℕ := Nat.succ (Nat.div (Nat.add (Nat.mul 7 f.e0) f.e1) 8)
noncomputable def kO (f : FamL) : ℕ := Nat.succ (Nat.div (Nat.add (Nat.mul 6 (Nat.add (Nat.mul 7 f.e0) f.e1)) (Nat.mul 2 (Nat.add (Nat.mul 7 f.e0) f.be))) 64)
/-- `TS[s][x][j]` times `u ^ (s - 2 x - j)`, scale `2 ^ 64`. -/
noncomputable def tsU (q : ℕ) (TS : List (List (List ℕ))) (pu : List ℕ) : List (List (List ℕ)) :=
  mp (fun s => mp (fun x => mp (fun j => Nat.mul (nth 0 (nth [] (nth [] TS s) x) j) (nth 0 pu (Nat.sub (Nat.sub (Nat.sub s x) x) j)))
    (List.range (Nat.sub (Nat.sub (Nat.succ s) x) x))) (List.range (Nat.succ (Nat.div s 2)))) (List.range (Nat.succ q))
/-- Scales of one round: `A`, `B` for the two product tables, `d1`, `d2`, `c1`, `c2` for the two families. -/
structure MSc where
  A : ℕ
  B : ℕ
  d1 : ℕ
  d2 : ℕ
  c1 : ℕ
  c2 : ℕ
noncomputable def scC (z : MSc) : Bool := cond (Nat.ble z.A 50) (cond (Nat.ble z.B 50) (cond (Nat.ble z.c1 40) (Nat.ble z.c2 40) false) false) false
/-- `DD[s][h]`: value after different leaves, one slot per owner load. `W`, `X` must increase in both directions. -/
noncomputable def mDD (q : ℕ) (z : MSc) (bins P1 : List (List ℕ)) (TS : List (List (List ℕ))) (f1 f2 : FamL) (W X : List (List (List ℕ)))
    (k : List (List ℕ) → ℕ) : ℕ :=
  cond (scC z) (
  fn2 (chT q) fun ch => ctr q z.d1 ch P1 f1 fun ET1 => ctr q z.d2 ch P1 f2 fun ET2 =>
  fn1 (pws (kU f1) (Nat.succ q) (Nat.pow 2 24)) fun u1 => fn1 (pws (kU f2) (Nat.succ q) (Nat.pow 2 24)) fun u2 =>
  fn1 (pws (kO f1) (Nat.succ q) (Nat.pow 2 24)) fun o1 => fn1 (pws (kO f2) (Nat.succ q) (Nat.pow 2 24)) fun o2 =>
  cond (allL (below (Nat.pow 2 46)) [u1, u2, o1, o2]) (
  fn3 (tsU q TS u1) fun T1 => fn3 (tsU q TS u2) fun T2 =>
  fn2 (wHs q 65536) fun wH => fn3 (mp (lay q bins W) (List.range (Nat.succ q))) fun LW => fn3 (mp (lay q bins X) (List.range (Nat.succ q))) fun LX =>
  mapF (fun s k => fn (Nat.pow 2 (Nat.add 40 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
    mapF (fun h k => fn1 (ubar sh (nth [] wH h) s (ext q (Nat.sub (Nat.sub q s) h) (nth [] LW (Nat.sub (Nat.sub q s) h)))) fun U =>
      fn1 (ubar sh (nth [] wH h) s (ext q (Nat.sub (Nat.sub q s) h) (nth [] LX (Nat.sub (Nat.sub q s) h)))) fun V =>
      fn (Nat.add (Nat.add (Nat.mul (dt2 (nth [] TS s) U) (Nat.pow 2 z.A)) (Nat.mul (dt2 (nth [] TS s) V) (Nat.pow 2 z.B)))
        (Nat.add (Nat.mul (ddt (nth [] T1 s) (nth [] ET1 h)) (Nat.mul (nth 0 o1 (Nat.sub (Nat.sub q s) h)) (Nat.pow 2 z.c1)))
          (Nat.mul (ddt (nth [] T2 s) (nth [] ET2 h)) (Nat.mul (nth 0 o2 (Nat.sub (Nat.sub q s) h)) (Nat.pow 2 z.c2))))) k)
    (List.range (Nat.succ (Nat.sub q s))) k) (List.range (Nat.succ q)) k) 0) 0

/-! ### Same leaf, next table -/
/-- `n` owner loads, in front of `acc`. -/
noncomputable def urow (T n : ℕ) : ℕ → List ℕ → (List ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (List ℕ → ℕ) → ℕ) (fun _ acc k => k acc)
    (fun _ ih N acc k => fn (Nat.succ (Nat.div (Nat.mod N (Nat.pow 2 256)) T)) fun r => fn (Nat.div N (Nat.pow 2 256)) fun N => ih N (r :: acc) k) n
/-- **Next table** from `V` (after the same leaf) and `DD` (after different leaves). -/
noncomputable def mVV (q c t : ℕ) (bins K2 DD : List (List ℕ)) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  cond (Nat.ble c 130) (fn (Nat.pow 2 t) fun T => fn2 (wHs q 65536) fun wH => fn3 (mp (lay q bins V) (List.range (Nat.succ q))) fun LV =>
  mapF (fun s k => fn (Nat.pow 2 (Nat.add 40 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
    mapF (fun h k => fn1 (ubar sh (nth [] wH h) s (ext q (Nat.sub (Nat.sub q s) h) (nth [] LV (Nat.sub (Nat.sub q s) h)))) fun U =>
      fn (Nat.add (nth 0 (nth [] DD s) h) (Nat.mul (dt (nth [] K2 s) U) (Nat.pow 2 c))) fun N => urow T (cond (Nat.ble s 7) (Nat.succ s) 9) N [] k)
    (List.range (Nat.succ (Nat.sub q s))) k) (List.range (Nat.succ q)) fun R =>
  fn3 (mp (fun c => mp (mp fun r => nth 0 r c) (dp c R)) (List.range 9)) k) 0
end PD0
