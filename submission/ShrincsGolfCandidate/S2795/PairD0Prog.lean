-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairProg
/-!
# Kernel program for one middle round of step D0 (`PD.lean`)

Tables are `V[c][b][h]` with owner load `c ≤ 8` (8 stands for "8 or more": the round counts as covered), as in the path program.
Slots are 128 bits wide, three per owner load, highest owner load first: the two leaves part at level 0, 1, 2. (The kernel's hash of a literal
is its lowest 64 bits. With owner load 0 first, these are all 0 and every cache lookup walks through all literals.) Rationals are over `2 ^ 16`.
-/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PD0
open ShrincsGolfCandidate.M167_2832.SplitFast ShrincsGolfCandidate.M167_2832.SplitRun P512

/-- Continue with the literal value of `n`: the kernel computes the literal `n + 1` and then matches it with `Nat.succ` of a literal. `force` from
`SplitFast` leaves the unevaluated term in place, and loops built on it cost quadratic time. -/
noncomputable def fn {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (Nat.add n 1)
theorem fn_eq {β : Type} (n : ℕ) (k : ℕ → β) : fn n k = k n := rfl
noncomputable def fn1 {β : Type} : List ℕ → (List ℕ → β) → β := forceL fn
noncomputable def fn2 {β : Type} : List (List ℕ) → (List (List ℕ) → β) → β := forceL fn1
noncomputable def fn3 {β : Type} : List (List (List ℕ)) → (List (List (List ℕ)) → β) → β := forceL fn2

/-- `2 ^ g * (K / 2 ^ 16) ^ i` for `i < n`, rounded up, starting at `p`. -/
noncomputable def pws (K n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih p => fn p fun p => p :: ih (Nat.succ (Nat.div (Nat.mul p K) 65536))) n
/-- All entries are below `2 ^ 57`. -/
noncomputable def small (l : List ℕ) : Bool := List.rec true (fun a _ ih => cond (Nat.ble (Nat.succ a) (Nat.pow 2 57)) ih false) l
noncomputable def newt (v x : ℕ) : ℕ := Nat.succ (Nat.div (Nat.add x (Nat.div v x)) 2)
/-- Three Newton steps from `x`: at least the square root of `v`. -/
noncomputable def rt3 (v x : ℕ) (k : ℕ → ℕ) : ℕ := fn (newt v x) fun x => fn (newt v x) fun x => fn (newt v x) k
/-- Root of `4 x ^ 2 + 2 y ^ 2 + z ^ 2` for the three slots of `c`, each divided by `T` and rounded up. -/
noncomputable def root (T c : ℕ) (k : ℕ → ℕ) : ℕ :=
  fn (Nat.pow 2 128) fun B =>
  fn (Nat.succ (Nat.div (Nat.mod c B) T)) fun x => fn (Nat.div c B) fun c =>
  fn (Nat.succ (Nat.div (Nat.mod c B) T)) fun y => fn (Nat.succ (Nat.div (Nat.div c B) T)) fun z =>
  fn (Nat.add (Nat.mul 4 (Nat.mul x x)) (Nat.add (Nat.mul 2 (Nat.mul y y)) (Nat.mul z z))) fun v =>
  rt3 v (Nat.succ (Nat.div (Nat.mul 387 (Nat.add (Nat.mul 4 x) (Nat.add (Nat.mul 2 y) z))) 1024)) k
/-- `n` owner loads, in front of `acc`. -/
noncomputable def roots (T n : ℕ) : ℕ → List ℕ → (List ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (List ℕ → ℕ) → ℕ) (fun _ acc k => k acc)
    (fun _ ih N acc k => fn (Nat.pow 2 384) fun B3 => fn (Nat.mod N B3) fun c => root T c fun r => fn (Nat.div N B3) fun N => ih N (r :: acc) k) n
/-- Row over the owner load at group load `s`, last-leaf load `h`. -/
noncomputable def cellD (T sh : ℕ) (wh Ks : List ℕ) (s : ℕ) (L : List (List ℕ)) (k : List ℕ → ℕ) : ℕ :=
  fn1 (mp (fun l => Nat.succ (Nat.div (dt wh l) sh)) (tk (Nat.succ s) L)) fun U =>
    cond (small U) (fn (dt Ks U) fun N => roots T (cond (Nat.ble s 7) (Nat.succ s) 9) N [] k) 0
/-- `wH[h][j] = C(h,j) * P[h-j]`. -/
noncomputable def wHs (q K : ℕ) : List (List ℕ) := (fun P => mp (fun h => mp (fun j => Nat.mul (Nat.choose h j) (nth 0 P (Nat.sub h j)))
  (List.range (Nat.succ h))) (List.range (Nat.succ q))) (pws (Nat.add 393216 K) (Nat.succ q) (Nat.pow 2 40))
/-- Local table with weight `κ` per hit at the other leaf; row sums below `2 ^ 70` in every slot. -/
noncomputable def cntr (q K : ℕ) (KT : List (List (List ℕ))) : List (List ℕ) :=
  (fun Q => mp (fun R => mp (fun r => dt r Q) R) (tk (Nat.succ q) KT)) (pws K (Nat.succ q) (Nat.pow 2 24))
/-- The `n` lowest slots are below `2 ^ 70`. -/
noncomputable def lowS (n : ℕ) : ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
  (fun _ ih N => cond (Nat.ble (Nat.succ (Nat.mod N (Nat.pow 2 128))) (Nat.pow 2 70)) (fn (Nat.div N (Nat.pow 2 128)) ih) false) n
noncomputable def allL {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec true (fun a _ ih => cond (p a) ih false) l
noncomputable def sumL (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.add a ih) l
noncomputable def lowR (q K : ℕ) (PM : List (List ℕ)) : Bool :=
  cond (small (pws K (Nat.succ q) (Nat.pow 2 24))) (allL (fun r => fn (sumL r) (lowS 27)) PM) false
/-- New table (not yet monotone and closed). `T = 2 ^ t`. -/
noncomputable def nextD (q K t : ℕ) (bins : List (List ℕ)) (KT V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  fn (Nat.pow 2 t) fun T => fn2 (wHs q K) fun wH => fn2 (cntr q K KT) fun PM => cond (lowR q K PM) (
  fn3 (mp (lay q bins V) (List.range (Nat.succ q))) fun L =>
  mapF (fun s k1 => fn (Nat.pow 2 (Nat.add 47 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
      mapF (fun h k2 => cellD T sh (nth [] wH h) (nth [] PM s) s
        (ext q (Nat.sub (Nat.sub q s) h) (nth [] L (Nat.sub (Nat.sub q s) h))) fun r => k2 r)
      (List.range (Nat.succ (Nat.sub q s))) k1) (List.range (Nat.succ q)) fun W =>
  fn3 (mp (fun c => mp (mp fun r => nth 0 r c) (dp c W)) (List.range 9)) k) 0

/-! ### Monotone, closed rows -/
noncomputable def mx2 (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
/-- Least row above `l` (and above `m`) that increases and grows by at most `K / 2 ^ 16` per step. -/
noncomputable def clo (K : ℕ) (l : List ℕ) : ℕ → (List ℕ → ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ → (List ℕ → ℕ) → ℕ) (fun _ k => k [])
    (fun a _ ih m k => fn (mx2 m a) fun m => ih m fun r =>
      fn (List.rec (motive := fun _ => ℕ) m (fun c _ _ => mx2 m (Nat.div (Nat.add (Nat.mul c 65536) (Nat.sub K 1)) K)) r) fun a => k (a :: r)) l
noncomputable def clo3 (K : ℕ) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  cond (Nat.ble 65536 K) (mapF (fun R k => mapF (fun r k => clo K r 0 k) R k) V k) 0

/-! ### Merge terms -/
/-- One family: `E[x][y]` for `x + y ≤ q` and `be`, `e1`, `e0` over `2 ^ 16`; hints `g` (`g x * g y ≥ E x y`) and `w n ≥ 2 ^ 30 * u ^ (q / 2 - n)`;
`t`: shift to the scale of the table. `E` has scale `2 ^ (2 * ge)`. -/
structure FamL where
  E : List (List ℕ)
  be : ℕ
  e1 : ℕ
  e0 : ℕ
  g : List ℕ
  w : List ℕ
  t : ℕ
/-- `E x y ≤ g x * g y`. -/
noncomputable def gchk (q : ℕ) (f : FamL) : Bool := allL (fun x => allL (fun y => Nat.ble (nth 0 (nth [] f.E x) y) (Nat.mul (nth 0 f.g x) (nth 0 f.g y)))
  (List.range (Nat.succ (Nat.sub q x)))) (List.range (Nat.succ q))
/-- `u ^ q ≤ (w n * u ^ n) ^ 2` with `u = U / 2 ^ 19`. -/
noncomputable def wchk (q : ℕ) (f : FamL) : Bool := (fun U => allL (fun n => Nat.ble
    (Nat.mul (Nat.mul (Nat.pow 2 60) (Nat.pow U q)) (Nat.pow 2 (Nat.mul 38 n)))
    (Nat.mul (Nat.mul (Nat.mul (nth 0 f.w n) (nth 0 f.w n)) (Nat.pow U (Nat.mul 2 n))) (Nat.pow 2 (Nat.mul 19 q)))) (List.range (Nat.succ q)))
  (Nat.add (Nat.mul 7 f.e0) f.e1)
/-- `z[s][c]`: sum over the hits with the hint `g`, scale `2 ^ (ge + 64)`. -/
noncomputable def zrow (n : ℕ) : ℕ → List ℕ → (List ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (List ℕ → ℕ) → ℕ) (fun _ acc k => k acc)
    (fun _ ih N acc k => fn (Nat.mod N (Nat.pow 2 128)) fun r => fn (Nat.div N (Nat.pow 2 384)) fun N => ih N (r :: acc) k) n
noncomputable def ztab (q : ℕ) (P1 : List (List ℕ)) (f : FamL) (k : List (List ℕ) → ℕ) : ℕ :=
  fn1 (pws f.e0 (Nat.succ q) (Nat.pow 2 24)) fun p =>
  mapF (fun s k => fn1 (mp (fun x => Nat.succ (Nat.div (Nat.mul (nth 0 f.g x) (nth 0 p (Nat.sub s x))) (Nat.pow 2 24))) (List.range (Nat.succ s))) fun U =>
    cond (small U) (fn (dt (nth [] P1 s) U) fun N => zrow (cond (Nat.ble s 7) (Nat.succ s) 9) N [] k) 0) (List.range (Nat.succ q)) k
/-- `cf[s][h] ≥ 2 ^ 40 * v ^ h * w (s + h)`. -/
noncomputable def ctab (q : ℕ) (f : FamL) (k : List (List ℕ) → ℕ) : ℕ :=
  fn1 (pws (Nat.succ (Nat.div (Nat.add (Nat.mul 7 f.e0) f.be) 8)) (Nat.succ q) (Nat.pow 2 40)) fun p =>
  fn2 (mp (fun s => mp (fun h => Nat.succ (Nat.div (Nat.mul (nth 0 p h) (nth 0 f.w (Nat.add s h))) (Nat.pow 2 30))) (List.range (Nat.succ (Nat.sub q s))))
    (List.range (Nat.succ q))) k
/-- Root of `x ^ 2 + S1 ^ 2 + S2 ^ 2` along a row. -/
noncomputable def xgR (T1 T2 z1 z2 : ℕ) (l : List ℕ) : List ℕ → List ℕ → (List ℕ → ℕ) → ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ → (List ℕ → ℕ) → ℕ) (fun _ _ k => k [])
    (fun x _ ih c d k => fn (Nat.succ (Nat.div (Nat.mul z1 (nth 0 c 0)) T1)) fun a => fn (Nat.succ (Nat.div (Nat.mul z2 (nth 0 d 0)) T2)) fun b =>
      fn (Nat.add (Nat.mul x x) (Nat.add (Nat.mul a a) (Nat.mul b b))) fun v =>
      fn (newt v (Nat.succ (Nat.add x (Nat.add a b)))) fun y => fn (newt v y) fun y => rt3 v y fun y => ih (tl c) (tl d) fun r => k (y :: r)) l
noncomputable def xg3 (q : ℕ) (f1 f2 : FamL) (P1 : List (List ℕ)) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  cond (allL (gchk q) [f1, f2]) (cond (allL (wchk q) [f1, f2])
  (ztab q P1 f1 fun z1 => ztab q P1 f2 fun z2 => ctab q f1 fun c1 => ctab q f2 fun c2 =>
    fn (Nat.pow 2 f1.t) fun T1 => fn (Nat.pow 2 f2.t) fun T2 =>
    mapF (fun c k => mapF (fun b k => xgR T1 T2 (nth 0 (nth [] z1 (Nat.add c b)) c) (nth 0 (nth [] z2 (Nat.add c b)) c) (nth [] (nth [] V c) b)
        (nth [] c1 (Nat.add c b)) (nth [] c2 (Nat.add c b)) k) (List.range (Nat.succ (Nat.sub q c))) k) (List.range 9) k) 0) 0

/-- **One round of step D0**: from the closed tables `W`, `G` (D0 bound `W W' + G G'`) and the M1 families to the next `W` (closed), `X`
(raw: the bound is `W W' + X X' + merge terms`) and `G` (closed, with the merge terms absorbed). -/
noncomputable def d0R (q : ℕ) (bins P1 : List (List ℕ)) (KT : List (List (List ℕ))) (kW tW kX tX kW' kG' : ℕ) (f1 f2 : FamL)
    (W G : List (List (List ℕ))) (k : List (List (List ℕ)) → List (List (List ℕ)) → List (List (List ℕ)) → ℕ) : ℕ :=
  nextD q kW tW bins KT W fun W => clo3 kW' W fun W => nextD q kX tX bins KT G fun X => xg3 q f1 f2 P1 X fun G => clo3 kG' G fun G => k W X G

/-- Static check of the local table: `KT[s][x][y]` for `x + y ≤ s`, `3 * (min s 8 + 1)` slots, every slot below `2 ^ 41`. -/
noncomputable def slotC (n : ℕ) : ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun N => Nat.beq N 0)
  (fun _ ih N => cond (Nat.ble (Nat.succ (Nat.mod N (Nat.pow 2 128))) (Nat.pow 2 41)) (fn (Nat.div N (Nat.pow 2 128)) ih) false) n
noncomputable def len {α : Type} (l : List α) : ℕ := List.rec 0 (fun _ _ ih => Nat.succ ih) l
noncomputable def KTchk (q : ℕ) (KT : List (List (List ℕ))) : Bool := cond (Nat.beq (len KT) (Nat.succ q)) (allL (fun s =>
  cond (Nat.beq (len (nth [] KT s)) (Nat.succ s)) (allL (fun x => cond (Nat.beq (len (nth [] (nth [] KT s) x)) (Nat.succ (Nat.sub s x)))
    (allL (slotC (cond (Nat.ble s 7) (Nat.mul 3 (Nat.succ s)) 27)) (nth [] (nth [] KT s) x)) false) (List.range (Nat.succ s))) false) (List.range (Nat.succ q))) false
/-- `V[c][b]` has `q - c - b + 1` entries for `c ≤ min q 8`, `b ≤ q - c`. -/
noncomputable def shpC (q : ℕ) (V : List (List (List ℕ))) : Bool := allL (fun c => cond (Nat.beq (len (nth [] V c)) (Nat.succ (Nat.sub q c)))
  (allL (fun b => Nat.beq (len (nth [] (nth [] V c) b)) (Nat.succ (Nat.sub (Nat.sub q c) b))) (List.range (Nat.succ (Nat.sub q c)))) false)
  (List.range (cond (Nat.ble q 7) (Nat.succ q) 9))
/-- One round from literal tables. -/
noncomputable def sliceR (q : ℕ) (KT : List (List (List ℕ))) (kW tW kX tX kW' kG' : ℕ) (f1 f2 : FamL) (W G : List (List (List ℕ)))
    (k : List (List (List ℕ)) → List (List (List ℕ)) → List (List (List ℕ)) → ℕ) : ℕ :=
  cond (shpC q W) (cond (shpC q G) (fn3 KT fun KT => fn2 (binL q) fun bins => fn2 (cntr q 65536 KT) fun P1 =>
    cond (lowR q 65536 P1) (clo3 kW W fun W => clo3 kX G fun G => d0R q bins P1 KT kW tW kX tX kW' kG' f1 f2 W G k) 0) 0) 0
end PD0
