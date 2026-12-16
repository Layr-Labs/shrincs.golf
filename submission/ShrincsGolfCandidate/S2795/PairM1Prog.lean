-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairD0Prog
/-!
# Kernel program for one middle round of step M1

`E`, `e2`, `e1`: the bound M2 after the round, `E a a' * (1 + 2 ^ -20) * e2 ^ c * e1 ^ H` (as in `m2E`). `Yc[c][b][h]`: the bound `Y Y'` after the round, closed
in `b`. Out: two families `f` (same next leaf) and `g` (different next leaves). Rationals are over `2 ^ 16`. Slots of 128 bits as in step D0.
-/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace PD0
open ShrincsGolfCandidate.M167_2832.SplitFast ShrincsGolfCandidate.M167_2832.SplitRun P512

/-- Quotient, rounded up (zero stays zero). -/
noncomputable def cup (a b : ℕ) : ℕ := Nat.div (Nat.add a (Nat.sub b 1)) b
noncomputable def c8 (a : ℕ) : ℕ := cond (Nat.ble a 7) a 8
/-- `2 ^ 40 * (K / 2 ^ 16) ^ n` for `n ≤ q`, rounded down. -/
noncomputable def plo (q K : ℕ) : List ℕ := mp (fun n => Nat.div (Nat.mul (Nat.pow K n) (Nat.pow 2 40)) (Nat.pow 2 (Nat.mul 16 n))) (List.range (Nat.succ q))

/-! ### Same next leaf -/
/-- The bound M2 in at most 57 bits. -/
noncomputable def eS (q T : ℕ) (E : List (List ℕ)) : List (List ℕ) := mp (fun x => mp (fun y => cup (Nat.mul (nth 0 (nth [] E x) y) 1048577) T)
  (List.range (Nat.succ (Nat.sub q x)))) (List.range (Nat.succ q))
/-- Slot 0 of owner load `min a 8` at group load `s`. -/
noncomputable def own (N s a : ℕ) : ℕ := Nat.mod (Nat.div N (Nat.pow (Nat.pow 2 128) (Nat.mul 3 (Nat.sub (c8 s) (c8 a))))) (Nat.pow 2 128)
/-- For all loads: the sum over the hits of both groups is at most `f.E a a' * f.be ^ (b + b')`. -/
noncomputable def m1S (q tE t1 u : ℕ) (KT : List (List (List ℕ))) (E : List (List ℕ)) (f : FamL) : Bool :=
  fn2 (cntr q 65536 KT) fun P1 => fn2 (eS q (Nat.pow 2 tE) E) fun E1 => fn1 (plo q f.be) fun pb => fn (Nat.pow 2 t1) fun T1 => fn (Nat.pow 2 u) fun U =>
  cond (lowR q 65536 P1) (cond (allL small E1)
  (allL (fun s' => fn1 (mp (fun x => dt (nth [] P1 s') (nth [] E1 x)) (List.range (Nat.succ (Nat.sub q s')))) fun Ns =>
    allL (fun a' => fn1 (mp (fun N => cup (own N s' a') T1) Ns) fun col => cond (small col)
      (allL (fun s => fn (dt (nth [] P1 s) col) fun N =>
        allL (fun a => Nat.ble (Nat.mul (own N s a) U)
          (Nat.mul (nth 0 (nth [] f.E a) a') (nth 0 pb (Nat.add (Nat.sub s a) (Nat.sub s' a'))))) (List.range (Nat.succ s)))
        (List.range (Nat.succ (Nat.sub q s')))) false)
      (List.range (Nat.succ s'))) (List.range (Nat.succ q))) false) false

/-! ### Different next leaves -/
/-- All entries are belM `B`. -/
noncomputable def belM (B : ℕ) : List ℕ → Bool := allL fun a => Nat.ble (Nat.succ a) B
/-- Local table contracted with the weights `Q` of the hits at the other leaf. -/
noncomputable def cnt (q : ℕ) (Q : List ℕ) (KT : List (List (List ℕ))) : List (List ℕ) := mp (fun R => mp (fun r => dt r Q) R) (tk (Nat.succ q) KT)
/-- The `n` lowest slots are belM `B`. -/
noncomputable def lowB (B n : ℕ) : ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
  (fun _ ih N => cond (Nat.ble (Nat.succ (Nat.mod N (Nat.pow 2 128))) B) (fn (Nat.div N (Nat.pow 2 128)) ih) false) n
/-- Row sums belM `2 ^ (70 + v)` in every slot. Read off the contraction with `Q / 2 ^ 30`, which cannot overflow: for `κ = 6.2` the weights themselves
reach `2 ^ 90`. -/
noncomputable def lowM (q v : ℕ) (Q : List ℕ) (KT : List (List (List ℕ))) : Bool := fn1 (mp (fun a => cup a (Nat.pow 2 30)) Q) fun Q' =>
  cond (belM (Nat.pow 2 72) Q') (allL (fun r => fn (sumL r) (lowB (Nat.pow 2 (Nat.add 40 v)) 27)) (cnt q Q' KT)) false
/-- `cellD` with the bound `B` on the means. -/
noncomputable def cellM (B T sh : ℕ) (wh Ks : List ℕ) (s : ℕ) (L : List (List ℕ)) (k : List ℕ → ℕ) : ℕ :=
  fn1 (mp (fun l => Nat.succ (Nat.div (dt wh l) sh)) (tk (Nat.succ s) L)) fun U =>
    cond (belM B U) (fn (dt Ks U) fun N => roots T (cond (Nat.ble s 7) (Nat.succ s) 9) N [] k) 0
/-- `nextD` with weight `κ` on the hits of the target's group only. The weights start at `2 ^ p`; `v` bits move from the means to the local table. -/
noncomputable def nextM (q p v K t : ℕ) (bins : List (List ℕ)) (KT V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  fn (Nat.pow 2 t) fun T => fn (Nat.pow 2 (Nat.sub 57 v)) fun B => fn2 (wHs q 65536) fun wH => fn1 (pws K (Nat.succ q) (Nat.pow 2 p)) fun Q =>
  fn2 (cnt q Q KT) fun PM => cond (Nat.ble v 57) (cond (lowM q v Q KT) (
  fn3 (mp (lay q bins V) (List.range (Nat.succ q))) fun L =>
  mapF (fun s k1 => fn (Nat.pow 2 (Nat.add (Nat.add 47 v) (Nat.mul 3 (Nat.sub q s)))) fun sh =>
      mapF (fun h k2 => cellM B T sh (nth [] wH h) (nth [] PM s) s
        (ext q (Nat.sub (Nat.sub q s) h) (nth [] L (Nat.sub (Nat.sub q s) h))) fun r => k2 r)
      (List.range (Nat.succ (Nat.sub q s))) k1) (List.range (Nat.succ q)) fun W =>
  fn3 (mp (fun c => mp (mp fun r => nth 0 r c) (dp c W)) (List.range 9)) k) 0) 0
/-- `V a b h * 2 ^ w ≤ g a * β ^ b * γ ^ h`. -/
noncomputable def fitG (q w be ga : ℕ) (g : List ℕ) (V : List (List (List ℕ))) : Bool :=
  fn1 (plo q be) fun pb => fn1 (plo q ga) fun pg => fn (Nat.pow 2 w) fun U =>
  allL (fun a => allL (fun b => fn (Nat.mul (nth 0 g a) (nth 0 pb b)) fun z => fn1 (nth [] (nth [] V (c8 a)) (Nat.sub (Nat.add a b) (c8 a))) fun R =>
    allL (fun h => Nat.ble (Nat.mul (nth 0 R h) U) (Nat.mul z (nth 0 pg h))) (List.range (Nat.succ (Nat.sub (Nat.sub q a) b))))
    (List.range (Nat.succ (Nat.sub q a)))) (List.range (Nat.succ q))
noncomputable def m1D (q p v K t w ga : ℕ) (KT Yc : List (List (List ℕ))) (g : FamL) : ℕ :=
  fn3 KT fun KT => fn3 Yc fun Yc => fn2 (binL q) fun bins => nextM q p v K t bins KT Yc fun V => cond (fitG q w g.be ga g.g V) 1 0

/-! ### Tables and constants -/
/-- `V[c][b+1][h] ≤ K / 2 ^ 16 * V[c][b][h]`. -/
noncomputable def cloC (q K : ℕ) (V : List (List (List ℕ))) : Bool := allL (fun c => allL (fun b => allL (fun h =>
    Nat.ble (Nat.mul (nth 0 (nth [] (nth [] V c) (Nat.succ b)) h) 65536) (Nat.mul K (nth 0 (nth [] (nth [] V c) b) h)))
  (List.range (Nat.sub (Nat.sub q c) b))) (List.range (Nat.sub q c))) (List.range 9)
noncomputable def domC (q : ℕ) (Y V : List (List (List ℕ))) : Bool := allL (fun c => allL (fun b => allL (fun h =>
    Nat.ble (nth 0 (nth [] (nth [] Y c) b) h) (nth 0 (nth [] (nth [] V c) b) h))
  (List.range (Nat.succ (Nat.sub (Nat.sub q c) b)))) (List.range (Nat.succ (Nat.sub q c)))) (List.range 9)
/-- `g x * g y ≤ E x y`. -/
noncomputable def prdC (q : ℕ) (f : FamL) : Bool := allL (fun x => allL (fun y => Nat.ble (Nat.mul (nth 0 f.g x) (nth 0 f.g y)) (nth 0 (nth [] f.E x) y))
  (List.range (Nat.succ (Nat.sub q x)))) (List.range (Nat.succ q))
/-- Constants of the families. -/
noncomputable def cstC (K e2 e1 ga : ℕ) (f g : FamL) : Bool := cond (Nat.ble 65536 K) (cond (Nat.ble (Nat.add 458752 e2) (Nat.mul 8 f.e1))
  (cond (Nat.ble (Nat.add 458752 e1) (Nat.mul 8 f.e0)) (cond (Nat.ble (Nat.mul ga ga) (Nat.mul 65536 g.e1)) (Nat.ble 65536 g.e0) false) false) false) false
end PD0
