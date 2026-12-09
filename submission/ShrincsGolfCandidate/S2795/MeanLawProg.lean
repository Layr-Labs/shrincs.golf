import ShrincsGolfCandidate.S2795.MeanProg
set_option debug.skipKernelTC true

/-!
# Kernel program of the law tables (`MeanLawProg.lean`)

`L`: levels, `mr`: modulus of a near miss, `wl`: words. Sets of levels are bit masks. Polynomials in the hits (`X`) and near misses (`E`) are packed at
`X = 2 ^ 7680`, `E = 2 ^ 320`. Signed sums are kept as two sums, sign 0 and sign 1.
-/

namespace ShrincsGolfCandidate.S2795.Mean

noncomputable def EE : Nat := Nat.pow 2 320
noncomputable def XX : Nat := Nat.pow EE 24

/-- Words with digits below `a, b, c, d`. -/
noncomputable def nw (wl : List (List Nat)) (a b c d : Nat) : Nat :=
  List.rec 0 (fun v _ ih => cond (Nat.ble (Nat.succ (nth 0 v 0)) a) (cond (Nat.ble (Nat.succ (nth 0 v 1)) b) (cond (Nat.ble (Nat.succ (nth 0 v 2)) c)
    (cond (Nat.ble (Nat.succ (nth 0 v 3)) d) (Nat.succ ih) ih) ih) ih) ih) wl
noncomputable def bt (m j : Nat) : Bool := Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 j)) 2) 1
/-- Leaf `x` is below the level-`j` node of leaf 0. -/
noncomputable def ag (L j x : Nat) : Bool := Nat.beq (Nat.div x (Nat.pow 2 (Nat.sub L j))) 0
/-- A word at leaf `x` helps no level of `m` iff each digit `j` is below this. -/
noncomputable def tz (L m x : Nat) (w : List Nat) (j : Nat) : Nat := cond (cond (bt m j) (ag L j x) false) (cond (ag L (Nat.succ j) x) (nth 0 w j) 0) 99
/-- Number of words that help no level of `m` of word `i` from leaf `x`. -/
noncomputable def nh (L : Nat) (wl : List (List Nat)) (m i x : Nat) : Nat :=
  fn (tz L m x (nth [] wl i) 0) fun a => fn (tz L m x (nth [] wl i) 1) fun b => fn (tz L m x (nth [] wl i) 2) fun c => fn (tz L m x (nth [] wl i) 3) fun d => nw wl a b c d
/-- Near misses (`z = true`) or far misses. -/
noncomputable def ns (L mr : Nat) (wl : List (List Nat)) (z : Bool) (m i : Nat) : Nat :=
  sumN (Nat.pred (Nat.pow 2 L)) fun x => cond (Nat.beq (Nat.mod (Nat.succ x) mr) 0) (cond z (nh L wl m i (Nat.succ x)) 0) (cond z 0 (nh L wl m i (Nat.succ x)))
noncomputable def lf (a b c : Nat) : Nat := Nat.add (Nat.add (Nat.mul a XX) (Nat.mul b EE)) c
noncomputable def lp (a b c k : Nat) : Nat := Nat.pow (lf a b c) k
/-- `tr m i k`: for uncovered levels `m` of word `i`, the numbers of helpless words at leaf 0, near leaves, far leaves. -/
noncomputable def okH (L mr N : Nat) (wl : List (List Nat)) (tr : Nat → Nat → Nat → Nat) : Bool :=
  all (Nat.pow 2 L) fun m => all N fun i => cond (Nat.beq (tr m i 0) (nh L wl m i 0))
    (cond (Nat.beq (tr m i 1) (ns L mr wl true m i)) (Nat.beq (tr m i 2) (ns L mr wl false m i)) false) false
noncomputable def l3 (T : List (List (List Nat))) (m i k : Nat) : Nat := nth 0 (nth [] (nth [] T m) i) k
noncomputable def SA (N : Nat) (tr : Nat → Nat → Nat → Nat) (m k : Nat) : Nat :=
  sumN N fun i => fn (tr m i 0) fun a => fn (tr m i 1) fun b => fn (tr m i 2) fun c => lp a b c k
noncomputable def pc (m : Nat) : Nat := sumN 4 fun j => cond (bt m j) 1 0
/-- Owner part: uncovered levels `m ⊇ p`. -/
noncomputable def TA (L N : Nat) (tr : Nat → Nat → Nat → Nat) (g p k : Nat) : Nat :=
  sumN (Nat.pow 2 L) fun m => cond (Nat.beq (Nat.land m p) p) (cond (Nat.beq (Nat.mod (Nat.add (pc m) (pc p)) 2) g) (SA N tr m k) 0) 0
/-- Leaf `y` is below a sibling node of a level in `p`. -/
noncomputable def inD (L p y : Nat) : Bool :=
  Nat.rec false (fun j ih => cond (cond (bt p j) (cond (ag L j y) (cond (ag L (Nat.succ j) y) false true) false) false) true ih) L
/-- Group part: sets of unopened leaves among `1 .. n`, with `i` near and `j` far leaves removed so far; `g`: sign. -/
noncomputable def FF (L mr N p b n : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat)
    (fun g i j => cond (Nat.beq g 0) (Nat.pow (Nat.mul N (lf 1 (Nat.sub (Nat.pred (Nat.div (Nat.pow 2 L) mr)) i) (Nat.sub (Nat.sub (Nat.pow 2 L) (Nat.div (Nat.pow 2 L) mr)) j))) b) 0)
    (fun y ih g i j => cond (inD L p (Nat.succ y))
      (cond (Nat.beq (Nat.mod (Nat.succ y) mr) 0) (fn (Nat.sub 1 g) fun g' => fn (Nat.succ i) fun i' => Nat.add (ih g i j) (ih g' i' j))
        (fn (Nat.sub 1 g) fun g' => fn (Nat.succ j) fun j' => Nat.add (ih g i j) (ih g' i j')))
      (ih g i j)) n
noncomputable def Fp (L mr N p b g : Nat) : Nat := FF L mr N p b (Nat.pred (Nat.pow 2 L)) g 0 0
/-- `∑ x e, count * X ^ x * E ^ e` for `a` owner and `b` group signatures. -/
noncomputable def ZZ (L mr N : Nat) (tr : Nat → Nat → Nat → Nat) (a b : Nat) : Nat :=
  Nat.sub (sumN (Nat.pow 2 L) fun p => Nat.add (Nat.mul (TA L N tr 0 p a) (Fp L mr N p b 0)) (Nat.mul (TA L N tr 1 p a) (Fp L mr N p b 1)))
    (sumN (Nat.pow 2 L) fun p => Nat.add (Nat.mul (TA L N tr 0 p a) (Fp L mr N p b 1)) (Nat.mul (TA L N tr 1 p a) (Fp L mr N p b 0)))

/-- Packed counts of one law row; with `z = true` (no hits) an owner signature is needed. -/
abbrev Fam := Bool → Nat → Nat
/-- `a` owner signatures out of `s`. -/
noncomputable def fa (L mr N : Nat) (tr : Nat → Nat → Nat → Nat) (a : Nat) : Fam := fun z s => cond (cond z (Nat.beq a 0) false) 0 (fn (Nat.sub s a) (ZZ L mr N tr a))
/-- Each one is in the owner or the group, with equal chances. -/
noncomputable def fb (L mr N : Nat) (tr : Nat → Nat → Nat → Nat) : Fam :=
  fun z s => sumN (Nat.succ s) fun a => cond (cond z (Nat.beq a 0) false) 0 (Nat.mul (ch s a) (fn (Nat.sub s a) (ZZ L mr N tr a)))
noncomputable def len {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ ih => Nat.succ ih) l
noncomputable def sumL (l : List Nat) : Nat := List.rec 0 (fun a _ ih => Nat.add a ih) l
/-- Check one law row against its packed counts, total `D`. -/
noncomputable def okT (M s D : Nat) (f : Fam) (l : List (List Nat)) : Bool :=
  cond (List.rec true (fun r _ ih => cond (Nat.beq (len r) (Nat.succ s)) ih false) l)
    (cond (Nat.ble (List.rec 0 (fun r _ ih => Nat.add (sumL r) ih) l) (Nat.pow 2 (Nat.succ M)))
      (all (Nat.succ s) fun x => all (Nat.succ s) fun e =>
        Nat.ble (Nat.mul (sl 320 (cond (Nat.beq x 0) (f true s) (f false s)) (Nat.add (Nat.mul 24 x) e)) (Nat.pow 2 M)) (Nat.mul (nth 0 (nth [] l e) x) D)) false) false
/-- Last round: the leaf sentinel lowers the bound on digit 1. -/
noncomputable def nL (wl : List (List Nat)) (m i x : Nat) : Nat :=
  fn (tz 2 m x (nth [] wl i) 0) fun a =>
    fn (Nat.min (tz 2 m x (nth [] wl i) 1) (cond (cond (bt m 2) (cond (Nat.beq (nth 0 (nth [] wl i) 2) 0) (ag 2 1 x) false) false) 14 99)) fun b =>
    fn (tz 2 m x (nth [] wl i) 2) fun c => nw wl a b c 99
noncomputable def gl (wl : List (List Nat)) (m i : Nat) : Nat := sumN 4 fun x => nL wl m i x
noncomputable def lS (wl : List (List Nat)) (g a : Nat) : Nat :=
  sumN 143 fun i => sumN 8 fun m => cond (Nat.beq (Nat.mod (pc m) 2) g) (fn (gl wl m i) fun n => Nat.pow n a) 0
noncomputable def okL (E : Nat) (wl : List (List Nat)) (l : List Nat) : Bool :=
  all 8 fun a => Nat.ble (Nat.mul (lS wl 0 a) (Nat.pow 2 E)) (Nat.add (Nat.mul (nth 0 l a) (Nat.mul 143 (Nat.pow 572 a))) (Nat.mul (lS wl 1 a) (Nat.pow 2 E)))
end ShrincsGolfCandidate.S2795.Mean
