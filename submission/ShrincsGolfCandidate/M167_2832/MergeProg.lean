import ShrincsGolfCandidate.M167_2832.SplitLocalProg
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Exact merge table as a program (`MergeProg.lean`)

`chk` compares the literal table with the sum `MergeLocal.merge15`; `MergeRun.lean` proves that. Few imports, for kernel runs.
A grid point is `[p, n, T, q0, q1, q2, q3]`: the weight is `p - n`. Positive and negative parts are kept apart.
-/

namespace ShrincsGolfCandidate.M167_2832.MergeRun

open SplitLocal (A4 get g4 mp tab ac f1 f2 f3 f4 fN TTM rg)

/-! ### Grid points by flags -/

/-- Even and odd corners of the upper difference. -/
noncomputable def ev (a b c d : ℕ) : ℕ :=
  (g4 TTM a b c d + g4 TTM a b (c+1) (d+1) + (g4 TTM a (b+1) c (d+1) + g4 TTM a (b+1) (c+1) d)) +
  (g4 TTM (a+1) b c (d+1) + g4 TTM (a+1) b (c+1) d + (g4 TTM (a+1) (b+1) c d + g4 TTM (a+1) (b+1) (c+1) (d+1)))
noncomputable def od (a b c d : ℕ) : ℕ :=
  (g4 TTM a b c (d+1) + g4 TTM a b (c+1) d + (g4 TTM a (b+1) c d + g4 TTM a (b+1) (c+1) (d+1))) +
  (g4 TTM (a+1) b c d + g4 TTM (a+1) b (c+1) (d+1) + (g4 TTM (a+1) (b+1) c (d+1) + g4 TTM (a+1) (b+1) (c+1) d))

noncomputable def ptf (a b c d : ℕ) : List ℕ :=
  [ev a b c d, od a b c d, g4 TTM a b c d, cond (Nat.beq a 7) (g4 TTM 7 8 8 5) 0, cond (Nat.beq b 8) (g4 TTM a 8 8 5) 0,
    cond (Nat.beq c 8) (g4 TTM a b 8 5) 0, cond (Nat.beq d 5) (g4 TTM a b c 5) 0]

/-- Points with the given flags (`true`: below the maximum) and weight not zero. -/
noncomputable def ptL (s0 s1 s2 s3 : Bool) : List (List ℕ) :=
  (rg s0 7).flatMap fun a => (rg s1 8).flatMap fun b => (rg s2 8).flatMap fun c => (rg s3 5).flatMap fun d =>
    cond (Nat.beq (ev a b c d) (od a b c d)) [] [ptf a b c d]

/-! ### One-owner sums -/

/-- `T ^ v * (∑ (size - k) * q) ^ o`. -/
noncomputable def mono (k0 k1 k2 k3 v o : ℕ) (e : List ℕ) : ℕ :=
  Nat.mul (Nat.pow (get 0 e 2) v) (Nat.pow (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.sub 8 k0) (get 0 e 3))
    (Nat.mul (Nat.sub 4 k1) (get 0 e 4))) (Nat.mul (Nat.sub 2 k2) (get 0 e 5))) (Nat.mul (Nat.sub 1 k3) (get 0 e 6))) o)

/-- 0 for index 0, else 1. -/
noncomputable def ng (i : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ _ => 1) i

/-- Entry of one part (`j = 0, 1`). Index 0 at a depth: below the maximum; `k + 1`: at the maximum with `k` unhit leaves. -/
noncomputable def Ue (LP : List (List (List ℕ))) (j v o i0 i1 i2 i3 : ℕ) : ℕ → ℕ :=
  ac (fun e => Nat.mul (get 0 e j) (mono (Nat.pred i0) (Nat.pred i1) (Nat.pred i2) (Nat.pred i3) v o e))
    (get [] LP (Nat.add (Nat.add (Nat.add (Nat.mul 8 (ng i0)) (Nat.mul 4 (ng i1))) (Nat.mul 2 (ng i2))) (ng i3)))

noncomputable def allR (n : ℕ) (f : ℕ → Bool) : Bool := SplitLocal.fo (fun i r => cond (f i) r false) true (List.range n)

/-- `U - V` is the table of one-owner sums for `v`, `o`. -/
noncomputable def chkU (LP : List (List (List ℕ))) (U V : A4) (v o : ℕ) : Bool :=
  allR 10 fun i0 => allR 6 fun i1 => allR 4 fun i2 => allR 3 fun i3 =>
    Nat.beq (Ue LP 0 v o i0 i1 i2 i3 (g4 V i0 i1 i2 i3)) (Ue LP 1 v o i0 i1 i2 i3 (g4 U i0 i1 i2 i3))

/-! ### Sum over flags and sizes -/

/-- Flag and size at one depth; size 0 without flag has coefficient 0. -/
def axl (s : ℕ) : List (Bool × ℕ) := (List.range (s + 1)).map (fun k => (true, k)) ++ (List.range s).map fun k => (false, k + 1)
def sl (e : Bool × ℕ) : List ℕ := cond e.1 [e.2 + 1] [0, e.2 + 1]

def sgn (b : Bool) (k : ℕ) : ℤ := if b then (-1) ^ k else if k = 0 then 0 else -(-1) ^ k
def cf (x : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) : ℤ :=
  (Nat.choose 8 x.1.2 * sgn x.1.1 x.1.2) * ((Nat.choose 4 x.2.1.2 * sgn x.2.1.1 x.2.1.2) *
    ((Nat.choose 2 x.2.2.1.2 * sgn x.2.2.1.1 x.2.2.1.2) * (Nat.choose 1 x.2.2.2.2 * sgn x.2.2.2.1 x.2.2.2.2)))

def XS : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
  (axl 8).flatMap fun a => (axl 4).flatMap fun b => (axl 2).flatMap fun c => (axl 1).map fun d => (a, b, c, d)

/-- Leaves that may be hit. -/
def lf (x : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) : ℕ := 15 - (x.1.2 + x.2.1.2 + x.2.2.1.2 + x.2.2.2.2)

def enc (x : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) : List (List ℕ) :=
  [sl x.1, sl x.2.1, sl x.2.2.1, sl x.2.2.2, [(cf x).toNat, (-cf x).toNat]]

/-- All terms, grouped by `lf`. -/
def XG : List (List (List (List ℕ))) := (List.range 16).map fun B => (XS.filter fun x => lf x == B).map enc

/-- One-owner sum of one term from the table `U`. -/
noncomputable def exU (U : A4) (x : List (List ℕ)) : ℕ :=
  ac (fun i0 => ac (fun i1 => ac (fun i2 => ac (fun i3 => get 0 (get [] (get [] (get [] U i0) i1) i2) i3)
    (get [] x 3) 0) (get [] x 2) 0) (get [] x 1) 0) (get [] x 0) 0

/-- `f` on three lists side by side. -/
noncomputable def z3 {α β : Type} (f : α → ℕ → ℕ → β) (l : List α) : List ℕ → List ℕ → List β :=
  List.rec (motive := fun _ => List ℕ → List ℕ → List β) (fun _ _ => []) (fun a _ ih p q =>
    List.rec (motive := fun _ => List β) [] (fun b p' _ => List.rec (motive := fun _ => List β) []
      (fun c q' _ => f a b c :: ih p' q') q) p) l

/-- `P - N` are the one-owner sums of all terms, by group. -/
noncomputable def chkE (U V : A4) (P N : List (List ℕ)) : Bool :=
  f4 XG fun X => allR 16 fun B => cond (Nat.beq (get [] P B).length (get [] X B).length)
    (cond (Nat.beq (get [] N B).length (get [] X B).length)
      (SplitLocal.fo (fun b r => cond b r false) true
        (z3 (fun x p n => Nat.beq (Nat.add (exU U x) n) (Nat.add (exU V x) p)) (get [] X B) (get [] P B) (get [] N B))) false) false

/-- `P` times the positive part of the coefficients plus `N` times the negative part. -/
noncomputable def wcol (X : List (List (List (List ℕ)))) (P N : List (List ℕ)) : List (List ℕ) :=
  tab 16 fun B => z3 (fun x p n => Nat.add (Nat.mul (get 0 (get [] x 4) 0) p) (Nat.mul (get 0 (get [] x 4) 1) n))
    (get [] X B) (get [] P B) (get [] N B)

noncomputable def dt (l : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ s => s)
    (fun a _ ih m s => List.rec (motive := fun _ => ℕ) s (fun b m' _ => fN (Nat.add s (Nat.mul a b)) (ih m')) m) l

/-- Sums of products by group. -/
noncomputable def grp (A B C D : List (List ℕ)) : List ℕ :=
  tab 16 fun i => dt (get [] A i) (get [] B i) (dt (get [] C i) (get [] D i) 0)

noncomputable def pev (L : List ℕ) (u : ℕ) : ℕ := ac (fun B => Nat.mul (get 0 L B) (Nat.pow B u)) (List.range 16) 0

/-- `lit u / 2 ^ 96` bounds the entry for `u < nu`; the denominator is `2 ^ (11 * n) * 15 ^ (o + u)`. -/
noncomputable def cmpU (P N lit : List ℕ) (n o nu : ℕ) : Bool :=
  allR nu fun u => Nat.ble (Nat.mul (Nat.pow 2 96) (pev P u)) (Nat.add (Nat.mul (get 0 lit u)
    (Nat.mul (Nat.pow 2 (Nat.mul 11 n)) (Nat.pow 15 (Nat.add o u)))) (Nat.mul (Nat.pow 2 96) (pev N u)))

/-- One row of the table: first owner cell `i`, second owner cells `j` in `l`; `ET` lists `[P, N]` by cell. -/
noncomputable def chk (Q : ℕ) (cells : List (ℕ × ℕ)) (ET : List (List (List (List ℕ)))) (i : ℕ) (lit : List (List ℕ))
    (l : List ℕ) : Bool :=
  f4 XG fun X =>
  f2 (wcol X (get [] (get [] ET i) 0) (get [] (get [] ET i) 1)) fun A =>
  f2 (wcol X (get [] (get [] ET i) 1) (get [] (get [] ET i) 0)) fun B =>
    SplitLocal.fo (fun j r =>
      f1 (grp A (get [] (get [] ET j) 0) B (get [] (get [] ET j) 1)) fun P =>
      f1 (grp A (get [] (get [] ET j) 1) B (get [] (get [] ET j) 0)) fun N =>
        cond (cmpU P N (get [] lit (Nat.sub j i))
          (Nat.add (Nat.add (Nat.add (get (0, 0) cells i).1 (get (0, 0) cells i).2)
            (Nat.add (get (0, 0) cells j).1 (get (0, 0) cells j).2)) 2)
          (Nat.add (get (0, 0) cells i).2 (get (0, 0) cells j).2)
          (Nat.sub (Nat.succ Q) (Nat.add (Nat.add (get (0, 0) cells i).1 (get (0, 0) cells i).2)
            (Nat.add (get (0, 0) cells j).1 (get (0, 0) cells j).2)))) r false) true l

end ShrincsGolfCandidate.M167_2832.MergeRun
