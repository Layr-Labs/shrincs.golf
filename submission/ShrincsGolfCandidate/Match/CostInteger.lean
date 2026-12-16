-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.PairTab

/-! Integer operations shared by the cost proofs and their closed numerical checks. -/
namespace ShrincsGolfCandidate.Match.Cost
open ShrincsGolfCandidate.Match.Pair

/-- Continue with the literal value of `n` (for the kernel). -/
noncomputable def fn {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (Nat.add n 1)
theorem fn_eq {β : Type} (n : ℕ) (k : ℕ → β) : fn n k = k n := rfl

def S : ℕ := 18446744073709551616
def W : ℕ := 4294967296

/-- Points: key of a length (product or sum of the two lists), cost there. -/
inductive Pl
  | nil
  | cons (p g : ℕ) (t : Pl)

/-- Product over `S`, rounded up. -/
def up (a b : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul a b) S)

/-- Costs at `2 j, 2 j + 1, ...` entries; `a = A j`, then `B j, ...` and `A (j + 1), ...`; `x` bounds `z ^ (2 j)`. -/
noncomputable def pts (key : ℕ → ℕ → ℕ) (z : ℕ) (Bs : List ℕ) : ℕ → ℕ → ℕ → List ℕ → Pl :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → Pl) (fun _ _ _ _ => .nil)
    (fun b _ ih j x a As => fn (up (up x a) b) fun g => fn (key j j) fun p => .cons p g
      (List.rec (motive := fun _ => Pl) .nil (fun a' as _ => fn (up x z) fun x => fn (up (up x a') b) fun g =>
        fn (key (Nat.succ j) j) fun p => .cons p g (fn (up x z) fun x => fn (Nat.succ j) fun j => ih j x a' as)) As)) Bs

/-- Keep the points number `n` from a sparse set; `s` is the number of the first one. -/
noncomputable def thin (D : ℕ) (l : Pl) : ℕ → ℕ → Pl :=
  Pl.rec (motive := fun _ => ℕ → ℕ → Pl) (fun _ _ => .nil)
    (fun p g _ ih s n => fn (Nat.succ s) fun s' => cond (Nat.beq s n)
      (.cons p g (fn (Nat.add s' (Nat.div s D)) fun n => ih s' n)) (ih s' n)) l

/-- Drop the points with key at most `X`. -/
noncomputable def dropP (X : ℕ) (l : Pl) : Pl :=
  Pl.rec (motive := fun _ => Pl) .nil (fun p g t ih => cond (Nat.ble p X) ih (.cons p g t)) l

noncomputable def lastG (l : Pl) : ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ) (fun d => d) (fun _ g _ ih _ => ih g) l

noncomputable def headP (l : Pl) : ℕ := Pl.rec (motive := fun _ => ℕ) S (fun p _ _ _ => p) l

/-- One point. -/
noncomputable def one (v g q acc : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  fn v fun v => cond (Nat.blt v q) (fn (Nat.add acc (Nat.mul g (Nat.sub q v))) fun acc => k v acc) (k q acc)

/-- Mean cost over all points of a list. -/
noncomputable def run (u : ℕ → ℕ) (gE : ℕ) (l : Pl) : ℕ → ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun q acc => Nat.add acc (Nat.mul q gE)) (fun p g _ ih q acc => one (u p) g q acc ih) l

/-- The same over `l` up to the key `pc`, then over `cs`. -/
noncomputable def run1 (u : ℕ → ℕ) (gE pc : ℕ) (cs l : Pl) : ℕ → ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE cs)
    (fun p g _ ih q acc => cond (Nat.blt p pc) (one (u p) g q acc ih) (run u gE cs q acc)) l

/-- The same with rows of the pair table. -/
noncomputable def run0 (u : ℕ → ℕ) (gE pc T : ℕ) (cs : Pl) (rs : List ℕ) : Pl → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => Pl → ℕ → ℕ → ℕ) (run1 u gE pc cs)
    (fun r _ ih l => Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE cs)
      (fun p g t _ q acc => cond (Nat.blt p pc)
        (one (u p) g q acc fun q acc => one (Nat.mul (ent r T) 4096) g q acc (ih t)) (run u gE cs q acc)) l) rs

/-- The smaller of two bounds. -/
def mn (a q : ℕ) : ℕ := cond (Nat.ble a q) a q

/-- Fourth-moment numerator: `c ^ 4 E (a - N) ^ 4` for `a = mu + s / c`, `v = p (c - 1)`, the `- 6 v (n + m)` term dropped. -/
def qn (c1 p v s : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mul (Nat.mul s s) (Nat.add (Nat.mul s s) (Nat.mul 6 v)))
      (Nat.mul v (Nat.add (Nat.mul (Nat.succ c1) (Nat.succ c1)) (Nat.add 12 (Nat.add (Nat.mul (Nat.mul 3 (Nat.add c1 2)) p) (Nat.mul 4 s))))))
    (Nat.mul v (Nat.add (Nat.mul 6 (Nat.succ c1)) (Nat.mul (Nat.mul 4 s) c1)))

/-- Fewer than `T` pairs, `X = (T - 1) c`, `c1 = c - 1`: the smaller of the one-sided Chebyshev bound and the
fourth-moment bound at shift `s = v / d`. -/
noncomputable def cheb (X c1 p : ℕ) : ℕ := cond (Nat.ble p X) W
  (fn (Nat.mul p c1) fun v => fn (Nat.sub p X) fun d => fn (Nat.div v d) fun s => fn (Nat.mul (Nat.add d s) (Nat.add d s)) fun e =>
    mn (Nat.succ (Nat.div (Nat.mul v W) (Nat.add v (Nat.mul d d)))) (Nat.succ (Nat.div (Nat.mul (qn c1 p v s) W) (Nat.mul e e))))

/-- Rows of the pair table from two entries on. -/
def prow (b : ℕ) : List ℕ := (tab b).tail.tail

/-- Points from two entries on, for lists of at most `C`. -/
noncomputable def grid (key : ℕ → ℕ → ℕ) (z C : ℕ) (A B : List ℕ) : Pl :=
  pts key z (B.tail.take C) 1 (up z z) (A.getD 1 0) (A.tail.tail.take (C - 1))

/-- `x ^ n` over `S`, rounded up, for `n < 2 ^ f`. -/
noncomputable def pwU (x f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => S)
    (fun _ ih n => fn (ih (Nat.div n 2)) fun r => cond (Nat.beq (Nat.mod n 2) 1) (up (up r r) x) (up r r)) f

def t0 : List ℕ := List.replicate 513 S

end ShrincsGolfCandidate.Match.Cost
