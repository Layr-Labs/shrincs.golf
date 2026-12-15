import ShrincsGolfCandidate.Match.SearchAll
import ShrincsGolfCandidate.Match.PairTab
import ShrincsGolfCandidate.Match.PairTab5

/-! Inlined from `ShrincsGolfCandidate.Match.PairUse` (entry-count cut, TOP-C). -/
section
/-! The pair law for 4, 8, 16 and 32 residues, in the form the cost recursion needs. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Pair

/-- Table for `2 ^ b` residues. -/
def tab : ℕ → List ℕ
  | 2 => tab2 | 3 => tab3 | 4 => tab4 | 5 => tab5 | _ => []

/-- Number of packed thresholds for a residue space of size `c`. -/
def thresholds (c : ℕ) : ℕ := cond (Nat.beq c 32) 160 80

theorem tab_len : (tab 2).length = 41 ∧ (tab 3).length = 61 ∧ (tab 4).length = 91 := by decide +kernel

section
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- **Pair law.** Lists of `(t + 1) / 2` and `t / 2` uniform residues have at most `T` equal pairs with at most
the chance in the table, the exact value rounded up to a multiple of `2 ^ -20`. -/
theorem pair_law {b : ℕ} (hR : Fintype.card R = 2 ^ b) {t : ℕ} (ht : t < (tab b).length) {T : ℕ} (hT : T < thresholds (2 ^ b)) :
    pT R ((t + 1) / 2) (t / 2) (T + 1) ≤ (ent (tab b)[t] T : ℝ) / 2 ^ 20 := by
  rw [pT_congr (S := Fin (2 ^ b)) (by simpa using hR)]
  match b, ht, hT with
  | 0, h, _ | 1, h, _ | _ + 6, h, _ => simp [tab] at h
  | 2, h, hT => exact check_sound tab_ok 1 (by simp) t h T hT
  | 3, h, hT => exact check_sound tab_ok 2 (by simp) t h T hT
  | 4, h, hT => exact check_sound tab_ok 3 (by simp) t h T hT
  | 5, h, hT => exact pair_law5 (by simp) h hT

/-- Longer lists have fewer than `T` pairs less often: the last row of a table covers all later lengths. -/
theorem pT_anti [Nonempty R] {s t : ℕ} (h : s ≤ t) (T : ℕ) :
    pT R ((t + 1) / 2) (t / 2) T ≤ pT R ((s + 1) / 2) (s / 2) T := by
  rw [← pr_cntP (n := (t + 1) / 2) (m := t / 2) le_rfl le_rfl,
    ← pr_cntP (n := (t + 1) / 2) (m := t / 2) (t := s) (by omega) (by omega)]
  exact pr_mono fun p hp => (cntP_mono h _ _).trans_lt hp

end
end ShrincsGolfCandidate.Match.Pair
end


/-! Kernel evaluation of the cost recursion `Mo_join`. Moments are over `S = 2 ^ 64`, chances over `W = 2 ^ 32`.
A table lists bounds for `Mo z s j`, `j = 0, 1, ...`. The chance of fewer than `T` pairs is taken at some lengths
only and kept until the next one. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Cost

open Shp Pair

/-! ### Programs -/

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

/-- Check the bounds `vs` for `T, ...`; each holds back to the one before.
The pair rows use zero-based index `T - 1`, so the test on `T` is inclusive. -/
noncomputable def cells (c gE D M : ℕ) (rs : List ℕ) (G : Pl) (vs : List ℕ) : ℕ → ℕ → Pl → Pl → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Pl → Pl → Bool) (fun _ _ _ _ => true)
    (fun v _ ih T pv l cs => fn (Nat.mul (Nat.pred T) c) fun X => fn (Nat.add X (Nat.add (Nat.div X 8) (Nat.add (Nat.mul 16 c) M))) fun thr =>
      (fun (l cs : Pl) => fn (headP cs) fun pc =>
        cond (Nat.ble pv v) (cond (Nat.ble
          (cond (Nat.ble T (thresholds c)) (run0 (cheb X (Nat.pred c)) gE pc (Nat.pred T) cs rs G W 0) (run1 (cheb X (Nat.pred c)) gE pc cs l W 0))
          (Nat.mul v W)) (fn (Nat.add T (cond (Nat.blt T D) 1 (Nat.div T D))) fun T => ih T v l cs) false) false)
        (dropP X l) (dropP thr cs)) vs

/-- Expand: one entry for each `j`. `T` is the last index of the next cell, `k` copies of the value go up to it. -/
def expd (D : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | v :: vs, T, k => List.replicate k v ++ expd D vs (T + (if T < D then 1 else T / D)) (if T < D then 1 else T / D)

/-- Table from its cells: `j = 0`, then `1, 2, ...`. -/
def full (D : ℕ) (vs : List ℕ) : List ℕ := S :: expd D vs 1 1

/-- Rows of the pair table from two entries on. -/
def prow (b : ℕ) : List ℕ := (tab b).tail.tail

/-- Points from two entries on, for lists of at most `C`. -/
noncomputable def grid (key : ℕ → ℕ → ℕ) (z C : ℕ) (A B : List ℕ) : Pl :=
  pts key z (B.tail.take C) 1 (up z z) (A.getD 1 0) (A.tail.tail.take (C - 1))

/-- One level: matched bits `b`, tables `A`, `B` of the children with lists of at most `C`, cells `vs`.
Keep the dense grid through the last packed length `s` by adding `s^2 / 4 + 1`
to the product cutoff. At five bits, `s = 144` gives `5185`. -/
noncomputable def lev (z b C : ℕ) (A B vs : List ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => fn (lastG G 0) fun gE => cells (2 ^ b) gE 200 (match b with | 5 => 5185 | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0)
      (prow b) G vs 1 S G (thin 48 G 2 2)) (grid Nat.mul z C A B)

end ShrincsGolfCandidate.Match.Cost
