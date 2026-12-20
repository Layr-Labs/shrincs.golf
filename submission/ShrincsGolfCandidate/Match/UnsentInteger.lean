-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.CostLevel

/-! Integer bounds for list moments, independent of the oracle model. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def loss (c n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun i prev k => cond (Nat.beq k 0) (Nat.succ (Nat.div (Nat.mul (Nat.succ i) S) c))
      (fn (Nat.pred k) fun j =>
        Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.pred c) (prev k)) (prev j)) c))) n

def clip (c : ℕ) := cond (Nat.ble 128 c) 18 32

/-- The integer part is clipped downwards. This keeps the recursion
small even where the proposed line is far above the grid. -/
def bill (c n u d : ℕ) : ℕ :=
  fn (mn (clip c) (Nat.div d u)) fun k =>
    fn (Nat.mod d u) fun r =>
      Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.sub u r) (loss c n k))
        (Nat.mul r (loss c n (Nat.succ k)))) S)

def scan (c h m u : ℕ) (l : Pl) : ℕ → ℕ → Bool :=
  Pl.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun p g _ ih t v => fn (Nat.add h (Nat.mul m p)) fun a =>
      Nat.ble g a && fn (Nat.succ t) fun s =>
        fn (bill c (Nat.div s 2) u (Nat.sub a g)) fun x =>
          Nat.ble x v && fn (Nat.sub v x) (ih s)) l

def start : Pl → Pl
  | .nil => .nil
  | .cons p g l => .cons 0 g (.cons p g l)

/-- h is the intercept before the charge, m the slope per pair of indices,
and v an upper bound on the total charge in the same fixed-point units. -/
def line (b h m v : ℕ) (l : Pl) : Bool :=
  Nat.blt 0 m && fn (2^b) fun c => fn (m*c) fun u => scan c h m u (start l) 0 v

/-- Generate a monotone row as needed by a parent. No values are retained. -/
def fill (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ x => [x])
    (fun _ ih i x => x :: fn (Nat.succ i) fun j =>
      fn (f j) fun y => fn (cond (Nat.ble x y) y x) (ih j)) n

def row (f : ℕ → ℕ) (n : ℕ) := fill f n 0 S

/-- At width zero every edge matches. Stop at the first product reaching
the demand, or at the last grid point if the list is exhausted. -/
def allPairs (T p : ℕ) := cond (Nat.ble T p) 0 W

def zeroCost (l : Pl) (T : ℕ) :=
  (run (allPairs T) (lastG l 0) l W 0 + W - 1) / W

def zeroRow (z C n : ℕ) (A B : List ℕ) :=
  row (zeroCost (grid Nat.mul z C A B)) n

/-! HT 0 starts with eight nonces, a zero-bit join, then two four-bit
joins. The pair rows cover 80 demands at four bits. Above that boundary
we use the fractional estimate instead. -/

def rate : ℕ := 18446798701602677395
def affine (b h m v T : ℕ) := h + v + m * 2^b * (T-1)

/-! Compare a cheap formula with an expensive row once. Parent levels
then evaluate only the formula. Neither version stores any samples. -/

/-- Compare scalar bounds on a short interval. Splitting the interval
keeps the kernel from holding all the pair computations at once. -/
def segment (f g : ℕ → ℕ) (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih i => Nat.ble (f i) (g i) && fn (Nat.succ i) ih) n

/-! Each fork selects between two affine bounds. The choice of breakpoint
affects tightness only. Each leaf has to pass the entire prefix scan. -/
inductive Hull where
  | ray (h m v : ℕ)
  | fork (cut : ℕ) (left right : Hull)

def Hull.atD (b T : ℕ) : Hull → ℕ
  | .ray h m v => affine b h m v T
  | .fork cut l r => cond (Nat.ble T cut) (l.atD b T) (r.atD b T)

def Hull.valid (b : ℕ) (g : Pl) : Hull → Bool
  | .ray h m v => line b h m v g
  | .fork _ l r => l.valid b g && r.valid b g

def later (f : ℕ → ℕ) (j : ℕ) := f (j+1)

end
end Next60.Cost.Fraction

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section

/-- At modulus b the compensated slope is m times the number of bins.
The binary helpers above are retained for the existing top checks. -/
def lineM (b h m v : ℕ) (l : Pl) : Bool :=
  Nat.blt 0 m && fn (bins b) fun c => fn (m*c) fun u => scan c h m u (start l) 0 v

def affineM (b h m v T : ℕ) := h + v + m * bins b * (T-1)

def Hull.atM (b T : ℕ) : Hull → ℕ
  | .ray h m v => affineM b h m v T
  | .fork cut l r => cond (Nat.ble T cut) (l.atM b T) (r.atM b T)

def Hull.validM (b : ℕ) (g : Pl) : Hull → Bool
  | .ray h m v => lineM b h m v g
  | .fork _ l r => l.validM b g && r.validM b g

def curveM (b k : ℕ) (early : ℕ → ℕ) (h : Hull) (T : ℕ) :=
  cond (Nat.ble T k) (early T) (h.atM b T)

end
end Next60.Cost.Fraction
