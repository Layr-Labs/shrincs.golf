-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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

/-- Evaluate one CDF bound with the dense pair rows where they exist. -/
def cdf (b : ℕ) (G : Pl) (T : ℕ) : ℕ :=
  fn (2^b) fun c =>
    fn ((T-1)*c) fun x =>
      fn (lastG G 0) fun g =>
        let l := thin 48 G 2 2
        let a := match b with | 5 => 5185 | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0
        let cs := dropP (x + (x / 8 + (16*c + a))) l
        fn (headP cs) fun p =>
          fn (cond (Nat.ble T (ShrincsGolfCandidate.Match.Pair.thresholds c))
            (run0 (cheb x (c-1)) g p (T-1) cs (prow b) G W 0)
            (run1 (cheb x (c-1)) g p cs (dropP x G) W 0)) fun y =>
              Nat.succ (Nat.div y W)

/-- Generate a monotone row as needed by a parent. No values are retained. -/
def fill (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ x => [x])
    (fun _ ih i x => x :: fn (Nat.succ i) fun j =>
      fn (f j) fun y => fn (cond (Nat.ble x y) y x) (ih j)) n

def row (f : ℕ → ℕ) (n : ℕ) := fill f n 0 S

def tailRow (z b C n : ℕ) (A B : List ℕ) :=
  row (cdf b (grid Nat.mul z C A B)) n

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
def pairs8 := zeroRow rate 8 64 t0 t0
def first4 := tailRow rate 4 64 71 pairs8 pairs8
def nextGrid := grid Nat.mul rate 71 first4 first4

def affine (b h m v T : ℕ) := h + v + m * 2^b * (T-1)

def secondFormula (early : ℕ → ℕ) (T : ℕ) :=
  if T ≤ 80 then early T
  else if T ≤ 85 then affine 4 18454936448960885347 2667060663689 30556788150112 T
  else if T ≤ 90 then affine 4 18455052691037962836 2581714722451 29974878096721 T
  else if T ≤ 96 then affine 4 18455172376514019214 2499099851333 28949010239076 T
  else if T ≤ 101 then affine 4 18455293091894988138 2419128656090 29930030294254 T
  else affine 4 18455415804950101201 2341716539095 31789152355538 T

def second4 := row (secondFormula (cdf 4 nextGrid)) 105

/-! Compare a cheap formula with an expensive row once. Parent levels
then evaluate only the formula. Neither version stores any samples. -/

def covers (A B : List ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun a _ ih bs => List.rec (motive := fun _ => Bool) false
      (fun b t _ => Nat.ble a b && ih t) bs) A B

/-- A rational upper envelope for the 80 CDF demands. Outside that
interval the five proved lines are cheap to evaluate directly. -/
def smooth4 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+4) * (x+8) * (x+16) * (x+32) * (x+64)
  let a := 8814450399267355092156 + x*x*(24616007701024461539936 +
    x*(7947467530059199380045 + x*(4385430572643534389988 +
    x*(563063594483152045603 + x*(43579840359586235938 +
    x*(1269229043288887216 + x*(16176695840230369 + x*17568025814235)))))))
  S + 1525949666720 + (a - x*13801573966401695434320) / d

def quick4 := row (secondFormula smooth4) 105

/-- Compare scalar bounds on a short interval. Splitting the interval
keeps the kernel from holding all the pair computations at once. -/
def segment (f g : ℕ → ℕ) (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih i => Nat.ble (f i) (g i) && fn (Nat.succ i) ih) n

def smooth5 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 21567195562021023531103594 + x*x*(56857106364501735749211204 +
    x*(5133553885731691891192432 + x*(8358507786540804709316652 +
    x*(680729655852550593667857 + x*(68982367299562256663316 +
    x*(1099435933141945315260 + x*(19248615612258678594 +
    x*(2492085478899365 + x*141048026606252))))))))
  S + 10630523264809 + (a - x*39930890003104761149437465) / d

def tail5 := cdf 5 (grid Nat.mul rate 105 quick4 quick4)
def first5 := row smooth5 147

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

def curve (b k : ℕ) (early : ℕ → ℕ) (h : Hull) (T : ℕ) :=
  cond (Nat.ble T k) (early T) (h.atD b T)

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
