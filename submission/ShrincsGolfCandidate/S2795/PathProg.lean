import ShrincsGolfCandidate.S2795.PairTable
/-!
# Rounds 0 and 1 of the single-path table as a kernel program (`PathProg.lean`)

A round with 16 leaves. State `(c, b, h)` as in the middle rounds. A group signature hits the target leaf (`x` of them), one of the `tE` leaves that
keep the next low bits (`e`), or another leaf. The kernel computes the local law itself.

Scores run downwards: with `n` score classes, class `i` sits in slot `n - 1 - i`, and score `d` of one round in slot `15 - d`. (The lowest slot then
holds a large number. Literals with equal low 64 bits slow the kernel.) `Nat.shiftRight` and `Nat.land` are much faster than `Nat.div` and `Nat.mod`.
-/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace P512E
open ShrincsGolfCandidate.M167_2832.SplitFast (force force1 force2 nth mp)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open P512 (dt tl tk app dp ones mapF)

noncomputable def tb {α : Type} (n : ℕ) (f : ℕ → α) : List α := mp f (List.range n)
noncomputable def force4 (l : List (List (List (List ℕ)))) (k : List (List (List (List ℕ))) → ℕ) : ℕ :=
  ShrincsGolfCandidate.M167_2832.SplitFast.forceL force3 l k

/-! ### One round -/
/-- One more signature of the rest: `c0 * l k + c1 * l (k + 1)`. -/
noncomputable def z2 (c0 c1 : ℕ) (l : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) []
  (fun a t ih => List.rec (motive := fun _ => List ℕ) [] (fun b _ _ => Nat.add (Nat.mul c0 a) (Nat.mul c1 b) :: ih) t) l
/-- One more signature of the low-bit class: `r * l k + pe * l (k + 1) + m k`. -/
noncomputable def z3 (r pe : ℕ) (l : List ℕ) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
  (fun a t ih m => List.rec (motive := fun _ => List ℕ) [] (fun b m' _ => List.rec (motive := fun _ => List ℕ) [] (fun c _ _ =>
    Nat.add (Nat.add (Nat.mul r a) (Nat.mul pe c)) b :: ih m') t) m) l
/-- Neighbouring rows; one row less. -/
noncomputable def nb (r pe : ℕ) (l : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) []
  (fun a t ih => List.rec (motive := fun _ => List (List ℕ)) [] (fun b _ _ => z3 r pe a b :: ih) t) l
/-- `min n 8 + 1`. -/
noncomputable def c9 (n : ℕ) : ℕ := cond (Nat.ble n 8) (Nat.succ n) 9
/-- First rows for `x = 0, ..., s`; row `x ≥ 8` is row `x - 8` of the table for 8. -/
noncomputable def rowsT (s : ℕ) (g : List (List (List ℕ))) : List (List ℕ) :=
  cond (Nat.ble s 7) (mp (nth [] · 0) g) (app (mp (nth [] · 0) (tk 8 g)) (nth [] g 8))
noncomputable def dt2 (l : List (List ℕ)) : List (List ℕ) → ℕ :=
  List.rec (motive := fun _ => List (List ℕ) → ℕ) (fun _ => 0)
    (fun a _ ih m => List.rec (motive := fun _ => ℕ) 0 (fun b m' _ => Nat.add (dt a b) (ih m')) m) l
/-- All entries at group load `s`: one for each row of `K s`. -/
noncomputable def cel (rd : ℕ → ℕ) (K : List (List (List (List ℕ)))) (s : ℕ) (t : List (List ℕ)) : (List ℕ → ℕ) → ℕ :=
  force1 (mp (fun r => rd (dt2 r t)) (nth [] K s))
noncomputable def lpO (rd : ℕ → ℕ) (c0 c1 : ℕ) (K : List (List (List (List ℕ)))) (s : ℕ) : List (List ℕ) → (List (List ℕ) → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => List (List ℕ) → (List (List ℕ) → ℕ) → ℕ) (fun t k => cel rd K 0 t fun a => k [a])
    (fun s ih t k => cel rd K (Nat.succ s) t fun a => force2 (mp (z2 c0 c1) (tk (Nat.succ s) t)) fun t' => ih t' fun l => k (a :: l)) s
noncomputable def lpH (rd : ℕ → ℕ) (c0 c1 r pe : ℕ) (K : List (List (List (List ℕ)))) (B : ℕ) : List (List (List ℕ)) → (List (List (List ℕ)) → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => List (List (List ℕ)) → (List (List (List ℕ)) → ℕ) → ℕ) (fun f k => lpO rd c0 c1 K 0 (rowsT 0 f) fun a => k [a])
    (fun B ih f k => lpO rd c0 c1 K (Nat.succ B) (rowsT (Nat.succ B) f) fun a => force3 (mp (nb r pe) (tk (c9 B) f)) fun f' => ih f' fun l => k (a :: l)) B
/-- **One round**: `R[h][o]` lists the new entries at group load `q - h - o`. `V[c][b][h]` is the old table. -/
noncomputable def rndE (rd : ℕ → ℕ) (q c0 c1 r pe : ℕ) (K : List (List (List (List ℕ)))) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  lpH rd c0 c1 r pe K q V k
/-- `R[h][o][c]` to `V[c][b][h]`. -/
noncomputable def arr (q : ℕ) (R : List (List (List ℕ))) : List (List (List ℕ)) :=
  tb (c9 q) fun c => tb (Nat.succ (Nat.sub q c)) fun b => tb (Nat.succ (Nat.sub (Nat.sub q c) b)) fun h =>
    nth 0 (nth [] (nth [] R h) (Nat.sub (Nat.sub (Nat.sub q c) b) h)) c

/-! ### Own signatures: sums over the grid of thresholds (checked once, see `PathOwn.lean`) -/
noncomputable def sumv (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun m ih => Nat.add ih (f m)) n
/-- Pairs of last digits with sum `n` below `(c, d)`. -/
def lst2 (c d n : ℕ) : ℕ := Nat.sub (cond (Nat.ble c n) c (Nat.succ n)) (Nat.sub (Nat.succ n) d)
/-- Words with digit sum 9 below the grid point. -/
noncomputable def wbl (a b c d : ℕ) : ℕ := sumv a fun x => sumv b fun y => cond (Nat.ble (Nat.add x y) 9) (lst2 c d (Nat.sub 9 (Nat.add x y))) 0
noncomputable def tb4 (n0 n1 n2 n3 : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) : List (List (List (List ℕ))) :=
  tb n0 fun a => tb n1 fun b => tb n2 fun c => tb n3 fun d => f a b c d
noncomputable def g4 (A : List (List (List (List ℕ)))) (a b c d : ℕ) : ℕ := nth 0 (nth [] (nth [] (nth [] A a) b) c) d
/-- Score of `T` covered words out of `N`: the nearest integer to `-2 log2 (T / N)`, capped at 15. -/
def sN (N T : ℕ) : ℕ := let e := Nat.div (Nat.log2 (Nat.div (Nat.mul 2 (Nat.pow N 4)) (Nat.pow T 4))) 2; Nat.sub e (Nat.sub e 15)
/-- `T ^ m` in the slot of its score, scores downwards. -/
noncomputable def gw (N m B T : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ _ => Nat.mul (Nat.pow T m) (Nat.pow B (Nat.sub 15 (sN N T)))) T
noncomputable def cor (G : List (List (List (List ℕ)))) (a b c d : ℕ) : ℕ := Nat.add (g4 G a b c d) (g4 G a b (Nat.succ c) (Nat.succ d))
noncomputable def cod (G : List (List (List (List ℕ)))) (a b c d : ℕ) : ℕ := Nat.add (g4 G a b c (Nat.succ d)) (g4 G a b (Nat.succ c) d)
/-- Upper difference in all coordinates, positive and negative terms. -/
noncomputable def dP4 (G : List (List (List (List ℕ)))) (a b c d : ℕ) : ℕ := Nat.add (Nat.add (cor G a b c d) (cor G (Nat.succ a) (Nat.succ b) c d)) (Nat.add (cod G (Nat.succ a) b c d) (cod G a (Nat.succ b) c d))
noncomputable def dN4 (G : List (List (List (List ℕ)))) (a b c d : ℕ) : ℕ := Nat.add (Nat.add (cod G a b c d) (cod G (Nat.succ a) (Nat.succ b) c d)) (Nat.add (cor G (Nat.succ a) b c d) (cor G a (Nat.succ b) c d))
/-- Weight of an own signature that leaves the target path at level 0 to 3; `z0` to `z3`: sibling leaves. -/
noncomputable def ewt (T : List (List (List (List ℕ)))) (c0 c1 c2 c3 z0 z1 z2 z3 a b c d : ℕ) : ℕ :=
  Nat.add (Nat.add (cond (Nat.ble a c0) 0 (Nat.mul (g4 T (Nat.succ c0) (Nat.succ c1) (Nat.succ c2) (Nat.succ c3)) z0)) (cond (Nat.ble b c1) 0 (Nat.mul (g4 T a (Nat.succ c1) (Nat.succ c2) (Nat.succ c3)) z1)))
    (Nat.add (cond (Nat.ble c c2) 0 (Nat.mul (g4 T a b (Nat.succ c2) (Nat.succ c3)) z2)) (cond (Nat.ble d c3) 0 (Nat.mul (g4 T a b c (Nat.succ c3)) z3)))
/-- Levels that are not completely covered, as bits. -/
noncomputable def bit4 (c0 c1 c2 c3 a b c d : ℕ) : ℕ := Nat.add (Nat.add (cond (Nat.ble a c0) 1 0) (cond (Nat.ble b c1) 2 0)) (Nat.add (cond (Nat.ble c c2) 4 0) (cond (Nat.ble d c3) 8 0))
noncomputable def fo {α β : Type} (f : α → β → β) (z : β) (l : List α) : β := List.rec z (fun a _ ih => f a ih) l
/-- Thresholds of one level: all that are not full, or the full one. -/
noncomputable def rgS (S k c : ℕ) : List ℕ := cond (Nat.beq (Nat.mod (Nat.div S k) 2) 1) (List.range (Nat.succ c)) [Nat.succ c]
/-- Grid points of class `S`: coefficient (one sign), words at the target leaf, weight elsewhere. -/
noncomputable def ptS (T X : List (List (List (List ℕ)))) (neg c0 c1 c2 c3 z0 z1 z2 z3 S : ℕ) : List (List ℕ) :=
  fo (fun a r => fo (fun b r => fo (fun c r => fo (fun d r =>
    force (Nat.rec (motive := fun _ => ℕ) (Nat.sub (dP4 X a b c d) (dN4 X a b c d)) (fun _ _ => Nat.sub (dN4 X a b c d) (dP4 X a b c d)) neg) fun u =>
      cond (Nat.beq u 0) r (force1 [u, g4 T a b c d, ewt T c0 c1 c2 c3 z0 z1 z2 z3 a b c d] fun p => p :: r))
    r (rgS S 8 c3)) r (rgS S 4 c2)) r (rgS S 2 c1)) [] (rgS S 1 c0)
noncomputable def acS (f : List ℕ → ℕ) (l : List (List ℕ)) : ℕ := fo (fun e r => Nat.add (f e) r) 0 l
/-- Own signatures `[v][w][S]`: `v` at the target leaf, `w` elsewhere. -/
noncomputable def ownT (L : List (List (List ℕ))) : List (List (List ℕ)) := tb 8 fun v => tb (Nat.sub 8 v) fun w => tb 16 fun S =>
  Nat.mul (Nat.choose (Nat.add v w) v) (acS (fun e => Nat.mul (nth 0 e 0) (Nat.mul (Nat.pow (nth 0 e 1) v) (Nat.pow (nth 0 e 2) w))) (nth [] L S))
/-- Round 1: caps (6,7,7,4), 167 words; round 0: caps (4,6,8,8), 173 words. -/
noncomputable def ow1 (m W neg : ℕ) (k : List (List (List ℕ)) → ℕ) : ℕ := force (Nat.pow 2 W) fun B => force (Nat.pow B 16) fun Z => force (Nat.add Z 7) fun z0 =>
  force4 (tb4 8 9 9 6 wbl) fun T => force4 (mp (mp (mp (mp (gw 167 m B)))) T) fun X => force3 (tb 16 (ptS T X neg 6 7 7 4 z0 4 2 1)) fun L => force3 (ownT L) k
noncomputable def ow0 (m W neg : ℕ) (k : List (List (List ℕ)) → ℕ) : ℕ := force (Nat.pow 2 W) fun B => force (Nat.pow B 16) fun Z => force (Nat.add (Nat.mul 2 Z) 6) fun z0 => force (Nat.add Z 3) fun z1 =>
  force4 (tb4 6 8 10 10 wbl) fun T => force4 (mp (mp (mp (mp (gw 173 m B)))) T) fun X => force3 (tb 16 (ptS T X neg 4 6 8 8 z0 z1 2 1)) fun L => force3 (ownT L) k
/-- Weighted round-0 (`[4,6,8,8]/9`, sum 512) and round-1 (`[6,7,7,4]/9`, sum 512, min 2) word multiplicities `[x][y][z]`. -/
def r0M : List (List (List ℕ)) := [[[0,11,6,4,3,3,4,7,11],[12,5,3,2,2,2,3,4,10],[8,4,3,3,3,3,3,6,0],[5,3,3,3,3,3,5,0,0],[4,3,3,3,3,4,0,0,0],[4,4,4,4,5,0,0,0,0],[4,5,5,5,0,0,0,0,0]],[[10,5,4,3,3,3,4,5,9],[5,2,1,2,2,1,2,4,0],[4,1,2,2,2,1,3,0,0],[3,1,2,2,2,2,0,0,0],[2,1,2,2,2,0,0,0,0],[2,1,1,2,0,0,0,0,0],[2,4,3,0,0,0,0,0,0]],[[4,3,4,4,4,4,3,4,0],[3,2,1,1,1,1,3,0,0],[3,1,2,1,2,2,0,0,0],[2,2,1,2,2,0,0,0,0],[2,2,2,1,0,0,0,0,0],[2,2,2,0,0,0,0,0,0],[3,3,0,0,0,0,0,0,0]],[[1,2,3,4,3,3,2,0,0],[2,2,2,1,2,2,0,0,0],[2,1,1,1,2,0,0,0,0],[2,1,1,2,0,0,0,0],[2,2,2,0,0,0,0,0,0],[3,3,0,0,0,0,0,0,0],[3,0,0,0,0,0,0,0,0]],[[1,1,2,2,2,2,0,0,0],[1,3,3,3,2,0,0,0,0],[2,3,3,2,0,0,0,0,0],[2,3,3,0,0,0,0,0,0],[3,3,0,0,0,0,0,0,0],[2,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]]]
def r1M : List (List (List ℕ)) := [[[0,0,0,0,0,2,3,5],[0,0,0,0,2,2,3,5],[0,0,0,3,3,2,4,6],[0,0,3,3,2,3,5,0],[0,2,2,2,3,5,0,0],[4,3,3,3,4,0,0,0],[4,4,4,5,0,0,0,0],[5,5,6,0,0,0,0,0]],[[0,0,0,0,3,4,4,6],[0,0,0,3,2,2,4,6],[0,0,3,2,3,2,4,0],[0,4,2,2,3,3,0,0],[5,3,3,3,3,0,0,0],[4,3,2,3,0,0,0,0],[4,3,3,0,0,0,0,0],[5,5,0,0,0,0,0,0]],[[0,0,0,3,3,3,4,6],[0,0,4,2,2,2,4,0],[0,4,2,2,3,3,0,0],[5,2,2,2,3,0,0,0],[3,2,3,3,0,0,0,0],[3,2,2,0,0,0,0,0],[3,3,0,0,0,0,0,0],[4,0,0,0,0,0,0,0]],[[0,0,3,3,3,3,4,0],[0,4,2,2,2,3,0,0],[4,2,3,3,3,0,0,0],[3,3,3,3,0,0,0,0],[2,3,2,0,0,0,0,0],[2,2,0,0,0,0,0,0],[2,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]],[[0,3,3,3,3,3,0,0],[4,3,2,2,3,0,0,0],[3,2,2,3,0,0,0,0],[2,2,2,0,0,0,0,0],[2,2,0,0,0,0,0,0],[3,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]],[[3,3,3,3,2,0,0,0],[3,3,3,3,0,0,0,0],[3,3,3,0,0,0,0,0],[2,2,0,0,0,0,0,0],[3,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]],[[3,3,3,2,0,0,0,0],[3,4,3,0,0,0,0,0],[3,3,0,0,0,0,0,0],[2,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]]]
noncomputable def g3M (M : List (List (List ℕ))) (x y z : ℕ) : ℕ := nth 0 (nth [] (nth [] M x) y) z
noncomputable def wblM (M : List (List (List ℕ))) (a b c d : ℕ) : ℕ :=
  sumv a fun x => sumv b fun y => sumv c fun z =>
    cond (Nat.ble (Nat.add (Nat.add x y) z) 9) (cond (Nat.ble (Nat.succ (Nat.sub 9 (Nat.add (Nat.add x y) z))) d) (g3M M x y z) 0) 0
noncomputable def wbl0W (a b c d : ℕ) : ℕ := wblM r0M a b c d
noncomputable def wbl1W (a b c d : ℕ) : ℕ := wblM r1M a b c d
/-- Weighted round 1: caps (6,7,7,4), 512 words; weighted round 0: caps (4,6,8,8), 512 words. -/
noncomputable def ow1W (m W neg : ℕ) (k : List (List (List ℕ)) → ℕ) : ℕ := force (Nat.pow 2 W) fun B => force (Nat.pow B 16) fun Z => force (Nat.add Z 7) fun z0 =>
  force4 (tb4 8 9 9 6 wbl1W) fun T => force4 (mp (mp (mp (mp (gw 512 m B)))) T) fun X => force3 (tb 16 (ptS T X neg 6 7 7 4 z0 4 2 1)) fun L => force3 (ownT L) k
noncomputable def ow0W (m W neg : ℕ) (k : List (List (List ℕ)) → ℕ) : ℕ := force (Nat.pow 2 W) fun B => force (Nat.pow B 16) fun Z => force (Nat.add (Nat.mul 2 Z) 6) fun z0 => force (Nat.add Z 3) fun z1 =>
  force4 (tb4 6 8 10 10 wbl0W) fun T => force4 (mp (mp (mp (mp (gw 512 m B)))) T) fun X => force3 (tb 16 (ptS T X neg 4 6 8 8 z0 z1 2 1)) fun L => force3 (ownT L) k

def CP0 : List (List ℕ) := [[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,6,0,20,0,6,0,0,0,0,0,0,0,2,0,30,0,30,0,2,0,0,0,0,0,0,0,6,0,20,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,3,0,1,0,0,0,0,0,0,0,0,0,1,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,18,0,111,0,83,0,9,0,0,0,0,0,12,0,211,0,366,0,108,0,3,0,0,0,2,0,93,0,363,0,251,0,27,0,0,0,0,0,9,0,84,0,126,0,36,0,1,0,0,0],[0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,12,0,55,0,27,0,1,0,0,0,0,0,4,0,72,0,100,0,16,0,0,0,0,0,0,0,13,0,55,0,27,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,6,0,5,0,0,0,0,0,0,0,0,0,2,0,9,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,36,0,285,0,286,0,54,0,1,0,0,0,24,0,497,0,1080,0,466,0,33,0,0,0,4,0,207,0,958,0,874,0,162,0,3,0,0,0,19,0,204,0,378,0,156,0,11,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,6,0,20,0,6,0,0,0,0,0,0,0,2,0,30,0,30,0,2,0,0,0,0,0,0,0,6,0,20,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,3,0,1,0,0,0,0,0,0,0,0,0,1,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,18,0,111,0,83,0,9,0,0,0,0,0,12,0,211,0,366,0,108,0,3,0,0,0,2,0,93,0,363,0,251,0,27,0,0,0,0,0,9,0,84,0,126,0,36,0,1,0,0],[0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,12,0,55,0,27,0,1,0,0,0,0,0,4,0,72,0,100,0,16,0,0,0,0,0,0,0,13,0,55,0,27,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,6,0,5,0,0,0,0,0,0,0,0,0,2,0,9,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,36,0,285,0,286,0,54,0,1,0,0,0,24,0,497,0,1080,0,466,0,33,0,0,0,4,0,207,0,958,0,874,0,162,0,3,0,0,0,19,0,204,0,378,0,156,0,11,0]]
def CN0 : List (List ℕ) := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,15,0,15,0,1,0,0,0,0,0,0,0,12,0,40,0,12,0,0,0,0,0,0,0,1,0,15,0,15,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,3,0,0,0,0,0,0,0,0,0,0,0,3,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,63,0,120,0,36,0,1,0,0,0,0,0,75,0,348,0,250,0,27,0,0,0,0,0,21,0,232,0,372,0,108,0,3,0,0,0,1,0,36,0,126,0,84,0,9,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,36,0,50,0,8,0,0,0,0,0,0,0,26,0,110,0,54,0,2,0,0,0,0,0,2,0,36,0,50,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,9,0,1,0,0,0,0,0,0,0,0,0,7,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,144,0,351,0,155,0,11,0,0,0,0,0,162,0,907,0,866,0,162,0,3,0,0,0,44,0,557,0,1107,0,467,0,33,0,0,0,2,0,81,0,336,0,294,0,54,0,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,15,0,15,0,1,0,0,0,0,0,0,0,12,0,40,0,12,0,0,0,0,0,0,0,1,0,15,0,15,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,3,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,63,0,120,0,36,0,1,0,0,0,0,0,75,0,348,0,250,0,27,0,0,0,0,0,21,0,232,0,372,0,108,0,3,0,0,0,1,0,36,0,126,0,84,0,9,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,36,0,50,0,8,0,0,0,0,0,0,0,26,0,110,0,54,0,2,0,0,0,0,0,2,0,36,0,50,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,9,0,1,0,0,0,0,0,0,0,0,0,7,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,144,0,351,0,155,0,11,0,0,0,0,0,162,0,907,0,866,0,162,0,3,0,0,0,44,0,557,0,1107,0,467,0,33,0,0,0,2,0,81,0,336,0,294,0,54,0,1]]
def CP1 : List (List ℕ) := [[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,7,0,35,0,21,0,1,0,0,0,0,0,0,0,1,0,21,0,35,0,7,0,0,0,0,0,0,0,0],[0,4,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,28,0,294,0,455,0,165,0,11,0,0,0,0,0,4,0,130,0,441,0,329,0,55,0,1,0,0,0],[0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,14,0,91,0,77,0,9,0,0,0,0,0,0,0,2,0,49,0,105,0,35,0,1,0,0,0,0,0],[0,0,8,0,14,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,56,0,714,0,1351,0,659,0,77,0,1,0,0,0,8,0,294,0,1177,0,1113,0,275,0,13,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,7,0,35,0,21,0,1,0,0,0,0,0,0,0,1,0,21,0,35,0,7,0,0,0,0,0,0,0],[0,0,4,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,28,0,294,0,455,0,165,0,11,0,0,0,0,0,4,0,130,0,441,0,329,0,55,0,1,0,0],[0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,14,0,91,0,77,0,9,0,0,0,0,0,0,0,2,0,49,0,105,0,35,0,1,0,0,0,0],[0,0,0,8,0,14,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,56,0,714,0,1351,0,659,0,77,0,1,0,0,0,8,0,294,0,1177,0,1113,0,275,0,13,0]]
def CN1 : List (List ℕ) := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,21,0,35,0,7,0,0,0,0,0,0,0,0,0,7,0,35,0,21,0,1,0,0,0,0,0,0,0],[0,0,6,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,126,0,441,0,329,0,55,0,1,0,0,0,0,0,34,0,295,0,455,0,165,0,11,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,49,0,105,0,35,0,1,0,0,0,0,0,0,0,15,0,91,0,77,0,9,0,0,0,0,0,0],[0,0,0,16,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,280,0,1176,0,1113,0,275,0,13,0,0,0,0,0,72,0,720,0,1351,0,659,0,77,0,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,21,0,35,0,7,0,0,0,0,0,0,0,0,0,7,0,35,0,21,0,1,0,0,0,0,0,0],[0,0,0,6,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,126,0,441,0,329,0,55,0,1,0,0,0,0,0,34,0,295,0,455,0,165,0,11,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,49,0,105,0,35,0,1,0,0,0,0,0,0,0,15,0,91,0,77,0,9,0,0,0,0,0],[0,0,0,0,16,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,280,0,1176,0,1113,0,275,0,13,0,0,0,0,0,72,0,720,0,1351,0,659,0,77,0,1]]
/-! ### Local law -/
noncomputable def chT (q : ℕ) : List (List ℕ) := tb (Nat.succ q) fun n => tb (Nat.succ n) (Nat.choose n)
/-- The numbers `(tE - i) Z + (tR - j)`. -/
noncomputable def bsL (tE tR Z : ℕ) : List ℕ := tb (Nat.mul (Nat.succ tE) (Nat.succ tR)) fun k => Nat.add (Nat.mul (Nat.sub tE (Nat.div k (Nat.succ tR))) Z) (Nat.sub tR (Nat.mod k (Nat.succ tR)))
/-- Other signatures at other leaves, `[n][S]`. -/
noncomputable def frG (bs : List ℕ) (CP CN : List (List ℕ)) (q : ℕ) : List (List ℕ) :=
  tb (Nat.succ q) fun n => force1 (mp (fun a => Nat.pow a n) bs) fun w => tb 16 fun S => Nat.sub (dt (nth [] CP S) w) (dt (nth [] CN S) w)
/-- `[v][w][n]`: `v` own signatures at the target leaf, `w` elsewhere, `n` others elsewhere. One sign of the own signatures. -/
noncomputable def tPt (q : ℕ) (O : List (List (List ℕ))) (G : List (List ℕ)) : List (List (List ℕ)) :=
  tb 8 fun v => tb (Nat.sub 8 v) fun w => mp (dt (nth [] (nth [] O v) w)) (tk (Nat.sub (Nat.succ q) (Nat.add v w)) G)
/-- Numerators of one row. -/
noncomputable def kR (C : List (List ℕ)) (P : List (List (List ℕ))) (a b x : ℕ) : ℕ :=
  sumv (Nat.succ a) fun v => cond (Nat.ble v x) (Nat.mul (nth 0 (nth [] C b) (Nat.sub x v)) (nth 0 (nth [] (nth [] P v) (Nat.sub a v)) (Nat.sub b (Nat.sub x v)))) 0
/-- Rows `[s][a][x]` over the common denominator `2 ^ Pw * 16 ^ s`, `z` bits per `e`. `R[a]` is `2 ^ Pw / N ^ (m + a)`, rounded up. Row 8 counts as covered. -/
noncomputable def rowK (q Pw z o15 tE tR : ℕ) (R : List ℕ) (C : List (List ℕ)) (P Q : List (List (List ℕ))) : List (List (List ℕ)) :=
  tb (Nat.succ q) fun s => tb (c9 s) fun a => tb (Nat.succ s) fun x => cond (Nat.ble a 7)
    (cond (Nat.beq (Nat.add a x) 0) 0 (Nat.mul (Nat.sub (kR C P a (Nat.sub s a) x) (kR C Q a (Nat.sub s a) x)) (nth 0 R a)))
    (Nat.shiftLeft (Nat.mul (nth 0 (nth [] C s) x) (Nat.pow (Nat.add (Nat.shiftLeft tE z) tR) (Nat.sub s x))) (Nat.add o15 Pw))
/-- Round up, cut into entries. -/
noncomputable def spl (z m rn sh ms n a : ℕ) : List ℕ := force (Nat.land (Nat.shiftRight (Nat.add a rn) sh) ms) fun a => tb n fun e => Nat.land (Nat.shiftRight a (Nat.mul z e)) m
noncomputable def kin1 (z m rn sh ms : ℕ) (L : List (List (List ℕ))) : List (List (List (List ℕ))) :=
  mp (mp fun r => force (List.length r) fun n => tb n fun x => spl z m rn sh ms (Nat.sub n x) (nth 0 r x)) L
/-- Mixtures over the owner load, for groups of 1 and 2 first owners: `2 ^ q` times the mean. -/
noncomputable def mixK (q s i : ℕ) (C : List (List ℕ)) (L : List (List ℕ)) (x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (Nat.shiftLeft (nth 0 (nth [] L (cond (Nat.ble s 8) s 8)) x) q)
    (fun _ _ => Nat.shiftLeft (sumv (c9 s) fun a => Nat.mul (nth 0 (nth [] L a) x)
      (cond (Nat.ble a 7) (nth 0 (nth [] C s) a) (sumv (Nat.sub s 7) fun j => nth 0 (nth [] C s) (Nat.add 8 j)))) (Nat.sub q s)) i
noncomputable def kin0 (q z m rn sh ms : ℕ) (C : List (List ℕ)) (L : List (List (List ℕ))) : List (List (List (List ℕ))) :=
  tb (Nat.succ q) fun s => tb 2 fun i => tb (Nat.succ s) fun x => spl z m rn sh ms (Nat.sub (Nat.succ s) x) (mixK q s i C (nth [] L s) x)
noncomputable def lawE (m W Pw N q tE tR : ℕ) (CP CN : List (List ℕ)) (OP ON : List (List (List ℕ)))
    (k : List (List ℕ) → List (List (List ℕ)) → ℕ) : ℕ :=
  force (Nat.mul W 16) fun z => force (Nat.pow 2 z) fun Z =>
  force1 (tb 9 fun a => force (Nat.pow N (Nat.add m a)) fun d => Nat.div (Nat.add (Nat.pow 2 Pw) (Nat.sub d 1)) d) fun R =>
  force2 (chT q) fun C => force2 (frG (bsL tE tR Z) CP CN q) fun G =>
  force3 (tPt q OP G) fun P => force3 (tPt q ON G) fun Q => force3 (rowK q Pw z (Nat.mul W 15) tE tR R C P Q) fun L => k C L
/-- Constants of a rounding by `2 ^ sh` in `n` slots. -/
noncomputable def cst (W n sh : ℕ) (k : ℕ → ℕ → ℕ) : ℕ := force (ones W n) fun o => force (Nat.mul o (Nat.sub (Nat.pow 2 sh) 1)) fun rn =>
  force (Nat.mul o (Nat.sub (Nat.pow 2 (Nat.sub W sh)) 1)) fun ms => k rn ms

/-! ### Rounding of one entry: the lowest 15 slots of a product hold the scores beyond the last class -/
noncomputable def rA (X rn sh ms z : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight z X) rn) sh) ms
noncomputable def rB (X M B rn sh ms z : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.shiftRight z X) (Nat.mod (Nat.land z M) B)) rn) sh) ms
noncomputable def rdE (p W J sh : ℕ) (k : (ℕ → ℕ) → ℕ) : ℕ := force (Nat.mul W 15) fun X => force (Nat.sub (Nat.pow 2 X) 1) fun M => force (Nat.sub (Nat.pow 2 W) 1) fun B =>
  cst W (Nat.add J p) sh fun rn ms => k (Nat.rec (rA X rn sh ms) (fun _ _ => rB X M B rn sh ms) p)

/-! ### Start -/
/-- Slots `lo, ..., lo + n - 1` added up. -/
noncomputable def ssum (B lo m z : ℕ) : ℕ := Nat.mod (Nat.land (Nat.shiftRight z lo) m) B
/-- `n2 * l k + l' k + n3 * l (k + 1)`: one more signature (same group, same parity, other parity). -/
noncomputable def zs3 (n2 n3 : ℕ) (l : List ℕ) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
  (fun a t ih m => List.rec (motive := fun _ => List ℕ) [] (fun b m' _ => List.rec (motive := fun _ => List ℕ) [] (fun c _ _ =>
    Nat.add (Nat.add (Nat.mul n3 a) (Nat.mul n2 c)) b :: ih m') t) m) l
noncomputable def stS (n2 n3 : ℕ) (l : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) []
  (fun a t ih => List.rec (motive := fun _ => List (List ℕ)) [] (fun b _ _ => zs3 n2 n3 a b :: ih) t) l
/-- `F[s][h]` to one number, after `n` signatures. -/
noncomputable def start (n2 n3 n : ℕ) : List (List ℕ) → ℕ :=
  Nat.rec (motive := fun _ => List (List ℕ) → ℕ) (fun F => nth 0 (nth [] F 0) 0) (fun _ ih F => force2 (stS n2 n3 F) ih) n
/-- `F[s][h]` from `R[h][o][i]`. -/
noncomputable def coll (q i : ℕ) (g : ℕ → ℕ) (R : List (List (List ℕ))) : List (List ℕ) :=
  tb (Nat.succ q) fun s => tb (Nat.succ (Nat.sub q s)) fun h => g (nth 0 (nth [] (nth [] R h) (Nat.sub (Nat.sub q s) h)) i)

/-! ### Two rounds and the start; moment `p + 1`, `J + p` score classes, 32 extra bits -/
noncomputable def lw1 (m W Pw q : ℕ) (OP ON : List (List (List ℕ))) (k : List (List (List (List ℕ))) → ℕ) : ℕ :=
  lawE m W Pw 167 q 1 14 CP1 CN1 OP ON fun _ L => force (Nat.sub Pw 32) fun sh => cst W (Nat.mul 16 (Nat.succ q)) sh fun rn ms =>
    force (Nat.mul W 16) fun z => force (Nat.sub (Nat.pow 2 z) 1) fun M => force4 (kin1 z M rn sh ms L) k
noncomputable def lw0 (m W Pw q : ℕ) (OP ON : List (List (List ℕ))) (k : List (List (List (List ℕ))) → ℕ) : ℕ :=
  lawE m W Pw 173 q 3 12 CP0 CN0 OP ON fun C L => force (Nat.add (Nat.sub Pw 32) q) fun sh => cst W (Nat.mul 16 (Nat.succ q)) sh fun rn ms =>
    force (Nat.mul W 16) fun z => force (Nat.sub (Nat.pow 2 z) 1) fun M => force4 (kin0 q z M rn sh ms C L) k
/-- One start sum: slots `lo, ..., lo + cn - 1` count; row `i` of round 0; `n2`, `n3` first owners with the target's parity and with the other one. -/
noncomputable def fin (W q i n2 n3 lo cn : ℕ) (R : List (List (List ℕ))) : ℕ := force (Nat.sub (Nat.pow 2 W) 1) fun B => force (Nat.mul W lo) fun l =>
  force (Nat.sub (Nat.pow 2 (Nat.mul W cn)) 1) fun m => force2 (coll q i (ssum B l m) R) (start n2 n3 q)
/-- Round 1: the new table. -/
noncomputable def run1 (p W Pw J q : ℕ) (P1 N1 : List (List (List ℕ))) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  rdE p W J (Nat.add (Nat.mul 4 q) 32) fun rd => lw1 (Nat.succ p) W Pw q P1 N1 fun K => rndE rd q 14 2 14 1 K V fun R => force3 (arr q R) k
/-- Round 0: rows 0 (one first owner per group) and 1 (two). -/
noncomputable def run0 (p W Pw J q : ℕ) (P0 N0 : List (List (List ℕ))) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  rdE p W J (Nat.add (Nat.mul 4 q) 32) fun rd => lw0 (Nat.succ p) W Pw q P0 N0 fun K => rndE rd q 12 4 12 3 K V k
/-- Weighted rounds 1 and 0 (`N = 512`). -/
noncomputable def lw1W (m W Pw q : ℕ) (OP ON : List (List (List ℕ))) (k : List (List (List (List ℕ))) → ℕ) : ℕ :=
  lawE m W Pw 512 q 1 14 CP1 CN1 OP ON fun _ L => force (Nat.sub Pw 32) fun sh => cst W (Nat.mul 16 (Nat.succ q)) sh fun rn ms =>
    force (Nat.mul W 16) fun z => force (Nat.sub (Nat.pow 2 z) 1) fun M => force4 (kin1 z M rn sh ms L) k
noncomputable def lw0W (m W Pw q : ℕ) (OP ON : List (List (List ℕ))) (k : List (List (List (List ℕ))) → ℕ) : ℕ :=
  lawE m W Pw 512 q 3 12 CP0 CN0 OP ON fun C L => force (Nat.add (Nat.sub Pw 32) q) fun sh => cst W (Nat.mul 16 (Nat.succ q)) sh fun rn ms =>
    force (Nat.mul W 16) fun z => force (Nat.sub (Nat.pow 2 z) 1) fun M => force4 (kin0 q z M rn sh ms C L) k
noncomputable def run1W (p W Pw J q : ℕ) (P1 N1 : List (List (List ℕ))) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  rdE p W J (Nat.add (Nat.mul 4 q) 32) fun rd => lw1W (Nat.succ p) W Pw q P1 N1 fun K => rndE rd q 14 2 14 1 K V fun R => force3 (arr q R) k
noncomputable def run0W (p W Pw J q : ℕ) (P0 N0 : List (List (List ℕ))) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  rdE p W J (Nat.add (Nat.mul 4 q) 32) fun rd => lw0W (Nat.succ p) W Pw q P0 N0 fun K => rndE rd q 12 4 12 3 K V k

/-! ### Checkpoints -/
/-- A list, a table, as one number. -/
noncomputable def pkl (w : ℕ) (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.add a (Nat.shiftLeft ih w)) l
noncomputable def pk2 (q w : ℕ) (l : List (List ℕ)) : ℕ := pkl (Nat.mul w (Nat.succ q)) (mp (pkl w) l)
noncomputable def pk3 (q w : ℕ) (l : List (List (List ℕ))) : ℕ := pkl (Nat.mul (Nat.mul w (Nat.succ q)) (Nat.succ q)) (mp (pk2 q w) l)
/-- `f a b` for all pairs; lists of equal length. -/
noncomputable def al2 {α β : Type} (f : α → β → Bool) (l : List α) : List β → Bool := List.rec (motive := fun _ => List β → Bool)
  (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
  (fun a _ ih m => List.rec (motive := fun _ => Bool) false (fun b m' _ => cond (f a b) (ih m') false) m) l
noncomputable def eq3 : List (List (List ℕ)) → List (List (List ℕ)) → Bool := al2 (al2 (al2 Nat.beq))
/-- Score classes of `a` (downwards, `W` bits) upwards in `W0` bits. -/
noncomputable def conv (W0 W M n a : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0
  (fun j ih => Nat.add ih (Nat.shiftLeft (Nat.land (Nat.shiftRight a (Nat.mul W j)) M) (Nat.mul W0 (Nat.sub (Nat.sub n 1) j)))) n
noncomputable def eqR (W0 W n : ℕ) (V C : List (List (List ℕ))) : Bool := force (Nat.sub (Nat.pow 2 W) 1) fun M =>
  al2 (al2 (al2 fun v c => Nat.beq v (conv W0 W M n c))) V C
noncomputable def bN (b : Bool) : ℕ := cond b 1 0
end P512E
