-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKGen
/-! # Programs for rounds 0 and 1 of the pair table, part 2: one load (`PairKProg.lean`) -/
namespace P512K
open P512G
set_option exponentiation.threshold 100000

/-! ### Raised tables: proposed here, checked by `ckG`, `ckH`, `ckB`, `ckM` -/
def sc (f : ℕ → ℕ → ℕ) (l : List ℕ) : ℕ → List ℕ → List ℕ := List.rec (motive := fun _ => ℕ → List ℕ → List ℕ) (fun _ acc => acc) (fun a _ ih p acc => fN (f p a) fun n => ih n (n :: acc)) l
def sL (f : List ℕ → List ℕ → List ℕ) (l : T2) : List ℕ → T2 → T2 := List.rec (motive := fun _ => List ℕ → T2 → T2) (fun _ acc => acc) (fun a _ ih p acc => fL (f p a) fun n => ih n (n :: acc)) l
def rv (l : List ℕ) : List ℕ := sc (fun _ a => a) l 0 []
def zm (l : List ℕ) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => []) (fun a _ ih m => List.rec (motive := fun _ => List ℕ) (mx a 0 :: ih []) (fun b m _ => mx a b :: ih m) m) l
def hcl (kh : ℕ) (l : List ℕ) : List ℕ := sc (fun p a => mx a (cl (p *. 1024) kh)) (rv l) 0 []
def rz1 (kh kb : ℕ) (R : T2) : T2 := sL (fun p r => hcl kh (zm r (mp (fun a => cl (a *. 1024) kb) p))) (sL (fun p r => rv (sc mx (zm r p) 0 [])) R [] []) [] []
/-- Closed in the last index only; in both, and increasing. -/
def rzH (kh : ℕ) (T : T3) : T3 := mp (fun R => mp (fun r => hcl kh r) R) T
def rzY (kh kb : ℕ) (T : T3) : T3 := mp (fun R => rz1 kh kb (rz1 kh kb R)) T
/-- All `c + b + h ≤ q` with `c ≤ 8`. -/
def al3 (q : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool := al (fun c => al (fun b => al (fun h => f c b h) (List.range (Nat.succ (q -. c -. b)))) (List.range (Nat.succ (q -. c)))) (List.range (Nat.succ (mn q 8)))
/-- `f` gets the rows `b`, `b + 1` and `h`. -/
def alr (q : ℕ) (T : T3) (f : List ℕ → List ℕ → ℕ → Bool) : Bool := al (fun c => ev (get [] T c) fun R => al (fun b => ev (get [] R b) fun r => ev (get [] R (Nat.succ b)) fun r' => al (fun h => f r r' h) (List.range (q -. c -. b))) (List.range (Nat.succ (q -. c)))) (List.range (Nat.succ (mn q 8)))
def ckG (q : ℕ) (T T' : T3) : Bool := al (fun c => ev (get [] T c) fun R => ev (get [] T' c) fun R' => al (fun b => ev (get [] R b) fun r => ev (get [] R' b) fun r' => al (fun h => Nat.ble (get 0 r h) (get 0 r' h)) (List.range (Nat.succ (q -. c -. b)))) (List.range (Nat.succ (q -. c)))) (List.range (Nat.succ (mn q 8)))
def ckH (q kh : ℕ) (T : T3) : Bool := alr q T fun r _ h => Nat.ble (get 0 r (Nat.succ h) *. 1024) (kh *. get 0 r h)
def ckB (q kb : ℕ) (T : T3) : Bool := alr q T fun r r' h => Nat.ble (get 0 r' h *. 1024) (kb *. get 0 r h)
def ckM (q : ℕ) (T : T3) : Bool := alr q T fun r r' h => cond (Nat.ble (get 0 r h) (get 0 r (Nat.succ h))) (Nat.ble (get 0 r h) (get 0 r' h)) false
/-- All entries at most `m`. -/
def bd2 (m : ℕ) (T : T2) : Bool := al (bd m) T
def bd3 (m : ℕ) (T : T3) : Bool := al (bd2 m) T
def t3b (q : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : T3 := tab (Nat.succ (mn q 8)) fun c => tab (Nat.succ (q -. c)) fun b => tab (Nat.succ (q -. c -. b)) fun h => f c b h
/-- Read at `(a, b, h)`. -/
def rd3 (T : T3) (a b h : ℕ) : ℕ := g3 T (mn a 8) (a +. b -. mn a 8) h

/-! ### Means over the signatures outside the group -/
def pk0 (w : ℕ) (Rk : T2) (q x : ℕ) : ℕ := pk (2 ^. (29 *. w)) (tab (Nat.succ (q -. x)) fun j => get 0 (get [] Rk (mn x 8)) (x +. j -. mn x 8))
/-- `[x][O][H]`. -/
def bT (w A G M q : ℕ) (T : T3) : T3 := fN (2 ^. w) fun B => fLL (mp (fun R => mp (fun r => pkn B 29 r) R) T) fun Rk => fN (29 *. w) fun W => tab (Nat.succ q) fun x =>
  fL (its (stp w W 0 1 7) (q -. x) (pk0 w Rk q x)) fun LO => tab (Nat.succ (q -. x)) fun O =>
    fL (its (stp w W A A G) (q -. x -. O) (get 0 LO O)) fun LH => tab (Nat.succ (q -. x -. O)) fun H => cl (md w (get 0 LH H)) (M ^. H *. 8 ^. O)
/-- All `x` for one `(s, H)`. -/
def bv (q : ℕ) (T : T3) (s H : ℕ) : List ℕ := tab (Nat.succ s) fun x => g3 T x (q -. s -. H) H
def sH (q : ℕ) (f : ℕ → ℕ → ℕ) : T2 := tab (Nat.succ q) fun s => tab (Nat.succ (q -. s)) fun H => f s H
def rb (q : ℕ) (T : T3) : T2 := sH q fun s H => rk B7 (bv q T s H) 0
/-- Row of a local table times the means. -/
def dr (K R : T2) (c b H : ℕ) : ℕ := dt 144 (c +. b) (get 0 (get [] K c) b) (get 0 (get [] R (c +. b)) H)

/-! ### Merge families of round 2 -/
/-- `R` is the number of bits kept. -/
def mT (R N M : ℕ) : ℕ := md R (N *. M)
/-- Slot `k` of a series. -/
def sl (P k : ℕ) : ℕ := md w9 (sr P (w9 *. k))
/-- Rows `l[0], l[1], ...` with weights `w`: for each `y` the series `∑ l[j][y] w[j] X ^ j`, `n` terms. -/
def zh (a : ℕ) (r : List ℕ) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun s => mp (fun s => B9 *. s) s) (fun b _ ih s => List.rec (motive := fun _ => List ℕ) [] (fun c s _ => (b *. a +. B9 *. c) :: ih s) s) r
def hz (z : List ℕ) (n : ℕ) : T2 → List ℕ → List ℕ := Nat.rec (motive := fun _ => T2 → List ℕ → List ℕ) (fun _ _ => z) (fun _ ih l w => ev l fun l => ev w fun w => fL (ih (List.tail l) (List.tail w)) fun s => zh (get 0 w 0) (get [] l 0) s) n
def drp {α : Type} (k : ℕ) : List α → List α := Nat.rec (motive := fun _ => List α → List α) (fun l => l) (fun _ ih l => ih (List.tail l)) k
/-- `[x][y]`: rows `K[min x 8][x + j - min x 8]`. -/
def qT (q : ℕ) (K : T3) (w : List ℕ) : T2 := fL (tab (Nat.succ q) fun _ => 0) fun z => tab (Nat.succ q) fun x => fL (hz z (Nat.succ (q -. x)) (drp (x -. mn x 8) (get [] K (mn x 8))) w) fun l => l
/-- The table of round 2 with the weight `e0` of the other hits. -/
def kE (q : ℕ) (K1 : T3) (p : List ℕ) : T3 := tab (Nat.succ (mn q 8)) fun c => ev (get [] K1 c) fun R => tab (Nat.succ (q -. c)) fun b => ev (get [] R b) fun r => tab (Nat.succ (c +. b)) fun y => get 0 r y *. get 0 p (c +. b -. y)
def eL (q n d : ℕ) : List ℕ := tab (Nat.succ q) fun i => cl (n ^. i *. 2 ^. 56) (d ^. i *. fct i)
/-- `∑ y, E[y][y'] P[y]`. -/
def eS (q : ℕ) (E : T2) (P : List ℕ) : List ℕ := tab (Nat.succ q) fun y' => an (fun y => get 0 (get [] E y) y' *. get 0 P y) (List.range (Nat.succ (q -. y'))) 0
def mS (q R : ℕ) (P P' : List ℕ) : ℕ := an (fun y => mT R (get 0 P y) (get 0 P' y)) (List.range (Nat.succ q)) 0
def fF2 (q : ℕ) (E Q : T2) (ex : ℕ) : T3 := fN (w9 *. Nat.succ q) fun R => fLL (mp (eS q E) Q) fun Qt => tab (Nat.succ q) fun x => tab (Nat.succ (q -. x)) fun z => fN (mT R (mS q R (get [] Qt x) (get [] Q z)) ex) fun P =>
  tab (Nat.succ (q -. x -. z)) fun H => cl (sl P H *. fct H) (2 ^. (220 +. 4 *. H))
def pwL (q n d : ℕ) : List ℕ := tab (Nat.succ q) fun k => cl (n ^. k *. 2 ^. 60) (d ^. k)

/-! ### The 15 other leaves of one group, scale `2 ^ (eD + 40)` -/
/-- `F1`, `F2`: families with powers of `u` and of the weight of the other signatures, scale `2 ^ e1`, `2 ^ e2`. -/
def dL (q eW eG eD : ℕ) (W G F1 F2 : T3) (u1 c1 u2 c2 : List ℕ) (e1 e2 s H : ℕ) : List ℕ :=
  fL (bv q W s H) fun w => fL (bv q G s H) fun g => fN (get 0 c1 (q -. s -. H)) fun c1 => fN (get 0 c2 (q -. s -. H)) fun c2 => fN (2 ^. eD) fun D => fN (2 ^. (2 *. eW)) fun DW => fN (2 ^. (2 *. eG)) fun DG => fN (2 ^. e1) fun D1 => fN (2 ^. e2) fun D2 =>
  mp (fun t => (fun x z => cl (get 0 w x *. get 0 w z *. D) DW +. cl (get 0 g x *. get 0 g z *. D) DG +. cl (g3 F1 x z H *. get 0 u1 (s -. x -. z) *. c1 *. D) D1 +. cl (g3 F2 x z H *. get 0 u2 (s -. x -. z) *. c2 *. D) D2) t.1 t.2) (ix s)
/-- Leaf `l + 8`: one number for each `(c, b)` and family; then the powers. -/
def e8 (q : ℕ) (E : T2) : List ℕ := tab (Nat.succ q) fun s => rk B7 (mp (fun t => cl (get 0 (get [] E t.1) t.2) (2 ^. 48)) (ix s)) 0
def ln (s : ℕ) : ℕ := Nat.succ s *. (s +. 2) /. 2 -. 1
def t8 (q : ℕ) (T : T2) (E : List ℕ) : T2 := tab (Nat.succ (mn q 8)) fun c => tab (Nat.succ (q -. c)) fun b => dt 144 (ln (c +. b)) (get 0 (get [] T c) b) (get 0 E (c +. b))
def k8 (q eD : ℕ) (T1 T2' : T2) (A1 B1 A2 B2 : List ℕ) (h1 h2 c b H : ℕ) : ℕ :=
  cl (get 0 (get [] T1 c) b *. get 0 A1 H *. get 0 B1 (q -. (c +. b) -. H) *. 2 ^. eD) (2 ^. (h1 +. 120)) +. cl (get 0 (get [] T2' c) b *. get 0 A2 H *. get 0 B2 (q -. (c +. b) -. H) *. 2 ^. eD) (2 ^. (h2 +. 120))
def d14 (T : T2) (D : T2) (c b H : ℕ) : ℕ := dt 144 (ln (c +. b)) (get 0 (get [] T c) b) (get 0 (get [] D (c +. b)) H)

/-! ### Two owners of one group -/
/-- `p θ + r / θ` with `θ = 2 ^ i / 2 ^ j` near `sqrt (r0 / p0)`. -/
def lg (p r : ℕ) : ℕ := (Nat.log2 r -. Nat.log2 p) /. 2
def hm (p0 r0 p r eD eV : ℕ) : ℕ := (fun i j => cl ((p *. 2 ^. (2 *. i) +. r *. 2 ^. (2 *. j)) *. 2 ^. eV) (2 ^. (i +. j +. 1 +. eD))) (lg p0 r0) (lg r0 p0)
/-- `[a][a'][c][H]`, scale `2 ^ (eV + 40)`. -/
def uT (q eD eV : ℕ) (J : T3) (X : T2) (D D8 : T3) : List T3 := tab (Nat.succ (mn q 8)) fun a => tab (Nat.succ (mn (q -. a) 8)) fun a' => tab (Nat.succ (q -. a -. a')) fun c => (fun p r p' r' jr => hcl 1229 (tab (Nat.succ (q -. a -. a' -. c)) fun H =>
  dt 144 (a +. a' +. c) jr (get 0 (get [] X (a +. a' +. c)) H) +. hm (get 0 p 0) (get 0 r 0) (get 0 p H) (get 0 r H) eD eV +. hm (get 0 p' 0) (get 0 r' 0) (get 0 p' H) (get 0 r' H) eD eV))
  (get [] (get [] D a) (a' +. c)) (get [] (get [] D a') (a +. c)) (get [] (get [] D8 a) (a' +. c)) (get [] (get [] D8 a') (a +. c)) (get 0 (get [] (get [] J a) a') c)

/-! ### Roots -/
def nw (v x : ℕ) : ℕ := (x +. v /. x) /. 2 +. 1
def rt (v : ℕ) : ℕ := fN (2 ^. (Nat.log2 v /. 2 +. 1)) fun x => fN (nw v x) fun x => fN (nw v x) fun x => fN (nw v x) fun x => fN (nw v x) fun x => fN (nw v x) fun x => cond (Nat.ble v (x *. x)) x (v +. 1)
/-- Six classes of leaves, scale `2 ^ eY`. -/
def pR (q : ℕ) (K : List (ℕ × T2)) (R : T2) : T3 := t3b q fun c b H => fN (an (fun t => fN (dr t.2 R c b H) fun d => t.1 *. (d *. d)) K 0) fun v => cl (rt v) (2 ^. 40)
end P512K
