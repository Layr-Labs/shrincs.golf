-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKProg
/-! # Programs for rounds 0 and 1 of the pair table, part 3: round 0 (`PairKPrg2.lean`)

Each part returns the coefficient of `X ^ q`, times a power of two. `go` pairs of groups; weights over 16, the factor `1 / (2 go)` for each signature is left out. -/
namespace P512K
open P512G
set_option exponentiation.threshold 100000
/-- `α ^ j η ^ k / (j! k!)` with `α = a / 16`, `η = h / 16`. -/
def w2 (q a h : ℕ) : T2 := tab (Nat.succ q) fun j => tab (Nat.succ (q -. j)) fun k => cl (a ^. j *. h ^. k *. 2 ^. 56) (16 ^. (j +. k) *. (fct j *. fct k))
def tp (q N : ℕ) : ℕ := sr N (w9 *. q)
/-- Same first owner and leaf (or same group and leaf). -/
def gM (q : ℕ) (w : T2) (M : T3) (x : ℕ) : List ℕ := tab (Nat.succ q) fun s => cond (Nat.ble (x +. s) q) (an (fun j => get 0 (get [] w j) (s -. j) *. rd3 M x j (s -. j)) (List.range (Nat.succ s)) 0) 0
def mP (q R e : ℕ) (A : List ℕ) (G : T2) : ℕ := tp q (mT R (an (fun x => mT R (get 0 A x) (pk B9 (get [] G x))) (List.range (Nat.succ q)) 0) e)
/-- Same leaf, other group, same parity. -/
def gU (q : ℕ) (w : T2) (U : List T3) (x z : ℕ) : List ℕ := fN (mn x 8) fun cx => fN (mn z 8) fun cz => (fun R => tab (Nat.succ q) fun s => cond (Nat.ble (x +. z +. s) q) (an (fun j => get 0 (get [] w j) (s -. j) *. get 0 (get [] R (x +. z +. j -. cx -. cz)) (s -. j)) (List.range (Nat.succ s)) 0) 0) (get [] (get [] U cx) cz)
def uP (q R e : ℕ) (A : List ℕ) (G : T3) : ℕ := tp q (mT R (an (fun x => an (fun z => mT R (mT R (get 0 A x) (get 0 A z)) (pk B9 (get [] (get [] G x) z))) (List.range (Nat.succ (q -. x))) 0) (List.range (Nat.succ q)) 0) e)
/-- Two groups. -/
def pyL (q R : ℕ) (A : List ℕ) (Q : T2) : List ℕ := tab (Nat.succ q) fun y => an (fun x => mT R (get 0 A x) (get 0 (get [] Q x) y)) (List.range (Nat.succ q)) 0
def fP (q R e : ℕ) (E : T2) (A : List ℕ) (Q : T2) : ℕ := fL (pyL q R A Q) fun P => fL (eS q E P) fun P' => tp q (mT R (mS q R P' P) e)
/-- One group, two leaves. -/
def fS (q R e : ℕ) (E : T2) (T : T2) (Q : T2) : ℕ := fLL (mp (eS q E) Q) fun Qt => tp q (mT R (an (fun x => (fun a t => an (fun z => mT R (get 0 t z) (md R (mS q R a (get [] Q z)))) (List.range (Nat.succ (q -. x))) 0) (get [] Qt x) (get [] T x)) (List.range (Nat.succ q)) 0) e)
/-- Product tables: mean of `P[x]` over `r` draws from `m` cells (`b` count as `b`, `h` as `h`), `[x][r][c]`; `c` more count as `h`. -/
def vT (w b h m q : ℕ) (T : T3) : T3 := fN (2 ^. w) fun B => fLL (mp (fun R => mp (fun r => pkn B 29 r) R) T) fun Rk => fN (29 *. w) fun W => tab (Nat.succ q) fun x =>
  fL (its (stp w W b h (m -. b -. h)) (q -. x) (pk0 w Rk q x)) fun L => tab (Nat.succ (q -. x)) fun r => fN (get 0 L r) fun N => fN (m ^. r) fun D => tab (Nat.succ (q -. x -. r)) fun c => cl (md w (sr N (w *. c))) D
/-- The same with `c = 0` only. -/
def vT0 (w b h m q : ℕ) (T : T3) : T3 := fN (2 ^. w) fun B => fLL (mp (fun R => mp (fun r => pkn B 29 r) R) T) fun Rk => fN (29 *. w) fun W => tab (Nat.succ q) fun x =>
  fL (its (stp w W b h (m -. b -. h)) (q -. x) (pk0 w Rk q x)) fun L => tab (Nat.succ (q -. x)) fun r => [cl (md w (get 0 L r)) (m ^. r)]
/-- Sum over `r + c ≤ q` (`c ≤ C`), `N = q - r - c`. -/
def rcS (q C : ℕ) (w : T2) (f : ℕ → ℕ → ℕ → ℕ) : ℕ := an (fun r => an (fun c => get 0 (get [] w r) c *. f r c (q -. r -. c)) (List.range (Nat.succ (mn C (q -. r)))) 0) (List.range (Nat.succ q)) 0
def pP (q C : ℕ) (w : T2) (V : T3) (A : List ℕ) : ℕ := rcS q C w fun r c N => fN (an (fun x => g3 V x r c *. get 0 A x) (List.range (Nat.succ N)) 0) fun S => sl (S *. S) N
def pS (q C : ℕ) (w : T2) (V : T3) (T : T2) : ℕ := rcS q C w fun r c N => fL (tab (Nat.succ N) fun x => g3 V x r c) fun v => fN (rk B7 v 0) fun v' =>
  cl (an (fun x => get 0 v x *. dt 144 N (get 0 (get [] T N) x) v') (List.range (Nat.succ N)) 0) (fct N)
end P512K
