-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKPk
/-! # Programs for rounds 0 and 1 of the pair table, part 1: tools and local tables (`PairKGen.lean`)

Tables with three indices are read at `[min a 8][a + b - min a 8]`, as in `tabQ`. -/
namespace P512K
open P512G
set_option exponentiation.threshold 100000
infixl:65 " +. " => Nat.add
infixl:65 " -. " => Nat.sub
infixl:70 " *. " => Nat.mul
infixl:70 " /. " => Nat.div
infixl:70 " %. " => Nat.mod
infixr:75 " ^. " => Nat.pow
abbrev T2 := List (List ℕ)
abbrev T3 := List (List (List ℕ))
/-- Slots of scalar products; of series. -/
def B7 : ℕ := 2 ^ 144
def w9 : ℕ := 640
def B9 : ℕ := 2 ^ 640
/-- `n / d` rounded up. -/
def cl (n d : ℕ) : ℕ := (n +. (d -. 1)) /. d
/-- From scale `2 ^ e` to scale `2 ^ e'`. -/
def rs (e e' n : ℕ) : ℕ := cl (n *. 2 ^. e') (2 ^. e)
def mn (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def mx (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def fct : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1 fun n ih => Nat.succ n *. ih
/-- Binomial numbers, row by row. -/
def pas : ℕ → T2 := Nat.rec (motive := fun _ => T2) [[1]] fun n ih => fL (get [] ih 0) fun r => (tab (Nat.succ (Nat.succ n)) fun i => Nat.rec (motive := fun _ => ℕ) 1 (fun j _ => get 0 r j +. get 0 r (Nat.succ j)) i) :: ih
/-- Pairs `x + z ≤ s`. -/
def ix (s : ℕ) : List (ℕ × ℕ) := fm (fun x => mp (fun z => (x, z)) (List.range (Nat.succ (s -. x)))) (List.range (Nat.succ s))
def fL4 {β : Type} (l : List T3) : (List T3 → β) → β :=
  List.rec (motive := fun _ => (List T3 → β) → β) (fun k => k []) (fun a _ ih k => fL3 a fun a => ih fun l => k (a :: l)) l
def g3 (T : T3) (c b h : ℕ) : ℕ := get 0 (get [] (get [] T c) b) h

/-! ### Round 1 -/
/-- One leaf: `x` in slot `x` of row `[c][b]`. -/
def r3 (T : T2) : T2 := tab 9 fun c => tab (29 -. c) fun b => pk B7 (tab (Nat.succ (c +. b)) fun x => rd 8 P64 T c b x)
/-- Two leaves, weighted sum of tables. -/
def rI (Ts : List (ℕ × T2)) (c b x z : ℕ) : ℕ := an (fun t => t.1 *. rd 8 P64 t.2 c b (29 *. x +. z)) Ts 0
def r4 (Ts : List (ℕ × T2)) : T2 := tab 9 fun c => tab (29 -. c) fun b => pk B7 (mp (fun t => rI Ts c b t.1 t.2) (ix (c +. b)))
def jI (T : T3) (Tb : T2) (a a' c x : ℕ) : ℕ :=
  if a < 8 ∧ a' < 8 ∧ c < 29 then get 0 (get [] (get [] T (max a a')) (min a a')) c / P64 ^ x % P64 else if a ≤ a' then rd 8 P64 Tb a (a' + c) x else rd 8 P64 Tb a' (a + c) x
def rJ (T : T3) (Tb : T2) : T3 := tab 9 fun a => tab 9 fun a' => tab (29 -. (a +. a')) fun c => pk B7 (tab (Nat.succ (a +. a' +. c)) fun x => jI T Tb a a' c x)
/-- Middle rounds: hits at one leaf. -/
def rK (KT : T3) : T3 := tab 9 fun c => tab (29 -. c) fun b => tab (Nat.succ (c +. b)) fun x => an (fun y => get 0 (get [] (get [] KT (c +. b)) x) y /. (2 ^. 128) ^. (3 *. (mn (c +. b) 8 -. c)) %. 2 ^. 128) (List.range (Nat.succ (c +. b -. x))) 0
/-- Row 0 raised: one more signature of the group costs at most `k / 1024`. -/
def rHz (k : ℕ) (T : T2) : ℕ → T2 := Nat.rec (motive := fun _ => T2) [tab 29 fun y => rd 8 P64 T 0 28 y]
  fun n ih => fL (get [] ih 0) fun r => (tab 29 fun y => mx (cond (Nat.ble y (27 -. n)) (rd 8 P64 T 0 (27 -. n) y) 0) (cl (get 0 r y *. 1024) k)) :: ih
def rH (k : ℕ) (T : T2) : T3 := tab 9 fun c => Nat.rec (motive := fun _ => T2) (rHz k T 28) (fun c' _ => tab (28 -. c') fun b => tab 29 fun y => cond (Nat.ble y (c' +. 1 +. b)) (rd 8 P64 T (c' +. 1) b y) 0) c

/-! ### Round 0: series in the number `N` of signatures of one group, scale `2 ^ 56` -/
/-- `x` hits; the signatures fall to `g` owners. -/
def lI (T : T2) (g N x : ℕ) : ℕ := an (fun m => get 0 (get [] (pas 28) (28 -. N)) m *. ((g -. 1) ^. (N -. m)) *. rd 10 P64 T m (N -. m) x) (List.range (Nat.succ N)) 0
def aG (T : T2) (g : ℕ) : List ℕ := tab 29 fun x => pk B9 (tab 29 fun N => cond (Nat.ble x N) (cl (lI T g N x *. 2 ^. 16) (g ^. N *. fct N)) 0)
def aJ (T : T3) (Tb : T2) : List ℕ := tab 29 fun x => pk B9 (tab 29 fun N => cond (Nat.ble x N)
  (cl (an (fun m => get 0 (get [] (pas 28) (28 -. N)) m *. (if m < 8 ∧ N - m < 8 ∧ 0 < 1 then get 0 (get [] (get [] T (max m (N - m))) (min m (N - m))) 0 / P64 ^ x % P64 else if m ≤ N - m then rd 8 P64 Tb m (N - m + 0) x else rd 8 P64 Tb (N - m) (m + 0) x)) (List.range (Nat.succ N)) 0 *. 2 ^. 16) (2 ^. N *. fct N)) 0)
/-- Two leaves. -/
def sI (Ts : List (ℕ × T2)) (N x z : ℕ) : ℕ := an (fun t => t.1 *. rd 10 P64 t.2 N 0 (29 *. x +. z)) Ts 0
def tG (Ts : List (ℕ × T2)) : T2 := tab 29 fun x => tab (29 -. x) fun z => pk B9 (tab 29 fun N => cond (Nat.ble (x +. z) N) (cl (sI Ts N x z *. 2 ^. 16) (fct N)) 0)
def pG (Ts : List (ℕ × T2)) : T2 := tab 29 fun N => tab (Nat.succ N) fun x => pk B7 (tab (Nat.succ N) fun z => cond (Nat.ble (x +. z) N) (sI Ts N x z) 0)
end P512K
