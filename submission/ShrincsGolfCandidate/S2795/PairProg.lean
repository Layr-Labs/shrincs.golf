-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.M167_2832.SplitProg
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512
open ShrincsGolfCandidate.M167_2832.SplitFast ShrincsGolfCandidate.M167_2832.SplitRun
noncomputable def dt (l : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun a _ ih m => List.rec (motive := fun _ => ℕ) 0 (fun b m' _ => Nat.add (Nat.mul a b) (ih m')) m) l
noncomputable def tl {α : Type} (l : List α) : List α := List.rec [] (fun _ t _ => t) l
/-- `l`, `tl l`, ... (`n` entries), where `tl` acts on the rows. -/
noncomputable def tails {α : Type} (n : ℕ) : List α → List (List α) :=
  Nat.rec (motive := fun _ => List α → List (List α)) (fun _ => []) (fun _ ih l => l :: ih (tl l)) n
/-- First `n` entries. -/
noncomputable def tk {α : Type} (n : ℕ) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α) (fun _ => [])
    (fun _ ih l => List.rec (motive := fun _ => List α) [] (fun a t _ => a :: ih t) l) n
noncomputable def app {α : Type} (l m : List α) : List α := List.rec m (fun a _ ih => a :: ih) l
noncomputable def dp {α : Type} (n : ℕ) (l : List α) : List α := Nat.rec l (fun _ t => tl t) n
/-- Layer `o`: entry `[x][j]` for `x ≤ 8`. `V[c][b][h]`. -/
noncomputable def lay (q : ℕ) (bins : List (List ℕ)) (V : List (List (List ℕ))) (o : ℕ) : List (List ℕ) :=
  mp (fun x => mp (fun row => dt (nth [] bins o) row) (tk (Nat.succ (Nat.sub (Nat.sub q x) o)) (nth [] V x)))
    (List.range (cond (Nat.ble (Nat.sub q o) 8) (Nat.succ (Nat.sub q o)) 9))
/-- Rows `x ≥ 8` are tails of row 8. -/
noncomputable def ext (q o : ℕ) (l : List (List ℕ)) : List (List ℕ) :=
  cond (Nat.ble (Nat.sub q o) 8) l (app (tk 8 l) (tails (Nat.sub (Nat.sub q o) 7) (nth [] l 8)))
noncomputable def cell (bins : List (List ℕ)) (rd : ℕ → ℕ) (K : List (List ℕ)) (s h : ℕ) (L : List (List ℕ)) : (List ℕ → ℕ) → ℕ :=
  fun k => force1 (mp (fun l => dt (nth [] bins h) l) (tk (Nat.succ s) L)) fun t => force1 (mp (fun r => rd (dt r t)) K) k
/-- Evaluate `F a` for every entry, then go on with the list of results. -/
noncomputable def mapF {α γ : Type} (F : α → (γ → ℕ) → ℕ) (l : List α) : (List γ → ℕ) → ℕ :=
  List.rec (motive := fun _ => (List γ → ℕ) → ℕ) (fun k => k []) (fun a _ ih k => F a fun c => ih fun t => k (c :: t)) l
noncomputable def rnd (q : ℕ) (bins : List (List ℕ)) (rd : ℕ → ℕ) (K V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  force3 (mp (lay q bins V) (List.range (Nat.succ q))) fun L =>
  mapF (fun s k1 => mapF (fun h k2 => cell bins rd (nth [] K s) s h (ext q (Nat.sub (Nat.sub q s) h) (nth [] L (Nat.sub (Nat.sub q s) h)))
      fun r => k2 r) (List.range (Nat.succ (Nat.sub q s))) k1) (List.range (Nat.succ q)) fun W =>
  force3 (mp (fun c => mp (mp fun r => nth 0 r c) (dp c W)) (List.range 9)) k
noncomputable def sum3 (l : List (List (List ℕ))) : ℕ :=
  List.rec 0 (fun a _ ih => List.rec ih (fun b _ ih => List.rec ih (fun c _ ih => Nat.add c ih) b) a) l
noncomputable def rdA (X rn sh ms z : ℕ) : ℕ := Nat.land (Nat.div (Nat.add (Nat.mod z X) rn) sh) ms
noncomputable def rdB (X B rn sh ms z : ℕ) : ℕ :=
  Nat.land (Nat.div (Nat.add (Nat.add (Nat.mod z X) (Nat.mul X (Nat.mod (Nat.div z X) B))) rn) sh) ms
noncomputable def ones (W n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)
noncomputable def binL (q : ℕ) : List (List ℕ) :=
  mp (fun o => mp (fun k => Nat.mul (Nat.choose o k) (Nat.pow 7 (Nat.sub o k))) (List.range (Nat.succ o))) (List.range (Nat.succ q))
noncomputable def init (q : ℕ) (T : List ℕ) : List (List (List ℕ)) :=
  mp (fun c => mp (fun b => List.replicate (Nat.succ (Nat.sub (Nat.sub q c) b)) (nth 0 T (cond (Nat.ble c 7) c 8)))
    (List.range (Nat.succ (Nat.sub q c)))) (List.range 9)
noncomputable def iter (q : ℕ) (bins : List (List ℕ)) (rd : ℕ → ℕ) (K : List (List (List ℕ))) (n : ℕ) : List (List (List ℕ)) → ℕ :=
  Nat.rec (motive := fun _ => List (List (List ℕ)) → ℕ) sum3 (fun _ ih V => rnd q bins rd K V ih) n
noncomputable def run (p W J q n : ℕ) (T : List ℕ) (K : List (List (List ℕ))) : ℕ :=
  force (Nat.pow 2 (Nat.mul W J)) fun X => force (Nat.pow 2 (Nat.add (Nat.mul 3 q) 24)) fun sh =>
  force (Nat.mul (ones W (Nat.add J p)) (Nat.sub sh 1)) fun rn =>
  force (Nat.mul (ones W (Nat.add J p)) (Nat.sub (Nat.pow 2 (Nat.sub W (Nat.add (Nat.mul 3 q) 24))) 1)) fun ms =>
  force (Nat.sub (Nat.pow 2 W) 1) fun B => force2 (binL q) fun bins => force3 (init q T) fun V =>
  iter q bins (Nat.rec (rdA X rn sh ms) (fun _ _ => rdB X B rn sh ms) p) K n V
end P512
