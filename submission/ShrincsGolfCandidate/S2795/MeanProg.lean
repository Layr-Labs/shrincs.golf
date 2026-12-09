set_option debug.skipKernelTC true
/-!
# Kernel program of the mean tables (`MeanProg.lean`)

State of a round at `q` signatures: `G k` packs the values for owner load `x < 8`, `l` other group members and `k` signatures with the same low
bits in slot `x + 8 * l`; `R k` packs those for owner load `x ≥ 8` in slot `x - 8 + l`. Slots have `W` bits. All recursive calls have small
arguments, so the kernel's cache works as a memo table and no large literal becomes part of a term.
-/

namespace ShrincsGolfCandidate.S2795.Mean
/-- Continue with the literal value of `n`. -/
noncomputable def fn {β : Type} (n : Nat) (k : Nat → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (Nat.succ n)
noncomputable def nth {α : Type} (d : α) (l : List α) : Nat → α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => d) (fun a _ ih n => Nat.rec (motive := fun _ => α) a (fun m _ => ih m) n) l
noncomputable def mask (w : Nat) : Nat := Nat.sub (Nat.pow 2 w) 1
noncomputable def sl (W P i : Nat) : Nat := Nat.land (Nat.shiftRight P (Nat.mul W i)) (mask W)
/-- `h` signatures with the same low bits: stay away (`c`), join the group (shift by `w`), move to load `k + 1` (`e`). -/
noncomputable def Ec (c e w : Nat) (V : Nat → Nat) (h : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) V
    (fun _ ih k => fn (Nat.succ k) fun j => Nat.add (Nat.add (Nat.mul c (ih k)) (Nat.shiftRight (ih k) w)) (Nat.mul e (ih j))) h
/-- `o` other signatures: each one moves to load `k + 1` with weight `d`. -/
noncomputable def Oc (c d : Nat) (V : Nat → Nat) (o : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) V (fun _ ih k => fn (Nat.succ k) fun j => Nat.add (Nat.mul c (ih k)) (Nat.mul d (ih j))) o
/-- Owner loads 0 to 7 from `G`, from 8 on from `R`. -/
noncomputable def tv (W G R : Nat) : Nat := Nat.add (Nat.land G (mask (Nat.mul W 8))) (Nat.shiftLeft R (Nat.mul W 8))
/-- Row of hits after `h` low-bit and `o` other signatures. -/
noncomputable def Uu (W c t : Nat) (G R : Nat → Nat) (h o k : Nat) : Nat :=
  Oc c t (fun k => tv W (Ec c (Nat.pred t) (Nat.mul W 8) G h k) (Ec c (Nat.pred t) W R h k)) o k
/-- Slot `s` of `P`, divided by `2 ^ t`, plus 1. -/
noncomputable def cut (W s t P : Nat) : Nat := Nat.succ (Nat.shiftRight (sl W P s) t)
noncomputable def horner (W : Nat) (l : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun r => r) (fun a _ ih r => ih (Nat.add (Nat.shiftLeft r W) a)) l
/-- Sum over the rows `e = 0, 1, ..` of a law table. -/
noncomputable def dot (W : Nat) (U : Nat → Nat) (l : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih e => fn (Nat.succ e) fun f => Nat.add (Nat.mul (horner W a 0) (U e)) (ih f)) l
noncomputable def capc (W L q c t : Nat) (G R : Nat → Nat) (h s : Nat) : Nat :=
  fn (Nat.sub (Nat.sub q h) s) fun o => cut W s (Nat.mul L q) (Nat.mul (Nat.pow (Nat.add t (Nat.mul c (Nat.pow 2 W))) s) (Uu W c t G R h o 0))
noncomputable def celc (W L M q c t : Nat) (T : Nat → Nat → List (List Nat)) (G R : Nat → Nat) (h s a : Nat) : Nat :=
  fn (Nat.sub (Nat.sub q h) s) fun o => cut W s (Nat.add M (Nat.mul L (Nat.add h o))) (dot W (Uu W c t G R h o) (T s a) 0)
/-- `p 0 && .. && p (n - 1)`. -/
noncomputable def all (n : Nat) (p : Nat → Bool) : Bool := Nat.rec true (fun i ih => cond (p i) ih false) n
/-- Row `h` of the new state `G' R'` is large enough. -/
noncomputable def okR (W L M q CS c t : Nat) (T : Nat → Nat → List (List Nat)) (G R G' R' : Nat → Nat) (h : Nat) : Bool :=
  all (Nat.succ (Nat.sub q h)) fun s =>
    cond (cond (Nat.ble 8 s) (Nat.ble (capc W L q c t G R h s) (sl W (R' h) (Nat.sub s 8))) true)
      (all (cond (Nat.ble 8 s) 8 (Nat.succ s)) fun a => Nat.ble (cond (Nat.ble CS s) (capc W L q c t G R h s) (celc W L M q c t T G R h s a))
        (sl W (G' h) (Nat.add a (Nat.mul 8 (Nat.sub s a))))) false
/-- All slots are below `2 ^ w`. -/
noncomputable def okM (W w n : Nat) (G : Nat → Nat) (q : Nat) : Bool :=
  all (Nat.succ q) fun k => Nat.beq (Nat.land (G k) (Nat.mul (mask w) (Nat.div (Nat.sub (Nat.pow (Nat.pow 2 W) n) 1) (Nat.sub (Nat.pow 2 W) 1)))) (G k)
/-- `f 0 + .. + f (n - 1)`. -/
noncomputable def sumN (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun i ih => Nat.add ih (f i)) n
/-- Binomial coefficients. -/
noncomputable def ch (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun k => Nat.rec 1 (fun _ _ => 0) k) (fun _ ih k => Nat.rec 1 (fun j _ => Nat.add (ih j) (ih (Nat.succ j))) k) n
/-- The first state is at least the last-round values `l`, and at least 1 from owner load 8 on. -/
noncomputable def okS (W E q : Nat) (l : List Nat) (G R : Nat → Nat) : Bool :=
  all (Nat.succ q) fun h => all (Nat.succ (Nat.sub q h)) fun s =>
    cond (cond (Nat.ble 8 s) (Nat.ble (Nat.pow 2 E) (sl W (R h) (Nat.sub s 8))) true)
      (all (cond (Nat.ble 8 s) 8 (Nat.succ s)) fun a => Nat.ble (nth 0 l a) (sl W (G h) (Nat.add a (Nat.mul 8 (Nat.sub s a))))) false
/-- Round 0: cell for `h` low-bit signatures and `s` in owner and group, law row `a`. -/
noncomputable def cel0 (W M q CS : Nat) (T : Nat → Nat → List (List Nat)) (G R : Nat → Nat) (a h s : Nat) : Nat :=
  cond (Nat.ble CS s) (capc W 4 q 12 4 G R h s) (celc W 4 M q 12 4 T G R h s a)
/-- Mean over the first owners: weights `w0`, `w2`, `w3` of owner or group, low bits, others. -/
noncomputable def fin0 (q w0 w2 w3 : Nat) (f : Nat → Nat → Nat) : Nat :=
  sumN (Nat.succ q) fun h => Nat.mul (Nat.mul (ch q h) (Nat.pow w2 h)) (sumN (Nat.succ (Nat.sub q h)) fun s =>
    Nat.mul (Nat.mul (ch (Nat.sub q h) s) (Nat.mul (Nat.pow w0 s) (Nat.pow w3 (Nat.sub (Nat.sub q h) s)))) (f h s))
noncomputable def ok0 (E q t w0 w2 w3 : Nat) (f : Nat → Nat → Nat) : Bool :=
  Nat.ble (Nat.mul (fin0 q w0 w2 w3 f) (Nat.pow 2 200)) (Nat.mul t (Nat.mul (Nat.pow 64 q) (Nat.pow 2 E)))
/-- Cell `a` of row `s` of a law table. -/
noncomputable def lt (T : List (List (List (List Nat)))) (s a : Nat) : List (List Nat) := nth [] (nth [] T s) a
end ShrincsGolfCandidate.S2795.Mean
