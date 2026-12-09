import Mathlib.Data.Nat.Choose.Basic
import ShrincsGolfCandidate.M167_2832.SplitData

/-!
# Heavy-path split: the path DP as a program (`SplitProg.lean`)

`dpq` evaluates the packed DP on lists; `SplitFast.lean` and `SplitRun.lean` prove that it bounds the mean split cost.
`force`, `force1`, `force2` make the kernel evaluate a value before it is used; they return their argument unchanged.
This file has few imports, so that the kernel runs on it need little memory.
-/

set_option exponentiation.threshold 3000

namespace ShrincsGolfCandidate.M167_2832.SplitDP

/-- Division rounded up. -/
def cd (a k : ℕ) : ℕ := (a + (2 ^ k - 1)) / 2 ^ k

end ShrincsGolfCandidate.M167_2832.SplitDP

namespace ShrincsGolfCandidate.M167_2832.SplitFast

open SplitDP

noncomputable def force {β : Type} (n : ℕ) (k : ℕ → β) : β :=
  Bool.rec (motive := fun _ => β) (k n) (k n) (Nat.ble n 0)

noncomputable def forceL {α β : Type} (F : α → (α → β) → β) (l : List α) : (List α → β) → β :=
  List.rec (motive := fun _ => (List α → β) → β) (fun k => k [])
    (fun a _ ih k => F a fun a' => ih fun l' => k (a' :: l')) l

noncomputable def force1 {β : Type} : List ℕ → (List ℕ → β) → β := forceL force
noncomputable def force2 {β : Type} : List (List ℕ) → (List (List ℕ) → β) → β := forceL force1

noncomputable def nth {α : Type} (d : α) (l : List α) : ℕ → α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d)
    (fun a _ ih n => Nat.rec (motive := fun _ => α) a (fun m _ => ih m) n) l

noncomputable def mp {α β : Type} (f : α → β) (l : List α) : List β := List.rec [] (fun a _ ih => f a :: ih) l

/-- `acc + ∑ l i * m i`. -/
noncomputable def dot (l : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ s => s)
    (fun a _ ih m s => List.rec (motive := fun _ => ℕ) s
      (fun b m' _ => force (Nat.add s (Nat.mul a b)) fun s' => ih m' s') m) l

noncomputable def zip15 (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun a _ ih m => List.rec (motive := fun _ => List ℕ) [] (fun b m' _ => Nat.add a (Nat.mul 15 b) :: ih m') m) l

/-- Next layer of the binomial sums. -/
noncomputable def layer (l : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun a t ih =>
    List.rec (motive := fun _ => List (List ℕ)) [] (fun b _ _ => zip15 b a :: ih) t) l

/-- Entry `min j 7` of row `j`. -/
noncomputable def pick (l : List (List ℕ)) : List ℕ := List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
  (fun a _ ih j => nth 0 a (cond (Nat.ble j 7) j 7) :: ih (Nat.succ j)) l 0

/-- Packed list. -/
noncomputable def packL (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.add a (Nat.mul (Nat.pow 2 320) ih)) l

/-- Constants of the rounding step. -/
structure Cst where
  (sh rn ms lw lo ex rx mx : ℕ)

/-- `rdS` with the constants computed once. -/
noncomputable def rdF (c : Cst) (s d : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.div (Nat.add (Nat.mod (Nat.div s c.lo) c.lw) c.rn) c.sh) c.ms)
    (Nat.mul c.lw (Nat.land (Nat.div (Nat.add (Nat.mul c.ex d) c.rx) (Nat.pow 2 32)) c.mx))

noncomputable def rowD (q : ℕ) (K2 : List (List (List ℕ))) (z : ℕ) (pd : List ℕ) : List ℕ :=
  mp (fun m => cond (Nat.ble m z) (cd (dot (nth [] (nth [] K2 z) m) pd 0) (256 + 4 * (q - z))) 0) (List.range 8)

noncomputable def rowX (c : Cst) (K : List (List (List ℕ))) (z : ℕ) (px rdd : List ℕ) : List ℕ :=
  mp (fun m => cond (Nat.ble m z) (rdF c (dot (nth [] (nth [] K z) m) px 0) (nth 0 rdd m)) 0) (List.range 8)

/-- Rows `n - 1` down to 0 of the next state. -/
noncomputable def loop (c : Cst) (q : ℕ) (K K2 : List (List (List ℕ))) (k : List (List ℕ) → List (List ℕ) → ℕ) (n : ℕ) :
    List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) → ℕ :=
  Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) → ℕ)
    (fun _ _ ox od => k ox od)
    (fun z ih L M ox od => force1 (pick L) fun px => force1 (pick M) fun pd =>
      force1 (rowD q K2 z pd) fun rdd => force1 (rowX c K z px rdd) fun rx =>
      force2 (layer L) fun L' => force2 (layer M) fun M' => ih L' M' (rx :: ox) (rdd :: od)) n

/-- `n` rounds with the same tables. -/
noncomputable def iter (c : Cst) (q : ℕ) (K K2 : List (List (List ℕ))) (k : List (List ℕ) → List (List ℕ) → ℕ) (n : ℕ) :
    List (List ℕ) → List (List ℕ) → ℕ :=
  Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ) → ℕ) k
    (fun _ ih X D => loop c q K K2 ih (Nat.succ q) X D [] []) n

noncomputable def fin (q : ℕ) (bin : List ℕ) (X : List (List ℕ)) : ℕ :=
  cd (dot bin (mp (fun x => Nat.mod x (Nat.pow 2 320)) (pick X)) 0) (4 * q)

/-- Ten middle rounds, then round 0, then the start nibble. -/
noncomputable def runF (c : Cst) (q : ℕ) (KM K0 K2M K20 : List (List (List ℕ))) (bin : List ℕ) (X D : List (List ℕ)) : ℕ :=
  iter c q KM K2M (iter c q K0 K20 (fun X _ => fin q bin X) 1) 10 X D

end ShrincsGolfCandidate.M167_2832.SplitFast

namespace ShrincsGolfCandidate.M167_2832.SplitRunBase

open SplitFast SplitDP SplitData

/-- Constants of the rounding step at load `q`. -/
noncomputable def cst (q : ℕ) : Cst where
  sh := Nat.pow 2 (77 + 4 * q)
  rn := packL (mp (fun _ => Nat.sub (Nat.pow 2 (77 + 4 * q)) 1) (List.range 480))
  ms := packL (mp (fun _ => Nat.sub (Nat.pow 2 (320 - (77 + 4 * q))) 1) (List.range 480))
  lw := Nat.pow (Nat.pow 2 320) 480
  lo := Nat.pow (Nat.pow 2 320) 220
  ex := packL (List.drop 480 eL)
  rx := packL (mp (fun _ => Nat.sub (Nat.pow 2 32) 1) (List.range 220))
  mx := packL (mp (fun _ => Nat.sub (Nat.pow 2 288) 1) (List.range 220))

noncomputable def bin (q : ℕ) : List ℕ := mp (fun n => Nat.mul (Nat.choose q n) (Nat.pow 15 (Nat.sub q n))) (List.range (Nat.succ q))

end ShrincsGolfCandidate.M167_2832.SplitRunBase

namespace ShrincsGolfCandidate.M167_2832.SplitRun

open SplitFast SplitDP SplitData SplitRunBase

noncomputable def force3 {β : Type} : List (List (List ℕ)) → (List (List (List ℕ)) → β) → β := forceL force2

/-- The bucket law up to load `q` with the row `m = 7`. -/
noncomputable def ful (q : ℕ) (T : List (List (List ℕ))) : List (List (List ℕ)) :=
  mp (fun z => mp (fun m => cond (Nat.beq m 7)
      (mp (fun j => Nat.mul (Nat.mul (Nat.choose z j) (Nat.pow 15 (Nat.sub z j)))
        (Nat.mul (Nat.pow 2 77) (Nat.pow (Nat.pow 2 320) 220))) (List.range (Nat.succ z)))
      (mp (fun j => nth 0 (nth [] (nth [] T z) m) j) (List.range (Nat.succ z))))
    (List.range (cond (Nat.ble z 7) (Nat.succ z) 8))) (List.range (Nat.succ q))

noncomputable def forceC {β : Type} (c : Cst) (k : Cst → β) : β :=
  force c.sh fun a => force c.rn fun b => force c.ms fun d => force c.lw fun e => force c.lo fun f =>
    force c.ex fun g => force c.rx fun h => force c.mx fun i => k ⟨a, b, d, e, f, g, h, i⟩

/-- `cd (tvL1_256 m) 96` for `m < 8`. -/
def t1 : List ℕ := [0, 3250333612685838322878830938238498689496645632, 113197876201547715198185155986278054653549608960,
  294617245982979347366530223936833778467672686592, 454409527105590796159563224778357605137442144256,
  586661510747577807895177194986499619412594655232, 694962771564248998605051244767933067799958650880,
  1461501637330902918203684832716283019655932542976]
/-- `tvL2_256 m` for `m < 8`. -/
def t2 : List ℕ := [0, 627088359477923881623954770924076609468799979268293715910469974396764160,
  1107885720124282028120697640091701191146166770493599666542376488034642165760,
  6160610670781453267178492540050905503242007646619478130211044195380532084736,
  13432689709069186367497271972024632584279184122705805466093840871670476177408,
  21321011021472703958872453318978988979378897505246397464085645191679636930560,
  28972706491364436631303733626907145338945091370330154524985911455663689564160,
  115792089237316195423570985008687907853269984665640564039457584007913129639936]

/-- `iX q`. -/
noncomputable def iXp (q : ℕ) : List (List ℕ) :=
  List.replicate (Nat.succ q) (mp (fun m => force (nth 0 t1 m) fun a => force (nth 0 t2 m) fun b =>
    packL (mp (fun x => force (cd (Nat.mul x b) 128) fun c => cond (Nat.ble a c) a c) eL)) (List.range 8))
/-- `iD q`. -/
noncomputable def iDp (q : ℕ) : List (List ℕ) := List.replicate (Nat.succ q) (mp (fun m => cd (nth 0 t2 m) 96) (List.range 8))

/-- The DP at load `q`, given the two local tables. -/
noncomputable def dpq (T0 TM : List (List (List ℕ))) (q : ℕ) : ℕ :=
  force3 (ful q TM) fun KM => force3 (ful q T0) fun K0 => forceC (cst q) fun c => force1 (bin q) fun b =>
    force2 (iXp q) fun X => force2 (iDp q) fun D => runF c q KM K0 k2M k20 b X D

end ShrincsGolfCandidate.M167_2832.SplitRun
