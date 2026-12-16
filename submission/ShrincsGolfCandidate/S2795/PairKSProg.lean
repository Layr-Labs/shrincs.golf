-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKDProg

/-!
# The second-moment law as a kernel program (`KProg.lean`)

As `DProg`, with the square of the number of covered words per choice of leaves.
-/
namespace P512D
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open PD0 (fn fn1 fn2 fn3)
open P512L (zp al fil)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo tab)

/-- Sum over the grid points in `L` (`t = 1`: positive, `t = 2`: negative part) with `i, j, k, l` own signatures per distance class. -/
noncomputable def mo (L : List (List ℕ)) (t i j k l : ℕ) : ℕ := an (fun e => Nat.mul (get 0 e t)
  (Nat.mul (Nat.pow (get 0 e 5) i) (Nat.mul (Nat.pow (get 0 e 6) j) (Nat.mul (Nat.pow (get 0 e 7) k) (Nat.pow (get 0 e 3) l))))) L 0
/-- Sum over the subsets of `S`. -/
noncomputable def sbs (P : List ℕ) (S : ℕ) : ℕ := an (fun T => cond (Nat.beq (Nat.land T S) T) (get 0 P T) 0) (List.range 8) 0
noncomputable def sq (n : ℕ) : ℕ := fn n fun n => Nat.mul n n
/-- Squares of the covered numbers for all sets of open levels. -/
noncomputable def mq (LL : List (List (List ℕ))) (i j k l : ℕ) : List ℕ :=
  fn1 (tab 8 fun T => mo (get [] LL T) 1 i j k l) fun P => fn1 (tab 8 fun T => mo (get [] LL T) 2 i j k l) fun N =>
    tab 8 fun S => fn (sbs P S) fun p => fn (sbs N S) fun n => sq (Nat.add (Nat.sub p n) (Nat.sub n p))
/-- Binomial coefficients up to 7. -/
def BI : List (List ℕ) := [[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1],[1,5,10,10,5,1],[1,6,15,20,15,6,1],[1,7,21,35,35,21,7,1]]
noncomputable def ch (n k : ℕ) : ℕ := get 0 (get [] BI n) k
/-- One split of `a` own signatures into distance classes: class numbers, multinomial coefficient, eight squares. -/
noncomputable def rcd (LL : List (List (List ℕ))) (a i j k : ℕ) : List ℕ :=
  fn (Nat.sub (Nat.sub (Nat.sub a i) j) k) fun l =>
    i :: j :: k :: l :: Nat.mul (Nat.mul (ch a i) (ch (Nat.sub a i) j)) (ch (Nat.sub (Nat.sub a i) j) k) :: mq LL i j k l
noncomputable def rcs (LL : List (List (List ℕ))) (a : ℕ) : List (List ℕ) :=
  fo (fun n r => fn (Nat.div n 64) fun i => fn (Nat.mod (Nat.div n 8) 8) fun j => fn (Nat.mod n 8) fun k =>
    cond (Nat.ble (Nat.add (Nat.add i j) k) a) (rcd LL a i j k :: r) r) [] (List.range 512)
/-- Weight of the distance class `j`; the second leaf has class `d`. -/
noncomputable def uN (V d j : ℕ) : ℕ := Nat.add (get 0 [4, 2, 1] j) (cond (Nat.beq j d) (Nat.sub V 1) 0)
/-- Own signatures, `[S][a]`. -/
noncomputable def oq (RC : List (List (List ℕ))) (V Y d : ℕ) : List (List ℕ) :=
  fn (uN V d 0) fun u0 => fn (uN V d 1) fun u1 => fn (uN V d 2) fun u2 =>
  tab 8 fun S => tab 8 fun a => an (fun e => Nat.mul (get 0 e 4) (Nat.mul (get 0 e (Nat.add 5 S))
    (Nat.mul (Nat.pow u0 (get 0 e 0)) (Nat.mul (Nat.pow u1 (get 0 e 1)) (Nat.mul (Nat.pow u2 (get 0 e 2)) (Nat.pow Y (get 0 e 3))))))) (get [] RC a) 0
/-- Supersets `T` of `S` with an even (`t = 0`) or odd (`t = 1`) number of further levels. -/
noncomputable def sps (L : List ℕ) (S t : ℕ) : ℕ := an (fun T => cond (Nat.beq (Nat.land S T) S)
  (cond (Nat.beq (get 0 [0, 1, 1, 0, 1, 0, 0, 1] (Nat.sub T S)) t) (get 0 L T) 0) 0) (List.range 8) 0
/-- Other signatures that leave exactly the levels `S` open, `[b][S]`. -/
noncomputable def exN (F : List (List ℕ)) (q : ℕ) : List (List ℕ) := tab (Nat.succ q) fun b => fn1 (get [] F b) fun L => tab 8 fun S =>
  Nat.sub (sps L S 0) (sps L S 1)
noncomputable def cksq (V Y d : ℕ) (A F : List (List ℕ)) (s : ℕ) (R : List (List ℕ)) : Bool :=
  fn (Nat.pow 8 s) fun E =>
  cond (al 8 fun a => cond (Nat.ble a s) (fn (Nat.sub s a) fun b => fn (zp A F a b) fun z =>
      fn (Nat.mul (Nat.pow (Nat.pow 47 (Nat.succ a)) 2) E) fun D => fn (Nat.add (Nat.mul 3 (Nat.sub (cond (Nat.ble s 8) s 8) a)) d) fun i => ckz V Y s a i D z R) true)
    (cond (Nat.ble 8 s) (fn (Nat.pow (Nat.add (Nat.add Y V) 6) s) fun z => ckz V Y s 8 d E z R) true) false
/-- All splits of up to 7 own signatures. -/
noncomputable def RCS : List (List (List ℕ)) := fn2 gps fun G => fn3 (tab 8 fun S => fil S G) fun LL => tab 8 fun a => rcs LL a
/-- **The check** for a second leaf that parts at level `d`: the literal `K` bounds the second moments for all loads up to `q`. -/
noncomputable def ksC (W q d : ℕ) (K : List (List (List ℕ))) : Bool :=
  fn (Nat.pow 2 W) fun V => fn (Nat.pow V 32) fun Y => fn3 RCS fun RC => fn2 (oq RC V Y d) fun A =>
  fn2 (pwr V Y q) fun PW => fn2 (fr PW q d) fun F0 => fn2 (exN F0 q) fun F =>
  al (Nat.succ q) fun s => fn2 (get [] K s) fun R => cksq V Y d A F s R
end P512D
