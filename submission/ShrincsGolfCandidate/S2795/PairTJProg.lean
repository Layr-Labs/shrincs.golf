-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKDProg
import ShrincsGolfCandidate.S2795.PairM2Prog

/-!
# The joint law of two owners as a kernel program (`TjProg.lean`)

Term `n < 240`: open levels `n / 30`, missed leaves per level `n % 30 / 6`, `n % 6 / 2`, `n % 2`. An owner load 8 stands for all loads above 7 and has
factor 1. Slot `x` (`W` bits) of a packed number holds the sum over the outcomes with `x` hits at the target leaf.
-/
namespace P512D
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open PD0 (fn fn1 fn2 fn3)
open P512L (al fil)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo tab)

/-- Positive and negative coefficient of each term. -/
def TCP : List ℕ := [1,0,0,2,1,0,0,4,8,0,0,4,6,0,0,12,6,0,0,4,8,0,0,4,1,0,0,2,1,0,0,0,0,0,0,0,4,0,0,8,4,0,0,6,12,0,0,6,4,0,0,8,4,0,0,1,2,0,0,1,0,0,2,0,0,1,0,0,0,8,4,0,0,0,12,0,0,6,0,0,0,8,4,0,0,0,2,0,0,1,0,0,0,0,0,0,0,0,8,0,0,4,0,0,0,12,6,0,0,0,8,0,0,4,0,0,0,2,1,0,0,1,0,0,0,1,0,0,0,8,0,0,0,6,0,0,0,6,0,0,0,8,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,4,0,0,0,4,0,0,0,12,0,0,0,4,0,0,0,4,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,0,0,4,0,0,0,12,0,0,0,0,0,0,0,4,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,6,0,0,0,8,0,0,0,0,0,0,0,1]
def TCN : List ℕ := [0,1,2,0,0,1,4,0,0,8,4,0,0,6,12,0,0,6,4,0,0,8,4,0,0,1,2,0,0,1,0,0,0,0,0,0,0,4,8,0,0,4,6,0,0,12,6,0,0,4,8,0,0,4,1,0,0,2,1,0,0,0,0,2,1,0,0,0,8,0,0,4,0,0,0,12,6,0,0,0,8,0,0,4,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,8,4,0,0,0,12,0,0,6,0,0,0,8,4,0,0,0,2,0,0,1,0,0,0,2,0,0,0,4,0,0,0,4,0,0,0,12,0,0,0,4,0,0,0,4,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,6,0,0,0,6,0,0,0,8,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,8,0,0,0,0,0,0,0,6,0,0,0,8,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,12,0,0,0,0,0,0,0,4,0,0,0,2,0,0]
/-- Grid points whose open levels are in `S`. -/
noncomputable def filS (S : ℕ) (l : List (List ℕ)) : List (List ℕ) := fo (fun e r => cond (Nat.beq (Nat.land (get 0 e 0) S) (get 0 e 0)) (e :: r) r) [] l
/-- Weight of one own signature. -/
noncomputable def tli (X n : ℕ) (e : List ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.sub 4 (Nat.div (Nat.mod n 30) 6)) (get 0 e 5))
  (Nat.mul (Nat.sub 2 (Nat.div (Nat.mod n 6) 2)) (get 0 e 6))) (Nat.mul (Nat.sub 1 (Nat.mod n 2)) (get 0 e 7))) (Nat.mul (get 0 e 3) X)
/-- Own signatures of term `n`, per owner load; `t = 1`: positive part, `t = 2`: negative part. -/
noncomputable def tow (GS : List (List ℕ)) (X n t : ℕ) : List ℕ := tab 8 fun a => an (fun e => Nat.mul (get 0 e t) (Nat.pow (tli X n e) a)) GS 0
/-- One part for all terms. -/
noncomputable def tPN (LS : List (List (List ℕ))) (X t : ℕ) : List (List ℕ) := tab 240 fun n => tow (get [] LS (Nat.div n 30)) X n t
noncomputable def tms (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (Nat.mod n 30) 6) (Nat.div (Nat.mod n 6) 2)) (Nat.mod n 2)
/-- Term `n`: missed leaves, coefficients, factor per owner load. -/
noncomputable def trc (AP AN : List (List ℕ)) (n : ℕ) : List ℕ := tms n :: get 0 TCP n :: get 0 TCN n ::
  tab 9 fun a => cond (Nat.beq a 8) 1 (Nat.sub (get 0 (get [] AP n) a) (get 0 (get [] AN n) a))
noncomputable def dg (a : ℕ) : ℕ := cond (Nat.beq a 8) 0 a
noncomputable def dw (a : ℕ) : ℕ := cond (Nat.beq a 8) 0 (Nat.succ a)
/-- Terms with `m` missed leaves, for two owner loads. -/
noncomputable def tG (TL : List (List (List ℕ))) (a b t : ℕ) : List ℕ := tab 8 fun m =>
  an (fun e => Nat.mul (get 0 e t) (Nat.mul (get 0 e (Nat.add a 3)) (get 0 e (Nat.add b 3)))) (get [] TL m) 0
noncomputable def tS (G P : List ℕ) : ℕ := an (fun m => Nat.mul (get 0 G m) (get 0 P m)) (List.range 8) 0
noncomputable def tpw (X q : ℕ) : List (List ℕ) := tab (Nat.succ q) fun c => tab 8 fun m => Nat.pow (Nat.add X (Nat.sub 7 m)) c
/-- All cells of one load: `z` holds the exact numerators over `D`. -/
noncomputable def tcx (X a s I D z : ℕ) (R : List ℕ) : Bool := fn (Nat.pow 2 192) fun C => al (Nat.succ s) fun x => cond (Nat.beq (Nat.add a x) 0) true
  (Nat.ble (Nat.mul (Nat.mod (Nat.div z (Nat.pow X x)) X) 1099511627776) (Nat.mul D (Nat.mod (Nat.div (get 0 R x) I) C)))
noncomputable def tcp (TL : List (List (List ℕ))) (PW TJ : List (List ℕ)) (X q a b : ℕ) : Bool :=
  fn1 (tG TL a b 1) fun GP => fn1 (tG TL a b 2) fun GN => al (Nat.succ q) fun s => cond (Nat.ble (Nat.add a b) s)
    (fn1 (get [] PW (Nat.sub (Nat.sub s (dg a)) (dg b))) fun P => fn (Nat.sub (tS GP P) (tS GN P)) fun z =>
      fn (Nat.mul (Nat.pow 47 (dw a)) (Nat.mul (Nat.pow 47 (dw b)) (Nat.pow 8 s))) fun D => fn (Nat.pow (Nat.pow 2 192) (P512S.pos2 s a b)) fun I =>
      tcx X a s I D z (get [] TJ s)) true
/-- **The check**: the literal `TJ` bounds the joint law of two owners for all loads up to `q`. -/
noncomputable def tjC (W q : ℕ) (TJ : List (List ℕ)) : Bool :=
  fn (Nat.pow 2 W) fun X => fn2 gps fun G => fn3 (tab 8 fun S => filS S G) fun LS => fn2 (tPN LS X 1) fun AP => fn2 (tPN LS X 2) fun AN =>
  cond (al 240 fun n => fn1 (get [] AP n) fun P => fn1 (get [] AN n) fun N => al 8 fun a => Nat.ble (get 0 N a) (get 0 P a))
    (fn2 (tab 240 (trc AP AN)) fun T => fn3 (tab 8 fun m => fil m T) fun TL => fn2 (tpw X q) fun PW => fn2 TJ fun TJ =>
      al 9 fun a => al 9 fun b => cond (Nat.ble a b) (tcp TL PW TJ X q a b) true) false
end P512D
