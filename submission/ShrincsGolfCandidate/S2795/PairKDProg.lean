-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairD0Prog
import ShrincsGolfCandidate.S2795.PairLawProg

/-!
# The two-leaf local law as a kernel program (`DProg.lean`)

All outcomes with `a` own and `b` other signatures are packed in one number: slot `32 x + y` (`W` bits) holds the number of covered words, summed
over the outcomes with `x` hits at the target leaf and `y` at the second leaf.
-/
namespace P512D
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open PD0 (fn fn1 fn2 fn3)
open P512L (TT g3 pb fc dP dN fil zp al)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo tab)

/-- Other signatures, `[d][S][j]`: positive and negative coefficients of `(Y + V + 6 - j) ^ b` (`j < 7`) and of `(Y + 13 - j) ^ b` (`7 ≤ j`). -/
def DP : List (List (List ℕ)) := [[[1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,3,0,1,0,0,0,1,0,3,0,0,0,0],[0,2,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,6,0,5,0,0,0,2,0,9,0,1,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,3,0,1,0,0,0,1,0,3,0,0,0],[0,0,2,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,6,0,5,0,0,0,2,0,9,0,1]],
  [[1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,4,0,4,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,4,0,4,0,0,0,4,0,10,0,1,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,4,0,4,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,4,0,4,0,0,0,4,0,10,0,1]],
  [[1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,4,0,4,0,0,0,0,0,0,0,0,0,0],[0,2,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,8,0,14,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,4,0,4,0,0,0],[0,0,0,0,0,0,0,0,2,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,8,0,14,0,1]]]
def DN : List (List (List ℕ)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,3,0,0,0,0,0,3,0,1,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,9,0,1,0,0,0,7,0,5,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,3,0,0,0,0,0,3,0,1,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,9,0,1,0,0,0,7,0,5,0]],
  [[0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,6,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,6,0,1,0,0,0,10,0,5,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,6,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,6,0,1,0,0,0,10,0,5,0]],
  [[0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,6,0,1,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,16,0,6,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,6,0,1,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,16,0,6,0]]]
/-- `s + ∑ f a`, with evaluated partial sums. -/
noncomputable def an {α : Type} (f : α → ℕ) (l : List α) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun s => s) (fun a _ ih s => fn (Nat.add s (f a)) ih) l
/-- One grid point: open levels, positive and negative difference of the covered words, words of an own signature at the target leaf, at all other
leaves, and at one leaf that parts at level 0, 1, 2. -/
noncomputable def gpt (a b c : ℕ) : List ℕ :=
  [fc a b c, Nat.sub (dP TT a b c) (dN TT a b c), Nat.sub (dN TT a b c) (dP TT a b c), g3 TT a b c, pb a b c,
    cond (Nat.ble a 8) 0 (g3 TT 9 9 7), cond (Nat.ble b 8) 0 (g3 TT a 9 7), cond (Nat.ble c 6) 0 (g3 TT a b 7)]
/-- The grid points with a nonzero difference (235 of 800). -/
noncomputable def gps : List (List ℕ) := fo (fun i r => fn1 (gpt (Nat.div i 80) (Nat.mod (Nat.div i 8) 10) (Nat.mod i 8)) fun e =>
  cond (Nat.beq (Nat.add (get 0 e 1) (get 0 e 2)) 0) r (e :: r)) [] (List.range 800)
/-- Weight of one own signature. -/
noncomputable def wtE (V Y d : ℕ) (e : List ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (get 0 e 3) Y) (get 0 e 4)) (Nat.mul (get 0 e (Nat.add 5 d)) (Nat.sub V 1))
/-- Own signatures, `[S][a]`; `i = 1`: positive part, `i = 2`: negative part. -/
noncomputable def ow (LL : List (List (List ℕ))) (V Y d i : ℕ) : List (List ℕ) :=
  tab 8 fun S => tab 8 fun a => an (fun e => Nat.mul (get 0 e i) (Nat.pow (wtE V Y d e) a)) (get [] LL S) 0
noncomputable def bs (V Y j : ℕ) : ℕ := cond (Nat.ble j 6) (Nat.add (Nat.add Y V) (Nat.sub 6 j)) (Nat.add Y (Nat.sub 13 j))
/-- Powers, `[b][j]`. -/
noncomputable def pwr (V Y q : ℕ) : List (List ℕ) := tab (Nat.succ q) fun b => tab 14 fun j => Nat.pow (bs V Y j) b
noncomputable def dC (P C : List ℕ) : ℕ := an (fun j => Nat.mul (get 0 C j) (get 0 P j)) (List.range 14) 0
/-- Other signatures, `[b][S]`. -/
noncomputable def fr (PW : List (List ℕ)) (q d : ℕ) : List (List ℕ) := tab (Nat.succ q) fun b => tab 8 fun S =>
  Nat.sub (dC (get [] PW b) (get [] (get [] DP d) S)) (dC (get [] PW b) (get [] (get [] DN d) S))
/-- All cells `[x][y]`, slot `i`: `z` holds the exact numerators over `D`. With no own signature and no hit nothing is covered. -/
noncomputable def ckz (V Y s a i D z : ℕ) (R : List (List ℕ)) : Bool :=
  fn (Nat.pow (Nat.pow 2 128) i) fun I => fn (Nat.pow 2 128) fun C =>
  al (Nat.succ s) fun x => cond (Nat.beq (Nat.add a x) 0) true (fn (Nat.div z (Nat.pow Y x)) fun u => al (Nat.succ (Nat.sub s x)) fun y =>
    Nat.ble (Nat.mul (Nat.mod (Nat.div u (Nat.pow V y)) V) 1099511627776) (Nat.mul D (Nat.mod (Nat.div (get 0 (get [] R x) y) I) C)))
noncomputable def cks (V Y d : ℕ) (AP AN F : List (List ℕ)) (s : ℕ) (R : List (List ℕ)) : Bool :=
  fn (Nat.pow 8 s) fun E =>
  cond (al 8 fun a => cond (Nat.ble a s) (fn (Nat.sub s a) fun b => fn (Nat.sub (zp AP F a b) (zp AN F a b)) fun z =>
      fn (Nat.mul (Nat.pow 47 (Nat.succ a)) E) fun D => fn (Nat.add (Nat.mul 3 (Nat.sub (cond (Nat.ble s 8) s 8) a)) d) fun i => ckz V Y s a i D z R) true)
    (cond (Nat.ble 8 s) (fn (Nat.pow (Nat.add (Nat.add Y V) 6) s) fun z => ckz V Y s 8 d E z R) true) false
/-- **The check** for a second leaf that parts at level `d`: the literal `K` bounds the local law for all loads up to `q`. -/
noncomputable def kdC (W q d : ℕ) (K : List (List (List ℕ))) : Bool :=
  fn (Nat.pow 2 W) fun V => fn (Nat.pow V 32) fun Y => fn2 gps fun G => fn3 (tab 8 fun S => fil S G) fun LL => fn2 (ow LL V Y d 1) fun AP =>
  fn2 (ow LL V Y d 2) fun AN => fn2 (pwr V Y q) fun PW => fn2 (fr PW q d) fun F =>
  al (Nat.succ q) fun s => fn2 (get [] K s) fun R => cks V Y d AP AN F s R
end P512D
