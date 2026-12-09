import ShrincsGolfCandidate.M167_2832.SplitLocalProg
set_option debug.skipKernelTC true

/-!
# The local law of a middle round as a kernel program (`LProg.lean`)

All outcomes with `a` own and `b` foreign signatures are packed in one number `z`: slot `12 x + e` (`B` per slot) holds the
sum of `T ^ m` over the outcomes with `x` hits, score `e` and `T` covered words.
-/

namespace P512L
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f1 f2 f3 get fo mp tab ac)

/-- Words below the grid point `[a][b][c]`. -/
def TT : List (List (List ℕ)) := [[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]],
  [[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,2],[0,0,0,0,0,1,2,3],[0,0,0,0,1,2,3,4],[0,0,0,1,2,3,4,5],[0,0,1,2,3,4,5,6]],
  [[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,1,3,5],[0,0,0,0,1,3,5,7],[0,0,0,1,3,5,7,9],[0,0,1,3,5,7,9,11],[0,1,3,5,7,9,11,13]],
  [[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,1,3,6],[0,0,0,0,1,3,6,9],[0,0,0,1,3,6,9,12],[0,0,1,3,6,9,12,15],[0,1,3,6,9,12,15,18],[0,2,5,8,11,14,17,20]],
  [[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,1,3,6],[0,0,0,0,1,3,6,10],[0,0,0,1,3,6,10,14],[0,0,1,3,6,10,14,18],[0,1,3,6,10,14,18,22],[0,2,5,9,13,17,21,25],[0,3,7,11,15,19,23,27]],
  [[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,1,3,6],[0,0,0,0,1,3,6,10],[0,0,0,1,3,6,10,15],[0,0,1,3,6,10,15,20],[0,1,3,6,10,15,20,25],[0,2,5,9,14,19,24,29],[0,3,7,12,17,22,27,32],[0,4,9,14,19,24,29,34]],
  [[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,1,3,5],[0,0,0,0,1,3,6,9],[0,0,0,1,3,6,10,14],[0,0,1,3,6,10,15,20],[0,1,3,6,10,15,21,26],[0,2,5,9,14,20,26,31],[0,3,7,12,18,24,30,35],[0,4,9,15,21,27,33,38],[0,5,11,17,23,29,35,40]],
  [[0,0,0,0,0,0,0,0],[0,0,0,0,0,1,2,3],[0,0,0,0,1,3,5,7],[0,0,0,1,3,6,9,12],[0,0,1,3,6,10,14,18],[0,1,3,6,10,15,20,25],[0,2,5,9,14,20,26,31],[0,3,7,12,18,25,31,36],[0,4,9,15,22,29,35,40],[0,5,11,18,25,32,38,43],[0,6,13,20,27,34,40,45]],
  [[0,0,0,0,0,0,0,0],[0,0,0,0,1,2,3,4],[0,0,0,1,3,5,7,9],[0,0,1,3,6,9,12,15],[0,1,3,6,10,14,18,22],[0,2,5,9,14,19,24,29],[0,3,7,12,18,24,30,35],[0,4,9,15,22,29,35,40],[0,5,11,18,26,33,39,44],[0,6,13,21,29,36,42,47],[0,7,15,23,31,38,44,49]],
  [[0,0,0,0,0,0,0,0],[0,0,0,1,2,3,4,5],[0,0,1,3,5,7,9,11],[0,1,3,6,9,12,15,18],[0,2,5,9,13,17,21,25],[0,3,7,12,17,22,27,32],[0,4,9,15,21,27,33,38],[0,5,11,18,25,32,38,43],[0,6,13,21,29,36,42,47],[0,7,15,24,32,39,45,50],[0,8,17,26,34,41,47,52]]]
/-- Foreign signatures: coefficients of `(Y + 7 - j) ^ b`, positive and negative parts, `[S][j]`. -/
def CP : List (List ℕ) := [[1,0,0,0,0,0,0,0],[0,4,0,4,0,0,0,0],[0,2,0,0,0,0,0,0],[0,0,8,0,14,0,1,0],[0,1,0,0,0,0,0,0],[0,0,4,0,4,0,0,0],[0,0,2,0,0,0,0,0],[0,0,0,8,0,14,0,1]]
def CN : List (List ℕ) := [[0,0,0,0,0,0,0,0],[0,0,6,0,1,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,16,0,6,0,0],[0,0,0,0,0,0,0,0],[0,0,0,6,0,1,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,16,0,6,0]]

/-- Score of `T` covered words out of 52: the nearest integer to `-2 log2 (T / 52)`. -/
def sT (T : ℕ) : ℕ := Nat.div (Nat.log2 (Nat.div (Nat.mul 2 (Nat.pow 52 4)) (Nat.pow T 4))) 2
/-- `T ^ m` in the slot of its score. -/
noncomputable def gt (m B T : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ _ => Nat.mul (Nat.pow T m) (Nat.pow B (sT T))) T
noncomputable def g3 (A : List (List (List ℕ))) (a b c : ℕ) : ℕ := get 0 (get [] (get [] A a) b) c
noncomputable def pb (a b c : ℕ) : ℕ :=
  Nat.add (Nat.add (cond (Nat.ble a 8) 0 (Nat.mul 4 (g3 TT 9 10 7))) (cond (Nat.ble b 9) 0 (Nat.mul 2 (g3 TT a 10 7))))
    (cond (Nat.ble c 6) 0 (g3 TT a b 7))
/-- Levels that are not completely covered, as bits. -/
noncomputable def fc (a b c : ℕ) : ℕ :=
  Nat.add (Nat.add (cond (Nat.ble a 8) 1 0) (cond (Nat.ble b 9) 2 0)) (cond (Nat.ble c 6) 4 0)
noncomputable def dP (G : List (List (List ℕ))) (a b c : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (g3 G a b c)
  (g3 G a (Nat.succ b) (Nat.succ c))) (g3 G (Nat.succ a) b (Nat.succ c))) (g3 G (Nat.succ a) (Nat.succ b) c)
noncomputable def dN (G : List (List (List ℕ))) (a b c : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (g3 G (Nat.succ a) b c)
  (g3 G a (Nat.succ b) c)) (g3 G a b (Nat.succ c))) (g3 G (Nat.succ a) (Nat.succ b) (Nat.succ c))
/-- One grid point: levels, positive and negative difference, weight of one own signature. -/
noncomputable def pt (G : List (List (List ℕ))) (Y a b c : ℕ) : List ℕ :=
  [fc a b c, dP G a b c, dN G a b c, Nat.add (Nat.mul (g3 TT a b c) Y) (pb a b c)]
noncomputable def pts (G : List (List (List ℕ))) (Y : ℕ) : List (List ℕ) :=
  tab 880 fun i => fN (Nat.div i 88) fun a => fN (Nat.mod (Nat.div i 8) 11) fun b => fN (Nat.mod i 8) fun c => pt G Y a b c
noncomputable def fil (S : ℕ) (l : List (List ℕ)) : List (List ℕ) :=
  fo (fun e r => cond (Nat.beq (get 0 e 0) S) (e :: r) r) [] l
/-- Own signatures, `[S][a]`; `i = 1`: positive part, `i = 2`: negative part. -/
noncomputable def own (LL : List (List (List ℕ))) (i : ℕ) : List (List ℕ) :=
  tab 8 fun S => tab 8 fun a => ac (fun e => Nat.mul (get 0 e i) (Nat.pow (get 0 e 3) a)) (get [] LL S) 0
noncomputable def fS (Y b : ℕ) (C : List ℕ) : ℕ := ac (fun j => Nat.mul (get 0 C j) (Nat.pow (Nat.add Y (Nat.sub 7 j)) b)) (List.range 8) 0
/-- Foreign signatures, `[b][S]`. -/
noncomputable def frn (q Y : ℕ) : List (List ℕ) :=
  tab (Nat.succ q) fun b => tab 8 fun S => Nat.sub (fS Y b (get [] CP S)) (fS Y b (get [] CN S))
noncomputable def zp (A F : List (List ℕ)) (a b : ℕ) : ℕ :=
  ac (fun S => Nat.mul (get 0 (get [] A S) a) (get 0 (get [] F b) S)) (List.range 8) 0
/-- `f i` for all `i < n`. -/
noncomputable def al (n : ℕ) (f : ℕ → Bool) : Bool := fo (fun a r => cond (f a) r false) true (List.range n)
/-- All slots of one entry: `u` holds the exact numerators, `k` the literal. -/
noncomputable def ckx (B C d u k : ℕ) : Bool :=
  al 12 fun e => Nat.ble (Nat.mul (Nat.mod (Nat.div u (Nat.pow B e)) B) 16777216) (Nat.mul d (Nat.mod (Nat.div k (Nat.pow C e)) C))
noncomputable def cka (m B C Y s a z : ℕ) (K : List ℕ) : Bool := fN (Nat.pow 52 (Nat.add m a)) fun d =>
  al (Nat.succ s) fun x => cond (Nat.beq (Nat.add a x) 0) true (fN (get 0 K x) fun k => fN (Nat.div z (Nat.pow Y x)) fun u => ckx B C d u k)
noncomputable def ckT (m B C Y q : ℕ) (K : List (List (List ℕ))) (AP AN F : List (List ℕ)) : Bool :=
  al (Nat.succ q) fun s => al 8 fun a => cond (Nat.ble a s)
    (fN (Nat.sub s a) fun b => fN (Nat.sub (zp AP F a b) (zp AN F a b)) fun z => cka m B C Y s a z (get [] (get [] K s) a)) true
/-- **The check**: the literal `K` (slot width `WK`) bounds the local law for moment `m` and all loads up to `q`. -/
noncomputable def lawC (m W WK q : ℕ) (K : List (List (List ℕ))) : Bool :=
  fN (Nat.pow 2 W) fun B => fN (Nat.pow 2 WK) fun C => fN (Nat.pow B 12) fun Y => f3 (mp (mp (mp (gt m B))) TT) fun G =>
  f2 (pts G Y) fun L => f3 (tab 8 fun S => fil S L) fun LL => f2 (own LL 1) fun AP => f2 (own LL 2) fun AN =>
  f2 (frn q Y) fun F => ckT m B C Y q K AP AN F
end P512L
