import ShrincsGolfCandidate.S2795.PairEA
set_option debug.skipKernelTC true
namespace P512G
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset Polynomial
def fNi {β : Type} (n : ℕ) (k : ℕ → β) : β := k n
def geti {α : Type} (d : α) (l : List α) (i : ℕ) : α := l.getD i d
def fN {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (Nat.add n 1)
@[csimp] theorem fN_i : @fN = @fNi := rfl
theorem fN_eq {β : Type} (n : ℕ) (k : ℕ → β) : fN n k = k n := rfl
def fL {β : Type} (l : List ℕ) : (List ℕ → β) → β :=
  List.rec (motive := fun _ => (List ℕ → β) → β) (fun k => k []) (fun a _ ih k => fN a fun a => ih fun l => k (a :: l)) l
theorem fL_eq {β : Type} (l : List ℕ) (k : List ℕ → β) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact ih _
def get {α : Type} (d : α) (l : List α) : ℕ → α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d) (fun a _ ih n => Nat.rec (motive := fun _ => α) a (fun m _ => ih m) n) l
theorem get_eq {α : Type} (d : α) (l : List α) (i : ℕ) : get d l i = l.getD i d := by
  induction l generalizing i with
  | nil => simp [get]
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)
@[csimp] theorem get_i : @get = @geti := by funext α d l i; exact get_eq d l i
def mp {α β : Type} (f : α → β) (l : List α) : List β := List.rec (motive := fun _ => List β) [] (fun a _ ih => f a :: ih) l
theorem mp_eq {α β : Type} (f : α → β) (l : List α) : mp f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a :: ·) ih
def tab {α : Type} (n : ℕ) (f : ℕ → α) : List α := mp f (List.range n)
theorem get_tab {α : Type} (d : α) {n i : ℕ} (f : ℕ → α) (hi : i < n) : get d (tab n f) i = f i := by
  rw [tab, mp_eq, get_eq]; simp [hi]
def an {α : Type} (f : α → ℕ) (l : List α) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun s => s) (fun a _ ih s => fN (Nat.add s (f a)) ih) l
theorem an_eq {α : Type} (f : α → ℕ) (l : List α) (s : ℕ) : an f l s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    refine (fN_eq _ _).trans ((ih _).trans ?_)
    rw [List.map_cons, List.sum_cons, Nat.add_eq, add_assoc]
theorem sumR {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
def app {α : Type} (l m : List α) : List α := List.rec (motive := fun _ => List α) m (fun a _ ih => a :: ih) l
def fm {α β : Type} (f : α → List β) (l : List α) : List β := List.rec (motive := fun _ => List β) [] (fun a _ ih => app (f a) ih) l
def memb (l : List ℕ) (k : ℕ) : Bool := List.rec (motive := fun _ => Bool) false (fun a _ ih => cond (Nat.beq a k) true ih) l
theorem cond_ble {α : Type} (a b : ℕ) (x y : α) : cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
  · rw [if_neg h, Bool.eq_false_iff.mpr fun h' => h (Nat.le_of_ble_eq_true h')]; rfl
def sbs (l : List ℕ) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [[]] (fun a _ ih => app ih (mp (fun s => a :: s) ih)) l
open Nat (factorial)
open scoped Nat
def BT : List (List ℕ) := [[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1],[1,5,10,10,5,1],[1,6,15,20,15,6,1],[1,7,21,35,35,21,7,1],[1,8,28,56,70,56,28,8,1],[1,9,36,84,126,126,84,36,9,1],[1,10,45,120,210,252,210,120,45,10,1],[1,11,55,165,330,462,462,330,165,55,11,1],[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,13,78,286,715,1287,1716,1716,1287,715,286,78,13,1],[1,14,91,364,1001,2002,3003,3432,3003,2002,1001,364,91,14,1],[1,15,105,455,1365,3003,5005,6435,6435,5005,3003,1365,455,105,15,1],[1,16,120,560,1820,4368,8008,11440,12870,11440,8008,4368,1820,560,120,16,1],[1,17,136,680,2380,6188,12376,19448,24310,24310,19448,12376,6188,2380,680,136,17,1],[1,18,153,816,3060,8568,18564,31824,43758,48620,43758,31824,18564,8568,3060,816,153,18,1],[1,19,171,969,3876,11628,27132,50388,75582,92378,92378,75582,50388,27132,11628,3876,969,171,19,1],[1,20,190,1140,4845,15504,38760,77520,125970,167960,184756,167960,125970,77520,38760,15504,4845,1140,190,20,1],[1,21,210,1330,5985,20349,54264,116280,203490,293930,352716,352716,293930,203490,116280,54264,20349,5985,1330,210,21,1],[1,22,231,1540,7315,26334,74613,170544,319770,497420,646646,705432,646646,497420,319770,170544,74613,26334,7315,1540,231,22,1],[1,23,253,1771,8855,33649,100947,245157,490314,817190,1144066,1352078,1352078,1144066,817190,490314,245157,100947,33649,8855,1771,253,23,1],[1,24,276,2024,10626,42504,134596,346104,735471,1307504,1961256,2496144,2704156,2496144,1961256,1307504,735471,346104,134596,42504,10626,2024,276,24,1],[1,25,300,2300,12650,53130,177100,480700,1081575,2042975,3268760,4457400,5200300,5200300,4457400,3268760,2042975,1081575,480700,177100,53130,12650,2300,300,25,1],[1,26,325,2600,14950,65780,230230,657800,1562275,3124550,5311735,7726160,9657700,10400600,9657700,7726160,5311735,3124550,1562275,657800,230230,65780,14950,2600,325,26,1],[1,27,351,2925,17550,80730,296010,888030,2220075,4686825,8436285,13037895,17383860,20058300,20058300,17383860,13037895,8436285,4686825,2220075,888030,296010,80730,17550,2925,351,27,1],[1,28,378,3276,20475,98280,376740,1184040,3108105,6906900,13123110,21474180,30421755,37442160,40116600,37442160,30421755,21474180,13123110,6906900,3108105,1184040,376740,98280,20475,3276,378,28,1],[1,29,406,3654,23751,118755,475020,1560780,4292145,10015005,20030010,34597290,51895935,67863915,77558760,77558760,67863915,51895935,34597290,20030010,10015005,4292145,1560780,475020,118755,23751,3654,406,29,1]]
def ch (n k : ℕ) : ℕ := get 0 (get [] BT n) k
def bcO (n : ℕ) (g h : List ℕ) : List ℕ := tab n fun m => an (fun k => Nat.mul (ch m k) (Nat.mul (get 0 g k) (get 0 h (Nat.sub m k)))) (List.range (Nat.succ m)) 0
def Hd (n : ℕ) (l : List ℕ) (g : ℕ → ℤ) : Prop := ∀ m < n, ((get 0 l m : ℕ) : ℤ) = g m
def bcZ (g h : ℕ → ℤ) (m : ℕ) : ℤ := ∑ k ∈ range (m + 1), (m.choose k : ℤ) * (g k * h (m - k))
def FQ : List ℕ := [8841761993739701954543616000000,8841761993739701954543616000000,4420880996869850977271808000000,1473626998956616992423936000000,368406749739154248105984000000,73681349947830849621196800000,12280224991305141603532800000,1754317855900734514790400000,219289731987591814348800000,24365525776399090483200000,2436552577639909048320000,221504779785446277120000,18458731648787189760000,1419902434522091520000,101421602465863680000,6761440164390912000,422590010274432000,24858235898496000,1381013105472000,72684900288000,3634245014400,173059286400,7866331200,342014400,14250600,570024,21924,812,29,1]
def FA : List ℕ := [1,1,2,6,24,120,720,5040,40320,362880,3628800,39916800,479001600,6227020800,87178291200,1307674368000,20922789888000,355687428096000,6402373705728000,121645100408832000,2432902008176640000,51090942171709440000,1124000727777607680000,25852016738884976640000,620448401733239439360000,15511210043330985984000000,403291461126605635584000000,10888869450418352160768000000,304888344611713860501504000000,8841761993739701954543616000000]
def TS : ℕ := 13582985290493858492773514283592667786034938469317445497485196697278130927542418487205392083207560592298578262953847383475038725543234929971155548342800628721885763499406390331782864144164680730766837160526223176512798435772129956553355286032203080380775759732320198985094884004069116123084147875437183658467465148948790552744165377
def F2 : ℕ := 78176755153939869305210274200729021751146846355456000000000000
def scL (n : ℕ) (g : List ℕ) : List ℕ := tab n fun i => Nat.mul (get 0 g i) (get 0 FQ i)
def hrn (T : ℕ) (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add a (Nat.mul T ih)) l
def upk (T n : ℕ) (N : ℕ) : List ℕ := tab n fun m => Nat.div (Nat.mul (Nat.mod (Nat.div N (Nat.pow T m)) T) (get 0 FA m)) F2
def bcP (n : ℕ) (g h : List ℕ) : List ℕ := fL (scL n g) fun x => fL (scL n h) fun y =>
  cond (Nat.ble (Nat.succ (Nat.mul (hrn 1 x) (hrn 1 y))) TS) (fN (Nat.mul (hrn TS x) (hrn TS y)) fun N => upk TS n N) (bcO n g h)
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
open Finset Polynomial
def dkL (l k : ℕ) : List ℕ := cond (Nat.ble 4 k) [l] (fN (Nat.pow 2 (Nat.sub 3 k)) fun p =>
  fN (Nat.mul (Nat.xor (Nat.div l p) 1) p) fun s => tab p fun i => Nat.add s i)
def dkD (l k : ℕ) : List ℕ := if 4 ≤ k then [l] else (List.range (2 ^ (3 - k))).map fun i => Nat.xor (l / 2 ^ (3 - k)) 1 * 2 ^ (3 - k) + i
def wf (W : List ℕ) (x : Lf) : ℕ := get 0 W x.val
def sumW (W : List ℕ) (l k : ℕ) : ℕ := an (fun x => get 0 W x) (dkL l k) 0
def u1 (n w : ℕ) : List ℕ := tab n fun k => cond (Nat.beq k 0) 0 (Nat.pow w k)
def onL (n : ℕ) : List ℕ := tab n fun k => cond (Nat.beq k 0) 1 0
def prL (n : ℕ) (fs : List (List ℕ)) : List ℕ := List.rec (motive := fun _ => List ℕ) (onL n) (fun f _ ih => fL f fun f => fL ih fun h => bcP n f h) fs
def aL (n : ℕ) (W : List ℕ) (l k : ℕ) : List ℕ := fN (sumW W l k) fun s => tab n fun m => Nat.pow s m
def uL (n : ℕ) (W : List ℕ) (l k : ℕ) : List ℕ := prL n (mp (fun x => u1 n (get 0 W x)) (dkL l k))
def sbL (n : ℕ) (g h : List ℕ) : List ℕ := fL g fun g => fL h fun h => tab n fun m => Nat.sub (get 0 g m) (get 0 h m)
def cL (n : ℕ) (W : List ℕ) (A : List ℕ) (l k : ℕ) : List ℕ := cond (memb A k) (sbL n (aL n W l k) (uL n W l k)) (aL n W l k)
def shL (n : ℕ) (W : List ℕ) (d : ℕ) (A : List ℕ) : List ℕ := prL n (tab d fun k => cL n W A 0 k)
def lvs (d : ℕ) : List ℕ := tab (Nat.sub 3 d) fun i => Nat.add (Nat.succ d) i
def sdL (n : ℕ) (W : List ℕ) (d l : ℕ) (A : List ℕ) : List ℕ := prL n (aL n W l 4 :: mp (fun k => cL n W A l k) (lvs d))
def sxL (n : ℕ) (W : List ℕ) (d l : ℕ) : List ℕ := prL n (mp (fun k => uL n W l k) (lvs d))
def HP (n : ℕ) (l : List ℕ) (P : ℤ[X]) : Prop := Hd n l fun b => ev b P
section
attribute [local instance 10] Classical.propDecidable
variable {n : ℕ} (hn : n ≤ 30) (W : List ℕ)
include hn
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
open Finset Polynomial
abbrev T4 := List (List (List (List ℕ)))
def g4 (NT : T4) (i j k l : ℕ) : ℕ := get 0 (get [] (get [] (get [] NT i) j) k) l
def nlk (NT : T4) (t : List ℕ) : ℕ := g4 NT (get 0 t 0) (get 0 t 1) (get 0 t 2) (get 0 t 3)
def st (t : List ℕ) (k z : ℕ) : List ℕ := tab 4 fun j => cond (Nat.beq j k) z (get 0 t j)
def topL (cp : List ℕ) : List ℕ := tab 4 fun k => Nat.succ (get 0 cp k)
def cutL (cp t : List ℕ) (p : ℕ) : List ℕ := tab 4 fun k => cond (Nat.ble (Nat.succ k) p) (get 0 t k) (Nat.succ (get 0 cp k))
def nvP (NT : T4) (cp t : List ℕ) (p : ℕ) : ℕ := cond (Nat.ble p 3) (cond (Nat.ble (get 0 t p) (get 0 cp p)) 0 (fL (cutL cp t p) (nlk NT))) (nlk NT t)
def phP (NT : T4) (cp : List ℕ) (d : ℕ) (S t : List ℕ) : ℕ := an (fun p => Nat.mul (nvP NT cp t p) (get 0 S p)) (4 :: lvs d) 0
def ccP (NT : T4) (cp : List ℕ) (d : ℕ) (S t : List ℕ) : ℕ := an (fun p => Nat.mul (nvP NT cp t p) (get 0 S p)) (List.range d) 0
def dif (lo hi : ℕ) (f : ℕ → ℕ) : ℕ := cond (Nat.beq lo 0) (f hi) (Nat.sub (f hi) (f lo))
def cntP (NT : T4) (lo hi : List ℕ) : ℕ := dif (get 0 lo 0) (get 0 hi 0) fun i => dif (get 0 lo 1) (get 0 hi 1) fun j => dif (get 0 lo 2) (get 0 hi 2) fun k =>
  dif (get 0 lo 3) (get 0 hi 3) fun l => g4 NT i j k l
def bxs (cp : List ℕ) (b : List (List ℕ)) (K : List ℕ) : List (List (List ℕ)) := List.rec (motive := fun _ => List (List (List ℕ))) [b]
  (fun k _ ih => fm (fun r => tab (Nat.succ (get 0 cp k)) fun z => [st (get [] r 0) k z, st (get [] r 1) k z, st (get [] r 2) k (Nat.succ z)]) ih) K
def xG {α : Type} (A : ℕ) (N Φ : α → ℕ) (l : List α) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
  (fun r _ ih acc => fN (N r) fun n => cond (Nat.beq n 0) (ih acc) (fN (Φ r) fun p => fL (tab A fun a => Nat.add (get 0 acc a) (Nat.mul n (Nat.pow p a))) ih)) l
def z12 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def xL (A : ℕ) (NT : T4) (cp : List ℕ) (Φ : List ℕ → ℕ) (K t u : List ℕ) : List ℕ := xG A (fun r => fL (get [] r 1) fun lo => fL (get [] r 2) fun hi => cntP NT lo hi) (fun r => fL (get [] r 0) Φ) (bxs cp [t, [0, 0, 0, 0], u] K) z12
def grd (cp As : List ℕ) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [topL cp] (fun k _ ih => fm (fun t => tab (Nat.succ (get 0 cp k)) fun z => st t k z) ih) As
def crn (cp t As : List ℕ) : ℕ → List (List ℕ) := List.rec (motive := fun _ => ℕ → List (List ℕ)) (fun s => cond (Nat.beq s 0) [topL cp] [])
  (fun k _ ih s => app (mp (fun u => st u k (Nat.succ (get 0 t k))) (ih s)) (mp (fun u => st u k (get 0 t k)) (ih (Nat.sub 1 s)))) As
def hiD (d : ℕ) (u hi : List ℕ) : List ℕ := tab 4 fun k => cond (Nat.ble (Nat.succ k) d) (get 0 u k) (get 0 hi k)
def prs (NT : T4) (cp : List ℕ) (d : ℕ) (As : List ℕ) (r : List (List ℕ)) (s : ℕ) : ℕ := fL (get [] r 1) fun lo => fL (get [] r 2) fun h2 => fL (get [] r 3) fun t =>
  an (fun u => fL u fun u => Nat.mul (nlk NT u) (fL (hiD d u h2) fun hi => cntP NT lo hi)) (crn cp t As s) 0
def oB (A : ℕ) (NT : T4) (cp : List ℕ) (d : ℕ) (As K : List ℕ) (Φ : List ℕ → ℕ) : List ℕ := xG A (fun r => Nat.sub (prs NT cp d As r 0) (prs NT cp d As r 1)) (fun r => fL (get [] r 0) Φ)
  (fm (fun t => mp (fun r => [get [] r 0, get [] r 1, get [] r 2, t]) (bxs cp [t, [0, 0, 0, 0], topL cp] K)) (grd cp As)) z12
def cls (cp : List ℕ) (As : List ℕ) : ℕ → List (List (List ℕ)) := List.rec (motive := fun _ => ℕ → List (List (List ℕ)))
  (fun s => cond (Nat.beq s 0) [[topL cp, topL cp]] [])
  (fun k _ ih s => app (fm (fun r => tab (Nat.succ (get 0 cp k)) fun z => [st (get [] r 0) k z, st (get [] r 1) k (Nat.succ z)]) (ih s))
    (fm (fun r => tab (Nat.succ (get 0 cp k)) fun z => [st (get [] r 0) k z, st (get [] r 1) k z]) (ih (Nat.sub 1 s)))) As
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V]
structure CdOk (dg : V → ℕ → ℕ) (cp : List ℕ) (NT : T4) : Prop where
  le : ∀ v, ∀ k < 4, dg v k ≤ get 0 cp k
  N : ∀ t : ℕ → ℕ, (∀ k < 4, t k ≤ get 0 cp k + 1) → ((g4 NT (t 0) (t 1) (t 2) (t 3) : ℕ) : ℤ) = NN dg t
variable {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
local notation "vf" => get (0 : ℕ)
def Bd (cp t : List ℕ) : Prop := ∀ k < 4, vf t k ≤ vf cp k + 1
include h
omit h
def ovr (t : ℕ → ℕ) (K : List ℕ) (z : ℕ → ℕ) (k : ℕ) : ℕ := if k ∈ K then z k else t k
def Rd {β : Type} (f : (ℕ → ℕ) → β) : Prop := ∀ t t', (∀ k < 4, t k = t' k) → f t = f t'
include h
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
open Finset Polynomial
def cS (A : ℕ) (NT : T4) (f : List ℕ → List ℕ → List ℕ) (l : List (List (List ℕ))) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
  (fun r _ ih acc => fL (get [] r 1) fun u => cond (Nat.beq (nlk NT u) 0) (ih acc)
    (fL (get [] r 0) fun t => fL (f t u) fun v => fL (tab A fun a => Nat.add (get 0 acc a) (get 0 v a)) ih)) l
def cD (A : ℕ) (NT : T4) (cp As : List ℕ) (f : List ℕ → List ℕ → List ℕ) : List ℕ := sbL A (cS A NT f (cls cp As 0) z12) (cS A NT f (cls cp As 1) z12)
def oA (A : ℕ) (NT : T4) (cp As K L : List ℕ) (Φ Ψ : List ℕ → ℕ) : List ℕ := cD A NT cp As fun t u => fL (xL A NT cp Φ K t u) fun x => fL (xL A NT cp Ψ L t u) fun y => bcP A x y
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
local notation "vf" => get (0 : ℕ)
def Cm (cp : List ℕ) (Φ : List ℕ → ℕ) (F : (ℕ → ℕ) → ℤ) : Prop := Rd F ∧ ∀ t, Bd cp t → (Φ t : ℤ) = F (vf t)
include h
omit h
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
open Finset Polynomial
def lnL (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l
def swL (W : List ℕ) (l : ℕ) : List ℕ := tab 5 fun k => sumW W l k
def kyE (s : ℕ) (o F : List ℕ) : List (List ℕ) := [[Nat.mod s 2], o, F]
def f1 (NT : T4) (cp : List ℕ) (d : ℕ) (S R t : List ℕ) : ℕ := Nat.add (ccP NT cp d S t) (phP NT cp d R t)
def f2 (NT : T4) (cp : List ℕ) (d : ℕ) (S R Q t : List ℕ) : ℕ := Nat.add (ccP NT cp d S t) (Nat.add (phP NT cp d R t) (fL (cutL cp t d) fun u => phP NT cp d Q u))
def emp (l : List ℕ) : Bool := List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l
def o0 (A : ℕ) (NT : T4) (cp : List ℕ) (d : ℕ) (S R As K L : List ℕ) : List ℕ := cond (emp L) (oB A NT cp d As K (f2 NT cp d S S R))
  (cond (emp K) (oB A NT cp d As L (f2 NT cp d S R S)) (oA A NT cp As K L (f1 NT cp d S S) (phP NT cp d R)))
def kyA (A n : ℕ) (NT : T4) (cp W : List ℕ) (e d : ℕ) (S R As : List ℕ) : List (List (List ℕ)) :=
  app (fm (fun K => mp (fun L => kyE (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) (o0 A NT cp d S R As K L) (bcP n (bcP n (shL n W d As) (sdL n W d 0 K)) (sdL n W d e L))) (sbs (lvs d))) (sbs (lvs d)))
  (kyE (lnL As) (oB A NT cp d As [] (ccP NT cp d S)) (bcP n (bcP n (shL n W d As) (sxL n W d 0)) (sxL n W d e)) ::
  app (mp (fun K => kyE (Nat.succ (Nat.add (lnL As) (lnL K))) (oB A NT cp d As (d :: K) (f1 NT cp d S S)) (bcP n (bcP n (shL n W d As) (sdL n W d 0 K)) (sxL n W d e))) (sbs (lvs d)))
    (mp (fun K => kyE (Nat.succ (Nat.add (lnL As) (lnL K))) (oB A NT cp d As (d :: K) (f1 NT cp d S R)) (bcP n (bcP n (shL n W d As) (sxL n W d 0)) (sdL n W d e K))) (sbs (lvs d))))
def kyT (A n : ℕ) (NT : T4) (cp W : List ℕ) (e d : ℕ) : List (List (List ℕ)) := fL (swL W 0) fun S => fL (swL W e) fun R => fm (kyA A n NT cp W e d S R) (sbs (List.range d))
def tsg (K : List (List (List ℕ))) (a b s : ℕ) : ℕ := an (fun r => cond (Nat.beq (get 0 (get [] r 0) 0) s) (Nat.mul (get 0 (get [] r 1) a) (get 0 (get [] r 2) b)) 0) K 0
def tot (K : List (List (List ℕ))) (a b : ℕ) : ℕ := Nat.sub (tsg K a b 0) (tsg K a b 1)
noncomputable def kv (a b : ℕ) (r : List (List ℕ)) : ℤ := (-1) ^ get 0 (get [] r 0) 0 * (get 0 (get [] r 1) a * get 0 (get [] r 2) b)
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
local notation "vf" => get (0 : ℕ)
noncomputable def bl (dg : V → ℕ → ℕ) (u : ℕ → ℕ) (v : V) : ℤ := ind (∀ k < 4, dg v k < u k)
include h
variable {A d : ℕ} {As K L : List ℕ}
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
open Finset Polynomial
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
local notation "vf" => get (0 : ℕ)
include h
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
def cnD (NT : T4) (m : ℕ) (lo hi : List ℕ) : ℕ := dif (get 0 lo 0) (get 0 hi 0) fun i => dif (get 0 lo 1) (get 0 hi 1) fun j => dif (get 0 lo 2) (get 0 hi 2) fun k =>
  dif (get 0 lo 3) (get 0 hi 3) fun l => Nat.pow (g4 NT i j k l) m
def cnG (NT : T4) (cp : List ℕ) (m : ℕ) (K t : List ℕ) : ℕ := fL (tab 4 fun k => cond (memb K k) (get 0 t k) 0) fun lo => fL (tab 4 fun k => cond (memb K k) (Nat.succ (get 0 t k)) (Nat.succ (get 0 cp k))) fun hi => cnD NT m lo hi
def grG (NT : T4) (cp : List ℕ) (m : ℕ) (K : List ℕ) : List (List ℕ) := fm (fun t => fL t fun t => fN (cnG NT cp m K t) fun n => cond (Nat.beq n 0) [] [n :: tab 5 fun p => nvP NT cp t p]) (grd cp K)
def grT (NT : T4) (cp : List ℕ) (m : ℕ) : List (List (List ℕ)) := mp (grG NT cp m) (sbs (List.range 4))
def dot (S g : List ℕ) : ℕ := an (fun p => Nat.mul (get 0 g (Nat.succ p)) (get 0 S p)) (List.range 5) 0
def owG (A : ℕ) (S : List ℕ) (g : List (List ℕ)) : List ℕ := xG A (fun g => get 0 g 0) (dot S) g z12
def kyO (A n : ℕ) (G : List (List (List ℕ))) (W : List ℕ) : List (List (List ℕ)) := fL (swL W 0) fun S =>
  tab 16 fun i => kyE (lnL (get [] (sbs (List.range 4)) i)) (owG A S (get [] G i)) (bcP n (shL n W 4 (get [] (sbs (List.range 4)) i)) (aL n W 0 4))
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ}
variable {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
local notation "vf" => get (0 : ℕ)
structure Tg {T : Type} [Fintype T] (cp : List ℕ) (NT : T4) (m : ℕ) (z : T → ℕ → ℕ) : Prop where
  le : ∀ τ, ∀ k < 4, z τ k ≤ get 0 cp k
  N : ∀ u, Bd cp u → ((nlk NT u ^ m : ℕ) : ℤ) = ∑ τ, ind (∀ k < 4, z τ k < get 0 u k)
include h
variable {T : Type} [Fintype T] {m : ℕ} {z : T → ℕ → ℕ} (hT : Tg cp NT m z)
include hT
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
def enc (NT : T4) (cp : List ℕ) (d n : ℕ) (t : List ℕ) : List ℕ := fL (cutL cp t d) fun u => n :: tab 10 fun i => cond (Nat.ble i 4) (nvP NT cp t i) (nvP NT cp u (Nat.sub i 5))
def itB (cp : List ℕ) (As K : List ℕ) : List (List (List ℕ)) := fm (fun t => mp (fun r => [get [] r 0, get [] r 1, get [] r 2, t]) (bxs cp [t, [0, 0, 0, 0], topL cp] K)) (grd cp As)
def flt {α : Type} (N : α → ℕ) (f : α → ℕ → List ℕ) (l : List α) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [] (fun r _ ih => fN (N r) fun n => cond (Nat.beq n 0) ih (f r n :: ih)) l
def gB (NT : T4) (cp : List ℕ) (d : ℕ) (As K : List ℕ) : List (List ℕ) := flt (fun r => Nat.sub (prs NT cp d As r 0) (prs NT cp d As r 1)) (fun r n => fL (get [] r 0) fun t => enc NT cp d n t) (itB cp As K)
def gX (NT : T4) (cp : List ℕ) (d : ℕ) (K t u : List ℕ) : List (List ℕ) := flt (fun r => fL (get [] r 1) fun lo => fL (get [] r 2) fun hi => cntP NT lo hi) (fun r n => fL (get [] r 0) fun t => enc NT cp d n t) (bxs cp [t, [0, 0, 0, 0], u] K)
def gc (d : ℕ) (S g : List ℕ) : ℕ := an (fun p => Nat.mul (get 0 g (Nat.succ p)) (get 0 S p)) (List.range d) 0
def gp (d i : ℕ) (S g : List ℕ) : ℕ := an (fun p => Nat.mul (get 0 g (Nat.add i p)) (get 0 S p)) (4 :: lvs d) 0
def g1 (d : ℕ) (S R g : List ℕ) : ℕ := Nat.add (gc d S g) (gp d 1 R g)
def g2 (d : ℕ) (S R Q g : List ℕ) : ℕ := Nat.add (gc d S g) (Nat.add (gp d 1 R g) (gp d 6 Q g))
def xT (A : ℕ) (Φ : List ℕ → ℕ) (G : List (List ℕ)) : List ℕ := xG A (fun g => get 0 g 0) Φ G z12
section
variable (NT : T4) (cp : List ℕ) (d n : ℕ)
end
def Rw (NT : T4) (cp : List ℕ) (d : ℕ) (Φ Ψ : List ℕ → ℕ) : Prop := ∀ n t, Ψ (enc NT cp d n t) = Φ t
def gCl (NT : T4) (cp : List ℕ) (d : ℕ) (l : List (List (List ℕ))) : T4 := List.rec (motive := fun _ => T4) []
  (fun r _ ih => fL (get [] r 1) fun u => cond (Nat.beq (nlk NT u) 0) ih ((fL (get [] r 0) fun t => mp (fun K => cond (emp K) [] (gX NT cp d K t u)) (sbs (lvs d))) :: ih)) l
def gC (NT : T4) (cp : List ℕ) (d : ℕ) (As : List ℕ) (s : ℕ) : T4 := gCl NT cp d (cls cp As s)
def cT (A i j : ℕ) (Φ Ψ : List ℕ → ℕ) (l : T4) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
  (fun r _ ih acc => fL (xT A Φ (get [] r i)) fun x => fL (xT A Ψ (get [] r j)) fun y => fL (bcP A x y) fun v => fL (tab A fun a => Nat.add (get 0 acc a) (get 0 v a)) ih) l
def oT (A i j : ℕ) (Φ Ψ : List ℕ → ℕ) (C : List T4) : List ℕ := sbL A (cT A i j Φ Ψ (get [] C 0) z12) (cT A i j Φ Ψ (get [] C 1) z12)
def gAs (NT : T4) (cp : List ℕ) (d : ℕ) (As : List ℕ) : T4 := [mp (gB NT cp d As) (sbs (lvs d)), mp (fun K => gB NT cp d As (d :: K)) (sbs (lvs d))]
def gCs (NT : T4) (cp : List ℕ) (d : ℕ) (As : List ℕ) : List T4 := [gC NT cp d As 0, gC NT cp d As 1]
def nsb (d : ℕ) : List ℕ := List.range (Nat.pow 2 (Nat.sub 3 d))
def p0 (A d i j : ℕ) (S R : List ℕ) (G : T4) (C : List T4) : List ℕ := cond (Nat.beq j 0) (xT A (g2 d S S R) (get [] (get [] G 0) i))
  (cond (Nat.beq i 0) (xT A (g2 d S R S) (get [] (get [] G 0) j)) (oT A i j (g1 d S S) (gp d 1 R) C))
def kyB (A n : ℕ) (W : List ℕ) (e d : ℕ) (S R As : List ℕ) (G : T4) (C : List T4) : List (List (List ℕ)) :=
  app (fm (fun i => mp (fun j => fL (get [] (sbs (lvs d)) i) fun K => fL (get [] (sbs (lvs d)) j) fun L => kyE (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) (p0 A d i j S R G C) (bcP n (bcP n (shL n W d As) (sdL n W d 0 K)) (sdL n W d e L))) (nsb d)) (nsb d))
  (kyE (lnL As) (xT A (gc d S) (get [] (get [] G 0) 0)) (bcP n (bcP n (shL n W d As) (sxL n W d 0)) (sxL n W d e)) ::
  app (mp (fun i => fL (get [] (sbs (lvs d)) i) fun K => kyE (Nat.succ (Nat.add (lnL As) (lnL K))) (xT A (g1 d S S) (get [] (get [] G 1) i)) (bcP n (bcP n (shL n W d As) (sdL n W d 0 K)) (sxL n W d e))) (nsb d))
    (mp (fun i => fL (get [] (sbs (lvs d)) i) fun K => kyE (Nat.succ (Nat.add (lnL As) (lnL K))) (xT A (g1 d S R) (get [] (get [] G 1) i)) (bcP n (bcP n (shL n W d As) (sxL n W d 0)) (sdL n W d e K))) (nsb d)))
def kyG (A n : ℕ) (W : List ℕ) (e d : ℕ) (G : List T4) (C : List (List T4)) : List (List (List ℕ)) := fL (swL W 0) fun S => fL (swL W e) fun R =>
  fm (fun i => fL (get [] (sbs (List.range d)) i) fun As => kyB A n W e d S R As (get [] G i) (get [] C i)) (List.range (Nat.pow 2 d))
def gTB (NT : T4) (cp : List ℕ) (d : ℕ) : List T4 := mp (gAs NT cp d) (sbs (List.range d))
def gTC (NT : T4) (cp : List ℕ) (d : ℕ) : List (List T4) := mp (gCs NT cp d) (sbs (List.range d))
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
end
end P512G
