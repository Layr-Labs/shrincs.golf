import ShrincsGolfCandidate.S2795.PairKTb
import ShrincsGolfCandidate.S2795.PairChain
/-! # Round 1 of the pair table in steps (`PairKStA.lean`)

`rnd1 q` computes the integers of round 1 at load `q` with compiled code and writes them as literals; the checks `st*` verify them in the kernel, each in a theorem of its own. -/
namespace P512K
open P512G P512S PD0
set_option exponentiation.threshold 100000
def eq3 : P512K.T3 → P512K.T3 → Bool := eqL (eqL (eqL Nat.beq))
/-- Integers of round 1. `d`: packed rows `[s][H]`. -/
structure Ck where
  W : P512K.T3
  G : P512K.T3
  VX : P512K.T3
  VO : P512K.T3
  Y : P512K.T3
  bW : P512K.T3
  bG : P512K.T3
  bX : P512K.T3
  bO : P512K.T3
  bH : P512K.T3
  bD : P512K.T3
  F1 : P512K.T3
  F2 : P512K.T3
  d : T2
  DT : P512K.T3
  DS : P512K.T3
  D8 : P512K.T3
  o : Out
def eDq (S : St) : ℕ := 2 *. S.eW -. 82
/-- Raised tables. -/
def stA (q : ℕ) (S : St) (c : Ck) : Bool := bd3 (2 ^. 64) c.W &. bd3 (2 ^. 64) c.G &. bd3 (2 ^. 64) c.VX &. bd3 (2 ^. 64) c.VO &. bd3 (2 ^. 64) c.Y &.
  ckG q S.W c.W &. ckG q S.X c.G &. ckG q S.V c.VX &. ckG q S.O c.VO &. ckG q S.Y c.Y &. ckM q c.W &. ckM q c.G &. ckM q c.Y &. ckB q 3994 c.Y &. ckH q 1229 c.W &. ckH q 1229 c.G &. ckH q 1382 c.VX &. ckH q 1536 c.VO &. ckH q 1229 c.Y
/-- Means. -/
def stB (w A G M q : ℕ) (T b : P512K.T3) : Bool := eq3 (bT w A G M q T) b &. bd3 (2 ^. 74) b
/-- A merge family; its table is symmetric. -/
def stF (q : ℕ) (K1 : P512K.T3) (f : FamL) (F : P512K.T3) : Bool := fam q K1 f false fun F' _ _ => eq3 F' F
def stS (q : ℕ) (F : P512K.T3) : Bool := al (fun x => al (fun z => eqL Nat.beq (get [] (get [] F x) z) (get [] (get [] F z) x)) (List.range (Nat.succ (q -. x)))) (List.range (Nat.succ q))
def dLq (q : ℕ) (S : St) (c : Ck) (s H : ℕ) : List ℕ := dL q S.eW S.eG (eDq S) c.bW c.bG c.F1 c.F2 (pwL q (fU S.f1) (2 ^. 19)) (pwL q (fC S.f1) (2 ^. 23)) (pwL q (fU S.f2) (2 ^. 19)) (pwL q (fC S.f2) (2 ^. 23)) (2 *. S.g1 +. 180) (2 *. S.g2 +. 180) s H
/-- Two leaves, `s` from `a`, `n` values. -/
def stD (q : ℕ) (S : St) (c : Ck) (a n : ℕ) : Bool := fL (pwL q (fU S.f1) (2 ^. 19)) fun u1 => fL (pwL q (fC S.f1) (2 ^. 23)) fun c1 => fL (pwL q (fU S.f2) (2 ^. 19)) fun u2 => fL (pwL q (fC S.f2) (2 ^. 23)) fun c2 => fN S.eW fun eW => fN S.eG fun eG => fN (eDq S) fun eD => fN (2 *. S.g1 +. 180) fun e1 => fN (2 *. S.g2 +. 180) fun e2 =>
  al (fun i => fN (a +. i) fun s => al (fun H => fL (dL q eW eG eD c.bW c.bG c.F1 c.F2 u1 c1 u2 c2 e1 e2 s H) fun l => bd (2 ^. 67) l &. Nat.beq (rk B7 l 0) (get 0 (get [] c.d s) H)) (List.range (Nat.succ (q -. s)))) (List.range n)
/-- `l + 8`. -/
def kq (q : ℕ) (S : St) (T : T2) (c b H : ℕ) : ℕ := k8 q (eDq S) (t8 q T (e8 q S.n1.E)) (t8 q T (e8 q S.n2.E)) (pwL q (14 *. S.n1.e0 +. 2 *. S.n1.be) (2 ^. 20)) (pwL q (14 *. S.n1.e0 +. 2 *. S.n1.e1) (2 ^. 20)) (pwL q (14 *. S.n2.e0 +. 2 *. S.n2.be) (2 ^. 20)) (pwL q (14 *. S.n2.e0 +. 2 *. S.n2.e1) (2 ^. 20)) (2 *. S.h1 -. 48) (2 *. S.h2 -. 48) c b H
def k8F {β : Type} (q : ℕ) (S : St) (T : T2) (k : (ℕ → ℕ → ℕ → ℕ) → β) : β := fL (e8 q S.n1.E) fun E1 => fL (e8 q S.n2.E) fun E2 => fLL (t8 q T E1) fun t1 => fLL (t8 q T E2) fun t2 =>
  fL (pwL q (14 *. S.n1.e0 +. 2 *. S.n1.be) (2 ^. 20)) fun A1 => fL (pwL q (14 *. S.n1.e0 +. 2 *. S.n1.e1) (2 ^. 20)) fun B1 => fL (pwL q (14 *. S.n2.e0 +. 2 *. S.n2.be) (2 ^. 20)) fun A2 => fL (pwL q (14 *. S.n2.e0 +. 2 *. S.n2.e1) (2 ^. 20)) fun B2 =>
  fN (eDq S) fun eD => fN (2 *. S.h1 -. 48) fun h1 => fN (2 *. S.h2 -. 48) fun h2 => k (k8 q eD t1 t2 A1 B1 A2 B2 h1 h2)
/-- The 15 other leaves. -/
def stT (q : ℕ) (S : St) (L : Lc) (c : Ck) : Bool := bd2 (2 ^. 112) S.n1.E &. bd2 (2 ^. 112) S.n2.E &. Nat.ble 48 (2 *. S.h1) &. Nat.ble 48 (2 *. S.h2) &. k8F q S L.T8 (fun k => eq3 (t3b q fun c' b H => d14 L.T c.d c' b H +. k c' b H) c.DT) &.
  eq3 (t3b q fun c' b H => d14 L.S c.d c' b H) c.DS &. k8F q S L.S8 fun k => eq3 (t3b q k) c.D8
/-- One target. -/
def stM (q : ℕ) (S : St) (e κ : ℕ) (D K : T3) (K1 : T2) (M : P512K.T3) : Bool := fN (eDq S) fun eD => fLL (rb q K) fun r => fL3 (t3b q fun c b H => rs eD e (g3 D c b H) +. dr K1 r c b H) fun M' => ckG q M' M &. ckH q κ M
/-- Product tables. -/
def stP (q : ℕ) (K : List (ℕ × T2)) (b P : P512K.T3) : Bool := fLL (rb q b) fun r => fL3 (pR q K r) fun P' => ckG q P' P &. ckM q P &. ckB q 4096 P &. ckH q 1229 P &. bd3 (2 ^. 69) P
/-- Two owners of one group. -/
def stU (q : ℕ) (S : St) (J b D D8 : P512K.T3) (U : List P512K.T3) : Bool := fN (eDq S) fun eD => fN S.eV fun eV => fLL (rb q b) fun X => al (fun a => al (fun a' => al (fun c => ev (get [] (get [] D a) (a' +. c)) fun p => ev (get [] (get [] D a') (a +. c)) fun r => ev (get [] (get [] D8 a) (a' +. c)) fun p' => ev (get [] (get [] D8 a') (a +. c)) fun r' =>
  ev (get [] (get [] (get [] U a) a') c) fun u => fN (get 0 (get [] (get [] J a) a') c) fun jr => al (fun H => Nat.ble (dt 144 (a +. a' +. c) jr (get 0 (get [] X (a +. a' +. c)) H) +. hm (get 0 p 0) (get 0 r 0) (get 0 p H) (get 0 r H) eD eV +. hm (get 0 p' 0) (get 0 r' 0) (get 0 p' H) (get 0 r' H) eD eV) (get 0 u H) &.
    Nat.ble (get 0 u (Nat.succ H) *. 1024) (1229 *. get 0 u H)) (List.range (Nat.succ (q -. a -. a' -. c)))) (List.range (Nat.succ (q -. a -. a')))) (List.range (Nat.succ (mn (q -. a) 8)))) (List.range (Nat.succ (mn q 8)))

/-! ### Literals -/
/- The same tables as `fam`, `bT`, `rzY`, in code that compiles well. Nothing is proved about them: the checks read only the literals. -/
def famT (q : ℕ) (K1 : P512K.T3) (f : FamL) : P512K.T3 :=
  let p := (List.range (q + 1)).map fun k => cl (f.e0 ^ k * 2 ^ 24) (2 ^ (16 * k))
  let w := (List.range (q + 1)).map fun j => cl (2 ^ 48) (fct j)
  let Q := (List.range (q + 1)).map fun x => (List.range (q + 1)).map fun y => ((List.range (q - x + 1)).map fun j => if y ≤ x + j then rd3 K1 x j y * get 0 p (x + j - y) * get 0 w j * B9 ^ j else 0).sum
  fF2 q f.E Q (pk B9 (eL q (fG f) (2 ^ 19)))
def bTg (w A G M q : ℕ) (T : P512K.T3) : P512K.T3 :=
  let Rk := T.map fun R => R.map fun r => (r.take 29).foldr (fun a s => a + 2 ^ w * s) 0
  (List.range (q + 1)).map fun x => let LO := its (stp w (29 * w) 0 1 7) (q - x) (pk0 w Rk q x)
    (List.range (q - x + 1)).map fun O => let LH := its (stp w (29 * w) A A G) (q - x - O) (get 0 LO O); (List.range (q - x - O + 1)).map fun H => cl (md w (get 0 LH H)) (M ^ H * 8 ^ O)
def zmg (l m : List ℕ) : List ℕ := (List.range l.length).map fun i => max (get 0 l i) (get 0 m i)
def rzg (kh kb : ℕ) (T : P512K.T3) : P512K.T3 :=
  let f := fun R : T2 => sL (fun p r => hcl kh (zmg r (p.map fun a => cl (a * 1024) kb))) (sL (fun p r => rv (sc mx (zmg r p) 0 [])) R [] []) [] []
  T.map fun R => f (f R)
def gen1 (q : ℕ) (S : St) (L : Lc) : List (String × P512K.T3) × T2 × List P512K.T3 := Id.run do
  let W := rzg 1229 (2 ^. 200) S.W; let G := rzg 1229 (2 ^. 200) S.X; let VX := rzH 1382 S.V; let VO := rzH 1536 S.O; let Y := rzg 1229 3994 S.Y
  let B := bTg 272 1 14 16 q; let bW := B W; let bG := B G; let bX := B VX; let bO := B VO; let bH := B Y; let bD := bTg 544 1024 14746 16384 q Y
  let F1 := famT q L.K1 S.f1; let F2 := famT q L.K1 S.f2
  let c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, [], [], [], [], ⟨[], [], [], [], []⟩⟩
  let eD := eDq S
  let u1 := pwL q (fU S.f1) (2 ^ 19); let c1 := pwL q (fC S.f1) (2 ^ 23); let u2 := pwL q (fU S.f2) (2 ^ 19); let c2 := pwL q (fC S.f2) (2 ^ 23)
  let d := (List.range (q + 1)).map fun s => (List.range (q - s + 1)).map fun H => rk B7 (dL q S.eW S.eG eD bW bG F1 F2 u1 c1 u2 c2 (2 * S.g1 + 180) (2 * S.g2 + 180) s H) 0
  let DT := k8F q S L.T8 fun k => t3b q fun c' b H => d14 L.T d c' b H + k c' b H
  let DS := t3b q fun c' b H => d14 L.S d c' b H
  let D8 := k8F q S L.S8 fun k => t3b q k
  let rX := rb q bX; let rO := rb q bO; let rH := rb q bH; let rD := rb q bD
  let MO := rzH 1382 (t3b q fun c b H => rs eD S.eO (g3 DT c b H) + dr L.KO rO c b H)
  let MT := rzH 1434 (t3b q fun c b H => rs eD S.eV (g3 DT c b H) + dr L.KV rX c b H)
  let PH := rzg 1229 4096 (pR q L.KH rH); let PD := rzg 1229 4096 (pR q L.KD rD)
  return ([("W", c.W), ("G", G), ("VX", VX), ("VO", VO), ("Y", Y), ("bW", bW), ("bG", bG), ("bX", bX), ("bO", bO), ("bH", bH), ("bD", bD), ("F1", F1), ("F2", F2), ("DT", DT), ("DS", DS), ("D8", D8), ("MO", MO), ("MT", MT), ("PH", PH), ("PD", PD)], d, uT q eD S.eV L.J rX DS D8)
open Lean Meta Elab
/-- Read a closed number or list. -/
def rdN (env : Environment) (e : Expr) : MetaM ℕ := do
  match ← ofExceptKernelException (Lean.Kernel.whnf env {} e) with
  | .lit (.natVal n) => return n
  | w => if w.isConstOf ``Nat.zero then return 0 else throwError "no number"
partial def rdL {α : Type} (f : Expr → MetaM α) (env : Environment) (e : Expr) : MetaM (List α) := do
  let w ← ofExceptKernelException (Lean.Kernel.whnf env {} e)
  match w.getAppFnArgs with
  | (``List.cons, #[_, a, l]) => return (← f a) :: (← rdL f env l)
  | (``List.nil, _) => return []
  | _ => throwError "no list"
def rdSt (env : Environment) (e : Expr) : MetaM St := do
  let n := rdN env; let l1 := rdL n env; let l2 := rdL l1 env; let l3 := rdL l2 env
  let p := fun s => mkApp (mkConst (``St ++ s)) e
  let F := fun (s : Name) => do
    let x := p s; let r := fun t => n (mkApp (mkConst (``FamL ++ t)) x)
    return (⟨← l2 (mkApp (mkConst ``FamL.E) x), ← r `be, ← r `e1, ← r `e0, [], [], 0⟩ : FamL)
  return ⟨← l3 (p `W), ← l3 (p `X), [], ← l3 (p `Y), [], ← n (p `eW), ← n (p `eG), ← n (p `eY), ← F `f1, ← F `f2, ← n (p `g1), ← n (p `g2), ← l3 (p `V), ← l3 (p `O), ← n (p `eV), ← n (p `eO), [], 0, 0, 0, ← F `n1, ← F `n2, ← n (p `h1), ← n (p `h2)⟩
def unpackRow (w mask : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => Nat.land x mask :: unpackRow w mask k (Nat.shiftRight x w)

class RlP (α : Type) where
  ty : Expr
  ex : α → Expr

private def mkNatListE (ys : List Nat) : Expr :=
  let nat := mkConst ``Nat
  if ys.length ≤ 2 then
    ys.foldr (fun a e => mkApp3 (mkConst ``List.cons [.zero]) nat (mkRawNatLit a) e) (mkApp (mkConst ``List.nil [.zero]) nat)
  else
    let mx := ys.foldl max 0
    if mx == 0 then
      mkApp3 (mkConst ``List.replicate [.zero]) nat (mkRawNatLit ys.length) (mkRawNatLit 0)
    else
      let w := mx.log2 + 1
      if w * ys.length > 8192 then
        ys.foldr (fun a e => mkApp3 (mkConst ``List.cons [.zero]) nat (mkRawNatLit a) e) (mkApp (mkConst ``List.nil [.zero]) nat)
      else
        let mask := (1 <<< w) - 1
        let packed := ys.foldr (fun v acc => (acc <<< w) ||| v) 0
        mkApp4 (mkConst ``unpackRow) (mkRawNatLit w) (mkRawNatLit mask) (mkRawNatLit ys.length) (mkRawNatLit packed)

instance : RlP (List ℕ) := ⟨mkApp (mkConst ``List [.zero]) (mkConst ``Nat), mkNatListE⟩
instance {α : Type} [r : RlP α] : RlP (List α) :=
  ⟨mkApp (mkConst ``List [.zero]) r.ty,
   fun l => l.foldr (fun a e => mkApp3 (mkConst ``List.cons [.zero]) r.ty (r.ex a) e) (mkApp (mkConst ``List.nil [.zero]) r.ty)⟩

def addL {α : Type} [r : RlP α] (n : Name) (a : α) : CoreM Unit := addDecl (.defnDecl { name := n, levelParams := [], type := r.ty, value := r.ex a, hints := .regular 1, safety := .safe })
end P512K
