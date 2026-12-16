-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 15, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
/- The two middle checks use the same binomial and weight rows across depths
   and loads. Replace their dot products with linear forms, and evaluate each
   fixed triangular table as a quadratic form on the current row. -/
namespace PDW.RowEval
open CwCut P512 P512S
open PD0 hiding KS KT M2.SQ M2.TJ MM.K2g MM.TS
open ShrincsGolfCandidate.M167_2832.SplitFast (mp)

abbrev Plans := List (List Nat → Nat)
theorem lookup {α : Type} (f : List α → List Nat → Nat) (r : List (List α)) (n : Nat) :
    nthFast (f []) (r.map f) n = f (nthFast [] r n) := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    have step {α : Type} (l : List α) : dp (n+1) l = dp n (tl l) := by
      clear ih
      induction n with
      | zero => rfl
      | succ n h => exact congrArg tl h
    unfold nthFast
    rw [step, step]
    cases r with
    | nil => exact ih []
    | cons a r => exact ih r

-- Generate candidate expressions only. The equalities below check their coefficients.
open Lean Elab Command in
run_cmd do
  let n := mkConst ``Nat
  let ty := mkApp (mkConst ``List [.zero]) n
  let tyf ← liftCoreM do mkArrow ty n
  for (label, wh) in [(`binForms, false), (`weightForms, true)] do
    let mut rows := #[]
    let pw := PairCk.pws 458752 28 (2^40)
    for i in [:28] do
      let mut a := 1
      let mut terms := #[]
      let mut arg := mkBVar 0
      for j in [:i+1] do
        let c := a * (if wh then pw[i-j]! else 7^(i-j))
        let cell := mkApp3 (mkConst ``CwCut.hd) n (mkRawNatLit 0) arg
        terms := terms.push (mkApp2 (mkConst ``Nat.mul) (mkRawNatLit c) cell)
        arg := mkApp2 (mkConst ``P512.tl) n arg
        a := a * (i-j) / (j+1)
      rows := rows.push (mkLambda `v BinderInfo.default ty
        (terms.foldr (fun t z => mkApp2 (mkConst ``Nat.add) t z) (mkRawNatLit 0)))
    PairCk.add ((← getCurrNamespace) ++ label) (mkConst ``Plans) (rows.foldr (fun x z => mkApp3 (mkConst ``List.cons [.zero]) tyf x z) (mkApp (mkConst ``List.nil [.zero]) tyf))
/-- Precompute each triangular quadratic form as a function of the input row.
    The missing entries of a short row contribute zero. -/
noncomputable def quad (A : List (List Nat)) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun r _ ih U => Nat.add (Nat.mul (dtFast r U) (hd 0 U)) (ih (tl U))) A

theorem quad_eq (A : List (List Nat)) : dt2Fast A = quad A := by
  have zero (L : List (List Nat)) : quad L [] = 0 := by
    induction L with
    | nil => rfl
    | cons h t ih =>
      change dtFast h [] * 0 + quad t [] = 0
      rw [ih, Nat.mul_zero]
  funext U
  induction A generalizing U with
  | nil => rfl
  | cons r t ih =>
    cases U with
    | nil => exact (zero _).symm
    | cons u v => exact congrArg (Nat.add (Nat.mul (dtFast r (u::v)) u)) (ih v)



open Lean Elab Command in
run_cmd do
  let n := mkConst ``Nat
  let ty := mkApp (mkConst ``List [.zero]) n
  let tyf ← liftCoreM do mkArrow ty n
  let cell := fun x => mkApp3 (mkConst ``CwCut.hd) n (mkRawNatLit 0) x
  let next := fun x => mkApp2 (mkConst ``P512.tl) n x
  let sum := fun (terms : Array Expr) =>
    terms.foldr (fun t z => mkApp2 (mkConst ``Nat.add) t z) (mkRawNatLit 0)
  for (label, key) in [(`tsForms, ``PDW.MM.TS), (`sqForms, ``PDW.M2.SQ)] do
    let mut rows := #[]
    for A in PairCk.rd3 (← getConstInfo key).value?.get! do
      let mut v := mkBVar 0
      let mut terms := #[]
      for r in A do
        let mut u := v
        let mut ds := #[]
        for c in r do
          ds := ds.push (mkApp2 (mkConst ``Nat.mul) (mkRawNatLit c) (cell u))
          u := next u
        terms := terms.push (mkApp2 (mkConst ``Nat.mul) (sum ds) (cell v))
        v := next v
      rows := rows.push (mkLambda `v BinderInfo.default ty (sum terms))
    PairCk.add ((← getCurrNamespace) ++ label) (mkConst ``Plans) (ShareCommon.shareCommon' (rows.foldr (fun x z => mkApp3 (mkConst ``List.cons [.zero]) tyf x z) (mkApp (mkConst ``List.nil [.zero]) tyf)))
theorem ts_eq : MM.TS.map quad = tsForms := by rfl
theorem sq_eq : M2.SQ.map quad = sqForms := by rfl
noncomputable def layPlan (q : ℕ) (bins : Plans) (V : List (List (List ℕ))) (o : ℕ) : List (List ℕ) :=
  mp (fun x => mp (fun row => nthFast (dtFast []) bins o row) (tk (Nat.succ (Nat.sub (Nat.sub q x) o)) (nthFast [] V x)))
    (List.range (cond (Nat.ble (Nat.sub q o) 8) (Nat.succ (Nat.sub q o)) 9))
noncomputable def ubarPlan (sh : ℕ) (wh : List ℕ → ℕ) (s : ℕ) (L : List (List ℕ)) : List ℕ := mp (fun l => Nat.succ (Nat.div (wh l) sh)) (tk (Nat.succ s) L)
noncomputable def mDDPlan (forms : Plans) (wh : Plans) (q : ℕ) (z : MSc) (bins : Plans) (P1 : List (List ℕ)) (TS : List (List (List ℕ))) (f1 f2 : FamL) (W X : List (List (List ℕ)))
    (k : List (List ℕ) → ℕ) : ℕ :=
  cond (scC z) (
  pass (chT q) fun ch => ctrFast q z.d1 ch P1 f1 fun ET1 => ctrFast q z.d2 ch P1 f2 fun ET2 =>
  pass (pws (kU f1) (Nat.succ q) (Nat.pow 2 24)) fun u1 => pass (pws (kU f2) (Nat.succ q) (Nat.pow 2 24)) fun u2 =>
  pass (pws (kO f1) (Nat.succ q) (Nat.pow 2 24)) fun o1 => pass (pws (kO f2) (Nat.succ q) (Nat.pow 2 24)) fun o2 =>
  cond (allL (below (Nat.pow 2 46)) [u1, u2, o1, o2]) (
  pass (tsUFast q TS u1) fun T1 => pass (tsUFast q TS u2) fun T2 =>
  pass (mp (layPlan q bins W) (List.range (Nat.succ q))) fun LW => pass (mp (layPlan q bins X) (List.range (Nat.succ q))) fun LX =>
  mapF (fun s k => pass (Nat.pow 2 (Nat.add 40 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
    mapF (fun h k => pass (ubarPlan sh (nthFast (dtFast []) wh h) s (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] LW (Nat.sub (Nat.sub q s) h)))) fun U =>
      pass (ubarPlan sh (nthFast (dtFast []) wh h) s (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] LX (Nat.sub (Nat.sub q s) h)))) fun V =>
      pass (Nat.add (Nat.add (Nat.mul (nthFast (quad []) forms s U) (Nat.pow 2 z.A)) (Nat.mul (nthFast (quad []) forms s V) (Nat.pow 2 z.B)))
        (Nat.add (Nat.mul (ddtFast (nthFast [] T1 s) (nthFast [] ET1 h)) (Nat.mul (nthFast 0 o1 (Nat.sub (Nat.sub q s) h)) (Nat.pow 2 z.c1)))
          (Nat.mul (ddtFast (nthFast [] T2 s) (nthFast [] ET2 h)) (Nat.mul (nthFast 0 o2 (Nat.sub (Nat.sub q s) h)) (Nat.pow 2 z.c2))))) k)
    (List.range (Nat.succ (Nat.sub q s))) k) (List.range (Nat.succ q)) k) 0) 0
noncomputable def mVVPlan (wh : Plans) (q c t : ℕ) (bins : Plans) (K2 DD : List (List ℕ)) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  cond (Nat.ble c 130) (pass (Nat.pow 2 t) fun T => pass (mp (layPlan q bins V) (List.range (Nat.succ q))) fun LV =>
  mapF (fun s k => pass (Nat.pow 2 (Nat.add 40 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
    mapF (fun h k => pass (ubarPlan sh (nthFast (dtFast []) wh h) s (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] LV (Nat.sub (Nat.sub q s) h)))) fun U =>
      pass (Nat.add (nthFast 0 (nthFast [] DD s) h) (Nat.mul (dtFast (nthFast [] K2 s) U) (Nat.pow 2 c))) fun N => urowFast T (cond (Nat.ble s 7) (Nat.succ s) 9) N [] k)
    (List.range (Nat.succ (Nat.sub q s))) k) (List.range (Nat.succ q)) fun R =>
  pass (mp (fun c => mp (mp fun r => nthFast 0 r c) (dp c R)) (List.range 9)) k) 0
noncomputable def mRPlan (forms : Plans) (bins wh : Plans) (q : ℕ) (z : MSc) (cV tV cO tO : ℕ) (KT TS : List (List (List ℕ))) (K2 : List (List ℕ)) (f1 f2 : FamL) (W X V O : List (List (List ℕ)))
    (k : List (List (List ℕ)) → List (List (List ℕ)) → ℕ) : ℕ :=
  pass W fun W => pass X fun X => pass V fun V => pass O fun O => cond (mInFast q W X V O) (
  pass KT fun KT => pass (cntrFast q 65536 KT) fun P1 => cond (lowR q 65536 P1) (
  pass TS fun TS => pass K2 fun K2 =>
  mDDPlan forms wh q z bins P1 TS f1 f2 W X fun D => mVVPlan wh q cV tV bins K2 D V fun V => mVVPlan wh q cO tO bins K2 D O fun O => k V O) 0) 0
noncomputable def bMPlan (forms : Plans) (bins wh : Plans) (q : ℕ) (KT TS : T3) (K2 : List (List ℕ)) (S' S : St) (P : Par) : Bool :=
  pass P.cV fun cV => pass P.tV fun tV => pass P.cO fun cO => pass P.tO fun tO =>
  Nat.beq (mRPlan forms bins wh q P.z cV tV cO tO KT TS K2 S'.f1 S'.f2 S'.W S'.X S'.V S'.O (mEndFast q S.V S.O)) 1

theorem layEq (q : Nat) (r : List (List Nat)) (V : T3) : layPlan q (r.map dtFast) V = layFast q r V := by
  funext o
  simp only [layPlan, layFast, lookup]

theorem bMEq (q : Nat) (KT : T3) (TS : T3) (K2 : List (List Nat)) (X Y : St) (P : Par) :
    bM q KT TS K2 X Y P = bMPlan (TS.map quad) ((binL q).map dtFast) ((wHsFast q 65536).map dtFast) q KT TS K2 X Y P := by
  rw [bM_cut]
  simp only [bMFast, bMPlan, mRFast, mRPlan, mDDFast, mDDPlan, mVVFast, mVVPlan,
    layEq, ubarPlan, ubarFast, pass, quad_eq, lookup]

noncomputable def m2RPlan (forms bins wh : Plans) (q : ℕ) (TJ : List (List ℕ)) (R pe : List ℕ) (np : List ℕ) (sT : ℕ) (Y V : List (List (List ℕ))) : Bool :=
  pass (mp (layPlan q bins Y) (List.range (Nat.succ q))) fun LY => pass (mp (layPlan q bins V) (List.range (Nat.succ q))) fun LV =>
  allL (fun s => pass (Nat.pow 2 (Nat.add 40 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
    allL (fun h => pass (ubarPlan sh (nthFast (dtFast []) wh h) s (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] LY (Nat.sub (Nat.sub q s) h)))) fun U =>
      pass (ubarPlan sh (nthFast (dtFast []) wh h) s (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] LV (Nat.sub (Nat.sub q s) h)))) fun VV =>
      pass (Nat.add (Nat.mul sT (dtFast (nthFast [] TJ s) VV)) (nthFast (quad []) forms s U)) fun A => pass (Nat.mul (nthFast 0 R s) (nthFast 0 pe h)) fun B => sleqFast (nthFast 0 np s) A B)
      (List.range (Nat.succ (Nat.sub q s)))) (List.range (Nat.succ q))
noncomputable def bM2Plan (forms bins wh : Plans) (q : ℕ) (TJ : List (List ℕ)) (S' S : St) (P : Par) : Bool :=
  cond (m2CFast q P.R P.pe P.np S'.Y S'.V) (cond (fitCFast q P.g P.R P.pe S.E S.e2 S.e1)
    (pass TJ fun TJ => pass S'.Y fun Y => pass S'.V fun V => pass P.R fun R => pass P.pe fun pe => pass P.np fun np => pass P.t fun t =>
      m2RPlan forms bins wh q TJ R pe np (Nat.pow 2 t) Y V) false) false
theorem bM2Eq (q : Nat) (SQ : T3) (TJ : List (List Nat)) (X Y : St) (P : Par) :
    bM2 q SQ TJ X Y P = bM2Plan (SQ.map quad) ((binL q).map dtFast) ((wHsFast q 65536).map dtFast) q TJ X Y P := by
  rw [bM2_cut]
  simp only [pass, layEq, bM2Fast, bM2Plan, m2RFast, m2RPlan, ubarPlan, ubarFast, quad_eq, lookup]
end PDW.RowEval


/- Row closure, Newton steps and the merge row always pass one result to
   the continuation. Compute those lists directly. Keep the tests and
   their failure cases at the original call sites. -/
namespace PDW.RowEval
open CwCut P512 P512S
open PD0 hiding KS KT M2.SQ M2.TJ MM.K2g MM.TS
open ShrincsGolfCandidate.M167_2832.SplitFast (mp)

noncomputable def sealRow (K : Nat) (l : List Nat) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun a _ ih m => pass (mx2 m a) fun m => pass (ih m) fun r =>
      (List.rec (motive := fun _ => ℕ) m (fun c _ _ => mx2 m (Nat.div (Nat.add (Nat.mul c 65536) (Nat.sub K 1)) K)) r) :: r) l
noncomputable def clo3FastR (K : Nat) (V : T3) (k : T3 → Nat) : Nat :=
  cond (Nat.ble 65536 K) (k (mp (mp fun r => sealRow K r 0) V)) 0
noncomputable def newton (v x : Nat) := newt v (newt v (newt v x))
noncomputable def combineRow (T1 T2 z1 z2 : ℕ) (l : List ℕ) : List ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun _ _ => [])
    (fun x _ ih c d => pass (Nat.succ (Nat.div (Nat.mul z1 (hd 0 c)) T1)) fun a => pass (Nat.succ (Nat.div (Nat.mul z2 (hd 0 d)) T2)) fun b =>
      pass (Nat.add (Nat.mul x x) (Nat.add (Nat.mul a a) (Nat.mul b b))) fun v =>
      pass (newt v (Nat.succ (Nat.add x (Nat.add a b)))) fun y => newton v (newt v y) :: ih (tl c) (tl d)) l
noncomputable def xg3FastR (q : ℕ) (f1 f2 : FamL) (P1 : List (List ℕ)) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  cond (allL (gchkFast q) [f1, f2]) (cond (allL (wchkFast q) [f1, f2])
  (ztabFast q P1 f1 fun z1 => ztabFast q P1 f2 fun z2 => ctabFast q f1 fun c1 => ctabFast q f2 fun c2 =>
    pass (Nat.pow 2 f1.t) fun T1 => pass (Nat.pow 2 f2.t) fun T2 =>
    k (mp (fun c => mp (fun b => combineRow T1 T2 (nthFast 0 (nthFast [] z1 (Nat.add c b)) c) (nthFast 0 (nthFast [] z2 (Nat.add c b)) c) (nthFast [] (nthFast [] V c) b)
        (nthFast [] c1 (Nat.add c b)) (nthFast [] c2 (Nat.add c b))) (List.range (Nat.succ (Nat.sub q c)))) (List.range 9))) 0) 0
noncomputable def singleRoot (T c : ℕ) : ℕ :=
  pass (Nat.pow 2 128) fun B =>
  pass (Nat.succ (Nat.div (Nat.mod c B) T)) fun x => pass (Nat.div c B) fun c =>
  pass (Nat.succ (Nat.div (Nat.mod c B) T)) fun y => pass (Nat.succ (Nat.div (Nat.div c B) T)) fun z =>
  pass (Nat.add (Nat.mul 4 (Nat.mul x x)) (Nat.add (Nat.mul 2 (Nat.mul y y)) (Nat.mul z z))) fun v =>
  newton v (Nat.succ (Nat.div (Nat.mul 387 (Nat.add (Nat.mul 4 x) (Nat.add (Nat.mul 2 y) z))) 1024))
noncomputable def manyRoots (T n : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ) (fun _ acc => acc)
    (fun _ ih N acc => pass (Nat.pow 2 384) fun B3 => ih (Nat.div N B3) (singleRoot T (Nat.mod N B3) :: acc)) n
noncomputable def cellDFastR (T sh : ℕ) (wh Ks : List ℕ) (s : ℕ) (L : List (List ℕ)) (k : List ℕ → ℕ) : ℕ :=
  pass (mp (fun l => Nat.succ (Nat.div (dtFast wh l) sh)) (tk (Nat.succ s) L)) fun U =>
    cond (small U) (pass (dtFast Ks U) fun N => k (manyRoots T (cond (Nat.ble s 7) (Nat.succ s) 9) N [])) 0
noncomputable def nextDFastR (q K t : ℕ) (bins : List (List ℕ)) (KT V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  pass (Nat.pow 2 t) fun T => pass (wHsFast q K) fun wH => pass (cntrFast q K KT) fun PM => cond (lowR q K PM) (
  pass (mp (layFast q bins V) (List.range (Nat.succ q))) fun L =>
  mapF (fun s k1 => pass (Nat.pow 2 (Nat.add 47 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
      mapF (fun h k2 => cellDFastR T sh (nthFast [] wH h) (nthFast [] PM s) s
        (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] L (Nat.sub (Nat.sub q s) h))) fun r => k2 r)
      (List.range (Nat.succ (Nat.sub q s))) k1) (List.range (Nat.succ q)) fun W =>
  pass (mp (fun c => mp (mp fun r => nthFast 0 r c) (dp c W)) (List.range 9)) k) 0
noncomputable def d0RFastR (q : ℕ) (bins P1 : List (List ℕ)) (KT : List (List (List ℕ))) (kW tW kX tX kW' kG' : ℕ) (f1 f2 : FamL)
    (W G : List (List (List ℕ))) (k : List (List (List ℕ)) → List (List (List ℕ)) → List (List (List ℕ)) → ℕ) : ℕ :=
  nextDFastR q kW tW bins KT W fun W => clo3FastR kW' W fun W => nextDFastR q kX tX bins KT G fun X => xg3FastR q f1 f2 P1 X fun G => clo3FastR kG' G fun G => k W X G
noncomputable def sliceRFastR (q : ℕ) (KT : List (List (List ℕ))) (kW tW kX tX kW' kG' : ℕ) (f1 f2 : FamL) (W G : List (List (List ℕ)))
    (k : List (List (List ℕ)) → List (List (List ℕ)) → List (List (List ℕ)) → ℕ) : ℕ :=
  cond (shpCFast q W) (cond (shpCFast q G) (pass KT fun KT => pass (binL q) fun bins => pass (cntrFast q 65536 KT) fun P1 =>
    cond (lowR q 65536 P1) (clo3FastR kW W fun W => clo3FastR kX G fun G => d0RFastR q bins P1 KT kW tW kX tX kW' kG' f1 f2 W G k) 0) 0) 0
noncomputable def bD0FastR (q : ℕ) (KT : T3) (S' S : St) (P : Par) : Bool :=
  pass P.kW fun kW => pass P.tW fun tW => pass P.kX fun kX => pass P.tX fun tX => pass P.kW' fun kW' => pass P.kG' fun kG' =>
  Nat.beq (sliceRFastR q KT kW tW kX tX kW' kG' S'.n1 S'.n2 S'.W S'.G (dEndFast q P.i P.j P.k S.W S.X S.G S.Y)) 1

theorem mapRows {α β : Type} (f : α → β) (xs : List α) (k : List β → Nat) :
    mapF (fun a next => next (f a)) xs k = k (mp f xs) := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih => exact ih (fun ys => k (f a :: ys))

theorem seal_eq (K : Nat) (l : List Nat) (m : Nat) (k : List Nat → Nat) :
    cloFast K l m k = k (sealRow K l m) := by
  induction l generalizing m k with
  | nil => rfl
  | cons a l ih =>
    let b := mx2 m a
    exact ih b (fun r => k ((List.rec (motive := fun _ => Nat) b
      (fun c _ _ => mx2 b (Nat.div (Nat.add (Nat.mul c 65536) (Nat.sub K 1)) K)) r) :: r))

theorem closed_eq : clo3Fast = clo3FastR := by
  funext K V k
  simp only [clo3Fast, clo3FastR, seal_eq, mapRows]

theorem combine_eq (T1 T2 z1 z2 : Nat) (l c d : List Nat) (k : List Nat → Nat) :
    xgRFast T1 T2 z1 z2 l c d k = k (combineRow T1 T2 z1 z2 l c d) := by
  induction l generalizing c d k with
  | nil => rfl
  | cons x l ih =>
    let a := Nat.succ (Nat.div (Nat.mul z1 (hd 0 c)) T1)
    let b := Nat.succ (Nat.div (Nat.mul z2 (hd 0 d)) T2)
    let v := Nat.add (Nat.mul x x) (Nat.add (Nat.mul a a) (Nat.mul b b))
    let y := newt v (Nat.succ (Nat.add x (Nat.add a b)))
    exact ih (tl c) (tl d) (fun r => k (newton v (newt v y) :: r))

theorem merge_eq : xg3Fast = xg3FastR := by
  funext q f1 f2 P1 V k
  simp only [xg3Fast, xg3FastR, combine_eq, mapRows]

theorem roots_eq (T n N : Nat) (acc : List Nat) (k : List Nat → Nat) :
    rootsFast T n N acc k = k (manyRoots T n N acc) := by
  induction n generalizing N acc with
  | zero => rfl
  | succ n ih =>
    exact ih (Nat.div N (Nat.pow 2 384)) (singleRoot T (Nat.mod N (Nat.pow 2 384)) :: acc)

theorem cell_eq : cellDFast = cellDFastR := by
  funext T sh wh Ks s L k
  simp only [cellDFast, cellDFastR, roots_eq]

theorem direct_eq : bD0 = bD0FastR := by
  rw [bD0_cut]
  funext q KT X Y P
  simp only [bD0Fast, bD0FastR, sliceRFast, sliceRFastR, d0RFast, d0RFastR,
    nextDFast, nextDFastR, cell_eq, closed_eq, merge_eq]

noncomputable def cellMFastR (B T sh : ℕ) (wh Ks : List ℕ) (s : ℕ) (L : List (List ℕ)) (k : List ℕ → ℕ) : ℕ :=
  pass (mp (fun l => Nat.succ (Nat.div (dtFast wh l) sh)) (tk (Nat.succ s) L)) fun U =>
    cond (belM B U) (pass (dtFast Ks U) fun N => k (manyRoots T (cond (Nat.ble s 7) (Nat.succ s) 9) N [])) 0

noncomputable def nextMFastR (q p v K t : ℕ) (bins : List (List ℕ)) (KT V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  pass (Nat.pow 2 t) fun T => pass (Nat.pow 2 (Nat.sub 57 v)) fun B => pass (wHsFast q 65536) fun wH => pass (pws K (Nat.succ q) (Nat.pow 2 p)) fun Q =>
  pass (cntFast q Q KT) fun PM => cond (Nat.ble v 57) (cond (lowMFast q v Q KT) (
  pass (mp (layFast q bins V) (List.range (Nat.succ q))) fun L =>
  mapF (fun s k1 => pass (Nat.pow 2 (Nat.add (Nat.add 47 v) (Nat.mul 3 (Nat.sub q s)))) fun sh =>
      mapF (fun h k2 => cellMFastR B T sh (nthFast [] wH h) (nthFast [] PM s) s
        (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] L (Nat.sub (Nat.sub q s) h))) fun r => k2 r)
      (List.range (Nat.succ (Nat.sub q s))) k1) (List.range (Nat.succ q)) fun W =>
  pass (mp (fun c => mp (mp fun r => nthFast 0 r c) (dp c W)) (List.range 9)) k) 0) 0

noncomputable def m1DFastR (q p v K t w ga : ℕ) (KT Yc : List (List (List ℕ))) (g : FamL) : ℕ :=
  pass KT fun KT => pass Yc fun Yc => pass (binL q) fun bins => nextMFastR q p v K t bins KT Yc fun V => cond (fitGFast q w g.be ga g.g V) 1 0

noncomputable def bM1DFastR (q : ℕ) (KT : T3) (S' S : St) (P : Par) : Bool :=
  pass P.K fun K => cond (shpCFast q S'.Yc) (cond (monCFast q S'.Yc) (cond (cloCFast q K S'.Yc) (cond (domCFast q S'.Y S'.Yc) (cond (prdCFast q S.n2) (cond (cstC K S'.e2 S'.e1 P.ga S.n1 S.n2)
    (pass P.p fun p => pass P.v fun v => pass P.tN fun tN => pass P.w fun w => pass P.ga fun ga => Nat.beq (m1DFastR q p v K tN w ga KT S'.Yc S.n2) 1) false) false) false) false) false) false

theorem mCell_eq : cellMFast = cellMFastR := by
  funext B T sh wh Ks s L k
  simp only [cellMFast, cellMFastR, roots_eq]

theorem directM_eq : bM1D = bM1DFastR := by
  rw [bM1D_cut]
  funext q KT X Y P
  simp only [bM1DFast, bM1DFastR, m1DFast, m1DFastR, nextMFast, nextMFastR, mCell_eq]
end PDW.RowEval

namespace PDW.A91R15
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 15 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,60,60,60,62,62,63,47,55,95,92,52] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998,875230358836278945,893889190856322669] [0,24926905000433,53426767545218042,264134197377262566,556534383486854760,870941279062802498,1175162125536688204,1455018036439746489,1706099913596330662,1928759726101950596,2125388232737833354,2299033957630519314,2452751632231779290,2589328129293614122,2711194524263818315,2820424167267314307] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998,875230358836278945,893889190856322669] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998,875230358836278945,893889190856322669] [0,81172145532922,3133248891659585,7592734127712629,11474490111870963,14685959726639289,17319832048875832,19481022165339734,21262452716980095,22741198694442361,23979143289107214,25025058251269350,25917012371921372,26684620797054969,27350948713633718,27934037214260084] [65536,54,65536,53,65538,65539,1,0,1,10,10,22,22,0,0,130,68,104,68,103,44,58,16,3,70110,43,74,65536,26,60,33,63,261884,65536,184410,184410,59,57,63,64,63,66,67,66,94,92,196608] [13271923689,14019723778587,273171992869429,1318146628159595,3139337607948346,5671665851372119,8859797120488646,12649810823006364,19499519506085683,24347168855972266,29583433928575647,35166503212433723,41056368124205669,47145957063449437,13999421565222467,3] [65538,52,65539,52,132873,82025,1,0,2,37,35,35,0,40,11,163,97,128,96,127,41,60,16,3,196608,46,75,79889,27,60,35,63,242485,89162,163846,213781,61,58,68,69,67,75,76,75,92,89,196608] [32012341048,13281831061004,240152971511729,896485201202990,2027790528387830,3703323228310578,6039149851722074,9237714215906540,15354957649877907,20773581511946700,27413001488984077,35440730148441203,45039933909991710,56410597888321098,36673830214443098,2] [132873,53,82025,53,124687,74928,1,0,1,38,36,29,28,37,40,174,99,130,98,126,40,59,16,3,196608,44,75,78322,27,60,34,69,242485,82557,159074,207555,65,64,72,73,72,84,88,84,92,91,196608] [28739186347,9005795544971,148317531581607,565240711537693,1288901550916601,2354095994807221,3838242799890235,5840338692480019,9706681383996178,13134185615927077,17339853091365603,22431458936937953,28526315756323002,35752026158458873,20274382360983063,2] [124687,52,74928,53,124078,74267,0,0,1,37,35,29,19,40,36,181,97,128,93,124,41,60,16,3,196608,45,75,75281,27,60,35,73,261884,82557,159074,207555,70,68,77,77,76,93,97,93,93,91,196608] [43170004437,13937143677881,233013504215942,876803432867559,1978592115107466,3591964737999812,5805292002432798,8760095164455384,14417218436238592,19307823393804350,25225509557497974,32291909606980726,40636729095551166,50398721835905967,28834452834712803,1] [124078,51,74267,53,123402,74599,0,2,2,36,36,28,21,40,35,190,97,128,93,125,40,59,16,3,196608,45,75,75281,27,60,34,77,261884,82557,163846,207555,74,72,83,81,81,102,105,102,92,90,196608] [23689348400,9751865096543,174122267896213,660882712289906,1501627790397330,2741027924854276,4454195072888176,6765966691127601,11163283354023758,14983514170929082,19610393219973138,25139525208912293,31672888492686673,39319487712674272,24017164720667869,1] [123402,52,74599,52,123323,74851,0,2,3,33,37,29,22,40,37,199,97,128,94,126,41,60,16,3,196608,45,74,75281,27,60,33,82,261884,82557,163846,207555,78,76,88,86,85,111,113,111,92,90,196608] [18082782202,7445484952481,132969574245865,504563240939225,1146330385055474,2092394295108914,3400046088155228,5164749110790198,8521285982068525,11437309494225605,14969162536228256,19189915484268535,24177466432562384,30015095789958778,18342427738265175,1] [123323,52,74851,53,123277,74846,0,3,4,32,36,28,21,40,37,208,97,129,95,126,41,59,16,3,196608,45,75,75281,27,61,35,86,261884,82557,163846,207555,83,81,93,90,89,119,122,119,93,91,196608] [27586691166,11359472205489,202870243352951,769811636100881,1748910720733663,3192166074568342,5186869807264277,7878585203539702,12998055434686444,17444932992047747,22830489342110989,29265849942762822,36869624892339582,45768576349794769,27965105016386751,1] [123277,51,74846,53,123264,74849,0,5,5,30,36,28,20,40,36,216,97,128,94,125,40,59,16,3,196608,44,74,75281,27,60,34,91,261884,82557,163846,207555,87,85,99,94,94,128,131,128,92,90,196608] [21043800451,8665599522013,154758470098823,587257894168210,1334154857602564,2435082510191111,3956577288882539,6009622159095145,9914258370085124,13305533483379562,17412391018167714,22319447244368143,28117067838718102,34901711599311609,21322427529407460,1] [123264,52,74849,52,123259,74850,0,5,6,27,37,29,22,40,37,225,97,128,94,125,41,60,16,3,196608,45,75,75281,27,60,35,95,261884,82557,163846,207555,92,90,104,99,98,137,140,137,93,91,196608] [32110404162,13222787660368,236144047289572,896094895955449,2035778959875892,3715660943706481,6037254244611821,9169873337848363,15127685723274045,20302090334522404,26568226250639626,34055144372593271,42900680564301565,53251947119092174,32532036921757104,1] [123259,51,74850,53,123257,74850,0,7,7,26,36,28,21,40,37,234,97,128,94,126,40,59,16,3,196608,45,75,75281,27,60,34,99,261884,82557,163846,207555,96,94,110,103,103,146,148,146,92,90,196608] [24498868960,10088474746613,180168591757891,683685967945101,1553218087211777,2834892861995726,4606149649668825,6996176909781862,11541658109276850,15489401774098604,20269986897392798,25981942676518516,32730374079293291,40627418121943288,24819290630006403,1] [123257,52,74850,52,123257,74850,0,7,8,23,37,29,22,40,37,243,97,129,95,126,42,60,16,3,196608,45,74,75281,27,60,33,104,261884,82557,163846,207555,100,98,115,108,107,154,157,154,92,90,196608] [18691851670,7697189804821,137462927246233,521630928468168,1185056264386587,2162931145845499,3514340152105189,5337839976658635,8805868771078606,11817829326523305,15465214356541674,19823182162076338,24971903942681823,30996985935355029,18935961278149221,1] [123257,52,74850,53,123256,74850,0,8,9,22,36,28,21,40,37,252,98,129,95,126,41,60,16,3,196608,45,75,75281,27,60,35,108,262144,82688,163846,207555,105,103,120,112,111,163,166,163,0,0,196608] [28522665653,11745461689221,209760445087060,795978932177163,1808327301124441,3300509517547051,5362675645181665,8145224167180621,13437237301127509,18033289639354336,23598947300950272,30248901231581196,38105519177899270,47299329810127654,28894970383873695,1]

open RowEval
theorem binRows_eq : (P512.binL 15).map CwCut.dtFast = P512.tk 16 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 15 65536).map CwCut.dtFast = P512.tk 16 weightForms := by rfl

private theorem depthChecks_11 : (bD0 15 KT S12 S11 P11 &&
    (bM 15 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 15 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 15 KT S12 S11 P11 &&
    (bM1D 15 KT S12 S11 P11))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_11 : bD0 15 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 15 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 15 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 15 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 15 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 15 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 15 KT S11 S10 P10 &&
    (bM 15 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 15 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 15 KT S11 S10 P10 &&
    (bM1D 15 KT S11 S10 P10))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_10 : bD0 15 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 15 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 15 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 15 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 15 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 15 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 15 KT S10 S9 P9 &&
    (bM 15 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 15 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 15 KT S10 S9 P9 &&
    (bM1D 15 KT S10 S9 P9))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_9 : bD0 15 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 15 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 15 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 15 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 15 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 15 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 15 KT S9 S8 P8 &&
    (bM 15 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 15 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 15 KT S9 S8 P8 &&
    (bM1D 15 KT S9 S8 P8))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_8 : bD0 15 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 15 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 15 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 15 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 15 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 15 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 15 KT S8 S7 P7 &&
    (bM 15 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 15 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 15 KT S8 S7 P7 &&
    (bM1D 15 KT S8 S7 P7))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_7 : bD0 15 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 15 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 15 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 15 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 15 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 15 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 15 KT S7 S6 P6 &&
    (bM 15 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 15 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 15 KT S7 S6 P6 &&
    (bM1D 15 KT S7 S6 P6))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_6 : bD0 15 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 15 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 15 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 15 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 15 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 15 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 15 KT S6 S5 P5 &&
    (bM 15 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 15 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 15 KT S6 S5 P5 &&
    (bM1D 15 KT S6 S5 P5))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_5 : bD0 15 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 15 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 15 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 15 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 15 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 15 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 15 KT S5 S4 P4 &&
    (bM 15 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 15 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 15 KT S5 S4 P4 &&
    (bM1D 15 KT S5 S4 P4))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_4 : bD0 15 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 15 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 15 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 15 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 15 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 15 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 15 KT S4 S3 P3 &&
    (bM 15 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 15 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 15 KT S4 S3 P3 &&
    (bM1D 15 KT S4 S3 P3))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_3 : bD0 15 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 15 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 15 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 15 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 15 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 15 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 15 KT S3 S2 P2 &&
    (bM 15 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 15 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 15 KT S3 S2 P2 &&
    (bM1D 15 KT S3 S2 P2))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_2 : bD0 15 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 15 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 15 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 15 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 15 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 15 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 15 KT S2 S1 P1 &&
    (bM 15 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 15 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 15 KT S2 S1 P1 &&
    (bM1D 15 KT S2 S1 P1))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_1 : bD0 15 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 15 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 15 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 15 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 15 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 15 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 15 KT S1 S0 P0 &&
    (bM 15 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 15 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 15 KT S1 S0 P0 &&
    (bM1D 15 KT S1 S0 P0))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_0 : bD0 15 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 15 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 15 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 15 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 15 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 15 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R15
