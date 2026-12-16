-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairChain

/-!
Equivalent evaluation programs for the five middle-round checks.
Each `_cut` proves equality as functions, before any inputs have been fixed.
The arithmetic, slot widths, side conditions and rounding are unchanged.
-/
set_option maxHeartbeats 0
set_option Elab.async false
namespace CwCut
open ShrincsGolfCandidate.M167_2832.SplitFast (nth mp)
open P512 PD0 P512S

/-- Use the expression directly instead of evaluating a complete intermediate table. -/
noncomputable def pass {α β : Type} (x : α) (k : α → β) : β := k x

theorem fn_pass {β : Type} : @fn β = @pass ℕ β := funext fun l => funext (fn_eq l)
theorem fn1_pass {β : Type} : @fn1 β = @pass (List ℕ) β := funext fun l => funext (fn1_eq l)
theorem fn2_pass {β : Type} : @fn2 β = @pass (List (List ℕ)) β := funext fun l => funext (fn2_eq l)
theorem fn3_pass {β : Type} : @fn3 β = @pass (List (List (List ℕ))) β := funext fun l => funext (fn3_eq l)

/-- Take the head after a drop, so adjacent lookups can reuse the same tails. -/
noncomputable def hd {α : Type} (d : α) (l : List α) : α := List.rec d (fun a _ _ => a) l
noncomputable def nthFast {α : Type} (d : α) (l : List α) (n : ℕ) : α := hd d (dp n l)
theorem nth_cut {α : Type} : @nth α = @nthFast α := by
  funext d l n
  unfold nthFast
  have step (i : ℕ) (u : List α) : dp (i + 1) u = dp i (tl u) := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg tl ih
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n ih =>
    rw [step, ← ih]
    cases l <;> rfl

/-- Recurse only on the left. The right stream is implicitly zero-padded. -/
noncomputable def dtFast (l : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun a _ ih m => Nat.add (Nat.mul a (hd 0 m)) (ih (tl m))) l
theorem dt_cut : dt = dtFast := by
  funext l m
  have h (u : List ℕ) : dtFast u [] = 0 := by
    induction u with
    | nil => rfl
    | cons a t ih => exact (congrArg (Nat.add (a * 0)) ih).trans (by simp)
  induction l generalizing m with
  | nil => rfl
  | cons a t ih =>
    cases m with
    | nil => exact (h _).symm
    | cons b r => exact congrArg (Nat.add (a * b)) (ih r)
/-! ### Layer products and table checks -/

noncomputable def layFast (q : ℕ) (bins : List (List ℕ)) (V : List (List (List ℕ))) (o : ℕ) : List (List ℕ) :=
  mp (fun x => mp (fun row => dtFast (nthFast [] bins o) row) (tk (Nat.succ (Nat.sub (Nat.sub q x) o)) (nthFast [] V x)))
    (List.range (cond (Nat.ble (Nat.sub q o) 8) (Nat.succ (Nat.sub q o)) 9))
theorem lay_cut : lay = layFast := by
  funext q bins V o
  unfold lay layFast
  simp only [nth_cut, dt_cut]

noncomputable def dt2Fast (S : List (List ℕ)) (Us : List ℕ) : ℕ := List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
  (fun r _ ih U => List.rec (motive := fun _ => ℕ) 0 (fun a t _ => Nat.add (Nat.mul (dtFast r U) a) (ih t)) U) S Us
theorem dt2_cut : dt2 = dt2Fast := by
  funext S Us
  unfold dt2 dt2Fast
  simp only [dt_cut]

noncomputable def ddtFast (A : List (List ℕ)) : List (List ℕ) → ℕ := List.rec (motive := fun _ => List (List ℕ) → ℕ) (fun _ => 0)
  (fun a _ ih B => List.rec (motive := fun _ => ℕ) 0 (fun b t _ => Nat.add (dtFast a b) (ih t)) B) A
theorem ddt_cut : ddt = ddtFast := by
  funext A
  unfold ddt ddtFast
  simp only [dt_cut]

noncomputable def ubarFast (sh : ℕ) (wh : List ℕ) (s : ℕ) (L : List (List ℕ)) : List ℕ := mp (fun l => Nat.succ (Nat.div (dtFast wh l) sh)) (tk (Nat.succ s) L)
theorem ubar_cut : ubar = ubarFast := by
  funext sh wh s L
  unfold ubar ubarFast
  simp only [dt_cut]

noncomputable def wHsFast (q K : ℕ) : List (List ℕ) := (fun P => mp (fun h => mp (fun j => Nat.mul (Nat.choose h j) (nthFast 0 P (Nat.sub h j)))
  (List.range (Nat.succ h))) (List.range (Nat.succ q))) (pws (Nat.add 393216 K) (Nat.succ q) (Nat.pow 2 40))
theorem wHs_cut : wHs = wHsFast := by
  funext q K
  unfold wHs wHsFast
  simp only [nth_cut]

noncomputable def cntrFast (q K : ℕ) (KT : List (List (List ℕ))) : List (List ℕ) :=
  (fun Q => mp (fun R => mp (fun r => dtFast r Q) R) (tk (Nat.succ q) KT)) (pws K (Nat.succ q) (Nat.pow 2 24))
theorem cntr_cut : cntr = cntrFast := by
  funext q K KT
  unfold cntr cntrFast
  simp only [dt_cut]

noncomputable def gchkFast (q : ℕ) (f : FamL) : Bool := allL (fun x => allL (fun y => Nat.ble (nthFast 0 (nthFast [] f.E x) y) (Nat.mul (nthFast 0 f.g x) (nthFast 0 f.g y)))
  (List.range (Nat.succ (Nat.sub q x)))) (List.range (Nat.succ q))
theorem gchk_cut : gchk = gchkFast := by
  funext q f
  unfold gchk gchkFast
  simp only [nth_cut]

noncomputable def wchkFast (q : ℕ) (f : FamL) : Bool := (fun U => allL (fun n => Nat.ble
    (Nat.mul (Nat.mul (Nat.pow 2 60) (Nat.pow U q)) (Nat.pow 2 (Nat.mul 38 n)))
    (Nat.mul (Nat.mul (Nat.mul (nthFast 0 f.w n) (nthFast 0 f.w n)) (Nat.pow U (Nat.mul 2 n))) (Nat.pow 2 (Nat.mul 19 q)))) (List.range (Nat.succ q)))
  (Nat.add (Nat.mul 7 f.e0) f.e1)
theorem wchk_cut : wchk = wchkFast := by
  funext q f
  unfold wchk wchkFast
  simp only [nth_cut]

noncomputable def shpCFast (q : ℕ) (V : List (List (List ℕ))) : Bool := allL (fun c => cond (Nat.beq (len (nthFast [] V c)) (Nat.succ (Nat.sub q c)))
  (allL (fun b => Nat.beq (len (nthFast [] (nthFast [] V c) b)) (Nat.succ (Nat.sub (Nat.sub q c) b))) (List.range (Nat.succ (Nat.sub q c)))) false)
  (List.range (cond (Nat.ble q 7) (Nat.succ q) 9))
theorem shpC_cut : shpC = shpCFast := by
  funext q V
  unfold shpC shpCFast
  simp only [nth_cut]

noncomputable def ktSFast (q : ℕ) (P1 : List (List ℕ)) (f : FamL) : List (List (List ℕ)) :=
  (fun p => mp (fun s => mp (fun c => mp (fun x =>
      cdiv (Nat.mul (Nat.mod (Nat.div (nthFast 0 (nthFast [] P1 s) x) (Nat.pow (Nat.pow 2 384) (Nat.sub (cond (Nat.ble s 7) s 8) c))) (Nat.pow 2 128)) (nthFast 0 p (Nat.sub s x)))
        (Nat.pow 2 38)) (List.range (Nat.succ s)))
    (List.range (cond (Nat.ble s 7) (Nat.succ s) 9))) (List.range (Nat.succ q))) (pws f.e0 (Nat.succ q) (Nat.pow 2 24))
theorem ktS_cut : ktS = ktSFast := by
  funext q P1 f
  unfold ktS ktSFast
  simp only [nth_cut]

noncomputable def rowKFast (KS : List (List (List ℕ))) (z k : ℕ) : List ℕ := nthFast [] (nthFast [] KS (Nat.add z k)) (cond (Nat.ble z 7) z 8)
theorem rowK_cut : rowK = rowKFast := by
  funext KS z k
  unfold rowK rowKFast
  simp only [nth_cut]

noncomputable def syEFast (q : ℕ) (E : List (List ℕ)) : List (List ℕ) := mp (fun x => mp (fun y => mx2 (nthFast 0 (nthFast [] E x) y) (nthFast 0 (nthFast [] E y) x))
  (List.range (Nat.succ (Nat.sub q x)))) (List.range (Nat.succ q))
theorem syE_cut : syE = syEFast := by
  funext q E
  unfold syE syEFast
  simp only [nth_cut]

noncomputable def tsUFast (q : ℕ) (TS : List (List (List ℕ))) (pu : List ℕ) : List (List (List ℕ)) :=
  mp (fun s => mp (fun x => mp (fun j => Nat.mul (nthFast 0 (nthFast [] (nthFast [] TS s) x) j) (nthFast 0 pu (Nat.sub (Nat.sub (Nat.sub s x) x) j)))
    (List.range (Nat.sub (Nat.sub (Nat.succ s) x) x))) (List.range (Nat.succ (Nat.div s 2)))) (List.range (Nat.succ q))
theorem tsU_cut : tsU = tsUFast := by
  funext q TS pu
  unfold tsU tsUFast
  simp only [nth_cut]

noncomputable def eSFast (q T : ℕ) (E : List (List ℕ)) : List (List ℕ) := mp (fun x => mp (fun y => cup (Nat.mul (nthFast 0 (nthFast [] E x) y) 1048577) T)
  (List.range (Nat.succ (Nat.sub q x)))) (List.range (Nat.succ q))
theorem eS_cut : eS = eSFast := by
  funext q T E
  unfold eS eSFast
  simp only [nth_cut]

noncomputable def cntFast (q : ℕ) (Q : List ℕ) (KT : List (List (List ℕ))) : List (List ℕ) := mp (fun R => mp (fun r => dtFast r Q) R) (tk (Nat.succ q) KT)
theorem cnt_cut : cnt = cntFast := by
  funext q Q KT
  unfold PD0.cnt cntFast
  simp only [dt_cut]

noncomputable def lowMFast (q v : ℕ) (Q : List ℕ) (KT : List (List (List ℕ))) : Bool := pass (mp (fun a => cup a (Nat.pow 2 30)) Q) fun Q' =>
  cond (belM (Nat.pow 2 72) Q') (allL (fun r => pass (sumL r) (lowB (Nat.pow 2 (Nat.add 40 v)) 27)) (cntFast q Q' KT)) false
theorem lowM_cut : lowM = lowMFast := by
  funext q v Q KT
  unfold lowM lowMFast
  simp only [cnt_cut, fn1_pass, fn_pass]

noncomputable def cloCFast (q K : ℕ) (V : List (List (List ℕ))) : Bool := allL (fun c => allL (fun b => allL (fun h =>
    Nat.ble (Nat.mul (nthFast 0 (nthFast [] (nthFast [] V c) (Nat.succ b)) h) 65536) (Nat.mul K (nthFast 0 (nthFast [] (nthFast [] V c) b) h)))
  (List.range (Nat.sub (Nat.sub q c) b))) (List.range (Nat.sub q c))) (List.range 9)
theorem cloC_cut : cloC = cloCFast := by
  funext q K V
  unfold cloC cloCFast
  simp only [nth_cut]

noncomputable def domCFast (q : ℕ) (Y V : List (List (List ℕ))) : Bool := allL (fun c => allL (fun b => allL (fun h =>
    Nat.ble (nthFast 0 (nthFast [] (nthFast [] Y c) b) h) (nthFast 0 (nthFast [] (nthFast [] V c) b) h))
  (List.range (Nat.succ (Nat.sub (Nat.sub q c) b)))) (List.range (Nat.succ (Nat.sub q c)))) (List.range 9)
theorem domC_cut : domC = domCFast := by
  funext q Y V
  unfold domC domCFast
  simp only [nth_cut]

noncomputable def prdCFast (q : ℕ) (f : FamL) : Bool := allL (fun x => allL (fun y => Nat.ble (Nat.mul (nthFast 0 f.g x) (nthFast 0 f.g y)) (nthFast 0 (nthFast [] f.E x) y))
  (List.range (Nat.succ (Nat.sub q x)))) (List.range (Nat.succ q))
theorem prdC_cut : prdC = prdCFast := by
  funext q f
  unfold prdC prdCFast
  simp only [nth_cut]

noncomputable def monCFast (q : ℕ) (V : List (List (List ℕ))) : Bool := allL (fun c => allL (fun b => allL (fun h =>
    cond (Nat.ble (nthFast 0 (nthFast [] (nthFast [] V c) b) h) (nthFast 0 (nthFast [] (nthFast [] V c) b) (Nat.succ h)))
      (Nat.ble (nthFast 0 (nthFast [] (nthFast [] V c) b) h) (nthFast 0 (nthFast [] (nthFast [] V c) (Nat.succ b)) h)) false)
  (List.range (Nat.sub (Nat.sub q c) b))) (List.range (Nat.sub q c))) (List.range 9)
theorem monC_cut : monC = monCFast := by
  funext q V
  unfold monC monCFast
  simp only [nth_cut]

noncomputable def rhsCFast (q : ℕ) (R pe np : List ℕ) : Bool := allL (fun s => cond (Nat.beq (nthFast 0 np s) (topP s 9))
  (pass (Nat.div (Nat.pow 2 192) (Nat.succ (mxL (tk (Nat.succ (Nat.sub q s)) pe)))) fun L => cond (Nat.ble 1 L) (slotG L (topP s 9) (nthFast 0 R s)) false) false) (List.range (Nat.succ q))
theorem rhsC_cut : rhsC = rhsCFast := by
  funext q R pe np
  unfold rhsC rhsCFast
  simp only [nth_cut, fn_pass]

noncomputable def m2CFast (q : ℕ) (R pe np : List ℕ) (Y V : List (List (List ℕ))) : Bool :=
  cond (shpCFast q Y) (cond (shpCFast q V) (cond (bigC Y) (cond (bigC V) (cond (monCFast q Y) (rhsCFast q R pe np) false) false) false) false) false
theorem m2C_cut : m2C = m2CFast := by
  funext q R pe np Y V
  unfold m2C m2CFast
  simp only [shpC_cut, monC_cut, rhsC_cut]

noncomputable def fitCFast (q g : ℕ) (R pe : List ℕ) (E : List (List ℕ)) (e2 e1 : ℕ) : Bool :=
  cond (allL (fun h => Nat.ble (Nat.mul (nthFast 0 pe h) (Nat.pow 2 (Nat.mul 16 h))) (Nat.mul (Nat.pow 2 30) (Nat.pow e1 h))) (List.range (Nat.succ q)))
  (allL (fun s => allL (fun a => allL (fun a' => Nat.ble
      (Nat.mul (Nat.mod (Nat.div (nthFast 0 R s) (Nat.pow (Nat.pow 2 192) (pos2 s a a'))) (Nat.pow 2 192)) (Nat.pow 2 (Nat.mul 16 (Nat.sub (Nat.sub s a) a'))))
      (Nat.mul (Nat.mul (nthFast 0 (nthFast [] E a) a') 1048577) (Nat.mul (Nat.pow 2 g) (Nat.pow e2 (Nat.sub (Nat.sub s a) a')))))
    (List.range (Nat.succ (Nat.sub s a)))) (List.range (Nat.succ s))) (List.range (Nat.succ q))) false
theorem fitC_cut : fitC = fitCFast := by
  funext q g R pe E e2 e1
  unfold fitC fitCFast
  simp only [nth_cut]

noncomputable def mInFast (q : ℕ) (W X V O : List (List (List ℕ))) : Bool :=
  cond (allL (shpCFast q) [W, X, V, O]) (cond (allL bigC [W, X, V, O]) (cond (monCFast q W) (monCFast q X) false) false) false
theorem mIn_cut : mIn = mInFast := by
  funext q W X V O
  unfold mIn mInFast
  simp only [shpC_cut, monC_cut]

noncomputable def mEndFast (q : ℕ) (V O V' O' : T3) : ℕ := cond (domCFast q V' V) (cond (domCFast q O' O) 1 0) 0
theorem mEnd_cut : mEnd = mEndFast := by
  funext q V O V' O'
  unfold mEnd mEndFast
  simp only [domC_cut]

/-! ### Different last leaves -/

noncomputable def rootFast (T c : ℕ) (k : ℕ → ℕ) : ℕ :=
  pass (Nat.pow 2 128) fun B =>
  pass (Nat.succ (Nat.div (Nat.mod c B) T)) fun x => pass (Nat.div c B) fun c =>
  pass (Nat.succ (Nat.div (Nat.mod c B) T)) fun y => pass (Nat.succ (Nat.div (Nat.div c B) T)) fun z =>
  pass (Nat.add (Nat.mul 4 (Nat.mul x x)) (Nat.add (Nat.mul 2 (Nat.mul y y)) (Nat.mul z z))) fun v =>
  rt3 v (Nat.succ (Nat.div (Nat.mul 387 (Nat.add (Nat.mul 4 x) (Nat.add (Nat.mul 2 y) z))) 1024)) k
theorem root_cut : root = rootFast := by
  funext T c k
  unfold root rootFast
  simp only [fn_pass]

noncomputable def rootsFast (T n : ℕ) : ℕ → List ℕ → (List ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (List ℕ → ℕ) → ℕ) (fun _ acc k => k acc)
    (fun _ ih N acc k => pass (Nat.pow 2 384) fun B3 => pass (Nat.mod N B3) fun c => rootFast T c fun r => pass (Nat.div N B3) fun N => ih N (r :: acc) k) n
theorem roots_cut : roots = rootsFast := by
  funext T n
  unfold PD0.roots rootsFast
  simp only [root_cut, fn_pass]

noncomputable def cellDFast (T sh : ℕ) (wh Ks : List ℕ) (s : ℕ) (L : List (List ℕ)) (k : List ℕ → ℕ) : ℕ :=
  pass (mp (fun l => Nat.succ (Nat.div (dtFast wh l) sh)) (tk (Nat.succ s) L)) fun U =>
    cond (small U) (pass (dtFast Ks U) fun N => rootsFast T (cond (Nat.ble s 7) (Nat.succ s) 9) N [] k) 0
theorem cellD_cut : cellD = cellDFast := by
  funext T sh wh Ks s L k
  unfold cellD cellDFast
  simp only [dt_cut, roots_cut, fn1_pass, fn_pass]

noncomputable def nextDFast (q K t : ℕ) (bins : List (List ℕ)) (KT V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  pass (Nat.pow 2 t) fun T => pass (wHsFast q K) fun wH => pass (cntrFast q K KT) fun PM => cond (lowR q K PM) (
  pass (mp (layFast q bins V) (List.range (Nat.succ q))) fun L =>
  mapF (fun s k1 => pass (Nat.pow 2 (Nat.add 47 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
      mapF (fun h k2 => cellDFast T sh (nthFast [] wH h) (nthFast [] PM s) s
        (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] L (Nat.sub (Nat.sub q s) h))) fun r => k2 r)
      (List.range (Nat.succ (Nat.sub q s))) k1) (List.range (Nat.succ q)) fun W =>
  pass (mp (fun c => mp (mp fun r => nthFast 0 r c) (dp c W)) (List.range 9)) k) 0
theorem nextD_cut : nextD = nextDFast := by
  funext q K t bins KT V k
  unfold nextD nextDFast
  simp only [nth_cut, lay_cut, wHs_cut, cntr_cut, cellD_cut, fn2_pass, fn3_pass, fn_pass]

noncomputable def cloFast (K : ℕ) (l : List ℕ) : ℕ → (List ℕ → ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ → (List ℕ → ℕ) → ℕ) (fun _ k => k [])
    (fun a _ ih m k => pass (mx2 m a) fun m => ih m fun r =>
      pass (List.rec (motive := fun _ => ℕ) m (fun c _ _ => mx2 m (Nat.div (Nat.add (Nat.mul c 65536) (Nat.sub K 1)) K)) r) fun a => k (a :: r)) l
theorem clo_cut : clo = cloFast := by
  funext K l
  unfold clo cloFast
  simp only [fn_pass]

noncomputable def clo3Fast (K : ℕ) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  cond (Nat.ble 65536 K) (mapF (fun R k => mapF (fun r k => cloFast K r 0 k) R k) V k) 0
theorem clo3_cut : clo3 = clo3Fast := by
  funext K V k
  unfold clo3 clo3Fast
  simp only [clo_cut]

noncomputable def zrowFast (n : ℕ) : ℕ → List ℕ → (List ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (List ℕ → ℕ) → ℕ) (fun _ acc k => k acc)
    (fun _ ih N acc k => pass (Nat.mod N (Nat.pow 2 128)) fun r => pass (Nat.div N (Nat.pow 2 384)) fun N => ih N (r :: acc) k) n
theorem zrow_cut : zrow = zrowFast := by
  funext n
  unfold zrow zrowFast
  simp only [fn_pass]

noncomputable def ztabFast (q : ℕ) (P1 : List (List ℕ)) (f : FamL) (k : List (List ℕ) → ℕ) : ℕ :=
  pass (pws f.e0 (Nat.succ q) (Nat.pow 2 24)) fun p =>
  mapF (fun s k => pass (mp (fun x => Nat.succ (Nat.div (Nat.mul (nthFast 0 f.g x) (nthFast 0 p (Nat.sub s x))) (Nat.pow 2 24))) (List.range (Nat.succ s))) fun U =>
    cond (small U) (pass (dtFast (nthFast [] P1 s) U) fun N => zrowFast (cond (Nat.ble s 7) (Nat.succ s) 9) N [] k) 0) (List.range (Nat.succ q)) k
theorem ztab_cut : ztab = ztabFast := by
  funext q P1 f k
  unfold ztab ztabFast
  simp only [nth_cut, dt_cut, zrow_cut, fn1_pass, fn_pass]

noncomputable def ctabFast (q : ℕ) (f : FamL) (k : List (List ℕ) → ℕ) : ℕ :=
  pass (pws (Nat.succ (Nat.div (Nat.add (Nat.mul 7 f.e0) f.be) 8)) (Nat.succ q) (Nat.pow 2 40)) fun p =>
  pass (mp (fun s => mp (fun h => Nat.succ (Nat.div (Nat.mul (nthFast 0 p h) (nthFast 0 f.w (Nat.add s h))) (Nat.pow 2 30))) (List.range (Nat.succ (Nat.sub q s))))
    (List.range (Nat.succ q))) k
theorem ctab_cut : ctab = ctabFast := by
  funext q f k
  unfold ctab ctabFast
  simp only [nth_cut, fn1_pass, fn2_pass]

noncomputable def xgRFast (T1 T2 z1 z2 : ℕ) (l : List ℕ) : List ℕ → List ℕ → (List ℕ → ℕ) → ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ → (List ℕ → ℕ) → ℕ) (fun _ _ k => k [])
    (fun x _ ih c d k => pass (Nat.succ (Nat.div (Nat.mul z1 (nthFast 0 c 0)) T1)) fun a => pass (Nat.succ (Nat.div (Nat.mul z2 (nthFast 0 d 0)) T2)) fun b =>
      pass (Nat.add (Nat.mul x x) (Nat.add (Nat.mul a a) (Nat.mul b b))) fun v =>
      pass (newt v (Nat.succ (Nat.add x (Nat.add a b)))) fun y => pass (newt v y) fun y => rt3 v y fun y => ih (tl c) (tl d) fun r => k (y :: r)) l
theorem xgR_cut : xgR = xgRFast := by
  funext T1 T2 z1 z2 l
  unfold xgR xgRFast
  simp only [nth_cut, fn_pass]

noncomputable def xg3Fast (q : ℕ) (f1 f2 : FamL) (P1 : List (List ℕ)) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  cond (allL (gchkFast q) [f1, f2]) (cond (allL (wchkFast q) [f1, f2])
  (ztabFast q P1 f1 fun z1 => ztabFast q P1 f2 fun z2 => ctabFast q f1 fun c1 => ctabFast q f2 fun c2 =>
    pass (Nat.pow 2 f1.t) fun T1 => pass (Nat.pow 2 f2.t) fun T2 =>
    mapF (fun c k => mapF (fun b k => xgRFast T1 T2 (nthFast 0 (nthFast [] z1 (Nat.add c b)) c) (nthFast 0 (nthFast [] z2 (Nat.add c b)) c) (nthFast [] (nthFast [] V c) b)
        (nthFast [] c1 (Nat.add c b)) (nthFast [] c2 (Nat.add c b)) k) (List.range (Nat.succ (Nat.sub q c))) k) (List.range 9) k) 0) 0
theorem xg3_cut : xg3 = xg3Fast := by
  funext q f1 f2 P1 V k
  unfold xg3 xg3Fast
  simp only [nth_cut, gchk_cut, wchk_cut, ztab_cut, ctab_cut, xgR_cut, fn_pass]

noncomputable def d0RFast (q : ℕ) (bins P1 : List (List ℕ)) (KT : List (List (List ℕ))) (kW tW kX tX kW' kG' : ℕ) (f1 f2 : FamL)
    (W G : List (List (List ℕ))) (k : List (List (List ℕ)) → List (List (List ℕ)) → List (List (List ℕ)) → ℕ) : ℕ :=
  nextDFast q kW tW bins KT W fun W => clo3Fast kW' W fun W => nextDFast q kX tX bins KT G fun X => xg3Fast q f1 f2 P1 X fun G => clo3Fast kG' G fun G => k W X G
theorem d0R_cut : d0R = d0RFast := by
  funext q bins P1 KT kW tW kX tX kW' kG' f1 f2 W G k
  unfold d0R d0RFast
  simp only [nextD_cut, clo3_cut, xg3_cut]

noncomputable def sliceRFast (q : ℕ) (KT : List (List (List ℕ))) (kW tW kX tX kW' kG' : ℕ) (f1 f2 : FamL) (W G : List (List (List ℕ)))
    (k : List (List (List ℕ)) → List (List (List ℕ)) → List (List (List ℕ)) → ℕ) : ℕ :=
  cond (shpCFast q W) (cond (shpCFast q G) (pass KT fun KT => pass (binL q) fun bins => pass (cntrFast q 65536 KT) fun P1 =>
    cond (lowR q 65536 P1) (clo3Fast kW W fun W => clo3Fast kX G fun G => d0RFast q bins P1 KT kW tW kX tX kW' kG' f1 f2 W G k) 0) 0) 0
theorem sliceR_cut : sliceR = sliceRFast := by
  funext q KT kW tW kX tX kW' kG' f1 f2 W G k
  unfold sliceR sliceRFast
  simp only [cntr_cut, shpC_cut, clo3_cut, d0R_cut, fn2_pass, fn3_pass]

/-! ### Same owner -/

noncomputable def axpFast (p : ℕ) (r : List ℕ) : List ℕ → (List ℕ → ℕ) → ℕ := List.rec (motive := fun _ => List ℕ → (List ℕ → ℕ) → ℕ) (fun acc k => k acc)
  (fun a _ ih acc k => pass (Nat.add (nthFast 0 acc 0) (Nat.mul a p)) fun b => ih (tl acc) fun t => k (b :: t)) r
theorem axp_cut : axp = axpFast := by
  funext p r
  unfold axp axpFast
  simp only [nth_cut, fn_pass]

noncomputable def pkKFast (sw : ℕ → ℕ) (KS : List (List (List ℕ))) (m b n : ℕ) : (List ℕ → ℕ) → ℕ := Nat.rec (motive := fun _ => (List ℕ → ℕ) → ℕ)
  (fun k => k (mp (fun _ => 0) (List.range m)))
  (fun z ih k => ih fun acc => pass (sw z) fun p => axpFast p (rowKFast KS z b) acc k) n
theorem pkK_cut : pkK = pkKFast := by
  funext sw KS m b n
  unfold pkK pkKFast
  simp only [rowK_cut, axp_cut, fn_pass]

noncomputable def ctrFast (q d : ℕ) (ch P1 : List (List ℕ)) (f : FamL) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  pass (ktSFast q P1 f) fun KS => cond (allL (allL (below (Nat.pow 2 60))) KS) (
  pass (wTs q f) fun w => cond (allL (below (Nat.pow 2 120)) w) (
  pass (syEFast q f.E) fun E => cond (allL (below (Nat.pow 2 112)) E) (
  mapF (fun b k => pkKFast sltW KS (Nat.succ q) b (Nat.succ q) k) (List.range (Nat.succ q)) fun PK =>
  pass (mp (fun a => mp (fun l => dtFast (nthFast [] E a) l) (tk (Nat.succ (Nat.sub q a)) PK)) (List.range (Nat.succ q))) fun LT =>
  pass (mp (fun n => mp (fun l => dtFast (nthFast [] w n) l) (tk (Nat.succ (Nat.sub q n)) LT)) (List.range (Nat.succ q))) fun M =>
  mapF (fun h k => pass (Nat.pow 2 (Nat.add (Nat.add 130 d) (Nat.mul 3 h))) fun sh => mapF (fun x k =>
      pass (dtFast (nthFast [] ch h) (mp (fun j => dtFast (rowKFast KS x j) (nthFast [] M (Nat.sub h j))) (List.range (Nat.succ h)))) fun N =>
      pass (mp (fun i => Nat.succ (Nat.div (Nat.mod (Nat.div N (Nat.pow (Nat.pow 2 448) (Nat.succ (Nat.add x i)))) (Nat.pow 2 448)) sh))
        (List.range (Nat.succ (Nat.sub (Nat.sub (Nat.sub q h) x) x)))) k)
    (List.range (Nat.succ (Nat.div (Nat.sub q h) 2))) k) (List.range (Nat.succ q)) fun ET =>
  cond (allL (allL (below (Nat.pow 2 66))) ET) (k ET) 0) 0) 0) 0
theorem ctr_cut : ctr = ctrFast := by
  funext q d ch P1 f k
  unfold ctr ctrFast
  simp only [nth_cut, dt_cut, ktS_cut, rowK_cut, syE_cut, pkK_cut, fn1_pass, fn2_pass, fn3_pass, fn_pass]

noncomputable def mDDFast (q : ℕ) (z : MSc) (bins P1 : List (List ℕ)) (TS : List (List (List ℕ))) (f1 f2 : FamL) (W X : List (List (List ℕ)))
    (k : List (List ℕ) → ℕ) : ℕ :=
  cond (scC z) (
  pass (chT q) fun ch => ctrFast q z.d1 ch P1 f1 fun ET1 => ctrFast q z.d2 ch P1 f2 fun ET2 =>
  pass (pws (kU f1) (Nat.succ q) (Nat.pow 2 24)) fun u1 => pass (pws (kU f2) (Nat.succ q) (Nat.pow 2 24)) fun u2 =>
  pass (pws (kO f1) (Nat.succ q) (Nat.pow 2 24)) fun o1 => pass (pws (kO f2) (Nat.succ q) (Nat.pow 2 24)) fun o2 =>
  cond (allL (below (Nat.pow 2 46)) [u1, u2, o1, o2]) (
  pass (tsUFast q TS u1) fun T1 => pass (tsUFast q TS u2) fun T2 =>
  pass (wHsFast q 65536) fun wH => pass (mp (layFast q bins W) (List.range (Nat.succ q))) fun LW => pass (mp (layFast q bins X) (List.range (Nat.succ q))) fun LX =>
  mapF (fun s k => pass (Nat.pow 2 (Nat.add 40 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
    mapF (fun h k => pass (ubarFast sh (nthFast [] wH h) s (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] LW (Nat.sub (Nat.sub q s) h)))) fun U =>
      pass (ubarFast sh (nthFast [] wH h) s (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] LX (Nat.sub (Nat.sub q s) h)))) fun V =>
      pass (Nat.add (Nat.add (Nat.mul (dt2Fast (nthFast [] TS s) U) (Nat.pow 2 z.A)) (Nat.mul (dt2Fast (nthFast [] TS s) V) (Nat.pow 2 z.B)))
        (Nat.add (Nat.mul (ddtFast (nthFast [] T1 s) (nthFast [] ET1 h)) (Nat.mul (nthFast 0 o1 (Nat.sub (Nat.sub q s) h)) (Nat.pow 2 z.c1)))
          (Nat.mul (ddtFast (nthFast [] T2 s) (nthFast [] ET2 h)) (Nat.mul (nthFast 0 o2 (Nat.sub (Nat.sub q s) h)) (Nat.pow 2 z.c2))))) k)
    (List.range (Nat.succ (Nat.sub q s))) k) (List.range (Nat.succ q)) k) 0) 0
theorem mDD_cut : mDD = mDDFast := by
  funext q z bins P1 TS f1 f2 W X k
  unfold mDD mDDFast
  simp only [nth_cut, lay_cut, dt2_cut, ddt_cut, ubar_cut, wHs_cut, tsU_cut, ctr_cut, fn1_pass, fn2_pass, fn3_pass, fn_pass]

noncomputable def urowFast (T n : ℕ) : ℕ → List ℕ → (List ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (List ℕ → ℕ) → ℕ) (fun _ acc k => k acc)
    (fun _ ih N acc k => pass (Nat.succ (Nat.div (Nat.mod N (Nat.pow 2 256)) T)) fun r => pass (Nat.div N (Nat.pow 2 256)) fun N => ih N (r :: acc) k) n
theorem urow_cut : urow = urowFast := by
  funext T n
  unfold urow urowFast
  simp only [fn_pass]

noncomputable def mVVFast (q c t : ℕ) (bins K2 DD : List (List ℕ)) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  cond (Nat.ble c 130) (pass (Nat.pow 2 t) fun T => pass (wHsFast q 65536) fun wH => pass (mp (layFast q bins V) (List.range (Nat.succ q))) fun LV =>
  mapF (fun s k => pass (Nat.pow 2 (Nat.add 40 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
    mapF (fun h k => pass (ubarFast sh (nthFast [] wH h) s (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] LV (Nat.sub (Nat.sub q s) h)))) fun U =>
      pass (Nat.add (nthFast 0 (nthFast [] DD s) h) (Nat.mul (dtFast (nthFast [] K2 s) U) (Nat.pow 2 c))) fun N => urowFast T (cond (Nat.ble s 7) (Nat.succ s) 9) N [] k)
    (List.range (Nat.succ (Nat.sub q s))) k) (List.range (Nat.succ q)) fun R =>
  pass (mp (fun c => mp (mp fun r => nthFast 0 r c) (dp c R)) (List.range 9)) k) 0
theorem mVV_cut : mVV = mVVFast := by
  funext q c t bins K2 DD V k
  unfold mVV mVVFast
  simp only [nth_cut, dt_cut, lay_cut, ubar_cut, wHs_cut, urow_cut, fn1_pass, fn2_pass, fn3_pass, fn_pass]

noncomputable def mRFast (q : ℕ) (z : MSc) (cV tV cO tO : ℕ) (KT TS : List (List (List ℕ))) (K2 : List (List ℕ)) (f1 f2 : FamL) (W X V O : List (List (List ℕ)))
    (k : List (List (List ℕ)) → List (List (List ℕ)) → ℕ) : ℕ :=
  pass W fun W => pass X fun X => pass V fun V => pass O fun O => cond (mInFast q W X V O) (
  pass KT fun KT => pass (cntrFast q 65536 KT) fun P1 => cond (lowR q 65536 P1) (
  pass TS fun TS => pass K2 fun K2 => pass (binL q) fun bins =>
  mDDFast q z bins P1 TS f1 f2 W X fun D => mVVFast q cV tV bins K2 D V fun V => mVVFast q cO tO bins K2 D O fun O => k V O) 0) 0
theorem mR_cut : mR = mRFast := by
  funext q z cV tV cO tO KT TS K2 f1 f2 W X V O k
  unfold mR mRFast
  simp only [cntr_cut, mIn_cut, mDD_cut, mVV_cut, fn2_pass, fn3_pass]

/-! ### Same group, different owners -/

noncomputable def sleqFast (n : ℕ) : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
  (fun _ ih A B => cond (Nat.ble (Nat.mod A (Nat.pow 2 192)) (Nat.mod B (Nat.pow 2 192)))
    (pass (Nat.div A (Nat.pow 2 192)) fun A => pass (Nat.div B (Nat.pow 2 192)) fun B => ih A B) false) n
theorem sleq_cut : sleq = sleqFast := by
  funext n
  unfold sleq sleqFast
  simp only [fn_pass]

noncomputable def m2RFast (q : ℕ) (bins : List (List ℕ)) (TJ : List (List ℕ)) (SQ : List (List (List ℕ))) (R pe : List ℕ) (np : List ℕ) (sT : ℕ) (Y V : List (List (List ℕ))) : Bool :=
  pass (wHsFast q 65536) fun wH => pass (mp (layFast q bins Y) (List.range (Nat.succ q))) fun LY => pass (mp (layFast q bins V) (List.range (Nat.succ q))) fun LV =>
  allL (fun s => pass (Nat.pow 2 (Nat.add 40 (Nat.mul 3 (Nat.sub q s)))) fun sh =>
    allL (fun h => pass (ubarFast sh (nthFast [] wH h) s (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] LY (Nat.sub (Nat.sub q s) h)))) fun U =>
      pass (ubarFast sh (nthFast [] wH h) s (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] LV (Nat.sub (Nat.sub q s) h)))) fun VV =>
      pass (Nat.add (Nat.mul sT (dtFast (nthFast [] TJ s) VV)) (dt2Fast (nthFast [] SQ s) U)) fun A => pass (Nat.mul (nthFast 0 R s) (nthFast 0 pe h)) fun B => sleqFast (nthFast 0 np s) A B)
      (List.range (Nat.succ (Nat.sub q s)))) (List.range (Nat.succ q))
theorem m2R_cut : m2R = m2RFast := by
  funext q bins TJ SQ R pe np sT Y V
  unfold m2R m2RFast
  simp only [nth_cut, dt_cut, lay_cut, dt2_cut, ubar_cut, wHs_cut, sleq_cut, fn1_pass, fn2_pass, fn3_pass, fn_pass]

/-! ### Same last leaf, different groups -/

noncomputable def m1SFast (q tE t1 u : ℕ) (KT : List (List (List ℕ))) (E : List (List ℕ)) (f : FamL) : Bool :=
  pass (cntrFast q 65536 KT) fun P1 => pass (eSFast q (Nat.pow 2 tE) E) fun E1 => pass (plo q f.be) fun pb => pass (Nat.pow 2 t1) fun T1 => pass (Nat.pow 2 u) fun U =>
  cond (lowR q 65536 P1) (cond (allL small E1)
  (allL (fun s' => pass (mp (fun x => dtFast (nthFast [] P1 s') (nthFast [] E1 x)) (List.range (Nat.succ (Nat.sub q s')))) fun Ns =>
    allL (fun a' => pass (mp (fun N => cup (own N s' a') T1) Ns) fun col => cond (small col)
      (allL (fun s => pass (dtFast (nthFast [] P1 s) col) fun N =>
        allL (fun a => Nat.ble (Nat.mul (own N s a) U)
          (Nat.mul (nthFast 0 (nthFast [] f.E a) a') (nthFast 0 pb (Nat.add (Nat.sub s a) (Nat.sub s' a'))))) (List.range (Nat.succ s)))
        (List.range (Nat.succ (Nat.sub q s')))) false)
      (List.range (Nat.succ s'))) (List.range (Nat.succ q))) false) false
theorem m1S_cut : m1S = m1SFast := by
  funext q tE t1 u KT E f
  unfold m1S m1SFast
  simp only [nth_cut, dt_cut, cntr_cut, eS_cut, fn1_pass, fn2_pass, fn_pass]

noncomputable def cellMFast (B T sh : ℕ) (wh Ks : List ℕ) (s : ℕ) (L : List (List ℕ)) (k : List ℕ → ℕ) : ℕ :=
  pass (mp (fun l => Nat.succ (Nat.div (dtFast wh l) sh)) (tk (Nat.succ s) L)) fun U =>
    cond (belM B U) (pass (dtFast Ks U) fun N => rootsFast T (cond (Nat.ble s 7) (Nat.succ s) 9) N [] k) 0
theorem cellM_cut : cellM = cellMFast := by
  funext B T sh wh Ks s L k
  unfold cellM cellMFast
  simp only [dt_cut, roots_cut, fn1_pass, fn_pass]

noncomputable def nextMFast (q p v K t : ℕ) (bins : List (List ℕ)) (KT V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  pass (Nat.pow 2 t) fun T => pass (Nat.pow 2 (Nat.sub 57 v)) fun B => pass (wHsFast q 65536) fun wH => pass (pws K (Nat.succ q) (Nat.pow 2 p)) fun Q =>
  pass (cntFast q Q KT) fun PM => cond (Nat.ble v 57) (cond (lowMFast q v Q KT) (
  pass (mp (layFast q bins V) (List.range (Nat.succ q))) fun L =>
  mapF (fun s k1 => pass (Nat.pow 2 (Nat.add (Nat.add 47 v) (Nat.mul 3 (Nat.sub q s)))) fun sh =>
      mapF (fun h k2 => cellMFast B T sh (nthFast [] wH h) (nthFast [] PM s) s
        (ext q (Nat.sub (Nat.sub q s) h) (nthFast [] L (Nat.sub (Nat.sub q s) h))) fun r => k2 r)
      (List.range (Nat.succ (Nat.sub q s))) k1) (List.range (Nat.succ q)) fun W =>
  pass (mp (fun c => mp (mp fun r => nthFast 0 r c) (dp c W)) (List.range 9)) k) 0) 0
theorem nextM_cut : nextM = nextMFast := by
  funext q p v K t bins KT V k
  unfold nextM nextMFast
  simp only [nth_cut, lay_cut, wHs_cut, cnt_cut, lowM_cut, cellM_cut, fn1_pass, fn2_pass, fn3_pass, fn_pass]

noncomputable def fitGFast (q w be ga : ℕ) (g : List ℕ) (V : List (List (List ℕ))) : Bool :=
  pass (plo q be) fun pb => pass (plo q ga) fun pg => pass (Nat.pow 2 w) fun U =>
  allL (fun a => allL (fun b => pass (Nat.mul (nthFast 0 g a) (nthFast 0 pb b)) fun z => pass (nthFast [] (nthFast [] V (c8 a)) (Nat.sub (Nat.add a b) (c8 a))) fun R =>
    allL (fun h => Nat.ble (Nat.mul (nthFast 0 R h) U) (Nat.mul z (nthFast 0 pg h))) (List.range (Nat.succ (Nat.sub (Nat.sub q a) b))))
    (List.range (Nat.succ (Nat.sub q a)))) (List.range (Nat.succ q))
theorem fitG_cut : fitG = fitGFast := by
  funext q w be ga g V
  unfold fitG fitGFast
  simp only [nth_cut, fn1_pass, fn_pass]

noncomputable def m1DFast (q p v K t w ga : ℕ) (KT Yc : List (List (List ℕ))) (g : FamL) : ℕ :=
  pass KT fun KT => pass Yc fun Yc => pass (binL q) fun bins => nextMFast q p v K t bins KT Yc fun V => cond (fitGFast q w g.be ga g.g V) 1 0
theorem m1D_cut : m1D = m1DFast := by
  funext q p v K t w ga KT Yc g
  unfold m1D m1DFast
  simp only [nextM_cut, fitG_cut, fn2_pass, fn3_pass]

/-! ### Closure and the five checks from PairChain -/

noncomputable def sqCFast (q i j k : ℕ) (W G Y : T3) : Bool := pass (Nat.pow 2 i) fun A => pass (Nat.pow 2 j) fun B => pass (Nat.pow 2 k) fun C =>
  allL (fun c => allL (fun b => pass (nthFast [] (nthFast [] W c) b) fun w => pass (nthFast [] (nthFast [] G c) b) fun g => pass (nthFast [] (nthFast [] Y c) b) fun y =>
    allL (fun h => pass (Nat.mul (nthFast 0 w h) A) fun w => pass (Nat.mul (nthFast 0 g h) B) fun g => pass (Nat.mul (nthFast 0 y h) C) fun y =>
      Nat.ble (Nat.add (Nat.mul w w) (Nat.mul g g)) (Nat.mul y y)) (List.range (Nat.succ (Nat.sub (Nat.sub q c) b)))) (List.range (Nat.succ (Nat.sub q c)))) (List.range 9)
theorem sqC_cut : sqC = sqCFast := by
  funext q i j k W G Y
  unfold sqC sqCFast
  simp only [nth_cut, fn1_pass, fn_pass]

noncomputable def dEndFast (q i j k : ℕ) (W X G Y W' X' G' : T3) : ℕ :=
  cond (domCFast q W' W) (cond (domCFast q X' X) (cond (domCFast q G' G) (cond (sqCFast q i j k W' G' Y) 1 0) 0) 0) 0
theorem dEnd_cut : dEnd = dEndFast := by
  funext q i j k W X G Y W' X' G'
  unfold dEnd dEndFast
  simp only [domC_cut, sqC_cut]

noncomputable def bD0Fast (q : ℕ) (KT : T3) (S' S : St) (P : Par) : Bool :=
  pass P.kW fun kW => pass P.tW fun tW => pass P.kX fun kX => pass P.tX fun tX => pass P.kW' fun kW' => pass P.kG' fun kG' =>
  Nat.beq (sliceRFast q KT kW tW kX tX kW' kG' S'.n1 S'.n2 S'.W S'.G (dEndFast q P.i P.j P.k S.W S.X S.G S.Y)) 1
theorem bD0_cut : bD0 = bD0Fast := by
  funext q KT S' S P
  unfold bD0 bD0Fast
  simp only [sliceR_cut, dEnd_cut, fn_pass]

noncomputable def bMFast (q : ℕ) (KT TS : T3) (K2 : List (List ℕ)) (S' S : St) (P : Par) : Bool :=
  pass P.cV fun cV => pass P.tV fun tV => pass P.cO fun cO => pass P.tO fun tO =>
  Nat.beq (mRFast q P.z cV tV cO tO KT TS K2 S'.f1 S'.f2 S'.W S'.X S'.V S'.O (mEndFast q S.V S.O)) 1
theorem bM_cut : bM = bMFast := by
  funext q KT TS K2 S' S P
  unfold bM bMFast
  simp only [mEnd_cut, mR_cut, fn_pass]

noncomputable def bM2Fast (q : ℕ) (SQ : T3) (TJ : List (List ℕ)) (S' S : St) (P : Par) : Bool :=
  cond (m2CFast q P.R P.pe P.np S'.Y S'.V) (cond (fitCFast q P.g P.R P.pe S.E S.e2 S.e1)
    (pass SQ fun SQ => pass TJ fun TJ => pass S'.Y fun Y => pass S'.V fun V => pass (binL q) fun bins => pass P.R fun R => pass P.pe fun pe => pass P.np fun np => pass P.t fun t =>
      m2RFast q bins TJ SQ R pe np (Nat.pow 2 t) Y V) false) false
theorem bM2_cut : bM2 = bM2Fast := by
  funext q SQ TJ S' S P
  unfold bM2 bM2Fast
  simp only [m2C_cut, fitC_cut, m2R_cut, fn1_pass, fn2_pass, fn3_pass, fn_pass]

noncomputable def bM1SFast (q : ℕ) (KT : T3) (S' S : St) (P : Par) : Bool :=
  pass P.tE fun tE => pass P.t1 fun t1 => pass P.u fun u => m1SFast q tE t1 u KT S'.E S.n1
theorem bM1S_cut : bM1S = bM1SFast := by
  funext q KT S' S P
  unfold bM1S bM1SFast
  simp only [m1S_cut, fn_pass]

noncomputable def bM1DFast (q : ℕ) (KT : T3) (S' S : St) (P : Par) : Bool :=
  pass P.K fun K => cond (shpCFast q S'.Yc) (cond (monCFast q S'.Yc) (cond (cloCFast q K S'.Yc) (cond (domCFast q S'.Y S'.Yc) (cond (prdCFast q S.n2) (cond (cstC K S'.e2 S'.e1 P.ga S.n1 S.n2)
    (pass P.p fun p => pass P.v fun v => pass P.tN fun tN => pass P.w fun w => pass P.ga fun ga => Nat.beq (m1DFast q p v K tN w ga KT S'.Yc S.n2) 1) false) false) false) false) false) false
theorem bM1D_cut : bM1D = bM1DFast := by
  funext q KT S' S P
  unfold bM1D bM1DFast
  simp only [shpC_cut, cloC_cut, domC_cut, prdC_cut, monC_cut, m1D_cut, fn_pass]

end CwCut
