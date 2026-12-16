-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM24
import ShrincsGolfCandidate.S54W.R9Shared7
import ShrincsGolfCandidate.S54W.Groups
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Wide.Test24
open P512G CwCut

-- Index neighbouring elements through common list tails. Add terms on
-- return, avoiding repeated normalization of the large partial sums.
noncomputable def addTerms {α : Type} (f : α → Nat) (l : List α) : Nat :=
  List.rec 0 (fun x _ rest => Nat.add (f x) rest) l

theorem addTerms_eq {α : Type} (f : α → Nat) (l : List α) :
    an f l 0 = addTerms f l := by
  rw [P512G.an_eq, Nat.zero_add]
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (Nat.add (f a)) ih

-- Skip blocks of zero or low bits before evaluating the residual logarithm.
-- The continuation handles any remaining high bits, even above this grid.
def logStep (k : Nat) (next : Nat → Nat) (x : Nat) : Nat :=
  cond (Nat.ble (Nat.pow 2 k) x)
    (Nat.add (next (Nat.div x (Nat.pow 2 k))) k) (next x)

theorem logStep_eq (k : Nat) : logStep k Nat.log2 = Nat.log2 := by
  have divLog (n x : Nat) (h : 2^n ≤ x) :
      Nat.log2 x = Nat.log2 (x / 2^n) + n := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ] at h
      have h2 : 2 ≤ x := by
        have hp : 0 < 2^n := Nat.pow_pos (by decide)
        omega
      rw [Nat.log2_def x, if_pos h2, ih (x / 2) ((Nat.le_div_iff_mul_le (by decide)).2 h),
          Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.add_assoc]
  funext x
  unfold logStep
  rw [P512G.cond_ble]
  split
  · exact (divLog k x (by assumption)).symm
  · rfl

def blockLog := logStep 128 (logStep 64 (logStep 32 (logStep 16
  (logStep 8 (logStep 4 Nat.log2)))))

theorem blockLog_eq : Nat.log2 = blockLog := by
  simp only [blockLog, logStep_eq]

theorem get_eq_nth {α : Type} : @P512G.get α = @nthFast α := by
  rw [← nth_cut]
  funext d l i
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a r ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

open P512K
-- Traverse both rows together. Stop at the requested width or the first
-- exhausted row, since missing cells have weight zero.
noncomputable def dotPrefix (n : Nat) : List Nat → List Nat → Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → Nat) (fun _ _ => 0)
    (fun _ ih r s =>
      List.rec (motive := fun _ => Nat) 0 (fun a t _ =>
        List.rec (motive := fun _ => Nat) 0 (fun b u _ =>
          Nat.add (Nat.mul a b) (ih t u)) s) r) n

theorem dotPrefix_eq (n : Nat) (r s : List Nat) :
    an (fun i => Nat.mul (P512G.get 0 r i) (P512G.get 0 s i)) (List.range n) 0 =
      dotPrefix n r s := by
  rw [P512G.an_eq, Nat.zero_add]
  induction n generalizing r s with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    cases r with
    | nil => simp [P512G.get_eq, Function.comp_def, dotPrefix]
    | cons a t =>
      cases s with
      | nil => simp [P512G.get_eq, Function.comp_def, dotPrefix]
      | cons b u => exact congrArg (Nat.add (Nat.mul a b)) (ih t u)

-- Only the residue is observed. Sum the products first and mask once.
theorem mask_dot (q R : Nat) (r s : List Nat) :
    md R (mS q R r s) = md R (dotPrefix (Nat.succ q) r s) := by
  rw [← dotPrefix_eq, mS, md_eq, md_eq]
  generalize List.range (Nat.succ q) = xs
  rw [P512G.an_eq, P512G.an_eq, Nat.zero_add, Nat.zero_add]
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mT, md_eq]
    rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]

theorem mul_dot (q R : Nat) (r s : List Nat) (a : Nat) :
    mT R (mS q R r s) a = mT R (dotPrefix (Nat.succ q) r s) a := by
  have h := mask_dot q R r s
  rw [md_eq, md_eq] at h
  rw [mT, mT, md_eq, md_eq]
  exact (Nat.mod_mul_mod _ _ _).symm.trans (by rw [h, Nat.mod_mul_mod]; rfl)

theorem columns (q : Nat) (E : T2) : P512K.eS q E =
    fun P => tab (Nat.succ q) fun j => addTerms (fun i =>
      Nat.mul (nthFast 0 (nthFast [] E i) j) (nthFast 0 P i))
      (List.range (Nat.succ (Nat.sub q j))) := by
  funext P
  simp only [P512K.eS, get_eq_nth, addTerms_eq]

end Pair54.Wide.Test24

namespace Pair54.Wide
open P512K P512P P512S P512V P512G PD0 Lean Meta Elab
elab "roundWideAt24 " q:num : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let q := q.getNat; let env ← getEnv
    let S ← rdSt env (mkConst ``PDW.A91R24.S0)
    let K1 ← rdL (rdL (rdL (rdN env) env) env) env (mkConst ``PWK.K1r)
    let L : P512K.Lc := ⟨KOr, KVr, [(4, KHr4), (2, KHr2), (1, KHr1), (4, KHr12), (2, KHr10), (1, KHr9)], [(4, KDr4), (2, KDr2), (1, KDr1), (4, KDr12), (2, KDr10), (1, KDr9)], Jr, T14r, T8r, S14r, S8r, K1⟩
    let (T, d, U) := gen1 q S L
    for (n, t) in T do addL (ns ++ .mkSimple n) t
    addL (ns ++ `d) d
    addL (ns ++ `U) U
namespace Test24
roundWideAt24 24
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 24 PDW.A91R24.S0 c = true := by
  simp only [P512K.stA, P512K.ckG, P512K.ckM, P512K.ckB, P512K.ckH, P512K.alr, get_eq_nth]
  decide +kernel
theorem hbWp0 : Mean8.piece 0 272 1 14 16 24 c.W c.bW = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbWp1 : Mean8.piece 1 272 1 14 16 24 c.W c.bW = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbWp2 : Mean8.piece 2 272 1 14 16 24 c.W c.bW = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbWp3 : Mean8.piece 3 272 1 14 16 24 c.W c.bW = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbWp4 : Mean8.piece 4 272 1 14 16 24 c.W c.bW = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbW : stB 272 1 14 16 24 c.W c.bW = true := Mean8.rejoin 272 1 14 16 24 c.W c.bW hbWp0 hbWp1 hbWp2 hbWp3 hbWp4 (by decide +kernel)
theorem hbGp0 : Mean8.piece 0 272 1 14 16 24 c.G c.bG = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbGp1 : Mean8.piece 1 272 1 14 16 24 c.G c.bG = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbGp2 : Mean8.piece 2 272 1 14 16 24 c.G c.bG = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbGp3 : Mean8.piece 3 272 1 14 16 24 c.G c.bG = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbGp4 : Mean8.piece 4 272 1 14 16 24 c.G c.bG = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbG : stB 272 1 14 16 24 c.G c.bG = true := Mean8.rejoin 272 1 14 16 24 c.G c.bG hbGp0 hbGp1 hbGp2 hbGp3 hbGp4 (by decide +kernel)
theorem hbXp0 : Mean8.piece 0 272 1 14 16 24 c.VX c.bX = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbXp1 : Mean8.piece 1 272 1 14 16 24 c.VX c.bX = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbXp2 : Mean8.piece 2 272 1 14 16 24 c.VX c.bX = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbXp3 : Mean8.piece 3 272 1 14 16 24 c.VX c.bX = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbXp4 : Mean8.piece 4 272 1 14 16 24 c.VX c.bX = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbX : stB 272 1 14 16 24 c.VX c.bX = true := Mean8.rejoin 272 1 14 16 24 c.VX c.bX hbXp0 hbXp1 hbXp2 hbXp3 hbXp4 (by decide +kernel)
theorem hbOp0 : Mean8.piece 0 272 1 14 16 24 c.VO c.bO = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbOp1 : Mean8.piece 1 272 1 14 16 24 c.VO c.bO = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbOp2 : Mean8.piece 2 272 1 14 16 24 c.VO c.bO = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbOp3 : Mean8.piece 3 272 1 14 16 24 c.VO c.bO = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbOp4 : Mean8.piece 4 272 1 14 16 24 c.VO c.bO = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbO : stB 272 1 14 16 24 c.VO c.bO = true := Mean8.rejoin 272 1 14 16 24 c.VO c.bO hbOp0 hbOp1 hbOp2 hbOp3 hbOp4 (by decide +kernel)
theorem hbHp0 : Mean8.piece 0 272 1 14 16 24 c.Y c.bH = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbHp1 : Mean8.piece 1 272 1 14 16 24 c.Y c.bH = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbHp2 : Mean8.piece 2 272 1 14 16 24 c.Y c.bH = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbHp3 : Mean8.piece 3 272 1 14 16 24 c.Y c.bH = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbHp4 : Mean8.piece 4 272 1 14 16 24 c.Y c.bH = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbH : stB 272 1 14 16 24 c.Y c.bH = true := Mean8.rejoin 272 1 14 16 24 c.Y c.bH hbHp0 hbHp1 hbHp2 hbHp3 hbHp4 (by decide +kernel)
theorem hbDp0 : Mean8.piece 0 544 1024 14746 16384 24 c.Y c.bD = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbDp1 : Mean8.piece 1 544 1024 14746 16384 24 c.Y c.bD = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbDp2 : Mean8.piece 2 544 1024 14746 16384 24 c.Y c.bD = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbDp3 : Mean8.piece 3 544 1024 14746 16384 24 c.Y c.bD = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbDp4 : Mean8.piece 4 544 1024 14746 16384 24 c.Y c.bD = true := by
  simp only [P512K.Mean8.piece, P512K.bT, P512K.pk0, get_eq_nth]
  decide +kernel
theorem hbD : stB 544 1024 14746 16384 24 c.Y c.bD = true := Mean8.rejoin 544 1024 14746 16384 24 c.Y c.bD hbDp0 hbDp1 hbDp2 hbDp3 hbDp4 (by decide +kernel)
theorem hF1 : stF 24 Lcr.K1 PDW.A91R24.S0.f1 c.F1 = true := by
  simp only [P512K.stF, P512K.fam, P512K.fF2, mul_dot, columns, P512K.kE, P512K.qT, P512K.hz, get_eq_nth, fL_eq, fLL_eq, fL3_eq]
  decide +kernel
theorem hS1 : stS 24 c.F1 = true := by decide +kernel
theorem hF2 : stF 24 Lcr.K1 PDW.A91R24.S0.f2 c.F2 = true := by
  simp only [P512K.stF, P512K.fam, P512K.fF2, mul_dot, columns, P512K.kE, P512K.qT, P512K.hz, get_eq_nth, fL_eq, fLL_eq, fL3_eq]
  decide +kernel
theorem hS2 : stS 24 c.F2 = true := by decide +kernel
theorem hT : stT 24 PDW.A91R24.S0 Lcr c = true := by decide +kernel
theorem hO : stM 24 PDW.A91R24.S0 PDW.A91R24.S0.eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by
  simp only [P512K.stM, P512K.rb, P512K.bv, P512K.g3, P512K.dr, P512K.ckG, P512K.ckH, P512K.alr, get_eq_nth, fLL_eq, fL3_eq]
  decide +kernel
theorem hM : stM 24 PDW.A91R24.S0 PDW.A91R24.S0.eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by
  simp only [P512K.stM, P512K.rb, P512K.bv, P512K.g3, P512K.dr, P512K.ckG, P512K.ckH, P512K.alr, get_eq_nth, fLL_eq, fL3_eq]
  decide +kernel
theorem hH : stP 24 Lcr.KH c.bH c.o.PH = true := by
  simp only [P512K.stP, P512K.rb, P512K.bv, P512K.g3, P512K.pR, P512K.dr, P512K.ckG, P512K.ckM, P512K.ckB, P512K.ckH, P512K.alr, P512K.rt,
    get_eq_nth, blockLog_eq, addTerms_eq, P512K.ev_eq, fLL_eq, fL3_eq]
  decide +kernel
theorem hD : stP 24 Lcr.KD c.bD c.o.PD = true := by
  simp only [P512K.stP, P512K.rb, P512K.bv, P512K.g3, P512K.pR, P512K.dr, P512K.ckG, P512K.ckM, P512K.ckB, P512K.ckH, P512K.alr, P512K.rt,
    get_eq_nth, blockLog_eq, addTerms_eq, P512K.ev_eq, fLL_eq, fL3_eq]
  decide +kernel
theorem hUa0 : Owner7.check [0,1] 24 PDW.A91R24.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := by
  simp only [P512K.Owner7.check, P512K.rb, P512K.bv, P512K.g3, get_eq_nth, fLL_eq, P512K.hm, P512K.lg, blockLog_eq]
  decide +kernel
theorem hUa1 : Owner7.check [2,3,4] 24 PDW.A91R24.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := by
  simp only [P512K.Owner7.check, P512K.rb, P512K.bv, P512K.g3, get_eq_nth, fLL_eq, P512K.hm, P512K.lg, blockLog_eq]
  decide +kernel
theorem hUa2 : Owner7.check [5,6,7,8] 24 PDW.A91R24.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := by
  simp only [P512K.Owner7.check, P512K.rb, P512K.bv, P512K.g3, get_eq_nth, fLL_eq, P512K.hm, P512K.lg, blockLog_eq]
  decide +kernel
theorem hU : stU 24 PDW.A91R24.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := Owner7.rejoin 24 PDW.A91R24.S0 Lcr.J c.bX c.DS c.D8 c.o.U (by decide +kernel) hUa0 hUa1 hUa2

theorem hE : bd2 (2 ^ 112) PDW.A91R24.S0.E = true := by decide +kernel
theorem assemble (q : Nat) (S : P512S.St) (L : Ls0)
    (e0 : (ckS q S.E &. ckS q S.n1.E &. ckS q S.n2.E &. ckS q S.f1.E &. ckS q S.f2.E &. true) = true)
    (e1 : ckL q 3431 (P512G.get [] L.K 0) S.E = true)
    (e2 : ckL q 4096 (P512G.get [] L.K 1) S.n1.E = true)
    (e3 : ckL q 4096 (P512G.get [] L.K 2) S.n2.E = true)
    (e4 : ckL q 4096 (P512G.get [] L.K 3) S.n1.E = true)
    (e5 : ckL q 4096 (P512G.get [] L.K 4) S.n2.E = true)
    : ckV q S L = true := by
  unfold ckV
  rw [e1, e2, e3, e4, e5]
  exact e0
theorem block0 : (ckS 24 PDW.A91R24.S0.E &. ckS 24 PDW.A91R24.S0.n1.E &. ckS 24 PDW.A91R24.S0.n2.E &. ckS 24 PDW.A91R24.S0.f1.E &. ckS 24 PDW.A91R24.S0.f2.E &. true) = true := by decide +kernel
theorem block1 : ckL 24 3431 (P512G.get [] L0r.K 0) PDW.A91R24.S0.E = true := by
  simp only [P512K.ckL, get_eq_nth, addTerms_eq, fLL_eq]
  decide +kernel
theorem block2 : ckL 24 4096 (P512G.get [] L0r.K 1) PDW.A91R24.S0.n1.E = true := by
  simp only [P512K.ckL, get_eq_nth, addTerms_eq, fLL_eq]
  decide +kernel
theorem block3 : ckL 24 4096 (P512G.get [] L0r.K 2) PDW.A91R24.S0.n2.E = true := by
  simp only [P512K.ckL, get_eq_nth, addTerms_eq, fLL_eq]
  decide +kernel
theorem block4 : ckL 24 4096 (P512G.get [] L0r.K 3) PDW.A91R24.S0.n1.E = true := by
  simp only [P512K.ckL, get_eq_nth, addTerms_eq, fLL_eq]
  decide +kernel
theorem block5 : ckL 24 4096 (P512G.get [] L0r.K 4) PDW.A91R24.S0.n2.E = true := by
  simp only [P512K.ckL, get_eq_nth, addTerms_eq, fLL_eq]
  decide +kernel
theorem hV : ckV 24 PDW.A91R24.S0 L0r = true := assemble 24 PDW.A91R24.S0 L0r block0 block1 block2 block3 block4 block5

theorem hd0 : stD 24 PDW.A91R24.S0 c 0 11 = true := by
  simp only [P512K.stD, P512K.dL, P512K.bv, P512K.g3, get_eq_nth, fL_eq]
  decide +kernel
theorem hd11 : stD 24 PDW.A91R24.S0 c 11 5 = true := by
  simp only [P512K.stD, P512K.dL, P512K.bv, P512K.g3, get_eq_nth, fL_eq]
  decide +kernel
theorem hd16 : stD 24 PDW.A91R24.S0 c 16 5 = true := by
  simp only [P512K.stD, P512K.dL, P512K.bv, P512K.g3, get_eq_nth, fL_eq]
  decide +kernel
theorem hd21 : stD 24 PDW.A91R24.S0 c 21 4 = true := by
  simp only [P512K.stD, P512K.dL, P512K.bv, P512K.g3, get_eq_nth, fL_eq]
  decide +kernel
-- Share the common form across both routes, checking both expected results.
local notation "wide64_0" => (p0 24 16 PDW.A91R24.S0 L0r c.o [(2, Lgr2, 107169197446044591708803619600087028108801088429937040969)] (e1 6699503009712062626282177460346635166281197096805696061463140871900810052570311588704104314971686401215568925312807246538652685129457174129492533856526657358815106582408005920227328 9841775947181649565392329430472547587314209217914592475919662245533270622965851999799881072757944016626304427685297944080737424080256531135084923703086708443016228604109218897723392))
local notation "wide32_0" => (p0 24 16 PDW.A91R24.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 177248510687527203903573885028246776522849479091184273291)] (e1 6699503009712062626282177460346635166281197096805696061463140871900810052570311588704104314971686401215568925312807246538652685129457174129492533856526657358815106582408005920227328 94260555874817504054310135124907457091457166528005706839904947089112808538215680590086663296345022638217622226595247775431370426170167283550244653850862327540957341693461078871113728))
private theorem both0 : (wide64_0 && wide32_0) = true := by
  simp only [P512K.p0, P512K.frm, P512K.fS, P512K.fP, P512K.pyL, mul_dot, mask_dot, columns, P512K.qT, P512K.hz, get_eq_nth, addTerms_eq, fL_eq, fLL_eq]
  decide +kernel
theorem h64_0 : wide64_0 = true := (Bool.and_eq_true_iff.mp both0).1
local notation "wide64_1" => (p1 24 16 PDW.A91R24.S0 L0r c.o [(2, Lgr2, 107169197446044591708803619600087028108801088429937040969)] (e1 356365105764095530641897453054118951279124114433258539374373007778007226011810150018306667874573777048836837483769506141259885873661675546826258587020138890782191071605927855521792 536910401966927547134207573053097283209441548080270783117849657630698443440943936411860913604457952705369806573434327783283019502344212274238743446898631124147977494785682837602304))
local notation "wide32_1" => (p1 24 16 PDW.A91R24.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 177248510687527203903573885028246776522849479091184273291)] (e1 356365105764095530641897453054118951279124114433258539374373007778007226011810150018306667874573777048836837483769506141259885873661675546826258587020138890782191071605927855521792 5147505047882644888730357397762067488616636381445857568366223250498407936329105060016470240142695248687764176778005781966497354753383447820546367617948393891368654580876991583485952))
private theorem both1 : (wide64_1 && wide32_1) = true := by
  simp only [P512K.p1, P512K.frm, P512K.fS, P512K.fP, P512K.pyL, mul_dot, mask_dot, columns, P512K.qT, P512K.hz, get_eq_nth, addTerms_eq, fL_eq, fLL_eq]
  decide +kernel
theorem h64_1 : wide64_1 = true := (Bool.and_eq_true_iff.mp both1).1
local notation "wide64_2" => (p2 24 16 PDW.A91R24.S0 L0r c.o [(2, Lgr2, 107169197446044591708803619600087028108801088429937040969)] (e1 9593281633696621480839755553723008557970504636141745547224737462577389632742508803837730448755274879795701389606373502828537737781007928173624603035776377874675208143175331872768 14371814801055115318936379679508468188306899905949082321507625117223662860605261903493489634498249680631415848687690642464018924979926390395720662848194582355872989155802935721984))
local notation "wide32_2" => (p2 24 16 PDW.A91R24.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 177248510687527203903573885028246776522849479091184273291)] (e1 9593281633696621480839755553723008557970504636141745547224737462577389632742508803837730448755274879795701389606373502828537737781007928173624603035776377874675208143175331872768 138493989263099213738293427808376328587803799188189081080833676868949947006954280646757289815134873819857632031619841712242072636331434762895319181544083663343676708459354529988608))
private theorem both2 : (wide64_2 && wide32_2) = true := by
  simp only [P512K.p2, P512K.frm, P512K.fS, P512K.fP, P512K.pyL, mul_dot, mask_dot, columns, P512K.qT, P512K.hz, get_eq_nth, addTerms_eq, fL_eq, fLL_eq]
  decide +kernel
theorem h64_2 : wide64_2 = true := (Bool.and_eq_true_iff.mp both2).1
local notation "wide64_3" => (p3 24 16 PDW.A91R24.S0 L0r c.o [(2, Lgr2, 107169197446044591708803619600087028108801088429937040969)] (e1 4750065126592810526903717100734486101529961278571961417753327833413114109543637708700584343477664794082912055020006342640272309784492763326959682259879430530423020454838476799475712 3777561744597884185070125687504543172127936742682559395517994116568748869738855767644426075126133387670659767112891799077840761984228521442525690401045559001035911507341321405726720))
local notation "wide32_3" => (p3 24 16 PDW.A91R24.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 177248510687527203903573885028246776522849479091184273291)] (e1 4750065126592810526903717100734486101529961278571961417753327833413114109543637708700584343477664794082912055020006342640272309784492763326959682259879430530423020454838476799475712 35385369118818994037529949152123991943992902009685411673646797351103858280041485521922128680910942064521751492781479570362342641521416468466623888632858401055567914061922385134616576))
private theorem both3 : (wide64_3 && wide32_3) = true := by
  simp only [P512K.p3, P512K.frm, P512K.fS, P512K.fP, P512K.pyL, mul_dot, mask_dot, columns, P512K.qT, P512K.hz, get_eq_nth, addTerms_eq, fL_eq, fLL_eq]
  decide +kernel
theorem h64_3 : wide64_3 = true := (Bool.and_eq_true_iff.mp both3).1
local notation "wide64_4" => (p4 24 16 PDW.A91R24.S0 L0r c.o [(2, Lgr2, 107169197446044591708803619600087028108801088429937040969)] (e1 122666326332143330249718867303309918054289050439081850067770959912663746973373545807286176686715183287508667003998986346936118263378360873447564332977548016928861128421369266044928 97778883744221894768829152348601392310971537031019231437897437624354117199075081790891380400045313003800255852199824038947412864520168552422868016703512116107102666160098678669312))
local notation "wide32_4" => (p4 24 16 PDW.A91R24.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 177248510687527203903573885028246776522849479091184273291)] (e1 122666326332143330249718867303309918054289050439081850067770959912663746973373545807286176686715183287508667003998986346936118263378360873447564332977548016928861128421369266044928 918336482071287887580238944073116267514396999069517190107349418137573381975315618400482860218298068861331716789113389970194554071459688913362984248978145484829743296667989537980416))
private theorem both4 : (wide64_4 && wide32_4) = true := by
  simp only [P512K.p4, P512K.frm, P512K.fS, P512K.fP, P512K.pyL, mul_dot, mask_dot, columns, P512K.qT, P512K.hz, get_eq_nth, addTerms_eq, fL_eq, fLL_eq]
  decide +kernel
theorem h64_4 : wide64_4 = true := (Bool.and_eq_true_iff.mp both4).1
local notation "wide64_5" => (p5 24 16 PDW.A91R24.S0 L0r c.o [(2, Lgr2, 107169197446044591708803619600087028108801088429937040969)] (e1 265573731994950934394956255054959527578286640720100690621431671872072403257072540011435328229934739861283183392086858406945079302473402859087253358525998746765715998172219594244096 412674862005904244614743011444631240001586945413777693730688076576802959736682046656390660372327360652118413457405427376067171697866579434852064543097645676049388923319204857249792))
local notation "wide32_5" => (p5 24 16 PDW.A91R24.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 177248510687527203903573885028246776522849479091184273291)] (e1 265573731994950934394956255054959527578286640720100690621431671872072403257072540011435328229934739861283183392086858406945079302473402859087253358525998746765715998172219594244096 3982170760815793168212305776589199072036965358280853040786690039966217121864082945231602074628241832947564006966259912114976579548982412786545533212228779194324633652641748437958656))
private theorem both5 : (wide64_5 && wide32_5) = true := by
  simp only [P512K.p5, P512K.prd, P512K.vT, P512K.pk0, fLL_eq, fL3_eq, fL_eq, P512K.pS, P512K.pP, P512K.rcS, P512K.g3, get_eq_nth, addTerms_eq]
  decide +kernel
theorem h64_5 : wide64_5 = true := (Bool.and_eq_true_iff.mp both5).1
local notation "wide64_6" => (p6 24 16 PDW.A91R24.S0 L0r c.o [(2, Lgr2, 107169197446044591708803619600087028108801088429937040969)] (e1 1653307083277509704419185161909752991298112552929104565691967824674328207300574853632513379760637513559901025858533693899743292481093654340365587296664378394130215476985345536425984 1378523236837088424287770137173776791950486121793464606206843030773004830531179329914196130592735960902591566540806480113499821924220709614075795989795857097158864587822376373190656))
local notation "wide32_6" => (p6 24 16 PDW.A91R24.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 177248510687527203903573885028246776522849479091184273291)] (e1 1653307083277509704419185161909752991298112552929104565691967824674328207300574853632513379760637513559901025858533693899743292481093654340365587296664378394130215476985345536425984 12926812891738876210931458833603654354750154160979566331200243722175096263165114960790868955391083253283280149289039212438822657800376207107475529675414458752920255207575918471020544))
private theorem both6 : (wide64_6 && wide32_6) = true := by
  simp only [P512K.p6, P512K.prd, P512K.pS, P512K.pP, P512K.rcS, P512K.g3, get_eq_nth,
    addTerms_eq, fL3_eq, fLL_eq]
  decide +kernel
theorem h64_6 : wide64_6 = true := (Bool.and_eq_true_iff.mp both6).1
local notation "wide64_r" => (rst 24 16 PDW.A91R24.S0 L0r c.o [(2, Lgr2, 107169197446044591708803619600087028108801088429937040969)] 6699503009712062626282177460346635166281197096805696061463140871900810052570311588704104314971686401215568925312807246538652685129457174129492533856526657358815106582408005920227328 356365105764095530641897453054118951279124114433258539374373007778007226011810150018306667874573777048836837483769506141259885873661675546826258587020138890782191071605927855521792 9593281633696621480839755553723008557970504636141745547224737462577389632742508803837730448755274879795701389606373502828537737781007928173624603035776377874675208143175331872768 4750065126592810526903717100734486101529961278571961417753327833413114109543637708700584343477664794082912055020006342640272309784492763326959682259879430530423020454838476799475712 122666326332143330249718867303309918054289050439081850067770959912663746973373545807286176686715183287508667003998986346936118263378360873447564332977548016928861128421369266044928 265573731994950934394956255054959527578286640720100690621431671872072403257072540011435328229934739861283183392086858406945079302473402859087253358525998746765715998172219594244096 1653307083277509704419185161909752991298112552929104565691967824674328207300574853632513379760637513559901025858533693899743292481093654340365587296664378394130215476985345536425984 [9841775947181649565392329430472547587314209217914592475919662245533270622965851999799881072757944016626304427685297944080737424080256531135084923703086708443016228604109218897723392] [536910401966927547134207573053097283209441548080270783117849657630698443440943936411860913604457952705369806573434327783283019502344212274238743446898631124147977494785682837602304] [14371814801055115318936379679508468188306899905949082321507625117223662860605261903493489634498249680631415848687690642464018924979926390395720662848194582355872989155802935721984] [3777561744597884185070125687504543172127936742682559395517994116568748869738855767644426075126133387670659767112891799077840761984228521442525690401045559001035911507341321405726720] [97778883744221894768829152348601392310971537031019231437897437624354117199075081790891380400045313003800255852199824038947412864520168552422868016703512116107102666160098678669312] [412674862005904244614743011444631240001586945413777693730688076576802959736682046656390660372327360652118413457405427376067171697866579434852064543097645676049388923319204857249792] [1378523236837088424287770137173776791950486121793464606206843030773004830531179329914196130592735960902591566540806480113499821924220709614075795989795857097158864587822376373190656])
local notation "wide32_r" => (rst 24 16 PDW.A91R24.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 177248510687527203903573885028246776522849479091184273291)] 6699503009712062626282177460346635166281197096805696061463140871900810052570311588704104314971686401215568925312807246538652685129457174129492533856526657358815106582408005920227328 356365105764095530641897453054118951279124114433258539374373007778007226011810150018306667874573777048836837483769506141259885873661675546826258587020138890782191071605927855521792 9593281633696621480839755553723008557970504636141745547224737462577389632742508803837730448755274879795701389606373502828537737781007928173624603035776377874675208143175331872768 4750065126592810526903717100734486101529961278571961417753327833413114109543637708700584343477664794082912055020006342640272309784492763326959682259879430530423020454838476799475712 122666326332143330249718867303309918054289050439081850067770959912663746973373545807286176686715183287508667003998986346936118263378360873447564332977548016928861128421369266044928 265573731994950934394956255054959527578286640720100690621431671872072403257072540011435328229934739861283183392086858406945079302473402859087253358525998746765715998172219594244096 1653307083277509704419185161909752991298112552929104565691967824674328207300574853632513379760637513559901025858533693899743292481093654340365587296664378394130215476985345536425984 [94260555874817504054310135124907457091457166528005706839904947089112808538215680590086663296345022638217622226595247775431370426170167283550244653850862327540957341693461078871113728] [5147505047882644888730357397762067488616636381445857568366223250498407936329105060016470240142695248687764176778005781966497354753383447820546367617948393891368654580876991583485952] [138493989263099213738293427808376328587803799188189081080833676868949947006954280646757289815134873819857632031619841712242072636331434762895319181544083663343676708459354529988608] [35385369118818994037529949152123991943992902009685411673646797351103858280041485521922128680910942064521751492781479570362342641521416468466623888632858401055567914061922385134616576] [918336482071287887580238944073116267514396999069517190107349418137573381975315618400482860218298068861331716789113389970194554071459688913362984248978145484829743296667989537980416] [3982170760815793168212305776589199072036965358280853040786690039966217121864082945231602074628241832947564006966259912114976579548982412786545533212228779194324633652641748437958656] [12926812891738876210931458833603654354750154160979566331200243722175096263165114960790868955391083253283280149289039212438822657800376207107475529675414458752920255207575918471020544])
private theorem bothr : (wide64_r && wide32_r) = true := by
  simp only [P512K.rst, P512K.gM, P512K.gU, P512K.uP, P512K.mP, P512K.rd3, P512K.g3, get_eq_nth, addTerms_eq, fLL_eq, fL3_eq]
  decide +kernel
theorem h64_r : wide64_r = true := (Bool.and_eq_true_iff.mp bothr).1
theorem h64 : run2 24 16 PDW.A91R24.S0 L0r c.o [(2, Lgr2, 107169197446044591708803619600087028108801088429937040969)] = true := run2_cut h64_0 h64_1 h64_2 h64_3 h64_4 h64_5 h64_6 h64_r
theorem h32_0 : wide32_0 = true := (Bool.and_eq_true_iff.mp both0).2
theorem h32_1 : wide32_1 = true := (Bool.and_eq_true_iff.mp both1).2
theorem h32_2 : wide32_2 = true := (Bool.and_eq_true_iff.mp both2).2
theorem h32_3 : wide32_3 = true := (Bool.and_eq_true_iff.mp both3).2
theorem h32_4 : wide32_4 = true := (Bool.and_eq_true_iff.mp both4).2
theorem h32_5 : wide32_5 = true := (Bool.and_eq_true_iff.mp both5).2
theorem h32_6 : wide32_6 = true := (Bool.and_eq_true_iff.mp both6).2
theorem h32_r : wide32_r = true := (Bool.and_eq_true_iff.mp bothr).2
theorem h32 : run2 24 16 PDW.A91R24.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 177248510687527203903573885028246776522849479091184273291)] = true := run2_cut h32_0 h32_1 h32_2 h32_3 h32_4 h32_5 h32_6 h32_r
end Test24
end Pair54.Wide
