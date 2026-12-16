-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Product9
import ShrincsGolfCandidate.S54W.R9Wide19
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Split
open P512K P512P P512S P512V P512G PD0 Lean Meta Elab
-- Evaluate the simplified expression, retaining its equality to the original check.
-- Each proof of the change of representation is shared across the loads.
namespace LowerChecks
open Pair54.Wide.Test24 (get_eq_nth blockLog_eq addTerms_eq mask_dot mul_dot columns)
noncomputable section

def reduced_stM (q : ℕ) (S : St) (e κ : ℕ) (D K : P512K.T3) (K1 : P512K.T2) (M : P512K.T3) :
    { x : Bool // stM q S e κ D K K1 M = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.stM, P512K.rb, P512K.bv, P512K.g3, P512K.dr, P512K.ckG, P512K.ckH, P512K.alr, get_eq_nth, fLL_eq, fL3_eq]
  rfl

theorem via_stM {q : ℕ} {S : St} {e κ : ℕ} {D K : P512K.T3} {K1 : P512K.T2} {M : P512K.T3} :
    (reduced_stM q S e κ D K K1 M).val = true → stM q S e κ D K K1 M = true :=
  (reduced_stM q S e κ D K K1 M).property.trans

def reduced_stP (q : ℕ) (K : List (ℕ × P512K.T2)) (b P : P512K.T3) :
    { x : Bool // stP q K b P = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.stP, P512K.rb, P512K.bv, P512K.g3, P512K.pR, P512K.dr, P512K.ckG, P512K.ckM, P512K.ckB, P512K.ckH, P512K.alr, P512K.rt, get_eq_nth, blockLog_eq, addTerms_eq, fLL_eq, fL3_eq]
  rfl

theorem via_stP {q : ℕ} {K : List (ℕ × P512K.T2)} {b P : P512K.T3} :
    (reduced_stP q K b P).val = true → stP q K b P = true :=
  (reduced_stP q K b P).property.trans

def reduced_check (owners : List Nat) (q : ℕ) (S : St) (J b D D8 : P512K.T3) (U : List P512K.T3) :
    { x : Bool // Owner7.check owners q S J b D D8 U = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.Owner7.check, P512K.rb, P512K.bv, P512K.g3, get_eq_nth, fLL_eq, P512K.hm, P512K.lg, blockLog_eq]
  rfl

theorem via_check {owners : List Nat} {q : ℕ} {S : St} {J b D D8 : P512K.T3} {U : List P512K.T3} :
    (reduced_check owners q S J b D D8 U).val = true → Owner7.check owners q S J b D D8 U = true :=
  (reduced_check owners q S J b D D8 U).property.trans

def reduced_ckL (q k : ℕ) (K : P512K.T3) (E : P512K.T2) :
    { x : Bool // ckL q k K E = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.ckL, get_eq_nth, addTerms_eq, fLL_eq]
  rfl

theorem via_ckL {q k : ℕ} {K : P512K.T3} {E : P512K.T2} :
    (reduced_ckL q k K E).val = true → ckL q k K E = true :=
  (reduced_ckL q k K E).property.trans

def reduced_p0 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) :
    { x : Bool // p0 q go S L0 o Gs k = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.p0, P512K.frm, P512K.fS, P512K.fP, P512K.pyL, mul_dot, mask_dot, columns, P512K.qT, P512K.hz, get_eq_nth, addTerms_eq, fL_eq, fLL_eq]
  rfl

theorem via_p0 {q go : ℕ} {S : St} {L0 : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {k : ℕ → List ℕ → Bool} :
    (reduced_p0 q go S L0 o Gs k).val = true → p0 q go S L0 o Gs k = true :=
  (reduced_p0 q go S L0 o Gs k).property.trans

def reduced_p1 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) :
    { x : Bool // p1 q go S L0 o Gs k = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.p1, P512K.frm, P512K.fS, P512K.fP, P512K.pyL, mul_dot, mask_dot, columns, P512K.qT, P512K.hz, get_eq_nth, addTerms_eq, fL_eq, fLL_eq]
  rfl

theorem via_p1 {q go : ℕ} {S : St} {L0 : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {k : ℕ → List ℕ → Bool} :
    (reduced_p1 q go S L0 o Gs k).val = true → p1 q go S L0 o Gs k = true :=
  (reduced_p1 q go S L0 o Gs k).property.trans

def reduced_p2 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) :
    { x : Bool // p2 q go S L0 o Gs k = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.p2, P512K.frm, P512K.fS, P512K.fP, P512K.pyL, mul_dot, mask_dot, columns, P512K.qT, P512K.hz, get_eq_nth, addTerms_eq, fL_eq, fLL_eq]
  rfl

theorem via_p2 {q go : ℕ} {S : St} {L0 : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {k : ℕ → List ℕ → Bool} :
    (reduced_p2 q go S L0 o Gs k).val = true → p2 q go S L0 o Gs k = true :=
  (reduced_p2 q go S L0 o Gs k).property.trans

def reduced_p3 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) :
    { x : Bool // p3 q go S L0 o Gs k = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.p3, P512K.frm, P512K.fS, P512K.fP, P512K.pyL, mul_dot, mask_dot, columns, P512K.qT, P512K.hz, get_eq_nth, addTerms_eq, fL_eq, fLL_eq]
  rfl

theorem via_p3 {q go : ℕ} {S : St} {L0 : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {k : ℕ → List ℕ → Bool} :
    (reduced_p3 q go S L0 o Gs k).val = true → p3 q go S L0 o Gs k = true :=
  (reduced_p3 q go S L0 o Gs k).property.trans

def reduced_p4 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) :
    { x : Bool // p4 q go S L0 o Gs k = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.p4, P512K.frm, P512K.fS, P512K.fP, P512K.pyL, mul_dot, mask_dot, columns, P512K.qT, P512K.hz, get_eq_nth, addTerms_eq, fL_eq, fLL_eq]
  rfl

theorem via_p4 {q go : ℕ} {S : St} {L0 : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {k : ℕ → List ℕ → Bool} :
    (reduced_p4 q go S L0 o Gs k).val = true → p4 q go S L0 o Gs k = true :=
  (reduced_p4 q go S L0 o Gs k).property.trans

def reduced_p5 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) :
    { x : Bool // p5 q go S L0 o Gs k = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.p5, P512K.prd, P512K.pS, P512K.pP, P512K.rcS, P512K.g3, get_eq_nth, addTerms_eq]
  rfl

theorem via_p5 {q go : ℕ} {S : St} {L0 : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {k : ℕ → List ℕ → Bool} :
    (reduced_p5 q go S L0 o Gs k).val = true → p5 q go S L0 o Gs k = true :=
  (reduced_p5 q go S L0 o Gs k).property.trans

def reduced_p6 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) :
    { x : Bool // p6 q go S L0 o Gs k = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.p6, P512K.prd, P512K.pS, P512K.pP, P512K.rcS, P512K.g3, get_eq_nth, addTerms_eq]
  rfl

theorem via_p6 {q go : ℕ} {S : St} {L0 : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {k : ℕ → List ℕ → Bool} :
    (reduced_p6 q go S L0 o Gs k).val = true → p6 q go S L0 o Gs k = true :=
  (reduced_p6 q go S L0 o Gs k).property.trans

def reduced_rst (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (s0 s1 s2 s3 s4 s5 s6 : ℕ) (v0 v1 v2 v3 v4 v5 v6 : List ℕ) :
    { x : Bool // rst q go S L0 o Gs s0 s1 s2 s3 s4 s5 s6 v0 v1 v2 v3 v4 v5 v6 = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.rst, P512K.gM, P512K.gU, P512K.uP, P512K.mP, P512K.rd3, P512K.g3, get_eq_nth, addTerms_eq, fLL_eq, fL3_eq]
  rfl

theorem via_rst {q go : ℕ} {S : St} {L0 : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {s0 s1 s2 s3 s4 s5 s6 : ℕ} {v0 v1 v2 v3 v4 v5 v6 : List ℕ} :
    (reduced_rst q go S L0 o Gs s0 s1 s2 s3 s4 s5 s6 v0 v1 v2 v3 v4 v5 v6).val = true → rst q go S L0 o Gs s0 s1 s2 s3 s4 s5 s6 v0 v1 v2 v3 v4 v5 v6 = true :=
  (reduced_rst q go S L0 o Gs s0 s1 s2 s3 s4 s5 s6 v0 v1 v2 v3 v4 v5 v6).property.trans

def reduced_first (q go : ℕ) (S : St) (L : Ls0) (o : Out) (a : ℕ) :
    { x : Bool // Product9.first q go S L o a = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [Product9.first, Product9.tabulate, P512K.vT, P512K.pk0, fLL_eq, fL3_eq, fL_eq,
    P512K.pS, P512K.rcS, P512K.g3, get_eq_nth, addTerms_eq]
  rfl

theorem via_first {q go : ℕ} {S : St} {L : Ls0} {o : Out} {a : ℕ} :
    (reduced_first q go S L o a).val = true → Product9.first q go S L o a = true :=
  (reduced_first q go S L o a).property.trans

def reduced_groups (q go : ℕ) (S : St) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (a b : ℕ) :
    { x : Bool // Product9.groups q go S o Gs a b = x } := by
  refine' ⟨_, _⟩
  rotate_left
  simp only [P512K.Product9.groups, P512K.Product9.paired, P512K.Product9.tabulate, P512K.vT,
    P512K.pk0, fLL_eq, fL3_eq, fL_eq, P512K.pP, P512K.rcS, P512K.g3, get_eq_nth, addTerms_eq]
  rfl

theorem via_groups {q go : ℕ} {S : St} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {a b : ℕ} :
    (reduced_groups q go S o Gs a b).val = true → Product9.groups q go S o Gs a b = true :=
  (reduced_groups q go S o Gs a b).property.trans
end
end LowerChecks

elab "round16At19 " q:num : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let q := q.getNat; let env ← getEnv
    let S ← rdSt env (mkConst ``PDW.A91R19.S0)
    let K1 ← rdL (rdL (rdL (rdN env) env) env) env (mkConst ``PWK.K1r)
    let T14r ← rdL (rdL (rdN env) env) env (mkConst ``Pair54.Packed.T14r)
    let T8r ← rdL (rdL (rdN env) env) env (mkConst ``Pair54.Packed.T8r)
    let S14r ← rdL (rdL (rdN env) env) env (mkConst ``Pair54.Packed.S14r)
    let S8r ← rdL (rdL (rdN env) env) env (mkConst ``Pair54.Packed.S8r)
    let L : P512K.Lc := ⟨KOr, KVr, [(4, KHr4), (2, KHr2), (1, KHr1), (4, KHr12), (2, KHr10), (1, KHr9)], [(4, KDr4), (2, KDr2), (1, KDr1), (4, KDr12), (2, KDr10), (1, KDr9)], Jr, T14r, T8r, S14r, S8r, K1⟩
    let (T, _, U) := gen1 q S L
    for (n, t) in T.drop 13 do addL (ns ++ .mkSimple n) t

    addL (ns ++ `U) U
namespace Test19
round16At19 19
noncomputable def c : Ck := { Pair54.Wide.Test19.c with DT := DT, DS := DS, D8 := D8, o := ⟨MO, MT, U, PH, PD⟩ }
theorem hA : stA 19 PDW.A91R19.S0 c = true := Pair54.Wide.Test19.hA
theorem hbW : stB 272 1 14 16 19 c.W c.bW = true := Pair54.Wide.Test19.hbW
theorem hbG : stB 272 1 14 16 19 c.G c.bG = true := Pair54.Wide.Test19.hbG
theorem hbX : stB 272 1 14 16 19 c.VX c.bX = true := Pair54.Wide.Test19.hbX
theorem hbO : stB 272 1 14 16 19 c.VO c.bO = true := Pair54.Wide.Test19.hbO
theorem hbH : stB 272 1 14 16 19 c.Y c.bH = true := Pair54.Wide.Test19.hbH
theorem hbD : stB 544 1024 14746 16384 19 c.Y c.bD = true := Pair54.Wide.Test19.hbD
theorem hF1 : stF 19 Lcr.K1 PDW.A91R19.S0.f1 c.F1 = true := Pair54.Wide.Test19.hF1
theorem hS1 : stS 19 c.F1 = true := Pair54.Wide.Test19.hS1
theorem hF2 : stF 19 Lcr.K1 PDW.A91R19.S0.f2 c.F2 = true := Pair54.Wide.Test19.hF2
theorem hS2 : stS 19 c.F2 = true := Pair54.Wide.Test19.hS2
theorem hT : stT 19 PDW.A91R19.S0 Lcr c = true := by decide +kernel
theorem hO : stM 19 PDW.A91R19.S0 PDW.A91R19.S0.eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by
  apply LowerChecks.via_stM
  decide +kernel
theorem hM : stM 19 PDW.A91R19.S0 PDW.A91R19.S0.eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by
  apply LowerChecks.via_stM
  decide +kernel
theorem hH : stP 19 Lcr.KH c.bH c.o.PH = true := by
  apply LowerChecks.via_stP
  decide +kernel
theorem hD : stP 19 Lcr.KD c.bD c.o.PD = true := by
  apply LowerChecks.via_stP
  decide +kernel
theorem hUa0 : Owner7.check [0,1] 19 PDW.A91R19.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := by
  apply LowerChecks.via_check
  decide +kernel
theorem hUa1 : Owner7.check [2,3,4] 19 PDW.A91R19.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := by
  apply LowerChecks.via_check
  decide +kernel
theorem hUa2 : Owner7.check [5,6,7,8] 19 PDW.A91R19.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := by
  apply LowerChecks.via_check
  decide +kernel
theorem hU : stU 19 PDW.A91R19.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := Owner7.rejoin 19 PDW.A91R19.S0 Lcr.J c.bX c.DS c.D8 c.o.U (by decide +kernel) hUa0 hUa1 hUa2

theorem hE : bd2 (2 ^ 112) PDW.A91R19.S0.E = true := Pair54.Wide.Test19.hE
elab "initK19" : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let env ← getEnv
    let S ← rdSt env (mkConst ``PDW.A91R19.S0)
    let e ← rdL (rdL (rdN env) env) env (mkApp (mkConst ``P512S.St.E) (mkConst ``PDW.A91R19.S0))
    let tables := [(Kh0,e),(Kh1,S.n1.E),(Kh2,S.n2.E),(Kh3,S.n1.E),(Kh4,S.n2.E)]
    for ((k,E),i) in tables.zipIdx do
      let v := correct 19 (if i == 0 then 3431 else 4096) k E
      logInfo m!"Kh{i} changed {k != v}"
      addL (ns ++ .mkSimple ("raised" ++ toString i)) v
initK19
theorem up0 : raises Kh0 raised0 = true := by decide +kernel
theorem up1 : raises Kh1 raised1 = true := by decide +kernel
theorem up2 : raises Kh2 raised2 = true := by decide +kernel
theorem up3 : raises Kh3 raised3 = true := by decide +kernel
theorem up4 : raises Kh4 raised4 = true := by decide +kernel
noncomputable def L0r : Ls0 := { Pair54.Wide.L0r with K := [raised0,raised1,raised2,raised3,raised4] }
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
theorem block0 : (ckS 19 PDW.A91R19.S0.E &. ckS 19 PDW.A91R19.S0.n1.E &. ckS 19 PDW.A91R19.S0.n2.E &. ckS 19 PDW.A91R19.S0.f1.E &. ckS 19 PDW.A91R19.S0.f2.E &. true) = true := by decide +kernel
theorem block1 : ckL 19 3431 (P512G.get [] L0r.K 0) PDW.A91R19.S0.E = true := by
  apply LowerChecks.via_ckL
  decide +kernel
theorem block2 : ckL 19 4096 (P512G.get [] L0r.K 1) PDW.A91R19.S0.n1.E = true := by
  apply LowerChecks.via_ckL
  decide +kernel
theorem block3 : ckL 19 4096 (P512G.get [] L0r.K 2) PDW.A91R19.S0.n2.E = true := by
  apply LowerChecks.via_ckL
  decide +kernel
theorem block4 : ckL 19 4096 (P512G.get [] L0r.K 3) PDW.A91R19.S0.n1.E = true := by
  apply LowerChecks.via_ckL
  decide +kernel
theorem block5 : ckL 19 4096 (P512G.get [] L0r.K 4) PDW.A91R19.S0.n2.E = true := by
  apply LowerChecks.via_ckL
  decide +kernel
theorem hV : ckV 19 PDW.A91R19.S0 L0r = true := assemble 19 PDW.A91R19.S0 L0r block0 block1 block2 block3 block4 block5

theorem hd0 : stD 19 PDW.A91R19.S0 c 0 11 = true := Pair54.Wide.Test19.hd0
theorem hd11 : stD 19 PDW.A91R19.S0 c 11 5 = true := Pair54.Wide.Test19.hd11
theorem hd16 : stD 19 PDW.A91R19.S0 c 16 4 = true := Pair54.Wide.Test19.hd16
theorem h16_0 : p0 19 8 PDW.A91R19.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 54868849048787660332984453543233058916537255392171921231)] (e1 911744557843269363123555844625555665068516451653503234841711341407620388314779091085547590735344208866966910127268630634375760504537132463314758525438122614185130861688520704 8119356554376807673341182413873701858134859787316351456090948594675251059831407888058933832219531614737036631768406484844105836520816740052923267763943324663930652830086463488) = true := by
  apply LowerChecks.via_p0
  decide +kernel
theorem h16_1 : p1 19 8 PDW.A91R19.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 54868849048787660332984453543233058916537255392171921231)] (e1 40465335450891258071570042531066562474412017929384588990654379356958587653012074626903305020422908656908321141033988787394212535785637394405610021705992577878897708324880384 371065020104940156996892863677879938014508019488722226146339380873480868627262639801534248033803513759499355723141443956623899620172224530673647588298864042696407313893294080) = true := by
  apply LowerChecks.via_p1
  decide +kernel
theorem h16_2 : p2 19 8 PDW.A91R19.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 54868849048787660332984453543233058916537255392171921231)] (e1 1717583886970918780180216591181037198337726546511611160582321163002064673764594537770580870302191757770562262599752889218684341116885201096526610655421711107119249199464448 15675753734721467433592499553428223883090151366643742607035938214000764379311769445537396810329201160713251176636918549309694854091864859922544901717966228990326774777774080) = true := by
  apply LowerChecks.via_p2
  decide +kernel
theorem h16_3 : p3 19 8 PDW.A91R19.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 54868849048787660332984453543233058916537255392171921231)] (e1 496871222221448856748659455415791661146359031586525003909252525175698173700674204650327709984798052441402367642008793872137149189486809841874931622883561986461668129135132672 2573237368779716952138995998271565052811981579823131998156067892328110465838279633690143874186267596207138770574445629272069490967111774793596763774068670370760674246672777216) = true := by
  apply LowerChecks.via_p3
  decide +kernel
theorem h16_4 : p4 19 8 PDW.A91R19.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 54868849048787660332984453543233058916537255392171921231)] (e1 20354727242233989174374570572624511192397765754793420014271024776836427896059166285178991747222854809705678395388273298566320922772029295474047304577593975556001090005630976 105617315182905732226405039919747839485577803462761090325409772130846308712809622226478315616385567031955886432565882446063015279867164828604682806157144275475557270064988160) = true := by
  apply LowerChecks.via_p4
  decide +kernel
theorem h16_5 : p5 19 8 PDW.A91R19.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 54868849048787660332984453543233058916537255392171921231)] (e1 54165819418968551373730414032025703044878008616373737175669125930314206679478494366744193079084807271250792929304286997600161857981198444191331581106558683814940079325970432 515511065664409341620643427703820834878996780707011445904892546024913824357792115917539084822376564991167302244707439461714152619081250019503892065672040215251287786622287872) = true := by
  apply LowerChecks.via_p5
  decide +kernel
theorem h16_6 : p6 19 8 PDW.A91R19.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 54868849048787660332984453543233058916537255392171921231)] (e1 297803583275729147205169301466406318274550899211080912503751544252449902822697556815155214498534841156830616101997983037025143698967954432844389473226656488790005986795454464 1618622858480772859010082796748448326915392920994381045341206388906454224588620851273620135065983291703691850693346692930237996305136001220608521417428801887377894647955193856) = true := by
  apply LowerChecks.via_p6
  decide +kernel
theorem h16_r : rst 19 8 PDW.A91R19.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 54868849048787660332984453543233058916537255392171921231)] 911744557843269363123555844625555665068516451653503234841711341407620388314779091085547590735344208866966910127268630634375760504537132463314758525438122614185130861688520704 40465335450891258071570042531066562474412017929384588990654379356958587653012074626903305020422908656908321141033988787394212535785637394405610021705992577878897708324880384 1717583886970918780180216591181037198337726546511611160582321163002064673764594537770580870302191757770562262599752889218684341116885201096526610655421711107119249199464448 496871222221448856748659455415791661146359031586525003909252525175698173700674204650327709984798052441402367642008793872137149189486809841874931622883561986461668129135132672 20354727242233989174374570572624511192397765754793420014271024776836427896059166285178991747222854809705678395388273298566320922772029295474047304577593975556001090005630976 54165819418968551373730414032025703044878008616373737175669125930314206679478494366744193079084807271250792929304286997600161857981198444191331581106558683814940079325970432 297803583275729147205169301466406318274550899211080912503751544252449902822697556815155214498534841156830616101997983037025143698967954432844389473226656488790005986795454464 [8119356554376807673341182413873701858134859787316351456090948594675251059831407888058933832219531614737036631768406484844105836520816740052923267763943324663930652830086463488] [371065020104940156996892863677879938014508019488722226146339380873480868627262639801534248033803513759499355723141443956623899620172224530673647588298864042696407313893294080] [15675753734721467433592499553428223883090151366643742607035938214000764379311769445537396810329201160713251176636918549309694854091864859922544901717966228990326774777774080] [2573237368779716952138995998271565052811981579823131998156067892328110465838279633690143874186267596207138770574445629272069490967111774793596763774068670370760674246672777216] [105617315182905732226405039919747839485577803462761090325409772130846308712809622226478315616385567031955886432565882446063015279867164828604682806157144275475557270064988160] [515511065664409341620643427703820834878996780707011445904892546024913824357792115917539084822376564991167302244707439461714152619081250019503892065672040215251287786622287872] [1618622858480772859010082796748448326915392920994381045341206388906454224588620851273620135065983291703691850693346692930237996305136001220608521417428801887377894647955193856] = true := by
  apply LowerChecks.via_rst
  decide +kernel
theorem h16 : run2 19 8 PDW.A91R19.S0 L0r c.o [(1, Pair54.Groups.Lgr1, 54868849048787660332984453543233058916537255392171921231)] = true := run2_cut h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_r
end Test19
end Pair54.Split
