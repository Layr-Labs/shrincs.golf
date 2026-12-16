-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Means8
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Wide.Test28
open P512K
theorem hA : stA 28 PDW.A91R28.S0 c = true := by decide +kernel
theorem hbWp0 : Mean8.piece 0 272 1 14 16 28 c.W c.bW = true := by decide +kernel
theorem hbWp1 : Mean8.piece 1 272 1 14 16 28 c.W c.bW = true := by decide +kernel
theorem hbWp2 : Mean8.piece 2 272 1 14 16 28 c.W c.bW = true := by decide +kernel
theorem hbWp3 : Mean8.piece 3 272 1 14 16 28 c.W c.bW = true := by decide +kernel
theorem hbWp4 : Mean8.piece 4 272 1 14 16 28 c.W c.bW = true := by decide +kernel
theorem hbW : stB 272 1 14 16 28 c.W c.bW = true := Mean8.rejoin 272 1 14 16 28 c.W c.bW hbWp0 hbWp1 hbWp2 hbWp3 hbWp4 (by decide +kernel)
theorem hbGp0 : Mean8.piece 0 272 1 14 16 28 c.G c.bG = true := by decide +kernel
theorem hbGp1 : Mean8.piece 1 272 1 14 16 28 c.G c.bG = true := by decide +kernel
theorem hbGp2 : Mean8.piece 2 272 1 14 16 28 c.G c.bG = true := by decide +kernel
theorem hbGp3 : Mean8.piece 3 272 1 14 16 28 c.G c.bG = true := by decide +kernel
theorem hbGp4 : Mean8.piece 4 272 1 14 16 28 c.G c.bG = true := by decide +kernel
theorem hbG : stB 272 1 14 16 28 c.G c.bG = true := Mean8.rejoin 272 1 14 16 28 c.G c.bG hbGp0 hbGp1 hbGp2 hbGp3 hbGp4 (by decide +kernel)
theorem hbXp0 : Mean8.piece 0 272 1 14 16 28 c.VX c.bX = true := by decide +kernel
theorem hbXp1 : Mean8.piece 1 272 1 14 16 28 c.VX c.bX = true := by decide +kernel
theorem hbXp2 : Mean8.piece 2 272 1 14 16 28 c.VX c.bX = true := by decide +kernel
theorem hbXp3 : Mean8.piece 3 272 1 14 16 28 c.VX c.bX = true := by decide +kernel
theorem hbXp4 : Mean8.piece 4 272 1 14 16 28 c.VX c.bX = true := by decide +kernel
theorem hbX : stB 272 1 14 16 28 c.VX c.bX = true := Mean8.rejoin 272 1 14 16 28 c.VX c.bX hbXp0 hbXp1 hbXp2 hbXp3 hbXp4 (by decide +kernel)
theorem hbOp0 : Mean8.piece 0 272 1 14 16 28 c.VO c.bO = true := by decide +kernel
theorem hbOp1 : Mean8.piece 1 272 1 14 16 28 c.VO c.bO = true := by decide +kernel
theorem hbOp2 : Mean8.piece 2 272 1 14 16 28 c.VO c.bO = true := by decide +kernel
theorem hbOp3 : Mean8.piece 3 272 1 14 16 28 c.VO c.bO = true := by decide +kernel
theorem hbOp4 : Mean8.piece 4 272 1 14 16 28 c.VO c.bO = true := by decide +kernel
theorem hbO : stB 272 1 14 16 28 c.VO c.bO = true := Mean8.rejoin 272 1 14 16 28 c.VO c.bO hbOp0 hbOp1 hbOp2 hbOp3 hbOp4 (by decide +kernel)
theorem hbHp0 : Mean8.piece 0 272 1 14 16 28 c.Y c.bH = true := by decide +kernel
theorem hbHp1 : Mean8.piece 1 272 1 14 16 28 c.Y c.bH = true := by decide +kernel
theorem hbHp2 : Mean8.piece 2 272 1 14 16 28 c.Y c.bH = true := by decide +kernel
theorem hbHp3 : Mean8.piece 3 272 1 14 16 28 c.Y c.bH = true := by decide +kernel
theorem hbHp4 : Mean8.piece 4 272 1 14 16 28 c.Y c.bH = true := by decide +kernel
theorem hbH : stB 272 1 14 16 28 c.Y c.bH = true := Mean8.rejoin 272 1 14 16 28 c.Y c.bH hbHp0 hbHp1 hbHp2 hbHp3 hbHp4 (by decide +kernel)
theorem hbDp0 : Mean8.piece 0 544 1024 14746 16384 28 c.Y c.bD = true := by decide +kernel
theorem hbDp1 : Mean8.piece 1 544 1024 14746 16384 28 c.Y c.bD = true := by decide +kernel
theorem hbDp2 : Mean8.piece 2 544 1024 14746 16384 28 c.Y c.bD = true := by decide +kernel
theorem hbDp3 : Mean8.piece 3 544 1024 14746 16384 28 c.Y c.bD = true := by decide +kernel
theorem hbDp4 : Mean8.piece 4 544 1024 14746 16384 28 c.Y c.bD = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 28 c.Y c.bD = true := Mean8.rejoin 544 1024 14746 16384 28 c.Y c.bD hbDp0 hbDp1 hbDp2 hbDp3 hbDp4 (by decide +kernel)
theorem hF1 : stF 28 Lcr.K1 PDW.A91R28.S0.f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 28 c.F1 = true := by decide +kernel
theorem hF2 : stF 28 Lcr.K1 PDW.A91R28.S0.f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 28 c.F2 = true := by decide +kernel
theorem hT : stT 28 PDW.A91R28.S0 Lcr c = true := by decide +kernel
theorem hO : stM 28 PDW.A91R28.S0 PDW.A91R28.S0.eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 28 PDW.A91R28.S0 PDW.A91R28.S0.eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 28 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 28 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hUa0 : Owner7.check [0,1] 28 PDW.A91R28.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hUa1 : Owner7.check [2,3,4] 28 PDW.A91R28.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hUa2 : Owner7.check [5,6,7,8] 28 PDW.A91R28.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hU : stU 28 PDW.A91R28.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := Owner7.rejoin 28 PDW.A91R28.S0 Lcr.J c.bX c.DS c.D8 c.o.U (by decide +kernel) hUa0 hUa1 hUa2
theorem hE : bd2 (2 ^ 112) PDW.A91R28.S0.E = true := by decide +kernel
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
theorem block0 : (ckS 28 PDW.A91R28.S0.E &. ckS 28 PDW.A91R28.S0.n1.E &. ckS 28 PDW.A91R28.S0.n2.E &. ckS 28 PDW.A91R28.S0.f1.E &. ckS 28 PDW.A91R28.S0.f2.E &. true) = true := by decide +kernel
theorem block1 : ckL 28 3431 (P512G.get [] L0r.K 0) PDW.A91R28.S0.E = true := by decide +kernel
theorem block2 : ckL 28 4096 (P512G.get [] L0r.K 1) PDW.A91R28.S0.n1.E = true := by decide +kernel
theorem block3 : ckL 28 4096 (P512G.get [] L0r.K 2) PDW.A91R28.S0.n2.E = true := by decide +kernel
theorem block4 : ckL 28 4096 (P512G.get [] L0r.K 3) PDW.A91R28.S0.n1.E = true := by decide +kernel
theorem block5 : ckL 28 4096 (P512G.get [] L0r.K 4) PDW.A91R28.S0.n2.E = true := by decide +kernel
theorem hV : ckV 28 PDW.A91R28.S0 L0r = true := assemble 28 PDW.A91R28.S0 L0r block0 block1 block2 block3 block4 block5
end Pair54.Wide.Test28
