-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.R9Shared7
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Split.Test28
open P512K
theorem hA : stA 28 PDW.A91R28.S0 c = true := Pair54.Wide.Test28.hA
theorem hbW : stB 272 1 14 16 28 c.W c.bW = true := Pair54.Wide.Test28.hbW
theorem hbG : stB 272 1 14 16 28 c.G c.bG = true := Pair54.Wide.Test28.hbG
theorem hbX : stB 272 1 14 16 28 c.VX c.bX = true := Pair54.Wide.Test28.hbX
theorem hbO : stB 272 1 14 16 28 c.VO c.bO = true := Pair54.Wide.Test28.hbO
theorem hbH : stB 272 1 14 16 28 c.Y c.bH = true := Pair54.Wide.Test28.hbH
theorem hbD : stB 544 1024 14746 16384 28 c.Y c.bD = true := Pair54.Wide.Test28.hbD
theorem hF1 : stF 28 Lcr.K1 PDW.A91R28.S0.f1 c.F1 = true := Pair54.Wide.Test28.hF1
theorem hS1 : stS 28 c.F1 = true := Pair54.Wide.Test28.hS1
theorem hF2 : stF 28 Lcr.K1 PDW.A91R28.S0.f2 c.F2 = true := Pair54.Wide.Test28.hF2
theorem hS2 : stS 28 c.F2 = true := Pair54.Wide.Test28.hS2
theorem hT : stT 28 PDW.A91R28.S0 Lcr c = true := by decide +kernel
theorem hO : stM 28 PDW.A91R28.S0 PDW.A91R28.S0.eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 28 PDW.A91R28.S0 PDW.A91R28.S0.eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 28 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 28 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 28 PDW.A91R28.S0 Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) PDW.A91R28.S0.E = true := Pair54.Wide.Test28.hE
theorem hd0 : stD 28 PDW.A91R28.S0 c 0 11 = true := Pair54.Wide.Test28.hd0
theorem hd11 : stD 28 PDW.A91R28.S0 c 11 5 = true := Pair54.Wide.Test28.hd11
theorem hd16 : stD 28 PDW.A91R28.S0 c 16 5 = true := Pair54.Wide.Test28.hd16
theorem hd21 : stD 28 PDW.A91R28.S0 c 21 8 = true := Pair54.Wide.Test28.hd21
end Pair54.Split.Test28
