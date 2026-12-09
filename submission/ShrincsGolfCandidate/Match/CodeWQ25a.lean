import ShrincsGolfCandidate.Match.CodeWQ25
/-! Pair tables, weighted middle code: round 1, load 25. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PWK
open P512K P512P P512V
open PWS (S2)
namespace R25
theorem hA : stA 25 (S2 25) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 25 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 25 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 25 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 25 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 25 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 25 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 25 Lcr.K1 (S2 25).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 25 c.F1 = true := by decide +kernel
theorem hF2 : stF 25 Lcr.K1 (S2 25).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 25 c.F2 = true := by decide +kernel
theorem hT : stT 25 (S2 25) Lcr c = true := by decide +kernel
theorem hO : stM 25 (S2 25) (S2 25).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 25 (S2 25) (S2 25).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 25 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 25 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 25 (S2 25) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 25).E = true := by decide +kernel
theorem hV : ckV 25 (S2 25) (La 25) = true := by decide +kernel
end R25
end PWK
