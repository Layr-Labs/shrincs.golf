import ShrincsGolfCandidate.Match.CodeWQ26
/-! Pair tables, weighted middle code: round 1, load 26. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PWK
open P512K P512P P512V
open PWS (S2)
namespace R26
theorem hA : stA 26 (S2 26) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 26 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 26 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 26 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 26 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 26 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 26 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 26 Lcr.K1 (S2 26).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 26 c.F1 = true := by decide +kernel
theorem hF2 : stF 26 Lcr.K1 (S2 26).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 26 c.F2 = true := by decide +kernel
theorem hT : stT 26 (S2 26) Lcr c = true := by decide +kernel
theorem hO : stM 26 (S2 26) (S2 26).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 26 (S2 26) (S2 26).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 26 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 26 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 26 (S2 26) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 26).E = true := by decide +kernel
theorem hV : ckV 26 (S2 26) (La 26) = true := by decide +kernel
end R26
end PWK
