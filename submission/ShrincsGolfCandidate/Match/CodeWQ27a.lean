import ShrincsGolfCandidate.Match.CodeWQ27
/-! Pair tables, weighted middle code: round 1, load 27. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PWK
open P512K P512P P512V
open PWS (S2)
namespace R27
theorem hA : stA 27 (S2 27) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 27 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 27 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 27 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 27 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 27 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 27 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 27 Lcr.K1 (S2 27).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 27 c.F1 = true := by decide +kernel
theorem hF2 : stF 27 Lcr.K1 (S2 27).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 27 c.F2 = true := by decide +kernel
theorem hT : stT 27 (S2 27) Lcr c = true := by decide +kernel
theorem hO : stM 27 (S2 27) (S2 27).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 27 (S2 27) (S2 27).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 27 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 27 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 27 (S2 27) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 27).E = true := by decide +kernel
theorem hV : ckV 27 (S2 27) (La 27) = true := by decide +kernel
end R27
end PWK
