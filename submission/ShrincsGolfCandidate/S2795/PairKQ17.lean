import ShrincsGolfCandidate.S2795.PairKSt
import ShrincsGolfCandidate.S2795.PairKVd
import ShrincsGolfCandidate.S2795.PairLinkAll
set_option debug.skipKernelTC true
/-! Rounds 0 and 1 of the pair table, kernel checks of loads 17 to 18. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512K
open P512P P512S P512V
namespace R17
rnd1 17
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 17 (S2 17) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 17 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 17 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 17 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 17 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 17 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 17 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 17 Lcr.K1 (S2 17).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 17 c.F1 = true := by decide +kernel
theorem hF2 : stF 17 Lcr.K1 (S2 17).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 17 c.F2 = true := by decide +kernel
theorem hd0 : stD 17 (S2 17) c 0 18 = true := by decide +kernel
theorem hT : stT 17 (S2 17) Lcr c = true := by decide +kernel
theorem hO : stM 17 (S2 17) (S2 17).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 17 (S2 17) (S2 17).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 17 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 17 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 17 (S2 17) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 17).E = true := by decide +kernel
theorem hV : ckV 17 (S2 17) (La 17) = true := by decide +kernel
end R17
namespace R17
theorem h16 : run2 17 8 (S2 17) (La 17) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 17)] = true := by decide +kernel
end R17
namespace R17
theorem h32 : run2 17 16 (S2 17) (La 17) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 17)] = true := by decide +kernel
end R17
namespace R17
theorem h64 : run2 17 16 (S2 17) (La 17) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 17)] = true := by decide +kernel
end R17
namespace R18
rnd1 18
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 18 (S2 18) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 18 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 18 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 18 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 18 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 18 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 18 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 18 Lcr.K1 (S2 18).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 18 c.F1 = true := by decide +kernel
theorem hF2 : stF 18 Lcr.K1 (S2 18).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 18 c.F2 = true := by decide +kernel
theorem hd0 : stD 18 (S2 18) c 0 19 = true := by decide +kernel
theorem hT : stT 18 (S2 18) Lcr c = true := by decide +kernel
theorem hO : stM 18 (S2 18) (S2 18).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 18 (S2 18) (S2 18).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 18 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 18 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 18 (S2 18) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 18).E = true := by decide +kernel
theorem hV : ckV 18 (S2 18) (La 18) = true := by decide +kernel
end R18
namespace R18
theorem h16 : run2 18 8 (S2 18) (La 18) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 18)] = true := by decide +kernel
end R18
namespace R18
theorem h32 : run2 18 16 (S2 18) (La 18) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 18)] = true := by decide +kernel
end R18
namespace R18
theorem h64 : run2 18 16 (S2 18) (La 18) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 18)] = true := by decide +kernel
end R18
end P512K
