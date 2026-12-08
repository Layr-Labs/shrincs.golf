import ShrincsGolfCandidate.S2795.PairKSt
import ShrincsGolfCandidate.S2795.PairKVd
import ShrincsGolfCandidate.S2795.PairLinkAll
set_option debug.skipKernelTC true
/-! Rounds 0 and 1 of the pair table, kernel checks of loads 19 to 20. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512K
open P512P P512S P512V
namespace R19
rnd1 19
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 19 (S2 19) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 19 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 19 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 19 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 19 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 19 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 19 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 19 Lcr.K1 (S2 19).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 19 c.F1 = true := by decide +kernel
theorem hF2 : stF 19 Lcr.K1 (S2 19).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 19 c.F2 = true := by decide +kernel
theorem hd0 : stD 19 (S2 19) c 0 20 = true := by decide +kernel
theorem hT : stT 19 (S2 19) Lcr c = true := by decide +kernel
theorem hO : stM 19 (S2 19) (S2 19).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 19 (S2 19) (S2 19).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 19 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 19 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 19 (S2 19) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 19).E = true := by decide +kernel
theorem hV : ckV 19 (S2 19) (La 19) = true := by decide +kernel
end R19
namespace R19
theorem h16 : run2 19 8 (S2 19) (La 19) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 19)] = true := by decide +kernel
end R19
namespace R19
theorem h32 : run2 19 16 (S2 19) (La 19) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 19)] = true := by decide +kernel
end R19
namespace R19
theorem h64 : run2 19 16 (S2 19) (La 19) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 19)] = true := by decide +kernel
end R19
namespace R20
rnd1 20
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 20 (S2 20) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 20 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 20 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 20 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 20 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 20 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 20 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 20 Lcr.K1 (S2 20).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 20 c.F1 = true := by decide +kernel
theorem hF2 : stF 20 Lcr.K1 (S2 20).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 20 c.F2 = true := by decide +kernel
theorem hd0 : stD 20 (S2 20) c 0 11 = true := by decide +kernel
theorem hd11 : stD 20 (S2 20) c 11 5 = true := by decide +kernel
theorem hd16 : stD 20 (S2 20) c 16 5 = true := by decide +kernel
theorem hd21 : stD 20 (S2 20) c 21 0 = true := by decide +kernel
theorem hT : stT 20 (S2 20) Lcr c = true := by decide +kernel
theorem hO : stM 20 (S2 20) (S2 20).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 20 (S2 20) (S2 20).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 20 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 20 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 20 (S2 20) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 20).E = true := by decide +kernel
theorem hV : ckV 20 (S2 20) (La 20) = true := by decide +kernel
end R20
namespace R20
theorem h16 : run2 20 8 (S2 20) (La 20) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 20)] = true := by decide +kernel
end R20
namespace R20
theorem h32 : run2 20 16 (S2 20) (La 20) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 20)] = true := by decide +kernel
end R20
namespace R20
theorem h64 : run2 20 16 (S2 20) (La 20) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 20)] = true := by decide +kernel
end R20
end P512K
