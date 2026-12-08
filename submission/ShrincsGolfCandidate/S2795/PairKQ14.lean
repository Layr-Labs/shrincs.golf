import ShrincsGolfCandidate.S2795.PairKSt
import ShrincsGolfCandidate.S2795.PairKVd
import ShrincsGolfCandidate.S2795.PairLinkAll
set_option debug.skipKernelTC true
/-! Rounds 0 and 1 of the pair table, kernel checks of loads 14 to 16. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512K
open P512P P512S P512V
namespace R14
rnd1 14
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 14 (S2 14) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 14 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 14 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 14 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 14 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 14 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 14 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 14 Lcr.K1 (S2 14).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 14 c.F1 = true := by decide +kernel
theorem hF2 : stF 14 Lcr.K1 (S2 14).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 14 c.F2 = true := by decide +kernel
theorem hd0 : stD 14 (S2 14) c 0 15 = true := by decide +kernel
theorem hT : stT 14 (S2 14) Lcr c = true := by decide +kernel
theorem hO : stM 14 (S2 14) (S2 14).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 14 (S2 14) (S2 14).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 14 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 14 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 14 (S2 14) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 14).E = true := by decide +kernel
theorem hV : ckV 14 (S2 14) (La 14) = true := by decide +kernel
end R14
namespace R14
theorem h16 : run2 14 8 (S2 14) (La 14) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 14)] = true := by decide +kernel
end R14
namespace R14
theorem h32 : run2 14 16 (S2 14) (La 14) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 14)] = true := by decide +kernel
end R14
namespace R14
theorem h64 : run2 14 16 (S2 14) (La 14) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 14)] = true := by decide +kernel
end R14
namespace R15
rnd1 15
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 15 (S2 15) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 15 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 15 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 15 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 15 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 15 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 15 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 15 Lcr.K1 (S2 15).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 15 c.F1 = true := by decide +kernel
theorem hF2 : stF 15 Lcr.K1 (S2 15).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 15 c.F2 = true := by decide +kernel
theorem hd0 : stD 15 (S2 15) c 0 16 = true := by decide +kernel
theorem hT : stT 15 (S2 15) Lcr c = true := by decide +kernel
theorem hO : stM 15 (S2 15) (S2 15).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 15 (S2 15) (S2 15).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 15 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 15 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 15 (S2 15) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 15).E = true := by decide +kernel
theorem hV : ckV 15 (S2 15) (La 15) = true := by decide +kernel
end R15
namespace R15
theorem h16 : run2 15 8 (S2 15) (La 15) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 15)] = true := by decide +kernel
end R15
namespace R15
theorem h32 : run2 15 16 (S2 15) (La 15) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 15)] = true := by decide +kernel
end R15
namespace R15
theorem h64 : run2 15 16 (S2 15) (La 15) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 15)] = true := by decide +kernel
end R15
namespace R16
rnd1 16
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 16 (S2 16) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 16 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 16 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 16 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 16 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 16 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 16 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 16 Lcr.K1 (S2 16).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 16 c.F1 = true := by decide +kernel
theorem hF2 : stF 16 Lcr.K1 (S2 16).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 16 c.F2 = true := by decide +kernel
theorem hd0 : stD 16 (S2 16) c 0 17 = true := by decide +kernel
theorem hT : stT 16 (S2 16) Lcr c = true := by decide +kernel
theorem hO : stM 16 (S2 16) (S2 16).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 16 (S2 16) (S2 16).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 16 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 16 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 16 (S2 16) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 16).E = true := by decide +kernel
theorem hV : ckV 16 (S2 16) (La 16) = true := by decide +kernel
end R16
namespace R16
theorem h16 : run2 16 8 (S2 16) (La 16) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 16)] = true := by decide +kernel
end R16
namespace R16
theorem h32 : run2 16 16 (S2 16) (La 16) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 16)] = true := by decide +kernel
end R16
namespace R16
theorem h64 : run2 16 16 (S2 16) (La 16) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 16)] = true := by decide +kernel
end R16
end P512K
