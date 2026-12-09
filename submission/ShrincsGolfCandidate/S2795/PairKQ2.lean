import ShrincsGolfCandidate.S2795.PairKSt
import ShrincsGolfCandidate.S2795.PairKVd
import ShrincsGolfCandidate.S2795.PairLinkAll
set_option debug.skipKernelTC true
/-! Rounds 0 and 1 of the pair table, kernel checks of loads 2 to 13. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512K
open P512P P512S P512V
namespace R2
rnd1 2
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 2 (S2 2) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 2 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 2 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 2 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 2 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 2 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 2 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 2 Lcr.K1 (S2 2).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 2 c.F1 = true := by decide +kernel
theorem hF2 : stF 2 Lcr.K1 (S2 2).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 2 c.F2 = true := by decide +kernel
theorem hd0 : stD 2 (S2 2) c 0 3 = true := by decide +kernel
theorem hT : stT 2 (S2 2) Lcr c = true := by decide +kernel
theorem hO : stM 2 (S2 2) (S2 2).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 2 (S2 2) (S2 2).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 2 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 2 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 2 (S2 2) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 2).E = true := by decide +kernel
theorem hV : ckV 2 (S2 2) (La 2) = true := by decide +kernel
end R2
namespace R2
theorem h16 : run2 2 8 (S2 2) (La 2) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 2)] = true := by decide +kernel
end R2
namespace R2
theorem h32 : run2 2 16 (S2 2) (La 2) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 2)] = true := by decide +kernel
end R2
namespace R2
theorem h64 : run2 2 16 (S2 2) (La 2) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 2)] = true := by decide +kernel
end R2
namespace R3
rnd1 3
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 3 (S2 3) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 3 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 3 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 3 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 3 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 3 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 3 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 3 Lcr.K1 (S2 3).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 3 c.F1 = true := by decide +kernel
theorem hF2 : stF 3 Lcr.K1 (S2 3).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 3 c.F2 = true := by decide +kernel
theorem hd0 : stD 3 (S2 3) c 0 4 = true := by decide +kernel
theorem hT : stT 3 (S2 3) Lcr c = true := by decide +kernel
theorem hO : stM 3 (S2 3) (S2 3).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 3 (S2 3) (S2 3).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 3 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 3 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 3 (S2 3) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 3).E = true := by decide +kernel
theorem hV : ckV 3 (S2 3) (La 3) = true := by decide +kernel
end R3
namespace R3
theorem h16 : run2 3 8 (S2 3) (La 3) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 3)] = true := by decide +kernel
end R3
namespace R3
theorem h32 : run2 3 16 (S2 3) (La 3) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 3)] = true := by decide +kernel
end R3
namespace R3
theorem h64 : run2 3 16 (S2 3) (La 3) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 3)] = true := by decide +kernel
end R3
namespace R4
rnd1 4
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 4 (S2 4) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 4 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 4 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 4 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 4 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 4 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 4 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 4 Lcr.K1 (S2 4).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 4 c.F1 = true := by decide +kernel
theorem hF2 : stF 4 Lcr.K1 (S2 4).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 4 c.F2 = true := by decide +kernel
theorem hd0 : stD 4 (S2 4) c 0 5 = true := by decide +kernel
theorem hT : stT 4 (S2 4) Lcr c = true := by decide +kernel
theorem hO : stM 4 (S2 4) (S2 4).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 4 (S2 4) (S2 4).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 4 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 4 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 4 (S2 4) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 4).E = true := by decide +kernel
theorem hV : ckV 4 (S2 4) (La 4) = true := by decide +kernel
end R4
namespace R4
theorem h16 : run2 4 8 (S2 4) (La 4) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 4)] = true := by decide +kernel
end R4
namespace R4
theorem h32 : run2 4 16 (S2 4) (La 4) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 4)] = true := by decide +kernel
end R4
namespace R4
theorem h64 : run2 4 16 (S2 4) (La 4) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 4)] = true := by decide +kernel
end R4
namespace R5
rnd1 5
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 5 (S2 5) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 5 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 5 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 5 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 5 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 5 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 5 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 5 Lcr.K1 (S2 5).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 5 c.F1 = true := by decide +kernel
theorem hF2 : stF 5 Lcr.K1 (S2 5).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 5 c.F2 = true := by decide +kernel
theorem hd0 : stD 5 (S2 5) c 0 6 = true := by decide +kernel
theorem hT : stT 5 (S2 5) Lcr c = true := by decide +kernel
theorem hO : stM 5 (S2 5) (S2 5).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 5 (S2 5) (S2 5).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 5 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 5 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 5 (S2 5) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 5).E = true := by decide +kernel
theorem hV : ckV 5 (S2 5) (La 5) = true := by decide +kernel
end R5
namespace R5
theorem h16 : run2 5 8 (S2 5) (La 5) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 5)] = true := by decide +kernel
end R5
namespace R5
theorem h32 : run2 5 16 (S2 5) (La 5) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 5)] = true := by decide +kernel
end R5
namespace R5
theorem h64 : run2 5 16 (S2 5) (La 5) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 5)] = true := by decide +kernel
end R5
namespace R6
rnd1 6
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 6 (S2 6) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 6 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 6 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 6 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 6 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 6 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 6 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 6 Lcr.K1 (S2 6).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 6 c.F1 = true := by decide +kernel
theorem hF2 : stF 6 Lcr.K1 (S2 6).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 6 c.F2 = true := by decide +kernel
theorem hd0 : stD 6 (S2 6) c 0 7 = true := by decide +kernel
theorem hT : stT 6 (S2 6) Lcr c = true := by decide +kernel
theorem hO : stM 6 (S2 6) (S2 6).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 6 (S2 6) (S2 6).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 6 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 6 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 6 (S2 6) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 6).E = true := by decide +kernel
theorem hV : ckV 6 (S2 6) (La 6) = true := by decide +kernel
end R6
namespace R6
theorem h16 : run2 6 8 (S2 6) (La 6) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 6)] = true := by decide +kernel
end R6
namespace R6
theorem h32 : run2 6 16 (S2 6) (La 6) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 6)] = true := by decide +kernel
end R6
namespace R6
theorem h64 : run2 6 16 (S2 6) (La 6) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 6)] = true := by decide +kernel
end R6
namespace R7
rnd1 7
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 7 (S2 7) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 7 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 7 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 7 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 7 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 7 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 7 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 7 Lcr.K1 (S2 7).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 7 c.F1 = true := by decide +kernel
theorem hF2 : stF 7 Lcr.K1 (S2 7).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 7 c.F2 = true := by decide +kernel
theorem hd0 : stD 7 (S2 7) c 0 8 = true := by decide +kernel
theorem hT : stT 7 (S2 7) Lcr c = true := by decide +kernel
theorem hO : stM 7 (S2 7) (S2 7).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 7 (S2 7) (S2 7).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 7 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 7 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 7 (S2 7) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 7).E = true := by decide +kernel
theorem hV : ckV 7 (S2 7) (La 7) = true := by decide +kernel
end R7
namespace R7
theorem h16 : run2 7 8 (S2 7) (La 7) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 7)] = true := by decide +kernel
end R7
namespace R7
theorem h32 : run2 7 16 (S2 7) (La 7) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 7)] = true := by decide +kernel
end R7
namespace R7
theorem h64 : run2 7 16 (S2 7) (La 7) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 7)] = true := by decide +kernel
end R7
namespace R8
rnd1 8
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 8 (S2 8) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 8 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 8 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 8 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 8 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 8 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 8 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 8 Lcr.K1 (S2 8).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 8 c.F1 = true := by decide +kernel
theorem hF2 : stF 8 Lcr.K1 (S2 8).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 8 c.F2 = true := by decide +kernel
theorem hd0 : stD 8 (S2 8) c 0 9 = true := by decide +kernel
theorem hT : stT 8 (S2 8) Lcr c = true := by decide +kernel
theorem hO : stM 8 (S2 8) (S2 8).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 8 (S2 8) (S2 8).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 8 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 8 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 8 (S2 8) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 8).E = true := by decide +kernel
theorem hV : ckV 8 (S2 8) (La 8) = true := by decide +kernel
end R8
namespace R8
theorem h16 : run2 8 8 (S2 8) (La 8) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 8)] = true := by decide +kernel
end R8
namespace R8
theorem h32 : run2 8 16 (S2 8) (La 8) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 8)] = true := by decide +kernel
end R8
namespace R8
theorem h64 : run2 8 16 (S2 8) (La 8) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 8)] = true := by decide +kernel
end R8
namespace R9
rnd1 9
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 9 (S2 9) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 9 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 9 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 9 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 9 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 9 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 9 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 9 Lcr.K1 (S2 9).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 9 c.F1 = true := by decide +kernel
theorem hF2 : stF 9 Lcr.K1 (S2 9).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 9 c.F2 = true := by decide +kernel
theorem hd0 : stD 9 (S2 9) c 0 10 = true := by decide +kernel
theorem hT : stT 9 (S2 9) Lcr c = true := by decide +kernel
theorem hO : stM 9 (S2 9) (S2 9).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 9 (S2 9) (S2 9).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 9 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 9 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 9 (S2 9) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 9).E = true := by decide +kernel
theorem hV : ckV 9 (S2 9) (La 9) = true := by decide +kernel
end R9
namespace R9
theorem h16 : run2 9 8 (S2 9) (La 9) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 9)] = true := by decide +kernel
end R9
namespace R9
theorem h32 : run2 9 16 (S2 9) (La 9) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 9)] = true := by decide +kernel
end R9
namespace R9
theorem h64 : run2 9 16 (S2 9) (La 9) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 9)] = true := by decide +kernel
end R9
namespace R10
rnd1 10
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 10 (S2 10) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 10 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 10 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 10 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 10 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 10 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 10 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 10 Lcr.K1 (S2 10).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 10 c.F1 = true := by decide +kernel
theorem hF2 : stF 10 Lcr.K1 (S2 10).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 10 c.F2 = true := by decide +kernel
theorem hd0 : stD 10 (S2 10) c 0 11 = true := by decide +kernel
theorem hT : stT 10 (S2 10) Lcr c = true := by decide +kernel
theorem hO : stM 10 (S2 10) (S2 10).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 10 (S2 10) (S2 10).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 10 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 10 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 10 (S2 10) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 10).E = true := by decide +kernel
theorem hV : ckV 10 (S2 10) (La 10) = true := by decide +kernel
end R10
namespace R10
theorem h16 : run2 10 8 (S2 10) (La 10) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 10)] = true := by decide +kernel
end R10
namespace R10
theorem h32 : run2 10 16 (S2 10) (La 10) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 10)] = true := by decide +kernel
end R10
namespace R10
theorem h64 : run2 10 16 (S2 10) (La 10) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 10)] = true := by decide +kernel
end R10
namespace R11
rnd1 11
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 11 (S2 11) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 11 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 11 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 11 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 11 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 11 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 11 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 11 Lcr.K1 (S2 11).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 11 c.F1 = true := by decide +kernel
theorem hF2 : stF 11 Lcr.K1 (S2 11).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 11 c.F2 = true := by decide +kernel
theorem hd0 : stD 11 (S2 11) c 0 12 = true := by decide +kernel
theorem hT : stT 11 (S2 11) Lcr c = true := by decide +kernel
theorem hO : stM 11 (S2 11) (S2 11).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 11 (S2 11) (S2 11).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 11 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 11 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 11 (S2 11) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 11).E = true := by decide +kernel
theorem hV : ckV 11 (S2 11) (La 11) = true := by decide +kernel
end R11
namespace R11
theorem h16 : run2 11 8 (S2 11) (La 11) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 11)] = true := by decide +kernel
end R11
namespace R11
theorem h32 : run2 11 16 (S2 11) (La 11) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 11)] = true := by decide +kernel
end R11
namespace R11
theorem h64 : run2 11 16 (S2 11) (La 11) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 11)] = true := by decide +kernel
end R11
namespace R12
rnd1 12
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 12 (S2 12) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 12 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 12 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 12 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 12 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 12 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 12 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 12 Lcr.K1 (S2 12).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 12 c.F1 = true := by decide +kernel
theorem hF2 : stF 12 Lcr.K1 (S2 12).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 12 c.F2 = true := by decide +kernel
theorem hd0 : stD 12 (S2 12) c 0 13 = true := by decide +kernel
theorem hT : stT 12 (S2 12) Lcr c = true := by decide +kernel
theorem hO : stM 12 (S2 12) (S2 12).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 12 (S2 12) (S2 12).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 12 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 12 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 12 (S2 12) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 12).E = true := by decide +kernel
theorem hV : ckV 12 (S2 12) (La 12) = true := by decide +kernel
end R12
namespace R12
theorem h16 : run2 12 8 (S2 12) (La 12) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 12)] = true := by decide +kernel
end R12
namespace R12
theorem h32 : run2 12 16 (S2 12) (La 12) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 12)] = true := by decide +kernel
end R12
namespace R12
theorem h64 : run2 12 16 (S2 12) (La 12) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 12)] = true := by decide +kernel
end R12
namespace R13
rnd1 13
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 13 (S2 13) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 13 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 13 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 13 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 13 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 13 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 13 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 13 Lcr.K1 (S2 13).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 13 c.F1 = true := by decide +kernel
theorem hF2 : stF 13 Lcr.K1 (S2 13).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 13 c.F2 = true := by decide +kernel
theorem hd0 : stD 13 (S2 13) c 0 14 = true := by decide +kernel
theorem hT : stT 13 (S2 13) Lcr c = true := by decide +kernel
theorem hO : stM 13 (S2 13) (S2 13).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 13 (S2 13) (S2 13).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 13 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 13 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 13 (S2 13) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 13).E = true := by decide +kernel
theorem hV : ckV 13 (S2 13) (La 13) = true := by decide +kernel
end R13
namespace R13
theorem h16 : run2 13 8 (S2 13) (La 13) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 13)] = true := by decide +kernel
end R13
namespace R13
theorem h32 : run2 13 16 (S2 13) (La 13) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 13)] = true := by decide +kernel
end R13
namespace R13
theorem h64 : run2 13 16 (S2 13) (La 13) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 13)] = true := by decide +kernel
end R13
end P512K
