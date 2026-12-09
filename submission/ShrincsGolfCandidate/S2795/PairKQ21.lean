import ShrincsGolfCandidate.S2795.PairKSt
import ShrincsGolfCandidate.S2795.PairKVd
import ShrincsGolfCandidate.S2795.PairLinkAll
set_option debug.skipKernelTC true
/-! Rounds 0 and 1 of the pair table, kernel checks of loads 21 to 21. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512K
open P512P P512S P512V
namespace R21
rnd1 21
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
theorem hA : stA 21 (S2 21) c = true := by decide +kernel
theorem hbW : stB 272 1 14 16 21 c.W c.bW = true := by decide +kernel
theorem hbG : stB 272 1 14 16 21 c.G c.bG = true := by decide +kernel
theorem hbX : stB 272 1 14 16 21 c.VX c.bX = true := by decide +kernel
theorem hbO : stB 272 1 14 16 21 c.VO c.bO = true := by decide +kernel
theorem hbH : stB 272 1 14 16 21 c.Y c.bH = true := by decide +kernel
theorem hbD : stB 544 1024 14746 16384 21 c.Y c.bD = true := by decide +kernel
theorem hF1 : stF 21 Lcr.K1 (S2 21).f1 c.F1 = true := by decide +kernel
theorem hS1 : stS 21 c.F1 = true := by decide +kernel
theorem hF2 : stF 21 Lcr.K1 (S2 21).f2 c.F2 = true := by decide +kernel
theorem hS2 : stS 21 c.F2 = true := by decide +kernel
theorem hd0 : stD 21 (S2 21) c 0 11 = true := by decide +kernel
theorem hd11 : stD 21 (S2 21) c 11 5 = true := by decide +kernel
theorem hd16 : stD 21 (S2 21) c 16 5 = true := by decide +kernel
theorem hd21 : stD 21 (S2 21) c 21 1 = true := by decide +kernel
theorem hT : stT 21 (S2 21) Lcr c = true := by decide +kernel
theorem hO : stM 21 (S2 21) (S2 21).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 21 (S2 21) (S2 21).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 21 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 21 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 21 (S2 21) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 21).E = true := by decide +kernel
theorem hV : ckV 21 (S2 21) (La 21) = true := by decide +kernel
end R21
namespace R21
theorem h16 : run2 21 8 (S2 21) (La 21) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 21)] = true := by decide +kernel
end R21
namespace R21
theorem h32 : run2 21 16 (S2 21) (La 21) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 21)] = true := by decide +kernel
end R21
namespace R21
theorem h64 : run2 21 16 (S2 21) (La 21) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 21)] = true := by decide +kernel
end R21
end P512K
