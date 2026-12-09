import ShrincsGolfCandidate.S2795.PairKSt
import ShrincsGolfCandidate.S2795.PairKVd
import ShrincsGolfCandidate.S2795.PairLinkAll
set_option debug.skipKernelTC true
/-! Round 1 of the pair table and round 0 for 16 first owners, kernel checks of load 26. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512K
open P512P P512S P512V
namespace R26
rnd1 26
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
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
theorem hd0 : stD 26 (S2 26) c 0 11 = true := by decide +kernel
theorem hd11 : stD 26 (S2 26) c 11 5 = true := by decide +kernel
theorem hd16 : stD 26 (S2 26) c 16 5 = true := by decide +kernel
theorem hd21 : stD 26 (S2 26) c 21 6 = true := by decide +kernel
theorem hT : stT 26 (S2 26) Lcr c = true := by decide +kernel
theorem hO : stM 26 (S2 26) (S2 26).eO 1382 c.DT c.bO Lcr.KO c.o.MO = true := by decide +kernel
theorem hM : stM 26 (S2 26) (S2 26).eV 1434 c.DT c.bX Lcr.KV c.o.MT = true := by decide +kernel
theorem hH : stP 26 Lcr.KH c.bH c.o.PH = true := by decide +kernel
theorem hD : stP 26 Lcr.KD c.bD c.o.PD = true := by decide +kernel
theorem hU : stU 26 (S2 26) Lcr.J c.bX c.DS c.D8 c.o.U = true := by decide +kernel
theorem hE : bd2 (2 ^ 112) (S2 26).E = true := by decide +kernel
theorem hV : ckV 26 (S2 26) (La 26) = true := by decide +kernel
end R26
namespace R26
theorem h16 : run2 26 8 (S2 26) (La 26) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 0 26)] = true := by decide +kernel
end R26
end P512K
