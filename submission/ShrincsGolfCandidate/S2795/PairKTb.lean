import ShrincsGolfCandidate.S2795.PairKRun
import ShrincsGolfCandidate.S2795.PairKLa
import ShrincsGolfCandidate.S2795.PairKLb
import ShrincsGolfCandidate.S2795.PairKLs
import ShrincsGolfCandidate.S2795.PairKLt
import ShrincsGolfCandidate.S2795.PairKLk
set_option debug.skipKernelTC true
/-! # Local tables as the programs of rounds 0 and 1 read them (`PairKTb.lean`) -/
namespace P512K
noncomputable def Lcr : Lc := ⟨KOr, KVr, [(4, KHr4), (2, KHr2), (1, KHr1), (4, KHr12), (2, KHr10), (1, KHr9)], [(4, KDr4), (2, KDr2), (1, KDr1), (4, KDr12), (2, KDr10), (1, KDr9)], Jr, T14r, T8r, S14r, S8r, K1r⟩
def L0r : Ls0 := ⟨aJ0, [Kh0, Kh1, Kh2, Kh3, Kh4], [sF0, sF1, sF2, sF3, sF4], sPH, sPD⟩
def Lgr1 : Lg0 := ⟨aK2_1, aKU_1, [[(1, aFP0_4_1), (2, aFP0_8_1)], [(1, aFP1_4_1), (2, aFP1_8_1)], [(1, aFP2_4_1), (2, aFP2_8_1)], [(1, aFP3_1_1), (2, aFP3_2_1), (1, aFP3_5_1), (2, aFP3_6_1), (2, aFP3_9_1), (4, aFP3_10_1)], [(1, aFP4_1_1), (2, aFP4_2_1), (1, aFP4_5_1), (2, aFP4_6_1), (2, aFP4_9_1), (4, aFP4_10_1)]], [[(4, aFQ0_0_1)], [(4, aFQ1_0_1)], [(4, aFQ2_0_1)], [(1, aFQ3_1_1), (2, aFQ3_2_1), (1, aFQ3_5_1), (2, aFQ3_6_1), (2, aFQ3_9_1), (4, aFQ3_10_1)], [(1, aFQ4_1_1), (2, aFQ4_2_1), (1, aFQ4_5_1), (2, aFQ4_6_1), (2, aFQ4_9_1), (4, aFQ4_10_1)]], [(1, aPP_4_1), (2, aPP_8_1)], [(1, aPP_1_1), (2, aPP_2_1), (1, aPP_5_1), (2, aPP_6_1), (2, aPP_9_1), (4, aPP_10_1)], [(4, aPQ_0_1)], [(1, aPQ_1_1), (2, aPQ_2_1), (1, aPQ_5_1), (2, aPQ_6_1), (2, aPQ_9_1), (4, aPQ_10_1)]⟩
def Lgr2 : Lg0 := ⟨aK2_2, aKU_2, [[(1, aFP0_4_2), (2, aFP0_8_2)], [(1, aFP1_4_2), (2, aFP1_8_2)], [(1, aFP2_4_2), (2, aFP2_8_2)], [(1, aFP3_1_2), (2, aFP3_2_2), (1, aFP3_5_2), (2, aFP3_6_2), (2, aFP3_9_2), (4, aFP3_10_2)], [(1, aFP4_1_2), (2, aFP4_2_2), (1, aFP4_5_2), (2, aFP4_6_2), (2, aFP4_9_2), (4, aFP4_10_2)]], [[(4, aFQ0_0_2)], [(4, aFQ1_0_2)], [(4, aFQ2_0_2)], [(1, aFQ3_1_2), (2, aFQ3_2_2), (1, aFQ3_5_2), (2, aFQ3_6_2), (2, aFQ3_9_2), (4, aFQ3_10_2)], [(1, aFQ4_1_2), (2, aFQ4_2_2), (1, aFQ4_5_2), (2, aFQ4_6_2), (2, aFQ4_9_2), (4, aFQ4_10_2)]], [(1, aPP_4_2), (2, aPP_8_2)], [(1, aPP_1_2), (2, aPP_2_2), (1, aPP_5_2), (2, aPP_6_2), (2, aPP_9_2), (4, aPP_10_2)], [(4, aPQ_0_2)], [(1, aPQ_1_2), (2, aPQ_2_2), (1, aPQ_5_2), (2, aPQ_6_2), (2, aPQ_9_2), (4, aPQ_10_2)]⟩
end P512K
