-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Owners11
import ShrincsGolfCandidate.S54W.Joint11
import ShrincsGolfCandidate.S54W.Branch11
import ShrincsGolfCandidate.S54W.Leaves12
import ShrincsGolfCandidate.S2795.PairKTb
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Wide
open P512G P512K
-- Pack the tables already used by the local proofs. Series12 checks
-- these packed values against the same source rows.
open Pair54.Head0 Pair54.Local11 in
run_cmd do
  addLit `aK2_2 (aG tK2 2)
  addLit `aKU_2 (aG tKU 2)
  addLit `aJ0 (aJ tJ0 tJ0b)
  addLit `aFP0_4_2 (aG tFP0_4 2)
  addLit `aFP0_8_2 (aG tFP0_8 2)
  addLit `aFQ0_0_2 (aG tFQ0_0 2)
  addLit `aFP1_4_2 (aG tFP1_4 2)
  addLit `aFP1_8_2 (aG tFP1_8 2)
  addLit `aFQ1_0_2 (aG tFQ1_0 2)
  addLit `aFP2_4_2 (aG tFP2_4 2)
  addLit `aFP2_8_2 (aG tFP2_8 2)
  addLit `aFQ2_0_2 (aG tFQ2_0 2)
  addLit `aFP3_1_2 (aG tFP3_1 2)
  addLit `aFP3_2_2 (aG tFP3_2 2)
  addLit `aFP3_5_2 (aG tFP3_5 2)
  addLit `aFP3_6_2 (aG tFP3_6 2)
  addLit `aFP3_9_2 (aG tFP3_9 2)
  addLit `aFP3_10_2 (aG tFP3_10 2)
  addLit `aFQ3_1_2 (aG tFQ3_1 2)
  addLit `aFQ3_2_2 (aG tFQ3_2 2)
  addLit `aFP4_1_2 (aG tFP4_1 2)
  addLit `aFP4_2_2 (aG tFP4_2 2)
  addLit `aFP4_5_2 (aG tFP4_5 2)
  addLit `aFP4_6_2 (aG tFP4_6 2)
  addLit `aFP4_9_2 (aG tFP4_9 2)
  addLit `aFP4_10_2 (aG tFP4_10 2)
  addLit `aFQ4_1_2 (aG tFQ4_1 2)
  addLit `aFQ4_2_2 (aG tFQ4_2 2)
  addLit `aPP_4_2 (aG tPP_4 2)
  addLit `aPP_8_2 (aG tPP_8 2)
  addLit `aPP_1_2 (aG tPP_1 2)
  addLit `aPP_2_2 (aG tPP_2 2)
  addLit `aPP_5_2 (aG tPP_5 2)
  addLit `aPP_6_2 (aG tPP_6 2)
  addLit `aPP_9_2 (aG tPP_9 2)
  addLit `aPP_10_2 (aG tPP_10 2)
  addLit `aPQ_0_2 (aG tPQ_0 2)
  addLit `aPQ_1_2 (aG tPQ_1 2)
  addLit `aPQ_2_2 (aG tPQ_2 2)
  addLit `sF0 (tG [(1, tFS0_4), (2, tFS0_8)])
  addLit `sF1 (tG [(1, tFS1_4), (2, tFS1_8)])
  addLit `sF2 (tG [(1, tFS2_4), (2, tFS2_8)])
  addLit `sF3 (tG [(1, tFS3_1), (2, tFS3_2), (1, tFS3_5), (2, tFS3_6), (2, tFS3_9), (4, tFS3_10)])
  addLit `sF4 (tG [(1, tFS4_1), (2, tFS4_2), (1, tFS4_5), (2, tFS4_6), (2, tFS4_9), (4, tFS4_10)])
  addLit `sPH (pG [(1, tPS_4), (2, tPS_8)])
  addLit `sPD (pG [(1, tPS_1), (2, tPS_2), (1, tPS_5), (2, tPS_6), (2, tPS_9), (4, tPS_10)])
def aFQ3_5_2 := aFQ3_1_2
def aFQ3_6_2 := aFQ3_2_2
def aFQ3_9_2 := aFQ3_1_2
def aFQ3_10_2 := aFQ3_2_2
def aFQ4_5_2 := aFQ4_1_2
def aFQ4_6_2 := aFQ4_2_2
def aFQ4_9_2 := aFQ4_1_2
def aFQ4_10_2 := aFQ4_2_2
def aPQ_5_2 := aPQ_1_2
def aPQ_6_2 := aPQ_2_2
def aPQ_9_2 := aPQ_1_2
def aPQ_10_2 := aPQ_2_2
def Lgr2 : Lg0 := ⟨aK2_2, aKU_2, [[(1, aFP0_4_2), (2, aFP0_8_2)], [(1, aFP1_4_2), (2, aFP1_8_2)], [(1, aFP2_4_2), (2, aFP2_8_2)], [(1, aFP3_1_2), (2, aFP3_2_2), (1, aFP3_5_2), (2, aFP3_6_2), (2, aFP3_9_2), (4, aFP3_10_2)], [(1, aFP4_1_2), (2, aFP4_2_2), (1, aFP4_5_2), (2, aFP4_6_2), (2, aFP4_9_2), (4, aFP4_10_2)]], [[(4, aFQ0_0_2)], [(4, aFQ1_0_2)], [(4, aFQ2_0_2)], [(1, aFQ3_1_2), (2, aFQ3_2_2), (1, aFQ3_5_2), (2, aFQ3_6_2), (2, aFQ3_9_2), (4, aFQ3_10_2)], [(1, aFQ4_1_2), (2, aFQ4_2_2), (1, aFQ4_5_2), (2, aFQ4_6_2), (2, aFQ4_9_2), (4, aFQ4_10_2)]], [(1, aPP_4_2), (2, aPP_8_2)], [(1, aPP_1_2), (2, aPP_2_2), (1, aPP_5_2), (2, aPP_6_2), (2, aPP_9_2), (4, aPP_10_2)], [(4, aPQ_0_2)], [(1, aPQ_1_2), (2, aPQ_2_2), (1, aPQ_5_2), (2, aPQ_6_2), (2, aPQ_9_2), (4, aPQ_10_2)]⟩
end Pair54.Wide
