-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Owners11
import ShrincsGolfCandidate.S2795.PairKTb
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Groups
open P512G P512K
-- Pack the tables already used by the local proofs. Series12 checks
-- these packed values against the same source rows.
open Pair54.Head0 Pair54.Local11 in
run_cmd do
  addLit `aK2_1 (aG tK2 1)
  addLit `aKU_1 (aG tKU 1)
  addLit `aFP0_4_1 (aG tFP0_4 1)
  addLit `aFP0_8_1 (aG tFP0_8 1)
  addLit `aFQ0_0_1 (aG tFQ0_0 1)
  addLit `aFP1_4_1 (aG tFP1_4 1)
  addLit `aFP1_8_1 (aG tFP1_8 1)
  addLit `aFQ1_0_1 (aG tFQ1_0 1)
  addLit `aFP2_4_1 (aG tFP2_4 1)
  addLit `aFP2_8_1 (aG tFP2_8 1)
  addLit `aFQ2_0_1 (aG tFQ2_0 1)
  addLit `aFP3_1_1 (aG tFP3_1 1)
  addLit `aFP3_2_1 (aG tFP3_2 1)
  addLit `aFP3_5_1 (aG tFP3_5 1)
  addLit `aFP3_6_1 (aG tFP3_6 1)
  addLit `aFP3_9_1 (aG tFP3_9 1)
  addLit `aFP3_10_1 (aG tFP3_10 1)
  addLit `aFQ3_1_1 (aG tFQ3_1 1)
  addLit `aFQ3_2_1 (aG tFQ3_2 1)
  addLit `aFP4_1_1 (aG tFP4_1 1)
  addLit `aFP4_2_1 (aG tFP4_2 1)
  addLit `aFP4_5_1 (aG tFP4_5 1)
  addLit `aFP4_6_1 (aG tFP4_6 1)
  addLit `aFP4_9_1 (aG tFP4_9 1)
  addLit `aFP4_10_1 (aG tFP4_10 1)
  addLit `aFQ4_1_1 (aG tFQ4_1 1)
  addLit `aFQ4_2_1 (aG tFQ4_2 1)
  addLit `aPP_4_1 (aG tPP_4 1)
  addLit `aPP_8_1 (aG tPP_8 1)
  addLit `aPP_1_1 (aG tPP_1 1)
  addLit `aPP_2_1 (aG tPP_2 1)
  addLit `aPP_5_1 (aG tPP_5 1)
  addLit `aPP_6_1 (aG tPP_6 1)
  addLit `aPP_9_1 (aG tPP_9 1)
  addLit `aPP_10_1 (aG tPP_10 1)
  addLit `aPQ_0_1 (aG tPQ_0 1)
  addLit `aPQ_1_1 (aG tPQ_1 1)
  addLit `aPQ_2_1 (aG tPQ_2 1)
def aFQ3_5_1 := aFQ3_1_1
def aFQ3_6_1 := aFQ3_2_1
def aFQ3_9_1 := aFQ3_1_1
def aFQ3_10_1 := aFQ3_2_1
def aFQ4_5_1 := aFQ4_1_1
def aFQ4_6_1 := aFQ4_2_1
def aFQ4_9_1 := aFQ4_1_1
def aFQ4_10_1 := aFQ4_2_1
def aPQ_5_1 := aPQ_1_1
def aPQ_6_1 := aPQ_2_1
def aPQ_9_1 := aPQ_1_1
def aPQ_10_1 := aPQ_2_1
def Lgr1 : Lg0 := ⟨aK2_1, aKU_1, [[(1, aFP0_4_1), (2, aFP0_8_1)], [(1, aFP1_4_1), (2, aFP1_8_1)], [(1, aFP2_4_1), (2, aFP2_8_1)], [(1, aFP3_1_1), (2, aFP3_2_1), (1, aFP3_5_1), (2, aFP3_6_1), (2, aFP3_9_1), (4, aFP3_10_1)], [(1, aFP4_1_1), (2, aFP4_2_1), (1, aFP4_5_1), (2, aFP4_6_1), (2, aFP4_9_1), (4, aFP4_10_1)]], [[(4, aFQ0_0_1)], [(4, aFQ1_0_1)], [(4, aFQ2_0_1)], [(1, aFQ3_1_1), (2, aFQ3_2_1), (1, aFQ3_5_1), (2, aFQ3_6_1), (2, aFQ3_9_1), (4, aFQ3_10_1)], [(1, aFQ4_1_1), (2, aFQ4_2_1), (1, aFQ4_5_1), (2, aFQ4_6_1), (2, aFQ4_9_1), (4, aFQ4_10_1)]], [(1, aPP_4_1), (2, aPP_8_1)], [(1, aPP_1_1), (2, aPP_2_1), (1, aPP_5_1), (2, aPP_6_1), (2, aPP_9_1), (4, aPP_10_1)], [(4, aPQ_0_1)], [(1, aPQ_1_1), (2, aPQ_2_1), (1, aPQ_5_1), (2, aPQ_6_1), (2, aPQ_9_1), (4, aPQ_10_1)]⟩
end Pair54.Groups
