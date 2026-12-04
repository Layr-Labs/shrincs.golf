import ShrincsGolfCandidate.Wct5.WctTripleFourValues

namespace ShrincsGolfCandidate.Wct5.WctTriples

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

private theorem sumRangeFrom_23 (f : Nat → Nat) :
    sumRangeFrom f 1 23 =
      f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 +
      (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + 0)))))))))))))))))))))) := by
  simp only [sumRangeFrom]

private theorem root_split (w B : Nat) (base : Nat → Nat → List Nat → Nat)
    (k m : Nat) (ds : List Nat) :
    sumDistB w B base (k+1) m 1 ds =
      sumRangeFrom (fun c => sumDistB w B base k (m-c) c (convWin c (B-1) ds))
        1 (min (w-1) m) := by
  change sumRangeFrom _ 1 _ = sumRangeFrom _ 1 _
  apply congrArg (fun f : Nat → Nat => sumRangeFrom f 1 (min (w-1) m))
  funext c
  exact congrArg (fun z => sumDistB w B base k (m-c) z (convWin c (B-1) ds)) (Nat.one_mul c)

private theorem outer3 : E3BFast = sumRangeFrom E3BFastSlice 1 23 :=
    root_split WCT_WC_B 12 baseE3B 2 WCT_VC_B (1 :: List.replicate 11 0)

private theorem outer4 : E4BFast = sumRangeFrom E4BFastSlice 1 23 :=
    root_split WCT_WC_B 12 (baseLast WCT_WC_B 12) 2 WCT_VC_B (1 :: List.replicate 11 0)

private theorem aggregate3 (f : Nat → Nat)
    (h1 : f 1 = 16754460888)
    (h2 : f 2 = 56542820576)
    (h3 : f 3 = 106203724792)
    (h4 : f 4 = 155897916032)
    (h5 : f 5 = 198872917632)
    (h6 : f 6 = 231098373504)
    (h7 : f 7 = 250812700319)
    (h8 : f 8 = 258021724656)
    (h9 : f 9 = 253988508038)
    (h10 : f 10 = 240750681608)
    (h11 : f 11 = 220697424736)
    (h12 : f 12 = 196232864880)
    (h13 : f 13 = 169546317850)
    (h14 : f 14 = 142502628056)
    (h15 : f 15 = 116594276591)
    (h16 : f 16 = 92874511312)
    (h17 : f 17 = 71994410772)
    (h18 : f 18 = 54260872352)
    (h19 : f 19 = 39705015780)
    (h20 : f 20 = 28152975392)
    (h21 : f 21 = 19293205412)
    (h22 : f 22 = 12736264528)
    (h23 : f 23 = 8064600791)
    : sumRangeFrom f 1 23 = 2941599196497 := by
  rw [sumRangeFrom_23, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]

theorem eval_E3BFast : E3BFast = 2941599196497 :=
  outer3.trans (aggregate3 E3BFastSlice
    eval_E3B_1 eval_E3B_2 eval_E3B_3 eval_E3B_4 eval_E3B_5 eval_E3B_6 eval_E3B_7 eval_E3B_8 eval_E3B_9 eval_E3B_10 eval_E3B_11 eval_E3B_12 eval_E3B_13 eval_E3B_14 eval_E3B_15 eval_E3B_16 eval_E3B_17 eval_E3B_18 eval_E3B_19 eval_E3B_20 eval_E3B_21 eval_E3B_22 eval_E3B_23)

private theorem aggregate4 (f : Nat → Nat)
    (h1 : f 1 = 638177540)
    (h2 : f 2 = 2013251438)
    (h3 : f 3 = 3537430269)
    (h4 : f 4 = 4860701744)
    (h5 : f 5 = 5807000786)
    (h6 : f 6 = 6320690016)
    (h7 : f 7 = 6423531662)
    (h8 : f 8 = 6181638272)
    (h9 : f 9 = 5681369406)
    (h10 : f 10 = 5012793974)
    (h11 : f 11 = 4259165153)
    (h12 : f 12 = 3490859736)
    (h13 : f 13 = 2762420024)
    (h14 : f 14 = 2111708522)
    (h15 : f 15 = 1560576270)
    (h16 : f 16 = 1115014048)
    (h17 : f 17 = 769878958)
    (h18 : f 18 = 513213870)
    (h19 : f 19 = 329812753)
    (h20 : f 20 = 203892832)
    (h21 : f 21 = 120880812)
    (h22 : f 22 = 68415516)
    (h23 : f 23 = 36722712)
    : sumRangeFrom f 1 23 = 63819146313 := by
  rw [sumRangeFrom_23, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]

theorem eval_E4BFast : E4BFast = 63819146313 :=
  outer4.trans (aggregate4 E4BFastSlice
    eval_E4B_1 eval_E4B_2 eval_E4B_3 eval_E4B_4 eval_E4B_5 eval_E4B_6 eval_E4B_7 eval_E4B_8 eval_E4B_9 eval_E4B_10 eval_E4B_11 eval_E4B_12 eval_E4B_13 eval_E4B_14 eval_E4B_15 eval_E4B_16 eval_E4B_17 eval_E4B_18 eval_E4B_19 eval_E4B_20 eval_E4B_21 eval_E4B_22 eval_E4B_23)

end ShrincsGolfCandidate.Wct5.WctTriples
