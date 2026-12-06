import ShrincsGolfCandidate.Caps2833.Literals

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem getD_left {x y : Array Nat} {i : Nat} (h : i < x.size) :
    (x++y).getD i 0 = x.getD i 0 := by
  simp only [Array.getD, Array.size_append, h, show i < x.size+y.size by omega,
    dite_true]
  exact Array.getElem_append_left h

theorem getD_right {x y : Array Nat} {i : Nat} (h : x.size ≤ i) :
    (x++y).getD i 0 = y.getD (i-x.size) 0 := by
  by_cases k : i < x.size+y.size
  · have l : i-x.size < y.size := by omega
    simp only [Array.getD, Array.size_append, k, l, dite_true]
    exact Array.getElem_append_right h
  · have l : ¬ i-x.size < y.size := by omega
    simp only [Array.getD, Array.size_append, k, l, dite_false]


def signPage : Nat → Array Nat
  | 0 => Literals.signData0
  | 1 => Literals.signData1
  | 2 => Literals.signData2
  | 3 => Literals.signData3
  | 4 => Literals.signData4
  | 5 => Literals.signData5
  | 6 => Literals.signData6
  | 7 => Literals.signData7
  | 8 => Literals.signData8
  | 9 => Literals.signData9
  | 10 => Literals.signData10
  | 11 => Literals.signData11
  | 12 => Literals.signData12
  | 13 => Literals.signData13
  | 14 => Literals.signData14
  | 15 => Literals.signData15
  | 16 => Literals.signData16
  | 17 => Literals.signData17
  | 18 => Literals.signData18
  | 19 => Literals.signData19
  | 20 => Literals.signData20
  | 21 => Literals.signData21
  | 22 => Literals.signData22
  | 23 => Literals.signData23
  | 24 => Literals.signData24
  | 25 => Literals.signData25
  | 26 => Literals.signData26
  | 27 => Literals.signData27
  | 28 => Literals.signData28
  | 29 => Literals.signData29
  | 30 => Literals.signData30
  | 31 => Literals.signData31
  | 32 => Literals.signData32
  | 33 => Literals.signData33
  | 34 => Literals.signData34
  | 35 => Literals.signData35
  | _ => #[]
def signChunk (i : Nat) : Nat := (signPage (i/48)).getD (i%48) 0
private def pSign0 := Literals.signData0
private theorem pSign0_size : pSign0.size=48 := by decide
private theorem pSign0_eq (i : Nat) (hi : i<48) : pSign0.getD i 0 = signChunk i := by
  simp only [pSign0,signChunk,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,signPage]
private def pSign1 := pSign0 ++ Literals.signData1
private theorem pSign1_size : pSign1.size=96 := by rw [pSign1,Array.size_append,pSign0_size]; decide
private theorem pSign1_eq (i : Nat) (hi : i<96) : pSign1.getD i 0 = signChunk i := by
  unfold pSign1
  by_cases h : i<48
  · rw [getD_left (by rw [pSign0_size]; exact h)]
    exact pSign0_eq i h
  · rw [getD_right (by rw [pSign0_size]; omega), pSign0_size]
    have q : i/48=1 := by omega
    have m : i%48=i-48 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign2 := pSign1 ++ Literals.signData2
private theorem pSign2_size : pSign2.size=144 := by rw [pSign2,Array.size_append,pSign1_size]; decide
private theorem pSign2_eq (i : Nat) (hi : i<144) : pSign2.getD i 0 = signChunk i := by
  unfold pSign2
  by_cases h : i<96
  · rw [getD_left (by rw [pSign1_size]; exact h)]
    exact pSign1_eq i h
  · rw [getD_right (by rw [pSign1_size]; omega), pSign1_size]
    have q : i/48=2 := by omega
    have m : i%48=i-96 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign3 := pSign2 ++ Literals.signData3
private theorem pSign3_size : pSign3.size=192 := by rw [pSign3,Array.size_append,pSign2_size]; decide
private theorem pSign3_eq (i : Nat) (hi : i<192) : pSign3.getD i 0 = signChunk i := by
  unfold pSign3
  by_cases h : i<144
  · rw [getD_left (by rw [pSign2_size]; exact h)]
    exact pSign2_eq i h
  · rw [getD_right (by rw [pSign2_size]; omega), pSign2_size]
    have q : i/48=3 := by omega
    have m : i%48=i-144 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign4 := pSign3 ++ Literals.signData4
private theorem pSign4_size : pSign4.size=240 := by rw [pSign4,Array.size_append,pSign3_size]; decide
private theorem pSign4_eq (i : Nat) (hi : i<240) : pSign4.getD i 0 = signChunk i := by
  unfold pSign4
  by_cases h : i<192
  · rw [getD_left (by rw [pSign3_size]; exact h)]
    exact pSign3_eq i h
  · rw [getD_right (by rw [pSign3_size]; omega), pSign3_size]
    have q : i/48=4 := by omega
    have m : i%48=i-192 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign5 := pSign4 ++ Literals.signData5
private theorem pSign5_size : pSign5.size=288 := by rw [pSign5,Array.size_append,pSign4_size]; decide
private theorem pSign5_eq (i : Nat) (hi : i<288) : pSign5.getD i 0 = signChunk i := by
  unfold pSign5
  by_cases h : i<240
  · rw [getD_left (by rw [pSign4_size]; exact h)]
    exact pSign4_eq i h
  · rw [getD_right (by rw [pSign4_size]; omega), pSign4_size]
    have q : i/48=5 := by omega
    have m : i%48=i-240 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign6 := pSign5 ++ Literals.signData6
private theorem pSign6_size : pSign6.size=336 := by rw [pSign6,Array.size_append,pSign5_size]; decide
private theorem pSign6_eq (i : Nat) (hi : i<336) : pSign6.getD i 0 = signChunk i := by
  unfold pSign6
  by_cases h : i<288
  · rw [getD_left (by rw [pSign5_size]; exact h)]
    exact pSign5_eq i h
  · rw [getD_right (by rw [pSign5_size]; omega), pSign5_size]
    have q : i/48=6 := by omega
    have m : i%48=i-288 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign7 := pSign6 ++ Literals.signData7
private theorem pSign7_size : pSign7.size=384 := by rw [pSign7,Array.size_append,pSign6_size]; decide
private theorem pSign7_eq (i : Nat) (hi : i<384) : pSign7.getD i 0 = signChunk i := by
  unfold pSign7
  by_cases h : i<336
  · rw [getD_left (by rw [pSign6_size]; exact h)]
    exact pSign6_eq i h
  · rw [getD_right (by rw [pSign6_size]; omega), pSign6_size]
    have q : i/48=7 := by omega
    have m : i%48=i-336 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign8 := pSign7 ++ Literals.signData8
private theorem pSign8_size : pSign8.size=432 := by rw [pSign8,Array.size_append,pSign7_size]; decide
private theorem pSign8_eq (i : Nat) (hi : i<432) : pSign8.getD i 0 = signChunk i := by
  unfold pSign8
  by_cases h : i<384
  · rw [getD_left (by rw [pSign7_size]; exact h)]
    exact pSign7_eq i h
  · rw [getD_right (by rw [pSign7_size]; omega), pSign7_size]
    have q : i/48=8 := by omega
    have m : i%48=i-384 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign9 := pSign8 ++ Literals.signData9
private theorem pSign9_size : pSign9.size=480 := by rw [pSign9,Array.size_append,pSign8_size]; decide
private theorem pSign9_eq (i : Nat) (hi : i<480) : pSign9.getD i 0 = signChunk i := by
  unfold pSign9
  by_cases h : i<432
  · rw [getD_left (by rw [pSign8_size]; exact h)]
    exact pSign8_eq i h
  · rw [getD_right (by rw [pSign8_size]; omega), pSign8_size]
    have q : i/48=9 := by omega
    have m : i%48=i-432 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign10 := pSign9 ++ Literals.signData10
private theorem pSign10_size : pSign10.size=528 := by rw [pSign10,Array.size_append,pSign9_size]; decide
private theorem pSign10_eq (i : Nat) (hi : i<528) : pSign10.getD i 0 = signChunk i := by
  unfold pSign10
  by_cases h : i<480
  · rw [getD_left (by rw [pSign9_size]; exact h)]
    exact pSign9_eq i h
  · rw [getD_right (by rw [pSign9_size]; omega), pSign9_size]
    have q : i/48=10 := by omega
    have m : i%48=i-480 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign11 := pSign10 ++ Literals.signData11
private theorem pSign11_size : pSign11.size=576 := by rw [pSign11,Array.size_append,pSign10_size]; decide
private theorem pSign11_eq (i : Nat) (hi : i<576) : pSign11.getD i 0 = signChunk i := by
  unfold pSign11
  by_cases h : i<528
  · rw [getD_left (by rw [pSign10_size]; exact h)]
    exact pSign10_eq i h
  · rw [getD_right (by rw [pSign10_size]; omega), pSign10_size]
    have q : i/48=11 := by omega
    have m : i%48=i-528 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign12 := pSign11 ++ Literals.signData12
private theorem pSign12_size : pSign12.size=624 := by rw [pSign12,Array.size_append,pSign11_size]; decide
private theorem pSign12_eq (i : Nat) (hi : i<624) : pSign12.getD i 0 = signChunk i := by
  unfold pSign12
  by_cases h : i<576
  · rw [getD_left (by rw [pSign11_size]; exact h)]
    exact pSign11_eq i h
  · rw [getD_right (by rw [pSign11_size]; omega), pSign11_size]
    have q : i/48=12 := by omega
    have m : i%48=i-576 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign13 := pSign12 ++ Literals.signData13
private theorem pSign13_size : pSign13.size=672 := by rw [pSign13,Array.size_append,pSign12_size]; decide
private theorem pSign13_eq (i : Nat) (hi : i<672) : pSign13.getD i 0 = signChunk i := by
  unfold pSign13
  by_cases h : i<624
  · rw [getD_left (by rw [pSign12_size]; exact h)]
    exact pSign12_eq i h
  · rw [getD_right (by rw [pSign12_size]; omega), pSign12_size]
    have q : i/48=13 := by omega
    have m : i%48=i-624 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign14 := pSign13 ++ Literals.signData14
private theorem pSign14_size : pSign14.size=720 := by rw [pSign14,Array.size_append,pSign13_size]; decide
private theorem pSign14_eq (i : Nat) (hi : i<720) : pSign14.getD i 0 = signChunk i := by
  unfold pSign14
  by_cases h : i<672
  · rw [getD_left (by rw [pSign13_size]; exact h)]
    exact pSign13_eq i h
  · rw [getD_right (by rw [pSign13_size]; omega), pSign13_size]
    have q : i/48=14 := by omega
    have m : i%48=i-672 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign15 := pSign14 ++ Literals.signData15
private theorem pSign15_size : pSign15.size=768 := by rw [pSign15,Array.size_append,pSign14_size]; decide
private theorem pSign15_eq (i : Nat) (hi : i<768) : pSign15.getD i 0 = signChunk i := by
  unfold pSign15
  by_cases h : i<720
  · rw [getD_left (by rw [pSign14_size]; exact h)]
    exact pSign14_eq i h
  · rw [getD_right (by rw [pSign14_size]; omega), pSign14_size]
    have q : i/48=15 := by omega
    have m : i%48=i-720 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign16 := pSign15 ++ Literals.signData16
private theorem pSign16_size : pSign16.size=816 := by rw [pSign16,Array.size_append,pSign15_size]; decide
private theorem pSign16_eq (i : Nat) (hi : i<816) : pSign16.getD i 0 = signChunk i := by
  unfold pSign16
  by_cases h : i<768
  · rw [getD_left (by rw [pSign15_size]; exact h)]
    exact pSign15_eq i h
  · rw [getD_right (by rw [pSign15_size]; omega), pSign15_size]
    have q : i/48=16 := by omega
    have m : i%48=i-768 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign17 := pSign16 ++ Literals.signData17
private theorem pSign17_size : pSign17.size=864 := by rw [pSign17,Array.size_append,pSign16_size]; decide
private theorem pSign17_eq (i : Nat) (hi : i<864) : pSign17.getD i 0 = signChunk i := by
  unfold pSign17
  by_cases h : i<816
  · rw [getD_left (by rw [pSign16_size]; exact h)]
    exact pSign16_eq i h
  · rw [getD_right (by rw [pSign16_size]; omega), pSign16_size]
    have q : i/48=17 := by omega
    have m : i%48=i-816 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign18 := pSign17 ++ Literals.signData18
private theorem pSign18_size : pSign18.size=912 := by rw [pSign18,Array.size_append,pSign17_size]; decide
private theorem pSign18_eq (i : Nat) (hi : i<912) : pSign18.getD i 0 = signChunk i := by
  unfold pSign18
  by_cases h : i<864
  · rw [getD_left (by rw [pSign17_size]; exact h)]
    exact pSign17_eq i h
  · rw [getD_right (by rw [pSign17_size]; omega), pSign17_size]
    have q : i/48=18 := by omega
    have m : i%48=i-864 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign19 := pSign18 ++ Literals.signData19
private theorem pSign19_size : pSign19.size=960 := by rw [pSign19,Array.size_append,pSign18_size]; decide
private theorem pSign19_eq (i : Nat) (hi : i<960) : pSign19.getD i 0 = signChunk i := by
  unfold pSign19
  by_cases h : i<912
  · rw [getD_left (by rw [pSign18_size]; exact h)]
    exact pSign18_eq i h
  · rw [getD_right (by rw [pSign18_size]; omega), pSign18_size]
    have q : i/48=19 := by omega
    have m : i%48=i-912 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign20 := pSign19 ++ Literals.signData20
private theorem pSign20_size : pSign20.size=1008 := by rw [pSign20,Array.size_append,pSign19_size]; decide
private theorem pSign20_eq (i : Nat) (hi : i<1008) : pSign20.getD i 0 = signChunk i := by
  unfold pSign20
  by_cases h : i<960
  · rw [getD_left (by rw [pSign19_size]; exact h)]
    exact pSign19_eq i h
  · rw [getD_right (by rw [pSign19_size]; omega), pSign19_size]
    have q : i/48=20 := by omega
    have m : i%48=i-960 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign21 := pSign20 ++ Literals.signData21
private theorem pSign21_size : pSign21.size=1056 := by rw [pSign21,Array.size_append,pSign20_size]; decide
private theorem pSign21_eq (i : Nat) (hi : i<1056) : pSign21.getD i 0 = signChunk i := by
  unfold pSign21
  by_cases h : i<1008
  · rw [getD_left (by rw [pSign20_size]; exact h)]
    exact pSign20_eq i h
  · rw [getD_right (by rw [pSign20_size]; omega), pSign20_size]
    have q : i/48=21 := by omega
    have m : i%48=i-1008 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign22 := pSign21 ++ Literals.signData22
private theorem pSign22_size : pSign22.size=1104 := by rw [pSign22,Array.size_append,pSign21_size]; decide
private theorem pSign22_eq (i : Nat) (hi : i<1104) : pSign22.getD i 0 = signChunk i := by
  unfold pSign22
  by_cases h : i<1056
  · rw [getD_left (by rw [pSign21_size]; exact h)]
    exact pSign21_eq i h
  · rw [getD_right (by rw [pSign21_size]; omega), pSign21_size]
    have q : i/48=22 := by omega
    have m : i%48=i-1056 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign23 := pSign22 ++ Literals.signData23
private theorem pSign23_size : pSign23.size=1152 := by rw [pSign23,Array.size_append,pSign22_size]; decide
private theorem pSign23_eq (i : Nat) (hi : i<1152) : pSign23.getD i 0 = signChunk i := by
  unfold pSign23
  by_cases h : i<1104
  · rw [getD_left (by rw [pSign22_size]; exact h)]
    exact pSign22_eq i h
  · rw [getD_right (by rw [pSign22_size]; omega), pSign22_size]
    have q : i/48=23 := by omega
    have m : i%48=i-1104 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign24 := pSign23 ++ Literals.signData24
private theorem pSign24_size : pSign24.size=1200 := by rw [pSign24,Array.size_append,pSign23_size]; decide
private theorem pSign24_eq (i : Nat) (hi : i<1200) : pSign24.getD i 0 = signChunk i := by
  unfold pSign24
  by_cases h : i<1152
  · rw [getD_left (by rw [pSign23_size]; exact h)]
    exact pSign23_eq i h
  · rw [getD_right (by rw [pSign23_size]; omega), pSign23_size]
    have q : i/48=24 := by omega
    have m : i%48=i-1152 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign25 := pSign24 ++ Literals.signData25
private theorem pSign25_size : pSign25.size=1248 := by rw [pSign25,Array.size_append,pSign24_size]; decide
private theorem pSign25_eq (i : Nat) (hi : i<1248) : pSign25.getD i 0 = signChunk i := by
  unfold pSign25
  by_cases h : i<1200
  · rw [getD_left (by rw [pSign24_size]; exact h)]
    exact pSign24_eq i h
  · rw [getD_right (by rw [pSign24_size]; omega), pSign24_size]
    have q : i/48=25 := by omega
    have m : i%48=i-1200 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign26 := pSign25 ++ Literals.signData26
private theorem pSign26_size : pSign26.size=1296 := by rw [pSign26,Array.size_append,pSign25_size]; decide
private theorem pSign26_eq (i : Nat) (hi : i<1296) : pSign26.getD i 0 = signChunk i := by
  unfold pSign26
  by_cases h : i<1248
  · rw [getD_left (by rw [pSign25_size]; exact h)]
    exact pSign25_eq i h
  · rw [getD_right (by rw [pSign25_size]; omega), pSign25_size]
    have q : i/48=26 := by omega
    have m : i%48=i-1248 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign27 := pSign26 ++ Literals.signData27
private theorem pSign27_size : pSign27.size=1344 := by rw [pSign27,Array.size_append,pSign26_size]; decide
private theorem pSign27_eq (i : Nat) (hi : i<1344) : pSign27.getD i 0 = signChunk i := by
  unfold pSign27
  by_cases h : i<1296
  · rw [getD_left (by rw [pSign26_size]; exact h)]
    exact pSign26_eq i h
  · rw [getD_right (by rw [pSign26_size]; omega), pSign26_size]
    have q : i/48=27 := by omega
    have m : i%48=i-1296 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign28 := pSign27 ++ Literals.signData28
private theorem pSign28_size : pSign28.size=1392 := by rw [pSign28,Array.size_append,pSign27_size]; decide
private theorem pSign28_eq (i : Nat) (hi : i<1392) : pSign28.getD i 0 = signChunk i := by
  unfold pSign28
  by_cases h : i<1344
  · rw [getD_left (by rw [pSign27_size]; exact h)]
    exact pSign27_eq i h
  · rw [getD_right (by rw [pSign27_size]; omega), pSign27_size]
    have q : i/48=28 := by omega
    have m : i%48=i-1344 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign29 := pSign28 ++ Literals.signData29
private theorem pSign29_size : pSign29.size=1440 := by rw [pSign29,Array.size_append,pSign28_size]; decide
private theorem pSign29_eq (i : Nat) (hi : i<1440) : pSign29.getD i 0 = signChunk i := by
  unfold pSign29
  by_cases h : i<1392
  · rw [getD_left (by rw [pSign28_size]; exact h)]
    exact pSign28_eq i h
  · rw [getD_right (by rw [pSign28_size]; omega), pSign28_size]
    have q : i/48=29 := by omega
    have m : i%48=i-1392 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign30 := pSign29 ++ Literals.signData30
private theorem pSign30_size : pSign30.size=1488 := by rw [pSign30,Array.size_append,pSign29_size]; decide
private theorem pSign30_eq (i : Nat) (hi : i<1488) : pSign30.getD i 0 = signChunk i := by
  unfold pSign30
  by_cases h : i<1440
  · rw [getD_left (by rw [pSign29_size]; exact h)]
    exact pSign29_eq i h
  · rw [getD_right (by rw [pSign29_size]; omega), pSign29_size]
    have q : i/48=30 := by omega
    have m : i%48=i-1440 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign31 := pSign30 ++ Literals.signData31
private theorem pSign31_size : pSign31.size=1536 := by rw [pSign31,Array.size_append,pSign30_size]; decide
private theorem pSign31_eq (i : Nat) (hi : i<1536) : pSign31.getD i 0 = signChunk i := by
  unfold pSign31
  by_cases h : i<1488
  · rw [getD_left (by rw [pSign30_size]; exact h)]
    exact pSign30_eq i h
  · rw [getD_right (by rw [pSign30_size]; omega), pSign30_size]
    have q : i/48=31 := by omega
    have m : i%48=i-1488 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign32 := pSign31 ++ Literals.signData32
private theorem pSign32_size : pSign32.size=1584 := by rw [pSign32,Array.size_append,pSign31_size]; decide
private theorem pSign32_eq (i : Nat) (hi : i<1584) : pSign32.getD i 0 = signChunk i := by
  unfold pSign32
  by_cases h : i<1536
  · rw [getD_left (by rw [pSign31_size]; exact h)]
    exact pSign31_eq i h
  · rw [getD_right (by rw [pSign31_size]; omega), pSign31_size]
    have q : i/48=32 := by omega
    have m : i%48=i-1536 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign33 := pSign32 ++ Literals.signData33
private theorem pSign33_size : pSign33.size=1632 := by rw [pSign33,Array.size_append,pSign32_size]; decide
private theorem pSign33_eq (i : Nat) (hi : i<1632) : pSign33.getD i 0 = signChunk i := by
  unfold pSign33
  by_cases h : i<1584
  · rw [getD_left (by rw [pSign32_size]; exact h)]
    exact pSign32_eq i h
  · rw [getD_right (by rw [pSign32_size]; omega), pSign32_size]
    have q : i/48=33 := by omega
    have m : i%48=i-1584 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign34 := pSign33 ++ Literals.signData34
private theorem pSign34_size : pSign34.size=1680 := by rw [pSign34,Array.size_append,pSign33_size]; decide
private theorem pSign34_eq (i : Nat) (hi : i<1680) : pSign34.getD i 0 = signChunk i := by
  unfold pSign34
  by_cases h : i<1632
  · rw [getD_left (by rw [pSign33_size]; exact h)]
    exact pSign33_eq i h
  · rw [getD_right (by rw [pSign33_size]; omega), pSign33_size]
    have q : i/48=34 := by omega
    have m : i%48=i-1632 := by omega
    simp only [signChunk,q,m,signPage]
private def pSign35 := pSign34 ++ Literals.signData35
private theorem pSign35_size : pSign35.size=1719 := by rw [pSign35,Array.size_append,pSign34_size]; decide
private theorem pSign35_eq (i : Nat) (hi : i<1719) : pSign35.getD i 0 = signChunk i := by
  unfold pSign35
  by_cases h : i<1680
  · rw [getD_left (by rw [pSign34_size]; exact h)]
    exact pSign34_eq i h
  · rw [getD_right (by rw [pSign34_size]; omega), pSign34_size]
    have q : i/48=35 := by omega
    have m : i%48=i-1680 := by omega
    simp only [signChunk,q,m,signPage]
theorem signChunk_eq (i : Nat) (h : i<1719) : signDataChunks.getD i 0 = signChunk i := pSign35_eq i h

def verifyPage : Nat → Array Nat
  | 0 => Literals.verifyData0
  | 1 => Literals.verifyData1
  | 2 => Literals.verifyData2
  | 3 => Literals.verifyData3
  | 4 => Literals.verifyData4
  | 5 => Literals.verifyData5
  | 6 => Literals.verifyData6
  | 7 => Literals.verifyData7
  | 8 => Literals.verifyData8
  | 9 => Literals.verifyData9
  | 10 => Literals.verifyData10
  | 11 => Literals.verifyData11
  | 12 => Literals.verifyData12
  | 13 => Literals.verifyData13
  | 14 => Literals.verifyData14
  | 15 => Literals.verifyData15
  | 16 => Literals.verifyData16
  | 17 => Literals.verifyData17
  | 18 => Literals.verifyData18
  | 19 => Literals.verifyData19
  | 20 => Literals.verifyData20
  | 21 => Literals.verifyData21
  | 22 => Literals.verifyData22
  | 23 => Literals.verifyData23
  | 24 => Literals.verifyData24
  | 25 => Literals.verifyData25
  | 26 => Literals.verifyData26
  | 27 => Literals.verifyData27
  | 28 => Literals.verifyData28
  | 29 => Literals.verifyData29
  | 30 => Literals.verifyData30
  | 31 => Literals.verifyData31
  | 32 => Literals.verifyData32
  | 33 => Literals.verifyData33
  | 34 => Literals.verifyData34
  | 35 => Literals.verifyData35
  | _ => #[]
def verifyChunk (i : Nat) : Nat := (verifyPage (i/48)).getD (i%48) 0
private def pVerify0 := Literals.verifyData0
private theorem pVerify0_size : pVerify0.size=48 := by decide
private theorem pVerify0_eq (i : Nat) (hi : i<48) : pVerify0.getD i 0 = verifyChunk i := by
  simp only [pVerify0,verifyChunk,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,verifyPage]
private def pVerify1 := pVerify0 ++ Literals.verifyData1
private theorem pVerify1_size : pVerify1.size=96 := by rw [pVerify1,Array.size_append,pVerify0_size]; decide
private theorem pVerify1_eq (i : Nat) (hi : i<96) : pVerify1.getD i 0 = verifyChunk i := by
  unfold pVerify1
  by_cases h : i<48
  · rw [getD_left (by rw [pVerify0_size]; exact h)]
    exact pVerify0_eq i h
  · rw [getD_right (by rw [pVerify0_size]; omega), pVerify0_size]
    have q : i/48=1 := by omega
    have m : i%48=i-48 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify2 := pVerify1 ++ Literals.verifyData2
private theorem pVerify2_size : pVerify2.size=144 := by rw [pVerify2,Array.size_append,pVerify1_size]; decide
private theorem pVerify2_eq (i : Nat) (hi : i<144) : pVerify2.getD i 0 = verifyChunk i := by
  unfold pVerify2
  by_cases h : i<96
  · rw [getD_left (by rw [pVerify1_size]; exact h)]
    exact pVerify1_eq i h
  · rw [getD_right (by rw [pVerify1_size]; omega), pVerify1_size]
    have q : i/48=2 := by omega
    have m : i%48=i-96 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify3 := pVerify2 ++ Literals.verifyData3
private theorem pVerify3_size : pVerify3.size=192 := by rw [pVerify3,Array.size_append,pVerify2_size]; decide
private theorem pVerify3_eq (i : Nat) (hi : i<192) : pVerify3.getD i 0 = verifyChunk i := by
  unfold pVerify3
  by_cases h : i<144
  · rw [getD_left (by rw [pVerify2_size]; exact h)]
    exact pVerify2_eq i h
  · rw [getD_right (by rw [pVerify2_size]; omega), pVerify2_size]
    have q : i/48=3 := by omega
    have m : i%48=i-144 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify4 := pVerify3 ++ Literals.verifyData4
private theorem pVerify4_size : pVerify4.size=240 := by rw [pVerify4,Array.size_append,pVerify3_size]; decide
private theorem pVerify4_eq (i : Nat) (hi : i<240) : pVerify4.getD i 0 = verifyChunk i := by
  unfold pVerify4
  by_cases h : i<192
  · rw [getD_left (by rw [pVerify3_size]; exact h)]
    exact pVerify3_eq i h
  · rw [getD_right (by rw [pVerify3_size]; omega), pVerify3_size]
    have q : i/48=4 := by omega
    have m : i%48=i-192 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify5 := pVerify4 ++ Literals.verifyData5
private theorem pVerify5_size : pVerify5.size=288 := by rw [pVerify5,Array.size_append,pVerify4_size]; decide
private theorem pVerify5_eq (i : Nat) (hi : i<288) : pVerify5.getD i 0 = verifyChunk i := by
  unfold pVerify5
  by_cases h : i<240
  · rw [getD_left (by rw [pVerify4_size]; exact h)]
    exact pVerify4_eq i h
  · rw [getD_right (by rw [pVerify4_size]; omega), pVerify4_size]
    have q : i/48=5 := by omega
    have m : i%48=i-240 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify6 := pVerify5 ++ Literals.verifyData6
private theorem pVerify6_size : pVerify6.size=336 := by rw [pVerify6,Array.size_append,pVerify5_size]; decide
private theorem pVerify6_eq (i : Nat) (hi : i<336) : pVerify6.getD i 0 = verifyChunk i := by
  unfold pVerify6
  by_cases h : i<288
  · rw [getD_left (by rw [pVerify5_size]; exact h)]
    exact pVerify5_eq i h
  · rw [getD_right (by rw [pVerify5_size]; omega), pVerify5_size]
    have q : i/48=6 := by omega
    have m : i%48=i-288 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify7 := pVerify6 ++ Literals.verifyData7
private theorem pVerify7_size : pVerify7.size=384 := by rw [pVerify7,Array.size_append,pVerify6_size]; decide
private theorem pVerify7_eq (i : Nat) (hi : i<384) : pVerify7.getD i 0 = verifyChunk i := by
  unfold pVerify7
  by_cases h : i<336
  · rw [getD_left (by rw [pVerify6_size]; exact h)]
    exact pVerify6_eq i h
  · rw [getD_right (by rw [pVerify6_size]; omega), pVerify6_size]
    have q : i/48=7 := by omega
    have m : i%48=i-336 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify8 := pVerify7 ++ Literals.verifyData8
private theorem pVerify8_size : pVerify8.size=432 := by rw [pVerify8,Array.size_append,pVerify7_size]; decide
private theorem pVerify8_eq (i : Nat) (hi : i<432) : pVerify8.getD i 0 = verifyChunk i := by
  unfold pVerify8
  by_cases h : i<384
  · rw [getD_left (by rw [pVerify7_size]; exact h)]
    exact pVerify7_eq i h
  · rw [getD_right (by rw [pVerify7_size]; omega), pVerify7_size]
    have q : i/48=8 := by omega
    have m : i%48=i-384 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify9 := pVerify8 ++ Literals.verifyData9
private theorem pVerify9_size : pVerify9.size=480 := by rw [pVerify9,Array.size_append,pVerify8_size]; decide
private theorem pVerify9_eq (i : Nat) (hi : i<480) : pVerify9.getD i 0 = verifyChunk i := by
  unfold pVerify9
  by_cases h : i<432
  · rw [getD_left (by rw [pVerify8_size]; exact h)]
    exact pVerify8_eq i h
  · rw [getD_right (by rw [pVerify8_size]; omega), pVerify8_size]
    have q : i/48=9 := by omega
    have m : i%48=i-432 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify10 := pVerify9 ++ Literals.verifyData10
private theorem pVerify10_size : pVerify10.size=528 := by rw [pVerify10,Array.size_append,pVerify9_size]; decide
private theorem pVerify10_eq (i : Nat) (hi : i<528) : pVerify10.getD i 0 = verifyChunk i := by
  unfold pVerify10
  by_cases h : i<480
  · rw [getD_left (by rw [pVerify9_size]; exact h)]
    exact pVerify9_eq i h
  · rw [getD_right (by rw [pVerify9_size]; omega), pVerify9_size]
    have q : i/48=10 := by omega
    have m : i%48=i-480 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify11 := pVerify10 ++ Literals.verifyData11
private theorem pVerify11_size : pVerify11.size=576 := by rw [pVerify11,Array.size_append,pVerify10_size]; decide
private theorem pVerify11_eq (i : Nat) (hi : i<576) : pVerify11.getD i 0 = verifyChunk i := by
  unfold pVerify11
  by_cases h : i<528
  · rw [getD_left (by rw [pVerify10_size]; exact h)]
    exact pVerify10_eq i h
  · rw [getD_right (by rw [pVerify10_size]; omega), pVerify10_size]
    have q : i/48=11 := by omega
    have m : i%48=i-528 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify12 := pVerify11 ++ Literals.verifyData12
private theorem pVerify12_size : pVerify12.size=624 := by rw [pVerify12,Array.size_append,pVerify11_size]; decide
private theorem pVerify12_eq (i : Nat) (hi : i<624) : pVerify12.getD i 0 = verifyChunk i := by
  unfold pVerify12
  by_cases h : i<576
  · rw [getD_left (by rw [pVerify11_size]; exact h)]
    exact pVerify11_eq i h
  · rw [getD_right (by rw [pVerify11_size]; omega), pVerify11_size]
    have q : i/48=12 := by omega
    have m : i%48=i-576 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify13 := pVerify12 ++ Literals.verifyData13
private theorem pVerify13_size : pVerify13.size=672 := by rw [pVerify13,Array.size_append,pVerify12_size]; decide
private theorem pVerify13_eq (i : Nat) (hi : i<672) : pVerify13.getD i 0 = verifyChunk i := by
  unfold pVerify13
  by_cases h : i<624
  · rw [getD_left (by rw [pVerify12_size]; exact h)]
    exact pVerify12_eq i h
  · rw [getD_right (by rw [pVerify12_size]; omega), pVerify12_size]
    have q : i/48=13 := by omega
    have m : i%48=i-624 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify14 := pVerify13 ++ Literals.verifyData14
private theorem pVerify14_size : pVerify14.size=720 := by rw [pVerify14,Array.size_append,pVerify13_size]; decide
private theorem pVerify14_eq (i : Nat) (hi : i<720) : pVerify14.getD i 0 = verifyChunk i := by
  unfold pVerify14
  by_cases h : i<672
  · rw [getD_left (by rw [pVerify13_size]; exact h)]
    exact pVerify13_eq i h
  · rw [getD_right (by rw [pVerify13_size]; omega), pVerify13_size]
    have q : i/48=14 := by omega
    have m : i%48=i-672 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify15 := pVerify14 ++ Literals.verifyData15
private theorem pVerify15_size : pVerify15.size=768 := by rw [pVerify15,Array.size_append,pVerify14_size]; decide
private theorem pVerify15_eq (i : Nat) (hi : i<768) : pVerify15.getD i 0 = verifyChunk i := by
  unfold pVerify15
  by_cases h : i<720
  · rw [getD_left (by rw [pVerify14_size]; exact h)]
    exact pVerify14_eq i h
  · rw [getD_right (by rw [pVerify14_size]; omega), pVerify14_size]
    have q : i/48=15 := by omega
    have m : i%48=i-720 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify16 := pVerify15 ++ Literals.verifyData16
private theorem pVerify16_size : pVerify16.size=816 := by rw [pVerify16,Array.size_append,pVerify15_size]; decide
private theorem pVerify16_eq (i : Nat) (hi : i<816) : pVerify16.getD i 0 = verifyChunk i := by
  unfold pVerify16
  by_cases h : i<768
  · rw [getD_left (by rw [pVerify15_size]; exact h)]
    exact pVerify15_eq i h
  · rw [getD_right (by rw [pVerify15_size]; omega), pVerify15_size]
    have q : i/48=16 := by omega
    have m : i%48=i-768 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify17 := pVerify16 ++ Literals.verifyData17
private theorem pVerify17_size : pVerify17.size=864 := by rw [pVerify17,Array.size_append,pVerify16_size]; decide
private theorem pVerify17_eq (i : Nat) (hi : i<864) : pVerify17.getD i 0 = verifyChunk i := by
  unfold pVerify17
  by_cases h : i<816
  · rw [getD_left (by rw [pVerify16_size]; exact h)]
    exact pVerify16_eq i h
  · rw [getD_right (by rw [pVerify16_size]; omega), pVerify16_size]
    have q : i/48=17 := by omega
    have m : i%48=i-816 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify18 := pVerify17 ++ Literals.verifyData18
private theorem pVerify18_size : pVerify18.size=912 := by rw [pVerify18,Array.size_append,pVerify17_size]; decide
private theorem pVerify18_eq (i : Nat) (hi : i<912) : pVerify18.getD i 0 = verifyChunk i := by
  unfold pVerify18
  by_cases h : i<864
  · rw [getD_left (by rw [pVerify17_size]; exact h)]
    exact pVerify17_eq i h
  · rw [getD_right (by rw [pVerify17_size]; omega), pVerify17_size]
    have q : i/48=18 := by omega
    have m : i%48=i-864 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify19 := pVerify18 ++ Literals.verifyData19
private theorem pVerify19_size : pVerify19.size=960 := by rw [pVerify19,Array.size_append,pVerify18_size]; decide
private theorem pVerify19_eq (i : Nat) (hi : i<960) : pVerify19.getD i 0 = verifyChunk i := by
  unfold pVerify19
  by_cases h : i<912
  · rw [getD_left (by rw [pVerify18_size]; exact h)]
    exact pVerify18_eq i h
  · rw [getD_right (by rw [pVerify18_size]; omega), pVerify18_size]
    have q : i/48=19 := by omega
    have m : i%48=i-912 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify20 := pVerify19 ++ Literals.verifyData20
private theorem pVerify20_size : pVerify20.size=1008 := by rw [pVerify20,Array.size_append,pVerify19_size]; decide
private theorem pVerify20_eq (i : Nat) (hi : i<1008) : pVerify20.getD i 0 = verifyChunk i := by
  unfold pVerify20
  by_cases h : i<960
  · rw [getD_left (by rw [pVerify19_size]; exact h)]
    exact pVerify19_eq i h
  · rw [getD_right (by rw [pVerify19_size]; omega), pVerify19_size]
    have q : i/48=20 := by omega
    have m : i%48=i-960 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify21 := pVerify20 ++ Literals.verifyData21
private theorem pVerify21_size : pVerify21.size=1056 := by rw [pVerify21,Array.size_append,pVerify20_size]; decide
private theorem pVerify21_eq (i : Nat) (hi : i<1056) : pVerify21.getD i 0 = verifyChunk i := by
  unfold pVerify21
  by_cases h : i<1008
  · rw [getD_left (by rw [pVerify20_size]; exact h)]
    exact pVerify20_eq i h
  · rw [getD_right (by rw [pVerify20_size]; omega), pVerify20_size]
    have q : i/48=21 := by omega
    have m : i%48=i-1008 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify22 := pVerify21 ++ Literals.verifyData22
private theorem pVerify22_size : pVerify22.size=1104 := by rw [pVerify22,Array.size_append,pVerify21_size]; decide
private theorem pVerify22_eq (i : Nat) (hi : i<1104) : pVerify22.getD i 0 = verifyChunk i := by
  unfold pVerify22
  by_cases h : i<1056
  · rw [getD_left (by rw [pVerify21_size]; exact h)]
    exact pVerify21_eq i h
  · rw [getD_right (by rw [pVerify21_size]; omega), pVerify21_size]
    have q : i/48=22 := by omega
    have m : i%48=i-1056 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify23 := pVerify22 ++ Literals.verifyData23
private theorem pVerify23_size : pVerify23.size=1152 := by rw [pVerify23,Array.size_append,pVerify22_size]; decide
private theorem pVerify23_eq (i : Nat) (hi : i<1152) : pVerify23.getD i 0 = verifyChunk i := by
  unfold pVerify23
  by_cases h : i<1104
  · rw [getD_left (by rw [pVerify22_size]; exact h)]
    exact pVerify22_eq i h
  · rw [getD_right (by rw [pVerify22_size]; omega), pVerify22_size]
    have q : i/48=23 := by omega
    have m : i%48=i-1104 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify24 := pVerify23 ++ Literals.verifyData24
private theorem pVerify24_size : pVerify24.size=1200 := by rw [pVerify24,Array.size_append,pVerify23_size]; decide
private theorem pVerify24_eq (i : Nat) (hi : i<1200) : pVerify24.getD i 0 = verifyChunk i := by
  unfold pVerify24
  by_cases h : i<1152
  · rw [getD_left (by rw [pVerify23_size]; exact h)]
    exact pVerify23_eq i h
  · rw [getD_right (by rw [pVerify23_size]; omega), pVerify23_size]
    have q : i/48=24 := by omega
    have m : i%48=i-1152 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify25 := pVerify24 ++ Literals.verifyData25
private theorem pVerify25_size : pVerify25.size=1248 := by rw [pVerify25,Array.size_append,pVerify24_size]; decide
private theorem pVerify25_eq (i : Nat) (hi : i<1248) : pVerify25.getD i 0 = verifyChunk i := by
  unfold pVerify25
  by_cases h : i<1200
  · rw [getD_left (by rw [pVerify24_size]; exact h)]
    exact pVerify24_eq i h
  · rw [getD_right (by rw [pVerify24_size]; omega), pVerify24_size]
    have q : i/48=25 := by omega
    have m : i%48=i-1200 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify26 := pVerify25 ++ Literals.verifyData26
private theorem pVerify26_size : pVerify26.size=1296 := by rw [pVerify26,Array.size_append,pVerify25_size]; decide
private theorem pVerify26_eq (i : Nat) (hi : i<1296) : pVerify26.getD i 0 = verifyChunk i := by
  unfold pVerify26
  by_cases h : i<1248
  · rw [getD_left (by rw [pVerify25_size]; exact h)]
    exact pVerify25_eq i h
  · rw [getD_right (by rw [pVerify25_size]; omega), pVerify25_size]
    have q : i/48=26 := by omega
    have m : i%48=i-1248 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify27 := pVerify26 ++ Literals.verifyData27
private theorem pVerify27_size : pVerify27.size=1344 := by rw [pVerify27,Array.size_append,pVerify26_size]; decide
private theorem pVerify27_eq (i : Nat) (hi : i<1344) : pVerify27.getD i 0 = verifyChunk i := by
  unfold pVerify27
  by_cases h : i<1296
  · rw [getD_left (by rw [pVerify26_size]; exact h)]
    exact pVerify26_eq i h
  · rw [getD_right (by rw [pVerify26_size]; omega), pVerify26_size]
    have q : i/48=27 := by omega
    have m : i%48=i-1296 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify28 := pVerify27 ++ Literals.verifyData28
private theorem pVerify28_size : pVerify28.size=1392 := by rw [pVerify28,Array.size_append,pVerify27_size]; decide
private theorem pVerify28_eq (i : Nat) (hi : i<1392) : pVerify28.getD i 0 = verifyChunk i := by
  unfold pVerify28
  by_cases h : i<1344
  · rw [getD_left (by rw [pVerify27_size]; exact h)]
    exact pVerify27_eq i h
  · rw [getD_right (by rw [pVerify27_size]; omega), pVerify27_size]
    have q : i/48=28 := by omega
    have m : i%48=i-1344 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify29 := pVerify28 ++ Literals.verifyData29
private theorem pVerify29_size : pVerify29.size=1440 := by rw [pVerify29,Array.size_append,pVerify28_size]; decide
private theorem pVerify29_eq (i : Nat) (hi : i<1440) : pVerify29.getD i 0 = verifyChunk i := by
  unfold pVerify29
  by_cases h : i<1392
  · rw [getD_left (by rw [pVerify28_size]; exact h)]
    exact pVerify28_eq i h
  · rw [getD_right (by rw [pVerify28_size]; omega), pVerify28_size]
    have q : i/48=29 := by omega
    have m : i%48=i-1392 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify30 := pVerify29 ++ Literals.verifyData30
private theorem pVerify30_size : pVerify30.size=1488 := by rw [pVerify30,Array.size_append,pVerify29_size]; decide
private theorem pVerify30_eq (i : Nat) (hi : i<1488) : pVerify30.getD i 0 = verifyChunk i := by
  unfold pVerify30
  by_cases h : i<1440
  · rw [getD_left (by rw [pVerify29_size]; exact h)]
    exact pVerify29_eq i h
  · rw [getD_right (by rw [pVerify29_size]; omega), pVerify29_size]
    have q : i/48=30 := by omega
    have m : i%48=i-1440 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify31 := pVerify30 ++ Literals.verifyData31
private theorem pVerify31_size : pVerify31.size=1536 := by rw [pVerify31,Array.size_append,pVerify30_size]; decide
private theorem pVerify31_eq (i : Nat) (hi : i<1536) : pVerify31.getD i 0 = verifyChunk i := by
  unfold pVerify31
  by_cases h : i<1488
  · rw [getD_left (by rw [pVerify30_size]; exact h)]
    exact pVerify30_eq i h
  · rw [getD_right (by rw [pVerify30_size]; omega), pVerify30_size]
    have q : i/48=31 := by omega
    have m : i%48=i-1488 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify32 := pVerify31 ++ Literals.verifyData32
private theorem pVerify32_size : pVerify32.size=1584 := by rw [pVerify32,Array.size_append,pVerify31_size]; decide
private theorem pVerify32_eq (i : Nat) (hi : i<1584) : pVerify32.getD i 0 = verifyChunk i := by
  unfold pVerify32
  by_cases h : i<1536
  · rw [getD_left (by rw [pVerify31_size]; exact h)]
    exact pVerify31_eq i h
  · rw [getD_right (by rw [pVerify31_size]; omega), pVerify31_size]
    have q : i/48=32 := by omega
    have m : i%48=i-1536 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify33 := pVerify32 ++ Literals.verifyData33
private theorem pVerify33_size : pVerify33.size=1632 := by rw [pVerify33,Array.size_append,pVerify32_size]; decide
private theorem pVerify33_eq (i : Nat) (hi : i<1632) : pVerify33.getD i 0 = verifyChunk i := by
  unfold pVerify33
  by_cases h : i<1584
  · rw [getD_left (by rw [pVerify32_size]; exact h)]
    exact pVerify32_eq i h
  · rw [getD_right (by rw [pVerify32_size]; omega), pVerify32_size]
    have q : i/48=33 := by omega
    have m : i%48=i-1584 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify34 := pVerify33 ++ Literals.verifyData34
private theorem pVerify34_size : pVerify34.size=1680 := by rw [pVerify34,Array.size_append,pVerify33_size]; decide
private theorem pVerify34_eq (i : Nat) (hi : i<1680) : pVerify34.getD i 0 = verifyChunk i := by
  unfold pVerify34
  by_cases h : i<1632
  · rw [getD_left (by rw [pVerify33_size]; exact h)]
    exact pVerify33_eq i h
  · rw [getD_right (by rw [pVerify33_size]; omega), pVerify33_size]
    have q : i/48=34 := by omega
    have m : i%48=i-1632 := by omega
    simp only [verifyChunk,q,m,verifyPage]
private def pVerify35 := pVerify34 ++ Literals.verifyData35
private theorem pVerify35_size : pVerify35.size=1719 := by rw [pVerify35,Array.size_append,pVerify34_size]; decide
private theorem pVerify35_eq (i : Nat) (hi : i<1719) : pVerify35.getD i 0 = verifyChunk i := by
  unfold pVerify35
  by_cases h : i<1680
  · rw [getD_left (by rw [pVerify34_size]; exact h)]
    exact pVerify34_eq i h
  · rw [getD_right (by rw [pVerify34_size]; omega), pVerify34_size]
    have q : i/48=35 := by omega
    have m : i%48=i-1680 := by omega
    simp only [verifyChunk,q,m,verifyPage]
theorem verifyChunk_eq (i : Nat) (h : i<1719) : verifyDataChunks.getD i 0 = verifyChunk i := pVerify35_eq i h

def read32 (chunk : Nat → Nat) (offset : Nat) : Nat :=
  ((chunk (offset/256)) >>> (8*(offset%256))) % (2^32)

def readValue (chunk : Nat → Nat) (offset : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => readValue chunk offset n + (read32 chunk (offset+4*n) <<< (32*n))

#print axioms signChunk_eq
#print axioms verifyChunk_eq
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
