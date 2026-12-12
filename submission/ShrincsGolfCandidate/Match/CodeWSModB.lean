import ShrincsGolfCandidate.Match.CodeWSMod
/-!
# Round-13-stripped own-table (`O_no13`) — Part B (loads 23..28 + `S_mod` dispatch) (`CodeWSModB.lean`)
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace PWS
open PDW P512K
namespace M23
genNo13 23
theorem h10 : bM_O 23 KT MM.TS MM.K2g R23.S11 R23.S10 R23.P10 (zero3 23) O10 = true := by decide +kernel
theorem h9 : bM_O 23 KT MM.TS MM.K2g R23.S10 R23.S9 R23.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 23 KT MM.TS MM.K2g R23.S9 R23.S8 R23.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 23 KT MM.TS MM.K2g R23.S8 R23.S7 R23.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 23 KT MM.TS MM.K2g R23.S7 R23.S6 R23.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 23 KT MM.TS MM.K2g R23.S6 R23.S5 R23.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 23 KT MM.TS MM.K2g R23.S5 R23.S4 R23.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 23 KT MM.TS MM.K2g R23.S4 R23.S3 R23.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 23 KT MM.TS MM.K2g R23.S3 R23.S2 R23.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 23 KT MM.TS MM.K2g R23.S2 R23.S1 R23.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 23 KT MM.TS MM.K2g R23.S1 R23.S0 R23.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_23 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 23 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R23.S0.eO) :=
  mid2_no13 (q := 23) (by decide)
    (S := fun r => match r with | 0 => R23.S0 | 1 => R23.S1 | 2 => R23.S2 | 3 => R23.S3 | 4 => R23.S4 | 5 => R23.S5 | 6 => R23.S6 | 7 => R23.S7 | 8 => R23.S8 | 9 => R23.S9 | 10 => R23.S10 | 11 => R23.S11 | _ => R23.S12)
    (P := fun r => match r with | 0 => R23.P0 | 1 => R23.P1 | 2 => R23.P2 | 3 => R23.P3 | 4 => R23.P4 | 5 => R23.P5 | 6 => R23.P6 | 7 => R23.P7 | 8 => R23.P8 | 9 => R23.P9 | 10 => R23.P10 | _ => R23.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 23)
    start23
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R23.chk0, R23.chk1, R23.chk2, R23.chk3, R23.chk4, R23.chk5, R23.chk6, R23.chk7, R23.chk8, R23.chk9, R23.chk10, R23.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M23

namespace M24
genNo13 24
theorem h10 : bM_O 24 KT MM.TS MM.K2g R24.S11 R24.S10 R24.P10 (zero3 24) O10 = true := by decide +kernel
theorem h9 : bM_O 24 KT MM.TS MM.K2g R24.S10 R24.S9 R24.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 24 KT MM.TS MM.K2g R24.S9 R24.S8 R24.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 24 KT MM.TS MM.K2g R24.S8 R24.S7 R24.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 24 KT MM.TS MM.K2g R24.S7 R24.S6 R24.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 24 KT MM.TS MM.K2g R24.S6 R24.S5 R24.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 24 KT MM.TS MM.K2g R24.S5 R24.S4 R24.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 24 KT MM.TS MM.K2g R24.S4 R24.S3 R24.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 24 KT MM.TS MM.K2g R24.S3 R24.S2 R24.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 24 KT MM.TS MM.K2g R24.S2 R24.S1 R24.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 24 KT MM.TS MM.K2g R24.S1 R24.S0 R24.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_24 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 24 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R24.S0.eO) :=
  mid2_no13 (q := 24) (by decide)
    (S := fun r => match r with | 0 => R24.S0 | 1 => R24.S1 | 2 => R24.S2 | 3 => R24.S3 | 4 => R24.S4 | 5 => R24.S5 | 6 => R24.S6 | 7 => R24.S7 | 8 => R24.S8 | 9 => R24.S9 | 10 => R24.S10 | 11 => R24.S11 | _ => R24.S12)
    (P := fun r => match r with | 0 => R24.P0 | 1 => R24.P1 | 2 => R24.P2 | 3 => R24.P3 | 4 => R24.P4 | 5 => R24.P5 | 6 => R24.P6 | 7 => R24.P7 | 8 => R24.P8 | 9 => R24.P9 | 10 => R24.P10 | _ => R24.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 24)
    start24
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R24.chk0, R24.chk1, R24.chk2, R24.chk3, R24.chk4, R24.chk5, R24.chk6, R24.chk7, R24.chk8, R24.chk9, R24.chk10, R24.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M24

namespace M25
genNo13 25
theorem h10 : bM_O 25 KT MM.TS MM.K2g R25.S11 R25.S10 R25.P10 (zero3 25) O10 = true := by decide +kernel
theorem h9 : bM_O 25 KT MM.TS MM.K2g R25.S10 R25.S9 R25.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 25 KT MM.TS MM.K2g R25.S9 R25.S8 R25.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 25 KT MM.TS MM.K2g R25.S8 R25.S7 R25.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 25 KT MM.TS MM.K2g R25.S7 R25.S6 R25.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 25 KT MM.TS MM.K2g R25.S6 R25.S5 R25.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 25 KT MM.TS MM.K2g R25.S5 R25.S4 R25.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 25 KT MM.TS MM.K2g R25.S4 R25.S3 R25.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 25 KT MM.TS MM.K2g R25.S3 R25.S2 R25.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 25 KT MM.TS MM.K2g R25.S2 R25.S1 R25.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 25 KT MM.TS MM.K2g R25.S1 R25.S0 R25.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_25 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 25 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R25.S0.eO) :=
  mid2_no13 (q := 25) (by decide)
    (S := fun r => match r with | 0 => R25.S0 | 1 => R25.S1 | 2 => R25.S2 | 3 => R25.S3 | 4 => R25.S4 | 5 => R25.S5 | 6 => R25.S6 | 7 => R25.S7 | 8 => R25.S8 | 9 => R25.S9 | 10 => R25.S10 | 11 => R25.S11 | _ => R25.S12)
    (P := fun r => match r with | 0 => R25.P0 | 1 => R25.P1 | 2 => R25.P2 | 3 => R25.P3 | 4 => R25.P4 | 5 => R25.P5 | 6 => R25.P6 | 7 => R25.P7 | 8 => R25.P8 | 9 => R25.P9 | 10 => R25.P10 | _ => R25.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 25)
    start25
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R25.chk0, R25.chk1, R25.chk2, R25.chk3, R25.chk4, R25.chk5, R25.chk6, R25.chk7, R25.chk8, R25.chk9, R25.chk10, R25.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M25

namespace M26
genNo13 26
theorem h10 : bM_O 26 KT MM.TS MM.K2g R26.S11 R26.S10 R26.P10 (zero3 26) O10 = true := by decide +kernel
theorem h9 : bM_O 26 KT MM.TS MM.K2g R26.S10 R26.S9 R26.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 26 KT MM.TS MM.K2g R26.S9 R26.S8 R26.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 26 KT MM.TS MM.K2g R26.S8 R26.S7 R26.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 26 KT MM.TS MM.K2g R26.S7 R26.S6 R26.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 26 KT MM.TS MM.K2g R26.S6 R26.S5 R26.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 26 KT MM.TS MM.K2g R26.S5 R26.S4 R26.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 26 KT MM.TS MM.K2g R26.S4 R26.S3 R26.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 26 KT MM.TS MM.K2g R26.S3 R26.S2 R26.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 26 KT MM.TS MM.K2g R26.S2 R26.S1 R26.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 26 KT MM.TS MM.K2g R26.S1 R26.S0 R26.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_26 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 26 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R26.S0.eO) :=
  mid2_no13 (q := 26) (by decide)
    (S := fun r => match r with | 0 => R26.S0 | 1 => R26.S1 | 2 => R26.S2 | 3 => R26.S3 | 4 => R26.S4 | 5 => R26.S5 | 6 => R26.S6 | 7 => R26.S7 | 8 => R26.S8 | 9 => R26.S9 | 10 => R26.S10 | 11 => R26.S11 | _ => R26.S12)
    (P := fun r => match r with | 0 => R26.P0 | 1 => R26.P1 | 2 => R26.P2 | 3 => R26.P3 | 4 => R26.P4 | 5 => R26.P5 | 6 => R26.P6 | 7 => R26.P7 | 8 => R26.P8 | 9 => R26.P9 | 10 => R26.P10 | _ => R26.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 26)
    start26
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R26.chk0, R26.chk1, R26.chk2, R26.chk3, R26.chk4, R26.chk5, R26.chk6, R26.chk7, R26.chk8, R26.chk9, R26.chk10, R26.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M26

namespace M27
genNo13 27
theorem h10 : bM_O 27 KT MM.TS MM.K2g R27.S11 R27.S10 R27.P10 (zero3 27) O10 = true := by decide +kernel
theorem h9 : bM_O 27 KT MM.TS MM.K2g R27.S10 R27.S9 R27.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 27 KT MM.TS MM.K2g R27.S9 R27.S8 R27.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 27 KT MM.TS MM.K2g R27.S8 R27.S7 R27.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 27 KT MM.TS MM.K2g R27.S7 R27.S6 R27.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 27 KT MM.TS MM.K2g R27.S6 R27.S5 R27.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 27 KT MM.TS MM.K2g R27.S5 R27.S4 R27.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 27 KT MM.TS MM.K2g R27.S4 R27.S3 R27.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 27 KT MM.TS MM.K2g R27.S3 R27.S2 R27.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 27 KT MM.TS MM.K2g R27.S2 R27.S1 R27.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 27 KT MM.TS MM.K2g R27.S1 R27.S0 R27.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_27 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 27 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R27.S0.eO) :=
  mid2_no13 (q := 27) (by decide)
    (S := fun r => match r with | 0 => R27.S0 | 1 => R27.S1 | 2 => R27.S2 | 3 => R27.S3 | 4 => R27.S4 | 5 => R27.S5 | 6 => R27.S6 | 7 => R27.S7 | 8 => R27.S8 | 9 => R27.S9 | 10 => R27.S10 | 11 => R27.S11 | _ => R27.S12)
    (P := fun r => match r with | 0 => R27.P0 | 1 => R27.P1 | 2 => R27.P2 | 3 => R27.P3 | 4 => R27.P4 | 5 => R27.P5 | 6 => R27.P6 | 7 => R27.P7 | 8 => R27.P8 | 9 => R27.P9 | 10 => R27.P10 | _ => R27.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 27)
    start27
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R27.chk0, R27.chk1, R27.chk2, R27.chk3, R27.chk4, R27.chk5, R27.chk6, R27.chk7, R27.chk8, R27.chk9, R27.chk10, R27.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M27

namespace M28
genNo13 28
theorem h10 : bM_O 28 KT MM.TS MM.K2g R28.S11 R28.S10 R28.P10 (zero3 28) O10 = true := by decide +kernel
theorem h9 : bM_O 28 KT MM.TS MM.K2g R28.S10 R28.S9 R28.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 28 KT MM.TS MM.K2g R28.S9 R28.S8 R28.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 28 KT MM.TS MM.K2g R28.S8 R28.S7 R28.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 28 KT MM.TS MM.K2g R28.S7 R28.S6 R28.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 28 KT MM.TS MM.K2g R28.S6 R28.S5 R28.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 28 KT MM.TS MM.K2g R28.S5 R28.S4 R28.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 28 KT MM.TS MM.K2g R28.S4 R28.S3 R28.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 28 KT MM.TS MM.K2g R28.S3 R28.S2 R28.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 28 KT MM.TS MM.K2g R28.S2 R28.S1 R28.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 28 KT MM.TS MM.K2g R28.S1 R28.S0 R28.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_28 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 28 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R28.S0.eO) :=
  mid2_no13 (q := 28) (by decide)
    (S := fun r => match r with | 0 => R28.S0 | 1 => R28.S1 | 2 => R28.S2 | 3 => R28.S3 | 4 => R28.S4 | 5 => R28.S5 | 6 => R28.S6 | 7 => R28.S7 | 8 => R28.S8 | 9 => R28.S9 | 10 => R28.S10 | 11 => R28.S11 | _ => R28.S12)
    (P := fun r => match r with | 0 => R28.P0 | 1 => R28.P1 | 2 => R28.P2 | 3 => R28.P3 | 4 => R28.P4 | 5 => R28.P5 | 6 => R28.P6 | 7 => R28.P7 | 8 => R28.P8 | 9 => R28.P9 | 10 => R28.P10 | _ => R28.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 28)
    start28
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R28.chk0, R28.chk1, R28.chk2, R28.chk3, R28.chk4, R28.chk5, R28.chk6, R28.chk7, R28.chk8, R28.chk9, R28.chk10, R28.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M28

/-- Round-13-stripped `O` table at round 2 (`q = 13..28`). -/
noncomputable def O_no13 : ℕ → P512S.T3
  | 13 => M13.O0 | 14 => M14.O0 | 15 => M15.O0 | 16 => M16.O0
  | 17 => M17.O0 | 18 => M18.O0 | 19 => M19.O0 | 20 => M20.O0
  | 21 => M21.O0 | 22 => M22.O0 | 23 => M23.O0 | 24 => M24.O0
  | 25 => M25.O0 | 26 => M26.O0 | 27 => M27.O0 | 28 => M28.O0
  | q  => (S2 q).O

/-- Modified round-2 state: `V := (S2 q).O` (drops `s'=s` diagonal) and `O := O_no13 q` (drops round-13 split). -/
noncomputable def S_mod (q : ℕ) : P512S.St :=
  { S2 q with V := (S2 q).O, eV := (S2 q).eO, O := O_no13 q, eO := (S2 q).eO }

noncomputable def S_mod13 : P512S.St := S_mod 13
noncomputable def S_mod14 : P512S.St := S_mod 14
noncomputable def S_mod15 : P512S.St := S_mod 15
noncomputable def S_mod16 : P512S.St := S_mod 16
noncomputable def S_mod17 : P512S.St := S_mod 17
noncomputable def S_mod18 : P512S.St := S_mod 18
noncomputable def S_mod19 : P512S.St := S_mod 19
noncomputable def S_mod20 : P512S.St := S_mod 20
noncomputable def S_mod21 : P512S.St := S_mod 21
noncomputable def S_mod22 : P512S.St := S_mod 22
noncomputable def S_mod23 : P512S.St := S_mod 23
noncomputable def S_mod24 : P512S.St := S_mod 24
noncomputable def S_mod25 : P512S.St := S_mod 25
noncomputable def S_mod26 : P512S.St := S_mod 26
noncomputable def S_mod27 : P512S.St := S_mod 27
noncomputable def S_mod28 : P512S.St := S_mod 28

theorem mid2_no13_all {q : ℕ} (h13 : 13 ≤ q) (hq : q ≤ 28) :
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = q →
      P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ (O_no13 q) (S2 q).eO) := by
  interval_cases q
  exacts [M13.mid2_no13_13, M14.mid2_no13_14, M15.mid2_no13_15, M16.mid2_no13_16,
          M17.mid2_no13_17, M18.mid2_no13_18, M19.mid2_no13_19, M20.mid2_no13_20,
          M21.mid2_no13_21, M22.mid2_no13_22, M23.mid2_no13_23, M24.mid2_no13_24,
          M25.mid2_no13_25, M26.mid2_no13_26, M27.mid2_no13_27, M28.mid2_no13_28]

end PWS
