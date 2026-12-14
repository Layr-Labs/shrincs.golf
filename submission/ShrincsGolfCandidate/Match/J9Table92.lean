import ShrincsGolfCandidate.Match.J9Bill
set_option Elab.async false

/-! Salt-92 J9 windows, in budget order. Each scalar is a separate kernel check.
The table starts at one keygen plus one signing call. -/
namespace ShrincsGolfCandidate.J9.Salt92

open S2769.Security (tableFacts ofQ_mono)
open KeyW.Security (Q_MIN)

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

/-- Window.Numeric adds the baseline firewall allowance. Include only the
difference here so that the comparison charges the row's entire firewall once. -/
def base (c : Match92.Certified) : ℚ :=
  @Match92.Bs c.data + @Match92.fire c.data - CodeW.Sheet.fire

private theorem row_facts {w : Window} (c : Match92.Certified) (hc : w.cap = c.data.cap)
    (n : w.Numeric (base c)) :
    w.Valid ∧ w.MaxFacts ∧ 3 * Match2769.c ≤ 5 * w.tapeRate ∧ w.Closes := by
  let _ : Match92.Data := c.data
  let _ : Match92.Checks := c.checks
  have hf := Win92.Fire.fireFact_of tableFacts.mean tableFacts.far
  have hb := n.max_bound
  rw [base, sub_add_cancel] at hb
  refine ⟨n.toValid, ⟨?_, ?_⟩, n.weak_bound, n.closing⟩
  · intro S P hk hs
    rw [hc]
    exact (Win92.Cen.strong_value_proof tableFacts hf S P hk hs).trans (ofQ_mono hb)
  · intro S P hk hs
    rw [hc]
    exact Win92.Cen.weak_value tableFacts hf hk hs

def rowG : Window where
  lo := 761376
  hi := 2030738984965797987745792
  cap := 1024
  k := 1
  order := 6
  excess := 51295010423 / 170141183460469231731687303715884105728000000000000
  theta := 961548 / 2 ^ 68

namespace rowG

theorem lo_pos : 0 < rowG.lo := by decide +kernel
theorem hi_le : rowG.hi ≤ 2 ^ 127 := by decide +kernel
theorem order_pos : 0 < rowG.order := by decide +kernel
theorem hazard_nonneg : 0 ≤ rowG.hazard := by decide +kernel
theorem hazard_le : rowG.hazard ≤ 1 / 2 := by decide +kernel
theorem y_le : rowG.y ≤ 1 := by decide +kernel
theorem theta_pos : 0 < rowG.theta := by decide +kernel
theorem tail : (rowG.hi * saltRate) * (1 / 2 ^ rowG.k) -
    ((rowG.cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ rowG.k) / (1 + 1 / 2 ^ rowG.k)) ≤ -255 := by decide +kernel
theorem max_bound : base Match92.G.cert + CodeW.Sheet.fire ≤
    Match2769.c + rowG.excess := by decide +kernel
theorem weak_bound : 3 * Match2769.c ≤ 5 * rowG.tapeRate := by decide +kernel
theorem closing : bias * (rowG.slope + residual / rowG.lo) + floorQ / rowG.lo ≤
    1 / 2 ^ 127 := by decide +kernel

theorem valid : rowG.Valid :=
  ⟨lo_pos, hi_le, order_pos, hazard_nonneg, hazard_le, y_le, theta_pos, tail⟩

end rowG

theorem numericG : rowG.Numeric (base Match92.G.cert) :=
  ⟨rowG.valid, rowG.max_bound, rowG.weak_bound, rowG.closing⟩

def rowH : Window where
  lo := 2030738984965797987745792
  hi := 1511677975592091435192798707978338304
  cap := 611382492
  k := 11
  order := 6
  excess := 51729734377 / 170141183460469231731687303715884105728000000000000
  theta := 808563 / 2 ^ 113

namespace rowH

theorem lo_pos : 0 < rowH.lo := by decide +kernel
theorem hi_le : rowH.hi ≤ 2 ^ 127 := by decide +kernel
theorem order_pos : 0 < rowH.order := by decide +kernel
theorem hazard_nonneg : 0 ≤ rowH.hazard := by decide +kernel
theorem hazard_le : rowH.hazard ≤ 1 / 2 := by decide +kernel
theorem y_le : rowH.y ≤ 1 := by decide +kernel
theorem theta_pos : 0 < rowH.theta := by decide +kernel
theorem tail : (rowH.hi * saltRate) * (1 / 2 ^ rowH.k) -
    ((rowH.cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ rowH.k) / (1 + 1 / 2 ^ rowH.k)) ≤ -255 := by decide +kernel
theorem max_bound : base Match92.H.cert + CodeW.Sheet.fire ≤
    Match2769.c + rowH.excess := by decide +kernel
theorem weak_bound : 3 * Match2769.c ≤ 5 * rowH.tapeRate := by decide +kernel
theorem closing : bias * (rowH.slope + residual / rowH.lo) + floorQ / rowH.lo ≤
    1 / 2 ^ 127 := by decide +kernel

theorem valid : rowH.Valid :=
  ⟨lo_pos, hi_le, order_pos, hazard_nonneg, hazard_le, y_le, theta_pos, tail⟩

end rowH

theorem numericH : rowH.Numeric (base Match92.H.cert) :=
  ⟨rowH.valid, rowH.max_bound, rowH.weak_bound, rowH.closing⟩

def rowI : Window where
  lo := 1511677975592091435192798707978338304
  hi := 5087714488481062567801685307207712768
  cap := 2056437386
  k := 11
  order := 6
  excess := 52790080741 / 170141183460469231731687303715884105728000000000000
  theta := 571740 / 2 ^ 133

namespace rowI

theorem lo_pos : 0 < rowI.lo := by decide +kernel
theorem hi_le : rowI.hi ≤ 2 ^ 127 := by decide +kernel
theorem order_pos : 0 < rowI.order := by decide +kernel
theorem hazard_nonneg : 0 ≤ rowI.hazard := by decide +kernel
theorem hazard_le : rowI.hazard ≤ 1 / 2 := by decide +kernel
theorem y_le : rowI.y ≤ 1 := by decide +kernel
theorem theta_pos : 0 < rowI.theta := by decide +kernel
theorem tail : (rowI.hi * saltRate) * (1 / 2 ^ rowI.k) -
    ((rowI.cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ rowI.k) / (1 + 1 / 2 ^ rowI.k)) ≤ -255 := by decide +kernel
theorem max_bound : base Match92.I.cert + CodeW.Sheet.fire ≤
    Match2769.c + rowI.excess := by decide +kernel
theorem weak_bound : 3 * Match2769.c ≤ 5 * rowI.tapeRate := by decide +kernel
theorem closing : bias * (rowI.slope + residual / rowI.lo) + floorQ / rowI.lo ≤
    1 / 2 ^ 127 := by decide +kernel

theorem valid : rowI.Valid :=
  ⟨lo_pos, hi_le, order_pos, hazard_nonneg, hazard_le, y_le, theta_pos, tail⟩

end rowI

theorem numericI : rowI.Numeric (base Match92.I.cert) :=
  ⟨rowI.valid, rowI.max_bound, rowI.weak_bound, rowI.closing⟩

def rowJ : Window where
  lo := 5087714488481062567801685307207712768
  hi := 13199888099348824952698892799547801600
  cap := 5333738689
  k := 12
  order := 6
  excess := 55370554949 / 170141183460469231731687303715884105728000000000000
  theta := 808563 / 2 ^ 135

namespace rowJ

theorem lo_pos : 0 < rowJ.lo := by decide +kernel
theorem hi_le : rowJ.hi ≤ 2 ^ 127 := by decide +kernel
theorem order_pos : 0 < rowJ.order := by decide +kernel
theorem hazard_nonneg : 0 ≤ rowJ.hazard := by decide +kernel
theorem hazard_le : rowJ.hazard ≤ 1 / 2 := by decide +kernel
theorem y_le : rowJ.y ≤ 1 := by decide +kernel
theorem theta_pos : 0 < rowJ.theta := by decide +kernel
theorem tail : (rowJ.hi * saltRate) * (1 / 2 ^ rowJ.k) -
    ((rowJ.cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ rowJ.k) / (1 + 1 / 2 ^ rowJ.k)) ≤ -255 := by decide +kernel
theorem max_bound : base Match92.J.cert + CodeW.Sheet.fire ≤
    Match2769.c + rowJ.excess := by decide +kernel
theorem weak_bound : 3 * Match2769.c ≤ 5 * rowJ.tapeRate := by decide +kernel
theorem closing : bias * (rowJ.slope + residual / rowJ.lo) + floorQ / rowJ.lo ≤
    1 / 2 ^ 127 := by decide +kernel

theorem valid : rowJ.Valid :=
  ⟨lo_pos, hi_le, order_pos, hazard_nonneg, hazard_le, y_le, theta_pos, tail⟩

end rowJ

theorem numericJ : rowJ.Numeric (base Match92.J.cert) :=
  ⟨rowJ.valid, rowJ.max_bound, rowJ.weak_bound, rowJ.closing⟩

def rowK : Window where
  lo := 13199888099348824952698892799547801600
  hi := 30068153070658544854658775960940183552
  cap := 12148001999
  k := 13
  order := 6
  excess := 15390719931 / 42535295865117307932921825928971026432000000000000
  theta := 679917 / 2 ^ 136

namespace rowK

theorem lo_pos : 0 < rowK.lo := by decide +kernel
theorem hi_le : rowK.hi ≤ 2 ^ 127 := by decide +kernel
theorem order_pos : 0 < rowK.order := by decide +kernel
theorem hazard_nonneg : 0 ≤ rowK.hazard := by decide +kernel
theorem hazard_le : rowK.hazard ≤ 1 / 2 := by decide +kernel
theorem y_le : rowK.y ≤ 1 := by decide +kernel
theorem theta_pos : 0 < rowK.theta := by decide +kernel
theorem tail : (rowK.hi * saltRate) * (1 / 2 ^ rowK.k) -
    ((rowK.cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ rowK.k) / (1 + 1 / 2 ^ rowK.k)) ≤ -255 := by decide +kernel
theorem max_bound : base Match92.K.cert + CodeW.Sheet.fire ≤
    Match2769.c + rowK.excess := by decide +kernel
theorem weak_bound : 3 * Match2769.c ≤ 5 * rowK.tapeRate := by decide +kernel
theorem closing : bias * (rowK.slope + residual / rowK.lo) + floorQ / rowK.lo ≤
    1 / 2 ^ 127 := by decide +kernel

theorem valid : rowK.Valid :=
  ⟨lo_pos, hi_le, order_pos, hazard_nonneg, hazard_le, y_le, theta_pos, tail⟩

end rowK

theorem numericK : rowK.Numeric (base Match92.K.cert) :=
  ⟨rowK.valid, rowK.max_bound, rowK.weak_bound, rowK.closing⟩

def rowL : Window where
  lo := 30068153070658544854658775960940183552
  hi := 57591457513974214779578659706083737600
  cap := 23265933138
  k := 13
  order := 6
  excess := 74328235761 / 170141183460469231731687303715884105728000000000000
  theta := 679917 / 2 ^ 137

namespace rowL

theorem lo_pos : 0 < rowL.lo := by decide +kernel
theorem hi_le : rowL.hi ≤ 2 ^ 127 := by decide +kernel
theorem order_pos : 0 < rowL.order := by decide +kernel
theorem hazard_nonneg : 0 ≤ rowL.hazard := by decide +kernel
theorem hazard_le : rowL.hazard ≤ 1 / 2 := by decide +kernel
theorem y_le : rowL.y ≤ 1 := by decide +kernel
theorem theta_pos : 0 < rowL.theta := by decide +kernel
theorem tail : (rowL.hi * saltRate) * (1 / 2 ^ rowL.k) -
    ((rowL.cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ rowL.k) / (1 + 1 / 2 ^ rowL.k)) ≤ -255 := by decide +kernel
theorem max_bound : base Match92.L.cert + CodeW.Sheet.fire ≤
    Match2769.c + rowL.excess := by decide +kernel
theorem weak_bound : 3 * Match2769.c ≤ 5 * rowL.tapeRate := by decide +kernel
theorem closing : bias * (rowL.slope + residual / rowL.lo) + floorQ / rowL.lo ≤
    1 / 2 ^ 127 := by decide +kernel

theorem valid : rowL.Valid :=
  ⟨lo_pos, hi_le, order_pos, hazard_nonneg, hazard_le, y_le, theta_pos, tail⟩

end rowL

theorem numericL : rowL.Numeric (base Match92.L.cert) :=
  ⟨rowL.valid, rowL.max_bound, rowL.weak_bound, rowL.closing⟩

def rowM : Window where
  lo := 57591457513974214779578659706083737600
  hi := 96861166418395742211015494077505339392
  cap := 39128479546
  k := 14
  order := 6
  excess := 99285939033 / 170141183460469231731687303715884105728000000000000
  theta := 881744 / 2 ^ 138

namespace rowM

theorem lo_pos : 0 < rowM.lo := by decide +kernel
theorem hi_le : rowM.hi ≤ 2 ^ 127 := by decide +kernel
theorem order_pos : 0 < rowM.order := by decide +kernel
theorem hazard_nonneg : 0 ≤ rowM.hazard := by decide +kernel
theorem hazard_le : rowM.hazard ≤ 1 / 2 := by decide +kernel
theorem y_le : rowM.y ≤ 1 := by decide +kernel
theorem theta_pos : 0 < rowM.theta := by decide +kernel
theorem tail : (rowM.hi * saltRate) * (1 / 2 ^ rowM.k) -
    ((rowM.cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ rowM.k) / (1 + 1 / 2 ^ rowM.k)) ≤ -255 := by decide +kernel
theorem max_bound : base Match92.M.cert + CodeW.Sheet.fire ≤
    Match2769.c + rowM.excess := by decide +kernel
theorem weak_bound : 3 * Match2769.c ≤ 5 * rowM.tapeRate := by decide +kernel
theorem closing : bias * (rowM.slope + residual / rowM.lo) + floorQ / rowM.lo ≤
    1 / 2 ^ 127 := by decide +kernel

theorem valid : rowM.Valid :=
  ⟨lo_pos, hi_le, order_pos, hazard_nonneg, hazard_le, y_le, theta_pos, tail⟩

end rowM

theorem numericM : rowM.Numeric (base Match92.M.cert) :=
  ⟨rowM.valid, rowM.max_bound, rowM.weak_bound, rowM.closing⟩

def rowN : Window where
  lo := 96861166418395742211015494077505339392
  hi := 136986659852075111727360397556559380480
  cap := 55336026449
  k := 14
  order := 6
  excess := 67416515467 / 85070591730234615865843651857942052864000000000000
  theta := 741455 / 2 ^ 138

namespace rowN

theorem lo_pos : 0 < rowN.lo := by decide +kernel
theorem hi_le : rowN.hi ≤ 2 ^ 127 := by decide +kernel
theorem order_pos : 0 < rowN.order := by decide +kernel
theorem hazard_nonneg : 0 ≤ rowN.hazard := by decide +kernel
theorem hazard_le : rowN.hazard ≤ 1 / 2 := by decide +kernel
theorem y_le : rowN.y ≤ 1 := by decide +kernel
theorem theta_pos : 0 < rowN.theta := by decide +kernel
theorem tail : (rowN.hi * saltRate) * (1 / 2 ^ rowN.k) -
    ((rowN.cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ rowN.k) / (1 + 1 / 2 ^ rowN.k)) ≤ -255 := by decide +kernel
theorem max_bound : base Match92.N.cert + CodeW.Sheet.fire ≤
    Match2769.c + rowN.excess := by decide +kernel
theorem weak_bound : 3 * Match2769.c ≤ 5 * rowN.tapeRate := by decide +kernel
theorem closing : bias * (rowN.slope + residual / rowN.lo) + floorQ / rowN.lo ≤
    1 / 2 ^ 127 := by decide +kernel

theorem valid : rowN.Valid :=
  ⟨lo_pos, hi_le, order_pos, hazard_nonneg, hazard_le, y_le, theta_pos, tail⟩

end rowN

theorem numericN : rowN.Numeric (base Match92.N.cert) :=
  ⟨rowN.valid, rowN.max_bound, rowN.weak_bound, rowN.closing⟩

def rowO : Window where
  lo := 136986659852075111727360397556559380480
  hi := 170141183460469231731687303715884105728
  cap := 71761947897
  k := 5
  order := 6
  excess := 2870874853 / 2658455991569831745807614120560689152000000000000
  theta := 679917 / 2 ^ 138

namespace rowO

theorem lo_pos : 0 < rowO.lo := by decide +kernel
theorem hi_le : rowO.hi ≤ 2 ^ 127 := by decide +kernel
theorem order_pos : 0 < rowO.order := by decide +kernel
theorem hazard_nonneg : 0 ≤ rowO.hazard := by decide +kernel
theorem hazard_le : rowO.hazard ≤ 1 / 2 := by decide +kernel
theorem y_le : rowO.y ≤ 1 := by decide +kernel
theorem theta_pos : 0 < rowO.theta := by decide +kernel
theorem tail : (rowO.hi * saltRate) * (1 / 2 ^ rowO.k) -
    ((rowO.cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ rowO.k) / (1 + 1 / 2 ^ rowO.k)) ≤ -255 := by decide +kernel
theorem max_bound : base Match92.O.cert + CodeW.Sheet.fire ≤
    Match2769.c + rowO.excess := by decide +kernel
theorem weak_bound : 3 * Match2769.c ≤ 5 * rowO.tapeRate := by decide +kernel
theorem closing : bias * (rowO.slope + residual / rowO.lo) + floorQ / rowO.lo ≤
    1 / 2 ^ 127 := by decide +kernel

theorem valid : rowO.Valid :=
  ⟨lo_pos, hi_le, order_pos, hazard_nonneg, hazard_le, y_le, theta_pos, tail⟩

end rowO

theorem numericO : rowO.Numeric (base Match92.O.cert) :=
  ⟨rowO.valid, rowO.max_bound, rowO.weak_bound, rowO.closing⟩

def windows := [rowG, rowH, rowI, rowJ, rowK, rowL, rowM, rowN, rowO]

theorem windows_cover (Q : ℕ) (hl : Q_MIN ≤ Q) (hh : Q ≤ 2 ^ 127) :
    ∃ w ∈ windows, w.lo ≤ Q ∧ Q ≤ w.hi := by
  by_cases hG : Q ≤ rowG.hi
  · exact ⟨rowG, by simp [windows], hl, hG⟩
  by_cases hH : Q ≤ rowH.hi
  · exact ⟨rowH, by simp [windows], Nat.le_of_not_ge hG, hH⟩
  by_cases hI : Q ≤ rowI.hi
  · exact ⟨rowI, by simp [windows], Nat.le_of_not_ge hH, hI⟩
  by_cases hJ : Q ≤ rowJ.hi
  · exact ⟨rowJ, by simp [windows], Nat.le_of_not_ge hI, hJ⟩
  by_cases hK : Q ≤ rowK.hi
  · exact ⟨rowK, by simp [windows], Nat.le_of_not_ge hJ, hK⟩
  by_cases hL : Q ≤ rowL.hi
  · exact ⟨rowL, by simp [windows], Nat.le_of_not_ge hK, hL⟩
  by_cases hM : Q ≤ rowM.hi
  · exact ⟨rowM, by simp [windows], Nat.le_of_not_ge hL, hM⟩
  by_cases hN : Q ≤ rowN.hi
  · exact ⟨rowN, by simp [windows], Nat.le_of_not_ge hM, hN⟩
  exact ⟨rowO, by simp [windows], Nat.le_of_not_ge hN, hh⟩

theorem winBillJ8_of_windows : J8.WinBillJ8 (capOf windows) := by
  apply winBillJ8_of_window_facts windows windows_cover
  intro w hw
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_facts Match92.G.cert rfl numericG
  · exact row_facts Match92.H.cert rfl numericH
  · exact row_facts Match92.I.cert rfl numericI
  · exact row_facts Match92.J.cert rfl numericJ
  · exact row_facts Match92.K.cert rfl numericK
  · exact row_facts Match92.L.cert rfl numericL
  · exact row_facts Match92.M.cert rfl numericM
  · exact row_facts Match92.N.cert rfl numericN
  · exact row_facts Match92.O.cert rfl numericO

end ShrincsGolfCandidate.J9.Salt92

namespace ShrincsGolfCandidate.J9

theorem winBillJ9 : J8.WinBillJ8 (capOf Salt92.windows) :=
  Salt92.winBillJ8_of_windows

end ShrincsGolfCandidate.J9
