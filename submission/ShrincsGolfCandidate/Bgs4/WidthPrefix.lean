import ShrincsGolfCandidate.Bgs4.WidthPublic
namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme
open WidthBits
set_option exponentiation.threshold 30000
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

theorem scatter_prefix (m r : List Bool) (n i : Nat) (hi : i < m.length) :
    (scatter (m++r) n).testBit i = (scatter m n).testBit i := by
  induction m generalizing n i with
  | nil => cases hi
  | cons b bs ih =>
    cases i with
    | zero =>
      cases b <;> simp only [List.cons_append, scatter,Nat.testBit_zero]
      all_goals apply congrArg (fun k : Nat => decide (k=1));omega
    | succ i =>
      have hk : i < bs.length := Nat.lt_of_succ_lt_succ hi
      cases b
      · simp only [List.cons_append,scatter,Nat.testBit_add_one]
        rw [show (n%2+2*scatter (bs++r) (n/2))/2 = scatter (bs++r) (n/2) by omega,
            show (n%2+2*scatter bs (n/2))/2 = scatter bs (n/2) by omega]
        exact ih _ i hk
      · simp only [List.cons_append,scatter,Nat.testBit_add_one,Nat.mul_div_cancel_left _ (by decide : 0<2)]
        exact ih _ i hk

theorem raw_words (s : WidthWire.Short) (m : List Bool) :
    WidthWire.expand m s = (WidthCounter.longTail (WidthCounter.decoded (WidthWire.short s).2.2) ++
       BitVec.ofNat 184 (scatter m (WidthWire.short s).2.1.toNat)) ++ (WidthWire.short s).1 := rfl

private theorem expanded_bit (s : WidthWire.Short) (m : List Bool) (j : Nat) :
    (WidthWire.expand m s).getLsbD j =
      if j < 23680 then (WidthWire.short s).1.getLsbD j
      else if j-23680 < 184 then
        (BitVec.ofNat 184 (scatter m (WidthWire.short s).2.1.toNat)).getLsbD (j-23680)
      else (WidthCounter.longTail (WidthCounter.decoded (WidthWire.short s).2.2)).getLsbD (j-23680-184) := by
  let hi : BitVec 120 := WidthCounter.longTail (WidthCounter.decoded (WidthWire.short s).2.2)
  let mid : BitVec 184 := BitVec.ofNat 184 (scatter m (WidthWire.short s).2.1.toNat)
  let lo : BitVec 23680 := (WidthWire.short s).1
  change ((hi ++ mid) ++ lo).getLsbD j =
    if j<23680 then lo.getLsbD j else if j-23680<184 then mid.getLsbD (j-23680) else hi.getLsbD (j-23680-184)
  generalize hi=high
  generalize mid=middle
  generalize lo=low
  rw [BitVec.getLsbD_append (x:=high++middle) (y:=low),BitVec.getLsbD_append (x:=high) (y:=middle)]

theorem outer_bit (s : WidthWire.Short) (m n : List Bool) (j : Nat)
    (hj : j < 23680 ∨ 23864 ≤ j) :
    (WidthWire.expand m s).getLsbD j = (WidthWire.expand n s).getLsbD j := by
  rw [expanded_bit s m j,expanded_bit s n j]
  rcases hj with hj | hj
  · rw [if_pos hj,if_pos hj]
  · simp only [if_neg (show ¬j<23680 by omega),if_neg (show ¬j-23680<184 by omega)]

theorem outer_word (s : WidthWire.Short) (m n : List Bool) (j w : Nat)
    (hj : j+w ≤ 23680 ∨ 23864 ≤ j) :
    (WidthWire.expand m s).extractLsb' j w = (WidthWire.expand n s).extractLsb' j w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  apply outer_bit;omega

theorem r_stable (s : WidthWire.Short) (m n : List Bool) : (parsed m s).r = (parsed n s).r :=
  outer_word s m n 0 128 (by decide)

theorem f_stable (s : WidthWire.Short) (m n : List Bool) : (parsed m s).ctrFts = (parsed n s).ctrFts :=
  outer_word s m n 23864 26 (by decide)

theorem ht_stable (s : WidthWire.Short) (m n : List Bool) : (parsed m s).ctrsHt = (parsed n s).ctrsHt := by
  funext i
  fin_cases i
  · exact congrArg (BitVec.setWidth 24) (outer_word s m n 23890 23 (by decide))
  · exact congrArg (BitVec.setWidth 24) (outer_word s m n 23913 23 (by decide))
  · exact outer_word s m n 23936 24 (by decide)
  · exact outer_word s m n 23960 24 (by decide)

theorem node_stable (s : WidthWire.Short) (m r : List Bool) (i : Fin TOTAL_NODES) (hi : i.val<m.length) :
    (parsed (m++r) s).nodes i = (parsed m s).nodes i := by
  apply congrArg₂ mkNode
  · apply outer_word
    left; have := i.isLt; unfold TOTAL_NODES at this; omega
  · change (WidthWire.expand (m++r) s).getLsbD (23680+i.val) = (WidthWire.expand m s).getLsbD (23680+i.val)
    have hb : i.val < 184 := i.isLt
    simp only [expanded_bit,show ¬ (23680+i.val<23680) by omega,↓reduceIte,
      Nat.add_sub_cancel_left,hb,BitVec.getLsbD_ofNat,decide_true,Bool.true_and,scatter_prefix _ r _ _ hi]

private theorem slice_pointwise (p q : Fin TOTAL_NODES → Node) (a n : Nat)
    (hp : ∀ i : Fin TOTAL_NODES, i.val<a+n → p i=q i) : sliceNodes p a n = sliceNodes q a n := by
  unfold sliceNodes
  apply List.map_congr_left; intro i hi
  have h := List.mem_range.mp hi
  split <;> first | exact hp _ (by dsimp; omega) | rfl

theorem slice_stable (s : WidthWire.Short) (m r : List Bool) (a n : Nat) (ha : a+n≤m.length) :
    sliceNodes (parsed (m++r) s).nodes a n = sliceNodes (parsed m s).nodes a n :=
  slice_pointwise _ _ a n fun i hi => node_stable s m r i (lt_of_lt_of_le hi ha)

end ShrincsGolfCandidate.Bgs4.WidthPublic
