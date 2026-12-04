import ShrincsGolfCandidate.V3.Compact2941.SignTailBits
namespace ShrincsGolfCandidate.V3.Compact2941.VerifyFieldBits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Wire
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

def tword (q : ShortParts) (i : Nat) := (SignMachine.tail q).extractLsb' (64*i) 64

private theorem eqWord (a b : Word) (yes : ∀ i : Fin 64, a.getLsbD i.val = b.getLsbD i.val) : a=b :=
  BitVec.eq_of_getLsbD_eq fun i hi => yes ⟨i,hi⟩

private theorem maskBits (n i : Nat) (hn : n≤64) :
    (BitVec.ofNat 64 (2^n-1)).getLsbD i = decide (i<n) := by
  have v : BitVec.ofNat 64 (2^n-1) = (BitVec.allOnes n).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_setWidth,BitVec.toNat_allOnes]
  rw [v,BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes]
  by_cases h : i<n
  · simp [h,show i<64 by omega]
  · simp [h]

private def bpart1 (q : ShortParts) (j : Nat) : Bool := if j < 8 then q.counters.l3.getLsbD j else q.counters.mixed.getLsbD (j-8)
private theorem bpart1_eq (q : ShortParts) (j : Nat) : (q.counters.mixed ++ q.counters.l3).getLsbD j=bpart1 q j := by
  exact BitVec.getLsbD_append (x:=q.counters.mixed) (y:=q.counters.l3) (i:=j)

private def bpart2 (q : ShortParts) (j : Nat) : Bool := if j < 8 then q.counters.l2.getLsbD j else bpart1 q (j-8)
private theorem bpart2_eq (q : ShortParts) (j : Nat) : ((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2).getLsbD j=bpart2 q j := by
  refine (BitVec.getLsbD_append (x:=(q.counters.mixed ++ q.counters.l3)) (y:=q.counters.l2) (i:=j)).trans ?_
  exact congrArg (fun b => if j<8 then q.counters.l2.getLsbD j else b) (bpart1_eq q (j-8))

private def bpart3 (q : ShortParts) (j : Nat) : Bool := if j < 8 then q.counters.l1.getLsbD j else bpart2 q (j-8)
private theorem bpart3_eq (q : ShortParts) (j : Nat) : (((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2) ++ q.counters.l1).getLsbD j=bpart3 q j := by
  refine (BitVec.getLsbD_append (x:=((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2)) (y:=q.counters.l1) (i:=j)).trans ?_
  exact congrArg (fun b => if j<8 then q.counters.l1.getLsbD j else b) (bpart2_eq q (j-8))

private def bpart4 (q : ShortParts) (j : Nat) : Bool := if j < 8 then q.counters.l0.getLsbD j else bpart3 q (j-8)
private theorem bpart4_eq (q : ShortParts) (j : Nat) : ((((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2) ++ q.counters.l1) ++ q.counters.l0).getLsbD j=bpart4 q j := by
  refine (BitVec.getLsbD_append (x:=(((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2) ++ q.counters.l1)) (y:=q.counters.l0) (i:=j)).trans ?_
  exact congrArg (fun b => if j<8 then q.counters.l0.getLsbD j else b) (bpart3_eq q (j-8))

private def bpart5 (q : ShortParts) (j : Nat) : Bool := if j < 21 then q.group.getLsbD j else bpart4 q (j-21)
private theorem bpart5_eq (q : ShortParts) (j : Nat) : (((((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2) ++ q.counters.l1) ++ q.counters.l0) ++ q.group).getLsbD j=bpart5 q j := by
  refine (BitVec.getLsbD_append (x:=((((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2) ++ q.counters.l1) ++ q.counters.l0)) (y:=q.group) (i:=j)).trans ?_
  exact congrArg (fun b => if j<21 then q.group.getLsbD j else b) (bpart4_eq q (j-21))

private def bpart6 (q : ShortParts) (j : Nat) : Bool := if j < 55 then q.bgs.getLsbD j else bpart5 q (j-55)
private theorem bpart6_eq (q : ShortParts) (j : Nat) : ((((((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2) ++ q.counters.l1) ++ q.counters.l0) ++ q.group) ++ q.bgs).getLsbD j=bpart6 q j := by
  refine (BitVec.getLsbD_append (x:=(((((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2) ++ q.counters.l1) ++ q.counters.l0) ++ q.group)) (y:=q.bgs) (i:=j)).trans ?_
  exact congrArg (fun b => if j<55 then q.bgs.getLsbD j else b) (bpart5_eq q (j-55))

private def bpart7 (q : ShortParts) (j : Nat) : Bool := if j < 44 then q.w13.getLsbD j else bpart6 q (j-44)
private theorem bpart7_eq (q : ShortParts) (j : Nat) : (((((((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2) ++ q.counters.l1) ++ q.counters.l0) ++ q.group) ++ q.bgs) ++ q.w13).getLsbD j=bpart7 q j := by
  refine (BitVec.getLsbD_append (x:=((((((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2) ++ q.counters.l1) ++ q.counters.l0) ++ q.group) ++ q.bgs)) (y:=q.w13) (i:=j)).trans ?_
  exact congrArg (fun b => if j<44 then q.w13.getLsbD j else b) (bpart6_eq q (j-44))

private def bpart8 (q : ShortParts) (j : Nat) : Bool := if j < 41 then q.w02.getLsbD j else bpart7 q (j-41)
private theorem bpart8_eq (q : ShortParts) (j : Nat) : (SignMachine.tail q).getLsbD j=bpart8 q j := by
  refine (BitVec.getLsbD_append (x:=(((((((q.counters.mixed ++ q.counters.l3) ++ q.counters.l2) ++ q.counters.l1) ++ q.counters.l0) ++ q.group) ++ q.bgs) ++ q.w13)) (y:=q.w02) (i:=j)).trans ?_
  exact congrArg (fun b => if j<41 then q.w02.getLsbD j else b) (bpart7_eq q (j-41))

theorem mask0 (q : ShortParts) : (tword q 0) &&& 2097151 = (q.w02.extractLsb' 0 21).setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 21) ∨ (21 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | (trace_state;fail "unresolved coefficient bit")

theorem mask2 (q : ShortParts) : ((tword q 0) >>> 21) &&& 1048575 = (q.w02.extractLsb' 21 20).setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 20) ∨ (20 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

theorem mask1 (q : ShortParts) : ((tword q 0) >>> 41) &&& 4194303 = (q.w13.extractLsb' 0 22).setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 22) ∨ (22 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

theorem mask3 (q : ShortParts) : ((tword q 0) >>> 63) ||| (((tword q 1) <<< 43) >>> 42) = (q.w13.extractLsb' 22 22).setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 1) ∨ (1 ≤ i.val ∧ i.val < 22) ∨ (22 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩ | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

theorem flags (q : ShortParts) : ((tword q 1) >>> 21) ||| (((tword q 2) <<< 52) >>> 9) = q.bgs.setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 43) ∨ (43 ≤ i.val ∧ i.val < 55) ∨ (55 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩ | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

theorem group (q : ShortParts) : ((tword q 2) <<< 31) >>> 43 = q.group.setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 21) ∨ (21 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

theorem lo0 (q : ShortParts) : ((tword q 2) >>> 33) &&& 255 = q.counters.l0.setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 8) ∨ (8 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

theorem lo1 (q : ShortParts) : ((tword q 2) >>> 41) &&& 255 = q.counters.l1.setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 8) ∨ (8 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

theorem lo2 (q : ShortParts) : ((tword q 2) >>> 49) &&& 255 = q.counters.l2.setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 8) ∨ (8 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

theorem lo3 (q : ShortParts) : ((tword q 2) >>> 57) ||| (((tword q 3) &&& 1) <<< 7) = q.counters.l3.setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 7) ∨ (7 ≤ i.val ∧ i.val < 8) ∨ (8 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩ | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

theorem mixed (q : ShortParts) : (tword q 3) >>> 1 = q.counters.mixed.setWidth 64 := by
  apply eqWord; intro i
  have inside := i.isLt
  have ranges : (i.val < 39) ∨ (39 ≤ i.val ∧ i.val < 64) := by omega
  rcases ranges with h | ⟨lo,hi⟩
  all_goals simp (disch:=omega) only [tword, bpart8_eq, bpart8,bpart7,bpart6,bpart5,bpart4,bpart3,bpart2,bpart1, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,show (2097151 : Word) = BitVec.ofNat 64 (2^21-1) by decide,
    show (1048575 : Word) = BitVec.ofNat 64 (2^20-1) by decide,
    show (4194303 : Word) = BitVec.ofNat 64 (2^22-1) by decide,
    show (255 : Word) = BitVec.ofNat 64 (2^8-1) by decide,
    show (1 : Word) = BitVec.ofNat 64 (2^1-1) by decide,maskBits 21 _ (by decide), maskBits 20 _ (by decide), maskBits 22 _ (by decide), maskBits 8 _ (by decide), maskBits 1 _ (by decide),
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,inside,decide_true,Bool.true_and,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,
    Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega) | omega

end ShrincsGolfCandidate.V3.Compact2941.VerifyFieldBits
