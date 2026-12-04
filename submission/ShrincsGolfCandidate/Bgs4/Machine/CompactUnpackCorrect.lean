import ShrincsGolfCandidate.Bgs4.Machine.CompactUnpackBars
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv CompactColex
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem bracket_rank (x : Nat) (xs : List Nat) :
    let b := x + xs.sum + xs.length
    b.choose (xs.length+1) ≤ rank (x::xs) ∧ rank (x::xs) < (b+1).choose (xs.length+1) := by
  constructor
  · exact Nat.le_add_right _ _
  · simpa only [List.sum_cons,List.length_cons,Nat.add_assoc] using rank_lt (x::xs)

private theorem rank_sub (x : Nat) (xs : List Nat) :
    BitVec.ofNat 64 (rank (x::xs)) - BitVec.ofNat 64 ((x+xs.sum+xs.length).choose (xs.length+1)) =
      BitVec.ofNat 64 (rank xs) := by
  rw [rank,BitVec.ofNat_add]
  abel

private theorem pred_diff (a b n : Nat) (eq : a=b+n+1) :
    ((BitVec.ofNat 64 a + 18446744073709551615) - BitVec.ofNat 64 b) = BitVec.ofNat 64 n := by
  rw [eq,BitVec.ofNat_add,BitVec.ofNat_add]
  rw [show (18446744073709551615:Word) = -(1:Word) by decide,
    show BitVec.ofNat 64 1 = (1:Word) by decide]
  abel

private theorem digs_rank (h : Highs) (fit : Fits h) :
    dig0 (BitVec.ofNat 64 (rank (bars h))) = BitVec.ofNat 64 h.h0 ∧
    dig1 (BitVec.ofNat 64 (rank (bars h))) = BitVec.ofNat 64 h.h1 ∧
    dig2 (BitVec.ofNat 64 (rank (bars h))) = BitVec.ofNat 64 h.h2 ∧
    dig3 (BitVec.ofNat 64 (rank (bars h))) = BitVec.ofNat 64 h.h3 := by
  obtain ⟨a,b,c,d⟩ := h
  change d+(c+(b+(a+0))) ≤ 13 at fit
  let t2 := b+[a].sum+[a].length
  let t3 := c+[b,a].sum+[b,a].length
  let t4 := d+[c,b,a].sum+[c,b,a].length
  have t2eq : t2=a+b+1 := by simp [t2,Nat.add_comm]
  have t3eq : t3=t2+c+1 := by simp [t3,t2];omega
  have t4eq : t4=t3+d+1 := by simp [t4,t3];omega
  have sm4 : rank [d,c,b,a] < 2^64 := (bounded ⟨a,b,c,d⟩ fit).trans_le (by decide)
  have sm3 : rank [c,b,a] < 2^64 := (Nat.le_add_left (rank [c,b,a]) (t4.choose 4)).trans_lt sm4
  have sm2 : rank [b,a] < 2^64 := (Nat.le_add_left (rank [b,a]) (t3.choose 3)).trans_lt sm3
  have setup (n : Nat) (wn : n<2^64) : (BitVec.ofNat 64 n).toNat=n := Nat.mod_eq_of_lt wn
  have hi4 := bracket_rank d [c,b,a]
  have hi3 := bracket_rank c [b,a]
  have hi2 := bracket_rank b [a]
  obtain ⟨bar4ok,sum4⟩ := bracket4 (BitVec.ofNat 64 (rank [d,c,b,a])) t4 (by omega) (by omega)
    (by rw [setup _ sm4]; exact hi4.1) (by rw [setup _ sm4]; exact hi4.2)
  obtain ⟨bar3ok,sum3⟩ := bracket3 (BitVec.ofNat 64 (rank [c,b,a])) t3 (by omega) (by omega)
    (by rw [setup _ sm3]; exact hi3.1) (by rw [setup _ sm3]; exact hi3.2)
  obtain ⟨bar2ok,sum2⟩ := bracket2 (BitVec.ofNat 64 (rank [b,a])) t2 (by omega) (by omega)
    (by rw [setup _ sm2]; exact hi2.1) (by rw [setup _ sm2]; exact hi2.2)
  have rem4 : step4 (BitVec.ofNat 64 (rank [d,c,b,a])) = BitVec.ofNat 64 (rank [c,b,a]) := by
    rw [step4,sum4];exact rank_sub ..
  have rem3 : step3 (BitVec.ofNat 64 (rank [c,b,a])) = BitVec.ofNat 64 (rank [b,a]) := by
    rw [step3,sum3];exact rank_sub ..
  have rem2 : step2 (BitVec.ofNat 64 (rank [b,a])) = BitVec.ofNat 64 a := by
    rw [step2,sum2]
    exact (rank_sub b [a]).trans (congrArg (BitVec.ofNat 64) (by simp [rank]))
  refine ⟨?_,?_,?_,?_⟩
  · simp only [bars,dig0,rem4,rem3,rem2]
  · simp only [bars,dig1,rem4,rem3,rem2,bar2ok]
    exact pred_diff _ _ _ t2eq
  · simp only [bars,dig2,rem4,rem3,bar3ok,bar2ok]
    exact pred_diff _ _ _ t3eq
  · simp only [bars,dig3,rem4,bar4ok,bar3ok]
    exact pred_diff _ _ _ t4eq

theorem digs_decode (r : BitVec 11) :
    dig0 (r.zeroExtend 64) = BitVec.ofNat 64 (CompactColex.decode r.toNat).h0 ∧
    dig1 (r.zeroExtend 64) = BitVec.ofNat 64 (CompactColex.decode r.toNat).h1 ∧
    dig2 (r.zeroExtend 64) = BitVec.ofNat 64 (CompactColex.decode r.toNat).h2 ∧
    dig3 (r.zeroExtend 64) = BitVec.ofNat 64 (CompactColex.decode r.toNat).h3 := by
  obtain ⟨hf,rank⟩ := CompactColex.decode_spec r.toNat (r.isLt.trans_le (by decide))
  have e : r.zeroExtend 64 = BitVec.ofNat 64 (CompactColex.rank (CompactColex.bars (CompactColex.decode r.toNat))) := by
    rw [rank]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (r.isLt.trans_le (by decide))]
  rw [e]
  exact digs_rank _ hf

end ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
