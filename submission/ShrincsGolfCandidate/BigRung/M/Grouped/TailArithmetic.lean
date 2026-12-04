import ShrincsGolfCandidate.BigRung.M.Grouped.TailModel
import ShrincsGolfCandidate.BigRung.GroupedWordFields

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open GroupedWire

private theorem enlarge {n : Nat} (x : BitVec n) (hn : n ≤ 64) :
    (x.zeroExtend 64).toNat = x.toNat :=
  BitVec.toNat_setWidth_of_le hn

private def quotient {n : Nat} (x : BitVec n) : Word := x.zeroExtend 64 / 106
private theorem quotient_nat {n : Nat} (x : BitVec n) (hn : n ≤ 64) :
    (quotient x).toNat = x.toNat/106 := by
  rw [quotient,BitVec.toNat_udiv,enlarge x hn]; rfl

private theorem quotient_low {n : Nat} (x : BitVec n) (hn : n ≤ 64) :
    (quotient x).extractLsb' 0 10 = Counter106.low x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat,quotient_nat x hn]
  rfl

private theorem quotient_hi {n : Nat} (x : BitVec n) (hn : n ≤ 64) :
    quotient x >>> 10 = BitVec.ofNat 64 (Counter106.hi x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,quotient_nat x hn,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  unfold Counter106.hi
  rw [Nat.div_div_eq_div_mul,Nat.mod_eq_of_lt]
  have h := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  omega

private theorem lowRank (n : Nat) : (BitVec.ofNat 64 n).extractLsb' 0 29 = BitVec.ofNat 29 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd n (by decide)

private theorem quotient_rank (f : BitVec 25) (a b c d : BitVec 23) :
    (wordRank (quotient f) (quotient a) (quotient b) (quotient c) (quotient d)).extractLsb' 0 29 =
      BitVec.ofNat 29 (Counter106.rank (Counter106.highs ⟨f.toNat,a.toNat,b.toNat,c.toNat,d.toNat⟩)) := by
  rw [wordRank,quotient_hi f (by decide),quotient_hi a (by decide),quotient_hi b (by decide),
    quotient_hi c (by decide),quotient_hi d (by decide)]
  change ((((BitVec.ofNat 64 _ * BitVec.ofNat 64 36 + BitVec.ofNat 64 _) * BitVec.ofNat 64 39 + BitVec.ofNat 64 _) * BitVec.ofNat 64 41 + BitVec.ofNat 64 _) * BitVec.ofNat 64 164 + BitVec.ofNat 64 _).extractLsb' 0 29 = _
  simp only [← BitVec.ofNat_mul,← BitVec.ofNat_add,lowRank,Counter106.rank,Counter106.highs]
  congr 1
  omega

private theorem packFields_eq (f a b c d r : Word) (hi : BitVec 137) :
    packFieldBits f a b c d r hi =
      shortTail ⟨f.extractLsb' 0 10,a.extractLsb' 0 10,b.extractLsb' 0 10,c.extractLsb' 0 10,
        d.extractLsb' 0 10,r.extractLsb' 0 29⟩ hi := by
  unfold packFieldBits shortTail
  simp only [BitVec.append_assoc,BitVec.cast_eq]

theorem packNative_eq (x : BitVec 256) : packNative x = packTail x := by
  unfold packNative packTail
  rw [packFields_eq]
  change shortTail ⟨(quotient _).extractLsb' 0 10,(quotient _).extractLsb' 0 10,
    (quotient _).extractLsb' 0 10,(quotient _).extractLsb' 0 10,(quotient _).extractLsb' 0 10,
    (wordRank (quotient _) (quotient _) (quotient _) (quotient _) (quotient _)).extractLsb' 0 29⟩ _ = _
  rw [quotient_rank]
  simp only [quotient_low _ (by decide : 25 ≤ 64),quotient_low _ (by decide : 23 ≤ 64)]
  rfl

private theorem high_fields (r : BitVec 29) :
    let z := r.zeroExtend 64
    let h := Counter106.split r.toNat
    (wordHigh0 z).toNat = h.f ∧ (wordHigh1 z).toNat = h.a ∧ (wordHigh2 z).toNat = h.b ∧
      (wordHigh3 z).toNat = h.c ∧ (wordHigh4 z).toNat = h.d := by
  dsimp only [wordHigh0,wordHigh1,wordHigh2,wordHigh3,wordHigh4,Counter106.split]
  simp only [BitVec.toNat_umod,BitVec.toNat_udiv,enlarge r (by decide),Nat.div_div_eq_div_mul]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem join_field (n : Nat) (hn : n ≤ 64) (l : BitVec 10) (h : Word) (hb : h.toNat < 2^29) :
    (wordJoin (l.zeroExtend 64) h).extractLsb' 0 n = BitVec.ofNat n (Counter106.join l h.toNat 0) := by
  apply BitVec.eq_of_toNat_eq
  simp only [wordJoin,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_mul,BitVec.toNat_or,
    BitVec.toNat_shiftLeft,enlarge l (by decide),Counter106.join,Nat.zero_mod,Nat.add_zero]
  rw [Nat.mod_eq_of_lt (a := h.toNat <<< 10) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt l.isLt,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  change (((h.toNat*1024+l.toNat)*106)%2^64)%2^n = (106*(l.toNat+1024*h.toNat))%2^n
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hn)]
  congr 1
  omega

theorem expandNative_eq (x : BitVec 216) : expandNative x = expandTail x := by
  let w := tailFields x
  have ⟨f,a,b,c,d⟩ := high_fields w.r
  have hb := w.r.isLt
  have hh : (Counter106.split w.r.toNat).f < 2^29 ∧ (Counter106.split w.r.toNat).a < 2^29 ∧
      (Counter106.split w.r.toNat).b < 2^29 ∧ (Counter106.split w.r.toNat).c < 2^29 ∧
      (Counter106.split w.r.toNat).d < 2^29 := by simp only [Counter106.split]; omega
  unfold expandNative expandFieldBits expandTail
  change longTail ((wordJoin (w.f.zeroExtend 64) (wordHigh0 (w.r.zeroExtend 64))).extractLsb' 0 25)
    ((wordJoin (w.a.zeroExtend 64) (wordHigh1 (w.r.zeroExtend 64))).extractLsb' 0 23)
    ((wordJoin (w.b.zeroExtend 64) (wordHigh2 (w.r.zeroExtend 64))).extractLsb' 0 23)
    ((wordJoin (w.c.zeroExtend 64) (wordHigh3 (w.r.zeroExtend 64))).extractLsb' 0 23)
    ((wordJoin (w.d.zeroExtend 64) (wordHigh4 (w.r.zeroExtend 64))).extractLsb' 0 23) _ _ = _
  rw [join_field _ (by decide) _ _ (f.trans_lt hh.1),
    join_field _ (by decide) _ _ (a.trans_lt hh.2.1),join_field _ (by decide) _ _ (b.trans_lt hh.2.2.1),
    join_field _ (by decide) _ _ (c.trans_lt hh.2.2.2.1),join_field _ (by decide) _ _ (d.trans_lt hh.2.2.2.2),
    f,a,b,c,d]
  rfl

end ShrincsGolfCandidate.BigRung.M.Grouped
