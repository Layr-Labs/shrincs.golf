import ShrincsGolfCandidate.Bgs4.WidthCounter
namespace ShrincsGolfCandidate.Bgs4.WidthCounter

def rankField (c : BitVec 113) : Nat := (compact c).2.2.2.2.2.toNat

theorem rankFits12 (h : CompactColex.Highs) :
    CompactColex.rank (CompactColex.bars h) < 1820 ↔ (CompactColex.bars h).sum ≤ 12 := by
  constructor
  · intro hr
    by_contra! hh
    have hlo : Nat.choose 16 4 ≤ (h.h0+h.h1+h.h2+h.h3+3).choose 4 := by
      apply Nat.choose_le_choose
      change 12 < h.h3 + (h.h2 + (h.h1 + (h.h0+0))) at hh
      omega
    change 1820 ≤ _ at hlo
    rw [CompactColex.rank_formula] at hr
    omega
  · intro hs
    apply (CompactColex.rank_lt _).trans_le
    change ((CompactColex.bars h).sum + 4).choose 4 ≤ 1820
    exact (Nat.choose_le_choose 4 (Nat.add_le_add_right hs 4)).trans (by decide)

theorem fit_decode (v : BitVec 113) : FitsTail (longTail (decoded v)) ↔ rankField v < 1820 := by
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := compact.symm.surjective v
  let h := CompactColex.decode r.toNat
  obtain ⟨hfit,hrank⟩ := CompactColex.decode_spec r.toNat (r.isLt.trans_le (by decide))
  change h.h3 + (h.h2 + (h.h1 + (h.h0+0))) ≤ 13 at hfit
  change CompactColex.rank (CompactColex.bars h) = r.toNat at hrank
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  have hf := f.isLt
  simp only [FitsTail,decoded,longTail,raw,rankField,Equiv.apply_symm_apply,BitVec.toNat_ofNat]
  change f.toNat % 2^26 < 2^25 ∧ (CompactColex.bars (high ((524288*h.h0+a.toNat)%2^23)
    ((524288*h.h1+b.toNat)%2^23) ((524288*h.h2+c.toNat)%2^24)
    ((1048576*h.h3+d.toNat)%2^24))).sum ≤ 12 ↔ r.toNat < 1820
  rw [Nat.mod_eq_of_lt (show f.toNat < 2^26 by omega),
    Nat.mod_eq_of_lt (show 524288*h.h0+a.toNat<2^23 by omega),
    Nat.mod_eq_of_lt (show 524288*h.h1+b.toNat<2^23 by omega),
    Nat.mod_eq_of_lt (show 524288*h.h2+c.toNat<2^24 by omega),
    Nat.mod_eq_of_lt (show 1048576*h.h3+d.toNat<2^24 by omega)]
  have heq : high (524288*h.h0+a.toNat) (524288*h.h1+b.toNat) (524288*h.h2+c.toNat)
      (1048576*h.h3+d.toNat)=h := by
    cases h with | mk x y z t =>
      simp only [high,CompactColex.Highs.mk.injEq]; omega
  rw [heq, ← hrank, rankFits12]
  exact and_iff_right hf

theorem pack_rank (v : BitVec 120) (fit : FitsTail v) : rankField (packTail v) < 1820 := by
  apply (fit_decode _).mp
  rwa [unpack_fit _ fit]

end ShrincsGolfCandidate.Bgs4.WidthCounter
