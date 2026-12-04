import ShrincsGolfCandidate.Bgs4.CompactColex
import ShrincsGolfCandidate.Bgs4.Scheme

namespace ShrincsGolfCandidate.Bgs4.CompactWire
open ShrincsGolf
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 30000
abbrev Short := Bytes 2997
abbrev Long := Bytes S_BYTES

def cut (lo hi : Nat) : BitVec (hi+lo) ≃ BitVec lo × BitVec hi where
  toFun x := (x.extractLsb' 0 lo,x.extractLsb' lo hi)
  invFun p := p.2 ++ p.1
  left_inv _ := BitVec.extractLsb'_append_extractLsb'
  right_inv _ := Prod.ext BitVec.extractLsb'_append_eq_right BitVec.extractLsb'_append_eq_left

abbrev Five := Nat × Nat × Nat × Nat × Nat
abbrev compactT := BitVec 25 × BitVec 19 × BitVec 19 × BitVec 18 × BitVec 20 × BitVec 11
def compact : BitVec 112 ≃ compactT :=
  (cut 25 87).trans (Equiv.prodCongr (Equiv.refl _) ((cut 19 68).trans (Equiv.prodCongr (Equiv.refl _) ((cut 19 49).trans (Equiv.prodCongr (Equiv.refl _) ((cut 18 31).trans (Equiv.prodCongr (Equiv.refl _) (cut 20 11))))))))
abbrev plainT := BitVec 26 × BitVec 23 × BitVec 23 × BitVec 24 × BitVec 24
def plain : BitVec 120 ≃ plainT :=
  (cut 26 94).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 71).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 48).trans (Equiv.prodCongr (Equiv.refl _) (cut 24 24))))))

def high (a b c d : Nat) : CompactColex.Highs := ⟨a/524288,b/524288,c/262144,d/1048576⟩

def tail (f a b c d : Nat) : BitVec 112 := compact.symm
  (BitVec.ofNat 25 f,BitVec.ofNat 19 a,BitVec.ofNat 19 b,BitVec.ofNat 18 c,BitVec.ofNat 20 d,
   BitVec.ofNat 11 (CompactColex.rank (CompactColex.bars (high a b c d))))

def decoded (v : BitVec 112) : Five :=
  let (f,a,b,c,d,r) := compact v
  let h := CompactColex.decode r.toNat
  (f.toNat,524288*h.h0+a.toNat,524288*h.h1+b.toNat,262144*h.h2+c.toNat,1048576*h.h3+d.toNat)

def raw (v : BitVec 120) : Five := let (f,a,b,c,d) := plain v; (f.toNat,a.toNat,b.toNat,c.toNat,d.toNat)
def packTail (v : BitVec 120) : BitVec 112 := let (f,a,b,c,d) := raw v; tail f a b c d
def longTail (v : Five) : BitVec 120 :=
  let (f,a,b,c,d) := v
  plain.symm (BitVec.ofNat 26 f,BitVec.ofNat 23 a,BitVec.ofNat 23 b,BitVec.ofNat 24 c,BitVec.ofNat 24 d)

def pack (w : Long) : Short := let (p,v) := cut 23864 120 w; (cut 23864 112).symm (p,packTail v)
def expand (s : Short) : Long := let (p,v) := cut 23864 112 s; (cut 23864 120).symm (p,longTail (decoded v))
def FitsRaw (w : Long) : Prop :=
  let (f,a,b,c,d) := raw ((cut 23864 120 w).2)
  f<2^25 ∧ (CompactColex.bars (high a b c d)).sum≤12

private theorem decode_spec (r : BitVec 11) :
    CompactColex.Fits (CompactColex.decode r.toNat) ∧
    CompactColex.rank (CompactColex.bars (CompactColex.decode r.toNat))=r.toNat :=
  CompactColex.decode_spec _ (r.isLt.trans_le (by decide))

theorem join_decode (v : BitVec 112) : packTail (longTail (decoded v)) = v := by
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := compact.symm.surjective v
  let h := CompactColex.decode r.toNat
  obtain ⟨hfit,hrank⟩ := decode_spec r
  change h.h3+(h.h2+(h.h1+(h.h0+0)))≤13 at hfit
  change CompactColex.rank (CompactColex.bars h) = r.toNat at hrank
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have hf := f.isLt
  simp only [decoded,longTail,packTail,raw,Equiv.apply_symm_apply]
  change tail ((BitVec.ofNat 26 f.toNat).toNat) ((BitVec.ofNat 23 (524288*h.h0+a.toNat)).toNat)
      ((BitVec.ofNat 23 (524288*h.h1+b.toNat)).toNat) ((BitVec.ofNat 24 (262144*h.h2+c.toNat)).toNat)
      ((BitVec.ofNat 24 (1048576*h.h3+d.toNat)).toNat) = _
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show f.toNat<2^26 by omega),
      Nat.mod_eq_of_lt (show 524288*h.h0+a.toNat<2^23 by omega),
      Nat.mod_eq_of_lt (show 524288*h.h1+b.toNat<2^23 by omega),
      Nat.mod_eq_of_lt (show 262144*h.h2+c.toNat<2^24 by omega),
      Nat.mod_eq_of_lt (show 1048576*h.h3+d.toNat<2^24 by omega)]
  have hi : high (524288*h.h0+a.toNat) (524288*h.h1+b.toNat)
      (262144*h.h2+c.toNat) (1048576*h.h3+d.toNat)=h := by
    cases h with | mk x y z t =>
      simp only [high,CompactColex.Highs.mk.injEq]; omega
  simp only [tail,hi,hrank,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  apply congrArg compact.symm
  simp only [Prod.mk.injEq,and_true,true_and]
  exact ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)⟩

theorem pack_expand (s : Short) : pack (expand s)=s := by
  obtain ⟨⟨p,v⟩,rfl⟩ := (cut 23864 112).symm.surjective s
  simp only [pack,expand,Equiv.apply_symm_apply,join_decode]

theorem read_tail (f a b c d : Nat) (hf : f<2^25) (fit : (CompactColex.bars (high a b c d)).sum≤12) :
    decoded (tail f a b c d) = (f,a,b,c,d) := by
  have hr : CompactColex.rank (CompactColex.bars (high a b c d)) < 2048 := by
    apply (CompactColex.rank_lt _).trans_le
    change ((CompactColex.bars (high a b c d)).sum+4).choose 4 ≤ 2048
    exact (Nat.choose_le_choose 4 (Nat.add_le_add_right fit 4)).trans (by decide)
  have hg : CompactColex.Fits (high a b c d) := Nat.le_trans fit (by decide)
  simp only [tail,decoded,Equiv.apply_symm_apply,BitVec.toNat_ofNat]
  change CompactColex.rank (CompactColex.bars (high a b c d)) < 2^11 at hr
  rw [Nat.mod_eq_of_lt hr,CompactColex.decode_rank _ hg]
  simp only [high,Prod.mk.injEq,Nat.mod_eq_of_lt hf]
  exact ⟨trivial,Nat.div_add_mod _ _,Nat.div_add_mod _ _,Nat.div_add_mod _ _,Nat.div_add_mod _ _⟩

theorem expand_pack_of_fit (w : Long) (fit : FitsRaw w) : expand (pack w)=w := by
  obtain ⟨⟨p,v⟩,rfl⟩ := (cut 23864 120).symm.surjective w
  obtain ⟨⟨f,a,b,c,d⟩,rfl⟩ := plain.symm.surjective v
  simp only [FitsRaw,raw,Equiv.apply_symm_apply] at fit
  simp only [pack,expand,packTail,raw,Equiv.apply_symm_apply,read_tail _ _ _ _ _ fit.1 fit.2,
    longTail,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl

end ShrincsGolfCandidate.Bgs4.CompactWire
#print axioms ShrincsGolfCandidate.Bgs4.CompactWire.pack_expand
#print axioms ShrincsGolfCandidate.Bgs4.CompactWire.expand_pack_of_fit
