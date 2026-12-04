import ShrincsGolfCandidate.Bgs4.Machine.WidthInitColexModel
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def fWord (p q : Word) := (((p >>> 55 ||| q <<< 9) <<< 39) >>> 39)

def rankWord (r : Word) := (r <<< 24) >>> 53

def htWord (i : Fin 4) (q r n : Word) : Word :=
  match i.val with
  | 0 => ((q <<< 29) >>> 45) ||| ((n &&& 15#64) <<< 19)
  | 1 => ((q <<< 10) >>> 45) ||| (((n >>> 4) &&& 15#64) <<< 19)
  | 2 => ((q >>> 54) ||| ((r <<< 55) >>> 45)) ||| (((n >>> 8) &&& 15#64) <<< 19)
  | _ => ((r <<< 35) >>> 44) ||| (((n >>> 12) &&& 15#64) <<< 20)

def ctr (p : WidthCounter.Five) (i : Fin 4) : Nat :=
  match i.val with
  | 0 => p.2.1
  | 1 => p.2.2.1
  | 2 => p.2.2.2.1
  | _ => p.2.2.2.2

def wireWords (padding : BitVec 24) (counters : BitVec 113) (flags : BitVec 119) : BitVec 256 :=
  padding ++ counters ++ flags

def rankField (v : BitVec 113) := (WidthCounter.compact v).2.2.2.2.2
private def joinHigh (a b c d : BitVec 4) : Word :=
  a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 4) ||| (c.zeroExtend 64 <<< 8) ||| (d.zeroExtend 64 <<< 12)

private theorem highWord (x : Nat) (h : x<16) :
    (BitVec.ofNat 4 x).zeroExtend 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

private theorem joined_value {k : Nat} (lo : BitVec k) (hi : Nat) (hh : hi<16) :
    ((BitVec.ofNat 4 hi ++ lo).zeroExtend 64) = BitVec.ofNat 64 (2^k*hi+lo.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,
    Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hh,Nat.mul_comm]

private theorem low_value {k : Nat} (lo : BitVec k) : lo.zeroExtend 64 = BitVec.ofNat 64 lo.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]


private theorem field0 (padding : BitVec 24) (flags : BitVec 119) (f : BitVec 25)
    (a b c : BitVec 19) (d : BitVec 20) (r : BitVec 11) :
  let w := wireWords padding (r ++ d ++ c ++ b ++ a ++ f) flags
  fWord (w.extractLsb' 64 64) (w.extractLsb' 128 64) = f.zeroExtend 64 := by
  dsimp [fWord,wireWords]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

private theorem field1 (padding : BitVec 24) (flags : BitVec 119) (f : BitVec 25)
    (a b c : BitVec 19) (d : BitVec 20) (r : BitVec 11) :
  let w := wireWords padding (r ++ d ++ c ++ b ++ a ++ f) flags
  rankWord (w.extractLsb' 192 64) = r.zeroExtend 64 := by
  dsimp [rankWord,wireWords]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

private theorem field2 (padding : BitVec 24) (flags : BitVec 119) (f : BitVec 25)
    (a b c : BitVec 19) (d : BitVec 20) (r : BitVec 11) (ha hb hc hd : BitVec 4) :
  let w := wireWords padding (r ++ d ++ c ++ b ++ a ++ f) flags
  htWord 0 (w.extractLsb' 128 64) (w.extractLsb' 192 64) (joinHigh ha hb hc hd) = (ha ++ a).zeroExtend 64 := by
  dsimp [htWord,joinHigh,wireWords]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

private theorem field3 (padding : BitVec 24) (flags : BitVec 119) (f : BitVec 25)
    (a b c : BitVec 19) (d : BitVec 20) (r : BitVec 11) (ha hb hc hd : BitVec 4) :
  let w := wireWords padding (r ++ d ++ c ++ b ++ a ++ f) flags
  htWord 1 (w.extractLsb' 128 64) (w.extractLsb' 192 64) (joinHigh ha hb hc hd) = (hb ++ b).zeroExtend 64 := by
  dsimp [htWord,joinHigh,wireWords]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

private theorem field4 (padding : BitVec 24) (flags : BitVec 119) (f : BitVec 25)
    (a b c : BitVec 19) (d : BitVec 20) (r : BitVec 11) (ha hb hc hd : BitVec 4) :
  let w := wireWords padding (r ++ d ++ c ++ b ++ a ++ f) flags
  htWord 2 (w.extractLsb' 128 64) (w.extractLsb' 192 64) (joinHigh ha hb hc hd) = (hc ++ c).zeroExtend 64 := by
  dsimp [htWord,joinHigh,wireWords]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

private theorem field5 (padding : BitVec 24) (flags : BitVec 119) (f : BitVec 25)
    (a b c : BitVec 19) (d : BitVec 20) (r : BitVec 11) (ha hb hc hd : BitVec 4) :
  let w := wireWords padding (r ++ d ++ c ++ b ++ a ++ f) flags
  htWord 3 (w.extractLsb' 128 64) (w.extractLsb' 192 64) (joinHigh ha hb hc hd) = (hd ++ d).zeroExtend 64 := by
  dsimp [htWord,joinHigh,wireWords]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

theorem f_spec (padding : BitVec 24) (v : BitVec 113) (flags : BitVec 119) :
    let w := wireWords padding v flags
    fWord (w.extractLsb' 64 64) (w.extractLsb' 128 64) = BitVec.ofNat 64 (WidthCounter.decoded v).1 := by
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := WidthCounter.compact.symm.surjective v
  simp only [WidthCounter.decoded,Equiv.apply_symm_apply]
  exact (field0 padding flags f a b c d r).trans (low_value f)

theorem rank_spec (padding : BitVec 24) (v : BitVec 113) (flags : BitVec 119) :
    let w := wireWords padding v flags
    rankWord (w.extractLsb' 192 64) = (rankField v).zeroExtend 64 := by
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := WidthCounter.compact.symm.surjective v
  simp only [rankField,Equiv.apply_symm_apply]
  exact field1 padding flags f a b c d r

theorem ht_spec (padding : BitVec 24) (v : BitVec 113) (flags : BitVec 119) (i : Fin 4) :
    let w := wireWords padding v flags
    let h := CompactColex.decode (rankField v).toNat
    htWord i (w.extractLsb' 128 64) (w.extractLsb' 192 64) (digitsWord h) =
      BitVec.ofNat 64 (ctr (WidthCounter.decoded v) i) := by
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := WidthCounter.compact.symm.surjective v
  simp only [rankField,WidthCounter.decoded,Equiv.apply_symm_apply,digitsWord]
  let h := CompactColex.decode r.toNat
  have lim := (CompactColex.decode_spec r.toNat (r.isLt.trans_le (by decide))).1
  change h.h3+(h.h2+(h.h1+(h.h0+0)))≤13 at lim
  have ha : h.h0<16 := by omega
  have hb : h.h1<16 := by omega
  have hc : h.h2<16 := by omega
  have hd : h.h3<16 := by omega
  change htWord i _ _ (BitVec.ofNat 64 h.h0 ||| (BitVec.ofNat 64 h.h1 <<< 4) |||
    (BitVec.ofNat 64 h.h2 <<< 8) ||| (BitVec.ofNat 64 h.h3 <<< 12)) = _
  rw [←highWord _ ha,←highWord _ hb,←highWord _ hc,←highWord _ hd]
  have hf0 := field2 padding flags f a b c d r (BitVec.ofNat 4 h.h0) (BitVec.ofNat 4 h.h1) (BitVec.ofNat 4 h.h2) (BitVec.ofNat 4 h.h3)
  have hf1 := field3 padding flags f a b c d r (BitVec.ofNat 4 h.h0) (BitVec.ofNat 4 h.h1) (BitVec.ofNat 4 h.h2) (BitVec.ofNat 4 h.h3)
  have hf2 := field4 padding flags f a b c d r (BitVec.ofNat 4 h.h0) (BitVec.ofNat 4 h.h1) (BitVec.ofNat 4 h.h2) (BitVec.ofNat 4 h.h3)
  have hf3 := field5 padding flags f a b c d r (BitVec.ofNat 4 h.h0) (BitVec.ofNat 4 h.h1) (BitVec.ofNat 4 h.h2) (BitVec.ofNat 4 h.h3)
  obtain ⟨i,hi⟩ := i
  interval_cases i
  · exact hf0.trans (joined_value a _ ha)
  · exact hf1.trans (joined_value b _ hb)
  · exact hf2.trans (joined_value c _ hc)
  · exact hf3.trans (joined_value d _ hd)
end ShrincsGolfCandidate.Bgs4.Machine.WidthInit
