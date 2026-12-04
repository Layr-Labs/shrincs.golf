import ShrincsGolfCandidate.Bgs4.CompactWire
import ShrincsGolfCandidate.Bgs4.Machine.Base

namespace ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Wire Machine.Rv Machine.Base

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def vLo (s : MachineState) : Word :=
  s.getMem 0xbf0 >>> 56 ||| s.getMem 0xbf8 <<< 8

def vHi (s : MachineState) : Word :=
  s.getMem 0xbf8 >>> 56 ||| s.getMem 0xc00 <<< 8

def vRank (v : BitVec 112) : BitVec 11 := (CompactWire.compact v).2.2.2.2.2

def hPacked (v : BitVec 112) : Word :=
  let h := CompactColex.decode (vRank v).toNat
  BitVec.ofNat 64 h.h0 ||| (BitVec.ofNat 64 h.h1 <<< 4) |||
    (BitVec.ofNat 64 h.h2 <<< 8) ||| (BitVec.ofNat 64 h.h3 <<< 12)

def counterWord (i : Fin 5) (lo hi n : Word) : Word :=
  match i.val with
  | 0 => (lo <<< 39) >>> 39
  | 1 => (((lo >>> 25) <<< 45) >>> 45) ||| (((n >>> 0) &&& 15#64) <<< 19)
  | 2 => (((lo >>> 44) <<< 45) >>> 45) ||| (((n >>> 4) &&& 15#64) <<< 19)
  | 3 => ((((lo >>> 63 ||| hi <<< 1) <<< 46) >>> 46)) ||| (((n >>> 8) &&& 15#64) <<< 18)
  | _ => (((hi >>> 17) <<< 44) >>> 44) ||| (((n >>> 12) &&& 15#64) <<< 20)

def counterAt (d : CompactWire.Five) (i : Fin 5) : Nat :=
  match i.val with
  | 0 => d.1
  | 1 => d.2.1
  | 2 => d.2.2.1
  | 3 => d.2.2.2.1
  | _ => d.2.2.2.2

private abbrev BytesAgree (v : BitVec 112) (s : MachineState) :=
  ∀ j<14, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG+OFF_CTR+j))=v.extractLsb' (8*j) 8

private theorem wordBit (v : BitVec 112) (s : MachineState) (h : BytesAgree v s)
    (w i : Nat) (hi : i<64) (a : 56≤64*w+i) (b : 64*w+i<168) :
    (s.getMem (3056#64 + BitVec.ofNat 64 (8*w))).getLsbD i = v.getLsbD (64*w+i-56) := by
  have hb := h (8*w+i/8-7) (by omega)
  have hm := getByte_aligned_eq s 3056#64 (by decide) w (i/8) (by omega)
    (by change 3056+8*w+i/8 < 2^64; omega)
  have ha : (3056#64).toNat + (8*w+i/8) = LAYOUT_SIG+OFF_CTR+(8*w+i/8-7) := by
    change 3056+(8*w+i/8) = 3063+(8*w+i/8-7); omega
  rw [ha,hb] at hm
  have hh := congrArg (fun x : BitVec 8 => x.getLsbD (i%8)) hm
  have hr : i%8<8 := by omega
  simpa only [BitVec.getLsbD_extractLsb', extractByte_getLsbD,hr,decide_true,Bool.true_and,
    show i/8*8+i%8=i by omega, show 8*(8*w+i/8-7)+i%8=64*w+i-56 by omega] using hh.symm

private theorem lowBits (v : BitVec 112) (s : MachineState) (h : BytesAgree v s) (i : Nat) (hi : i<64) :
    (vLo s).getLsbD i=v.getLsbD i := by
  simp only [vLo,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  by_cases h8 : i<8
  · have e := wordBit v s h 0 (56+i) (by omega) (by omega) (by omega)
    change (s.getMem 0xbf0).getLsbD (56+i) = v.getLsbD (0+(56+i)-56) at e
    simpa [hi,h8,show 0+(56+i)-56=i by omega] using e
  · have e := wordBit v s h 1 (i-8) (by omega) (by omega) (by omega)
    change (s.getMem 0xbf8).getLsbD (i-8) = v.getLsbD (64+(i-8)-56) at e
    rw [BitVec.getLsbD_of_ge (s.getMem 0xbf0) (56+i) (by omega)]
    simpa [hi,h8,show 64+(i-8)-56=i by omega] using e

private theorem highBits (v : BitVec 112) (s : MachineState) (h : BytesAgree v s) (i : Nat) (hi : i<48) :
    (vHi s).getLsbD i=v.getLsbD (64+i) := by
  simp only [vHi,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  have hi64 : i<64 := by omega
  by_cases h8 : i<8
  · have e := wordBit v s h 1 (56+i) (by omega) (by omega) (by omega)
    change (s.getMem 0xbf8).getLsbD (56+i) = v.getLsbD (64+(56+i)-56) at e
    simpa [hi64,h8,show 64+(56+i)-56=64+i by omega] using e
  · have e := wordBit v s h 2 (i-8) (by omega) (by omega) (by omega)
    change (s.getMem 0xc00).getLsbD (i-8) = v.getLsbD (128+(i-8)-56) at e
    rw [BitVec.getLsbD_of_ge (s.getMem 0xbf8) (56+i) (by omega)]
    simpa [hi64,h8,show 128+(i-8)-56=64+i by omega] using e

private theorem load_view (v : BitVec 112) (s : MachineState) (h : BytesAgree v s) :
    vHi s ++ vLo s = ((vHi s).extractLsb' 48 16) ++ v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  by_cases h64 : i<64
  · simp only [if_pos h64,if_pos (show i<112 by omega),lowBits v s h i h64]
  · by_cases h112 : i<112
    · simp only [if_neg h64,if_pos h112,highBits v s h (i-64) (by omega),show 64+(i-64)=i by omega]
    · simp [h64,h112,show i-112<16 by omega,show 48+(i-112)=i-64 by omega]

private theorem load_lo (v : BitVec 112) (s : MachineState) (h : BytesAgree v s) :
    vLo s=(((vHi s).extractLsb' 48 16) ++ v).extractLsb' 0 64 := by
  rw [← load_view v s h,BitVec.extractLsb'_append_eq_right]

private theorem load_hi (v : BitVec 112) (s : MachineState) (h : BytesAgree v s) :
    vHi s=(((vHi s).extractLsb' 48 16) ++ v).extractLsb' 64 64 := by
  rw [← load_view v s h,BitVec.extractLsb'_append_eq_left]

private theorem pure_rank (p : BitVec 16) (v : BitVec 112) :
    ((((p ++ v).extractLsb' 64 64 >>> 37) <<< 53) >>> 53) = (vRank v).zeroExtend 64 := by
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := CompactWire.compact.symm.surjective v
  simp only [vRank,Equiv.apply_symm_apply]
  change ((((p ++ (r ++ d ++ c ++ b ++ a ++ f)).extractLsb' 64 64 >>> 37) <<< 53) >>> 53) = r.zeroExtend 64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases i <;> simp

theorem rank_load (v : BitVec 112) (s : MachineState) (h : BytesAgree v s) :
    ((vHi s >>> 37) <<< 53) >>> 53 = (vRank v).zeroExtend 64 := by
  exact (congrArg (fun x : Word => ((x >>> 37) <<< 53) >>> 53) (load_hi v s h)).trans (pure_rank _ v)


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

private theorem field0 (pad : BitVec 16) (f : BitVec 25) (a b : BitVec 19) (c : BitVec 18)
    (d : BitVec 20) (r : BitVec 11) (ha hb hc hd : BitVec 4) :
    let w := pad ++ (r ++ d ++ c ++ b ++ a ++ f)
    counterWord 0 (w.extractLsb' 0 64) (w.extractLsb' 64 64) (joinHigh ha hb hc hd) =
      f.zeroExtend 64 := by
  dsimp [counterWord,joinHigh]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

private theorem field1 (pad : BitVec 16) (f : BitVec 25) (a b : BitVec 19) (c : BitVec 18)
    (d : BitVec 20) (r : BitVec 11) (ha hb hc hd : BitVec 4) :
    let w := pad ++ (r ++ d ++ c ++ b ++ a ++ f)
    counterWord 1 (w.extractLsb' 0 64) (w.extractLsb' 64 64) (joinHigh ha hb hc hd) =
      (ha ++ a).zeroExtend 64 := by
  dsimp [counterWord,joinHigh]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

private theorem field2 (pad : BitVec 16) (f : BitVec 25) (a b : BitVec 19) (c : BitVec 18)
    (d : BitVec 20) (r : BitVec 11) (ha hb hc hd : BitVec 4) :
    let w := pad ++ (r ++ d ++ c ++ b ++ a ++ f)
    counterWord 2 (w.extractLsb' 0 64) (w.extractLsb' 64 64) (joinHigh ha hb hc hd) =
      (hb ++ b).zeroExtend 64 := by
  dsimp [counterWord,joinHigh]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

private theorem field3 (pad : BitVec 16) (f : BitVec 25) (a b : BitVec 19) (c : BitVec 18)
    (d : BitVec 20) (r : BitVec 11) (ha hb hc hd : BitVec 4) :
    let w := pad ++ (r ++ d ++ c ++ b ++ a ++ f)
    counterWord 3 (w.extractLsb' 0 64) (w.extractLsb' 64 64) (joinHigh ha hb hc hd) =
      (hc ++ c).zeroExtend 64 := by
  dsimp [counterWord,joinHigh]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

private theorem field4 (pad : BitVec 16) (f : BitVec 25) (a b : BitVec 19) (c : BitVec 18)
    (d : BitVec 20) (r : BitVec 11) (ha hb hc hd : BitVec 4) :
    let w := pad ++ (r ++ d ++ c ++ b ++ a ++ f)
    counterWord 4 (w.extractLsb' 0 64) (w.extractLsb' 64 64) (joinHigh ha hb hc hd) =
      (hd ++ d).zeroExtend 64 := by
  dsimp [counterWord,joinHigh]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_or,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  interval_cases j <;> simp <;> repeat (rw [BitVec.getElem_append]; simp)

theorem counter_spec (v : BitVec 112) (s : MachineState) (bytes : BytesAgree v s) (i : Fin 5) :
    counterWord i (vLo s) (vHi s) (hPacked v) = BitVec.ofNat 64 (counterAt (CompactWire.decoded v) i) := by
  let pad := (vHi s).extractLsb' 48 16
  have hlo : vLo s=(pad ++ v).extractLsb' 0 64 := load_lo v s bytes
  have hhi : vHi s=(pad ++ v).extractLsb' 64 64 := load_hi v s bytes
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := CompactWire.compact.symm.surjective v
  let h := CompactColex.decode r.toNat
  have lim := (CompactColex.decode_spec r.toNat (r.isLt.trans_le (by decide))).1
  change h.h3+(h.h2+(h.h1+(h.h0+0)))≤13 at lim
  have ha : h.h0<16 := by omega
  have hb : h.h1<16 := by omega
  have hc : h.h2<16 := by omega
  have hd : h.h3<16 := by omega
  rw [hlo,hhi]
  simp only [hPacked,vRank,CompactWire.decoded,Equiv.apply_symm_apply]
  change counterWord i _ _ (BitVec.ofNat 64 h.h0 ||| (BitVec.ofNat 64 h.h1 <<< 4) |||
    (BitVec.ofNat 64 h.h2 <<< 8) ||| (BitVec.ofNat 64 h.h3 <<< 12)) = _
  rw [←highWord _ ha,←highWord _ hb,←highWord _ hc,←highWord _ hd]
  have hf0 := field0 pad f a b c d r (BitVec.ofNat 4 h.h0) (BitVec.ofNat 4 h.h1) (BitVec.ofNat 4 h.h2) (BitVec.ofNat 4 h.h3)
  have hf1 := field1 pad f a b c d r (BitVec.ofNat 4 h.h0) (BitVec.ofNat 4 h.h1) (BitVec.ofNat 4 h.h2) (BitVec.ofNat 4 h.h3)
  have hf2 := field2 pad f a b c d r (BitVec.ofNat 4 h.h0) (BitVec.ofNat 4 h.h1) (BitVec.ofNat 4 h.h2) (BitVec.ofNat 4 h.h3)
  have hf3 := field3 pad f a b c d r (BitVec.ofNat 4 h.h0) (BitVec.ofNat 4 h.h1) (BitVec.ofNat 4 h.h2) (BitVec.ofNat 4 h.h3)
  have hf4 := field4 pad f a b c d r (BitVec.ofNat 4 h.h0) (BitVec.ofNat 4 h.h1) (BitVec.ofNat 4 h.h2) (BitVec.ofNat 4 h.h3)
  obtain ⟨i,hi⟩ := i
  interval_cases i
  · exact hf0.trans (low_value f)
  · exact hf1.trans (joined_value a _ ha)
  · exact hf2.trans (joined_value b _ hb)
  · exact hf3.trans (joined_value c _ hc)
  · exact hf4.trans (joined_value d _ hd)

end ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
#print axioms ShrincsGolfCandidate.Bgs4.Machine.CompactCodec.rank_load
#print axioms ShrincsGolfCandidate.Bgs4.Machine.CompactCodec.counter_spec
