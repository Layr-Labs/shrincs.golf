import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireSlotNative
namespace ShrincsGolfCandidate.Sparse2928.SignWireState
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireBit (W)
open SignWirePayload (src dst)
open SignWireSlotNative (lowMem nextMem)
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

theorem out_dist {a b : Nat} (ha:a<366) (hb:b<366) (e:a≠b) : outWord a≠outWord b := by
  intro same;have v:=congrArg BitVec.toNat same
  unfold outWord SignWireBit.origin at v
  simp only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 0xfff270+8*a<2^64 by omega),
    Nat.mod_eq_of_lt (show 0xfff270+8*b<2^64 by omega)] at v;omega

theorem outside_ne {a : Word} (out : outside a) (n : Nat) (hn:n<366) : a≠outWord n := by
  intro e;subst a
  unfold outside outWord SignWireBit.origin at out
  have noWrap:(W (0xfff270+8*n)).toNat=0xfff270+8*n:=Nat.mod_eq_of_lt (by omega)
  rw [noWrap] at out;omega

theorem addresses : ∀ i : Fin 180, dst i=outWord (2+2*i.val) ∧ dst i+8=outWord (3+2*i.val) ∧
    SignWireHigh.writtenBit i.val<23424 ∧ 23168≤SignWireHigh.writtenBit i.val ∧
    (if (Wire.lane i).isSome then SignWireHigh.writtenBit i.val+1 else SignWireHigh.writtenBit i.val)=
      SignWireHigh.writtenBit (i.val+1) := by decide +kernel

theorem appendBit (m : Word→Word) (w : Wire.Signature) (low k : Nat) (v : Word)
    (boundary : low≤362) (hk : 23168≤k) (inside:k<23424) (value : v.getLsbD 0=w.getLsbD k)
    (acc : Stored m w low k) : Stored (SignWireBit.ram m k v) w low (k+1) := by
  constructor
  · intro n hn
    have ne:outWord n≠SignWireBit.addr k:=out_dist (by omega) (by omega) (by omega)
    rw [SignWireBit.ram,if_neg ne];exact acc.lows n hn
  · intro q lo hi
    rw [SignWireBit.ram_bit _ _ _ _ inside hi,acc.bits q lo hi,value]
    rcases (show q<k ∨ q=k ∨ k<q by omega) with lt|eq|gt
    · simp [lt,Nat.ne_of_lt lt,show q<k+1 by omega]
    · subst q;simp
    · simp [show ¬q<k by omega,show q≠k by omega,show ¬q<k+1 by omega]

theorem low_stream (s : MachineState) (w : Wire.Signature) (i : Fin 180) (raw : Raw s w) (k : Nat)
    (acc : Stream s w (2+2*i.val) k) : Stored (lowMem s i) w (2+2*(i.val+1)) k := by
  have g:=addresses i
  constructor
  · intro n hn
    unfold lowMem;rw [g.2.1,g.1]
    rcases (show n<2+2*i.val ∨ n=2+2*i.val ∨ n=3+2*i.val by omega) with h|e|e
    · rw [if_neg (out_dist (by omega) (by omega) (by omega)),if_neg (out_dist (by omega) (by omega) (by omega))]
      exact acc.lows n h
    · subst n;rw [if_pos rfl,raw.lows,Wire.raw_low]
      congr 1;omega
    · subst n;rw [if_neg (out_dist (by omega) (by omega) (by omega)),if_pos rfl,raw.highs,Wire.raw_high]
      congr 1;omega
  · intro q lo hi
    unfold lowMem;rw [g.2.1,g.1]
    have ne0:SignWireBit.addr q≠outWord (2+2*i.val):=out_dist (by omega) (by omega) (by omega)
    have ne1:SignWireBit.addr q≠outWord (3+2*i.val):=out_dist (by omega) (by omega) (by omega)
    rw [if_neg ne0,if_neg ne1];exact acc.bits q lo hi

theorem slot_stream (s : MachineState) (w : Wire.Signature) (i : Fin 180) (raw : Raw s w)
    (acc : Stream s w (2+2*i.val) (SignWireHigh.writtenBit i.val)) :
    Stored (nextMem s i) w (2+2*(i.val+1)) (SignWireHigh.writtenBit (i.val+1)) := by
  have g:=addresses i
  have low:=low_stream s w i raw _ acc
  unfold nextMem;rw [←g.2.2.2.2]
  cases e:Wire.lane i with
  | none =>exact low
  | some j =>
    have c:=VerifyWireHigh.cursor_lane i
    simp only [e,Option.map_some,Option.isSome_some,if_true,Option.some.injEq] at c
    have bit: (s.getMem (src i+16)).getLsbD 0=w.getLsbD (SignWireHigh.writtenBit i.val) := by
      rw [raw.tops,Wire.raw_top w i j e,BitVec.getLsbD_extractLsb']
      simp only [Nat.zero_lt_succ,decide_true,Bool.true_and,Nat.add_zero]
      rw [c];rfl
    exact appendBit _ w _ _ _ (by omega) g.2.2.2.1 g.2.2.1 bit low

theorem slot_outside (s : MachineState) (i : Fin 180) (a : Word) (out:outside a) : nextMem s i a=s.getMem a := by
  have g:=addresses i
  have zero:lowMem s i a=s.getMem a := by
    unfold lowMem;rw [g.2.1,g.1,if_neg (outside_ne out _ (by omega)),if_neg (outside_ne out _ (by omega))]
  unfold nextMem;split
  next =>
    unfold SignWireBit.ram
    have ne:a≠SignWireBit.addr (SignWireHigh.writtenBit i.val):=outside_ne out _ (by have b:=g.2.2.1;omega)
    rw [if_neg ne]
    exact zero
  next=>exact zero
end ShrincsGolfCandidate.Sparse2928.SignWireState
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireState.slot_stream
