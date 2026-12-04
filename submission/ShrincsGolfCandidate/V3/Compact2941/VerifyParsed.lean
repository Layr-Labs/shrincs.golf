import ShrincsGolfCandidate.V3.Compact2941.VerifyReady
import ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude

namespace ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Wire VerifyFieldBits VerifyInput
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

abbrev W := BitVec.ofNat 64
def lowNat (q : ShortParts) (l : Fin 4) : Nat :=
  ![q.counters.l0.toNat,q.counters.l1.toNat,q.counters.l2.toNat,q.counters.l3.toNat] l
def middle (q : ShortParts) (l : Fin 4) : Nat :=
  let u := q.counters.mixed.toNat
  ![u%25,u/25%28,u/700%34,u/23800%41] l
def rank (q : ShortParts) : Nat := q.counters.mixed.toNat/975800

structure Parsed (s : MachineState) (q : ShortParts) : Prop where
  group : s.getMem 0x2400 = W (16*q.group.toNat)
  flags : s.getMem 0x2408 = q.bgs.setWidth 64
  masks : ∀ l : Fin 4, s.getMem (W (0x2410+8*l.val)) = mask q l
  lows : ∀ l : Fin 4, s.getMem (W (0x2600+8*l.val)) = W (lowNat q l)
  middles : ∀ l : Fin 4, s.getMem (W (0x2620+8*l.val)) = W (middle q l)

theorem Parsed.move {s t : MachineState} {q : ShortParts} (p : Parsed s q) (e : ∀ a,t.getMem a=s.getMem a) :
    Parsed t q := ⟨(e _).trans p.group,(e _).trans p.flags,
      fun l => (e _).trans (p.masks l), fun l => (e _).trans (p.lows l),fun l => (e _).trans (p.middles l)⟩

private theorem read_mask0 (s : MachineState) : (unpack.res.toState s).getMem 0x2410 = (s.getMem 0xbe0) &&& 2097151 := rfl
private theorem read_mask2 (s : MachineState) : (unpack.res.toState s).getMem 0x2420 = ((s.getMem 0xbe0) >>> 21) &&& 1048575 := rfl
private theorem read_mask1 (s : MachineState) : (unpack.res.toState s).getMem 0x2418 = ((s.getMem 0xbe0) >>> 41) &&& 4194303 := rfl
private theorem read_mask3 (s : MachineState) : (unpack.res.toState s).getMem 0x2428 = ((s.getMem 0xbe0) >>> 63) ||| (((s.getMem 0xbe8) <<< 43) >>> 42) := rfl
private theorem read_flags (s : MachineState) : (unpack.res.toState s).getMem 0x2408 = ((s.getMem 0xbe8) >>> 21) ||| (((s.getMem 0xbf0) <<< 52) >>> 9) := rfl
private theorem read_group (s : MachineState) : (unpack.res.toState s).getMem 0x2400 = ((((s.getMem 0xbf0) <<< 31) >>> 43)*16) := rfl
private theorem read_lo0 (s : MachineState) : (unpack.res.toState s).getMem 0x2600 = ((s.getMem 0xbf0) >>> 33) &&& 255 := rfl
private theorem read_lo1 (s : MachineState) : (unpack.res.toState s).getMem 0x2608 = ((s.getMem 0xbf0) >>> 41) &&& 255 := rfl
private theorem read_lo2 (s : MachineState) : (unpack.res.toState s).getMem 0x2610 = ((s.getMem 0xbf0) >>> 49) &&& 255 := rfl
private theorem read_lo3 (s : MachineState) : (unpack.res.toState s).getMem 0x2618 = ((s.getMem 0xbf0) >>> 57) ||| (((s.getMem 0xbf8) &&& 1) <<< 7) := rfl
private theorem read_mid0 (s : MachineState) : (unpack.res.toState s).getMem 0x2620 = rv64_remu ((s.getMem 0xbf8) >>> (1 : Nat)) 25 := rfl
private theorem read_mid1 (s : MachineState) : (unpack.res.toState s).getMem 0x2628 = rv64_remu (rv64_divu ((s.getMem 0xbf8) >>> (1 : Nat)) 25) 28 := rfl
private theorem read_mid2 (s : MachineState) : (unpack.res.toState s).getMem 0x2630 = rv64_remu (rv64_divu (rv64_divu ((s.getMem 0xbf8) >>> (1 : Nat)) 25) 28) 34 := rfl
private theorem read_mid3 (s : MachineState) : (unpack.res.toState s).getMem 0x2638 = rv64_remu (rv64_divu (rv64_divu (rv64_divu ((s.getMem 0xbf8) >>> (1 : Nat)) 25) 28) 34) 41 := rfl
private theorem rankReg (s : MachineState) : (unpack.res.toState s).getReg .x10 = (rv64_divu (rv64_divu (rv64_divu (rv64_divu ((s.getMem 0xbf8) >>> (1 : Nat)) 25) 28) 34) 41) := rfl

private theorem wSmall {n : Nat} (q : BitVec n) (hn : n≤64) : (q.setWidth 64).toNat = q.toNat := by
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (q.isLt.trans_le (Nat.pow_le_pow_right (by decide) hn))]

private theorem div25 (w : Word) : (rv64_divu w 25).toNat=w.toNat/25 := wordDiv_toNat w 25 (by decide) (by decide)
private theorem mod25 (w : Word) : (rv64_remu w 25).toNat=w.toNat%25 := wordRem_toNat w 25 (by decide) (by decide)
private theorem div28 (w : Word) : (rv64_divu w 28).toNat=w.toNat/28 := wordDiv_toNat w 28 (by decide) (by decide)
private theorem mod28 (w : Word) : (rv64_remu w 28).toNat=w.toNat%28 := wordRem_toNat w 28 (by decide) (by decide)
private theorem div34 (w : Word) : (rv64_divu w 34).toNat=w.toNat/34 := wordDiv_toNat w 34 (by decide) (by decide)
private theorem mod34 (w : Word) : (rv64_remu w 34).toNat=w.toNat%34 := wordRem_toNat w 34 (by decide) (by decide)
private theorem div41 (w : Word) : (rv64_divu w 41).toNat=w.toNat/41 := wordDiv_toNat w 41 (by decide) (by decide)
private theorem mod41 (w : Word) : (rv64_remu w 41).toNat=w.toNat%41 := wordRem_toNat w 41 (by decide) (by decide)

theorem parsed (m : Message) (pk : PublicKey) (q : ShortParts) :
    let s := loaded m pk (compactView.symm q)
    Parsed (unpack.res.toState s) q ∧ (unpack.res.toState s).getReg .x10 = W (rank q) := by
  intro s
  have t0 : s.getMem 0xbe0 = tword q 0 := tailRead m pk q 0
  have t1 : s.getMem 0xbe8 = tword q 1 := tailRead m pk q 1
  have t2 : s.getMem 0xbf0 = tword q 2 := tailRead m pk q 2
  have t3 : s.getMem 0xbf8 = tword q 3 := tailRead m pk q 3
  have central : s.getMem 0xbf8 >>> (1 : Nat) = q.counters.mixed.setWidth 64 := by rw [t3,mixed]
  constructor
  · constructor
    · rw [read_group,t2,VerifyFieldBits.group]
      rw [← BitVec.ofNat_toNat 64 q.group]
      change W q.group.toNat * W 16 = _
      rw [ofNat64_mul,Nat.mul_comm]
    · rw [read_flags,t1,t2,VerifyFieldBits.flags]
    · intro l
      fin_cases l
      · change (unpack.res.toState s).getMem 0x2410 = _
        rw [read_mask0,t0,VerifyFieldBits.mask0] <;> rfl
      · change (unpack.res.toState s).getMem 0x2418 = _
        rw [read_mask1,t0,VerifyFieldBits.mask1] <;> rfl
      · change (unpack.res.toState s).getMem 0x2420 = _
        rw [read_mask2,t0,VerifyFieldBits.mask2] <;> rfl
      · change (unpack.res.toState s).getMem 0x2428 = _
        rw [read_mask3,t0,t1,VerifyFieldBits.mask3] <;> rfl
    · intro l
      fin_cases l
      · change (unpack.res.toState s).getMem 0x2600 = _
        rw [read_lo0,t2,VerifyFieldBits.lo0]
        exact (BitVec.ofNat_toNat 64 q.counters.l0).symm
      · change (unpack.res.toState s).getMem 0x2608 = _
        rw [read_lo1,t2,VerifyFieldBits.lo1]
        exact (BitVec.ofNat_toNat 64 q.counters.l1).symm
      · change (unpack.res.toState s).getMem 0x2610 = _
        rw [read_lo2,t2,VerifyFieldBits.lo2]
        exact (BitVec.ofNat_toNat 64 q.counters.l2).symm
      · change (unpack.res.toState s).getMem 0x2618 = _
        rw [read_lo3,t2,t3,VerifyFieldBits.lo3]
        exact (BitVec.ofNat_toNat 64 q.counters.l3).symm
    · intro l
      fin_cases l
      · change (unpack.res.toState s).getMem 0x2620 = W (q.counters.mixed.toNat%25)
        rw [read_mid0,central]
        apply BitVec.eq_of_toNat_eq
        simp only [mod25,wSmall q.counters.mixed (by decide),BitVec.toNat_ofNat,Nat.div_div_eq_div_mul]
        omega
      · change (unpack.res.toState s).getMem 0x2628 = W (q.counters.mixed.toNat/25%28)
        rw [read_mid1,central]
        apply BitVec.eq_of_toNat_eq
        simp only [mod28,div25,wSmall q.counters.mixed (by decide),BitVec.toNat_ofNat,Nat.div_div_eq_div_mul]
        omega
      · change (unpack.res.toState s).getMem 0x2630 = W (q.counters.mixed.toNat/700%34)
        rw [read_mid2,central]
        apply BitVec.eq_of_toNat_eq
        simp only [mod34,div28,div25,wSmall q.counters.mixed (by decide),BitVec.toNat_ofNat,Nat.div_div_eq_div_mul]
        omega
      · change (unpack.res.toState s).getMem 0x2638 = W (q.counters.mixed.toNat/23800%41)
        rw [read_mid3,central]
        apply BitVec.eq_of_toNat_eq
        simp only [mod41,div34,div28,div25,wSmall q.counters.mixed (by decide),BitVec.toNat_ofNat,Nat.div_div_eq_div_mul]
        omega
  · rw [rankReg,central]
    apply BitVec.eq_of_toNat_eq
    simp only [div41,div34,div28,div25,wSmall q.counters.mixed (by decide),BitVec.toNat_ofNat,rank,Nat.div_div_eq_div_mul]
    have sm := q.counters.mixed.isLt
    omega

end ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude
