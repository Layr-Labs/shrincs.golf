import ShrincsGolfCandidate.Bgs4.Machine.WidthEmitLoop
import ShrincsGolfCandidate.Bgs4.WidthBits
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthEmit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

/-- A packed bit indexed in a little-endian array of aligned 64-bit words. -/
def atBit (mem : Mem) (base i : Nat) : Bool := (mem (BitVec.ofNat 64 (base+8*(i/64)))).getLsbD (i%64)
def Packed (mem : Mem) (p : BitVec 119) : Prop := ∀ j<119,atBit mem 0x20000 j=p.getLsbD j

private theorem blockAddr (x : Word) (base : Nat) (hb : base ≤ 131072) (hx : x.toNat<185) :
    blockAt (BitVec.ofNat 64 base) x = BitVec.ofNat 64 (base+8*(x.toNat/64)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [blockAt,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem packed_step (mem : Mem) (i : Nat) (m : Word) (hi : i<184) {p : BitVec 119} (hp : Packed mem p) :
    Packed (stepMem mem (BitVec.ofNat 64 i) m) p := by
  intro j hj
  have hi' : (BitVec.ofNat 64 i).toNat=i := by rw [BitVec.toNat_ofNat];omega
  have hp0 := blockAddr (BitVec.ofNat 64 i) 3040 (by decide) (by omega)
  rw [hi'] at hp0
  have ne : BitVec.ofNat 64 (131072+8*(j/64))≠BitVec.ofNat 64 (3040+8*(i/64)) := by
    intro h;have := congrArg BitVec.toNat h;simp only [BitVec.toNat_ofNat] at this;omega
  have nc : BitVec.ofNat 64 (131072+8*(j/64))≠0x20020#64 := by
    intro h;have := congrArg BitVec.toNat h;change (131072+8*(j/64))%2^64=131104 at this;omega
  simp only [atBit,stepMem,hp0,if_neg ne,if_neg nc]
  exact hp j hj

private theorem insert_bit (w x : Word) (p j : Nat) (hp : p<64) (hj : j<64)
    (hx : x=0#64 ∨ x=1#64) : (insert w x p).getLsbD j =
      if j=p then x.getLsbD 0 else w.getLsbD j := by
  have all : 0xffffffffffffffff#64=BitVec.allOnes 64 := rfl
  rcases hx with rfl|rfl <;>
    simp only [insert,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_xor,all,BitVec.getLsbD_allOnes,hj,
      decide_true,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_zero,BitVec.getLsbD_one,
      show 0<64 by decide,decide_true,Bool.true_and]
  all_goals by_cases he : j=p
  all_goals try (subst j;simp [hp];done)
  all_goals by_cases hl : j<p
  all_goals first | simp [he,hl,hj];done | simp [he,hl,hj,show j-p≠0 by omega]

theorem atBit_step (mem : Mem) (i j : Nat) (m : Word) (hi : i<184) (hj : j<184)
    (hc : (counter mem).toNat≤184) {p : BitVec 119} (hpack : Packed mem p) :
    atBit (stepMem mem (BitVec.ofNat 64 i) m) 3040 j =
      if j=i then (!m.getLsbD 0 && p.getLsbD (counter mem).toNat) else atBit mem 3040 j := by
  let c := counter mem
  have si : (BitVec.ofNat 64 i).toNat=i := by rw [BitVec.toNat_ofNat];omega
  have ai := blockAddr (BitVec.ofNat 64 i) 3040 (by decide) (by omega)
  rw [si] at ai
  have ac := blockAddr c 131072 (by decide) (by dsimp [c];omega)
  have nc : BitVec.ofNat 64 (3040+8*(j/64))≠0x20020#64 := by
    intro h;have := congrArg BitVec.toNat h;change (3040+8*(j/64))%2^64=131104 at this;omega
  by_cases hword : i/64=j/64
  · have hw : BitVec.ofNat 64 (3040+8*(i/64)) = BitVec.ofNat 64 (3040+8*(j/64)) := by rw [hword]
    simp only [atBit,stepMem,ai,hw,if_true,si]
    let v := (mem (blockAt 0x20000#64 c) >>> (c.toNat%64)) &&&
        (wid m &&& (if BitVec.ult c 119#64 then 1#64 else 0#64))
    have actual : v = if !m.getLsbD 0 && p.getLsbD c.toNat then 1#64 else 0#64 := by
      have hu : BitVec.ult c 119#64 = decide (c.toNat<119) := rfl
      unfold v
      rw [hu,wid_bit,ac]
      by_cases hwide : m.getLsbD 0
      · simp [hwide]
      · by_cases hs : c.toNat<119
        · have hh := hpack c.toNat hs
          change (mem (BitVec.ofNat 64 (131072+8*(c.toNat/64)))).getLsbD (c.toNat%64) = p.getLsbD c.toNat at hh
          simp only [hwide,hs,decide_true,Bool.false_eq_true,if_false,Bool.not_false,Bool.true_and,if_true]
          rw [show 1#64 &&& 1#64=1#64 by decide,BitVec.and_one_eq_setWidth_ofBool_getLsbD,BitVec.getLsbD_ushiftRight]
          change ((BitVec.ofBool ((mem _).getLsbD (c.toNat%64))).setWidth 64) = _
          rw [hh]; cases p.getLsbD c.toNat <;> rfl
        · have hz : p.getLsbD c.toNat=false := by cases hh : p.getLsbD c.toNat <;> first | rfl | exact False.elim (hs (BitVec.lt_of_getLsbD hh))
          simp [hwide,hs,hz]
    have hr : v=0#64 ∨ v=1#64 := by rw [actual];split <;> simp
    change (insert _ v (i%64)).getLsbD (j%64) = _
    rw [insert_bit _ v _ _ (by omega) (by omega) hr,actual]
    by_cases he : j=i
    · subst j; simp only [if_pos rfl]; change (if !m.getLsbD 0 && p.getLsbD c.toNat then (1#64) else 0#64).getLsbD 0 = _
      change (if !m.getLsbD 0 && p.getLsbD c.toNat then (1#64) else 0#64).getLsbD 0 = (!m.getLsbD 0 && p.getLsbD c.toNat)
      generalize (!m.getLsbD 0 && p.getLsbD c.toNat) = b; cases b <;> rfl
    · have hm : j%64≠i%64 := by omega
      simp [he,hm,atBit]
  · have ne : BitVec.ofNat 64 (3040+8*(j/64))≠BitVec.ofNat 64 (3040+8*(i/64)) := by
      intro h;have := congrArg BitVec.toNat h;simp only [BitVec.toNat_ofNat] at this;omega
    have ij : j≠i := by omega
    simp only [atBit,stepMem,ai,if_neg ne,if_neg nc,if_neg ij]

end ShrincsGolfCandidate.Bgs4.Machine.WidthEmit
