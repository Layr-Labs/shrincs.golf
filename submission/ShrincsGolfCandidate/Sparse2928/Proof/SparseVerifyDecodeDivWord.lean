import ShrincsGolfCandidate.V3.RvCommon
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeDivWord
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv
abbrev W := BitVec.ofNat 64
abbrev W32 := BitVec.ofNat 32
abbrev B : Nat := 2^32

/-- Exact 64-bit join of the incoming remainder and one low-32-bit register lane. -/
def join (r x : Word) : Word := (r <<< 32) ||| (x &&& 0xffffffff#64)

def qstep (r x den : Word) := rv64_divu (join r x) den

def rstep (r x den : Word) : Word :=
  let z:=join r x
  (((z.truncate 32) - ((qstep r x den * den).truncate 32))).signExtend 64

def firstQ (x den : Word) := (wordResult .divu (x.truncate 32) (den.truncate 32)).signExtend 64
def firstR (x den : Word) := (wordResult .remu (x.truncate 32) (den.truncate 32)).signExtend 64

private theorem shrink (v : Nat) : (W v).setWidth 32 = W32 v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd,show 2^32 ∣ 2^64 by decide]

private theorem positive (v : Nat) (h : v<2^31) : (W32 v).signExtend 64 = W v := by
  have ms : (W32 v).msb=false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : v<2^32)]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false ms,BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32≤64) (by omega : v<2^32)]

private theorem masked (x : Word) : (x &&& 0xffffffff#64)=W (x.toNat % B) := by
  change x &&& (BitVec.allOnes 32).setWidth (32+32) = _
  rw [BitVec.and_setWidth_allOnes 32 32 x]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append (x:=0#32) (y:=x.setWidth 32)]
  change (0 ||| x.toNat%2^32) = x.toNat%2^32%2^64
  simp only [Nat.zero_or,Nat.mod_eq_of_lt (by omega : x.toNat%2^32<2^64)]

theorem joined (r : Nat) (x : Word) : join (W r) x=W (r*B + x.toNat%B) := by
  unfold join
  rw [masked,BitVec.shiftLeft_eq_mul_twoPow]
  change (W r*W B ||| W (x.toNat%B)) = _
  rw [BitVec.ofNat_mul_ofNat,←BitVec.ofNat_or,Nat.mul_comm r B,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0<B)) r,Nat.mul_comm]

theorem divide (z d : Nat) (dz : 0<d) (dr : d<2^31) (zr : z<2^64) :
    rv64_divu (W z) (W d)=W (z/d) := by
  have nd : (W d == 0#64)=false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    have ne:=congrArg BitVec.toNat e
    change (d%2^64)=0 at ne
    rw [Nat.mod_eq_of_lt (by omega : d<2^64)] at ne
    omega
  rw [rv64_divu,nd,if_neg (by decide : ¬ false=true)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt zr,Nat.mod_eq_of_lt (by omega : d<2^64),Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt zr)]

private theorem subrem (z d : Nat) (dz : 0<d) (dr : d<2^31) :
    (((W z).truncate 32-(W (z/d)*W d).truncate 32)).signExtend 64=W (z%d) := by
  rw [BitVec.ofNat_mul_ofNat]
  change ((W z).setWidth 32-(W ((z/d)*d)).setWidth 32).signExtend 64=_
  rw [shrink,shrink]
  have e : W32 z=W32 (z%d)+W32 (z/d*d) := by
    rw [BitVec.ofNat_add_ofNat,Nat.mul_comm (z/d) d,Nat.mod_add_div]
  rw [e,BitVec.add_sub_cancel,positive _ ((Nat.mod_lt _ dz).trans dr)]

theorem lane (r d : Nat) (x : Word) (hr : r<d) (dr : d<2^31) :
    let z:=r*B + x.toNat%B
    qstep (W r) x (W d)=W (z/d) ∧ rstep (W r) x (W d)=W (z%d) ∧ z/d<B := by
  intro z
  have dz : 0<d := by omega
  have zl : z<d*B := by
    have room := Nat.mul_le_mul_right B (show r+1≤d by omega)
    dsimp [z,B] at *;omega
  have zb : z<2^64 := by dsimp [B] at zl;omega
  have q : qstep (W r) x (W d)=W (z/d) := by
    rw [qstep,joined]; exact divide z d dz dr zb
  refine ⟨q,?_,(Nat.div_lt_iff_lt_mul dz).mpr (Nat.mul_comm d B ▸ zl)⟩
  unfold rstep
  rw [q,joined]
  exact subrem z d dz dr

theorem first (d : Nat) (x : Word) (d2 : 2≤d) (dr : d<2^31) :
    let a:=x.toNat % B
    firstQ x (W d)= W (a/d) ∧ firstR x (W d)=W (a%d) ∧ a/d<B := by
  intro a
  have dz : 0<d := by omega
  have al : a<B := Nat.mod_lt _ (by decide)
  have ql : a/d<2^31 := (Nat.div_lt_iff_lt_mul dz).mpr <| by
    have h:=Nat.mul_le_mul_left (2^31) d2;dsimp [B] at al;omega
  have rl := (Nat.mod_lt a dz).trans dr
  have xeq : x.truncate 32=W32 a := by apply BitVec.eq_of_toNat_eq; simp [a,B,BitVec.toNat_ofNat]
  have dn : (W32 d) ≠ 0 := by
    intro e;have h:=congrArg BitVec.toNat e
    change d%B=0 at h
    rw [Nat.mod_eq_of_lt (by dsimp [B];omega : d<B)] at h
    omega
  have dw : (W d).truncate 32=W32 d:=shrink d
  have aq : W32 a / W32 d = W32 (a/d) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt al,
      Nat.mod_eq_of_lt (by dsimp [B];omega : d<B),Nat.mod_eq_of_lt (by dsimp [B];omega : a/d<B)]
  have ar : W32 a % W32 d = W32 (a%d) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt al,
      Nat.mod_eq_of_lt (by dsimp [B];omega : d<B),Nat.mod_eq_of_lt (by dsimp [B];omega : a%d<B)]
  unfold firstQ firstR
  rw [xeq,dw]
  simp only [wordResult,if_neg dn,aq,ar,positive _ ql,positive _ rl]
  exact ⟨trivial,trivial,ql.trans (by decide)⟩


end ShrincsGolfCandidate.Sparse2928.VerifyDecodeDivWord
