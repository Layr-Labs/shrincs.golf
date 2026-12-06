import ShrincsGolfCandidate.Caps2833.Cdf.HeaderState
import ShrincsGolfCandidate.Caps2833.Cdf.WidthCommon

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv CdfProbe RomParams
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem run18Pos (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) (h : active s) :
    Steps (image sg) (st18 s) 1 1 (st19 s) := by
  have p := pc18 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 18 0x07fb7a63#32 rfl (st18 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .geu .x22 .x31 116#64)) rfl]
  have cmp : CmpOp.eval .geu ((st18 s).getReg .x22) ((st18 s).getReg .x31)=false := by
    change (!decide (active s))=_
    simp [h]
  simp only [Micro.exec,cmp];rfl
theorem run18Neg (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) (h : ¬active s) :
    Steps (image sg) (st18 s) 1 1 (early s) := by
  have p := pc18 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 18 0x07fb7a63#32 rfl (st18 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .geu .x22 .x31 116#64)) rfl]
  have cmp : CmpOp.eval .geu ((st18 s).getReg .x22) ((st18 s).getReg .x31)=true := by
    change (!decide (active s))=_
    simp [h]
  simp only [Micro.exec,cmp];rfl
theorem run19 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) (h : accessValid (addr19 s) 2=true) :
    Steps (image sg) (st19 s) 1 1 (st20 s) := by
  have p := pc19 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 19 0x0003dc83#32 rfl (st19 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .hu .x25 .x7 0#64)) rfl]
  change (if accessValid (addr19 s) 2 then some _ else none) = some _
  rw [h];rfl
theorem run20 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st20 s) 1 1 (st21 s) := by
  have p := pc20 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 20 0x017713bb#32 rfl (st20 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x7 (.w .sll) (.reg .x14) (.reg .x23))) rfl]
  rfl
theorem run21 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st21 s) 1 1 (st22 s) := by
  have p := pc21 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 21 0xfff3cc13#32 rfl (st21 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x24 .xor (.reg .x7) (.imm 18446744073709551615#64))) rfl]
  rfl
theorem run22 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st22 s) 1 1 (st23 s) := by
  have p := pc22 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 22 0x01df8d3b#32 rfl (st22 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x26 (.w .add) (.reg .x31) (.reg .x29))) rfl]
  rfl
theorem run23 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) (h : accessValid (addr23 s) 8=true) :
    Steps (image sg) (st23 s) 1 1 (st24 s) := by
  have p := pc23 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 23 0x00013383#32 rfl (st23 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .d .x7 .x2 0#64)) rfl]
  change (if accessValid (addr23 s) 8 then some _ else none) = some _
  rw [h];rfl
theorem run24 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st24 s) 1 1 (st25 s) := by
  have p := pc24 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 24 0x01938cb3#32 rfl (st24 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x25 .add (.reg .x7) (.reg .x25))) rfl]
  rfl
theorem run25 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st25 s) 1 1 (st26 s) := by
  have p := pc25 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 25 0x01887db3#32 rfl (st25 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x27 .and (.reg .x16) (.reg .x24))) rfl]
  rfl
theorem run26 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st26 s) 1 1 (st27 s) := by
  have p := pc26 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 26 0x0080006f#32 rfl (st26 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.jal .x0 8#64)) rfl]
  rfl
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv CdfProbe RomParams
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem run0 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st0 s) 1 4 (st1 s) := by
  have p := pc0 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 0 0x027603b3#32 rfl (st0 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x7 .mul (.reg .x12) (.reg .x7))) rfl]
  rfl
theorem run1 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st1 s) 1 1 (st2 s) := by
  have p := pc1 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 1 0x007e03b3#32 rfl (st1 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x7 .add (.reg .x28) (.reg .x7))) rfl]
  rfl
theorem run2 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) (h : accessValid (addr2 s) 1=true) :
    Steps (image sg) (st2 s) 1 1 (st3 s) := by
  have p := pc2 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 2 0x0043cb83#32 rfl (st2 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .bu .x23 .x7 4#64)) rfl]
  change (if accessValid (addr2 s) 1 then some _ else none) = some _
  rw [h];rfl
theorem run3 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st3 s) 1 1 (st4 s) := by
  have p := pc3 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 3 0x010f9833#32 rfl (st3 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x16 .sll (.reg .x31) (.reg .x16))) rfl]
  rfl
theorem run4 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) (h : accessValid (addr4 s) 2=true) :
    Steps (image sg) (st4 s) 1 1 (st5 s) := by
  have p := pc4 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 4 0x0023df83#32 rfl (st4 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .hu .x31 .x7 2#64)) rfl]
  change (if accessValid (addr4 s) 2 then some _ else none) = some _
  rw [h];rfl
theorem run5 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st5 s) 1 1 (st6 s) := by
  have p := pc5 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 5 0x010ee833#32 rfl (st5 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x16 .or (.reg .x29) (.reg .x16))) rfl]
  rfl
theorem run6 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st6 s) 1 1 (st7 s) := by
  have p := pc6 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 6 0x017859bb#32 rfl (st6 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x19 (.w .srl) (.reg .x16) (.reg .x23))) rfl]
  rfl
theorem run7 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st7 s) 1 1 (st8 s) := by
  have p := pc7 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 7 0x0049de9b#32 rfl (st7 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x29 (.w .srl) (.reg .x19) (.imm 4#64))) rfl]
  rfl
theorem run8 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st8 s) 1 1 (st9 s) := by
  have p := pc8 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 8 0x01fe8eb3#32 rfl (st8 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x29 .add (.reg .x29) (.reg .x31))) rfl]
  rfl
theorem run9 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st9 s) 1 1 (st10 s) := by
  have p := pc9 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 9 0x01400f93#32 rfl (st9 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x31 .add (.reg .x0) (.imm 20#64))) rfl]
  rfl
theorem run10 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st10 s) 1 4 (st11 s) := by
  have p := pc10 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 10 0x03fe8eb3#32 rfl (st10 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x29 .mul (.reg .x29) (.reg .x31))) rfl]
  rfl
theorem run11 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st11 s) 1 1 (st12 s) := by
  have p := pc11 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 11 0x01df0fb3#32 rfl (st11 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x31 .add (.reg .x30) (.reg .x29))) rfl]
  rfl
theorem run12 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) (h : accessValid (addr12 s) 2=true) :
    Steps (image sg) (st12 s) 1 1 (st13 s) := by
  have p := pc12 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 12 0x000fde83#32 rfl (st12 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .hu .x29 .x31 0#64)) rfl]
  change (if accessValid (addr12 s) 2 then some _ else none) = some _
  rw [h];rfl
theorem run13 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st13 s) 1 1 (st14 s) := by
  have p := pc13 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 13 0x00f9f993#32 rfl (st13 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x19 .and (.reg .x19) (.imm 15#64))) rfl]
  rfl
theorem run14 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st14 s) 1 1 (st15 s) := by
  have p := pc14 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 14 0x013f8fb3#32 rfl (st14 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x31 .add (.reg .x31) (.reg .x19))) rfl]
  rfl
theorem run15 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) (h : accessValid (addr15 s) 1=true) :
    Steps (image sg) (st15 s) 1 1 (st16 s) := by
  have p := pc15 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 15 0x002fcb03#32 rfl (st15 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .bu .x22 .x31 2#64)) rfl]
  change (if accessValid (addr15 s) 1 then some _ else none) = some _
  rw [h];rfl
theorem run16 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) (h : accessValid (addr16 s) 1=true) :
    Steps (image sg) (st16 s) 1 1 (st17 s) := by
  have p := pc16 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 16 0x003fcf83#32 rfl (st16 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .bu .x31 .x31 3#64)) rfl]
  change (if accessValid (addr16 s) 1 then some _ else none) = some _
  rw [h];rfl
theorem run17 (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x3340) :
    Steps (image sg) (st17 s) 1 1 (st18 s) := by
  have p := pc17 sg s pc
  have fetchEq:=CodeAt.fetch_at (code sg) 17 0x01db09bb#32 rfl (st17 s) (p.trans (by cases sg <;>rfl))
  refine Steps.step fetchEq ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x19 (.w .add) (.reg .x22) (.reg .x29))) rfl]
  rfl
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv F5_2871.Machine.CommonSub CdfProbe RomParams CdfRom
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Inputs (sg route : Bool) (j : Fin 12) (rk : F5Caps2833.Occupancy.Rank j) (s : MachineState) : Prop where
  row : s.getReg .x12=.ofNat 64 j.val
  stride : s.getReg .x7=6#64
  rows : s.getReg .x28=locationAt sg (rowOff sg route 0)
  groups : s.getReg .x30=locationAt sg (offsetOf sg 0xffd82c 0xffd832)
  ones : s.getReg .x14=0xffffffffffffffff#64
  stack : accessValid (s.getReg .x2) 8=true
  low : s.getMem (s.getReg .x2)=locationAt sg (offsetOf sg 0xffdf0c 0xffdf12)
  rank : s.getReg .x29 ||| ((s.getReg .x31) <<< ((s.getReg .x16).toNat%64))=.ofNat 64 rk.val
  rom : Loaded sg s

theorem loc_add (sg : Bool) (i j : Nat) : locationAt sg i + .ofNat 64 j = locationAt sg (i+j) := by
  simp only [locationAt,BitVec.ofNat_add,BitVec.add_assoc]

theorem halfAccess (sg : Bool) (o : Nat) (al : o%2=0) (bound : o+2≤sizeFor sg) :
    accessValid (locationAt sg o) 2=true := by
  have total : (baseFor sg).toNat+sizeFor sg=16777216 := by cases sg <;> decide
  have even : (baseFor sg).toNat%2=0 := by cases sg <;> decide
  apply accessValid_of_nat
  · rw [show (locationAt sg o).toNat=(baseFor sg).toNat+o from addrValue _ _ (by omega)]
    change _≤16777216; omega
  · rw [show (locationAt sg o).toNat=(baseFor sg).toNat+o from addrValue _ _ (by omega)]
    omega

theorem geom (sg r : Bool) (j : Fin 12) :
    (descriptor r j).bits<16 ∧ F5Caps2833.Occupancy.rankCount j.val≤65536 ∧
    rowOff sg r j%2=0 ∧ rowOff sg r j+6≤sizeFor sg := by
  have cert : ∀ (sg r : Bool) (j : Fin 12), (descriptor r j).bits<16 ∧
    F5Caps2833.Occupancy.rankCount j.val≤65536 ∧ rowOff sg r j%2=0 ∧
    rowOff sg r j+6≤sizeFor sg := by decide +kernel
  exact cert sg r j

theorem zero_small {k : Nat} (x : BitVec k) (sz : k ≤ 64) :
    (x.zeroExtend 64).toNat=x.toNat := by
  change (x.setWidth 64).toNat=_
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) sz))]

theorem zero_nat {k : Nat} (x : BitVec k) (v : Nat) (h : x.toNat=v) : x.zeroExtend 64=.ofNat 64 v := by
  subst v
  apply BitVec.eq_of_toNat_eq
  change (x.setWidth 64).toNat=_
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]

theorem maskWord (x : Word) (k : Nat) (small : k < 64) :
  x &&& (.ofNat 64 (2^k-1))=.ofNat 64 (x.toNat%2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_and_mask_toNat _ _ (by omega),BitVec.toNat_ofNat]
  have h : x.toNat%2^k<2^64 := (Nat.mod_lt _ (Nat.two_pow_pos k)).trans (Nat.pow_lt_pow_right (by decide) small)
  rw [Nat.mod_eq_of_lt h]

theorem add_small (x y : Word) (bound : x.toNat+y.toNat<2^31) :
    BinOp.eval (.w .add) x y=.ofNat 64 (x.toNat+y.toNat) := by
  have pair : BinOp.eval (.w .add) x y=BinOp.eval (.w .srl) (x+y) 0#64 := by
    change ((x.truncate 32+y.truncate 32).signExtend 64)=(((x+y).truncate 32) >>> (0 : Nat)).signExtend 64
    rw [BitVec.ushiftRight_zero]
    exact congrArg (BitVec.signExtend 64) (BitVec.setWidth_add x y (by decide : 32 ≤ 64)).symm
  have restore (a : Word) : a = .ofNat 64 a.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.isLt]
  have sum : x+y=BitVec.ofNat 64 (x.toNat+y.toNat) := by
    rw [BitVec.ofNat_add]
    exact congrArg₂ (·+·) (restore x) (restore y)
  rw [pair,sum]
  simpa using Verify.PathMath.srlw (x.toNat+y.toNat) 0 bound (by decide)

theorem word_mask (k : Nat) (small : k < 16) :
  BinOp.eval .xor (BinOp.eval (.w .sll) 0xffffffffffffffff#64 (.ofNat 64 k)) 0xffffffffffffffff#64
    = .ofNat 64 (2^k-1) := by
  have cert : ∀ k : Fin 16, BinOp.eval .xor (BinOp.eval (.w .sll) 0xffffffffffffffff#64 (.ofNat 64 k.val))
    0xffffffffffffffff#64 = .ofNat 64 (2^k.val-1) := by decide +kernel
  exact cert ⟨_,small⟩

#print axioms add_small
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv CdfProbe RomParams CdfRom
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Addresses (sg route : Bool) (j : Fin 12) (rk : F5Caps2833.Occupancy.Rank j) (s : MachineState) : Prop where
  row : v1 s=locationAt sg (rowOff sg route j)
  bits : v2 s=.ofNat 64 (descriptor route j).bits
  bytes : v19 s=.ofNat 64 (descriptor route j).bytes
  rank : v5 s=.ofNat 64 rk.val
  directory : v11 s=locationAt sg (groupOff sg (descriptor route j) (rk.val/2^(descriptor route j).bits))
  offsets : v14 s=locationAt sg (groupOff sg (descriptor route j) (rk.val/2^(descriptor route j).bits) +
    (rk.val/2^(descriptor route j).bits)%16)

theorem addresses {sg route : Bool} {j : Fin 12} {rk : F5Caps2833.Occupancy.Rank j} {s : MachineState}
    (i : Inputs sg route j rk s) : Addresses sg route j rk s := by
  let row:=descriptor route j
  let bin:=rk.val/2^row.bits
  have g:=geom sg route j
  have rkSmall:rk.val<2^31:=by have b:=rk.isLt;change rk.val<F5Caps2833.Occupancy.rankCount j.val at b;omega
  have binSmall:bin<2^31:=(Nat.div_le_self _ _).trans_lt rkSmall
  have width:row.bits<16:=g.1
  have rowA:v1 s=locationAt sg (rowOff sg route j) := by
    change s.getReg .x28+(s.getReg .x12*s.getReg .x7)=_
    rw [i.rows,i.row,i.stride,show 6#64=BitVec.ofNat 64 6 by rfl,←BitVec.ofNat_mul,loc_add]
    apply congrArg (locationAt sg)
    simp only [rowOff,Fin.val_zero,Nat.add_zero,Nat.mul_add]
    omega
  have rowData:=row_load i.rom route j
  have bits : v2 s=.ofNat 64 row.bits := by
    apply zero_nat
    rw [rowA,show 4#64=BitVec.ofNat 64 4 by rfl,loc_add]
    exact congrArg Row.bits rowData
  have groups : v4 s=.ofNat 64 row.groups := by
    apply zero_nat
    rw [rowA,show 2#64=BitVec.ofNat 64 2 by rfl,loc_add]
    exact congrArg Row.groups rowData
  have bytes : v19 s=.ofNat 64 row.bytes := by
    apply zero_nat
    rw [rowA,BitVec.add_zero]
    exact congrArg Row.bytes rowData
  have vr : v5 s=.ofNat 64 rk.val:=i.rank
  have b : v6 s=.ofNat 64 bin := by
    rw [v6,vr,bits];exact Verify.PathMath.srlw _ _ rkSmall (by omega)
  have part : v7 s=.ofNat 64 (bin/16) := by
    rw [v7,b];exact Verify.PathMath.srlw _ 4 binSmall (by decide)
  have factor : v9 s=20#64:=by rfl
  have grp : v11 s=locationAt sg (groupOff sg row bin) := by
    change s.getReg .x30+((v7 s+v4 s)*v9 s)=_
    rw [i.groups,part,groups,factor,←BitVec.ofNat_add,show 20#64=BitVec.ofNat 64 20 by rfl,
      ←BitVec.ofNat_mul,loc_add]
    apply congrArg (locationAt sg)
    simp only [groupOff,Nat.add_comm (bin/16) row.groups,Nat.mul_comm 20]
  have low : v13 s=.ofNat 64 (bin%16) := by
    change v6 s &&& 15#64=_
    rw [show 15#64=BitVec.ofNat 64 (2^4-1) by rfl,maskWord _ _ (by decide),b,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega:bin<2^64)]
    rfl
  refine ⟨rowA,bits,bytes,vr,grp,?_⟩
  change v11 s+v13 s=_
  rw [grp,low,loc_add]

#print axioms addresses
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv CdfProbe RomParams CdfRom
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def sides (sg r : Bool) (j : Fin 12) (rank : Nat) :=
  rangeAt sg (descriptor r j) (rank/2^(descriptor r j).bits)

theorem accesses {sg r : Bool} {j : Fin 12} {rk : F5Caps2833.Occupancy.Rank j} {s : MachineState}
    (i : Inputs sg r j rk s) (a : Addresses sg r j rk s) : ValidPrefix s ∧ ValidTail s := by
  let row:=descriptor r j
  let bin:=rk.val/2^row.bits
  have g:=geom sg r j
  have room:=range_bound sg r j bin (insideBin r j rk)
  change groupOff sg row bin+19<sizeFor sg at room
  have alignment:=range_aligned sg row bin
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  · rw [addr2,a.row,show 4#64=BitVec.ofNat 64 4 by rfl,loc_add]
    apply byteAccess;omega
  · rw [addr4,a.row,show 2#64=BitVec.ofNat 64 2 by rfl,loc_add]
    apply halfAccess <;>omega
  · rw [addr12,a.directory,BitVec.add_zero]
    exact halfAccess sg (groupOff sg row bin) alignment (by omega)
  · rw [addr15,a.offsets,show 2#64=BitVec.ofNat 64 2 by rfl,loc_add]
    apply byteAccess;change groupOff sg row bin+bin%16+2<sizeFor sg;omega
  · rw [addr16,a.offsets,show 3#64=BitVec.ofNat 64 3 by rfl,loc_add]
    apply byteAccess;change groupOff sg row bin+bin%16+3<sizeFor sg;omega
  · rw [addr19,a.row,BitVec.add_zero]
    exact halfAccess sg _ g.2.2.1 (by omega)
  · simpa only [addr23,BitVec.add_zero] using i.stack

theorem side_values {sg r : Bool} {j : Fin 12} {rk : F5Caps2833.Occupancy.Rank j} {s : MachineState}
    (i : Inputs sg r j rk s) (a : Addresses sg r j rk s) :
    v17 s=.ofNat 64 (sides sg r j rk.val).1 ∧ v22 s=.ofNat 64 (sides sg r j rk.val).2 ∧
    (active s ↔ (sides sg r j rk.val).1<(sides sg r j rk.val).2) := by
  let row:=descriptor r j
  let bin:=rk.val/2^row.bits
  let addr:=groupOff sg row bin
  let off:=addr+2+bin%16
  let base:=(s.getHalfword (locationAt sg addr)).toNat
  let d0:=(s.getByte (locationAt sg off)).toNat
  let d1:=(s.getByte (locationAt sg (off+1))).toNat
  have ram : (base+d0,base+d1)=sides sg r j rk.val :=
    range_read i.rom row bin (range_aligned sg row bin) (range_bound sg r j bin (insideBin r j rk))
  have pre0 : (v12 s).toNat=base := by simp only [v12,a.directory,BitVec.add_zero,zero_small _ (by decide : 16≤64)];rfl
  have pre1 : (v15 s).toNat=d0 := by
    rw [v15,zero_small _ (by decide : 8≤64),a.offsets,show 2#64=BitVec.ofNat 64 2 by rfl,loc_add]
    dsimp only [d0,off];congr 3;change addr+bin%16+2=addr+2+bin%16;omega
  have pre2 : (v16 s).toNat=d1 := by
    rw [v16,zero_small _ (by decide : 8≤64),a.offsets,show 3#64=BitVec.ofNat 64 3 by rfl,loc_add]
    dsimp only [d1,off];congr 3;change addr+bin%16+3=addr+2+bin%16+1;omega
  have sm : base<65536 := (s.getHalfword (locationAt sg addr)).isLt
  have sm0 : d0<256 := (s.getByte (locationAt sg off)).isLt
  have sm1 : d1<256 := (s.getByte (locationAt sg (off+1))).isLt
  have lo : base+d0=(sides sg r j rk.val).1 := congrArg Prod.fst ram
  have hi : base+d1=(sides sg r j rk.val).2 := congrArg Prod.snd ram
  refine ⟨?_,?_,?_⟩
  · rw [v17,add_small _ _ (by omega),pre0,pre1,Nat.add_comm,lo]
  · rw [v22,add_small _ _ (by omega),pre0,pre2,Nat.add_comm,hi]
  · rw [active,pre1,pre2,←lo,←hi];omega

theorem environment {sg r : Bool} {j : Fin 12} {rk : F5Caps2833.Occupancy.Rank j} {s : MachineState}
    (i : Inputs sg r j rk s) (a : Addresses sg r j rk s) :
    Env sg (descriptor r j) (rk.val%2^(descriptor r j).bits)
      (sides sg r j rk.val).1 (sides sg r j rk.val).2 (st27 s) := by
  obtain ⟨lo,hi,_⟩:=side_values i a
  have g:=geom sg r j
  have mask : v21 s=.ofNat 64 (2^(descriptor r j).bits-1) := by
    rw [v21,v20,i.ones,a.bits];exact word_mask _ g.1
  refine ⟨lo,hi,a.bits,mask,?_,?_,loaded_mem i.rom (fun _=>rfl)⟩
  · change v23 s+v19 s=_
    rw [v23,BitVec.add_zero,i.low,a.bytes,loc_add]
  · change v5 s &&& v21 s=_
    rw [mask,maskWord _ _ (by omega),a.rank,BitVec.toNat_ofNat]
    have lt:=rk.isLt
    change rk.val<F5Caps2833.Occupancy.rankCount j.val at lt
    rw [Nat.mod_eq_of_lt (by omega:rk.val<2^64)]

#print axioms environment
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv CdfProbe RomParams
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def changes : List Reg := [.x7,.x16,.x19,.x22,.x23,.x24,.x25,.x26,.x27,.x29,.x31]
theorem earlyFrame (s : MachineState) : RegsPreserved changes s (early s) ∧ (∀ a,(early s).getMem a=s.getMem a) := by
  refine ⟨?_,fun _=>rfl⟩
  intro q h;cases q <;>first | rfl | simp [changes] at h
theorem laterFrame (s : MachineState) : RegsPreserved changes s (st27 s) ∧ (∀ a,(st27 s).getMem a=s.getMem a) := by
  refine ⟨?_,fun _=>rfl⟩
  intro q h;cases q <;>first | rfl | simp [changes] at h
theorem prefixRun (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x3340) (v:ValidPrefix s) : Steps (image sg) s 18 24 (st18 s) :=
  ((((((((((((((((((run0 sg s pc).trans (run1 sg s pc)).trans (run2 sg s pc v.read2)).trans (run3 sg s pc)).trans (run4 sg s pc v.read4)).trans (run5 sg s pc)).trans (run6 sg s pc)).trans (run7 sg s pc)).trans (run8 sg s pc)).trans (run9 sg s pc)).trans (run10 sg s pc)).trans (run11 sg s pc)).trans (run12 sg s pc v.read12)).trans (run13 sg s pc)).trans (run14 sg s pc)).trans (run15 sg s pc v.read15)).trans (run16 sg s pc v.read16)).trans (run17 sg s pc))
theorem empty_run (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x3340) (v:ValidPrefix s) (h:¬active s) : Steps (image sg) s 19 25 (early s) :=
  (prefixRun sg s pc v).trans (run18Neg sg s pc h)
theorem full_run (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x3340) (v:ValidPrefix s) (w:ValidTail s) (h:active s) : Steps (image sg) s 27 33 (st27 s) :=
  (prefixRun sg s pc v).trans (((((((((run18Pos sg s pc h).trans (run19 sg s pc w.read19)).trans (run20 sg s pc)).trans (run21 sg s pc)).trans (run22 sg s pc)).trans (run23 sg s pc w.read23)).trans (run24 sg s pc)).trans (run25 sg s pc)).trans (run26 sg s pc))
#print axioms empty_run
#print axioms full_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv CdfProbe RomParams CdfRom
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Both frozen images either bypass the search with the final row index or furnish
the complete data and register contract at the first (unguarded) binary-search probe. -/
theorem prepare {sg r : Bool} {j : Fin 12} {rk : F5Caps2833.Occupancy.Rank j} {s : MachineState}
    (pc : s.pc=atPC sg 0x3340) (i : Inputs sg r j rk s) :
    let row:=descriptor r j
    let range:=sides sg r j rk.val
    let idx:=Rows.select (Rows.cells r j.val).2 rk.val 12 0 (Rows.cells r j.val).1
    if range.1<range.2 then
      Steps (image sg) s 27 33 (st27 s) ∧ (st27 s).pc=atPC sg 0x33b0 ∧
      Env sg row (rk.val%2^row.bits) range.1 range.2 (st27 s) ∧
      RegsPreserved changes s (st27 s) ∧ (∀ a,(st27 s).getMem a=s.getMem a)
    else
      Steps (image sg) s 19 25 (early s) ∧ (early s).pc=atPC sg 0x33fc ∧
      (early s).getReg .x19=.ofNat 64 idx ∧ RegsPreserved changes s (early s) ∧
      (∀ a,(early s).getMem a=s.getMem a) := by
  let row:=descriptor r j
  let range:=sides sg r j rk.val
  let a:=addresses i
  obtain ⟨before,after⟩:=accesses i a
  obtain ⟨lo,_,guard⟩:=side_values i a
  dsimp only
  split
  · rename_i h
    exact ⟨full_run sg s pc before after (guard.mpr h),pc27 sg s pc,environment i a,laterFrame s⟩
  · rename_i h
    have reduce : find sg row (rk.val%2^row.bits) 5 range.1 range.2=range.1 := by
      rw [find,if_neg h]
    have index:=find_five_eq sg r j rk
    change find sg row (rk.val%2^row.bits) 5 range.1 range.2=_ at index
    rw [reduce] at index
    exact ⟨empty_run sg s pc before (fun v=>h (guard.mp v)),pcEarly sg s pc,
      lo.trans (congrArg (BitVec.ofNat 64) index),earlyFrame s⟩

/-- At row-loop entry all directory and low-payload accesses are justified by the
actual loaded image. At the suffix-unranking entry x19 holds the semantic row index. -/
theorem select {sg r : Bool} {j : Fin 12} {rk : F5Caps2833.Occupancy.Rank j} {s : MachineState}
    (pc : s.pc=atPC sg 0x3340) (i : Inputs sg r j rk s) :
    ∃ (t : MachineState) (k c : Nat), Steps (image sg) s k c t ∧ k≤c ∧ c≤138 ∧
      t.pc=atPC sg 0x33fc ∧
      t.getReg .x19=.ofNat 64 (Rows.select (Rows.cells r j.val).2 rk.val 12 0 (Rows.cells r j.val).1) ∧
      RegsPreserved changes s t ∧ (∀ a,t.getMem a=s.getMem a) := by
  have setup:=prepare pc i
  dsimp only at setup
  split at setup
  · rename_i active
    obtain ⟨header,next,env,frame,mem⟩:=setup
    let row:=descriptor r j
    let b:=rk.val/2^row.bits
    let n:=(Rows.cells r j.val).1
    let sides':=sides sg r j rk.val
    have geom:=geom sg r j
    have rt:row.bits<16:=geom.1
    have boundN:n<4096:=by
      have cert : ∀ (r : Bool) (j : Fin 12),(Rows.cells r j.val).1<4096 := by decide +kernel
      exact cert r j
    have key:rk.val%2^row.bits<2^64:= (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (Nat.pow_lt_pow_right (by decide) (by omega))
    have mult : ∀u<n,u*row.bits<2^31:=by
      intro u hu
      have m:=Nat.mul_le_mul (show u≤4096 by omega) (show row.bits≤16 by omega)
      omega
    have bin:=insideBin r j rk
    have check:=directoryAll sg r j b bin
    simp only [checkRange,Bool.and_eq_true,CdfRom.edge,decide_eq_true_eq] at check
    have width:=width_le sg r j b bin
    obtain ⟨t,k,c,walk,cheap,maxC,done,eq,live,untouched⟩:=CdfProbe.first sg row
      (rk.val%2^row.bits) n key (by omega) mult rt (low_bound sg r j) sides'.1 sides'.2
      active check.2.1 width (st27 s) next env
    have answer:=eq.low
    rw [show find sg row (rk.val%2^row.bits) 5 sides'.1 sides'.2 =
      Rows.select (Rows.cells r j.val).2 rk.val 12 0 n from find_five_eq sg r j rk] at answer
    exact ⟨t,27+k,33+c,header.trans walk,by omega,by omega,done,answer,
      frame.trans live (by decide) (by decide),fun a=>(untouched a).trans (mem a)⟩
  · obtain ⟨walk,done,answer,frame,mem⟩:=setup
    exact ⟨_,19,25,walk,by decide,by decide,done,answer,frame,mem⟩

#print axioms prepare
#print axioms select
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
end
