import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LoadAccess
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Arithmetic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCompare
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Values
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SourceRank

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open Memory ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Within (base : Word) (n : Nat) := base.toNat%8=0 ∧ base.toNat+n≤MEMORY_BYTES

theorem Within.access {base : Word} {n : Nat} (h : Within base n) (k : Nat)
    (aligned : k%4=0) (bound : k+4≤n) : accessValid (base+BitVec.ofNat 64 k) 4=true := by
  obtain ⟨al,room⟩:=h
  change base.toNat+n≤16777216 at room
  have nv : (base+BitVec.ofNat 64 k).toNat=base.toNat+k := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat
  · rw [nv]; change _ ≤ 16777216; omega
  · rw [nv]; omega

def dword (a b : BitVec 32) : Word := a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)

theorem dword_value (a b : BitVec 32) : (dword a b).toNat=a.toNat+2^32*b.toNat := by
  have A:=a.isLt; have B:=b.isLt
  simp only [dword,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat<2^64),Nat.mod_eq_of_lt (by omega : b.toNat<2^64),
    Nat.mod_eq_of_lt (show b.toNat <<< 32 < 2^64 by rw [Nat.shiftLeft_eq];omega),Nat.or_comm,
    ←Nat.shiftLeft_add_eq_or_of_lt A,Nat.shiftLeft_eq]
  omega

theorem pair_dwords (a b c d : BitVec 32) : pairNat (dword a b) (dword c d) =
    a.toNat + (b.toNat <<< 32) + (c.toNat <<< 64) + (d.toNat <<< 96) := by
  simp only [pairNat,dword_value,Nat.shiftLeft_eq]
  omega

theorem reassembled (op : Bool) (off : Nat) (width : Nat) (hw : width≤4) :
    let limb:=fun i=>if i<width then packed op (off+4*i) 32 else 0#32
    pairNat (dword (limb 0) (limb 1)) (dword (limb 2) (limb 3)) = readValue (chunkFor op) off width := by
  dsimp only
  rw [pair_dwords]
  have w : width=0 ∨ width=1 ∨ width=2 ∨ width=3 ∨ width=4 := by omega
  rcases w with rfl|rfl|rfl|rfl|rfl <;>
    simp [readValue,packed_toNat,readSmall,read32,Nat.shiftLeft_eq]

#print axioms reassembled
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignDigitStore
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x14 ∧ r≠.x15
def code : List (BitVec 32) := [0x01013703#32,0x01070733#32,0x413787bb#32]
theorem located : CodeAt signImage 8288#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1048 code (by decide) (by decide +kernel)
shrincs_block address := symRun {noAlias:=true} code 8288#64 4
theorem storeWord : CodeAt signImage 8300#64 [0x01370023#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1051 _ (by decide) (by decide +kernel)
theorem guardWord : CodeAt signImage 8304#64 [0xea07cce3#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1052 _ (by decide) (by decide +kernel)
def dest (s : MachineState) := s.getMem (s.getReg .x2+16)+s.getReg .x16

theorem run (s : MachineState) (m digit : Nat) (p : s.pc = 8288#64)
    (stk : accessValid (s.getReg .x2+16) 8=true) (out : accessValid (dest s) 1=true)
    (mass : s.getReg .x15=BitVec.ofNat 64 m) (dig : s.getReg .x19=BitVec.ofNat 64 digit)
    (inside : digit≤m) (small : m<2048) :
    ∃ t : MachineState, Steps signImage s 5 5 t ∧ t.pc=8308#64 ∧
      (∀ a,a≠alignToDword (dest s)→t.getMem a=s.getMem a) ∧
      (∀ a,a≠dest s→t.getByte a=s.getByte a) ∧ t.getByte (dest s)=BitVec.ofNat 8 digit ∧
      (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getReg .x15=BitVec.ofNat 64 (m-digit) := by
  let u:=address.res.toState s
  have ok : address.res.obligs s := by
    simp only [Result.obligs,address.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact stk
  have a:=symRun_sound address located s p ok
  change Steps signImage s 3 3 u at a
  have pu : u.pc=8300#64 := rfl
  have atAddr : u.getReg .x14=dest s := rfl
  have residual : u.getReg .x15=BitVec.ofNat 64 (m-digit) := by
    change (BinOp.w .sub).eval (s.getReg .x15) (s.getReg .x19)=_
    rw [mass,dig,word_sub_small _ _ inside small]
  have du : (u.getReg .x19).truncate 8=BitVec.ofNat 8 digit := by
    change (s.getReg .x19).truncate 8=_;rw [dig];apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  let b:=BitVec.ofNat 8 digit
  let v:=(u.setByte (dest s) b).setPC (u.pc+4)
  let i : Instruction:=.base (.SB .x14 .x19 0)
  have f : fetch signImage u=some i := by rw [storeWord.fetch u pu];rfl
  have z : ordinaryStep u i=some v := by
    rw [classify_sound (i:=i) (m:=.store .b .x14 .x19 0) rfl]
    change (if accessValid (u.getReg .x14+(0:Word)) 1 then some ((u.setByte (u.getReg .x14+0) ((u.getReg .x19).truncate 8)).setPC (u.pc+4)) else none) = some v
    rw [show u.getReg .x14+(0:Word)=u.getReg .x14 from BitVec.add_zero _,atAddr,du,out];rfl
  have st : Steps signImage u 1 1 v := Steps.step f z (.refl v)
  have pv : v.pc=8304#64 := by change u.pc+4=_;rw [pu];rfl
  let t:=v.setPC (v.pc+4)
  let jump : Instruction:=.base (.BLT .x15 .x0 0x1eb8)
  have g : fetch signImage v=some jump := by rw [guardWord.fetch v pv];rfl
  have good : (v.getReg .x15).slt (v.getReg .x0)=false := by
    change (u.getReg .x15).slt (0:Word)=false;rw [residual,small_nonnegative _ (by omega)]
  have step : ordinaryStep v jump=some t := by
    rw [classify_sound (i:=jump) (m:=.branch .lt .x15 .x0 _) rfl]
    change some (v.setPC (if (v.getReg .x15).slt (v.getReg .x0) then _ else v.pc+4))=some t
    rw [good];rfl
  have j : Steps signImage v 1 1 t:=Steps.step g step (.refl t)
  refine ⟨t,(a.trans st).trans j,?_,?_,?_,?_,?_,residual⟩
  · change v.pc+4=_;rw [pv];rfl
  · intro k ne;exact getMem_setByte_ne u _ b k ne
  · intro k ne;exact getByte_setByte_ne u _ _ b ne
  · exact getByte_setByte_eq u _ b
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignDigitStore
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLastStore
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
def frame (r : Reg) := r≠.x10 ∧ r≠.x13
theorem c0 : CodeAt signImage 8780#64 [0x01013683#32] := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1171 _ (by decide) (by decide +kernel)
theorem c1 : CodeAt signImage 8784#64 [0x00813503#32] := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1172 _ (by decide) (by decide +kernel)
theorem c2 : CodeAt signImage 8788#64 [0x00a686b3#32] := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1173 _ (by decide) (by decide +kernel)
theorem c3 : CodeAt signImage 8792#64 [0xfef68fa3#32] := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1174 _ (by decide) (by decide +kernel)
theorem run (s : MachineState) (p : s.pc = 8780#64) (buf : Word) (j m : Nat)
    (bufOnStack : s.getMem (s.getReg .x2+16)=buf) (lenOnStack : s.getMem (s.getReg .x2+8)=BitVec.ofNat 64 (j+1))
    (mass : s.getReg .x15=BitVec.ofNat 64 m) (small : m<2048) (column : j<23)
    (stk8 : accessValid (s.getReg .x2+8) 8=true) (stk16 : accessValid (s.getReg .x2+16) 8=true)
    (out : accessValid (buf+BitVec.ofNat 64 j) 1=true) :
    let a:=buf+BitVec.ofNat 64 j
    ∃ t : MachineState, Steps signImage s 4 4 t ∧ t.pc=8796#64 ∧
      (∀ k,k≠alignToDword a→t.getMem k=s.getMem k) ∧ (∀ k,k≠a→t.getByte k=s.getByte k) ∧
      t.getByte a=BitVec.ofNat 8 m ∧ (∀ r,frame r→t.getReg r=s.getReg r) := by
  let a:=(s.setReg .x13 buf).setPC 8784#64
  let b:=(a.setReg .x10 (BitVec.ofNat 64 (j+1))).setPC 8788#64
  let u:=(b.setReg .x13 (buf+BitVec.ofNat 64 (j+1))).setPC 8792#64
  have first : Steps signImage s 1 1 a := FinalRegisters.load16 c0 s p buf bufOnStack stk16
  have second : Steps signImage a 1 1 b := FinalRegisters.load8 c1 a rfl _ lenOnStack stk8
  have third : Steps signImage b 1 1 u := FinalRegisters.add c2 b rfl _ rfl
  have byte : (u.getReg .x15).truncate 8=BitVec.ofNat 8 m := by
    change (s.getReg .x15).truncate 8=_;rw [mass];apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  let t:=(u.setByte (buf+BitVec.ofNat 64 j) (BitVec.ofNat 8 m)).setPC (u.pc+4)
  have last : Steps signImage u 1 1 t := FinalByte.run c3 u rfl _ _ (FinalRegisters.finalVal buf j) byte out
  refine ⟨t,((first.trans second).trans third).trans last,rfl,?_,?_,?_,?_⟩
  · intro k ne;exact getMem_setByte_ne u _ (BitVec.ofNat 8 m) k ne
  · intro k ne;exact getByte_setByte_ne u _ _ (BitVec.ofNat 8 m) ne
  · exact getByte_setByte_eq u _ (BitVec.ofNat 8 m)
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLastStore
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Safe
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem v1_0_safe (s : MachineState) (inside : Within (s.getReg .x20) 4) : v1_0.res.obligs s := by
  simp only [Result.obligs,v1_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide)
theorem v1_4_safe (s : MachineState) (inside : Within (s.getReg .x20) 8) : v1_4.res.obligs s := by
  simp only [Result.obligs,v1_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide)
theorem v2_0_safe (s : MachineState) (inside : Within (s.getReg .x20) 8) : v2_0.res.obligs s := by
  simp only [Result.obligs,v2_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide)
theorem v2_4_safe (s : MachineState) (inside : Within (s.getReg .x20) 12) : v2_4.res.obligs s := by
  simp only [Result.obligs,v2_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_0_safe (s : MachineState) (inside : Within (s.getReg .x20) 12) : v3_0.res.obligs s := by
  simp only [Result.obligs,v3_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_4_safe (s : MachineState) (inside : Within (s.getReg .x20) 16) : v3_4.res.obligs s := by
  simp only [Result.obligs,v3_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_0_safe (s : MachineState) (inside : Within (s.getReg .x20) 16) : v4_0.res.obligs s := by
  simp only [Result.obligs,v4_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_4_safe (s : MachineState) (inside : Within (s.getReg .x20) 20) : v4_4.res.obligs s := by
  simp only [Result.obligs,v4_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide) | exact inside.access 16 (by decide) (by decide)
#print axioms v4_4_safe
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Safe
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Safe
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem v1_0_safe (s : MachineState) (inside : Within (s.getReg .x26) 4) : v1_0.res.obligs s := by
  simp only [Result.obligs,v1_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide)
theorem v1_4_safe (s : MachineState) (inside : Within (s.getReg .x26) 8) : v1_4.res.obligs s := by
  simp only [Result.obligs,v1_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide)
theorem v2_0_safe (s : MachineState) (inside : Within (s.getReg .x26) 8) : v2_0.res.obligs s := by
  simp only [Result.obligs,v2_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide)
theorem v2_4_safe (s : MachineState) (inside : Within (s.getReg .x26) 12) : v2_4.res.obligs s := by
  simp only [Result.obligs,v2_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_0_safe (s : MachineState) (inside : Within (s.getReg .x26) 12) : v3_0.res.obligs s := by
  simp only [Result.obligs,v3_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_4_safe (s : MachineState) (inside : Within (s.getReg .x26) 16) : v3_4.res.obligs s := by
  simp only [Result.obligs,v3_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_0_safe (s : MachineState) (inside : Within (s.getReg .x26) 16) : v4_0.res.obligs s := by
  simp only [Result.obligs,v4_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_4_safe (s : MachineState) (inside : Within (s.getReg .x26) 20) : v4_4.res.obligs s := by
  simp only [Result.obligs,v4_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide) | exact inside.access 16 (by decide) (by decide)
#print axioms v4_4_safe
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Safe
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Safe
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem v1_0_safe (s : MachineState) (inside : Within (s.getReg .x21) 4) : v1_0.res.obligs s := by
  simp only [Result.obligs,v1_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide)
theorem v1_4_safe (s : MachineState) (inside : Within (s.getReg .x21) 8) : v1_4.res.obligs s := by
  simp only [Result.obligs,v1_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide)
theorem v2_0_safe (s : MachineState) (inside : Within (s.getReg .x21) 8) : v2_0.res.obligs s := by
  simp only [Result.obligs,v2_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide)
theorem v2_4_safe (s : MachineState) (inside : Within (s.getReg .x21) 12) : v2_4.res.obligs s := by
  simp only [Result.obligs,v2_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_0_safe (s : MachineState) (inside : Within (s.getReg .x21) 12) : v3_0.res.obligs s := by
  simp only [Result.obligs,v3_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_4_safe (s : MachineState) (inside : Within (s.getReg .x21) 16) : v3_4.res.obligs s := by
  simp only [Result.obligs,v3_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_0_safe (s : MachineState) (inside : Within (s.getReg .x21) 16) : v4_0.res.obligs s := by
  simp only [Result.obligs,v4_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_4_safe (s : MachineState) (inside : Within (s.getReg .x21) 20) : v4_4.res.obligs s := by
  simp only [Result.obligs,v4_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide) | exact inside.access 16 (by decide) (by decide)
#print axioms v4_4_safe
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Safe
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyDigitStore
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x14 ∧ r≠.x15
def code : List (BitVec 32) := [0x01013703#32,0x01070733#32,0x413787bb#32]
theorem located : CodeAt verifyImage 4652#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 139 code (by decide) (by decide +kernel)
shrincs_block address := symRun {noAlias:=true} code 4652#64 4
theorem storeWord : CodeAt verifyImage 4664#64 [0x01370023#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 142 _ (by decide) (by decide +kernel)
theorem guardWord : CodeAt verifyImage 4668#64 [0xea07cce3#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 143 _ (by decide) (by decide +kernel)
def dest (s : MachineState) := s.getMem (s.getReg .x2+16)+s.getReg .x16

theorem run (s : MachineState) (m digit : Nat) (p : s.pc = 4652#64)
    (stk : accessValid (s.getReg .x2+16) 8=true) (out : accessValid (dest s) 1=true)
    (mass : s.getReg .x15=BitVec.ofNat 64 m) (dig : s.getReg .x19=BitVec.ofNat 64 digit)
    (inside : digit≤m) (small : m<2048) :
    ∃ t : MachineState, Steps verifyImage s 5 5 t ∧ t.pc=4672#64 ∧
      (∀ a,a≠alignToDword (dest s)→t.getMem a=s.getMem a) ∧
      (∀ a,a≠dest s→t.getByte a=s.getByte a) ∧ t.getByte (dest s)=BitVec.ofNat 8 digit ∧
      (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getReg .x15=BitVec.ofNat 64 (m-digit) := by
  let u:=address.res.toState s
  have ok : address.res.obligs s := by
    simp only [Result.obligs,address.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact stk
  have a:=symRun_sound address located s p ok
  change Steps verifyImage s 3 3 u at a
  have pu : u.pc=4664#64 := rfl
  have atAddr : u.getReg .x14=dest s := rfl
  have residual : u.getReg .x15=BitVec.ofNat 64 (m-digit) := by
    change (BinOp.w .sub).eval (s.getReg .x15) (s.getReg .x19)=_
    rw [mass,dig,word_sub_small _ _ inside small]
  have du : (u.getReg .x19).truncate 8=BitVec.ofNat 8 digit := by
    change (s.getReg .x19).truncate 8=_;rw [dig];apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  let b:=BitVec.ofNat 8 digit
  let v:=(u.setByte (dest s) b).setPC (u.pc+4)
  let i : Instruction:=.base (.SB .x14 .x19 0)
  have f : fetch verifyImage u=some i := by rw [storeWord.fetch u pu];rfl
  have z : ordinaryStep u i=some v := by
    rw [classify_sound (i:=i) (m:=.store .b .x14 .x19 0) rfl]
    change (if accessValid (u.getReg .x14+(0:Word)) 1 then some ((u.setByte (u.getReg .x14+0) ((u.getReg .x19).truncate 8)).setPC (u.pc+4)) else none) = some v
    rw [show u.getReg .x14+(0:Word)=u.getReg .x14 from BitVec.add_zero _,atAddr,du,out];rfl
  have st : Steps verifyImage u 1 1 v := Steps.step f z (.refl v)
  have pv : v.pc=4668#64 := by change u.pc+4=_;rw [pu];rfl
  let t:=v.setPC (v.pc+4)
  let jump : Instruction:=.base (.BLT .x15 .x0 0x1eb8)
  have g : fetch verifyImage v=some jump := by rw [guardWord.fetch v pv];rfl
  have good : (v.getReg .x15).slt (v.getReg .x0)=false := by
    change (u.getReg .x15).slt (0:Word)=false;rw [residual,small_nonnegative _ (by omega)]
  have step : ordinaryStep v jump=some t := by
    rw [classify_sound (i:=jump) (m:=.branch .lt .x15 .x0 _) rfl]
    change some (v.setPC (if (v.getReg .x15).slt (v.getReg .x0) then _ else v.pc+4))=some t
    rw [good];rfl
  have j : Steps verifyImage v 1 1 t:=Steps.step g step (.refl t)
  refine ⟨t,(a.trans st).trans j,?_,?_,?_,?_,?_,residual⟩
  · change v.pc+4=_;rw [pv];rfl
  · intro k ne;exact getMem_setByte_ne u _ b k ne
  · intro k ne;exact getByte_setByte_ne u _ _ b ne
  · exact getByte_setByte_eq u _ b
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyDigitStore
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLastStore
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
def frame (r : Reg) := r≠.x10 ∧ r≠.x13
theorem c0 : CodeAt verifyImage 5144#64 [0x01013683#32] := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 262 _ (by decide) (by decide +kernel)
theorem c1 : CodeAt verifyImage 5148#64 [0x00813503#32] := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 263 _ (by decide) (by decide +kernel)
theorem c2 : CodeAt verifyImage 5152#64 [0x00a686b3#32] := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 264 _ (by decide) (by decide +kernel)
theorem c3 : CodeAt verifyImage 5156#64 [0xfef68fa3#32] := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 265 _ (by decide) (by decide +kernel)
theorem run (s : MachineState) (p : s.pc = 5144#64) (buf : Word) (j m : Nat)
    (bufOnStack : s.getMem (s.getReg .x2+16)=buf) (lenOnStack : s.getMem (s.getReg .x2+8)=BitVec.ofNat 64 (j+1))
    (mass : s.getReg .x15=BitVec.ofNat 64 m) (small : m<2048) (column : j<23)
    (stk8 : accessValid (s.getReg .x2+8) 8=true) (stk16 : accessValid (s.getReg .x2+16) 8=true)
    (out : accessValid (buf+BitVec.ofNat 64 j) 1=true) :
    let a:=buf+BitVec.ofNat 64 j
    ∃ t : MachineState, Steps verifyImage s 4 4 t ∧ t.pc=5160#64 ∧
      (∀ k,k≠alignToDword a→t.getMem k=s.getMem k) ∧ (∀ k,k≠a→t.getByte k=s.getByte k) ∧
      t.getByte a=BitVec.ofNat 8 m ∧ (∀ r,frame r→t.getReg r=s.getReg r) := by
  let a:=(s.setReg .x13 buf).setPC 5148#64
  let b:=(a.setReg .x10 (BitVec.ofNat 64 (j+1))).setPC 5152#64
  let u:=(b.setReg .x13 (buf+BitVec.ofNat 64 (j+1))).setPC 5156#64
  have first : Steps verifyImage s 1 1 a := FinalRegisters.load16 c0 s p buf bufOnStack stk16
  have second : Steps verifyImage a 1 1 b := FinalRegisters.load8 c1 a rfl _ lenOnStack stk8
  have third : Steps verifyImage b 1 1 u := FinalRegisters.add c2 b rfl _ rfl
  have byte : (u.getReg .x15).truncate 8=BitVec.ofNat 8 m := by
    change (s.getReg .x15).truncate 8=_;rw [mass];apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  let t:=(u.setByte (buf+BitVec.ofNat 64 j) (BitVec.ofNat 8 m)).setPC (u.pc+4)
  have last : Steps verifyImage u 1 1 t := FinalByte.run c3 u rfl _ _ (FinalRegisters.finalVal buf j) byte out
  refine ⟨t,((first.trans second).trans third).trans last,rfl,?_,?_,?_,?_⟩
  · intro k ne;exact getMem_setByte_ne u _ (BitVec.ofNat 8 m) k ne
  · intro k ne;exact getByte_setByte_ne u _ _ (BitVec.ofNat 8 m) ne
  · exact getByte_setByte_eq u _ (BitVec.ofNat 8 m)
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLastStore
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Safe
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem v1_0_safe (s : MachineState) (inside : Within (s.getReg .x20) 4) : v1_0.res.obligs s := by
  simp only [Result.obligs,v1_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide)
theorem v1_4_safe (s : MachineState) (inside : Within (s.getReg .x20) 8) : v1_4.res.obligs s := by
  simp only [Result.obligs,v1_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide)
theorem v2_0_safe (s : MachineState) (inside : Within (s.getReg .x20) 8) : v2_0.res.obligs s := by
  simp only [Result.obligs,v2_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide)
theorem v2_4_safe (s : MachineState) (inside : Within (s.getReg .x20) 12) : v2_4.res.obligs s := by
  simp only [Result.obligs,v2_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_0_safe (s : MachineState) (inside : Within (s.getReg .x20) 12) : v3_0.res.obligs s := by
  simp only [Result.obligs,v3_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_4_safe (s : MachineState) (inside : Within (s.getReg .x20) 16) : v3_4.res.obligs s := by
  simp only [Result.obligs,v3_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_0_safe (s : MachineState) (inside : Within (s.getReg .x20) 16) : v4_0.res.obligs s := by
  simp only [Result.obligs,v4_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_4_safe (s : MachineState) (inside : Within (s.getReg .x20) 20) : v4_4.res.obligs s := by
  simp only [Result.obligs,v4_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide) | exact inside.access 16 (by decide) (by decide)
#print axioms v4_4_safe
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Safe
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Safe
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem v1_0_safe (s : MachineState) (inside : Within (s.getReg .x26) 4) : v1_0.res.obligs s := by
  simp only [Result.obligs,v1_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide)
theorem v1_4_safe (s : MachineState) (inside : Within (s.getReg .x26) 8) : v1_4.res.obligs s := by
  simp only [Result.obligs,v1_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide)
theorem v2_0_safe (s : MachineState) (inside : Within (s.getReg .x26) 8) : v2_0.res.obligs s := by
  simp only [Result.obligs,v2_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide)
theorem v2_4_safe (s : MachineState) (inside : Within (s.getReg .x26) 12) : v2_4.res.obligs s := by
  simp only [Result.obligs,v2_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_0_safe (s : MachineState) (inside : Within (s.getReg .x26) 12) : v3_0.res.obligs s := by
  simp only [Result.obligs,v3_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_4_safe (s : MachineState) (inside : Within (s.getReg .x26) 16) : v3_4.res.obligs s := by
  simp only [Result.obligs,v3_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_0_safe (s : MachineState) (inside : Within (s.getReg .x26) 16) : v4_0.res.obligs s := by
  simp only [Result.obligs,v4_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_4_safe (s : MachineState) (inside : Within (s.getReg .x26) 20) : v4_4.res.obligs s := by
  simp only [Result.obligs,v4_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide) | exact inside.access 16 (by decide) (by decide)
#print axioms v4_4_safe
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Safe
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Safe
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem v1_0_safe (s : MachineState) (inside : Within (s.getReg .x21) 4) : v1_0.res.obligs s := by
  simp only [Result.obligs,v1_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide)
theorem v1_4_safe (s : MachineState) (inside : Within (s.getReg .x21) 8) : v1_4.res.obligs s := by
  simp only [Result.obligs,v1_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide)
theorem v2_0_safe (s : MachineState) (inside : Within (s.getReg .x21) 8) : v2_0.res.obligs s := by
  simp only [Result.obligs,v2_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide)
theorem v2_4_safe (s : MachineState) (inside : Within (s.getReg .x21) 12) : v2_4.res.obligs s := by
  simp only [Result.obligs,v2_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_0_safe (s : MachineState) (inside : Within (s.getReg .x21) 12) : v3_0.res.obligs s := by
  simp only [Result.obligs,v3_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide)
theorem v3_4_safe (s : MachineState) (inside : Within (s.getReg .x21) 16) : v3_4.res.obligs s := by
  simp only [Result.obligs,v3_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_0_safe (s : MachineState) (inside : Within (s.getReg .x21) 16) : v4_0.res.obligs s := by
  simp only [Result.obligs,v4_0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 0 (by decide) (by decide) | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide)
theorem v4_4_safe (s : MachineState) (inside : Within (s.getReg .x21) 20) : v4_4.res.obligs s := by
  simp only [Result.obligs,v4_4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  repeat' constructor
  all_goals first | exact inside.1 | exact inside.access 4 (by decide) (by decide) | exact inside.access 8 (by decide) (by decide) | exact inside.access 12 (by decide) (by decide) | exact inside.access 16 (by decide) (by decide)
#print axioms v4_4_safe
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Safe
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open Memory ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem sum_addr (base : Word) (a b : Nat) :
    base+BitVec.ofNat 64 a+BitVec.ofNat 64 b = base+BitVec.ofNat 64 (a+b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem Loaded.backing {op : Bool} {s : MachineState} (rom : Loaded op s) (base disp : Nat)
    (aligned : base%8=0) (half : disp%4=0) (room : base+disp+4≤sizeFor op) :
    extractWord32 (s.getMem (baseFor op+BitVec.ofNat 64 base+BitVec.ofNat 64 (8*(disp/8))))
      (disp%8/4) = packed op (base+disp) 32 := by
  have t : sizeFor op%8=0 := by cases op <;> decide
  rw [sum_addr,rom.word _ (by omega) (by omega)]
  let off:=base+8*(disp/8)
  let i:=disp%8
  change extractWord32 (packed op off 64) (i/4) = _
  have q : extractWord32 (packed op off 64) (i/4)=(packed op off 64).extractLsb' (8*i) 32 := by
    change ((packed op off 64) >>> (i/4*32)).truncate 32=_
    rw [show i/4*32=8*i by dsimp [i];omega];rfl
  rw [q,packed_slice op (by dsimp [off,i];omega) (by dsimp [i];omega),
    show off+i = base+disp by dsimp [off,i];omega]

theorem allocated (op : Bool) (start n : Nat) (al : start%8=0) (room : start+n≤sizeFor op) :
    Within (baseFor op+BitVec.ofNat 64 start) n := by
  have a : (baseFor op).toNat%8=0 := by cases op <;> decide
  have b : (baseFor op).toNat+sizeFor op = MEMORY_BYTES := by cases op <;> decide
  unfold Within
  rw [addrValue op _ (by omega)]
  exact ⟨by omega,by omega⟩

#print axioms Loaded.backing
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section

namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open Memory ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 1500000

def dataAddr (op : Bool) (offset : Nat) := baseFor op+BitVec.ofNat 64 offset
def rowAddr (op : Bool) (id : Nat) := (offsetsFor op).desc+24*id

theorem row_aligned (op : Bool) (id : Nat) : rowAddr op id%8=0 := by
  cases op
  · change (425304 + 24*id)%8=0; omega
  · change (425208+24*id)%8=0; omega
theorem row_inside (op : Bool) (id : Nat) (ok : id<124) : rowAddr op id+24 ≤ sizeFor op := by
  cases op <;> simp only [rowAddr,offsetsFor,signOffsets,verifyOffsets,sizeFor,Bool.false_eq_true,if_false,if_true] <;> omega

/-- All five fields of a live descriptor equal the checked CDF row in either ELF. -/
theorem Loaded.descriptor {op : Bool} {s : MachineState} (rom : Loaded op s) (x : Desc)
    (id_ok : x.id<124) (h : Header op x) :
    let a:=rowAddr op x.id
    (s.getWord32 (dataAddr op a)).toNat=x.offset ∧
    (s.getHalfword (dataAddr op (a+4))).toNat=x.t.mass ∧
    (s.getHalfword (dataAddr op (a+6))).toNat=x.width ∧
    (s.getMem (dataAddr op (a+8))).toNat+2^64*(s.getMem (dataAddr op (a+16))).toNat=x.t.total := by
  let a:=rowAddr op x.id
  have al:=row_aligned op x.id
  have room:=row_inside op x.id id_ok
  change a%8=0 at al
  change a+24≤sizeFor op at room
  change (s.getWord32 (baseFor op+BitVec.ofNat 64 a)).toNat=_ ∧ _ ∧ _ ∧ _
  dsimp only [dataAddr]
  rw [rom.word32 a (by omega) (by omega),rom.halfword (a+4) (by omega) (by omega),
    rom.halfword (a+6) (by omega) (by omega),rom.word (a+8) (by omega) (by omega),
    rom.word (a+16) (by omega) (by omega)]
  exact h

theorem Loaded.column_indices {op : Bool} {s : MachineState} (rom : Loaded op s) (l j cap : Nat) (x : Desc)
    (layer : l<8) (col : j<23) (h : Linked op l j cap x) :
    let off:=offsetsFor op
    let index:=23*l+j
    (s.getHalfword (dataAddr op (off.link+2*index))).toNat=x.id ∧
    (s.getWord32 (dataAddr op (off.cap+4*index))).toNat=cap := by
  let a:=(offsetsFor op).link+2*(23*l+j)
  let b:=(offsetsFor op).cap+4*(23*l+j)
  have bd : a%2=0 ∧ b%4=0 ∧ a+2≤sizeFor op ∧ b+4≤sizeFor op := by
    cases op <;> simp only [a,b,offsetsFor,verifyOffsets,signOffsets,sizeFor,Bool.false_eq_true,if_false,if_true] <;> exact ⟨by omega,by omega,by omega,by omega⟩
  change (s.getHalfword (dataAddr op a)).toNat=_ ∧ (s.getWord32 (dataAddr op b)).toNat=_
  rw [dataAddr, dataAddr,rom.halfword a bd.1 bd.2.2.1,rom.word32 b bd.2.1 bd.2.2.2]
  exact h

#print axioms Loaded.descriptor
#print axioms Loaded.column_indices
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open ShrincsGolf RiscvZkvm.Rv64 ShrincsGolf.Riscv Memory F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem Within.halfAccess {base : Word} {n : Nat} (h : Within base n) (k : Nat)
    (aligned : k%2=0) (bound : k+2≤n) : accessValid (base+BitVec.ofNat 64 k) 2=true := by
  obtain ⟨al,room⟩:=h
  change base.toNat+n≤16777216 at room
  have nv : (base+BitVec.ofNat 64 k).toNat=base.toNat+k := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat
  · rw [nv]; change _ ≤ 16777216; omega
  · rw [nv]; omega

theorem Loaded.desc_word {op : Bool} {s : MachineState} (rom : Loaded op s) (x : Desc) (rid : x.id<124)
    (desc : s.getReg .x9=dataAddr op (rowAddr op x.id)) (k : Nat) (hk : k=4 ∨ k=6) :
    extractHalfword (s.getMem (s.getReg .x9)) (k/2)=packed op (rowAddr op x.id+k) 16 := by
  let a:=rowAddr op x.id
  have al : a%8=0 := row_aligned op x.id
  have room : a+24≤sizeFor op := row_inside op x.id rid
  rw [desc]
  change extractHalfword (s.getMem (baseFor op+BitVec.ofNat 64 a)) (k/2)=_
  rw [rom.word a al (by omega)]
  change ((packed op a 64) >>> ((k/2)*16)).truncate 16=_
  rw [show (k/2)*16=8*k by omega]
  exact packed_slice op (by omega) (by omega)

theorem Loaded.desc_values {op : Bool} {s : MachineState} (rom : Loaded op s) (x : Desc) (rid : x.id<124)
    (desc : s.getReg .x9=dataAddr op (rowAddr op x.id)) (header : Header op x) :
    (extractHalfword (s.getMem (s.getReg .x9)) 2).setWidth 64=BitVec.ofNat 64 x.t.mass ∧
    (extractHalfword (s.getMem (s.getReg .x9)) 3).setWidth 64=BitVec.ofNat 64 x.width := by
  obtain ⟨_,m,w,_⟩:=header
  rw [show 2=4/2 by decide,rom.desc_word x rid desc 4 (Or.inl rfl),
    show (3:Nat)=6/2 by decide,rom.desc_word x rid desc 6 (Or.inr rfl)]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,packed_toNat]
    exact congrArg (· % 2^64) m
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,packed_toNat]
    exact congrArg (· % 2^64) w

theorem half_word (m : Nat) (bound : m<2048) :
    (BitVec.ofNat 64 m >>> 1)=BitVec.ofNat 64 (m/2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  omega

theorem mirrored_word (m index : Nat) (bound : m<2048) (proper : index<m) :
    (BitVec.ofNat 64 m + ~~~BitVec.ofNat 64 index) = BitVec.ofNat 64 (m-1-index) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_not,BitVec.toNat_ofNat]
  omega

#print axioms Loaded.desc_values
#print axioms mirrored_word
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end
