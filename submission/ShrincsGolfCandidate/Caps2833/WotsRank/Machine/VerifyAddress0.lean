import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Trace
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.IndexMath
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbFrame
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.PrefixMath
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.BranchTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Values

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyAddress0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def tape : List OpLine := [(0x116c#64,0x0004e703#32),(0x1170#64,0x00000993#32),(0x1174#64,0x00000f93#32),(0x1178#64,0x00000413#32),(0x117c#64,0x00ee0733#32),(0x1180#64,0x035a02b3#32),(0x1184#64,0x02029293#32),(0x1188#64,0x01e2da13#32),(0x118c#64,0x01470a33#32),(0x1190#64,0x005a9a93#32),(0x1194#64,0x0240006f#32)]
theorem code : Located verifyImage tape := by
  intro x hx; simp only [tape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 91 [0x0004e703#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 92 [0x00000993#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 93 [0x00000f93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 94 [0x00000413#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 95 [0x00ee0733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 96 [0x035a02b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 97 [0x02029293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 98 [0x01e2da13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 99 [0x01470a33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 100 [0x005a9a93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 101 [0x0240006f#32] (by decide) (by decide +kernel)

shrincs_block block := traceRun {noAlias:=true} tape 4460#64 SymState.init

theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded false s)
    (pc : s.pc = 4460#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header false x)
    (desc : s.getReg .x9=dataAddr false (rowAddr false x.id))
    (base : s.getReg .x28=baseFor false)
    (ix : s.getReg .x20=BitVec.ofNat 64 index) (wd : s.getReg .x21=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    let t:=block.res.toState s
    Steps verifyImage s 11 14 t ∧ t.pc=4536#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ t.getReg .x19=0 ∧
      t.getReg .x21=BitVec.ofNat 64 (32*x.width) ∧
      t.getReg .x31=0 ∧ t.getReg .x8=0 ∧
      t.getReg .x20=dataAddr false (x.offset+4*x.width*index) := by
  have room:=row_inside false x.id rid
  have al:=row_aligned false x.id
  have location : Within (s.getReg .x9) 4 := desc ▸ allocated false _ 4 al (by omega)
  have ok : block.res.obligs s := by
    simp only [Result.obligs,block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact location.1 | exact location.access 0 (by decide) (by decide)
  have st:=(traceRun_sound _ _ s _ _ _ _ code block ((Oblig.all_iff ..).mp ok)).1
  change Steps verifyImage (SymState.init.toState s 4460#64) 11 14 _ at st
  rw [←pc,SymState.init_toState] at st
  have row:=rom.backing (rowAddr false x.id) 0 al (by decide) (by omega)
  have off : (extractWord32 (s.getMem (s.getReg .x9)) 0).setWidth 64=BitVec.ofNat 64 x.offset := by
    rw [desc]
    change (extractWord32 (s.getMem (baseFor false+BitVec.ofNat 64 (rowAddr false x.id))) 0).setWidth 64=_
    have r0 : extractWord32 (s.getMem (baseFor false+BitVec.ofNat 64 (rowAddr false x.id))) 0=packed false (rowAddr false x.id) 32 := by
      change extractWord32 (s.getMem ((baseFor false+BitVec.ofNat 64 (rowAddr false x.id))+0#64)) 0=packed false (rowAddr false x.id) 32 at row
      rw [BitVec.add_zero] at row
      exact row
    rw [r0]
    have hn : (packed false (rowAddr false x.id) 32).toNat=x.offset := header.1
    rw [←hn]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  have small : index*x.width<2^32 := by
    have mass:=safe.2.2.2.2.1
    have wb:=safe.2.2.2.1
    have := Nat.mul_le_mul_left index wb
    omega
  refine ⟨st,rfl,fun _=>rfl,rfl,?_,rfl,rfl,?_⟩
  · change (s.getReg .x21 <<< 5) = _
    rw [wd]; exact width_count _ safe.2.2.2.1
  · change (s.getReg .x28+(extractWord32 (s.getMem (s.getReg .x9)) 0).setWidth 64)+
      (((s.getReg .x20*s.getReg .x21) <<< 32) >>> 30)=_
    rw [off,base,ix,wd,limb_byte_offset _ _ small]
    exact sum_addr _ _ _
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyAddress0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyAddress1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def tape : List OpLine := [(0x12c4#64,0x0004e703#32),(0x12c8#64,0x00000c93#32),(0x12cc#64,0x00000b13#32),(0x12d0#64,0x00000c13#32),(0x12d4#64,0x00ee0733#32),(0x12d8#64,0x03bd02b3#32),(0x12dc#64,0x02029293#32),(0x12e0#64,0x01e2dd13#32),(0x12e4#64,0x01a70d33#32),(0x12e8#64,0x005d9d93#32),(0x12ec#64,0x0240006f#32)]
theorem code : Located verifyImage tape := by
  intro x hx; simp only [tape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 177 [0x0004e703#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 178 [0x00000c93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 179 [0x00000b13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 180 [0x00000c13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 181 [0x00ee0733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 182 [0x03bd02b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 183 [0x02029293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 184 [0x01e2dd13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 185 [0x01a70d33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 186 [0x005d9d93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 187 [0x0240006f#32] (by decide) (by decide +kernel)

shrincs_block block := traceRun {noAlias:=true} tape 4804#64 SymState.init

theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded false s)
    (pc : s.pc = 4804#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header false x)
    (desc : s.getReg .x9=dataAddr false (rowAddr false x.id))
    (base : s.getReg .x28=baseFor false)
    (ix : s.getReg .x26=BitVec.ofNat 64 index) (wd : s.getReg .x27=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    let t:=block.res.toState s
    Steps verifyImage s 11 14 t ∧ t.pc=4880#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ t.getReg .x25=0 ∧
      t.getReg .x27=BitVec.ofNat 64 (32*x.width) ∧
      t.getReg .x22=0 ∧ t.getReg .x24=0 ∧
      t.getReg .x26=dataAddr false (x.offset+4*x.width*index) := by
  have room:=row_inside false x.id rid
  have al:=row_aligned false x.id
  have location : Within (s.getReg .x9) 4 := desc ▸ allocated false _ 4 al (by omega)
  have ok : block.res.obligs s := by
    simp only [Result.obligs,block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact location.1 | exact location.access 0 (by decide) (by decide)
  have st:=(traceRun_sound _ _ s _ _ _ _ code block ((Oblig.all_iff ..).mp ok)).1
  change Steps verifyImage (SymState.init.toState s 4804#64) 11 14 _ at st
  rw [←pc,SymState.init_toState] at st
  have row:=rom.backing (rowAddr false x.id) 0 al (by decide) (by omega)
  have off : (extractWord32 (s.getMem (s.getReg .x9)) 0).setWidth 64=BitVec.ofNat 64 x.offset := by
    rw [desc]
    change (extractWord32 (s.getMem (baseFor false+BitVec.ofNat 64 (rowAddr false x.id))) 0).setWidth 64=_
    have r0 : extractWord32 (s.getMem (baseFor false+BitVec.ofNat 64 (rowAddr false x.id))) 0=packed false (rowAddr false x.id) 32 := by
      change extractWord32 (s.getMem ((baseFor false+BitVec.ofNat 64 (rowAddr false x.id))+0#64)) 0=packed false (rowAddr false x.id) 32 at row
      rw [BitVec.add_zero] at row
      exact row
    rw [r0]
    have hn : (packed false (rowAddr false x.id) 32).toNat=x.offset := header.1
    rw [←hn]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  have small : index*x.width<2^32 := by
    have mass:=safe.2.2.2.2.1
    have wb:=safe.2.2.2.1
    have := Nat.mul_le_mul_left index wb
    omega
  refine ⟨st,rfl,fun _=>rfl,rfl,?_,rfl,rfl,?_⟩
  · change (s.getReg .x27 <<< 5) = _
    rw [wd]; exact width_count _ safe.2.2.2.1
  · change (s.getReg .x28+(extractWord32 (s.getMem (s.getReg .x9)) 0).setWidth 64)+
      (((s.getReg .x26*s.getReg .x27) <<< 32) >>> 30)=_
    rw [off,base,ix,wd,limb_byte_offset _ _ small]
    exact sum_addr _ _ _
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyAddress1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyAddress2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def tape : List OpLine := [(0x125c#64,0x0004e703#32),(0x1260#64,0x00000a13#32),(0x1264#64,0x00000493#32),(0x1268#64,0x00000993#32),(0x126c#64,0x00ee0733#32),(0x1270#64,0x036a88b3#32),(0x1274#64,0x02089893#32),(0x1278#64,0x01e8da93#32),(0x127c#64,0x01570ab3#32),(0x1280#64,0x005b1b13#32),(0x1284#64,0x13c0006f#32)]
theorem code : Located verifyImage tape := by
  intro x hx; simp only [tape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 151 [0x0004e703#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 152 [0x00000a13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 153 [0x00000493#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 154 [0x00000993#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 155 [0x00ee0733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 156 [0x036a88b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 157 [0x02089893#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 158 [0x01e8da93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 159 [0x01570ab3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 160 [0x005b1b13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 161 [0x13c0006f#32] (by decide) (by decide +kernel)

shrincs_block block := traceRun {noAlias:=true} tape 4700#64 SymState.init

theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded false s)
    (pc : s.pc = 4700#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header false x)
    (desc : s.getReg .x9=dataAddr false (rowAddr false x.id))
    (base : s.getReg .x28=baseFor false)
    (ix : s.getReg .x21=BitVec.ofNat 64 index) (wd : s.getReg .x22=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    let t:=block.res.toState s
    Steps verifyImage s 11 14 t ∧ t.pc=5056#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ t.getReg .x20=0 ∧
      t.getReg .x22=BitVec.ofNat 64 (32*x.width) ∧
      t.getReg .x9=0 ∧ t.getReg .x19=0 ∧
      t.getReg .x21=dataAddr false (x.offset+4*x.width*index) := by
  have room:=row_inside false x.id rid
  have al:=row_aligned false x.id
  have location : Within (s.getReg .x9) 4 := desc ▸ allocated false _ 4 al (by omega)
  have ok : block.res.obligs s := by
    simp only [Result.obligs,block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact location.1 | exact location.access 0 (by decide) (by decide)
  have st:=(traceRun_sound _ _ s _ _ _ _ code block ((Oblig.all_iff ..).mp ok)).1
  change Steps verifyImage (SymState.init.toState s 4700#64) 11 14 _ at st
  rw [←pc,SymState.init_toState] at st
  have row:=rom.backing (rowAddr false x.id) 0 al (by decide) (by omega)
  have off : (extractWord32 (s.getMem (s.getReg .x9)) 0).setWidth 64=BitVec.ofNat 64 x.offset := by
    rw [desc]
    change (extractWord32 (s.getMem (baseFor false+BitVec.ofNat 64 (rowAddr false x.id))) 0).setWidth 64=_
    have r0 : extractWord32 (s.getMem (baseFor false+BitVec.ofNat 64 (rowAddr false x.id))) 0=packed false (rowAddr false x.id) 32 := by
      change extractWord32 (s.getMem ((baseFor false+BitVec.ofNat 64 (rowAddr false x.id))+0#64)) 0=packed false (rowAddr false x.id) 32 at row
      rw [BitVec.add_zero] at row
      exact row
    rw [r0]
    have hn : (packed false (rowAddr false x.id) 32).toNat=x.offset := header.1
    rw [←hn]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  have small : index*x.width<2^32 := by
    have mass:=safe.2.2.2.2.1
    have wb:=safe.2.2.2.1
    have := Nat.mul_le_mul_left index wb
    omega
  refine ⟨st,rfl,fun _=>rfl,rfl,?_,rfl,rfl,?_⟩
  · change (s.getReg .x22 <<< 5) = _
    rw [wd]; exact width_count _ safe.2.2.2.1
  · change (s.getReg .x28+(extractWord32 (s.getMem (s.getReg .x9)) 0).setWidth 64)+
      (((s.getReg .x21*s.getReg .x22) <<< 32) >>> 30)=_
    rw [off,base,ix,wd,limb_byte_offset _ _ small]
    exact sum_addr _ _ _
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyAddress2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCapLoad
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x14 ∧ r≠.x18
def code : List (BitVec 32) := [0x00281713#32,0x00e38733#32]
theorem located : CodeAt verifyImage 4624#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 132 code (by decide) (by decide +kernel)
shrincs_block address := symRun {noAlias:=true} code 4624#64 3
theorem loadWord : CodeAt verifyImage 4632#64 [0x00072903#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 134 _ (by decide) (by decide +kernel)
def capOffset (l j : Nat) := (offsetsFor false).cap+4*(23*l+j)
theorem run (s : MachineState) (x : Desc) (l j cap : Nat) (p : s.pc = 4624#64)
    (rom : Loaded false s) (layer : l<8) (column : j<23) (link : Linked false l j cap x) (small : cap<128)
    (base : s.getReg .x7=dataAddr false (capOffset l 0)) (index : s.getReg .x16=BitVec.ofNat 64 j) :
    ∃ t : MachineState, Steps verifyImage s 3 3 t ∧ t.pc=4636#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x18=BitVec.ofNat 64 cap := by
  let a:=capOffset l j
  let u:=address.res.toState s
  have ha:=symRun_sound address located s p (by trivial)
  change Steps verifyImage s 2 2 u at ha
  have pu : u.pc=4632#64 := rfl
  have imem : ∀ a,u.getMem a=s.getMem a := fun _=>rfl
  have scale : (BitVec.ofNat 64 j <<< 2)=BitVec.ofNat 64 (4*j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
  have atAddr : u.getReg .x14=dataAddr false a := by
    change s.getReg .x7+(s.getReg .x16 <<< (2:Nat))=_
    rw [base,index,scale];unfold dataAddr;rw [sum_addr];congr 2;dsimp [a,capOffset];omega
  have bounds : a%4=0 ∧ a+4≤sizeFor false := by
    dsimp [a,capOffset,offsetsFor,signOffsets,verifyOffsets,sizeFor];constructor <;> omega
  have valid : accessValid (u.getReg .x14) 4=true := by
    rw [atAddr];apply accessValid_of_nat
    · change (dataAddr false a).toNat+4 ≤ 16777216
      unfold dataAddr;rw [addrValue _ _ (by omega)]
      have b : (baseFor false).toNat+sizeFor false=16777216 := by decide
      omega
    · unfold dataAddr;rw [addrValue _ _ (by omega)]
      have b : (baseFor false).toNat%4=0 := by decide
      omega
  have actual : (u.getWord32 (u.getReg .x14)).toNat=cap := by
    rw [atAddr];change (u.getWord32 (dataAddr false a)).toNat=_
    have mem : u.getWord32 (dataAddr false a)=s.getWord32 (dataAddr false a) := by simp only [MachineState.getWord32,imem]
    rw [mem];exact (rom.column_indices l j cap x layer column link).2
  have w : (u.getWord32 (u.getReg .x14)).signExtend 64=BitVec.ofNat 64 cap := by
    have eq : u.getWord32 (u.getReg .x14)=BitVec.ofNat 32 cap := by
      apply BitVec.eq_of_toNat_eq;rw [actual,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [eq,small_sext _ (by omega)]
  let i : Instruction:=.base (.LW .x18 .x14 0)
  let t:=(u.setReg .x18 (BitVec.ofNat 64 cap)).setPC (u.pc+4)
  have f : fetch verifyImage u=some i := by rw [loadWord.fetch u pu];rfl
  have z : ordinaryStep u i=some t := by
    rw [classify_sound (i:=i) (m:=.load .w .x18 .x14 0) rfl]
    change (if accessValid (u.getReg .x14+(0:Word)) 4 then some ((u.setReg .x18 ((u.getWord32 (u.getReg .x14+(0:Word))).signExtend 64)).setPC (u.pc+4)) else none) = some t
    rw [show u.getReg .x14+(0:Word)=u.getReg .x14 from BitVec.add_zero _,valid];simp only [if_true,w];rfl
  have b : Steps verifyImage u 1 1 t := Steps.step f z (.refl t)
  refine ⟨t,ha.trans b,?_,fun a=>imem a,?_,?_⟩
  · change u.pc+4=_;rw [pu];rfl
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCapLoad
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCapSelect
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x18 ∧ r≠.x19
def site : List OpLine := [(4636#64,0x00f96463#32),(4640#64,0x00078913#32),(4644#64,0x00000993#32),(4648#64,0x06091263#32)]
theorem located : Located verifyImage site := by
  intro x hx;simp only [site,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 135 [0x00f96463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 136 [0x00078913#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 137 [0x00000993#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 138 [0x06091263#32] (by decide) (by decide +kernel)
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
def capOpenTape : List OpLine := [(4636#64,0x00f96463#32),(4644#64,0x00000993#32),(4648#64,0x06091263#32)]
private theorem capOpenLoc : Located verifyImage capOpenTape := fun z hz=>located z ((show capOpenTape ⊆ site by decide) hz)
shrincs_block capOpenResult := (branchRun {noAlias:=true} 4748#64 capOpenTape SymState.init).map Prod.fst
wots_guards capOpenGuard := ((branchRun {noAlias:=true} 4748#64 capOpenTape SymState.init).map Prod.snd).getD []
theorem capOpen_run (s : MachineState) (p : s.pc = 4636#64)
    (small : (s.getReg .x18).ult (s.getReg .x15)=true) (nz : s.getReg .x18 ≠ 0) :
    let t:=capOpenResult.res.toState s
    Steps verifyImage s 3 3 t ∧ t.pc=4748#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=0 ∧ t.getReg .x18=s.getReg .x18 := by
  have g : GuardsHold s capOpenGuard.val := by
    intro x hx
    simp only [capOpenGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · change (if (s.getReg .x18).ult (s.getReg .x15) then 4644#64 else 4640#64) = 4644#64
      rw [small];rfl
    · change (if (s.getReg .x18 != 0) then 4748#64 else 4652#64) = 4748#64
      simp [nz] <;> exact nz
  have st:=(branchRun_sound _ _ s _ _ _ _ _ capOpenLoc (unpack capOpenResult capOpenGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps verifyImage (SymState.init.toState s 4636#64) 3 3 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r hr;cases r <;> simp [frame] at hr <;> rfl
def capZeroTape : List OpLine := [(4636#64,0x00f96463#32),(4644#64,0x00000993#32),(4648#64,0x06091263#32)]
private theorem capZeroLoc : Located verifyImage capZeroTape := fun z hz=>located z ((show capZeroTape ⊆ site by decide) hz)
shrincs_block capZeroResult := (branchRun {noAlias:=true} 4652#64 capZeroTape SymState.init).map Prod.fst
wots_guards capZeroGuard := ((branchRun {noAlias:=true} 4652#64 capZeroTape SymState.init).map Prod.snd).getD []
theorem capZero_run (s : MachineState) (p : s.pc = 4636#64)
    (small : (s.getReg .x18).ult (s.getReg .x15)=true) (nz : s.getReg .x18 = 0) :
    let t:=capZeroResult.res.toState s
    Steps verifyImage s 3 3 t ∧ t.pc=4652#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=0 ∧ t.getReg .x18=s.getReg .x18 := by
  have g : GuardsHold s capZeroGuard.val := by
    intro x hx
    simp only [capZeroGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · change (if (s.getReg .x18).ult (s.getReg .x15) then 4644#64 else 4640#64) = 4644#64
      rw [small];rfl
    · change (if (s.getReg .x18 != 0) then 4748#64 else 4652#64) = 4652#64
      simp [nz] <;> exact nz
  have st:=(branchRun_sound _ _ s _ _ _ _ _ capZeroLoc (unpack capZeroResult capZeroGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps verifyImage (SymState.init.toState s 4636#64) 3 3 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r hr;cases r <;> simp [frame] at hr <;> rfl
def massOpenTape : List OpLine := [(4636#64,0x00f96463#32),(4640#64,0x00078913#32),(4644#64,0x00000993#32),(4648#64,0x06091263#32)]
private theorem massOpenLoc : Located verifyImage massOpenTape := fun z hz=>located z ((show massOpenTape ⊆ site by decide) hz)
shrincs_block massOpenResult := (branchRun {noAlias:=true} 4748#64 massOpenTape SymState.init).map Prod.fst
wots_guards massOpenGuard := ((branchRun {noAlias:=true} 4748#64 massOpenTape SymState.init).map Prod.snd).getD []
theorem massOpen_run (s : MachineState) (p : s.pc = 4636#64)
    (small : (s.getReg .x18).ult (s.getReg .x15)=false) (nz : s.getReg .x15 ≠ 0) :
    let t:=massOpenResult.res.toState s
    Steps verifyImage s 4 4 t ∧ t.pc=4748#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=0 ∧ t.getReg .x18=s.getReg .x15 := by
  have g : GuardsHold s massOpenGuard.val := by
    intro x hx
    simp only [massOpenGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · change (if (s.getReg .x18).ult (s.getReg .x15) then 4644#64 else 4640#64) = 4640#64
      rw [small];rfl
    · change (if (s.getReg .x15 != 0) then 4748#64 else 4652#64) = 4748#64
      simp [nz] <;> exact nz
  have st:=(branchRun_sound _ _ s _ _ _ _ _ massOpenLoc (unpack massOpenResult massOpenGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps verifyImage (SymState.init.toState s 4636#64) 4 4 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r hr;cases r <;> simp [frame] at hr <;> rfl
def massZeroTape : List OpLine := [(4636#64,0x00f96463#32),(4640#64,0x00078913#32),(4644#64,0x00000993#32),(4648#64,0x06091263#32)]
private theorem massZeroLoc : Located verifyImage massZeroTape := fun z hz=>located z ((show massZeroTape ⊆ site by decide) hz)
shrincs_block massZeroResult := (branchRun {noAlias:=true} 4652#64 massZeroTape SymState.init).map Prod.fst
wots_guards massZeroGuard := ((branchRun {noAlias:=true} 4652#64 massZeroTape SymState.init).map Prod.snd).getD []
theorem massZero_run (s : MachineState) (p : s.pc = 4636#64)
    (small : (s.getReg .x18).ult (s.getReg .x15)=false) (nz : s.getReg .x15 = 0) :
    let t:=massZeroResult.res.toState s
    Steps verifyImage s 4 4 t ∧ t.pc=4652#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=0 ∧ t.getReg .x18=s.getReg .x15 := by
  have g : GuardsHold s massZeroGuard.val := by
    intro x hx
    simp only [massZeroGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · change (if (s.getReg .x18).ult (s.getReg .x15) then 4644#64 else 4640#64) = 4640#64
      rw [small];rfl
    · change (if (s.getReg .x15 != 0) then 4748#64 else 4652#64) = 4652#64
      simp [nz] <;> exact nz
  have st:=(branchRun_sound _ _ s _ _ _ _ _ massZeroLoc (unpack massZeroResult massZeroGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps verifyImage (SymState.init.toState s 4636#64) 4 4 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r hr;cases r <;> simp [frame] at hr <;> rfl
theorem run (s : MachineState) (m cap : Nat) (p : s.pc=4636#64) (sm : m<2048) (sc : cap<128)
    (mass : s.getReg .x15=BitVec.ofNat 64 m) (col : s.getReg .x18=BitVec.ofNat 64 cap) :
    ∃ (n : Nat) (t : MachineState), n≤4 ∧ Steps verifyImage s n n t ∧
      t.pc=(if min cap m=0 then 4652#64 else 4748#64) ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=0 ∧ t.getReg .x18=BitVec.ofNat 64 (min cap m) := by
  have cmp : (s.getReg .x18).ult (s.getReg .x15)=decide (cap<m) := by
    rw [col,mass];exact word_ult_small _ _ (by omega) (by omega)
  by_cases h : cap<m
  · have size : min cap m=cap := Nat.min_eq_left (by omega)
    rw [size]
    have cmp' : (s.getReg .x18).ult (s.getReg .x15)=true := by rw [cmp];simp [h]
    by_cases zero : cap=0
    · have z : s.getReg .x18 = 0 := by
        rw [col];rw [zero];rfl
      obtain ⟨a,pc,mem,regs,lo,hi⟩:=capZero_run s p cmp' z
      refine ⟨3,_,by decide,a,?_,mem,regs,lo,hi.trans col⟩
      rw [if_pos zero];exact pc
    · have z : s.getReg .x18 ≠ 0 := by
        rw [col];intro z;have q:=congrArg BitVec.toNat z;change _%(2^64)=0 at q;omega
      obtain ⟨a,pc,mem,regs,lo,hi⟩:=capOpen_run s p cmp' z
      refine ⟨3,_,by decide,a,?_,mem,regs,lo,hi.trans col⟩
      rw [if_neg zero];exact pc
  · have size : min cap m=m := Nat.min_eq_right (by omega)
    rw [size]
    have cmp' : (s.getReg .x18).ult (s.getReg .x15)=false := by rw [cmp];simp [h]
    by_cases zero : m=0
    · have z : s.getReg .x15 = 0 := by
        rw [mass];rw [zero];rfl
      obtain ⟨a,pc,mem,regs,lo,hi⟩:=massZero_run s p cmp' z
      refine ⟨4,_,by decide,a,?_,mem,regs,lo,hi.trans mass⟩
      rw [if_pos zero];exact pc
    · have z : s.getReg .x15 ≠ 0 := by
        rw [mass];intro z;have q:=congrArg BitVec.toNat z;change _%(2^64)=0 at q;omega
      obtain ⟨a,pc,mem,regs,lo,hi⟩:=massOpen_run s p cmp' z
      refine ⟨4,_,by decide,a,?_,mem,regs,lo,hi.trans mass⟩
      rw [if_neg zero];exact pc
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCapSelect
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnHead
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x9 ∧ r≠.x14 ∧ r≠.x17 ∧ r≠.x29 ∧ r≠.x30
def addressCode : List (BitVec 32) := [0x00181713#32,0x00e50733#32]
theorem addressLocated : CodeAt verifyImage 4388#64 addressCode := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 73 addressCode (by decide) (by decide +kernel)
shrincs_block address := symRun {noAlias:=true} addressCode 4388#64 3
def rowCode : List (BitVec 32) := [0x01800893#32,0x031704b3#32,0x009304b3#32,0x0084be83#32,0x0104bf03#32]
theorem rowLocated : CodeAt verifyImage 4400#64 rowCode := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 76 rowCode (by decide) (by decide +kernel)
shrincs_block row := symRun {noAlias:=true} rowCode 4400#64 6
theorem loadWord : CodeAt verifyImage 4396#64 [0x00075703#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 75 _ (by decide) (by decide +kernel)
theorem guardWord : CodeAt verifyImage 4420#64 [0x0807ca63#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 81 _ (by decide) (by decide +kernel)
def linkAddress (l j : Nat) := (offsetsFor false).link+2*(23*l+j)
theorem run (s : MachineState) (x : Desc) (m l j cap : Nat) (p : s.pc = 4388#64)
    (rom : Loaded false s) (layer : l<8) (column : j<23) (link : Linked false l j cap x)
    (rid : x.id<124) (header : Header false x) (small : m<2048) (mass : s.getReg .x15=BitVec.ofNat 64 m)
    (base : s.getReg .x10=dataAddr false (linkAddress l 0)) (index : s.getReg .x16=BitVec.ofNat 64 j)
    (dir : s.getReg .x6=dataAddr false (offsetsFor false).desc) :
    ∃ t : MachineState, Steps verifyImage s 9 12 t ∧ t.pc=4424#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x9=dataAddr false (rowAddr false x.id) ∧ pairNat (t.getReg .x29) (t.getReg .x30)=x.t.total := by
  let a:=linkAddress l j
  let u:=address.res.toState s
  have ha:=symRun_sound address addressLocated s p (by trivial)
  change Steps verifyImage s 2 2 u at ha
  have pu : u.pc=4396#64 := rfl
  have imem : ∀ a,u.getMem a=s.getMem a := fun _=>rfl
  have scale : (BitVec.ofNat 64 j <<< 1)=BitVec.ofNat 64 (2*j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
  have atAddr : u.getReg .x14=dataAddr false a := by
    change s.getReg .x10+(s.getReg .x16 <<< (1:Nat))=_
    rw [base,index,scale];unfold dataAddr;rw [sum_addr];congr 2;dsimp [a,linkAddress];omega
  have bounds : a%2=0 ∧ a+2≤sizeFor false := by
    dsimp [a,linkAddress,offsetsFor,signOffsets,verifyOffsets,sizeFor];constructor <;> omega
  have valid : accessValid (u.getReg .x14) 2=true := by
    rw [atAddr];apply accessValid_of_nat
    · change (dataAddr false a).toNat+2 ≤ 16777216
      unfold dataAddr;rw [addrValue _ _ (by omega)]
      have b : (baseFor false).toNat+sizeFor false=16777216 := by decide
      omega
    · unfold dataAddr;rw [addrValue _ _ (by omega)]
      have b : (baseFor false).toNat%2=0 := by decide
      omega
  have actual : (u.getHalfword (u.getReg .x14)).toNat=x.id := by
    rw [atAddr]
    have mem : u.getHalfword (dataAddr false a)=s.getHalfword (dataAddr false a) := by simp only [MachineState.getHalfword,imem]
    rw [mem];exact (rom.column_indices l j cap x layer column link).1
  have w : (u.getHalfword (u.getReg .x14)).zeroExtend 64=BitVec.ofNat 64 x.id := by
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_setWidth,actual,BitVec.toNat_ofNat]
  let i : Instruction:=.base (.LHU .x14 .x14 0)
  let v:=(u.setReg .x14 (BitVec.ofNat 64 x.id)).setPC (u.pc+4)
  have f : fetch verifyImage u=some i := by rw [loadWord.fetch u pu];rfl
  have z : ordinaryStep u i=some v := by
    rw [classify_sound (i:=i) (m:=.load .hu .x14 .x14 0) rfl]
    change (if accessValid (u.getReg .x14+(0:Word)) 2 then some ((u.setReg .x14 ((u.getHalfword (u.getReg .x14+0)).zeroExtend 64)).setPC (u.pc+4)) else none) = some v
    rw [show u.getReg .x14+(0:Word)=u.getReg .x14 from BitVec.add_zero _,valid];simp only [if_true,w];rfl
  have b : Steps verifyImage u 1 1 v := Steps.step f z (.refl v)
  have pv : v.pc=4400#64 := by change u.pc+4=_;rw [pu];rfl
  let d:=dataAddr false (rowAddr false x.id)
  let addrWord:=v.getReg .x6+(v.getReg .x14*24)
  have ad : addrWord=d := by
    change s.getReg .x6+(BitVec.ofNat 64 x.id*BitVec.ofNat 64 24)=_
    rw [dir,←BitVec.ofNat_mul];unfold d dataAddr rowAddr;rw [sum_addr,Nat.mul_comm x.id]
  have bounded : (baseFor false).toNat+sizeFor false=16777216 := by decide
  have room:=row_inside false x.id rid
  have al:=row_aligned false x.id
  have access (k : Nat) (bound : k=8 ∨ k=16) : accessValid (addrWord+BitVec.ofNat 64 k) 8=true := by
    rw [ad];unfold d dataAddr;rw [sum_addr];apply accessValid_of_nat
    · rw [addrValue _ _ (by omega)];change _ ≤ 16777216;omega
    · rw [addrValue _ _ (by omega)];have h : (baseFor false).toNat%8=0 := by decide
      omega
  let y:=row.res.toState v
  have ok : row.res.obligs v := by
    simp only [Result.obligs,row.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨access 16 (Or.inr rfl),access 8 (Or.inl rfl)⟩
  have c:=symRun_sound row rowLocated v pv ok
  change Steps verifyImage v 5 8 y at c
  have py : y.pc=4420#64 := rfl
  let jump : Instruction:=.base (.BLT .x15 .x0 0x94)
  have g : fetch verifyImage y=some jump := by rw [guardWord.fetch y py];rfl
  have good : (y.getReg .x15).slt (y.getReg .x0)=false := by
    change (s.getReg .x15).slt (0:Word)=false;rw [mass,small_nonnegative _ small]
  let t:=y.setPC (y.pc+4)
  have js : ordinaryStep y jump=some t := by
    rw [classify_sound (i:=jump) (m:=.branch .lt .x15 .x0 _) rfl]
    change some (y.setPC (if (y.getReg .x15).slt (y.getReg .x0) then _ else y.pc+4))=some t
    rw [good];rfl
  have jmp : Steps verifyImage y 1 1 t:=Steps.step g js (.refl t)
  refine ⟨t,((ha.trans b).trans c).trans jmp,?_,fun _=>rfl,?_,ad,?_⟩
  · change y.pc+4=_;rw [py];rfl
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · change (s.getMem (addrWord+16)).toNat*2^64+(s.getMem (addrWord+8)).toNat=_
    rw [ad]
    have h:=(rom.descriptor x rid header).2.2.2
    change (s.getMem (dataAddr false (rowAddr false x.id+8))).toNat+2^64*(s.getMem (dataAddr false (rowAddr false x.id+16))).toNat=_ at h
    change (s.getMem (baseFor false+BitVec.ofNat 64 (rowAddr false x.id)+BitVec.ofNat 64 16)).toNat*2^64+(s.getMem (baseFor false+BitVec.ofNat 64 (rowAddr false x.id)+BitVec.ofNat 64 8)).toNat=_
    rw [sum_addr,sum_addr];unfold dataAddr at h;omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnHead
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnLoop
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
structure Start (s : MachineState) (l j m rank len : Nat) (sp buf : Word) : Prop where
  rom : Loaded false s
  mass : s.getReg .x15=BitVec.ofNat 64 m
  rankIn : VerifySearchBranch.rank s=rank
  linkBase : s.getReg .x10=dataAddr false (VerifyColumnHead.linkAddress l 0)
  index : s.getReg .x16=BitVec.ofNat 64 j
  dir : s.getReg .x6=dataAddr false (offsetsFor false).desc
  capBase : s.getReg .x7=dataAddr false (VerifyCapLoad.capOffset l 0)
  base : s.getReg .x28=baseFor false
  endIndex : s.getReg .x13=BitVec.ofNat 64 (len-1)
  stack : s.getReg .x2=sp
  target : s.getMem (sp+16)=buf
  length : s.getMem (sp+8)=BitVec.ofNat 64 len
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLayerBody
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x5 ∧ r≠.x6 ∧ r≠.x7 ∧ r≠.x10 ∧ r≠.x13 ∧ r≠.x14 ∧ r≠.x17 ∧ r≠.x28
def code : List (BitVec 32) := [0xfff88893#32,0x02089893#32,0x0208d693#32,0x02e00713#32,0x02e50533#32,0x00ffc717#32,0x18470713#32,0x00a70533#32,0x05c00713#32,0x02e383b3#32,0x17000713#32,0x02e30733#32,0x00ffc297#32,0x2d828293#32,0x00e28733#32,0x00ffb297#32,0x5bc28313#32,0x007703b3#32,0x00f94717#32,0x85870e13#32,0x0340006f#32]
theorem located : CodeAt verifyImage 4256#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 40 code (by decide) (by decide +kernel)
shrincs_block body := symRun {noAlias:=true} code 4256#64 22
private theorem numeric : ∀ l : Fin 8,
    BitVec.ofNat 64 (l.val/4)*368+16765864#64+(BitVec.ofNat 64 (l.val%4)*92)=dataAddr false (VerifyCapLoad.capOffset l.val 0) ∧
    BitVec.ofNat 64 l.val*46+16765496#64=dataAddr false (VerifyColumnHead.linkAddress l.val 0) := by decide +kernel
private theorem index : ∀ n : Fin 24, 0<n.val →
    (((BitVec.ofNat 64 n.val+18446744073709551615#64) <<< 32) >>> 32)=BitVec.ofNat 64 (n.val-1) := by decide +kernel
theorem run (s : MachineState) (p : s.pc = 4256#64) (l len : Nat) (layer : l<8) (lower : 2<len) (small : len≤23)
    (arg : s.getReg .x10=BitVec.ofNat 64 l) (route : s.getReg .x6=BitVec.ofNat 64 (l/4))
    (subLayer : s.getReg .x7=BitVec.ofNat 64 (l%4)) (length : s.getReg .x17=BitVec.ofNat 64 len) :
    let t:=body.res.toState s
    Steps verifyImage s 21 30 t ∧ t.pc=4388#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x6=dataAddr false (offsetsFor false).desc ∧ t.getReg .x7=dataAddr false (VerifyCapLoad.capOffset l 0) ∧
      t.getReg .x10=dataAddr false (VerifyColumnHead.linkAddress l 0) ∧ t.getReg .x13=BitVec.ofNat 64 (len-1) ∧ t.getReg .x28=baseFor false := by
  have a:=symRun_sound body located s p (by trivial)
  have ⟨cap,link⟩:=numeric ⟨l,layer⟩
  have last:=index ⟨len,by omega⟩ (show 0<len by omega)
  refine ⟨a,rfl,fun _=>rfl,?_,rfl,?_,?_,?_,rfl⟩
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · change s.getReg .x6*368+16765864#64+(s.getReg .x7*92)=_;rw [route,subLayer];exact cap
  · change s.getReg .x10*46+16765496#64=_;rw [arg];exact link
  · change (((s.getReg .x17+18446744073709551615#64) <<< 32) >>> 32)=_;rw [length];exact last
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLayerBody
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLayerLength
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x13 ∧ r≠.x14
def code : List (BitVec 32) := [0x00ffb717#32,0x63470713#32,0x00a70733#32]
theorem located : CodeAt verifyImage 4188#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 23 code (by decide) (by decide +kernel)
shrincs_block address := symRun {noAlias:=true} code 4188#64 4
theorem loadWord : CodeAt verifyImage 4200#64 [0x00074683#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 26 _ (by decide) (by decide +kernel)
theorem run (s : MachineState) (p : s.pc = 4188#64) (rom : Loaded false s)
    (l len m count limit : Nat) (layer : l<8) (head : LayerHeader false l len m count limit) (arg : s.getReg .x10=BitVec.ofNat 64 l) :
    ∃ t : MachineState, Steps verifyImage s 4 4 t ∧ t.pc=4204#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getReg .x13=BitVec.ofNat 64 len := by
  let a:=(offsetsFor false).len+l
  let u:=address.res.toState s
  have ha:=symRun_sound address located s p (by trivial)
  change Steps verifyImage s 3 3 u at ha
  have pu : u.pc=4200#64 := rfl
  have ptr : u.getReg .x14=dataAddr false a := by
    change s.getReg .x10+16762512#64=_
    rw [arg,BitVec.add_comm];change (baseFor false+BitVec.ofNat 64 (offsetsFor false).len)+BitVec.ofNat 64 l=_
    exact sum_addr _ _ _
  have bound : a+1≤sizeFor false := by dsimp [a,offsetsFor,signOffsets,verifyOffsets,sizeFor];omega
  have valid : accessValid (u.getReg .x14) 1=true := ptr ▸ regionAccess false a 1 (Nat.mod_one _) bound (by decide)
  have read : (u.getByte (u.getReg .x14)).zeroExtend 64=BitVec.ofNat 64 len := by
    rw [ptr];apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    have romU : Loaded false u := rom.mem_eq (fun _=>rfl)
    rw [romU.layer_length l len m count limit layer head]
  let i : Instruction:=.base (.LBU .x13 .x14 0)
  let t:=(u.setReg .x13 (BitVec.ofNat 64 len)).setPC (u.pc+4)
  have f : fetch verifyImage u=some i := by rw [loadWord.fetch u pu];rfl
  have z : ordinaryStep u i=some t := by
    rw [classify_sound (i:=i) (m:=.load .bu .x13 .x14 0) rfl]
    change (if accessValid (u.getReg .x14+(0:Word)) 1 then some ((u.setReg .x13 ((u.getByte (u.getReg .x14+0)).zeroExtend 64)).setPC (u.pc+4)) else none) = some t
    rw [show u.getReg .x14+(0:Word)=u.getReg .x14 from BitVec.add_zero _,valid,read];rfl
  have b : Steps verifyImage u 1 1 t := Steps.step f z (.refl t)
  refine ⟨t,ha.trans b,?_,fun _=>rfl,?_,rfl⟩
  · change u.pc+4=_;rw [pu];rfl
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLayerLength
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLayerMass
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x15 ∧ r≠.x16
def code : List (BitVec 32) := [0x00000813#32]
theorem located : CodeAt verifyImage 4248#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 38 code (by decide) (by decide +kernel)
shrincs_block zeroIndex := symRun {noAlias:=true} code 4248#64 2
theorem loadWord : CodeAt verifyImage 4252#64 [0x0007d783#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 39 _ (by decide) (by decide +kernel)
theorem run (s : MachineState) (p : s.pc = 4248#64) (rom : Loaded false s)
    (l len m count limit : Nat) (layer : l<8) (head : LayerHeader false l len m count limit)
    (arg : s.getReg .x15=dataAddr false ((offsetsFor false).mass+2*l)) :
    ∃ t : MachineState, Steps verifyImage s 2 2 t ∧ t.pc=4256#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getReg .x15=BitVec.ofNat 64 m ∧ t.getReg .x16=0 := by
  let a:=(offsetsFor false).mass+2*l
  let u:=zeroIndex.res.toState s
  have ha:=symRun_sound zeroIndex located s p (by trivial)
  change Steps verifyImage s 1 1 u at ha
  have pu : u.pc=4252#64 := rfl
  have ptr : u.getReg .x15=dataAddr false a := arg
  have bound : a%2=0 ∧ a+2≤sizeFor false := by dsimp [a,offsetsFor,signOffsets,verifyOffsets,sizeFor];exact ⟨by omega,by omega⟩
  have valid : accessValid (u.getReg .x15) 2=true := ptr ▸ regionAccess false a 2 bound.1 bound.2 (by decide)
  have read : (u.getHalfword (u.getReg .x15)).zeroExtend 64=BitVec.ofNat 64 m := by
    rw [ptr];apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    have romU : Loaded false u := rom.mem_eq (fun _=>rfl)
    rw [romU.layer_mass l len m count limit layer head]
  let i : Instruction:=.base (.LHU .x15 .x15 0)
  let t:=(u.setReg .x15 (BitVec.ofNat 64 m)).setPC (u.pc+4)
  have f : fetch verifyImage u=some i := by rw [loadWord.fetch u pu];rfl
  have z : ordinaryStep u i=some t := by
    rw [classify_sound (i:=i) (m:=.load .hu .x15 .x15 0) rfl]
    change (if accessValid (u.getReg .x15+(0:Word)) 2 then some ((u.setReg .x15 ((u.getHalfword (u.getReg .x15+0)).zeroExtend 64)).setPC (u.pc+4)) else none) = some t
    rw [show u.getReg .x15+(0:Word)=u.getReg .x15 from BitVec.add_zero _,valid,read];rfl
  have b : Steps verifyImage u 1 1 t := Steps.step f z (.refl t)
  refine ⟨t,ha.trans b,?_,fun _=>rfl,?_,rfl,rfl⟩
  · change u.pc+4=_;rw [pu];rfl
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLayerMass
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLayerPrep
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x6 ∧ r≠.x7 ∧ r≠.x14 ∧ r≠.x15 ∧ r≠.x17
def code : List (BitVec 32) := [0x00151793#32,0x00ffb717#32,0x60870713#32,0x00f707b3#32,0x0025531b#32,0x00200713#32,0x00357393#32,0x00068893#32,0x00d13423#32,0x00d76463#32]
theorem located : CodeAt verifyImage 4204#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 27 code (by decide) (by decide +kernel)
shrincs_block prep := symRun {noAlias:=true} code 4204#64 11
private theorem numeric : ∀ l : Fin 8,
    (BinOp.w .srl).eval (BitVec.ofNat 64 l.val) 2=BitVec.ofNat 64 (l.val/4) ∧
    (BitVec.ofNat 64 l.val &&& 3) = BitVec.ofNat 64 (l.val%4) ∧
    ((BitVec.ofNat 64 l.val <<< 1)+16762488#64) = dataAddr false ((offsetsFor false).mass+2*l.val) := by decide +kernel
theorem run (s : MachineState) (p : s.pc = 4204#64) (l len : Nat) (sp : Word)
    (layer : l<8) (lower : 2<len) (small : len≤23) (arg : s.getReg .x10=BitVec.ofNat 64 l)
    (length : s.getReg .x13=BitVec.ofNat 64 len) (stk : s.getReg .x2=sp) (access : accessValid (sp+8) 8=true) :
    let t:=prep.res.toState s
    Steps verifyImage s 10 10 t ∧ t.pc=4248#64 ∧
      (∀ a,a≠sp+8→t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getMem (sp+8)=BitVec.ofNat 64 len ∧
      t.getReg .x6=BitVec.ofNat 64 (l/4) ∧ t.getReg .x7=BitVec.ofNat 64 (l%4) ∧
      t.getReg .x15=dataAddr false ((offsetsFor false).mass+2*l) ∧ t.getReg .x17=BitVec.ofNat 64 len := by
  have ok : prep.res.obligs s := by
    change accessValid (s.getReg .x2+8) 8=true;rw [stk,access]
  have a:=symRun_sound prep located s p ok
  have ⟨cl,route,massPtr⟩:=numeric ⟨l,layer⟩
  have test : (2#64).ult (s.getReg .x13)=true := by
    rw [length]; change (BitVec.ofNat 64 2).ult _=true
    rw [word_ult_small _ _ (by decide) (by omega)];simp [lower]
  refine ⟨a,?_,?_,?_,?_,?_,?_,?_,length⟩
  · change (if (2#64).ult (s.getReg .x13) then 4248#64 else 4244#64)=_
    rw [test];rfl
  · intro j ne;change (if j=s.getReg .x2+8 then _ else _)=_;rw [stk,if_neg ne];rfl
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · change (if sp+8=s.getReg .x2+8 then s.getReg .x13 else _)=_;rw [stk,if_pos rfl,length]
  · change (BinOp.w .srl).eval (s.getReg .x10) 2=_;rw [arg];exact cl
  · change s.getReg .x10 &&& 3=_;rw [arg];exact route
  · change (s.getReg .x10 <<< (1:Nat))+16762488#64=_;rw [arg];exact massPtr
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLayerPrep
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Run
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Values ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Safe ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem actual_1_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x20=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+4≤sizeFor false) :
    let t:=v1_0.res.toState s
    Steps verifyImage (i1_0.toState s 0x11b8#64) 15 15 t ∧ t.pc=0x11fc#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (start+0) 1 := by
  refine ⟨v1_0_steps s (v1_0_safe s (reg ▸ allocated false start 4 al room)),(v1_0_exit s).1,(v1_0_exit s).2,?_⟩
  rw [value_1_0_31,value_1_0_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled false (start+0) 1 (by decide)
theorem actual_1_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x20=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor false) :
    let t:=v1_4.res.toState s
    Steps verifyImage (i1_4.toState s 0x11b8#64) 15 15 t ∧ t.pc=0x11fc#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (start+4) 1 := by
  refine ⟨v1_4_steps s (v1_4_safe s (reg ▸ allocated false start 8 al room)),(v1_4_exit s).1,(v1_4_exit s).2,?_⟩
  rw [value_1_4_31,value_1_4_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled false (start+4) 1 (by decide)
theorem actual_2_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x20=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor false) :
    let t:=v2_0.res.toState s
    Steps verifyImage (i2_0.toState s 0x11b8#64) 30 30 t ∧ t.pc=0x11fc#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (start+0) 2 := by
  refine ⟨v2_0_steps s (v2_0_safe s (reg ▸ allocated false start 8 al room)),(v2_0_exit s).1,(v2_0_exit s).2,?_⟩
  rw [value_2_0_31,value_2_0_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed false ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled false (start+0) 2 (by decide)
theorem actual_2_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x20=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor false) :
    let t:=v2_4.res.toState s
    Steps verifyImage (i2_4.toState s 0x11b8#64) 30 30 t ∧ t.pc=0x11fc#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (start+4) 2 := by
  refine ⟨v2_4_steps s (v2_4_safe s (reg ▸ allocated false start 12 al room)),(v2_4_exit s).1,(v2_4_exit s).2,?_⟩
  rw [value_2_4_31,value_2_4_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0=packed false ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled false (start+4) 2 (by decide)
theorem actual_3_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x20=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor false) :
    let t:=v3_0.res.toState s
    Steps verifyImage (i3_0.toState s 0x11b8#64) 42 42 t ∧ t.pc=0x11fc#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (start+0) 3 := by
  refine ⟨v3_0_steps s (v3_0_safe s (reg ▸ allocated false start 12 al room)),(v3_0_exit s).1,(v3_0_exit s).2,?_⟩
  rw [value_3_0_31,value_3_0_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed false ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0=packed false ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled false (start+0) 3 (by decide)
theorem actual_3_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x20=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor false) :
    let t:=v3_4.res.toState s
    Steps verifyImage (i3_4.toState s 0x11b8#64) 42 42 t ∧ t.pc=0x11fc#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (start+4) 3 := by
  refine ⟨v3_4_steps s (v3_4_safe s (reg ▸ allocated false start 16 al room)),(v3_4_exit s).1,(v3_4_exit s).2,?_⟩
  rw [value_3_4_31,value_3_4_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0=packed false ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 1=packed false ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled false (start+4) 3 (by decide)
theorem actual_4_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x20=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor false) :
    let t:=v4_0.res.toState s
    Steps verifyImage (i4_0.toState s 0x11b8#64) 54 54 t ∧ t.pc=0x11fc#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (start+0) 4 := by
  refine ⟨v4_0_steps s (v4_0_safe s (reg ▸ allocated false start 16 al room)),(v4_0_exit s).1,(v4_0_exit s).2,?_⟩
  rw [value_4_0_31,value_4_0_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed false ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0=packed false ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 1=packed false ((start+0)+4*3) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled false (start+0) 4 (by decide)
theorem actual_4_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x20=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+20≤sizeFor false) :
    let t:=v4_4.res.toState s
    Steps verifyImage (i4_4.toState s 0x11b8#64) 54 54 t ∧ t.pc=0x11fc#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (start+4) 4 := by
  refine ⟨v4_4_steps s (v4_4_safe s (reg ▸ allocated false start 20 al room)),(v4_4_exit s).1,(v4_4_exit s).2,?_⟩
  rw [value_4_4_31,value_4_4_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0=packed false ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 1=packed false ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x20 + 16#64)) 0=packed false ((start+4)+4*3) 32 := by
    have b:=rom.backing start 16 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled false (start+4) 4 (by decide)
#print axioms actual_4_4
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Run
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Entry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Run ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def frame (r : Reg) := r≠.x5 ∧ r≠.x8 ∧ r≠.x14 ∧ r≠.x19 ∧ r≠.x20 ∧ r≠.x22 ∧ r≠.x23 ∧ r≠.x31
def holds (s : MachineState) (n i : Nat) := s.pc=0x11b8#64 ∧
  s.getReg .x19=0 ∧ s.getReg .x21=BitVec.ofNat 64 (32*n) ∧
  s.getReg .x31=0 ∧ s.getReg .x8=0 ∧ s.getReg .x20=baseFor false+BitVec.ofNat 64 i
def backs (s : MachineState) (off : Nat) :=
  s.setReg .x20 (s.getReg .x20-BitVec.ofNat 64 off)
theorem backs_rom (s : MachineState) (d : Nat) (rom : Loaded false s) : Loaded false (backs s d) := rom

theorem entry_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0)) :
    i1_0.toState (backs s 0) 0x11b8#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(0 : Word))+(0 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+4≤sizeFor false) :
    ∃ t, Steps verifyImage s 15 15 t ∧ t.pc=0x11fc#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (base+0) 1 := by
  have r : (backs s 0).getReg .x20=baseFor false+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_1_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_1_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_1_4 (s : MachineState) (base : Nat) (h : holds s 1 (base+4)) :
    i1_4.toState (backs s 4) 0x11b8#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(4 : Word))+(4 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_1_4 (s : MachineState) (base : Nat) (h : holds s 1 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+8≤sizeFor false) :
    ∃ t, Steps verifyImage s 15 15 t ∧ t.pc=0x11fc#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (base+4) 1 := by
  have r : (backs s 4).getReg .x20=baseFor false+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_1_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_1_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_2_0 (s : MachineState) (base : Nat) (h : holds s 2 (base+0)) :
    i2_0.toState (backs s 0) 0x11b8#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(0 : Word))+(0 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_2_0 (s : MachineState) (base : Nat) (h : holds s 2 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+8≤sizeFor false) :
    ∃ t, Steps verifyImage s 30 30 t ∧ t.pc=0x11fc#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (base+0) 2 := by
  have r : (backs s 0).getReg .x20=baseFor false+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_2_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_2_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_2_4 (s : MachineState) (base : Nat) (h : holds s 2 (base+4)) :
    i2_4.toState (backs s 4) 0x11b8#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(4 : Word))+(4 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_2_4 (s : MachineState) (base : Nat) (h : holds s 2 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+12≤sizeFor false) :
    ∃ t, Steps verifyImage s 30 30 t ∧ t.pc=0x11fc#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (base+4) 2 := by
  have r : (backs s 4).getReg .x20=baseFor false+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_2_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_2_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_3_0 (s : MachineState) (base : Nat) (h : holds s 3 (base+0)) :
    i3_0.toState (backs s 0) 0x11b8#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(0 : Word))+(0 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_3_0 (s : MachineState) (base : Nat) (h : holds s 3 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+12≤sizeFor false) :
    ∃ t, Steps verifyImage s 42 42 t ∧ t.pc=0x11fc#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (base+0) 3 := by
  have r : (backs s 0).getReg .x20=baseFor false+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_3_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_3_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_3_4 (s : MachineState) (base : Nat) (h : holds s 3 (base+4)) :
    i3_4.toState (backs s 4) 0x11b8#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(4 : Word))+(4 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_3_4 (s : MachineState) (base : Nat) (h : holds s 3 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+16≤sizeFor false) :
    ∃ t, Steps verifyImage s 42 42 t ∧ t.pc=0x11fc#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (base+4) 3 := by
  have r : (backs s 4).getReg .x20=baseFor false+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_3_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_3_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_4_0 (s : MachineState) (base : Nat) (h : holds s 4 (base+0)) :
    i4_0.toState (backs s 0) 0x11b8#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(0 : Word))+(0 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_4_0 (s : MachineState) (base : Nat) (h : holds s 4 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+16≤sizeFor false) :
    ∃ t, Steps verifyImage s 54 54 t ∧ t.pc=0x11fc#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (base+0) 4 := by
  have r : (backs s 0).getReg .x20=baseFor false+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_4_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_4_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_4_4 (s : MachineState) (base : Nat) (h : holds s 4 (base+4)) :
    i4_4.toState (backs s 4) 0x11b8#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(4 : Word))+(4 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_4_4 (s : MachineState) (base : Nat) (h : holds s 4 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+20≤sizeFor false) :
    ∃ t, Steps verifyImage s 54 54 t ∧ t.pc=0x11fc#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) (base+4) 4 := by
  have r : (backs s 4).getReg .x20=baseFor false+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_4_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_4_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

#print axioms physical_4_4
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Entry
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimb0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Entry ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
theorem run (s : MachineState) (n offset : Nat) (rom : Loaded false s) (h : holds s n offset)
    (loWidth : 0<n) (hiWidth : n≤4) (aligned : offset%4=0) (room : offset+4*n≤sizeFor false) :
    ∃ (cost : Nat) (t : MachineState), cost ≤ 54 ∧ Steps verifyImage s cost cost t ∧ t.pc=4604#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor false) offset n := by
  let base:=8*(offset/8)
  have align : base%8=0 := by unfold base; omega
  have off : offset=base+0 ∨ offset=base+4 := by unfold base; omega
  have width : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases width with rfl|rfl|rfl|rfl
  · rcases off with of0|of4
    · have hp : holds s 1 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_1_0 s base hp rom align (by omega)
      exact ⟨15,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 1 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_1_4 s base hp rom align (by omega)
      exact ⟨15,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 2 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_2_0 s base hp rom align (by omega)
      exact ⟨30,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 2 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_2_4 s base hp rom align (by omega)
      exact ⟨30,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 3 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_3_0 s base hp rom align (by omega)
      exact ⟨42,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 3 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_3_4 s base hp rom align (by omega)
      exact ⟨42,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 4 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_4_0 s base hp rom align (by omega)
      exact ⟨54,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 4 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_4_4 s base hp rom align (by omega)
      exact ⟨54,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimb0
end
