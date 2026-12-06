import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbFrame
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Trace
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.IndexMath
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.BranchTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCompare

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open ShrincsGolf RiscvZkvm.Rv64 ShrincsGolf.Riscv Memory F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem Loaded.mem_eq {op : Bool} {s t : MachineState} (rom : Loaded op s)
    (mem : ∀ a,t.getMem a=s.getMem a) : Loaded op t := by
  intro i hi
  have eq (a : Word) : t.getByte a=s.getByte a := by simp only [MachineState.getByte,mem]
  rw [eq]; exact rom i hi

theorem row_raw_le_total (x : Desc) (caps : List Nat) (spec : x.t.Spec caps) (i : Nat)
    (inner : i<x.t.mass) (left : i≤x.t.mass/2) : x.t.raw i≤x.t.total := by
  have a:=spec.beforeEq (i+1)
  have b:=spec.beforeEq (x.t.mass+1)
  have hm : ¬ x.t.mass ≤ i := by omega
  have hs : ¬ x.t.mass/2 < i := by omega
  simp only [HalfTable.before,readHalf,if_neg hm,if_neg hs] at a
  change readHalf x.t.raw x.t.mass x.t.total x.t.mass=_ at b
  simp only [readHalf,le_refl,if_true] at b
  rw [a,b]
  exact monotone_prefix _ (by omega)

theorem row_slot {op : Bool} (x : Desc) (safe : SafeDesc x) (i : Nat) (left : i≤x.t.mass/2) :
    (x.offset+4*x.width*i)%4=0 ∧ x.offset+4*x.width*i+4*x.width≤sizeFor op := by
  obtain ⟨al,room,_⟩:=safe
  have h:=Nat.mul_le_mul_left (4*x.width) (show i+1≤x.t.mass/2+1 by omega)
  rw [Nat.mul_add_one] at h
  have lim : 424788≤sizeFor op := by cases op <;> decide
  constructor
  · rw [Nat.add_mod,al,Nat.mul_assoc,Nat.mul_mod_right,Nat.zero_add]
  · omega

theorem word_ult_small (a b : Nat) (ha : a<2^64) (hb : b<2^64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a<b) := by
  change decide (a%(2^64) < b%(2^64)) = decide (a<b)
  simp only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
#print axioms row_raw_le_total
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv Memory F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Loaded.layer_length {op : Bool} {s : MachineState} (rom : Loaded op s) (l len m count limit : Nat)
    (layer : l<8) (head : LayerHeader op l len m count limit) :
    (s.getByte (dataAddr op ((offsetsFor op).len+l))).toNat=len := by
  let a:=(offsetsFor op).len+l
  have room : a<sizeFor op := by
    cases op <;> dsimp [a,offsetsFor,signOffsets,verifyOffsets,sizeFor] <;> omega
  change (s.getByte (baseFor op+BitVec.ofNat 64 a)).toNat=_
  rw [rom a room,data_byte op a room,packed_toNat];exact head.1

theorem Loaded.layer_mass {op : Bool} {s : MachineState} (rom : Loaded op s) (l len m count limit : Nat)
    (layer : l<8) (head : LayerHeader op l len m count limit) :
    (s.getHalfword (dataAddr op ((offsetsFor op).mass+2*l))).toNat=m := by
  let a:=(offsetsFor op).mass+2*l
  have bounds : a%2=0 ∧ a+2≤sizeFor op := by
    cases op <;> dsimp [a,offsetsFor,signOffsets,verifyOffsets,sizeFor] <;> exact ⟨by omega,by omega⟩
  change (s.getHalfword (baseFor op+BitVec.ofNat 64 a)).toNat=_
  rw [rom.halfword a bounds.1 bounds.2,packed_toNat];exact head.2.1

theorem regionAccess (op : Bool) (a size : Nat) (al : a%size=0) (room : a+size≤sizeFor op)
    (pos : size=1 ∨ size=2 ∨ size=4 ∨ size=8) : accessValid (dataAddr op a) size=true := by
  have b : (baseFor op).toNat+sizeFor op=16777216 := by cases op <;> decide
  apply accessValid_of_nat
  · rw [show (dataAddr op a).toNat=(baseFor op).toNat+a from addrValue _ _ (by omega)]
    change _ ≤ 16777216;omega
  · rw [show (dataAddr op a).toNat=(baseFor op).toNat+a from addrValue _ _ (by omega)]
    have b : (baseFor op).toNat%8=0 := by cases op <;> decide
    rcases pos with rfl|rfl|rfl|rfl <;> omega

theorem Loaded.after_stack_word {op : Bool} {s u : MachineState} (rom : Loaded op s) (sp : Word)
    (below : sp.toNat+128≤(baseFor op).toNat) (k : Nat) (range : k+8≤128)
    (mem : ∀ a,a≠sp+BitVec.ofNat 64 k→u.getMem a=s.getMem a) : Loaded op u := by
  intro i hi
  simp only [MachineState.getByte, show u.getMem (alignToDword (baseFor op+BitVec.ofNat 64 i))=
    s.getMem (alignToDword (baseFor op+BitVec.ofNat 64 i)) from mem _ (by
      intro eq;have q:=congrArg BitVec.toNat eq
      rw [F5_2871.Machine.Rv.alignToDword_toNat,addrValue _ _ (by omega),BitVec.toNat_add,BitVec.toNat_ofNat] at q
      have bound : (baseFor op).toNat≤16777216 ∧ (baseFor op).toNat%8=0 := by cases op <;> decide
      omega)]
  exact rom i hi

#print axioms Loaded.layer_mass
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev byteAt (buf : Word) (j : Nat) := buf+BitVec.ofNat 64 j
structure OutputBuffer (op : Bool) (sp buf : Word) (len : Nat) : Prop where
  stack : Within sp 128
  ends : buf.toNat+len ≤ (baseFor op).toNat
  separate : sp.toNat+128 ≤ buf.toNat ∨ buf.toNat+len ≤ sp.toNat

theorem OutputBuffer.value {op : Bool} {sp buf : Word} {len : Nat} (h : OutputBuffer op sp buf len)
    (j : Nat) (hj : j<len) : (byteAt buf j).toNat=buf.toNat+j := by
  have b : (baseFor op).toNat≤16777216 := by cases op <;> decide
  have z:=h.ends
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem OutputBuffer.valid_byte {op : Bool} {sp buf : Word} {len : Nat} (h : OutputBuffer op sp buf len)
    (j : Nat) (hj : j<len) : accessValid (byteAt buf j) 1=true ∧ (byteAt buf j).toNat<(baseFor op).toNat := by
  have b : (baseFor op).toNat≤16777216 := by cases op <;> decide
  have z:=h.ends
  constructor
  · apply accessValid_of_nat
    · rw [h.value j hj];change _ ≤ 16777216;omega
    · exact Nat.mod_one _
  · rw [h.value j hj];omega

theorem OutputBuffer.stack_at {op : Bool} {sp buf : Word} {len : Nat} (h : OutputBuffer op sp buf len)
    (k : Nat) (even : k%8=0) (room : k+8≤128) :
    accessValid (byteAt sp k) 8=true ∧ ∀ j<len, byteAt sp k≠alignToDword (byteAt buf j) := by
  have z:=h.stack.2
  change sp.toNat+128≤16777216 at z
  have al:=h.stack.1
  have sv : (byteAt sp k).toNat=sp.toNat+k := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  constructor
  · apply accessValid_of_nat
    · rw [sv];change _ ≤ 16777216;omega
    · rw [sv];omega
  · intro j hj eq
    have q:=congrArg BitVec.toNat eq
    rw [sv,alignToDword_toNat,h.value j hj] at q
    have sep:=h.separate
    omega

theorem OutputBuffer.byte_ne {op : Bool} {sp buf : Word} {len : Nat} (h : OutputBuffer op sp buf len)
    {i j : Nat} (hi : i<len) (hj : j<len) (ne : i≠j) : byteAt buf i≠byteAt buf j := by
  intro eq;have q:=congrArg BitVec.toNat eq;rw [h.value _ hi,h.value _ hj] at q;omega

def FrameOutside (fn : Word→Word) (buf : Word) (j n : Nat) (k : Word) :=
  ∀ i, j ≤ i → i<j+n → k≠fn (byteAt buf i)

#print axioms OutputBuffer.stack_at
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
def savedReg (i : Fin 13) : Reg :=
  match i.val with
  | 0 => .x1 | 1 => .x8 | 2 => .x9 | 3 => .x18 | 4 => .x19 | 5 => .x20 | 6 => .x21
  | 7 => .x22 | 8 => .x23 | 9 => .x24 | 10 => .x25 | 11 => .x26 | _ => .x27
def savedOffset (i : Fin 13) := 120-8*i.val
def Saved (entry current : MachineState) (sp : Word) :=
  ∀ i : Fin 13,current.getMem (byteAt sp (savedOffset i))=entry.getReg (savedReg i)
theorem savedOffset_valid (i : Fin 13) : savedOffset i%8=0 ∧ savedOffset i+8≤128 := by
  have b:=i.isLt; unfold savedOffset;omega
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignAddress0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def tape : List OpLine := [(0x1fa0#64,0x0004e703#32),(0x1fa4#64,0x00000993#32),(0x1fa8#64,0x00000f93#32),(0x1fac#64,0x00000413#32),(0x1fb0#64,0x00ee0733#32),(0x1fb4#64,0x035a02b3#32),(0x1fb8#64,0x02029293#32),(0x1fbc#64,0x01e2da13#32),(0x1fc0#64,0x01470a33#32),(0x1fc4#64,0x005a9a93#32),(0x1fc8#64,0x0240006f#32)]
theorem code : Located signImage tape := by
  intro x hx; simp only [tape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1000 [0x0004e703#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1001 [0x00000993#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1002 [0x00000f93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1003 [0x00000413#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1004 [0x00ee0733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1005 [0x035a02b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1006 [0x02029293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1007 [0x01e2da13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1008 [0x01470a33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1009 [0x005a9a93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1010 [0x0240006f#32] (by decide) (by decide +kernel)

shrincs_block block := traceRun {noAlias:=true} tape 8096#64 SymState.init

theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded true s)
    (pc : s.pc = 8096#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header true x)
    (desc : s.getReg .x9=dataAddr true (rowAddr true x.id))
    (base : s.getReg .x28=baseFor true)
    (ix : s.getReg .x20=BitVec.ofNat 64 index) (wd : s.getReg .x21=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    let t:=block.res.toState s
    Steps signImage s 11 14 t ∧ t.pc=8172#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ t.getReg .x19=0 ∧
      t.getReg .x21=BitVec.ofNat 64 (32*x.width) ∧
      t.getReg .x31=0 ∧ t.getReg .x8=0 ∧
      t.getReg .x20=dataAddr true (x.offset+4*x.width*index) := by
  have room:=row_inside true x.id rid
  have al:=row_aligned true x.id
  have location : Within (s.getReg .x9) 4 := desc ▸ allocated true _ 4 al (by omega)
  have ok : block.res.obligs s := by
    simp only [Result.obligs,block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact location.1 | exact location.access 0 (by decide) (by decide)
  have st:=(traceRun_sound _ _ s _ _ _ _ code block ((Oblig.all_iff ..).mp ok)).1
  change Steps signImage (SymState.init.toState s 8096#64) 11 14 _ at st
  rw [←pc,SymState.init_toState] at st
  have row:=rom.backing (rowAddr true x.id) 0 al (by decide) (by omega)
  have off : (extractWord32 (s.getMem (s.getReg .x9)) 0).setWidth 64=BitVec.ofNat 64 x.offset := by
    rw [desc]
    change (extractWord32 (s.getMem (baseFor true+BitVec.ofNat 64 (rowAddr true x.id))) 0).setWidth 64=_
    have r0 : extractWord32 (s.getMem (baseFor true+BitVec.ofNat 64 (rowAddr true x.id))) 0=packed true (rowAddr true x.id) 32 := by
      change extractWord32 (s.getMem ((baseFor true+BitVec.ofNat 64 (rowAddr true x.id))+0#64)) 0=packed true (rowAddr true x.id) 32 at row
      rw [BitVec.add_zero] at row
      exact row
    rw [r0]
    have hn : (packed true (rowAddr true x.id) 32).toNat=x.offset := header.1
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignAddress0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignAddress1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def tape : List OpLine := [(0x20f8#64,0x0004e703#32),(0x20fc#64,0x00000c93#32),(0x2100#64,0x00000b13#32),(0x2104#64,0x00000c13#32),(0x2108#64,0x00ee0733#32),(0x210c#64,0x03bd02b3#32),(0x2110#64,0x02029293#32),(0x2114#64,0x01e2dd13#32),(0x2118#64,0x01a70d33#32),(0x211c#64,0x005d9d93#32),(0x2120#64,0x0240006f#32)]
theorem code : Located signImage tape := by
  intro x hx; simp only [tape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1086 [0x0004e703#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1087 [0x00000c93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1088 [0x00000b13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1089 [0x00000c13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1090 [0x00ee0733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1091 [0x03bd02b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1092 [0x02029293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1093 [0x01e2dd13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1094 [0x01a70d33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1095 [0x005d9d93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1096 [0x0240006f#32] (by decide) (by decide +kernel)

shrincs_block block := traceRun {noAlias:=true} tape 8440#64 SymState.init

theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded true s)
    (pc : s.pc = 8440#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header true x)
    (desc : s.getReg .x9=dataAddr true (rowAddr true x.id))
    (base : s.getReg .x28=baseFor true)
    (ix : s.getReg .x26=BitVec.ofNat 64 index) (wd : s.getReg .x27=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    let t:=block.res.toState s
    Steps signImage s 11 14 t ∧ t.pc=8516#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ t.getReg .x25=0 ∧
      t.getReg .x27=BitVec.ofNat 64 (32*x.width) ∧
      t.getReg .x22=0 ∧ t.getReg .x24=0 ∧
      t.getReg .x26=dataAddr true (x.offset+4*x.width*index) := by
  have room:=row_inside true x.id rid
  have al:=row_aligned true x.id
  have location : Within (s.getReg .x9) 4 := desc ▸ allocated true _ 4 al (by omega)
  have ok : block.res.obligs s := by
    simp only [Result.obligs,block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact location.1 | exact location.access 0 (by decide) (by decide)
  have st:=(traceRun_sound _ _ s _ _ _ _ code block ((Oblig.all_iff ..).mp ok)).1
  change Steps signImage (SymState.init.toState s 8440#64) 11 14 _ at st
  rw [←pc,SymState.init_toState] at st
  have row:=rom.backing (rowAddr true x.id) 0 al (by decide) (by omega)
  have off : (extractWord32 (s.getMem (s.getReg .x9)) 0).setWidth 64=BitVec.ofNat 64 x.offset := by
    rw [desc]
    change (extractWord32 (s.getMem (baseFor true+BitVec.ofNat 64 (rowAddr true x.id))) 0).setWidth 64=_
    have r0 : extractWord32 (s.getMem (baseFor true+BitVec.ofNat 64 (rowAddr true x.id))) 0=packed true (rowAddr true x.id) 32 := by
      change extractWord32 (s.getMem ((baseFor true+BitVec.ofNat 64 (rowAddr true x.id))+0#64)) 0=packed true (rowAddr true x.id) 32 at row
      rw [BitVec.add_zero] at row
      exact row
    rw [r0]
    have hn : (packed true (rowAddr true x.id) 32).toNat=x.offset := header.1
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignAddress1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignAddress2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def tape : List OpLine := [(0x2090#64,0x0004e703#32),(0x2094#64,0x00000a13#32),(0x2098#64,0x00000493#32),(0x209c#64,0x00000993#32),(0x20a0#64,0x00ee0733#32),(0x20a4#64,0x036a88b3#32),(0x20a8#64,0x02089893#32),(0x20ac#64,0x01e8da93#32),(0x20b0#64,0x01570ab3#32),(0x20b4#64,0x005b1b13#32),(0x20b8#64,0x13c0006f#32)]
theorem code : Located signImage tape := by
  intro x hx; simp only [tape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1060 [0x0004e703#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1061 [0x00000a13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1062 [0x00000493#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1063 [0x00000993#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1064 [0x00ee0733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1065 [0x036a88b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1066 [0x02089893#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1067 [0x01e8da93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1068 [0x01570ab3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1069 [0x005b1b13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1070 [0x13c0006f#32] (by decide) (by decide +kernel)

shrincs_block block := traceRun {noAlias:=true} tape 8336#64 SymState.init

theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded true s)
    (pc : s.pc = 8336#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header true x)
    (desc : s.getReg .x9=dataAddr true (rowAddr true x.id))
    (base : s.getReg .x28=baseFor true)
    (ix : s.getReg .x21=BitVec.ofNat 64 index) (wd : s.getReg .x22=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    let t:=block.res.toState s
    Steps signImage s 11 14 t ∧ t.pc=8692#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ t.getReg .x20=0 ∧
      t.getReg .x22=BitVec.ofNat 64 (32*x.width) ∧
      t.getReg .x9=0 ∧ t.getReg .x19=0 ∧
      t.getReg .x21=dataAddr true (x.offset+4*x.width*index) := by
  have room:=row_inside true x.id rid
  have al:=row_aligned true x.id
  have location : Within (s.getReg .x9) 4 := desc ▸ allocated true _ 4 al (by omega)
  have ok : block.res.obligs s := by
    simp only [Result.obligs,block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact location.1 | exact location.access 0 (by decide) (by decide)
  have st:=(traceRun_sound _ _ s _ _ _ _ code block ((Oblig.all_iff ..).mp ok)).1
  change Steps signImage (SymState.init.toState s 8336#64) 11 14 _ at st
  rw [←pc,SymState.init_toState] at st
  have row:=rom.backing (rowAddr true x.id) 0 al (by decide) (by omega)
  have off : (extractWord32 (s.getMem (s.getReg .x9)) 0).setWidth 64=BitVec.ofNat 64 x.offset := by
    rw [desc]
    change (extractWord32 (s.getMem (baseFor true+BitVec.ofNat 64 (rowAddr true x.id))) 0).setWidth 64=_
    have r0 : extractWord32 (s.getMem (baseFor true+BitVec.ofNat 64 (rowAddr true x.id))) 0=packed true (rowAddr true x.id) 32 := by
      change extractWord32 (s.getMem ((baseFor true+BitVec.ofNat 64 (rowAddr true x.id))+0#64)) 0=packed true (rowAddr true x.id) 32 at row
      rw [BitVec.add_zero] at row
      exact row
    rw [r0]
    have hn : (packed true (rowAddr true x.id) 32).toNat=x.offset := header.1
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignAddress2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCapLoad
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x14 ∧ r≠.x18
def code : List (BitVec 32) := [0x00281713#32,0x00e38733#32]
theorem located : CodeAt signImage 8260#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1041 code (by decide) (by decide +kernel)
shrincs_block address := symRun {noAlias:=true} code 8260#64 3
theorem loadWord : CodeAt signImage 8268#64 [0x00072903#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1043 _ (by decide) (by decide +kernel)
def capOffset (l j : Nat) := (offsetsFor true).cap+4*(23*l+j)
theorem run (s : MachineState) (x : Desc) (l j cap : Nat) (p : s.pc = 8260#64)
    (rom : Loaded true s) (layer : l<8) (column : j<23) (link : Linked true l j cap x) (small : cap<128)
    (base : s.getReg .x7=dataAddr true (capOffset l 0)) (index : s.getReg .x16=BitVec.ofNat 64 j) :
    ∃ t : MachineState, Steps signImage s 3 3 t ∧ t.pc=8272#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x18=BitVec.ofNat 64 cap := by
  let a:=capOffset l j
  let u:=address.res.toState s
  have ha:=symRun_sound address located s p (by trivial)
  change Steps signImage s 2 2 u at ha
  have pu : u.pc=8268#64 := rfl
  have imem : ∀ a,u.getMem a=s.getMem a := fun _=>rfl
  have scale : (BitVec.ofNat 64 j <<< 2)=BitVec.ofNat 64 (4*j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
  have atAddr : u.getReg .x14=dataAddr true a := by
    change s.getReg .x7+(s.getReg .x16 <<< (2:Nat))=_
    rw [base,index,scale];unfold dataAddr;rw [sum_addr];congr 2;dsimp [a,capOffset];omega
  have bounds : a%4=0 ∧ a+4≤sizeFor true := by
    dsimp [a,capOffset,offsetsFor,signOffsets,verifyOffsets,sizeFor];constructor <;> omega
  have valid : accessValid (u.getReg .x14) 4=true := by
    rw [atAddr];apply accessValid_of_nat
    · change (dataAddr true a).toNat+4 ≤ 16777216
      unfold dataAddr;rw [addrValue _ _ (by omega)]
      have b : (baseFor true).toNat+sizeFor true=16777216 := by decide
      omega
    · unfold dataAddr;rw [addrValue _ _ (by omega)]
      have b : (baseFor true).toNat%4=0 := by decide
      omega
  have actual : (u.getWord32 (u.getReg .x14)).toNat=cap := by
    rw [atAddr];change (u.getWord32 (dataAddr true a)).toNat=_
    have mem : u.getWord32 (dataAddr true a)=s.getWord32 (dataAddr true a) := by simp only [MachineState.getWord32,imem]
    rw [mem];exact (rom.column_indices l j cap x layer column link).2
  have w : (u.getWord32 (u.getReg .x14)).signExtend 64=BitVec.ofNat 64 cap := by
    have eq : u.getWord32 (u.getReg .x14)=BitVec.ofNat 32 cap := by
      apply BitVec.eq_of_toNat_eq;rw [actual,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [eq,small_sext _ (by omega)]
  let i : Instruction:=.base (.LW .x18 .x14 0)
  let t:=(u.setReg .x18 (BitVec.ofNat 64 cap)).setPC (u.pc+4)
  have f : fetch signImage u=some i := by rw [loadWord.fetch u pu];rfl
  have z : ordinaryStep u i=some t := by
    rw [classify_sound (i:=i) (m:=.load .w .x18 .x14 0) rfl]
    change (if accessValid (u.getReg .x14+(0:Word)) 4 then some ((u.setReg .x18 ((u.getWord32 (u.getReg .x14+(0:Word))).signExtend 64)).setPC (u.pc+4)) else none) = some t
    rw [show u.getReg .x14+(0:Word)=u.getReg .x14 from BitVec.add_zero _,valid];simp only [if_true,w];rfl
  have b : Steps signImage u 1 1 t := Steps.step f z (.refl t)
  refine ⟨t,ha.trans b,?_,fun a=>imem a,?_,?_⟩
  · change u.pc+4=_;rw [pu];rfl
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCapLoad
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCapSelect
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x18 ∧ r≠.x19
def site : List OpLine := [(8272#64,0x00f96463#32),(8276#64,0x00078913#32),(8280#64,0x00000993#32),(8284#64,0x06091263#32)]
theorem located : Located signImage site := by
  intro x hx;simp only [site,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1044 [0x00f96463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1045 [0x00078913#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1046 [0x00000993#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1047 [0x06091263#32] (by decide) (by decide +kernel)
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
def capOpenTape : List OpLine := [(8272#64,0x00f96463#32),(8280#64,0x00000993#32),(8284#64,0x06091263#32)]
private theorem capOpenLoc : Located signImage capOpenTape := fun z hz=>located z ((show capOpenTape ⊆ site by decide) hz)
shrincs_block capOpenResult := (branchRun {noAlias:=true} 8384#64 capOpenTape SymState.init).map Prod.fst
wots_guards capOpenGuard := ((branchRun {noAlias:=true} 8384#64 capOpenTape SymState.init).map Prod.snd).getD []
theorem capOpen_run (s : MachineState) (p : s.pc = 8272#64)
    (small : (s.getReg .x18).ult (s.getReg .x15)=true) (nz : s.getReg .x18 ≠ 0) :
    let t:=capOpenResult.res.toState s
    Steps signImage s 3 3 t ∧ t.pc=8384#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=0 ∧ t.getReg .x18=s.getReg .x18 := by
  have g : GuardsHold s capOpenGuard.val := by
    intro x hx
    simp only [capOpenGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · change (if (s.getReg .x18).ult (s.getReg .x15) then 8280#64 else 8276#64) = 8280#64
      rw [small];rfl
    · change (if (s.getReg .x18 != 0) then 8384#64 else 8288#64) = 8384#64
      simp [nz] <;> exact nz
  have st:=(branchRun_sound _ _ s _ _ _ _ _ capOpenLoc (unpack capOpenResult capOpenGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps signImage (SymState.init.toState s 8272#64) 3 3 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r hr;cases r <;> simp [frame] at hr <;> rfl
def capZeroTape : List OpLine := [(8272#64,0x00f96463#32),(8280#64,0x00000993#32),(8284#64,0x06091263#32)]
private theorem capZeroLoc : Located signImage capZeroTape := fun z hz=>located z ((show capZeroTape ⊆ site by decide) hz)
shrincs_block capZeroResult := (branchRun {noAlias:=true} 8288#64 capZeroTape SymState.init).map Prod.fst
wots_guards capZeroGuard := ((branchRun {noAlias:=true} 8288#64 capZeroTape SymState.init).map Prod.snd).getD []
theorem capZero_run (s : MachineState) (p : s.pc = 8272#64)
    (small : (s.getReg .x18).ult (s.getReg .x15)=true) (nz : s.getReg .x18 = 0) :
    let t:=capZeroResult.res.toState s
    Steps signImage s 3 3 t ∧ t.pc=8288#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=0 ∧ t.getReg .x18=s.getReg .x18 := by
  have g : GuardsHold s capZeroGuard.val := by
    intro x hx
    simp only [capZeroGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · change (if (s.getReg .x18).ult (s.getReg .x15) then 8280#64 else 8276#64) = 8280#64
      rw [small];rfl
    · change (if (s.getReg .x18 != 0) then 8384#64 else 8288#64) = 8288#64
      simp [nz] <;> exact nz
  have st:=(branchRun_sound _ _ s _ _ _ _ _ capZeroLoc (unpack capZeroResult capZeroGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps signImage (SymState.init.toState s 8272#64) 3 3 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r hr;cases r <;> simp [frame] at hr <;> rfl
def massOpenTape : List OpLine := [(8272#64,0x00f96463#32),(8276#64,0x00078913#32),(8280#64,0x00000993#32),(8284#64,0x06091263#32)]
private theorem massOpenLoc : Located signImage massOpenTape := fun z hz=>located z ((show massOpenTape ⊆ site by decide) hz)
shrincs_block massOpenResult := (branchRun {noAlias:=true} 8384#64 massOpenTape SymState.init).map Prod.fst
wots_guards massOpenGuard := ((branchRun {noAlias:=true} 8384#64 massOpenTape SymState.init).map Prod.snd).getD []
theorem massOpen_run (s : MachineState) (p : s.pc = 8272#64)
    (small : (s.getReg .x18).ult (s.getReg .x15)=false) (nz : s.getReg .x15 ≠ 0) :
    let t:=massOpenResult.res.toState s
    Steps signImage s 4 4 t ∧ t.pc=8384#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=0 ∧ t.getReg .x18=s.getReg .x15 := by
  have g : GuardsHold s massOpenGuard.val := by
    intro x hx
    simp only [massOpenGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · change (if (s.getReg .x18).ult (s.getReg .x15) then 8280#64 else 8276#64) = 8276#64
      rw [small];rfl
    · change (if (s.getReg .x15 != 0) then 8384#64 else 8288#64) = 8384#64
      simp [nz] <;> exact nz
  have st:=(branchRun_sound _ _ s _ _ _ _ _ massOpenLoc (unpack massOpenResult massOpenGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps signImage (SymState.init.toState s 8272#64) 4 4 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r hr;cases r <;> simp [frame] at hr <;> rfl
def massZeroTape : List OpLine := [(8272#64,0x00f96463#32),(8276#64,0x00078913#32),(8280#64,0x00000993#32),(8284#64,0x06091263#32)]
private theorem massZeroLoc : Located signImage massZeroTape := fun z hz=>located z ((show massZeroTape ⊆ site by decide) hz)
shrincs_block massZeroResult := (branchRun {noAlias:=true} 8288#64 massZeroTape SymState.init).map Prod.fst
wots_guards massZeroGuard := ((branchRun {noAlias:=true} 8288#64 massZeroTape SymState.init).map Prod.snd).getD []
theorem massZero_run (s : MachineState) (p : s.pc = 8272#64)
    (small : (s.getReg .x18).ult (s.getReg .x15)=false) (nz : s.getReg .x15 = 0) :
    let t:=massZeroResult.res.toState s
    Steps signImage s 4 4 t ∧ t.pc=8288#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=0 ∧ t.getReg .x18=s.getReg .x15 := by
  have g : GuardsHold s massZeroGuard.val := by
    intro x hx
    simp only [massZeroGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · change (if (s.getReg .x18).ult (s.getReg .x15) then 8280#64 else 8276#64) = 8276#64
      rw [small];rfl
    · change (if (s.getReg .x15 != 0) then 8384#64 else 8288#64) = 8288#64
      simp [nz] <;> exact nz
  have st:=(branchRun_sound _ _ s _ _ _ _ _ massZeroLoc (unpack massZeroResult massZeroGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps signImage (SymState.init.toState s 8272#64) 4 4 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r hr;cases r <;> simp [frame] at hr <;> rfl
theorem run (s : MachineState) (m cap : Nat) (p : s.pc=8272#64) (sm : m<2048) (sc : cap<128)
    (mass : s.getReg .x15=BitVec.ofNat 64 m) (col : s.getReg .x18=BitVec.ofNat 64 cap) :
    ∃ (n : Nat) (t : MachineState), n≤4 ∧ Steps signImage s n n t ∧
      t.pc=(if min cap m=0 then 8288#64 else 8384#64) ∧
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCapSelect
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnHead
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x9 ∧ r≠.x14 ∧ r≠.x17 ∧ r≠.x29 ∧ r≠.x30
def addressCode : List (BitVec 32) := [0x00181713#32,0x00e50733#32]
theorem addressLocated : CodeAt signImage 8024#64 addressCode := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 982 addressCode (by decide) (by decide +kernel)
shrincs_block address := symRun {noAlias:=true} addressCode 8024#64 3
def rowCode : List (BitVec 32) := [0x01800893#32,0x031704b3#32,0x009304b3#32,0x0084be83#32,0x0104bf03#32]
theorem rowLocated : CodeAt signImage 8036#64 rowCode := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 985 rowCode (by decide) (by decide +kernel)
shrincs_block row := symRun {noAlias:=true} rowCode 8036#64 6
theorem loadWord : CodeAt signImage 8032#64 [0x00075703#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 984 _ (by decide) (by decide +kernel)
theorem guardWord : CodeAt signImage 8056#64 [0x0807ca63#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 990 _ (by decide) (by decide +kernel)
def linkAddress (l j : Nat) := (offsetsFor true).link+2*(23*l+j)
theorem run (s : MachineState) (x : Desc) (m l j cap : Nat) (p : s.pc = 8024#64)
    (rom : Loaded true s) (layer : l<8) (column : j<23) (link : Linked true l j cap x)
    (rid : x.id<124) (header : Header true x) (small : m<2048) (mass : s.getReg .x15=BitVec.ofNat 64 m)
    (base : s.getReg .x10=dataAddr true (linkAddress l 0)) (index : s.getReg .x16=BitVec.ofNat 64 j)
    (dir : s.getReg .x6=dataAddr true (offsetsFor true).desc) :
    ∃ t : MachineState, Steps signImage s 9 12 t ∧ t.pc=8060#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x9=dataAddr true (rowAddr true x.id) ∧ pairNat (t.getReg .x29) (t.getReg .x30)=x.t.total := by
  let a:=linkAddress l j
  let u:=address.res.toState s
  have ha:=symRun_sound address addressLocated s p (by trivial)
  change Steps signImage s 2 2 u at ha
  have pu : u.pc=8032#64 := rfl
  have imem : ∀ a,u.getMem a=s.getMem a := fun _=>rfl
  have scale : (BitVec.ofNat 64 j <<< 1)=BitVec.ofNat 64 (2*j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
  have atAddr : u.getReg .x14=dataAddr true a := by
    change s.getReg .x10+(s.getReg .x16 <<< (1:Nat))=_
    rw [base,index,scale];unfold dataAddr;rw [sum_addr];congr 2;dsimp [a,linkAddress];omega
  have bounds : a%2=0 ∧ a+2≤sizeFor true := by
    dsimp [a,linkAddress,offsetsFor,signOffsets,verifyOffsets,sizeFor];constructor <;> omega
  have valid : accessValid (u.getReg .x14) 2=true := by
    rw [atAddr];apply accessValid_of_nat
    · change (dataAddr true a).toNat+2 ≤ 16777216
      unfold dataAddr;rw [addrValue _ _ (by omega)]
      have b : (baseFor true).toNat+sizeFor true=16777216 := by decide
      omega
    · unfold dataAddr;rw [addrValue _ _ (by omega)]
      have b : (baseFor true).toNat%2=0 := by decide
      omega
  have actual : (u.getHalfword (u.getReg .x14)).toNat=x.id := by
    rw [atAddr]
    have mem : u.getHalfword (dataAddr true a)=s.getHalfword (dataAddr true a) := by simp only [MachineState.getHalfword,imem]
    rw [mem];exact (rom.column_indices l j cap x layer column link).1
  have w : (u.getHalfword (u.getReg .x14)).zeroExtend 64=BitVec.ofNat 64 x.id := by
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_setWidth,actual,BitVec.toNat_ofNat]
  let i : Instruction:=.base (.LHU .x14 .x14 0)
  let v:=(u.setReg .x14 (BitVec.ofNat 64 x.id)).setPC (u.pc+4)
  have f : fetch signImage u=some i := by rw [loadWord.fetch u pu];rfl
  have z : ordinaryStep u i=some v := by
    rw [classify_sound (i:=i) (m:=.load .hu .x14 .x14 0) rfl]
    change (if accessValid (u.getReg .x14+(0:Word)) 2 then some ((u.setReg .x14 ((u.getHalfword (u.getReg .x14+0)).zeroExtend 64)).setPC (u.pc+4)) else none) = some v
    rw [show u.getReg .x14+(0:Word)=u.getReg .x14 from BitVec.add_zero _,valid];simp only [if_true,w];rfl
  have b : Steps signImage u 1 1 v := Steps.step f z (.refl v)
  have pv : v.pc=8036#64 := by change u.pc+4=_;rw [pu];rfl
  let d:=dataAddr true (rowAddr true x.id)
  let addrWord:=v.getReg .x6+(v.getReg .x14*24)
  have ad : addrWord=d := by
    change s.getReg .x6+(BitVec.ofNat 64 x.id*BitVec.ofNat 64 24)=_
    rw [dir,←BitVec.ofNat_mul];unfold d dataAddr rowAddr;rw [sum_addr,Nat.mul_comm x.id]
  have bounded : (baseFor true).toNat+sizeFor true=16777216 := by decide
  have room:=row_inside true x.id rid
  have al:=row_aligned true x.id
  have access (k : Nat) (bound : k=8 ∨ k=16) : accessValid (addrWord+BitVec.ofNat 64 k) 8=true := by
    rw [ad];unfold d dataAddr;rw [sum_addr];apply accessValid_of_nat
    · rw [addrValue _ _ (by omega)];change _ ≤ 16777216;omega
    · rw [addrValue _ _ (by omega)];have h : (baseFor true).toNat%8=0 := by decide
      omega
  let y:=row.res.toState v
  have ok : row.res.obligs v := by
    simp only [Result.obligs,row.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨access 16 (Or.inr rfl),access 8 (Or.inl rfl)⟩
  have c:=symRun_sound row rowLocated v pv ok
  change Steps signImage v 5 8 y at c
  have py : y.pc=8056#64 := rfl
  let jump : Instruction:=.base (.BLT .x15 .x0 0x94)
  have g : fetch signImage y=some jump := by rw [guardWord.fetch y py];rfl
  have good : (y.getReg .x15).slt (y.getReg .x0)=false := by
    change (s.getReg .x15).slt (0:Word)=false;rw [mass,small_nonnegative _ small]
  let t:=y.setPC (y.pc+4)
  have js : ordinaryStep y jump=some t := by
    rw [classify_sound (i:=jump) (m:=.branch .lt .x15 .x0 _) rfl]
    change some (y.setPC (if (y.getReg .x15).slt (y.getReg .x0) then _ else y.pc+4))=some t
    rw [good];rfl
  have jmp : Steps signImage y 1 1 t:=Steps.step g js (.refl t)
  refine ⟨t,((ha.trans b).trans c).trans jmp,?_,fun _=>rfl,?_,ad,?_⟩
  · change y.pc+4=_;rw [py];rfl
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · change (s.getMem (addrWord+16)).toNat*2^64+(s.getMem (addrWord+8)).toNat=_
    rw [ad]
    have h:=(rom.descriptor x rid header).2.2.2
    change (s.getMem (dataAddr true (rowAddr true x.id+8))).toNat+2^64*(s.getMem (dataAddr true (rowAddr true x.id+16))).toNat=_ at h
    change (s.getMem (baseFor true+BitVec.ofNat 64 (rowAddr true x.id)+BitVec.ofNat 64 16)).toNat*2^64+(s.getMem (baseFor true+BitVec.ofNat 64 (rowAddr true x.id)+BitVec.ofNat 64 8)).toNat=_
    rw [sum_addr,sum_addr];unfold dataAddr at h;omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnHead
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnLoop
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
structure Start (s : MachineState) (l j m rank len : Nat) (sp buf : Word) : Prop where
  rom : Loaded true s
  mass : s.getReg .x15=BitVec.ofNat 64 m
  rankIn : SignSearchBranch.rank s=rank
  linkBase : s.getReg .x10=dataAddr true (SignColumnHead.linkAddress l 0)
  index : s.getReg .x16=BitVec.ofNat 64 j
  dir : s.getReg .x6=dataAddr true (offsetsFor true).desc
  capBase : s.getReg .x7=dataAddr true (SignCapLoad.capOffset l 0)
  base : s.getReg .x28=baseFor true
  endIndex : s.getReg .x13=BitVec.ofNat 64 (len-1)
  stack : s.getReg .x2=sp
  target : s.getMem (sp+16)=buf
  length : s.getMem (sp+8)=BitVec.ofNat 64 len
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLayerBody
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x5 ∧ r≠.x6 ∧ r≠.x7 ∧ r≠.x10 ∧ r≠.x13 ∧ r≠.x14 ∧ r≠.x17 ∧ r≠.x28
def code : List (BitVec 32) := [0xfff88893#32,0x02089893#32,0x0208d693#32,0x02e00713#32,0x02e50533#32,0x00ffb717#32,0x33070713#32,0x00a70533#32,0x05c00713#32,0x02e383b3#32,0x17000713#32,0x02e30733#32,0x00ffb297#32,0x48428293#32,0x00e28733#32,0x00ffa297#32,0x76828313#32,0x007703b3#32,0x00f93717#32,0xa6470e13#32,0x0340006f#32]
theorem located : CodeAt signImage 7892#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 949 code (by decide) (by decide +kernel)
shrincs_block body := symRun {noAlias:=true} code 7892#64 22
private theorem numeric : ∀ l : Fin 8,
    BitVec.ofNat 64 (l.val/4)*368+16765832#64+(BitVec.ofNat 64 (l.val%4)*92)=dataAddr true (SignCapLoad.capOffset l.val 0) ∧
    BitVec.ofNat 64 l.val*46+16765464#64=dataAddr true (SignColumnHead.linkAddress l.val 0) := by decide +kernel
private theorem index : ∀ n : Fin 24, 0<n.val →
    (((BitVec.ofNat 64 n.val+18446744073709551615#64) <<< 32) >>> 32)=BitVec.ofNat 64 (n.val-1) := by decide +kernel
theorem run (s : MachineState) (p : s.pc = 7892#64) (l len : Nat) (layer : l<8) (lower : 2<len) (small : len≤23)
    (arg : s.getReg .x10=BitVec.ofNat 64 l) (route : s.getReg .x6=BitVec.ofNat 64 (l/4))
    (subLayer : s.getReg .x7=BitVec.ofNat 64 (l%4)) (length : s.getReg .x17=BitVec.ofNat 64 len) :
    let t:=body.res.toState s
    Steps signImage s 21 30 t ∧ t.pc=8024#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x6=dataAddr true (offsetsFor true).desc ∧ t.getReg .x7=dataAddr true (SignCapLoad.capOffset l 0) ∧
      t.getReg .x10=dataAddr true (SignColumnHead.linkAddress l 0) ∧ t.getReg .x13=BitVec.ofNat 64 (len-1) ∧ t.getReg .x28=baseFor true := by
  have a:=symRun_sound body located s p (by trivial)
  have ⟨cap,link⟩:=numeric ⟨l,layer⟩
  have last:=index ⟨len,by omega⟩ (show 0<len by omega)
  refine ⟨a,rfl,fun _=>rfl,?_,rfl,?_,?_,?_,rfl⟩
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · change s.getReg .x6*368+16765832#64+(s.getReg .x7*92)=_;rw [route,subLayer];exact cap
  · change s.getReg .x10*46+16765464#64=_;rw [arg];exact link
  · change (((s.getReg .x17+18446744073709551615#64) <<< 32) >>> 32)=_;rw [length];exact last
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLayerBody
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLayerLength
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x13 ∧ r≠.x14
def code : List (BitVec 32) := [0x00ffa717#32,0x7e070713#32,0x00a70733#32]
theorem located : CodeAt signImage 7824#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 932 code (by decide) (by decide +kernel)
shrincs_block address := symRun {noAlias:=true} code 7824#64 4
theorem loadWord : CodeAt signImage 7836#64 [0x00074683#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 935 _ (by decide) (by decide +kernel)
theorem run (s : MachineState) (p : s.pc = 7824#64) (rom : Loaded true s)
    (l len m count limit : Nat) (layer : l<8) (head : LayerHeader true l len m count limit) (arg : s.getReg .x10=BitVec.ofNat 64 l) :
    ∃ t : MachineState, Steps signImage s 4 4 t ∧ t.pc=7840#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getReg .x13=BitVec.ofNat 64 len := by
  let a:=(offsetsFor true).len+l
  let u:=address.res.toState s
  have ha:=symRun_sound address located s p (by trivial)
  change Steps signImage s 3 3 u at ha
  have pu : u.pc=7836#64 := rfl
  have ptr : u.getReg .x14=dataAddr true a := by
    change s.getReg .x10+16762480#64=_
    rw [arg,BitVec.add_comm];change (baseFor true+BitVec.ofNat 64 (offsetsFor true).len)+BitVec.ofNat 64 l=_
    exact sum_addr _ _ _
  have bound : a+1≤sizeFor true := by dsimp [a,offsetsFor,signOffsets,verifyOffsets,sizeFor];omega
  have valid : accessValid (u.getReg .x14) 1=true := ptr ▸ regionAccess true a 1 (Nat.mod_one _) bound (by decide)
  have read : (u.getByte (u.getReg .x14)).zeroExtend 64=BitVec.ofNat 64 len := by
    rw [ptr];apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    have romU : Loaded true u := rom.mem_eq (fun _=>rfl)
    rw [romU.layer_length l len m count limit layer head]
  let i : Instruction:=.base (.LBU .x13 .x14 0)
  let t:=(u.setReg .x13 (BitVec.ofNat 64 len)).setPC (u.pc+4)
  have f : fetch signImage u=some i := by rw [loadWord.fetch u pu];rfl
  have z : ordinaryStep u i=some t := by
    rw [classify_sound (i:=i) (m:=.load .bu .x13 .x14 0) rfl]
    change (if accessValid (u.getReg .x14+(0:Word)) 1 then some ((u.setReg .x13 ((u.getByte (u.getReg .x14+0)).zeroExtend 64)).setPC (u.pc+4)) else none) = some t
    rw [show u.getReg .x14+(0:Word)=u.getReg .x14 from BitVec.add_zero _,valid,read];rfl
  have b : Steps signImage u 1 1 t := Steps.step f z (.refl t)
  refine ⟨t,ha.trans b,?_,fun _=>rfl,?_,rfl⟩
  · change u.pc+4=_;rw [pu];rfl
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLayerLength
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLayerMass
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x15 ∧ r≠.x16
def code : List (BitVec 32) := [0x00000813#32]
theorem located : CodeAt signImage 7884#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 947 code (by decide) (by decide +kernel)
shrincs_block zeroIndex := symRun {noAlias:=true} code 7884#64 2
theorem loadWord : CodeAt signImage 7888#64 [0x0007d783#32] :=
  ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 948 _ (by decide) (by decide +kernel)
theorem run (s : MachineState) (p : s.pc = 7884#64) (rom : Loaded true s)
    (l len m count limit : Nat) (layer : l<8) (head : LayerHeader true l len m count limit)
    (arg : s.getReg .x15=dataAddr true ((offsetsFor true).mass+2*l)) :
    ∃ t : MachineState, Steps signImage s 2 2 t ∧ t.pc=7892#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getReg .x15=BitVec.ofNat 64 m ∧ t.getReg .x16=0 := by
  let a:=(offsetsFor true).mass+2*l
  let u:=zeroIndex.res.toState s
  have ha:=symRun_sound zeroIndex located s p (by trivial)
  change Steps signImage s 1 1 u at ha
  have pu : u.pc=7888#64 := rfl
  have ptr : u.getReg .x15=dataAddr true a := arg
  have bound : a%2=0 ∧ a+2≤sizeFor true := by dsimp [a,offsetsFor,signOffsets,verifyOffsets,sizeFor];exact ⟨by omega,by omega⟩
  have valid : accessValid (u.getReg .x15) 2=true := ptr ▸ regionAccess true a 2 bound.1 bound.2 (by decide)
  have read : (u.getHalfword (u.getReg .x15)).zeroExtend 64=BitVec.ofNat 64 m := by
    rw [ptr];apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    have romU : Loaded true u := rom.mem_eq (fun _=>rfl)
    rw [romU.layer_mass l len m count limit layer head]
  let i : Instruction:=.base (.LHU .x15 .x15 0)
  let t:=(u.setReg .x15 (BitVec.ofNat 64 m)).setPC (u.pc+4)
  have f : fetch signImage u=some i := by rw [loadWord.fetch u pu];rfl
  have z : ordinaryStep u i=some t := by
    rw [classify_sound (i:=i) (m:=.load .hu .x15 .x15 0) rfl]
    change (if accessValid (u.getReg .x15+(0:Word)) 2 then some ((u.setReg .x15 ((u.getHalfword (u.getReg .x15+0)).zeroExtend 64)).setPC (u.pc+4)) else none) = some t
    rw [show u.getReg .x15+(0:Word)=u.getReg .x15 from BitVec.add_zero _,valid,read];rfl
  have b : Steps signImage u 1 1 t := Steps.step f z (.refl t)
  refine ⟨t,ha.trans b,?_,fun _=>rfl,?_,rfl,rfl⟩
  · change u.pc+4=_;rw [pu];rfl
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLayerMass
end
