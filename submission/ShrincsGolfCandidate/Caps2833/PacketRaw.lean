import ShrincsGolfCandidate.Caps2833.PacketSetupKeygenCode
import ShrincsGolfCandidate.Caps2833.PacketDisposition
import ShrincsGolfCandidate.Caps2833.KG.ShortPacketRound
import ShrincsGolfCandidate.Caps2833.PacketLowSeven
import ShrincsGolfCandidate.Caps2833.PacketArray
import ShrincsGolfCandidate.Caps2833.PacketZeroKeygen
import ShrincsGolfCandidate.Caps2833.PacketTrim

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.PacketRaw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketMemory PacketContract
set_option autoImplicit false
set_option maxHeartbeats 320000

theorem byte {s : MachineState} {p : Word} {g : Nat} {ans : Nat→BitVec 256} (rep : TapeAt s p g ans)
    (aligned : p.toNat%8=0) (room : p.toNat+32*physicalCount g≤MEMORY_BYTES)
    (i : Nat) (inside : i<physicalCount g) (b : Fin 32) :
    s.getByte (p+BitVec.ofNat 64 (32*i+b.val))=(ans i).extractLsb' (8*b.val) 8 :=by
  let k : Fin 4:=⟨b.val/8,by have:=b.isLt;omega⟩
  let l : Fin 8:=⟨b.val%8,Nat.mod_lt _ (by decide)⟩
  have limits:=b.isLt
  have sr : p.toNat+32*physicalCount g≤16777216:=room
  have pair : 8*(4*i+k.val)+l.val=32*i+b.val:=by dsimp only [k,l];omega
  have word : 8*(4*i+k.val)=32*i+8*k.val:=by omega
  have fromMem:=getByte_aligned_eq s p aligned (4*i+k.val) l.val l.isLt (by omega)
  rw [pair,BitVec.ofNat_add,BitVec.ofNat_toNat,word,rep i inside k] at fromMem
  have slice:=KG.TapeBytes.slice (ans i) k l
  unfold KG.PacketFrame.dataWord at slice
  rw [slice] at fromMem
  have high : 64*k.val+8*l.val=8*b.val:=by dsimp only [k,l];omega
  simpa only [high,BitVec.setWidth_eq] using fromMem

theorem low_byte {s : MachineState} {p : Word} {g : Nat} {ans : Nat→BitVec 256} (rep : TapeAt s p g ans)
    (aligned : p.toNat%8=0) (room : p.toNat+32*physicalCount g≤MEMORY_BYTES)
    (j : Nat) (hj : j<32*lowWords g) :
    (s.getByte (p+BitVec.ofNat 64 j)).toNat=plane ans 0 (lowWords g)/2^(8*j)%256 :=by
  let b : Fin 32:=⟨j%32,Nat.mod_lt _ (by decide)⟩
  have full : j/32<physicalCount g:=by unfold physicalCount;omega
  have eq:=byte rep aligned room (j/32) full b
  rw [show 32*(j/32)+b.val=j by dsimp only [b];omega] at eq
  rw [eq,PacketTape.byte ans 0 (lowWords g) j hj,Nat.zero_add,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]

theorem limb {s : MachineState} {p : Word} {g : Nat} {ans : Nat→BitVec 256} (rep : TapeAt s p g ans)
    (aligned : p.toNat%8=0) (room : p.toNat+32*physicalCount g≤MEMORY_BYTES)
    (i : Nat) (hi : i<8*highWords g) :
    (PacketHigh.bytes s (addr (p+BitVec.ofNat 64 (32*lowWords g)) i)).toNat=
        plane ans (lowWords g) (highWords g)/limbBase^i%limbBase :=by
  let high:=addr (p+BitVec.ofNat 64 (32*lowWords g)) i
  let start:=32*(i%8)
  let a:=ans (lowWords g+i/8)
  have read (k : Fin 4) : s.getByte (high+BitVec.ofNat 64 k.val)=a.extractLsb' (start+8*k.val) 8 :=by
    let pos : Fin 32:=⟨4*(i%8)+k.val,by have:=k.isLt;omega⟩
    have inRoom : lowWords g+i/8<physicalCount g:=by unfold physicalCount;omega
    have atByte:=byte rep aligned room (lowWords g+i/8) inRoom pos
    have ix : (32*(lowWords g+i/8)+pos.val)=32*lowWords g+4*i+k.val:=by dsimp only [pos];omega
    have whereAt : high+BitVec.ofNat 64 k.val=p+BitVec.ofNat 64 (32*lowWords g+4*i+k.val) :=by
      unfold high addr;rw [BitVec.add_assoc,←BitVec.ofNat_add,BitVec.add_assoc,←BitVec.ofNat_add,Nat.add_assoc]
    have offset : 8*pos.val=start+8*k.val:=by dsimp only [pos,start];omega
    rw [ix,offset] at atByte
    rw [whereAt];exact atByte
  have a3:=read 3;have a2:=read 2;have a1:=read 1;have a0:=read 0
  change s.getByte (high+3#64)=a.extractLsb' (start+24) 8 at a3
  change s.getByte (high+2#64)=a.extractLsb' (start+16) 8 at a2
  change s.getByte (high+1#64)=a.extractLsb' (start+8) 8 at a1
  change s.getByte (high+0#64)=a.extractLsb' (start+0) 8 at a0
  rw [BitVec.add_zero,Nat.add_zero] at a0
  change (PacketHigh.bytes s high).toNat=_
  rw [PacketHigh.bytes,a3,a2,a1,a0,KG.TapeBytes.join4,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  have base : limbBase^i=2^(32*i):=by change ((2:Nat)^32)^i=2^(32*i);exact (pow_mul 2 32 i).symm
  rw [base,show limbBase=2^32 from rfl,PacketTape.limb ans _ _ i hi]
#print axioms byte
#print axioms limb
end ShrincsGolfCandidate.Caps2833.PacketRaw
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketEntryMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract
set_option autoImplicit false
set_option maxHeartbeats 320000

theorem dataAddr (s : MachineState) (g : Nat) (input output frame table magicPtr : Word) (ans : Nat→BitVec 256)
    (arg : Arguments s g input output frame table magicPtr ans) (i : Nat) (hi : i<physicalCount g) (k : Fin 4) :
    (input+BitVec.ofNat 64 (32*i+8*k.val)).toNat<frame.toNat :=by
  have room : input.toNat+32*physicalCount g≤16777216:=arg.sourceArea.ok
  have bound:=arg.sourceBelowStack
  have four:=k.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem behind (s t : MachineState) (g : Nat) (input output frame table magicPtr : Word) (ans : Nat→BitVec 256)
    (arg : Arguments s g input output frame table magicPtr ans)
    (mem : ∀ a,a.toNat<frame.toNat→t.getMem a=s.getMem a) : TapeAt t input g ans :=by
  intro i hi k;rw [mem _ (dataAddr s _ _ _ _ _ _ _ arg i hi k),arg.tape i hi k]

theorem reference (s t : MachineState) (g : Nat) (input output frame table magicPtr : Word) (ans : Nat→BitVec 256)
    (arg : Arguments s g input output frame table magicPtr ans)
    (mem : ∀ a,frame.toNat+1120≤a.toNat→t.getMem a=s.getMem a) : ThresholdAt t table g :=by
  intro j hj
  have lim : table.toNat+4*PacketAlgorithm.boundWidth g≤16777216:=arg.tableArea.ok
  have pos : (table+BitVec.ofNat 64 (4*j)).toNat=table.toNat+4*j:=by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have arp:=alignToDword_add_byteOffset (table+BitVec.ofNat 64 (4*j))
  have modoff:=byteOffset_eq (table+BitVec.ofNat 64 (4*j))
  have fr:=arg.staticAboveStack.1
  have align:=arg.stackAlign
  have inArea : frame.toNat+1120≤(alignToDword (table+BitVec.ofNat 64 (4*j))).toNat:=by omega
  calc
    _=(s.getWord32 (table+BitVec.ofNat 64 (4*j))).toNat:=by unfold MachineState.getWord32;rw [mem _ inArea]
    _=_:=arg.tableData j hj

structure Geometry (g : Nat) (input frame : Word) : Prop where
  active : 8*highWords g≤256
  align : (frame+12#64).toNat%4=0
  limbArea : (frame+12#64).toNat+4+4*(8*highWords g)≤MEMORY_BYTES
  separation : (input+BitVec.ofNat 64 (32*lowWords g)).toNat+4*(8*highWords g)+8≤(frame+12#64).toNat+4
  dst : ((frame+12#64)+4#64).toNat=frame.toNat+16

theorem geometry (s : MachineState) (g : Nat) (input output frame table magicPtr : Word) (ans : Nat→BitVec 256)
    (arg : Arguments s g input output frame table magicPtr ans) : Geometry g input frame :=by
  have n : 8*highWords g≤256:=by rcases arg.supported with h|h|h <;> rw [h] <;> decide
  have ar:=arg.sourceBelowStack
  have fa:=arg.stackAlign
  have sr : input.toNat+32*(lowWords g+highWords g)≤16777216:=arg.sourceArea.ok
  have fr : frame.toNat+1120≤16777216:=arg.stackArea.ok
  have bp : (frame+12#64).toNat=frame.toNat+12:=PacketRanges.addr_nat frame arg.stackArea.ok 12 (by decide)
  have ip : (input+BitVec.ofNat 64 (32*lowWords g)).toNat=input.toNat+32*lowWords g:=by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have sp : ((frame+12#64)+4#64).toNat=frame.toNat+16:=by
    rw [BitVec.add_assoc];exact PacketRanges.addr_nat frame arg.stackArea.ok 16 (by decide)
  change input.toNat+32*(lowWords g+highWords g)+8≤frame.toNat at ar
  exact ⟨n,by omega,by change _≤16777216;omega,by omega,sp⟩

#print axioms geometry
#print axioms reference
end ShrincsGolfCandidate.Caps2833.PacketEntryMemory
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketGathers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract
set_option autoImplicit false
set_option maxHeartbeats 260000

abbrev ptr (p : Word) (j : Nat) :=p+BitVec.ofNat 64 j
theorem add (p : Word) (i j : Nat) : ptr (ptr p i) j=ptr p (i+j) :=by
  unfold ptr;rw [BitVec.add_assoc,BitVec.ofNat_add]

theorem acc (p : Word) (g i j : Nat) (room : p.toNat+32*physicalCount g≤MEMORY_BYTES)
    (bound : i+j<32*lowWords g) : accessValid (ptr (ptr p i) j) 1=true :=by
  have max : p.toNat+32*(lowWords g+highWords g)≤16777216:=room
  rw [add];apply accessValid_of_nat
  · change _≤16777216;simp only [ptr,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · omega

theorem read (s : MachineState) (p : Word) (g : Nat) (ans : Nat→BitVec 256) (rep : TapeAt s p g ans)
    (align : p.toNat%8=0) (room : p.toNat+32*physicalCount g≤MEMORY_BYTES) (i j : Nat) (bound : i+j<32*lowWords g) :
    (s.getByte (ptr (ptr p i) j)).toNat=PacketWindow.byte (plane ans 0 (lowWords g)) (i+j) :=by
  rw [add,PacketRaw.low_byte rep align room _ bound]
  unfold PacketWindow.byte
  rw [show (256:Nat)^(i+j)=2^(8*(i+j)) by change ((2:Nat)^8)^(i+j)=_;rw [←pow_mul]]

theorem eight (s : MachineState) (p : Word) (g : Nat) (ans : Nat→BitVec 256) (rep : TapeAt s p g ans)
    (align : p.toNat%8=0) (room : p.toNat+32*physicalCount g≤MEMORY_BYTES) (off : Nat) (bound : off+8≤32*lowWords g) :
    (PacketLowEight.packed (PacketGather.atByte s (ptr p off))).toNat=PacketWindow.gather
        (PacketWindow.byte (plane ans 0 (lowWords g))) off 8 :=by
  let bs:=fun j=>s.getByte (ptr (ptr p off) j)
  exact (PacketLowWords.packedEight bs).trans
    (PacketLowWords.byte_window _ off 8 bs (fun j hj=>read s p g ans rep align room off j (by omega)))

theorem seven (s : MachineState) (p : Word) (g : Nat) (ans : Nat→BitVec 256) (rep : TapeAt s p g ans)
    (align : p.toNat%8=0) (room : p.toNat+32*physicalCount g≤MEMORY_BYTES) (off : Nat) (bound : off+7≤32*lowWords g) :
    (PacketLowSeven.packed (PacketGather.atByte s (ptr p off))).toNat=PacketWindow.gather
        (PacketWindow.byte (plane ans 0 (lowWords g))) off 7 :=by
  let bs:=fun j=>s.getByte (ptr (ptr p off) j)
  exact (PacketLowWords.packedSeven bs).trans
    (PacketLowWords.byte_window _ off 7 bs (fun j hj=>read s p g ans rep align room off j (by omega)))

#print axioms eight
#print axioms seven
end ShrincsGolfCandidate.Caps2833.PacketGathers
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketInitialKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract PacketLoop
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

private theorem dispatch (g : Nat) (ok : g=512 ∨ g=44 ∨ g=296) :
    PacketDispatch.result g keygenImage 0x1990#64 (keygenTables g) 0x19f8#64 :=by
  rcases ok with rfl|rfl|rfl
  · exact PacketDispatch.Keygen.dispatch512
  · exact PacketDispatch.Keygen.dispatch44
  · exact PacketDispatch.Keygen.dispatch296

def config (g : Nat) (ans : Nat→BitVec 256) (input output frame : Word) : PacketLoop.Config :=
  ⟨g,ans,input,output,frame,keygenTables g,0x1b28#64,0x1c2c#64⟩
abbrev used : List Reg := [.x2,.x5,.x6,.x7,.x8,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]

/-- From the actual public expander entry to the first label, for an arbitrary
    aligned answer tape. Saved words and all static lookup bytes stay available. -/
theorem enter (s : MachineState) (g : Nat) (input output frame : Word) (ans : Nat→BitVec 256)
    (pc : s.pc=0x1990#64) (arg : Arguments s g input output frame (keygenTables g) 0xffff60#64 ans) :
    ∃ k t d,Steps keygenImage s k k t ∧ k≤3627 ∧ Invariant (config g ans input output frame) 0 t ∧
       RegsPreserved used s t ∧ RegsPreserved [.x13,.x14,.x15,.x16] s d ∧ (∀ x,d.getMem x=s.getMem x) ∧
       ∀ x,away x (frame.toNat+16) 1024→t.getMem x=(PacketStack.saved d frame).getMem x :=by
  obtain ⟨k,d,enter,dk,args⟩:=dispatch g arg.supported s pc arg.group
  obtain ⟨a,push,pcA,spA,regsA,memA⟩:=PacketStack.push PacketStack.keygen_save d frame args.pc
      ((args.frame .x2 (by decide)).trans arg.stack) ⟨arg.stackAlign,arg.stackArea.ok⟩
  let b:=PacketSetupKeygen.b1a24 a
  obtain ⟨setup,pcB,bRaw,bOut,bEnd,regsB,memB⟩:=PacketSetupKeygen.high_setup a g input frame arg.supported pcA spA
    ((regsA .x10 (by decide)).trans ((args.frame .x10 (by decide)).trans arg.raw))
    ((regsA .x16 (by decide)).trans args.bytes) ((regsA .x15 (by decide)).trans args.highCount)
  have before (x : Word) (lo : x.toNat<frame.toNat) : b.getMem x=s.getMem x:=
    (memB x).trans ((memA x).trans ((PacketRanges.save_away _ _ _ arg.stackArea.ok (Or.inl (by omega))).trans (args.mem x)))
  have tape:=PacketEntryMemory.behind _ b _ _ _ _ _ _ _ arg before
  have geo:=PacketEntryMemory.geometry _ _ _ _ _ _ _ _ arg
  let p:=input+BitVec.ofNat 64 (32*lowWords g)
  let base:=frame+12#64
  obtain ⟨u,copy,pcU,regsU,initial,memU⟩:=PacketHigh.plane_run PacketHigh.kg b p base g ans arg.supported pcB bRaw bOut bEnd
    geo.align geo.limbArea geo.separation (PacketRaw.limb tape arg.sourceAlign arg.sourceArea.ok)
  have keep (x : Word) (external : away x (frame.toNat+16) 1024) : u.getMem x=(PacketStack.saved d frame).getMem x:=by
    have e:=geo.dst
    apply (memU x).trans
    apply (PacketRanges.fill_away b frame p (base+4#64) x (8*highWords g) arg.stackAlign arg.stackArea.ok (by dsimp only [base];omega)
       (by dsimp only [base];have n:=geo.active;omega) external).trans
    exact (memB x).trans (memA x)
  have above (x : Word) (high : frame.toNat+1120≤x.toNat) : u.getMem x=s.getMem x :=
    (keep x (Or.inr (by omega))).trans ((PacketRanges.save_away _ _ _ arg.stackArea.ok (Or.inr (by omega))).trans (args.mem x))
  have before' (x : Word) (lo : x.toNat<frame.toNat) : u.getMem x=s.getMem x :=
    (keep x (Or.inl (by omega))).trans ((PacketRanges.save_away _ _ _ arg.stackArea.ok (Or.inl (by omega))).trans (args.mem x))
  have gr : u.getReg .x11=BitVec.ofNat 64 g :=
    (regsU .x11 (by decide)).trans ((regsB .x11 (by decide)).trans ((regsA .x11 (by decide)).trans ((args.frame .x11 (by decide)).trans arg.group)))
  have ip : u.getReg .x10=input :=
    (regsU .x10 (by decide)).trans ((regsB .x10 (by decide)).trans ((regsA .x10 (by decide)).trans ((args.frame .x10 (by decide)).trans arg.raw)))
  have sp : u.getReg .x2=frame :=(regsU .x2 (by decide)).trans ((regsB .x2 (by decide)).trans spA)
  let t:=PacketSetupKeygen.b1a74 (PacketSetupKeygen.b1a70 u)
  obtain ⟨set,loop,idx,ptr,tag,stop,bp,bits,test,magicReg,stride,neg,last,mem⟩:=PacketSetupKeygen.constants u g input frame arg.supported pcU sp ip gr
    ((above _ arg.staticAboveStack.2).trans arg.magicData)
  have pos : 0<g:=by rcases arg.supported with h|h|h <;> omega
  have len : (PacketAlgorithm.input ans g).length=8*highWords g:=PacketPlane.digits_length _ _
  have tight:=geo.active
  refine ⟨_,t,d,(((enter.trans push).trans setup).trans copy).trans set,by omega,?_,?_,args.frame,args.mem,fun x h=>(mem x).trans (keep x h)⟩
  · have active0 : active (config g ans input output frame) 0=PacketAlgorithm.input ans g:=rfl
    refine ⟨⟨by change t.pc=(if 0=g then _ else _);rw [if_neg (by omega : ¬0=g)];exact loop,idx,?_,?_,bp,
        (last .x10 (by decide)).trans ip,(last .x11 (by decide)).trans gr,?_,?_,?_,stop,tag,ptr,
        (last .x2 (by decide)).trans sp,magicReg,neg,bits,test,stride⟩,?_,?_,?_⟩
    · rw [active0,len];exact (last .x15 (by decide)).trans ((regsU .x15 (by decide)).trans ((regsB .x15 (by decide)).trans ((regsA .x15 (by decide)).trans args.highCount)))
    · rw [active0,len];exact (reads_congr u t base _ mem).trans initial
    · exact (last .x12 (by decide)).trans ((regsU .x12 (by decide)).trans ((regsB .x12 (by decide)).trans ((regsA .x12 (by decide)).trans ((args.frame .x12 (by decide)).trans arg.out))))
    · exact (last .x13 (by decide)).trans ((regsU .x13 (by decide)).trans ((regsB .x13 (by decide)).trans ((regsA .x13 (by decide)).trans args.table)))
    · exact (last .x14 (by decide)).trans ((regsU .x14 (by decide)).trans ((regsB .x14 (by decide)).trans ((regsA .x14 (by decide)).trans args.refCount)))
    · intro j h;omega
    · exact PacketEntryMemory.behind _ t _ _ _ _ _ _ _ arg (fun x h=>(mem x).trans (before' x h))
    · exact PacketEntryMemory.reference _ t _ _ _ _ _ _ _ arg (fun x h=>(mem x).trans (above x h))
  · intro j h
    have j0 : j∉[Reg.x13,.x14,.x15,.x16] ∧ j∉[Reg.x2] ∧ j∉[Reg.x5,.x16,.x17] ∧ j∉PacketHigh.regs ∧ j∉[Reg.x17,.x5,.x16,.x6,.x7,.x28,.x29,.x30,.x31,.x8] :=by
      cases j <;> first | exact False.elim (h (by decide)) | decide
    exact (last j j0.2.2.2.2).trans ((regsU j j0.2.2.2.1).trans ((regsB j j0.2.2.1).trans ((regsA j j0.2.1).trans (args.frame j j0.1))))
#print axioms enter
end ShrincsGolfCandidate.Caps2833.PacketInitialKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketInitialSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract PacketLoop
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

private theorem dispatch (g : Nat) (ok : g=512 ∨ g=44 ∨ g=296) :
    PacketDispatch.result g signImage 0x3d50#64 (signTables g) 0x3db8#64 :=by
  rcases ok with rfl|rfl|rfl
  · exact PacketDispatch.Sign.dispatch512
  · exact PacketDispatch.Sign.dispatch44
  · exact PacketDispatch.Sign.dispatch296

def config (g : Nat) (ans : Nat→BitVec 256) (input output frame : Word) : PacketLoop.Config :=
  ⟨g,ans,input,output,frame,signTables g,0x3ee8#64,0x3fec#64⟩
abbrev used : List Reg := [.x2,.x5,.x6,.x7,.x8,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]

/-- From the actual public expander entry to the first label, for an arbitrary
    aligned answer tape. Saved words and all static lookup bytes stay available. -/
theorem enter (s : MachineState) (g : Nat) (input output frame : Word) (ans : Nat→BitVec 256)
    (pc : s.pc=0x3d50#64) (arg : Arguments s g input output frame (signTables g) 0xffc668#64 ans) :
    ∃ k t d,Steps signImage s k k t ∧ k≤3627 ∧ Invariant (config g ans input output frame) 0 t ∧
       RegsPreserved used s t ∧ RegsPreserved [.x13,.x14,.x15,.x16] s d ∧ (∀ x,d.getMem x=s.getMem x) ∧
       ∀ x,away x (frame.toNat+16) 1024→t.getMem x=(PacketStack.saved d frame).getMem x :=by
  obtain ⟨k,d,enter,dk,args⟩:=dispatch g arg.supported s pc arg.group
  obtain ⟨a,push,pcA,spA,regsA,memA⟩:=PacketStack.push PacketStack.sign_save d frame args.pc
      ((args.frame .x2 (by decide)).trans arg.stack) ⟨arg.stackAlign,arg.stackArea.ok⟩
  let b:=PacketSetupSign.b1a24 a
  obtain ⟨setup,pcB,bRaw,bOut,bEnd,regsB,memB⟩:=PacketSetupSign.high_setup a g input frame arg.supported pcA spA
    ((regsA .x10 (by decide)).trans ((args.frame .x10 (by decide)).trans arg.raw))
    ((regsA .x16 (by decide)).trans args.bytes) ((regsA .x15 (by decide)).trans args.highCount)
  have before (x : Word) (lo : x.toNat<frame.toNat) : b.getMem x=s.getMem x:=
    (memB x).trans ((memA x).trans ((PacketRanges.save_away _ _ _ arg.stackArea.ok (Or.inl (by omega))).trans (args.mem x)))
  have tape:=PacketEntryMemory.behind _ b _ _ _ _ _ _ _ arg before
  have geo:=PacketEntryMemory.geometry _ _ _ _ _ _ _ _ arg
  let p:=input+BitVec.ofNat 64 (32*lowWords g)
  let base:=frame+12#64
  obtain ⟨u,copy,pcU,regsU,initial,memU⟩:=PacketHigh.plane_run PacketHigh.sg b p base g ans arg.supported pcB bRaw bOut bEnd
    geo.align geo.limbArea geo.separation (PacketRaw.limb tape arg.sourceAlign arg.sourceArea.ok)
  have keep (x : Word) (external : away x (frame.toNat+16) 1024) : u.getMem x=(PacketStack.saved d frame).getMem x:=by
    have e:=geo.dst
    apply (memU x).trans
    apply (PacketRanges.fill_away b frame p (base+4#64) x (8*highWords g) arg.stackAlign arg.stackArea.ok (by dsimp only [base];omega)
       (by dsimp only [base];have n:=geo.active;omega) external).trans
    exact (memB x).trans (memA x)
  have above (x : Word) (high : frame.toNat+1120≤x.toNat) : u.getMem x=s.getMem x :=
    (keep x (Or.inr (by omega))).trans ((PacketRanges.save_away _ _ _ arg.stackArea.ok (Or.inr (by omega))).trans (args.mem x))
  have before' (x : Word) (lo : x.toNat<frame.toNat) : u.getMem x=s.getMem x :=
    (keep x (Or.inl (by omega))).trans ((PacketRanges.save_away _ _ _ arg.stackArea.ok (Or.inl (by omega))).trans (args.mem x))
  have gr : u.getReg .x11=BitVec.ofNat 64 g :=
    (regsU .x11 (by decide)).trans ((regsB .x11 (by decide)).trans ((regsA .x11 (by decide)).trans ((args.frame .x11 (by decide)).trans arg.group)))
  have ip : u.getReg .x10=input :=
    (regsU .x10 (by decide)).trans ((regsB .x10 (by decide)).trans ((regsA .x10 (by decide)).trans ((args.frame .x10 (by decide)).trans arg.raw)))
  have sp : u.getReg .x2=frame :=(regsU .x2 (by decide)).trans ((regsB .x2 (by decide)).trans spA)
  let t:=PacketSetupSign.b1a74 (PacketSetupSign.b1a70 u)
  obtain ⟨set,loop,idx,ptr,tag,stop,bp,bits,test,magicReg,stride,neg,last,mem⟩:=PacketSetupSign.constants u g input frame arg.supported pcU sp ip gr
    ((above _ arg.staticAboveStack.2).trans arg.magicData)
  have pos : 0<g:=by rcases arg.supported with h|h|h <;> omega
  have len : (PacketAlgorithm.input ans g).length=8*highWords g:=PacketPlane.digits_length _ _
  have tight:=geo.active
  refine ⟨_,t,d,(((enter.trans push).trans setup).trans copy).trans set,by omega,?_,?_,args.frame,args.mem,fun x h=>(mem x).trans (keep x h)⟩
  · have active0 : active (config g ans input output frame) 0=PacketAlgorithm.input ans g:=rfl
    refine ⟨⟨by change t.pc=(if 0=g then _ else _);rw [if_neg (by omega : ¬0=g)];exact loop,idx,?_,?_,bp,
        (last .x10 (by decide)).trans ip,(last .x11 (by decide)).trans gr,?_,?_,?_,stop,tag,ptr,
        (last .x2 (by decide)).trans sp,magicReg,neg,bits,test,stride⟩,?_,?_,?_⟩
    · rw [active0,len];exact (last .x15 (by decide)).trans ((regsU .x15 (by decide)).trans ((regsB .x15 (by decide)).trans ((regsA .x15 (by decide)).trans args.highCount)))
    · rw [active0,len];exact (reads_congr u t base _ mem).trans initial
    · exact (last .x12 (by decide)).trans ((regsU .x12 (by decide)).trans ((regsB .x12 (by decide)).trans ((regsA .x12 (by decide)).trans ((args.frame .x12 (by decide)).trans arg.out))))
    · exact (last .x13 (by decide)).trans ((regsU .x13 (by decide)).trans ((regsB .x13 (by decide)).trans ((regsA .x13 (by decide)).trans args.table)))
    · exact (last .x14 (by decide)).trans ((regsU .x14 (by decide)).trans ((regsB .x14 (by decide)).trans ((regsA .x14 (by decide)).trans args.refCount)))
    · intro j h;omega
    · exact PacketEntryMemory.behind _ t _ _ _ _ _ _ _ arg (fun x h=>(mem x).trans (before' x h))
    · exact PacketEntryMemory.reference _ t _ _ _ _ _ _ _ arg (fun x h=>(mem x).trans (above x h))
  · intro j h
    have j0 : j∉[Reg.x13,.x14,.x15,.x16] ∧ j∉[Reg.x2] ∧ j∉[Reg.x5,.x16,.x17] ∧ j∉PacketHigh.regs ∧ j∉[Reg.x17,.x5,.x16,.x6,.x7,.x28,.x29,.x30,.x31,.x8] :=by
      cases j <;> first | exact False.elim (h (by decide)) | decide
    exact (last j j0.2.2.2.2).trans ((regsU j j0.2.2.2.1).trans ((regsB j j0.2.2.1).trans ((regsA j j0.2.1).trans (args.frame j j0.1))))
#print axioms enter
end ShrincsGolfCandidate.Caps2833.PacketInitialSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketReadKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketMemory PacketContract PacketGather
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
abbrev regs : List Reg := [.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25]
private theorem shiftBits : ∀j:Fin 512,BitVec.ofNat 64 (113*j.val) &&& 7#64=BitVec.ofNat 64 (113*j.val%8) :=by decide +kernel

theorem low (s : MachineState) (g j : Nat) (input : Word) (ans : Nat→BitVec 256)
    (room : j<g) (ok : g=512 ∨ g=44 ∨ g=296) (pc : s.pc=0x1b9c#64)
    (index : s.getReg .x17=BitVec.ofNat 64 j) (width : s.getReg .x28=113#64)
    (raw : s.getReg .x10=input) (r8 : s.getReg .x5=input+8#64) (test : s.getReg .x29=72#64)
    (tape : TapeAt s input g ans) (aligned : input.toNat%8=0) (area : input.toNat+32*physicalCount g≤MEMORY_BYTES) :
    ∃ k cy t,Steps keygenImage s k cy t ∧ k≤36 ∧ cy≤39 ∧ t.pc=0x1aa8#64 ∧
       t.getReg .x19=BitVec.ofNat 64 (113*j) ∧ t.getReg .x18=BitVec.ofNat 64 (113*j%8) ∧
       t.getReg .x21=BitVec.ofNat 64 (plane ans 0 (lowWords g)/2^(113*j)%2^64) ∧
       RegsPreserved regs s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let ix : Fin 512:=⟨j,by rcases ok with rfl|rfl|rfl <;> omega⟩
  let start:=113*j/8
  let shift : Fin 8:=⟨113*j%8,Nat.mod_lt _ (by decide)⟩
  let p:=PacketGathers.ptr input start
  let extra:=p+8#64
  let rawPlane:=plane ans 0 (lowWords g)
  have ranges:=PacketWindow.ranges g j ok room
  let a:=PacketCellKeygen.b1b9c s
  obtain ⟨begin,ipA,bitA,offA,rawA,frA,memA⟩:=PacketCellKeygen.start s ix input pc index width raw
  have within : ∀ b : Fin 8, accessValid (p+BitVec.ofNat 64 b.val) 1=true :=fun b=>
    PacketGathers.acc input g start b.val area (by have:=b.isLt;dsimp only [start];omega)
  obtain ⟨b,collect,ipB,bytesB,shB,frB,memB⟩:=PacketLowEight.run PacketLowEight.keygen_at a p ipA rawA within
  have mask : b.getReg .x18=BitVec.ofNat 64 shift.val:=shB.trans (by rw [bitA];exact shiftBits ix)
  have pointer : b.getReg .x5+b.getReg .x20=extra :=by
    rw [frB .x5 (by decide),frA .x5 (by decide),r8,frB .x20 (by decide),offA]
    exact add_right_comm input 8#64 (BitVec.ofNat 64 start)
  obtain ⟨t,read,done,lowT,frT,memT⟩:=PacketNineKeygen.run b ipB shift mask
    ((frB .x29 (by decide)).trans ((frA .x29 (by decide)).trans test)) extra pointer
    (PacketGathers.acc input g start 8 area (by dsimp only [start];omega))
  have before : TapeAt a input g ans:=fun i h k=>(memA _).trans (tape i h k)
  have bytes : (b.getReg .x21).toNat=PacketWindow.gather (PacketWindow.byte rawPlane) start 8 :=by
    rw [bytesB];exact PacketGathers.eight _ _ _ _ before aligned area _ (by dsimp only [start];omega)
  have later : (b.getByte extra).toNat=PacketWindow.byte rawPlane (start+8) :=by
    have mem : b.getByte extra=s.getByte extra :=by
      unfold MachineState.getByte; rw [memB]; exact congrArg (fun w=>extractByte w (byteOffset extra)) (memA _)
    rw [mem];exact PacketGathers.read s input g ans tape aligned area start 8 (by dsimp only [start];omega)
  have lowN:=PacketSplice.word rawPlane start shift (b.getReg .x21) (b.getByte extra) bytes later
  have count : (if shift.val=0 then 4 else 10)≤10:=by split <;> decide
  refine ⟨_,_,t,(begin.trans collect).trans read,by omega,by omega,done,?_,?_,?_,?_,fun x=>(memT x).trans ((memB x).trans (memA x))⟩
  · exact (frT .x19 (by decide)).trans ((frB .x19 (by decide)).trans bitA)
  · exact (frT .x18 (by decide)).trans mask
  · apply BitVec.eq_of_toNat_eq;rw [lowT,lowN,ranges.2.2,BitVec.toNat_ofNat,Nat.mod_mod]
  · intro r h
    have c0 : r∉[Reg.x19,.x20,.x21] ∧ r∉[Reg.x18,.x21,.x22,.x23,.x24,.x25] ∧ r∉PacketNineKeygen.regs :=by
      cases r <;> first | exact False.elim (h (by decide)) | decide
    exact (frT r c0.2.2).trans ((frB r c0.2.1).trans (frA r c0.1))
#print axioms low
end ShrincsGolfCandidate.Caps2833.PacketReadKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketReadSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketMemory PacketContract PacketGather
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
abbrev regs : List Reg := [.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25]
private theorem shiftBits : ∀j:Fin 512,BitVec.ofNat 64 (113*j.val) &&& 7#64=BitVec.ofNat 64 (113*j.val%8) :=by decide +kernel

theorem low (s : MachineState) (g j : Nat) (input : Word) (ans : Nat→BitVec 256)
    (room : j<g) (ok : g=512 ∨ g=44 ∨ g=296) (pc : s.pc=0x3f5c#64)
    (index : s.getReg .x17=BitVec.ofNat 64 j) (width : s.getReg .x28=113#64)
    (raw : s.getReg .x10=input) (r8 : s.getReg .x5=input+8#64) (test : s.getReg .x29=72#64)
    (tape : TapeAt s input g ans) (aligned : input.toNat%8=0) (area : input.toNat+32*physicalCount g≤MEMORY_BYTES) :
    ∃ k cy t,Steps signImage s k cy t ∧ k≤36 ∧ cy≤39 ∧ t.pc=0x3e68#64 ∧
       t.getReg .x19=BitVec.ofNat 64 (113*j) ∧ t.getReg .x18=BitVec.ofNat 64 (113*j%8) ∧
       t.getReg .x21=BitVec.ofNat 64 (plane ans 0 (lowWords g)/2^(113*j)%2^64) ∧
       RegsPreserved regs s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let ix : Fin 512:=⟨j,by rcases ok with rfl|rfl|rfl <;> omega⟩
  let start:=113*j/8
  let shift : Fin 8:=⟨113*j%8,Nat.mod_lt _ (by decide)⟩
  let p:=PacketGathers.ptr input start
  let extra:=p+8#64
  let rawPlane:=plane ans 0 (lowWords g)
  have ranges:=PacketWindow.ranges g j ok room
  let a:=PacketCellSign.b1b9c s
  obtain ⟨begin,ipA,bitA,offA,rawA,frA,memA⟩:=PacketCellSign.start s ix input pc index width raw
  have within : ∀ b : Fin 8, accessValid (p+BitVec.ofNat 64 b.val) 1=true :=fun b=>
    PacketGathers.acc input g start b.val area (by have:=b.isLt;dsimp only [start];omega)
  obtain ⟨b,collect,ipB,bytesB,shB,frB,memB⟩:=PacketLowEight.run PacketLowEight.sign_at a p ipA rawA within
  have mask : b.getReg .x18=BitVec.ofNat 64 shift.val:=shB.trans (by rw [bitA];exact shiftBits ix)
  have pointer : b.getReg .x5+b.getReg .x20=extra :=by
    rw [frB .x5 (by decide),frA .x5 (by decide),r8,frB .x20 (by decide),offA]
    exact add_right_comm input 8#64 (BitVec.ofNat 64 start)
  obtain ⟨t,read,done,lowT,frT,memT⟩:=PacketNineSign.run b ipB shift mask
    ((frB .x29 (by decide)).trans ((frA .x29 (by decide)).trans test)) extra pointer
    (PacketGathers.acc input g start 8 area (by dsimp only [start];omega))
  have before : TapeAt a input g ans:=fun i h k=>(memA _).trans (tape i h k)
  have bytes : (b.getReg .x21).toNat=PacketWindow.gather (PacketWindow.byte rawPlane) start 8 :=by
    rw [bytesB];exact PacketGathers.eight _ _ _ _ before aligned area _ (by dsimp only [start];omega)
  have later : (b.getByte extra).toNat=PacketWindow.byte rawPlane (start+8) :=by
    have mem : b.getByte extra=s.getByte extra :=by
      unfold MachineState.getByte; rw [memB]; exact congrArg (fun w=>extractByte w (byteOffset extra)) (memA _)
    rw [mem];exact PacketGathers.read s input g ans tape aligned area start 8 (by dsimp only [start];omega)
  have lowN:=PacketSplice.word rawPlane start shift (b.getReg .x21) (b.getByte extra) bytes later
  have count : (if shift.val=0 then 4 else 10)≤10:=by split <;> decide
  refine ⟨_,_,t,(begin.trans collect).trans read,by omega,by omega,done,?_,?_,?_,?_,fun x=>(memT x).trans ((memB x).trans (memA x))⟩
  · exact (frT .x19 (by decide)).trans ((frB .x19 (by decide)).trans bitA)
  · exact (frT .x18 (by decide)).trans mask
  · apply BitVec.eq_of_toNat_eq;rw [lowT,lowN,ranges.2.2,BitVec.toNat_ofNat,Nat.mod_mod]
  · intro r h
    have c0 : r∉[Reg.x19,.x20,.x21] ∧ r∉[Reg.x18,.x21,.x22,.x23,.x24,.x25] ∧ r∉PacketNineSign.regs :=by
      cases r <;> first | exact False.elim (h (by decide)) | decide
    exact (frT r c0.2.2).trans ((frB r c0.2.1).trans (frA r c0.1))
#print axioms low
end ShrincsGolfCandidate.Caps2833.PacketReadSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract
set_option autoImplicit false
set_option maxHeartbeats 260000

def triple (s : MachineState) (p : Word) (lo hi rem : Word) :=
 ((s.setMem p lo).setMem (p+8#64) hi).setMem (p+16#64) rem

theorem field (p : Word) (j : Nat) (k : Fin 3) :
   (p+BitVec.ofNat 64 (24*j))+BitVec.ofNat 64 (8*k.val)=slot p j k.val :=by
  rw [BitVec.add_assoc,←BitVec.ofNat_add];rfl

theorem natural (p : Word) (j g : Nat) (h : j<g)
    (room : p.toNat+24*g≤MEMORY_BYTES) (k : Fin 3) :
    (slot p j k.val).toNat=p.toNat+24*j+8*k.val :=by
  have:=k.isLt;change _≤16777216 at room
  simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem valid (p : Word) (j g : Nat) (h : j<g) (aligned : p.toNat%8=0)
    (room : p.toNat+24*g≤MEMORY_BYTES) (k : Fin 3) :
    accessValid (slot p j k.val) 8=true :=by
  have hk:=k.isLt;have atSlot:=natural p j g h room k;change _≤16777216 at room
  exact accessValid_of_nat _ _ (by change _≤16777216;omega) (by omega)

theorem noalias (p : Word) (g i j : Nat) (first : i<g) (next : j<g) (different : i≠j)
    (room : p.toNat+24*g≤MEMORY_BYTES) (k m : Fin 3) : slot p i k.val≠slot p j m.val :=by
  intro eq;have get:=congrArg BitVec.toNat eq
  rw [natural p i g first room k,natural p j g next room m] at get
  have:=k.isLt;have:=m.isLt;omega

theorem other (s : MachineState) (p : Word) (j : Nat) (lo hi rem x : Word)
    (out : ∀ i:Fin 3,x≠slot p j i.val) :
  (triple s (p+BitVec.ofNat 64 (24*j)) lo hi rem).getMem x=s.getMem x :=by
  let d:=p+BitVec.ofNat 64 (24*j)
  have no0 : x≠d :=by simpa only [slot,Nat.mul_zero,Nat.add_zero,Fin.val_zero] using out 0
  have no1 : x≠d+8#64:=by rw [show d+8#64=slot p j (1:Fin 3).val from field p j 1];exact out 1
  have no2 : x≠d+16#64:=by rw [show d+16#64=slot p j (2:Fin 3).val from field p j 2];exact out 2
  exact ((MachineState.getMem_setMem_ne no2).trans (MachineState.getMem_setMem_ne no1)).trans
    (MachineState.getMem_setMem_ne no0)

theorem get (s : MachineState) (p : Word) (j : Nat) (lo hi rem : Word) (k : Fin 3) :
 (triple s (p+BitVec.ofNat 64 (24*j)) lo hi rem).getMem (slot p j k.val)=if k.val=0 then lo else if k.val=1 then hi else rem :=by
  rw [←field]
  fin_cases k <;> simp [triple] <;> first | rfl | bv_omega

theorem before (s : MachineState) (p input : Word) (g j : Nat) (ans : Nat→BitVec 256)
    (lo hi rem : Word) (bound : j<g) (tape : TapeAt s input g ans)
    (area : p.toNat+24*g≤MEMORY_BYTES) (readArea : input.toNat+32*physicalCount g≤MEMORY_BYTES)
    (apart : input.toNat+32*physicalCount g+8≤p.toNat) :
  TapeAt (triple s (p+BitVec.ofNat 64 (24*j)) lo hi rem) input g ans :=by
  intro i hi' k
  rw [other _ _ _ _ _ _ _ (fun m eq=>by
    have d:=congrArg BitVec.toNat eq
    rw [natural _ j g bound area m] at d
    have hk:=k.isLt
    change _≤16777216 at readArea
    have low:32*i+8*k.val<2^64:=by omega
    have upper:input.toNat+(32*i+8*k.val)<2^64:=by omega
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt upper] at d
    omega),tape i hi' k]

#print axioms get
#print axioms before
end ShrincsGolfCandidate.Caps2833.PacketStore
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketEffects
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract
set_option autoImplicit false
set_option maxHeartbeats 260000

theorem store_congr (s t : MachineState) (p w : Word) (mem : ∀ a,t.getMem a=s.getMem a) :
  ∀ a,(t.setMem p w).getMem a=(s.setMem p w).getMem a :=by
  intro a;by_cases eq:a=p
  · subst a;simp
  · exact ((MachineState.getMem_setMem_ne eq).trans (mem a)).trans (MachineState.getMem_setMem_ne eq).symm

theorem one_below (s : MachineState) (p addr v : Word) (g : Nat) (ans : Nat→BitVec 256)
    (tape : TapeAt s p g ans) (room : p.toNat+32*physicalCount g≤MEMORY_BYTES)
    (above : p.toNat+32*physicalCount g≤addr.toNat) :
    TapeAt (s.setMem addr v) p g ans :=by
  intro i hi k
  have ra : p.toNat+32*physicalCount g≤16777216:=room
  have small : (p+BitVec.ofNat 64 (32*i+8*k.val)).toNat<addr.toNat:=by
    have := k.isLt;simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  rw [MachineState.getMem_setMem_ne (fun eq=>by rw [eq] at small;omega),tape i hi k]

theorem tape_congr (s t : MachineState) (p : Word) (g : Nat) (ans : Nat→BitVec 256)
    (rep : TapeAt s p g ans) (mem : ∀ a,t.getMem a=s.getMem a) :
    TapeAt t p g ans :=fun i hi k=>(mem _).trans (rep i hi k)
#print axioms one_below
end ShrincsGolfCandidate.Caps2833.PacketEffects
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketIterationMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract PacketLoop
set_option autoImplicit false
set_option maxHeartbeats 320000

/-- The arithmetic scratch and root table are physically above the output pool. -/
theorem table_congr (s t : MachineState) (p frame : Word) (g : Nat)
    (loaded : ThresholdAt s p g) (room : p.toNat+4*PacketAlgorithm.boundWidth g≤MEMORY_BYTES)
    (high : frame.toNat+1120≤p.toNat) (aligned : frame.toNat%8=0)
    (mem : ∀ a,frame.toNat+1120≤a.toNat→t.getMem a=s.getMem a) : ThresholdAt t p g :=by
  intro j hj
  have ar:p.toNat+4*PacketAlgorithm.boundWidth g≤16777216:=room
  have ip:(p+BitVec.ofNat 64 (4*j)).toNat=p.toNat+4*j:=by simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have ab:=alignToDword_add_byteOffset (p+BitVec.ofNat 64 (4*j))
  have off:=byteOffset_eq (p+BitVec.ofNat 64 (4*j))
  have keep : frame.toNat+1120≤(alignToDword (p+BitVec.ofNat 64 (4*j))).toNat:=by omega
  calc
    _=(s.getWord32 (p+BitVec.ofNat 64 (4*j))).toNat:=by unfold MachineState.getWord32;rw [mem _ keep]
    _=_:=loaded j hj

theorem raw_congr (s t : MachineState) (g : Nat) (input frame : Word) (ans : Nat→BitVec 256)
    (tape : TapeAt s input g ans) (room : input.toNat+32*physicalCount g≤MEMORY_BYTES)
    (low : input.toNat+32*physicalCount g+8≤frame.toNat)
    (mem : ∀ a,a.toNat<frame.toNat→t.getMem a=s.getMem a) : TapeAt t input g ans :=by
  intro j hj k
  have ar:input.toNat+32*physicalCount g≤16777216:=room
  have hk:=k.isLt
  have pos:(input+BitVec.ofNat 64 (32*j+8*k.val)).toNat<frame.toNat:=by simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  exact (mem _ pos).trans (tape j hj k)

theorem outside_slot (p x : Word) (j g : Nat) (inGroup : j<g)
    (room : p.toNat+24*g≤MEMORY_BYTES) (ext : away x p.toNat (24*g)) : ∀ k:Fin 3,x≠slot p j k.val :=by
  intro k eq
  have pos:=(congrArg BitVec.toNat eq).trans (PacketStore.natural _ j g inGroup room k)
  have hk:=k.isLt
  rcases ext with h|h <;> omega

theorem reads_congr_above (s t : MachineState) (frame : Word) (n : Nat) (bound : n≤256)
    (room : frame.toNat+1120≤MEMORY_BYTES) (aligned : frame.toNat%8=0)
    (mem : ∀ x,frame.toNat≤x.toNat→t.getMem x=s.getMem x) :
  reads t (frame+12#64) n=reads s (frame+12#64) n :=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [reads,reads,ih (by omega)]
    have base := PacketRanges.addr_nat frame room 12 (by decide)
    have ar : frame.toNat+1120≤16777216:=room
    have pos:=PacketMemory.addr_nat (frame+12#64) (n+1) (by change (frame+12#64).toNat=frame.toNat+12 at base;omega)
    change (frame+12#64).toNat=frame.toNat+12 at base
    have ab:=alignToDword_add_byteOffset (addr (frame+12#64) (n+1))
    have off:=byteOffset_eq (addr (frame+12#64) (n+1))
    have keep : frame.toNat≤(alignToDword (addr (frame+12#64) (n+1))).toNat:=by omega
    unfold MachineState.getWord32;rw [mem _ keep]

theorem old_slot (p frame : Word) (g j : Nat) (inGroup : j<g) (room : p.toNat+24*g≤MEMORY_BYTES)
    (below : p.toNat+24*g+8≤frame.toNat) (k : Fin 3) : (slot p j k.val).toNat<frame.toNat :=by
  rw [PacketStore.natural p j g inGroup room k];have := k.isLt;omega

#print axioms reads_congr_above
end ShrincsGolfCandidate.Caps2833.PacketIterationMemory
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketSelectionKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract PacketLoop
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

private theorem classify (s origin : MachineState) (g : Nat) (input output frame : Word) (ans : Nat→BitVec 256)
    (arg : Arguments origin g input output frame (keygenTables g) 0xffff60#64 ans)
    (inv : Invariant (PacketInitialKeygen.config g ans input output frame) g s) :
    ∃ k t,Steps keygenImage s k k t ∧ k≤100 ∧ t.pc=(if PacketFields.exceptional g ans then 0x1c50#64 else 0x1c80#64) ∧
       RegsPreserved PacketCompare.regs s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let w:=PacketAlgorithm.boundWidth g
  let n:=(active (PacketInitialKeygen.config g ans input output frame) g).length
  let p:=frame+16#64
  let q:=keygenTables g
  let base:=frame+12#64
  have hw : w≤14 ∧ 0<w:=by rcases arg.supported with h|h|h <;> subst g <;> decide
  have hn : n≤256:=PacketDisposition.active_bound g g ans arg.supported
  have pc:=inv.pc
  change s.pc=(if g=g then 0x1c2c#64 else 0x1b28#64) at pc
  rw [if_pos rfl] at pc
  obtain ⟨k,b,first,ks,whereB,src,frB,memB⟩:=PacketVerdictKeygen.length s n w hn (by omega) pc inv.count inv.refcount
  by_cases e:n=w
  · rw [if_pos e] at whereB
    have g16 : p=base+4#64 :=by dsimp only [p,base];bv_omega
    have off: p.toNat=frame.toNat+16 :=PacketRanges.addr_nat frame arg.stackArea.ok 16 (by decide)
    have aligned:=arg.stackAlign
    have space:frame.toNat+1120≤16777216:=arg.stackArea.ok
    have ra:accessValid p 4=true:=accessValid_of_nat p 4 (by change _≤16777216;omega) (by omega)
    have data:=PacketCompare.data_eq s base q g n inv.tableData e
    rw [←g16] at data
    have agree : PacketCompare.words b p n=PacketCompare.words b q n ↔ PacketFields.exceptional g ans :=by
      rw [PacketCompare.words_congr s b p n memB,PacketCompare.words_congr s b q n memB,data]
      have stored : reads s base n=active (PacketInitialKeygen.config g ans input output frame) g:=inv.array
      rw [stored]
      exact PacketDisposition.equal g ans arg.supported
    obtain ⟨j,t,rest,bound,done,frT,memT⟩:=PacketCompare.loop PacketCompareKeygen.physical b p q n hn
      (by rw [if_neg (by omega : n≠0)];exact whereB) ((src e).trans (congrArg (·+16#64) inv.stack))
      ((frB .x13 (by decide)).trans inv.table) (by rw [e];exact (frB .x14 (by decide)).trans inv.refcount)
      (by omega) arg.tableAlign (by change _≤16777216;omega) (by rw [e];exact arg.tableArea.ok)
    have done' : t.pc=(if PacketFields.exceptional g ans then 0x1c50#64 else 0x1c80#64):=by
      by_cases h : PacketFields.exceptional g ans
      · simpa only [if_pos (agree.mpr h),if_pos h] using done
      · simpa only [if_neg (fun eq=>h (agree.mp eq)),if_neg h] using done
    refine ⟨_,t,first.trans rest,by omega,done',?_,fun a=>(memT a).trans (memB a)⟩
    intro r out;exact (frT r out).trans (frB r (by cases r <;> first | exact False.elim (out (by decide)) | decide))
  · have no:=PacketDisposition.different_count g ans arg.supported e
    rw [if_neg e] at whereB
    refine ⟨k,b,first,by omega,by rwa [if_neg no],?_,memB⟩
    intro r out;exact frB r (by cases r <;> first | exact False.elim (out (by decide)) | decide)

abbrev changed : List Reg := [.x10,.x12,.x13,.x14,.x15,.x17]

theorem select (s origin : MachineState) (g : Nat) (input output frame : Word) (ans : Nat→BitVec 256)
    (arg : Arguments origin g input output frame (keygenTables g) 0xffff60#64 ans)
    (inv : Invariant (PacketInitialKeygen.config g ans input output frame) g s) :
    ∃ k cy t,Steps keygenImage s k cy t ∧ k≤2700 ∧ cy≤2700 ∧ t.pc=0x1c84#64 ∧ t.getReg .x13=flag g ans ∧
       RegsPreserved changed s t ∧ NodesAt t output g ans ∧ ∀ x,away x output.toNat (24*g)→t.getMem x=s.getMem x :=by
  obtain ⟨k,b,stage,ks,pc,frB,memB⟩:=classify s origin g input output frame ans arg inv
  have reg (r : Reg) (apart : r∉changed) : r∉PacketCompare.regs ∧ r∉PacketVerdictKeygen.regs :=by
    cases r <;> first | exact False.elim (apart (by decide)) | decide
  by_cases rare : PacketFields.exceptional g ans
  · rw [if_pos rare] at pc
    have lim : 0<g ∧ g≤512:=by rcases arg.supported with h|h|h <;> omega
    obtain ⟨t,run,done,flagT,frT,cleared⟩:=PacketVerdictKeygen.fallback b g output lim.1 lim.2 pc
      ((frB .x11 (by decide)).trans inv.cohort) ((frB .x12 (by decide)).trans inv.buffer) ((frB .x16 (by decide)).trans inv.tag)
      arg.outputAlign arg.outputArea.ok
    refine ⟨_,_,t,stage.trans run,by omega,by omega,done,by have h:=rare;unfold PacketFields.exceptional at h;rw [flag,if_pos h];exact flagT,
      fun r h=>(frT r (reg r h).2).trans (frB r (reg r h).1),?_,?_⟩
    · intro i hi m;rw [PacketFields.bad g i ans rare m];exact (cleared _).trans (PacketZero.at_slot _ _ g arg.outputArea.ok i hi m)
    · intro x ext;exact (cleared x).trans ((PacketZero.free b output g x (fun i hi=>PacketIterationMemory.outside_slot _ _ i g hi arg.outputArea.ok ext)).trans (memB x))
  · rw [if_neg rare] at pc
    obtain ⟨t,run,done,flagT,frT,memT⟩:=PacketVerdictKeygen.success b pc
    refine ⟨_,_,t,stage.trans run,by omega,by omega,done,by have h:=rare;unfold PacketFields.exceptional at h;rw [flag,if_neg h];exact flagT,
      fun r h=>(frT r (reg r h).2).trans (frB r (reg r h).1),?_,fun x _=>(memT x).trans (memB x)⟩
    · intro i hi m
      exact (memT _).trans ((memB _).trans ((inv.written i hi m).trans (PacketFields.good g i ans rare m).symm))
#print axioms select
end ShrincsGolfCandidate.Caps2833.PacketSelectionKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketSelectionSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract PacketLoop
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

private theorem classify (s origin : MachineState) (g : Nat) (input output frame : Word) (ans : Nat→BitVec 256)
    (arg : Arguments origin g input output frame (signTables g) 0xffc668#64 ans)
    (inv : Invariant (PacketInitialSign.config g ans input output frame) g s) :
    ∃ k t,Steps signImage s k k t ∧ k≤100 ∧ t.pc=(if PacketFields.exceptional g ans then 0x4010#64 else 0x4040#64) ∧
       RegsPreserved PacketCompare.regs s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let w:=PacketAlgorithm.boundWidth g
  let n:=(active (PacketInitialSign.config g ans input output frame) g).length
  let p:=frame+16#64
  let q:=signTables g
  let base:=frame+12#64
  have hw : w≤14 ∧ 0<w:=by rcases arg.supported with h|h|h <;> subst g <;> decide
  have hn : n≤256:=PacketDisposition.active_bound g g ans arg.supported
  have pc:=inv.pc
  change s.pc=(if g=g then 0x3fec#64 else 0x3ee8#64) at pc
  rw [if_pos rfl] at pc
  obtain ⟨k,b,first,ks,whereB,src,frB,memB⟩:=PacketVerdictSign.length s n w hn (by omega) pc inv.count inv.refcount
  by_cases e:n=w
  · rw [if_pos e] at whereB
    have g16 : p=base+4#64 :=by dsimp only [p,base];bv_omega
    have off: p.toNat=frame.toNat+16 :=PacketRanges.addr_nat frame arg.stackArea.ok 16 (by decide)
    have aligned:=arg.stackAlign
    have space:frame.toNat+1120≤16777216:=arg.stackArea.ok
    have ra:accessValid p 4=true:=accessValid_of_nat p 4 (by change _≤16777216;omega) (by omega)
    have data:=PacketCompare.data_eq s base q g n inv.tableData e
    rw [←g16] at data
    have agree : PacketCompare.words b p n=PacketCompare.words b q n ↔ PacketFields.exceptional g ans :=by
      rw [PacketCompare.words_congr s b p n memB,PacketCompare.words_congr s b q n memB,data]
      have stored : reads s base n=active (PacketInitialSign.config g ans input output frame) g:=inv.array
      rw [stored]
      exact PacketDisposition.equal g ans arg.supported
    obtain ⟨j,t,rest,bound,done,frT,memT⟩:=PacketCompare.loop PacketCompareSign.physical b p q n hn
      (by rw [if_neg (by omega : n≠0)];exact whereB) ((src e).trans (congrArg (·+16#64) inv.stack))
      ((frB .x13 (by decide)).trans inv.table) (by rw [e];exact (frB .x14 (by decide)).trans inv.refcount)
      (by omega) arg.tableAlign (by change _≤16777216;omega) (by rw [e];exact arg.tableArea.ok)
    have done' : t.pc=(if PacketFields.exceptional g ans then 0x4010#64 else 0x4040#64):=by
      by_cases h : PacketFields.exceptional g ans
      · simpa only [if_pos (agree.mpr h),if_pos h] using done
      · simpa only [if_neg (fun eq=>h (agree.mp eq)),if_neg h] using done
    refine ⟨_,t,first.trans rest,by omega,done',?_,fun a=>(memT a).trans (memB a)⟩
    intro r out;exact (frT r out).trans (frB r (by cases r <;> first | exact False.elim (out (by decide)) | decide))
  · have no:=PacketDisposition.different_count g ans arg.supported e
    rw [if_neg e] at whereB
    refine ⟨k,b,first,by omega,by rwa [if_neg no],?_,memB⟩
    intro r out;exact frB r (by cases r <;> first | exact False.elim (out (by decide)) | decide)

abbrev changed : List Reg := [.x10,.x12,.x13,.x14,.x15,.x17]

theorem select (s origin : MachineState) (g : Nat) (input output frame : Word) (ans : Nat→BitVec 256)
    (arg : Arguments origin g input output frame (signTables g) 0xffc668#64 ans)
    (inv : Invariant (PacketInitialSign.config g ans input output frame) g s) :
    ∃ k cy t,Steps signImage s k cy t ∧ k≤2700 ∧ cy≤2700 ∧ t.pc=0x4044#64 ∧ t.getReg .x13=flag g ans ∧
       RegsPreserved changed s t ∧ NodesAt t output g ans ∧ ∀ x,away x output.toNat (24*g)→t.getMem x=s.getMem x :=by
  obtain ⟨k,b,stage,ks,pc,frB,memB⟩:=classify s origin g input output frame ans arg inv
  have reg (r : Reg) (apart : r∉changed) : r∉PacketCompare.regs ∧ r∉PacketVerdictSign.regs :=by
    cases r <;> first | exact False.elim (apart (by decide)) | decide
  by_cases rare : PacketFields.exceptional g ans
  · rw [if_pos rare] at pc
    have lim : 0<g ∧ g≤512:=by rcases arg.supported with h|h|h <;> omega
    obtain ⟨t,run,done,flagT,frT,cleared⟩:=PacketVerdictSign.fallback b g output lim.1 lim.2 pc
      ((frB .x11 (by decide)).trans inv.cohort) ((frB .x12 (by decide)).trans inv.buffer) ((frB .x16 (by decide)).trans inv.tag)
      arg.outputAlign arg.outputArea.ok
    refine ⟨_,_,t,stage.trans run,by omega,by omega,done,by have h:=rare;unfold PacketFields.exceptional at h;rw [flag,if_pos h];exact flagT,
      fun r h=>(frT r (reg r h).2).trans (frB r (reg r h).1),?_,?_⟩
    · intro i hi m;rw [PacketFields.bad g i ans rare m];exact (cleared _).trans (PacketZero.at_slot _ _ g arg.outputArea.ok i hi m)
    · intro x ext;exact (cleared x).trans ((PacketZero.free b output g x (fun i hi=>PacketIterationMemory.outside_slot _ _ i g hi arg.outputArea.ok ext)).trans (memB x))
  · rw [if_neg rare] at pc
    obtain ⟨t,run,done,flagT,frT,memT⟩:=PacketVerdictSign.success b pc
    refine ⟨_,_,t,stage.trans run,by omega,by omega,done,by have h:=rare;unfold PacketFields.exceptional at h;rw [flag,if_neg h];exact flagT,
      fun r h=>(frT r (reg r h).2).trans (frB r (reg r h).1),?_,fun x _=>(memT x).trans (memB x)⟩
    · intro i hi m
      exact (memT _).trans ((memB _).trans ((inv.written i hi m).trans (PacketFields.good g i ans rare m).symm))
#print axioms select
end ShrincsGolfCandidate.Caps2833.PacketSelectionSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketTailKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketMemory PacketContract
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
abbrev regs : List Reg := [.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24]

theorem store (s : MachineState) (g j : Nat) (input output lo rem : Word) (ans : Nat→BitVec 256)
    (room : j<g) (ok : g=512 ∨ g=44 ∨ g=296) (pc : s.pc=0x1aa8#64)
    (index : s.getReg .x17=BitVec.ofNat 64 j) (stride : s.getReg .x31=24#64) (dest : s.getReg .x12=output)
    (source : s.getReg .x10=input) (bit : s.getReg .x19=BitVec.ofNat 64 (113*j))
    (low : s.getReg .x21=lo) (offset : s.getReg .x18=BitVec.ofNat 64 (113*j%8))
    (r : s.getReg .x9=rem) (stop : s.getReg .x6=BitVec.ofNat 64 g)
    (tape : TapeAt s input g ans) (aligned : input.toNat%8=0) (alignOut : output.toNat%8=0)
    (area : input.toNat+32*physicalCount g≤MEMORY_BYTES) (oa : output.toNat+24*g≤MEMORY_BYTES)
    (apart : input.toNat+32*physicalCount g+8≤output.toNat) :
    let high:=BitVec.ofNat 64 (plane ans 0 (lowWords g)/2^(113*j+64)%2^49)
    let d:=output+BitVec.ofNat 64 (24*j)
    ∃ t,Steps keygenImage s 32 35 t ∧ t.pc=(if j+1=g then 0x1c2c#64 else 0x1b28#64) ∧
       t.getReg .x17=BitVec.ofNat 64 (j+1) ∧ RegsPreserved regs s t ∧
       ∀ x,t.getMem x=(PacketStore.triple s d lo high rem).getMem x :=by
  dsimp only
  let ix : Fin 512:=⟨j,by rcases ok with rfl|rfl|rfl <;> omega⟩
  let sh : Fin 8:=⟨113*j%8,Nat.mod_lt _ (by decide)⟩
  let start:=113*j/8
  let dst:=output+BitVec.ofNat 64 (24*j)
  let p:=input+BitVec.ofNat 64 (start+8)
  have ranges:=PacketWindow.ranges g j ok room
  have v0 : accessValid dst 8=true:=by
    simpa only [slot,Fin.val_zero,Nat.mul_zero,Nat.add_zero] using PacketStore.valid output j g room alignOut oa 0
  let a:=PacketCellKeygen.b1aa8 s
  obtain ⟨mid,ipA,stA,rawA,frA,memA⟩:=PacketCellKeygen.middle s ix input output lo pc index stride dest source bit low v0
  have beyond : input.toNat+32*physicalCount g≤dst.toNat:=by
    have d:=PacketStore.natural output j g room oa 0
    simp only [slot,Fin.val_zero,Nat.mul_zero,Nat.add_zero] at d
    dsimp only [dst];omega
  have afterStore:=PacketEffects.one_below s input dst lo g ans tape area beyond
  have tapeA:=PacketEffects.tape_congr _ a _ _ _ afterStore memA
  have within : ∀ b : Fin 7, accessValid (p+BitVec.ofNat 64 b.val) 1=true :=fun b=>
    PacketGathers.acc input g (start+8) b.val area (by have:=b.isLt;dsimp only [start];omega)
  obtain ⟨b,collect,ipB,highB,frB,memB⟩:=PacketLowSeven.run PacketLowSeven.keygen_at a p ipA rawA within
  have value : (b.getReg .x19).toNat=PacketWindow.gather (PacketWindow.byte (plane ans 0 (lowWords g))) (start+8) 7 :=by
    rw [highB];exact PacketGathers.seven _ _ _ _ tapeA aligned area _ (by dsimp only [start];omega)
  have highN:=PacketSplice.high (plane ans 0 (lowWords g)) start sh (b.getReg .x19) value
  have highBV : PacketCellFacts.masked (b.getReg .x19) sh.val = BitVec.ofNat 64 (plane ans 0 (lowWords g)/2^(113*j+64)%2^49) :=by
    apply BitVec.eq_of_toNat_eq
    rw [highN,ranges.2.2,BitVec.toNat_ofNat]
    have room:=Nat.mod_lt (plane ans 0 (lowWords g)/2^(113*j+64)) (by decide : 0<2^49)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have a8 : accessValid (dst+8#64) 8=true:=(PacketStore.field output j 1) ▸ PacketStore.valid output j g room alignOut oa 1
  have a16 : accessValid (dst+16#64) 8=true:=(PacketStore.field output j 2) ▸ PacketStore.valid output j g room alignOut oa 2
  obtain ⟨endStep,endPc,next,frT,memT⟩:=PacketCellKeygen.finish b j g room (by rcases ok with rfl|rfl|rfl <;> decide)
    sh dst (b.getReg .x19) rem ipB ((frB .x17 (by decide)).trans ((frA .x17 (by decide)).trans index))
    ((frB .x6 (by decide)).trans ((frA .x6 (by decide)).trans stop)) rfl
    ((frB .x18 (by decide)).trans ((frA .x18 (by decide)).trans offset)) ((frB .x20 (by decide)).trans stA)
    ((frB .x9 (by decide)).trans ((frA .x9 (by decide)).trans r)) a8 a16
  refine ⟨_,(mid.trans collect).trans endStep,endPc,next,?_,?_⟩
  · intro j h
    have sm : j∉[Reg.x19,.x20] ∧ j∉[Reg.x19,.x21,.x22,.x23,.x24] ∧ j∉[Reg.x17,.x18] :=by
      cases j <;> first | exact False.elim (h (by decide)) | decide
    exact (frT j sm.2.2).trans ((frB j sm.2.1).trans (frA j sm.1))
  · intro x
    rw [highBV] at memT
    exact (memT x).trans (PacketEffects.store_congr _ _ _ _
      (PacketEffects.store_congr _ _ _ _ (fun y=>(memB y).trans (memA y))) x)
#print axioms store
end ShrincsGolfCandidate.Caps2833.PacketTailKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketIterationKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract PacketLoop
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

/-- One complete pass of the actual per-label loop, including the quotient,
    discarded leading zeroes, low-bit windows, three writes, and the back edge. -/
theorem one (origin : MachineState) (g : Nat) (input output frame : Word) (ans : Nat→BitVec 256)
    (arg : Arguments origin g input output frame (keygenTables g) 0xffff60#64 ans) :
  Iteration keygenImage (PacketInitialKeygen.config g ans input output frame) :=by
  intro j s lt inv
  let c:=PacketInitialKeygen.config g ans input output frame
  let xs:=active c j
  let next:=active c (j+1)
  let base:=frame+12#64
  let lo:=PacketFields.data g ans j 0
  let hi:=PacketFields.data g ans j 1
  let rem:=PacketFields.data g ans j 2
  let d:=output+BitVec.ofNat 64 (24*j)
  have within : j<g:=lt
  have width : xs.length≤256:=PacketDisposition.active_bound g j ans arg.supported
  have width' : next.length≤256:=PacketDisposition.active_bound g (j+1) ans arg.supported
  have pc := inv.pc
  change s.pc=(if j=g then 0x1c2c#64 else 0x1b28#64) at pc
  rw [if_neg (by omega : j≠g)] at pc
  have baseN : base.toNat=frame.toNat+12:=PacketRanges.addr_nat frame arg.stackArea.ok 12 (by decide)
  have fa:=arg.stackAlign
  have fr : frame.toNat+1120≤16777216:=arg.stackArea.ok
  have aligned : base.toNat%4=0 :=by omega
  have room : base.toNat+4*xs.length+4≤MEMORY_BYTES:=by change _≤16777216;omega
  obtain ⟨kd,cd,u,division,bkd,bcd,pcU,countU,remU,arryU,regU,memU⟩:=PacketDigitKeygen.physical base s xs.length width room aligned pc inv.count inv.base inv.multiplier inv.negative
  have arr : reads s base xs.length=xs:=inv.array
  rw [arr] at countU remU arryU memU
  have next_def : PacketLongDiv.remain xs 1=next:=rfl
  rw [next_def] at countU arryU
  have remainder : u.getReg .x9=rem:=BitVec.eq_of_toNat_eq (remU.trans (PacketFields.digit g j ans))
  have plen : (PacketLongDiv.pass xs 0).1.length≤256:=by rw [PacketLongDiv.pass_length];exact width
  have ukeep (x : Word) (h : away x (frame.toNat+16) 1024) : u.getMem x=s.getMem x:=
    (memU x).trans (PacketRanges.writes_away s frame _ x arg.stackAlign arg.stackArea.ok plen h)
  have tapeU:=PacketIterationMemory.raw_congr s u g input frame ans inv.tape arg.sourceArea.ok arg.sourceBelowStack
    (fun x h=>ukeep x (Or.inl (by omega)))
  obtain ⟨kl,cl,b,low,bkl,bcl,pcB,bit,shift,lowB,regB,memB⟩:=PacketReadKeygen.low u g j input ans within arg.supported pcU
    ((regU .x17 (by decide)).trans inv.idx) ((regU .x28 (by decide)).trans inv.width) ((regU .x10 (by decide)).trans inv.raw)
    ((regU .x5 (by decide)).trans inv.ptr) ((regU .x29 (by decide)).trans inv.byteTest) tapeU arg.sourceAlign arg.sourceArea.ok
  have tapeB:=PacketEffects.tape_congr u b _ _ _ tapeU memB
  obtain ⟨t,last,pcT,idxT,regT,memT⟩:=PacketTailKeygen.store b g j input output lo rem ans within arg.supported pcB
    ((regB .x17 (by decide)).trans ((regU .x17 (by decide)).trans inv.idx))
    ((regB .x31 (by decide)).trans ((regU .x31 (by decide)).trans inv.stride))
    ((regB .x12 (by decide)).trans ((regU .x12 (by decide)).trans inv.buffer))
    ((regB .x10 (by decide)).trans ((regU .x10 (by decide)).trans inv.raw)) bit lowB shift
    ((regB .x9 (by decide)).trans remainder) ((regB .x6 (by decide)).trans ((regU .x6 (by decide)).trans inv.stop))
    tapeB arg.sourceAlign arg.outputAlign arg.sourceArea.ok arg.outputArea.ok arg.sourceBeforeOutput
  have finalMem (x : Word) : t.getMem x=(PacketStore.triple b d lo hi rem).getMem x:=memT x
  have stable : RegsPreserved temp s t:=by
    intro r out
    have good : r∉PacketDigit.regs ∧ r∉PacketReadKeygen.regs ∧ r∉PacketTailKeygen.regs :=by
      cases r <;> first | exact False.elim (out (by decide)) | decide
    exact (regT r good.2.2).trans ((regB r good.2.1).trans (regU r good.1))
  have outside (x : Word) (out : away x output.toNat (24*g)) : t.getMem x=u.getMem x:=
    (finalMem x).trans ((PacketStore.other b output j lo hi rem x (PacketIterationMemory.outside_slot output x j g within arg.outputArea.ok out)).trans (memB x))
  have outLow:=arg.outputBelowStack
  have above (x : Word) (out : frame.toNat≤x.toNat) : t.getMem x=u.getMem x:=outside x (Or.inr (by omega))
  have arrayT:=(PacketIterationMemory.reads_congr_above u t frame next.length width' arg.stackArea.ok arg.stackAlign above).trans arryU
  refine ⟨_,_,t,(division.trans low).trans last,by omega,by omega,?_,stable,?_⟩
  · refine ⟨⟨pcT,idxT,(regT .x15 (by decide)).trans ((regB .x15 (by decide)).trans countU),arrayT,
      (stable .x7 (by decide)).trans inv.base,(stable .x10 (by decide)).trans inv.raw,(stable .x11 (by decide)).trans inv.cohort,
      (stable .x12 (by decide)).trans inv.buffer,(stable .x13 (by decide)).trans inv.table,(stable .x14 (by decide)).trans inv.refcount,
      (stable .x6 (by decide)).trans inv.stop,(stable .x16 (by decide)).trans inv.tag,(stable .x5 (by decide)).trans inv.ptr,
      (stable .x2 (by decide)).trans inv.stack,(stable .x30 (by decide)).trans inv.multiplier,(stable .x8 (by decide)).trans inv.negative,
      (stable .x28 (by decide)).trans inv.width,(stable .x29 (by decide)).trans inv.byteTest,(stable .x31 (by decide)).trans inv.stride⟩,?_,?_,?_⟩
    · intro i bound k
      by_cases last:i=j
      · subst i
        exact (finalMem _).trans ((PacketStore.get b output j lo hi rem k).trans (by fin_cases k <;> rfl))
      · have early : i<j:=by omega
        have old:=PacketIterationMemory.old_slot output frame g i (by omega) arg.outputArea.ok outLow k
        exact (finalMem _).trans ((PacketStore.other b output j lo hi rem _
          (PacketStore.noalias output g i j (by omega) within last arg.outputArea.ok k)).trans
          ((memB _).trans ((ukeep _ (Or.inl (by omega))).trans (inv.written i early k))))
    · exact PacketEffects.tape_congr _ t input g ans (PacketStore.before b output input g j ans lo hi rem within tapeB arg.outputArea.ok arg.sourceArea.ok arg.sourceBeforeOutput) finalMem
    · exact PacketIterationMemory.table_congr s t (keygenTables g) frame g inv.tableData arg.tableArea.ok arg.staticAboveStack.1 arg.stackAlign
        (fun x h=>(above x (by omega)).trans (ukeep x (Or.inr (by omega))))
  · intro x ext;exact (outside x ext.1).trans (ukeep x ext.2)
#print axioms one
end ShrincsGolfCandidate.Caps2833.PacketIterationKeygen
end
