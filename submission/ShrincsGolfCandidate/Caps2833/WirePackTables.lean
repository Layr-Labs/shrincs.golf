import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LoadAccess
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.Caps2833.WirePackStartNodes
import ShrincsGolfCandidate.Caps2833.WireReadFinish
import ShrincsGolfCandidate.Caps2833.WirePutImages
import ShrincsGolfCandidate.Caps2833.WireHighDivide
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body00
import ShrincsGolfCandidate.Caps2833.WirePackNodeSuffix
import ShrincsGolfCandidate.Caps2833.WirePackPushEdges2
import ShrincsGolfCandidate.Caps2833.WirePackSaltWrites

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

theorem sign_loaded {s : MachineState} (rom : constantsAt signImage s) : Loaded true s := by
  intro i hi
  change i<439936 at hi
  have H:=rom i (by change i<signData.length;rw [signData_length];exact hi)
  have E : dataBase signImage=16337280 := by unfold dataBase signImage; simp [signData_length,MEMORY_BYTES]
  rw [show signImage.data=signData from rfl] at H
  simpa only [dataFor,baseFor,if_true,E] using H

def counterIndex (r : Bool) (i : Fin 4) := 4*routeN r+i.val
private theorem table_values : ∀ (r : Bool) (i : Fin 4),
    packed true (424916+4*counterIndex r i) 32=BitVec.ofNat 32 (bucket r i.val) ∧
    packed true (424820+4*counterIndex r i) 32=BitVec.ofNat 32 (qHigh r i.val) := by decide +kernel

theorem pack_tables {s : MachineState} (rom : constantsAt signImage s) (r : Bool) (i : Fin 4) :
    let k:=counterIndex r i
    s.getWord32 (.ofNat 64 (0xffc554+4*k))=.ofNat 32 (bucket r i.val) ∧
    s.getWord32 (.ofNat 64 (0xffc4f4+4*k))=.ofNat 32 (qHigh r i.val) := by
  let k:=counterIndex r i
  have bound : k<8 := by have I:=i.isLt;cases r <;> dsimp [k,counterIndex,routeN] <;> omega
  have R:=sign_loaded rom
  have b:=R.word32 (424916+4*k) (by omega) (by change _≤439936;omega)
  have q:=R.word32 (424820+4*k) (by omega) (by change _≤439936;omega)
  have addr (n : Nat) : baseFor true+.ofNat 64 n=.ofNat 64 (16337280+n) := (BitVec.ofNat_add ..).symm
  rw [addr,show 16337280+(424916+4*k)=0xffc554+4*k by omega] at b
  rw [addr,show 16337280+(424820+4*k)=0xffc4f4+4*k by omega] at q
  exact ⟨b.trans (table_values r i).1,q.trans (table_values r i).2⟩
#print axioms pack_tables
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def localSP (s : MachineState) := (s.getReg .x2).toNat-944
structure PackedNodes (s t : MachineState) (r : Bool) (m : Material) (msk : Mask) : Prop where
  nodes : NodesAt r (localSP s) m 172 msk t
  preserved : intact s t
  frame : MemEqOutside (ranges s) s t
  route : t.getReg .x9=.ofNat 64 (routeN r)
  wireParityBase : t.getMem (t.getReg .x2+8#64)=0xa07#64
  salt : saltAt t m.salt
  rom : constantsAt signImage t

private theorem rom_frame (im : Image) (s t : MachineState) (stk : (s.getReg .x2).toNat≤0xe00000)
    (base : dataBase im=16337280) (size : im.data.length=439936)
    (rom : constantsAt im s) (eq : MemEqOutside (ranges s) s t) : constantsAt im t := by
  intro i hi
  apply Eq.trans _ (rom i hi)
  have I : i<439936 := hi.trans_le size.le
  let addr : Word := .ofNat 64 (dataBase im)+BitVec.ofNat 64 i
  have far : 0xe00000 ≤ (alignToDword addr).toNat := by
    dsimp only [addr]
    rw [alignToDword_toNat,base]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have h := eq (alignToDword addr) (by
    intro rng hr
    simp only [ranges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> right
    · exact stk.trans far
    · exact (by omega : 2920≤(alignToDword addr).toNat))
  change t.getByte addr=s.getByte addr
  unfold MachineState.getByte
  rw [h]

theorem sign_rom_preserved (s t : MachineState) (stk : stackOK s) (rom : constantsAt signImage s)
    (eq : MemEqOutside (ranges s) s t) : constantsAt signImage t :=
  rom_frame signImage s t stk.2.2.1 sign_dataBase signData_length rom eq

theorem pack_nodes (s : MachineState) (r : Bool) (m : Material)
    (pc : s.pc=0x25b8#64) (stk : stackOK s) (rom : constantsAt signImage s)
    (valid : Valid r m) (route : decide (62*2^30≤(s.getMem 0x1100#64).toNat)=r)
    (salt : saltAt s m.salt) (data : outputAt s r m) :
    ∃ t n c msk, Steps signImage s n c t ∧ c≤58266 ∧ PackedNodes s t r m msk := by
  let sp:=localSP s
  obtain ⟨al,lo,hi,ra⟩:=stk
  have bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0 := by dsimp [sp,localSP];omega
  have S : s.getReg .x2-944#64=BitVec.ofNat 64 sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by apply BitVec.le_def.mpr;change 944≤(s.getReg .x2).toNat;omega)]
    change (s.getReg .x2).toNat-944=((s.getReg .x2).toNat-944)%2^64
    omega
  obtain ⟨u,first,setup⟩:=entry s r pc ⟨al,lo,hi,ra⟩ route
  have U : u.getReg .x2=.ofNat 64 sp := setup.sp.trans S
  have prior : outputAt u r m := by
    apply material_outside _ data
    intro q l h
    apply setup.memory
    intro rng hr
    simp only [ranges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · left;change q%2^64<(s.getReg .x2).toNat-944;omega
    · right;change 2920≤q%2^64;omega
  obtain ⟨t,n,c,msk,body,cycles,finalState,gp,tp,reg9,frame⟩:=start_nodes u r sp m bounds setup.pc U setup.route valid prior (setup.zeroed _)
  have T : t.getReg .x2=.ofNat 64 sp := finalState.fixed.stack
  have E : MemEqOutside (ranges s) s t := by
    intro q away
    have stack:=away (stackFrame s) (by simp [ranges])
    have wire:=away (80,2920) (by simp [ranges])
    change q.toNat<(s.getReg .x2).toNat-944 ∨ (s.getReg .x2).toNat≤q.toNat at stack
    apply Eq.trans (frame q _) (setup.memory q away)
    intro rng hr
    simp only [bodyRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl;exact wire
    dsimp [sp,localSP];omega
  have retains (j : Nat) (room : j≤944) (saved : j<16 ∨ 840≤j) :
      t.getMem (BitVec.ofNat 64 sp+.ofNat 64 j)=u.getMem (BitVec.ofNat 64 sp+.ofNat 64 j) := by
    apply frame;intro rng hr
    simp only [bodyRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> dsimp only <;> simp only [BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega
  have ⟨_,_,_,saved⟩:=initial_intact s u r setup
  refine ⟨t,8529+n,8529+c,msk,first.trans body,by omega,finalState,?_,E,reg9.trans setup.route,?_,?_,?_⟩
  · refine ⟨T.trans S.symm,gp.trans setup.gp,tp.trans setup.tp,?_⟩
    intro i;have I:=i.isLt
    rw [T];have old:=saved i;rw [U] at old
    exact (retains _ (by omega) (by omega)).trans old
  · rw [T];have old:=setup.wireParityBase;rw [U] at old
    exact (retains 8 (by decide) (by decide)).trans old
  · intro i;have I:=i.isLt;change t.getMem (.ofNat 64 (0x10a0+8*i.val))=_
    rw [E];exact salt i
    intro rng hr;simp only [ranges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · left;change (0x10a0+8*i.val)%2^64<(s.getReg .x2).toNat-944;omega
    · right;change 2920≤(0x10a0+8*i.val)%2^64;omega
  · exact rom_frame signImage s t hi sign_dataBase signData_length rom E
#print axioms pack_nodes
end ShrincsGolfCandidate.Caps2833.WirePack
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

private theorem index_addrs : ∀ (r : Bool) (i : Fin 4),
    let j:=BitVec.ofNat 64 i.val
    ((BitVec.ofNat 64 (routeN r) <<< 4)+0xffc554#64)+(j <<< 2)=.ofNat 64 (0xffc554+4*counterIndex r i) ∧
    ((BitVec.ofNat 64 (3-i.val) <<< 3)+0x12000#64)+signExtend12 0xbe0#12=.ofNat 64 (0x11000+3040+8*(3-i.val)) ∧
    j <<< 2=.ofNat 64 (4*i.val) ∧ (j+1#64 == 4#64)=decide (i.val+1=4) := by decide +kernel

abbrev qLoad (s : MachineState) := b2850 (b284c (b2830 s))

def qAddr (sp off : Nat) (i : Fin 4) : Word := .ofNat 64 (sp+off+4*i.val)

structure CounterLoaded (s t : MachineState) (r : Bool) (sp : Nat) (i : Fin 4) (m : Material) : Prop where
  pc : t.pc=0x2868#64
  bank : t.getReg .x18=qAddr sp 132 i
  lane : t.getReg .x30=.ofNat 64 (4*i.val)
  counter : t.getReg .x29=.ofNat 64 (m.counters i)
  bucketWord : t.getReg .x31=(BitVec.ofNat 32 (bucket r i.val)).signExtend 64
  quot : t.getReg .x8=rv64_divu (t.getReg .x29) (((t.getReg .x31) <<< 32) >>> 32)
  regs : RegsPreserved [.x5,.x8,.x11,.x18,.x29,.x30,.x31] s t
  mem : ∀ q,t.getMem q=s.getMem q

private theorem qaddr_run (s : MachineState) (r : Bool) (i : Fin 4)
    (pc : s.pc=0x2830#64) (idx : s.getReg .x12=.ofNat 64 i.val) (reverse : s.getReg .x11=.ofNat 64 (3-i.val))
    (route : s.getReg .x9=.ofNat 64 (routeN r)) :
    let a:=b2830 s
    Steps signImage s 7 7 a ∧ a.pc=0x284c#64 ∧ a.getReg .x31=.ofNat 64 (0xffc554+4*counterIndex r i) ∧
      a.getReg .x29=(BitVec.ofNat 64 (3-i.val) <<< 3) ∧ a.getReg .x30=.ofNat 64 (4*i.val) ∧
      RegsPreserved [.x5,.x11,.x29,.x30,.x31] s a ∧ ∀q,a.getMem q=s.getMem q := by
  have ⟨tab,_,off,_⟩:=index_addrs r i
  refine ⟨b2830_steps s pc (by trivial),rfl,?_,?_,?_,?_,fun _=>rfl⟩
  · change ((s.getReg .x9 <<< 4)+0xffc554#64)+(s.getReg .x12 <<< 2)=_
    rw [route,idx];exact tab
  · change s.getReg .x11 <<< 3=_;rw [reverse]
  · change s.getReg .x12 <<< 2=_;rw [idx];exact off
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl

private theorem qword_run (s : MachineState) (r : Bool) (i : Fin 4) (pc : s.pc=0x284c#64)
    (addr : s.getReg .x31=.ofNat 64 (0xffc554+4*counterIndex r i))
    (table : s.getWord32 (.ofNat 64 (0xffc554+4*counterIndex r i))=.ofNat 32 (bucket r i.val)) :
    let t:=b284c s
    Steps signImage s 1 1 t ∧ t.pc=0x2850#64 ∧ t.getReg .x31=(BitVec.ofNat 32 (bucket r i.val)).signExtend 64 ∧
      RegsPreserved [.x31] s t ∧ ∀q,t.getMem q=s.getMem q := by
  have I:=i.isLt
  have bound : counterIndex r i<8 := by cases r <;> dsimp [counterIndex,routeN] <;> omega
  have st:=b284c_steps s pc (by change accessValid (s.getReg .x31+0#64) 4=true
                                rw [BitVec.add_zero,addr];simp [accessValid,rangeValid,MEMORY_BYTES];omega)
  refine ⟨st,?_,?_,?_,fun _=>rfl⟩
  · change s.pc+4#64=_;rw [pc];rfl
  · change (s.getWord32 (s.getReg .x31+0#64)).signExtend 64=_
    rw [BitVec.add_zero,addr,table]
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl

private theorem qdiv_run (s : MachineState) (r : Bool) (i : Fin 4) (sp : Nat) (m : Material) (pc : s.pc=0x2850#64)
    (rev : s.getReg .x29=BitVec.ofNat 64 (3-i.val) <<< 3) (base : s.getReg .x13=0x12000#64)
    (qs : s.getReg .x6=BitVec.ofNat 64 sp+132#64) (lane : s.getReg .x30=.ofNat 64 (4*i.val))
    (table : s.getReg .x31=(BitVec.ofNat 32 (bucket r i.val)).signExtend 64)
    (counter : s.getMem (.ofNat 64 (0x11000+3040+8*(3-i.val)))=.ofNat 64 (m.counters i)) :
    Steps signImage s 6 9 (b2850 s) ∧ CounterLoaded s (b2850 s) r sp i m := by
  have src:=(index_addrs r i).2.1
  have addr : s.getReg .x29+s.getReg .x13+signExtend12 0xbe0#12=.ofNat 64 (0x11000+3040+8*(3-i.val)) := by
    rw [rev,base];exact src
  have I:=i.isLt
  have ok : accessValid (s.getReg .x29+s.getReg .x13+signExtend12 0xbe0#12) 8=true := by
    rw [addr];simp [accessValid,rangeValid,MEMORY_BYTES];omega
  have st:=b2850_steps s pc (by
    simp only [Result.obligs,b2850Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    exact ok)
  refine ⟨st,rfl,?_,lane,?_,table,rfl,?_,fun _=>rfl⟩
  · change s.getReg .x6+s.getReg .x30=_
    rw [qs,lane];unfold qAddr;rw [BitVec.ofNat_add,BitVec.ofNat_add]
  · change s.getMem (s.getReg .x29+s.getReg .x13+signExtend12 0xbe0#12)=_;rw [addr,counter]
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl

theorem counter_load (s : MachineState) (r : Bool) (sp : Nat) (i : Fin 4) (m : Material)
    (pc : s.pc=0x2830#64) (idx : s.getReg .x12=.ofNat 64 i.val)
    (rev : s.getReg .x11=.ofNat 64 (3-i.val)) (con : QConst r (.ofNat 64 sp) s)
    (table : s.getWord32 (.ofNat 64 (0xffc554+4*counterIndex r i))=.ofNat 32 (bucket r i.val))
    (counter : s.getMem (.ofNat 64 (0x11000+3040+8*(3-i.val)))=.ofNat 64 (m.counters i)) :
    Steps signImage s 14 17 (qLoad s) ∧ CounterLoaded s (qLoad s) r sp i m := by
  let a:=b2830 s
  let b:=b284c a
  obtain ⟨A,ap,adr,j,k,ar,am⟩:=qaddr_run s r i pc idx rev con.route
  have atab : a.getWord32 (.ofNat 64 (0xffc554+4*counterIndex r i))=.ofNat 32 (bucket r i.val) := table
  obtain ⟨B,bp,word,br,bm⟩:=qword_run a r i ap adr atab
  have mid (q : Reg) (h1 : q∉[.x5,.x11,.x29,.x30,.x31]) (h2 : q∉[.x31]) : b.getReg q=s.getReg q :=
    (br q h2).trans (ar q h1)
  obtain ⟨C,c⟩:=qdiv_run b r i sp m bp ((br _ (by decide)).trans j) ((mid _ (by decide) (by decide)).trans con.base)
    ((mid _ (by decide) (by decide)).trans con.qs) ((br _ (by decide)).trans k) word
    ((bm _).trans ((am _).trans counter))
  refine ⟨(A.trans B).trans C,c.pc,c.bank,c.lane,c.counter,c.bucketWord,c.quot,?_,fun q=>(c.mem q).trans ((bm q).trans (am q))⟩
  intro q h
  have old (l : List Reg) (sub : ∀j : Reg,j∈l → j∈[.x5,.x8,.x11,.x18,.x29,.x30,.x31]) : q∉l := fun e=>h (sub q e)
  exact (c.regs q h).trans (mid q (old _ (by decide)) (old _ (by decide)))
#print axioms counter_load
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def qStored (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (i : Fin 4) :=
  (s.setWord32 (qAddr sp 132 i) (.ofNat 32 (m.counters i/bucket r i.val))).setWord32
    (qAddr sp 116 i) (.ofNat 32 (m.counters i%bucket r i.val))
abbrev qStores (s : MachineState) := b2880 (b287c (b286c (b2868 s)))

private theorem cut_result (v : BitVec 32) : (v.signExtend 64).truncate 32=v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_signExtend,BitVec.getElem_signExtend,hj,show j<64 by omega]

theorem counter_stores (before s : MachineState) (r : Bool) (sp : Nat) (i : Fin 4) (m : Material)
    (bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (valid : Valid r m)
    (loaded : CounterLoaded before s r sp i m)
    (con : QConst r (.ofNat 64 sp) s) (idx : s.getReg .x12=.ofNat 64 i.val) :
    let t:=qStores s
    Steps signImage s 7 10 t ∧ t.pc=(if i.val+1=4 then 0x2948#64 else 0x2884#64) ∧
      t.getReg .x12=.ofNat 64 (i.val+1) ∧ (∀q,t.getMem q=(qStored s r sp m i).getMem q) ∧
      RegsPreserved [.x12,.x29,.x30,.x31] s t := by
  let a:=b2868 s
  let b:=b286c a
  let c:=b287c b
  have I:=i.isLt
  have A:=b2868_steps s loaded.pc (by
    change accessValid (s.getReg .x18+0#64) 4=true
    rw [BitVec.add_zero,loaded.bank];simp [qAddr,accessValid,rangeValid,MEMORY_BYTES];omega)
  have ap : a.pc=0x286c#64 := by change s.pc+4#64=_;rw [loaded.pc];rfl
  have B:=b286c_steps a ap (by trivial)
  have R : b.getReg .x30=qAddr sp 116 i := by
    change s.getReg .x7+s.getReg .x30=_
    rw [con.rs,loaded.lane];unfold qAddr;rw [BitVec.ofNat_add,BitVec.ofNat_add]
  have C:=b287c_steps b rfl (by
    change accessValid (b.getReg .x30+0#64) 4=true
    rw [BitVec.add_zero,R];simp [qAddr,accessValid,rangeValid,MEMORY_BYTES];omega)
  have D:=b2880_steps c (by rfl) (by trivial)
  have next : (qStores s).getReg .x12=.ofNat 64 (i.val+1) := by
    change s.getReg .x12+1#64=_
    rw [idx];exact (BitVec.ofNat_add ..).symm
  have cuts:=counter_ops valid i
  have exactQ : (s.getReg .x8).truncate 32=.ofNat 32 (m.counters i/bucket r i.val) := by
    rw [loaded.quot,loaded.counter,loaded.bucketWord];exact cuts.1
  have exactR : (b.getReg .x29).truncate 32=.ofNat 32 (m.counters i%bucket r i.val) := by
    change (((s.getReg .x29).truncate 32-((s.getReg .x8)*(s.getReg .x31)).truncate 32).signExtend 64).truncate 32=_
    rw [cut_result,loaded.quot,loaded.counter,loaded.bucketWord];exact cuts.2
  refine ⟨((A.trans B).trans C).trans D,?_,next,?_,?_⟩
  · change (if (qStores s).getReg .x12 == s.getReg .x28 then 0x2948#64 else 0x2884#64)=_
    rw [next,con.count]
    have same : ∀ i : Fin 4,(BitVec.ofNat 64 (i.val+1) == 4#64)=decide (i.val+1=4) := by decide +kernel
    simp only [same,decide_eq_true_eq]
  · intro q
    change ((s.setWord32 (s.getReg .x18+0#64) ((s.getReg .x8).truncate 32)).setWord32
                (b.getReg .x30+0#64) ((b.getReg .x29).truncate 32)).getMem q=_
    rw [BitVec.add_zero,BitVec.add_zero,loaded.bank,R,exactQ,exactR];rfl
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl
#print axioms counter_stores
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def qStepRegs := Reg.x12::qWriteRegs

theorem qConst_transfer {s t : MachineState} {r : Bool} {sp : Word} (h : QConst r sp s)
    (regs : RegsPreserved qStepRegs s t) : QConst r sp t := by
  rcases h with ⟨stack,route,bitBase,base,fields,stride,eight,ones,qs,rs,count⟩
  constructor <;> exact (regs _ (by decide)).trans (by assumption)

theorem write32_congr {s t : MachineState} (mem : ∀q,t.getMem q=s.getMem q)
    (addr : Word) (v : BitVec 32) (q : Word) : (t.setWord32 addr v).getMem q=(s.setWord32 addr v).getMem q := by
  by_cases same : q=alignToDword addr
  · subst q;unfold MachineState.setWord32
    rw [MachineState.getMem_setMem_eq,MachineState.getMem_setMem_eq,mem]
  · unfold MachineState.setWord32
    rw [MachineState.getMem_setMem_ne same,MachineState.getMem_setMem_ne same,mem]

private theorem qroutes (s : MachineState) (r : Bool) (route : s.getReg .x9=.ofNat 64 (routeN r)) :
    (qLoad s).getReg .x5=.ofNat 64 (16*routeN r) ∧ (qLoad s).getReg .x11=.ofNat 64 (0xffc554+16*routeN r) := by
  change s.getReg .x9 <<< 4=_ ∧ (s.getReg .x9 <<< 4)+0xffc554#64=_
  rw [route];cases r <;> decide

theorem qsplit (s : MachineState) (r : Bool) (sp : Nat) (i : Fin 4) (m : Material)
    (pc : s.pc=0x2830#64) (idx : s.getReg .x12=.ofNat 64 i.val) (rev : s.getReg .x11=.ofNat 64 (3-i.val))
    (con : QConst r (.ofNat 64 sp) s) (bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0)
    (valid : Valid r m) (table : s.getWord32 (.ofNat 64 (0xffc554+4*counterIndex r i))=.ofNat 32 (bucket r i.val))
    (counter : s.getMem (.ofNat 64 (0x11000+3040+8*(3-i.val)))=.ofNat 64 (m.counters i)) :
    ∃ t,Steps signImage s 21 27 t ∧ t.pc=(if i.val+1=4 then 0x2948#64 else 0x2884#64) ∧
      t.getReg .x12=.ofNat 64 (i.val+1) ∧ (∀q,t.getMem q=(qStored s r sp m i).getMem q) ∧
      RegsPreserved qStepRegs s t ∧ t.getReg .x5=.ofNat 64 (16*routeN r) ∧ t.getReg .x11=.ofNat 64 (0xffc554+16*routeN r) := by
  let a:=qLoad s
  obtain ⟨first,mid⟩:=counter_load s r sp i m pc idx rev con table counter
  have transfer {s t : MachineState} {xs : List Reg} (h : RegsPreserved xs s t) (inside : ∀j : Reg,j∈xs → j∈qStepRegs) :
      RegsPreserved qStepRegs s t := fun j out=>h j (fun e=>out (inside j e))
  have regA:=transfer mid.regs (by decide)
  obtain ⟨second,atEnd,next,writes,regB⟩:=counter_stores s a r sp i m bounds valid mid (qConst_transfer con regA)
    ((mid.regs _ (by decide)).trans idx)
  have ⟨route5,route11⟩:=qroutes s r con.route
  exact ⟨qStores a,first.trans second,atEnd,next,
    fun q=>(writes q).trans (write32_congr (write32_congr mid.mem _ _) _ _ q),
    fun j hj=>(transfer regB (by decide) j hj).trans (regA j hj),
    (regB _ (by decide)).trans route5,(regB _ (by decide)).trans route11⟩
#print axioms qsplit
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def qRanges (sp : Nat) : List (Nat×Nat) := [(80,2920),(sp+112,sp+152)]
def qTable (s : MachineState) (r : Bool) := ∀ i : Fin 4,
  s.getWord32 (.ofNat 64 (0xffc554+4*counterIndex r i))=.ofNat 32 (bucket r i.val)
def qPrefix (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (k : Nat) :=
  ∀ i : Fin 4,i.val<k →
    s.getWord32 (qAddr sp 132 i)=.ofNat 32 (m.counters i/bucket r i.val) ∧
    s.getWord32 (qAddr sp 116 i)=.ofNat 32 (m.counters i%bucket r i.val)

theorem enlarge_wire {s t : MachineState} (sp : Nat) (f : MemEqOutside [(80,2920)] s t) : MemEqOutside (qRanges sp) s t := by
  intro q h;apply f;intro rng hr;rcases List.mem_singleton.mp hr with rfl
  exact h _ (by simp [qRanges])

theorem qtable_keep {s t : MachineState} {r : Bool} (sp : Nat) (lim : sp≤0xe00000)
    (f : MemEqOutside (qRanges sp) s t) (tab : qTable s r) : qTable t r := by
  intro i
  have I:=i.isLt
  have k : counterIndex r i<8 := by cases r <;> dsimp [counterIndex,routeN] <;> omega
  apply Eq.trans _ (tab i)
  unfold MachineState.getWord32;rw [f]
  intro rng hr;simp only [qRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> right <;> dsimp only <;> simp only [alignToDword_toNat,BitVec.toNat_ofNat] <;> omega

theorem qdata_keep {s t : MachineState} {r : Bool} {m : Material} (sp : Nat) (lo : 0xbff000≤sp)
    (f : MemEqOutside (qRanges sp) s t) (old : outputAt s r m) : outputAt t r m := by
  apply material_outside _ old
  intro a l h;apply f;intro rng hr;simp only [qRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · right;dsimp only;simp only [BitVec.toNat_ofNat];omega
  · left;dsimp only;simp only [BitVec.toNat_ofNat];omega

theorem qstored_frame (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (i : Fin 4)
    (bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) :
    MemEqOutside [(sp+112,sp+152)] s (qStored s r sp m i) := by
  intro q out
  have Away:=out (sp+112,sp+152) (by simp)
  have I:=i.isLt
  have ne (off : Nat) (lo : 116≤off) (hi : off≤132) : q≠alignToDword (qAddr sp off i) := by
    intro e;have H:=congrArg BitVec.toNat e
    simp only [qAddr,alignToDword_toNat,BitVec.toNat_ofNat] at H;dsimp only at Away;omega
  unfold qStored MachineState.setWord32
  rw [MachineState.getMem_setMem_ne (ne 116 (by decide) (by decide)),MachineState.getMem_setMem_ne (ne 132 (by decide) (by decide))]

theorem qstored_prefix (s w t : MachineState) (r : Bool) (sp : Nat) (m : Material) (i : Fin 4)
    (bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (old : qPrefix s r sp m i.val)
    (wire : MemEqOutside [(80,2920)] s w) (written : ∀q,t.getMem q=(qStored w r sp m i).getMem q) :
    qPrefix t r sp m (i.val+1) := by
  intro j hj
  have I:=i.isLt;have J:=j.isLt
  have addr (off : Nat) (k : Fin 4) (h : off≤132) : (qAddr sp off k).toNat=sp+off+4*k.val := by
    have K:=k.isLt;apply Nat.mod_eq_of_lt;omega
  have al (off : Nat) (k : Fin 4) (o : off=116 ∨ off=132) : (qAddr sp off k).toNat%4=0 := by
    rcases o with rfl|rfl <;> rw [addr _ _ (by decide)] <;> omega
  have ne (o p : Nat) (a b : Fin 4) (oa : o≤132) (pb : p≤132) (neq : o+4*a.val≠p+4*b.val) : qAddr sp o a≠qAddr sp p b := by
    intro e;have E:=congrArg BitVec.toNat e;rw [addr _ _ oa,addr _ _ pb] at E;omega
  have wire32 (off : Nat) (h : off≤132) : w.getWord32 (qAddr sp off j)=s.getWord32 (qAddr sp off j) := by
    unfold MachineState.getWord32;rw [wire];intro rng hr;rcases List.mem_singleton.mp hr with rfl
    right;dsimp only;rw [alignToDword_toNat,addr _ _ h];omega
  rw [getWord32_congr _ _ written,getWord32_congr _ _ written]
  unfold qStored
  rw [read32_after_distinct _ _ _ _ (al _ _ (Or.inl rfl)) (al _ _ (Or.inr rfl)) (ne _ _ _ _ (by decide) (by decide) (by omega))]
  by_cases same : j=i
  · subst j;rw [read_after_store32,read_after_store32];exact ⟨rfl,rfl⟩
  · have V : j.val≠i.val := fun h=>same (Fin.ext h)
    rw [read32_after_distinct _ _ _ _ (al _ _ (Or.inr rfl)) (al _ _ (Or.inr rfl)) (ne _ _ _ _ (by decide) (by decide) (by omega)),
        read32_after_distinct _ _ _ _ (al _ _ (Or.inl rfl)) (al _ _ (Or.inl rfl)) (ne _ _ _ _ (by decide) (by decide) (by omega)),
        read32_after_distinct _ _ _ _ (al _ _ (Or.inr rfl)) (al _ _ (Or.inl rfl)) (ne _ _ _ _ (by decide) (by decide) (by omega)),
        wire32 _ (by decide),wire32 _ (by decide)]
    exact old j (by omega)
#print axioms qstored_prefix
#print axioms qstored_frame
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure QuotsAt (r : Bool) (sp : Nat) (m : Material) (k : Nat) (msk : Mask) (s : MachineState) : Prop where
  pc : s.pc = if k=4 then 0x2948#64 else 0x2884#64
  index : s.getReg .x12=.ofNat 64 k
  fixed : QConst r (.ofNat 64 sp) s
  data : outputAt s r m
  tab : qTable s r
  counters : qPrefix s r sp m k
  output : emitted s (encode r m) msk
  span : covers msk 19264 (96*k)
  routeRegs : k=4 → s.getReg .x5=.ofNat 64 (16*routeN r) ∧ s.getReg .x11=.ofNat 64 (0xffc554+16*routeN r)

theorem quot_next (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (i : Fin 4)
    (bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (valid : Valid r m)
    (msk : Mask) (cur : QuotsAt r sp m i.val msk s) :
    ∃ t n c m', Steps signImage s n c t ∧ c≤249 ∧ QuotsAt r sp m (i.val+1) m' t ∧
      includesMask msk m' ∧ RegsPreserved qStepRegs s t ∧ MemEqOutside (qRanges sp) s t := by
  have I:=i.isLt
  have p : s.pc=0x2884#64 := by simpa only [if_neg (by omega : i.val≠4)] using cur.pc
  obtain ⟨w,n,c,m1,run,cost,wp,rev,out,more,span,reg,wire⟩:=
    quotient_writes s r (.ofNat 64 sp) i m msk p cur.index cur.fixed valid cur.data cur.output
  have regs : RegsPreserved qStepRegs s w := fun j hj=>reg j (fun e=>hj (List.mem_cons_of_mem _ e))
  have wf:=enlarge_wire sp wire
  have nextTab:=qtable_keep sp bounds.2.1 wf cur.tab
  have nextData:=qdata_keep sp bounds.1 wf cur.data
  obtain ⟨t,run2,pc,idx,mem,qreg,r5,r11⟩:=qsplit w r sp i m wp ((reg _ (by decide)).trans cur.index) rev
    (qConst_transfer cur.fixed regs) bounds valid (nextTab i) (nextData.2 i).2.2
  have scratch : MemEqOutside [(sp+112,sp+152)] w t := fun q h=>(mem q).trans (qstored_frame w r sp m i bounds q h)
  have frame : MemEqOutside (qRanges sp) s t := by
    intro q o
    exact (scratch q (fun a h=>o a (by simp only [List.mem_singleton] at h;subst a;simp [qRanges]))).trans (wf q o)
  have rt : RegsPreserved qStepRegs s t := fun j h=>(qreg j h).trans (regs j h)
  have endOut : emitted t (encode r m) m1 := by
    apply emitted_of_byte_frame out;intro j;unfold MachineState.getByte;rw [scratch]
    intro rng hr;rcases List.mem_singleton.mp hr with rfl
    left;dsimp only;have J:=j.isLt
    simp only [alignToDword_toNat,wireAddress,BitVec.toNat_ofNat];omega
  have endSpan : covers m1 19264 (96*(i.val+1)) := by
    rw [show 96*(i.val+1)=96*i.val+96 by omega]
    exact covers_join (covers_more cur.span more) span
  exact ⟨t,n+21,c+27,m1,run.trans run2,by omega,⟨pc,idx,qConst_transfer cur.fixed rt,qdata_keep sp bounds.1 frame cur.data,
    qtable_keep sp bounds.2.1 frame cur.tab,qstored_prefix s w t r sp m i bounds cur.counters wire mem,
    endOut,endSpan,fun _=>⟨r5,r11⟩⟩,more,rt,frame⟩

theorem quots_loop (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (k remaining : Nat)
    (bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (valid : Valid r m)
    (endAt : k+remaining=4) (msk : Mask) (cur : QuotsAt r sp m k msk s) :
    ∃ t n c m', Steps signImage s n c t ∧ c≤249*remaining ∧ QuotsAt r sp m 4 m' t ∧
      includesMask msk m' ∧ RegsPreserved qStepRegs s t ∧ MemEqOutside (qRanges sp) s t := by
  induction remaining generalizing s k msk with
  | zero =>
    have K : k=4 := by omega
    exact ⟨s,0,0,msk,Steps.refl _,by decide,K ▸ cur,fun _ e=>e,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
  | succ rem ih =>
    let i : Fin 4:=⟨k,by omega⟩
    obtain ⟨u,n,c,m1,run,price,atU,more,reg,frame⟩:=quot_next s r sp m i bounds valid msk cur
    obtain ⟨t,n2,c2,m2,rest,cost,atT,last,reg2,frame2⟩:=ih u (k+1) (by omega) m1 atU
    exact ⟨t,n+n2,c+c2,m2,run.trans rest,by omega,atT,fun i h=>last i (more i h),
      fun q h=>(reg2 q h).trans (reg q h),fun q h=>(frame2 q h).trans (frame q h)⟩
#print axioms quots_loop
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem sext32 (x : Nat) (room : x<2^31) : (BitVec.ofNat 32 x).signExtend 64=.ofNat 64 x := by
  have low : (BitVec.ofNat 32 x).msb=false := by simp [BitVec.msb_eq_decide,BitVec.toNat_ofNat];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false low]
  apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega

abbrev qLowReads (s : MachineState) := b2a38 (b2a34 (b2a30 s))

private theorem prep (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (p : s.pc=0x2a30#64)
    (bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (stk : s.getReg .x2=.ofNat 64 sp)
    (base : s.getReg .x30=0xa07#64) (valid : Valid r m) (q : qPrefix s r sp m 4) :
    let a:=qLowReads s
    Steps signImage s 3 3 a ∧ a.pc=0x2a3c#64 ∧ a.getReg .x14=(s.getByte 0xa07#64).zeroExtend 64 ∧
       a.getReg .x6=.ofNat 64 (m.counters 0/bucket r 0) ∧ a.getReg .x16=.ofNat 64 (m.counters 1/bucket r 1) ∧
       RegsPreserved [.x6,.x14,.x16] s a ∧ ∀q,a.getMem q=s.getMem q := by
  let a:=b2a30 s
  let b:=b2a34 a
  have A:=b2a30_steps s p (by change accessValid (s.getReg .x30+0#64) 1=true;rw [base];decide)
  have ap : a.pc=0x2a34#64 := by change s.pc+4#64=_;rw [p];rfl
  have B:=b2a34_steps a ap (by
    change accessValid (s.getReg .x2+132#64) 4=true
    rw [stk];simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_add];omega)
  have bp : b.pc=0x2a38#64 := by change a.pc+4#64=_;rw [ap];rfl
  have C:=b2a38_steps b bp (by
    change accessValid (s.getReg .x2+136#64) 4=true
    rw [stk];simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_add];omega)
  have addr0 : s.getReg .x2+132#64=qAddr sp 132 0 := by rw [stk];exact (BitVec.ofNat_add ..).symm
  have addr1 : s.getReg .x2+136#64=qAddr sp 132 1 := by
    rw [stk];change BitVec.ofNat 64 sp+BitVec.ofNat 64 136=.ofNat 64 (sp+132+4)
    rw [←BitVec.ofNat_add]
  have c0:=(counter_bounds valid (0 : Fin 4)).1
  have c1:=(counter_bounds valid (1 : Fin 4)).1
  refine ⟨(A.trans B).trans C,?_,?_,?_,?_,?_,fun _=>rfl⟩
  · change b.pc+4#64=_;rw [bp];rfl
  · change (s.getByte (s.getReg .x30+0#64)).zeroExtend 64=_;rw [base];rfl
  · change (s.getWord32 (s.getReg .x2+132#64)).signExtend 64=_
    rw [addr0,(q 0 (by decide)).1];exact sext32 _ (by omega)
  · change (s.getWord32 (s.getReg .x2+136#64)).signExtend 64=_
    rw [addr1,(q 1 (by decide)).1];exact sext32 _ (by omega)
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl

private theorem parity_mix (byte : BitVec 8) (v : Word) :
    (((byte.zeroExtend 64) ||| (v &&& 1#64)).truncate 8)=byte ||| part v 19896 1 := by
  simp only [part,show 19896%8=0 by decide,BitVec.shiftLeft_zero,show lowMask 1=1#8 by decide]
  apply BitVec.eq_of_getLsbD_eq;intro k hk
  simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_or,BitVec.getLsbD_and,hk,show k<64 by omega,decide_true,Bool.true_and]
  have one : (1#64).getLsbD k=(1#8).getLsbD k := by interval_cases k <;> decide
  rw [one]

private theorem mark_salt (a : MachineState) (raw : Raw) (msk : Mask)
    (pc : a.pc=0x2a3c#64) (base : a.getReg .x30=0xa07#64)
    (old : a.getReg .x14=(a.getByte 0xa07#64).zeroExtend 64)
    (bit : supplies (a.getReg .x15) raw 19896 1) (out : emitted a raw msk) :
    ∃ t ms, Steps signImage a 3 3 t ∧ t.pc=0x2a48#64 ∧ emitted t raw ms ∧
      includesMask msk ms ∧ covers ms 19896 1 ∧ RegsPreserved [.x14,.x15] a t ∧
      MemEqOutside [(80,2920)] a t := by
  let b:=b2a3c a
  let t:=b2a44 b
  let j:=index 19896 (by decide)
  have ja : wireAddress j=0xa07#64 := by decide +kernel
  have B:=b2a3c_steps a pc (by trivial)
  have C:=b2a44_steps b rfl (by change accessValid (a.getReg .x30+0#64) 1=true;rw [base];decide)
  have wr : ∀addr,t.getMem addr=(a.setByte (wireAddress j) (a.getByte (wireAddress j) ||| part (a.getReg .x15) 19896 1)).getMem addr := by
    intro addr
    change (a.setByte (a.getReg .x30+0#64) ((a.getReg .x14 ||| (a.getReg .x15 &&& 1#64)).truncate 8)).getMem addr=_
    rw [BitVec.add_zero,base,old,parity_mix,ja]
  have partOK:=part_matches _ _ 19896 1 1 bit (by decide) (by decide) (by decide)
  refine ⟨t,markByte msk j (byteMask 19896 1),B.trans C,rfl,output_mem (emitted_or out j (byteMask 19896 1) _ partOK) wr,
    mark_extends msk j _,mark_covers _ _ _ (by decide) (by decide),?_,?_⟩
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl
  · intro addr out;rw [wr];apply getMem_setByte_ne;intro eq
    have H:=congrArg BitVec.toNat eq
    have O:=out (80,2920) (by simp);change addr.toNat<80 ∨ 2920≤addr.toNat at O
    rw [ja,alignToDword_toNat] at H;change addr.toNat=2560 at H;omega

theorem salt_parity (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (msk : Mask)
    (p : s.pc=0x2a30#64) (bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (stk : s.getReg .x2=.ofNat 64 sp)
    (base : s.getReg .x30=0xa07#64) (valid : Valid r m) (q : qPrefix s r sp m 4)
    (bit : supplies (s.getReg .x15) (encode r m) 19896 1) (out : emitted s (encode r m) msk) :
    ∃ t m',Steps signImage s 6 6 t ∧ t.pc=0x2a48#64 ∧ t.getReg .x6=.ofNat 64 (m.counters 0/bucket r 0) ∧
       t.getReg .x16=.ofNat 64 (m.counters 1/bucket r 1) ∧ emitted t (encode r m) m' ∧
       includesMask msk m' ∧ covers m' 19896 1 ∧ RegsPreserved [.x6,.x14,.x15,.x16] s t ∧
       MemEqOutside [(80,2920)] s t := by
  let a:=qLowReads s
  obtain ⟨A,ap,old,c0,c1,rg,mem⟩:=prep s r sp m p bounds stk base valid q
  have abyte : a.getByte 0xa07#64=s.getByte 0xa07#64 := by unfold MachineState.getByte;rw [mem]
  have bitA : supplies (a.getReg .x15) (encode r m) 19896 1 := (rg .x15 (by decide)).symm ▸ bit
  obtain ⟨t,m1,run,ep,out1,more,span,rt,ft⟩:=mark_salt a _ msk ap ((rg _ (by decide)).trans base)
    (old.trans (congrArg (BitVec.zeroExtend 64) abyte.symm)) bitA (output_mem out mem)
  refine ⟨t,m1,A.trans run,ep,(rt _ (by decide)).trans c0,(rt _ (by decide)).trans c1,out1,more,span,?_,
    fun q oq=>(ft q oq).trans (mem q)⟩
  intro j hj
  have no (xs : List Reg) (inside : ∀k : Reg,k∈xs → k∈[.x6,.x14,.x15,.x16]) : j∉xs := fun e=>hj (inside j e)
  exact (rt j (no _ (by decide))).trans (rg j (no _ (by decide)))
#print axioms salt_parity
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem start_quots (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (msk : Mask)
    (bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (valid : Valid r m)
    (pc : s.pc=0x2800#64) (stk : s.getReg .x2=.ofNat 64 sp) (route : s.getReg .x9=.ofNat 64 (routeN r))
    (data : outputAt s r m) (rom : constantsAt signImage s) (out : emitted s (encode r m) msk) :
    ∃ t n c m', Steps signImage s n c t ∧ c≤1008 ∧ QuotsAt r sp m 4 m' t ∧ includesMask msk m' ∧
        t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧ MemEqOutside (qRanges sp) s t := by
  let a:=b2800 s
  obtain ⟨step,pc',idx,con,gp,tp,mem⟩:=quot_setup s pc r route
  rw [stk] at con
  have old : QuotsAt r sp m 0 msk a := by
    refine ⟨pc',idx,con,?_,?_,?_,output_mem out mem,?_,?_⟩
    · exact material_outside (fun q _ _=>mem _) data
    · intro i;exact (getWord32_congr _ _ mem _).trans (pack_tables rom r i).1
    · intro i h;omega
    · intro i lo hi;omega
    · intro h;contradiction
  obtain ⟨t,n,c,m2,run,cost,cur,more,reg,frame⟩:=quots_loop a r sp m 0 4 bounds valid rfl msk old
  exact ⟨t,12+n,12+c,m2,step.trans run,by omega,cur,more,(reg _ (by decide)).trans gp,
    (reg _ (by decide)).trans tp,fun q h=>(frame q h).trans (mem q)⟩
#print axioms start_quots
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev GoodSp (sp : Nat) := 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0

theorem qhold_word {s t : MachineState} {sp : Nat} (bounds : GoodSp sp) (f : MemEqOutside (qRanges sp) s t)
    (n : Nat) (room : n<2^64) (clear : n<80 ∨ 2920≤n) (outside : n<sp+112 ∨ sp+152≤n) :
    t.getMem (.ofNat 64 n)=s.getMem (.ofNat 64 n) := by
  apply f;intro rng hr;simp only [qRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> dsimp only <;> rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt room] <;> assumption

theorem qhold_salt {s t : MachineState} {sp n : Nat} (bounds : GoodSp sp)
    (f : MemEqOutside (qRanges sp) s t) (h : saltAt s n) : saltAt t n := by
  intro i;have I:=i.isLt
  exact (qhold_word bounds f _ (by omega) (by right;omega) (by left;omega)).trans (h i)

theorem qhold_high {s t : MachineState} {sp : Nat} {m : Material} (bounds : GoodSp sp)
    (f : MemEqOutside (qRanges sp) s t) (h : highPrefix s sp m 172) : highPrefix t sp m 172 := by
  intro j lo hi;apply Eq.trans _ (h j lo hi)
  unfold MachineState.getWord32;rw [f];intro rng hr
  simp only [qRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> right <;> dsimp only <;> simp only [alignToDword_toNat,highSlot,BitVec.toNat_ofNat] <;> omega

theorem wire_word32 {s t : MachineState} (f : MemEqOutside [(80,2920)] s t) (a : Word) (far : 2928≤a.toNat) :
    t.getWord32 a=s.getWord32 a := by
  unfold MachineState.getWord32;rw [f]
  intro rng hr;rcases List.mem_singleton.mp hr with rfl;right;dsimp only;rw [alignToDword_toNat];omega

theorem qprefix_wire {s t : MachineState} {r : Bool} {sp k : Nat} {m : Material} (bounds : GoodSp sp)
    (f : MemEqOutside [(80,2920)] s t) (p : qPrefix s r sp m k) : qPrefix t r sp m k := by
  intro i lt;have I:=i.isLt
  have far (o : Nat) (h : o≤132) : 2928≤(qAddr sp o i).toNat := by simp only [qAddr,BitVec.toNat_ofNat];omega
  rcases p i lt with ⟨q,r⟩
  exact ⟨(wire_word32 f _ (far _ (by decide))).trans q,(wire_word32 f _ (far _ (by decide))).trans r⟩

theorem salt0_frame {s t : MachineState} {sp : Nat} {m : Material} (bounds : GoodSp sp)
    (write : ∀q,t.getMem q=(s.setWord32 (highSlot sp 0) (.ofNat 32 (F5Caps2833.Wire.hi m 0))).getMem q) :
    MemEqOutside [(sp+144,sp+152)] s t := by
  intro q h;rw [write];unfold MachineState.setWord32;apply MachineState.getMem_setMem_ne
  intro eq;have A:=congrArg BitVec.toNat eq;have away:=h (sp+144,sp+152) (by simp)
  simp only [highSlot,alignToDword_toNat,BitVec.toNat_ofNat] at A;dsimp only at away;omega

theorem salt0_holds_qprefix {s t : MachineState} {r : Bool} {sp : Nat} {m : Material} (bounds : GoodSp sp)
    (write : ∀q,t.getMem q=(s.setWord32 (highSlot sp 0) (.ofNat 32 (F5Caps2833.Wire.hi m 0))).getMem q)
    (p : qPrefix s r sp m 4) : qPrefix t r sp m 4 := by
  intro i lt;have I:=i.isLt
  have read (off : Nat) (ok : off=116 ∨ off=132) : t.getWord32 (qAddr sp off i)=s.getWord32 (qAddr sp off i) := by
    rw [getWord32_congr _ _ write];apply read32_after_distinct
    · simp only [highSlot,BitVec.toNat_ofNat];omega
    · rcases ok with rfl|rfl <;> simp only [qAddr,BitVec.toNat_ofNat] <;> omega
    · intro e;have A:=congrArg BitVec.toNat e
      simp only [highSlot,qAddr,BitVec.toNat_ofNat] at A;omega
  exact ⟨(read _ (Or.inr rfl)).trans (p i lt).1,(read _ (Or.inl rfl)).trans (p i lt).2⟩

theorem salt0_out {s t : MachineState} {sp : Nat} {raw : Raw} {msk : Mask} (bounds : GoodSp sp)
    (f : MemEqOutside [(sp+144,sp+152)] s t) (out : emitted s raw msk) : emitted t raw msk := by
  apply emitted_of_byte_frame out;intro j;unfold MachineState.getByte;rw [f]
  intro rng hr;rcases List.mem_singleton.mp hr with rfl
  left;dsimp only;have J:=j.isLt
  simp only [alignToDword_toNat,wireAddress,BitVec.toNat_ofNat];omega
#print axioms salt0_holds_qprefix
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

theorem loop (r : Bool) (m : Material) (valid : Valid r m) (g : Fin 5) (b top : Nat)
    (floor : 0x3000≤b) (room : b<0xf00000) (aligned : b%8=0) (cap : top≤19)
    (canonical : top=0 ∨ B^(top-1)≤plane r m (g.val+5))
    (j left : Nat) (count : j+left=top) (active : 0<left) (s : MachineState) (mask : Mask)
    (pc : s.pc=0x2f08#64) (ix : s.getReg .x23=W j) (env : Env s g b top)
    (mem : limbsAt s b top (plane r m (g.val+5))) (out : emitted s (encode r m) mask) :
    ∃ t n m',Steps signImage s n n t ∧ n≤97*left ∧ t.pc=0x2b64#64 ∧
      emitted t (encode r m) m' ∧ includesMask mask m' ∧
      covers m' (bitStart g+32*j) (min (32*top) (span g)-32*j) ∧
      RegsPreserved wordChanges s t ∧ MemEqOutside [(80,2920)] s t := by
  induction left generalizing j s mask with
  | zero => omega
  | succ left ih =>
    have small : plane r m (g.val+5)<2^(span g) := by
      have H:=plane_bound valid (g.val+5) (by have := g.isLt;omega)
      have W:=(physical_layout (⟨g.val+5,by have := g.isLt;omega⟩ : Fin 10)).2
      exact W ▸ H
    have jtop : j<top := by omega
    let i : Fin 19:=⟨j,by omega⟩
    have live:=live_word g (plane r m (g.val+5)) top j small canonical jtop
    obtain ⟨u,n,next,A,k,pp,ui,uo,m1,span1,reg1,frame1⟩:=
      word r m valid g i b top room aligned live cap s mask pc ix env (mem j jtop) out
    have edge : min (32*(j+1)) (span g)=32*j+bits g j := (bit_geometry g j live).2.2.2.2
    by_cases stop : left=0
    · have eq : i.val+1=top := by change j+1=top;omega
      rw [if_pos eq] at pp
      change min (32*(j+1)) (span g)=32*j+bits g j at edge
      have len : min (32*top) (span g)-32*j=bits g j := by change j+1=top at eq;rw [←eq,edge];omega
      exact ⟨u,n,next,A,by omega,pp,uo,m1,len ▸ span1,reg1,frame1⟩
    · have nx : j+1<top := by omega
      rw [if_neg (show i.val+1≠top from Nat.ne_of_lt nx)] at pp
      have env2:=env_stable env reg1
      have mem2 : limbsAt u b top (plane r m (g.val+5)) := by
        intro z hz;rw [wire_word32 frame1 _ (by simp only [cell,BitVec.toNat_ofNat];omega)];exact mem z hz
      obtain ⟨t,n2,last,B,k2,done,to2,more2,span2,reg2,frame2⟩:=
        ih (j+1) (by omega) (by omega) u next pp ui env2 mem2 uo
      have nextLive:=live_word g _ top (j+1) small canonical nx
      have used : 32*j+bits g j=32*(j+1) := by rw [←edge,min_eq_left (by omega)]
      have span3 : covers last (bitStart g+32*j)
           (bits g j + (min (32*top) (span g)-32*(j+1))) := by
        apply covers_join (n:=bits g j) (covers_more span1 more2)
        rw [Nat.add_assoc,used];exact span2
      have finLen : bits g j+(min (32*top) (span g)-32*(j+1))=min (32*top) (span g)-32*j := by omega
      refine ⟨t,n+n2,last,A.trans B,by omega,done,to2,fun i h=>more2 i (m1 i h),
        finLen ▸ span3,fun k h=>(reg2 k h).trans (reg1 k h),fun q h=>(frame2 q h).trans (frame1 q h)⟩

theorem close_mask {r : Bool} {m : Material} (valid : Valid r m) (g : Fin 5) (top : Nat)
    (bounded : plane r m (g.val+5)<B^top) (s : MachineState) (msk : Mask)
    (out : emitted s (encode r m) msk) (written : covers msk (bitStart g) (min (32*top) (span g))) :
    let m':=zeroFill (encode r m) msk
    emitted s (encode r m) m' ∧ includesMask msk m' ∧ covers m' (bitStart g) (span g) := by
  have high:=zeroFill_covers (encode r m) msk _ _ (unused_zero valid g top bounded)
  have joined:=covers_join (covers_more written (zeroFill_more _ _)) high
  have eq : min (32*top) (span g)+(span g-min (32*top) (span g))=span g := by omega
  exact ⟨zeroFill_output out,zeroFill_more _ _,eq ▸ joined⟩
#print axioms loop
#print axioms close_mask
end ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack WirePut Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem groupTests : ∀g : Fin 5, (W g.val==4#64)=decide (g.val=4) ∧
    19264#64+W g.val*545#64+633#64=W (bitStart g) := by decide +kernel

theorem choose_width (g : Fin 5) (s : MachineState) (p : s.pc=0x2ed4#64)
    (ix : s.getReg .x12=W g.val) (four : s.getReg .x7=4#64) :
    ∃t n,Steps signImage s n n t ∧ n≤3 ∧ t.pc=0x2ee0#64 ∧ t.getReg .x21=W (span g) ∧
      RegsPreserved [.x21] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let a:=b2ed4 s
  have P:=b2ed4_steps s p (by trivial)
  have br : a.pc=(if g.val=4 then 0x2ee0#64 else 0x2edc#64) := by
    change (if (s.getReg .x12==s.getReg .x7) then _ else _)=_
    rw [ix,four,(groupTests g).1];simp [E.eval]
  have W' := (group_geometry g).2
  by_cases last : g.val=4
  · rw [if_pos last] at br W'
    refine ⟨a,2,P,by decide,br,?_,?_,fun _=>rfl⟩
    · rw [W'];rfl
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
  · rw [if_neg last] at br W'
    have Q:=b2edc_steps a br (by trivial)
    refine ⟨b2edc a,3,P.trans Q,by decide,rfl,?_,?_,fun _=>rfl⟩
    · rw [W'];rfl
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem read_top (b top : Nat) (room : b<0xf00000) (lo : 32≤b) (aligned : b%8=0) (cap : top≤19)
    (s : MachineState) (pc : s.pc=0x2ee0#64) (stk : s.getReg .x2=W (b-32))
    (size : s.getWord32 (topCell b)=.ofNat 32 top) :
    ∃t,Steps signImage s 2 2 t ∧ t.pc=(if top=0 then 0x2b64#64 else 0x2ee8#64) ∧ t.getReg .x22=W top ∧
      RegsPreserved [.x22] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let a:=b2ee0 s
  let t:=b2ee4 a
  have H : s.getReg .x2+112#64=topCell b := stk ▸ Push.header_at b lo
  have A:=b2ee0_steps s pc (show accessValid (s.getReg .x2+112#64) 4=true by rw [H];exact top_valid b aligned room)
  have P:=b2ee4_steps a (by change s.pc+4=_;rw [pc];decide) (by trivial)
  have x : a.getReg .x22=W top := by
    change (s.getWord32 (s.getReg .x2+112#64)).zeroExtend 64=_
    rw [H,size];exact Push.extend32 _ (by omega)
  refine ⟨t,A.trans P,?_,x,?_,fun q=>rfl⟩
  · change (if (a.getReg .x22==0#64) then 0x2b64#64 else 0x2ee8#64)=_
    rw [x];have chk : ∀ v : Fin 20,(W v.val==0#64)=decide (v.val=0) := by decide +kernel
    rw [show (W top==0#64)=decide (top=0) from chk ⟨top,by omega⟩];simp
  · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem prepare (g : Fin 5) (s : MachineState) (pc : s.pc=0x2ee8#64) (ix : s.getReg .x12=W g.val)
    (base : s.getReg .x10=19264#64) :
    ∃ t,Steps signImage s 6 9 t ∧ t.pc=0x2f08#64 ∧ t.getReg .x23=0#64 ∧
      t.getReg .x24=W (bitStart g) ∧ RegsPreserved [.x23,.x24,.x29] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2ee8 s,b2ee8_steps s pc (by trivial),rfl,rfl,?_,?_,fun q=>rfl⟩
  · change s.getReg .x10+s.getReg .x12*545#64+633#64=_
    rw [base,ix];exact (groupTests g).2
  · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
#print axioms choose_width
#print axioms read_top
#print axioms prepare
end ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

def changes : List Reg := [.x1,.x8,.x9,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x29,.x30]

/-- Every bank, including an empty one, emits its complete 545- or 587-bit field. -/
theorem complete (r : Bool) (m : Material) (valid : Valid r m) (g : Fin 5) (b top : Nat)
    (floor : 0x3000≤b) (room : b<0xf00000) (al : b%8=0) (cap : top≤19)
    (fit : plane r m (g.val+5)<B^top) (minimal : top=0 ∨ B^(top-1)≤plane r m (g.val+5))
    (s : MachineState) (mask : Mask) (pc : s.pc=0x2ed4#64) (stk : s.getReg .x2=W (b-32))
    (ix : s.getReg .x12=W g.val) (four : s.getReg .x7=4#64) (bitBase : s.getReg .x10=19264#64)
    (base : s.getReg .x28=cell b 0) (eight : s.getReg .x18=8#64) (ones : s.getReg .x19=0xffffffffffffffff#64)
    (len : s.getWord32 (topCell b)=.ofNat 32 top) (mem : limbsAt s b top (plane r m (g.val+5)))
    (out : emitted s (encode r m) mask) :
    ∃ t n c m',Steps signImage s n c t ∧ c≤1857 ∧ t.pc=0x2b64#64 ∧
      emitted t (encode r m) m' ∧ includesMask mask m' ∧ covers m' (bitStart g) (span g) ∧
      RegsPreserved changes s t ∧ MemEqOutside [(80,2920)] s t := by
  obtain ⟨a,k,A,price,pa,sw,ra,ma⟩:=choose_width g s pc ix four
  obtain ⟨u,U,pu,topu,ru,mu⟩:=read_top b top room (by omega) al cap a pa
    ((ra _ (by decide)).trans stk) ((getWord32_congr _ _ ma _).trans len)
  have both : RegsPreserved [.x21,.x22] s u:=ra.trans ru (by decide) (by decide)
  have memory : ∀q,u.getMem q=s.getMem q:=fun q=>(mu q).trans (ma q)
  by_cases z : top=0
  · rw [if_pos z] at pu
    have written : covers mask (bitStart g) (min (32*top) (span g)) := by
      intro i lo hi;rw [z] at hi;simp at hi;omega
    have ⟨result,more,cov⟩:=close_mask valid g top fit u mask (output_mem out memory) written
    exact ⟨u,k+2,k+2,_,A.trans U,by omega,pu,result,more,cov,both.mono (by decide),fun q _=>memory q⟩
  · rw [if_neg z] at pu
    obtain ⟨v,V,pv,zero,start,rv,mv⟩:=prepare g u pu ((both _ (by decide)).trans ix) ((both _ (by decide)).trans bitBase)
    have allRegs : RegsPreserved [.x21,.x22,.x23,.x24,.x29] s v:=both.trans rv (by decide) (by decide)
    have whole : ∀q,v.getMem q=s.getMem q:=fun q=>(mv q).trans (memory q)
    have env : Env v g b top:=⟨(rv _ (by decide)).trans ((ru _ (by decide)).trans sw),(rv _ (by decide)).trans topu,
      (allRegs _ (by decide)).trans base,start,(allRegs _ (by decide)).trans ones,(allRegs _ (by decide)).trans eight⟩
    obtain ⟨t,n,ms,T,priceT,pt,outT,moreT,covT,rt,mt⟩:=loop r m valid g b top floor room al cap minimal 0 top
      (by omega) (by omega) v mask pv zero env (fun j hj=>(getWord32_congr _ _ whole _).trans (mem j hj)) (output_mem out whole)
    simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero] at covT
    obtain ⟨final,more,cov⟩:=close_mask valid g top fit t ms outT covT
    exact ⟨t,k+2+6+n,k+2+9+n,_,((A.trans U).trans V).trans T,by omega,pt,final,fun i h=>more i (moreT i h),
      cov,allRegs.trans rt (by decide) (by decide),fun q h=>(mt q h).trans (whole q)⟩
#print axioms complete
end ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure SaltEnd (r : Bool) (sp : Nat) (m : Material) (msk : Mask) (t : MachineState) : Prop where
  pc : t.pc=0x2a48#64
  stack : t.getReg .x2=.ofNat 64 sp
  route : t.getReg .x9=.ofNat 64 (routeN r)
  routeOff : t.getReg .x5=.ofNat 64 (16*routeN r)
  tableBase : t.getReg .x11=.ofNat 64 (0xffc554+16*routeN r)
  quotaBitBase : t.getReg .x10=19264#64
  zero : t.getReg .x12=0#64
  quotBase : t.getReg .x13=0x11ba0#64
  first : t.getReg .x6=.ofNat 64 (m.counters 0/bucket r 0)
  second : t.getReg .x16=.ofNat 64 (m.counters 1/bucket r 1)
  data : outputAt t r m
  counters : qPrefix t r sp m 4
  saltDigit : t.getWord32 (highSlot sp 0)=.ofNat 32 (F5Caps2833.Wire.hi m 0)
  output : emitted t (encode r m) msk
  saltLow : covers msk 19648 112
  parity : covers msk 19896 1

theorem start_salt (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (msk : Mask)
    (bounds : GoodSp sp) (valid : Valid r m) (cur : QuotsAt r sp m 4 msk s)
    (salt : saltAt s m.salt) (ptr : s.getMem (s.getReg .x2+8#64)=0xa07#64) :
    ∃ t n m', Steps signImage s n n t ∧ n≤268 ∧ SaltEnd r sp m m' t ∧ includesMask msk m' ∧
       t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧ MemEqOutside (qRanges sp) s t := by
  have al : accessValid (s.getReg .x2+8#64) 8=true := by
    rw [cur.fixed.stack];simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_add];omega
  obtain ⟨u,n,m1,run,cost,up,base,out,more,span,reg,wire⟩:=salt_writes s r m msk cur.pc al ptr valid salt cur.output
  have stackU : u.getReg .x2=.ofNat 64 sp := (reg _ (by decide)).trans cur.fixed.stack
  obtain ⟨v,run2,vp,vzero,vquot,bit,written,reg2⟩:=store_salt_upper u r sp m up base stackU bounds valid
    (qhold_salt bounds (enlarge_wire sp wire) salt)
  have vf:=salt0_frame bounds written
  have vpfx:=salt0_holds_qprefix bounds written (qprefix_wire bounds wire cur.counters)
  obtain ⟨t,m2,run3,tp,c0,c1,outT,moreT,spanT,reg3,frame3⟩:=salt_parity v r sp m m1 vp bounds
    ((reg2 _ (by decide)).trans stackU) ((reg2 _ (by decide)).trans base) valid vpfx bit (salt0_out bounds vf out)
  have finalFrame : MemEqOutside (qRanges sp) s t := by
    intro q o
    have stay : ∀rng∈[(sp+144,sp+152)],q.toNat<rng.1 ∨ rng.2≤q.toNat := by
      intro rng hr;rcases List.mem_singleton.mp hr with rfl
      have z:=o (sp+112,sp+152) (by simp [qRanges]);dsimp only at *;omega
    exact (enlarge_wire sp frame3 q o).trans ((vf q stay).trans (enlarge_wire sp wire q o))
  have keep (j : Reg) (h1 : j∉saltRegs) (h2 : j∉[.x12,.x13,.x14,.x15]) (h3 : j∉[.x6,.x14,.x15,.x16]) :
      t.getReg j=s.getReg j := (reg3 j h3).trans ((reg2 j h2).trans (reg j h1))
  have saltWord : t.getWord32 (highSlot sp 0)=.ofNat 32 (F5Caps2833.Wire.hi m 0) := by
    rw [wire_word32 frame3 _ (by simp only [highSlot,BitVec.toNat_ofNat];omega),getWord32_congr _ _ written,read_after_store32]
  have ⟨r5,r11⟩:=cur.routeRegs rfl
  refine ⟨t,n+9+6,m2,(run.trans run2).trans run3,by omega,?_,fun i h=>moreT i (more i h),
    keep _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide) (by decide),finalFrame⟩
  exact ⟨tp,(keep _ (by decide) (by decide) (by decide)).trans cur.fixed.stack,
    (keep _ (by decide) (by decide) (by decide)).trans cur.fixed.route,
    (keep _ (by decide) (by decide) (by decide)).trans r5,(keep _ (by decide) (by decide) (by decide)).trans r11,
    (keep _ (by decide) (by decide) (by decide)).trans cur.fixed.bitBase,(reg3 _ (by decide)).trans vzero,
    (reg3 _ (by decide)).trans vquot,c0,c1,qdata_keep sp bounds.1 finalFrame cur.data,qprefix_wire bounds frame3 vpfx,
    saltWord,outT,covers_more span moreT,spanT⟩
#print axioms start_salt
end ShrincsGolfCandidate.Caps2833.WirePack
end
