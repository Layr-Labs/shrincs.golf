import ShrincsGolfCandidate.Caps2833.WirePackProof.Put0
import ShrincsGolfCandidate.Caps2833.WirePackNodeSuffix
import ShrincsGolfCandidate.Caps2833.WireDecodeFrame
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body00

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
structure Writer where
  config : Config
  write : MachineState → MachineState
  select : MachineState → MachineState
  shorten : MachineState → MachineState
def controller : Fin 7 → Writer
  | 0 => ⟨P0.shape,P0.write,P0.select,P0.shorten⟩
  | 1 => ⟨P1.shape,P1.write,P1.select,P1.shorten⟩
  | 2 => ⟨P2.shape,P2.write,P2.select,P2.shorten⟩
  | 3 => ⟨P3.shape,P3.write,P3.select,P3.shorten⟩
  | 4 => ⟨P4.shape,P4.write,P4.select,P4.shorten⟩
  | 5 => ⟨P5.shape,P5.write,P5.select,P5.shorten⟩
  | _ => ⟨P6.shape,P6.write,P6.select,P6.shorten⟩

theorem effects (id : Fin 7) (s : MachineState) :
    let k:=controller id
    let v:=k.config
    let t:=k.write s
    t.getReg v.pos=s.getReg v.take+s.getReg v.pos ∧ t.getReg v.bits=v.newBits s ∧
       t.getReg v.value=v.newValue s ∧ (∀q,t.getMem q=(v.stored s).getMem q) ∧
       t.pc=(if v.newBits s == 0#64 then v.exit else v.entry+48) := by
  fin_cases id
  · exact P0.effect s
  · exact P1.effect s
  · exact P2.effect s
  · exact P3.effect s
  · exact P4.effect s
  · exact P5.effect s
  · exact P6.effect s

theorem steps (id : Fin 7) (s : MachineState) (p : s.pc=(controller id).config.entry)
    (ok : accessValid ((controller id).config.address s) 1=true) :
    Steps signImage s 12 12 ((controller id).write s) := by
  fin_cases id
  · exact P0.run s p ok
  · exact P1.run s p ok
  · exact P2.run s p ok
  · exact P3.run s p ok
  · exact P4.run s p ok
  · exact P5.run s p ok
  · exact P6.run s p ok

theorem branches (id : Fin 7) (s : MachineState) :
    let k:=controller id
    let v:=k.config
    let q:=k.select s
    let off:=s.getReg v.pos &&& 7
    let avail:=s.getReg v.eight-off
    q.getReg v.offset=off ∧ q.getReg v.take=avail ∧
      q.pc=(if avail.ult (s.getReg v.bits) then v.entry else v.entry+60) ∧
      (∀a,q.getMem a=s.getMem a) := by
  fin_cases id
  · exact P0.select_effect s
  · exact P1.select_effect s
  · exact P2.select_effect s
  · exact P3.select_effect s
  · exact P4.select_effect s
  · exact P5.select_effect s
  · exact P6.select_effect s

theorem controllers (id : Fin 7) (s : MachineState) :
    let k:=controller id
    let v:=k.config
    (s.pc=v.entry+48 → Steps signImage s 3 3 (k.select s)) ∧
    (s.pc=v.entry+60 → Steps signImage s 2 2 (k.shorten s)) ∧
    (k.shorten s).getReg v.take=s.getReg v.bits ∧ (k.shorten s).pc=v.entry ∧
    (∀q,(k.shorten s).getMem q=s.getMem q) := by
  fin_cases id
  · exact ⟨P0.select_run s,P0.shorten_run s,P0.shorten_effect s⟩
  · exact ⟨P1.select_run s,P1.shorten_run s,P1.shorten_effect s⟩
  · exact ⟨P2.select_run s,P2.shorten_run s,P2.shorten_effect s⟩
  · exact ⟨P3.select_run s,P3.shorten_run s,P3.shorten_effect s⟩
  · exact ⟨P4.select_run s,P4.shorten_run s,P4.shorten_effect s⟩
  · exact ⟨P5.select_run s,P5.shorten_run s,P5.shorten_effect s⟩
  · exact ⟨P6.select_run s,P6.shorten_run s,P6.shorten_effect s⟩

theorem frames (id : Fin 7) (s : MachineState) :
    let k:=controller id
    let v:=k.config
    RegsPreserved v.changes s (k.write s) ∧
      RegsPreserved [v.take,v.offset] s (k.select s) ∧ RegsPreserved [v.take] s (k.shorten s) := by
  fin_cases id
  · exact ⟨P0.regs s,P0.select_regs s,P0.shorten_regs s⟩
  · exact ⟨P1.regs s,P1.select_regs s,P1.shorten_regs s⟩
  · exact ⟨P2.regs s,P2.select_regs s,P2.shorten_regs s⟩
  · exact ⟨P3.regs s,P3.select_regs s,P3.shorten_regs s⟩
  · exact ⟨P4.regs s,P4.select_regs s,P4.shorten_regs s⟩
  · exact ⟨P5.regs s,P5.select_regs s,P5.shorten_regs s⟩
  · exact ⟨P6.regs s,P6.select_regs s,P6.shorten_regs s⟩

theorem separate (id : Fin 7) :
    let v:=(controller id).config
    v.ones ∉ v.changes ∧ v.eight ∉ v.changes ∧ v.take ≠ v.offset ∧
      (∀ r ∈ [v.pos,v.bits,v.value,v.ones,v.eight], r ∉ [v.take,v.offset]) := by
  fin_cases id <;> decide
#print axioms effects
#print axioms controllers
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem signedSmall (x : BitVec 32) (bound : x.toNat<2^31) :
    (x.signExtend 64).toNat=x.toNat := by
  have H : x.msb=false := by rw [BitVec.msb_eq_decide];simp;exact bound
  rw [BitVec.signExtend_eq_setWidth_of_msb_false H,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega : x.toNat<2^64)]

private theorem truncateNat (n : Nat) (bound : n<2^64) :
    (BitVec.ofNat 64 n).truncate 32=BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem pos_address (v : Config) (s : MachineState) (pos : Nat)
    (bound : pos<22664) (reg : s.getReg v.pos=BitVec.ofNat 64 pos) :
    v.address s=wireAddress (index pos bound) := by
  unfold Config.address
  rw [reg]
  have reduced : BinOp.eval (.w .srl) (BitVec.ofNat 64 pos) 3=BitVec.ofNat 64 (pos/8) := by
    simp only [BinOp.eval,wordResult,truncateNat pos (by omega)]
    change (((BitVec.ofNat 32 pos) >>> 3).signExtend 64)=_
    apply BitVec.eq_of_toNat_eq
    have H : ((BitVec.ofNat 32 pos) >>> 3).toNat=pos/8 := by
      simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow];omega
    rw [signedSmall _ (by omega),H,BitVec.toNat_ofNat];omega
  rw [reduced]
  change BitVec.ofNat 64 (pos/8)+80#64=BitVec.ofNat 64 (80+pos/8)
  rw [Nat.add_comm];exact (BitVec.ofNat_add ..).symm

theorem new_bits (v : Config) (s : MachineState) (len n : Nat)
    (bound : len≤64) (fits : n≤len) (bits : s.getReg v.bits=BitVec.ofNat 64 len)
    (count : s.getReg v.take=BitVec.ofNat 64 n) :
    v.newBits s=BitVec.ofNat 64 (len-n) := by
  unfold Config.newBits
  rw [bits,count]
  simp only [BinOp.eval,wordResult,truncateNat len (by omega),truncateNat n (by omega)]
  change ((BitVec.ofNat 32 len-BitVec.ofNat 32 n).signExtend 64)=_
  have val : (BitVec.ofNat 32 len-BitVec.ofNat 32 n).toNat=len-n := by
    rw [BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_ofNat];omega
    · apply BitVec.le_def.mpr;simp only [BitVec.toNat_ofNat];omega
  apply BitVec.eq_of_toNat_eq
  rw [signedSmall _ (by omega),val,BitVec.toNat_ofNat];omega

theorem take_mask (v : Config) (s : MachineState) (n : Nat) (room : n≤8)
    (ones : s.getReg v.ones=0xffffffffffffffff#64) (count : s.getReg v.take=BitVec.ofNat 64 n) :
    v.takeMask s=BitVec.ofNat 64 (2^n-1) := by
  unfold Config.takeMask
  rw [ones,count]
  interval_cases n <;> decide +kernel

private theorem narrow_shift (b : Bool) (x : Word) (j : Fin 8) :
    (BinOp.eval (if b then (.w .sll) else .sll) x (BitVec.ofNat 64 j.val)).truncate 8 =
      x.truncate 8 <<< j.val := by
  cases b <;> fin_cases j <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    interval_cases i <;> simp [BinOp.eval,wordResult,BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend,
      BitVec.getLsbD_shiftLeft,BitVec.getElem_setWidth,BitVec.getElem_signExtend,BitVec.getElem_shiftLeft]

theorem part_exact (v : Config) (s : MachineState) (pos n : Nat) (room : n≤8)
    (ones : s.getReg v.ones=0xffffffffffffffff#64) (count : s.getReg v.take=BitVec.ofNat 64 n)
    (off : s.getReg v.offset=BitVec.ofNat 64 (pos%8)) :
    (v.emission s).truncate 8=part (s.getReg v.value) pos n := by
  unfold Config.emission Config.shiftOp
  rw [off,take_mask v s n room ones count,narrow_shift v.wordData _ ⟨pos%8,Nat.mod_lt _ (by decide)⟩]
  congr 1
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp [lowMask,BitVec.getLsbD_setWidth,hi]

theorem reg_offset (n : Nat) (bound : n<22664) :
    (BitVec.ofNat 64 n &&& 7#64)=BitVec.ofNat 64 (n%8) := by
  apply BitVec.eq_of_toNat_eq
  change BitVec.toNat (BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2^3-1))=_
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^64)]
  change n &&& (2^3-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat]
  omega

#print axioms part_exact
#print axioms pos_address
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePackProof.Block WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem to_part (s : MachineState) (i : Fin 136) (idx : s.getReg .x10=.ofNat 64 i.val) :
    parityData s = part (s.getReg .x21) (19760+i.val) 1 := by
  have I:=i.isLt
  have off : ((s.getReg .x10 &&& 7).toNat%64)=(19760+i.val)%8 := by
    rw [idx]
    change ((BitVec.ofNat 64 i.val &&& 7#64).toNat%64)=(19760+i.val)%8
    rw [reg_offset _ (by omega : i.val<22664)]
    simp only [BitVec.toNat_ofNat];omega
  unfold parityData part
  rw [off]
  change ((s.getReg .x21 &&& 1#64) <<< ((19760+i.val)%8)).truncate 8 =
      ((s.getReg .x21).truncate 8 &&& 1#8) <<< ((19760+i.val)%8)
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,hk,decide_true,Bool.true_and]
  by_cases lo : k<(19760+i.val)%8
  · simp [lo]
  · have Z : k-(19760+i.val)%8<8 := by omega
    have same : (1#64).getLsbD (k-(19760+i.val)%8)=(1#8).getLsbD (k-(19760+i.val)%8) := by
      interval_cases k-(19760+i.val)%8 <;> decide
    simp [Z,show k<64 by omega,same]

theorem parity_field (r : Bool) (m : Material) (valid : Valid r m) (i : Fin 136) (s : MachineState)
    (idx : s.getReg .x10=.ofNat 64 i.val) (base : s.getReg .x30=19760#64)
    (high : s.getReg .x21=.ofNat 64 (atN m.nodes i.val/nodeBase))
    (msk : Mask) (output : emitted s (encode r m) msk) (pc : s.pc=0x27dc#64) :
    ∃ ms, Steps signImage s 9 9 (parityState s) ∧ (parityState s).pc=0x2688#64 ∧
       emitted (parityState s) (encode r m) ms ∧ includesMask msk ms ∧ covers ms (19760+i.val) 1 ∧
       RegsPreserved [.x8,.x13,.x14,.x22] s (parityState s) ∧ MemEqOutside [(80,2920)] s (parityState s) := by
  let pos:=19760+i.val
  have I:=i.isLt
  have room : pos<22664 := by dsimp [pos];omega
  let j:=index pos room
  have addr:=parity_index s i idx base
  have jj : j=⟨2470+i.val/8,by omega⟩ := Fin.ext (by change (19760+i.val)/8=2470+i.val/8;omega)
  rw [←jj] at addr
  have src : supplies (s.getReg .x21) (encode r m) pos 1 := by
    apply supplies_of_slice
    rw [high,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 1≤64))]
    exact node_parity valid i
  have fits : 1+pos%8≤8 := by omega
  have data:=(to_part s i idx).trans (part_matches _ _ pos 1 1 src room (by decide) fits)
  have ok : accessValid (parityAddress s) 1=true := by
    rw [addr];simp [wireAddress,index,j,accessValid,rangeValid,MEMORY_BYTES];omega
  refine ⟨markByte msk j (byteMask pos 1),parity_steps s pc ok,parity_pc s,
    parity_commit s _ _ j _ output addr data,mark_extends msk j _,mark_covers msk pos 1 room fits,?_,?_⟩
  · intro reg h;cases reg <;> first | rfl | exact False.elim (h (by decide))
  · intro q outside
    change (s.setByte (parityAddress s) _).getMem q=s.getMem q
    apply getMem_setByte_ne
    rw [addr];intro eq
    have E:=congrArg BitVec.toNat eq
    simp only [wireAddress,index,j,alignToDword_toNat,BitVec.toNat_ofNat] at E
    have O:=outside (80,2920) (by simp)
    dsimp only at O;omega
#print axioms parity_field
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option exponentiation.threshold 24000

theorem quotient_words (s : MachineState) (r : Bool) (m : Material) (i : Fin 4)
    (valid : Valid r m) (out : outputAt s r m) :
    supplies (s.getMem (.ofNat 64 (0x11000+2976+16*(3-i.val)))) (encode r m) (19264+96*i.val) 64 ∧
    supplies (s.getMem (.ofNat 64 (0x11000+2984+16*(3-i.val)))) (encode r m) (19328+96*i.val) 32 := by
  let raw:=encode r m
  let pos:=19264+96*i.val
  have main:=quotient_slice valid i
  change raw.toNat/2^pos%2^96=(m.quotients i)%2^96 at main
  have L:=subslice raw.toNat pos 96 0 64 (by decide)
  have H:=subslice raw.toNat pos 96 64 32 (by decide)
  rw [main] at L H
  simp only [Nat.pow_zero,Nat.div_one,Nat.add_zero] at L
  obtain ⟨x,y,_⟩:=out.2 i
  simp only [atWord] at x y
  constructor
  · apply supplies_of_slice;rw [x]
    refine L.symm.trans ?_
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 64≤96)),BitVec.toNat_ofNat,Nat.mod_mod]
  · apply supplies_of_slice;rw [y,show 19328+96*i.val=pos+64 by dsimp [pos];omega]
    refine H.symm.trans ?_
    change ((m.quotients i)%(2^64*2^32))/2^64%2^32=_
    rw [Nat.mod_mul_right_div_self,Nat.mod_mod,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 32≤64))]
#print axioms quotient_words
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure QConst (r : Bool) (sp : Word) (s : MachineState) : Prop where
  stack : s.getReg .x2=sp
  route : s.getReg .x9=.ofNat 64 (routeN r)
  bitBase : s.getReg .x10=19264#64
  base : s.getReg .x13=0x12000#64
  fields : s.getReg .x14=0x11ba0#64
  stride : s.getReg .x15=96#64
  eight : s.getReg .x16=8#64
  ones : s.getReg .x17=0xffffffffffffffff#64
  qs : s.getReg .x6=sp+132#64
  rs : s.getReg .x7=sp+116#64
  count : s.getReg .x28=4#64

theorem quot_setup (s : MachineState) (p : s.pc = 0x2800#64) (r : Bool)
    (route : s.getReg .x9=.ofNat 64 (routeN r)) :
    let a:=b2800 s
    Steps signImage s 12 12 a ∧ a.pc=0x2884#64 ∧ a.getReg .x12=0#64 ∧
       QConst r (s.getReg .x2) a ∧ a.getReg .x3=s.getReg .x3 ∧ a.getReg .x4=s.getReg .x4 ∧
       ∀q,a.getMem q=s.getMem q := by
  refine ⟨b2800_steps s p (by trivial),rfl,rfl,?_,rfl,rfl,fun _=>rfl⟩
  constructor <;> first | rfl | exact route

def reverseWord (x : Word) := (((x <<< 32) >>> 32) ^^^ 3#64)
private theorem index_math : ∀ i : Fin 4,
    let j:=reverseWord (.ofNat 64 i.val)
    let mul:= (BitVec.ofNat 64 i.val)*96#64
    j=.ofNat 64 (3-i.val) ∧ ((j <<< 4)+0x11ba0#64)=.ofNat 64 (0x11000+2976+16*(3-i.val)) ∧
    ((j <<< 4)+0x11ba0#64+8#64)=.ofNat 64 (0x11000+2984+16*(3-i.val)) ∧
    mul=.ofNat 64 (96*i.val) ∧ mul+19264#64=.ofNat 64 (19264+96*i.val) := by decide +kernel

theorem quotient_load (s : MachineState) (r : Bool) (sp : Word) (i : Fin 4)
    (pc : s.pc=0x2884#64) (idx : s.getReg .x12=.ofNat 64 i.val) (con : QConst r sp s) :
    let t:=b2884 s
    Steps signImage s 11 14 t ∧ t.pc=0x28e0#64 ∧
      t.getReg .x30=s.getMem (.ofNat 64 (0x11000+2976+16*(3-i.val))) ∧
      t.getReg .x5=s.getMem (.ofNat 64 (0x11000+2984+16*(3-i.val))) ∧
      t.getReg .x11=.ofNat 64 (3-i.val) ∧ t.getReg .x29=.ofNat 64 (96*i.val) ∧
      t.getReg .x31=.ofNat 64 (19264+96*i.val) ∧ t.getReg .x18=64#64 ∧
      RegsPreserved [.x5,.x11,.x18,.x29,.x30,.x31] s t ∧ ∀q,t.getMem q=s.getMem q := by
  have ⟨rev,lo,hi,mul,added⟩:=index_math i
  let addr:=(reverseWord (s.getReg .x12) <<< 4)+s.getReg .x14
  have L : addr=.ofNat 64 (0x11000+2976+16*(3-i.val)) := by dsimp only [addr];rw [idx,con.fields];exact lo
  have H : addr+8#64=.ofNat 64 (0x11000+2984+16*(3-i.val)) := by dsimp only [addr];rw [idx,con.fields];exact hi
  have I:=i.isLt
  have vl : accessValid addr 8=true := by rw [L];simp [accessValid,rangeValid,MEMORY_BYTES];omega
  have vh : accessValid (addr+8#64) 8=true := by rw [H];simp [accessValid,rangeValid,MEMORY_BYTES];omega
  refine ⟨b2884_steps s pc ?_,rfl,?_,?_,?_,?_,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.obligs,b2884Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    first | exact ⟨vl,vh⟩ | exact ⟨vh,vl⟩ | simpa [addr,reverseWord] using And.intro vl vh
  · change s.getMem addr=_;rw [L]
  · change s.getMem (addr+8#64)=_;rw [H]
  · change reverseWord (s.getReg .x12)=_;rw [idx,rev]
  · change s.getReg .x12*s.getReg .x15=_;rw [idx,con.stride,mul]
  · change s.getReg .x12*s.getReg .x15+s.getReg .x10=_
    rw [idx,con.stride,con.bitBase];exact added
  · intro reg h;cases reg <;> first | rfl | exact False.elim (h (by decide))
#print axioms quot_setup
#print axioms quotient_load
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem new_supply (v : Config) (s : MachineState) (raw : Raw) (pos len n : Nat)
    (room : len ≤ if v.wordData then 32 else 64) (small : n≤8) (fits : n≤len)
    (x : supplies (s.getReg v.value) raw pos len) (cnt : s.getReg v.take=BitVec.ofNat 64 n) :
    supplies (v.newValue s) raw (pos+n) (len-n) := by
  intro j hj
  have P := x (n+j) (by omega)
  simp only [Nat.add_assoc]
  rw [←P]
  unfold Config.newValue Config.shiftOp
  rw [cnt]
  cases word : v.wordData
  · have H : len≤64 := by simpa [word] using room
    have N : n % 2^64 % 64=n := by omega
    change ((s.getReg v.value) >>> ((BitVec.ofNat 64 n).toNat%64)).getLsbD j=_
    rw [BitVec.toNat_ofNat,N]
    simp [BitVec.getLsbD_ushiftRight,show j<64 by omega,Nat.add_comm]
  · have H : len≤32 := by simpa [word] using room
    have A : ((BitVec.ofNat 64 n).truncate 32).toNat%32=n := by
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
    change (((s.getReg v.value).truncate 32 >>> (((BitVec.ofNat 64 n).truncate 32).toNat%32)).signExtend 64).getLsbD j=_
    rw [A]
    have J : j<32 := by omega
    have K : j+n<32 := by omega
    simp [BitVec.getLsbD_signExtend,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,
      BitVec.getElem_signExtend,BitVec.getElem_setWidth,J,K,show j<64 by omega,show n+j<32 by omega,Nat.add_comm]

def take (pos len : Nat) := min (8-pos%8) len
def credits (pos len : Nat) := if len=0 then 0 else (pos%8+len+7)/8

theorem take_bounds (pos len : Nat) (positive : 0<len) :
    0<take pos len ∧ take pos len≤len ∧ take pos len+pos%8≤8 ∧
    credits (pos+take pos len) (len-take pos len)+1=credits pos len := by
  unfold take credits
  by_cases small : len≤8-pos%8
  · rw [Nat.min_eq_right small];simp only [Nat.sub_self,if_true,Nat.zero_add,if_neg (by omega : len≠0)];omega
  · rw [Nat.min_eq_left (by omega)]
    have mod : (pos+(8-pos%8))%8=0 := by omega
    rw [mod,if_neg (by omega : len-(8-pos%8)≠0),if_neg (by omega : len≠0)]
    omega

#print axioms new_supply
#print axioms take_bounds
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Selected (v : Config) (s u : MachineState) (pos len : Nat) : Prop where
  pc : u.pc=v.entry
  offset : u.getReg v.offset=BitVec.ofNat 64 (pos%8)
  amount : u.getReg v.take=BitVec.ofNat 64 (take pos len)
  regs : RegsPreserved [v.take,v.offset] s u
  memory : ∀q,u.getMem q=s.getMem q

theorem select (id : Fin 7) (s : MachineState) (pos len : Nat) (bound : pos<22664) (short : len≤64)
    (pc : s.pc=(controller id).config.entry+48) (idx : s.getReg (controller id).config.pos=BitVec.ofNat 64 pos)
    (remaining : s.getReg (controller id).config.bits=BitVec.ofNat 64 len)
    (eight : s.getReg (controller id).config.eight=8#64) :
    ∃ t k,Steps signImage s k k t ∧ k≤5 ∧ Selected (controller id).config s t pos len := by
  let c:=controller id
  let v:=c.config
  let u:=c.select s
  obtain ⟨sel,_,_⟩:=controllers id s
  have step:=sel pc
  obtain ⟨off,amount,dest,mem⟩:=branches id s
  have regs:=(frames id s).2.1
  have off' : s.getReg v.pos &&& 7 = BitVec.ofNat 64 (pos%8) := by
    rw [show s.getReg v.pos=BitVec.ofNat 64 pos from idx]
    exact reg_offset _ bound
  have a : s.getReg v.eight-(s.getReg v.pos &&& 7)=BitVec.ofNat 64 (8-pos%8) := by
    rw [off',show s.getReg v.eight=8#64 from eight]
    bv_omega
  have cmp : ((BitVec.ofNat 64 (8-pos%8)).ult (BitVec.ofNat 64 len)=true) ↔ 8-pos%8<len := by
    change decide ((BitVec.ofNat 64 (8-pos%8)).toNat<(BitVec.ofNat 64 len).toNat)=true ↔ _
    simp only [decide_eq_true_eq,BitVec.toNat_ofNat];omega
  change u.pc=(if (s.getReg v.eight-(s.getReg v.pos &&& 7)).ult (s.getReg v.bits) then v.entry else v.entry+60) at dest
  rw [a,show s.getReg v.bits=BitVec.ofNat 64 len from remaining] at dest
  have aligned := off.trans off'
  have taken := amount.trans a
  by_cases less : 8-pos%8<len
  · rw [if_pos (cmp.mpr less)] at dest
    exact ⟨u,3,step,by decide,⟨dest,aligned,by simpa [take,Nat.min_eq_left less.le] using taken,regs,mem⟩⟩
  · rw [if_neg (fun h=>less (cmp.mp h))] at dest
    let t:=c.shorten u
    obtain ⟨_,shortenStep,takeReg,shortPC,preserved⟩:=controllers id u
    have e:=shortenStep dest
    have keep:=(frames id u).2.2
    have ⟨_,_,different,apart⟩:=separate id
    have o : v.offset∉[v.take] := by simp only [List.mem_singleton];exact Ne.symm different
    have b : v.bits∉[v.take,v.offset] := apart _ (by simp [v,c])
    refine ⟨t,5,step.trans e,by decide,⟨shortPC,(keep _ o).trans aligned,?_,?_,?_⟩⟩
    · rw [takeReg,regs _ b,remaining,take,Nat.min_eq_right (by omega)]
    · intro reg h
      have singleton : reg∉[v.take] := fun hp=>h (by rcases List.mem_singleton.mp hp with rfl; exact List.mem_cons_self) 
      exact (keep reg singleton).trans (regs reg h)
    · intro q;exact (preserved q).trans (mem q)

#print axioms select
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire F5Caps2833.Wire.RV
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Cursor (v : Config) (raw : Raw) (mask : Mask) (pos len : Nat) (s : MachineState) : Prop where
  pc : s.pc = (if len=0 then v.exit else v.entry+48)
  position : s.getReg v.pos=BitVec.ofNat 64 pos
  length : s.getReg v.bits=BitVec.ofNat 64 len
  payload : supplies (s.getReg v.value) raw pos len
  ones : s.getReg v.ones=0xffffffffffffffff#64
  eight : s.getReg v.eight=8#64
  output : emitted s raw mask

private theorem congrByte (s t : MachineState) (eq : ∀q,t.getMem q=s.getMem q) (q : Word) :
    t.getByte q=s.getByte q := by unfold MachineState.getByte;rw [eq]

private theorem stored_byte (s : MachineState) (v : Config) (q : Word) :
    (v.stored s).getByte q=(s.setByte (v.address s)
      (s.getByte (v.address s) ||| (v.emission s).truncate 8)).getByte q := by
  have E (b : BitVec 8) (w : Word) :
      ((b.zeroExtend 64 ||| w).truncate 8)=(b ||| w.truncate 8) := by
    apply BitVec.eq_of_getLsbD_eq;intro i hi;simp [hi]
  unfold Config.stored;rw [E]

private theorem valid_src (pos : Nat) (bound : pos<22664) :
    accessValid (wireAddress (index pos bound)) 1=true := by
  simp [wireAddress,index,accessValid,rangeValid,MEMORY_BYTES];omega

private theorem wire_store (s : MachineState) (v : Config) (pos : Nat) (bound : pos<22664)
    (addr : v.address s=wireAddress (index pos bound)) : MemEqOutside [(80,2920)] s (v.stored s) := by
  intro q out
  apply getMem_setByte_ne
  rw [addr];intro eq
  have H:=congrArg BitVec.toNat eq
  simp only [wireAddress,index,alignToDword_toNat,BitVec.toNat_ofNat] at H
  have O:=out (80,2920) (by simp)
  dsimp only at O
  omega

theorem iteration (id : Fin 7) (s : MachineState) (raw : Raw) (m : Mask) (pos len : Nat)
    (positive : 0<len) (bound : pos+len≤22664) (short : len ≤ (if (controller id).config.wordData then 32 else 64))
    (cur : Cursor (controller id).config raw m pos len s) :
    let n:=take pos len
    let j:=index pos (by omega)
    let m':=markByte m j (byteMask pos n)
    ∃ t k,Steps signImage s k k t ∧ k≤17 ∧ Cursor (controller id).config raw m' (pos+n) (len-n) t ∧
         RegsPreserved (controller id).config.changes s t ∧ MemEqOutside [(80,2920)] s t := by
  let c:=controller id
  let v:=c.config
  let n:=take pos len
  have small : len≤64 := by split at short <;> omega
  have room : pos<22664 := by omega
  have ⟨stepPos,stepLen,stepByte,_⟩:=take_bounds pos len positive
  have width : n≤8 := by dsimp [n];omega
  obtain ⟨u,k,sel,cost,prep⟩:=select id s pos len room small (by simpa only [if_neg (by omega : len≠0)] using cur.pc)
    cur.position cur.length cur.eight
  have ⟨pOne,pEight,_,others⟩:=separate id
  have p := (prep.regs v.pos (others _ (by simp [v,c]))).trans cur.position
  have l := (prep.regs v.bits (others _ (by simp [v,c]))).trans cur.length
  have val := prep.regs v.value (others _ (by simp [v,c]))
  have one := (prep.regs v.ones (others _ (by simp [v,c]))).trans cur.ones
  have eight := (prep.regs v.eight (others _ (by simp [v,c]))).trans cur.eight
  have eqaddr:=pos_address v u pos room p
  have cmd:=steps id u prep.pc (eqaddr.symm ▸ valid_src pos room)
  let t:=c.write u
  obtain ⟨rp,rl,rv,mem,jump⟩:=effects id u
  have nextBits:=new_bits v u len n small stepLen l prep.amount
  have src : supplies (u.getReg v.value) raw pos len := val ▸ cur.payload
  have src' := new_supply v u raw pos len n short width stepLen src prep.amount
  have outputU : emitted u raw m := emitted_of_byte_frame cur.output (fun i=>congrByte s u prep.memory _)
  have getdata:=(part_exact v u pos n width one prep.amount prep.offset).trans
     (part_matches raw _ pos len n src room stepLen stepByte)
  let j:=index pos room
  have outputT : emitted t raw (markByte m j (byteMask pos n)) := by
    intro i
    rw [congrByte (v.stored u) t mem,stored_byte,eqaddr]
    exact emitted_or outputU j _ _ getdata i
  have regs:=(frames id u).1
  refine ⟨t,k+12,sel.trans cmd,by omega,⟨?_,?_,rl.trans nextBits,rv.symm ▸ src',
    (regs _ pOne).trans one,(regs _ pEight).trans eight,outputT⟩,?_,?_⟩
  · change t.pc = (if len-n=0 then v.exit else v.entry+48)
    change t.pc=(if v.newBits u == 0#64 then v.exit else v.entry+48) at jump
    rw [jump,nextBits]
    by_cases zero : len-n=0
    · simp [zero]
    · have nz : BitVec.ofNat 64 (len-n)≠0#64 := by
        intro e;have H:=congrArg BitVec.toNat e
        change (len-n)%2^64=0 at H
        omega
      simp [zero,nz]
  · rw [rp,prep.amount,p,Nat.add_comm pos n]
    exact (BitVec.ofNat_add ..).symm
  · intro reg h
    have H : reg∉[v.take,v.offset] := by
      intro e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl <;> exact h (by simp [Config.changes,v,c])
    exact (regs reg h).trans (prep.regs reg H)
  · intro q outside
    exact (mem q).trans (((wire_store u v pos room eqaddr) q outside).trans (prep.memory q))
#print axioms iteration
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire F5Caps2833.Wire.RV
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- Execution of one of the seven emitted bit-copy loops, including the final branch. -/
theorem run (id : Fin 7) (s : MachineState) (raw : Raw) (m : Mask) (pos len : Nat)
    (bound : pos+len≤22664) (short : len ≤ (if (controller id).config.wordData then 32 else 64))
    (cur : Cursor (controller id).config raw m pos len s) :
    ∃ t k m', Steps signImage s k k t ∧ k≤17*credits pos len ∧
        Cursor (controller id).config raw m' (pos+len) 0 t ∧ includesMask m m' ∧ covers m' pos len ∧
        RegsPreserved (controller id).config.changes s t ∧ MemEqOutside [(80,2920)] s t := by
  induction len using Nat.strong_induction_on generalizing s m pos with
  | h len ih =>
    by_cases zero : len=0
    · subst len
      refine ⟨s,0,m,Steps.refl _,Nat.zero_le _,by simpa using cur,fun _ e=>e,?_,fun _ _=>rfl,fun _ _=>rfl⟩
      intro i lo hi
      omega
    · have positive : 0<len := by omega
      let n:=take pos len
      let j:=index pos (by omega)
      let m1:=markByte m j (byteMask pos n)
      obtain ⟨pn,leN,byN,costN⟩:=take_bounds pos len positive
      change 0<n at pn
      change n≤len at leN
      change n+pos%8≤8 at byN
      change credits (pos+n) (len-n)+1=credits pos len at costN
      obtain ⟨u,k1,first,fee1,c1,r1,f1⟩:=iteration id s raw m pos len positive bound short cur
      have count : len-n<len := by omega
      obtain ⟨t,k2,m2,rest,fee2,c2,more,cov,r2,f2⟩:=ih (len-n) count u m1 (pos+n) (by omega) (by omega) c1
      have sum : pos+n+(len-n)=pos+len := by omega
      have countSum : n+(len-n)=len := by omega
      have already : covers m1 pos n := mark_covers m pos n (by omega) byN
      refine ⟨t,k1+k2,m2,first.trans rest,by omega,sum ▸ c2,
        fun k e=>more k (mark_extends m j _ k e),?_,fun k h=>(r2 k h).trans (r1 k h),
        fun q h=>(f2 q h).trans (f1 q h)⟩
      rw [←countSum]
      exact covers_join (covers_more already more) cov
#print axioms run
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev loadedNode (s : MachineState) := b2724 (b2720 (b271c s))

private theorem slot_valids (r : Bool) (i : Fin 172) :
    let a:=slot r i.val
    accessValid (.ofNat 64 a) 8=true ∧ accessValid (.ofNat 64 (a+14)) 2=true ∧
    accessValid (.ofNat 64 (a+16)) 8=true := by
  have H:=slot_regions r i
  have A:=slot_aligned r i
  simp only [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]
  rcases H with h|h|h <;> simp [MEMORY_BYTES] <;> omega

theorem node_load (r : Bool) (s : MachineState) (i : Fin 172) (adr : Addresses r i s) (idx : s.getReg .x10=.ofNat 64 i.val)
    (stride : s.getReg .x6=112#64) :
    Steps signImage s 9 12 (loadedNode s) ∧ (loadedNode s).pc=0x2770#64 ∧
      (loadedNode s).getReg .x24=s.getMem (.ofNat 64 (slot r i.val)) ∧
      (loadedNode s).getReg .x26=.ofNat 64 (112*i.val) ∧ (loadedNode s).getReg .x23=.ofNat 64 (112*i.val) ∧ (loadedNode s).getReg .x25=64#64 ∧
      (loadedNode s).getReg .x21=
        (s.getMem (.ofNat 64 (slot r i.val+16)) <<< shift r i.val) |||
        (s.getHalfword (.ofNat 64 (slot r i.val+14))).zeroExtend 64 ∧
      RegsPreserved [.x21,.x23,.x24,.x25,.x26] s (loadedNode s) ∧
      ∀q,(loadedNode s).getMem q=s.getMem q := by
  have ⟨lowOK,hiOK,qOK⟩:=slot_valids r i
  let a:=b271c s
  let b:=b2720 a
  have A:=b271c_steps s adr.pc (by simp [Result.obligs,b271cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,adr.extra,qOK])
  have joined : BitVec.ofNat 64 (slot r i.val+8)+6#64=.ofNat 64 (slot r i.val+14) := by
    change BitVec.ofNat 64 (slot r i.val+8)+BitVec.ofNat 64 6=.ofNat 64 (slot r i.val+14)
    rw [←BitVec.ofNat_add]
  have B:=b2720_steps a rfl (by change accessValid (s.getReg .x22+6#64) 2=true;rw [adr.hi,joined];exact hiOK)
  have C:=b2724_steps b (by rfl) (by
    have r21 : b.getReg .x21=s.getReg .x21 := rfl
    simp [Result.obligs,b2724Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r21,adr.lo,lowOK])
  have pos : s.getReg .x10*s.getReg .x6=BitVec.ofNat 64 (112*i.val) := by
    rw [idx,stride,Nat.mul_comm,BitVec.ofNat_mul]
  refine ⟨(A.trans B).trans C,rfl,?_,pos,pos,rfl,?_,?_,fun _=>rfl⟩
  · change s.getMem (s.getReg .x21)=_
    rw [adr.lo]
  · change ((s.getMem (s.getReg .x23)) <<< ((s.getReg .x24).toNat%64)) |||
          (s.getHalfword (s.getReg .x22+6#64)).zeroExtend 64=_
    have k : shift r i.val<64 := by rcases shift_values r i.val with h|h|h|h <;> omega
    rw [adr.extra,adr.bits,adr.hi,joined,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : shift r i.val<2^64),Nat.mod_eq_of_lt k]
  · intro reg h;cases reg <;> first | rfl | exact False.elim (h (by decide))
#print axioms node_load
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePackProof.Block WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem output_mem {s t : MachineState} {raw : Raw} {m : Mask} (prior : emitted s raw m)
    (mem : ∀q,t.getMem q=s.getMem q) : emitted t raw m := by
  apply emitted_of_byte_frame prior
  intro i;unfold MachineState.getByte;rw [mem]

def pairRegs : List Reg := [.x1,.x8,.x13,.x14,.x22,.x23,.x24,.x25,.x26,.x27]

theorem pair_writes (r : Bool) (i : Fin 172) (m : Material) (valid : Valid r m)
    (src s : MachineState) (data : outputAt src r m) (msk : Mask)
    (pc : s.pc=0x2770#64) (pos0 : s.getReg .x26=.ofNat 64 (112*i.val))
    (pos1 : s.getReg .x23=.ofNat 64 (112*i.val)) (len0 : s.getReg .x25=64#64)
    (x : s.getReg .x24=src.getMem (.ofNat 64 (slot r i.val)))
    (y : s.getReg .x22=.ofNat 64 (slot r i.val+8))
    (memory : s.getMem (.ofNat 64 (slot r i.val+8))=src.getMem (.ofNat 64 (slot r i.val+8)))
    (one : s.getReg .x28=0xffffffffffffffff#64) (eight : s.getReg .x7=8#64)
    (output : emitted s (encode r m) msk) :
    ∃ t k m', Steps signImage s k k t ∧ k≤242 ∧ t.pc=0x27d8#64 ∧ emitted t (encode r m) m' ∧
      includesMask msk m' ∧ covers m' (112*i.val) 112 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside [(80,2920)] s t := by
  have I:=i.isLt
  have ⟨lx,ly⟩:=node_words src r m i valid data
  have cur : Cursor (controller 0).config (encode r m) msk (112*i.val) 64 s :=
    ⟨pc,pos0,len0,x.symm ▸ lx,one,eight,output⟩
  obtain ⟨a,k,m1,run1,time1,c1,more1,cov1,r1,f1⟩:=run 0 s (encode r m) msk _ 64 (by omega) (by decide) cur
  have P : a.pc=0x2784#64 := c1.pc
  have Y : a.getReg .x22=.ofNat 64 (slot r i.val+8) := (r1 _ (by decide)).trans y
  have vY : accessValid (a.getReg .x22) 8=true := by
    rw [Y]
    have A:=slot_aligned r i
    rcases slot_regions r i with J|J|J <;>
      simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat] <;> omega
  have H:=b2784_steps a P (by simp [Result.obligs,b2784Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vY])
  let b:=b2784 a
  have W : b.getReg .x22=src.getMem (.ofNat 64 (slot r i.val+8)) := by
    change a.getMem (a.getReg .x22)=_
    rw [Y,f1,memory]
    intro rng hr;rcases List.mem_singleton.mp hr with rfl
    right;dsimp only
    rcases slot_regions r i with J|J|J <;> simp only [BitVec.toNat_ofNat] <;> omega
  have pos : b.getReg .x23=.ofNat 64 (112*i.val+64) := by
    change a.getReg .x23+64#64=_
    rw [r1 _ (by decide : Reg.x23 ∉ (controller 0).config.changes),pos1,BitVec.ofNat_add]
  have cur2 : Cursor (controller 1).config (encode r m) m1 (112*i.val+64) 48 b :=
    ⟨rfl,pos,rfl,W.symm ▸ ly,(r1 _ (by decide)).trans one,(r1 _ (by decide)).trans eight,
      output_mem c1.output (fun _=>rfl)⟩
  obtain ⟨t,l,m2,run2,time2,c2,more2,cov2,r2,f2⟩:=run 1 b (encode r m) m1 _ 48 (by omega) (by decide) cur2
  have costA : credits (112*i.val) 64=8 := by unfold credits;simp;omega
  have costB : credits (112*i.val+64) 48=6 := by unfold credits;simp;omega
  rw [costA] at time1;rw [costB] at time2
  refine ⟨t,k+4+l,m2,(run1.trans H).trans run2,by omega,c2.pc,c2.output,
      fun i h=>more2 i (more1 i h),covers_join (covers_more cov1 more2) cov2,?_,?_⟩
  · intro reg h
    have left : reg ∉ (controller 0).config.changes := fun e=>h ((by decide : ∀r : Reg,r∈(controller 0).config.changes → r∈pairRegs) reg e)
    have right : reg ∉ (controller 1).config.changes := fun e=>h ((by decide : ∀r : Reg,r∈(controller 1).config.changes → r∈pairRegs) reg e)
    have stay : b.getReg reg=a.getReg reg := by cases reg <;> first | rfl | exact False.elim (h (by decide))
    exact (r2 reg right).trans (stay.trans (r1 reg left))
  · intro q oq
    exact (f2 q oq).trans (f1 q oq)
#print axioms pair_writes
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePackProof.Block WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

theorem node_gate (s : MachineState) (r : Bool) (m : Material) (msk : Mask) (i : Fin 172)
    (pc : s.pc=0x27d8#64) (idx : s.getReg .x10=.ofNat 64 i.val) (splitReg : s.getReg .x29=135#64)
    (base : s.getReg .x30=19760#64) (valid : Valid r m) (high : s.getReg .x21=.ofNat 64 (m.nodes i/nodeBase))
    (prior : emitted s (encode r m) msk) (cov : covers msk 19760 (min i.val 136)) :
    ∃ t k m', Steps signImage s k k t ∧ k≤10 ∧ t.pc=0x2688#64 ∧ emitted t (encode r m) m' ∧
       includesMask msk m' ∧ covers m' 19760 (min (i.val+1) 136) ∧
       RegsPreserved [.x8,.x13,.x14,.x22] s t ∧ MemEqOutside [(80,2920)] s t := by
  let a:=b27d8 s
  have E:=b27d8_steps s pc (by trivial)
  have jump : a.pc=(if (s.getReg .x29).ult (s.getReg .x10) then 0x2688#64 else 0x27dc#64) := rfl
  have J : ((135#64).ult (.ofNat 64 i.val)=true) ↔ 136 ≤ i.val := by
    have I:= i.isLt
    change decide ((135#64).toNat < (BitVec.ofNat 64 i.val).toNat)=true ↔ (136:Nat) ≤ i.val
    simp only [decide_eq_true_eq,BitVec.toNat_ofNat];change ((135:Nat) < i.val%2^64) ↔ _;omega
  rw [idx,splitReg] at jump
  have keep (q : Reg) : a.getReg q=s.getReg q := by cases q <;> rfl
  by_cases lo : i.val<136
  · rw [if_neg (fun h=>by have B:=J.mp h;omega)] at jump
    let j : Fin 136:=⟨i.val,lo⟩
    have H : a.getReg .x21=.ofNat 64 (atN m.nodes j.val/nodeBase) := by
      change s.getReg .x21 = .ofNat 64 (atN m.nodes i.val/nodeBase)
      simpa only [atN,dif_pos i.isLt] using high
    obtain ⟨m2,run,p,out,more,bit,regs,frame⟩:=parity_field r m valid j a idx base H msk (output_mem prior (fun _=>rfl)) jump
    have old : covers msk 19760 i.val := by simpa [Nat.min_eq_left lo.le] using cov
    have fresh:=covers_join (covers_more old more) bit
    exact ⟨_,10,m2,E.trans run,by decide,p,out,more,by simpa only [Nat.min_eq_left (by omega : i.val+1≤136)] using fresh,fun q h=>(regs q h).trans (keep q),fun q h=>frame q h⟩
  · rw [if_pos (J.mpr (by omega))] at jump
    rw [Nat.min_eq_right (by omega : (136:Nat) ≤ i.val)] at cov
    refine ⟨a,1,msk,E,by decide,jump,output_mem prior (fun _=>rfl),fun _ h=>h,?_,fun q _=>keep q,fun _ _=>rfl⟩
    rw [Nat.min_eq_right (by omega : (136:Nat) ≤ i.val+1)]
    exact cov
#print axioms node_gate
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

def stageRegs : List Reg := [.x1,.x8,.x13,.x14,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

private theorem half_frame (s t : MachineState) (eq : ∀q,t.getMem q=s.getMem q) (q : Word) :
    t.getHalfword q=s.getHalfword q := by unfold MachineState.getHalfword;rw [eq]

theorem node_stage (s : MachineState) (r : Bool) (sp : Word) (i : Fin 172) (m : Material) (msk : Mask)
    (pc : s.pc=0x26a4#64) (idx : s.getReg .x10=.ofNat 64 i.val) (fixed : NodeConst r sp s)
    (v16 : accessValid (sp+16#64) 8=true) (v24 : accessValid (sp+24#64) 8=true)
    (valid : Valid r m) (data : outputAt s r m) (prior : emitted s (encode r m) msk) :
    ∃ t n c m', Steps signImage s n c t ∧ c≤272 ∧ t.pc=0x27d8#64 ∧
      t.getReg .x21=.ofNat 64 (m.nodes i/nodeBase) ∧ emitted t (encode r m) m' ∧
      includesMask msk m' ∧ covers m' (112*i.val) 112 ∧
      RegsPreserved stageRegs s t ∧ MemEqOutside [(80,2920)] s t := by
  obtain ⟨a,n,c,start,fee,adr,ra,ma⟩:=dispatch s r sp i pc idx fixed v16 v24
  let b:=loadedNode a
  obtain ⟨load,ready,x,pos0,pos1,length,digits,rb,mb⟩:=node_load r a i adr
    ((ra _ (by decide)).trans idx) ((ra _ (by decide)).trans fixed.bits)
  have both (q : Word) : b.getMem q=s.getMem q := (mb q).trans (ma q)
  have y:=rb .x22 (by decide)
  have hi : b.getReg .x21=.ofNat 64 (m.nodes i/nodeBase) := by
    rw [digits,ma,half_frame s a ma]
    exact coarse_node r m valid i s data
  have B : emitted b (encode r m) msk := output_mem prior both
  obtain ⟨t,k,m2,steps,cheap,p,done',more,cov,rc,mc⟩:=pair_writes r i m valid s b data msk ready
    pos0 pos1 length (x.trans (ma _)) (y.trans adr.hi) (both _)
    ((rb _ (by decide)).trans ((ra _ (by decide)).trans fixed.ones))
    ((rb _ (by decide)).trans ((ra _ (by decide)).trans fixed.eight)) B
  refine ⟨t,n+9+k,c+12+k,m2,(start.trans load).trans steps,by omega,p,(rc _ (by decide)).trans hi,done',more,cov,?_,
    fun q o=>(mc q o).trans (both q)⟩
  · intro reg h
    have H (a : List Reg) (incls : ∀r : Reg, r∈a → r∈stageRegs) : reg∉a := fun z=>h (incls reg z)
    exact (rc reg (H _ (by decide))).trans ((rb reg (H _ (by decide))).trans (ra reg (H _ (by decide))))
#print axioms node_stage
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

def qWriteRegs : List Reg := [.x5,.x8,.x11,.x18,.x19,.x20,.x21,.x22,.x29,.x30,.x31]

theorem quotient_writes (s : MachineState) (r : Bool) (sp : Word) (i : Fin 4) (m : Material) (msk : Mask)
    (pc : s.pc=0x2884#64) (idx : s.getReg .x12=.ofNat 64 i.val) (con : QConst r sp s)
    (valid : Valid r m) (data : outputAt s r m) (prior : emitted s (encode r m) msk) :
    ∃ t n c m', Steps signImage s n c t ∧ c≤222 ∧ t.pc=0x2830#64 ∧ t.getReg .x11=.ofNat 64 (3-i.val) ∧
       emitted t (encode r m) m' ∧ includesMask msk m' ∧ covers m' (19264+96*i.val) 96 ∧
       RegsPreserved qWriteRegs s t ∧ MemEqOutside [(80,2920)] s t := by
  let a:=b2884 s
  have I:=i.isLt
  have ⟨step,p,lowWord,highWord,rev,digit0,pos0,width0,ra,ma⟩:=quotient_load s r sp i pc idx con
  have ⟨l,h⟩:=quotient_words s r m i valid data
  have cur : Cursor (controller 2).config (encode r m) msk (19264+96*i.val) 64 a :=
    ⟨p,pos0,width0,lowWord.symm ▸ l,(ra _ (by decide)).trans con.ones,(ra _ (by decide)).trans con.eight,
      output_mem prior ma⟩
  obtain ⟨b,k,m1,rLow,cost1,at1,more,span,rb,fb⟩:=run 2 a (encode r m) msk _ 64 (by omega) (by decide) cur
  let d:=b28f4 b
  have next:=b28f4_steps b (show b.pc=0x28f4#64 from at1.pc) (by trivial)
  have mid (q : Reg) (h1 : q∉[.x5,.x11,.x18,.x29,.x30,.x31]) (h2 : q∉(controller 2).config.changes) :
       b.getReg q=s.getReg q := (rb q h2).trans (ra q h1)
  have pos : d.getReg .x29=.ofNat 64 (19328+96*i.val) := by
    change b.getReg .x29+b.getReg .x10+64#64=_
    rw [rb _ (by decide : Reg.x29∉(controller 2).config.changes),digit0,mid .x10 (by decide) (by decide),con.bitBase]
    rw [show 19328+96*i.val=(96*i.val+19264)+64 by omega,BitVec.ofNat_add,BitVec.ofNat_add]
  have x : d.getReg .x5=s.getMem (.ofNat 64 (0x11000+2984+16*(3-i.val))) := (rb _ (by decide)).trans highWord
  have cur2 : Cursor (controller 3).config (encode r m) m1 (19328+96*i.val) 32 d :=
    ⟨rfl,pos,rfl,x.symm ▸ h,(mid _ (by decide) (by decide)).trans con.ones,
      (mid _ (by decide) (by decide)).trans con.eight,output_mem at1.output (fun _=>rfl)⟩
  obtain ⟨t,k2,m2,rHigh,cost2,at2,more2,span2,rt,ft⟩:=run 3 d (encode r m) m1 _ 32 (by omega) (by decide) cur2
  have CA : credits (19264+96*i.val) 64=8 := by unfold credits;simp;omega
  have CB : credits (19328+96*i.val) 32=4 := by unfold credits;simp;omega
  rw [CA] at cost1;rw [CB] at cost2
  have tRev : t.getReg .x11=.ofNat 64 (3-i.val) := (rt _ (by decide)).trans ((rb _ (by decide)).trans rev)
  refine ⟨t,11+k+4+k2,14+k+4+k2,m2,((step.trans rLow).trans next).trans rHigh,by omega,at2.pc,tRev,at2.output,
      fun i z=>more2 i (more i z),?_,?_,fun q oq=>(ft q oq).trans ((fb q oq).trans (ma q))⟩
  · have last : covers m2 ((19264+96*i.val)+64) 32 := by rw [show (19264+96*i.val)+64=19328+96*i.val by omega];exact span2
    exact covers_join (covers_more span more2) last
  · intro q nq
    have old (a : List Reg) (incl : ∀j : Reg,j∈a → j∈qWriteRegs) : q∉a := fun e=>nq (incl q e)
    have none : d.getReg q=b.getReg q := by cases q <;> first | rfl | exact False.elim (nq (by decide))
    exact (rt q (old _ (by decide))).trans (none.trans (mid q (old _ (by decide)) (old _ (by decide))))
#print axioms quotient_writes
end ShrincsGolfCandidate.Caps2833.WirePack
end
