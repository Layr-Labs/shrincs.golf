import ShrincsGolfCandidate.Caps2833.Forest.PairRequest
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.Caps2833.Forest.SuffixCode

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Machine.CommonSub SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

private theorem pack_bit (x b : Word) (bound : b.toNat<2) : (x <<< 1) ||| b=x+x+b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_add,BitVec.toNat_add]
  have low : (x.toNat*2^1)%2^64=(x.toNat%2^63) <<< 1 := by rw [Nat.shiftLeft_eq];omega
  rw [low,Nat.or_comm,nat_lor_eq_add_of_shift (k:=1) bound]
  omega

private theorem top_shift (x y : Word) : (x <<< 1) ||| (y >>> 63)=x+x+(y >>> 63) := by
  apply pack_bit
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have lim:=y.isLt
  omega

private theorem append_bit (x y : Word) : (x <<< 1) ||| (y &&& 1#64)=x+x+(y &&& 1#64) := by
  apply pack_bit
  rw [show (1#64)=BitVec.ofNat 64 (2^1-1) by rfl,bv_and_mask_toNat _ 1 (by decide)]
  exact Nat.mod_lt _ (by decide)

def incoming (s : MachineState) := ((s.getReg .x11).toNat/2^((s.getReg .x10).toNat%64))%2
def current (s : MachineState) := (s.getReg .x16).toNat*width+(s.getReg .x15).toNat

theorem shift_value (s : MachineState) (inside : current s<modulus) :
    (upper s).toNat*width+(lower s).toNat=current s*2+incoming s := by
  let hi:=(s.getReg .x16).toNat
  let lo:=(s.getReg .x15).toNat
  let bit:=incoming s
  have fit : lo<width := (s.getReg .x15).isLt
  have one : bit<2 := Nat.mod_lt _ (by decide)
  have old : hi*width+lo<modulus:=inside
  obtain ⟨eq,bounded⟩:=shift_halves hi lo bit fit old one
  have small : hi+hi+lo/2^63<width := by dsimp only [width,modulus] at *;omega
  have up : (upper s).toNat=hi*2+lo/2^63 := by
    rw [upper,top_shift,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change ((hi+hi)%width+lo/2^63)%width=_
    rw [Nat.mod_add_mod,Nat.mod_eq_of_lt small,Nat.mul_two]
  have read : ((s.getReg .x11 >>> ((s.getReg .x10).toNat%64)) &&& 1#64).toNat=bit := by
    rw [show (1#64)=BitVec.ofNat 64 (2^1-1) by rfl,bv_and_mask_toNat _ 1 (by decide),BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl
  have down : (lower s).toNat=lo*2%width+bit := by
    rw [lower,append_bit,BitVec.toNat_add,BitVec.toNat_add,read]
    change ((lo+lo)%width+bit)%width=_
    rw [←Nat.mul_two,Nat.mod_eq_of_lt bounded]
  rw [up,down]
  exact eq
#print axioms shift_value
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def finishWords : List (BitVec 32) := [0x05813683#32,0x00000713#32,0x00001537#32,0x0a05099b#32,0x0ad53023#32,0x00f9b423#32,0x0109b823#32,0x02810793#32,0x00ffa517#32,0x48250813#32,0x020008b7#32]
theorem finishCode : CodeAt signImage 0x31fc#64 finishWords :=
  Signer.Code.codeAt 2175 finishWords (by decide) (by decide +kernel)
shrincs_block finishSym := symRun {noAlias:=true} finishWords 0x31fc#64 12
abbrev finishState (s : MachineState) := finishSym.res.toState s

theorem finish_frame (s : MachineState) (sp:s.getReg .x2=0xdffea0#64) :
    MemEqOutside [(0x10a0,0x10b8)] s (finishState s) := by
  intro a outside
  have ha:=outside (0x10a0,0x10b8) (by simp)
  have different (b : Word) (low:0x10a0≤b.toNat) (high:b.toNat<0x10b8) : a≠b:=by
    intro eq;rw [eq] at ha;omega
  simp (disch:=decide) [finishState,Result.toState,SymState.toState_getMem,finishSym.res,memEval,Addr.eval,E.eval,BinOp.eval,sp,different]

theorem finish_regs (s : MachineState) (sp:s.getReg .x2=0xdffea0#64) :
    let t:=finishState s
    t.getReg .x2=0xdffea0#64 ∧ t.getReg .x13=s.getMem 0xdffef8#64 ∧ t.getReg .x14=0#64 ∧
    t.getReg .x15=0xdffec8#64 ∧ t.getReg .x16=0xffd69e#64 ∧ t.getReg .x17=0x2000000#64 ∧ t.getReg .x19=0x10a0#64 ∧
    t.getMem 0x10a0#64=s.getMem 0xdffef8#64 ∧ t.getMem 0x10a8#64=s.getReg .x15 ∧ t.getMem 0x10b0#64=s.getReg .x16 := by
  simp (disch:=decide) [finishState,Result.toState,SymState.toState_getMem,SymState.toState_getReg,finishSym.res,
    RegFile.get,memEval,LoadKind.fromWord,Addr.eval,E.eval,BinOp.eval,sp]

theorem finish (s : MachineState) (pc:s.pc=0x31fc#64) (sp:s.getReg .x2=0xdffea0#64)
    (d msg : BitVec 256) (w0:s.getMem 0xdffef8#64=d.extractLsb' 0 64)
    (acc:current s=(d.toNat/2^64)%modulus) (words:MsgAt s msg) (rom:Loaded true s) :
    let t:=finishState s
    Steps signImage s 11 11 t ∧ t.pc=0x3228#64 ∧ SearchEnv t (initialSalt d) 0 msg ∧
      t.getMem 0x10a0#64=.ofNat 64 (initialSalt d) ∧ MemEqOutside [(0x10a0,0x10b8)] s t := by
  obtain ⟨stack,seed,count,dig,tab,lim,salt,lo,mid,high⟩:=finish_regs s sp
  have mem:=finish_frame s sp
  have lowValue : word64 d 0<2^64:=(d.extractLsb' 0 64).isLt
  have split : initialSalt d=word64 d 0+width*((s.getReg .x16).toNat*width+(s.getReg .x15).toNat) := by
    change word64 d 0+width*((d.toNat/2^64)%modulus)=_
    rw [←acc];rfl
  have lo' : s.getMem 0xdffef8#64=BitVec.ofNat 64 (initialSalt d):=by
    apply BitVec.eq_of_toNat_eq
    rw [w0,BitVec.toNat_ofNat,split]
    change word64 d 0=_
    unfold width
    omega
  have mid' : s.getReg .x15=BitVec.ofNat 64 (initialSalt d/2^64):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,split]
    have :=(s.getReg .x15).isLt
    unfold width
    omega
  have high' : s.getReg .x16=BitVec.ofNat 64 (initialSalt d/2^128):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,split]
    have :=(s.getReg .x15).isLt
    have :=(s.getReg .x16).isLt
    unfold width
    omega
  refine ⟨?_,rfl,⟨stack,seed.trans lo',count,dig,tab,lim,salt,mid.trans mid',high.trans high',?_,?_⟩,lo.trans lo',mem⟩
  · apply symRun_sound finishSym finishCode s pc
    simp [Result.obligs,finishSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,sp] <;> decide
  · intro j
    apply Eq.trans _ (words j)
    apply mem
    have := j.isLt
    simp [BitVec.toNat_ofNat];omega
  · apply preserve_rom rom
    intro a outside
    apply mem
    simp;omega
#print axioms finish
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

structure Constants (s : MachineState) : Prop where
  endCount : s.getReg .x5=0xffffffffffffffff#64
  cutoffReg : s.getReg .x12=.ofNat 64 cutoff
  top : s.getReg .x13=0xfffffffffffffffe#64
  bot : s.getReg .x14=.ofNat 64 negLow
  one : s.getReg .x17=1#64

abbrev changes : List Reg := [.x6,.x7,.x10,.x15,.x16]
theorem Constants.after {s t : MachineState} (env : Constants s) (held : RegsPreserved changes s t) : Constants t :=
  ⟨(held _ (by decide)).trans env.endCount,(held _ (by decide)).trans env.cutoffReg,
   (held _ (by decide)).trans env.top,(held _ (by decide)).trans env.bot,(held _ (by decide)).trans env.one⟩

abbrev bitState (p : Fin 3) (s : MachineState) := subtractState p (choose p (shiftState p s))

theorem bit_step (p : Fin 3) (s : MachineState) (pc:s.pc=atPC p 0x30ec) (env:Constants s)
    (bound:current s<modulus) :
    let t:=bitState p s
    Steps signImage s 19 19 t ∧ t.pc=(if s.getReg .x10=0#64 then atPC p 0x3114 else atPC p 0x30ec) ∧
    t.getReg .x10=s.getReg .x10+0xffffffffffffffff#64 ∧ current t=advance (current s) (incoming s) ∧
    RegsPreserved changes s t ∧ ∀a,t.getMem a=s.getMem a := by
  let a:=shiftState p s
  obtain ⟨cp,h1,l1,f1,m1⟩:=shift_regs p s env.one
  have cmpPC : a.pc=(if a.getReg .x16=1#64 then atPC p 0x310c else atPC p 0x30c0) := by rw [h1];exact cp
  let b:=choose p a
  obtain ⟨cmp,sp,sel,f2,m2⟩:=compare p a cmpPC ((f1 _ (by decide)).trans env.cutoffReg)
  have f12 : RegsPreserved changes s b := f1.trans f2 (by decide) (by decide)
  have bh : b.getReg .x16=upper s := (f2 _ (by decide)).trans h1
  have bl : b.getReg .x6=lower s := (f2 _ (by decide)).trans l1
  have flag : b.getReg .x15=(if want (b.getReg .x16).toNat (b.getReg .x6).toNat then 1#64 else 0#64) := by
    rw [f2 .x16 (by decide),f2 .x6 (by decide)];exact sel
  have v := shift_value s bound
  have num : (b.getReg .x16).toNat*width+(b.getReg .x6).toNat=current s*2+incoming s := by rw [bh,bl];exact v
  have bit : incoming s<2 := Nat.mod_lt _ (by decide)
  have within : (b.getReg .x16).toNat*width+(b.getReg .x6).toNat<2*modulus := by rw [num];omega
  have out := sub_value b within flag ((f12 _ (by decide)).trans env.top) ((f12 _ (by decide)).trans env.bot)
  obtain ⟨pc',low,high,tick,reg,m3⟩:=sub_regs p b
  have cnt : b.getReg .x10=s.getReg .x10 := (f2 _ (by decide)).trans (f1 _ (by decide))
  have stop : b.getReg .x5=0xffffffffffffffff#64 := (f12 _ (by decide)).trans env.endCount
  refine ⟨(shift_run p s pc).trans (cmp.trans (subtract_run p b sp)),?_,?_,?_,f12.trans reg (by decide) (by decide),
    fun i=>(m3 i).trans ((m2 i).trans (m1 i))⟩
  · have eq (x : Word) : x+0xffffffffffffffff#64=0xffffffffffffffff#64 ↔ x=0#64 := by
      constructor
      · intro same
        have e : x+0xffffffffffffffff#64=0#64+0xffffffffffffffff#64 := by simpa using same
        exact add_right_cancel e
      · rintro rfl;decide
    simpa only [cnt,stop,eq] using pc'
  · rw [tick,cnt]
  · unfold current
    rw [high,low,out,num]
    exact (update (current s) (incoming s) bound bit).symm
#print axioms bit_step
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def headWords0 : List (BitVec 32) := [0x03f00513#32, 0x07013583#32, 0x00cef637#32, 0x02561613#32, 0xfff60613#32, 0x00100893#32, 0xfff00293#32, 0x0300006f#32]
theorem headCode0 : CodeAt signImage 0x30a0#64 headWords0 :=
  Signer.Code.codeAt 2088 headWords0 (by decide) (by decide +kernel)
shrincs_block headSym0 := symRun {} headWords0 0x30a0#64 9
def headWords1 : List (BitVec 32) := [0x03f00513#32, 0x06813583#32, 0x00cef637#32, 0x02561613#32, 0xfff60613#32, 0x00100893#32, 0xfff00293#32, 0x0300006f#32]
theorem headCode1 : CodeAt signImage 0x3114#64 headWords1 :=
  Signer.Code.codeAt 2117 headWords1 (by decide) (by decide +kernel)
shrincs_block headSym1 := symRun {} headWords1 0x3114#64 9
def headWords2 : List (BitVec 32) := [0x03f00513#32, 0x06013583#32, 0x00cef637#32, 0x02561613#32, 0xfff60613#32, 0x00100893#32, 0xfff00293#32, 0x0300006f#32]
theorem headCode2 : CodeAt signImage 0x3188#64 headWords2 :=
  Signer.Code.codeAt 2146 headWords2 (by decide) (by decide +kernel)
shrincs_block headSym2 := symRun {} headWords2 0x3188#64 9
abbrev headResult (p : Fin 3) := if p.val=0 then headSym0.res else if p.val=1 then headSym1.res else headSym2.res
abbrev headState (p : Fin 3) (s : MachineState) := (headResult p).toState s

def limbAddr (p : Fin 3) : Word := .ofNat 64 (0xdffef8+8*(3-p.val))
abbrev headerChanges : List Reg := [.x5,.x10,.x11,.x12,.x17]

theorem header (p:Fin 3) (s:MachineState) (pc:s.pc=atPC p 0x30a0) (stack:s.getReg .x2=0xdffea0#64)
    (top:s.getReg .x13=0xfffffffffffffffe#64) (bot:s.getReg .x14=.ofNat 64 negLow) :
    let t:=headState p s
    Steps signImage s 8 8 t ∧ t.pc=atPC p 0x30ec ∧ Constants t ∧ t.getReg .x10=63#64 ∧
    t.getReg .x11=s.getMem (limbAddr p) ∧ current t=current s ∧ RegsPreserved headerChanges s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · fin_cases p
    · apply symRun_sound headSym0 headCode0 s pc
      simp [Result.obligs,headSym0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;> decide
    · apply symRun_sound headSym1 headCode1 s pc
      simp [Result.obligs,headSym1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;> decide
    · apply symRun_sound headSym2 headCode2 s pc
      simp [Result.obligs,headSym2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;> decide
  · fin_cases p <;>rfl
  · fin_cases p <;> exact ⟨rfl,rfl,top,bot,rfl⟩
  · fin_cases p <;>rfl
  · fin_cases p <;>simp [headState,headResult,Result.toState,SymState.toState_getReg,headSym0.res,headSym1.res,headSym2.res,
      E.eval,RegFile.get,BinOp.eval,LoadKind.fromWord,Addr.eval,limbAddr,stack]
  · fin_cases p <;>rfl
  · fin_cases p
    · exact SymState.regsPreserved (st:=headSym0.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=headSym1.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=headSym2.res.st) (by decide) s _
  · fin_cases p <;>exact fun _=>rfl
#print axioms header
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev answered (s:MachineState) (x:BitVec 256) := writeHash (seedReady s) x
abbrev seedWrites : List (Nat×Nat) := [(0xdffef8,0xdfff58)]
theorem answer_frame (s : MachineState) (x : BitVec 256) (sp:s.getReg .x2=0xdffea0#64) :
    MemEqOutside seedWrites s (answered s x) := by
  intro a out
  have work:=out (0xdffef8,0xdfff58) (by simp [seedWrites])
  have other (b : Word) (inside:0xdffef8≤b.toNat ∧ b.toNat<0xdfff58):a≠b:=by intro he;rw [he] at work;omega
  have dst:=(seed_regs s sp).2.2.2.2
  rw [writeHash_getMem_ne _ _ _ (by rw [dst];apply other;decide) (by rw [dst];apply other;decide)
    (by rw [dst];apply other;decide) (by rw [dst];apply other;decide)]
  simp (disch:=decide) [seedReady,Result.toState,SymState.toState_getMem,seedSym.res,memEval,Addr.eval,E.eval,BinOp.eval,sp,other]

theorem answer_start (s : MachineState) (d : BitVec 256) (sp:s.getReg .x2=0xdffea0#64) :
    let t:=answered s d
    t.pc=0x30a0#64 ∧ t.getReg .x2=0xdffea0#64 ∧ t.getReg .x13=0xfffffffffffffffe#64 ∧
    t.getReg .x14=.ofNat 64 negLow ∧ current t=0 ∧ t.getMem 0xdffef8#64=d.extractLsb' 0 64 ∧
    ∀ p:Fin 3,(t.getMem (limbAddr p)).toNat=word64 d (3-p.val) := by
  have rd:=writeHash_getMem_words (seedReady s) d
  rw [(seed_regs s sp).2.2.2.2] at rd
  refine ⟨?_,(writeHash_getReg _ _ _).trans sp,(writeHash_getReg _ _ _).trans rfl,(writeHash_getReg _ _ _).trans rfl,
    ?_,rd.1,?_⟩
  · rw [writeHash_pc,(seed_regs s sp).1];rfl
  · unfold current
    rw [writeHash_getReg,writeHash_getReg]
    simp [seedReady,Result.toState,SymState.toState_getReg,seedSym.res,RegFile.get,E.eval,BinOp.eval]
  · intro p
    fin_cases p
    · exact congrArg BitVec.toNat rd.2.2.2
    · exact congrArg BitVec.toNat rd.2.2.1
    · exact congrArg BitVec.toNat rd.2.1
#print axioms answer_start
#print axioms answer_frame
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

structure During (p:Fin 3) (word init done:Nat) (s:MachineState) : Prop where
  env : Constants s
  input : s.getReg .x11=BitVec.ofNat 64 word
  count : s.getReg .x10=BitVec.ofNat 64 (63-done)
  acc : current s=reductionPrefix word init done
  pc : s.pc=atPC p 0x30ec

structure Ended (p:Fin 3) (word init:Nat) (s:MachineState) : Prop where
  pc : s.pc=atPC p 0x3114
  output : current s=(init*width+word)%modulus

structure Segment (k:Nat) (s t:MachineState) : Prop where
  run : Steps signImage s k k t
  held : RegsPreserved changes s t
  mem : ∀a,t.getMem a=s.getMem a

theorem Segment.join {n m : Nat} {s u t : MachineState} (a:Segment n s u) (b:Segment m u t) :
    Segment (n+m) s t := ⟨a.run.trans b.run,a.held.trans b.held (by decide) (by decide),fun i=>(b.mem i).trans (a.mem i)⟩

theorem input_value (s:MachineState) (word done:Nat) (fit:word<width) (hd:done<64)
    (data:s.getReg .x11=.ofNat 64 word) (count:s.getReg .x10=.ofNat 64 (63-done)) :
    incoming s=word/2^(63-done)%2 := by
  unfold incoming
  rw [data,count,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  simp only [Nat.mod_eq_of_lt (by omega : 63-done<2^64),Nat.mod_eq_of_lt (by omega : 63-done<64)]

theorem count_down (k:Nat) (h:k<63) :
    BitVec.ofNat 64 (63-k)+0xffffffffffffffff#64=BitVec.ofNat 64 (63-(k+1)) := by
  have pred : 63-k=(63-(k+1))+1:=by omega
  rw [pred,BitVec.ofNat_add,add_assoc]
  exact add_zero _

#print axioms input_value
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem one_bit (p:Fin 3) (s:MachineState) (pc:s.pc=atPC p 0x30ec) (env:Constants s)
    (bound:current s<modulus) :
    ∃ t,Segment 19 s t ∧ t.pc=(if s.getReg .x10=0#64 then atPC p 0x3114 else atPC p 0x30ec) ∧
      t.getReg .x10=s.getReg .x10+0xffffffffffffffff#64 ∧ current t=advance (current s) (incoming s) := by
  obtain ⟨step,branch,tick,val,held,keep⟩:=bit_step p s pc env bound
  exact ⟨_,⟨step,held,keep⟩,branch,tick,val⟩
#print axioms one_bit
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem advance_bit (p:Fin 3) (word init done:Nat) (fit:word<width) (inside:init<modulus)
    (hd:done<64) (s:MachineState) (here:During p word init done s) :
    ∃ t,Segment 19 s t ∧ (if done=63 then Ended p word init t else During p word init (done+1) t) :=by
  have bound:current s<modulus:=here.acc ▸ Nat.mod_lt _ (by decide)
  obtain ⟨t,path,branch,tick,val⟩:=one_bit p s here.pc here.env bound
  have acc:current t=reductionPrefix word init (done+1):=by
    rw [val,input_value s word done fit hd here.input here.count,here.acc,prefix_next word init done fit inside hd]
  refine ⟨t,path,?_⟩
  by_cases last:done=63
  · subst done
    have z:s.getReg .x10=0#64:=here.count
    rw [if_pos rfl]
    refine ⟨branch.trans (if_pos z),?_⟩
    simpa only [reductionPrefix,Nat.sub_self,Nat.pow_zero,Nat.div_one,show 2^(63+1)=width by decide] using acc
  · have nz:s.getReg .x10≠0#64:=by
      intro z
      have q:=congrArg BitVec.toNat (here.count.symm.trans z)
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 63-done<2^64)] at q
      change 63-done=0 at q
      omega
    rw [if_neg last]
    refine ⟨here.env.after path.held,(path.held _ (by decide)).trans here.input,?_,acc,branch.trans (if_neg nz)⟩
    rw [tick,here.count,count_down _ (by omega)]
#print axioms advance_bit
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem word_loop (p:Fin 3) (word init:Nat) (fit:word<width) (inside:init<modulus)
    (n done:Nat) (size:done+n+1=64) (s:MachineState) (here:During p word init done s) :
    ∃ t,Segment (19*(n+1)) s t ∧ Ended p word init t :=by
  induction n generalizing done s with
  | zero=>
    have h:done=63:=by omega
    obtain ⟨t,path,terminal⟩:=advance_bit p word init done fit inside (by omega) s here
    exact ⟨t,path,by rwa [if_pos h] at terminal⟩
  | succ n ih=>
    obtain ⟨u,path,cont⟩:=advance_bit p word init done fit inside (by omega) s here
    rw [if_neg (by omega : done≠63)] at cont
    obtain ⟨t,run,final⟩:=ih (done+1) (by omega) u cont
    exact ⟨t,by simpa only [show 19*(n+1+1)=19+19*(n+1) by omega] using path.join run,final⟩

theorem word_run (p : Fin 3) (s : MachineState) (pc:s.pc=atPC p 0x30ec) (env:Constants s)
    (cnt:s.getReg .x10=63#64) (inside:current s<modulus) :
    ∃ t,Steps signImage s 1216 1216 t ∧ t.pc=atPC p 0x3114 ∧
      current t=(current s*width+(s.getReg .x11).toNat)%modulus ∧
      RegsPreserved changes s t ∧ ∀a,t.getMem a=s.getMem a :=by
  let word:=(s.getReg .x11).toNat
  have fit:word<width:=(s.getReg .x11).isLt
  have start:During p word (current s) 0 s :=
    ⟨env,by simp [word],cnt,by simp [reductionPrefix,Nat.div_eq_of_lt fit,Nat.mod_eq_of_lt inside],pc⟩
  obtain ⟨t,run,final⟩:=word_loop p word (current s) fit inside 63 0 rfl s start
  exact ⟨t,run.run,final.pc,final.output,run.held,run.mem⟩
#print axioms word_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

abbrev phaseChanges : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x15,.x16,.x17]
structure Params (s : MachineState) : Prop where
  stack : s.getReg .x2=0xdffea0#64
  top : s.getReg .x13=0xfffffffffffffffe#64
  bot : s.getReg .x14=.ofNat 64 negLow

theorem Params.after {s t : MachineState} (e:Params s) (h:RegsPreserved phaseChanges s t) : Params t :=
  ⟨(h _ (by decide)).trans e.stack,(h _ (by decide)).trans e.top,(h _ (by decide)).trans e.bot⟩

theorem phase (p:Fin 3) (s:MachineState) (pc:s.pc=atPC p 0x30a0) (e:Params s) (fit:current s<modulus) :
    ∃ t,Steps signImage s 1224 1224 t ∧ t.pc=atPC p 0x3114 ∧
      current t=appendWord (current s) (s.getMem (limbAddr p)).toNat ∧
      RegsPreserved phaseChanges s t ∧ ∀a,t.getMem a=s.getMem a := by
  obtain ⟨hd,where_,env,tick,input,acc,regs,flat⟩:=header p s pc e.stack e.top e.bot
  have bound : current (headState p s)<modulus:=lt_of_eq_of_lt acc fit
  obtain ⟨t,run,ended,word,frame,mem⟩:=word_run p (headState p s) where_ env tick bound
  exact ⟨t,hd.trans run,ended,by rwa [acc,input] at word,regs.trans frame (by decide) (by decide),fun a=>(mem a).trans (flat a)⟩

theorem three (d : BitVec 256) (s:MachineState) (pc:s.pc=0x30a0#64) (e:Params s)
    (zero:current s=0) (limbs:∀ p:Fin 3,(s.getMem (limbAddr p)).toNat=word64 d (3-p.val)) :
    ∃ t,Steps signImage s 3672 3672 t ∧ t.pc=0x31fc#64 ∧ current t=(d.toNat/2^64)%modulus ∧
      RegsPreserved phaseChanges s t ∧ ∀a,t.getMem a=s.getMem a := by
  obtain ⟨a,r0,p0,v0,f0,m0⟩:=phase 0 s pc e (by rw [zero];decide)
  obtain ⟨b,r1,p1,v1,f1,m1⟩:=phase 1 a p0 (e.after f0) (by rw [v0];exact Nat.mod_lt _ (by decide))
  obtain ⟨t,r2,p2,v2,f2,m2⟩:=phase 2 b p1 ((e.after f0).after f1) (by rw [v1];exact Nat.mod_lt _ (by decide))
  have held12 : RegsPreserved phaseChanges a t:=f1.trans f2 (by decide) (by decide)
  refine ⟨t,r0.trans (r1.trans r2),p2,?_,f0.trans held12 (by decide) (by decide),
    fun k=>(m2 k).trans ((m1 k).trans (m0 k))⟩
  rw [v2,v1,v0,m1,m0,m0,zero,limbs,limbs,limbs]
  exact high_words d
#print axioms phase
#print axioms three
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests SeedReduce
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 8192

abbrev startWrites : List (Nat×Nat) := [(0xdffef8,0xdfff58),(0x10a0,0x10b8)]
theorem run_seed (s:MachineState) (pc:s.pc=0x303c#64) (sp:s.getReg .x2=0xdffea0#64)
    (sk : SecretKey) (msg : Message) (key2:s.getMem 0x10#64=BitVec.ofNat 64 (word64 sk 2))
    (key3:s.getMem 0x18#64=BitVec.ofNat 64 (word64 sk 3)) (hm:MsgAt s msg) (rom:Loaded true s) :
    SimRun signImage s (qQuery (seedQuery sk msg)) 3708
     (fun t ans c=>t.pc=0x3228#64 ∧ SearchEnv t (initialSalt ans) 0 msg ∧
       t.getMem 0x10a0#64=.ofNat 64 (initialSalt ans) ∧ MemEqOutside startWrites s t ∧
       c=⟨3708,3707+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let post:=fun (u:MachineState) (ans:BitVec 256) (_:ExecCost) (t:MachineState) (x:BitVec 256) (c:ExecCost)=>
    x=ans ∧ t.pc=0x3228#64 ∧ SearchEnv t (initialSalt x) 0 msg ∧
    t.getMem 0x10a0#64=.ofNat 64 (initialSalt x) ∧ MemEqOutside startWrites s t ∧ c=⟨3683,3683,0,0⟩
  have one:=seed_query s pc sp sk msg key2 key3 hm
  have endRun:=one.bind (ideal₂:=fun ans=>pure ans) (P₂:=post) (m₂:=3683) (by
    rintro u ans cost ⟨rfl,rfl⟩ _
    let a:=answered s ans
    obtain ⟨entry,stack,top,bot,zero,w0,limbs⟩:=answer_start s ans sp
    let frame:=answer_frame s ans sp
    obtain ⟨t,run,ended,acc,regs,ram⟩:=three ans a entry ⟨stack,top,bot⟩ zero limbs
    have ro : Loaded true t:=by
      apply preserve_rom rom
      intro addr low
      exact (ram addr).trans (frame addr (by simp [seedWrites];omega))
    have msg' : MsgAt t msg:=by
      intro j
      refine (ram _).trans ((frame _ ?_).trans (hm j))
      have := j.isLt
      simp [seedWrites,BitVec.toNat_ofNat];omega
    obtain ⟨last,done,env,low,endFrame⟩:=finish t ended ((regs _ (by decide)).trans stack) ans msg
      ((ram _).trans w0) acc msg' ro
    apply (SimRun.of_steps_val ans (run.trans last)).conseq (by decide)
    rintro z x bill ⟨rfl,rfl,rfl⟩ _
    refine ⟨rfl,done,env,low,?_,rfl⟩
    intro addr out
    have work:=out (0xdffef8,0xdfff58) (by simp [startWrites])
    have global:=out (0x10a0,0x10b8) (by simp [startWrites])
    exact (endFrame _ (by simpa using global)).trans ((ram _).trans (frame _ (by simpa [seedWrites] using work))))
  rw [bind_pure] at endRun
  apply endRun.conseq (by decide)
  rintro t ans c ⟨u,x,first,last,⟨_,rfl⟩,_,⟨rfl,done,env,salt,frame,rfl⟩,_,rfl⟩ _
  exact ⟨done,env,salt,frame,rfl⟩
#print axioms run_seed
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests SeedMachine
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 8192

abbrev gateWrites : List (Nat×Nat) := [(0xdffec0,0xdfff98),(0x10a0,0x10b8)]
abbrev saltTrials : Nat := 33554432
def searchProgram (sk:SecretKey) (msg:Message) : OracleComp HashSpec (Option (Nat×Nat×Decoded)) :=
  qQuery (seedQuery sk msg) >>= fun seed=>seekSalt (fun q=>HashSpec.query q) msg (initialSalt seed) 0 saltTrials

def seedCost : ExecCost := ⟨3708,3707+ORACLE_QUERY_RISCV_CYCLES,1,1⟩
def prefixPost (s:MachineState) (msg:Message) (t:MachineState) (o:Option (Nat×Nat×Decoded)) (c:ExecCost) :=
  MemEqOutside gateWrites s t ∧ ∃ (seed:BitVec 256) (bill:ExecCost),c=ExecCost.add seedCost bill ∧
    bill.steps≤bill.cycles ∧ bill.cycles≤searchCycles saltTrials ∧ bill.calls=bill.blocks ∧
    safeOutcome (initialSalt seed) 0 saltTrials msg t bill o

theorem seed_seek (s:MachineState) (pc:s.pc=0x303c#64) (sp:s.getReg .x2=0xdffea0#64)
    (sk : SecretKey) (msg : Message) (key2:s.getMem 0x10#64=BitVec.ofNat 64 (word64 sk 2))
    (key3:s.getMem 0x18#64=BitVec.ofNat 64 (word64 sk 3)) (hm:MsgAt s msg) (rom:Loaded true s) :
    SimRun signImage s (searchProgram sk msg) (3708+searchWork saltTrials) (prefixPost s msg) :=by
  let rest:=fun (u:MachineState) (ans:BitVec 256) (_:ExecCost)=>safePost u (initialSalt ans) 0 saltTrials msg
  have run:= (run_seed s pc sp sk msg key2 key3 hm rom).bind (ideal₂:=fun ans=>seekSalt (fun q=>HashSpec.query q) msg (initialSalt ans) 0 saltTrials)
    (P₂:=rest) (m₂:=searchWork saltTrials) (by
      intro u ans c seed _
      exact safe_seek _ _ _ _ _ rfl seed.2.1 seed.1)
  apply run.conseq le_rfl
  rintro t o bill ⟨u,ans,a,b,⟨_,_,_,frame,rfl⟩,_,⟨outside,cheap,limit,calls,result⟩,_,rfl⟩ _
  refine ⟨?_,ans,b,rfl,cheap,limit,calls,result⟩
  have first:MemEqOutside gateWrites s u:=frame.mono (by intro addr out;simp [gateWrites,startWrites] at out ⊢;omega)
  have tail:MemEqOutside gateWrites u t:=outside.mono (by intro addr out;simp [gateWrites,trialWrites] at out ⊢;omega)
  exact first.trans tail
#print axioms seed_seek
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

abbrev entryGateWrites : List (Nat×Nat) := [(0xdffec0,0xe00000),(0x10a0,0x10b8)]

theorem search_from_entry (s:MachineState) (pc:s.pc=0x3004#64) (sp:s.getReg .x2=0xe00000#64)
    (sk : SecretKey) (msg : Message) (key2:s.getMem 0x10#64=BitVec.ofNat 64 (word64 sk 2))
    (key3:s.getMem 0x18#64=BitVec.ofNat 64 (word64 sk 3)) (hm:MsgAt s msg) (rom:Loaded true s) :
    SimRun signImage s (searchProgram sk msg) (14+(3708+searchWork saltTrials)) (fun t o c=>
      MemEqOutside entryGateWrites s t ∧ CallerSaved s t ∧
      ∃ (seed:BitVec 256) (bill:ExecCost),c=ExecCost.add ⟨14,14,0,0⟩ (ExecCost.add seedCost bill) ∧
        bill.steps≤bill.cycles ∧ bill.cycles≤searchCycles saltTrials ∧ bill.calls=bill.blocks ∧
        safeOutcome (initialSalt seed) 0 saltTrials msg t bill o) :=by
  obtain ⟨first,endpc,stack,saved,frame⟩:=entry s pc sp
  let u:=startState s
  have ro:Loaded true u:=preserve_rom rom (fun addr inside=>frame addr (by simp;omega))
  have words:MsgAt u msg:=by
    intro j
    refine (frame _ ?_).trans (hm j)
    have:=j.isLt
    simp [BitVec.toNat_ofNat];omega
  have result:=seed_seek u endpc stack sk msg ((frame _ (by decide)).trans key2) ((frame _ (by decide)).trans key3) words ro
  apply (SimRun.steps_then first result).conseq le_rfl
  rintro t o fee ⟨c,⟨holds,seed,b,paid,range,limit,billed,done⟩,_,rfl⟩ _
  refine ⟨?_,?_,seed,b,by rw [paid],range,limit,billed,done⟩
  · have a:MemEqOutside entryGateWrites s u:=frame.mono (by intro addr out;simp [entryGateWrites] at out ⊢;omega)
    have b:MemEqOutside entryGateWrites u t:=holds.mono (by intro addr out;simp [entryGateWrites,gateWrites] at out ⊢;omega)
    exact a.trans b
  · intro j
    apply Eq.trans _ (saved j)
    unfold savedRegAt
    apply holds
    have:=j.isLt
    simp [gateWrites,BitVec.toNat_ofNat];omega
#print axioms search_from_entry
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end
